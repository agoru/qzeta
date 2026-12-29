module

public import QppBridge.Pencil.Char
public import QppBridge.Igusa.Haar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Haar measure of `ℤ_p` under units and affine maps

For a unit `u`, `z ↦ u z` keeps the Haar measure `μ` of `ℤ_p` of mass one (`map_mulUnit`). For `c ∈ ℤ_p` and a count
`e`, the image of `μ` by `z ↦ c + p ^ e z` is `p ^ e` times `μ` on the class of `c` modulo `p ^ e`
(`map_aff`): the images of `μ` by the `p ^ e` maps `z ↦ a + p ^ e z`, `a` a representative of a class, add up to a
measure that every translation keeps, of mass `p ^ e`, so to `p ^ e μ` by the uniqueness of the Haar measure, and
each of them lives on its own class. In integrals: `∫ φ(u z) dz = ∫ φ` and
`∫ φ(c + p ^ e z) dz = p ^ e ∫_{c + p ^ e ℤ_p} φ` (`integral_mulUnit`, `integral_aff`).
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime]

/-- The class of `c` modulo `p ^ e`, the closed ball of radius `p ^ (-e)` about `c`. -/
def cls (p : ℕ) [Fact p.Prime] (e : ℕ) (c : ℤ_[p]) : Set ℤ_[p] :=
  {w | PadicInt.toZModPow e w = PadicInt.toZModPow e c}

theorem measurableSet_cls (e : ℕ) (c : ℤ_[p]) : MeasurableSet (cls p e c) :=
  measurableSet_toZModPow_fiber e _

theorem mem_cls_iff {e : ℕ} {c w : ℤ_[p]} : w ∈ cls p e c ↔ ‖w - c‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
  rw [cls, Set.mem_ofPred_eq, ← toZModPow_eq_zero_iff, map_sub, sub_eq_zero]

theorem haar1_cls (e : ℕ) (c : ℤ_[p]) : haar1 p (cls p e c) = ((p : ENNReal) ^ e)⁻¹ :=
  haar1_fiber e _

/-- The affine map `z ↦ c + p ^ e z`. -/
noncomputable def aff (p : ℕ) [Fact p.Prime] (e : ℕ) (c : ℤ_[p]) (z : ℤ_[p]) : ℤ_[p] := c + (p : ℤ_[p]) ^ e * z

theorem continuous_aff (e : ℕ) (c : ℤ_[p]) : Continuous (aff p e c) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem measurable_aff (e : ℕ) (c : ℤ_[p]) : Measurable (aff p e c) := (continuous_aff e c).measurable

theorem aff_mem_cls (e : ℕ) (c z : ℤ_[p]) : aff p e c z ∈ cls p e c := by
  rw [mem_cls_iff, aff, add_sub_cancel_left, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) (PadicInt.norm_le_one z)

/-- The representative `a.val` of a class `a` modulo `p ^ e`. -/
noncomputable def rep (e : ℕ) (a : ZMod (p ^ e)) : ℤ_[p] := ((a.val : ℕ) : ℤ_[p])

theorem toZModPow_rep (e : ℕ) (a : ZMod (p ^ e)) : PadicInt.toZModPow e (rep e a) = a := by
  rw [rep, map_natCast, ZMod.natCast_zmod_val]

/-- Every `c` is the representative of its class plus a multiple of `p ^ e`. -/
theorem exists_eq_rep_add (e : ℕ) (c : ℤ_[p]) : ∃ d, c = rep e (PadicInt.toZModPow e c) + (p : ℤ_[p]) ^ e * d := by
  have h : PadicInt.toZModPow e (c - rep e (PadicInt.toZModPow e c)) = 0 := by
    rw [map_sub, toZModPow_rep, sub_self]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨d, hd⟩ := h
  exact ⟨d, by linear_combination hd⟩

theorem map_aff_add (e : ℕ) (c d : ℤ_[p]) :
    (haar1 p).map (aff p e (c + (p : ℤ_[p]) ^ e * d)) = (haar1 p).map (aff p e c) := by
  have : aff p e (c + (p : ℤ_[p]) ^ e * d) = aff p e c ∘ (fun z => d + z) := by
    funext z; simp only [aff, Function.comp_apply]; ring
  rw [this, ← Measure.map_map (measurable_aff e c) (measurable_const_add d), map_add_left_eq_self]

theorem map_aff_eq_rep (e : ℕ) (c : ℤ_[p]) :
    (haar1 p).map (aff p e c) = (haar1 p).map (aff p e (rep e (PadicInt.toZModPow e c))) := by
  obtain ⟨d, hd⟩ := exists_eq_rep_add e c
  conv_lhs => rw [hd]
  exact map_aff_add e _ d

/-- The sum of the images of `μ` by the maps `z ↦ a + p ^ e z`, one for each class `a` modulo `p ^ e`. -/
noncomputable def affSum (p : ℕ) [Fact p.Prime] (e : ℕ) : Measure ℤ_[p] :=
  ∑ a : ZMod (p ^ e), (haar1 p).map (aff p e (rep e a))

instance (e : ℕ) : IsFiniteMeasure (affSum p e) := by
  unfold affSum; infer_instance

instance (e : ℕ) : Measure.IsAddLeftInvariant (affSum p e) := by
  constructor
  intro t
  ext A hA
  rw [Measure.map_apply (measurable_const_add t) hA, affSum, Measure.finsetSum_apply,
    Measure.finsetSum_apply]
  have hterm : ∀ a : ZMod (p ^ e), (haar1 p).map (aff p e (rep e a)) ((fun x => t + x) ⁻¹' A) =
      (haar1 p).map (aff p e (rep e (PadicInt.toZModPow e t + a))) A := by
    intro a
    rw [← Measure.map_apply (measurable_const_add t) hA, Measure.map_map (measurable_const_add t)
      (measurable_aff e _)]
    have hcomp : (fun x => t + x) ∘ aff p e (rep e a) = aff p e (t + rep e a) := by
      funext z; simp only [aff, Function.comp_apply]; ring
    rw [hcomp, map_aff_eq_rep, map_add, toZModPow_rep]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addLeft (PadicInt.toZModPow e t)) _ _ (fun a => rfl)

theorem affSum_univ (e : ℕ) : affSum p e Set.univ = (p : ENNReal) ^ e := by
  rw [affSum, Measure.finsetSum_apply]
  simp only [Measure.map_apply (measurable_aff e _) MeasurableSet.univ, Set.preimage_univ, measure_univ,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  push_cast; rfl

theorem affSum_eq (e : ℕ) : affSum p e = ((p : ENNReal) ^ e) • haar1 p := by
  have h := Measure.isAddLeftInvariant_eq_smul (affSum p e) (haar1 p)
  have hu := congrArg (fun ν : Measure ℤ_[p] => ν Set.univ) h
  simp only [Measure.smul_apply, measure_univ, affSum_univ, ENNReal.smul_one] at hu
  rw [h, ENNReal.smul_def, ← hu]

/-- The image of `μ` by `z ↦ c + p ^ e z` is `p ^ e` times `μ` on the class of `c` modulo `p ^ e`. -/
theorem map_aff (e : ℕ) (c : ℤ_[p]) :
    (haar1 p).map (aff p e c) = ((p : ENNReal) ^ e) • (haar1 p).restrict (cls p e c) := by
  ext A hA
  rw [Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  have h1 : (haar1 p).map (aff p e c) A = (haar1 p).map (aff p e c) (A ∩ cls p e c) := by
    rw [Measure.map_apply (measurable_aff e c) hA,
      Measure.map_apply (measurable_aff e c) (hA.inter (measurableSet_cls e c))]
    congr 1; ext z; simp only [Set.mem_preimage, Set.preimage_inter, Set.mem_inter_iff, aff_mem_cls, and_true]
  have h2 : affSum p e (A ∩ cls p e c) = (haar1 p).map (aff p e c) (A ∩ cls p e c) := by
    rw [affSum, Measure.finsetSum_apply, Finset.sum_eq_single (PadicInt.toZModPow e c)]
    · rw [← map_aff_eq_rep]
    · intro a _ ha
      rw [Measure.map_apply (measurable_aff e _) (hA.inter (measurableSet_cls e c))]
      convert measure_empty (μ := haar1 p)
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hz
      have h3 := aff_mem_cls (p := p) e (rep e a) z
      simp only [cls, Set.mem_ofPred_eq, toZModPow_rep] at h3 hz
      exact ha (h3.symm.trans hz)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, ← h2, affSum_eq, Measure.smul_apply, smul_eq_mul]

theorem isClosedEmbedding_aff (e : ℕ) (c : ℤ_[p]) : Topology.IsClosedEmbedding (aff p e c) := by
  apply (continuous_aff e c).isClosedEmbedding
  intro z w h
  simp only [aff, add_right_inj] at h
  exact mul_left_cancel₀ (pow_ne_zero _ p_ne_zero') h

theorem measurableEmbedding_aff (e : ℕ) (c : ℤ_[p]) : MeasurableEmbedding (aff p e c) :=
  (isClosedEmbedding_aff e c).measurableEmbedding

/-- `∫ φ(c + p ^ e z) dz = p ^ e ∫_{c + p ^ e ℤ_p} φ`. -/
theorem integral_aff (e : ℕ) (c : ℤ_[p]) (φ : ℤ_[p] → ℂ) :
    ∫ z, φ (c + (p : ℤ_[p]) ^ e * z) ∂haar1 p = (p : ℂ) ^ e * ∫ w in cls p e c, φ w ∂haar1 p := by
  have h := (measurableEmbedding_aff (p := p) e c).integral_map (μ := haar1 p) φ
  simp only [aff] at h
  rw [← h, map_aff, integral_smul_measure]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- Multiplication by a unit, as an automorphism of the additive group `ℤ_p`. -/
noncomputable def mulUnit (u : ℤ_[p]ˣ) : ℤ_[p] ≃ₜ+ ℤ_[p] where
  toFun z := (u : ℤ_[p]) * z
  invFun z := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * z
  left_inv z := by simp only [← mul_assoc, Units.inv_mul, one_mul]
  right_inv z := by simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_add' := mul_add _
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem map_mulUnit (u : ℤ_[p]ˣ) : (haar1 p).map (mulUnit u) = haar1 p := by
  have hm : Measurable (mulUnit (p := p) u) := (mulUnit u).continuous.measurable
  have : Measure.IsAddLeftInvariant ((haar1 p).map (mulUnit u)) := by
    constructor
    intro t
    rw [Measure.map_map (measurable_const_add t) hm]
    have : (fun x => t + x) ∘ (mulUnit (p := p) u) = (mulUnit u) ∘ (fun x => ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * t + x) := by
      ext z; simp only [mulUnit, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply, PadicInt.coe_add, PadicInt.coe_mul, mul_add, ← mul_assoc, Units.mul_inv, one_mul]
    rw [this, ← Measure.map_map hm (measurable_const_add _), map_add_left_eq_self]
  have h := Measure.isAddLeftInvariant_eq_smul ((haar1 p).map (mulUnit u)) (haar1 p)
  have hu := congrArg (fun ν : Measure ℤ_[p] => ν Set.univ) h
  simp only [Measure.smul_apply, measure_univ, ENNReal.smul_one,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ] at hu
  rw [h, ENNReal.smul_def, ← hu, one_smul]

/-- `∫ φ(u z) dz = ∫ φ`. -/
theorem integral_mulUnit (u : ℤ_[p]ˣ) (φ : ℤ_[p] → ℂ) :
    ∫ z, φ ((u : ℤ_[p]) * z) ∂haar1 p = ∫ z, φ z ∂haar1 p := by
  have h := MeasureTheory.integral_map_equiv (μ := haar1 p) (mulUnit (p := p) u).toHomeomorph.toMeasurableEquiv φ
  have hmap : Measure.map (⇑(mulUnit (p := p) u).toHomeomorph.toMeasurableEquiv) (haar1 p) = haar1 p :=
    map_mulUnit u
  rw [hmap] at h
  rw [h]; rfl

/-- `∫ φ(a z + c) dz = |a|⁻¹ ∫_{c + a ℤ_p} φ` for `a = u p ^ e`. -/
theorem integral_unit_aff (u : ℤ_[p]ˣ) (e : ℕ) (c : ℤ_[p]) (φ : ℤ_[p] → ℂ) :
    ∫ z, φ ((u : ℤ_[p]) * (p : ℤ_[p]) ^ e * z + c) ∂haar1 p =
      (p : ℂ) ^ e * ∫ w in cls p e c, φ w ∂haar1 p := by
  rw [← integral_aff]
  have := integral_mulUnit (p := p) u (fun z => φ (c + (p : ℤ_[p]) ^ e * z))
  rw [← this]
  congr 1; ext z; congr 1; ring

end IgusaPencil
