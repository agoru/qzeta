module

public import QppBridge.Igusa.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.MeasureTheory.Group.Measure

/-!
# The Haar measure of the classes of `ℤ_p ^ n`

The Haar measure `haar1 p` of `ℤ_p` of mass one gives each class modulo `p ^ k` the measure `p ^ (-k)`: the classes
are the fibres of `PadicInt.toZModPow k`, translates of its kernel `p ^ k ℤ_p`, which is closed; they have one measure
by the invariance of the Haar measure, and the `p ^ k` of them make up `ℤ_p` (`haar1_fiber`). On `ℤ_p ^ n` a class
modulo `p ^ k` is a product of `n` classes, of the measure `p ^ (-n k)` (`haar_fiber`), and a set that is a union of
classes has their number times that measure (`haar_preimage`).
-/

@[expose] public section

open MeasureTheory

namespace IgusaCorner

variable {p : ℕ} [Fact p.Prime]

/-- The additive Haar measure of `ℤ_p` of mass one. -/
noncomputable abbrev haar1 (p : ℕ) [Fact p.Prime] : Measure ℤ_[p] := Measure.addHaarMeasure ⊤

instance (p : ℕ) [Fact p.Prime] : IsProbabilityMeasure (haar1 p) :=
  ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]))⟩

instance (p : ℕ) [Fact p.Prime] (n : ℕ) : IsProbabilityMeasure (haar p n) := by
  unfold haar; infer_instance

instance (p k : ℕ) [Fact p.Prime] : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- The kernel of the reduction modulo `p ^ k` is the closed ball of radius `p ^ (-k)`. -/
theorem toZModPow_eq_zero_iff (k : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow k x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

theorem isClosed_toZModPow_zero (k : ℕ) : IsClosed {x : ℤ_[p] | PadicInt.toZModPow k x = 0} := by
  simp_rw [toZModPow_eq_zero_iff]
  exact isClosed_le continuous_norm continuous_const

/-- A class modulo `p ^ k` is the translate of the kernel by any of its points. -/
theorem toZModPow_fiber_eq (k : ℕ) (c : ℤ_[p]) :
    {x : ℤ_[p] | PadicInt.toZModPow k x = PadicInt.toZModPow k c} =
      (fun x => -c + x) ⁻¹' {y : ℤ_[p] | PadicInt.toZModPow k y = 0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, map_add, map_neg]
  rw [neg_add_eq_sub, sub_eq_zero, eq_comm]

theorem toZModPow_surjective (k : ℕ) : Function.Surjective (PadicInt.toZModPow (p := p) k) := by
  intro a
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  simp only [ZMod.natCast_val, ZMod.ringHom_map_cast]

theorem measurableSet_toZModPow_fiber (k : ℕ) (a : ZMod (p ^ k)) :
    MeasurableSet {x : ℤ_[p] | PadicInt.toZModPow k x = a} := by
  obtain ⟨c, rfl⟩ := toZModPow_surjective (p := p) k a
  rw [toZModPow_fiber_eq]
  exact (isClosed_toZModPow_zero k).measurableSet.preimage (measurable_const_add _)

/-- Every class modulo `p ^ k` of `ℤ_p` has the measure of the kernel. -/
theorem haar1_fiber_eq_kernel (k : ℕ) (a : ZMod (p ^ k)) :
    haar1 p {x : ℤ_[p] | PadicInt.toZModPow k x = a} =
      haar1 p {y : ℤ_[p] | PadicInt.toZModPow k y = 0} := by
  obtain ⟨c, rfl⟩ := toZModPow_surjective (p := p) k a
  rw [toZModPow_fiber_eq, measure_preimage_add]

/-- Each class modulo `p ^ k` of `ℤ_p` has the measure `p ^ (-k)`. -/
theorem haar1_fiber (k : ℕ) (a : ZMod (p ^ k)) :
    haar1 p {x : ℤ_[p] | PadicInt.toZModPow k x = a} = ((p : ENNReal) ^ k)⁻¹ := by
  have hsum : ∑ b : ZMod (p ^ k), haar1 p (PadicInt.toZModPow k ⁻¹' {b}) = 1 := by
    rw [sum_measure_preimage_singleton Finset.univ (fun b _ => measurableSet_toZModPow_fiber k b)]
    simp only [Finset.coe_univ, Set.preimage_univ, measure_univ]
  have hconst : ∀ b : ZMod (p ^ k), haar1 p (PadicInt.toZModPow k ⁻¹' {b}) =
      haar1 p {y : ℤ_[p] | PadicInt.toZModPow k y = 0} := fun b => haar1_fiber_eq_kernel k b
  have hK : haar1 p {y : ℤ_[p] | PadicInt.toZModPow k y = 0} * (p : ENNReal) ^ k = 1 := by
    simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    rw [mul_comm]; exact_mod_cast hsum
  rw [haar1_fiber_eq_kernel]
  exact ENNReal.eq_inv_of_mul_eq_one_left hK

/-- Each class modulo `p ^ k` of `ℤ_p ^ n` has the measure `p ^ (-n k)`. -/
theorem haar_fiber (n k : ℕ) (a : Fin n → ZMod (p ^ k)) :
    haar p n {x : Fin n → ℤ_[p] | ∀ i, PadicInt.toZModPow k (x i) = a i} = ((p : ENNReal) ^ k)⁻¹ ^ n := by
  have hset : {x : Fin n → ℤ_[p] | ∀ i, PadicInt.toZModPow k (x i) = a i} =
      Set.univ.pi fun i => {y : ℤ_[p] | PadicInt.toZModPow k y = a i} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
  rw [hset, haar, Measure.pi_pi]
  simp only [haar1_fiber (p := p), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The reduction of `ℤ_p ^ n` modulo `p ^ k`, coordinatewise. -/
noncomputable def reduce (p : ℕ) [Fact p.Prime] (n k : ℕ) (x : Fin n → ℤ_[p]) : Fin n → ZMod (p ^ k) :=
  fun i => PadicInt.toZModPow k (x i)

theorem measurableSet_reduce_fiber (n k : ℕ) (a : Fin n → ZMod (p ^ k)) :
    MeasurableSet (reduce p n k ⁻¹' {a}) := by
  have : reduce p n k ⁻¹' {a} = Set.univ.pi fun i => {y : ℤ_[p] | PadicInt.toZModPow k y = a i} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, reduce, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  rw [this]
  exact MeasurableSet.univ_pi fun i => measurableSet_toZModPow_fiber k (a i)

/-- A union of classes modulo `p ^ k` of `ℤ_p ^ n` has their number times `p ^ (-n k)` as measure. -/
theorem haar_preimage (n k : ℕ) (A : Finset (Fin n → ZMod (p ^ k))) :
    haar p n (reduce p n k ⁻¹' (A : Set (Fin n → ZMod (p ^ k)))) = A.card * ((p : ENNReal) ^ k)⁻¹ ^ n := by
  rw [← sum_measure_preimage_singleton A (fun a _ => measurableSet_reduce_fiber n k a)]
  have : ∀ a : Fin n → ZMod (p ^ k), haar p n (reduce p n k ⁻¹' {a}) = ((p : ENNReal) ^ k)⁻¹ ^ n := by
    intro a
    rw [← haar_fiber n k a]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, reduce, Set.mem_ofPred_eq]
  simp only [this, Finset.sum_const, nsmul_eq_mul]

end IgusaCorner
