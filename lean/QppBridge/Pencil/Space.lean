module

public import QppBridge.Pencil.Eta

/-!
# Integrals on `ℤ_p ^ 3`, and homogeneity

The Haar measure of `ℤ_p ^ 3` is the image of the product of three copies of that of `ℤ_p` by
`(y, (x, z)) ↦ (x, y, z)`, so a bounded measurable function integrates as `∫_y ∫_x ∫_z` (`integral_haar_three`).
For `g` homogeneous of degree `d` and a unit `u`, `x ↦ u x` keeps the measure, so `Z_g(ω) = ω(u) ^ d Z_g(ω)`, which is
`0` when `ω ^ d ≠ 1` (`zeta_eq_zero_of_homogeneous`); and `x ↦ p x` maps the measure to `p ^ r` times its restriction
to `(p ℤ_p) ^ r`, so `Z_0 = p ^ (-r) T ^ d Z_g` (`zeta0_eq_of_homogeneous`). The members of the pencil and their
product are homogeneous of degrees `m` and `m k` (`eval_member_smul`, `eval_pencil_smul`).
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime]

/-- `(y, (x, z)) ↦ (x, y, z)`. -/
def tri (q : ℤ_[p] × (ℤ_[p] × ℤ_[p])) : Fin 3 → ℤ_[p] := ![q.2.1, q.1, q.2.2]

theorem continuous_tri : Continuous (tri (p := p)) := by
  unfold tri
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst
  · exact continuous_snd.comp continuous_snd

theorem measurableEmbedding_tri : MeasurableEmbedding (tri (p := p)) := by
  apply (continuous_tri.isClosedEmbedding _).measurableEmbedding
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
  exact Prod.ext h1 (Prod.ext h0 h2)

theorem map_tri : ((haar1 p).prod ((haar1 p).prod (haar1 p))).map tri = IgusaCorner.haar p 3 := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply continuous_tri.measurable (MeasurableSet.univ_pi hs)]
  have : tri ⁻¹' Set.univ.pi s = s 1 ×ˢ (s 0 ×ˢ s 2) := by
    ext q
    simp only [tri, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_succ, Set.mem_prod]
    simp only [Fin.isValue, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, Fin.succ_one_eq_two, Matrix.cons_val, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true]
    exact and_left_comm
  rw [this, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  ring

theorem integrable_of_bound' {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {φ : α → ℂ}
    (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) : Integrable φ μ :=
  integrable_of_bound hφ C hC

/-- A bounded measurable function on `ℤ_p ^ 3` integrates as `∫_y ∫_x ∫_z`. -/
theorem integral_haar_three {φ : (Fin 3 → ℤ_[p]) → ℂ} (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    ∫ x, φ x ∂IgusaCorner.haar p 3 = ∫ y, ∫ x, ∫ z, φ ![x, y, z] ∂haar1 p ∂haar1 p ∂haar1 p := by
  rw [← map_tri, measurableEmbedding_tri.integral_map]
  have hm : Measurable (φ ∘ tri) := hφ.comp continuous_tri.measurable
  rw [show (fun x => φ (tri x)) = φ ∘ tri from rfl, integral_prod _ (integrable_of_bound hm C fun q => hC _)]
  congr 1; funext y
  exact integral_prod (fun q => (φ ∘ tri) (y, q))
    (integrable_of_bound (hm.comp measurable_prodMk_left) C fun q => hC _)

/-- The points of `ℤ_p` other than `0` have full measure. -/
theorem ae_ne_zero : ∀ᵐ y ∂haar1 p, y ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
  apply le_antisymm _ (zero_le)
  have hle : ∀ e : ℕ, haar1 p {0} ≤ ((p : ENNReal)⁻¹) ^ e := by
    intro e
    rw [← ENNReal.inv_pow, ← haar1_cls e 0]
    apply measure_mono
    intro y hy
    rw [Set.mem_singleton_iff] at hy; subst hy; exact mem_cls_self e 0
  have hlt : (p : ENNReal)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]; exact_mod_cast (Fact.out : p.Prime).one_lt
  exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle

/-- `x ↦ u x` on `ℤ_p ^ r`. -/
noncomputable def smulPi (r : ℕ) (t : ℤ_[p]) (x : Fin r → ℤ_[p]) : Fin r → ℤ_[p] := fun i => t * x i

theorem continuous_smulPi (r : ℕ) (t : ℤ_[p]) : Continuous (smulPi r t) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

theorem measurableEmbedding_smulPi (r : ℕ) {t : ℤ_[p]} (ht : t ≠ 0) : MeasurableEmbedding (smulPi r t) := by
  apply ((continuous_smulPi r t).isClosedEmbedding _).measurableEmbedding
  intro a b h
  funext i
  exact mul_left_cancel₀ ht (congrFun h i)

theorem measurePreserving_smulPi (r : ℕ) (u : ℤ_[p]ˣ) :
    MeasurePreserving (smulPi r (u : ℤ_[p])) (IgusaCorner.haar p r) (IgusaCorner.haar p r) :=
  measurePreserving_pi (fun _ => haar1 p) (fun _ => haar1 p) (f := fun _ => mulUnit u)
    fun _ => ⟨(mulUnit u).continuous.measurable, map_mulUnit u⟩

/-- For `g` homogeneous of degree `d` and a unit `u`, `Z_g(ω) = ω(u) ^ d Z_g(ω)`. -/
theorem zeta_unit_mul {r d : ℕ} (g : MvPolynomial (Fin r) ℤ_[p])
    (hg : ∀ (t : ℤ_[p]) (x : Fin r → ℤ_[p]), eval (smulPi r t x) g = t ^ d * eval x g)
    (ω : MulChar (ZMod p) ℂ) (s : ℂ) (u : ℤ_[p]ˣ) :
    zeta p r g ω s = ω (PadicInt.toZMod (u : ℤ_[p])) ^ d * zeta p r g ω s := by
  have h := (measurePreserving_smulPi r u).integral_comp (measurableEmbedding_smulPi r u.ne_zero)
    (fun x => qc ω s (eval x g))
  simp only [hg, qc_mul, qc_pow_eq, qc_unit, integral_const_mul] at h
  rw [zeta_eq_integral_qc]
  exact h.symm

/-- For `g` homogeneous of degree `d ≥ 1` and `ω ^ d ≠ 1`, `Z_g(ω) = 0`. -/
theorem zeta_eq_zero_of_homogeneous {r d : ℕ} (hd : d ≠ 0) (g : MvPolynomial (Fin r) ℤ_[p])
    (hg : ∀ (t : ℤ_[p]) (x : Fin r → ℤ_[p]), eval (smulPi r t x) g = t ^ d * eval x g)
    (ω : MulChar (ZMod p) ℂ) (hω : ω ^ d ≠ 1) (s : ℂ) : zeta p r g ω s = 0 := by
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.1 hω
  have hne : PadicInt.toZMod (rep1 (a : ZMod p)) ≠ 0 := by rw [toZMod_rep1]; exact a.ne_zero
  obtain ⟨u, hu⟩ := isUnit_of_toZMod_ne_zero hne
  have h := zeta_unit_mul g hg ω s u
  rw [hu, toZMod_rep1, ← MulChar.pow_apply' ω hd] at h
  have h1 : (1 - (ω ^ d) (a : ZMod p)) * zeta p r g ω s = 0 := by linear_combination h
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm ha))

theorem pi_smul_const (r : ℕ) (c : ENNReal) (ν : Measure ℤ_[p]) [IsFiniteMeasure ν] (hc : c ≠ ⊤) :
    Measure.pi (fun _ : Fin r => c • ν) = c ^ r • Measure.pi (fun _ : Fin r => ν) := by
  have : IsFiniteMeasure (c • ν) := Measure.smul_finite ν hc
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_lt_one_iff_mem_cls (w : ℤ_[p]) : ‖w‖ < 1 ↔ w ∈ cls p 1 0 := by
  rw [mem_cls_zero_iff, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  norm_num

/-- `x ↦ p x` maps the Haar measure of `ℤ_p ^ r` to `p ^ r` times its restriction to `(p ℤ_p) ^ r`. -/
theorem map_pmul (r : ℕ) :
    (IgusaCorner.haar p r).map (fun x i => aff p 1 0 (x i)) =
      ((p : ENNReal) ^ r) • (IgusaCorner.haar p r).restrict {x : Fin r → ℤ_[p] | ∀ i, ‖x i‖ < 1} := by
  have hball : {x : Fin r → ℤ_[p] | ∀ i, ‖x i‖ < 1} = Set.univ.pi fun _ => cls p 1 0 := by
    ext x; simp only [norm_lt_one_iff_mem_cls, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
  change (Measure.pi fun _ => haar1 p).map _ = _ • (Measure.pi fun _ => haar1 p).restrict _
  rw [Measure.pi_map_pi (fun _ => (measurable_aff 1 0).aemeasurable), hball, Measure.restrict_pi_pi]
  simp_rw [map_aff, pow_one]
  exact pi_smul_const r _ _ (ENNReal.natCast_ne_top p)

theorem measurableEmbedding_pmul (r : ℕ) : MeasurableEmbedding (fun (x : Fin r → ℤ_[p]) i => aff p 1 0 (x i)) := by
  have hc : Continuous (fun (x : Fin r → ℤ_[p]) i => aff p 1 0 (x i)) :=
    continuous_pi fun i => (continuous_aff 1 0).comp (continuous_apply i)
  apply (hc.isClosedEmbedding _).measurableEmbedding
  intro a b h
  funext i
  exact (isClosedEmbedding_aff (p := p) 1 0).injective (congrFun h i)

/-- For `g` homogeneous of degree `d`, `Z_0 = p ^ (-r) T ^ d Z_g`. -/
theorem zeta0_eq_of_homogeneous {r d : ℕ} (g : MvPolynomial (Fin r) ℤ_[p])
    (hg : ∀ (t : ℤ_[p]) (x : Fin r → ℤ_[p]), eval (smulPi r t x) g = t ^ d * eval x g)
    (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    zeta0 p r g ω s = ((p : ℂ) ^ r)⁻¹ * ((p : ℂ) ^ (-s)) ^ d * zeta p r g ω s := by
  have h := (measurableEmbedding_pmul (p := p) r).integral_map (μ := IgusaCorner.haar p r)
    (fun x => qc ω s (eval x g))
  rw [map_pmul, integral_smul_measure] at h
  have hP : ∀ x : Fin r → ℤ_[p], (fun i => aff p 1 0 (x i)) = smulPi r (p : ℤ_[p]) x := by
    intro x; funext i; simp only [aff, pow_one, zero_add, smulPi]
  simp only [hP, hg, qc_mul, qc_pow_eq, qc_p, integral_const_mul] at h
  rw [zeta0_eq_integral_qc, zeta_eq_integral_qc]
  have hp0 := pow_ne_zero r (p_ne_zero_complex (p := p))
  rw [ENNReal.toReal_pow, ENNReal.toReal_natCast, Complex.real_smul] at h
  push_cast at h
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ hp0, h]

theorem eval_member (m : ℕ) (x : Fin 3 → ℤ_[p]) : eval x (member p m) = x 1 ^ (m - 1) * x 2 - x 0 ^ m := by
  simp only [member, Fin.isValue, map_sub, map_mul, map_pow, eval_X]

theorem eval_pencil (m k : ℕ) (c : Fin k → ℤ_[p]) (x : Fin 3 → ℤ_[p]) :
    eval x (pencil p m k c) = ∏ i, (eval x (member p m) + c i * x 1 ^ m) := by
  simp only [pencil, Fin.isValue, map_prod, map_add, map_mul, eval_C, map_pow, eval_X]

theorem eval_member_smul {m : ℕ} (hm : 1 ≤ m) (t : ℤ_[p]) (x : Fin 3 → ℤ_[p]) :
    eval (smulPi 3 t x) (member p m) = t ^ m * eval x (member p m) := by
  rw [eval_member, eval_member]
  simp only [smulPi]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem eval_pencil_smul {m k : ℕ} (hm : 1 ≤ m) (c : Fin k → ℤ_[p]) (t : ℤ_[p]) (x : Fin 3 → ℤ_[p]) :
    eval (smulPi 3 t x) (pencil p m k c) = t ^ (m * k) * eval x (pencil p m k c) := by
  rw [eval_pencil, eval_pencil, eval_member_smul hm]
  have h : ∀ i, t ^ m * eval x (member p m) + c i * smulPi 3 t x 1 ^ m =
      t ^ m * (eval x (member p m) + c i * x 1 ^ m) := by
    intro i; simp only [smulPi]; ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

end IgusaPencil
