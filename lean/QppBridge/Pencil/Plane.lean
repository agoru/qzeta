module

public import QppBridge.Pencil.Space

/-!
# The plane integrals, by self-similarity

For `m ≥ 1` and exponents `α`, `β` with `0 ≤ re α, re β`, the plane integral
`Q(α, β) = ∫_y W(α, y) |y| ^ β dy`, with `W(α, y) = ∫_{|x| ^ m ≤ |y| ^ (m - 1)} |x| ^ α dx`, is read on two parts of
the `y`-line. On `p ^ m ℤ_p`, `(x, y) ↦ (p ^ (m - 1) x, p ^ m y)` keeps the condition, so that part is
`p ^ (1 - 2m) (p ^ (-α)) ^ (m - 1) (p ^ (-β)) ^ m Q(α, β)` (`wedge_pm`). On the shells `|y| = p ^ (-b)`, `b < m`, the
condition is `|x| ≤ p ^ (-b)` (`cond_iff`), so `W` is `p ^ (-b) (p ^ (-α)) ^ b J(α)` there (`wedge_of_norm`). Hence
the closed form of `Q(α, β)` (`plane_eq`), a finite sum over the shells divided by one factor.
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime]

/-- `W(α, y) = ∫_{|x| ^ m ≤ |y| ^ (m - 1)} |x| ^ α dx`. -/
noncomputable def wedge (p m : ℕ) [Fact p.Prime] (α : ℂ) (y : ℤ_[p]) : ℂ :=
  ∫ x in {x : ℤ_[p] | ‖x‖ ^ m ≤ ‖y‖ ^ (m - 1)}, ((‖x‖ : ℝ) : ℂ) ^ α ∂haar1 p

/-- `Q(α, β) = ∫_y W(α, y) |y| ^ β dy`. -/
noncomputable def plane (p m : ℕ) [Fact p.Prime] (α β : ℂ) : ℂ :=
  ∫ y, wedge p m α y * ((‖y‖ : ℝ) : ℂ) ^ β ∂haar1 p

theorem measurableSet_cond (m : ℕ) (t : ℝ) : MeasurableSet {x : ℤ_[p] | ‖x‖ ^ m ≤ t} :=
  measurableSet_le (continuous_norm.pow m).measurable measurable_const

theorem wedge_eq_integral (m : ℕ) (α : ℂ) (y : ℤ_[p]) :
    wedge p m α y = ∫ x, ({x : ℤ_[p] | ‖x‖ ^ m ≤ ‖y‖ ^ (m - 1)}).indicator (fun x => ((‖x‖ : ℝ) : ℂ) ^ α) x
      ∂haar1 p := by
  rw [wedge, integral_indicator (measurableSet_cond m _)]

theorem stronglyMeasurable_wedge (m : ℕ) (α : ℂ) : StronglyMeasurable (wedge p m α) := by
  have hf : Measurable (Function.uncurry fun (y x : ℤ_[p]) =>
      ({x : ℤ_[p] | ‖x‖ ^ m ≤ ‖y‖ ^ (m - 1)}).indicator (fun x => ((‖x‖ : ℝ) : ℂ) ^ α) x) := by
    have hS : MeasurableSet {q : ℤ_[p] × ℤ_[p] | ‖q.2‖ ^ m ≤ ‖q.1‖ ^ (m - 1)} :=
      measurableSet_le ((continuous_norm.comp continuous_snd).pow m).measurable
        ((continuous_norm.comp continuous_fst).pow (m - 1)).measurable
    have : (Function.uncurry fun (y x : ℤ_[p]) =>
        ({x : ℤ_[p] | ‖x‖ ^ m ≤ ‖y‖ ^ (m - 1)}).indicator (fun x => ((‖x‖ : ℝ) : ℂ) ^ α) x) =
        ({q : ℤ_[p] × ℤ_[p] | ‖q.2‖ ^ m ≤ ‖q.1‖ ^ (m - 1)}).indicator (fun q => ((‖q.2‖ : ℝ) : ℂ) ^ α) := by
      funext q; rfl
    rw [this]
    exact ((measurable_norm_cpow α).comp measurable_snd).indicator hS
  have h := hf.stronglyMeasurable.integral_prod_right (ν := haar1 p)
  convert h using 1
  funext y; exact wedge_eq_integral m α y

theorem norm_wedge_le_one (m : ℕ) {α : ℂ} (hα : 0 ≤ α.re) (y : ℤ_[p]) : ‖wedge p m α y‖ ≤ 1 := by
  rw [wedge_eq_integral]
  have h := norm_integral_le_of_norm_le_const (μ := haar1 p) (C := 1)
    (f := ({x : ℤ_[p] | ‖x‖ ^ m ≤ ‖y‖ ^ (m - 1)}).indicator (fun x : ℤ_[p] => ((‖x‖ : ℝ) : ℂ) ^ α))
    (Filter.Eventually.of_forall fun x => (norm_indicator_le_norm_self _ x).trans (norm_norm_cpow_le_one hα x))
  rw [probReal_univ, mul_one] at h; exact h

theorem integrable_plane (m : ℕ) {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) :
    Integrable (fun y : ℤ_[p] => wedge p m α y * ((‖y‖ : ℝ) : ℂ) ^ β) (haar1 p) := by
  refine Integrable.of_bound ((stronglyMeasurable_wedge m α).aestronglyMeasurable.mul
    (measurable_norm_cpow β).aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  calc ‖wedge p m α y‖ * ‖((‖y‖ : ℝ) : ℂ) ^ β‖ ≤ 1 * 1 :=
        mul_le_mul (norm_wedge_le_one m hα y) (norm_norm_cpow_le_one hβ y) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_p_pow_mul (e : ℕ) (w : ℤ_[p]) : ‖(p : ℤ_[p]) ^ e * w‖ = (p : ℝ) ^ (-(e : ℤ)) * ‖w‖ := by
  rw [norm_mul, PadicInt.norm_p_pow]

omit [Fact p.Prime] in
theorem zpow_neg_pow (a b : ℕ) : ((p : ℝ) ^ (-(a : ℤ))) ^ b = (p : ℝ) ^ (-((a * b : ℕ) : ℤ)) := by
  rw [← zpow_natCast, ← zpow_mul]; push_cast; ring_nf

/-- The condition is kept by `(x, y) ↦ (p ^ (m - 1) x, p ^ m y)`. -/
theorem cond_scale (n : ℕ) (x z : ℤ_[p]) :
    ‖(p : ℤ_[p]) ^ n * x‖ ^ (n + 1) ≤ ‖(p : ℤ_[p]) ^ (n + 1) * z‖ ^ n ↔ ‖x‖ ^ (n + 1) ≤ ‖z‖ ^ n := by
  rw [norm_p_pow_mul, norm_p_pow_mul, mul_pow, mul_pow, zpow_neg_pow, zpow_neg_pow, mul_comm n (n + 1)]
  exact mul_le_mul_iff_right₀ (zpow_pos p_pos_real _)

/-- On the shell `|y| = p ^ (-b)`, `b ≤ m - 1`, the condition is `|x| ≤ p ^ (-b)`. -/
theorem cond_iff {n b : ℕ} (hb : b ≤ n) (x : ℤ_[p]) :
    ‖x‖ ^ (n + 1) ≤ ((p : ℝ) ^ (-(b : ℤ))) ^ n ↔ ‖x‖ ≤ (p : ℝ) ^ (-(b : ℤ)) := by
  have hq := one_lt_p_real (p := p)
  constructor
  · intro h
    by_contra hx
    have h1 : (p : ℝ) ^ (-(b : ℤ) + 1) ≤ ‖x‖ := by
      rw [← not_lt, ← PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]; exact hx
    have h2 : ((p : ℝ) ^ (-(b : ℤ) + 1)) ^ (n + 1) ≤ ‖x‖ ^ (n + 1) :=
      pow_le_pow_left₀ (zpow_pos p_pos_real _).le h1 _
    rw [← zpow_natCast, ← zpow_mul] at h2
    rw [zpow_neg_pow] at h
    have h3 : (p : ℝ) ^ (-((b * n : ℕ) : ℤ)) < (p : ℝ) ^ ((-(b : ℤ) + 1) * ((n + 1 : ℕ) : ℤ)) := by
      apply zpow_lt_zpow_right₀ hq
      rw [← sub_pos, show ((-(b : ℤ) + 1) * ((n + 1 : ℕ) : ℤ)) - -((b * n : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - b by push_cast; ring, sub_pos]
      exact Int.ofNat_lt.mpr (Nat.lt_succ_of_le hb)
    exact absurd (h3.trans_le h2) (not_lt.mpr h)
  · intro h
    have h1 : ‖x‖ ^ (n + 1) ≤ ((p : ℝ) ^ (-(b : ℤ))) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h _
    refine h1.trans ?_
    rw [zpow_neg_pow, zpow_neg_pow]
    apply zpow_le_zpow_right₀ hq.le
    exact neg_le_neg (Int.ofNat_le.mpr (Nat.mul_le_mul_left b (Nat.le_succ n)))

/-- `W(α, p ^ m z) = p ^ (-(m - 1)) (p ^ (-α)) ^ (m - 1) W(α, z)`. -/
theorem wedge_pm (n : ℕ) (α : ℂ) (z : ℤ_[p]) :
    wedge p (n + 1) α ((p : ℤ_[p]) ^ (n + 1) * z) = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ (-α)) ^ n * wedge p (n + 1) α z := by
  set S' := {x : ℤ_[p] | ‖x‖ ^ (n + 1) ≤ ‖(p : ℤ_[p]) ^ (n + 1) * z‖ ^ (n + 1 - 1)}
  have hsub : S' ⊆ cls p n 0 := by
    intro x hx
    simp only [S', Set.mem_ofPred_eq, Nat.add_sub_cancel] at hx
    rw [mem_cls_zero_iff]
    rw [norm_p_pow_mul, mul_pow, zpow_neg_pow, mul_comm (n + 1) n, ← zpow_neg_pow] at hx
    have h1 : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one z)
    have h2 : ‖x‖ ^ (n + 1) ≤ ((p : ℝ) ^ (-(n : ℤ))) ^ (n + 1) :=
      hx.trans (mul_le_of_le_one_right (pow_nonneg (zpow_pos p_pos_real _).le _) h1)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (zpow_pos p_pos_real _).le (Nat.succ_ne_zero n)).1 h2
  have hS' : MeasurableSet S' := measurableSet_cond _ _
  have h1 : wedge p (n + 1) α ((p : ℤ_[p]) ^ (n + 1) * z) =
      ∫ x in cls p n 0, S'.indicator (fun x => ((‖x‖ : ℝ) : ℂ) ^ α) x ∂haar1 p := by
    rw [setIntegral_indicator hS', Set.inter_eq_right.2 hsub]; rfl
  rw [h1, setIntegral_cls, wedge_eq_integral, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1; funext x
  simp only [zero_add, Set.indicator, S', Set.mem_ofPred_eq, Nat.add_sub_cancel]
  split_ifs with h1 h2 h2
  · rw [norm_p_pow_mul_cpow]
  · exact absurd ((cond_scale n x z).1 h1) h2
  · exact absurd ((cond_scale n x z).2 h2) h1
  · rw [mul_zero]

omit [Fact p.Prime] in
theorem pow_neg_one_le {e : ℕ} {r : ℝ} (hr : r = (p : ℝ) ^ (-(e : ℤ))) : ((r : ℝ) : ℂ) = (((p : ℂ) ^ e)⁻¹) := by
  rw [hr]; push_cast; rw [zpow_neg, zpow_natCast]

/-- On the shell `|y| = p ^ (-b)`, `b ≤ m - 1`: `W(α, y) = p ^ (-b) (p ^ (-α)) ^ b J(α)`. -/
theorem wedge_of_norm {n b : ℕ} (hb : b ≤ n) (α : ℂ) {y : ℤ_[p]} (hy : ‖y‖ = (p : ℝ) ^ (-(b : ℤ))) :
    wedge p (n + 1) α y = ((p : ℂ) ^ b)⁻¹ * ((p : ℂ) ^ (-α)) ^ b * intNorm p α := by
  have hset : {x : ℤ_[p] | ‖x‖ ^ (n + 1) ≤ ‖y‖ ^ (n + 1 - 1)} = cls p b 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel, hy, mem_cls_zero_iff]
    exact cond_iff hb x
  rw [wedge, hset, setIntegral_cls]
  simp only [zero_add, norm_p_pow_mul_cpow, integral_const_mul]
  rw [mul_assoc]; rfl

/-- The shell `|y| = p ^ (-b)`. -/
def shell (p : ℕ) [Fact p.Prime] (b : ℕ) : Set ℤ_[p] := cls p b 0 \ cls p (b + 1) 0

theorem mem_shell_iff (b : ℕ) (y : ℤ_[p]) : y ∈ shell p b ↔ ‖y‖ = (p : ℝ) ^ (-(b : ℤ)) := by
  rw [shell, Set.mem_sdiff, mem_cls_zero_iff, mem_cls_zero_iff, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one y
    (-((b + 1 : ℕ) : ℤ))]
  rw [show -((b + 1 : ℕ) : ℤ) + 1 = -(b : ℤ) by push_cast; ring, not_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · intro h; exact ⟨h.le, h.ge⟩

theorem measurableSet_shell (b : ℕ) : MeasurableSet (shell p b) :=
  (measurableSet_cls b 0).diff (measurableSet_cls (b + 1) 0)

theorem setIntegral_shell_const (b : ℕ) (a : ℂ) :
    ∫ _ in shell p b, a ∂haar1 p = (((p : ℂ) ^ b)⁻¹ - ((p : ℂ) ^ (b + 1))⁻¹) * a := by
  have hsub : cls p (b + 1) 0 ⊆ cls p b 0 := by
    intro y hy
    rw [mem_cls_zero_iff] at hy ⊢
    exact hy.trans (zpow_le_zpow_right₀ one_lt_p_real.le (neg_le_neg (Int.ofNat_le.mpr (Nat.le_succ b))))
  rw [shell, setIntegral_sdiff (measurableSet_cls _ _) (integrable_const a).integrableOn hsub,
    setIntegral_cls_const, setIntegral_cls_const]
  ring

theorem compl_cls_eq (m : ℕ) : (cls p m 0)ᶜ = ⋃ b : Fin m, shell p b := by
  ext y
  simp only [Set.mem_compl_iff, mem_cls_zero_iff, Set.mem_iUnion, mem_shell_iff, not_le]
  constructor
  · intro h
    have hy : y ≠ 0 := by
      rintro rfl; rw [norm_zero] at h; exact (lt_irrefl _ (h.trans_le' (zpow_pos p_pos_real _).le))
    rw [PadicInt.norm_eq_zpow_neg_valuation hy] at h ⊢
    have hv : y.valuation < m := by
      by_contra hv
      push Not at hv
      exact absurd h (not_lt.2 (zpow_le_zpow_right₀ one_lt_p_real.le (neg_le_neg (Int.ofNat_le.mpr hv))))
    exact ⟨⟨y.valuation, hv⟩, rfl⟩
  · rintro ⟨b, hb⟩
    rw [hb]
    exact zpow_lt_zpow_right₀ one_lt_p_real (neg_lt_neg (Int.ofNat_lt.mpr b.isLt))

theorem shell_disjoint {m : ℕ} : Pairwise (Function.onFun Disjoint fun b : Fin m => shell p (b : ℕ)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro y hi hj
  rw [mem_shell_iff] at hi hj
  have h := zpow_right_injective₀ p_pos_real one_lt_p_real.ne' (hi.symm.trans hj)
  exact hij (Fin.ext (Int.ofNat_inj.mp (neg_inj.mp h)))

/-- `Q(α, β) = p ^ (-m) p ^ (-(m - 1)) (p ^ (-α)) ^ (m - 1) (p ^ (-β)) ^ m Q(α, β)` plus the shells `b < m`. -/
theorem plane_cut (n : ℕ) {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) :
    plane p (n + 1) α β = ((p : ℂ) ^ (n + 1))⁻¹ * (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ (-α)) ^ n *
        ((p : ℂ) ^ (-β)) ^ (n + 1)) * plane p (n + 1) α β +
      ∑ b ∈ Finset.range (n + 1), (((p : ℂ) ^ b)⁻¹ - ((p : ℂ) ^ (b + 1))⁻¹) *
        (((p : ℂ) ^ b)⁻¹ * ((p : ℂ) ^ (-α)) ^ b * intNorm p α * ((p : ℂ) ^ (-β)) ^ b) := by
  have hint := integrable_plane (p := p) (n + 1) hα hβ
  conv_lhs => rw [plane, ← integral_add_compl (measurableSet_cls (n + 1) 0) hint]
  congr 1
  · rw [setIntegral_cls]
    simp only [zero_add, wedge_pm, norm_p_pow_mul_cpow]
    rw [plane, ← integral_const_mul, ← integral_const_mul]
    congr 1; funext z; ring
  · rw [compl_cls_eq, integral_iUnion_fintype (fun b => measurableSet_shell _) shell_disjoint
      (fun b => hint.integrableOn), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : (b : ℕ) ≤ n := Nat.le_of_lt_succ b.isLt
    rw [setIntegral_congr_fun (measurableSet_shell _) (g := fun _ => ((p : ℂ) ^ (b : ℕ))⁻¹ *
      ((p : ℂ) ^ (-α)) ^ (b : ℕ) * intNorm p α * ((p : ℂ) ^ (-β)) ^ (b : ℕ)), setIntegral_shell_const]
    intro y hy
    rw [mem_shell_iff] at hy
    beta_reduce
    rw [wedge_of_norm hb α hy, cpow_of_norm_eq β b hy]

/-- The closed form of `Q(α, β)`. -/
theorem plane_eq (n : ℕ) {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) :
    plane p (n + 1) α β = (1 - 1 / (p : ℂ)) * intNorm p α *
      (∑ b ∈ Finset.range (n + 1), ((p : ℂ) ^ (-α) * (p : ℂ) ^ (-β) / (p : ℂ) ^ 2) ^ b) /
      (1 - ((p : ℂ) ^ (-α)) ^ n * ((p : ℂ) ^ (-β)) ^ (n + 1) / (p : ℂ) ^ (2 * n + 1)) := by
  have hp0 := p_ne_zero_complex (p := p)
  have hnorm : ∀ {γ : ℂ}, 0 ≤ γ.re → ‖(p : ℂ) ^ (-γ)‖ ≤ 1 := by
    intro γ hγ
    rw [Complex.norm_natCast_cpow_of_pos (Fact.out : p.Prime).pos, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_p_real.le (neg_nonpos.mpr hγ)
  have hden : 1 - ((p : ℂ) ^ (-α)) ^ n * ((p : ℂ) ^ (-β)) ^ (n + 1) / (p : ℂ) ^ (2 * n + 1) ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast]
    have h1 : ‖(p : ℂ) ^ (-α)‖ ^ n * ‖(p : ℂ) ^ (-β)‖ ^ (n + 1) ≤ 1 := by
      have ha := pow_le_one₀ (n := n) (norm_nonneg _) (hnorm hα)
      have hb := pow_le_one₀ (n := n + 1) (norm_nonneg _) (hnorm hβ)
      calc ‖(p : ℂ) ^ (-α)‖ ^ n * ‖(p : ℂ) ^ (-β)‖ ^ (n + 1) ≤ 1 * 1 :=
            mul_le_mul ha hb (pow_nonneg (norm_nonneg _) _) zero_le_one
        _ = 1 := one_mul 1
    rw [div_lt_one (pow_pos p_pos_real _)]
    exact h1.trans_lt (one_lt_pow₀ one_lt_p_real (Nat.succ_ne_zero _))
  rw [eq_div_iff hden]
  have h := plane_cut (p := p) n hα hβ
  have hsum : ∑ b ∈ Finset.range (n + 1), (((p : ℂ) ^ b)⁻¹ - ((p : ℂ) ^ (b + 1))⁻¹) *
        (((p : ℂ) ^ b)⁻¹ * ((p : ℂ) ^ (-α)) ^ b * intNorm p α * ((p : ℂ) ^ (-β)) ^ b) =
      (1 - 1 / (p : ℂ)) * intNorm p α *
        ∑ b ∈ Finset.range (n + 1), ((p : ℂ) ^ (-α) * (p : ℂ) ^ (-β) / (p : ℂ) ^ 2) ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsum] at h
  have hcoef : ((p : ℂ) ^ (n + 1))⁻¹ * (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ (-α)) ^ n * ((p : ℂ) ^ (-β)) ^ (n + 1)) =
      ((p : ℂ) ^ (-α)) ^ n * ((p : ℂ) ^ (-β)) ^ (n + 1) / (p : ℂ) ^ (2 * n + 1) := by
    ring
  rw [hcoef] at h
  linear_combination h

end IgusaPencil
