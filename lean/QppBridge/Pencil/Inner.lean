module

public import QppBridge.Pencil.Plane

/-!
# The cut by the order of `y`

Write `m = a + 1` and `G = y ^ a z - x ^ m`. For fixed `x` and `y = u p ^ v ≠ 0`, `z ↦ G` is affine onto the class of
`-x ^ m` modulo `p ^ (a v)`, with `|dz| = p ^ (a v) |dG|` (`integral_z`).

For `G` alone (`integral_z_member`): where `|x| ^ m ≤ |y| ^ a` the class is `p ^ (a v) ℤ_p` and gives
`|y| ^ (a s) I(χ, s)`; elsewhere `G` has the angular component and the norm of `-x ^ m` on the whole class. With
`χ ^ m = 1`, the integral over `x` reads `W` twice, and that over `y` gives
`Z_G(χ) = I(χ, s) Q(0, a s) + χ(-1) (J(m s) - Q(m s, 0))` (`zeta_member_eq`).

For the pencil (`integral_z_pencil`): where `|G| > |y| ^ m`, each factor `G + c_i y ^ m` has the angular component and
the norm of `G`, so `f` and `G ^ k` give the same integrand; the rest, `G = y ^ m v`, meets the class only where
`|x| ^ m ≤ |y| ^ a`, and there gives `|y| ^ (1 + m k s) (Z_η - Z_{v^k})` when `ω ^ (m k) = 1`. So
`Z_f(ω)(s) - Z_G(ω ^ k)(k s) = Q(0, 1 + m k s) (Z_η(ω) - Z_{v^k}(ω))` (`zeta_pencil_sub`).
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime]

/-- `∫ φ(y ^ a z - x ^ m) dz = p ^ (a v) ∫_{-x ^ m + p ^ (a v) ℤ_p} φ`, for `y ≠ 0` of order `v`. -/
theorem integral_z (a m : ℕ) {y : ℤ_[p]} (hy : y ≠ 0) (x : ℤ_[p]) (φ : ℤ_[p] → ℂ) :
    ∫ z, φ (y ^ a * z - x ^ m) ∂haar1 p =
      (p : ℂ) ^ (a * y.valuation) * ∫ w in cls p (a * y.valuation) (-x ^ m), φ w ∂haar1 p := by
  obtain ⟨u, hu⟩ := exists_unit_mul_pow hy
  rw [← integral_unit_aff (u ^ a) (a * y.valuation) (-x ^ m) φ]
  congr 1; funext z; congr 1
  conv_lhs => rw [hu]
  rw [Units.val_pow_eq_pow_val, mul_pow, ← pow_mul, mul_comm y.valuation a]; ring

theorem norm_y_pow {y : ℤ_[p]} (hy : y ≠ 0) (a : ℕ) :
    ‖y‖ ^ a = (p : ℝ) ^ (-((a * y.valuation : ℕ) : ℤ)) := by
  rw [PadicInt.norm_eq_zpow_neg_valuation hy, zpow_neg_pow, mul_comm]

theorem cond_iff_mem {a m : ℕ} {y : ℤ_[p]} (hy : y ≠ 0) (x : ℤ_[p]) :
    ‖x‖ ^ m ≤ ‖y‖ ^ a ↔ -x ^ m ∈ cls p (a * y.valuation) 0 := by
  rw [mem_cls_zero_iff, norm_neg, norm_pow, norm_y_pow hy]

theorem norm_far_of_not_cond {a m : ℕ} {y : ℤ_[p]} (hy : y ≠ 0) {x : ℤ_[p]} (hc : ¬‖x‖ ^ m ≤ ‖y‖ ^ a)
    {w : ℤ_[p]} (hw : w ∈ cls p (a * y.valuation) (-x ^ m)) :
    ‖w - -x ^ m‖ < ‖-x ^ m‖ := by
  rw [mem_cls_iff] at hw
  rw [cond_iff_mem hy, mem_cls_zero_iff, not_le] at hc
  exact hw.trans_lt hc

theorem cpow_norm_eq_T {y : ℤ_[p]} (hy : y ≠ 0) (a : ℕ) (s : ℂ) :
    ((‖y‖ : ℝ) : ℂ) ^ ((a : ℂ) * s) = ((p : ℂ) ^ (-s)) ^ (a * y.valuation) := by
  rw [cpow_of_norm_eq _ y.valuation (PadicInt.norm_eq_zpow_neg_valuation hy), neg_mul_eq_mul_neg,
    Complex.cpow_nat_mul, ← pow_mul]

/-- The `z`-integral of `G` alone. -/
theorem integral_z_member (a : ℕ) (χ : MulChar (ZMod p) ℂ) (s : ℂ) {y : ℤ_[p]} (hy : y ≠ 0) (x : ℤ_[p]) :
    ∫ z, qc χ s (y ^ a * z - x ^ (a + 1)) ∂haar1 p =
      if ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a then ((‖y‖ : ℝ) : ℂ) ^ ((a : ℂ) * s) * intQc χ s
      else qc χ s (-x ^ (a + 1)) := by
  rw [integral_z a (a + 1) hy x]
  have hp0 := pow_ne_zero (a * y.valuation) (p_ne_zero_complex (p := p))
  split_ifs with hc
  · rw [cls_eq_of_mem ((cond_iff_mem hy x).1 hc), setIntegral_cls]
    simp only [zero_add, qc_mul, qc_p_pow, integral_const_mul]
    rw [cpow_norm_eq_T hy]
    field_simp
    rfl
  · rw [setIntegral_congr_fun (measurableSet_cls _ _) (g := fun _ => qc χ s (-x ^ (a + 1))), setIntegral_cls_const]
    · field_simp
    · intro w hw
      have h := qc_add_of_norm_lt χ s (norm_far_of_not_cond hy hc hw)
      rw [add_sub_cancel] at h
      exact h

theorem qc_one_char {s : ℂ} (hs : s ≠ 0) (x : ℤ_[p]) : qc 1 s x = ((‖x‖ : ℝ) : ℂ) ^ s := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [qc_zero, norm_zero, Complex.ofReal_zero, Complex.zero_cpow hs]
  · rw [qc, MulChar.one_apply (isUnit_ac hx), one_mul]

/-- `qc(-x ^ m) = χ(-1) |x| ^ (m s)` for `χ ^ m = 1`. -/
theorem qc_neg_pow (χ : MulChar (ZMod p) ℂ) {m : ℕ} (hm : m ≠ 0) (hχ : χ ^ m = 1) {s : ℂ} (hs : s ≠ 0)
    (x : ℤ_[p]) : qc χ s (-x ^ m) = χ (-1) * ((‖x‖ : ℝ) : ℂ) ^ ((m : ℂ) * s) := by
  rw [show -x ^ m = ((-1 : ℤ_[p]ˣ) : ℤ_[p]) * x ^ m by simp only [Units.val_neg, Units.val_one, neg_mul, one_mul], qc_mul, qc_unit, qc_pow_eq, qc_pow χ s hm, hχ,
    qc_one_char (mul_ne_zero (by exact_mod_cast hm) hs)]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]

theorem measurable_qc_member (χ : MulChar (ZMod p) ℂ) (s : ℂ) (m : ℕ) :
    Measurable fun x : Fin 3 → ℤ_[p] => qc χ s (eval x (member p m)) :=
  (measurable_qc χ s).comp (MvPolynomial.continuous_eval _).measurable

theorem wedge_eq (a : ℕ) (α : ℂ) (y : ℤ_[p]) :
    wedge p (a + 1) α y = ∫ x in {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a}, ((‖x‖ : ℝ) : ℂ) ^ α ∂haar1 p := by
  simp only [wedge, add_tsub_cancel_right]

theorem wedge_zero (a : ℕ) (y : ℤ_[p]) :
    wedge p (a + 1) 0 y = ∫ _ in {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a}, (1 : ℂ) ∂haar1 p := by
  rw [wedge_eq]; simp only [Complex.cpow_zero, integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter, Complex.real_smul, mul_one]

/-- With `χ ^ m = 1`: `Z_G(χ) = I(χ, s) Q(0, a s) + χ(-1) (J(m s) - Q(m s, 0))`. -/
theorem zeta_member_eq (a : ℕ) (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ (a + 1) = 1) {s : ℂ} (hs : 0 < s.re) :
    zeta p 3 (member p (a + 1)) χ s =
      intQc χ s * plane p (a + 1) 0 ((a : ℂ) * s) +
        χ (-1) * (intNorm p (((a + 1 : ℕ) : ℂ) * s) - plane p (a + 1) (((a + 1 : ℕ) : ℂ) * s) 0) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have hre : ∀ n : ℕ, 0 ≤ ((n : ℂ) * s).re := fun n => by
    rw [show ((n : ℂ) * s).re = n * s.re by simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]]; exact mul_nonneg (Nat.cast_nonneg n) hs.le
  rw [zeta_eq_integral_qc, integral_haar_three (measurable_qc_member χ s _) 1
    (fun x => norm_qc_le_one χ hs.le _)]
  simp only [eval_member, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Nat.add_sub_cancel]
  have hJ : Integrable (fun x : ℤ_[p] => ((‖x‖ : ℝ) : ℂ) ^ (((a + 1 : ℕ) : ℂ) * s)) (haar1 p) :=
    integrable_norm_cpow (hre _)
  have hinner : ∀ y : ℤ_[p], y ≠ 0 → ∫ x, ∫ z, qc χ s (y ^ a * z - x ^ (a + 1)) ∂haar1 p ∂haar1 p =
      intQc χ s * (wedge p (a + 1) 0 y * ((‖y‖ : ℝ) : ℂ) ^ ((a : ℂ) * s)) +
        χ (-1) * (intNorm p (((a + 1 : ℕ) : ℂ) * s) - wedge p (a + 1) (((a + 1 : ℕ) : ℂ) * s) y) := by
    intro y hy
    simp_rw [integral_z_member a χ s hy]
    have hS : MeasurableSet {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a} := measurableSet_cond _ _
    have hsplit : ∀ x : ℤ_[p], (if ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a then ((‖y‖ : ℝ) : ℂ) ^ ((a : ℂ) * s) * intQc χ s
        else qc χ s (-x ^ (a + 1))) =
        {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a}.indicator
            (fun _ => ((‖y‖ : ℝ) : ℂ) ^ ((a : ℂ) * s) * intQc χ s) x +
          χ (-1) * (((‖x‖ : ℝ) : ℂ) ^ (((a + 1 : ℕ) : ℂ) * s) -
            {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a}.indicator
              (fun x => ((‖x‖ : ℝ) : ℂ) ^ (((a + 1 : ℕ) : ℂ) * s)) x) := by
      intro x
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs
      · ring
      · rw [qc_neg_pow χ (Nat.succ_ne_zero a) hχ hs0]; ring
    simp_rw [hsplit]
    have hA : Integrable (fun x => {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a}.indicator
        (fun _ => ((‖y‖ : ℝ) : ℂ) ^ ((a : ℂ) * s) * intQc χ s) x) (haar1 p) :=
      (integrable_const _).indicator hS
    have hB : Integrable (fun x : ℤ_[p] => χ (-1) * (((‖x‖ : ℝ) : ℂ) ^ (((a + 1 : ℕ) : ℂ) * s) -
        {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a}.indicator
          (fun x => ((‖x‖ : ℝ) : ℂ) ^ (((a + 1 : ℕ) : ℂ) * s)) x)) (haar1 p) :=
      (hJ.sub (hJ.indicator hS)).const_mul _
    rw [integral_add hA hB, integral_const_mul, integral_sub hJ (hJ.indicator hS),
      integral_indicator hS, integral_indicator hS, wedge_zero, wedge_eq, setIntegral_const,
      setIntegral_const, intNorm]
    simp only [Complex.real_smul, mul_one]
    ring
  rw [integral_congr_ae (ae_ne_zero.mono fun y hy => hinner y hy)]
  have hQ1 := integrable_plane (p := p) (a + 1) (α := 0) (β := (a : ℂ) * s) (by simp only [Complex.zero_re, Std.le_refl]) (hre a)
  have hQ2 := integrable_plane (p := p) (a + 1) (α := ((a + 1 : ℕ) : ℂ) * s) (β := 0) (hre _) (by simp only [Complex.zero_re, Std.le_refl])
  simp only [Complex.cpow_zero, mul_one] at hQ2
  have hQ1' : Integrable (fun y : ℤ_[p] =>
      intQc χ s * (wedge p (a + 1) 0 y * ((‖y‖ : ℝ) : ℂ) ^ ((a : ℂ) * s))) (haar1 p) := hQ1.const_mul _
  have hQ2' : Integrable (fun y : ℤ_[p] =>
      χ (-1) * (intNorm p (((a + 1 : ℕ) : ℂ) * s) - wedge p (a + 1) (((a + 1 : ℕ) : ℂ) * s) y)) (haar1 p) :=
    ((integrable_const _).sub hQ2).const_mul _
  rw [integral_add hQ1' hQ2', integral_const_mul, integral_const_mul, integral_sub (integrable_const _) hQ2,
    integral_const, probReal_univ, one_smul, plane, plane]
  simp only [Complex.cpow_zero, mul_one]

/-- `D(w) = qc(∏ (w + c_i y ^ m)) - qc(w ^ k)`. -/
noncomputable def dfun (ω : MulChar (ZMod p) ℂ) (s : ℂ) {k : ℕ} (c : Fin k → ℤ_[p]) (m : ℕ) (y w : ℤ_[p]) : ℂ :=
  qc ω s (∏ i, (w + c i * y ^ m)) - qc ω s (w ^ k)

theorem dfun_far (ω : MulChar (ZMod p) ℂ) (s : ℂ) {k : ℕ} (c : Fin k → ℤ_[p]) (m : ℕ) {y w : ℤ_[p]}
    (h : ‖y ^ m‖ < ‖w‖) : dfun ω s c m y w = 0 := by
  rw [dfun, qc_prod, qc_pow_eq, sub_eq_zero]
  have : ∀ i, qc ω s (w + c i * y ^ m) = qc ω s w := by
    intro i
    apply qc_add_of_norm_lt
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) h
  simp_rw [this]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem qc_pow_of_char {ω : MulChar (ZMod p) ℂ} {d : ℕ} (hd : d ≠ 0) (hω : ω ^ d = 1) (s : ℂ) {y : ℤ_[p]}
    (hy : y ≠ 0) : qc ω s y ^ d = ((‖y‖ : ℝ) : ℂ) ^ ((d : ℂ) * s) := by
  rw [qc_pow ω s hd, hω, qc, MulChar.one_apply (isUnit_ac hy), one_mul]

theorem dfun_near {ω : MulChar (ZMod p) ℂ} (s : ℂ) {k : ℕ} (c : Fin k → ℤ_[p]) {m : ℕ} (hmk : m * k ≠ 0)
    (hω : ω ^ (m * k) = 1) {y : ℤ_[p]} (hy : y ≠ 0) (v : ℤ_[p]) :
    dfun ω s c m y (y ^ m * v) = ((‖y‖ : ℝ) : ℂ) ^ (((m * k : ℕ) : ℂ) * s) *
      (qc ω s (∏ i, (v + c i)) - qc ω s (v ^ k)) := by
  have h1 : ∏ i, (y ^ m * v + c i * y ^ m) = y ^ (m * k) * ∏ i, (v + c i) := by
    rw [show (fun i => y ^ m * v + c i * y ^ m) = fun i => y ^ m * (v + c i) by funext i; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  have h2 : (y ^ m * v) ^ k = y ^ (m * k) * v ^ k := by rw [mul_pow, pow_mul]
  rw [dfun, h1, h2, qc_mul, qc_mul, qc_pow_eq, qc_pow_of_char hmk hω s hy]
  ring

theorem norm_y_pow' {y : ℤ_[p]} (hy : y ≠ 0) (a : ℕ) :
    ‖y ^ a‖ = (p : ℝ) ^ (-((a * y.valuation : ℕ) : ℤ)) := by
  rw [norm_pow, norm_y_pow hy]

/-- The `z`-integral of the difference for the pencil. -/
theorem integral_z_pencil {ω : MulChar (ZMod p) ℂ} {s : ℂ} (hs : 0 ≤ s.re) {k : ℕ} (c : Fin k → ℤ_[p]) (a : ℕ)
    (hmk : (a + 1) * k ≠ 0) (hω : ω ^ ((a + 1) * k) = 1) {y : ℤ_[p]} (hy : y ≠ 0) (x : ℤ_[p]) :
    ∫ z, dfun ω s c (a + 1) y (y ^ a * z - x ^ (a + 1)) ∂haar1 p =
      if ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a then ((‖y‖ : ℝ) : ℂ) ^ (1 + (((a + 1) * k : ℕ) : ℂ) * s) *
        ((∫ v, qc ω s (∏ i, (v + c i)) ∂haar1 p) - ∫ v, qc ω s (v ^ k) ∂haar1 p)
      else 0 := by
  rw [integral_z a (a + 1) hy x]
  set v := y.valuation
  have hle : a * v ≤ (a + 1) * v := Nat.mul_le_mul_right v (Nat.le_succ a)
  have hfar : ∀ w, w ∉ cls p ((a + 1) * v) 0 → dfun ω s c (a + 1) y w = 0 := by
    intro w hw
    apply dfun_far
    rw [norm_y_pow' hy]
    rw [mem_cls_zero_iff, not_le] at hw
    exact hw
  split_ifs with hc
  · rw [cls_eq_of_mem ((cond_iff_mem hy x).1 hc)]
    have hind : dfun ω s c (a + 1) y = (cls p ((a + 1) * v) 0).indicator (dfun ω s c (a + 1) y) := by
      funext w
      by_cases hw : w ∈ cls p ((a + 1) * v) 0
      · rw [Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw, hfar w hw]
    have hsub : cls p ((a + 1) * v) 0 ⊆ cls p (a * v) 0 := by
      intro w hw
      rw [mem_cls_zero_iff] at hw ⊢
      exact hw.trans (zpow_le_zpow_right₀ one_lt_p_real.le (neg_le_neg (by exact_mod_cast hle)))
    rw [hind, setIntegral_indicator (measurableSet_cls _ _), Set.inter_eq_right.2 hsub]
    obtain ⟨u, hu⟩ := exists_unit_mul_pow hy
    have hsubst := integral_unit_aff (u ^ (a + 1)) ((a + 1) * v) 0 (dfun ω s c (a + 1) y)
    have hym : ∀ w : ℤ_[p], ((u ^ (a + 1) : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ ((a + 1) * v) * w + 0 = y ^ (a + 1) * w := by
      intro w
      conv_rhs => rw [hu]
      rw [Units.val_pow_eq_pow_val, add_zero, mul_pow, ← pow_mul, mul_comm v (a + 1)]
    simp_rw [hym] at hsubst
    have hp1 := pow_ne_zero ((a + 1) * v) (p_ne_zero_complex (p := p))
    have hcls : ∫ w in cls p ((a + 1) * v) 0, dfun ω s c (a + 1) y w ∂haar1 p =
        ((p : ℂ) ^ ((a + 1) * v))⁻¹ * ∫ w, dfun ω s c (a + 1) y (y ^ (a + 1) * w) ∂haar1 p := by
      rw [hsubst]; field_simp
    rw [hcls]
    simp_rw [dfun_near s c hmk hω hy]
    have hpow : Integrable (fun v : ℤ_[p] => qc ω s (v ^ k)) (haar1 p) :=
      integrable_of_bound ((measurable_qc ω s).comp (continuous_pow k).measurable) 1
        (fun v => norm_qc_le_one ω hs _)
    rw [integral_const_mul, integral_sub (integrable_qc_eta c ω hs) hpow]
    have hyc : ((‖y‖ : ℝ) : ℂ) = ((p : ℂ) ^ v)⁻¹ := pow_neg_one_le (PadicInt.norm_eq_zpow_neg_valuation hy)
    have hy0 : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by rw [hyc]; exact inv_ne_zero (pow_ne_zero _ p_ne_zero_complex)
    rw [Complex.cpow_add _ _ hy0, Complex.cpow_one, show (a + 1) * v = a * v + v by ring, pow_add]
    rw [hyc]
    have hpc : (p : ℂ) ≠ 0 := p_ne_zero_complex
    field_simp
  · rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    intro w hw
    apply dfun_far
    have h1 := norm_far_of_not_cond hy hc hw
    have h2 : ‖w‖ = ‖-x ^ (a + 1)‖ := by
      have := norm_add_of_norm_lt h1
      rw [add_sub_cancel] at this; exact this
    rw [h2, norm_y_pow' hy]
    rw [cond_iff_mem hy, mem_cls_zero_iff, not_le] at hc
    exact lt_of_le_of_lt (zpow_le_zpow_right₀ one_lt_p_real.le (neg_le_neg (by exact_mod_cast hle))) hc

theorem norm_dfun_le (ω : MulChar (ZMod p) ℂ) {s : ℂ} (hs : 0 ≤ s.re) {k : ℕ} (c : Fin k → ℤ_[p]) (m : ℕ)
    (y w : ℤ_[p]) : ‖dfun ω s c m y w‖ ≤ 2 := by
  rw [dfun]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (norm_qc_le_one ω hs (∏ i, (w + c i * y ^ m))) (norm_qc_le_one ω hs (w ^ k))).trans_eq one_add_one_eq_two

/-- With `ω ^ (m k) = 1`: `Z_f(ω)(s) - Z_G(ω ^ k)(k s) = Q(0, 1 + m k s) (Z_η(ω)(s) - Z_{v ^ k}(ω)(s))`. -/
theorem zeta_pencil_sub (a : ℕ) {k : ℕ} (hk : k ≠ 0) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (hω : ω ^ ((a + 1) * k) = 1) {s : ℂ} (hs : 0 ≤ s.re) :
    zeta p 3 (pencil p (a + 1) k c) ω s - zeta p 3 (member p (a + 1)) (ω ^ k) ((k : ℂ) * s) =
      plane p (a + 1) 0 (1 + (((a + 1) * k : ℕ) : ℂ) * s) *
        ((∫ v, qc ω s (∏ i, (v + c i)) ∂haar1 p) - ∫ v, qc ω s (v ^ k) ∂haar1 p) := by
  have hmk : (a + 1) * k ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero a) hk
  have hpe : Continuous fun x : Fin 3 → ℤ_[p] => eval x (pencil p (a + 1) k c) := MvPolynomial.continuous_eval _
  have hme : Continuous fun x : Fin 3 → ℤ_[p] => eval x (member p (a + 1)) := MvPolynomial.continuous_eval _
  have hφ : ∀ x : Fin 3 → ℤ_[p], qc ω s (eval x (pencil p (a + 1) k c)) -
      qc (ω ^ k) ((k : ℂ) * s) (eval x (member p (a + 1))) =
      dfun ω s c (a + 1) (x 1) (eval x (member p (a + 1))) := by
    intro x
    rw [dfun, eval_pencil, ← qc_pow ω s hk, ← qc_pow_eq]
  have hmeas : Measurable fun x : Fin 3 → ℤ_[p] => dfun ω s c (a + 1) (x 1) (eval x (member p (a + 1))) := by
    have h := ((measurable_qc ω s).comp hpe.measurable).sub ((measurable_qc (ω ^ k) ((k : ℂ) * s)).comp hme.measurable)
    have he : (fun x : Fin 3 → ℤ_[p] => dfun ω s c (a + 1) (x 1) (eval x (member p (a + 1)))) =
        (qc ω s ∘ fun x => eval x (pencil p (a + 1) k c)) -
          (qc (ω ^ k) ((k : ℂ) * s) ∘ fun x => eval x (member p (a + 1))) := by
      funext x; exact (hφ x).symm
    rw [he]; exact h
  have hks : 0 ≤ ((k : ℂ) * s).re := by rw [show ((k : ℂ) * s).re = k * s.re by simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]]; exact mul_nonneg (Nat.cast_nonneg k) hs
  have hI1 : Integrable (fun x => qc ω s (eval x (pencil p (a + 1) k c))) (IgusaCorner.haar p 3) :=
    integrable_of_bound ((measurable_qc ω s).comp hpe.measurable) 1 (fun x => norm_qc_le_one ω hs _)
  have hI2 : Integrable (fun x => qc (ω ^ k) ((k : ℂ) * s) (eval x (member p (a + 1)))) (IgusaCorner.haar p 3) :=
    integrable_of_bound ((measurable_qc _ _).comp hme.measurable) 1 (fun x => norm_qc_le_one _ hks _)
  rw [zeta_eq_integral_qc, zeta_eq_integral_qc, ← integral_sub hI1 hI2]
  simp_rw [hφ]
  rw [integral_haar_three hmeas 2 (fun x => norm_dfun_le ω hs c _ _ _)]
  simp only [eval_member, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = (∫ v, qc ω s (∏ i, (v + c i)) ∂haar1 p) - ∫ v, qc ω s (v ^ k) ∂haar1 p :=
    ⟨_, rfl⟩
  rw [← hD]
  have hinner : ∀ y : ℤ_[p], y ≠ 0 →
      ∫ x, ∫ z, dfun ω s c (a + 1) y (y ^ a * z - x ^ (a + 1)) ∂haar1 p ∂haar1 p =
        wedge p (a + 1) 0 y * ((‖y‖ : ℝ) : ℂ) ^ (1 + (((a + 1) * k : ℕ) : ℂ) * s) * D := by
    intro y hy
    simp_rw [integral_z_pencil hs c a hmk hω hy, ← hD]
    have hS : MeasurableSet {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a} := measurableSet_cond _ _
    have hsplit : ∀ x : ℤ_[p], (if ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a then
        ((‖y‖ : ℝ) : ℂ) ^ (1 + (((a + 1) * k : ℕ) : ℂ) * s) * D else 0) =
        {x : ℤ_[p] | ‖x‖ ^ (a + 1) ≤ ‖y‖ ^ a}.indicator
          (fun _ => ((‖y‖ : ℝ) : ℂ) ^ (1 + (((a + 1) * k : ℕ) : ℂ) * s) * D) x := by
      intro x; simp only [Set.indicator, Set.mem_ofPred_eq]
    simp_rw [hsplit]
    rw [integral_indicator hS, setIntegral_const, wedge_zero, setIntegral_const]
    simp only [Complex.real_smul, mul_one]
    ring
  rw [integral_congr_ae (ae_ne_zero.mono fun y hy => hinner y hy), integral_mul_const, plane]

end IgusaPencil
