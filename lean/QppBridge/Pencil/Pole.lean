module

public import QppBridge.Pencil.Ext

/-!
# The candidate `-3 / (m k)`

At `s0 = -3 / (m k)`, `T0 = p ^ (-s0)` has `T0 ^ (m k) = p ^ 3`, so `X0 = 1`, `U0 ^ m = p ^ 3` for `U0 = T0 ^ k`, and
`p Y0 ^ m = p ^ (m - 2)`. The factor `M` and `I(ω, s)` are analytic there (`T0 ≠ p`, as `m k ≥ 4`). The factor
`1 - p Y ^ m` vanishes at `s0` exactly for `m = 2`, with a simple zero, and its numerator in `Z_G(λ)` is nonzero:
a pole. The factor `1 - U / p` vanishes exactly for `m = 3`, where it appears in `Z_G(1)` and in `Z_{v ^ k}`, and the
two numerators cancel at `s0`: no pole. For `m ≥ 4` every factor is nonzero.
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime]

theorem one_lt_p : 1 < p := (Fact.out : p.Prime).one_lt

theorem pow_inj {a b : ℕ} (h : (p : ℂ) ^ a = (p : ℂ) ^ b) : a = b :=
  Nat.pow_right_injective (Fact.out : p.Prime).two_le (by exact_mod_cast h)

omit [Fact p.Prime] in
theorem expS_s0_pow {N : ℕ} (hN : N ≠ 0) : expS p (-3 / (N : ℂ)) ^ N = (p : ℂ) ^ 3 := by
  rw [expS, ← Complex.cpow_nat_mul]
  have : (N : ℂ) * -(-3 / (N : ℂ)) = ((3 : ℕ) : ℂ) := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    field_simp; norm_num
  rw [this, Complex.cpow_natCast]

/-- The order of `N / D` where `D` has order `m`: `-m` exactly when `N(s0) ≠ 0`, at least `1 - m` otherwise. -/
theorem order_div' {N D : ℂ → ℂ} {s0 : ℂ} (hN : AnalyticAt ℂ N s0) (hD : AnalyticAt ℂ D s0) {m : ℕ}
    (hDo : meromorphicOrderAt D s0 = m) :
    (meromorphicOrderAt (fun s => N s / D s) s0 = -(m : ℤ) ↔ N s0 ≠ 0) ∧
      (N s0 = 0 → -(m : ℤ) + 1 ≤ meromorphicOrderAt (fun s => N s / D s) s0) := by
  have hf : (fun s => N s / D s) = N / D := rfl
  rw [hf, meromorphicOrderAt_div hN.meromorphicAt hD.meromorphicAt, hDo, hN.meromorphicOrderAt_eq]
  rcases eq_or_ne (analyticOrderAt N s0) ⊤ with htop | hfin
  · have h0 : N s0 = 0 := hN.analyticOrderAt_ne_zero.mp (by rw [htop]; exact ENat.top_ne_zero)
    rw [htop]
    simp only [ENat.map_top, h0, ne_eq, not_true_eq_false, iff_false, forall_const]
    refine ⟨fun h => ?_, le_top.trans_eq (by simp only [WithTop.LinearOrderedAddCommGroup.top_sub])⟩
    have hneg : (-(((m : ℕ) : ℤ) : WithTop ℤ)) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := rfl
    exact WithTop.top_ne_coe (h.trans hneg)
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
    have hk0 : k = 0 ↔ N s0 ≠ 0 := by
      rw [← hN.analyticOrderAt_eq_zero, ← hk]; exact_mod_cast Iff.rfl
    rw [← hk, ENat.map_natCast]
    have e : ((k : ℤ) : WithTop ℤ) - ((m : ℕ) : WithTop ℤ) = (((k : ℤ) - m : ℤ) : WithTop ℤ) := rfl
    rw [e]
    constructor
    · rw [← hk0]
      constructor
      · intro h
        have : (k : ℤ) - m = -(m : ℤ) := by exact_mod_cast h
        exact Int.natCast_eq_zero.mp (by linear_combination this)
      · intro h; subst h; simp only [CharP.cast_eq_zero, zero_sub, WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_natCast]
    · intro h0
      have hk1 : k ≠ 0 := fun h => (hk0.mp h) h0
      have : -(m : ℤ) + 1 ≤ (k : ℤ) - m := by
        rw [neg_add_eq_sub]; exact sub_le_sub_right (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk1)) _
      exact_mod_cast this

theorem order_factor_one {a b : ℕ} (ha : 1 ≤ a) {s0 : ℂ} (h : factor p a b s0 = 0) :
    meromorphicOrderAt (factor p a b) s0 = ((1 : ℕ) : WithTop ℤ) := by
  rw [(analyticAt_factor one_lt_p a b s0).meromorphicOrderAt_eq,
    analyticOrderAt_factor_of_eq_zero one_lt_p ha h]
  rfl

/-- `H + N / D` has order `-1` where `D` has a simple zero and `N(s0) ≠ 0`. -/
theorem order_add_div_neg {N D H : ℂ → ℂ} {s0 : ℂ} (hN : AnalyticAt ℂ N s0) (hN0 : N s0 ≠ 0)
    (hD : AnalyticAt ℂ D s0) (hD1 : meromorphicOrderAt D s0 = ((1 : ℕ) : WithTop ℤ)) (hH : AnalyticAt ℂ H s0) :
    meromorphicOrderAt (fun s => H s + N s / D s) s0 = -1 := by
  have h1 := (order_div' hN hD hD1).1.2 hN0
  have e : (fun s => H s + N s / D s) = (fun s => N s / D s) + H := by funext s; simp only [Pi.add_apply, add_comm]
  rw [e, meromorphicOrderAt_add_eq_left_of_lt hH.meromorphicAt, h1]
  · rfl
  · rw [h1]
    exact lt_of_lt_of_le (by decide) hH.meromorphicOrderAt_nonneg

/-- `H + N / D` has order at least `0` where `D` has a simple zero and `N(s0) = 0`. -/
theorem order_add_div_nonneg {N D H : ℂ → ℂ} {s0 : ℂ} (hN : AnalyticAt ℂ N s0) (hN0 : N s0 = 0)
    (hD : AnalyticAt ℂ D s0) (hD1 : meromorphicOrderAt D s0 = ((1 : ℕ) : WithTop ℤ)) (hH : AnalyticAt ℂ H s0) :
    0 ≤ meromorphicOrderAt (fun s => H s + N s / D s) s0 := by
  have h1 := (order_div' hN hD hD1).2 hN0
  have e : (fun s => H s + N s / D s) = H + (fun s => N s / D s) := rfl
  rw [e]
  refine le_trans ?_ (meromorphicOrderAt_add hH.meromorphicAt (hN.meromorphicAt.div hD.meromorphicAt))
  refine le_min hH.meromorphicOrderAt_nonneg (le_trans ?_ h1)
  simp only [Nat.cast_one, WithTop.coe_one, LinearOrderedAddCommGroupWithTop.isAddUnit_iff, ne_eq, WithTop.one_ne_top, not_false_eq_true, IsAddUnit.neg_add_cancel, Std.le_refl]

/-- The bracket of `ext`: `Z_G(λ)(U) + M (A + B I - Z_{v ^ k})`. -/
noncomputable def gpart (p n k : ℕ) (ω : MulChar (ZMod p) ℂ) (A B : ℂ → ℂ) (s : ℂ) : ℂ :=
  gForm p n (ω ^ k) (expS p s ^ k) + bigM p (n + 1) k (expS p s) *
    (A s + B s * iForm p ω (expS p s) - vForm p (ω ^ k) (expS p s ^ k))

theorem meromorphicAt_gpart (n k : ℕ) (ω : MulChar (ZMod p) ℂ) {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) (s : ℂ) : MeromorphicAt (gpart p n k ω A B) s :=
  meromorphicAt_bracket n k ω (hA.analyticAt s).meromorphicAt (hB.analyticAt s).meromorphicAt

theorem order_ext (n k : ℕ) (ω : MulChar (ZMod p) ℂ) (A B : ℂ → ℂ) (s0 : ℂ) :
    meromorphicOrderAt (ext p n k ω A B) s0 = meromorphicOrderAt (gpart p n k ω A B) s0 := by
  have e : ext p n k ω A B = fun s => (((p : ℂ) ^ 3)⁻¹ * expS p s ^ ((n + 1) * k)) * gpart p n k ω A B s := rfl
  have hc : AnalyticAt ℂ (fun s => ((p : ℂ) ^ 3)⁻¹ * expS p s ^ ((n + 1) * k)) s0 :=
    analyticAt_const.mul ((analyticAt_expS one_lt_p s0).pow _)
  have hc0 : ((p : ℂ) ^ 3)⁻¹ * expS p s0 ^ ((n + 1) * k) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ p_ne_zero_complex)) (pow_ne_zero _ (expS_ne_zero one_lt_p s0))
  rw [e]
  exact meromorphicOrderAt_mul_of_ne_zero (f := gpart p n k ω A B) hc hc0

theorem analyticAt_bigM (n k : ℕ) {s0 : ℂ} (h : 1 - (p : ℂ) * (expS p s0 ^ ((n + 1) * k) / (p : ℂ) ^ 3) ^ (n + 1) ≠ 0) :
    AnalyticAt ℂ (fun s => bigM p (n + 1) k (expS p s)) s0 := by
  have hT : ∀ s, AnalyticAt ℂ (expS p) s := analyticAt_expS one_lt_p
  unfold bigM
  exact AnalyticAt.fun_div (AnalyticAt.fun_mul analyticAt_const (Finset.analyticAt_fun_sum (Finset.range (n + 1)) fun n_1 a => AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (hT s0) ((n + 1) * k))) n_1)) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (hT s0) ((n + 1) * k))) (n + 1)))) h

section AtCandidate

variable {n k : ℕ}

theorem N_ne_zero (hk : 2 ≤ k) : (n + 1) * k ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero n) (Nat.ne_zero_of_lt hk)

omit [Fact p.Prime] in
theorem T0_pow (hk : 2 ≤ k) : expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ ((n + 1) * k) = (p : ℂ) ^ 3 :=
  expS_s0_pow (N_ne_zero hk)

omit [Fact p.Prime] in
theorem U0_pow (hk : 2 ≤ k) : (expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ k) ^ (n + 1) = (p : ℂ) ^ 3 := by
  rw [← pow_mul, mul_comm k, T0_pow hk]

theorem p_ne_one_complex : (p : ℂ) ≠ 1 := by exact_mod_cast one_lt_p.ne'

theorem bigM_den_ne (hk : 2 ≤ k) :
    1 - (p : ℂ) * (expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ ((n + 1) * k) / (p : ℂ) ^ 3) ^ (n + 1) ≠ 0 := by
  rw [T0_pow hk, div_self (pow_ne_zero _ p_ne_zero_complex), one_pow, mul_one, sub_ne_zero]
  exact p_ne_one_complex.symm

theorem one_sub_T0_ne (hn : 1 ≤ n) (hk : 2 ≤ k) : 1 - expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) / p ≠ 0 := by
  intro h
  have h1 : expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) = p := by
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq p_ne_zero_complex] at h; exact h
  have h2 := T0_pow (p := p) (n := n) hk
  rw [h1] at h2
  have := pow_inj h2
  exact absurd this (Nat.ne_of_gt (Nat.mul_le_mul (Nat.succ_le_succ hn) hk))

theorem one_sub_U0_eq_zero_iff (hk : 2 ≤ k) :
    1 - expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ k / p = 0 ↔ n = 2 := by
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq p_ne_zero_complex]
  constructor
  · intro h
    have h2 := U0_pow (p := p) (n := n) hk
    rw [h] at h2
    have := pow_inj h2
    exact Nat.succ.inj this
  · rintro rfl
    have e : (-3 / (((2 + 1) * k : ℕ) : ℂ)) = -1 / (k : ℂ) := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hk : k ≠ 0)
      push_cast; field_simp
    rw [e, expS, ← Complex.cpow_nat_mul]
    have : (k : ℂ) * -(-1 / (k : ℂ)) = 1 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hk : k ≠ 0)
      field_simp
    rw [this, Complex.cpow_one]

theorem one_sub_U0m_ne (hk : 2 ≤ k) : 1 - (expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ k) ^ (n + 1) / p ≠ 0 := by
  rw [U0_pow hk, sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq p_ne_zero_complex]
  intro h
  have := pow_inj (p := p) (a := 3) (b := 1) (by rw [h, pow_one])
  exact absurd this (by decide)

theorem D0_eq_zero_iff (hk : 2 ≤ k) :
    1 - (p : ℂ) * ((expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ k) ^ n / (p : ℂ) ^ 2) ^ (n + 1) = 0 ↔ n = 1 := by
  have hp := p_ne_zero_complex (p := p)
  have e : (p : ℂ) * ((expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ k) ^ n / (p : ℂ) ^ 2) ^ (n + 1) =
      (p : ℂ) ^ (3 * n + 1) / (p : ℂ) ^ (2 * (n + 1)) := by
    rw [div_pow, ← pow_mul, show n * (n + 1) = (n + 1) * n by ring, pow_mul, U0_pow hk, ← pow_mul, ← pow_mul,
      pow_succ' _ (3 * n), mul_div_assoc]
  rw [e, sub_eq_zero, eq_comm, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  constructor
  · intro h; have := pow_inj h;
    exact Nat.add_left_cancel (n := 2 * n + 1)
      ((by ring : 2 * n + 1 + n = 3 * n + 1).trans (this.trans (by ring)))
  · rintro rfl; norm_num

theorem mulChar_neg_one_ne_zero (χ : MulChar (ZMod p) ℂ) : χ (-1) ≠ 0 := by
  intro h
  have : χ (-1) * χ (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  rw [h, zero_mul] at this
  exact zero_ne_one this

end AtCandidate

omit [Fact p.Prime] in
theorem one_add_p_ne_zero : (1 : ℂ) + p ≠ 0 := by
  rw [add_comm]; exact_mod_cast Nat.succ_ne_zero p

/-- The numerator of the pole at `m = 2`, `λ = 1`, with `u = U0`, `u ^ 2 = p ^ 3`. -/
theorem num_two_ne {u : ℂ} (hu2 : u ^ 2 = (p : ℂ) ^ 3) (hu : 1 - u / p ≠ 0) :
    (1 - 1 / (p : ℂ)) ^ 2 * (-(1 + u / (p : ℂ) ^ 2 * u) / (1 - u ^ 2 / p) + (1 + u / (p : ℂ) ^ 2) / (1 - u / p)) ≠ 0 := by
  have hp := p_ne_zero_complex (p := p)
  have hc := one_sub_inv_p_ne_zero (p := p)
  have e1 : 1 + u / (p : ℂ) ^ 2 * u = 1 + p := by
    rw [show u / (p : ℂ) ^ 2 * u = u ^ 2 / (p : ℂ) ^ 2 by ring, hu2]; field_simp
  have e2 : 1 - u ^ 2 / (p : ℂ) = 1 - p ^ 2 := by rw [hu2]; field_simp
  have h1 : (1 : ℂ) - p ^ 2 ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    intro h
    have := pow_inj (p := p) (a := 2) (b := 0) (by rw [h, pow_zero])
    exact absurd this (by decide)
  rw [e1, e2]
  refine mul_ne_zero (pow_ne_zero _ hc) ?_
  intro h
  rw [neg_div, neg_add_eq_zero, div_eq_div_iff h1 hu] at h
  have h3 : (1 + (p : ℂ)) * ((1 - u / p) - (1 + u / (p : ℂ) ^ 2) * (1 - p)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact one_add_p_ne_zero h4
  · have h5 : u / (p : ℂ) ^ 2 = p := by linear_combination -h4 + (u * (p : ℂ)⁻¹) * mul_inv_cancel₀ hp
    have h6 : u = (p : ℂ) ^ 3 := by field_simp at h5; linear_combination h5
    rw [h6, ← pow_mul] at hu2
    have := pow_inj hu2
    exact absurd this (by decide)

theorem order_gpart {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (ω : MulChar (ZMod p) ℂ) (hω : ω ^ ((n + 1) * k) = 1)
    {A B : ℂ → ℂ} (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) :
    meromorphicOrderAt (gpart p n k ω A B) (-3 / (((n + 1) * k : ℕ) : ℂ)) < 0 ↔ n = 1 := by
  have hT : ∀ s, AnalyticAt ℂ (expS p) s := analyticAt_expS one_lt_p
  have hAa : AnalyticAt ℂ A (-3 / (((n + 1) * k : ℕ) : ℂ)) := hA.analyticAt _
  have hBa : AnalyticAt ℂ B (-3 / (((n + 1) * k : ℕ) : ℂ)) := hB.analyticAt _
  have hM := analyticAt_bigM (p := p) n k (bigM_den_ne hk)
  have hT0 := one_sub_T0_ne (p := p) hn hk
  have hI : AnalyticAt ℂ (fun s => iForm p ω (expS p s)) (-3 / (((n + 1) * k : ℕ) : ℂ)) := by
    unfold iForm; split_ifs
    · exact AnalyticAt.fun_div analyticAt_const (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (hT (-3 / ↑((n + 1) * k))))) hT0
    · exact analyticAt_const
  have hl : (ω ^ k) ^ (n + 1) = 1 := by rw [← pow_mul, mul_comm]; exact hω
  have hU0m := one_sub_U0m_ne (p := p) (n := n) hk
  have hp := p_ne_zero_complex (p := p)
  have hc := one_sub_inv_p_ne_zero (p := p)
  by_cases hl1 : ω ^ k = 1
  · have e0 : gpart p n k ω A B = fun s => gOne p n (expS p s ^ k) + bigM p (n + 1) k (expS p s) *
        (A s + B s * iForm p ω (expS p s) - (1 - 1 / (p : ℂ)) / (1 - expS p s ^ k / p)) := by
      funext s; simp only [gpart, gForm, vForm, ite_eq_left hl, ite_eq_left hl1]
    rcases ((Nat.eq_or_lt_of_le hn).imp Eq.symm fun h => (Nat.eq_or_lt_of_le h).imp_left Eq.symm :
        n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h3
    · simp only [iff_true]
      have hU : 1 - expS p (-3 / (((1 + 1) * k : ℕ) : ℂ)) ^ k / p ≠ 0 := fun h => by
        exact absurd ((one_sub_U0_eq_zero_iff hk).1 h) (by decide)
      have e : gpart p 1 k ω A B = fun s =>
          ((1 - 1 / (p : ℂ)) ^ 2 * (1 - 1 / (p : ℂ))⁻¹ / (1 - (expS p s ^ k) ^ (1 + 1) / p) +
            bigM p (1 + 1) k (expS p s) *
              (A s + B s * iForm p ω (expS p s) - (1 - 1 / (p : ℂ)) / (1 - expS p s ^ k / p))) +
          ((1 - 1 / (p : ℂ)) ^ 2 *
            (-(∑ b ∈ Finset.range (1 + 1), ((expS p s ^ k) ^ 1 / (p : ℂ) ^ 2 * expS p s ^ k) ^ b) /
                (1 - (expS p s ^ k) ^ (1 + 1) / p) +
              (∑ b ∈ Finset.range (1 + 1), ((expS p s ^ k) ^ 1 / (p : ℂ) ^ 2) ^ b) / (1 - expS p s ^ k / p))) /
          factor p ((1 + 1) * k) 3 s := by
        rw [e0]; funext s
        have hD : factor p ((1 + 1) * k) 3 s = 1 - p * ((expS p s ^ k) ^ 1 / (p : ℂ) ^ 2) ^ (1 + 1) := by
          unfold factor; rw [pow_one, div_pow, ← pow_mul, mul_comm k]; field_simp; ring
        rw [hD, gOne]; ring
      rw [e, order_add_div_neg (by exact AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_add (AnalyticAt.fun_div (AnalyticAt.fun_neg (Finset.analyticAt_fun_sum (Finset.range (1 + 1)) fun n a => AnalyticAt.fun_pow (AnalyticAt.fun_mul (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k) 1)) (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k)) n)) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k) (1 + 1)))) hU0m) (AnalyticAt.fun_div (Finset.analyticAt_fun_sum (Finset.range (1 + 1)) fun n a => AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k) 1)) n) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k))) hU))) ?_ (analyticAt_factor one_lt_p _ _ _)
        (order_factor_one (Nat.pos_of_ne_zero (N_ne_zero hk)) ?_) (by exact AnalyticAt.fun_add (AnalyticAt.fun_div analyticAt_const (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k) (1 + 1)))) hU0m) (AnalyticAt.fun_mul hM (AnalyticAt.fun_sub (AnalyticAt.fun_add hAa (AnalyticAt.fun_mul hBa hI)) (AnalyticAt.fun_div analyticAt_const (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k))) hU))))]
      · decide
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        exact num_two_ne (U0_pow (p := p) (n := 1) hk) hU
      · unfold factor; rw [T0_pow hk, div_self (pow_ne_zero _ hp), sub_self]
    · simp only [show ¬ (2 = 1) by decide, iff_false, not_lt]
      have hU0p : expS p (-3 / (((2 + 1) * k : ℕ) : ℂ)) ^ k = p := by
        have h := (one_sub_U0_eq_zero_iff (p := p) (n := 2) hk).2 rfl
        rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hp] at h; exact h
      have hD0 : 1 - (p : ℂ) * ((expS p (-3 / (((2 + 1) * k : ℕ) : ℂ)) ^ k) ^ 2 / (p : ℂ) ^ 2) ^ (2 + 1) ≠ 0 :=
        fun h => absurd ((D0_eq_zero_iff hk).1 h) (by decide)
      have e : gpart p 2 k ω A B = fun s =>
          ((1 - 1 / (p : ℂ)) ^ 2 * (((1 - 1 / (p : ℂ))⁻¹ -
              (∑ b ∈ Finset.range (2 + 1), ((expS p s ^ k) ^ 2 / (p : ℂ) ^ 2 * expS p s ^ k) ^ b) /
                (1 - p * ((expS p s ^ k) ^ 2 / (p : ℂ) ^ 2) ^ (2 + 1))) / (1 - (expS p s ^ k) ^ (2 + 1) / p)) +
            bigM p (2 + 1) k (expS p s) * (A s + B s * iForm p ω (expS p s))) +
          ((1 - 1 / (p : ℂ)) ^ 2 * ((∑ b ∈ Finset.range (2 + 1), ((expS p s ^ k) ^ 2 / (p : ℂ) ^ 2) ^ b) /
              (1 - p * ((expS p s ^ k) ^ 2 / (p : ℂ) ^ 2) ^ (2 + 1))) -
            bigM p (2 + 1) k (expS p s) * (1 - 1 / (p : ℂ))) / factor p k 1 s := by
        rw [e0]; funext s
        rw [show factor p k 1 s = 1 - expS p s ^ k / p by unfold factor; rw [pow_one], gOne]; ring
      rw [e]
      refine order_add_div_nonneg (by exact AnalyticAt.fun_sub (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_div (Finset.analyticAt_fun_sum (Finset.range (2 + 1)) fun n a => AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((2 + 1) * k))) k) 2)) n) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((2 + 1) * k))) k) 2)) (2 + 1)))) hD0)) (AnalyticAt.fun_mul hM analyticAt_const)) ?_ (analyticAt_factor one_lt_p _ _ _)
        (order_factor_one (Nat.le_of_succ_le hk) ?_) (by exact AnalyticAt.fun_add (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_div (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_div (Finset.analyticAt_fun_sum (Finset.range (2 + 1)) fun n a => AnalyticAt.fun_pow (AnalyticAt.fun_mul (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((2 + 1) * k))) k) 2)) (AnalyticAt.fun_pow (hT (-3 / ↑((2 + 1) * k))) k)) n) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((2 + 1) * k))) k) 2)) (2 + 1)))) hD0)) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((2 + 1) * k))) k) (2 + 1)))) hU0m)) (AnalyticAt.fun_mul hM (AnalyticAt.fun_add hAa (AnalyticAt.fun_mul hBa hI))))
      · simp only [bigM, hU0p, T0_pow hk, div_self (pow_ne_zero 2 hp), div_self (pow_ne_zero 3 hp), one_pow,
          Finset.sum_const, Finset.card_range]
        ring
      · unfold factor; rw [pow_one, hU0p, div_self hp, sub_self]
    · simp only [show ¬ (n = 1) from Nat.ne_of_gt (Nat.lt_of_succ_lt h3), iff_false, not_lt]
      have hD0 : 1 - (p : ℂ) * ((expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ k) ^ n / (p : ℂ) ^ 2) ^ (n + 1) ≠ 0 :=
        fun h => Nat.ne_of_gt (Nat.lt_of_succ_lt h3) ((D0_eq_zero_iff hk).1 h)
      have hU : 1 - expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ k / p ≠ 0 := fun h =>
        Nat.ne_of_gt h3 ((one_sub_U0_eq_zero_iff hk).1 h)
      rw [e0]
      exact AnalyticAt.meromorphicOrderAt_nonneg (by unfold gOne; exact AnalyticAt.fun_add (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_add (AnalyticAt.fun_div (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_div (Finset.analyticAt_fun_sum (Finset.range (n + 1)) fun n_1 a => AnalyticAt.fun_pow (AnalyticAt.fun_mul (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k) n)) (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k)) n_1) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k) n)) (n + 1)))) hD0)) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k) (n + 1)))) hU0m) (AnalyticAt.fun_div (AnalyticAt.fun_div (Finset.analyticAt_fun_sum (Finset.range (n + 1)) fun n_1 a => AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k) n)) n_1) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k) n)) (n + 1)))) hD0) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k))) hU))) (AnalyticAt.fun_mul hM (AnalyticAt.fun_sub (AnalyticAt.fun_add hAa (AnalyticAt.fun_mul hBa hI)) (AnalyticAt.fun_div analyticAt_const (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.div_const (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k))) hU))))
  · have e1 : gpart p n k ω A B = fun s => gChar p n (ω ^ k) (expS p s ^ k) + bigM p (n + 1) k (expS p s) *
        (A s + B s * iForm p ω (expS p s) - 0) := by
      funext s; simp only [gpart, gForm, vForm, ite_eq_left hl, ite_eq_right hl1]
    rcases ((Nat.eq_or_lt_of_le hn).imp_left Eq.symm : n = 1 ∨ 2 ≤ n) with rfl | h2
    · simp only [iff_true]
      have e : gpart p 1 k ω A B = fun s =>
          bigM p (1 + 1) k (expS p s) * (A s + B s * iForm p ω (expS p s) - 0) +
          ((ω ^ k) (-1) * (1 - 1 / (p : ℂ)) * (1 / (p : ℂ)) *
            ∑ b ∈ Finset.range 1, ((expS p s ^ k) ^ 1 / (p : ℂ) ^ 2 * expS p s ^ k) ^ b) /
          factor p ((1 + 1) * k) 3 s := by
        rw [e1]; funext s
        have hD : factor p ((1 + 1) * k) 3 s = 1 - p * ((expS p s ^ k) ^ 1 / (p : ℂ) ^ 2) ^ (1 + 1) := by
          unfold factor; rw [pow_one, div_pow, ← pow_mul, mul_comm k]; field_simp; ring
        rw [hD, gChar]; ring
      rw [e, order_add_div_neg (by exact AnalyticAt.fun_mul analyticAt_const (Finset.analyticAt_fun_sum (Finset.range 1) fun n a => AnalyticAt.fun_pow (AnalyticAt.fun_mul (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k) 1)) (AnalyticAt.fun_pow (hT (-3 / ↑((1 + 1) * k))) k)) n)) ?_ (analyticAt_factor one_lt_p _ _ _)
        (order_factor_one (Nat.pos_of_ne_zero (N_ne_zero hk)) ?_) (by exact AnalyticAt.fun_mul hM (AnalyticAt.fun_sub (AnalyticAt.fun_add hAa (AnalyticAt.fun_mul hBa hI)) analyticAt_const))]
      · decide
      · simp only [Finset.sum_range_one, pow_zero, mul_one]
        exact mul_ne_zero (mul_ne_zero (mulChar_neg_one_ne_zero _) hc) (one_div_ne_zero hp)
      · unfold factor; rw [T0_pow hk, div_self (pow_ne_zero _ hp), sub_self]
    · simp only [show ¬ (n = 1) from Nat.ne_of_gt h2, iff_false, not_lt]
      have hD0 : 1 - (p : ℂ) * ((expS p (-3 / (((n + 1) * k : ℕ) : ℂ)) ^ k) ^ n / (p : ℂ) ^ 2) ^ (n + 1) ≠ 0 :=
        fun h => Nat.ne_of_gt h2 ((D0_eq_zero_iff hk).1 h)
      rw [e1]
      exact AnalyticAt.meromorphicOrderAt_nonneg (by unfold gChar; exact AnalyticAt.fun_add (AnalyticAt.fun_div (AnalyticAt.fun_mul analyticAt_const (Finset.analyticAt_fun_sum (Finset.range n) fun n_1 a => AnalyticAt.fun_pow (AnalyticAt.fun_mul (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k) n)) (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k)) n_1)) (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_mul analyticAt_const (AnalyticAt.fun_pow (AnalyticAt.div_const (AnalyticAt.fun_pow (AnalyticAt.fun_pow (hT (-3 / ↑((n + 1) * k))) k) n)) (n + 1)))) hD0) (AnalyticAt.fun_mul hM (AnalyticAt.fun_sub (AnalyticAt.fun_add hAa (AnalyticAt.fun_mul hBa hI)) analyticAt_const)))

theorem order_extZ {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (ω : MulChar (ZMod p) ℂ) {A B : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) :
    meromorphicOrderAt (extZ p n k ω A B) (-3 / (((n + 1) * k : ℕ) : ℂ)) < 0 ↔ n = 1 ∧ ω ^ (2 * k) = 1 := by
  unfold extZ
  split_ifs with hω
  · rw [order_ext n k ω A B, order_gpart hn hk ω hω hA hB]
    constructor
    · rintro rfl; exact ⟨rfl, hω⟩
    · exact fun h => h.1
  · have h0 : meromorphicOrderAt (fun _ : ℂ => (0 : ℂ)) (-3 / (((n + 1) * k : ℕ) : ℂ)) = ⊤ :=
      meromorphicOrderAt_eq_top_iff.2 (Filter.Eventually.of_forall fun _ => rfl)
    rw [h0]
    constructor
    · intro h; exact absurd h (not_lt.2 le_top)
    · rintro ⟨rfl, h⟩; exact absurd h hω

/-- (iii), the continuation: `Z_0(s, ω)` of the pencil extends to a meromorphic function on `ℂ`. -/
theorem pencil_continuation {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p])
    (hc : Function.Injective c) (ω : MulChar (ZMod p) ℂ) :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      Set.EqOn F (zeta0 p 3 (pencil p m k c) ω) {s | 0 < s.re} := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.le_of_succ_le hm)).symm⟩
  obtain ⟨A, B, hA, hB, hAB⟩ := zeta_eta_entire c hc ω
  exact ⟨extZ p n k ω A B, meromorphicOn_extZ n k ω hA hB, (eqOn_extZ n (Nat.ne_zero_of_lt hk) c ω hAB).symm⟩

/-- (iii), the pole: `-3 / (m k)` is a pole of every meromorphic extension of `Z_0(s, ω)` to `ℂ` exactly when
`m = 2` and `ω ^ (2 k) = 1`. -/
theorem pencil_pole {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (hc : Function.Injective c)
    (ω : MulChar (ZMod p) ℂ) (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p 3 (pencil p m k c) ω) {s | 0 < s.re}) :
    meromorphicOrderAt F (-3 / ((m * k : ℕ) : ℂ)) < 0 ↔ m = 2 ∧ ω ^ (2 * k) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.le_of_succ_le hm)).symm⟩
  obtain ⟨A, B, hA, hB, hAB⟩ := zeta_eta_entire c hc ω
  have hE := meromorphicOn_extZ (p := p) n k ω hA hB
  have hEq : Set.EqOn F (extZ p n k ω A B) {s | 0 < s.re} := fun s hs =>
    (hFZ hs).trans (eqOn_extZ n (Nat.ne_zero_of_lt hk) c ω hAB hs)
  rw [meromorphicOrderAt_eq_of_eqOn hF hE (isOpen_lt continuous_const Complex.continuous_re) (u := 1)
    (by simp only [Set.mem_ofPred_eq, Complex.one_re, zero_lt_one]) hEq, order_extZ (Nat.le_of_succ_le_succ hm) hk ω hA hB]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨congrArg Nat.succ h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Nat.succ.inj h1, h2⟩

end IgusaPencil
