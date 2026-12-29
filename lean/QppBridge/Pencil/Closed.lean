module

public import QppBridge.Pencil.Inner

/-!
# The closed forms of (i) and (ii)

With `U = p ^ (-s)` and `Y = U ^ (m - 1) / p ^ 2`, the plane integrals of `zeta_member_eq` are
`Q(0, (m - 1) s) = (1 - 1/p) S_2` and `Q(m s, 0) = (1 - 1/p) J(m s) S_1`, with `S_1`, `S_2` the sums of `(Y U) ^ b`
and `Y ^ b` over `b < m` divided by `1 - p Y ^ m`; and `Q(0, 1 + m k s)` is `M`. The sums satisfy
`1 + r + ⋯ + r ^ n = (1 + ⋯ + r ^ (n - 1)) + r ^ n = 1 + r (1 + ⋯ + r ^ (n - 1))`, which gives the member with a
nontrivial character.
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem cpow_neg_nat_mul (N : ℕ) (s : ℂ) : (p : ℂ) ^ (-((N : ℂ) * s)) = ((p : ℂ) ^ (-s)) ^ N := by
  rw [← Complex.cpow_nat_mul, neg_mul_eq_mul_neg]

omit [Fact p.Prime] in
theorem cpow_neg_zero : (p : ℂ) ^ (-(0 : ℂ)) = 1 := by rw [neg_zero, Complex.cpow_zero]

theorem cpow_neg_one_add (N : ℕ) (s : ℂ) :
    (p : ℂ) ^ (-(1 + (N : ℂ) * s)) = ((p : ℂ) ^ (-s)) ^ N / p := by
  rw [neg_add, Complex.cpow_add _ _ p_ne_zero_complex, Complex.cpow_neg_one, cpow_neg_nat_mul, inv_mul_eq_div]

theorem intNorm_zero : intNorm p 0 = 1 := by
  simp only [intNorm, Complex.cpow_zero, integral_const, probReal_univ, one_smul]

theorem one_sub_inv_p_ne_zero : 1 - 1 / (p : ℂ) ≠ 0 := by
  have h1 : (p : ℂ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).one_lt.ne'
  rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq p_ne_zero_complex]
  exact fun h => h1 h.symm

theorem norm_T_le_one {s : ℂ} (hs : 0 ≤ s.re) : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Fact.out : p.Prime).pos, Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_p_real.le (neg_nonpos.mpr hs)

theorem one_sub_pow_div_ne_zero {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) : 1 - ((p : ℂ) ^ (-s)) ^ N / p ≠ 0 := by
  apply one_sub_ne_zero_of_norm_lt
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have h1 : ‖(p : ℂ) ^ (-s)‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_T_le_one hs)
  rw [div_lt_one p_pos_real]
  exact h1.trans_lt one_lt_p_real

/-- `Q(0, 1 + m k s) = M`. -/
theorem plane_eq_bigM (n k : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    plane p (n + 1) 0 (1 + (((n + 1) * k : ℕ) : ℂ) * s) = bigM p (n + 1) k ((p : ℂ) ^ (-s)) := by
  have hβ : 0 ≤ (1 + (((n + 1) * k : ℕ) : ℂ) * s).re := by
    rw [show (1 + (((n + 1) * k : ℕ) : ℂ) * s).re = 1 + ((n + 1) * k : ℕ) * s.re by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, mul_zero, sub_zero, Complex.mul_im, zero_mul]]
    exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hs)
  rw [plane_eq n (by simp only [Complex.zero_re, Std.le_refl]) hβ, intNorm_zero, cpow_neg_zero, cpow_neg_one_add, bigM]
  have hp := p_ne_zero_complex (p := p)
  set T := (p : ℂ) ^ (-s)
  have hr : 1 * (T ^ ((n + 1) * k) / p) / (p : ℂ) ^ 2 = T ^ ((n + 1) * k) / (p : ℂ) ^ 3 := by
    rw [one_mul, div_div, ← pow_succ']
  have hd : (1 : ℂ) ^ n * (T ^ ((n + 1) * k) / p) ^ (n + 1) / (p : ℂ) ^ (2 * n + 1) =
      p * (T ^ ((n + 1) * k) / (p : ℂ) ^ 3) ^ (n + 1) := by
    rw [div_pow, div_pow]; field_simp; ring
  rw [hr, hd, mul_one]

/-- `Q(0, (m - 1) s) = (1 - 1/p) S_2`. -/
theorem plane_zero_nat (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    plane p (n + 1) 0 ((n : ℂ) * s) = (1 - 1 / (p : ℂ)) *
      ((∑ b ∈ Finset.range (n + 1), (((p : ℂ) ^ (-s)) ^ n / (p : ℂ) ^ 2) ^ b) /
        (1 - p * (((p : ℂ) ^ (-s)) ^ n / (p : ℂ) ^ 2) ^ (n + 1))) := by
  have hβ : 0 ≤ ((n : ℂ) * s).re := by
    rw [show ((n : ℂ) * s).re = n * s.re by simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]]; exact mul_nonneg (Nat.cast_nonneg n) hs
  rw [plane_eq n (by simp only [Complex.zero_re, Std.le_refl]) hβ, intNorm_zero, cpow_neg_zero, cpow_neg_nat_mul]
  have hp := p_ne_zero_complex (p := p)
  set U := (p : ℂ) ^ (-s)
  have hr : 1 * U ^ n / (p : ℂ) ^ 2 = U ^ n / (p : ℂ) ^ 2 := by ring
  have hd : (1 : ℂ) ^ n * (U ^ n) ^ (n + 1) / (p : ℂ) ^ (2 * n + 1) = p * (U ^ n / (p : ℂ) ^ 2) ^ (n + 1) := by
    rw [div_pow]; field_simp; ring
  rw [hr, hd, mul_one, mul_div_assoc]

/-- `Q(m s, 0) = (1 - 1/p) J(m s) S_1`. -/
theorem plane_nat_zero (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    plane p (n + 1) (((n + 1 : ℕ) : ℂ) * s) 0 = (1 - 1 / (p : ℂ)) * intNorm p (((n + 1 : ℕ) : ℂ) * s) *
      ((∑ b ∈ Finset.range (n + 1), (((p : ℂ) ^ (-s)) ^ n / (p : ℂ) ^ 2 * (p : ℂ) ^ (-s)) ^ b) /
        (1 - p * (((p : ℂ) ^ (-s)) ^ n / (p : ℂ) ^ 2) ^ (n + 1))) := by
  have hα : 0 ≤ ((((n + 1 : ℕ)) : ℂ) * s).re := by
    rw [show ((((n + 1 : ℕ)) : ℂ) * s).re = (n + 1 : ℕ) * s.re by simp only [Nat.cast_add, Nat.cast_one, Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, zero_mul, sub_zero]]; exact mul_nonneg (Nat.cast_nonneg _) hs
  rw [plane_eq n hα (by simp only [Complex.zero_re, Std.le_refl]), cpow_neg_zero, cpow_neg_nat_mul]
  have hp := p_ne_zero_complex (p := p)
  set U := (p : ℂ) ^ (-s)
  have hr : U ^ (n + 1) * 1 / (p : ℂ) ^ 2 = U ^ n / (p : ℂ) ^ 2 * U := by ring
  have hd : (U ^ (n + 1)) ^ n * (1 : ℂ) ^ (n + 1) / (p : ℂ) ^ (2 * n + 1) =
      p * (U ^ n / (p : ℂ) ^ 2) ^ (n + 1) := by
    rw [div_pow]; field_simp; ring
  rw [hr, hd, mul_div_assoc]

theorem one_mulChar_neg_one : (1 : MulChar (ZMod p) ℂ) (-1) = 1 :=
  MulChar.one_apply isUnit_one.neg

theorem norm_U_pow_div_lt {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    ‖(p : ℂ) * ((((p : ℂ) ^ (-s)) ^ n / (p : ℂ) ^ 2) * (p : ℂ) ^ (-s))‖ < 1 := by
  rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  have h1 : ‖(p : ℂ) ^ (-s)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_T_le_one hs)
  have h2 := norm_T_le_one (p := p) hs
  have hp := one_lt_p_real (p := p)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
  calc (p : ℝ) * (‖(p : ℂ) ^ (-s)‖ ^ n / (p : ℝ) ^ 2 * ‖(p : ℂ) ^ (-s)‖)
      ≤ (p : ℝ) * (1 / (p : ℝ) ^ 2 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right h1 (sq_nonneg _)) h2 (norm_nonneg _)
          (div_nonneg zero_le_one (sq_nonneg _))) hp0.le
    _ = 1 / (p : ℝ) := by field_simp
    _ < 1 := by rw [div_lt_one hp0]; exact hp

theorem den_ne_zero {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    1 - (p : ℂ) * (((p : ℂ) ^ (-s)) ^ n / (p : ℂ) ^ 2) ^ (n + 1) ≠ 0 := by
  apply one_sub_ne_zero_of_norm_lt
  rw [norm_mul, norm_pow, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  have h1 : ‖(p : ℂ) ^ (-s)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_T_le_one hs)
  have hp := one_lt_p_real (p := p)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
  have ht0 : 0 ≤ ‖(p : ℂ) ^ (-s)‖ ^ n / (p : ℝ) ^ 2 := div_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have ht1 : ‖(p : ℂ) ^ (-s)‖ ^ n / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hq : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hp0 2)]; exact one_le_pow₀ hp.le
  calc (p : ℝ) * (‖(p : ℂ) ^ (-s)‖ ^ n / (p : ℝ) ^ 2) ^ (n + 1)
      ≤ (p : ℝ) * (‖(p : ℂ) ^ (-s)‖ ^ n / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one ht0 (ht1.trans hq) (Nat.succ_ne_zero n)) hp0.le
    _ ≤ (p : ℝ) * (1 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left ht1 hp0.le
    _ = 1 / (p : ℝ) := by field_simp
    _ < 1 := by rw [div_lt_one hp0]; exact hp

theorem char_identity {q r : ℂ} (n : ℕ) (hq : q ≠ 0) (h1 : 1 - q * r ≠ 0) (h2 : 1 - r ^ n / q ≠ 0) :
    (1 - 1 / q) / (1 - q * r) - (1 - 1 / q) * ((1 - 1 / q) / (1 - q * r)) *
      ((∑ b ∈ Finset.range (n + 1), r ^ b) / (1 - r ^ n / q)) =
    (1 - 1 / q) * (1 / q) * (∑ b ∈ Finset.range n, r ^ b) / (1 - r ^ n / q) := by
  have H1 : ∑ b ∈ Finset.range (n + 1), r ^ b = (∑ b ∈ Finset.range n, r ^ b) + r ^ n :=
    Finset.sum_range_succ _ _
  have H2 : ∑ b ∈ Finset.range (n + 1), r ^ b = 1 + r * ∑ b ∈ Finset.range n, r ^ b := by
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
    congr 1; exact Finset.sum_congr rfl fun b _ => by ring
  generalize ∑ b ∈ Finset.range (n + 1), r ^ b = S at *
  generalize ∑ b ∈ Finset.range n, r ^ b = G at *
  have key : (1 - r ^ n / q) - (1 - 1 / q) * S = (1 / q) * (1 - q * r) * G := by
    linear_combination (-1 : ℂ) * H2 + (1 / q) * H1 + (r * G) * mul_inv_cancel₀ hq
  have h2' : q - r ^ n ≠ 0 := fun h => h2 (by rw [show r ^ n = q by linear_combination -h, div_self hq, sub_self])
  calc (1 - 1 / q) / (1 - q * r) - (1 - 1 / q) * ((1 - 1 / q) / (1 - q * r)) * (S / (1 - r ^ n / q))
      = (1 - 1 / q) / (1 - q * r) * ((1 - r ^ n / q) - (1 - 1 / q) * S) / (1 - r ^ n / q) := by
        field_simp
    _ = (1 - 1 / q) / (1 - q * r) * ((1 / q) * (1 - q * r) * G) / (1 - r ^ n / q) := by rw [key]
    _ = _ := by field_simp

/-- (ii) with a nontrivial character `χ` with `χ ^ m = 1`, in the variable `U = p ^ (-s)`:
`Z_G(χ) = χ(-1) (1 - 1/p) p⁻¹ (1 + Y U + ⋯ + (Y U) ^ (m - 2)) / (1 - p Y ^ m)`. -/
theorem zeta_member_char (n : ℕ) (χ : MulChar (ZMod p) ℂ) (hχ1 : χ ≠ 1) (hχ : χ ^ (n + 1) = 1) {s : ℂ}
    (hs : 0 < s.re) :
    let U : ℂ := (p : ℂ) ^ (-s)
    let Y : ℂ := U ^ n / (p : ℂ) ^ 2
    zeta p 3 (member p (n + 1)) χ s = χ (-1) * (1 - 1 / (p : ℂ)) * (1 / (p : ℂ)) *
      (∑ b ∈ Finset.range n, (Y * U) ^ b) / (1 - p * Y ^ (n + 1)) := by
  intro U Y
  simp only [U, Y]
  rw [zeta_member_eq n χ hχ hs, intQc_eq χ hs.le, ite_eq_right hχ1, zero_mul, zero_add, plane_nat_zero n hs.le,
    intNorm_eq (by rw [show ((((n + 1 : ℕ)) : ℂ) * s).re = (n + 1 : ℕ) * s.re by simp only [Nat.cast_add, Nat.cast_one, Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, zero_mul, sub_zero]]; exact mul_nonneg (Nat.cast_nonneg _) hs.le),
    cpow_neg_nat_mul]
  have hp := p_ne_zero_complex (p := p)
  have hD0 := den_ne_zero (p := p) hs.le n
  have hJ0 := one_sub_ne_zero_of_norm_lt (norm_U_pow_div_lt (p := p) hs.le n)
  generalize (p : ℂ) ^ (-s) = T at *
  have e1 : 1 - T ^ (n + 1) / (p : ℂ) = 1 - p * (T ^ n / (p : ℂ) ^ 2 * T) := by
    field_simp; ring
  have e2 : 1 - (p : ℂ) * (T ^ n / (p : ℂ) ^ 2) ^ (n + 1) = 1 - (T ^ n / (p : ℂ) ^ 2 * T) ^ n / p := by
    rw [div_pow, mul_pow, div_pow]; field_simp; ring
  rw [e1, e2]
  rw [e2] at hD0
  rw [char_identity n hp hJ0 hD0]
  ring

/-- The value of (ii) at the trivial character, in the variable `U`. -/
noncomputable def gOne (p n : ℕ) (U : ℂ) : ℂ :=
  (1 - 1 / (p : ℂ)) ^ 2 *
    (((1 - 1 / (p : ℂ))⁻¹ - (∑ b ∈ Finset.range (n + 1), (U ^ n / (p : ℂ) ^ 2 * U) ^ b) /
        (1 - p * (U ^ n / (p : ℂ) ^ 2) ^ (n + 1))) / (1 - U ^ (n + 1) / p) +
      ((∑ b ∈ Finset.range (n + 1), (U ^ n / (p : ℂ) ^ 2) ^ b) /
        (1 - p * (U ^ n / (p : ℂ) ^ 2) ^ (n + 1))) / (1 - U / p))

/-- The value of (ii) at a nontrivial character `χ` with `χ ^ m = 1`, in the variable `U`. -/
noncomputable def gChar (p n : ℕ) (χ : MulChar (ZMod p) ℂ) (U : ℂ) : ℂ :=
  χ (-1) * (1 - 1 / (p : ℂ)) * (1 / (p : ℂ)) * (∑ b ∈ Finset.range n, (U ^ n / (p : ℂ) ^ 2 * U) ^ b) /
    (1 - p * (U ^ n / (p : ℂ) ^ 2) ^ (n + 1))

/-- (ii) at the trivial character. -/
theorem zeta_member_one (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    zeta p 3 (member p (n + 1)) 1 s = gOne p n ((p : ℂ) ^ (-s)) := by
  rw [zeta_member_eq n 1 (one_pow _) hs, intQc_eq 1 hs.le, ite_eq_left rfl, plane_zero_nat n hs.le,
    one_mulChar_neg_one, plane_nat_zero n hs.le,
    intNorm_eq (by rw [show ((((n + 1 : ℕ)) : ℂ) * s).re = (n + 1 : ℕ) * s.re by simp only [Nat.cast_add, Nat.cast_one, Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, zero_mul, sub_zero]]; exact mul_nonneg (Nat.cast_nonneg _) hs.le),
    cpow_neg_nat_mul, gOne]
  have hp := p_ne_zero_complex (p := p)
  have hc := one_sub_inv_p_ne_zero (p := p)
  have hD0 := den_ne_zero (p := p) hs.le n
  have h1 : 1 - (p : ℂ) ^ (-s) / p ≠ 0 := by
    have h := one_sub_pow_div_ne_zero (p := p) hs.le 1
    rw [pow_one] at h; exact h
  have h2 := one_sub_pow_div_ne_zero (p := p) hs.le (n + 1)
  generalize (p : ℂ) ^ (-s) = T at *
  generalize ∑ b ∈ Finset.range (n + 1), (T ^ n / (p : ℂ) ^ 2 * T) ^ b = S1
  generalize ∑ b ∈ Finset.range (n + 1), (T ^ n / (p : ℂ) ^ 2) ^ b = S2
  generalize 1 - (p : ℂ) * (T ^ n / (p : ℂ) ^ 2) ^ (n + 1) = D at *
  generalize 1 - 1 / (p : ℂ) = c at *
  field_simp
  ring
