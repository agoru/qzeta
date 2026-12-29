module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Analysis.Complex.Basic

/-!
# From truncated identities to an identity of power series

A polynomial over `ℚ` that vanishes at every rational point of `(0, 1)` is zero (`eq_zero_of_eval_Ioo`). If for every
`m` the polynomial `D * M_m - R`, with `M_m = ∑_{k=1}^{m} a k X ^ k`, is divisible by `X ^ (m + 1)`, then the
coefficients of the product of `D` and the series `∑ a k X ^ k` are those of `R` (`coeff_identity`). For a bounded
sequence `a` and `|T| < 1`, the series converges and `D(T) * ∑' a k T ^ k = R(T)` (`analytic_identity`), by the Cauchy
product of the two absolutely convergent series.
-/

@[expose] public section

open Polynomial

namespace IgusaCorner

/-- A polynomial over `ℚ` vanishing at every rational point of `(0, 1)` is zero. -/
theorem eq_zero_of_eval_Ioo (P : ℚ[X]) (h : ∀ T : ℚ, 0 < T → T < 1 → P.eval T = 0) : P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.Ioo_infinite (zero_lt_one' ℚ)).mono fun T hT => h T hT.1 hT.2)

/-- The truncation `∑_{k=1}^{m} a k X ^ k`. -/
noncomputable def trunc {R : Type*} [CommRing R] (a : ℕ → R) (m : ℕ) : R[X] :=
  ∑ k ∈ Finset.Icc 1 m, C (a k) * X ^ k

theorem coeff_trunc {R : Type*} [CommRing R] (a : ℕ → R) (m k : ℕ) :
    (trunc a m).coeff k = if 1 ≤ k ∧ k ≤ m then a k else 0 := by
  simp only [trunc, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_Icc]

/-- The sequence `a` with its term of index `0` replaced by `0`. -/
def pos {R : Type*} [Zero R] (a : ℕ → R) (k : ℕ) : R := if 1 ≤ k then a k else 0

/-- From the truncated identities to the identity of the coefficients. -/
theorem coeff_identity {R : Type*} [CommRing R] (D Q : R[X]) (a : ℕ → R)
    (h : ∀ m, ∃ E : R[X], D * trunc a m - Q = X ^ (m + 1) * E) (j : ℕ) :
    ∑ x ∈ Finset.antidiagonal j, D.coeff x.1 * pos a x.2 = Q.coeff j := by
  obtain ⟨E, hE⟩ := h j
  have hc : (D * trunc a j - Q).coeff j = 0 := by
    rw [hE, coeff_X_pow_mul']; simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte]
  rw [coeff_sub, coeff_mul, sub_eq_zero] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [coeff_trunc, pos]
  have : x.2 ≤ j := (Nat.le_add_left _ _).trans_eq (Finset.mem_antidiagonal.mp hx)
  by_cases h1 : 1 ≤ x.2 <;> simp only [h1, ↓reduceIte, this, and_self, mul_zero, and_true]

theorem eval_eq_tsum (P : ℂ[X]) (T : ℂ) : P.eval T = ∑' i, P.coeff i * T ^ i := by
  rw [eval_eq_sum_range, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  intro i hi
  rw [Finset.mem_range, not_lt] at hi
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi), zero_mul]

theorem summable_norm_coeff_mul_pow (P : ℂ[X]) (T : ℂ) : Summable fun i => ‖P.coeff i * T ^ i‖ :=
  summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun i hi => by
    rw [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi), zero_mul, norm_zero]

/-- The analytic identity on the unit disc: `D(T) * ∑' k, pos a k * T ^ k = Q(T)`. -/
theorem analytic_identity (D Q : ℂ[X]) (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1)
    (hcoef : ∀ j, ∑ x ∈ Finset.antidiagonal j, D.coeff x.1 * pos a x.2 = Q.coeff j) {T : ℂ}
    (hT : ‖T‖ < 1) : D.eval T * ∑' k, pos a k * T ^ k = Q.eval T := by
  have hb : ∀ k, ‖pos a k * T ^ k‖ ≤ ‖T‖ ^ k := by
    intro k
    rw [norm_mul, norm_pow]
    refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) ?_
    unfold pos; split_ifs
    · exact ha k
    · simp only [norm_zero, zero_le_one]
  have hsa : Summable fun k => ‖pos a k * T ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (summable_geometric_of_lt_one (norm_nonneg _) hT)
  rw [eval_eq_tsum D, eval_eq_tsum Q,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_coeff_mul_pow D T) hsa]
  refine tsum_congr fun j => ?_
  rw [← hcoef j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [← hx, pow_add]; ring

end IgusaCorner
