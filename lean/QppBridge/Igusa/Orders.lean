module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The orders of a rational function of `p ^ (-s)`

With `E s = p ^ (-s)`, entire with the derivative `-log p * E s`, never zero: a factor `1 - E s ^ a / p ^ b`, `a ≥ 1`,
has a simple zero wherever it vanishes (`analyticOrderAt_factor`). A quotient of two polynomials in `E s` is
meromorphic on `ℂ` (`meromorphicOn_ratE`), and every meromorphic function on `ℂ` that agrees with it on a nonempty
open set has its order at every point (`meromorphicOrderAt_eq_of_eqOn`): the identity theorem on the connected `ℂ`.
-/

@[expose] public section

open Filter Topology

namespace IgusaCorner

variable {p : ℕ}

/-- `E s = p ^ (-s)`. -/
noncomputable def expS (p : ℕ) (s : ℂ) : ℂ := (p : ℂ) ^ (-s)

theorem expS_eq (hp : 1 < p) (s : ℂ) : expS p s = Complex.exp (-Complex.log p * s) := by
  rw [expS, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.ne_zero_of_lt hp : p ≠ 0))]; ring_nf

theorem log_p_ne_zero (hp : 1 < p) : Complex.log (p : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  exact_mod_cast (Real.log_pos (by exact_mod_cast hp)).ne'

theorem expS_ne_zero (hp : 1 < p) (s : ℂ) : expS p s ≠ 0 := by
  rw [expS_eq hp]; exact Complex.exp_ne_zero _

theorem analyticAt_expS (hp : 1 < p) (s : ℂ) : AnalyticAt ℂ (expS p) s := by
  have : expS p = fun s => Complex.exp (-Complex.log p * s) := funext (expS_eq hp)
  rw [this]; exact AnalyticAt.cexp' (AnalyticAt.fun_mul analyticAt_const analyticAt_id)

theorem hasDerivAt_expS (hp : 1 < p) (s : ℂ) :
    HasDerivAt (expS p) (-Complex.log p * expS p s) s := by
  have : expS p = fun s => Complex.exp (-Complex.log p * s) := funext (expS_eq hp)
  rw [this]
  have h1 : HasDerivAt (fun x : ℂ => -Complex.log p * x) (-Complex.log p * 1) s :=
    (hasDerivAt_id' s).const_mul _
  convert h1.cexp using 1; ring

/-- The factor `1 - E s ^ a / p ^ b`. -/
noncomputable def factor (p a b : ℕ) (s : ℂ) : ℂ := 1 - expS p s ^ a / (p : ℂ) ^ b

theorem analyticAt_factor (hp : 1 < p) (a b : ℕ) (s : ℂ) : AnalyticAt ℂ (factor p a b) s := by
  unfold factor
  exact analyticAt_const.sub (((analyticAt_expS hp s).pow a).div analyticAt_const
    (pow_ne_zero _ (by exact_mod_cast (Nat.ne_zero_of_lt hp : p ≠ 0))))

theorem hasDerivAt_factor (hp : 1 < p) (a b : ℕ) (s : ℂ) :
    HasDerivAt (factor p a b) (a * Complex.log p * (expS p s ^ a / (p : ℂ) ^ b)) s := by
  unfold factor
  have h := (((hasDerivAt_expS hp s).pow a).div_const ((p : ℂ) ^ b)).const_sub 1
  convert h using 1
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [CharP.cast_eq_zero, zero_mul, pow_zero, one_div, zero_tsub, mul_one, neg_mul, mul_neg, neg_zero, zero_div]
  · rw [show expS p s ^ a = expS p s ^ (a - 1) * expS p s by rw [← pow_succ]; congr 1; exact (Nat.sub_add_cancel ha).symm]
    ring

/-- A factor that vanishes at `s` has a simple zero there. -/
theorem analyticOrderAt_factor_of_eq_zero (hp : 1 < p) {a b : ℕ} (ha : 1 ≤ a) {s : ℂ}
    (hs : factor p a b s = 0) : analyticOrderAt (factor p a b) s = 1 := by
  have hd := (hasDerivAt_factor hp a b s).deriv
  have hval : expS p s ^ a / (p : ℂ) ^ b = 1 := by
    unfold factor at hs; linear_combination -hs
  have hne : deriv (factor p a b) s ≠ 0 := by
    rw [hd, hval, mul_one]
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_zero_of_lt ha : a ≠ 0)) (log_p_ne_zero hp)
  have h := (analyticAt_factor hp a b s).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hne
  simp only [hs, sub_zero] at h; exact h

theorem analyticOrderAt_factor_of_ne_zero (hp : 1 < p) {a b : ℕ} {s : ℂ}
    (hs : factor p a b s ≠ 0) : analyticOrderAt (factor p a b) s = 0 :=
  (analyticAt_factor hp a b s).analyticOrderAt_eq_zero.mpr hs

/-- A polynomial expression in `E s` is entire: here, any function of the form `P ∘ E` with `P` entire. -/
theorem analyticAt_comp_expS (hp : 1 < p) {P : ℂ → ℂ} (hP : ∀ T, AnalyticAt ℂ P T) (s : ℂ) :
    AnalyticAt ℂ (fun s => P (expS p s)) s :=
  (hP (expS p s)).comp (analyticAt_expS hp s)

/-- The identity theorem: two meromorphic functions on `ℂ` that agree on a nonempty open set have the same order
at every point. -/
theorem meromorphicOrderAt_eq_of_eqOn {F G : ℂ → ℂ} (hF : MeromorphicOn F Set.univ)
    (hG : MeromorphicOn G Set.univ) {U : Set ℂ} (hU : IsOpen U) {u : ℂ} (hu : u ∈ U) (hFG : Set.EqOn F G U)
    (x : ℂ) : meromorphicOrderAt F x = meromorphicOrderAt G x := by
  have hH : MeromorphicOn (F - G) Set.univ := hF.sub hG
  have h0 : meromorphicOrderAt (F - G) u = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hu)] with y hy
    simp only [Pi.sub_apply, hFG hy, sub_self]
  have hx := hH.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (Set.mem_univ u)
    (Set.mem_univ x) h0
  rw [meromorphicOrderAt_eq_top_iff] at hx
  apply meromorphicOrderAt_congr
  filter_upwards [hx] with y hy
  exact sub_eq_zero.mp hy

end IgusaCorner
