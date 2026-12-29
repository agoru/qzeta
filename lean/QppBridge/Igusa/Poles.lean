module

public import QppBridge.Igusa.Rational
public import QppBridge.Igusa.Pole
public import Mathlib.RingTheory.Polynomial.Tower

/-!
# The poles of `Z_0` from the native series

At a point `s0` where the denominator `denZ (p ^ (-s))` has a zero of order `m`, the order of the extension `zetaExt`
is `-m` exactly when the numerator does not vanish there, and at least `1 - m` otherwise (`order_div`). Every
meromorphic extension of `Z_0` has the order of `zetaExt` (`order_eq_zetaExt`). At `s_S = -ν_S / N_S`,
`p ^ (-s_S) = T_S = p ^ (ν_S / N_S)` is a simple zero of the factor `1 - T ^ N_S / p ^ ν_S` and of no other factor when
`δ ≠ n` and `ν_S ≠ N_S` (`denZ_order_one`), and the numerator vanishes at `T_S` exactly when `Q` does: the pole is
the native pole of the series (`series_pole_iff`).
-/

@[expose] public section

open MvPolynomial

namespace IgusaCorner

open Qpp.Igusa QppMathlib

/-- The order of `N / D` where `D` has order `m`: `-m` exactly when `N(s0) ≠ 0`, at least `1 - m` otherwise. -/
theorem order_div {N D : ℂ → ℂ} {s0 : ℂ} (hN : AnalyticAt ℂ N s0) (hD : AnalyticAt ℂ D s0) {m : ℕ}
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

/-- If `τ ^ N_S = p ^ ν` and `ν N ≠ m N_S`, then `τ ^ N ≠ p ^ m`. -/
theorem pow_ne_of_pow {K : Type*} [Field K] [CharZero K] {p NS ν : ℕ} (hp : 2 ≤ p) {τ : K}
    (hτ : τ ^ NS = (p : K) ^ ν) {N m : ℕ} (h : ν * N ≠ m * NS) : τ ^ N ≠ (p : K) ^ m := by
  intro hN
  have e : (p : K) ^ (ν * N) = (p : K) ^ (m * NS) := by
    rw [pow_mul, ← hτ, ← pow_mul, mul_comm NS N, pow_mul, hN, ← pow_mul]
  have e' : p ^ (ν * N) = p ^ (m * NS) := by exact_mod_cast e
  exact h (Nat.pow_right_injective hp e')

theorem factor_ne_zero_iff (hp : 1 < p) (a b : ℕ) (s : ℂ) :
    factor p a b s ≠ 0 ↔ expS p s ^ a ≠ (p : ℂ) ^ b := by
  have hp0 : (p : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.ne_zero_of_lt hp : p ≠ 0))
  unfold factor
  rw [Ne, sub_eq_zero, eq_comm, div_eq_one_iff_eq hp0]

/-- `denZ (p ^ (-s))` is `p ^ n` times the three factors. -/
theorem denZ_expS (n k0 d δ : ℕ) (s : ℂ) :
    denZ p n k0 d δ (expS p s) = (p : ℂ) ^ n * factor p 1 1 s * factor p (k0 * δ) n s *
      factor p (NS k0 d δ) (nuS n k0 d) s := by
  simp only [denZ, factor, pow_one, pow_zero, div_one]

/-- Where the last factor has a simple zero and the others do not vanish, `denZ (p ^ (-s))` has order one. -/
theorem denZ_order_one (hp : 1 < p) {n k0 d δ : ℕ} (hNS : 1 ≤ NS k0 d δ) {s0 : ℂ}
    (h2 : factor p 1 1 s0 ≠ 0) (h3 : factor p (k0 * δ) n s0 ≠ 0)
    (h4 : factor p (NS k0 d δ) (nuS n k0 d) s0 = 0) :
    meromorphicOrderAt (fun s => denZ p n k0 d δ (expS p s)) s0 = ((1 : ℕ) : WithTop ℤ) := by
  have hp0 : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.ne_zero_of_lt hp : p ≠ 0))
  set R : ℂ → ℂ := fun s => (p : ℂ) ^ n * factor p 1 1 s * factor p (k0 * δ) n s
  have hf : (fun s => denZ p n k0 d δ (expS p s)) = R * factor p (NS k0 d δ) (nuS n k0 d) := by
    funext s; rw [denZ_expS]; rfl
  have hR : AnalyticAt ℂ R s0 :=
    (analyticAt_const.mul (analyticAt_factor hp 1 1 s0)).mul (analyticAt_factor hp _ _ s0)
  have hR0 : R s0 ≠ 0 := mul_ne_zero (mul_ne_zero hp0 h2) h3
  rw [hf, meromorphicOrderAt_mul_of_ne_zero hR hR0, (analyticAt_factor hp _ _ s0).meromorphicOrderAt_eq,
    analyticOrderAt_factor_of_eq_zero hp hNS h4]
  rfl

/-- `p ^ (ν / N_S) = T_S`: the value of `p ^ (-s)` at `s_S = -ν / N_S` is the real point `T_S`. -/
theorem expS_sS (NS ν : ℕ) :
    expS p (-((ν : ℂ) / (NS : ℂ))) = ((troot p NS ^ ν : ℝ) : ℂ) := by
  rw [expS, neg_neg, Complex.ofReal_pow, troot, Complex.ofReal_cpow (Nat.cast_nonneg p), ← Complex.cpow_nat_mul]
  congr 1
  push_cast; ring

/-- The quotient `δ = n` of the wall: `ν_S N = n N_S` forces `δ = n`. -/
theorem eq_of_wall {n δ k0 d γ κ ρ : ℕ} (hγ : 1 ≤ γ) (hκ : 1 ≤ κ) (hρ : 1 ≤ ρ) (hk : k0 = γ * κ)
    (hd : d = γ * ρ) (h : (n * κ + ρ) * (k0 * δ) = n * (κ * (k0 * δ + d))) : δ = n := by
  subst hk hd
  have h' : ((n : ℤ) * κ + ρ) * (γ * κ * δ) = n * (κ * (γ * κ * δ + γ * ρ)) := by exact_mod_cast h
  have e : ((γ : ℤ) * κ * ρ) * δ = (γ * κ * ρ) * n := by linear_combination h'
  have e' : (γ * κ * ρ) * δ = (γ * κ * ρ) * n := by exact_mod_cast e
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hγ hκ) hρ) e'

section Pole

variable {p : ℕ} [hpf : Fact p.Prime] {n k0 d δ : ℕ} {h e g t : MvPolynomial (Fin n) ℤ}

/-- Every meromorphic extension of `Z_0` to `ℂ` has the orders of `zetaExt`. -/
theorem order_eq_zetaExt (hnat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t)
    {F : ℂ → ℂ} (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) (x : ℂ) :
    meromorphicOrderAt F x =
      meromorphicOrderAt (zetaExt p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g)) x :=
  meromorphicOrderAt_eq_of_eqOn hF (meromorphicOn_zetaExt hpf.out.one_lt n k0 d δ _ _ _)
    (isOpen_lt continuous_const Complex.continuous_re) (u := 1) (by simp only [Set.mem_ofPred_eq, Complex.one_re, zero_lt_one])
    (fun s hs => (hFZ hs).trans (eqOn_zetaExt hnat hc hs).symm) x

theorem one_sub_inv_mul_ne_zero {K : Type*} [Field K] {c x : K} (hc : c ≠ 0) (h : x ≠ c) : 1 - c⁻¹ * x ≠ 0 := by
  intro h0; apply h
  have : c⁻¹ * x = 1 := by linear_combination -h0
  field_simp at this; exact this

theorem corner_sizes (hc : FormedCorner p n k0 d δ h e g t) :
    1 ≤ Nat.gcd k0 d ∧ 1 ≤ kappa k0 d ∧ 1 ≤ rho k0 d ∧ k0 = Nat.gcd k0 d * kappa k0 d ∧
      d = Nat.gcd k0 d * rho k0 d ∧ 1 ≤ NS k0 d δ ∧ 1 ≤ nuS n k0 d := by
  have hk := hc.two_le_k0
  have hd := hc.one_le_d
  have hδ := hc.one_le_delta
  have hγ : 1 ≤ Nat.gcd k0 d := Nat.gcd_pos_of_pos_right _ hd
  have hκ : 1 ≤ kappa k0 d := Nat.div_pos (Nat.gcd_le_left d (Nat.zero_lt_of_lt hk)) hγ
  have hρ : 1 ≤ rho k0 d := Nat.div_pos (Nat.gcd_le_right k0 hd) hγ
  refine ⟨hγ, hκ, hρ, (Nat.mul_div_cancel' (Nat.gcd_dvd_left k0 d)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right k0 d)).symm, ?_, ?_⟩
  · simp only [NS]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_zero_of_lt hκ)
      (Nat.ne_zero_of_lt (Nat.le_add_left_of_le hd)))
  · simp only [nuS]; exact Nat.le_add_left_of_le hρ

/-- The series `D * lineSeries μ = Q` of the corner. -/
theorem corner_series (hnat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t) :
    ((gD (Polynomial ℚ) p n k0 d δ Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) * lineSeries (cornerLine hc) =
      gQ (Polynomial ℚ) p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) Polynomial.X := by
  ext j
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, ← corner_coeff hnat hc j]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.coeff_coe, lineSeries, PowerSeries.coeff_mk]
  congr 1
  unfold pos lineSeq
  rcases Nat.eq_zero_or_pos x.2 with h0 | h0
  · simp only [h0, lt_self_iff_false, ↓reduceDIte, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte]
  · simp only [h0, ↓reduceDIte, Nat.one_le_iff_ne_zero.mpr h0.ne', ↓reduceIte]

/-- At `s_S`, for `δ ≠ n` and `ν_S ≠ N_S`, every meromorphic extension of `Z_0` has a pole exactly when the native
series of the corner has its pole at `T_S`. -/
theorem order_sS_neg_iff (hnat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t)
    (hδ : δ ≠ n) (hν : nuS n k0 d ≠ NS k0 d δ) {F : ℂ → ℂ} (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 ↔
      series_pole_over_at (cornerLine hc) (nuS n k0 d) (NS k0 d δ) p := by
  have hp := hpf.out
  obtain ⟨hγ, hκ, hρ, hkγ, hdγ, hNS, hν1⟩ := corner_sizes hc
  have hτ := expS_sS (p := p) (NS k0 d δ) (nuS n k0 d)
  have hTSr := troot_pow_nu_pow hp hNS (nuS n k0 d)
  have hτpow : (expS p (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ)))) ^ NS k0 d δ = (p : ℂ) ^ nuS n k0 d := by
    rw [hτ, ← Complex.ofReal_pow, hTSr]; push_cast; rfl
  have hwall : nuS n k0 d * (k0 * δ) ≠ n * NS k0 d δ := fun hh =>
    hδ (eq_of_wall hγ hκ hρ hkγ hdγ hh)
  have f2 := (factor_ne_zero_iff hp.one_lt 1 1 _).mpr (pow_ne_of_pow (N := 1) (m := 1) hp.two_le hτpow
    (by rw [Nat.mul_one, Nat.one_mul]; exact hν))
  have f3 := (factor_ne_zero_iff hp.one_lt (k0 * δ) n _).mpr (pow_ne_of_pow hp.two_le hτpow hwall)
  have f4 : factor p (NS k0 d δ) (nuS n k0 d) (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) = 0 := by
    by_contra h4; exact (factor_ne_zero_iff hp.one_lt _ _ _).mp h4 hτpow
  have hDo := denZ_order_one (n := n) hp.one_lt hNS f2 f3 f4
  have hN : AnalyticAt ℂ (fun s => cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g)
      (expS p s)) (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) :=
    analyticAt_comp_expS hp.one_lt (fun T => (differentiable_cornerNumerator p n k0 d δ _ _ _).analyticAt T) _
  have hD : AnalyticAt ℂ (fun s => denZ p n k0 d δ (expS p s)) (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) :=
    analyticAt_comp_expS hp.one_lt (fun T => (differentiable_denZ p n k0 d δ).analyticAt T) _
  have hdiv := order_div hN hD hDo
  rw [order_eq_zetaExt hnat hc hF hFZ]
  have hz : zetaExt p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) = fun s =>
      cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) (expS p s) /
        denZ p n k0 d δ (expS p s) := rfl
  rw [hz]
  have hneg : meromorphicOrderAt (fun s => cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g)
      (U1 p n k0 d h g) (expS p s) / denZ p n k0 d δ (expS p s)) (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 ↔
      cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g)
        (expS p (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ)))) ≠ 0 := by
    constructor
    · intro hlt h0
      have := (hdiv.2 h0).trans_lt hlt
      norm_num at this
    · intro hne
      rw [hdiv.1.mpr hne]
      decide
  rw [hneg]
  -- the series side
  set D₁ : Polynomial ℚ := -Polynomial.C (((p : ℚ) ^ nuS n k0 d)⁻¹) * Polynomial.C ((p : ℚ) ^ n) *
    (1 - Polynomial.X) * (1 - Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X) *
    (1 - Polynomial.C (((p : ℚ) ^ n)⁻¹) * Polynomial.X ^ (k0 * δ))
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hC : Polynomial.C (((p : ℚ) ^ nuS n k0 d)⁻¹) * Polynomial.C ((p : ℚ) ^ nuS n k0 d) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero _ hpq), Polynomial.C_1]
  have hDfac : gD (Polynomial ℚ) p n k0 d δ Polynomial.X =
      (Polynomial.X ^ NS k0 d δ - Polynomial.C ((p : ℚ) ^ nuS n k0 d)) * D₁ := by
    simp only [gD, gxc, gXE, gXS, cq, Polynomial.algebraMap_eq, D₁]
    linear_combination (-(Polynomial.C ((p : ℚ) ^ n) * (1 - Polynomial.X) *
      (1 - Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X) *
      (1 - Polynomial.C (((p : ℚ) ^ n)⁻¹) * Polynomial.X ^ (k0 * δ)))) * hC
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hD₁ : Polynomial.aeval (troot p (NS k0 d δ) ^ nuS n k0 d) D₁ ≠ 0 := by
    simp only [D₁, map_mul, map_neg, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      eq_ratCast]
    push_cast
    have e1 := pow_ne_of_pow (N := 1) (m := 0) hp.two_le hTSr (by
      rw [Nat.mul_one, Nat.zero_mul]; exact Nat.ne_zero_of_lt hν1)
    have e2 := pow_ne_of_pow (N := 1) (m := 1) hp.two_le hTSr (by rw [Nat.mul_one, Nat.one_mul]; exact hν)
    simp only [pow_one, pow_zero] at e1 e2
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hpr))
    · exact pow_ne_zero _ hpr
    · exact sub_ne_zero.mpr (Ne.symm e1)
    · exact one_sub_inv_mul_ne_zero hpr e2
    · exact one_sub_inv_mul_ne_zero (pow_ne_zero _ hpr) (pow_ne_of_pow hp.two_le hTSr hwall)
  rw [series_pole_iff hp hNS hν1 (cornerLine hc) _ D₁ _ hDfac hD₁ (corner_series hnat hc)]
  -- `Q(T_S) = -T_S Num(T_S)`
  have hQ : ((Polynomial.aeval (troot p (NS k0 d δ) ^ nuS n k0 d)
      (gQ (Polynomial ℚ) p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) Polynomial.X) : ℝ) : ℂ) =
      -(expS p (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ)))) *
        cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g)
          (expS p (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ)))) := by
    rw [← gL_sub_gR_complex, hτ, ← Complex.coe_algebraMap, ← Polynomial.aeval_algebraMap_apply, map_gQ,
      Polynomial.aeval_X, Complex.coe_algebraMap]
    have hXS : gXS ℂ p n k0 d δ ((troot p (NS k0 d δ) ^ nuS n k0 d : ℝ) : ℂ) = 1 := by
      simp only [gXS, cq, eq_ratCast]
      rw [← Complex.ofReal_pow, hTSr]
      push_cast
      exact inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
    unfold gQ
    rw [hXS]
    ring
  have hτ0 : expS p (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) ≠ 0 := expS_ne_zero hp.one_lt _
  rw [← Complex.ofReal_ne_zero (z := Polynomial.aeval _ _), hQ, neg_mul, neg_ne_zero]
  exact ⟨fun h => mul_ne_zero hτ0 h, fun h => right_ne_zero_of_mul h⟩

/-- A Q++ theorem of the corner, whose hypotheses are those of the Q++ statement and whose conclusion `Φ` reads
`n`, `δ`, `ν_S`, `N_S`, `p`, the line `μ` and the count `S1`, holds at the formed corner. -/
theorem apply_native {Φ : ℕ → ℕ → ℕ → ℕ → ℕ → Line → ℕ → Prop}
    (H : ∀ (n k0 d delta p gamma kappa rho N NS nuS pm r : ℕ) (h e g t : ZPoly r n) (S1 C1 U1 : ℕ) (mu : Line) (aa sa bb sb : Seq), (2 ≤ n) → (2 ≤ k0) → (1 ≤ d) → (1 ≤ delta) → (2 ≤ p) → (prime p) → (1 ≤ gamma) → (1 ≤ kappa) → (1 ≤ rho) → (k0 = gamma * kappa) → (d = gamma * rho) → (coprime kappa rho) → (coprime gamma p) → (N = k0 * delta) → (NS = kappa * (N + d)) → (nuS = n * kappa + rho) → (1 ≤ pm) → (pm + (1 : ℕ) = p) → (1 ≤ r) → (form h delta) → (form g (N + d)) → (order t (N + d + (1 : ℕ))) → (1 ≤ S1) → (1 ≤ C1) → (1 ≤ U1) → (classes_mod S1 h p) → (classes_with_mod C1 h g p) → (units_with_power_mod U1 h g gamma p) → (∀ x : Class n, (on_mod x h p) → (lifts_mod x h p)) → (∀ x : Class n, ((on_mod x h p) ∧ (on_mod x g p)) → (meets_and_mod x h g p)) → (poincare_power_unit_plus_tail_at mu h k0 e g t p) → (∀ (b : ℕ+), kappa * (b : ℕ) + (sa b : ℕ) = rho * (aa b : ℕ)) → (∀ (b : ℕ+), (sa b : ℕ) ≤ rho) → (∀ (a : ℕ+), rho * (a : ℕ) + (sb a : ℕ) = kappa * (bb a : ℕ)) → (∀ (a : ℕ+), (sb a : ℕ) ≤ kappa) → Φ n delta nuS NS p mu S1) (hc : FormedCorner p n k0 d δ h e g t) :
    Φ n δ (nuS n k0 d) (NS k0 d δ) p (cornerLine hc) (S1 p n h) := by
  have hn2 := hc.two_le_n
  have hk2 := hc.two_le_k0
  have hd := hc.one_le_d
  have hδ := hc.one_le_delta
  have hp := hpf.out
  have hp2 := hp.two_le
  have hn : 1 ≤ n := Nat.le_of_succ_le hn2
  set a0 : Fin n := ⟨0, hn⟩
  set r := cornerLen h e g t with hr
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hrh : h.support.card ≤ r := by
    rw [hr, cornerLen]
    exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
  have hre : e.support.card ≤ r := by
    rw [hr, cornerLen]
    exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_left _ _)))
  have hrg : g.support.card ≤ r := by
    rw [hr, cornerLen]
    exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_left _ _))
  have hrt : t.support.card ≤ r := by
    rw [hr, cornerLen]
    exact Nat.le_add_right_of_le (Nat.le_add_left _ _)
  have hh := constantCoeff_of_homogeneous hc.h_homogeneous hδ
  have hg := constantCoeff_of_homogeneous hc.g_homogeneous (Nat.le_add_left_of_le hd)
  have ht := constantCoeff_of_order (Nat.le_add_left 1 (k0 * δ + d)) hc.t_order
  have he := hc.e_constantCoeff
  have pad : ∀ k, 1 ≤ k → Finsupp.single a0 k ≠ 0 := fun k hk => Finsupp.single_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  obtain ⟨hγ, hκ, hρ, hkγ, hdγ, -, -⟩ := corner_sizes hc
  have hcop : Qpp.Igusa.coprime (kappa k0 d) (rho k0 d) :=
    coprime_of_nat hκ hρ (Nat.coprime_div_gcd_div_gcd hγ)
  have hcopγ : Qpp.Igusa.coprime (Nat.gcd k0 d) p := coprime_of_nat hγ (Nat.le_of_succ_le hp2) hc.coprime
  have hclS := classes_mod_S1 (p := p) a0 h hh hr1 hrh (pad δ hδ) hn
  have hclC := classes_with_mod_C1 (p := p) a0 h g hh hg hr1 hrh hrg (pad δ hδ) (pad (k0 * δ + d) (Nat.le_add_left_of_le hd)) hn
  have hclU := units_with_power_mod_U1 (p := p) a0 k0 d hd h g hh hg hr1 hrh hrg (pad δ hδ)
    (pad (k0 * δ + d) (Nat.le_add_left_of_le hd)) hn
  exact H n k0 d δ p (Nat.gcd k0 d) (kappa k0 d) (rho k0 d) (k0 * δ) (NS k0 d δ) (nuS n k0 d)
    (p - 1) r (zpolyOf a0 h r (Finsupp.single a0 δ)) (zpolyOf a0 e r (Finsupp.single a0 1))
    (zpolyOf a0 g r (Finsupp.single a0 (k0 * δ + d))) (zpolyOf a0 t r (Finsupp.single a0 (k0 * δ + d + 1)))
    (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) (cornerLine hc)
    (seqA (kappa k0 d) (rho k0 d)) (seqS (kappa k0 d) (rho k0 d) hρ) (seqA (rho k0 d) (kappa k0 d))
    (seqS (rho k0 d) (kappa k0 d) hκ)
    hn2 hk2 hd hδ hp2 (prime_of_nat hp) hγ hκ hρ hkγ hdγ hcop hcopγ rfl rfl rfl (Nat.sub_pos_of_lt hp2)
    (Nat.sub_add_cancel (Nat.le_of_succ_le hp2)) hr1
    (form_zpolyOf a0 hc.h_homogeneous hδ hr1 hn) (form_zpolyOf a0 hc.g_homogeneous (Nat.le_add_left_of_le hd) hr1 hn)
    (order_zpolyOf a0 (Nat.le_add_left 1 _) hc.t_order hr1 hn)
    ((Qpp.Igusa.classes_mod_iff _ _ _).mp hclS).2.2.1 ((Qpp.Igusa.classes_with_mod_iff _ _ _ _).mp hclC).2.2.1
    ((Qpp.Igusa.units_with_power_mod_iff _ _ _ _ _).mp hclU).2.2.1
    hclS hclC hclU
    (lifts_mod_of_smooth a0 h hh hr1 hrh (pad δ hδ) hn hc.smooth)
    (meets_and_mod_of_transversal a0 h g hh hg hr1 hrh hrg (pad δ hδ) (pad _ (Nat.le_add_left_of_le hd)) hn hc.transversal)
    (poincare_muLine a0 h e g t hh he hg ht (constantCoeff_F hc) hr1 hrh hre hrg hrt (pad δ hδ) (pad 1 le_rfl)
      (pad _ (Nat.le_add_left_of_le hd)) (pad _ (Nat.le_add_left 1 _)) hn (Nat.le_of_succ_le hk2))
    (seqA_tie _ _ hρ) (seqS_le _ _ hρ) (seqA_tie _ _ hκ) (seqS_le _ _ hκ)

/-- `h` has a zero in `𝔽_p ^ n` other than the origin exactly when `S1 ≥ 2`. -/
theorem two_le_S1_iff (hh : constantCoeff h = 0) :
    2 ≤ S1 p n h ↔ ∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 := by
  have h0 : aeval (0 : Fin n → ZMod p) h = 0 := by simp only [aeval_zero, algebraMap_int_eq, hh, eq_intCast, Int.cast_zero]
  rw [S1, Nat.card_eq_fintype_card]
  show 1 < _ ↔ _
  rw [Fintype.one_lt_card_iff_nontrivial, nontrivial_iff_exists_ne (⟨0, h0⟩ : {x : Fin n → ZMod p // aeval x h = 0})]
  constructor
  · rintro ⟨⟨x, hx⟩, hne⟩
    exact ⟨x, fun h' => hne (Subtype.ext h'), hx⟩
  · rintro ⟨x, hne, hx⟩
    exact ⟨⟨x, hx⟩, fun h' => hne (congrArg Subtype.val h')⟩

/-- Above the wall, `n < δ`, the candidate pole lies left of `-1`: `ν_S < N_S`. -/
theorem nuS_lt_NS_of_above (hc : FormedCorner p n k0 d δ h e g t) (hδ : n < δ) : nuS n k0 d < NS k0 d δ := by
  obtain ⟨-, hκ, -, -, -, -, -⟩ := corner_sizes hc
  have hk2 := hc.two_le_k0
  have h1 : n < k0 * δ := lt_of_lt_of_le hδ (Nat.le_mul_of_pos_left δ (Nat.zero_lt_of_lt hk2))
  have h2 : rho k0 d ≤ d := Nat.div_le_self d _
  have h3 : kappa k0 d * n < kappa k0 d * (k0 * δ) := Nat.mul_lt_mul_of_pos_left h1 hκ
  have h4 : d ≤ kappa k0 d * d := Nat.le_mul_of_pos_left d hκ
  simp only [nuS, NS]
  rw [Nat.mul_add, Nat.mul_comm n]
  exact Nat.add_lt_add_of_lt_of_le h3 (h2.trans h4)

/-- `pole`, from the Q++ theorems `rational` and `pole`. -/
theorem pole_of_native (hrat : Qpp.Igusa.thm_igusa_rational.statement)
    (hpole : Qpp.Igusa.thm_igusa_pole.statement) (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ < n)
    (hν : nuS n k0 d < NS k0 d δ) (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 ↔
      ∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 := by
  rw [order_sS_neg_iff hrat hc hδ.ne hν.ne hF hFZ,
    ← two_le_S1_iff (constantCoeff_of_homogeneous hc.h_homogeneous hc.one_le_delta)]
  exact apply_native (Φ := fun n delta nuS NS p mu S1 =>
    delta < n → nuS < NS → (series_pole_over_at mu nuS NS p ↔ 2 ≤ S1)) hpole hc hδ hν

/-- `above`, from the Q++ theorems `rational` and `above`. -/
theorem above_of_native (hrat : Qpp.Igusa.thm_igusa_rational.statement)
    (habove : Qpp.Igusa.thm_igusa_above.statement) (hc : FormedCorner p n k0 d δ h e g t) (hδ : n < δ)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 ↔
      ∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 := by
  have hν := nuS_lt_NS_of_above hc hδ
  rw [order_sS_neg_iff hrat hc hδ.ne' hν.ne hF hFZ,
    ← two_le_S1_iff (constantCoeff_of_homogeneous hc.h_homogeneous hc.one_le_delta)]
  exact apply_native (Φ := fun n delta nuS NS p mu S1 =>
    n < delta → nuS < NS → (series_pole_over_at mu nuS NS p ↔ 2 ≤ S1)) habove hc hδ hν

/-- `alwaysPole`, from the Q++ theorems `rational` and `everyprime`. -/
theorem everyprime_of_native (hrat : Qpp.Igusa.thm_igusa_rational.statement)
    (hevery : Qpp.Igusa.thm_igusa_everyprime.statement) (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ < n)
    (hν : nuS n k0 d < NS k0 d δ) (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 := by
  rw [order_sS_neg_iff hrat hc hδ.ne hν.ne hF hFZ]
  exact apply_native (Φ := fun n delta nuS NS p mu S1 =>
    delta < n → nuS < NS → series_pole_over_at mu nuS NS p) hevery hc hδ hν

end Pole

end IgusaCorner
