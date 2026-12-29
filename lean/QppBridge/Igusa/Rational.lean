module

public import QppBridge.Igusa.Corner
public import QppBridge.Igusa.Series
public import QppBridge.Igusa.Orders
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The rational form of `Z_0`

The numerator and the denominator of `Z_0` are written once over any commutative `ℚ`-algebra (`gL`, `gR`, `gD`, `gQ`),
so that an algebra map carries them (`map_gL`, ...): over `ℚ` they are the two sides of the rational identity of the
Q++ statement, over `ℚ[X]` they are polynomials, over `ℂ` they give `cornerNumerator` (`gL_sub_gR_complex`). The truncated
identities of the line, true at every rational point of `(0, 1)`, are identities of polynomials, hence an identity of
power series (`coeff_identity`), hence the analytic identity `D(T) M(T) = Q(T)` on the unit disc, which with Denef's
relation gives `rational`.
-/

@[expose] public section

open MvPolynomial

namespace IgusaCorner

section Generic

variable (R : Type*) [CommRing R] [Algebra ℚ R] (p n k0 d δ : ℕ)

/-- The constant `x` of `ℚ` in `R`. -/
noncomputable abbrev cq (x : ℚ) : R := algebraMap ℚ R x

/-- `P1(T) = ∑_{b=1}^{ρ} T ^ (N a(b) + k0 b) / p ^ (n a(b) + b)`, `a(b) = ⌊κ b / ρ⌋ + 1`. -/
noncomputable def gP1 (T : R) : R :=
  ∑ b ∈ Finset.Icc 1 (rho k0 d), cq R (((p : ℚ) ^ (n * (kappa k0 d * b / rho k0 d + 1) + b))⁻¹) *
    T ^ (k0 * δ * (kappa k0 d * b / rho k0 d + 1) + k0 * b)

/-- `P2(T) = ∑_{a=1}^{κ} T ^ ((N + d) a) / p ^ (n a + b(a))`, `b(a) = ⌊ρ a / κ⌋ + 1`. -/
noncomputable def gP2 (T : R) : R :=
  ∑ a ∈ Finset.Icc 1 (kappa k0 d), cq R (((p : ℚ) ^ (n * a + (rho k0 d * a / kappa k0 d + 1)))⁻¹) *
    T ^ ((k0 * δ + d) * a)

/-- `X_E = T ^ N / p ^ n`. -/
noncomputable def gXE (T : R) : R := cq R (((p : ℚ) ^ n)⁻¹) * T ^ (k0 * δ)

/-- `X_S = T ^ N_S / p ^ ν_S`. -/
noncomputable def gXS (T : R) : R := cq R (((p : ℚ) ^ nuS n k0 d)⁻¹) * T ^ NS k0 d δ

/-- `x_c = 1 - T / p`. -/
noncomputable def gxc (T : R) : R := 1 - cq R ((p : ℚ)⁻¹) * T

variable (S1 C1 U1 : ℕ)

/-- The side `L` of the numerator. -/
noncomputable def gL (T : R) : R :=
  T ^ (k0 * δ) * (1 - gXS R p n k0 d δ T) * gxc R p T
    + cq R ((p : ℚ) - 1) * cq R (S1 : ℚ) * gP1 R p n k0 d δ T * gxc R p T
    + cq R (S1 : ℚ) * (cq R (p : ℚ) * gP2 R p n k0 d δ T + cq R ((p : ℚ) - 1) * gXS R p n k0 d δ T)
      * (1 - gXE R p n k0 δ T) * gxc R p T
    + cq R (U1 : ℚ) * gXS R p n k0 d δ T * (1 - T) * (1 - gXE R p n k0 δ T)
    + cq R (p : ℚ) * (1 - T) * gP2 R p n k0 d δ T * (1 - gXE R p n k0 δ T)

/-- The side `R` of the numerator. -/
noncomputable def gR (T : R) : R :=
  cq R (S1 : ℚ) * gXE R p n k0 δ T * (1 - gXS R p n k0 d δ T) * gxc R p T
    + cq R ((p : ℚ) - 1) * gP1 R p n k0 d δ T * gxc R p T
    + (cq R (p : ℚ) * gP2 R p n k0 d δ T + cq R ((p : ℚ) - 1) * gXS R p n k0 d δ T)
      * (1 - gXE R p n k0 δ T) * gxc R p T
    + cq R ((p : ℚ) - 1) * cq R (S1 : ℚ) * gXS R p n k0 d δ T * (1 - T) * (1 - gXE R p n k0 δ T)
    + cq R (p : ℚ) * cq R (C1 : ℚ) * (1 - T) * gP2 R p n k0 d δ T * (1 - gXE R p n k0 δ T)

/-- The denominator `D = p ^ n (1 - T) x_c x_E x_S` of the series `M`. -/
noncomputable def gD (T : R) : R :=
  cq R ((p : ℚ) ^ n) * (1 - T) * gxc R p T * (1 - gXE R p n k0 δ T) * (1 - gXS R p n k0 d δ T)

/-- The numerator `Q = T (x_c x_E x_S + R - L)` of the series `M`. -/
noncomputable def gQ (T : R) : R :=
  T * (gxc R p T * (1 - gXE R p n k0 δ T) * (1 - gXS R p n k0 d δ T) + gR R p n k0 d δ S1 C1 T
    - gL R p n k0 d δ S1 U1 T)

end Generic

section Maps

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
  (p n k0 d δ S1 C1 U1 : ℕ) (T : R)

theorem map_gD : φ (gD R p n k0 d δ T) = gD S p n k0 d δ (φ T) := by
  simp only [gD, map_pow, map_natCast, gxc, gXE, gXS, map_mul, map_sub, map_one, AlgHom.commutes]

theorem map_gQ : φ (gQ R p n k0 d δ S1 C1 U1 T) = gQ S p n k0 d δ S1 C1 U1 (φ T) := by
  simp only [gQ, gxc, gXE, gXS, gR, map_natCast, map_sub, map_one, gP1, gP2, gL, map_mul, map_add, AlgHom.commutes, map_pow, map_sum]

end Maps

/-- Over `ℂ`, `L - R` is `cornerNumerator`. -/
theorem gL_sub_gR_complex (p n k0 d δ S1 C1 U1 : ℕ) (T : ℂ) :
    gL ℂ p n k0 d δ S1 U1 T - gR ℂ p n k0 d δ S1 C1 T = cornerNumerator p n k0 d δ S1 C1 U1 T := by
  have h1 : gP1 ℂ p n k0 d δ T = P1 p n k0 d δ T := by
    unfold gP1 P1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [cq, eq_ratCast]; push_cast; rw [div_eq_mul_inv, mul_comm]
  have h2 : gP2 ℂ p n k0 d δ T = P2 p n k0 d δ T := by
    unfold gP2 P2
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cq, eq_ratCast]; push_cast; rw [div_eq_mul_inv, mul_comm]
  simp only [gL, gR, gxc, gXE, gXS, h1, h2, cornerNumerator, cq, eq_ratCast]
  push_cast
  ring

/-- A sum over the positive counts of `1..K` is the sum over `1..K`. -/
theorem pnat_sum {β : Type*} [AddCommMonoid β] (K : ℕ) (g : ℕ → β) :
    ∑ j ∈ ((Finset.Icc 1 K).subtype (fun n => 1 ≤ n) : Finset ℕ+), g (j : ℕ) = ∑ j ∈ Finset.Icc 1 K, g j :=
  Finset.sum_subtype_of_mem g (fun n hn => (Finset.mem_Icc.1 hn).1)

/-- The native `P1` at the readout `seqA κ ρ` is `gP1`. -/
theorem native_P1 (p n k0 d δ : ℕ) (T : ℚ) :
    ∑ b ∈ ((Finset.Icc 1 (rho k0 d)).subtype (fun n => 1 ≤ n) : Finset ℕ+),
      T ^ (k0 * δ * (seqA (kappa k0 d) (rho k0 d) b : ℕ) + k0 * (b : ℕ)) /
        (p : ℚ) ^ (n * (seqA (kappa k0 d) (rho k0 d) b : ℕ) + (b : ℕ)) = gP1 ℚ p n k0 d δ T := by
  rw [gP1, ← pnat_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [seqA, PNat.mk_coe, cq, Algebra.algebraMap_self, RingHom.id_apply]
  rw [div_eq_mul_inv, mul_comm]
  rfl

/-- The native `P2` at the readout `seqA ρ κ` is `gP2`. -/
theorem native_P2 (p n k0 d δ : ℕ) (T : ℚ) :
    ∑ a ∈ ((Finset.Icc 1 (kappa k0 d)).subtype (fun n => 1 ≤ n) : Finset ℕ+),
      T ^ ((k0 * δ + d) * (a : ℕ)) / (p : ℚ) ^ (n * (a : ℕ) + (seqA (rho k0 d) (kappa k0 d) a : ℕ)) =
      gP2 ℚ p n k0 d δ T := by
  rw [gP2, ← pnat_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [seqA, PNat.mk_coe, cq, Algebra.algebraMap_self, RingHom.id_apply]
  rw [div_eq_mul_inv, mul_comm]
  rfl

/-- The sequence of a line, `0` at the index `0`. -/
def lineSeq (μ : Qpp.Igusa.Line) (k : ℕ) : ℚ := if hk : 1 ≤ k then (μ ⟨k, hk⟩ : ℚ) else 0

theorem native_mu_sum (μ : Qpp.Igusa.Line) (m : ℕ) (T : ℚ) :
    ∑ k ∈ ((Finset.Icc 1 m).subtype (fun n => 1 ≤ n) : Finset ℕ+), (μ k : ℚ) * T ^ (k : ℕ) =
      ∑ k ∈ Finset.Icc 1 m, lineSeq μ k * T ^ k := by
  rw [← pnat_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [lineSeq, k.2, ↓reduceDIte]
  rfl

/-- The polynomial `∑ wt l X ^ (dg l - 1)` of a native `Poly`. -/
noncomputable def polyOf {r : ℕ} (H : Qpp.Igusa.Poly r) : Polynomial ℚ :=
  ∑ l, Polynomial.C (H.wt l : ℚ) * Polynomial.X ^ ((H.dg l : ℕ) - 1)

theorem eval_polyOf {r : ℕ} (H : Qpp.Igusa.Poly r) (m : ℕ) (T : ℚ) :
    T ^ (m + 1) * (polyOf H).eval T = T ^ m * ∑ l, (H.wt l : ℚ) * T ^ (H.dg l : ℕ) := by
  simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : (H.dg l : ℕ) = ((H.dg l : ℕ) - 1) + 1 := (Nat.sub_add_cancel (H.dg l).2).symm
  conv_rhs => rw [h1]
  ring

theorem eval_gD (p n k0 d δ : ℕ) (T : ℚ) :
    (gD (Polynomial ℚ) p n k0 d δ Polynomial.X).eval T = gD ℚ p n k0 d δ T := by
  rw [← Polynomial.coe_aeval_eq_eval, map_gD, Polynomial.aeval_X]

theorem eval_gQ (p n k0 d δ S1 C1 U1 : ℕ) (T : ℚ) :
    (gQ (Polynomial ℚ) p n k0 d δ S1 C1 U1 Polynomial.X).eval T = gQ ℚ p n k0 d δ S1 C1 U1 T := by
  rw [← Polynomial.coe_aeval_eq_eval, map_gQ, Polynomial.aeval_X]

theorem eval_trunc (a : ℕ → ℚ) (m : ℕ) (T : ℚ) : (trunc a m).eval T = ∑ k ∈ Finset.Icc 1 m, a k * T ^ k := by
  simp only [trunc, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

section Corner

variable {p : ℕ} [hpf : Fact p.Prime] {n k0 d δ : ℕ} {h e g t : MvPolynomial (Fin n) ℤ}

theorem constantCoeff_F (hc : FormedCorner p n k0 d δ h e g t) :
    constantCoeff (h ^ k0 * (1 + e) + g + t) = 0 := by
  have hh := constantCoeff_of_homogeneous hc.h_homogeneous hc.one_le_delta
  have hg := constantCoeff_of_homogeneous hc.g_homogeneous (Nat.le_add_left_of_le hc.one_le_d)
  have ht := constantCoeff_of_order (Nat.le_add_left 1 (k0 * δ + d)) hc.t_order
  have hk : k0 ≠ 0 := Nat.ne_zero_of_lt hc.two_le_k0
  simp only [map_add, map_mul, map_pow, hh, zero_pow hk, map_one, hc.e_constantCoeff, add_zero, mul_one, hg, ht]

/-- The native line `μ` of the corner. -/
noncomputable def cornerLine (hc : FormedCorner p n k0 d δ h e g t) : Qpp.Igusa.Line :=
  muLine p n (h ^ k0 * (1 + e) + g + t) (constantCoeff_F hc)

/-- The native truncated identities of the corner, read as identities of polynomials over `ℚ`. -/
theorem native_trunc (hnat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ E : Polynomial ℚ, gD (Polynomial ℚ) p n k0 d δ Polynomial.X * trunc (lineSeq (cornerLine hc)) m
      - gQ (Polynomial ℚ) p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) Polynomial.X
      = Polynomial.X ^ (m + 1) * E := by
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
  set γ := Nat.gcd k0 d with hγdef
  have hγ : 1 ≤ γ := Nat.gcd_pos_of_pos_right _ hd
  have hκ : 1 ≤ kappa k0 d := Nat.div_pos (Nat.gcd_le_left d (Nat.zero_lt_of_lt hk2)) hγ
  have hρ : 1 ≤ rho k0 d := Nat.div_pos (Nat.gcd_le_right k0 hd) hγ
  have hkγ : k0 = γ * kappa k0 d := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k0 d)).symm
  have hdγ : d = γ * rho k0 d := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k0 d)).symm
  have hcop : Qpp.Igusa.coprime (kappa k0 d) (rho k0 d) := coprime_of_nat hκ hρ (Nat.coprime_div_gcd_div_gcd hγ)
  have hcopγ : Qpp.Igusa.coprime γ p := coprime_of_nat hγ (Nat.le_of_succ_le hp2) hc.coprime
  have hNS : NS k0 d δ ≠ 0 := by simp only [NS]; exact Nat.mul_ne_zero (Nat.ne_zero_of_lt hκ) (Nat.ne_zero_of_lt (Nat.le_add_left_of_le hd))
  have hclS := classes_mod_S1 (p := p) a0 h hh hr1 hrh (pad δ hδ) hn
  have hclC := classes_with_mod_C1 (p := p) a0 h g hh hg hr1 hrh hrg (pad δ hδ) (pad (k0 * δ + d) (Nat.le_add_left_of_le hd)) hn
  have hclU := units_with_power_mod_U1 (p := p) a0 k0 d hd h g hh hg hr1 hrh hrg (pad δ hδ)
    (pad (k0 * δ + d) (Nat.le_add_left_of_le hd)) hn
  obtain ⟨r1, r2, -, H1, H2, hid⟩ := hnat n k0 d δ p γ (kappa k0 d) (rho k0 d) (k0 * δ) (NS k0 d δ) (nuS n k0 d)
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
    (seqA_tie _ _ hρ) (seqS_le _ _ hρ) (seqA_tie _ _ hκ) (seqS_le _ _ hκ) m hm
  refine ⟨polyOf H1 - polyOf H2, ?_⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_Ioo
  intro T hT0 hT1
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℚ) < p := zero_lt_one.trans hpq
  have hTp : T / p < 1 := (div_lt_one hpos).mpr (hT1.trans hpq)
  have hlt : ∀ a b : ℕ, a ≠ 0 → T ^ a / (p : ℚ) ^ b < 1 := fun a b ha =>
    lt_of_le_of_lt (div_le_self (pow_nonneg hT0.le a) (one_le_pow₀ hpq.le)) (pow_lt_one₀ hT0.le hT1 ha)
  have hid' := hid T (1 - T) (1 - T / p) (1 - T ^ (k0 * δ) / (p : ℚ) ^ n)
    (1 - T ^ NS k0 d δ / (p : ℚ) ^ nuS n k0 d)
    ⟨hT0, sub_pos.mpr hT1, sub_pos.mpr hTp,
      sub_pos.mpr (hlt (k0 * δ) n (Nat.mul_ne_zero (Nat.ne_zero_of_lt hk2) (Nat.ne_zero_of_lt hδ))),
      sub_pos.mpr (hlt (NS k0 d δ) (nuS n k0 d) hNS)⟩
    ⟨by ring, by ring, by ring, by ring⟩
  rw [native_P1, native_P2, native_mu_sum, Nat.cast_pred hp.pos] at hid'
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_gD, eval_gQ,
    eval_trunc]
  rw [mul_sub, eval_polyOf, eval_polyOf]
  simp only [gD, gQ, gL, gR, gxc, gXE, gXS, cq, Algebra.algebraMap_self, RingHom.id_apply]
  linear_combination hid'

/-- The coefficients of `D` times the series of `μ` are those of `Q`. -/
theorem corner_coeff (hnat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t)
    (j : ℕ) :
    ∑ x ∈ Finset.antidiagonal j, (gD (Polynomial ℚ) p n k0 d δ Polynomial.X).coeff x.1 *
        pos (lineSeq (cornerLine hc)) x.2 =
      (gQ (Polynomial ℚ) p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) Polynomial.X).coeff j := by
  refine coeff_identity _ _ _ (fun m => ?_) j
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨-(gxc (Polynomial ℚ) p Polynomial.X * (1 - gXE (Polynomial ℚ) p n k0 δ Polynomial.X) *
      (1 - gXS (Polynomial ℚ) p n k0 d δ Polynomial.X) + gR (Polynomial ℚ) p n k0 d δ (S1 p n h) (C1 p n h g)
        Polynomial.X - gL (Polynomial ℚ) p n k0 d δ (S1 p n h) (U1 p n k0 d h g) Polynomial.X), ?_⟩
    simp only [trunc, Finset.Icc_eq_empty (Nat.not_succ_le_zero 0), Finset.sum_empty, mul_zero, zero_sub, gQ]
    ring
  · exact native_trunc hnat hc m hm

theorem norm_pos_le_one {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) (k : ℕ) : ‖pos a k‖ ≤ 1 := by
  unfold pos; split_ifs
  · exact ha k
  · simp only [norm_zero, zero_le_one]

/-- The rational form of `Z_0`, from the Q++ theorem `rational`. -/
theorem rational_of_native (hnat : Qpp.Igusa.thm_igusa_rational.statement)
    (hc : FormedCorner p n k0 d δ h e g t) (s : ℂ) (hs : 0 < s.re) :
    let T : ℂ := (p : ℂ) ^ (-s)
    (p : ℂ) ^ n * (1 - T / p) * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n)
        * (1 - T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) * zeta0 p n (h ^ k0 * (1 + e) + g + t) s
      = cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) T := by
  intro T
  have hp := hpf.out
  set F := h ^ k0 * (1 + e) + g + t with hFdef
  have hF : constantCoeff F = 0 := constantCoeff_F hc
  have hT1 : ‖T‖ < 1 := norm_T_lt_one (p := p) hs
  have hT0 : T ≠ 0 := expS_ne_zero hp.one_lt s
  set D := gD (Polynomial ℚ) p n k0 d δ Polynomial.X
  set Q := gQ (Polynomial ℚ) p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) Polynomial.X
  set a := lineSeq (cornerLine hc) with hadef
  have hcoef' : ∀ j, ∑ x ∈ Finset.antidiagonal j, (D.map (algebraMap ℚ ℂ)).coeff x.1 *
      pos (fun k => (a k : ℂ)) x.2 = (Q.map (algebraMap ℚ ℂ)).coeff j := by
    intro j
    rw [Polynomial.coeff_map, eq_ratCast, ← corner_coeff hnat hc j]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_map, eq_ratCast]
    congr 1
    unfold pos; split_ifs <;> simp only [hadef, Rat.cast_zero]
  have hmu : ∀ k (hk : 1 ≤ k), mu p n F k = ((a k : ℚ) : ℝ) := by
    intro k hk
    have := mu_eq_muLine (p := p) F hF ⟨k, hk⟩
    simp only [hadef, lineSeq, hk, ↓reduceDIte]
    exact this
  have ha : ∀ k, ‖(a k : ℂ)‖ ≤ 1 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [hadef, lineSeq, nonpos_iff_eq_zero, one_ne_zero, ↓reduceDIte, Rat.cast_zero, norm_zero, zero_le_one]
    · rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, ← hmu k hk,
        abs_of_nonneg (mu_nonneg F _)]
      exact mu_le_one F _
  have han := analytic_identity _ _ (fun k => (a k : ℂ)) ha hcoef' hT1
  have hD : (D.map (algebraMap ℚ ℂ)).eval T = gD ℂ p n k0 d δ T := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, map_gD, Polynomial.aeval_X]
  have hQ : (Q.map (algebraMap ℚ ℂ)).eval T = gQ ℂ p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) T := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, map_gQ, Polynomial.aeval_X]
  have hsum : Summable fun k => pos (fun k => (a k : ℂ)) k * T ^ k :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hT1) fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (norm_pos_le_one ha k)
  have hM : ∑' k, pos (fun k => (a k : ℂ)) k * T ^ k = poincare p n F T := by
    rw [hsum.tsum_eq_zero_add]
    have h0 : pos (fun k => (a k : ℂ)) 0 * T ^ 0 = 0 := by simp only [pos, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, pow_zero, mul_one]
    rw [h0, zero_add]
    unfold poincare
    refine tsum_congr fun k => ?_
    have h1 : pos (fun k => (a k : ℂ)) (k + 1) = (a (k + 1) : ℂ) := by simp only [pos, le_add_iff_nonneg_left, zero_le, ↓reduceIte]
    rw [h1, hmu (k + 1) (Nat.le_add_left 1 k), Complex.ofReal_ratCast]
  have hden : (p : ℂ) ^ n * T * zeta0 p n F s + (p : ℂ) ^ n * (1 - T) * poincare p n F T = T :=
    denef (p := p) F hF hs
  rw [hD, hM, hQ] at han
  rw [← gL_sub_gR_complex]
  apply mul_left_cancel₀ hT0
  simp only [gD, gQ, gxc, gXE, gXS, cq, eq_ratCast] at han
  push_cast at han
  linear_combination ((1 - T / p) * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n) *
    (1 - T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d)) * hden - han

/-- The denominator `p ^ n (1 - T / p) (1 - T ^ N / p ^ n) (1 - T ^ N_S / p ^ ν_S)` of `Z_0`. -/
noncomputable def denZ (p n k0 d δ : ℕ) (T : ℂ) : ℂ :=
  (p : ℂ) ^ n * (1 - T / p) * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n) * (1 - T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d)

theorem differentiable_denZ (p n k0 d δ : ℕ) : Differentiable ℂ (denZ p n k0 d δ) :=
  (((differentiable_const _).mul ((differentiable_const 1).sub (differentiable_id.div_const (p : ℂ)))).mul
    ((differentiable_const 1).sub ((differentiable_id.pow _).div_const _))).mul
    ((differentiable_const 1).sub ((differentiable_id.pow _).div_const _))

theorem differentiable_cornerNumerator (p n k0 d δ S1 C1 U1 : ℕ) :
    Differentiable ℂ (cornerNumerator p n k0 d δ S1 C1 U1) := by
  have hT : Differentiable ℂ (fun T : ℂ => T) := differentiable_id
  have hc : ∀ c : ℂ, Differentiable ℂ (fun _ : ℂ => c) := differentiable_const
  have hXE : Differentiable ℂ (fun T : ℂ => T ^ (k0 * δ) / (p : ℂ) ^ n) := (hT.pow _).div_const _
  have hXS : Differentiable ℂ (fun T : ℂ => T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) := (hT.pow _).div_const _
  have hxT : Differentiable ℂ (fun T : ℂ => 1 - T) := (hc 1).sub hT
  have hxc : Differentiable ℂ (fun T : ℂ => 1 - T / (p : ℂ)) := (hc 1).sub (hT.div_const _)
  have hxE : Differentiable ℂ (fun T : ℂ => 1 - T ^ (k0 * δ) / (p : ℂ) ^ n) := (hc 1).sub hXE
  have hxS : Differentiable ℂ (fun T : ℂ => 1 - T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) := (hc 1).sub hXS
  have hP1 : Differentiable ℂ (P1 p n k0 d δ) := by
    unfold P1; exact Differentiable.fun_sum fun b _ => (hT.pow _).div_const _
  have hP2 : Differentiable ℂ (P2 p n k0 d δ) := by
    unfold P2; exact Differentiable.fun_sum fun a _ => (hT.pow _).div_const _
  have hQ : Differentiable ℂ (fun T : ℂ => (p : ℂ) * P2 p n k0 d δ T
      + ((p : ℂ) - 1) * (T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d)) :=
    ((hc _).mul hP2).add ((hc _).mul hXS)
  have hL : Differentiable ℂ (fun T : ℂ => T ^ (k0 * δ) * (1 - T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) * (1 - T / (p : ℂ))
      + ((p : ℂ) - 1) * (S1 : ℂ) * P1 p n k0 d δ T * (1 - T / (p : ℂ))
      + (S1 : ℂ) * ((p : ℂ) * P2 p n k0 d δ T + ((p : ℂ) - 1) * (T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d))
        * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n) * (1 - T / (p : ℂ))
      + (U1 : ℂ) * (T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) * (1 - T) * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n)
      + (p : ℂ) * (1 - T) * P2 p n k0 d δ T * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n)) :=
    (((((hT.pow _).mul hxS).mul hxc).add ((((hc _).mul (hc _)).mul hP1).mul hxc)).add
      ((((hc _).mul hQ).mul hxE).mul hxc)).add ((((hc _).mul hXS).mul hxT).mul hxE) |>.add
      ((((hc _).mul hxT).mul hP2).mul hxE)
  have hR : Differentiable ℂ (fun T : ℂ => (S1 : ℂ) * (T ^ (k0 * δ) / (p : ℂ) ^ n)
        * (1 - T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) * (1 - T / (p : ℂ))
      + ((p : ℂ) - 1) * P1 p n k0 d δ T * (1 - T / (p : ℂ))
      + ((p : ℂ) * P2 p n k0 d δ T + ((p : ℂ) - 1) * (T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d))
        * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n) * (1 - T / (p : ℂ))
      + ((p : ℂ) - 1) * (S1 : ℂ) * (T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) * (1 - T)
        * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n)
      + (p : ℂ) * (C1 : ℂ) * (1 - T) * P2 p n k0 d δ T * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n)) :=
    (((((hc _).mul hXE).mul hxS).mul hxc).add (((hc _).mul hP1).mul hxc)).add
      ((hQ.mul hxE).mul hxc) |>.add (((((hc _).mul (hc _)).mul hXS).mul hxT).mul hxE) |>.add
      (((((hc _).mul (hc _)).mul hxT).mul hP2).mul hxE)
  exact hL.sub hR

theorem one_sub_ne_zero_of_norm {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this, norm_one] at hz; exact lt_irrefl _ hz

/-- For `‖T‖ < 1` and `a ≥ 1`, `‖T ^ a / p ^ b‖ < 1`. -/
theorem norm_pow_div_lt_one (hp : 1 < p) {T : ℂ} (hT : ‖T‖ < 1) {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    ‖T ^ a / (p : ℂ) ^ b‖ < 1 := by
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ b := one_le_pow₀ (by exact_mod_cast hp.le)
  calc ‖T‖ ^ a / (p : ℝ) ^ b ≤ ‖T‖ ^ a := div_le_self (pow_nonneg (norm_nonneg _) _) hp1
    _ < 1 := pow_lt_one₀ (norm_nonneg _) hT ha

theorem denZ_ne_zero (hp : 1 < p) {n k0 d δ : ℕ} (hN : k0 * δ ≠ 0) (hNS : NS k0 d δ ≠ 0) {T : ℂ}
    (hT : ‖T‖ < 1) : denZ p n k0 d δ T ≠ 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hp : p ≠ 0)
  unfold denZ
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) ?_) ?_) ?_
  · refine one_sub_ne_zero_of_norm ?_
    have h := norm_pow_div_lt_one hp hT one_ne_zero 1
    rw [pow_one, pow_one] at h; exact h
  · exact one_sub_ne_zero_of_norm (norm_pow_div_lt_one hp hT hN n)
  · exact one_sub_ne_zero_of_norm (norm_pow_div_lt_one hp hT hNS _)

/-- The meromorphic continuation of `Z_0`: `cornerNumerator (p ^ (-s)) / denZ (p ^ (-s))`. -/
noncomputable def zetaExt (p n k0 d δ S1 C1 U1 : ℕ) (s : ℂ) : ℂ :=
  cornerNumerator p n k0 d δ S1 C1 U1 (expS p s) / denZ p n k0 d δ (expS p s)

theorem meromorphicOn_zetaExt (hp : 1 < p) (n k0 d δ S1 C1 U1 : ℕ) :
    MeromorphicOn (zetaExt p n k0 d δ S1 C1 U1) Set.univ := by
  intro s _
  have h1 := analyticAt_comp_expS hp (fun T => (differentiable_cornerNumerator p n k0 d δ S1 C1 U1).analyticAt T) s
  have h2 := analyticAt_comp_expS hp (fun T => (differentiable_denZ p n k0 d δ).analyticAt T) s
  exact h1.meromorphicAt.div h2.meromorphicAt

theorem eqOn_zetaExt (hnat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t) :
    Set.EqOn (zetaExt p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g))
      (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re} := by
  intro s hs
  have hp := hpf.out
  have hN : k0 * δ ≠ 0 := Nat.mul_ne_zero (Nat.ne_zero_of_lt hc.two_le_k0) (Nat.ne_zero_of_lt hc.one_le_delta)
  have hNS : NS k0 d δ ≠ 0 := by
    have hγ : 1 ≤ Nat.gcd k0 d := Nat.gcd_pos_of_pos_right _ hc.one_le_d
    have hκ : 1 ≤ kappa k0 d := Nat.div_pos (Nat.gcd_le_left d (Nat.zero_lt_of_lt hc.two_le_k0)) hγ
    simp only [NS]; exact Nat.mul_ne_zero (Nat.ne_zero_of_lt hκ) (Nat.ne_zero_of_lt (Nat.le_add_left_of_le hc.one_le_d))
  have hD := denZ_ne_zero (n := n) (d := d) hp.one_lt hN hNS (norm_T_lt_one (p := p) hs)
  have hr := rational_of_native hnat hc s hs
  simp only at hr
  unfold zetaExt expS
  rw [div_eq_iff hD, ← hr]
  unfold denZ
  ring

end Corner

/-- `Z_0` extends to a meromorphic function on `ℂ`, from the Q++ theorem `rational`. -/
theorem continuation_of_native {p : ℕ} [hpf : Fact p.Prime] {n k0 d δ : ℕ} {h e g t : MvPolynomial (Fin n) ℤ}
    (hnat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t) :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re} :=
  ⟨_, meromorphicOn_zetaExt hpf.out.one_lt n k0 d δ _ _ _, eqOn_zetaExt hnat hc⟩


end IgusaCorner
