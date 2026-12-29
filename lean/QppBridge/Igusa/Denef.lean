module

public import QppBridge.Igusa.Haar
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Denef's relation

On the ball `(p ℤ_p) ^ n` the absolute value of `f(x)` is `p ^ (-k)` on the level set `level f k` and `0` where `f`
vanishes, so `|f(x)|_p ^ s` is `T ^ k` on `level f k` and `0` on the zeros of `f`, with `T = p ^ (-s)`; for
`0 < re s` the integrand is bounded by `1`, and `zeta0` is the sum of `vol(level f k) * T ^ k` (`zeta0_hasSum`). The
level set is the difference of the sets `sub f k` where `p ^ k` divides `f`, so with `μ k = vol(sub f k)` the sum is
`∑ (μ k - μ (k + 1)) T ^ k`; since `μ 1 = p ^ (-n)`, the series `M = ∑_{k ≥ 1} μ k T ^ k` satisfies Denef's relation
`p ^ n T Z_0 + p ^ n (1 - T) M = T` (`denef`).
-/

@[expose] public section

open MeasureTheory MvPolynomial

namespace IgusaCorner

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The ball `(p ℤ_p) ^ n`. -/
def ball (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (Fin n → ℤ_[p]) := {x | ∀ i, ‖x i‖ < 1}

/-- The points of the ball where `|f(x)|_p = p ^ (-k)`. -/
def level (p : ℕ) [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : Set (Fin n → ℤ_[p]) :=
  {x | x ∈ ball p n ∧ ‖aeval x f‖ = (p : ℝ) ^ (-(k : ℤ))}

/-- The points of the ball where `p ^ k` divides `f(x)`, that is `|f(x)|_p ≤ p ^ (-k)`. -/
def sub (p : ℕ) [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : Set (Fin n → ℤ_[p]) :=
  {x | x ∈ ball p n ∧ ‖aeval x f‖ ≤ (p : ℝ) ^ (-(k : ℤ))}

/-- `μ k`, the measure of `sub f k`. -/
noncomputable def mu (p : ℕ) [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ :=
  (haar p n (sub p n f k)).toReal

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem continuous_aeval_int (f : MvPolynomial (Fin n) ℤ) :
    Continuous fun x : Fin n → ℤ_[p] => aeval x f := by
  have : (fun x : Fin n → ℤ_[p] => aeval x f) = fun x => eval x (map (algebraMap ℤ ℤ_[p]) f) := by
    funext x; rw [eval_map, aeval_def]
  rw [this]; exact MvPolynomial.continuous_eval _

theorem measurableSet_ball : MeasurableSet (ball p n) := by
  have : ball p n = ⋂ i, {x : Fin n → ℤ_[p] | ‖x i‖ < 1} := by ext x; simp only [ball, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (isOpen_lt ((continuous_apply i).norm) continuous_const).measurableSet

theorem measurableSet_level (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : MeasurableSet (level p n f k) :=
  measurableSet_ball.inter
    (isClosed_eq (continuous_aeval_int f).norm continuous_const).measurableSet

theorem measurableSet_sub (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : MeasurableSet (sub p n f k) :=
  measurableSet_ball.inter
    (isClosed_le (continuous_aeval_int f).norm continuous_const).measurableSet

theorem zpow_neg_injective : Function.Injective fun k : ℕ => (p : ℝ) ^ (-(k : ℤ)) := by
  intro a b h
  have h1 : (1 : ℝ) < p := one_lt_p
  have := (zpow_right_injective₀ (zero_lt_one.trans h1) h1.ne') h
  exact Int.natCast_inj.mp (neg_injective this)

theorem pairwise_disjoint_level (f : MvPolynomial (Fin n) ℤ) :
    Pairwise (Function.onFun Disjoint (level p n f)) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun x ha hb => hab ?_
  exact zpow_neg_injective (p := p) (ha.2.symm.trans hb.2)

/-- The nonzero values of `f` on the ball are the union of the level sets. -/
theorem iUnion_level (f : MvPolynomial (Fin n) ℤ) :
    (⋃ k, level p n f k) = {x | x ∈ ball p n ∧ aeval x f ≠ 0} := by
  ext x
  simp only [Set.mem_iUnion, level, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hb, hk⟩
    refine ⟨hb, fun h0 => ?_⟩
    rw [h0, norm_zero] at hk
    exact (zpow_pos (zero_lt_one.trans (one_lt_p (p := p))) _).ne' hk.symm
  · rintro ⟨hb, h0⟩
    exact ⟨(aeval x f).valuation, hb, PadicInt.norm_eq_zpow_neg_valuation h0⟩

/-- On a level set the integrand is `T ^ k`. -/
theorem cpow_of_norm_eq (s : ℂ) (k : ℕ) {r : ℝ} (hr : r = (p : ℝ) ^ (-(k : ℤ))) :
    ((r : ℂ)) ^ s = ((p : ℂ) ^ (-s)) ^ k := by
  have hp : (0 : ℝ) < p := zero_lt_one.trans (one_lt_p (p := p))
  have hr0 : (r : ℂ) ≠ 0 := by rw [hr]; exact_mod_cast (zpow_pos hp _).ne'
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hlog : Complex.log (r : ℂ) = -(k : ℂ) * Complex.log (p : ℂ) := by
    rw [← Complex.ofReal_log (by rw [hr]; exact (zpow_pos hp _).le), hr, Real.log_zpow,
      ← Complex.ofReal_natCast p, ← Complex.ofReal_log hp.le]
    push_cast; ring
  rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hp0, ← Complex.exp_nat_mul, hlog]
  congr 1; ring

/-- The integrand `|f(x)|_p ^ s`. -/
noncomputable def integrand (p : ℕ) [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin n) ℤ) (s : ℂ)
    (x : Fin n → ℤ_[p]) : ℂ :=
  ((‖aeval x f‖ : ℝ) : ℂ) ^ s

theorem measurable_integrand (f : MvPolynomial (Fin n) ℤ) (s : ℂ) : Measurable (integrand p n f s) :=
  (Complex.measurable_ofReal.comp (continuous_aeval_int f).norm.measurable).pow_const s

theorem norm_integrand_le_one (f : MvPolynomial (Fin n) ℤ) {s : ℂ} (hs : 0 < s.re) (x : Fin n → ℤ_[p]) :
    ‖integrand p n f s x‖ ≤ 1 := by
  unfold integrand
  rcases eq_or_lt_of_le (norm_nonneg (aeval x f)) with h0 | hpos
  · rw [← h0, Complex.ofReal_zero, Complex.zero_cpow (fun h => by simp only [h, Complex.zero_re, lt_self_iff_false] at hs)]; simp only [norm_zero, zero_le_one]
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    exact Real.rpow_le_one hpos.le (PadicInt.norm_le_one _) hs.le

theorem integrand_of_mem_level (f : MvPolynomial (Fin n) ℤ) (s : ℂ) (k : ℕ) {x : Fin n → ℤ_[p]}
    (hx : x ∈ level p n f k) : integrand p n f s x = ((p : ℂ) ^ (-s)) ^ k :=
  cpow_of_norm_eq s k hx.2

theorem integrand_of_eq_zero (f : MvPolynomial (Fin n) ℤ) {s : ℂ} (hs : 0 < s.re) {x : Fin n → ℤ_[p]}
    (hx : aeval x f = 0) : integrand p n f s x = 0 := by
  unfold integrand
  rw [hx, norm_zero, Complex.ofReal_zero, Complex.zero_cpow (fun h => by simp only [h, Complex.zero_re, lt_self_iff_false] at hs)]

theorem zeta0_eq_setIntegral (f : MvPolynomial (Fin n) ℤ) (s : ℂ) :
    zeta0 p n f s = ∫ x in ball p n, integrand p n f s x ∂haar p n := rfl

/-- `Z_0(s)` is the sum of `vol(level f k) * T ^ k`, with `T = p ^ (-s)`, for `0 < re s`. -/
theorem zeta0_hasSum (f : MvPolynomial (Fin n) ℤ) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ => ((haar p n (level p n f k)).toReal : ℂ) * ((p : ℂ) ^ (-s)) ^ k)
      (zeta0 p n f s) := by
  have hsub : (⋃ k, level p n f k) ⊆ ball p n := by
    rw [iUnion_level]; exact fun x hx => hx.1
  have hz : zeta0 p n f s = ∫ x in ⋃ k, level p n f k, integrand p n f s x ∂haar p n := by
    rw [zeta0_eq_setIntegral]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub fun x hx => ?_
    rw [iUnion_level] at hx
    have : aeval x f = 0 := by
      by_contra h; exact hx.2 ⟨hx.1, h⟩
    exact integrand_of_eq_zero f hs this
  have hint : IntegrableOn (integrand p n f s) (⋃ k, level p n f k) (haar p n) :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (measurable_integrand f s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => norm_integrand_le_one f hs x)
  have h := hasSum_integral_iUnion (fun k => measurableSet_level (p := p) f k)
    (pairwise_disjoint_level f) hint
  rw [hz]
  convert h using 2 with k
  rw [setIntegral_congr_fun (measurableSet_level f k) fun x hx => integrand_of_mem_level f s k hx,
    setIntegral_const, Measure.real, Complex.real_smul]

theorem sub_succ_subset (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : sub p n f (k + 1) ⊆ sub p n f k := by
  intro x hx
  refine ⟨hx.1, hx.2.trans ?_⟩
  exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (neg_le_neg (Int.ofNat_le.mpr (Nat.le_succ k)))

/-- The level set `k` is the set where `p ^ k` divides `f` less the set where `p ^ (k + 1)` does. -/
theorem level_eq_diff (f : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    level p n f k = sub p n f k \ sub p n f (k + 1) := by
  have h1 := one_lt_p (p := p)
  ext x
  simp only [level, sub, Set.mem_sdiff, Set.mem_ofPred_eq, not_and]
  constructor
  · rintro ⟨hb, he⟩
    refine ⟨⟨hb, he.le⟩, fun _ hle => ?_⟩
    rw [he, zpow_le_zpow_iff_right₀ h1] at hle
    exact absurd (Int.ofNat_le.mp (neg_le_neg_iff.mp hle)) (Nat.not_succ_le_self k)
  · rintro ⟨⟨hb, hle⟩, hnot⟩
    have hgt : (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖aeval x f‖ := lt_of_not_ge (hnot hb)
    have h0 : aeval x f ≠ 0 := by
      intro h; rw [h, norm_zero] at hgt; exact absurd hgt (not_lt.mpr (zpow_pos (zero_lt_one.trans h1) _).le)
    refine ⟨hb, ?_⟩
    rw [PadicInt.norm_eq_zpow_neg_valuation h0] at hle hgt ⊢
    rw [zpow_le_zpow_iff_right₀ h1] at hle
    rw [zpow_lt_zpow_iff_right₀ h1] at hgt
    congr 1; exact le_antisymm hle (neg_le_neg (Int.ofNat_le.mpr (Nat.le_of_lt_succ (Int.ofNat_lt.mp (neg_lt_neg_iff.mp hgt)))))

theorem haar_level (f : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    (haar p n (level p n f k)).toReal = mu p n f k - mu p n f (k + 1) := by
  rw [level_eq_diff, measure_sdiff (sub_succ_subset f k) (measurableSet_sub f (k + 1)).nullMeasurableSet
    (measure_ne_top _ _), ENNReal.toReal_sub_of_le (measure_mono (sub_succ_subset f k)) (measure_ne_top _ _)]
  rfl

/-- A polynomial without constant term maps the ball into `p ℤ_p`. -/
theorem norm_aeval_lt_one (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) {x : Fin n → ℤ_[p]}
    (hx : x ∈ ball p n) : ‖aeval x f‖ < 1 := by
  have hx0 : (fun i => PadicInt.toZMod (x i)) = 0 := by
    funext i
    have : x i ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; exact hx i
    exact RingHom.mem_ker.mp this
  have hmem : aeval x f ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_aeval]
    have : (fun i => PadicInt.toZMod (x i)) = (0 : Fin n → ZMod p) := hx0
    simp only [this]
    rw [show (eval₂Hom ((PadicInt.toZMod (p := p)).comp (algebraMap ℤ ℤ_[p])) (0 : Fin n → ZMod p)) f
        = ((PadicInt.toZMod (p := p)).comp (algebraMap ℤ ℤ_[p])) (constantCoeff f) from
      eval₂Hom_zero_apply _ f, hf, map_zero]
  rw [PadicInt.ker_toZMod] at hmem
  exact PadicInt.mem_nonunits.mp hmem

theorem sub_one_eq_ball (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) :
    sub p n f 1 = ball p n := by
  ext x
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
  have := norm_aeval_lt_one f hf hx
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero]
  exact this

theorem ball_eq_fiber :
    ball p n = {x : Fin n → ℤ_[p] | ∀ i, PadicInt.toZModPow 1 (x i) = (0 : Fin n → ZMod (p ^ 1)) i} := by
  ext x
  simp only [ball, Set.mem_ofPred_eq, Pi.zero_apply, toZModPow_eq_zero_iff]
  refine forall_congr' fun i => ?_
  rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]; simp only [Nat.cast_one, Int.reduceNeg, neg_add_cancel, zpow_ofNat, pow_zero]

/-- `μ 1 = p ^ (-n)`, the measure of the ball. -/
theorem mu_one (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) :
    mu p n f 1 = ((p : ℝ) ^ n)⁻¹ := by
  rw [mu, sub_one_eq_ball f hf, ball_eq_fiber, haar_fiber]
  simp only [pow_one, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]

theorem mu_nonneg (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : 0 ≤ mu p n f k := ENNReal.toReal_nonneg

theorem mu_le_one (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : mu p n f k ≤ 1 := by
  unfold mu
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem norm_T_lt_one {s : ℂ} (hs : 0 < s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp : (0 : ℝ) < p := zero_lt_one.trans (one_lt_p (p := p))
  rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_p (p := p)) (by rw [Complex.neg_re]; exact neg_neg_of_pos hs)

/-- The series `M = ∑_{k ≥ 1} μ k T ^ k`. -/
noncomputable def poincare (p : ℕ) [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin n) ℤ) (T : ℂ) : ℂ :=
  ∑' k : ℕ, (mu p n f (k + 1) : ℂ) * T ^ (k + 1)

theorem summable_mu_pow (f : MvPolynomial (Fin n) ℤ) (j : ℕ) {T : ℂ} (hT : ‖T‖ < 1) :
    Summable fun k : ℕ => (mu p n f (k + j) : ℂ) * T ^ (k + j) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hT |>.mul_right (‖T‖ ^ j)) ?_
  intro k
  rw [norm_mul, norm_pow, pow_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mu_nonneg f _)]
  exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (mu_le_one f _)

/-- Denef's relation: `p ^ n T Z_0 + p ^ n (1 - T) M = T`, with `T = p ^ (-s)`, for `0 < re s`. -/
theorem denef (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) {s : ℂ} (hs : 0 < s.re) :
    (p : ℂ) ^ n * (p : ℂ) ^ (-s) * zeta0 p n f s
      + (p : ℂ) ^ n * (1 - (p : ℂ) ^ (-s)) * poincare p n f ((p : ℂ) ^ (-s)) = (p : ℂ) ^ (-s) := by
  set T : ℂ := (p : ℂ) ^ (-s) with hT
  have hT1 : ‖T‖ < 1 := norm_T_lt_one (p := p) hs
  set a : ℕ → ℂ := fun k => (mu p n f k : ℂ) with ha
  have hz := (zeta0_hasSum (p := p) f hs).tsum_eq
  simp_rw [haar_level, Complex.ofReal_sub, sub_mul] at hz
  have sA : Summable fun k : ℕ => a k * T ^ k := summable_mu_pow (p := p) f 0 hT1
  have sB : Summable fun k : ℕ => a (k + 1) * T ^ (k + 1) := summable_mu_pow (p := p) f 1 hT1
  have sB' : Summable fun k : ℕ => a (k + 1) * T ^ k := by
    have := summable_mu_pow (p := p) f 1 hT1
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hT1) fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mu_nonneg f _)]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (mu_le_one f _)
  have hZ : zeta0 p n f s = (∑' k, a k * T ^ k) - ∑' k, a (k + 1) * T ^ k := by
    rw [← hz, ← sA.tsum_sub sB']
  have hM : poincare p n f T = ∑' k, a (k + 1) * T ^ (k + 1) := rfl
  have hTM : T * ∑' k, a (k + 1) * T ^ k = ∑' k, a (k + 1) * T ^ (k + 1) := by
    rw [← sB'.tsum_mul_left]; congr 1; funext k; ring
  have hsplit : ∑' k, a k * T ^ k = a 0 + ∑' k, a (k + 1) * T ^ (k + 1) := by
    rw [sA.tsum_eq_zero_add]; simp only [pow_zero, mul_one]
  have ha0 : a 0 = ((p : ℂ) ^ n)⁻¹ := by
    have h0 : sub p n f 0 = ball p n := by
      ext x; refine ⟨fun hx => hx.1, fun hx => ⟨hx, by
        rw [Nat.cast_zero, neg_zero, zpow_zero]; exact PadicInt.norm_le_one _⟩⟩
    have : mu p n f 0 = mu p n f 1 := by rw [mu, mu, h0, sub_one_eq_ball f hf]
    rw [ha]; simp only; rw [this, mu_one f hf]; push_cast; ring
  have hp0 : ((p : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [hZ, hM, hsplit, ← hTM, ha0]
  field_simp
  ring

end IgusaCorner
