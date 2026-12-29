module

public import QppBridge.Pencil.Measure
public import QppBridge.Igusa.Denef

/-!
# Integrals in one variable

The Haar measure of `ℤ_p` of mass one cuts by the classes modulo `p ^ e`, each a copy of `ℤ_p` scaled by `p ^ e`
(`integral_eq_sum_mod_pow`, and `integral_eq_sum_mod_p` by the residues modulo `p`). On the units the quasi-character
is the character, and on `p ℤ_p` it is `T` times itself; so its integral `I(ω, s)` is `(1 - 1/p) / (1 - T/p)` for
the trivial character and `0` otherwise (`intQc_eq`), and the same reading gives the integral of `|x| ^ α`
(`intNorm_eq`). With these, the zeta function of `v ^ k` (`zeta_vpow`), and that of `η(v) = ∏ (v + c_i)` for a
nontrivial character and the `c_i` distinct modulo `p` (`zeta_eta_char`), or, for the `c_i` distinct, as
`A(s) + B(s) I(ω, s)` with `A` and `B` entire (`zeta_eta_entire`), cut at a depth where the `c_i` are distinct.
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime]

theorem one_lt_p_real : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem p_pos_real : (0 : ℝ) < p := zero_lt_one.trans one_lt_p_real

theorem p_ne_zero_complex : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

/-- A bounded measurable function on a space of finite measure is integrable. -/
theorem integrable_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {φ : α → ℂ}
    (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) : Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- `|r ^ α| ≤ 1` for `0 ≤ r ≤ 1` and `0 ≤ re α`. -/
theorem norm_ofReal_cpow_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {α : ℂ} (hα : 0 ≤ α.re) :
    ‖(r : ℂ) ^ α‖ ≤ 1 := by
  rcases hr0.eq_or_lt with rfl | hpos
  · rw [Complex.ofReal_zero]
    rcases eq_or_ne α 0 with rfl | hα0
    · simp only [Complex.cpow_zero, norm_one, Std.le_refl]
    · rw [Complex.zero_cpow hα0]; simp only [norm_zero, zero_le_one]
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    exact Real.rpow_le_one hpos.le hr1 hα

theorem measurable_norm_cpow (α : ℂ) : Measurable fun x : ℤ_[p] => ((‖x‖ : ℝ) : ℂ) ^ α :=
  (Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const α

theorem norm_norm_cpow_le_one {α : ℂ} (hα : 0 ≤ α.re) (x : ℤ_[p]) : ‖((‖x‖ : ℝ) : ℂ) ^ α‖ ≤ 1 :=
  norm_ofReal_cpow_le_one (norm_nonneg x) (PadicInt.norm_le_one x) hα

/-- `|p ^ e z| ^ α = (p ^ (-α)) ^ e |z| ^ α`. -/
theorem norm_p_pow_mul_cpow (e : ℕ) (z : ℤ_[p]) (α : ℂ) :
    ((‖(p : ℤ_[p]) ^ e * z‖ : ℝ) : ℂ) ^ α = ((p : ℂ) ^ (-α)) ^ e * ((‖z‖ : ℝ) : ℂ) ^ α := by
  rw [norm_mul, PadicInt.norm_p_pow, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (zpow_pos p_pos_real _).le (norm_nonneg _), cpow_of_norm_eq α e rfl]

/-- An integrable function is the sum of its integrals over the members of a finite partition. -/
theorem integral_eq_sum_setIntegral {ι : Type*} [Fintype ι] (S : ι → Set ℤ_[p]) (hS : ∀ i, MeasurableSet (S i))
    (hpart : ∀ w, ∃! i, w ∈ S i) {φ : ℤ_[p] → ℂ} (hφ : Integrable φ (haar1 p)) :
    ∫ w, φ w ∂haar1 p = ∑ i, ∫ w in S i, φ w ∂haar1 p := by
  have hU : (⋃ i, S i) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact (hpart w).exists
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro w hi hj
    exact hij ((hpart w).unique hi hj)
  rw [← integral_iUnion_fintype hS hdisj (fun i => hφ.integrableOn), hU, Measure.restrict_univ]

/-- `∫_{c + p ^ e ℤ_p} φ = p ^ (-e) ∫ φ(c + p ^ e z) dz`. -/
theorem setIntegral_cls (e : ℕ) (c : ℤ_[p]) (φ : ℤ_[p] → ℂ) :
    ∫ w in cls p e c, φ w ∂haar1 p = ((p : ℂ) ^ e)⁻¹ * ∫ z, φ (c + (p : ℤ_[p]) ^ e * z) ∂haar1 p := by
  rw [integral_aff, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ p_ne_zero_complex), one_mul]

theorem setIntegral_cls_const (e : ℕ) (c : ℤ_[p]) (a : ℂ) :
    ∫ _ in cls p e c, a ∂haar1 p = ((p : ℂ) ^ e)⁻¹ * a := by
  rw [setIntegral_cls]; simp only [integral_const, probReal_univ, one_smul]

theorem mem_cls_self (e : ℕ) (c : ℤ_[p]) : c ∈ cls p e c := rfl

theorem cls_eq_of_mem {e : ℕ} {c c' : ℤ_[p]} (h : c' ∈ cls p e c) : cls p e c' = cls p e c := by
  ext w; simp only [cls, Set.mem_ofPred_eq] at h ⊢; rw [h]

theorem mem_cls_zero_iff {e : ℕ} {w : ℤ_[p]} : w ∈ cls p e 0 ↔ ‖w‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
  rw [mem_cls_iff, sub_zero]

/-- The cut by the classes modulo `p ^ e`. -/
theorem integral_eq_sum_mod_pow (e : ℕ) {φ : ℤ_[p] → ℂ} (hφ : Integrable φ (haar1 p)) :
    ∫ w, φ w ∂haar1 p =
      ∑ a : ZMod (p ^ e), ((p : ℂ) ^ e)⁻¹ * ∫ z, φ (rep e a + (p : ℤ_[p]) ^ e * z) ∂haar1 p := by
  have hmem : ∀ (a : ZMod (p ^ e)) (w : ℤ_[p]), w ∈ cls p e (rep e a) ↔ PadicInt.toZModPow e w = a := by
    intro a w; simp only [cls, Set.mem_ofPred_eq, toZModPow_rep]
  rw [integral_eq_sum_setIntegral (fun a => cls p e (rep e a)) (fun a => measurableSet_cls e _) _ hφ]
  · exact Finset.sum_congr rfl fun a _ => setIntegral_cls e _ φ
  · intro w
    refine ⟨PadicInt.toZModPow e w, (hmem _ w).2 rfl, fun a ha => ((hmem a w).1 ha).symm⟩

/-- The representative `b.val` of a residue `b` modulo `p`. -/
noncomputable def rep1 (b : ZMod p) : ℤ_[p] := ((b.val : ℕ) : ℤ_[p])

theorem toZMod_rep1 (b : ZMod p) : PadicInt.toZMod (rep1 b) = b := by
  rw [rep1, map_natCast, ZMod.natCast_zmod_val]

@[simp] theorem rep1_zero : rep1 (0 : ZMod p) = 0 := by simp only [rep1, ZMod.val_zero, CharP.cast_eq_zero]

theorem toZMod_eq_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ x ∈ Ideal.span {(p : ℤ_[p])} := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]

theorem mem_cls_one_iff (w c : ℤ_[p]) : w ∈ cls p 1 c ↔ PadicInt.toZMod w = PadicInt.toZMod c := by
  simp only [cls, Set.mem_ofPred_eq]
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← toZMod_eq_zero_iff,
    map_sub, sub_eq_zero]

/-- The cut by the residues modulo `p`. -/
theorem integral_eq_sum_mod_p {φ : ℤ_[p] → ℂ} (hφ : Integrable φ (haar1 p)) :
    ∫ w, φ w ∂haar1 p = ∑ b : ZMod p, (p : ℂ)⁻¹ * ∫ z, φ (rep1 b + (p : ℤ_[p]) * z) ∂haar1 p := by
  have hmem : ∀ (b : ZMod p) (w : ℤ_[p]), w ∈ cls p 1 (rep1 b) ↔ PadicInt.toZMod w = b := by
    intro b w; rw [mem_cls_one_iff, toZMod_rep1]
  rw [integral_eq_sum_setIntegral (fun b => cls p 1 (rep1 b)) (fun b => measurableSet_cls 1 _) _ hφ]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [setIntegral_cls]; simp only [pow_one]
  · intro w
    exact ⟨PadicInt.toZMod w, (hmem _ w).2 rfl, fun b hb => ((hmem b w).1 hb).symm⟩

theorem isUnit_of_toZMod_ne_zero {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hu
  apply h
  have hx : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal x).2 hu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hx; exact hx

theorem norm_of_toZMod_ne_zero {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  PadicInt.isUnit_iff.1 (isUnit_of_toZMod_ne_zero h)

theorem norm_p_mul_lt_one (z : ℤ_[p]) : ‖(p : ℤ_[p]) * z‖ < 1 := by
  rw [norm_mul, PadicInt.norm_p]
  calc (p : ℝ)⁻¹ * ‖z‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one z) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ one_lt_p_real

theorem norm_p_pow_mul_le (e : ℕ) (z : ℤ_[p]) : ‖(p : ℤ_[p]) ^ e * z‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
  rw [norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (zpow_pos p_pos_real _).le (PadicInt.norm_le_one z)

/-- On a unit class modulo `p` the quasi-character is the character. -/
theorem qc_rep1_add (ω : MulChar (ZMod p) ℂ) (s : ℂ) {b : ZMod p} (hb : b ≠ 0) (z : ℤ_[p]) :
    qc ω s (rep1 b + (p : ℤ_[p]) * z) = ω b := by
  have hn : ‖rep1 b‖ = 1 := norm_of_toZMod_ne_zero (by rw [toZMod_rep1]; exact hb)
  rw [qc_add_of_norm_lt ω s (by rw [hn]; exact norm_p_mul_lt_one z)]
  obtain ⟨u, hu⟩ := isUnit_of_toZMod_ne_zero (p := p) (x := rep1 b) (by rw [toZMod_rep1]; exact hb)
  rw [← hu, qc_unit, hu, toZMod_rep1]

theorem qc_one (ω : MulChar (ZMod p) ℂ) (s : ℂ) : qc ω s 1 = 1 := by
  have h := qc_unit ω s (1 : ℤ_[p]ˣ)
  rw [Units.val_one, map_one, MulChar.map_one] at h
  exact h

theorem qc_pow_eq (ω : MulChar (ZMod p) ℂ) (s : ℂ) (x : ℤ_[p]) (n : ℕ) : qc ω s (x ^ n) = qc ω s x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, qc_one]
  | succ n ih => rw [pow_succ, qc_mul, ih, pow_succ]

theorem qc_prod (ω : MulChar (ZMod p) ℂ) (s : ℂ) {ι : Type*} (t : Finset ι) (g : ι → ℤ_[p]) :
    qc ω s (∏ i ∈ t, g i) = ∏ i ∈ t, qc ω s (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, qc_one]
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, qc_mul, ih]

theorem integrable_qc (ω : MulChar (ZMod p) ℂ) {s : ℂ} (hs : 0 ≤ s.re) : Integrable (qc ω s) (haar1 p) :=
  integrable_of_bound (measurable_qc ω s) 1 (norm_qc_le_one ω hs)

theorem norm_T_div_p_lt_one {s : ℂ} (hs : 0 ≤ s.re) : ‖(p : ℂ) ^ (-s) / p‖ < 1 := by
  have h1 : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (Fact.out : p.Prime).pos, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_p_real.le (neg_nonpos.mpr hs)
  rw [norm_div, Complex.norm_natCast]
  calc ‖(p : ℂ) ^ (-s)‖ / p ≤ 1 / p := div_le_div_of_nonneg_right h1 p_pos_real.le
    _ < 1 := by rw [div_lt_one p_pos_real]; exact one_lt_p_real

theorem one_sub_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this, norm_one] at hz; exact lt_irrefl _ hz

/-- The integral `I(ω, s) = ∫_{ℤ_p} ω(ac x) |x| ^ s dx` of the quasi-character. -/
noncomputable def intQc (ω : MulChar (ZMod p) ℂ) (s : ℂ) : ℂ := ∫ z, qc ω s z ∂haar1 p

open Classical in
/-- `I(ω, s) = (1 - 1/p) / (1 - T/p)` for the trivial character, `0` otherwise. -/
theorem intQc_eq (ω : MulChar (ZMod p) ℂ) {s : ℂ} (hs : 0 ≤ s.re) :
    intQc ω s = if ω = 1 then (1 - 1 / (p : ℂ)) / (1 - (p : ℂ) ^ (-s) / p) else 0 := by
  set I := intQc ω s
  have hcut : I = (p : ℂ)⁻¹ * ((p : ℂ) ^ (-s) * I + ∑ b : ZMod p, ω b) := by
    change ∫ z, qc ω s z ∂haar1 p = _
    rw [integral_eq_sum_mod_p (integrable_qc ω hs)]
    have hterm : ∀ b : ZMod p, (p : ℂ)⁻¹ * ∫ z, qc ω s (rep1 b + (p : ℤ_[p]) * z) ∂haar1 p =
        (p : ℂ)⁻¹ * (ω b + if b = 0 then (p : ℂ) ^ (-s) * I else 0) := by
      intro b
      congr 1
      rcases eq_or_ne b 0 with rfl | hb
      · simp only [rep1_zero, zero_add, qc_mul, qc_p, integral_const_mul, mulChar_zero, ite_true]
        rfl
      · simp only [qc_rep1_add ω s hb, integral_const, measure_univ, Measure.real, ENNReal.toReal_one,
          one_smul, hb, ite_false, add_zero]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : ZMod p),
      Finset.mem_univ, ite_true]
    ring
  have hp0 := p_ne_zero_complex (p := p)
  have hden := one_sub_ne_zero_of_norm_lt (norm_T_div_p_lt_one (p := p) hs)
  have hI : I * (1 - (p : ℂ) ^ (-s) / p) = (p : ℂ)⁻¹ * ∑ b : ZMod p, ω b := by
    rw [mul_sub, mul_one]; nth_rw 1 [hcut]; field_simp; ring
  split_ifs with hω
  · subst hω
    have hsum : ∑ b : ZMod p, (1 : MulChar (ZMod p) ℂ) b = (p : ℂ) - 1 := by
      classical
      rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
      rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le]; simp only [Nat.cast_one]
    rw [hsum] at hI
    rw [eq_div_iff hden, hI]; field_simp
  · rw [MulChar.sum_eq_zero_of_ne_one hω, mul_zero] at hI
    exact (mul_eq_zero.1 hI).resolve_right hden

/-- The integral `J(α) = ∫_{ℤ_p} |x| ^ α dx`. -/
noncomputable def intNorm (p : ℕ) [Fact p.Prime] (α : ℂ) : ℂ := ∫ z, ((‖z‖ : ℝ) : ℂ) ^ α ∂haar1 p

theorem integrable_norm_cpow {α : ℂ} (hα : 0 ≤ α.re) : Integrable (fun z : ℤ_[p] => ((‖z‖ : ℝ) : ℂ) ^ α) (haar1 p) :=
  integrable_of_bound (measurable_norm_cpow α) 1 (norm_norm_cpow_le_one hα)

/-- `J(α) = (1 - 1/p) / (1 - p ^ (-α) / p)` for `0 ≤ re α`. -/
theorem intNorm_eq {α : ℂ} (hα : 0 ≤ α.re) :
    intNorm p α = (1 - 1 / (p : ℂ)) / (1 - (p : ℂ) ^ (-α) / p) := by
  set J := intNorm p α
  have hcut : J = (p : ℂ)⁻¹ * ((p : ℂ) ^ (-α) * J + ((p : ℂ) - 1)) := by
    change ∫ z, ((‖z‖ : ℝ) : ℂ) ^ α ∂haar1 p = _
    rw [integral_eq_sum_mod_p (integrable_norm_cpow hα)]
    have hterm : ∀ b : ZMod p, (p : ℂ)⁻¹ * ∫ z, ((‖rep1 b + (p : ℤ_[p]) * z‖ : ℝ) : ℂ) ^ α ∂haar1 p =
        (p : ℂ)⁻¹ * ((if b = 0 then 0 else 1) + if b = 0 then (p : ℂ) ^ (-α) * J else 0) := by
      intro b
      congr 1
      rcases eq_or_ne b 0 with rfl | hb
      · have := norm_p_pow_mul_cpow (p := p) 1
        simp only [pow_one] at this
        simp only [rep1_zero, zero_add, this, integral_const_mul, ite_true]
        rfl
      · have hn : ∀ z : ℤ_[p], ‖rep1 b + (p : ℤ_[p]) * z‖ = 1 := by
          intro z
          have h1 : ‖rep1 b‖ = 1 := norm_of_toZMod_ne_zero (by rw [toZMod_rep1]; exact hb)
          rw [norm_add_of_norm_lt (by rw [h1]; exact norm_p_mul_lt_one z), h1]
        simp only [hn, Complex.ofReal_one, Complex.one_cpow, integral_const, measure_univ, Measure.real,
          ENNReal.toReal_one, one_smul, hb, ite_false, add_zero]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : ZMod p),
      Finset.mem_univ, ite_true]
    have hcount : ∑ b : ZMod p, (if b = 0 then (0 : ℂ) else 1) = (p : ℂ) - 1 := by
      classical
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_ne' Finset.univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_lt.le]
      simp only [Nat.cast_one]
    rw [hcount]; ring
  have hp0 := p_ne_zero_complex (p := p)
  have hden := one_sub_ne_zero_of_norm_lt (norm_T_div_p_lt_one (p := p) hα)
  rw [eq_div_iff hden, mul_sub, mul_one]
  nth_rw 1 [hcut]; field_simp; ring

/-- On the members of the Haar measure of `ℤ_p ^ 1`, an integral is one over `ℤ_p`. -/
theorem integral_haar_one (φ : (Fin 1 → ℤ_[p]) → ℂ) :
    ∫ x, φ x ∂IgusaCorner.haar p 1 = ∫ v, φ (fun _ => v) ∂haar1 p := by
  have h := (MeasureTheory.measurePreserving_funUnique (haar1 p) (Fin 1)).symm
  change ∫ x, φ x ∂(Measure.pi fun _ => haar1 p) = _
  have h2 := h.integral_comp' (g := φ)
  exact h2.symm

theorem zeta_one_eq (g : MvPolynomial (Fin 1) ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    zeta p 1 g ω s = ∫ v, qc ω s (eval (fun _ => v) g) ∂haar1 p := by
  rw [zeta_eq_integral_qc, integral_haar_one]

open Classical in
/-- `Z_{v^k}(ω)(s) = I(ω ^ k, k s)`, so `(1 - 1/p) / (1 - T ^ k / p)` when `ω ^ k = 1` and `0` otherwise. -/
theorem zeta_vpow (k : ℕ) (hk : 1 ≤ k) (ω : MulChar (ZMod p) ℂ) {s : ℂ} (hs : 0 < s.re) :
    zeta p 1 (X 0 ^ k) ω s = if ω ^ k = 1 then (1 - 1 / (p : ℂ)) / (1 - ((p : ℂ) ^ (-s)) ^ k / p) else 0 := by
  rw [zeta_one_eq]
  simp only [map_pow, eval_X]
  have hk0 : k ≠ 0 := Nat.ne_zero_of_lt hk
  simp_rw [qc_pow_eq, qc_pow ω s hk0]
  have hks : 0 ≤ ((k : ℂ) * s).re := by
    rw [show ((k : ℂ) * s).re = k * s.re by simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]]; exact mul_nonneg (Nat.cast_nonneg k) hs.le
  rw [show (∫ v, qc (ω ^ k) (k * s) v ∂haar1 p) = intQc (ω ^ k) (k * s) from rfl, intQc_eq _ hks,
    neg_mul_eq_mul_neg, Complex.cpow_nat_mul]

end IgusaPencil
