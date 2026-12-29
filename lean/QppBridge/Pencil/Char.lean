module

public import QppBridge.Pencil.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# The angular component and the quasi-character

For a `p`-adic integer `x = u * p ^ n` with `u` a unit, `ac x` is the residue of `u` modulo `p` (`ac_unit_mul_pow`).
It is multiplicative (`ac_mul`) and does not move when a term of smaller norm is added (`ac_add_of_norm_lt`). The
quasi-character `qc ω s x = ω(ac x) |x|_p ^ s`, the integrand of `zeta`, is multiplicative (`qc_mul`), takes the
value `ω(u mod p)` at a unit `u` and `T ^ n` at `p ^ n`, with `T = p ^ (-s)`, has norm at most one for `0 ≤ re s`,
and is measurable.
-/

@[expose] public section

open MeasureTheory MvPolynomial

namespace IgusaPencil

variable {p : ℕ} [Fact p.Prime]

theorem p_ne_zero' : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem toZMod_p : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

theorem valuation_unit (u : ℤ_[p]ˣ) : (u : ℤ_[p]).valuation = 0 := by
  have h := PadicInt.norm_eq_zpow_neg_valuation (x := (u : ℤ_[p])) u.ne_zero
  rw [PadicInt.norm_units] at h
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : (-((u : ℤ_[p]).valuation : ℤ)) = 0 := by
    have h1 : (p : ℝ) ^ (-((u : ℤ_[p]).valuation : ℤ)) = (p : ℝ) ^ (0 : ℤ) := by rw [← h, zpow_zero]
    exact zpow_right_injective₀ (zero_lt_one.trans hp) hp.ne' h1
  exact Int.natCast_eq_zero.mp (neg_eq_zero.mp this)

theorem unit_mul_pow_ne_zero (u : ℤ_[p]ˣ) (n : ℕ) : (u : ℤ_[p]) * (p : ℤ_[p]) ^ n ≠ 0 :=
  mul_ne_zero u.ne_zero (pow_ne_zero _ p_ne_zero')

theorem valuation_unit_mul_pow (u : ℤ_[p]ˣ) (n : ℕ) : ((u : ℤ_[p]) * (p : ℤ_[p]) ^ n).valuation = n := by
  rw [mul_comm, PadicInt.valuation_p_pow_mul _ _ u.ne_zero, valuation_unit, add_zero]

/-- `ac (u * p ^ n) = u mod p`. -/
theorem ac_unit_mul_pow (u : ℤ_[p]ˣ) (n : ℕ) :
    ac p ((u : ℤ_[p]) * (p : ℤ_[p]) ^ n) = PadicInt.toZMod (u : ℤ_[p]) := by
  have hx := unit_mul_pow_ne_zero u n
  rw [ac, dite_eq_right hx]
  have hs := PadicInt.unitCoeff_spec hx
  rw [valuation_unit_mul_pow] at hs
  have : (PadicInt.unitCoeff hx : ℤ_[p]) = u := (mul_right_cancel₀ (pow_ne_zero _ p_ne_zero') hs).symm
  rw [this]

theorem exists_unit_mul_pow {x : ℤ_[p]} (hx : x ≠ 0) : ∃ u : ℤ_[p]ˣ, x = (u : ℤ_[p]) * (p : ℤ_[p]) ^ x.valuation :=
  ⟨_, PadicInt.unitCoeff_spec hx⟩

@[simp] theorem ac_zero : ac p 0 = 0 := by simp only [ac, ↓reduceDIte]

theorem ac_unit (u : ℤ_[p]ˣ) : ac p (u : ℤ_[p]) = PadicInt.toZMod (u : ℤ_[p]) := by
  have h := ac_unit_mul_pow (p := p) u 0
  rw [pow_zero, mul_one] at h; exact h

theorem ac_p_pow (n : ℕ) : ac p ((p : ℤ_[p]) ^ n) = 1 := by
  have h := ac_unit_mul_pow (p := p) 1 n
  rw [Units.val_one, one_mul, map_one] at h; exact h

theorem ac_mul (x y : ℤ_[p]) : ac p (x * y) = ac p x * ac p y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_mul, ac_zero]
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [mul_zero, ac_zero]
  obtain ⟨u, hu⟩ := exists_unit_mul_pow hx
  obtain ⟨w, hw⟩ := exists_unit_mul_pow hy
  set a := x.valuation
  set b := y.valuation
  have hxy : x * y = ((u * w : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ (a + b) := by
    calc x * y = ((u : ℤ_[p]) * (p : ℤ_[p]) ^ a) * ((w : ℤ_[p]) * (p : ℤ_[p]) ^ b) := by rw [← hu, ← hw]
      _ = _ := by push_cast; ring
  have hax : ac p x = PadicInt.toZMod (u : ℤ_[p]) := by rw [hu, ac_unit_mul_pow]
  have hay : ac p y = PadicInt.toZMod (w : ℤ_[p]) := by rw [hw, ac_unit_mul_pow]
  rw [hxy, ac_unit_mul_pow, hax, hay]
  push_cast; rw [map_mul]

theorem isUnit_ac {x : ℤ_[p]} (hx : x ≠ 0) : IsUnit (ac p x) := by
  obtain ⟨u, hu⟩ := exists_unit_mul_pow hx
  rw [hu, ac_unit_mul_pow]
  exact u.isUnit.map PadicInt.toZMod

theorem norm_unit_mul_pow (u : ℤ_[p]ˣ) (n : ℕ) : ‖(u : ℤ_[p]) * (p : ℤ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_mul, PadicInt.norm_units, PadicInt.norm_p_pow, one_mul]

/-- A term of smaller norm moves neither the norm nor the angular component. -/
theorem norm_add_of_norm_lt {a b : ℤ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [PadicInt.norm_add_eq_max_of_ne h.ne', max_eq_left h.le]

theorem ac_add_of_norm_lt {a b : ℤ_[p]} (h : ‖b‖ < ‖a‖) : ac p (a + b) = ac p a := by
  have ha : a ≠ 0 := by
    intro ha; rw [ha, norm_zero] at h; exact (norm_nonneg b).not_gt h
  obtain ⟨u, hu⟩ := exists_unit_mul_pow ha
  set n := a.valuation
  have hna : ‖a‖ = (p : ℝ) ^ (-(n : ℤ)) := by rw [hu, norm_unit_mul_pow]
  have hb : ‖b‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
    apply (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one b (-((n + 1 : ℕ) : ℤ))).2
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, ← hna]
    exact h
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hb
  obtain ⟨t, ht⟩ := hb
  have hunit : IsUnit ((u : ℤ_[p]) + p * t) := by
    rw [PadicInt.isUnit_iff]
    have h1 : ‖(p : ℤ_[p]) * t‖ < ‖(u : ℤ_[p])‖ := by
      rw [PadicInt.norm_units, norm_mul, PadicInt.norm_p]
      have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      calc (p : ℝ)⁻¹ * ‖t‖ ≤ (p : ℝ)⁻¹ * 1 := by
            exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one t) (inv_nonneg.mpr (Nat.cast_nonneg p))
        _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hp
    rw [norm_add_of_norm_lt h1, PadicInt.norm_units]
  obtain ⟨v, hv⟩ := hunit
  have hab : a + b = (v : ℤ_[p]) * (p : ℤ_[p]) ^ n := by
    rw [hv, ht]
    calc a + (p : ℤ_[p]) ^ (n + 1) * t = (u : ℤ_[p]) * (p : ℤ_[p]) ^ n + (p : ℤ_[p]) ^ (n + 1) * t := by
          rw [← hu]
      _ = _ := by ring
  have hac : ac p a = PadicInt.toZMod (u : ℤ_[p]) := by rw [hu, ac_unit_mul_pow]
  rw [hab, ac_unit_mul_pow, hac, hv, map_add, map_mul, toZMod_p, zero_mul, add_zero]

/-- The quasi-character `ω(ac x) |x|_p ^ s`, the integrand of Igusa's zeta function with a character. -/
noncomputable def qc (ω : MulChar (ZMod p) ℂ) (s : ℂ) (x : ℤ_[p]) : ℂ :=
  ω (ac p x) * ((‖x‖ : ℝ) : ℂ) ^ s

theorem zeta_eq_integral_qc (r : ℕ) (g : MvPolynomial (Fin r) ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    zeta p r g ω s = ∫ x, qc ω s (eval x g) ∂IgusaCorner.haar p r := rfl

theorem zeta0_eq_integral_qc (r : ℕ) (g : MvPolynomial (Fin r) ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    zeta0 p r g ω s = ∫ x in {x : Fin r → ℤ_[p] | ∀ i, ‖x i‖ < 1}, qc ω s (eval x g) ∂IgusaCorner.haar p r := rfl

theorem mulChar_zero (ω : MulChar (ZMod p) ℂ) : ω 0 = 0 :=
  MulChar.map_nonunit ω not_isUnit_zero

@[simp] theorem qc_zero (ω : MulChar (ZMod p) ℂ) (s : ℂ) : qc ω s 0 = 0 := by
  simp only [qc, ac_zero, mulChar_zero, norm_zero, Complex.ofReal_zero, zero_mul]

theorem qc_mul (ω : MulChar (ZMod p) ℂ) (s : ℂ) (x y : ℤ_[p]) : qc ω s (x * y) = qc ω s x * qc ω s y := by
  unfold qc
  rw [ac_mul, map_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  ring

theorem qc_add_of_norm_lt (ω : MulChar (ZMod p) ℂ) (s : ℂ) {a b : ℤ_[p]} (h : ‖b‖ < ‖a‖) :
    qc ω s (a + b) = qc ω s a := by
  unfold qc; rw [ac_add_of_norm_lt h, norm_add_of_norm_lt h]

theorem qc_unit (ω : MulChar (ZMod p) ℂ) (s : ℂ) (u : ℤ_[p]ˣ) :
    qc ω s (u : ℤ_[p]) = ω (PadicInt.toZMod (u : ℤ_[p])) := by
  unfold qc; rw [ac_unit, PadicInt.norm_units]; simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]

theorem qc_p (ω : MulChar (ZMod p) ℂ) (s : ℂ) : qc ω s (p : ℤ_[p]) = (p : ℂ) ^ (-s) := by
  unfold qc
  have h1 := ac_p_pow (p := p) 1
  rw [pow_one] at h1
  rw [h1, MulChar.map_one, one_mul, PadicInt.norm_p]
  rw [Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm), Complex.cpow_neg]

theorem qc_p_pow (ω : MulChar (ZMod p) ℂ) (s : ℂ) (n : ℕ) : qc ω s ((p : ℤ_[p]) ^ n) = ((p : ℂ) ^ (-s)) ^ n := by
  induction n with
  | zero =>
    have h0 := ac_p_pow (p := p) 0
    rw [pow_zero] at h0
    simp only [qc, pow_zero, h0, map_one, norm_one, Complex.ofReal_one, Complex.one_cpow, mul_one]
  | succ n ih => rw [pow_succ, qc_mul, ih, qc_p, pow_succ]

theorem qc_pow (ω : MulChar (ZMod p) ℂ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) (x : ℤ_[p]) :
    qc ω s x ^ n = qc (ω ^ n) (n * s) x := by
  unfold qc; rw [mul_pow, MulChar.pow_apply' ω hn, Complex.cpow_nat_mul]

theorem norm_mulChar_le_one (ω : MulChar (ZMod p) ℂ) (a : ZMod p) : ‖ω a‖ ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [mulChar_zero]; simp only [norm_zero, zero_le_one]
  · have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h1 : ω a ^ (p - 1) = 1 := by rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, MulChar.map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one h1 (Nat.sub_ne_zero_of_lt hp)).le

theorem norm_qc_le_one (ω : MulChar (ZMod p) ℂ) {s : ℂ} (hs : 0 ≤ s.re) (x : ℤ_[p]) : ‖qc ω s x‖ ≤ 1 := by
  unfold qc
  rw [norm_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [ac_zero, mulChar_zero, norm_zero, Complex.ofReal_zero, zero_mul, zero_le_one]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
  calc ‖ω (ac p x)‖ * ‖x‖ ^ s.re ≤ 1 * 1 :=
        mul_le_mul (norm_mulChar_le_one ω _) (Real.rpow_le_one hxpos.le (PadicInt.norm_le_one x) hs)
        (Real.rpow_nonneg hxpos.le _) zero_le_one
    _ = 1 := one_mul 1

theorem measurable_qc (ω : MulChar (ZMod p) ℂ) (s : ℂ) : Measurable (qc ω s) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  apply ContinuousAt.continuousWithinAt
  have hev : qc ω s =ᶠ[nhds x] fun y => ω (ac p x) * ((‖y‖ : ℝ) : ℂ) ^ s := by
    have : Metric.ball x ‖x‖ ∈ nhds x := Metric.ball_mem_nhds x hxpos
    filter_upwards [this] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h' := ac_add_of_norm_lt (p := p) (a := x) (b := y - x) hy
    rw [add_sub_cancel] at h'
    simp only [qc, h']
  rw [continuousAt_congr hev]
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.cpow (Complex.continuous_ofReal.comp continuous_norm).continuousAt continuousAt_const
  exact Complex.ofReal_mem_slitPlane.2 hxpos

end IgusaPencil
