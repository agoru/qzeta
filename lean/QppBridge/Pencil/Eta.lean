module

public import QppBridge.Pencil.OneVar
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The zeta function of `η(v) = ∏ (v + c_i)`

On a class `b + p ^ e ℤ_p` on which every `b + c_i` has norm above `p ^ (-e)`, each factor `v + c_i` has the
angular component and the norm of `b + c_i`, so the integrand is constant (`classInt_of_far`). If exactly one
`b + c_{i0}` has norm at most `p ^ (-e)`, it is `p ^ e d`, the factor is `p ^ e (d + z)` and the class gives
`T ^ e` times the other factors times `I(ω, s)` (`classInt_of_near`). Modulo `p`, for the `c_i` distinct modulo `p`
and `ω ≠ 1`, every class gives `p ^ (-1) ω(η(b))` (`zeta_eta_char`); for the `c_i` distinct, at a depth `D` where
they are distinct modulo `p ^ D`, the classes give `Z_η = A(s) + B(s) I(ω, s)` with `A` and `B` entire
(`zeta_eta_entire`).
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime] {k : ℕ}

theorem eval_eta (c : Fin k → ℤ_[p]) (v : ℤ_[p]) :
    eval (fun _ => v) (eta p k c) = ∏ i, (v + c i) := by
  simp only [eta, Fin.isValue, map_prod, map_add, eval_X, eval_C]

theorem zeta_eta_eq (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    zeta p 1 (eta p k c) ω s = ∫ v, qc ω s (∏ i, (v + c i)) ∂haar1 p := by
  rw [zeta_one_eq]; simp_rw [eval_eta]

theorem measurable_qc_eta (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    Measurable fun v : ℤ_[p] => qc ω s (∏ i, (v + c i)) :=
  (measurable_qc ω s).comp (continuous_finsetProd _ fun _ _ => continuous_id.add continuous_const).measurable

theorem integrable_qc_eta (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) {s : ℂ} (hs : 0 ≤ s.re) :
    Integrable (fun v : ℤ_[p] => qc ω s (∏ i, (v + c i))) (haar1 p) :=
  integrable_of_bound (measurable_qc_eta c ω s) 1 fun _ => norm_qc_le_one ω hs _

/-- A class on which every factor is far from `0` gives the constant `∏ qc(b + c_i)`. -/
theorem classInt_of_far (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) (e : ℕ) (b : ℤ_[p])
    (hfar : ∀ i, (p : ℝ) ^ (-(e : ℤ)) < ‖b + c i‖) :
    ∫ z, qc ω s (∏ i, (b + (p : ℤ_[p]) ^ e * z + c i)) ∂haar1 p = qc ω s (∏ i, (b + c i)) := by
  have h : ∀ z, qc ω s (∏ i, (b + (p : ℤ_[p]) ^ e * z + c i)) = qc ω s (∏ i, (b + c i)) := by
    intro z
    rw [qc_prod, qc_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show b + (p : ℤ_[p]) ^ e * z + c i = (b + c i) + (p : ℤ_[p]) ^ e * z by ring]
    exact qc_add_of_norm_lt ω s ((norm_p_pow_mul_le e z).trans_lt (hfar i))
  simp_rw [h]; simp only [integral_const, probReal_univ, one_smul]

/-- A class on which exactly the factor `i0` is near `0` gives `T ^ e ∏_{j ≠ i0} qc(b + c_j) I(ω, s)`. -/
theorem classInt_of_near (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) (e : ℕ) (b : ℤ_[p]) (i0 : Fin k)
    (hnear : ‖b + c i0‖ ≤ (p : ℝ) ^ (-(e : ℤ))) (hfar : ∀ j, j ≠ i0 → (p : ℝ) ^ (-(e : ℤ)) < ‖b + c j‖) :
    ∫ z, qc ω s (∏ i, (b + (p : ℤ_[p]) ^ e * z + c i)) ∂haar1 p =
      ((p : ℂ) ^ (-s)) ^ e * qc ω s (∏ j ∈ Finset.univ.erase i0, (b + c j)) * intQc ω s := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hnear
  obtain ⟨d, hd⟩ := hnear
  have h : ∀ z, qc ω s (∏ i, (b + (p : ℤ_[p]) ^ e * z + c i)) =
      ((p : ℂ) ^ (-s)) ^ e * qc ω s (∏ j ∈ Finset.univ.erase i0, (b + c j)) * qc ω s (d + z) := by
    intro z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), qc_mul, qc_prod, qc_prod]
    have h1 : b + (p : ℤ_[p]) ^ e * z + c i0 = (p : ℤ_[p]) ^ e * (d + z) := by
      rw [show b + (p : ℤ_[p]) ^ e * z + c i0 = (b + c i0) + (p : ℤ_[p]) ^ e * z by ring, hd]; ring
    have h2 : ∏ j ∈ Finset.univ.erase i0, qc ω s (b + (p : ℤ_[p]) ^ e * z + c j) =
        ∏ j ∈ Finset.univ.erase i0, qc ω s (b + c j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [show b + (p : ℤ_[p]) ^ e * z + c j = (b + c j) + (p : ℤ_[p]) ^ e * z by ring]
      exact qc_add_of_norm_lt ω s ((norm_p_pow_mul_le e z).trans_lt (hfar j (Finset.ne_of_mem_erase hj)))
    rw [h1, h2, qc_mul, qc_p_pow]; ring
  simp_rw [h]
  rw [integral_const_mul, integral_add_left_eq_self (fun z => qc ω s z) d]
  rfl

theorem norm_le_inv_p_iff (x : ℤ_[p]) : ‖x‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) ↔ PadicInt.toZMod x = 0 := by
  rw [← mem_cls_zero_iff, mem_cls_one_iff, map_zero]

theorem qc_of_toZMod_ne_zero (ω : MulChar (ZMod p) ℂ) (s : ℂ) {x : ℤ_[p]} (hx : PadicInt.toZMod x ≠ 0) :
    qc ω s x = ω (PadicInt.toZMod x) := by
  obtain ⟨u, hu⟩ := isUnit_of_toZMod_ne_zero hx
  rw [← hu, qc_unit]

/-- For `ω ≠ 1` and the `c_i` distinct modulo `p`, `Z_η(ω) = p ^ (-1) ∑_v ω(η(v))`, the sum over `𝔽_p`. -/
theorem zeta_eta_char (c : Fin k → ℤ_[p]) (hc : Function.Injective fun i => PadicInt.toZMod (c i))
    (ω : MulChar (ZMod p) ℂ) (hω : ω ≠ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    zeta p 1 (eta p k c) ω s = (1 / (p : ℂ)) * ∑ v : ZMod p, ω (∏ i, (v + PadicInt.toZMod (c i))) := by
  rw [zeta_eta_eq, integral_eq_sum_mod_p (integrable_qc_eta c ω hs), one_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hI : intQc ω s = 0 := by rw [intQc_eq ω hs, ite_eq_right hω]
  have hfac : ∀ i, PadicInt.toZMod (rep1 b + c i) = b + PadicInt.toZMod (c i) := by
    intro i; rw [map_add, toZMod_rep1]
  have hrw : ∀ z : ℤ_[p], ∏ i, (rep1 b + (p : ℤ_[p]) * z + c i) =
      ∏ i, (rep1 b + (p : ℤ_[p]) ^ 1 * z + c i) := by intro z; rw [pow_one]
  simp_rw [hrw]
  by_cases hroot : ∃ i0, b + PadicInt.toZMod (c i0) = 0
  · obtain ⟨i0, hi0⟩ := hroot
    have hfar : ∀ j, j ≠ i0 → (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < ‖rep1 b + c j‖ := by
      intro j hj
      rw [← not_le, norm_le_inv_p_iff, hfac]
      intro h
      exact hj (hc (show PadicInt.toZMod (c j) = PadicInt.toZMod (c i0) by
        linear_combination h - hi0))
    rw [classInt_of_near c ω s 1 _ i0 (by rw [norm_le_inv_p_iff, hfac]; exact hi0) hfar, hI, mul_zero,
      Finset.prod_eq_zero (Finset.mem_univ i0) hi0, mulChar_zero]
  · push Not at hroot
    have hfar : ∀ i, (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < ‖rep1 b + c i‖ := by
      intro i; rw [← not_le, norm_le_inv_p_iff, hfac]; exact hroot i
    rw [classInt_of_far c ω s 1 _ hfar, qc_of_toZMod_ne_zero ω s, map_prod]
    · simp_rw [hfac]
    · rw [map_prod]; simp_rw [hfac]; exact Finset.prod_ne_zero_iff.2 fun i _ => hroot i

theorem differentiable_qc_s (ω : MulChar (ZMod p) ℂ) (x : ℤ_[p]) : Differentiable ℂ fun s => qc ω s x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [qc_zero]; exact differentiable_const 0
  · unfold qc
    have hpos : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx).ne'
    exact (Differentiable.const_cpow differentiable_id (Or.inl hpos)).const_mul _

theorem differentiable_T_pow (e : ℕ) : Differentiable ℂ fun s : ℂ => ((p : ℂ) ^ (-s)) ^ e :=
  Differentiable.fun_pow (Differentiable.const_cpow (Differentiable.fun_neg differentiable_id : Differentiable ℂ fun s : ℂ => -s)
    (Or.inl (p_ne_zero_complex (p := p)))) e

/-- A depth at which distinct `p`-adic integers are distinct modulo `p ^ D`. -/
theorem exists_depth (c : Fin k → ℤ_[p]) (hc : Function.Injective c) :
    ∃ D : ℕ, ∀ i j, i ≠ j → (p : ℝ) ^ (-(D : ℤ)) < ‖c i - c j‖ := by
  have hpair : ∀ ij : Fin k × Fin k, ∃ n : ℕ, ij.1 ≠ ij.2 → (p : ℝ) ^ (-(n : ℤ)) < ‖c ij.1 - c ij.2‖ := by
    intro ij
    by_cases h : ij.1 = ij.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · have hpos : 0 < ‖c ij.1 - c ij.2‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h' => h (hc h'))
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ (one_lt_p_real (p := p)))
      exact ⟨n, fun _ => by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn⟩
  choose n hn using hpair
  refine ⟨Finset.univ.sup n, fun i j hij => ?_⟩
  refine lt_of_le_of_lt ?_ (hn (i, j) hij)
  apply zpow_le_zpow_right₀ one_lt_p_real.le
  have : n (i, j) ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ _)
  exact neg_le_neg (Int.ofNat_le.mpr this)

/-- For the `c_i` distinct, `Z_η(ω)(s) = A(s) + B(s) I(ω, s)` on `0 ≤ re s`, with `A` and `B` entire. -/
theorem zeta_eta_entire (c : Fin k → ℤ_[p]) (hc : Function.Injective c) (ω : MulChar (ZMod p) ℂ) :
    ∃ A B : ℂ → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧
      ∀ s : ℂ, 0 ≤ s.re → zeta p 1 (eta p k c) ω s = A s + B s * intQc ω s := by
  obtain ⟨D, hD⟩ := exists_depth c hc
  have hclass : ∀ a : ZMod (p ^ D), ∃ A B : ℂ → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧
      ∀ s : ℂ, ∫ z, qc ω s (∏ i, (rep D a + (p : ℤ_[p]) ^ D * z + c i)) ∂haar1 p = A s + B s * intQc ω s := by
    intro a
    by_cases hnear : ∃ i0, ‖rep D a + c i0‖ ≤ (p : ℝ) ^ (-(D : ℤ))
    · obtain ⟨i0, hi0⟩ := hnear
      have hfar : ∀ j, j ≠ i0 → (p : ℝ) ^ (-(D : ℤ)) < ‖rep D a + c j‖ := by
        intro j hj
        by_contra hle
        push Not at hle
        have h1 := hD j i0 hj
        have h2 : ‖c j - c i0‖ ≤ (p : ℝ) ^ (-(D : ℤ)) := by
          rw [show c j - c i0 = (rep D a + c j) + -(rep D a + c i0) by ring]
          exact (PadicInt.nonarchimedean _ _).trans (by rw [norm_neg]; exact max_le hle hi0)
        exact absurd h1 (not_lt.mpr h2)
      refine ⟨fun _ => 0, fun s => ((p : ℂ) ^ (-s)) ^ D * qc ω s (∏ j ∈ Finset.univ.erase i0, (rep D a + c j)),
        differentiable_const 0, (differentiable_T_pow D).mul (differentiable_qc_s ω _), fun s => ?_⟩
      rw [classInt_of_near c ω s D _ i0 hi0 hfar, zero_add]
    · push Not at hnear
      refine ⟨fun s => qc ω s (∏ i, (rep D a + c i)), fun _ => 0, differentiable_qc_s ω _,
        differentiable_const 0, fun s => ?_⟩
      rw [classInt_of_far c ω s D _ hnear, zero_mul, add_zero]
  choose A B hA hB hAB using hclass
  refine ⟨fun s => ∑ a, ((p : ℂ) ^ D)⁻¹ * A a s, fun s => ∑ a, ((p : ℂ) ^ D)⁻¹ * B a s,
    Differentiable.fun_sum fun a _ => (hA a).const_mul _, Differentiable.fun_sum fun a _ => (hB a).const_mul _,
    fun s hs => ?_⟩
  rw [zeta_eta_eq, integral_eq_sum_mod_pow D (integrable_qc_eta c ω hs), Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hAB a s]; ring

end IgusaPencil
