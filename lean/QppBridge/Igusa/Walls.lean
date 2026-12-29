module

public import QppBridge.Igusa.Poles
public import QppIgusa.Walls

/-!
# The two walls: poles of order two

Each factor `1 - p ^ (-a s) / p ^ b` has order one where it vanishes and zero elsewhere (`order_factor`), so the order
of `denZ (p ^ (-s))` is the number of its factors that vanish (`denZ_order`). At the wall `δ = n` the factors of `X_E`
and `X_S` vanish at `-1 / k0`; at the wall `s_S = -1` those of `x_c` and `X_S` vanish at `-1`. Where the numerator does
not vanish there, the order is `-2`; where it vanishes, at least `-1` (`order_div`).
-/

@[expose] public section

open MvPolynomial

namespace IgusaCorner

open Qpp.Igusa QppMathlib

variable {p : ℕ}

theorem order_factor (hp : 1 < p) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (s0 : ℂ) :
    meromorphicOrderAt (factor p a b) s0 = if factor p a b s0 = 0 then ((1 : ℕ) : WithTop ℤ) else ((0 : ℕ) : WithTop ℤ) := by
  rw [(analyticAt_factor hp a b s0).meromorphicOrderAt_eq]
  split_ifs with h
  · rw [analyticOrderAt_factor_of_eq_zero hp ha h]; rfl
  · rw [analyticOrderAt_factor_of_ne_zero hp h]; rfl

/-- The order of `denZ (p ^ (-s))` at `s0`: the number of its three factors that vanish there. -/
theorem denZ_order (hp : 1 < p) {n k0 d δ : ℕ} (hN : 1 ≤ k0 * δ) (hNS : 1 ≤ NS k0 d δ) (s0 : ℂ) (a2 a3 a4 : ℕ)
    (h2 : meromorphicOrderAt (factor p 1 1) s0 = (a2 : WithTop ℤ))
    (h3 : meromorphicOrderAt (factor p (k0 * δ) n) s0 = (a3 : WithTop ℤ))
    (h4 : meromorphicOrderAt (factor p (NS k0 d δ) (nuS n k0 d)) s0 = (a4 : WithTop ℤ)) :
    meromorphicOrderAt (fun s => denZ p n k0 d δ (expS p s)) s0 = ((a2 + a3 + a4 : ℕ) : WithTop ℤ) := by
  have hp0 : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.ne_zero_of_lt hp : p ≠ 0))
  have hf : (fun s => denZ p n k0 d δ (expS p s)) =
      (fun _ => (p : ℂ) ^ n) * (factor p 1 1 * factor p (k0 * δ) n * factor p (NS k0 d δ) (nuS n k0 d)) := by
    funext s; rw [denZ_expS]; simp only [Pi.mul_apply]; ring
  have m2 := (analyticAt_factor hp 1 1 s0).meromorphicAt
  have m3 := (analyticAt_factor hp (k0 * δ) n s0).meromorphicAt
  have m4 := (analyticAt_factor hp (NS k0 d δ) (nuS n k0 d) s0).meromorphicAt
  rw [hf, meromorphicOrderAt_mul_of_ne_zero analyticAt_const hp0, meromorphicOrderAt_mul (m2.mul m3) m4,
    meromorphicOrderAt_mul m2 m3, h2, h3, h4]
  push_cast; rfl

section Count

open Classical

variable [hpf : Fact p.Prime] {n : ℕ}

/-- `V`: the pairs `(x, v)` of `𝔽_p ^ n × 𝔽_p` with `x ≠ 0`, `h(x) = 0` and `v ^ γ + g(x) = 0`. -/
noncomputable def Vcount (p : ℕ) [Fact p.Prime] (n γ : ℕ) (h g : MvPolynomial (Fin n) ℤ) : ℕ :=
  (Finset.univ.filter fun xv : (Fin n → ZMod p) × ZMod p =>
    xv.1 ≠ 0 ∧ aeval xv.1 h = 0 ∧ xv.2 ^ γ + aeval xv.1 g = 0).card

theorem Vcount_eq_zero_iff (γ : ℕ) (h g : MvPolynomial (Fin n) ℤ) :
    Vcount p n γ h g = 0 ↔
      ¬∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 ∧ ∃ v : ZMod p, v ^ γ + aeval x g = 0 := by
  rw [Vcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro hV ⟨x, hx, hhx, v, hv⟩
    exact hV (Finset.mem_univ (x, v)) ⟨hx, hhx, hv⟩
  · intro hV xv _ hxv
    exact hV ⟨xv.1, hxv.1, hxv.2.1, xv.2, hxv.2.2⟩

/-- `U1` as the pairs of a zero `x` of `h` and a unit `v` with `g(x) + v ^ γ ≠ 0`: the unit `w` is then determined. -/
theorem U1_eq_pairs (k0 d : ℕ) (h g : MvPolynomial (Fin n) ℤ) :
    U1 p n k0 d h g = (Finset.univ.filter fun xv : (Fin n → ZMod p) × (ZMod p)ˣ =>
      aeval xv.1 h = 0 ∧ aeval xv.1 g + (xv.2 : ZMod p) ^ Nat.gcd k0 d ≠ 0).card := by
  rw [U1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij' (fun y _ => (y.1, y.2.1))
    (fun xv hxv => (xv.1, xv.2, Units.mk0 (-(aeval xv.1 g + (xv.2 : ZMod p) ^ Nat.gcd k0 d))
      (neg_ne_zero.mpr (Finset.mem_filter.mp hxv).2.2))) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨hy.1, fun h0 => (y.2.2).ne_zero ?_⟩
    linear_combination hy.2 - h0
  · intro xv hxv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxv ⊢
    refine ⟨hxv.1, ?_⟩
    simp only [neg_add_rev, Units.val_mk0, add_add_neg_add_cancel, add_neg_cancel]
  · rintro ⟨x, v, w⟩ hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Prod.mk.injEq, true_and]
    ext
    simp only [Units.val_mk0]
    linear_combination -hy.2
  · intro xv _; rfl

theorem card_zero_unit_pairs (h : MvPolynomial (Fin n) ℤ) :
    (Finset.univ.filter fun xv : (Fin n → ZMod p) × (ZMod p)ˣ => aeval xv.1 h = 0).card = S1 p n h * (p - 1) := by
  have e : (Finset.univ.filter fun xv : (Fin n → ZMod p) × (ZMod p)ˣ => aeval xv.1 h = 0) =
      (Finset.univ.filter fun x : Fin n → ZMod p => aeval x h = 0) ×ˢ Finset.univ := by
    ext xv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
  rw [e, Finset.card_product, Finset.card_univ, ZMod.card_units, S1, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The count of the wall `s_S = -1`: `(p - 1) S1 + C1 = U1 + 1 + V`. -/
theorem count_identity (k0 d : ℕ) (hd : 1 ≤ d) (h g : MvPolynomial (Fin n) ℤ) (hh : constantCoeff h = 0)
    (hg : constantCoeff g = 0) :
    (p - 1) * S1 p n h + C1 p n h g = U1 p n k0 d h g + 1 + Vcount p n (Nat.gcd k0 d) h g := by
  set γ := Nat.gcd k0 d
  have hγ : γ ≠ 0 := (Nat.gcd_pos_of_pos_right _ hd).ne'
  have h0 : aeval (0 : Fin n → ZMod p) h = 0 := by simp only [aeval_zero, algebraMap_int_eq, hh, eq_intCast, Int.cast_zero]
  have g0 : aeval (0 : Fin n → ZMod p) g = 0 := by simp only [aeval_zero, algebraMap_int_eq, hg, eq_intCast, Int.cast_zero]
  -- the pairs of a zero and a unit, split by `g(x) + v ^ γ = 0`
  set A := Finset.univ.filter fun xv : (Fin n → ZMod p) × (ZMod p)ˣ => aeval xv.1 h = 0
  have hA := Finset.card_filter_add_card_filter_not (s := A)
    (fun xv : (Fin n → ZMod p) × (ZMod p)ˣ => aeval xv.1 g + (xv.2 : ZMod p) ^ γ ≠ 0)
  rw [card_zero_unit_pairs, Finset.filter_filter, Finset.filter_filter, ← U1_eq_pairs] at hA
  -- `C1 = 1 + #{x ≠ 0 : h(x) = g(x) = 0}`
  have hC : C1 p n h g = 1 + (Finset.univ.filter fun x : Fin n → ZMod p =>
      x ≠ 0 ∧ aeval x h = 0 ∧ aeval x g = 0).card := by
    rw [C1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun x : Fin n → ZMod p => aeval x h = 0 ∧ aeval x g = 0) (fun x => x = 0)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    have e1 : (Finset.univ.filter fun x : Fin n → ZMod p => (aeval x h = 0 ∧ aeval x g = 0) ∧ x = 0) = {0} := by
      ext x; constructor
      · intro hx; simp only [Finset.mem_filter] at hx; simp only [hx.2.2, Finset.mem_singleton]
      · intro hx; rw [Finset.mem_singleton] at hx; subst hx; simp only [Finset.mem_filter, Finset.mem_univ, h0, g0, and_self]
    have e2 : (Finset.univ.filter fun x : Fin n → ZMod p => (aeval x h = 0 ∧ aeval x g = 0) ∧ ¬x = 0) =
        Finset.univ.filter fun x : Fin n → ZMod p => x ≠ 0 ∧ aeval x h = 0 ∧ aeval x g = 0 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [e1, e2, Finset.card_singleton] at this
    exact this.symm
  -- `V` split by `v = 0`
  have hV := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun xv : (Fin n → ZMod p) × ZMod p =>
      xv.1 ≠ 0 ∧ aeval xv.1 h = 0 ∧ xv.2 ^ γ + aeval xv.1 g = 0) (fun xv => xv.2 = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at hV
  have hVz : (Finset.univ.filter fun xv : (Fin n → ZMod p) × ZMod p =>
      (xv.1 ≠ 0 ∧ aeval xv.1 h = 0 ∧ xv.2 ^ γ + aeval xv.1 g = 0) ∧ xv.2 = 0).card =
      (Finset.univ.filter fun x : Fin n → ZMod p => x ≠ 0 ∧ aeval x h = 0 ∧ aeval x g = 0).card := by
    refine Finset.card_bij' (fun xv _ => xv.1) (fun x _ => (x, 0)) ?_ ?_ ?_ ?_
    · intro xv hxv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxv ⊢
      obtain ⟨⟨hx, hhx, hv⟩, hv0⟩ := hxv
      rw [hv0, zero_pow hγ, zero_add] at hv
      exact ⟨hx, hhx, hv⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨⟨hx.1, hx.2.1, by rw [zero_pow hγ, zero_add]; exact hx.2.2⟩, by simp only⟩
    · intro xv hxv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxv
      exact Prod.ext rfl hxv.2.symm
    · intro x _; rfl
  have hVu : (Finset.univ.filter fun xv : (Fin n → ZMod p) × ZMod p =>
      (xv.1 ≠ 0 ∧ aeval xv.1 h = 0 ∧ xv.2 ^ γ + aeval xv.1 g = 0) ∧ ¬xv.2 = 0).card =
      (Finset.univ.filter fun xv : (Fin n → ZMod p) × (ZMod p)ˣ =>
        aeval xv.1 h = 0 ∧ ¬aeval xv.1 g + (xv.2 : ZMod p) ^ γ ≠ 0).card := by
    refine Finset.card_bij' (fun xv hxv => (xv.1, Units.mk0 xv.2 (Finset.mem_filter.mp hxv).2.2))
      (fun xu _ => (xu.1, (xu.2 : ZMod p))) ?_ ?_ ?_ ?_
    · intro xv hxv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxv ⊢
      refine ⟨hxv.1.2.1, ?_⟩
      simp only [Units.val_mk0, not_not]
      linear_combination hxv.1.2.2
    · intro xu hxu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hxu ⊢
      refine ⟨⟨fun hx0 => ?_, hxu.1, by linear_combination hxu.2⟩, xu.2.ne_zero⟩
      rw [hx0, g0, zero_add] at hxu
      exact xu.2.ne_zero (pow_eq_zero_iff hγ |>.mp hxu.2)
    · intro xv _; rfl
    · intro xu _; ext <;> rfl
  rw [hVz, hVu] at hV
  rw [Vcount, ← hV, hC]
  have : (Finset.univ.filter fun xv : (Fin n → ZMod p) × (ZMod p)ˣ =>
      aeval xv.1 h = 0 ∧ ¬aeval xv.1 g + (xv.2 : ZMod p) ^ γ ≠ 0).card + U1 p n k0 d h g =
      S1 p n h * (p - 1) := by rw [← hA]; ring
  rw [Nat.mul_comm (p - 1)]
  rw [← this]; ring

end Count

/-- `p ^ (-s)` at `-1 / k0` is a `k0`-th root of `p`. -/
theorem expS_wall_pow {k0 : ℕ} (hk : k0 ≠ 0) : expS p (-1 / (k0 : ℂ)) ^ k0 = p := by
  rw [expS, ← Complex.cpow_nat_mul]
  have : (k0 : ℂ) * -(-1 / (k0 : ℂ)) = 1 := by field_simp
  rw [this, Complex.cpow_one]

theorem expS_neg_one : expS p (-1) = p := by rw [expS, neg_neg, Complex.cpow_one]

section Walls

variable [hpf : Fact p.Prime] {n k0 d δ : ℕ} {h e g t : MvPolynomial (Fin n) ℤ}

/-- The wall `δ = n`, from the values of `X_E`, `X_S` and `P1` at the root `T0` of `T ^ k0 = p`. -/
theorem wall_of_values (hrat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t)
    (hXE : expS p (-1 / (k0 : ℂ)) ^ (k0 * δ) / (p : ℂ) ^ n = 1)
    (hXS : expS p (-1 / (k0 : ℂ)) ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d = 1)
    (hP1 : P1 p n k0 d δ (expS p (-1 / (k0 : ℂ))) = (rho k0 d : ℂ))
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    ((∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0) → meromorphicOrderAt F (-1 / (k0 : ℂ)) = -2) ∧
      ((¬∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0) → -1 ≤ meromorphicOrderAt F (-1 / (k0 : ℂ))) := by
  have hp := hpf.out
  obtain ⟨-, -, hρ, -, -, hNS, -⟩ := corner_sizes hc
  have hk2 := hc.two_le_k0
  have hδ1 := hc.one_le_delta
  set s0 : ℂ := -1 / (k0 : ℂ)
  set T0 := expS p s0
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hT0k : T0 ^ k0 = p := expS_wall_pow (Nat.ne_zero_of_lt hk2)
  have hT0p : T0 ≠ p := by
    intro hT
    rw [hT] at hT0k
    have : p ^ k0 = p ^ 1 := by rw [pow_one]; exact_mod_cast hT0k
    have := Nat.pow_right_injective hp.two_le this
    exact absurd this (Nat.ne_of_gt hk2)
  -- the orders of the factors
  have hN1 : 1 ≤ k0 * δ := Nat.mul_pos (Nat.zero_lt_of_lt hk2) hδ1
  have z2 : factor p 1 1 s0 ≠ 0 := (factor_ne_zero_iff hp.one_lt 1 1 s0).mpr (by rw [pow_one, pow_one]; exact hT0p)
  have z3 : factor p (k0 * δ) n s0 = 0 := by unfold factor; rw [hXE, sub_self]
  have z4 : factor p (NS k0 d δ) (nuS n k0 d) s0 = 0 := by unfold factor; rw [hXS, sub_self]
  have o2 : meromorphicOrderAt (factor p 1 1) s0 = ((0 : ℕ) : WithTop ℤ) := by
    rw [order_factor hp.one_lt le_rfl]; simp only [z2, ↓reduceIte, CharP.cast_eq_zero]
  have o3 : meromorphicOrderAt (factor p (k0 * δ) n) s0 = ((1 : ℕ) : WithTop ℤ) := by
    rw [order_factor hp.one_lt hN1, z3]; simp only [↓reduceIte, Nat.cast_one]
  have o4 : meromorphicOrderAt (factor p (NS k0 d δ) (nuS n k0 d)) s0 = ((1 : ℕ) : WithTop ℤ) := by
    rw [order_factor hp.one_lt hNS, z4]; simp only [↓reduceIte, Nat.cast_one]
  have hDo := denZ_order hp.one_lt hN1 hNS s0 0 1 1 o2 o3 o4
  have hN : AnalyticAt ℂ (fun s => cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g)
      (expS p s)) s0 :=
    analyticAt_comp_expS hp.one_lt (fun T => (differentiable_cornerNumerator p n k0 d δ _ _ _).analyticAt T) _
  have hD : AnalyticAt ℂ (fun s => denZ p n k0 d δ (expS p s)) s0 :=
    analyticAt_comp_expS hp.one_lt (fun T => (differentiable_denZ p n k0 d δ).analyticAt T) _
  have hdiv := order_div hN hD hDo
  -- the value of the numerator at `T0`
  have hNum : cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) T0 =
      ((p : ℂ) - 1) * ((S1 p n h : ℂ) - 1) * (rho k0 d : ℂ) * (1 - T0 / p) := by
    simp only [cornerNumerator]
    rw [hXE, hXS, hP1]
    ring
  have hS1 : 1 ≤ S1 p n h := by
    have := (Qpp.Igusa.classes_mod_iff _ _ _).mp (classes_mod_S1 (p := p) ⟨0, Nat.zero_lt_of_lt hc.two_le_n⟩ h
      (constantCoeff_of_homogeneous hc.h_homogeneous hδ1) (r := h.support.card + 1) (Nat.le_add_left 1 _) (Nat.le_succ _)
      (pad := Finsupp.single ⟨0, Nat.zero_lt_of_lt hc.two_le_n⟩ 1) (Finsupp.single_ne_zero.mpr one_ne_zero)
      (Nat.le_of_succ_le hc.two_le_n))
    exact this.2.2.1
  have hNum_ne : cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) T0 ≠ 0 ↔
      2 ≤ S1 p n h := by
    rw [hNum]
    have h1 : (p : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hp.one_lt.ne'
    have h2 : (rho k0 d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hρ : rho k0 d ≠ 0)
    have h3 : 1 - T0 / p ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hp0]; exact hT0p
    constructor
    · intro hne
      by_contra hlt
      have : S1 p n h = 1 := Nat.le_antisymm (Nat.le_of_not_lt hlt) hS1
      apply hne; rw [this]; push_cast; ring
    · intro h2le
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero h1 ?_) h2) h3
      rw [sub_ne_zero]; exact_mod_cast (Nat.ne_of_gt h2le : S1 p n h ≠ 1)
  rw [← two_le_S1_iff (constantCoeff_of_homogeneous hc.h_homogeneous hδ1), order_eq_zetaExt hrat hc hF hFZ]
  have hz : zetaExt p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) = fun s =>
      cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) (expS p s) /
        denZ p n k0 d δ (expS p s) := rfl
  rw [hz]
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · rw [hdiv.1.mpr (hNum_ne.mpr h2)]; rfl
  · have h0 : cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) (expS p s0) = 0 := by
      by_contra hne; exact h2 (hNum_ne.mp hne)
    have := hdiv.2 h0
    exact le_trans (le_of_eq rfl) this

/-- The wall `s_S = -1` (`κ = 1`, `n + ρ = N + d`), from the values of `X_S` and `p P2` at `T = p`. -/
theorem minusOne_of_values (hrat : Qpp.Igusa.thm_igusa_rational.statement) (hc : FormedCorner p n k0 d δ h e g t)
    (hκ : kappa k0 d = 1) (hn : n + rho k0 d = k0 * δ + d)
    (hXS : (p : ℂ) ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d = 1)
    (hP2 : (p : ℂ) * P2 p n k0 d δ (p : ℂ) = 1)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    ((∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 ∧ ∃ v : ZMod p, v ^ Nat.gcd k0 d + aeval x g = 0) →
        meromorphicOrderAt F (-1) = -2) ∧
      ((¬∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 ∧ ∃ v : ZMod p, v ^ Nat.gcd k0 d + aeval x g = 0) →
        -1 ≤ meromorphicOrderAt F (-1)) := by
  have hp := hpf.out
  obtain ⟨hγ, -, hρ, hkγ, hdγ, hNS, -⟩ := corner_sizes hc
  have hk2 := hc.two_le_k0
  have hδ1 := hc.one_le_delta
  have hd1 := hc.one_le_d
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- `n > N`: `d = k0 ρ ≥ 2 ρ`
  have hNn : k0 * δ < n := by
    rw [hκ, mul_one] at hkγ
    have hd' : d = k0 * rho k0 d := by
      have := hdγ; rw [← hkγ] at this; exact this
    have := Nat.mul_le_mul_right (rho k0 d) hk2
    refine Nat.lt_of_add_lt_add_right (n := rho k0 d) ?_
    rw [hn]
    exact Nat.add_lt_add_left ((lt_mul_of_one_lt_left hρ Nat.one_lt_two).trans_le (this.trans_eq hd'.symm)) _
  have hpow : (p : ℂ) ^ (k0 * δ) ≠ (p : ℂ) ^ n := by
    intro hh
    have : p ^ (k0 * δ) = p ^ n := by exact_mod_cast hh
    exact absurd (Nat.pow_right_injective hp.two_le this) hNn.ne
  have hN1 : 1 ≤ k0 * δ := Nat.mul_pos (Nat.zero_lt_of_lt hk2) hδ1
  have hT : expS p (-1) = p := expS_neg_one
  have z2 : factor p 1 1 (-1) = 0 := by unfold factor; rw [hT]; simp only [pow_one, ne_eq, hp0, not_false_eq_true, div_self, sub_self]
  have z3 : factor p (k0 * δ) n (-1) ≠ 0 := by
    rw [factor_ne_zero_iff hp.one_lt, hT]; exact hpow
  have z4 : factor p (NS k0 d δ) (nuS n k0 d) (-1) = 0 := by unfold factor; rw [hT, hXS, sub_self]
  have o2 : meromorphicOrderAt (factor p 1 1) (-1) = ((1 : ℕ) : WithTop ℤ) := by
    rw [order_factor hp.one_lt le_rfl, z2]; simp only [↓reduceIte, Nat.cast_one]
  have o3 : meromorphicOrderAt (factor p (k0 * δ) n) (-1) = ((0 : ℕ) : WithTop ℤ) := by
    rw [order_factor hp.one_lt hN1]; simp only [z3, ↓reduceIte, CharP.cast_eq_zero]
  have o4 : meromorphicOrderAt (factor p (NS k0 d δ) (nuS n k0 d)) (-1) = ((1 : ℕ) : WithTop ℤ) := by
    rw [order_factor hp.one_lt hNS, z4]; simp only [↓reduceIte, Nat.cast_one]
  have hDo := denZ_order hp.one_lt hN1 hNS (-1) 1 0 1 o2 o3 o4
  have hNa : AnalyticAt ℂ (fun s => cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g)
      (expS p s)) (-1) :=
    analyticAt_comp_expS hp.one_lt (fun T => (differentiable_cornerNumerator p n k0 d δ _ _ _).analyticAt T) _
  have hDa : AnalyticAt ℂ (fun s => denZ p n k0 d δ (expS p s)) (-1) :=
    analyticAt_comp_expS hp.one_lt (fun T => (differentiable_denZ p n k0 d δ).analyticAt T) _
  have hdiv := order_div hNa hDa hDo
  -- the value of the numerator at `T = p`
  have hhom := constantCoeff_of_homogeneous hc.h_homogeneous hδ1
  have hgom := constantCoeff_of_homogeneous hc.g_homogeneous (Nat.le_add_left_of_le hd1)
  have hcount := count_identity (p := p) (n := n) k0 d hd1 h g hhom hgom
  have hcountC : ((p : ℂ) - 1) * (S1 p n h : ℂ) + (C1 p n h g : ℂ) =
      (U1 p n k0 d h g : ℂ) + 1 + (Vcount p n (Nat.gcd k0 d) h g : ℂ) := by
    have := congrArg (Nat.cast : ℕ → ℂ) hcount
    push_cast [Nat.cast_sub hp.one_lt.le] at this
    exact this
  have hP2' : P2 p n k0 d δ (p : ℂ) = (p : ℂ)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hP2)
  have hNum : cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) (expS p (-1)) =
      -((1 - (p : ℂ)) * (1 - (p : ℂ) ^ (k0 * δ) / (p : ℂ) ^ n) *
        (Vcount p n (Nat.gcd k0 d) h g : ℂ)) := by
    rw [hT]
    simp only [cornerNumerator]
    rw [hXS, hP2', div_self hp0]
    have hpinv : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp0
    linear_combination (-((1 - (p : ℂ)) * (1 - (p : ℂ) ^ (k0 * δ) / (p : ℂ) ^ n))) * hcountC +
      ((1 - (p : ℂ)) * (1 - (p : ℂ) ^ (k0 * δ) / (p : ℂ) ^ n) * (1 - (C1 p n h g : ℂ))) * hpinv
  have hNum_ne : cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) (expS p (-1)) ≠ 0 ↔
      ∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 ∧ ∃ v : ZMod p, v ^ Nat.gcd k0 d + aeval x g = 0 := by
    rw [hNum, neg_ne_zero, ← not_not (a := ∃ x : Fin n → ZMod p, _), ← Vcount_eq_zero_iff]
    have h1 : 1 - (p : ℂ) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hp.one_lt.ne
    have h2 : 1 - (p : ℂ) ^ (k0 * δ) / (p : ℂ) ^ n ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq (pow_ne_zero _ hp0)]; exact hpow
    constructor
    · intro hne hV; apply hne; rw [hV]; simp only [CharP.cast_eq_zero, mul_zero]
    · intro hV; exact mul_ne_zero (mul_ne_zero h1 h2) (by exact_mod_cast hV)
  rw [← hNum_ne, order_eq_zetaExt hrat hc hF hFZ]
  have hz : zetaExt p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) = fun s =>
      cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) (expS p s) /
        denZ p n k0 d δ (expS p s) := rfl
  rw [hz]
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · rw [hdiv.1.mpr h2]; rfl
  · have h0 : cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) (expS p (-1)) = 0 := by
      by_contra hne; exact h2 hne
    exact le_trans (le_of_eq rfl) (hdiv.2 h0)

end Walls

section Values

theorem map_gP1 {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    (p n k0 d δ : ℕ) (T : R) : φ (gP1 R p n k0 d δ T) = gP1 S p n k0 d δ (φ T) := by
  simp only [gP1, map_sum, map_mul, AlgHom.commutes, map_pow]

theorem gP1_complex (p n k0 d δ : ℕ) (T : ℂ) : gP1 ℂ p n k0 d δ T = P1 p n k0 d δ T := by
  unfold gP1 P1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [cq, eq_ratCast]; push_cast; rw [div_eq_mul_inv, mul_comm]

/-- Two polynomials over `ℚ` equal at every rational point of `(0, 1)` are equal. -/
theorem poly_eq_of_Ioo {A B : Polynomial ℚ} (h : ∀ T : ℚ, 0 < T → T < 1 → A.eval T = B.eval T) : A = B :=
  sub_eq_zero.mp (eq_zero_of_eval_Ioo _ fun T h0 h1 => by rw [Polynomial.eval_sub, h T h0 h1, sub_self])

/-- A cut at the letter `q = T ^ k / p`, `T ^ E = p ^ F q ^ F` for every `T` in `ℚ_{>0}`, read at a root `τ` of
`τ ^ k = p`: `τ ^ E = p ^ F`. -/
theorem root_value {p k E F : ℕ} (hp : 0 < p)
    (H : ∀ T q : ℚ, 0 < T → 0 < q → q * p = T ^ k → T ^ E = (p : ℚ) ^ F * q ^ F) {τ : ℂ} (hτ : τ ^ k = p) :
    τ ^ E = (p : ℂ) ^ F := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpoly : (Polynomial.X ^ E : Polynomial ℚ) =
      Polynomial.C ((p : ℚ) ^ F) * (Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X ^ k) ^ F := by
    refine poly_eq_of_Ioo fun T h0 _ => ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    refine H T _ h0 (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hp)) (pow_pos h0 _)) ?_
    field_simp
  have := congrArg (Polynomial.aeval τ) hpoly
  simp only [map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at this
  rw [this, hτ]
  push_cast
  rw [inv_mul_cancel₀ (by exact_mod_cast hp.ne'), one_pow, mul_one]

variable {p : ℕ} [hpf : Fact p.Prime] {n k0 d δ : ℕ} {h e g t : MvPolynomial (Fin n) ℤ}

/-- The values at the wall `δ = n`, from the native rows (ecut), (scut) and (sum) of `lem:walls`. -/
theorem wall_values (hW1 : Qpp.Walls.lem_walls_ecut.statement) (hW2 : Qpp.Walls.lem_walls_scut.statement)
    (hW3 : Qpp.Walls.lem_walls_sum.statement) (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ = n) :
    expS p (-1 / (k0 : ℂ)) ^ (k0 * δ) / (p : ℂ) ^ n = 1 ∧
      expS p (-1 / (k0 : ℂ)) ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d = 1 ∧
      P1 p n k0 d δ (expS p (-1 / (k0 : ℂ))) = (rho k0 d : ℂ) := by
  subst hδ
  have hp := hpf.out
  obtain ⟨hγ, hκ, hρ, hkγ, hdγ, -, -⟩ := corner_sizes hc
  have hk2 := hc.two_le_k0
  have hn1 : 1 ≤ δ := hc.one_le_delta
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  set τ := expS p (-1 / (k0 : ℂ))
  have hτ : τ ^ k0 = p := expS_wall_pow (Nat.ne_zero_of_lt hk2)
  refine ⟨?_, ?_, ?_⟩
  · rw [root_value hp.pos (fun T q hT hq hqp => hW1 k0 δ T p q (Nat.le_of_succ_le hk2) hn1 hT hpos hq hqp) hτ,
      div_self (pow_ne_zero _ hp0)]
  · have hNSe : NS k0 d δ = kappa k0 d * (k0 * δ + Nat.gcd k0 d * rho k0 d) := by
      unfold NS; rw [← hdγ]
    rw [hNSe, root_value hp.pos (fun T q hT hq hqp =>
      hW2 (Nat.gcd k0 d) (kappa k0 d) (rho k0 d) δ k0 T p q hγ hκ hρ hn1 (Nat.le_of_succ_le hk2) hT hpos hq hkγ hqp) hτ]
    exact div_self (pow_ne_zero _ hp0)
  · -- the polynomial identity of (sum) at the letter `Q = X ^ k0 / p`
    set Q : Polynomial ℚ := Polynomial.C ((p : ℚ)⁻¹) * Polynomial.X ^ k0
    have hpoly : Q * gP1 (Polynomial ℚ) p δ k0 d δ Polynomial.X +
        (1 - Q) * ∑ b ∈ Finset.Icc 1 (rho k0 d), ∑ i ∈ Finset.Icc 1 (δ * (kappa k0 d * b / rho k0 d + 1) + b), Q ^ i =
        Polynomial.C ((rho k0 d : ℚ)) * Q := by
      refine poly_eq_of_Ioo fun T h0 h1 => ?_
      have hq : 0 < (p : ℚ)⁻¹ * T ^ k0 := mul_pos (inv_pos.mpr hpos) (pow_pos h0 _)
      have hq1 : (p : ℚ)⁻¹ * T ^ k0 < 1 := by
        have hT1 : T ^ k0 < 1 := pow_lt_one₀ h0.le h1 (Nat.ne_zero_of_lt hk2)
        have : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
        calc (p : ℚ)⁻¹ * T ^ k0 ≤ 1 * T ^ k0 :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ this) (pow_nonneg h0.le _)
          _ < 1 := by rw [one_mul]; exact hT1
      have hs := hW3 δ k0 (rho k0 d) (seqA (kappa k0 d) (rho k0 d)) T p ((p : ℚ)⁻¹ * T ^ k0)
        (1 - (p : ℚ)⁻¹ * T ^ k0) hn1 (Nat.le_of_succ_le hk2) hρ h0 hpos hq (sub_pos.mpr hq1) (by field_simp) (by ring)
      rw [native_P1] at hs
      have hsum2 : ∑ b ∈ ((Finset.Icc 1 (rho k0 d)).subtype (fun n => 1 ≤ n) : Finset ℕ+),
          ∑ i ∈ Finset.Icc 1 (δ * (seqA (kappa k0 d) (rho k0 d) b : ℕ) + (b : ℕ)), ((p : ℚ)⁻¹ * T ^ k0) ^ i =
          ∑ b ∈ Finset.Icc 1 (rho k0 d), ∑ i ∈ Finset.Icc 1 (δ * (kappa k0 d * b / rho k0 d + 1) + b),
            ((p : ℚ)⁻¹ * T ^ k0) ^ i := by
        rw [← pnat_sum]; rfl
      rw [hsum2] at hs
      have hgP : (gP1 (Polynomial ℚ) p δ k0 d δ Polynomial.X).eval T = gP1 ℚ p δ k0 d δ T := by
        rw [← Polynomial.coe_aeval_eq_eval, map_gP1, Polynomial.aeval_X]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hgP, Q]
      linear_combination hs
    have := congrArg (Polynomial.aeval τ) hpoly
    have hQτ : Polynomial.aeval τ Q = 1 := by
      simp only [Q, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, hτ]
      push_cast; exact inv_mul_cancel₀ hp0
    simp only [map_add, map_mul, map_sub, map_one, map_sum, map_pow, hQτ, sub_self, zero_mul, add_zero,
      one_mul, mul_one, Polynomial.aeval_C, eq_ratCast, map_gP1, Polynomial.aeval_X] at this
    rw [gP1_complex] at this
    rw [this]; push_cast; ring

/-- The values at the wall `s_S = -1`, from the native rows (mcut) and (mpole) of `lem:walls` at the letter
`c = 1`. -/
theorem minusOne_values (hM1 : Qpp.Walls.lem_walls_mcut.statement) (hM2 : Qpp.Walls.lem_walls_mpole.statement)
    (hc : FormedCorner p n k0 d δ h e g t) (hκ : kappa k0 d = 1) (hn : n + rho k0 d = k0 * δ + d) :
    (p : ℂ) ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d = 1 ∧ (p : ℂ) * P2 p n k0 d δ (p : ℂ) = 1 := by
  have hp := hpf.out
  obtain ⟨-, -, hρ, -, -, -, -⟩ := corner_sizes hc
  have hk2 := hc.two_le_k0
  have hδ1 := hc.one_le_delta
  have hd1 := hc.one_le_d
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hN1 : 1 ≤ k0 * δ := Nat.mul_pos (Nat.zero_lt_of_lt hk2) hδ1
  have hn2 := hc.two_le_n
  have m1 := hM1 (k0 * δ) d n (rho k0 d) p p 1 hN1 hd1 (Nat.le_of_succ_le hn2) hρ hpos hpos one_pos hn (one_mul _)
  have m2 := hM2 (k0 * δ) d n (rho k0 d) 1 (rho k0 d + 1) p p 1 hN1 hd1 (Nat.le_of_succ_le hn2) hρ le_rfl (Nat.le_add_left 1 _) hpos hpos
    one_pos hn (one_mul _) rfl le_rfl
  simp only [one_pow, mul_one] at m1 m2
  have m1' : (p : ℂ) ^ (k0 * δ + d) = (p : ℂ) ^ (n + rho k0 d) := by exact_mod_cast m1
  have m2' : (p : ℂ) * (p : ℂ) ^ (k0 * δ + d) = (p : ℂ) ^ (n + (rho k0 d + 1)) := by exact_mod_cast m2
  refine ⟨?_, ?_⟩
  · have e1 : NS k0 d δ = k0 * δ + d := by simp only [NS, hκ, one_mul, Nat.add_left_cancel_iff]
    have e2 : nuS n k0 d = n + rho k0 d := by simp only [nuS, hκ, mul_one, Nat.add_left_cancel_iff]
    rw [e1, e2, m1', div_self (pow_ne_zero _ hp0)]
  · unfold P2
    rw [hκ, Finset.Icc_self, Finset.sum_singleton]
    simp only [mul_one, Nat.div_one]
    rw [mul_div_assoc', m2', div_self (pow_ne_zero _ hp0)]

/-- `wall`, from the Q++ theorem `rational` and the rows of `lem:walls`. -/
theorem wall_of_native (hrat : Qpp.Igusa.thm_igusa_rational.statement) (hW1 : Qpp.Walls.lem_walls_ecut.statement)
    (hW2 : Qpp.Walls.lem_walls_scut.statement) (hW3 : Qpp.Walls.lem_walls_sum.statement)
    (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ = n) (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    ((∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0) → meromorphicOrderAt F (-1 / (k0 : ℂ)) = -2) ∧
      ((¬∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0) → -1 ≤ meromorphicOrderAt F (-1 / (k0 : ℂ))) := by
  obtain ⟨h1, h2, h3⟩ := wall_values hW1 hW2 hW3 hc hδ
  exact wall_of_values hrat hc h1 h2 h3 F hF hFZ

/-- `minusOne`, from the Q++ theorem `rational` and the rows of `lem:walls`. -/
theorem minusOne_of_native (hrat : Qpp.Igusa.thm_igusa_rational.statement)
    (hM1 : Qpp.Walls.lem_walls_mcut.statement) (hM2 : Qpp.Walls.lem_walls_mpole.statement)
    (hc : FormedCorner p n k0 d δ h e g t) (hκ : kappa k0 d = 1) (hn : n + rho k0 d = k0 * δ + d)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    ((∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 ∧ ∃ v : ZMod p, v ^ Nat.gcd k0 d + aeval x g = 0) →
        meromorphicOrderAt F (-1) = -2) ∧
      ((¬∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 ∧ ∃ v : ZMod p, v ^ Nat.gcd k0 d + aeval x g = 0) →
        -1 ≤ meromorphicOrderAt F (-1)) := by
  obtain ⟨h1, h2⟩ := minusOne_values hM1 hM2 hc hκ hn
  exact minusOne_of_values hrat hc hκ hn h1 h2 F hF hFZ

end Values

end IgusaCorner
