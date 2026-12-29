module

public import QppIgusa.Igusa
public import QppBridge.Eisenstein
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The native pole of a series, read on its power series

A `Line` `μ` is the power series `M = ∑_{k ≥ 1} μ k X ^ k` (`lineSeries`). For a bound `E` of its co-degrees, a
`Poly` `B` is read as the polynomial `annih E B = ∑ wt l X ^ (E - dg l)`. A pair `(B, C)` that clears `μ` from `L`
makes the coefficients of `(annih E B - annih E C) * M` vanish past `L + E`, so the product is a polynomial
(`exists_poly_of_clears`); and every polynomial `A` of degree below `E` with `A * M` a polynomial is
`annih E B - annih E C` for a pair that clears `μ` (`clears_of_mul`).

With `t = p ^ (1 / N_S)`, real, `T_S = t ^ ν` and `τ = 1 / t`, the readout `ν ε + N_S = N_S w + v` of a co-degree `ε`
gives `τ ^ v / p ^ w = τ ^ (ν ε) / p`. So the pair vanishes at `τ ^ ν` exactly when `annih E B - annih E C` vanishes at
`T_S` (`vanishes_iff`). One way, the identity of the pair at every positive rational is an identity of polynomials,
read at `τ`. The other way, its reduced polynomial times `z ^ N_S` is, at `1 / z`, a polynomial of degree below `N_S`
with the root `t`, whose minimal polynomial over `ℚ` is `X ^ N_S - p` (by the criterion of Eisenstein, `Qpp.Cite.irreducible_X_pow_sub_prime`),
so it is zero.
-/

@[expose] public section

open Polynomial

namespace IgusaCorner

open Qpp.Igusa

/-- The power series `∑_{k ≥ 1} μ k X ^ k` of a `Line`. -/
noncomputable def lineSeries (μ : Line) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if h : 0 < k then ((μ ⟨k, h⟩ : ℚ)) else 0

theorem coeff_lineSeries (μ : Line) (k : ℕ+) : PowerSeries.coeff (k : ℕ) (lineSeries μ) = (μ k : ℚ) := by
  rw [lineSeries, PowerSeries.coeff_mk, dif_pos k.pos]
  rfl

theorem coeff_lineSeries' (μ : Line) (m : ℕ) (k : ℕ+) (h : m = (k : ℕ)) :
    PowerSeries.coeff m (lineSeries μ) = (μ k : ℚ) := by
  subst h; exact coeff_lineSeries μ k

/-- `annih E B = ∑ wt l X ^ (E - dg l)`. -/
noncomputable def annih {r : ℕ} (E : ℕ) (B : Poly r) : ℚ[X] :=
  ∑ l, C (B.wt l : ℚ) * X ^ (E - (B.dg l : ℕ))

theorem coeff_annih_mul (μ : Line) {r : ℕ} (E : ℕ) (B : Poly r) (hE : ∀ l, (B.dg l : ℕ) ≤ E) (j : ℕ)
    (hj : E ≤ j) :
    PowerSeries.coeff j ((annih E B : PowerSeries ℚ) * lineSeries μ) =
      ∑ l, (B.wt l : ℚ) * PowerSeries.coeff (j - E + (B.dg l : ℕ)) (lineSeries μ) := by
  have hsum : ((annih E B : ℚ[X]) : PowerSeries ℚ) =
      ∑ l, ((C (B.wt l : ℚ) * X ^ (E - (B.dg l : ℕ)) : ℚ[X]) : PowerSeries ℚ) :=
    map_sum Polynomial.coeToPowerSeries.ringHom _ _
  rw [hsum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 := hE l
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos ((Nat.sub_le _ _).trans hj),
    show j - (E - (B.dg l : ℕ)) = j - E + (B.dg l : ℕ) from tsub_tsub_assoc hj h1]

/-- A clearing pair: the coefficients of `(annih E B - annih E C) * M` vanish past `L + E`. -/
theorem coeff_eq_zero_of_clears (μ : Line) {rb rc : ℕ} {B : Poly rb} {C : Poly rc} {L : ℕ+}
    (h : minus_clears_from B C μ L) (E : ℕ) (hB : ∀ l, (B.dg l : ℕ) ≤ E) (hC : ∀ l, (C.dg l : ℕ) ≤ E)
    (j : ℕ) (hj : (L : ℕ) + E < j) :
    PowerSeries.coeff j (((annih E B - annih E C : ℚ[X]) : PowerSeries ℚ) * lineSeries μ) = 0 := by
  have hL : (L : ℕ) < j - E := Nat.lt_sub_of_add_lt hj
  have hi : 0 < j - E - L := Nat.sub_pos_of_lt hL
  have hEj : E ≤ j := (Nat.le_add_left E _).trans hj.le
  have key := h.h3 ⟨j - E - L, hi⟩
  rw [Polynomial.coe_sub, sub_mul, map_sub, coeff_annih_mul μ E B hB j hEj,
    coeff_annih_mul μ E C hC j hEj, sub_eq_zero]
  convert key using 2 <;> rename_i l _
  · congr 1
    refine coeff_lineSeries' μ _ _ ?_
    show _ = (L : ℕ) + (j - E - (L : ℕ)) + ((B.dg l : ℕ)); rw [Nat.add_sub_cancel' hL.le]
  · congr 1
    refine coeff_lineSeries' μ _ _ ?_
    show _ = (L : ℕ) + (j - E - (L : ℕ)) + ((C.dg l : ℕ)); rw [Nat.add_sub_cancel' hL.le]

/-- A clearing pair makes `(annih E B - annih E C) * M` a polynomial. -/
theorem exists_poly_of_clears (μ : Line) {rb rc : ℕ} {B : Poly rb} {C : Poly rc} {L : ℕ+}
    (h : minus_clears_from B C μ L) (E : ℕ) (hB : ∀ l, (B.dg l : ℕ) ≤ E) (hC : ∀ l, (C.dg l : ℕ) ≤ E) :
    ∃ P : ℚ[X], (((annih E B - annih E C : ℚ[X]) : PowerSeries ℚ) * lineSeries μ) = P := by
  set F := (((annih E B - annih E C : ℚ[X]) : PowerSeries ℚ) * lineSeries μ)
  refine ⟨PowerSeries.trunc ((L : ℕ) + E + 1) F, ?_⟩
  ext j
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hj
  · rfl
  · exact coeff_eq_zero_of_clears μ h E hB hC j (Nat.le_of_not_lt hj)

/-- The first side of the pair of a polynomial `A`: for `i < E`, the co-degree `E - i` with the weight
`max (a i) 0 + 1`. -/
noncomputable def pairB (E : ℕ) (A : ℚ[X]) : Poly E where
  wt i := ⟨max (A.coeff i) 0 + 1, add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos⟩
  dg i := ⟨E - i, Nat.sub_pos_of_lt i.isLt⟩

/-- The second side of the pair of `A`: the weight `max (-a i) 0 + 1` at the co-degree `E - i`. -/
noncomputable def pairC (E : ℕ) (A : ℚ[X]) : Poly E where
  wt i := ⟨max (-A.coeff i) 0 + 1, add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos⟩
  dg i := ⟨E - i, Nat.sub_pos_of_lt i.isLt⟩

theorem annih_pairB_sub (E : ℕ) (A : ℚ[X]) (hA : A.natDegree < E) :
    annih E (pairB E A) - annih E (pairC E A) = A := by
  simp only [annih, pairB, pairC, ← Finset.sum_sub_distrib, ← sub_mul, ← C_sub]
  conv_rhs => rw [A.as_sum_range' E hA]
  simp only [← C_mul_X_pow_eq_monomial]
  rw [← Fin.sum_univ_eq_sum_range (fun i => C (A.coeff i) * X ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [Nat.sub_sub_self hi.le]
  congr 2
  rw [add_sub_add_right_eq_sub, max_zero_sub_max_neg_zero_eq_self]

/-- A polynomial `A` of degree below `E` with `A * M` a polynomial gives a pair that clears `μ`. -/
theorem clears_of_mul (μ : Line) (A P : ℚ[X]) (E : ℕ) (hA : A.natDegree < E)
    (h : (A : PowerSeries ℚ) * lineSeries μ = P) :
    minus_clears_from (pairB E A) (pairC E A) μ ⟨P.natDegree + 1, Nat.succ_pos _⟩ := by
  have hE : 1 ≤ E := Nat.zero_lt_of_lt hA
  refine ⟨hE, hE, fun i => ?_⟩
  have hB : ∀ l, ((pairB E A).dg l : ℕ) ≤ E := fun l => by simp only [pairB, tsub_le_iff_right, le_add_iff_nonneg_right, zero_le]
  have hC : ∀ l, ((pairC E A).dg l : ℕ) ≤ E := fun l => by simp only [pairC, tsub_le_iff_right, le_add_iff_nonneg_right, zero_le]
  set j := P.natDegree + 1 + (i : ℕ) + E
  have hz : PowerSeries.coeff j (((annih E (pairB E A) - annih E (pairC E A) : ℚ[X]) : PowerSeries ℚ)
      * lineSeries μ) = 0 := by
    rw [annih_pairB_sub E A hA, h, Polynomial.coeff_coe]
    exact coeff_eq_zero_of_natDegree_lt (Nat.le_add_right_of_le (Nat.le_add_right _ _))
  rw [Polynomial.coe_sub, sub_mul, map_sub, coeff_annih_mul μ E _ hB j (Nat.le_add_left E _),
    coeff_annih_mul μ E _ hC j (Nat.le_add_left E _), sub_eq_zero] at hz
  convert hz using 2 <;> rename_i l _
  · congr 1
    refine (coeff_lineSeries' μ _ _ ?_).symm
    show _ = (P.natDegree + 1) + (i : ℕ) + (((pairB E A).dg l : ℕ)); exact congrArg (· + ((pairB E A).dg l : ℕ)) (Nat.add_sub_cancel (n := P.natDegree + 1 + (i : ℕ)) (m := E))
  · congr 1
    refine (coeff_lineSeries' μ _ _ ?_).symm
    show _ = (P.natDegree + 1) + (i : ℕ) + (((pairC E A).dg l : ℕ)); exact congrArg (· + ((pairC E A).dg l : ℕ)) (Nat.add_sub_cancel (n := P.natDegree + 1 + (i : ℕ)) (m := E))

/-- The co-degree polynomials of the pair of `A`, at `z`: their difference is `z ^ E A(1 / z)`. -/
theorem codeg_pair_sub (E : ℕ) (A : ℚ[X]) (hA : A.natDegree < E) {z : ℚ} (hz : z ≠ 0) :
    (∑ l, ((pairB E A).wt l : ℚ) * z ^ ((pairB E A).dg l : ℕ))
      - (∑ l, ((pairC E A).wt l : ℚ) * z ^ ((pairC E A).dg l : ℕ)) = z ^ E * A.eval z⁻¹ := by
  simp only [pairB, pairC, ← Finset.sum_sub_distrib, ← sub_mul, add_sub_add_right_eq_sub,
    max_zero_sub_max_neg_zero_eq_self]
  rw [A.eval_eq_sum_range' hA, ← Fin.sum_univ_eq_sum_range (fun i => A.coeff i * z⁻¹ ^ i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [pow_sub₀ _ hz hi.le, inv_pow]; ring

/-- A nonzero `A` with `A * M` a polynomial gives a clearing pair whose two sides differ. -/
theorem exists_pole_pair (μ : Line) (A P : ℚ[X]) (hA0 : A ≠ 0) (E : ℕ) (hA : A.natDegree < E)
    (h : (A : PowerSeries ℚ) * lineSeries μ = P) :
    ∃ (L : ℕ+) (B C : Poly E), minus_clears_from B C μ L ∧
      ∃ z k : ℚ, (0 < z ∧ 0 < k) ∧
        (∑ l, (B.wt l : ℚ) * z ^ (B.dg l : ℕ)) + k = ∑ l, (C.wt l : ℚ) * z ^ (C.dg l : ℕ) := by
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℚ, 0 < y ∧ A.eval y ≠ 0 := by
    by_contra! hall
    exact hA0 (Polynomial.eq_zero_of_infinite_isRoot A
      ((Set.Ioi_infinite (0 : ℚ)).mono fun y hy => hall y hy))
  have hz0 : y⁻¹ ≠ 0 := inv_ne_zero hy0.ne'
  have hzp : 0 < y⁻¹ ^ E := pow_pos (inv_pos.mpr hy0) E
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have hd := codeg_pair_sub E A hA hz0
    rw [inv_inv] at hd
    refine ⟨_, _, _, clears_of_mul μ A P E hA h, y⁻¹, -(y⁻¹ ^ E * A.eval y),
      ⟨inv_pos.mpr hy0, neg_pos.mpr (mul_neg_of_pos_of_neg hzp hneg)⟩, ?_⟩
    linear_combination hd
  · have hA' : (-A).natDegree < E := (natDegree_neg A).trans_lt hA
    have h' : ((-A : ℚ[X]) : PowerSeries ℚ) * lineSeries μ = ((-P : ℚ[X]) : PowerSeries ℚ) := by
      rw [Polynomial.coe_neg, Polynomial.coe_neg, neg_mul, h]
    have hd := codeg_pair_sub E (-A) hA' hz0
    rw [inv_inv, eval_neg] at hd
    refine ⟨_, _, _, clears_of_mul μ (-A) (-P) E hA' h', y⁻¹, y⁻¹ ^ E * A.eval y,
      ⟨inv_pos.mpr hy0, mul_pos hzp hpos⟩, ?_⟩
    linear_combination hd

/-- `t = p ^ (1 / N_S)`, the real root of `X ^ N_S - p`. -/
noncomputable def troot (p NS : ℕ) : ℝ := (p : ℝ) ^ ((1 : ℝ) / NS)

theorem troot_pos {p NS : ℕ} (hp : p.Prime) : 0 < troot p NS :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _

theorem troot_pow {p NS : ℕ} (hp : p.Prime) (hNS : 1 ≤ NS) : troot p NS ^ NS = p := by
  rw [troot, ← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hp.pos.le)]
  rw [show (1 : ℝ) / NS * NS = 1 by field_simp, Real.rpow_one]

/-- A polynomial over `ℚ` of degree below `N_S` with the root `t` is zero, `X ^ N_S - p` being the minimal
polynomial of `t`. -/
theorem eq_zero_of_aeval_troot {p NS : ℕ} (hp : p.Prime) (hNS : 1 ≤ NS) (R : ℚ[X]) (hR : R.natDegree < NS)
    (h : aeval (troot p NS) R = 0) : R = 0 := by
  by_contra hR0
  have hirr := Qpp.Cite.irreducible_X_pow_sub_prime hNS hp
  have hmon : (X ^ NS - C (p : ℚ)).Monic := monic_X_pow_sub_C _ (Nat.ne_zero_of_lt hNS)
  have hroot : aeval (troot p NS) (X ^ NS - C (p : ℚ)) = 0 := by
    simp only [map_natCast, aeval_sub, map_pow, aeval_X, troot_pow hp hNS, sub_self]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hdvd := minpoly.dvd ℚ (troot p NS) h
  rw [← hmin] at hdvd
  have := Polynomial.natDegree_le_of_dvd hdvd hR0
  rw [natDegree_X_pow_sub_C] at this
  exact absurd hR (Nat.not_lt_of_le this)

/-- The readout `ν ε + N_S = N_S w + v` at `τ = 1 / t`: `τ ^ v / p ^ w = τ ^ (ν ε) / p`. -/
theorem readout {p NS : ℕ} (hp : p.Prime) (hNS : 1 ≤ NS) {x w v : ℕ} (h : x + NS = NS * w + v) :
    (troot p NS)⁻¹ ^ v / (p : ℝ) ^ w = (troot p NS)⁻¹ ^ x / p := by
  have ht := troot_pos (NS := NS) hp
  rw [← troot_pow hp hNS, ← pow_mul, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, ← pow_add,
    ← pow_add, show v + NS * w = x + NS from (Nat.add_comm _ _).trans h.symm]

/-- `annih E B` at `T_S = t ^ ν`: `T_S ^ E` times `∑ wt l τ ^ (ν dg l)`. -/
theorem aeval_annih {p NS : ℕ} (hp : p.Prime) (ν : ℕ) {r : ℕ} (E : ℕ) (B : Poly r)
    (hE : ∀ l, (B.dg l : ℕ) ≤ E) :
    aeval (troot p NS ^ ν) (annih E B) =
      (troot p NS ^ ν) ^ E * ∑ l, (B.wt l : ℝ) * (troot p NS)⁻¹ ^ (ν * (B.dg l : ℕ)) := by
  have ht := troot_pos (NS := NS) hp
  simp only [annih, map_sum, map_mul, aeval_C, map_pow, aeval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_sub₀ _ (pow_pos ht ν).ne' (hE l), eq_ratCast (algebraMap ℚ ℝ),
    show (troot p NS)⁻¹ ^ (ν * (B.dg l : ℕ)) = ((troot p NS ^ ν) ^ (B.dg l : ℕ))⁻¹ by
      rw [inv_pow, pow_mul]]
  ring

/-- `z ^ N * ∑ a l (1 / z) ^ (N - v l) = ∑ a l z ^ v l` for `v l ≤ N` and `z ≠ 0`. -/
theorem mul_sum_inv_pow {K : Type*} [Field K] {r N : ℕ} (a : Fin r → K) (v : Fin r → ℕ) (hv : ∀ l, v l ≤ N)
    {z : K} (hz : z ≠ 0) : z ^ N * ∑ l, a l * z⁻¹ ^ (N - v l) = ∑ l, a l * z ^ v l := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inv_pow, pow_sub₀ _ hz (hv l)]
  field_simp

/-- The pair vanishes at `τ ^ ν` exactly when `annih E B - annih E C` vanishes at `T_S`. -/
theorem vanishes_iff {p NS ν : ℕ} (hp : p.Prime) (hNS : 1 ≤ NS) (hν : 1 ≤ ν) {rb rc : ℕ} (hrb : 1 ≤ rb)
    (hrc : 1 ≤ rc) (B : Poly rb) (C : Poly rc) (E : ℕ) (hB : ∀ l, (B.dg l : ℕ) ≤ E)
    (hC : ∀ l, (C.dg l : ℕ) ≤ E) :
    minus_vanishes_over_at B C ν NS p ↔ aeval (troot p NS ^ ν) (annih E B - annih E C) = 0 := by
  have ht := troot_pos (NS := NS) hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [map_sub, aeval_annih hp ν E B hB, aeval_annih hp ν E C hC, ← mul_sub,
    mul_eq_zero, or_iff_right (pow_ne_zero _ (pow_pos ht ν).ne'), sub_eq_zero]
  constructor
  · rintro ⟨-, -, -, -, -, wb, vb, wc, vc, hwb, hvb, hwc, hvc, hz⟩
    set ρ : ℚ[X] := ∑ l, Polynomial.C ((B.wt l : ℚ) / (p : ℚ) ^ (wb l : ℕ)) * X ^ (vb l : ℕ)
      - ∑ l, Polynomial.C ((C.wt l : ℚ) / (p : ℚ) ^ (wc l : ℕ)) * X ^ (vc l : ℕ) with hρ
    have hρ0 : ρ = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot ρ ((Set.Ioi_infinite (0 : ℚ)).mono fun z hz' => ?_)
      have := hz z hz'
      simp only [Set.mem_ofPred_eq, IsRoot, hρ, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow,
        eval_X]
      rw [sub_eq_zero]
      convert this using 2 <;> ring
    have hev := congrArg (aeval (troot p NS)⁻¹) hρ0
    simp only [hρ, map_sub, map_sum, map_mul, aeval_C, map_pow, aeval_X, map_zero, sub_eq_zero,
      eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] at hev
    have key : ∀ {r : ℕ} (D : Poly r) (w v : Degrees r),
        (∀ l, ν * (D.dg l : ℕ) + NS = NS * (w l : ℕ) + (v l : ℕ)) →
        ∑ l, ((D.wt l : ℚ) : ℝ) / (p : ℝ) ^ (w l : ℕ) * (troot p NS)⁻¹ ^ (v l : ℕ) =
          (∑ l, (D.wt l : ℝ) * (troot p NS)⁻¹ ^ (ν * (D.dg l : ℕ))) / p := by
      intro r D w v hwv
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, readout hp hNS (hwv l)]
      ring
    rw [key B wb vb hwb, key C wc vc hwc] at hev
    exact (div_left_inj' hp0.ne').mp hev
  · intro hsum
    have hNS0 : (NS : ℕ) ≠ 0 := Nat.ne_zero_of_lt hNS
    refine ⟨hrb, hrc, hν, hNS, hp.one_lt.le, ?_⟩
    let wr (x : ℕ) : ℕ := (x + NS - 1) / NS
    let vr (x : ℕ) : ℕ := (x + NS - 1) % NS + 1
    have hwr : ∀ x, 1 ≤ x → x + NS = NS * wr x + vr x := fun x hx => by
      have := Nat.div_add_mod (x + NS - 1) NS
      simp only [wr, vr]
      rw [← Nat.add_assoc, this, Nat.sub_add_cancel (Nat.le_add_right_of_le hx)]
    have hwpos : ∀ x, 1 ≤ x → 0 < wr x := fun x hx => Nat.div_pos (Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_left hx)) hNS
    have hvle : ∀ x, vr x ≤ NS := fun x => Nat.mod_lt (x + NS - 1) hNS
    have hdpos : ∀ {r} (D : Poly r) l, 1 ≤ ν * (D.dg l : ℕ) := fun D l =>
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_zero_of_lt hν) (D.dg l).2.ne')
    refine ⟨fun l => ⟨wr (ν * (B.dg l : ℕ)), hwpos _ (hdpos B l)⟩,
      fun l => ⟨vr (ν * (B.dg l : ℕ)), Nat.succ_pos _⟩,
      fun l => ⟨wr (ν * (C.dg l : ℕ)), hwpos _ (hdpos C l)⟩,
      fun l => ⟨vr (ν * (C.dg l : ℕ)), Nat.succ_pos _⟩,
      fun l => hwr _ (hdpos B l), fun l => hvle _, fun l => hwr _ (hdpos C l), fun l => hvle _, ?_⟩
    intro z hz
    set aB : Fin rb → ℚ := fun l => (B.wt l : ℚ) / (p : ℚ) ^ wr (ν * (B.dg l : ℕ))
    set aC : Fin rc → ℚ := fun l => (C.wt l : ℚ) / (p : ℚ) ^ wr (ν * (C.dg l : ℕ))
    set vB : Fin rb → ℕ := fun l => vr (ν * (B.dg l : ℕ))
    set vC : Fin rc → ℕ := fun l => vr (ν * (C.dg l : ℕ))
    set R : ℚ[X] := ∑ l, Polynomial.C (aB l) * X ^ (NS - vB l) - ∑ l, Polynomial.C (aC l) * X ^ (NS - vC l)
      with hR
    have hvB : ∀ l, 1 ≤ vB l := fun l => Nat.le_add_left 1 _
    have hvC : ∀ l, 1 ≤ vC l := fun l => Nat.le_add_left 1 _
    have hdeg : R.natDegree < NS := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_) <;>
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := NS - 1) fun l _ =>
        (natDegree_C_mul_X_pow_le _ _).trans ?_) (Nat.sub_one_lt_of_lt hNS)
      · exact Nat.sub_le_sub_left (hvB l) NS
      · exact Nat.sub_le_sub_left (hvC l) NS
    have hRt : aeval (troot p NS) R = 0 := by
      have hsplit : ∀ {r : ℕ} (D : Poly r) (a : Fin r → ℚ) (v : Fin r → ℕ),
          (∀ l, a l = (D.wt l : ℚ) / (p : ℚ) ^ wr (ν * (D.dg l : ℕ))) →
          (∀ l, v l = vr (ν * (D.dg l : ℕ))) →
          aeval (troot p NS) (∑ l, Polynomial.C (a l) * X ^ (NS - v l)) =
            troot p NS ^ NS * ((∑ l, (D.wt l : ℝ) * (troot p NS)⁻¹ ^ (ν * (D.dg l : ℕ))) / p) := by
        intro r D a v ha hv
        simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, eq_ratCast (algebraMap ℚ ℝ)]
        have key : ∑ l, ((a l : ℚ) : ℝ) * troot p NS ^ (NS - v l) =
            troot p NS ^ NS * ∑ l, ((a l : ℚ) : ℝ) * (troot p NS)⁻¹ ^ v l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [pow_sub₀ _ ht.ne' (by rw [hv l]; exact hvle _), inv_pow]
          field_simp
        rw [key]
        congr 1
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ha l, hv l]
        have hrd := readout hp hNS (hwr (ν * (D.dg l : ℕ)) (hdpos D l))
        push_cast
        rw [div_mul_eq_mul_div, mul_div_assoc, hrd]
        ring
      rw [hR, map_sub, hsplit B aB vB (fun _ => rfl) (fun _ => rfl),
        hsplit C aC vC (fun _ => rfl) (fun _ => rfl), hsum, sub_self]
    have hR0 := eq_zero_of_aeval_troot hp hNS R hdeg hRt
    have hz0 : z ≠ 0 := hz.ne'
    have hev := congrArg (fun P : ℚ[X] => z ^ NS * P.eval z⁻¹) hR0
    simp only [hR, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero, mul_zero,
      mul_sub] at hev
    rw [mul_sum_inv_pow aB vB (fun l => hvle _) hz0, mul_sum_inv_pow aC vC (fun l => hvle _) hz0,
      sub_eq_zero] at hev
    convert hev using 2 <;> rename_i l _ <;> simp only [aB, aC, vB, vC] <;> ring

theorem troot_pow_nu_pow {p NS : ℕ} (hp : p.Prime) (hNS : 1 ≤ NS) (ν : ℕ) :
    (troot p NS ^ ν) ^ NS = (p : ℝ) ^ ν := by
  rw [← pow_mul, mul_comm, pow_mul, troot_pow hp hNS]

theorem aeval_X_pow_sub_C_TS {p NS : ℕ} (hp : p.Prime) (hNS : 1 ≤ NS) (ν : ℕ) :
    aeval (troot p NS ^ ν) (X ^ NS - Polynomial.C ((p : ℚ) ^ ν)) = 0 := by
  simp only [map_pow, map_natCast, aeval_sub, aeval_X, troot_pow_nu_pow hp hNS, sub_self]

/-- The pole of the native series read on `D * M = Q`: where `D = (X ^ N_S - p ^ ν) D₁` with `D₁(T_S) ≠ 0`, the series
`μ` has the native pole at `τ ^ ν` exactly when `Q(T_S) ≠ 0`. -/
theorem series_pole_iff {p NS ν : ℕ} (hp : p.Prime) (hNS : 1 ≤ NS) (hν : 1 ≤ ν) (μ : Line)
    (D D₁ Q : ℚ[X]) (hD : D = (X ^ NS - Polynomial.C ((p : ℚ) ^ ν)) * D₁)
    (hD₁ : aeval (troot p NS ^ ν) D₁ ≠ 0) (hDM : (D : PowerSeries ℚ) * lineSeries μ = Q) :
    series_pole_over_at μ ν NS p ↔ aeval (troot p NS ^ ν) Q ≠ 0 := by
  set TS := troot p NS ^ ν with hTS
  have ht := troot_pos (NS := NS) hp
  have hTS0 : TS ≠ 0 := (pow_pos ht ν).ne'
  have hDT : aeval TS D = 0 := by rw [hD, map_mul, aeval_X_pow_sub_C_TS hp hNS, zero_mul]
  have hD0 : D ≠ 0 := by
    rw [hD]; refine mul_ne_zero (X_pow_sub_C_ne_zero hNS _) ?_
    rintro rfl; exact hD₁ (by simp only [map_zero])
  constructor
  · -- a pole: if `Q(T_S) = 0`, a clearing pair from `D / m` does not vanish
    intro hpole hQ
    have hint : IsIntegral ℚ TS :=
      ⟨_, monic_X_pow_sub_C ((p : ℚ) ^ ν) (n := NS) (Nat.ne_zero_of_lt hNS),
        by rw [← aeval_def]; exact aeval_X_pow_sub_C_TS hp hNS ν⟩
    set m := minpoly ℚ TS
    obtain ⟨W, hW⟩ := minpoly.dvd ℚ TS (aeval_X_pow_sub_C_TS hp hNS ν)
    obtain ⟨Q', hQ'⟩ := minpoly.dvd ℚ TS hQ
    have hm0 : m ≠ 0 := minpoly.ne_zero hint
    have hW0 : aeval TS W ≠ 0 := by
      intro hW0
      have hder : aeval TS (derivative (X ^ NS - Polynomial.C ((p : ℚ) ^ ν))) =
          aeval TS (derivative (m * W)) := by rw [hW]
      have hm : aeval TS m = 0 := minpoly.aeval ℚ TS
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, derivative_mul] at hder
      simp only [map_add, map_mul, hm, hW0, mul_zero, zero_mul, add_zero, map_pow, aeval_X,
        aeval_C] at hder
      have : ((algebraMap ℚ ℝ) (NS : ℚ)) * TS ^ (NS - 1) ≠ 0 :=
        mul_ne_zero ((_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hNS))) (pow_ne_zero _ hTS0)
      exact this hder
    set A := W * D₁
    have hA0 : A ≠ 0 := by
      intro h0; have := congrArg (aeval TS) h0; rw [map_mul, map_zero] at this
      exact mul_ne_zero hW0 hD₁ this
    have hAT : aeval TS A ≠ 0 := by rw [map_mul]; exact mul_ne_zero hW0 hD₁
    have hAM : (A : PowerSeries ℚ) * lineSeries μ = Q' := by
      have hmps : ((m : ℚ[X]) : PowerSeries ℚ) ≠ 0 := by
        rw [Ne, Polynomial.coe_eq_zero_iff]; exact hm0
      refine mul_left_cancel₀ hmps ?_
      rw [← mul_assoc, ← Polynomial.coe_mul, show m * A = D by rw [hD, hW]; ring, hDM, hQ',
        Polynomial.coe_mul]
    obtain ⟨L, B, C, hcl, -⟩ := exists_pole_pair μ A Q' hA0 (A.natDegree + 1) (Nat.lt_succ_self _) hAM
    have hcl' := clears_of_mul μ A Q' (A.natDegree + 1) (Nat.lt_succ_self _) hAM
    have hvan := hpole.h5 _ _ _ ⟨hcl'.h1, hcl'.h2⟩ _ _ hcl'
    have hB : ∀ l, ((pairB (A.natDegree + 1) A).dg l : ℕ) ≤ A.natDegree + 1 := fun l => by simp only [pairB, tsub_le_iff_right, le_add_iff_nonneg_right, zero_le]
    have hC : ∀ l, ((pairC (A.natDegree + 1) A).dg l : ℕ) ≤ A.natDegree + 1 := fun l => by simp only [pairC, tsub_le_iff_right, le_add_iff_nonneg_right, zero_le]
    rw [vanishes_iff hp hNS hν hcl'.h1 hcl'.h2 _ _ _ hB hC, annih_pairB_sub _ A (Nat.lt_succ_self _)] at hvan
    exact hAT hvan
  · -- no zero of `Q` at `T_S`: the pair of `D` clears and differs, and every clearing pair vanishes
    intro hQ
    obtain ⟨L, B, C, hcl, z, k, hzk, hdiff⟩ := exists_pole_pair μ D Q hD0 (D.natDegree + 1) (Nat.lt_succ_self _) hDM
    refine ⟨hν, hNS, hp.one_lt.le, ⟨L, _, _, ⟨hcl.h1, hcl.h2⟩, B, C, hcl, z, k, hzk, hdiff⟩, ?_⟩
    intro L' rb rc hr B' C' hcl''
    set E := (∑ l, (B'.dg l : ℕ)) + ∑ l, (C'.dg l : ℕ)
    have hB : ∀ l, (B'.dg l : ℕ) ≤ E := fun l =>
      le_trans (Finset.single_le_sum (f := fun i => (B'.dg i : ℕ)) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ l)) (Nat.le_add_right _ _)
    have hC : ∀ l, (C'.dg l : ℕ) ≤ E := fun l =>
      le_trans (Finset.single_le_sum (f := fun i => (C'.dg i : ℕ)) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ l)) (Nat.le_add_left _ _)
    rw [vanishes_iff hp hNS hν hr.1 hr.2 B' C' E hB hC]
    obtain ⟨P', hP'⟩ := exists_poly_of_clears μ hcl'' E hB hC
    set A' := annih E B' - annih E C'
    have hpoly : A' * Q = D * P' := by
      apply Polynomial.coe_injective (R := ℚ)
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hDM, ← hP']; ring
    have hev := congrArg (aeval TS) hpoly
    rw [map_mul, map_mul, hDT, zero_mul] at hev
    exact (mul_eq_zero.mp hev).resolve_right hQ

end IgusaCorner
