module

public import QppBridge.Igusa.Words
public import QppBridge.Igusa.Defs

/-!
# The hypotheses of the formed corner read in the native relations

Two counts tie modulo `m` exactly when their casts to `ZMod m` are equal (`tie_mod_iff_cast`), so a point of counts is
on the `ZPoly` of `f` modulo `m` exactly when its cast is a zero of `f` in `ZMod m` (`on_mod_zpoly_iff`). A point `x` of
`ZMod p ^ n` has the representative `rep x` in counts, `x i` read in `p, ..., 2p - 1`, whose cast is `x`. The zeros of
`h` over `𝔽_p`, numbered by `Fintype.equivFin`, are then the classes of the native count `S1`
(`classes_mod_of_card`), and the same for `C1` and `U1`.
-/

@[expose] public section

open MvPolynomial

namespace IgusaCorner

open Qpp.Igusa QppMathlib

variable {n : ℕ}

theorem tie_mod_iff_cast {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    tie_mod a b m ↔ (a : ZMod m) = (b : ZMod m) := by
  constructor
  · rintro ⟨-, -, -, q, s, -, h⟩; exact Qpp.Cite.cast_of_tie h
  · intro h
    obtain ⟨q, s, hqs, h'⟩ := Qpp.Cite.tie_of_cast h
    exact ⟨ha, hb, hm, q, s, hqs, h'⟩

theorem cong_mod_iff {x y : Class n} {m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    cong_mod x y m ↔ (fun i => ((x i : ℕ) : ZMod m)) = fun i => ((y i : ℕ) : ZMod m) := by
  constructor
  · rintro ⟨-, -, h⟩; funext i; exact (tie_mod_iff_cast (x i).2 (y i).2 hm).mp (h i)
  · intro h; exact ⟨hn, hm, fun i => (tie_mod_iff_cast (x i).2 (y i).2 hm).mpr (congrFun h i)⟩

/-- The sides of a `ZPoly` at a point of counts are at least `1`. -/
theorem one_le_side {r : ℕ} (hr : 1 ≤ r) (c : Fin r → {x : ℕ // 0 < x}) (W : Fin r → Word n) (x : Fin n → ℕ)
    (hx : ∀ i, 0 < x i) : 1 ≤ ∑ l, (c l : ℕ) * Word.prod (W l) x := by
  have h0 : (⟨0, hr⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => Nat.zero_le _) h0)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (c _).2.ne' (Word.prod_pos _ _ hx).ne')

/-- The two sides of a `ZPoly` at the cast of a point. -/
theorem cast_sides {r : ℕ} (m : ℕ) (P : ZPoly r n) (x : Fin n → ℕ) :
    (((∑ l, (P.cp l : ℕ) * Word.prod (P.W l) x : ℕ) : ZMod m)) - ((∑ l, (P.cm l : ℕ) * Word.prod (P.W l) x : ℕ)
      : ZMod m) =
    (∑ l, (((P.cp l : ℕ) : ZMod m)) * Word.prod (P.W l) fun i => ((x i : ℕ) : ZMod m)) -
      ∑ l, (((P.cm l : ℕ) : ZMod m)) * Word.prod (P.W l) fun i => ((x i : ℕ) : ZMod m) := by
  push_cast [Word.cast_prod]; rfl

/-- A point of counts is on the `ZPoly` of `f` modulo `m` exactly when its cast is a zero of `f` in `ZMod m`. -/
theorem on_mod_zpoly_iff (a : Fin n) (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : f.support.card ≤ r) {pad : Fin n →₀ ℕ} (hpad : pad ≠ 0) (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m)
    (x : Class n) :
    on_mod x (zpolyOf a f r pad) m ↔ aeval (fun i => ((x i : ℕ) : ZMod m)) f = 0 := by
  rw [Qpp.Igusa.on_mod_iff]
  have hx : ∀ i, 0 < (fun i => ((x i : ℕ))) i := fun i => (x i).2
  rw [← sides_sub_eq_aeval a f hf r hr hpad, ← cast_sides, sub_eq_zero]
  constructor
  · rintro ⟨-, -, -, h⟩
    exact (tie_mod_iff_cast (one_le_side hr1 _ _ _ hx) (one_le_side hr1 _ _ _ hx) hm).mp h
  · intro h
    exact ⟨hr1, hn, hm, (tie_mod_iff_cast (one_le_side hr1 _ _ _ hx) (one_le_side hr1 _ _ _ hx) hm).mpr h⟩

/-- The representative in counts of a point of `ZMod m ^ n`: each coordinate read in `m, ..., 2m - 1`. -/
def rep {m : ℕ} [NeZero m] (x : Fin n → ZMod m) : Class n := fun i => ⟨(x i).val + m, Nat.add_pos_right _ (NeZero.pos m)⟩

theorem cast_rep {m : ℕ} [NeZero m] (x : Fin n → ZMod m) : (fun i => (((rep x i : ℕ)) : ZMod m)) = x := by
  funext i; simp only [rep, Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq, CharP.cast_eq_zero, add_zero]

/-- The points of a finite set of `ZMod m ^ n`, numbered, are native classes: their representatives satisfy the
relation, no two are congruent, and every point of counts that satisfies it is congruent to one of them. -/
theorem classes_of_fintype {m : ℕ} [NeZero m] (hn : 1 ≤ n) (R : Class n → Prop)
    (P : (Fin n → ZMod m) → Prop) [DecidablePred P] (hRP : ∀ x, R x ↔ P fun i => ((x i : ℕ) : ZMod m)) :
    ∃ X : Reps (Fintype.card {x // P x}) n, (∀ ι, R (X ι)) ∧
      (∀ ι η, cong_mod (X ι) (X η) m → ι = η) ∧ (∀ x, R x → ∃ ι, cong_mod x (X ι) m) := by
  have hm : 1 ≤ m := NeZero.one_le
  set e := Fintype.equivFin {x // P x}
  refine ⟨fun ι => rep (e.symm ι).1, fun ι => ?_, fun ι η h => ?_, fun x hx => ?_⟩
  · rw [hRP, cast_rep]; exact (e.symm ι).2
  · rw [cong_mod_iff hn hm, cast_rep, cast_rep] at h
    exact e.symm.injective (Subtype.ext h)
  · refine ⟨e ⟨_, (hRP x).mp hx⟩, ?_⟩
    rw [cong_mod_iff hn hm]
    simp only [Equiv.symm_apply_apply]
    rw [cast_rep]

/-- The native count of the zeros of `h` modulo `p` is `S1`. -/
theorem classes_mod_S1 {p : ℕ} [Fact p.Prime] (a : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : constantCoeff h = 0) {r : ℕ} (hr1 : 1 ≤ r) (hr : h.support.card ≤ r) {pad : Fin n →₀ ℕ}
    (hpad : pad ≠ 0) (hn : 1 ≤ n) : classes_mod (S1 p n h) (zpolyOf a h r pad) p := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hS : S1 p n h = Fintype.card {x : Fin n → ZMod p // aeval x h = 0} := Nat.card_eq_fintype_card
  have h1 : 1 ≤ S1 p n h := by
    rw [hS]; exact Fintype.card_pos_iff.mpr ⟨⟨0, by simp only [aeval_zero, algebraMap_int_eq, hh, eq_intCast, Int.cast_zero]⟩⟩
  refine ⟨hr1, hn, h1, hp, ?_⟩
  rw [hS]
  exact classes_of_fintype (m := p) hn (fun x => on_mod x (zpolyOf a h r pad) p) (fun x => aeval x h = 0)
    fun x => on_mod_zpoly_iff a h hh hr1 hr hpad hn hp x

/-- The native count of the common zeros of `h` and `g` modulo `p` is `C1`. -/
theorem classes_with_mod_C1 {p : ℕ} [Fact p.Prime] (a : Fin n) (h g : MvPolynomial (Fin n) ℤ)
    (hh : constantCoeff h = 0) (hg : constantCoeff g = 0) {r : ℕ} (hr1 : 1 ≤ r) (hrh : h.support.card ≤ r)
    (hrg : g.support.card ≤ r) {padh padg : Fin n →₀ ℕ} (hpadh : padh ≠ 0) (hpadg : padg ≠ 0) (hn : 1 ≤ n) :
    classes_with_mod (C1 p n h g) (zpolyOf a h r padh) (zpolyOf a g r padg) p := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hC : C1 p n h g = Fintype.card {x : Fin n → ZMod p // aeval x h = 0 ∧ aeval x g = 0} :=
    Nat.card_eq_fintype_card
  have h1 : 1 ≤ C1 p n h g := by
    rw [hC]; exact Fintype.card_pos_iff.mpr ⟨⟨0, by simp only [aeval_zero, algebraMap_int_eq, hh, eq_intCast, Int.cast_zero, hg, and_self]⟩⟩
  refine ⟨hr1, hn, h1, hp, ?_⟩
  rw [hC]
  exact classes_of_fintype (m := p) hn
    (fun x => on_mod x (zpolyOf a h r padh) p ∧ on_mod x (zpolyOf a g r padg) p)
    (fun x => aeval x h = 0 ∧ aeval x g = 0)
    fun x => and_congr (on_mod_zpoly_iff a h hh hr1 hrh hpadh hn hp x)
      (on_mod_zpoly_iff a g hg hr1 hrg hpadg hn hp x)

/-- At a prime `p`, a count `v ≥ 1` is natively coprime to `p` exactly when its cast to `ZMod p` is not zero. -/
theorem coprime_prime_iff {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) : coprime v p ↔ (v : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨-, -, h⟩ ⟨c, hc⟩
    have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 =>
      Nat.ne_zero_of_lt hv (by rw [hc, h0, Nat.mul_zero])
    exact hp.one_lt.ne' (h p c 1 ⟨hp.one_lt.le, hc1, le_rfl⟩ ⟨hc.symm, mul_one p⟩)
  · intro hnd
    refine ⟨hv, hp.one_lt.le, fun c x y _ h => ?_⟩
    obtain ⟨h1, h2⟩ := h
    rcases (Nat.dvd_prime hp).mp ⟨y, h2.symm⟩ with hc | hc
    · exact hc
    · exact absurd ⟨x, by rw [← hc]; exact h1.symm⟩ hnd

/-- A point of counts is on `Q + z` modulo `m` exactly when `z + Q(x) = 0` in `ZMod m`. -/
theorem on_plus_mod_zpoly_iff (a : Fin n) (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : f.support.card ≤ r) {pad : Fin n →₀ ℕ} (hpad : pad ≠ 0) (hn : 1 ≤ n) {m : ℕ}
    (hm : 1 ≤ m) (x : Class n) {z : ℕ} (hz : 1 ≤ z) :
    on_plus_mod x (zpolyOf a f r pad) z m ↔ (z : ZMod m) + aeval (fun i => ((x i : ℕ) : ZMod m)) f = 0 := by
  rw [Qpp.Igusa.on_plus_mod_iff]
  have hx : ∀ i, 0 < (fun i => ((x i : ℕ))) i := fun i => (x i).2
  rw [← sides_sub_eq_aeval a f hf r hr hpad, ← cast_sides, ← add_sub_assoc, sub_eq_zero, ← Nat.cast_add]
  constructor
  · rintro ⟨-, -, -, -, h⟩
    exact (tie_mod_iff_cast (Nat.le_add_right_of_le hz) (one_le_side hr1 _ _ _ hx) hm).mp h
  · intro h
    exact ⟨hr1, hn, hz, hm, (tie_mod_iff_cast (Nat.le_add_right_of_le hz) (one_le_side hr1 _ _ _ hx) hm).mpr h⟩

theorem val_unit_pos {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) : 0 < ((u : ZMod p)).val := by
  rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]; exact u.ne_zero

/-- The native count of the triples of a zero `x` of `h` and two units `v`, `w` with `g(x) + v ^ γ + w = 0` is
`U1`. -/
theorem units_with_power_mod_U1 {p : ℕ} [hpf : Fact p.Prime] (a : Fin n) (k0 d : ℕ) (hd : 1 ≤ d)
    (h g : MvPolynomial (Fin n) ℤ) (hh : constantCoeff h = 0) (hg : constantCoeff g = 0) {r : ℕ} (hr1 : 1 ≤ r)
    (hrh : h.support.card ≤ r) (hrg : g.support.card ≤ r) {padh padg : Fin n →₀ ℕ} (hpadh : padh ≠ 0)
    (hpadg : padg ≠ 0) (hn : 1 ≤ n) :
    units_with_power_mod (U1 p n k0 d h g) (zpolyOf a h r padh) (zpolyOf a g r padg) (Nat.gcd k0 d) p := by
  have hp := hpf.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  set γ := Nat.gcd k0 d
  have hγ : 1 ≤ γ := Nat.gcd_pos_of_pos_right _ hd
  set α := {y : (Fin n → ZMod p) × (ZMod p)ˣ × (ZMod p)ˣ //
    aeval y.1 h = 0 ∧ aeval y.1 g + (y.2.1 : ZMod p) ^ γ + (y.2.2 : ZMod p) = 0}
  have hU : U1 p n k0 d h g = Fintype.card α := Nat.card_eq_fintype_card
  have h1 : 1 ≤ U1 p n k0 d h g := by
    rw [hU]
    refine Fintype.card_pos_iff.mpr ⟨⟨(0, 1, -1), ?_, ?_⟩⟩ <;> simp only [aeval_zero, algebraMap_int_eq, hh, eq_intCast, Int.cast_zero, hg, Units.val_one, one_pow, zero_add, Units.val_neg, add_neg_cancel]
  refine ⟨hr1, hn, h1, hγ, hp1, ?_⟩
  rw [hU]
  set e := Fintype.equivFin α
  have hval : ∀ u : (ZMod p)ˣ, (((u : ZMod p).val : ℕ) : ZMod p) = u := fun u => ZMod.natCast_zmod_val _
  refine ⟨fun ι => rep (e.symm ι).1.1, fun ι => ⟨_, val_unit_pos (e.symm ι).1.2.1⟩,
    fun ι => ⟨_, val_unit_pos (e.symm ι).1.2.2⟩, fun ι => ⟨?_, ?_, ?_, ?_⟩, fun ι η hιη => ?_,
    fun x v u hvu hx => ?_⟩
  · rw [on_mod_zpoly_iff a h hh hr1 hrh hpadh hn hp1, cast_rep]; exact (e.symm ι).2.1
  · rw [coprime_prime_iff hp (val_unit_pos _), hval]; exact Units.ne_zero _
  · rw [coprime_prime_iff hp (val_unit_pos _), hval]; exact Units.ne_zero _
  · rw [on_plus_mod_zpoly_iff a g hg hr1 hrg hpadg hn hp1 _ (le_add_left (val_unit_pos (e.symm ι).1.2.2)),
      cast_rep]
    push_cast [hval]
    linear_combination (e.symm ι).2.2
  · obtain ⟨hc, hv, hw⟩ := hιη
    rw [cong_mod_iff hn hp1, cast_rep, cast_rep] at hc
    rw [tie_mod_iff_cast (val_unit_pos _) (val_unit_pos _) hp1, hval, hval] at hv hw
    refine e.symm.injective (Subtype.ext (Prod.ext hc (Prod.ext (Units.ext hv) (Units.ext hw))))
  · obtain ⟨hxh, hcv, hcu, hxg⟩ := hx
    rw [on_mod_zpoly_iff a h hh hr1 hrh hpadh hn hp1] at hxh
    rw [coprime_prime_iff hp hvu.1] at hcv
    rw [coprime_prime_iff hp hvu.2] at hcu
    rw [on_plus_mod_zpoly_iff a g hg hr1 hrg hpadg hn hp1 _ (le_add_left hvu.2)] at hxg
    let y : α := ⟨((fun i => ((x i : ℕ) : ZMod p)), Units.mk0 _ hcv, Units.mk0 _ hcu), hxh, by
      simp only [Units.val_mk0]; push_cast at hxg; linear_combination hxg⟩
    refine ⟨e y, ?_, ?_, ?_⟩
    · rw [cong_mod_iff hn hp1]; simp only [Equiv.symm_apply_apply]; rw [cast_rep]
    · rw [tie_mod_iff_cast hvu.1 (val_unit_pos _) hp1]; simp only [Equiv.symm_apply_apply]; rw [hval]; rfl
    · rw [tie_mod_iff_cast hvu.2 (val_unit_pos _) hp1]; simp only [Equiv.symm_apply_apply]; rw [hval]; rfl

/-- The first-order Taylor formula where `ε ^ 2 = 0`: `f(x + ε y) = f(x) + ε ∑ y i ∂_i f(x)`. -/
theorem aeval_add_eps {R : Type*} [CommRing R] {ε : R} (hε : ε ^ 2 = 0) (x y : Fin n → R)
    (f : MvPolynomial (Fin n) ℤ) :
    aeval (x + ε • y) f = aeval x f + ε * ∑ i, y i * aeval x (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast, Derivation.map_intCast, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib, mul_add]; ring
  | mul_X p j hp =>
    have hd : ∀ i, aeval x (pderiv i (p * X j)) =
        aeval x (pderiv i p) * x j + if i = j then aeval x p else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X]
      by_cases hij : i = j
      · subst hij; simp only [Pi.single_eq_same, smul_eq_mul, mul_one, map_add, map_mul, aeval_X, ↓reduceIte]; ring
      · simp only [ne_eq, Ne.symm hij, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero, zero_add, map_mul, aeval_X, hij, ↓reduceIte, add_zero]; ring
    set S := ∑ i, y i * aeval x (pderiv i p)
    have hs : ∑ i, y i * aeval x (pderiv i (p * X j)) = S * x j + y j * aeval x p := by
      simp only [hd, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, S, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, map_mul, map_mul, aeval_X, aeval_X, hp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (S * y j) * hε

/-- The cast of the counts `x + a y`. -/
theorem cast_step {m a : ℕ} (x y : Class n) :
    (fun i => ((((x i : ℕ) + a * (y i : ℕ) : ℕ)) : ZMod m)) =
      fun i => ((x i : ℕ) : ZMod m) + (a : ZMod m) * ((y i : ℕ) : ZMod m) := by
  funext i; push_cast; rfl

/-- The sides of the `ZPoly` of `f` at counts `z`, cast to `ZMod m`, differ by `f` at the cast of `z`. -/
theorem cast_sides_sub (a0 : Fin n) (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) {r : ℕ}
    (hr : f.support.card ≤ r) {pad : Fin n →₀ ℕ} (hpad : pad ≠ 0) (m : ℕ) (z : Fin n → ℕ) :
    (((∑ l, ((zpolyOf a0 f r pad).cp l : ℕ) * Word.prod ((zpolyOf a0 f r pad).W l) z : ℕ) : ZMod m)) -
      ((∑ l, ((zpolyOf a0 f r pad).cm l : ℕ) * Word.prod ((zpolyOf a0 f r pad).W l) z : ℕ) : ZMod m) =
      aeval (fun i => ((z i : ℕ) : ZMod m)) f := by
  rw [cast_sides, sides_sub_eq_aeval a0 f hf r hr hpad]

/-- A rising step of the `ZPoly` of `f` reads `f(x + a y) = f(x) + c` in `ZMod m`. -/
theorem rises_mod_zpoly_iff (a0 : Fin n) (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : f.support.card ≤ r) {pad : Fin n →₀ ℕ} (hpad : pad ≠ 0) (hn : 1 ≤ n) {m : ℕ}
    (hm : 1 ≤ m) (x y : Class n) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    from_step_along_rises_mod (zpolyOf a0 f r pad) x a y c m ↔
      aeval (fun i => ((x i : ℕ) : ZMod m) + (a : ZMod m) * ((y i : ℕ) : ZMod m)) f =
        aeval (fun i => ((x i : ℕ) : ZMod m)) f + c := by
  rw [Qpp.Igusa.from_step_along_rises_mod_iff]
  have hx : ∀ i, 0 < (fun i => ((x i : ℕ))) i := fun i => (x i).2
  have hxy : ∀ i, 0 < (fun i => (x i : ℕ) + a * (y i : ℕ)) i := fun i => by
    exact Nat.add_pos_left (x i).2 _
  set P := zpolyOf a0 f r pad
  have h1 := one_le_side hr1 P.cp P.W _ hxy
  have h2 := one_le_side hr1 P.cm P.W _ hxy
  have h3 := one_le_side hr1 P.cp P.W _ hx
  have h4 := one_le_side hr1 P.cm P.W _ hx
  have e1 := cast_sides_sub a0 f hf hr hpad m (fun i => (x i : ℕ) + a * (y i : ℕ))
  have e2 := cast_sides_sub a0 f hf hr hpad m (fun i => (x i : ℕ))
  rw [cast_step] at e1
  rw [← e1, ← e2]
  constructor
  · rintro ⟨-, -, -, -, -, h⟩
    have h' := (tie_mod_iff_cast (Nat.le_add_right_of_le h1) (Nat.le_add_right_of_le (Nat.le_add_right_of_le h2)) hm).mp h
    push_cast at h' ⊢
    linear_combination h'
  · intro h
    refine ⟨hr1, hn, ha, hc, hm, (tie_mod_iff_cast (Nat.le_add_right_of_le h1) (Nat.le_add_right_of_le (Nat.le_add_right_of_le h2)) hm).mpr ?_⟩
    push_cast at h ⊢
    linear_combination h

/-- A staying step of the `ZPoly` of `f` reads `f(x + a y) = f(x)` in `ZMod m`. -/
theorem stays_mod_zpoly_iff (a0 : Fin n) (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : f.support.card ≤ r) {pad : Fin n →₀ ℕ} (hpad : pad ≠ 0) (hn : 1 ≤ n) {m : ℕ}
    (hm : 1 ≤ m) (x y : Class n) {a : ℕ} (ha : 1 ≤ a) :
    from_step_along_stays_mod (zpolyOf a0 f r pad) x a y m ↔
      aeval (fun i => ((x i : ℕ) : ZMod m) + (a : ZMod m) * ((y i : ℕ) : ZMod m)) f =
        aeval (fun i => ((x i : ℕ) : ZMod m)) f := by
  rw [Qpp.Igusa.from_step_along_stays_mod_iff]
  have hx : ∀ i, 0 < (fun i => ((x i : ℕ))) i := fun i => (x i).2
  have hxy : ∀ i, 0 < (fun i => (x i : ℕ) + a * (y i : ℕ)) i := fun i => by
    exact Nat.add_pos_left (x i).2 _
  set P := zpolyOf a0 f r pad
  have h1 := one_le_side hr1 P.cp P.W _ hxy
  have h2 := one_le_side hr1 P.cm P.W _ hxy
  have h3 := one_le_side hr1 P.cp P.W _ hx
  have h4 := one_le_side hr1 P.cm P.W _ hx
  have e1 := cast_sides_sub a0 f hf hr hpad m (fun i => (x i : ℕ) + a * (y i : ℕ))
  have e2 := cast_sides_sub a0 f hf hr hpad m (fun i => (x i : ℕ))
  rw [cast_step] at e1
  rw [← e1, ← e2]
  constructor
  · rintro ⟨-, -, -, -, h⟩
    have h' := (tie_mod_iff_cast (Nat.le_add_right_of_le h1) (Nat.le_add_right_of_le h2) hm).mp h
    push_cast at h' ⊢
    linear_combination h'
  · intro h
    refine ⟨hr1, hn, ha, hm, (tie_mod_iff_cast (Nat.le_add_right_of_le h1) (Nat.le_add_right_of_le h2) hm).mpr ?_⟩
    push_cast at h ⊢
    linear_combination h

/-- A class of counts that is `0` modulo `a` reproduces under `a`: `x + a w = a u` with `u = x / a + w`. -/
theorem reproduces_of_cast_eq_zero {a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (x : Class n)
    (hx : (fun i => ((x i : ℕ) : ZMod a)) = 0) : reproduces x a := by
  refine ⟨hn, ha, fun w => ?_⟩
  have hd : ∀ i, a ∣ (x i : ℕ) := fun i => (ZMod.natCast_eq_zero_iff _ _).mp (congrFun hx i)
  refine ⟨fun i => ⟨(x i : ℕ) / a + w i, Nat.lt_of_lt_of_le (w i).2 (Nat.le_add_left _ _)⟩, fun i => ?_⟩
  simp only
  rw [mul_add, Nat.mul_div_cancel' (hd i), add_comm]

/-- `p * w = 0` in `ZMod (p ^ 2)` exactly when `w` reduces to `0` modulo `p`. -/
theorem p_mul_eq_zero_iff {p : ℕ} [hpf : Fact p.Prime] (w : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * w = 0 ↔ ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) w = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  have key : ∀ k : ℕ, p ^ 2 ∣ p * k ↔ p ∣ k := fun k => by
    rw [sq]; exact Nat.mul_dvd_mul_iff_left hpf.out.pos
  rw [← ZMod.natCast_zmod_val w, ← Nat.cast_mul, map_natCast, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff]
  exact key _

/-- The reduction from `ZMod (p ^ 2)` to `ZMod p` commutes with the evaluation of an integer polynomial. -/
theorem red_aeval {p : ℕ} (X : Fin n → ZMod (p ^ 2)) (f : MvPolynomial (Fin n) ℤ) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (aeval X f) =
      aeval (fun i => ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (X i)) f :=
  comp_aeval_apply X (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).toIntAlgHom f

/-- A step of size `p` from `x` along `y` moves `f` modulo `p ^ 2` by `p` times the derivative of `f` along `y` read
modulo `p`: `f(x + p y) = f(x) + p c` exactly when `∑ y i ∂_i f(x) = c` modulo `p`. -/
theorem step_p_iff {p : ℕ} [hpf : Fact p.Prime] (f : MvPolynomial (Fin n) ℤ) (x y : Fin n → ℕ) (c : ℕ) :
    aeval (fun i => ((x i : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((y i : ℕ) : ZMod (p ^ 2))) f =
        aeval (fun i => ((x i : ℕ) : ZMod (p ^ 2))) f + (p : ZMod (p ^ 2)) * c ↔
      ∑ i, ((y i : ℕ) : ZMod p) * aeval (fun i => ((x i : ℕ) : ZMod p)) (pderiv i f) = c := by
  have hε : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have ht := aeval_add_eps hε (fun i => ((x i : ℕ) : ZMod (p ^ 2))) (fun i => ((y i : ℕ) : ZMod (p ^ 2))) f
  simp only [Pi.add_def, Pi.smul_apply, smul_eq_mul] at ht
  rw [ht, add_right_inj, ← sub_eq_zero, ← mul_sub, p_mul_eq_zero_iff, map_sub, map_sum, map_natCast,
    sub_eq_zero]
  refine Eq.congr (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [map_mul, map_natCast, red_aeval]
  simp only [map_natCast]

/-- `step_p_iff` along the representative of a point `Y` of `ZMod p ^ n`. -/
theorem step_rep_iff {p : ℕ} [hpf : Fact p.Prime] (f : MvPolynomial (Fin n) ℤ) (x : Class n)
    (Y : Fin n → ZMod p) (c : ℕ) :
    aeval (fun i => ((x i : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((rep Y i : ℕ) : ZMod (p ^ 2))) f =
        aeval (fun i => ((x i : ℕ) : ZMod (p ^ 2))) f + (p : ZMod (p ^ 2)) * c ↔
      ∑ i, Y i * aeval (fun i => ((x i : ℕ) : ZMod p)) (pderiv i f) = c := by
  rw [step_p_iff f (fun i => (x i : ℕ)) (fun i => (rep Y i : ℕ)) c]
  have h : ∀ i, ((rep Y i : ℕ) : ZMod p) = Y i := fun i => congrFun (cast_rep (m := p) Y) i
  simp only [h]

/-- The sum `∑ k, Y k * F k` for `Y = a` at `i`, `b` at `j` and `0` elsewhere. -/
theorem sum_two {R : Type*} [CommRing R] (i j : Fin n) (a b : R) (F : Fin n → R) :
    ∑ k, ((if k = i then a else 0) + (if k = j then b else 0)) * F k = a * F i + b * F j := by
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- At a prime `p`, a zero of `f` modulo `p` lifts natively where `f` is smooth: either it is the self copy (all
coordinates divisible by `p`), or a step `p y` moves `f` by `p` modulo `p ^ 2`. -/
theorem lifts_mod_of_smooth {p : ℕ} [hpf : Fact p.Prime] (a0 : Fin n) (f : MvPolynomial (Fin n) ℤ)
    (hf : constantCoeff f = 0) {r : ℕ} (hr1 : 1 ≤ r) (hr : f.support.card ≤ r) {pad : Fin n →₀ ℕ}
    (hpad : pad ≠ 0) (hn : 1 ≤ n)
    (hs : ∀ x : Fin n → ZMod p, x ≠ 0 → aeval x f = 0 → ∃ i, aeval x (pderiv i f) ≠ 0)
    (x : Class n) (hx : on_mod x (zpolyOf a0 f r pad) p) : lifts_mod x (zpolyOf a0 f r pad) p := by
  have hp : 1 ≤ p := hpf.out.one_lt.le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hpf.out.pos
  refine ⟨hr1, hn, hp, ?_⟩
  set X : Fin n → ZMod p := fun i => ((x i : ℕ) : ZMod p)
  by_cases h0 : X = 0
  · exact Or.inr (reproduces_of_cast_eq_zero hn hp x h0)
  · left
    rw [on_mod_zpoly_iff a0 f hf hr1 hr hpad hn hp] at hx
    obtain ⟨i, hi⟩ := hs X h0 hx
    set A := aeval X (pderiv i f)
    refine ⟨rep fun k => (if k = i then A⁻¹ else 0) + (if k = i then 0 else 0), ?_⟩
    rw [rises_mod_zpoly_iff a0 f hf hr1 hr hpad hn hp2 x _ hp hp]
    have h := (step_rep_iff f x (fun k => (if k = i then A⁻¹ else 0) + (if k = i then 0 else 0)) 1).mpr
      (by rw [sum_two]; simp only [zero_mul, add_zero, Nat.cast_one]; exact inv_mul_cancel₀ hi)
    rw [Nat.cast_one, mul_one] at h; exact h

/-- At a prime `p`, a common zero of `f` and `g` modulo `p` meets natively where they are transversal: either it
is the self copy, or one step `p y` moves `f` by `p` and keeps `g`, and another step `p w` keeps `f` and moves `g` by
`p`, modulo `p ^ 2`. -/
theorem meets_and_mod_of_transversal {p : ℕ} [hpf : Fact p.Prime] (a0 : Fin n) (f g : MvPolynomial (Fin n) ℤ)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) {r : ℕ} (hr1 : 1 ≤ r) (hrf : f.support.card ≤ r)
    (hrg : g.support.card ≤ r) {padf padg : Fin n →₀ ℕ} (hpadf : padf ≠ 0) (hpadg : padg ≠ 0) (hn : 1 ≤ n)
    (ht : ∀ x : Fin n → ZMod p, x ≠ 0 → aeval x f = 0 → aeval x g = 0 →
      ∃ i j, aeval x (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ≠ 0)
    (x : Class n) (hx : on_mod x (zpolyOf a0 f r padf) p ∧ on_mod x (zpolyOf a0 g r padg) p) :
    meets_and_mod x (zpolyOf a0 f r padf) (zpolyOf a0 g r padg) p := by
  have hp : 1 ≤ p := hpf.out.one_lt.le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hpf.out.pos
  refine ⟨hr1, hn, hp, ?_⟩
  set X : Fin n → ZMod p := fun i => ((x i : ℕ) : ZMod p)
  by_cases h0 : X = 0
  · exact Or.inr (reproduces_of_cast_eq_zero hn hp x h0)
  · left
    rw [on_mod_zpoly_iff a0 f hf hr1 hrf hpadf hn hp, on_mod_zpoly_iff a0 g hg hr1 hrg hpadg hn hp] at hx
    obtain ⟨i, j, hij⟩ := ht X h0 hx.1 hx.2
    set A := aeval X (pderiv i f)
    set B := aeval X (pderiv j f)
    set C := aeval X (pderiv i g)
    set E := aeval X (pderiv j g)
    have hD : A * E - B * C ≠ 0 := by
      rw [map_sub, map_mul, map_mul] at hij; exact hij
    set D := A * E - B * C
    let Y : Fin n → ZMod p := fun k => (if k = i then E / D else 0) + (if k = j then -C / D else 0)
    let W : Fin n → ZMod p := fun k => (if k = i then -B / D else 0) + (if k = j then A / D else 0)
    refine ⟨rep Y, rep W, ?_, ?_, ?_, ?_⟩
    · rw [rises_mod_zpoly_iff a0 f hf hr1 hrf hpadf hn hp2 x _ hp hp]
      have h := (step_rep_iff f x Y 1).mpr (by
        simp only [Y]; rw [sum_two]; simp only [Nat.cast_one]; field_simp; ring)
      rw [Nat.cast_one, mul_one] at h; exact h
    · rw [stays_mod_zpoly_iff a0 g hg hr1 hrg hpadg hn hp2 x _ hp]
      have h := (step_rep_iff g x Y 0).mpr (by
        simp only [Y]; rw [sum_two]; simp only [Nat.cast_zero]; field_simp; ring)
      rw [Nat.cast_zero, mul_zero, add_zero] at h; exact h
    · rw [stays_mod_zpoly_iff a0 f hf hr1 hrf hpadf hn hp2 x _ hp]
      have h := (step_rep_iff f x W 0).mpr (by
        simp only [W]; rw [sum_two]; simp only [Nat.cast_zero]; field_simp; ring)
      rw [Nat.cast_zero, mul_zero, add_zero] at h; exact h
    · rw [rises_mod_zpoly_iff a0 g hg hr1 hrg hpadg hn hp2 x _ hp hp]
      have h := (step_rep_iff g x W 1).mpr (by
        simp only [W]; rw [sum_two]; simp only [Nat.cast_one]; field_simp; ring)
      rw [Nat.cast_one, mul_one] at h; exact h

end IgusaCorner
