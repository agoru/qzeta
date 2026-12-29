module

public import QppIgusa.Igusa
public import QppBridge.Chevalley
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset

/-!
# A polynomial with integer coefficients as two positive sides over words

A monomial `m ≠ 0` is the word of the letters of `m.toMultiset` (`wordOf`): its product at `x` is `∏ x i ^ m i` and
its length is the degree of `m`. A polynomial `f` without constant term, and a length `r` at least the number of its
monomials, give the `ZPoly` `zpolyOf f r pad`: the monomials of `f` in the order of `f.support.equivFin`, each with
the sides `c⁺ + 1` and `c⁻ + 1` of its coefficient `c`, then `pad` with the sides `1` and `1`. At every point of a
commutative ring its two sides differ by the value of `f` (`sides_sub_eq_aeval`).
-/

@[expose] public section

open MvPolynomial

namespace IgusaCorner

open Qpp.Igusa QppMathlib

variable {n : ℕ}

/-- The word of a list of letters; the letter `a` for the empty list, which is not used. -/
def wordOfList (a : Fin n) : List (Fin n) → Word n
  | [] => .letter a
  | [b] => .letter b
  | b :: c :: l => .cons b (wordOfList a (c :: l))

theorem prod_wordOfList {M : Type*} [CommMonoid M] (a : Fin n) (x : Fin n → M) :
    ∀ L : List (Fin n), L ≠ [] → Word.prod (wordOfList a L) x = (L.map x).prod
  | [], h => absurd rfl h
  | [b], _ => by simp only [wordOfList, Word.prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  | b :: c :: l, _ => by
    rw [wordOfList, Word.prod, prod_wordOfList a x (c :: l) (List.cons_ne_nil _ _)]
    simp only [List.map_cons, List.prod_cons]

theorem sum_one_wordOfList (a : Fin n) :
    ∀ L : List (Fin n), L ≠ [] → Word.sum (wordOfList a L) (fun _ => (1 : ℕ)) = L.length
  | [], h => absurd rfl h
  | [b], _ => by simp only [wordOfList, Word.sum, List.length_cons, List.length_nil, zero_add]
  | b :: c :: l, _ => by
    rw [wordOfList, Word.sum, sum_one_wordOfList a (c :: l) (List.cons_ne_nil _ _)]
    exact Nat.add_comm 1 _

/-- The word of a monomial. -/
noncomputable def wordOf (a : Fin n) (m : Fin n →₀ ℕ) : Word n :=
  wordOfList a (Multiset.toList (Finsupp.toMultiset m))

theorem toList_ne_nil {m : Fin n →₀ ℕ} (hm : m ≠ 0) : Multiset.toList (Finsupp.toMultiset m) ≠ [] := by
  rw [Ne, Multiset.toList_eq_nil]
  intro h; apply hm
  have := congrArg Multiset.toFinsupp h
  rw [Finsupp.toMultiset_toFinsupp, map_zero] at this; exact this

theorem prod_wordOf {R : Type*} [CommSemiring R] (a : Fin n) {m : Fin n →₀ ℕ} (hm : m ≠ 0)
    (x : Fin n → R) : Word.prod (wordOf a m) x = m.prod fun i k => x i ^ k := by
  rw [wordOf, prod_wordOfList a x _ (toList_ne_nil hm), Multiset.prod_map_toList, Finsupp.toMultiset_map,
    Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem length_wordOf (a : Fin n) {m : Fin n →₀ ℕ} (hm : m ≠ 0) :
    Word.sum (wordOf a m) (fun _ => (1 : ℕ)) = Finsupp.degree m := by
  rw [wordOf, sum_one_wordOfList a _ (toList_ne_nil hm), Multiset.length_toList, Finsupp.card_toMultiset,
    Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

/-- The monomial at the index `l`: the monomials of `f` in the order of `f.support.equivFin`, then `pad`. -/
noncomputable def monoAt (f : MvPolynomial (Fin n) ℤ) (r : ℕ) (pad : Fin n →₀ ℕ) (l : Fin r) : Fin n →₀ ℕ :=
  if h : (l : ℕ) < f.support.card then (f.support.equivFin.symm ⟨l, h⟩ : Fin n →₀ ℕ) else pad

/-- The coefficient at the index `l`: that of the monomial of `f`, and `0` at the padding. -/
noncomputable def coefAt (f : MvPolynomial (Fin n) ℤ) (r : ℕ) (pad : Fin n →₀ ℕ) (l : Fin r) : ℤ :=
  if (l : ℕ) < f.support.card then f.coeff (monoAt f r pad l) else 0

/-- The `ZPoly` of `f`: at each index the sides `c⁺ + 1` and `c⁻ + 1` of the coefficient `c`, over the word of the
monomial. -/
noncomputable def zpolyOf (a : Fin n) (f : MvPolynomial (Fin n) ℤ) (r : ℕ) (pad : Fin n →₀ ℕ) : ZPoly r n where
  cp l := ⟨(coefAt f r pad l).toNat + 1, Nat.succ_pos _⟩
  cm l := ⟨(-coefAt f r pad l).toNat + 1, Nat.succ_pos _⟩
  W l := wordOf a (monoAt f r pad l)

theorem monoAt_ne_zero (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) (r : ℕ) {pad : Fin n →₀ ℕ}
    (hpad : pad ≠ 0) (l : Fin r) : monoAt f r pad l ≠ 0 := by
  unfold monoAt
  split_ifs with h
  · intro h0
    have hmem := (f.support.equivFin.symm ⟨l, h⟩).2
    rw [h0, mem_support_iff, ← constantCoeff_eq] at hmem
    exact hmem hf
  · exact hpad

theorem sides_sub_eq_aeval {R : Type*} [CommRing R] (a : Fin n) (f : MvPolynomial (Fin n) ℤ)
    (hf : constantCoeff f = 0) (r : ℕ) (hr : f.support.card ≤ r) {pad : Fin n →₀ ℕ} (hpad : pad ≠ 0)
    (x : Fin n → R) :
    (∑ l, (((zpolyOf a f r pad).cp l : ℕ) : R) * Word.prod ((zpolyOf a f r pad).W l) x)
      - (∑ l, (((zpolyOf a f r pad).cm l : ℕ) : R) * Word.prod ((zpolyOf a f r pad).W l) x) = aeval x f := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ l : Fin r, (((zpolyOf a f r pad).cp l : ℕ) : R) * Word.prod ((zpolyOf a f r pad).W l) x
      - (((zpolyOf a f r pad).cm l : ℕ) : R) * Word.prod ((zpolyOf a f r pad).W l) x =
      ((coefAt f r pad l : ℤ) : R) * (monoAt f r pad l).prod fun i k => x i ^ k := by
    intro l
    simp only [zpolyOf]
    rw [← sub_mul, prod_wordOf a (monoAt_ne_zero f hf r hpad l)]
    congr 1
    have h1 : (((coefAt f r pad l).toNat + 1 : ℕ) : ℤ) - (((-coefAt f r pad l).toNat + 1 : ℕ) : ℤ)
        = coefAt f r pad l := by
      rw [Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub]; exact Int.toNat_sub_toNat_neg _
    have := congrArg (Int.cast : ℤ → R) h1
    push_cast at this ⊢
    linear_combination this
  simp_rw [hterm]
  set G : (Fin n →₀ ℕ) → R := fun m => ((f.coeff m : ℤ) : R) * m.prod fun i k => x i ^ k
  have hF : ∀ l : Fin r, ((coefAt f r pad l : ℤ) : R) * (monoAt f r pad l).prod (fun i k => x i ^ k) =
      if h : (l : ℕ) < f.support.card then G (f.support.equivFin.symm ⟨l, h⟩) else 0 := by
    intro l
    unfold coefAt monoAt
    split_ifs with h
    · rfl
    · simp only [Int.cast_zero, Finsupp.prod_pow, zero_mul]
  simp_rw [hF]
  rw [Fin.sum_univ_eq_sum_range (fun l => if h : l < f.support.card then G (f.support.equivFin.symm ⟨l, h⟩)
      else 0) r]
  rw [← Finset.sum_range_add_sum_Ico _ hr, Finset.sum_eq_zero (s := Finset.Ico _ _) (fun l hl => by
      rw [Finset.mem_Ico] at hl; simp only [show ¬l < f.support.card from Nat.not_lt_of_le hl.1, ↓reduceDIte]), add_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun l => if h : l < f.support.card then G (f.support.equivFin.symm ⟨l, h⟩)
      else 0)]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
  rw [Equiv.sum_comp f.support.equivFin.symm (fun m => G m), Finset.sum_coe_sort f.support G]
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [G, Finsupp.prod, eq_intCast]

end IgusaCorner
