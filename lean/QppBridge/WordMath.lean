module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.NNRat.Defs

/-!
# Words over Mathlib

A word over the letters `Fin n` is one letter, or a letter followed by a word, so a word is never empty and a monomial
read on it has no constant term. A monomial of a polynomial is a word: the word `(1, 1, 3)` reads `x 1 * x 1 * x 3`,
and a letter that is absent is not written. The product and the sum over the letters of a word are defined by the
recursion of the word, at one letter by its factor, so neither reads an empty product or an empty sum.

`QppMathlib.Word.prod_pos` and `QppMathlib.Word.sum_pos` are the signs of the two readings, by induction on the word:
the product and the sum over the letters of positive factors are positive. The casts of a natural number and of a
rational at least 0 move inside both readings (`cast_prod`, `cast_sum`, `coe_prod`, `coe_sum`, for `push_cast`), and two
readings with the same factor at each letter are equal (`prod_congr`, `sum_congr`).
-/

@[expose] public section

namespace QppMathlib

/-- A word over the letters `Fin n`: one letter, or a letter followed by a word. -/
inductive Word (n : ℕ) : Type where
  | letter : Fin n → Word n
  | cons : Fin n → Word n → Word n

namespace Word

variable {n : ℕ}

/-- The product over the letters of a word: at one letter its factor, at a letter followed by a word the factor of
the letter times the product over the word. -/
def prod {M : Type _} [Mul M] : Word n → (Fin n → M) → M
  | letter a, f => f a
  | cons a w, f => f a * prod w f

/-- The sum over the letters of a word: at one letter its term, at a letter followed by a word the term of the letter
plus the sum over the word. -/
def sum {M : Type _} [Add M] : Word n → (Fin n → M) → M
  | letter a, f => f a
  | cons a w, f => f a + sum w f

/-- The product over the letters of positive factors is positive. -/
theorem prod_pos {M : Type _} [Semiring M] [PartialOrder M] [IsStrictOrderedRing M] (w : Word n) (f : Fin n → M)
    (h : ∀ a, 0 < f a) : 0 < prod w f := by
  induction w with
  | letter a => exact h a
  | cons a w ih => exact mul_pos (h a) ih

/-- The sum over the letters of positive terms is positive. -/
theorem sum_pos {M : Type _} [Semiring M] [PartialOrder M] [IsStrictOrderedRing M] (w : Word n) (f : Fin n → M)
    (h : ∀ a, 0 < f a) : 0 < sum w f := by
  induction w with
  | letter a => exact h a
  | cons a w ih => exact add_pos (h a) ih

/-- Two products over the letters of one word with the same factor at each letter are equal. -/
theorem prod_congr {M : Type _} [Mul M] (w : Word n) {f g : Fin n → M} (h : ∀ a, f a = g a) :
    prod w f = prod w g := by
  induction w with
  | letter a => exact h a
  | cons a w ih => simp only [prod, h a, ih]

/-- Two sums over the letters of one word with the same term at each letter are equal. -/
theorem sum_congr {M : Type _} [Add M] (w : Word n) {f g : Fin n → M} (h : ∀ a, f a = g a) :
    sum w f = sum w g := by
  induction w with
  | letter a => exact h a
  | cons a w ih => simp only [sum, h a, ih]

/-- A natural number read in a semiring: the product over the letters, read factor by factor. -/
@[simp, norm_cast] theorem cast_prod {R : Type _} [CommSemiring R] (w : Word n) (f : Fin n → ℕ) :
    ((prod w f : ℕ) : R) = prod w (fun a => (f a : R)) := by
  induction w with
  | letter a => rfl
  | cons a w ih => simp only [prod, Nat.cast_mul, ih]

/-- A natural number read in a semiring: the sum over the letters, read term by term. -/
@[simp, norm_cast] theorem cast_sum {R : Type _} [CommSemiring R] (w : Word n) (f : Fin n → ℕ) :
    ((sum w f : ℕ) : R) = sum w (fun a => (f a : R)) := by
  induction w with
  | letter a => rfl
  | cons a w ih => simp only [sum, Nat.cast_add, ih]

/-- A rational at least 0 read in `ℚ`: the product over the letters, read factor by factor. -/
@[simp, norm_cast] theorem coe_prod (w : Word n) (f : Fin n → ℚ≥0) :
    ((prod w f : ℚ≥0) : ℚ) = prod w (fun a => (f a : ℚ)) := by
  induction w with
  | letter a => rfl
  | cons a w ih => simp only [prod, NNRat.coe_mul, ih]

/-- A rational at least 0 read in `ℚ`: the sum over the letters, read term by term. -/
@[simp, norm_cast] theorem coe_sum (w : Word n) (f : Fin n → ℚ≥0) :
    ((sum w f : ℚ≥0) : ℚ) = sum w (fun a => (f a : ℚ)) := by
  induction w with
  | letter a => rfl
  | cons a w ih => simp only [sum, NNRat.coe_add, ih]

end Word

end QppMathlib
