module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.Data.ZMod.Basic
public import QppBridge.WordMath

/-!
# The reading of the cited theorem of Chevalley and Warning

`fact_chevalley_core`: Mathlib `char_dvd_card_solutions`. A polynomial with integer coefficients is two positive sides
`cp`, `cm` over one list of words; modulo `p` it is `sidesPoly`, the sum of `cp - cm` times the monomial of each word
over `ZMod p`, of total degree at most the length of its longest word (`totalDegree_sidesPoly`). Two counts tie modulo
`p` exactly when their casts to `ZMod p` are equal (`tie_of_cast`, `cast_of_tie`), so a point of counts is on the
polynomial modulo `p` exactly when its cast is a zero of `sidesPoly` (`eval_sidesPoly`). The representatives of the
classes of zeros are then, by their casts, a bijection onto the zeros over `ZMod p`, a zero `y` lifting to the counts
`y + p`; their number is the number of zeros, which `p` divides when every word is shorter than the number of letters.
-/

@[expose] public section

open MvPolynomial

namespace Qpp.Cite

/-- Two counts whose casts to `ZMod p` are equal tie modulo `p`. -/
theorem tie_of_cast {p a b : ℕ} (h : (a : ZMod p) = (b : ZMod p)) :
    ∃ q s : ℕ, (1 ≤ q ∧ 1 ≤ s) ∧ a + q * p = b + s * p := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  refine ⟨b / p + 1, a / p + 1, ⟨Nat.le_add_left 1 _, Nat.le_add_left 1 _⟩, ?_⟩
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  calc a + (b / p + 1) * p = (p * (a / p) + a % p) + (b / p + 1) * p := by rw [ha]
    _ = (p * (b / p) + b % p) + (a / p + 1) * p := by rw [h]; ring
    _ = b + (a / p + 1) * p := by rw [hb]

/-- Two counts that tie modulo `p` have equal casts to `ZMod p`. -/
theorem cast_of_tie {p a b q s : ℕ} (h : a + q * p = b + s * p) : (a : ZMod p) = (b : ZMod p) := by
  have h' := congrArg (fun x : ℕ => (x : ZMod p)) h
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at h'; exact h'

/-- The monomial of a word, evaluated at a point, is the product of the coordinates over its letters. -/
theorem eval_wordProd {K : Type _} [CommSemiring K] {n : ℕ} (w : QppMathlib.Word n) (x : Fin n → K) :
    eval x (QppMathlib.Word.prod w (fun i => (X i : MvPolynomial (Fin n) K))) = QppMathlib.Word.prod w x := by
  induction w with
  | letter a => simp only [QppMathlib.Word.prod, eval_X]
  | cons a w ih => simp only [QppMathlib.Word.prod, map_mul, eval_X, ih]

/-- The monomial of a word has total degree at most the length of the word. -/
theorem totalDegree_wordProd {K : Type _} [CommSemiring K] [Nontrivial K] {n : ℕ} (w : QppMathlib.Word n) :
    (QppMathlib.Word.prod w (fun i => (X i : MvPolynomial (Fin n) K))).totalDegree ≤
      QppMathlib.Word.sum w (fun _ => (1 : ℕ)) := by
  induction w with
  | letter a => simp only [QppMathlib.Word.prod, totalDegree_X, QppMathlib.Word.sum, Std.le_refl]
  | cons a w ih =>
    simp only [QppMathlib.Word.prod, QppMathlib.Word.sum]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; exact Nat.add_le_add_left ih 1)

/-- The polynomial of two positive sides over one list of words, modulo `p`. -/
noncomputable def sidesPoly (p : ℕ) {r n : ℕ} (cp cm : Fin r → {x : ℕ // 0 < x})
    (W : Fin r → QppMathlib.Word n) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ l : Fin r, C (((cp l : ℕ) : ZMod p) - ((cm l : ℕ) : ZMod p)) *
    QppMathlib.Word.prod (W l) (fun i => (X i : MvPolynomial (Fin n) (ZMod p)))

/-- At the cast of a point of counts, the polynomial modulo `p` is the cast of one side less the cast of the other. -/
theorem eval_sidesPoly (p : ℕ) {r n : ℕ} (cp cm : Fin r → {x : ℕ // 0 < x}) (W : Fin r → QppMathlib.Word n)
    (x : Fin n → ℕ) :
    eval (fun i => (x i : ZMod p)) (sidesPoly p cp cm W) =
      (((∑ l : Fin r, (cp l : ℕ) * QppMathlib.Word.prod (W l) x : ℕ)) : ZMod p) -
        (((∑ l : Fin r, (cm l : ℕ) * QppMathlib.Word.prod (W l) x : ℕ)) : ZMod p) := by
  simp only [sidesPoly, map_sum, eval_mul, eval_C, eval_wordProd, Nat.cast_sum, Nat.cast_mul,
    QppMathlib.Word.cast_prod, ← Finset.sum_sub_distrib, sub_mul]

/-- The polynomial modulo `p` has total degree at most the common length of its words. -/
theorem totalDegree_sidesPoly (p : ℕ) [Fact p.Prime] {r n delta : ℕ} (cp cm : Fin r → {x : ℕ // 0 < x})
    (W : Fin r → QppMathlib.Word n) (hW : ∀ l, QppMathlib.Word.sum (W l) (fun _ => (1 : ℕ)) = delta) :
    (sidesPoly p cp cm W).totalDegree ≤ delta := by
  unfold sidesPoly
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, ← hW l]
  exact totalDegree_wordProd (W l)

/-- Chevalley and Warning on the classes of zeros given by representatives: when every word has length `delta` and
`delta` is below the number of letters, `p` divides the number of classes. -/
theorem fact_chevalley_core : ∀ (r n delta N p : ℕ) (cp cm : Fin r → {x : Nat // 0 < x})
    (W : Fin r → QppMathlib.Word n) (X : Fin N → (Fin n → {x : Nat // 0 < x})), (1 ≤ r) → (1 ≤ n) →
    (1 ≤ delta) → (1 ≤ N) → (2 ≤ p) → (∀ a b : ℕ, (1 ≤ a ∧ 1 ≤ b) → (a * b = p) → ((a = (1 : ℕ)) ∨ (b = (1 : ℕ)))) →
    (∀ (l : Fin r), (QppMathlib.Word.sum (W l) (fun (_ : Fin n) => (1 : ℕ))) = delta) → (delta < n) →
    (∀ (iota : Fin N), ∃ q s : ℕ, (1 ≤ q ∧ 1 ≤ s) ∧
      (∑ l : Fin r, (cp l : ℕ) * (QppMathlib.Word.prod (W l) (fun (i : Fin n) => (X iota i : ℕ)))) + q * p =
        (∑ l : Fin r, (cm l : ℕ) * (QppMathlib.Word.prod (W l) (fun (i : Fin n) => (X iota i : ℕ)))) + s * p) →
    (∀ (iota : Fin N) (kappa : Fin N), (∀ (i : Fin n), ∃ q s : ℕ, (1 ≤ q ∧ 1 ≤ s) ∧
      (X iota i : ℕ) + q * p = (X kappa i : ℕ) + s * p) → (iota = kappa)) →
    (∀ x : Fin n → {x : Nat // 0 < x}, (∃ q s : ℕ, (1 ≤ q ∧ 1 ≤ s) ∧
      (∑ l : Fin r, (cp l : ℕ) * (QppMathlib.Word.prod (W l) (fun (i : Fin n) => (x i : ℕ)))) + q * p =
        (∑ l : Fin r, (cm l : ℕ) * (QppMathlib.Word.prod (W l) (fun (i : Fin n) => (x i : ℕ)))) + s * p) →
      (∃ (iota : Fin N), ∀ (i : Fin n), ∃ q s : ℕ, (1 ≤ q ∧ 1 ≤ s) ∧ (x i : ℕ) + q * p = (X iota i : ℕ) + s * p)) →
    ∃ q : ℕ, (1 ≤ q) ∧ N = p * q := by
  intro r n delta N p cp cm W X _ _ _ hN hp hprime hW hdn hon hinj hcov
  have hpp : p.Prime := by
    refine Nat.prime_def.mpr ⟨hp, fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := hm
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.zero_mul] at hk; rw [hk] at hp; exact absurd hp (Nat.not_succ_le_zero 1)
      · exact h
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, Nat.mul_zero] at hk; rw [hk] at hp; exact absurd hp (Nat.not_succ_le_zero 1)
      · exact h
    rcases hprime m k ⟨hm1, hk1⟩ hk.symm with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hk, h, mul_one])
  have := Fact.mk hpp
  set f := sidesPoly p cp cm W with hf
  have hdeg : f.totalDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (totalDegree_sidesPoly p cp cm W hW) hdn
  have hdvd := char_dvd_card_solutions (K := ZMod p) p hdeg
  have hzero : ∀ x : Fin n → ℕ, (eval (fun i => (x i : ZMod p)) f = 0 ↔
      (((∑ l : Fin r, (cp l : ℕ) * QppMathlib.Word.prod (W l) x : ℕ)) : ZMod p) =
        (((∑ l : Fin r, (cm l : ℕ) * QppMathlib.Word.prod (W l) x : ℕ)) : ZMod p)) := fun x => by
    rw [hf, eval_sidesPoly, sub_eq_zero]
  let φ : Fin N → {y : Fin n → ZMod p // eval y f = 0} := fun iota =>
    ⟨fun i => ((X iota i : ℕ) : ZMod p), by
      obtain ⟨q, s, _, h⟩ := hon iota
      exact (hzero (fun i => (X iota i : ℕ))).mpr (cast_of_tie h)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun iota kappa h => hinj iota kappa fun i => tie_of_cast ?_, fun y => ?_⟩
    · exact congrFun (congrArg Subtype.val h) i
    · obtain ⟨y, hy⟩ := y
      let x : Fin n → {x : Nat // 0 < x} := fun i => ⟨(y i).val + p, Nat.add_pos_right _ (Nat.zero_lt_of_lt hp)⟩
      have hx : (fun i => ((x i : ℕ) : ZMod p)) = y := by
        funext i
        simp only [Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq, CharP.cast_eq_zero, add_zero, x]
      have hxz : eval (fun i => ((x i : ℕ) : ZMod p)) f = 0 := by rw [hx]; exact hy
      obtain ⟨iota, hiota⟩ := hcov x (tie_of_cast ((hzero (fun i => (x i : ℕ))).mp hxz))
      refine ⟨iota, Subtype.ext (funext fun i => ?_)⟩
      obtain ⟨q, s, _, h⟩ := hiota i
      show ((X iota i : ℕ) : ZMod p) = y i
      rw [← congrFun hx i]
      exact (cast_of_tie h).symm
  have hcard : N = Fintype.card {y : Fin n → ZMod p // eval y f = 0} := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  obtain ⟨q, hq⟩ := hdvd
  have hNq : N = p * q := hcard.trans hq
  refine ⟨q, ?_, hNq⟩
  rcases Nat.eq_zero_or_pos q with h | h
  · rw [h, mul_zero] at hNq; rw [hNq] at hN; exact absurd hN (Nat.not_succ_le_zero 0)
  · exact h

end Qpp.Cite
