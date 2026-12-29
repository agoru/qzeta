module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Prime.Int

/-!
# The reading of the cited criterion of Eisenstein

`fact_eisenstein_core`: Mathlib `Polynomial.IsEisensteinAt.irreducible` with Gauss's lemma
`Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`. At a prime `p`, `t ^ N - p` is Eisenstein at `p`,
so it is irreducible over `ℤ` and, being monic, over `ℚ` (`irreducible_X_pow_sub_prime`); the quotient
`K = ℚ[t]/(t ^ N - p)` is a field. On the basis `t, ..., t ^ N` of `K`, where `t ^ N = p`, the product of
`x = ∑ x_a t ^ a` and `y = ∑ y_b t ^ b` has at `t ^ s` the coefficient `∑_(a+b=s) x_a y_b + p ∑_(a+b=s+N) x_a y_b`
(`pow_add_reduce`). Two families `xB - xC`, `yB - yC` whose product has every coefficient tied are then two
elements of a field with product `0`, so one of them is `0`, and its coefficients vanish (`coeffs_eq_zero`): no
polynomial of degree below `N` is divisible by `t ^ N - p` (`eisenstein_ties`). For families of positive masses the
coefficient at `t` has no terms with `a + b = 1`, so its tie is the tie of the terms with `a + b = N + 1`
(`fact_eisenstein_core`).
-/

@[expose] public section

open Polynomial Finset

namespace Qpp.Cite

/-- At a prime `p`, `t ^ N - p` is irreducible over `ℚ`: Eisenstein at `p` over `ℤ`, then Gauss. -/
theorem irreducible_X_pow_sub_prime {N p : ℕ} (hN : 1 ≤ N) (hp : p.Prime) :
    Irreducible (X ^ N - C (p : ℚ) : ℚ[X]) := by
  set f : ℤ[X] := X ^ N - C (p : ℤ) with hf
  have hmonic : f.Monic := monic_X_pow_sub_C _ (Nat.ne_zero_of_lt hN)
  have hdeg : f.natDegree = N := natDegree_X_pow_sub_C
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp0).mpr (Nat.prime_iff_prime_int.mp hp)
  have hc0 : f.coeff 0 = -(p : ℤ) := by
    simp only [hf, map_natCast, coeff_sub, coeff_X_pow, (Nat.ne_zero_of_lt hN).symm, ↓reduceIte, coeff_natCast_ite, zero_sub]
  have hE : f.IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
    refine hmonic.isEisensteinAt_of_mem_of_notMem hP.ne_top (fun {n} hn => ?_) ?_
    · rw [hdeg] at hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rw [hc0]
        exact neg_mem (Ideal.mem_span_singleton_self _)
      · have : f.coeff n = 0 := by
          simp only [hf, map_natCast, coeff_sub, coeff_X_pow, Nat.ne_of_lt hn, ↓reduceIte, coeff_natCast_ite, Nat.ne_zero_of_lt h, CharP.cast_eq_zero, sub_self]
        rw [this]
        exact Ideal.zero_mem _
    · rw [hc0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro h
      have h' : (p : ℤ) ^ 2 ∣ (p : ℤ) := (dvd_neg).mp h
      have h'' : p ^ 2 ∣ p := by exact_mod_cast h'
      have hle := Nat.le_of_dvd hp.pos h''
      rw [pow_two] at hle
      exact absurd hle (Nat.not_le_of_lt (lt_mul_of_one_lt_left hp.pos hp.one_lt))
  have hirr : Irreducible f := hE.irreducible hP hmonic.isPrimitive (lt_of_lt_of_eq hN hdeg.symm)
  have hQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mp hirr
  rw [hf, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eq_intCast, Int.cast_natCast] at hQ
  exact hQ

variable {N p : ℕ}

/-- The power `t ^ (a + b)` of the root on the basis `t, ..., t ^ N`: itself when `a + b <= N`, `p t ^ (a + b - N)`
otherwise. -/
theorem pow_add_reduce {K : Type _} [Field K] [Algebra ℚ K] (τ : K) (hτ : τ ^ N = algebraMap ℚ K p)
    {a b : ℕ} (ha : a ∈ Icc 1 N) (hb : b ∈ Icc 1 N) :
    τ ^ (a + b) = (∑ s ∈ Icc 1 N, if a + b = s then τ ^ s else 0) +
      algebraMap ℚ K p * ∑ s ∈ Icc 1 N, if a + b = s + N then τ ^ s else 0 := by
  rw [mem_Icc] at ha hb
  by_cases hab : a + b ≤ N
  · rw [sum_ite_eq, ite_eq_left (mem_Icc.mpr ⟨Nat.le_add_right_of_le ha.1, hab⟩),
      sum_eq_zero (fun s hs => ite_eq_right fun h =>
        Nat.not_le_of_lt (Nat.lt_add_of_pos_left (mem_Icc.mp hs).1) (h.symm.trans_le hab)), mul_zero, add_zero]
  · have hle : N ≤ a + b := (not_le.mp hab).le
    rw [sum_eq_zero (fun s hs => ite_eq_right fun h => hab (h.trans_le (mem_Icc.mp hs).2)), zero_add]
    have hcongr : (∑ s ∈ Icc 1 N, if a + b = s + N then τ ^ s else 0) =
        ∑ s ∈ Icc 1 N, if a + b - N = s then τ ^ s else 0 :=
      sum_congr rfl fun s _ => if_congr (Nat.sub_eq_iff_eq_add hle).symm rfl rfl
    rw [hcongr, sum_ite_eq, ite_eq_left (mem_Icc.mpr ⟨Nat.sub_pos_of_lt (not_le.mp hab),
      Nat.sub_le_of_le_add (Nat.add_le_add ha.2 hb.2)⟩), ← hτ, ← pow_add, Nat.add_sub_cancel' hle]

/-- Three sums exchanged: the sum over `s` goes outside. -/
theorem sum_reorder {K : Type _} [AddCommMonoid K] (I : Finset ℕ) (G : ℕ → ℕ → ℕ → K) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ s ∈ I, G a b s = ∑ s ∈ I, ∑ a ∈ I, ∑ b ∈ I, G a b s := by
  exact (sum_congr rfl fun a _ => sum_comm).trans sum_comm

/-- A family of masses on the basis `t, ..., t ^ N` of `ℚ[t]/(t ^ N - p)` with sum `0` vanishes. -/
theorem coeffs_eq_zero (hN : 1 ≤ N) [Fact (Irreducible (X ^ N - C (p : ℚ) : ℚ[X]))] (hp : p ≠ 0) (c : ℕ → ℚ)
    (h : ∑ a ∈ Icc 1 N, algebraMap ℚ (AdjoinRoot (X ^ N - C (p : ℚ) : ℚ[X])) (c a) *
      AdjoinRoot.root (X ^ N - C (p : ℚ) : ℚ[X]) ^ a = 0) :
    ∀ a, 1 ≤ a → a ≤ N → c a = 0 := by
  set g : ℚ[X] := X ^ N - C (p : ℚ) with hg
  set τ := AdjoinRoot.root g
  have hτN : τ ^ N = algebraMap ℚ (AdjoinRoot g) p := by
    have h0 : aeval τ (X ^ N - C (p : ℚ) : ℚ[X]) = 0 := by
      rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
    exact h0
  have hτ : τ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_zero_of_lt hN)] at hτN
    exact (map_ne_zero (algebraMap ℚ (AdjoinRoot g))).mpr (by exact_mod_cast hp) hτN.symm
  set P : ℚ[X] := ∑ a ∈ Icc 1 N, C (c a) * X ^ (a - 1) with hP
  have hPτ : τ * aeval τ P = 0 := by
    rw [← h, hP, map_sum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    rw [map_mul, aeval_C, map_pow, aeval_X, mul_left_comm, ← pow_succ', Nat.sub_add_cancel ha.1]
  have hP0 : P = 0 := by
    have hz : aeval τ P = 0 := (mul_eq_zero.mp hPτ).resolve_left hτ
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hz
    refine eq_zero_of_dvd_of_degree_lt hz ?_
    rw [hg, degree_X_pow_sub_C hN]
    have hmem : P ∈ degreeLT ℚ N :=
      Submodule.sum_mem _ fun a ha => by
        rw [mem_Icc] at ha
        rw [mem_degreeLT]
        exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast (Nat.sub_one_lt_of_le ha.1 ha.2))
    exact mem_degreeLT.mp hmem
  intro a ha1 haN
  have hc := congrArg (fun q : ℚ[X] => q.coeff (a - 1)) hP0
  simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [← hc, sum_congr rfl (g := fun a' => if a = a' then c a' else 0)
    (fun a' ha' => if_congr ⟨Nat.sub_one_cancel ha1 (mem_Icc.mp ha').1, fun h => h ▸ rfl⟩ rfl rfl), sum_ite_eq,
    ite_eq_left (mem_Icc.mpr ⟨ha1, haN⟩)]

/-- Eisenstein at `p`: two families `xB - xC` and `yB - yC` on the basis `t, ..., t ^ N` of `ℚ[t]/(t ^ N - p)`, whose
product has every coefficient tied: one of the two families ties. -/
theorem eisenstein_ties : ∀ (N p : ℕ) (xB xC yB yC : ℕ → ℚ), (1 ≤ N) → (2 ≤ p) →
    (∀ u v : ℕ, (1 ≤ u ∧ 1 ≤ v) → (u * v = p) → ((u = (1 : ℕ)) ∨ (v = (1 : ℕ)))) → (∀ s : ℕ, (1 ≤ s) → (s ≤ N) →
      ((∑ a ∈ Finset.Icc (1 : ℕ) N, (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = s),
        (xB a * yB b + xC a * yC b))) + (p : ℚ) * (∑ a ∈ Finset.Icc (1 : ℕ) N,
        (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = s + N), (xB a * yB b + xC a * yC b))) =
      (∑ a ∈ Finset.Icc (1 : ℕ) N, (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = s),
        (xB a * yC b + xC a * yB b))) + (p : ℚ) * (∑ a ∈ Finset.Icc (1 : ℕ) N,
        (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = s + N), (xB a * yC b + xC a * yB b))))) →
    (∀ a : ℕ, (1 ≤ a) → (a ≤ N) → (xB a = xC a)) ∨ (∀ b : ℕ, (1 ≤ b) → (b ≤ N) → (yB b = yC b)) := by
  intro N p xB xC yB yC hN hp hprime htie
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
  have := Fact.mk (irreducible_X_pow_sub_prime hN hpp)
  set g : ℚ[X] := X ^ N - C (p : ℚ) with hg
  set K := AdjoinRoot g
  set A := algebraMap ℚ K
  set τ : K := AdjoinRoot.root g
  have hτN : τ ^ N = A p := by
    have h0 : aeval τ (X ^ N - C (p : ℚ) : ℚ[X]) = 0 := by
      rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
    exact h0
  set c : ℕ → ℚ := fun a => xB a - xC a
  set d : ℕ → ℚ := fun b => yB b - yC b
  -- the coefficient of the product at `t ^ s`, tied by the hypothesis
  have hE : ∀ s ∈ Icc 1 N, (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a + b = s then c a * d b else 0) +
      (p : ℚ) * (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a + b = s + N then c a * d b else 0) = 0 := by
    intro s hs
    rw [mem_Icc] at hs
    have h := htie s hs.1 hs.2
    simp only [sum_filter] at h
    have hsplit : ∀ (P : Prop) [Decidable P] (a b : ℕ), (if P then c a * d b else 0) =
        (if P then xB a * yB b + xC a * yC b else 0) - (if P then xB a * yC b + xC a * yB b else 0) := by
      intro P _ a b
      by_cases hP : P <;> simp only [hP, ↓reduceIte, c, d, sub_self]
      ring
    simp only [hsplit, sum_sub_distrib]
    linear_combination h
  have hprod : (∑ a ∈ Icc 1 N, A (c a) * τ ^ a) * (∑ b ∈ Icc 1 N, A (d b) * τ ^ b) = 0 := by
    have hexp : (∑ a ∈ Icc 1 N, A (c a) * τ ^ a) * (∑ b ∈ Icc 1 N, A (d b) * τ ^ b) =
        ∑ s ∈ Icc 1 N, A ((∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a + b = s then c a * d b else 0) +
          (p : ℚ) * (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a + b = s + N then c a * d b else 0)) * τ ^ s := by
      rw [sum_mul_sum]
      have hterm : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, A (c a) * τ ^ a * (A (d b) * τ ^ b) =
          ∑ s ∈ Icc 1 N, (A (if a + b = s then c a * d b else 0) +
            A p * A (if a + b = s + N then c a * d b else 0)) * τ ^ s := by
        intro a ha b hb
        have hr := pow_add_reduce τ hτN ha hb
        calc A (c a) * τ ^ a * (A (d b) * τ ^ b) = A (c a * d b) * τ ^ (a + b) := by
              rw [map_mul, pow_add]; ring
          _ = _ := by
              rw [hr, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
              refine sum_congr rfl fun s _ => ?_
              split_ifs <;> simp only [eq_ratCast, map_natCast, mul_zero, add_zero, Rat.cast_zero, zero_add, zero_mul] <;> ring
      rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => hterm a ha b hb, sum_reorder]
      refine sum_congr rfl fun s _ => ?_
      simp only [map_add, map_mul, map_sum, sum_add_distrib, mul_sum, add_mul, sum_mul]
    rw [hexp]
    exact sum_eq_zero fun s hs => by rw [hE s hs, map_zero, zero_mul]
  rcases mul_eq_zero.mp hprod with h | h
  · left
    intro a ha1 haN
    have := coeffs_eq_zero hN hpp.ne_zero c h a ha1 haN
    simp only [c] at this
    exact sub_eq_zero.mp this
  · right
    intro b hb1 hbN
    have := coeffs_eq_zero hN hpp.ne_zero d h b hb1 hbN
    simp only [d] at this
    exact sub_eq_zero.mp this

/-- Eisenstein at `p` for families of positive masses: the ties of the coefficients at `t ^ s`, `2 ≤ s ≤ N`, and at
`t`, where only the terms with `a + b = N + 1` occur, make one of the two families tie. -/
theorem fact_eisenstein_core : ∀ (N p : ℕ) (xB xC yB yC : ℕ → ℚ), (1 ≤ N) → (2 ≤ p) →
    (∀ u v : ℕ, (1 ≤ u ∧ 1 ≤ v) → (u * v = p) → ((u = (1 : ℕ)) ∨ (v = (1 : ℕ)))) → (∀ i, 0 < (xB i)) →
    (∀ i, 0 < (xC i)) → (∀ i, 0 < (yB i)) → (∀ i, 0 < (yC i)) → (∀ s : ℕ, (2 ≤ s) → (s ≤ N) →
      ((∑ a ∈ Finset.Icc (1 : ℕ) N, (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = s),
        (xB a * yB b + xC a * yC b))) + (p : ℚ) * (∑ a ∈ Finset.Icc (1 : ℕ) N,
        (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = s + N), (xB a * yB b + xC a * yC b))) =
      (∑ a ∈ Finset.Icc (1 : ℕ) N, (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = s),
        (xB a * yC b + xC a * yB b))) + (p : ℚ) * (∑ a ∈ Finset.Icc (1 : ℕ) N,
        (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = s + N), (xB a * yC b + xC a * yB b))))) →
    ((∑ a ∈ Finset.Icc (1 : ℕ) N, (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = N + (1 : ℕ)),
        (xB a * yB b + xC a * yC b))) =
      (∑ a ∈ Finset.Icc (1 : ℕ) N, (∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = N + (1 : ℕ)),
        (xB a * yC b + xC a * yB b)))) →
    (∀ a : ℕ, (1 ≤ a) → (a ≤ N) → (xB a = xC a)) ∨ (∀ b : ℕ, (1 ≤ b) → (b ≤ N) → (yB b = yC b)) := by
  intro N p xB xC yB yC hN hp hprime _ _ _ _ htie h1
  refine eisenstein_ties N p xB xC yB yC hN hp hprime ?_
  intro s hs1 hsN
  rcases Nat.lt_or_ge s 2 with h | h
  · have hs : s = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h) hs1
    subst hs
    -- no two indices from 1 add up to 1
    have e1 : ∀ (f : ℕ → ℕ → ℚ),
        (∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = 1), f a b) = 0 := by
      intro f
      refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb => ?_))
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      exact absurd hb.2 (Nat.ne_of_gt (Nat.add_le_add ha.1 hb.1.1))
    have e2 : ∀ (f : ℕ → ℕ → ℚ),
        (∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = 1 + N), f a b) =
        (∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ b ∈ (Finset.Icc (1 : ℕ) N).filter (fun b => a + b = N + 1), f a b) := by
      intro f
      rw [Nat.add_comm 1 N]
    rw [e1, e1, zero_add, zero_add, e2, e2, h1]
  · exact htie s h hsN

end Qpp.Cite
