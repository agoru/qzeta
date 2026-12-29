module

public import QppBridge.Igusa.Mu

/-!
# The formed corner as native data

The polynomials `h`, `e`, `g`, `t` of a formed corner become `ZPoly`s of one length `r` (`cornerLen`), each padded by
a monomial of the degree its native hypothesis asks for: `h` and `g` are forms of degrees `δ` and `k0 δ + d`
(`form_zpolyOf`), every word of `t` has length at least `k0 δ + d + 1` (`order_zpolyOf`). The prime, the two
coprimality conditions and the readouts `⌊κ b / ρ⌋ + 1`, `⌊ρ a / κ⌋ + 1` are the native ones (`prime_of_nat`,
`coprime_of_nat`, `seqA_tie`).
-/

@[expose] public section

open MvPolynomial

namespace IgusaCorner

open Qpp.Igusa QppMathlib

variable {n : ℕ}

/-- A form of degree `δ ≥ 1` has no constant term. -/
theorem constantCoeff_of_homogeneous {f : MvPolynomial (Fin n) ℤ} {δ : ℕ} (hf : f.IsHomogeneous δ) (hδ : 1 ≤ δ) :
    constantCoeff f = 0 := by
  rw [constantCoeff_eq]; exact hf.coeff_eq_zero (by rw [map_zero]; exact (Nat.ne_zero_of_lt hδ).symm)

/-- A polynomial whose monomials have degree at least `e ≥ 1` has no constant term. -/
theorem constantCoeff_of_order {f : MvPolynomial (Fin n) ℤ} {e : ℕ} (he : 1 ≤ e)
    (hf : ∀ m ∈ f.support, e ≤ Finsupp.degree m) : constantCoeff f = 0 := by
  rw [constantCoeff_eq]
  by_contra h0
  have := hf 0 (mem_support_iff.mpr h0)
  rw [map_zero] at this; exact absurd (he.trans this) (Nat.not_succ_le_zero 0)

theorem degree_monoAt (f : MvPolynomial (Fin n) ℤ) (r : ℕ) (pad : Fin n →₀ ℕ) (l : Fin r) (P : ℕ → Prop)
    (hf : ∀ m ∈ f.support, P (Finsupp.degree m)) (hpad : P (Finsupp.degree pad)) :
    P (Finsupp.degree (monoAt f r pad l)) := by
  unfold monoAt; split_ifs with h
  · exact hf _ (f.support.equivFin.symm ⟨l, h⟩).2
  · exact hpad

/-- A form of degree `δ ≥ 1`, padded by `x_a ^ δ`, is a native form of degree `δ`. -/
theorem form_zpolyOf (a : Fin n) {f : MvPolynomial (Fin n) ℤ} {δ : ℕ} (hf : f.IsHomogeneous δ) (hδ : 1 ≤ δ)
    {r : ℕ} (hr1 : 1 ≤ r) (hn : 1 ≤ n) : form (zpolyOf a f r (Finsupp.single a δ)) δ := by
  have hpad : Finsupp.single a δ ≠ 0 := Finsupp.single_ne_zero.mpr (Nat.ne_zero_of_lt hδ)
  refine ⟨hr1, hn, hδ, fun l => ?_⟩
  show Word.sum (wordOf a (monoAt f r _ l)) (fun _ => 1) = δ
  rw [length_wordOf a (monoAt_ne_zero f (constantCoeff_of_homogeneous hf hδ) r hpad l)]
  refine degree_monoAt f r _ l (· = δ) (fun m hm => ?_) (Finsupp.degree_single _ _)
  have := hf (mem_support_iff.mp hm)
  rw [Finsupp.degree_eq_weight_one]; exact this

/-- A polynomial whose monomials have degree at least `e ≥ 1`, padded by `x_a ^ e`, has native order `e`. -/
theorem order_zpolyOf (a : Fin n) {f : MvPolynomial (Fin n) ℤ} {e : ℕ} (he : 1 ≤ e)
    (hf : ∀ m ∈ f.support, e ≤ Finsupp.degree m) {r : ℕ} (hr1 : 1 ≤ r) (hn : 1 ≤ n) :
    order (zpolyOf a f r (Finsupp.single a e)) e := by
  have hpad : Finsupp.single a e ≠ 0 := Finsupp.single_ne_zero.mpr (Nat.ne_zero_of_lt he)
  refine ⟨hr1, hn, he, fun l => ?_⟩
  show e ≤ Word.sum (wordOf a (monoAt f r _ l)) (fun _ => 1)
  rw [length_wordOf a (monoAt_ne_zero f (constantCoeff_of_order he hf) r hpad l)]
  exact degree_monoAt f r _ l (e ≤ ·) hf (by rw [Finsupp.degree_single])

theorem prime_of_nat {p : ℕ} (hp : p.Prime) : Qpp.Igusa.prime p := by
  refine (prime_iff p).mpr ⟨hp.two_le, fun a b _ hab => ?_⟩
  rcases Nat.prime_mul_iff.mp (hab ▸ hp) with ⟨-, hb⟩ | ⟨-, ha⟩
  · exact Or.inr hb
  · exact Or.inl ha

theorem coprime_of_nat {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Nat.Coprime a b) : coprime a b := by
  refine (coprime_iff a b).mpr ⟨ha, hb, fun c x y _ hc => ?_⟩
  have := Nat.dvd_gcd (Dvd.intro x hc.1) (Dvd.intro y hc.2)
  rw [Nat.Coprime.gcd_eq_one h] at this
  exact Nat.dvd_one.mp this

/-- The readout `⌊κ b / ρ⌋ + 1`. -/
def seqA (κ ρ : ℕ) : Seq := fun b => ⟨κ * b / ρ + 1, Nat.succ_pos _⟩

/-- Its side `ρ - (κ b mod ρ)`, in `1..ρ`. -/
def seqS (κ ρ : ℕ) (hρ : 1 ≤ ρ) : Seq := fun b => ⟨ρ - κ * b % ρ, Nat.sub_pos_of_lt (Nat.mod_lt _ hρ)⟩

theorem seqA_tie (κ ρ : ℕ) (hρ : 1 ≤ ρ) (b : ℕ+) :
    κ * (b : ℕ) + (seqS κ ρ hρ b : ℕ) = ρ * (seqA κ ρ b : ℕ) := by
  simp only [seqA, seqS, PNat.mk_coe]
  have h1 := Nat.div_add_mod (κ * b) ρ
  have h2 := Nat.mod_lt (κ * b) hρ
  rw [Nat.mul_add, mul_one]
  rw [← Nat.add_sub_assoc h2.le, Nat.sub_eq_iff_eq_add (h2.le.trans (Nat.le_add_left _ _)), Nat.add_right_comm, h1]

theorem seqS_le (κ ρ : ℕ) (hρ : 1 ≤ ρ) (b : ℕ+) : (seqS κ ρ hρ b : ℕ) ≤ ρ := by
  simp only [seqS, PNat.mk_coe]; exact Nat.sub_le _ _

/-- The common length of the four `ZPoly`s of the corner. -/
def cornerLen (h e g t : MvPolynomial (Fin n) ℤ) : ℕ :=
  h.support.card + e.support.card + g.support.card + t.support.card + 1

end IgusaCorner
