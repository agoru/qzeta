module

public import QppBridge.Igusa.Walls
public import QppIgusa.Solution
public import QppBridge.Pencil.Pole

/-!
# Igusa's local zeta functions of the formed corner and of a pencil with one base point: the solution

The theorems of the Challenge, under the same names and with the definitions of the Challenge, verbatim.

The theorems on the formed corner (`IgusaCorner`) are proved by the bridge `QppBridge.Igusa` from the theorems of the
Q++ sources of the formed corner, generated in `QppIgusa`: the items `rational`, `pole`, `above` and `everyprime` of
their statement (`modules/igusa/statement/igusa.qpp`), the item `everyprime` (a pole at every such prime) giving the
theorem `alwaysPole`, and the rows of the walls
(`modules/igusa/proof/walls.qpp`). Its definitions are in `QppBridge.Igusa.Defs`.

The theorems on the pencil (`IgusaPencil`) are proved in `QppBridge.Pencil` over Mathlib: the Haar measure of the
classes of `ℤ_p ^ r` (`Measure`), the integrals of a character of the angular component (`Char`, `OneVar`, `Eta`), the
reduction of the pencil to one member (`Space`, `Plane`, `Inner`), the closed forms of one member (`Closed`), the
meromorphic extension (`Ext`) and the order at the candidate pole (`Pole`). Its definitions are in
`QppBridge.Pencil.Defs`.
-/

@[expose] public section

open MeasureTheory MvPolynomial

namespace IgusaCorner

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge: the statements elaborate to the same
-- terms there and here, where the inner product space `ℂ` gives it a second way
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime] {n k0 d δ : ℕ} {h e g t : MvPolynomial (Fin n) ℤ}

/-- The rational form of Igusa's local zeta function of the formed corner: for `0 < re s` and `T = p ^ (-s)`,
`p ^ n (1 - T / p) (1 - T ^ N / p ^ n) (1 - T ^ N_S / p ^ ν_S) Z_0(s)` is the polynomial `cornerNumerator` in `T`. -/
theorem rational (hc : FormedCorner p n k0 d δ h e g t) (s : ℂ) (hs : 0 < s.re) :
    let T : ℂ := (p : ℂ) ^ (-s)
    (p : ℂ) ^ n * (1 - T / p) * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n)
        * (1 - T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) * zeta0 p n (h ^ k0 * (1 + e) + g + t) s
      = cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) T :=
  rational_of_native Qpp.Igusa.thm_igusa_rational hc s hs

/-- `Z_0` extends to a meromorphic function on `ℂ`. -/
theorem continuation (hc : FormedCorner p n k0 d δ h e g t) :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re} :=
  continuation_of_native Qpp.Igusa.thm_igusa_rational hc

/-- For `δ < n` and `ν_S < N_S`, the candidate pole `s_S = -ν_S / N_S` is a pole of every meromorphic extension of
`Z_0` to `ℂ` exactly when `h` has a nonzero zero in `𝔽_p ^ n`. -/
theorem pole (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ < n) (hν : nuS n k0 d < NS k0 d δ)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 ↔
      ∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 :=
  pole_of_native Qpp.Igusa.thm_igusa_rational Qpp.Igusa.thm_igusa_pole hc hδ hν F hF hFZ

/-- For `n < δ`, the candidate pole `s_S = -ν_S / N_S` is a pole of every meromorphic extension of `Z_0` to `ℂ`
exactly when `h` has a nonzero zero in `𝔽_p ^ n`. -/
theorem above (hc : FormedCorner p n k0 d δ h e g t) (hδ : n < δ)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 ↔
      ∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 :=
  above_of_native Qpp.Igusa.thm_igusa_rational Qpp.Igusa.thm_igusa_above hc hδ F hF hFZ

/-- For `δ < n` and `ν_S < N_S`, the candidate pole `s_S = -ν_S / N_S` is a pole of every meromorphic extension of
`Z_0` to `ℂ`, at every prime where the hypotheses hold: `h` has a nonzero zero modulo `p` by the theorem of Chevalley
and Warning. -/
theorem alwaysPole (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ < n) (hν : nuS n k0 d < NS k0 d δ)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 :=
  everyprime_of_native Qpp.Igusa.thm_igusa_rational Qpp.Igusa.thm_igusa_everyprime hc hδ hν F hF hFZ

/-- At the wall `δ = n`, where the candidate poles `-n / N` and `s_S` meet at `-1 / k0`: it is a pole of order two of
every meromorphic extension of `Z_0` to `ℂ` when `h` has a nonzero zero in `𝔽_p ^ n`, and otherwise the order of every
such extension there is at least `-1`. -/
theorem wall (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ = n)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    ((∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0) → meromorphicOrderAt F (-1 / (k0 : ℂ)) = -2) ∧
      ((¬∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0) → -1 ≤ meromorphicOrderAt F (-1 / (k0 : ℂ))) :=
  wall_of_native Qpp.Igusa.thm_igusa_rational Qpp.Walls.lem_walls_ecut Qpp.Walls.lem_walls_scut
    Qpp.Walls.lem_walls_sum hc hδ F hF hFZ

/-- At the wall `s_S = -1`, that is `κ = 1` and `n + ρ = N + d`: `-1` is a pole of order two of every meromorphic
extension of `Z_0` to `ℂ` when some nonzero zero `x` of `h` in `𝔽_p ^ n` has `-g(x)` a `γ`-th power in `𝔽_p`, the
power of zero included, and otherwise the order of every such extension there is at least `-1`. -/
theorem minusOne (hc : FormedCorner p n k0 d δ h e g t) (hκ : kappa k0 d = 1)
    (hn : n + rho k0 d = k0 * δ + d)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    ((∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 ∧ ∃ v : ZMod p, v ^ Nat.gcd k0 d + aeval x g = 0) →
        meromorphicOrderAt F (-1) = -2) ∧
      ((¬∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 ∧ ∃ v : ZMod p, v ^ Nat.gcd k0 d + aeval x g = 0) →
        -1 ≤ meromorphicOrderAt F (-1)) :=
  minusOne_of_native Qpp.Igusa.thm_igusa_rational Qpp.Walls.lem_walls_mcut Qpp.Walls.lem_walls_mpole hc hκ hn
    F hF hFZ

end IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime] {m k : ℕ}

/-- The local zeta function of the homogeneous `f`: `Z_0(s, ω) = p ^ (-3) T ^ (m k) Z_f(ω)(s)` with `T = p ^ (-s)`. -/
theorem pencilHomogeneous (hm : 2 ≤ m) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    let T : ℂ := (p : ℂ) ^ (-s)
    zeta0 p 3 (pencil p m k c) ω s = ((p : ℂ) ^ 3)⁻¹ * T ^ (m * k) * zeta p 3 (pencil p m k c) ω s :=
  zeta_pencil_homogeneous (Nat.le_of_succ_le hm) c ω s

/-- (i), the vanishing: `Z_f(ω) = 0` when `ω ^ (m k) ≠ 1`. -/
theorem pencilVanish (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (hω : ω ^ (m * k) ≠ 1) (s : ℂ) : zeta p 3 (pencil p m k c) ω s = 0 :=
  zeta_pencil_vanish (Nat.le_of_succ_le hm) c ω hω (Nat.mul_ne_zero (Nat.ne_zero_of_lt hm) (Nat.ne_zero_of_lt hk)) s

/-- (i), the reduction to one member: for `ω ^ (m k) = 1`, `0 < re s` and `T = p ^ (-s)`,
`Z_f(ω)(s) = Z_G(ω ^ k)(k s) + M (Z_η(ω)(s) - Z_{v ^ k}(ω)(s))`. -/
theorem pencilReduction (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (hω : ω ^ (m * k) = 1) (s : ℂ) (hs : 0 < s.re) :
    let T : ℂ := (p : ℂ) ^ (-s)
    zeta p 3 (pencil p m k c) ω s = zeta p 3 (member p m) (ω ^ k) (k * s) +
      bigM p m k T * (zeta p 1 (eta p k c) ω s - zeta p 1 (X 0 ^ k) ω s) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.le_of_succ_le hm)).symm⟩
  exact zeta_pencil_reduction n (Nat.ne_zero_of_lt hk) c ω hω hs.le

/-- (i), the zeta function of `v ^ k`: with `U = T ^ k`, it is `(1 - 1/p) / (1 - U / p)` when `ω ^ k = 1`, and `0`
otherwise. -/
theorem vpow (hk : 2 ≤ k) (ω : MulChar (ZMod p) ℂ) (s : ℂ) (hs : 0 < s.re) :
    let U : ℂ := ((p : ℂ) ^ (-s)) ^ k
    (ω ^ k = 1 → zeta p 1 (X 0 ^ k) ω s = (1 - 1 / (p : ℂ)) / (1 - U / p)) ∧
      (ω ^ k ≠ 1 → zeta p 1 (X 0 ^ k) ω s = 0) := by
  intro U
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [zeta_vpow k (Nat.le_of_succ_le hk) ω hs, ite_eq_left h]
  · rw [zeta_vpow k (Nat.le_of_succ_le hk) ω hs, ite_eq_right h]

/-- (i), the zeta function of `η` at a nontrivial character, for the `c_i` distinct modulo `p`:
`Z_η(ω) = p⁻¹ ∑ ω(η(v))`, the sum over the `v` of `𝔽_p` that are not roots of `η`. -/
theorem etaChar (c : Fin k → ℤ_[p]) (hc : Function.Injective fun i => PadicInt.toZMod (c i))
    (ω : MulChar (ZMod p) ℂ) (hω : ω ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    zeta p 1 (eta p k c) ω s = (1 / (p : ℂ)) *
      ∑ v ∈ Finset.univ.filter (fun v : ZMod p => ∏ i, (v + PadicInt.toZMod (c i)) ≠ 0),
        ω (∏ i, (v + PadicInt.toZMod (c i))) := by
  rw [zeta_eta_char c hc ω hω hs.le]
  congr 1
  refine (Finset.sum_filter_of_ne ?_).symm
  intro v _ h hv
  apply h
  rw [hv, mulChar_zero]

/-- (ii), one member: `Z_G(λ) = 0` when `λ ^ m ≠ 1`. -/
theorem memberVanish (hm : 2 ≤ m) (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ m ≠ 1) (s : ℂ) :
    zeta p 3 (member p m) χ s = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.le_of_succ_le hm)).symm⟩
  exact zeta_member_vanish n χ hχ s

/-- (ii), one member at a nontrivial character `λ` with `λ ^ m = 1`: in the variable `U = p ^ (-s)` and with
`Y = U ^ (m - 1) / p ^ 2`, `Z_G(λ) = λ(-1) (1 - 1/p) p⁻¹ (1 + Y U + ⋯ + (Y U) ^ (m - 2)) / (1 - p Y ^ m)`. -/
theorem memberChar (hm : 2 ≤ m) (χ : MulChar (ZMod p) ℂ) (hχ1 : χ ≠ 1) (hχ : χ ^ m = 1) (s : ℂ) (hs : 0 < s.re) :
    let U : ℂ := (p : ℂ) ^ (-s)
    let Y : ℂ := U ^ (m - 1) / (p : ℂ) ^ 2
    zeta p 3 (member p m) χ s = χ (-1) * (1 - 1 / (p : ℂ)) * (1 / (p : ℂ)) *
      (∑ b ∈ Finset.range (m - 1), (Y * U) ^ b) / (1 - p * Y ^ m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.le_of_succ_le hm)).symm⟩
  simp only [Nat.add_sub_cancel]
  exact zeta_member_char n χ hχ1 hχ hs

/-- (ii), one member at the trivial character: in the variable `U = p ^ (-s)` and with `Y = U ^ (m - 1) / p ^ 2`,
`Z_G(1) = (1 - 1/p) ^ 2 (((1 - 1/p)⁻¹ - S_1) / (1 - U ^ m / p) + S_2 / (1 - U / p))`, where
`S_1 = (1 + Y U + ⋯ + (Y U) ^ (m - 1)) / (1 - p Y ^ m)` and `S_2 = (1 + Y + ⋯ + Y ^ (m - 1)) / (1 - p Y ^ m)`. -/
theorem memberOne (hm : 2 ≤ m) (s : ℂ) (hs : 0 < s.re) :
    let U : ℂ := (p : ℂ) ^ (-s)
    let Y : ℂ := U ^ (m - 1) / (p : ℂ) ^ 2
    let S1 : ℂ := (∑ b ∈ Finset.range m, (Y * U) ^ b) / (1 - p * Y ^ m)
    let S2 : ℂ := (∑ b ∈ Finset.range m, Y ^ b) / (1 - p * Y ^ m)
    zeta p 3 (member p m) 1 s =
      (1 - 1 / (p : ℂ)) ^ 2 * (((1 - 1 / (p : ℂ))⁻¹ - S1) / (1 - U ^ m / p) + S2 / (1 - U / p)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.le_of_succ_le hm)).symm⟩
  simp only [Nat.add_sub_cancel]
  exact zeta_member_one n hs

/-- (iii): for distinct `c_i`, `Z_0(s, ω)` extends to a meromorphic function on `ℂ`. -/
theorem pencilContinuation (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (hc : Function.Injective c)
    (ω : MulChar (ZMod p) ℂ) :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      Set.EqOn F (zeta0 p 3 (pencil p m k c) ω) {s | 0 < s.re} :=
  pencil_continuation hm hk c hc ω

/-- (iii), the candidate of the exceptional plane: for distinct `c_i`, `-3 / (m k)` is a pole of every meromorphic
extension of `Z_0(s, ω)` to `ℂ` exactly when `m = 2` and `ω ^ (2 k) = 1`. -/
theorem pencilPole (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (hc : Function.Injective c)
    (ω : MulChar (ZMod p) ℂ) (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p 3 (pencil p m k c) ω) {s | 0 < s.re}) :
    meromorphicOrderAt F (-3 / ((m * k : ℕ) : ℂ)) < 0 ↔ m = 2 ∧ ω ^ (2 * k) = 1 :=
  pencil_pole hm hk c hc ω F hF hFZ

end IgusaPencil
