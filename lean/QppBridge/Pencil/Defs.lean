module

public import QppBridge.Igusa.Defs
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Igusa's zeta function of a pencil with one base point: the definitions

The definitions of the Challenge for the pencil, verbatim: the angular component `ac` of a `p`-adic integer, Igusa's
zeta function `zeta` of a polynomial on `ℤ_p ^ r` with a character, its local version `zeta0` on `(p ℤ_p) ^ r`, one
member `member` of the pencil, the product `pencil` of `k` members, the polynomial `eta` in one variable, and the
factor `bigM`. The bridge proves the theorems of the Challenge about these declarations.
-/

@[expose] public section

open MeasureTheory MvPolynomial

namespace IgusaPencil

open Classical in
/-- The angular component of a `p`-adic integer `x`: for `x ≠ 0`, the residue modulo `p` of the unit `u` with
`x = u * p ^ v(x)`; and `0` for `x = 0`. -/
noncomputable def ac (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ZMod p :=
  if hx : x = 0 then 0 else PadicInt.toZMod (PadicInt.unitCoeff hx : ℤ_[p])

/-- Igusa's zeta function of `g` on `ℤ_p ^ r` with the character `ω` of `(ℤ / p)ˣ`, that is of `ℤ_pˣ` trivial on
`1 + p ℤ_p`: `Z_g(ω)(s) = ∫_{ℤ_p ^ r} ω(ac g(x)) |g(x)|_p ^ s dx`, for the Haar measure of `ℤ_p ^ r` of mass one and
`0 < re s`. The zeros of `g` contribute nothing, as `ω 0 = 0`. -/
noncomputable def zeta (p : ℕ) [Fact p.Prime] (r : ℕ) (g : MvPolynomial (Fin r) ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (s : ℂ) : ℂ :=
  ∫ x, ω (ac p (eval x g)) * ((‖eval x g‖ : ℝ) : ℂ) ^ s ∂IgusaCorner.haar p r

/-- Igusa's local zeta function of `g` at the origin with the character `ω`, the same integral over the points of
`ℤ_p ^ r` whose coordinates are all divisible by `p`. -/
noncomputable def zeta0 (p : ℕ) [Fact p.Prime] (r : ℕ) (g : MvPolynomial (Fin r) ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (s : ℂ) : ℂ :=
  ∫ x in {x : Fin r → ℤ_[p] | ∀ i, ‖x i‖ < 1}, ω (ac p (eval x g)) * ((‖eval x g‖ : ℝ) : ℂ) ^ s
    ∂IgusaCorner.haar p r

/-- One member of the pencil, `G = y ^ (m - 1) z - x ^ m`, in the variables `x = X 0`, `y = X 1` and `z = X 2`. -/
noncomputable def member (p : ℕ) [Fact p.Prime] (m : ℕ) : MvPolynomial (Fin 3) ℤ_[p] :=
  X 1 ^ (m - 1) * X 2 - X 0 ^ m

/-- The product of `k` members of the pencil, `f = ∏_i (G + c_i y ^ m)`, homogeneous of degree `m k`. -/
noncomputable def pencil (p : ℕ) [Fact p.Prime] (m k : ℕ) (c : Fin k → ℤ_[p]) : MvPolynomial (Fin 3) ℤ_[p] :=
  ∏ i, (member p m + C (c i) * X 1 ^ m)

/-- The polynomial `η(v) = ∏_i (v + c_i)` in one variable `v = X 0`. -/
noncomputable def eta (p : ℕ) [Fact p.Prime] (k : ℕ) (c : Fin k → ℤ_[p]) : MvPolynomial (Fin 1) ℤ_[p] :=
  ∏ i, (X 0 + C (c i))

/-- `M = (1 - 1 / p) (1 + X + ⋯ + X ^ (m - 1)) / (1 - p X ^ m)` with `X = T ^ (m k) / p ^ 3`. -/
noncomputable def bigM (p m k : ℕ) (T : ℂ) : ℂ :=
  (1 - 1 / (p : ℂ)) * (∑ b ∈ Finset.range m, (T ^ (m * k) / (p : ℂ) ^ 3) ^ b) /
    (1 - p * (T ^ (m * k) / (p : ℂ) ^ 3) ^ m)

end IgusaPencil
