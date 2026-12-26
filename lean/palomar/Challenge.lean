module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Igusa's local zeta functions of the formed corner and of a pencil with one base point

The Challenge states theorems of the article on Igusa's local zeta functions of two families of germs, each family in
a namespace of its own and after a docstring of its own: the formed corner (`IgusaCorner`; Theorem 5.2 (i) and (iii),
Corollary 5.4, Theorem 5.10 (iii)) and the product of members of a pencil of plane curves with one base point, with a
character (`IgusaPencil`; Theorem 5.28 (i) to (iii)).

## The formed corner

Let `p` be a prime and `f = h ^ k0 * (1 + e) + g + t` a polynomial in `n ≥ 2` variables with integer coefficients,
where `h` is a form of degree `δ ≥ 1`, `g` a form of degree `k0 * δ + d` with `k0 ≥ 2` and `d ≥ 1`, `e` has no
constant term and every monomial of `t` has degree at least `k0 * δ + d + 1`. Igusa's local zeta function of `f` at
the origin is `Z_0(s) = ∫_{(p ℤ_p)^n} |f(x)|_p ^ s dx`, for the Haar measure of `ℤ_p ^ n` of total mass one and
`0 < re s`.

With `γ = gcd k0 d`, `κ = k0 / γ`, `ρ = d / γ`, `N = k0 * δ`, `N_S = κ * (N + d)` and `ν_S = n * κ + ρ`, assume that
`p` does not divide `γ`, that the projective hypersurface `Σ = {h = 0}` is smooth at its points over `𝔽_p`, and that
`{g = 0}` meets it transversally at the points over `𝔽_p` of `Z = Σ ∩ {g = 0}` (`FormedCorner`). Then, with
`T = p ^ (-s)` (`rational`),

  `p ^ n * (1 - T / p) * (1 - T ^ N / p ^ n) * (1 - T ^ N_S / p ^ ν_S) * Z_0(s) = cornerNumerator T`,

a polynomial in `T` whose coefficients are read on three numbers of points over `𝔽_p`: `S1` (the zeros of `h` in
`𝔽_p ^ n`), `C1` (the common zeros of `h` and `g`) and `U1` (the triples of a zero `x` of `h` and two units `v`, `w`
with `g(x) + v ^ γ + w = 0`). So `Z_0` is a rational function of `T` and extends to a meromorphic function on `ℂ`
(`continuation`). For any such extension `F` (its order at a point does not depend on the choice of `F`, by the
identity theorem):
- `pole`, `above`: for `δ < n` with `ν_S < N_S`, and for `n < δ`, the candidate pole `s_S = -ν_S / N_S` is a pole of
  `F` exactly when `h` has a nonzero zero modulo `p`;
- `alwaysPole`: for `δ < n` with `ν_S < N_S` it is a pole at every such prime, as `h` then has a nonzero zero
  modulo `p` by the theorem of Chevalley and Warning;
- `wall`: for `δ = n`, `-1 / k0` is a pole of order two of `F` exactly when `h` has a nonzero zero modulo `p`, and
  otherwise the order of `F` there is at least `-1`;
- `minusOne`: when `κ = 1` and `n + ρ = N + d`, so that `s_S = -1`, `-1` is a pole of order two exactly when some
  nonzero zero `x` of `h` modulo `p` has `-g(x)` a `γ`-th power in `𝔽_p`, and otherwise the order there is at least
  `-1`.

Why these theorems: the monodromy conjecture asks that every pole of `Z_0` give an eigenvalue of the monodromy; a
resolution gives a list of candidate poles, many of which are not poles, and the work on a family is to decide which
candidates are poles and of which order. For `n ≥ 3` with `δ ≥ 2`, and for `n = 2` with `δ ≥ 3`, when `Σ` is smooth
the form `h` is not a monomial in any linear coordinates; in every system of coordinates at the origin, the face of
weight one of the Newton polyhedron of `f` carries its initial form, the power `k0 ≥ 2` of such a form, which is
singular on the torus, so `f` is degenerate for its Newton polyhedron and the formula of Denef and Hoornaert for
non-degenerate polynomials does not apply. The cases `δ = 1`, where `f` is semiquasihomogeneous (Zúñiga-Galindo), and
`n = 2`, plane curves (Loeser), are classical, and the theorems include them. The tangent cone `h ^ k0` is not
reduced, where those of the superisolated and of the Lê-Yomdin singularities, two families on which the monodromy
conjecture has been studied, are. Denef's formula reads `Z_0` on an embedded resolution at almost all primes; the
theorems hold at every prime at which the hypotheses hold at the points over `𝔽_p`, give the numerator of `Z_0` on
three numbers of points over `𝔽_p`, and decide the candidate `s_S` of the corner and the two walls where it meets
another candidate, where the pole has order two.

The theorems are stated with `sorry`, as a Palomar Challenge asks: building this module warns `declaration uses sorry`
once per theorem, by design.
-/

@[expose] public section

open MeasureTheory MvPolynomial

namespace IgusaCorner

/-- The Borel sigma-algebra of the `p`-adic integers, the sigma-algebra generated by their open sets. -/
noncomputable instance instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] : MeasurableSpace ℤ_[p] :=
  borel ℤ_[p]

instance instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] : BorelSpace ℤ_[p] :=
  { measurable_eq := rfl }

/-- The Haar measure of `ℤ_p ^ n` of total mass one: the product of the additive Haar measures of `ℤ_p` normalized
by the measure one of `ℤ_p` itself. -/
noncomputable def haar (p : ℕ) [Fact p.Prime] (n : ℕ) : Measure (Fin n → ℤ_[p]) :=
  Measure.pi fun _ => Measure.addHaarMeasure ⊤

/-- Igusa's local zeta function of `f` at the origin, `Z_0(s) = ∫_{(p ℤ_p)^n} |f(x)|_p ^ s dx`, for `0 < re s`: the
integral of the complex power `s` of the `p`-adic absolute value of `f` over the points of `ℤ_p ^ n` whose
coordinates are all divisible by `p`. -/
noncomputable def zeta0 (p : ℕ) [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin n) ℤ) (s : ℂ) : ℂ :=
  ∫ x in {x : Fin n → ℤ_[p] | ∀ i, ‖x i‖ < 1}, ((‖aeval x f‖ : ℝ) : ℂ) ^ s ∂haar p n

/-- `κ = k0 / gcd k0 d`. -/
def kappa (k0 d : ℕ) : ℕ := k0 / Nat.gcd k0 d

/-- `ρ = d / gcd k0 d`. -/
def rho (k0 d : ℕ) : ℕ := d / Nat.gcd k0 d

/-- The multiplicity `N_S = κ * (k0 * δ + d)` of the corner. -/
def NS (k0 d δ : ℕ) : ℕ := kappa k0 d * (k0 * δ + d)

/-- The log discrepancy `ν_S = n * κ + ρ` of the corner. -/
def nuS (n k0 d : ℕ) : ℕ := n * kappa k0 d + rho k0 d

/-- The setting of the formed corner at the prime `p`: `n ≥ 2`, `k0 ≥ 2`, `d ≥ 1`, `δ ≥ 1`; `h` a form of degree `δ`
and `g` a form of degree `k0 * δ + d`; `e` without constant term; every monomial of `t` of degree at least
`k0 * δ + d + 1`; `p` prime to `gcd k0 d`; at every nonzero zero `x` of `h` in `𝔽_p ^ n` some partial derivative of
`h` is nonzero, so that `{h = 0}` is smooth at its points over `𝔽_p`; and at every nonzero common zero `x` of `h` and
`g` in `𝔽_p ^ n` some `2 × 2` minor of the gradients of `h` and `g` is nonzero, so that `{g = 0}` meets `{h = 0}`
transversally there. -/
structure FormedCorner (p n k0 d δ : ℕ) (h e g t : MvPolynomial (Fin n) ℤ) : Prop where
  two_le_n : 2 ≤ n
  two_le_k0 : 2 ≤ k0
  one_le_d : 1 ≤ d
  one_le_delta : 1 ≤ δ
  h_homogeneous : h.IsHomogeneous δ
  g_homogeneous : g.IsHomogeneous (k0 * δ + d)
  e_constantCoeff : constantCoeff e = 0
  t_order : ∀ m ∈ t.support, k0 * δ + d + 1 ≤ Finsupp.degree m
  coprime : Nat.Coprime (Nat.gcd k0 d) p
  smooth : ∀ x : Fin n → ZMod p, x ≠ 0 → aeval x h = 0 → ∃ i, aeval x (pderiv i h) ≠ 0
  transversal : ∀ x : Fin n → ZMod p, x ≠ 0 → aeval x h = 0 → aeval x g = 0 →
    ∃ i j, aeval x (pderiv i h * pderiv j g - pderiv j h * pderiv i g) ≠ 0

/-- `S1`: the number of zeros of `h` in `𝔽_p ^ n`, the origin included. -/
noncomputable def S1 (p n : ℕ) (h : MvPolynomial (Fin n) ℤ) : ℕ :=
  Nat.card {x : Fin n → ZMod p // aeval x h = 0}

/-- `C1`: the number of common zeros of `h` and `g` in `𝔽_p ^ n`, the origin included. -/
noncomputable def C1 (p n : ℕ) (h g : MvPolynomial (Fin n) ℤ) : ℕ :=
  Nat.card {x : Fin n → ZMod p // aeval x h = 0 ∧ aeval x g = 0}

/-- `U1`: the number of triples `(x, v, w)` of a zero `x` of `h` in `𝔽_p ^ n` and two units `v`, `w` of `𝔽_p` with
`g(x) + v ^ γ + w = 0`, where `γ = gcd k0 d`. -/
noncomputable def U1 (p n k0 d : ℕ) (h g : MvPolynomial (Fin n) ℤ) : ℕ :=
  Nat.card {y : (Fin n → ZMod p) × (ZMod p)ˣ × (ZMod p)ˣ //
    aeval y.1 h = 0 ∧ aeval y.1 g + (y.2.1 : ZMod p) ^ Nat.gcd k0 d + (y.2.2 : ZMod p) = 0}

/-- `P1(T) = ∑_{b=1}^{ρ} T ^ (N * a(b) + k0 * b) / p ^ (n * a(b) + b)` with `a(b) = ⌊κ b / ρ⌋ + 1` and `N = k0 * δ`. -/
noncomputable def P1 (p n k0 d δ : ℕ) (T : ℂ) : ℂ :=
  ∑ b ∈ Finset.Icc 1 (rho k0 d),
    T ^ (k0 * δ * (kappa k0 d * b / rho k0 d + 1) + k0 * b) /
      (p : ℂ) ^ (n * (kappa k0 d * b / rho k0 d + 1) + b)

/-- `P2(T) = ∑_{a=1}^{κ} T ^ ((N + d) * a) / p ^ (n * a + b(a))` with `b(a) = ⌊ρ a / κ⌋ + 1` and `N = k0 * δ`. -/
noncomputable def P2 (p n k0 d δ : ℕ) (T : ℂ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 (kappa k0 d),
    T ^ ((k0 * δ + d) * a) / (p : ℂ) ^ (n * a + (rho k0 d * a / kappa k0 d + 1))

/-- The numerator of `Z_0` at the formed corner, `L - R`, a polynomial in `T` and `1 / p` whose coefficients are read
on the counts `S1`, `C1` and `U1`; with `x_T = 1 - T`, `x_c = 1 - T / p`, `X_E = T ^ N / p ^ n`, `x_E = 1 - X_E`,
`X_S = T ^ N_S / p ^ ν_S`, `x_S = 1 - X_S`:
`L = T ^ N x_S x_c + (p - 1) S1 P1 x_c + S1 (p P2 + (p - 1) X_S) x_E x_c + U1 X_S x_T x_E + p x_T P2 x_E` and
`R = S1 X_E x_S x_c + (p - 1) P1 x_c + (p P2 + (p - 1) X_S) x_E x_c + (p - 1) S1 X_S x_T x_E + p C1 x_T P2 x_E`. -/
noncomputable def cornerNumerator (p n k0 d δ S1 C1 U1 : ℕ) (T : ℂ) : ℂ :=
  let q : ℂ := p
  let XE : ℂ := T ^ (k0 * δ) / q ^ n
  let XS : ℂ := T ^ NS k0 d δ / q ^ nuS n k0 d
  let xT : ℂ := 1 - T
  let xc : ℂ := 1 - T / q
  let xE : ℂ := 1 - XE
  let xS : ℂ := 1 - XS
  let P1T := P1 p n k0 d δ T
  let P2T := P2 p n k0 d δ T
  (T ^ (k0 * δ) * xS * xc + (q - 1) * S1 * P1T * xc + S1 * (q * P2T + (q - 1) * XS) * xE * xc
      + U1 * XS * xT * xE + q * xT * P2T * xE)
    - (S1 * XE * xS * xc + (q - 1) * P1T * xc + (q * P2T + (q - 1) * XS) * xE * xc
      + (q - 1) * S1 * XS * xT * xE + q * C1 * xT * P2T * xE)

variable {p : ℕ} [Fact p.Prime] {n k0 d δ : ℕ} {h e g t : MvPolynomial (Fin n) ℤ}

/-- The rational form of Igusa's local zeta function of the formed corner: for `0 < re s` and `T = p ^ (-s)`,
`p ^ n (1 - T / p) (1 - T ^ N / p ^ n) (1 - T ^ N_S / p ^ ν_S) Z_0(s)` is the polynomial `cornerNumerator` in `T`. -/
theorem rational (hc : FormedCorner p n k0 d δ h e g t) (s : ℂ) (hs : 0 < s.re) :
    let T : ℂ := (p : ℂ) ^ (-s)
    (p : ℂ) ^ n * (1 - T / p) * (1 - T ^ (k0 * δ) / (p : ℂ) ^ n)
        * (1 - T ^ NS k0 d δ / (p : ℂ) ^ nuS n k0 d) * zeta0 p n (h ^ k0 * (1 + e) + g + t) s
      = cornerNumerator p n k0 d δ (S1 p n h) (C1 p n h g) (U1 p n k0 d h g) T := sorry

/-- `Z_0` extends to a meromorphic function on `ℂ`. -/
theorem continuation (hc : FormedCorner p n k0 d δ h e g t) :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re} := sorry

/-- For `δ < n` and `ν_S < N_S`, the candidate pole `s_S = -ν_S / N_S` is a pole of every meromorphic extension of
`Z_0` to `ℂ` exactly when `h` has a nonzero zero in `𝔽_p ^ n`. -/
theorem pole (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ < n) (hν : nuS n k0 d < NS k0 d δ)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 ↔
      ∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 := sorry

/-- For `n < δ`, the candidate pole `s_S = -ν_S / N_S` is a pole of every meromorphic extension of `Z_0` to `ℂ`
exactly when `h` has a nonzero zero in `𝔽_p ^ n`. -/
theorem above (hc : FormedCorner p n k0 d δ h e g t) (hδ : n < δ)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 ↔
      ∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0 := sorry

/-- For `δ < n` and `ν_S < N_S`, the candidate pole `s_S = -ν_S / N_S` is a pole of every meromorphic extension of
`Z_0` to `ℂ`, at every prime where the hypotheses hold. -/
theorem alwaysPole (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ < n) (hν : nuS n k0 d < NS k0 d δ)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    meromorphicOrderAt F (-((nuS n k0 d : ℂ) / (NS k0 d δ : ℂ))) < 0 := sorry

/-- At the wall `δ = n`, where the candidate poles `-n / N` and `s_S` meet at `-1 / k0`: it is a pole of order two of
every meromorphic extension of `Z_0` to `ℂ` when `h` has a nonzero zero in `𝔽_p ^ n`, and otherwise the order of every
such extension there is at least `-1`. -/
theorem wall (hc : FormedCorner p n k0 d δ h e g t) (hδ : δ = n)
    (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p n (h ^ k0 * (1 + e) + g + t)) {s | 0 < s.re}) :
    ((∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0) → meromorphicOrderAt F (-1 / (k0 : ℂ)) = -2) ∧
      ((¬∃ x : Fin n → ZMod p, x ≠ 0 ∧ aeval x h = 0) → -1 ≤ meromorphicOrderAt F (-1 / (k0 : ℂ))) := sorry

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
        -1 ≤ meromorphicOrderAt F (-1)) := sorry

end IgusaCorner

/-!
## A pencil with one base point: Igusa's zeta functions with a character

Let `m ≥ 2` and `k ≥ 2`, `G = y ^ (m - 1) z - x ^ m` (`member`) and `f = ∏_{i=1}^k (G + c_i y ^ m)` (`pencil`), of
degree `m k`, with `c_i` in `ℤ_p`. For a character `ω` of `ℤ_pˣ` trivial on `1 + p ℤ_p`, that is a multiplicative
character of `ℤ / p`, and a polynomial `g` in `r` variables over `ℤ_p`, `Z_g(ω)(s) = ∫_{ℤ_p ^ r} ω(ac g) |g| ^ s`
(`zeta`), and `Z_0(s, ω)` is the same integral over `(p ℤ_p) ^ r` (`zeta0`). With `T = p ^ (-s)`, `U = T ^ k`,
`X = T ^ (m k) / p ^ 3`, `Y = U ^ (m - 1) / p ^ 2`, `η(v) = ∏_i (v + c_i)` (`eta`) and
`M = (1 - 1/p) (1 + X + ⋯ + X ^ (m - 1)) / (1 - p X ^ m)` (`bigM`):
- `pencilHomogeneous`: `Z_0(s, ω) = p ^ (-3) T ^ (m k) Z_f(ω)(s)`;
- `pencilVanish`, `pencilReduction` (the reduction to one member): `Z_f(ω) = 0` when `ω ^ (m k) ≠ 1`, and otherwise,
  with `λ = ω ^ k`, `Z_f(ω)(s) = Z_G(λ)(k s) + M (Z_η(ω)(s) - Z_{v ^ k}(ω)(s))`;
- `vpow`: `Z_{v ^ k}(ω) = (1 - 1/p) / (1 - U / p)` when `λ = 1`, and `0` otherwise;
- `etaChar`: for `ω ≠ 1` and the `c_i` distinct modulo `p`, `Z_η(ω) = p⁻¹ ∑ ω(η(v))` over the `v` of `𝔽_p` that are
  not roots of `η`;
- `memberVanish`, `memberChar`, `memberOne` (one member, in its own variable `U = p ^ (-s)`): `Z_G(λ) = 0` when
  `λ ^ m ≠ 1`; for `λ ≠ 1` and `λ ^ m = 1`,
  `Z_G(λ) = λ(-1) (1 - 1/p) p⁻¹ (1 + Y U + ⋯ + (Y U) ^ (m - 2)) / (1 - p Y ^ m)`; and
  `Z_G(1) = (1 - 1/p) ^ 2 (((1 - 1/p)⁻¹ - S_1) / (1 - U ^ m / p) + S_2 / (1 - U / p))`, with `S_1` and `S_2` the
  sums of `(Y U) ^ b` and of `Y ^ b` over `b < m`, divided by `1 - p Y ^ m`;
- `pencilContinuation`, `pencilPole` (the candidate of the exceptional plane): for distinct `c_i`, `Z_0(s, ω)` extends
  to a meromorphic function on `ℂ`, and `-3 / (m k)` is a pole of every such extension exactly when `m = 2` and
  `ω ^ (2 k) = 1`.

Why these theorems: the exceptional plane of the blowing-up of the origin gives the candidate pole `-3 / (m k)`. The
curve `f = 0` of the projective plane is the union of `k` rational curves through `[0 : 0 : 1]`, smooth for `m = 2`
and unibranch there for `m ≥ 3`, any two of which meet only at that point. In these coordinates `f` is degenerate for
its Newton polyhedron: its edge from `x ^ (m k)` to `(y ^ (m - 1) z) ^ k` carries `G ^ k`, which is singular on the
torus. For `k ≥ 3` the monodromy conjecture for these zeta functions with a character holds at almost all primes
(Rodrigues and Veys); the theorems give the zeta functions at every prime at which the `c_i` are `p`-integral and for
every such character, through that of one member and the zeta function of a polynomial in one variable, and decide
the candidate: it is a pole exactly for the conics, `m = 2`, and the characters with `ω ^ (2 k) = 1`.

The theorems are stated with `sorry`, as a Palomar Challenge asks.
-/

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

variable {p : ℕ} [Fact p.Prime] {m k : ℕ}

/-- The local zeta function of the homogeneous `f`: `Z_0(s, ω) = p ^ (-3) T ^ (m k) Z_f(ω)(s)` with `T = p ^ (-s)`. -/
theorem pencilHomogeneous (hm : 2 ≤ m) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    let T : ℂ := (p : ℂ) ^ (-s)
    zeta0 p 3 (pencil p m k c) ω s = ((p : ℂ) ^ 3)⁻¹ * T ^ (m * k) * zeta p 3 (pencil p m k c) ω s := sorry

/-- (i), the vanishing: `Z_f(ω) = 0` when `ω ^ (m k) ≠ 1`. -/
theorem pencilVanish (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (hω : ω ^ (m * k) ≠ 1) (s : ℂ) : zeta p 3 (pencil p m k c) ω s = 0 := sorry

/-- (i), the reduction to one member: for `ω ^ (m k) = 1`, `0 < re s` and `T = p ^ (-s)`,
`Z_f(ω)(s) = Z_G(ω ^ k)(k s) + M (Z_η(ω)(s) - Z_{v ^ k}(ω)(s))`. -/
theorem pencilReduction (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (hω : ω ^ (m * k) = 1) (s : ℂ) (hs : 0 < s.re) :
    let T : ℂ := (p : ℂ) ^ (-s)
    zeta p 3 (pencil p m k c) ω s = zeta p 3 (member p m) (ω ^ k) (k * s) +
      bigM p m k T * (zeta p 1 (eta p k c) ω s - zeta p 1 (X 0 ^ k) ω s) := sorry

/-- (i), the zeta function of `v ^ k`: with `U = T ^ k`, it is `(1 - 1/p) / (1 - U / p)` when `ω ^ k = 1`, and `0`
otherwise. -/
theorem vpow (hk : 2 ≤ k) (ω : MulChar (ZMod p) ℂ) (s : ℂ) (hs : 0 < s.re) :
    let U : ℂ := ((p : ℂ) ^ (-s)) ^ k
    (ω ^ k = 1 → zeta p 1 (X 0 ^ k) ω s = (1 - 1 / (p : ℂ)) / (1 - U / p)) ∧
      (ω ^ k ≠ 1 → zeta p 1 (X 0 ^ k) ω s = 0) := sorry

/-- (i), the zeta function of `η` at a nontrivial character, for the `c_i` distinct modulo `p`:
`Z_η(ω) = p⁻¹ ∑ ω(η(v))`, the sum over the `v` of `𝔽_p` that are not roots of `η`. -/
theorem etaChar (c : Fin k → ℤ_[p]) (hc : Function.Injective fun i => PadicInt.toZMod (c i))
    (ω : MulChar (ZMod p) ℂ) (hω : ω ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    zeta p 1 (eta p k c) ω s = (1 / (p : ℂ)) *
      ∑ v ∈ Finset.univ.filter (fun v : ZMod p => ∏ i, (v + PadicInt.toZMod (c i)) ≠ 0),
        ω (∏ i, (v + PadicInt.toZMod (c i))) := sorry

/-- (ii), one member: `Z_G(λ) = 0` when `λ ^ m ≠ 1`. -/
theorem memberVanish (hm : 2 ≤ m) (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ m ≠ 1) (s : ℂ) :
    zeta p 3 (member p m) χ s = 0 := sorry

/-- (ii), one member at a nontrivial character `λ` with `λ ^ m = 1`: in the variable `U = p ^ (-s)` and with
`Y = U ^ (m - 1) / p ^ 2`, `Z_G(λ) = λ(-1) (1 - 1/p) p⁻¹ (1 + Y U + ⋯ + (Y U) ^ (m - 2)) / (1 - p Y ^ m)`. -/
theorem memberChar (hm : 2 ≤ m) (χ : MulChar (ZMod p) ℂ) (hχ1 : χ ≠ 1) (hχ : χ ^ m = 1) (s : ℂ) (hs : 0 < s.re) :
    let U : ℂ := (p : ℂ) ^ (-s)
    let Y : ℂ := U ^ (m - 1) / (p : ℂ) ^ 2
    zeta p 3 (member p m) χ s = χ (-1) * (1 - 1 / (p : ℂ)) * (1 / (p : ℂ)) *
      (∑ b ∈ Finset.range (m - 1), (Y * U) ^ b) / (1 - p * Y ^ m) := sorry

/-- (ii), one member at the trivial character: in the variable `U = p ^ (-s)` and with `Y = U ^ (m - 1) / p ^ 2`,
`Z_G(1) = (1 - 1/p) ^ 2 (((1 - 1/p)⁻¹ - S_1) / (1 - U ^ m / p) + S_2 / (1 - U / p))`, where
`S_1 = (1 + Y U + ⋯ + (Y U) ^ (m - 1)) / (1 - p Y ^ m)` and `S_2 = (1 + Y + ⋯ + Y ^ (m - 1)) / (1 - p Y ^ m)`. -/
theorem memberOne (hm : 2 ≤ m) (s : ℂ) (hs : 0 < s.re) :
    let U : ℂ := (p : ℂ) ^ (-s)
    let Y : ℂ := U ^ (m - 1) / (p : ℂ) ^ 2
    let S1 : ℂ := (∑ b ∈ Finset.range m, (Y * U) ^ b) / (1 - p * Y ^ m)
    let S2 : ℂ := (∑ b ∈ Finset.range m, Y ^ b) / (1 - p * Y ^ m)
    zeta p 3 (member p m) 1 s =
      (1 - 1 / (p : ℂ)) ^ 2 * (((1 - 1 / (p : ℂ))⁻¹ - S1) / (1 - U ^ m / p) + S2 / (1 - U / p)) := sorry

/-- (iii): for distinct `c_i`, `Z_0(s, ω)` extends to a meromorphic function on `ℂ`. -/
theorem pencilContinuation (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (hc : Function.Injective c)
    (ω : MulChar (ZMod p) ℂ) :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      Set.EqOn F (zeta0 p 3 (pencil p m k c) ω) {s | 0 < s.re} := sorry

/-- (iii), the candidate of the exceptional plane: for distinct `c_i`, `-3 / (m k)` is a pole of every meromorphic
extension of `Z_0(s, ω)` to `ℂ` exactly when `m = 2` and `ω ^ (2 k) = 1`. -/
theorem pencilPole (hm : 2 ≤ m) (hk : 2 ≤ k) (c : Fin k → ℤ_[p]) (hc : Function.Injective c)
    (ω : MulChar (ZMod p) ℂ) (F : ℂ → ℂ) (hF : MeromorphicOn F Set.univ)
    (hFZ : Set.EqOn F (zeta0 p 3 (pencil p m k c) ω) {s | 0 < s.re}) :
    meromorphicOrderAt F (-3 / ((m * k : ℕ) : ℂ)) < 0 ↔ m = 2 ∧ ω ^ (2 * k) = 1 := sorry

end IgusaPencil
