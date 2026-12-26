module

public import QppBridge.Pencil.Closed
public import QppBridge.Igusa.Orders

/-!
# The continuation of `Z_0` for the pencil

On `0 < re s`, `Z_0 = p ^ (-3) T ^ (m k) Z_f`, and for `ω ^ (m k) = 1`, with `λ = ω ^ k`,
`Z_f = Z_G(λ)(k s) + M (Z_η(ω) - Z_{v ^ k}(ω))`, where `Z_G(λ)` is the closed form of (ii) in `U = T ^ k`,
`Z_{v ^ k}(ω)` is `(1 - 1/p) / (1 - U / p)` for `λ = 1` and `0` otherwise, and `Z_η(ω) = A + B I(ω, s)` with `A`, `B`
entire. The right side `ext` is a rational function of `T = p ^ (-s)` and of `A`, `B`, so meromorphic on `ℂ`.
-/

@[expose] public section

open MeasureTheory MvPolynomial IgusaCorner

namespace IgusaPencil

-- `ℂ` is a normed space over itself as a normed field, as in the Challenge
attribute [local instance high] NormedField.toNormedSpace

variable {p : ℕ} [Fact p.Prime]

open Classical in
/-- The closed form of (ii) in the variable `U`. -/
noncomputable def gForm (p n : ℕ) (χ : MulChar (ZMod p) ℂ) (U : ℂ) : ℂ :=
  if χ ^ (n + 1) = 1 then (if χ = 1 then gOne p n U else gChar p n χ U) else 0

open Classical in
/-- `I(ω, s)` in the variable `T`. -/
noncomputable def iForm (p : ℕ) (ω : MulChar (ZMod p) ℂ) (T : ℂ) : ℂ :=
  if ω = 1 then (1 - 1 / (p : ℂ)) / (1 - T / p) else 0

open Classical in
/-- `Z_{v ^ k}(ω)` in the variable `U = T ^ k`, with `λ = ω ^ k`. -/
noncomputable def vForm (p : ℕ) (χ : MulChar (ZMod p) ℂ) (U : ℂ) : ℂ :=
  if χ = 1 then (1 - 1 / (p : ℂ)) / (1 - U / p) else 0

theorem zeta_member_gChar (n : ℕ) (χ : MulChar (ZMod p) ℂ) (hχ1 : χ ≠ 1) (hχ : χ ^ (n + 1) = 1) {s : ℂ}
    (hs : 0 < s.re) : zeta p 3 (member p (n + 1)) χ s = gChar p n χ ((p : ℂ) ^ (-s)) :=
  zeta_member_char n χ hχ1 hχ hs

theorem zeta_member_vanish (n : ℕ) (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ (n + 1) ≠ 1) (s : ℂ) :
    zeta p 3 (member p (n + 1)) χ s = 0 :=
  zeta_eq_zero_of_homogeneous (Nat.succ_ne_zero n) _ (fun t x => eval_member_smul (by omega) t x) χ hχ s

theorem zeta_member_form (n : ℕ) (χ : MulChar (ZMod p) ℂ) {s : ℂ} (hs : 0 < s.re) :
    zeta p 3 (member p (n + 1)) χ s = gForm p n χ ((p : ℂ) ^ (-s)) := by
  unfold gForm
  split_ifs with h1 h2
  · subst h2; exact zeta_member_one n hs
  · exact zeta_member_gChar n χ h2 h1 hs
  · exact zeta_member_vanish n χ h1 s

theorem zeta_pencil_vanish {m k : ℕ} (hm : 1 ≤ m) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (hω : ω ^ (m * k) ≠ 1) (hmk : m * k ≠ 0) (s : ℂ) : zeta p 3 (pencil p m k c) ω s = 0 :=
  zeta_eq_zero_of_homogeneous hmk _ (fun t x => eval_pencil_smul hm c t x) ω hω s

theorem zeta_pencil_homogeneous {m k : ℕ} (hm : 1 ≤ m) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    zeta0 p 3 (pencil p m k c) ω s =
      ((p : ℂ) ^ 3)⁻¹ * ((p : ℂ) ^ (-s)) ^ (m * k) * zeta p 3 (pencil p m k c) ω s :=
  zeta0_eq_of_homogeneous _ (fun t x => eval_pencil_smul hm c t x) ω s

theorem zeta_vpow_eq_integral (k : ℕ) (ω : MulChar (ZMod p) ℂ) (s : ℂ) :
    zeta p 1 (X 0 ^ k) ω s = ∫ v, qc ω s (v ^ k) ∂haar1 p := by
  rw [zeta_one_eq]; simp only [map_pow, eval_X]

/-- (i): `Z_f(ω)(s) = Z_G(ω ^ k)(k s) + M (Z_η(ω)(s) - Z_{v ^ k}(ω)(s))` for `ω ^ (m k) = 1`. -/
theorem zeta_pencil_reduction (n : ℕ) {k : ℕ} (hk : k ≠ 0) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ)
    (hω : ω ^ ((n + 1) * k) = 1) {s : ℂ} (hs : 0 ≤ s.re) :
    zeta p 3 (pencil p (n + 1) k c) ω s = zeta p 3 (member p (n + 1)) (ω ^ k) ((k : ℂ) * s) +
      bigM p (n + 1) k ((p : ℂ) ^ (-s)) * (zeta p 1 (eta p k c) ω s - zeta p 1 (X 0 ^ k) ω s) := by
  rw [← sub_eq_iff_eq_add', zeta_pencil_sub n hk c ω hω hs, plane_eq_bigM n k hs, zeta_eta_eq,
    zeta_vpow_eq_integral]

theorem re_nat_mul_pos {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : k ≠ 0) : 0 < ((k : ℂ) * s).re := by
  rw [show ((k : ℂ) * s).re = k * s.re by simp]
  exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hs

/-- The meromorphic extension, for `A`, `B` with `Z_η(ω) = A + B I(ω, s)`. -/
noncomputable def ext (p n k : ℕ) (ω : MulChar (ZMod p) ℂ) (A B : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((p : ℂ) ^ 3)⁻¹ * expS p s ^ ((n + 1) * k) *
    (gForm p n (ω ^ k) (expS p s ^ k) + bigM p (n + 1) k (expS p s) *
      (A s + B s * iForm p ω (expS p s) - vForm p (ω ^ k) (expS p s ^ k)))

open Classical in
/-- The extension, `0` when `ω ^ (m k) ≠ 1`. -/
noncomputable def extZ (p n k : ℕ) (ω : MulChar (ZMod p) ℂ) (A B : ℂ → ℂ) : ℂ → ℂ :=
  if ω ^ ((n + 1) * k) = 1 then ext p n k ω A B else fun _ => 0

theorem eqOn_extZ (n : ℕ) {k : ℕ} (hk : k ≠ 0) (c : Fin k → ℤ_[p]) (ω : MulChar (ZMod p) ℂ) {A B : ℂ → ℂ}
    (hAB : ∀ s : ℂ, 0 ≤ s.re → zeta p 1 (eta p k c) ω s = A s + B s * intQc ω s) :
    Set.EqOn (zeta0 p 3 (pencil p (n + 1) k c) ω) (extZ p n k ω A B) {s | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  rw [zeta_pencil_homogeneous (by omega) c ω s, extZ]
  split_ifs with hω
  · rw [zeta_pencil_reduction n hk c ω hω hs'.le, zeta_member_form n _ (re_nat_mul_pos hs' hk), hAB s hs'.le,
      intQc_eq ω hs'.le, zeta_vpow k (by omega) ω hs', cpow_neg_nat_mul, ext, expS]
    rfl
  · rw [zeta_pencil_vanish (by omega) c ω hω (Nat.mul_ne_zero (Nat.succ_ne_zero n) hk) s, mul_zero]

theorem meromorphicOn_extZ (n k : ℕ) (ω : MulChar (ZMod p) ℂ) {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) : MeromorphicOn (extZ p n k ω A B) Set.univ := by
  intro s _
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hT : ∀ s, MeromorphicAt (expS p) s := fun s => (analyticAt_expS hp s).meromorphicAt
  have hA' : MeromorphicAt A s := (hA.analyticAt s).meromorphicAt
  have hB' : MeromorphicAt B s := (hB.analyticAt s).meromorphicAt
  unfold extZ
  split_ifs
  · unfold ext gForm iForm vForm gOne gChar bigM
    split_ifs <;> fun_prop
  · fun_prop
