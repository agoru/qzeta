module

public import QppBridge.Igusa.Glue
public import QppBridge.Igusa.Denef

/-!
# The measures `μ k` as native counts of classes

For `k ≥ 1`, the set `sub f k` of the points of the ball where `p ^ k` divides `f` is the preimage, under the
reduction modulo `p ^ k`, of the finite set `zerosAt f k` of the points of `ZMod (p ^ k) ^ n` with every coordinate
divisible by `p` where `f` vanishes (`sub_eq_preimage`); so `μ k = #zerosAt f k / p ^ (n k)` (`mu_eq_card`). The
points of `zerosAt f (j + 1)` are the classes modulo `p ^ j` of the counts `u` with `f(p u) = 0` modulo `p ^ (j + 1)`
(`roots_classes_card`), which is the native Poincare relation of the line `muLine` (`poincare_muLine`).
-/

@[expose] public section

open MvPolynomial MeasureTheory

namespace IgusaCorner

open Qpp.Igusa QppMathlib

variable {n : ℕ}

/-- Classes through a map: if `φ` reads `R` as `P`, congruence modulo `b` as equality, and reaches every point of
`P`, then the points of `P`, numbered, are native classes of `R` modulo `b`. -/
theorem classes_of_map {S : Type*} [Fintype S] {b : ℕ} (R : Class n → Prop) (P : S → Prop) [DecidablePred P]
    (φ : Class n → S) (hRP : ∀ x, R x ↔ P (φ x)) (hcong : ∀ x y, cong_mod x y b ↔ φ x = φ y)
    (hsurj : ∀ s, P s → ∃ x, φ x = s) (N : ℕ) (hN : Fintype.card {s // P s} = N) :
    ∃ X : Reps N n, (∀ ι, R (X ι)) ∧
      (∀ ι η, cong_mod (X ι) (X η) b → ι = η) ∧ (∀ x, R x → ∃ ι, cong_mod x (X ι) b) := by
  subst hN
  set e := Fintype.equivFin {s // P s}
  choose ψ hψ using fun s : {s // P s} => hsurj s.1 s.2
  refine ⟨fun ι => ψ (e.symm ι), fun ι => ?_, fun ι η h => ?_, fun x hx => ?_⟩
  · rw [hRP, hψ]; exact (e.symm ι).2
  · rw [hcong, hψ, hψ] at h
    exact e.symm.injective (Subtype.ext h)
  · refine ⟨e ⟨φ x, (hRP x).mp hx⟩, ?_⟩
    rw [hcong]
    simp only [Equiv.symm_apply_apply]
    rw [hψ]

/-- The native root relation of `h ^ k (1 + e) + g + t` at the scale `a` modulo `m` reads
`(h ^ k (1 + e) + g + t)(a u) = 0` in `ZMod m`. -/
theorem root_mod_zpoly_iff (a0 : Fin n) (h e g t : MvPolynomial (Fin n) ℤ) (hh : constantCoeff h = 0)
    (he : constantCoeff e = 0) (hg : constantCoeff g = 0) (ht : constantCoeff t = 0) {r : ℕ} (hr1 : 1 ≤ r)
    (hrh : h.support.card ≤ r) (hre : e.support.card ≤ r) (hrg : g.support.card ≤ r) (hrt : t.support.card ≤ r)
    {padh pade padg padt : Fin n →₀ ℕ} (hph : padh ≠ 0) (hpe : pade ≠ 0) (hpg : padg ≠ 0) (hpt : padt ≠ 0)
    (hn : 1 ≤ n) (u : Class n) {k a m : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hm : 2 ≤ m) :
    root_power_unit_plus_tail_scale_mod u (zpolyOf a0 h r padh) k (zpolyOf a0 e r pade) (zpolyOf a0 g r padg)
        (zpolyOf a0 t r padt) a m ↔
      aeval (fun i => ((a * (u i : ℕ) : ℕ) : ZMod m)) (h ^ k * (1 + e) + g + t) = 0 := by
  rw [Qpp.Igusa.root_power_unit_plus_tail_scale_mod_iff]
  have hz : ∀ i, 0 < (fun i => a * (u i : ℕ)) i := fun i => Nat.mul_pos ha (u i).2
  have eh := cast_sides_sub a0 h hh hrh hph m (fun i => a * (u i : ℕ))
  have ee := cast_sides_sub a0 e he hre hpe m (fun i => a * (u i : ℕ))
  have eg := cast_sides_sub a0 g hg hrg hpg m (fun i => a * (u i : ℕ))
  have et := cast_sides_sub a0 t ht hrt hpt m (fun i => a * (u i : ℕ))
  have g1 := one_le_side hr1 (zpolyOf a0 g r padg).cp (zpolyOf a0 g r padg).W _ hz
  have g2 := one_le_side hr1 (zpolyOf a0 g r padg).cm (zpolyOf a0 g r padg).W _ hz
  beta_reduce at eh ee eg et g1 g2
  simp only [map_add, map_mul, map_pow, map_one]
  rw [← eh, ← ee, ← eg, ← et]
  have e1 : ∀ A B : ZMod m, A + -1 * B = A - B := fun A B => by ring
  constructor
  · rintro ⟨-, -, -, -, -, M, -, hMm, htie⟩
    have hc := (tie_mod_iff_cast (Nat.le_add_right_of_le (Nat.le_add_left_of_le g1))
      (Nat.le_add_right_of_le g2) (Nat.le_of_succ_le hm)).mp htie
    have hMc : (M : ZMod m) = -1 := by
      have : ((M + 1 : ℕ) : ZMod m) = 0 := by rw [hMm, ZMod.natCast_self]
      push_cast at this; linear_combination this
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at hc
    rw [hMc] at hc
    simp only [e1] at hc
    linear_combination hc
  · intro h0
    refine ⟨hr1, hn, hk, ha, hm, ?_⟩
    obtain ⟨M, hMm⟩ : ∃ M, M + 1 = m := ⟨m - 1, Nat.sub_add_cancel (Nat.le_of_succ_le hm)⟩
    refine ⟨M, Nat.le_of_succ_le_succ (hm.trans_eq hMm.symm), hMm, (tie_mod_iff_cast (Nat.le_add_right_of_le (Nat.le_add_left_of_le g1))
      (Nat.le_add_right_of_le g2) (Nat.le_of_succ_le hm)).mpr ?_⟩
    have hMc : (M : ZMod m) = -1 := by
      have : ((M + 1 : ℕ) : ZMod m) = 0 := by rw [hMm, ZMod.natCast_self]
      push_cast at this; linear_combination this
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    rw [hMc]
    simp only [e1]
    linear_combination h0

variable {p : ℕ} [hpf : Fact p.Prime]

/-- The points of `ZMod (p ^ k) ^ n` with every coordinate divisible by `p` where `f` vanishes. -/
noncomputable def zerosAt (p : ℕ) [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    Finset (Fin n → ZMod (p ^ k)) := by
  classical exact Finset.univ.filter fun z => (∀ i, p ∣ (z i).val) ∧ aeval z f = 0

theorem mem_zerosAt (f : MvPolynomial (Fin n) ℤ) (k : ℕ) (z : Fin n → ZMod (p ^ k)) :
    z ∈ zerosAt p n f k ↔ (∀ i, p ∣ (z i).val) ∧ aeval z f = 0 := by
  unfold zerosAt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem zero_mem_zerosAt (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) (k : ℕ) :
    0 ∈ zerosAt p n f k := by
  rw [mem_zerosAt]; exact ⟨fun i => by simp only [Pi.zero_apply, ZMod.val_zero, dvd_zero], by simp only [aeval_zero, algebraMap_int_eq, hf, eq_intCast, Int.cast_zero]⟩

/-- The reduction modulo `p ^ k` commutes with the evaluation of an integer polynomial. -/
theorem aeval_reduce (k : ℕ) (x : Fin n → ℤ_[p]) (f : MvPolynomial (Fin n) ℤ) :
    aeval (reduce p n k x) f = PadicInt.toZModPow k (aeval x f) :=
  (comp_aeval_apply x (PadicInt.toZModPow (p := p) k).toIntAlgHom f).symm

/-- For `k ≥ 1`, a `p`-adic integer lies in `p ℤ_p` exactly when `p` divides its reduction modulo `p ^ k`. -/
theorem norm_lt_one_iff_dvd_val {k : ℕ} (hk : 1 ≤ k) (y : ℤ_[p]) :
    ‖y‖ < 1 ↔ p ∣ (PadicInt.toZModPow k y).val := by
  have h1 : ‖y‖ < 1 ↔ PadicInt.toZModPow 1 y = 0 := by
    rw [toZModPow_eq_zero_iff, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]; simp only [Nat.cast_one, Int.reduceNeg, neg_add_cancel, zpow_ofNat, pow_zero]
  rw [h1, ← PadicInt.cast_toZModPow 1 k hk, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, pow_one]

/-- For `k ≥ 1`, `sub f k` is the preimage of `zerosAt f k` under the reduction modulo `p ^ k`. -/
theorem sub_eq_preimage (f : MvPolynomial (Fin n) ℤ) {k : ℕ} (hk : 1 ≤ k) :
    sub p n f k = reduce p n k ⁻¹' (zerosAt p n f k : Set (Fin n → ZMod (p ^ k))) := by
  ext x
  rw [Set.mem_preimage, Finset.mem_coe, mem_zerosAt, aeval_reduce, toZModPow_eq_zero_iff]
  show (∀ i, ‖x i‖ < 1) ∧ _ ↔ _
  simp only [reduce, norm_lt_one_iff_dvd_val hk]

/-- `μ k = #zerosAt f k / p ^ (n k)` for `k ≥ 1`. -/
theorem mu_eq_card (f : MvPolynomial (Fin n) ℤ) {k : ℕ} (hk : 1 ≤ k) :
    mu p n f k = ((zerosAt p n f k).card : ℝ) / (p : ℝ) ^ (n * k) := by
  rw [mu, sub_eq_preimage f hk, haar_preimage, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_inv, inv_pow, ← pow_mul,
    mul_comm k n]

/-- The native line of `f`: `μ k = #zerosAt f k / p ^ (n k)`, positive since the origin is a zero of `f`. -/
noncomputable def muLine (p : ℕ) [hpf : Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin n) ℤ)
    (hf : constantCoeff f = 0) : Line :=
  fun k => ⟨((zerosAt p n f k).card : ℚ) / (p : ℚ) ^ (n * (k : ℕ)),
    div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_zerosAt f hf k⟩)
      (pow_pos (by exact_mod_cast hpf.out.pos) _)⟩

theorem mu_eq_muLine (f : MvPolynomial (Fin n) ℤ) (hf : constantCoeff f = 0) (k : ℕ+) :
    mu p n f k = ((muLine p n f hf k : ℚ) : ℝ) := by
  rw [mu_eq_card f k.pos]; simp only [muLine, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow]

/-- `p * a` and `p * b` agree modulo `p ^ (j + 1)` exactly when `a` and `b` agree modulo `p ^ j`. -/
theorem cast_p_mul_iff (j a b : ℕ) :
    ((p * a : ℕ) : ZMod (p ^ (j + 1))) = ((p * b : ℕ) : ZMod (p ^ (j + 1))) ↔
      (a : ZMod (p ^ j)) = (b : ZMod (p ^ j)) := by
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, pow_succ', Nat.ModEq.mul_left_cancel_iff'
    hpf.out.ne_zero]

/-- The native Poincare relation of the line of `F = h ^ k0 (1 + e) + g + t`: `μ 1 p ^ n = 1`, and `μ (j + 1)
p ^ (n (j + 1))` is the number of classes modulo `p ^ j` of the counts `u` with `F(p u) = 0` modulo `p ^ (j + 1)`. -/
theorem poincare_muLine (a0 : Fin n) (h e g t : MvPolynomial (Fin n) ℤ) (hh : constantCoeff h = 0)
    (he : constantCoeff e = 0) (hg : constantCoeff g = 0) (ht : constantCoeff t = 0)
    (hF : constantCoeff (h ^ k0 * (1 + e) + g + t) = 0) {r : ℕ} (hr1 : 1 ≤ r)
    (hrh : h.support.card ≤ r) (hre : e.support.card ≤ r) (hrg : g.support.card ≤ r) (hrt : t.support.card ≤ r)
    {padh pade padg padt : Fin n →₀ ℕ} (hph : padh ≠ 0) (hpe : pade ≠ 0) (hpg : padg ≠ 0) (hpt : padt ≠ 0)
    (hn : 1 ≤ n) (hk : 1 ≤ k0) :
    poincare_power_unit_plus_tail_at (muLine p n (h ^ k0 * (1 + e) + g + t) hF) (zpolyOf a0 h r padh) k0
      (zpolyOf a0 e r pade) (zpolyOf a0 g r padg) (zpolyOf a0 t r padt) p := by
  have hp2 : 2 ≤ p := hpf.out.two_le
  set F := h ^ k0 * (1 + e) + g + t with hFdef
  refine ⟨hr1, hn, hk, hp2, ?_, fun j => ?_⟩
  · have h1 := mu_eq_muLine (p := p) F hF 1
    rw [PNat.one_coe, mu_one F hF] at h1
    have hp0 : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpf.out.ne_zero)
    have : ((muLine p n F hF 1 : ℚ) : ℝ) * (p : ℝ) ^ n = 1 := by rw [← h1]; field_simp
    exact_mod_cast this
  · refine ⟨(zerosAt p n F ((j : ℕ) + 1)).card, Finset.card_pos.mpr ⟨0, zero_mem_zerosAt F hF _⟩, ?_, ?_⟩
    · have hm : 2 ≤ p ^ ((j : ℕ) + 1) := le_trans hp2 (Nat.le_self_pow (Nat.succ_ne_zero _) p)
      have hb : 1 ≤ p ^ (j : ℕ) := Nat.one_le_pow _ _ hpf.out.pos
      refine ⟨hr1, hn, hk, Finset.card_pos.mpr ⟨0, zero_mem_zerosAt F hF _⟩, Nat.le_of_succ_le hp2, hb, hm, ?_⟩
      classical
      let P : (Fin n → ZMod (p ^ ((j : ℕ) + 1))) → Prop := fun z => (∀ i, p ∣ (z i).val) ∧ aeval z F = 0
      refine classes_of_map (b := p ^ (j : ℕ)) (fun u => root_power_unit_plus_tail_scale_mod u (zpolyOf a0 h r padh)
        k0 (zpolyOf a0 e r pade) (zpolyOf a0 g r padg) (zpolyOf a0 t r padt) p (p ^ ((j : ℕ) + 1))) P (fun u i => ((p * (u i : ℕ) : ℕ) : ZMod (p ^ ((j : ℕ) + 1)))) (fun u => ?_)
        (fun u v => ?_) (fun z hz => ?_) _ ?_
      · rw [root_mod_zpoly_iff a0 h e g t hh he hg ht hr1 hrh hre hrg hrt hph hpe hpg hpt hn u hk (Nat.le_of_succ_le hp2) hm]
        refine ⟨fun h0 => ⟨fun i => ?_, h0⟩, fun h0 => h0.2⟩
        rw [ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (dvd_pow_self p (Nat.succ_ne_zero _))).mpr (dvd_mul_right p _)
      · rw [cong_mod_iff hn hb, funext_iff, funext_iff]
        exact forall_congr' fun i => (cast_p_mul_iff (j : ℕ) _ _).symm
      · refine ⟨fun i => ⟨(z i).val / p + p ^ (j : ℕ), Nat.add_pos_right _ hb⟩, funext fun i => ?_⟩
        simp only
        rw [Nat.mul_add, Nat.mul_div_cancel' (hz.1 i), ← pow_succ', Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_zmod_val]
      · rw [Fintype.card_subtype]; unfold zerosAt; convert rfl
    · simp only [muLine, PNat.add_coe, PNat.one_coe]
      have hp0 : (p : ℚ) ^ (n * ((j : ℕ) + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpf.out.ne_zero)
      field_simp
      rfl

end IgusaCorner
