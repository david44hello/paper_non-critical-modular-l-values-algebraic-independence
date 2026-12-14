-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Part 2: Oriented Cusp-Label `GL₂(ℤ/Nqℤ)` Single-Cusp Collapse & Character Vanishing

Pure-Mathlib proof of the Appendix A.1 & A.3 single-cusp collapse (Eqs. (A.1)–(A.2))
and degree-zero nontrivial character sum vanishing (`j = 0`).
-/

@[expose] public section

namespace ModularRankinSelberg

universe u

open scoped BigOperators Matrix

private lemma hMu_exists {M : ℕ} (t : ZMod M) (u : (ZMod M)ˣ) :
    ∃ h : Matrix.GeneralLinearGroup (Fin 2) (ZMod M),
      h.1 0 0 = 1 ∧ h.1 0 1 = t ∧ h.1 1 0 = 0 ∧ h.1 1 1 = u.val := by
  refine ⟨{
    val := !![1, t; 0, u.val]
    inv := !![1, -(u⁻¹ : (ZMod M)ˣ).val * t; 0, (u⁻¹ : (ZMod M)ˣ).val]
    val_inv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Units.mul_inv]
      ring
    inv_val := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Units.inv_mul]
      calc t + -((u⁻¹ : (ZMod M)ˣ).val * t * u.val)
          = t - t * ((u⁻¹ : (ZMod M)ˣ).val * u.val) := by ring
        _ = 0 := by rw [Units.inv_mul, mul_one, sub_self] }, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma hMu_det_val {M : ℕ} (h : Matrix.GeneralLinearGroup (Fin 2) (ZMod M))
    (h00 : h.1 0 0 = 1) (h10 : h.1 1 0 = 0) :
    (h.det : ZMod M) = h.1 1 1 := by
  have hdet : (h.det : ZMod M) = h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 := by
    change h.1.det = _
    exact Matrix.det_fin_two h.1
  rw [hdet, h00, h10]
  ring

private lemma cuspLabel_hMu_left_inv {M : ℕ}
    (h g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M))
    (h00 : h.1 0 0 = 1) (h10 : h.1 1 0 = 0) :
    ((((h * g).det⁻¹ : (ZMod M)ˣ).val * (h * g).1 1 0),
     (((h * g).det⁻¹ : (ZMod M)ˣ).val * (h * g).1 1 1)) =
    (((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0),
     ((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1)) := by
  have hdet : (((h * g).det⁻¹ : (ZMod M)ˣ).val) =
      (g.det⁻¹ : (ZMod M)ˣ).val * (h.det⁻¹ : (ZMod M)ˣ).val := by
    rw [map_mul, mul_inv_rev]
    rfl
  have h10_mul : (h * g).1 1 0 = h.1 1 1 * g.1 1 0 := by
    change (h.1 * g.1) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
  have h11_mul : (h * g).1 1 1 = h.1 1 1 * g.1 1 1 := by
    change (h.1 * g.1) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
  have hinv_h11 : (h.det⁻¹ : (ZMod M)ˣ).val * h.1 1 1 = 1 := by
    rw [← hMu_det_val h h00 h10]
    exact Units.inv_mul h.det
  ext
  · dsimp only
    rw [hdet, h10_mul]
    calc (g.det⁻¹ : (ZMod M)ˣ).val * (h.det⁻¹ : (ZMod M)ˣ).val * (h.1 1 1 * g.1 1 0)
        = (g.det⁻¹ : (ZMod M)ˣ).val * ((h.det⁻¹ : (ZMod M)ˣ).val * h.1 1 1) * g.1 1 0 := by ring
      _ = (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0 := by rw [hinv_h11, mul_one]
  · dsimp only
    rw [hdet, h11_mul]
    calc (g.det⁻¹ : (ZMod M)ˣ).val * (h.det⁻¹ : (ZMod M)ˣ).val * (h.1 1 1 * g.1 1 1)
        = (g.det⁻¹ : (ZMod M)ˣ).val * ((h.det⁻¹ : (ZMod M)ˣ).val * h.1 1 1) * g.1 1 1 := by ring
      _ = (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1 := by rw [hinv_h11, mul_one]

private lemma cuspLabel_eq_zero_sign_iff {M : ℕ} (s : ZMod M) (hs : s * s = 1)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M)) :
    (((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0),
     ((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1)) = (0, s) ↔
      g.1 1 0 = 0 ∧ g.1 0 0 = s := by
  have hdet_val : (g.det : ZMod M) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := by
    change g.1.det = _
    exact Matrix.det_fin_two g.1
  have hmul_inv : (g.det : ZMod M) * (g.det⁻¹ : (ZMod M)ˣ).val = 1 := Units.mul_inv g.det
  have hinv_mul : (g.det⁻¹ : (ZMod M)ˣ).val * (g.det : ZMod M) = 1 := Units.inv_mul g.det
  constructor
  · intro h
    have h1 : (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0 = 0 := congrArg Prod.fst h
    have h2 : (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1 = s := congrArg Prod.snd h
    have hg10 : g.1 1 0 = 0 := by
      calc g.1 1 0 = (g.det : ZMod M) * ((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0) := by
            rw [← mul_assoc, hmul_inv, one_mul]
        _ = 0 := by rw [h1, mul_zero]
    have hgdet : (g.det : ZMod M) = g.1 0 0 * g.1 1 1 := by
      rw [hdet_val, hg10, mul_zero, sub_zero]
    have hg00 : g.1 0 0 = s := by
      have hprod : g.1 0 0 * s = 1 := by
        calc g.1 0 0 * s = g.1 0 0 * ((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1) := by rw [h2]
          _ = (g.det⁻¹ : (ZMod M)ˣ).val * (g.1 0 0 * g.1 1 1) := by ring
          _ = (g.det⁻¹ : (ZMod M)ˣ).val * (g.det : ZMod M) := by rw [hgdet]
          _ = 1 := hinv_mul
      calc g.1 0 0 = g.1 0 0 * (s * s) := by rw [hs, mul_one]
        _ = (g.1 0 0 * s) * s := by ring
        _ = s := by rw [hprod, one_mul]
    exact ⟨hg10, hg00⟩
  · rintro ⟨hg10, hg00⟩
    have hgdet : (g.det : ZMod M) = s * g.1 1 1 := by
      rw [hdet_val, hg10, hg00, mul_zero, sub_zero]
    ext
    · dsimp only
      rw [hg10, mul_zero]
    · dsimp only
      calc (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1
          = (g.det⁻¹ : (ZMod M)ˣ).val * ((s * s) * g.1 1 1) := by rw [hs, one_mul]
        _ = ((g.det⁻¹ : (ZMod M)ˣ).val * (s * g.1 1 1)) * s := by ring
        _ = ((g.det⁻¹ : (ZMod M)ˣ).val * (g.det : ZMod M)) * s := by rw [← hgdet]
        _ = s := by rw [hinv_mul, one_mul]

/-- Proof of Part 2a: `H_μ(M)` existence, left invariance of the oriented cusp label,
and exact `φ₂` support characterization (Appendix A.1, Eqs. (A.1)–(A.2)). -/
theorem cusp_label_hMu_invariance_and_phi2_support :
    ∀ (M : ℕ), 1 ≤ M →
      let cuspLabel : Matrix.GeneralLinearGroup (Fin 2) (ZMod M) → ZMod M × ZMod M :=
        fun g => ((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0, (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1)
      (∀ (t : ZMod M) (u : (ZMod M)ˣ),
        ∃ h : Matrix.GeneralLinearGroup (Fin 2) (ZMod M),
          h.1 0 0 = 1 ∧ h.1 0 1 = t ∧ h.1 1 0 = 0 ∧ h.1 1 1 = u.val) ∧
      (∀ (h g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M)),
        h.1 0 0 = 1 → h.1 1 0 = 0 → cuspLabel (h * g) = cuspLabel g) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M),
        (cuspLabel g = (0, 1) ↔ g.1 1 0 = 0 ∧ g.1 0 0 = 1) ∧
        (cuspLabel g = (0, -1) ↔ g.1 1 0 = 0 ∧ g.1 0 0 = -1)) := by
  intro M _
  refine ⟨hMu_exists, fun h g h00 h10 => cuspLabel_hMu_left_inv h g h00 h10, fun g => ⟨?_, ?_⟩⟩
  · exact cuspLabel_eq_zero_sign_iff 1 (by ring) g
  · exact cuspLabel_eq_zero_sign_iff (-1) (by ring) g

/-- Proof of Part 2b: single-cusp collapse modulo `q` on `SL₂(ℤ/Nqℤ) · H_μ(Nq)`
(Appendix A.3, L1001–1006). -/
theorem single_cusp_collapse_mod_q :
    ∀ (N q : ℕ), 1 ≤ N → Nat.Prime q →
      let M := N * q
      let cuspLabel : Matrix.GeneralLinearGroup (Fin 2) (ZMod M) → ZMod M × ZMod M :=
        fun g => ((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0, (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1)
      let redQ : ZMod M →+* ZMod q := ZMod.castHom (dvd_mul_left q N) (ZMod q)
      ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod M))
        (h : Matrix.GeneralLinearGroup (Fin 2) (ZMod M)),
        h.1 0 0 = 1 → h.1 1 0 = 0 →
        let lab := cuspLabel (γ.toGL * h)
        lab = ((h.det⁻¹ : (ZMod M)ˣ).val * γ.1 1 0,
               γ.1 1 1 + (h.det⁻¹ : (ZMod M)ˣ).val * h.1 0 1 * γ.1 1 0) ∧
        (redQ lab.1 = 0 ↔ redQ (γ.1 1 0) = 0) ∧
        (redQ (γ.1 1 0) = 0 → redQ lab.2 = redQ (γ.1 1 1)) := by
  intro N q _ _
  dsimp only
  intro γ h h00 h10
  let M := N * q
  let redQ : ZMod M →+* ZMod q := ZMod.castHom (dvd_mul_left q N) (ZMod q)
  have hdet : (γ.toGL * h).det = h.det := by
    rw [map_mul]
    have hγdet : γ.toGL.det = 1 := by
      apply Units.ext
      exact γ.2
    rw [hγdet, one_mul]
  have h10_mul : (γ.toGL * h).1 1 0 = γ.1 1 0 := by
    change (γ.1 * h.1) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
  have h11_mul : (γ.toGL * h).1 1 1 = γ.1 1 0 * h.1 0 1 + γ.1 1 1 * h.1 1 1 := by
    change (γ.1 * h.1) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hinv_h11 : (h.det⁻¹ : (ZMod M)ˣ).val * h.1 1 1 = 1 := by
    rw [← hMu_det_val h h00 h10]
    exact Units.inv_mul h.det
  have hlab :
      ((((γ.toGL * h).det⁻¹ : (ZMod M)ˣ).val * (γ.toGL * h).1 1 0),
       (((γ.toGL * h).det⁻¹ : (ZMod M)ˣ).val * (γ.toGL * h).1 1 1)) =
      ((h.det⁻¹ : (ZMod M)ˣ).val * γ.1 1 0,
       γ.1 1 1 + (h.det⁻¹ : (ZMod M)ˣ).val * h.1 0 1 * γ.1 1 0) := by
    ext
    · dsimp only
      rw [hdet, h10_mul]
    · dsimp only
      rw [hdet, h11_mul]
      calc (h.det⁻¹ : (ZMod M)ˣ).val * (γ.1 1 0 * h.1 0 1 + γ.1 1 1 * h.1 1 1)
          = γ.1 1 1 * ((h.det⁻¹ : (ZMod M)ˣ).val * h.1 1 1) +
              (h.det⁻¹ : (ZMod M)ˣ).val * h.1 0 1 * γ.1 1 0 := by ring
        _ = γ.1 1 1 + (h.det⁻¹ : (ZMod M)ˣ).val * h.1 0 1 * γ.1 1 0 := by
            rw [hinv_h11, mul_one]
  have hlab1 : ((γ.toGL * h).det⁻¹ : (ZMod M)ˣ).val * (γ.toGL * h).1 1 0 =
      (h.det⁻¹ : (ZMod M)ˣ).val * γ.1 1 0 := congrArg Prod.fst hlab
  have hlab2 : ((γ.toGL * h).det⁻¹ : (ZMod M)ˣ).val * (γ.toGL * h).1 1 1 =
      γ.1 1 1 + (h.det⁻¹ : (ZMod M)ˣ).val * h.1 0 1 * γ.1 1 0 := congrArg Prod.snd hlab
  refine ⟨hlab, ?_, ?_⟩
  · change redQ (((γ.toGL * h).det⁻¹ : (ZMod M)ˣ).val * (γ.toGL * h).1 1 0) = 0 ↔
        redQ (γ.1 1 0) = 0
    rw [hlab1, map_mul]
    have ha_unit : redQ (h.det⁻¹ : (ZMod M)ˣ).val * redQ (h.det : ZMod M) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    constructor
    · intro h0
      calc redQ (γ.1 1 0)
          = redQ (h.det : ZMod M) *
              (redQ (h.det⁻¹ : (ZMod M)ˣ).val * redQ (γ.1 1 0)) := by
                rw [← mul_assoc, mul_comm (redQ (h.det : ZMod M)), ha_unit, one_mul]
        _ = 0 := by rw [h0, mul_zero]
    · intro h0
      rw [h0, mul_zero]
  · intro h0
    change redQ (((γ.toGL * h).det⁻¹ : (ZMod M)ˣ).val * (γ.toGL * h).1 1 1) = redQ (γ.1 1 1)
    rw [hlab2, map_add, map_mul, h0, mul_zero, add_zero]

/-- Proof of Part 2c: vanishing of every nontrivial finite-group complex character sum
(the `j = 0` degree-zero cusp-divisor condition in Appendix A.1). -/
theorem finite_group_nontrivial_char_sum_zero :
    ∀ {G : Type u} [Group G] [Fintype G] (χ : G →* ℂˣ),
      (∃ u : G, χ u ≠ 1) → ∑ x : G, (χ x : ℂ) = 0 := by
  intro G _ _ χ ⟨u, hu⟩
  set S : ℂ := ∑ x : G, (χ x : ℂ)
  have hshift : (χ u : ℂ) * S = S := by
    calc (χ u : ℂ) * S = ∑ x : G, (χ u : ℂ) * (χ x : ℂ) := by rw [Finset.mul_sum]
      _ = ∑ x : G, (χ (u * x) : ℂ) := by
            congr 1; ext x; rw [map_mul]; rfl
      _ = ∑ x : G, (χ x : ℂ) :=
            Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun _ => rfl)
  have hfactor : ((χ u : ℂ) - 1) * S = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  have hne : (χ u : ℂ) - 1 ≠ 0 := by
    intro h0
    apply hu
    apply Units.ext
    exact sub_eq_zero.mp h0
  exact (mul_eq_zero.mp hfactor).resolve_left hne

end ModularRankinSelberg
