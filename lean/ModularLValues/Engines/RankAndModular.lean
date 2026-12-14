/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ModularLValues.Defs.Core
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine-Linear Transcendence-Degree Rank Law, Cusp Labels, and Rankin--Selberg Euler Identity

Pure-Mathlib proofs of:
- `affine_linear_transcendence_degree_rank_law_proof` (Corollary 1.5(2), Section 6)
- `cusp_label_invariance_and_single_cusp_support_proof` (Appendix A.1 & A.3)
- `rankin_selberg_local_euler_identity_proof` (Appendix A.4)
-/

@[expose] public section

namespace ModularLValues

universe u

open scoped BigOperators Matrix

/-! ### Part 1: Affine-Linear Transcendence-Degree Rank Law (`#7`) -/

private lemma adjoin_affineComb_eq_adjoin_linear {K E : Type u} [Field K] [Field E] [Algebra K E]
    {s t : ℕ} (x : Fin t → E) (α : Matrix (Fin s) (Fin t) K) (β : Fin s → K) :
    IntermediateField.adjoin K (Set.range (affineComb α β x)) =
      IntermediateField.adjoin K
        (Set.range (fun a : Fin s => ∑ b : Fin t, algebraMap K E (α a b) * x b)) := by
  let y : Fin s → E := fun a => ∑ b : Fin t, algebraMap K E (α a b) * x b
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    change y a + algebraMap K E (β a) ∈ IntermediateField.adjoin K (Set.range y)
    exact add_mem (IntermediateField.subset_adjoin K (Set.range y) ⟨a, rfl⟩)
      (IntermediateField.algebraMap_mem _ (β a))
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    have hmem : affineComb α β x a ∈ IntermediateField.adjoin K (Set.range (affineComb α β x)) :=
      IntermediateField.subset_adjoin K _ ⟨a, rfl⟩
    have hsub : affineComb α β x a - algebraMap K E (β a) ∈
        IntermediateField.adjoin K (Set.range (affineComb α β x)) :=
      sub_mem hmem (IntermediateField.algebraMap_mem _ (β a))
    simpa [affineComb, y] using hsub

private lemma algebraicIndependent_linear_change {K E : Type u} [Field K] [Field E] [Algebra K E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} (x : Fin t → E) (hx : AlgebraicIndependent K x)
    (M : Matrix ι (Fin t) K) (N : Matrix (Fin t) ι K) (hMN : M * N = 1) :
    AlgebraicIndependent K (fun j : ι => ∑ b : Fin t, algebraMap K E (M j b) * x b) := by
  let v : ι → E := fun j => ∑ b : Fin t, algebraMap K E (M j b) * x b
  let Φ : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin t) K :=
    MvPolynomial.aeval (fun j : ι => ∑ b : Fin t, MvPolynomial.C (M j b) * MvPolynomial.X b)
  let Ψ : MvPolynomial (Fin t) K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval (fun b : Fin t => ∑ j : ι, MvPolynomial.C (N b j) * MvPolynomial.X j)
  have hleft : ∀ P : MvPolynomial ι K, Ψ (Φ P) = P := by
    have hcomp : Ψ.comp Φ = AlgHom.id K (MvPolynomial ι K) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, Ψ, MvPolynomial.aeval_X, map_sum,
        map_mul, MvPolynomial.aeval_C]
      calc ∑ b : Fin t, MvPolynomial.C (M j b) *
              ∑ j' : ι, MvPolynomial.C (N b j') * MvPolynomial.X j'
          = ∑ b : Fin t, ∑ j' : ι,
              MvPolynomial.C (M j b * N b j') * MvPolynomial.X j' := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ => ?_
              rw [← mul_assoc, ← map_mul]
        _ = ∑ j' : ι, (∑ b : Fin t, MvPolynomial.C (M j b * N b j')) * MvPolynomial.X j' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ => ?_
              rw [Finset.sum_mul]
        _ = ∑ j' : ι, MvPolynomial.C ((M * N) j j') * MvPolynomial.X j' := by
              refine Finset.sum_congr rfl fun j' _ => ?_
              rw [← map_sum]
              rfl
        _ = MvPolynomial.X j := by
              rw [hMN]
              rw [Finset.sum_eq_single j]
              · simp [Matrix.one_apply_eq]
              · intro j' _ hne
                simp [Matrix.one_apply_ne (Ne.symm hne)]
              · intro hj; exact (hj (Finset.mem_univ j)).elim
    intro P
    exact congrArg (fun f : MvPolynomial ι K →ₐ[K] MvPolynomial ι K => f P) hcomp
  have haeval : ∀ P : MvPolynomial ι K, MvPolynomial.aeval x (Φ P) = MvPolynomial.aeval v P := by
    have hcomp : (MvPolynomial.aeval x).comp Φ = MvPolynomial.aeval v := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [Φ, v, map_sum, map_mul]
    intro P
    exact congrArg (fun f : MvPolynomial ι K →ₐ[K] E => f P) hcomp
  rw [algebraicIndependent_iff]
  intro P hP
  have hΦ0 : Φ P = 0 := algebraicIndependent_iff.mp hx (Φ P) (by rw [haeval, hP])
  rw [← hleft P, hΦ0, map_zero]

private lemma adjoin_intermediateField_isAlgebraic_over_subalgebra
    {K E : Type u} [Field K] [Field E] [Algebra K E] {r : ℕ} (u : Fin r → E) :
    let L := IntermediateField.adjoin K (Set.range u)
    let uL : Fin r → L := fun i => ⟨u i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range uL)) L := by
  intro L uL
  let A : Subalgebra K E := Algebra.adjoin K (Set.range u)
  let AL : Subalgebra K L := Algebra.adjoin K (Set.range uL)
  have hsub_in_AL : ∀ a : E, a ∈ A → ∃ aL : AL, ((aL : L) : E) = a := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨uL i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, rfl⟩
    · intro c
      exact ⟨⟨algebraMap K L c, AL.algebraMap_mem c⟩, rfl⟩
    · rintro x y _ _ ⟨xL, rfl⟩ ⟨yL, rfl⟩
      exact ⟨xL + yL, rfl⟩
    · rintro x y _ _ ⟨xL, rfl⟩ ⟨yL, rfl⟩
      exact ⟨xL * yL, rfl⟩
  have hfrac : ∀ z : L, ∃ a b : AL, b ≠ 0 ∧ (b : L) * z = (a : L) := by
    intro z
    have hz : (z : E) ∈ IntermediateField.adjoin K (Set.range u) := z.2
    -- Every element of L is a ratio of elements of A
    let S : IntermediateField K E :=
      { carrier := { e : E | ∃ a b : E, a ∈ A ∧ b ∈ A ∧ b ≠ 0 ∧ b * e = a }
        mul_mem' := by
          rintro x y ⟨a1, b1, ha1, hb1, hb1ne, h1⟩ ⟨a2, b2, ha2, hb2, hb2ne, h2⟩
          refine ⟨a1 * a2, b1 * b2, A.mul_mem ha1 ha2, A.mul_mem hb1 hb2,
            mul_ne_zero hb1ne hb2ne, ?_⟩
          calc (b1 * b2) * (x * y) = (b1 * x) * (b2 * y) := by ring
            _ = a1 * a2 := by rw [h1, h2]
        one_mem' := ⟨1, 1, A.one_mem, A.one_mem, one_ne_zero, mul_one 1⟩
        add_mem' := by
          rintro x y ⟨a1, b1, ha1, hb1, hb1ne, h1⟩ ⟨a2, b2, ha2, hb2, hb2ne, h2⟩
          refine ⟨a1 * b2 + a2 * b1, b1 * b2,
            A.add_mem (A.mul_mem ha1 hb2) (A.mul_mem ha2 hb1),
            A.mul_mem hb1 hb2, mul_ne_zero hb1ne hb2ne, ?_⟩
          calc (b1 * b2) * (x + y) = (b1 * x) * b2 + (b2 * y) * b1 := by ring
            _ = a1 * b2 + a2 * b1 := by rw [h1, h2]
        zero_mem' := ⟨0, 1, A.zero_mem, A.one_mem, one_ne_zero, mul_zero 1⟩
        inv_mem' := by
          rintro x ⟨a1, b1, ha1, hb1, hb1ne, h1⟩
          by_cases hx : x = 0
          · subst hx; exact ⟨0, 1, A.zero_mem, A.one_mem, one_ne_zero, by simp⟩
          · have ha1ne : a1 ≠ 0 := by
              rw [← h1]; exact mul_ne_zero hb1ne hx
            refine ⟨b1, a1, hb1, ha1, ha1ne, ?_⟩
            rw [← h1, mul_assoc, mul_inv_cancel₀ hx, mul_one]
        algebraMap_mem' := fun c =>
          ⟨algebraMap K E c, 1, A.algebraMap_mem c, A.one_mem, one_ne_zero, one_mul _⟩ }
    have hLS : L ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨u i, 1, Algebra.subset_adjoin ⟨i, rfl⟩, A.one_mem, one_ne_zero, one_mul _⟩
    rcases hLS hz with ⟨a, b, ha, hb, hbne, hmul⟩
    rcases hsub_in_AL a ha with ⟨aL, haL⟩
    rcases hsub_in_AL b hb with ⟨bL, hbL⟩
    refine ⟨aL, bL, ?_, ?_⟩
    · intro h0
      apply hbne
      rw [← hbL, h0]
      rfl
    · apply Subtype.ext
      change ((bL : L) : E) * (z : E) = ((aL : L) : E)
      rw [hbL, haL, hmul]
  constructor
  intro z
  rcases hfrac z with ⟨aL, bL, hbne, hmul⟩
  refine ⟨Polynomial.C bL * Polynomial.X - Polynomial.C aL, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial AL => p.coeff 1) h0
    simp at hc
    exact hbne hc
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact sub_eq_zero.mpr hmul

/-- Proof of `affine_linear_transcendence_degree_rank_law` (Corollary 1.5(2), Section 6). -/
theorem affine_linear_transcendence_degree_rank_law_proof :
    ∀ {K E : Type u} [Field K] [Field E] [Algebra K E]
      (s t : ℕ) (x : Fin t → E) (α : Matrix (Fin s) (Fin t) K) (β : Fin s → K),
      AlgebraicIndependent K x →
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (affineComb α β x))) =
        (α.rank : Cardinal.{u}) := by
  intro K E _ _ _ s t x α β hx
  rw [adjoin_affineComb_eq_adjoin_linear]
  let y : Fin s → E := fun a => ∑ b : Fin t, algebraMap K E (α a b) * x b
  let T : (Fin t → K) →ₗ[K] E :=
    { toFun := fun v => ∑ b : Fin t, algebraMap K E (v b) * x b
      map_add' := fun v1 v2 => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum, mul_assoc] }
  let R : Submodule K (Fin t → K) := LinearMap.range αᵀ.mulVecLin
  have hR_rank : Module.finrank K R = α.rank := by
    have htr : αᵀ.rank = α.rank := Matrix.rank_transpose α
    simpa [R, Matrix.rank] using htr
  set r : ℕ := α.rank
  let bR : Module.Basis (Fin r) K R := Module.finBasisOfFinrankEq K R hR_rank
  rcases Submodule.exists_isCompl R with ⟨R', hcompl⟩
  set r' : ℕ := Module.finrank K R'
  let bR' : Module.Basis (Fin r') K R' := Module.finBasis K R'
  let eProd : (R × R') ≃ₗ[K] (Fin t → K) := Submodule.prodEquivOfIsCompl R R' hcompl
  let B : Module.Basis (Fin r ⊕ Fin r') K (Fin t → K) := (bR.prod bR').map eProd
  let M : Matrix (Fin r ⊕ Fin r') (Fin t) K := fun j b => B j b
  let eStd : Module.Basis (Fin t) K (Fin t → K) := Pi.basisFun K (Fin t)
  let N : Matrix (Fin t) (Fin r ⊕ Fin r') K := fun b j => B.repr (eStd b) j
  have hMN : M * N = 1 := by
    ext j1 j2
    have hrepr : ∀ v : Fin t → K, B.repr v j2 = ∑ b : Fin t, v b * N b j2 := by
      intro v
      have hv : v = ∑ b : Fin t, v b • eStd b := by
        simpa [eStd, Pi.basisFun_repr] using (eStd.sum_repr v).symm
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, N, smul_eq_mul]
    have h1 := hrepr (B j1)
    rw [B.repr_self] at h1
    change (∑ b : Fin t, M j1 b * N b j2) = (1 : Matrix (Fin r ⊕ Fin r') (Fin r ⊕ Fin r') K) j1 j2
    rw [← h1]
    by_cases h : j1 = j2
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Finsupp.single_eq_of_ne (Ne.symm h)]
  have hv_indep : AlgebraicIndependent K (fun j : Fin r ⊕ Fin r' => T (B j)) :=
    algebraicIndependent_linear_change x hx M N hMN
  let u : Fin r → E := fun i => T (B (Sum.inl i))
  have hu_indep : AlgebraicIndependent K u := hv_indep.comp Sum.inl Sum.inl_injective
  have hB_inl : ∀ i : Fin r, B (Sum.inl i) = (bR i : Fin t → K) := by
    intro i
    rw [show B (Sum.inl i) = eProd (bR i, 0) by simp [B]]
    simp [eProd]
  have hy_in_R : ∀ a : Fin s, α a ∈ R := by
    intro a
    refine ⟨Pi.single a 1, ?_⟩
    ext b
    simp
  have hadj_eq : IntermediateField.adjoin K (Set.range y) =
      IntermediateField.adjoin K (Set.range u) := by
    have hspan_R : ∀ v ∈ R, T v ∈ IntermediateField.adjoin K (Set.range u) := by
      intro v hv
      have hrepr : (⟨v, hv⟩ : R) = ∑ i : Fin r, bR.repr ⟨v, hv⟩ i • bR i :=
        (bR.sum_repr ⟨v, hv⟩).symm
      have hv_eq : v = ∑ i : Fin r, bR.repr ⟨v, hv⟩ i • (bR i : Fin t → K) := by
        have hval := congrArg Subtype.val hrepr
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
      rw [hv_eq, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, Algebra.smul_def, ← hB_inl i]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
    have hspan_y : ∀ v ∈ R, T v ∈ IntermediateField.adjoin K (Set.range y) := by
      rintro v ⟨c, rfl⟩
      have hvc : αᵀ.mulVecLin c = ∑ a : Fin s, c a • α a := by
        ext b
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvc, map_sum]
      refine sum_mem fun a _ => ?_
      rw [map_smul, Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin K _ ⟨a, rfl⟩)
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact hspan_R (α a) (hy_in_R a)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change T (B (Sum.inl i)) ∈ _
      rw [hB_inl i]
      exact hspan_y (bR i).1 (bR i).2
  rw [hadj_eq]
  let L := IntermediateField.adjoin K (Set.range u)
  let uL : Fin r → L := fun i => ⟨u i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have huL_indep : AlgebraicIndependent K uL := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply algebraicIndependent_iff.mp hu_indep P
    have hcomp : L.val.comp (MvPolynomial.aeval uL) = MvPolynomial.aeval u :=
      MvPolynomial.algHom_ext fun i => by simp [uL]
    have hval := congrArg (L.val) hP
    rw [← AlgHom.comp_apply, hcomp, map_zero] at hval
    exact hval
  have huL_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range uL)) L :=
    adjoin_intermediateField_isAlgebraic_over_subalgebra u
  have huL_basis : IsTranscendenceBasis K uL :=
    huL_indep.isTranscendenceBasis_iff_isAlgebraic.mpr huL_alg
  have hcard := huL_basis.lift_cardinalMk_eq_trdeg
  simpa [Cardinal.lift_id, Cardinal.mk_fintype] using hcard.symm

/-! ### Part 2: Oriented Cusp Labels and Single-Cusp Support (`#8`) -/

private lemma hMuMat_det {M : ℕ} (t : ZMod M) (u : (ZMod M)ˣ) :
    (hMuMat t u).det = u := by
  apply Units.ext
  change (hMuMat t u).1.det = u.val
  simp [hMuMat, Matrix.det_fin_two_of]

private lemma cuspLabel_hMu_inv {M : ℕ} (t : ZMod M) (u : (ZMod M)ˣ)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M)) :
    cuspLabel (hMuMat t u * g) = cuspLabel g := by
  have hdet : ((hMuMat t u * g).det⁻¹ : (ZMod M)ˣ).val =
      (g.det⁻¹ : (ZMod M)ˣ).val * (u⁻¹ : (ZMod M)ˣ).val := by
    rw [map_mul, hMuMat_det, mul_inv_rev]
    rfl
  have h10 : (hMuMat t u * g).1 1 0 = u.val * g.1 1 0 := by
    change ((hMuMat t u).1 * g.1) 1 0 = _
    simp [hMuMat, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (hMuMat t u * g).1 1 1 = u.val * g.1 1 1 := by
    change ((hMuMat t u).1 * g.1) 1 1 = _
    simp [hMuMat, Matrix.mul_apply, Fin.sum_univ_two]
  ext
  · change ((hMuMat t u * g).det⁻¹ : (ZMod M)ˣ).val * (hMuMat t u * g).1 1 0 =
      (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0
    rw [hdet, h10]
    have hu : (u⁻¹ : (ZMod M)ˣ).val * u.val = 1 := Units.inv_mul u
    calc (g.det⁻¹ : (ZMod M)ˣ).val * (u⁻¹ : (ZMod M)ˣ).val * (u.val * g.1 1 0)
        = (g.det⁻¹ : (ZMod M)ˣ).val * ((u⁻¹ : (ZMod M)ˣ).val * u.val) * g.1 1 0 := by ring
      _ = (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0 := by rw [hu, mul_one]
  · change ((hMuMat t u * g).det⁻¹ : (ZMod M)ˣ).val * (hMuMat t u * g).1 1 1 =
      (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1
    rw [hdet, h11]
    have hu : (u⁻¹ : (ZMod M)ˣ).val * u.val = 1 := Units.inv_mul u
    calc (g.det⁻¹ : (ZMod M)ˣ).val * (u⁻¹ : (ZMod M)ˣ).val * (u.val * g.1 1 1)
        = (g.det⁻¹ : (ZMod M)ˣ).val * ((u⁻¹ : (ZMod M)ˣ).val * u.val) * g.1 1 1 := by ring
      _ = (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1 := by rw [hu, mul_one]

private lemma cuspLabel_eq_zero_sign_iff {M : ℕ} (s : ZMod M) (hs : s * s = 1)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M)) :
    cuspLabel g = (0, s) ↔ g.1 1 0 = 0 ∧ g.1 0 0 = s := by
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
    · change (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0 = 0
      rw [hg10, mul_zero]
    · change (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1 = s
      calc (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1
          = (g.det⁻¹ : (ZMod M)ˣ).val * ((s * s) * g.1 1 1) := by rw [hs, one_mul]
        _ = ((g.det⁻¹ : (ZMod M)ˣ).val * (s * g.1 1 1)) * s := by ring
        _ = ((g.det⁻¹ : (ZMod M)ˣ).val * (g.det : ZMod M)) * s := by rw [← hgdet]
        _ = s := by rw [hinv_mul, one_mul]

private lemma finite_group_nontrivial_char_sum_zero {G : Type u} [Group G] [Fintype G]
    (χ : G →* ℂˣ) (hnt : ∃ u : G, χ u ≠ 1) :
    ∑ x : G, (χ x : ℂ) = 0 := by
  rcases hnt with ⟨u, hu⟩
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

/-- Proof of `cusp_label_invariance_and_single_cusp_support` (Appendix A.1 & A.3). -/
theorem cusp_label_invariance_and_single_cusp_support_proof :
    (∀ (M : ℕ), 1 ≤ M →
      (∀ (t : ZMod M) (u : (ZMod M)ˣ) (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M)),
        cuspLabel (hMuMat t u * g) = cuspLabel g) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M),
        (cuspLabel g = (0, 1) ↔ g.1 1 0 = 0 ∧ g.1 0 0 = 1) ∧
        (cuspLabel g = (0, -1) ↔ g.1 1 0 = 0 ∧ g.1 0 0 = -1))) ∧
    (∀ (N q : ℕ), 1 ≤ N → Nat.Prime q →
      let M := N * q
      let redQ : ZMod M →+* ZMod q := ZMod.castHom (dvd_mul_left q N) (ZMod q)
      ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod M)) (t : ZMod M) (a : (ZMod M)ˣ),
        let lab := cuspLabel (γ.toGL * hMuMat t a)
        lab = ((a⁻¹ : (ZMod M)ˣ).val * γ.1 1 0,
               γ.1 1 1 + (a⁻¹ : (ZMod M)ˣ).val * t * γ.1 1 0) ∧
        (redQ lab.1 = 0 ↔ redQ (γ.1 1 0) = 0) ∧
        (redQ (γ.1 1 0) = 0 → redQ lab.2 = redQ (γ.1 1 1))) ∧
    (∀ {G : Type u} [Group G] [Fintype G] (χ : G →* ℂˣ),
      (∃ u : G, χ u ≠ 1) → ∑ x : G, (χ x : ℂ) = 0) := by
  refine ⟨?_, ?_, fun χ hnt => finite_group_nontrivial_char_sum_zero χ hnt⟩
  · intro M _
    refine ⟨cuspLabel_hMu_inv, fun g => ⟨?_, ?_⟩⟩
    · exact cuspLabel_eq_zero_sign_iff 1 (by ring) g
    · exact cuspLabel_eq_zero_sign_iff (-1) (by ring) g
  · intro N q _ _
    dsimp only
    intro γ t a
    let M := N * q
    let redQ : ZMod M →+* ZMod q := ZMod.castHom (dvd_mul_left q N) (ZMod q)
    have hdet : (γ.toGL * hMuMat t a).det = a := by
      rw [map_mul, hMuMat_det]
      have hγdet : γ.toGL.det = 1 := by
        apply Units.ext
        exact γ.2
      rw [hγdet, one_mul]
    have h10 : (γ.toGL * hMuMat t a).1 1 0 = γ.1 1 0 := by
      change (γ.1 * (hMuMat t a).1) 1 0 = _
      simp [hMuMat, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (γ.toGL * hMuMat t a).1 1 1 = γ.1 1 0 * t + γ.1 1 1 * a.val := by
      change (γ.1 * (hMuMat t a).1) 1 1 = _
      simp [hMuMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hlab : cuspLabel (γ.toGL * hMuMat t a) =
        ((a⁻¹ : (ZMod M)ˣ).val * γ.1 1 0,
         γ.1 1 1 + (a⁻¹ : (ZMod M)ˣ).val * t * γ.1 1 0) := by
      ext
      · change ((γ.toGL * hMuMat t a).det⁻¹ : (ZMod M)ˣ).val *
            (γ.toGL * hMuMat t a).1 1 0 = _
        rw [hdet, h10]
      · change ((γ.toGL * hMuMat t a).det⁻¹ : (ZMod M)ˣ).val *
            (γ.toGL * hMuMat t a).1 1 1 = _
        rw [hdet, h11]
        have ha : (a⁻¹ : (ZMod M)ˣ).val * a.val = 1 := Units.inv_mul a
        calc (a⁻¹ : (ZMod M)ˣ).val * (γ.1 1 0 * t + γ.1 1 1 * a.val)
            = γ.1 1 1 * ((a⁻¹ : (ZMod M)ˣ).val * a.val) +
                (a⁻¹ : (ZMod M)ˣ).val * t * γ.1 1 0 := by ring
          _ = γ.1 1 1 + (a⁻¹ : (ZMod M)ˣ).val * t * γ.1 1 0 := by rw [ha, mul_one]
    refine ⟨hlab, ?_, ?_⟩
    · rw [hlab]
      simp only [map_mul]
      have ha_unit : redQ (a⁻¹ : (ZMod M)ˣ).val * redQ a.val = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      constructor
      · intro h0
        calc redQ (γ.1 1 0)
            = redQ a.val * (redQ (a⁻¹ : (ZMod M)ˣ).val * redQ (γ.1 1 0)) := by
                rw [← mul_assoc, mul_comm (redQ a.val), ha_unit, one_mul]
          _ = 0 := by rw [h0, mul_zero]
      · intro h0
        rw [h0, mul_zero]
    · intro h0
      rw [hlab]
      simp only [map_add, map_mul, h0, mul_zero, add_zero]

/-! ### Part 3: Formal Power Series Local Rankin--Selberg Euler Identity (`#9`) -/

private lemma heckeSeq_succ {R : Type u} [CommRing R] (α β : R) (e : ℕ) :
    heckeSeq α β (e + 1) = α * heckeSeq α β e + β ^ (e + 1) := by
  unfold heckeSeq
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ, Nat.add_sub_add_right]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma heckeSeq_rec {R : Type u} [CommRing R] (α β : R) (e : ℕ) :
    heckeSeq α β (e + 2) = (α + β) * heckeSeq α β (e + 1) - (α * β) * heckeSeq α β e := by
  have h1 := heckeSeq_succ α β (e + 1)
  have h2 := heckeSeq_succ α β e
  have hβ : β ^ (e + 2) = β * β ^ (e + 1) := by rw [pow_succ']
  rw [h1, hβ]
  have hsub : β ^ (e + 1) = heckeSeq α β (e + 1) - α * heckeSeq α β e := by
    rw [h2]; ring
  rw [hsub]
  ring

private lemma heckeSeq_zero_right {R : Type u} [CommRing R] (a : R) :
    ∀ e : ℕ, heckeSeq a 0 e = a ^ e
  | 0 => by simp [heckeSeq]
  | e + 1 => by
      rw [heckeSeq_succ, heckeSeq_zero_right a e, zero_pow (Nat.succ_ne_zero e), add_zero,
        pow_succ']

private lemma geomSum_rec {R : Type u} [CommRing R] (D : R) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 3), D ^ i) =
      (1 + D) * (∑ i ∈ Finset.range (e + 2), D ^ i) -
        D * (∑ i ∈ Finset.range (e + 1), D ^ i) := by
  rw [Finset.sum_range_succ (n := e + 2), Finset.sum_range_succ (n := e + 1),
    pow_succ' D (e + 1)]
  ring

private lemma coeff_mul_linear_factor {R : Type u} [CommRing R] (c : R) (f : PowerSeries R) :
    ∀ n : ℕ, PowerSeries.coeff n ((1 - PowerSeries.C c * PowerSeries.X) * f) =
      match n with
      | 0 => PowerSeries.coeff 0 f
      | k + 1 => PowerSeries.coeff (k + 1) f - c * PowerSeries.coeff k f
  | 0 => by
      dsimp only
      rw [PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero,
        one_mul]
  | k + 1 => by
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]

private lemma localRankinSeries_main_id {R : Type u} [CommRing R] (α β D : R) :
    (1 - PowerSeries.C α * PowerSeries.X) *
      (1 - PowerSeries.C β * PowerSeries.X) *
      (1 - PowerSeries.C (α * D) * PowerSeries.X) *
      (1 - PowerSeries.C (β * D) * PowerSeries.X) *
      localRankinSeries α β D =
      1 - PowerSeries.C (α * β * D) * PowerSeries.X ^ 2 := by
  let S : R := α + β
  let P : R := α * β
  let f : ℕ → R := fun e => heckeSeq α β e * ∑ i ∈ Finset.range (e + 1), D ^ i
  let g0 : PowerSeries R := localRankinSeries α β D
  let g1 : PowerSeries R := (1 - PowerSeries.C (β * D) * PowerSeries.X) * g0
  let g2 : PowerSeries R := (1 - PowerSeries.C (α * D) * PowerSeries.X) * g1
  let g3 : PowerSeries R := (1 - PowerSeries.C β * PowerSeries.X) * g2
  let g4 : PowerSeries R := (1 - PowerSeries.C α * PowerSeries.X) * g3
  have hlhs :
      (1 - PowerSeries.C α * PowerSeries.X) *
        (1 - PowerSeries.C β * PowerSeries.X) *
        (1 - PowerSeries.C (α * D) * PowerSeries.X) *
        (1 - PowerSeries.C (β * D) * PowerSeries.X) *
        localRankinSeries α β D = g4 := by
    simp only [g4, g3, g2, g1, g0, mul_assoc]
  rw [hlhs]
  have hg0 : ∀ n, PowerSeries.coeff n g0 = f n := fun n => PowerSeries.coeff_mk n _
  have hc4 : ∀ n : ℕ, PowerSeries.coeff (n + 4) g4 =
      f (n + 4) - S * (1 + D) * f (n + 3) + (P * (1 + D ^ 2) + S ^ 2 * D) * f (n + 2) -
        P * S * D * (1 + D) * f (n + 1) + P ^ 2 * D ^ 2 * f n := by
    intro n
    simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, S, P]
    ring
  have hrec4 : ∀ n : ℕ,
      f (n + 4) - S * (1 + D) * f (n + 3) + (P * (1 + D ^ 2) + S ^ 2 * D) * f (n + 2) -
        P * S * D * (1 + D) * f (n + 1) + P ^ 2 * D ^ 2 * f n = 0 := by
    intro n
    have hs2 := heckeSeq_rec α β n
    have hs3 := heckeSeq_rec α β (n + 1)
    have hs4 := heckeSeq_rec α β (n + 2)
    have hd2 := geomSum_rec D n
    have hd3 := geomSum_rec D (n + 1)
    have hd4 := geomSum_rec D (n + 2)
    simp only [f, S, P]
    rw [hs4, hs3, hs2, hd4, hd3, hd2]
    ring
  have hf0 : f 0 = 1 := by simp [f, heckeSeq]
  have hf1 : f 1 = (α + β) * (1 + D) := by
    simp only [f, heckeSeq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  have hf2 : f 2 = (α ^ 2 + α * β + β ^ 2) * (1 + D + D ^ 2) := by
    simp only [f, heckeSeq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  have hf3 : f 3 = (α ^ 3 + α ^ 2 * β + α * β ^ 2 + β ^ 3) * (1 + D + D ^ 2 + D ^ 3) := by
    simp only [f, heckeSeq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  ext n
  match n with
  | 0 =>
      simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, hf0, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
  | 1 =>
      simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, hf0, hf1, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
      ring
  | 2 =>
      simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, hf0, hf1, hf2, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
      ring
  | 3 =>
      simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, hf0, hf1, hf2, hf3, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
      ring
  | k + 4 =>
      rw [hc4 k, hrec4 k]
      simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp

/-- Proof of `rankin_selberg_local_euler_identity` (Appendix A.4). -/
theorem rankin_selberg_local_euler_identity_proof :
    (∀ {R : Type u} [CommRing R] (α β a D : R),
      heckeSeq α β 0 = 1 ∧
      heckeSeq α β 1 = α + β ∧
      (∀ e : ℕ, heckeSeq α β (e + 2) = (α + β) * heckeSeq α β (e + 1) - (α * β) * heckeSeq α β e) ∧
      (∀ e : ℕ, heckeSeq a 0 e = a ^ e) ∧
      (1 - PowerSeries.C α * PowerSeries.X) *
        (1 - PowerSeries.C β * PowerSeries.X) *
        (1 - PowerSeries.C (α * D) * PowerSeries.X) *
        (1 - PowerSeries.C (β * D) * PowerSeries.X) *
        localRankinSeries α β D =
        1 - PowerSeries.C (α * β * D) * PowerSeries.X ^ 2 ∧
      (1 - PowerSeries.C a * PowerSeries.X) *
        (1 - PowerSeries.C (a * D) * PowerSeries.X) *
        localRankinSeries a 0 D = 1 ∧
      (1 - PowerSeries.C α * PowerSeries.X) *
        (1 - PowerSeries.C β * PowerSeries.X) *
        localRankinSeries α β 0 = 1) ∧
    (∀ (w j : ℕ), ((-1 : ℤ) ^ w) * ((-1 : ℤ) ^ j) = (-1 : ℤ) ^ (w + j)) ∧
    (∀ (w m : ℕ), 2 ≤ w → w ≤ m → ((w : ℝ) + 1) / 2 < (m : ℝ)) ∧
    (∀ (w : ℕ), 4 ≤ w → ((w : ℝ) + 1) / 2 < (w : ℝ) - 1) ∧
    (((3 : ℝ) + 1) / 2 = (3 : ℝ) - 1) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro R _ α β a D
    refine ⟨by simp [heckeSeq], ?_, heckeSeq_rec α β, heckeSeq_zero_right a,
      localRankinSeries_main_id α β D, ?_, ?_⟩
    · simp only [heckeSeq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring
    · have h := localRankinSeries_main_id a (0 : R) D
      simpa [mul_zero, zero_mul, map_zero, sub_zero, mul_one] using h
    · have h := localRankinSeries_main_id α β (0 : R)
      simpa [mul_zero, zero_mul, map_zero, sub_zero, mul_one] using h
  · intro w j
    rw [pow_add]
  · intro w m hw hwm
    have hw' : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hwm' : (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast hwm
    linarith
  · intro w hw
    have hw' : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith

end ModularLValues
