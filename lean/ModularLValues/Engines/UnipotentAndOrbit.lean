/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ModularLValues.Defs.Core
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.NormNum

/-!
# `K_f`-Multiplicity Closure, Lie-Algebra Goursat, and Unipotent-Orbit Independence

Pure-Mathlib proofs of:
- `kf_multiplicity_closure_and_full_radical_proof` (Proposition 5.3)
- `lie_goursat_and_hodge_off_diagonal_vanishing_proof` (Proposition 5.4)
- `unipotent_orbit_polynomial_vanishing_and_independence_proof` (Section 5.5)
-/

@[expose] public section

namespace ModularLValues

universe u

open scoped BigOperators Matrix TensorProduct

/-! ### Engine 4: Rational `K_f`-Action Descent, Uniform Multiplicity, and Splitting -/

/-- Proof of `kf_multiplicity_closure_and_full_radical`. -/
theorem kf_multiplicity_closure_and_full_radical_proof :
    (∀ {K L V : Type u} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
        [AddCommGroup V] [Module ℚ V] [Module K V] [IsScalarTower ℚ K V]
        (U : Submodule ℚ V),
      (∀ (k : K) (u : V), u ∈ U →
        ((k • u) ⊗ₜ[ℚ] (1 : L)) ∈
          LinearMap.range (LinearMap.rTensor L U.subtype)) →
      ∀ (k : K) (u : V), u ∈ U → k • u ∈ U) ∧
    (∀ {K L U : Type u} [Field K] [Field L] [Algebra K L]
        [AddCommGroup U] [Module K U] [Module.Finite K U],
      Module.finrank L (L ⊗[K] U) = Module.finrank K U) ∧
    (∀ {Emb : Type u} [Fintype Emb] [DecidableEq Emb] [Nonempty Emb] (ν : ℕ) (I : Finset Emb),
      ν ≤ 2 → (∀ σ : Emb, (if σ ∈ I then 2 else 0) = ν) →
      (ν = 0 ∧ I = ∅) ∨ (ν = 2 ∧ I = Finset.univ)) ∧
    (∀ {E : Type u} [AddCommGroup E] [Module ℚ E]
        (π : E →ₗ[ℚ] ℚ) (F_inf : E →ₗ[ℚ] E) (F0E : Submodule ℚ E),
      F_inf.comp F_inf = LinearMap.id → π.comp F_inf = π →
      (∀ x ∈ F0E, F_inf x ∈ F0E) →
      ∀ s : ℚ →ₗ[ℚ] E, π (s 1) = 1 → s 1 ∈ F0E →
        ∃ e : E, e ∈ F0E ∧ F_inf e = e ∧ π e = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L V _ _ _ _ _ _ _ _ U hstab k u hu
    have hinj : Function.Injective (Algebra.linearMap ℚ L) := (algebraMap ℚ L).injective
    rcases LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ L)
      (LinearMap.ker_eq_bot.mpr hinj) with ⟨φ, hφ⟩
    have hφ1 : φ 1 = 1 := by
      have := LinearMap.congr_fun hφ (1 : ℚ)
      simpa using this
    let ψ : V ⊗[ℚ] L →ₗ[ℚ] V :=
      TensorProduct.lift
        { toFun := fun v =>
            { toFun := fun l => φ l • v
              map_add' := fun l1 l2 => by rw [map_add, add_smul]
              map_smul' := fun q l => by
                change φ (q • l) • v = q • (φ l • v)
                rw [map_smul, smul_eq_mul, mul_smul] }
          map_add' := fun v1 v2 => by
            ext l
            change φ l • (v1 + v2) = φ l • v1 + φ l • v2
            exact smul_add (φ l) v1 v2
          map_smul' := fun q v => by
            ext l
            change φ l • (q • v) = q • (φ l • v)
            rw [smul_comm] }
    have hψ_mem : ∀ t : U ⊗[ℚ] L, ψ (LinearMap.rTensor L U.subtype t) ∈ U := by
      intro t
      refine TensorProduct.inductionOn (motive := fun z => ψ (LinearMap.rTensor L U.subtype z) ∈ U)
        t ?_ ?_
      · intro x l
        change φ l • (x : V) ∈ U
        exact U.smul_mem (φ l) x.2
      · intro x y hx hy
        rw [map_add, map_add]
        exact U.add_mem hx hy
    rcases hstab k u hu with ⟨t, ht⟩
    have hmem := hψ_mem t
    rw [ht] at hmem
    change φ (1 : L) • (k • u) ∈ U at hmem
    rwa [hφ1, one_smul] at hmem
  · intro K L U _ _ _ _ _ _
    let b := Module.finBasis K U
    let bL := b.baseChange L
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis bL]
  · intro Emb _ _ hne ν I _ hν
    obtain ⟨σ0⟩ := hne
    by_cases h0 : σ0 ∈ I
    · right
      have hν2 : ν = 2 := by simpa [h0] using (hν σ0).symm
      refine ⟨hν2, ?_⟩
      ext σ
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have h := hν σ
      simp [hnot, hν2] at h
    · left
      have hν0 : ν = 0 := by simpa [h0] using (hν σ0).symm
      refine ⟨hν0, ?_⟩
      ext σ
      simp only [Finset.notMem_empty, iff_false]
      intro hin
      have h := hν σ
      simp [hin, hν0] at h
  · intro E _ _ π F_inf F0E hinv hπF hstabF s hsπ hsF
    refine ⟨(1 / 2 : ℚ) • (s 1 + F_inf (s 1)), ?_, ?_, ?_⟩
    · exact F0E.smul_mem _ (F0E.add_mem hsF (hstabF _ hsF))
    · have hFF : F_inf (F_inf (s 1)) = s 1 := by
        have := LinearMap.congr_fun hinv (s 1)
        simpa using this
      rw [map_smul, map_add, hFF, add_comm]
    · have hπFs : π (F_inf (s 1)) = 1 := by
        have := LinearMap.congr_fun hπF (s 1)
        simpa [hsπ] using this
      rw [map_smul, map_add, hsπ, hπFs]
      norm_num

/-! ### Engine 5: Equivariant Lie-Algebra Goursat and Diagonal vs. Off-Diagonal Vanishing -/

/-- Proof of `lie_goursat_and_hodge_off_diagonal_vanishing`. -/
theorem lie_goursat_and_hodge_off_diagonal_vanishing_proof :
    (∀ {K L₁ L₂ H : Type u} [Field K]
        [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂] [IsLieAbelian L₂]
        (u : LieSubalgebra K (L₁ × L₂))
        (α₁ : H → (L₁ ≃ₗ⁅K⁆ L₁)) (α₂ : H → (L₂ ≃ₗ⁅K⁆ L₂)),
      (∀ x : L₁, ∃ v : L₂, (x, v) ∈ u) →
      (∀ v : L₂, ∃ x : L₁, (x, v) ∈ u) →
      (∀ (h : H) (p : L₁ × L₂), p ∈ u → (α₁ h p.1, α₂ h p.2) ∈ u) →
      let n : LieIdeal K L₂ := goursatKernel u
      let comm : LieIdeal K L₁ := ⁅(⊤ : LieIdeal K L₁), (⊤ : LieIdeal K L₁)⁆
      (∀ (h : H) (v : L₂), v ∈ n → α₂ h v ∈ n) ∧
      ∃ φ : (L₁ ⧸ comm) →ₗ⁅K⁆ (L₂ ⧸ n),
        Function.Surjective φ ∧
        (∀ (x : L₁) (v : L₂), (x, v) ∈ u →
          φ (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk v) ∧
        (∀ (h : H) (x : L₁) (v : L₂), (x, v) ∈ u →
          φ (LieSubmodule.Quotient.mk (α₁ h x)) = LieSubmodule.Quotient.mk (α₂ h v)) ∧
        (φ = 0 → ∀ v : L₂, ((0 : L₁), v) ∈ u)) ∧
    (∀ {A B : Type u} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
        (Apq : ℤ × ℤ → Submodule ℂ A) (Bpq : ℤ × ℤ → Submodule ℂ B)
        (f : A →ₗ[ℂ] B),
      iSup Apq = ⊤ →
      (∀ p q : ℤ, p ≠ q → Apq (p, q) = ⊥) →
      (∀ p : ℤ, Bpq (p, p) = ⊥) →
      (∀ pq : ℤ × ℤ, (Apq pq).map f ≤ Bpq pq) →
      f = 0) := by
  constructor
  · intro K L₁ L₂ H _ _ _ _ _ _ u α₁ α₂ hsurj1 hsurj2 hstab
    set n : LieIdeal K L₂ := goursatKernel u
    set comm : LieIdeal K L₁ := ⁅(⊤ : LieIdeal K L₁), (⊤ : LieIdeal K L₁)⁆
    have hn_inv : ∀ (h : H) (v : L₂), v ∈ n → α₂ h v ∈ n := by
      intro h v hv
      change ((0 : L₁), α₂ h v) ∈ u
      have hmem := hstab h ((0 : L₁), v) hv
      simpa only [map_zero] using hmem
    have hwell : ∀ (x : L₁) (v1 v2 : L₂), (x, v1) ∈ u → (x, v2) ∈ u →
        (LieSubmodule.Quotient.mk v1 : L₂ ⧸ n) = LieSubmodule.Quotient.mk v2 := by
      intro x v1 v2 hv1 hv2
      change Submodule.Quotient.mk v1 = Submodule.Quotient.mk v2
      rw [Submodule.Quotient.eq]
      change ((0 : L₁), v1 - v2) ∈ u
      have hsub := u.sub_mem hv1 hv2
      simpa only [Prod.mk_sub_mk, sub_self] using hsub
    have hq_ab : ∀ a b : L₂ ⧸ n, ⁅a, b⁆ = 0 := by
      intro a b
      rcases Quot.mk_surjective a with ⟨v1, rfl⟩
      rcases Quot.mk_surjective b with ⟨v2, rfl⟩
      change ⁅(LieSubmodule.Quotient.mk v1 : L₂ ⧸ n), LieSubmodule.Quotient.mk v2⁆ = 0
      rw [← LieSubmodule.Quotient.mk_bracket, trivial_lie_zero]
      exact (LieSubmodule.Quotient.mk_eq_zero').mpr n.zero_mem
    let pick : L₁ → L₂ := fun x => Classical.choose (hsurj1 x)
    have hpick : ∀ x : L₁, (x, pick x) ∈ u := fun x => Classical.choose_spec (hsurj1 x)
    let ψ : L₁ →ₗ⁅K⁆ (L₂ ⧸ n) :=
      { toFun := fun x => LieSubmodule.Quotient.mk (pick x)
        map_add' := fun x y => by
          have hadd : (LieSubmodule.Quotient.mk (pick x) : L₂ ⧸ n) +
              LieSubmodule.Quotient.mk (pick y) =
              LieSubmodule.Quotient.mk (pick x + pick y) := rfl
          rw [hadd]
          exact hwell (x + y) (pick (x + y)) (pick x + pick y) (hpick (x + y))
            (by simpa only [Prod.mk_add_mk] using u.add_mem (hpick x) (hpick y))
        map_smul' := fun c x => by
          have hsmul : c • (LieSubmodule.Quotient.mk (pick x) : L₂ ⧸ n) =
              LieSubmodule.Quotient.mk (c • pick x) := rfl
          rw [RingHom.id_apply, hsmul]
          exact hwell (c • x) (pick (c • x)) (c • pick x) (hpick (c • x))
            (by simpa only [Prod.smul_mk] using u.smul_mem c (hpick x))
        map_lie' := fun {x y} => by
          have hlie_mem : (⁅x, y⁆, ⁅pick x, pick y⁆) ∈ u :=
            u.lie_mem (hpick x) (hpick y)
          have h1 : (LieSubmodule.Quotient.mk (pick ⁅x, y⁆) : L₂ ⧸ n) =
              LieSubmodule.Quotient.mk ⁅pick x, pick y⁆ :=
            hwell ⁅x, y⁆ (pick ⁅x, y⁆) ⁅pick x, pick y⁆ (hpick ⁅x, y⁆) hlie_mem
          rw [h1, LieSubmodule.Quotient.mk_bracket] }
    have hψ_val : ∀ (x : L₁) (v : L₂), (x, v) ∈ u →
        ψ x = LieSubmodule.Quotient.mk v := by
      intro x v hxv
      exact hwell x (pick x) v (hpick x) hxv
    have hcomm_ker : comm.toSubmodule ≤ LinearMap.ker ψ.toLinearMap := by
      have hle : comm ≤ ψ.ker := by
        rw [LieSubmodule.lie_le_iff]
        intro x _ y _
        rw [LieHom.mem_ker, LieHom.map_lie]
        exact hq_ab (ψ x) (ψ y)
      intro x hx
      exact LieHom.mem_ker.mp (hle hx)
    let φLin : (L₁ ⧸ comm.toSubmodule) →ₗ[K] (L₂ ⧸ n) :=
      comm.toSubmodule.liftQ ψ.toLinearMap hcomm_ker
    let φ : (L₁ ⧸ comm) →ₗ⁅K⁆ (L₂ ⧸ n) :=
      { φLin with
        map_lie' := fun {a b} => by
          rcases Quot.mk_surjective a with ⟨x, rfl⟩
          rcases Quot.mk_surjective b with ⟨y, rfl⟩
          change ψ ⁅x, y⁆ = ⁅ψ x, ψ y⁆
          exact ψ.map_lie x y }
    have hφ_val : ∀ (x : L₁) (v : L₂), (x, v) ∈ u →
        φ (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk v := by
      intro x v hxv
      change ψ x = LieSubmodule.Quotient.mk v
      exact hψ_val x v hxv
    refine ⟨hn_inv, φ, ?_, hφ_val, ?_, ?_⟩
    · intro q
      rcases Quot.mk_surjective q with ⟨v, rfl⟩
      rcases hsurj2 v with ⟨x, hxv⟩
      exact ⟨LieSubmodule.Quotient.mk x, hφ_val x v hxv⟩
    · intro h x v hxv
      exact hφ_val (α₁ h x) (α₂ h v) (hstab h (x, v) hxv)
    · intro hφ0 v
      rcases hsurj2 v with ⟨x, hxv⟩
      have h0 : (LieSubmodule.Quotient.mk v : L₂ ⧸ n) = 0 := by
        rw [← hφ_val x v hxv, hφ0]
        rfl
      exact (LieSubmodule.Quotient.mk_eq_zero').mp h0
  · intro A B _ _ _ _ Apq Bpq f hspan hdiag hoff hpres
    have hle : iSup Apq ≤ LinearMap.ker f := by
      refine iSup_le fun pq => ?_
      rcases pq with ⟨p, q⟩
      intro x hx
      rw [LinearMap.mem_ker]
      by_cases hpq : p = q
      · subst hpq
        have hfx : f x ∈ Bpq (p, p) := hpres (p, p) (Submodule.mem_map_of_mem hx)
        rw [hoff p] at hfx
        exact (Submodule.mem_bot ℂ).mp hfx
      · rw [hdiag p q hpq] at hx
        rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
    rw [hspan] at hle
    ext a
    exact (LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := a))))

/-! ### Engine 6: Block Translation, Polynomial Vanishing, and Small-Field Orbit Descent -/

private lemma mvpoly_lift_adjoin {K0 : Subfield ℂ} {k m : ℕ} (y : Fin k → ℂ)
    (Q : MvPolynomial (Fin m) (Algebra.adjoin K0 (Set.range y))) :
    ∃ P : MvPolynomial (Fin k ⊕ Fin m) K0,
      ∀ w : Fin m → ℂ,
        MvPolynomial.eval (Sum.elim y w) (MvPolynomial.map (algebraMap K0 ℂ) P) =
          MvPolynomial.eval w (MvPolynomial.map (algebraMap (Algebra.adjoin K0 (Set.range y)) ℂ) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
      have ha : (a : ℂ) ∈ (MvPolynomial.aeval (R := K0) y).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact a.2
      rcases ha with ⟨p, hp⟩
      refine ⟨MvPolynomial.rename Sum.inl p, fun w => ?_⟩
      rw [MvPolynomial.map_rename, MvPolynomial.eval_rename, MvPolynomial.map_C,
        MvPolynomial.eval_C]
      have hcomp : Sum.elim y w ∘ Sum.inl = y := by ext i; rfl
      rw [hcomp, MvPolynomial.eval_map]
      exact hp
  | add Q1 Q2 h1 h2 =>
      rcases h1 with ⟨P1, hP1⟩
      rcases h2 with ⟨P2, hP2⟩
      refine ⟨P1 + P2, fun w => ?_⟩
      simp only [map_add, hP1 w, hP2 w]
  | mul_X Q1 i h1 =>
      rcases h1 with ⟨P1, hP1⟩
      refine ⟨P1 * MvPolynomial.X (Sum.inr i), fun w => ?_⟩
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, Sum.elim_inr, hP1 w]

/-- Proof of `unipotent_orbit_polynomial_vanishing_and_independence`. -/
theorem unipotent_orbit_polynomial_vanishing_and_independence_proof :
    (∀ {R : Type u} [CommRing R] (n m : ℕ)
        (cV : Matrix (Fin n) (Fin n) R) (z v : Fin n → R) (cM : Matrix (Fin m) (Fin m) R),
      blockNv v * blockCW cV z cM = blockCW cV (z + v) cM) ∧
    (∀ (m : ℕ) (x0 : Fin m → ℂ) (Q : MvPolynomial (Fin m) ℂ),
      (∀ v : Fin m → ℂ, MvPolynomial.eval (x0 + v) Q = 0) → Q = 0) ∧
    (∀ (K0 : Subfield ℂ) (k m : ℕ) (y : Fin k → ℂ) (x : Fin m → ℂ),
      (∀ P : MvPolynomial (Fin k ⊕ Fin m) K0,
        MvPolynomial.aeval (Sum.elim y x) P = 0 →
        ∀ v : Fin m → ℂ,
          MvPolynomial.eval (Sum.elim y (x + v)) (MvPolynomial.map (algebraMap K0 ℂ) P) = 0) →
      AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x) ∧
    (∀ (K0 ℬ : Subfield ℂ) (m : ℕ) (x : Fin m → ℂ),
      K0 ≤ ℬ →
      (∀ S : Finset ℬ, ∃ (k : ℕ) (y : Fin k → ℂ),
        (∀ c ∈ S, (c : ℂ) ∈ IntermediateField.adjoin K0 (Set.range y)) ∧
        AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x) →
      AlgebraicIndependent ℬ x) ∧
    (∀ {ι ι' : Type u} (ℬ : Subfield ℂ) (f : ι → ℂ),
      AlgebraicIndependent ℬ f →
      (∀ (g : ι' → ι), Function.Injective g → AlgebraicIndependent ℬ (f ∘ g)) ∧
      (∀ (σ : ι' ≃ ι) (lam : ι' → ℂ),
        (∀ i : ι', lam i ∈ ℬ ∧ lam i ≠ 0) →
        AlgebraicIndependent ℬ (fun i => lam i * f (σ i)))) := by
  have hvanish : ∀ (m : ℕ) (x0 : Fin m → ℂ) (Q : MvPolynomial (Fin m) ℂ),
      (∀ v : Fin m → ℂ, MvPolynomial.eval (x0 + v) Q = 0) → Q = 0 := by
    intro m x0 Q hQ
    apply MvPolynomial.funext
    intro w
    have hv := hQ (w - x0)
    have hadd : x0 + (w - x0) = w := by ext i; simp
    rw [hadd] at hv
    simpa using hv
  refine ⟨?_, hvanish, ?_, ?_, ?_⟩
  · intro R _ n m cV z v cM
    unfold blockNv blockCW unipBlock extBlock
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    congr 1
  · intro K0 k m y x horbit
    rw [IntermediateField.algebraicIndependent_adjoin_iff]
    rw [algebraicIndependent_iff]
    intro Q hQ
    rcases mvpoly_lift_adjoin y Q with ⟨P, hP⟩
    have hP0 : MvPolynomial.aeval (Sum.elim y x) P = 0 := by
      have h1 : MvPolynomial.aeval (Sum.elim y x) P =
          MvPolynomial.eval (Sum.elim y x) (MvPolynomial.map (algebraMap K0 ℂ) P) := by
        rw [MvPolynomial.eval_map]; rfl
      rw [h1, hP x, MvPolynomial.eval_map]
      exact hQ
    have hQmap0 : MvPolynomial.map (algebraMap (Algebra.adjoin K0 (Set.range y)) ℂ) Q = 0 := by
      apply hvanish m x
      intro v
      rw [← hP (x + v)]
      exact horbit P hP0 v
    exact MvPolynomial.map_injective (algebraMap (Algebra.adjoin K0 (Set.range y)) ℂ)
      Subtype.val_injective (by simpa using hQmap0)
  · intro K0 ℬ m x _ hcov
    rw [algebraicIndependent_iff]
    intro Q hQ
    let S : Finset ℬ := Q.support.image Q.coeff
    rcases hcov S with ⟨k, y, hS, hind⟩
    let L := IntermediateField.adjoin K0 (Set.range y)
    have hcoeff_mem : ∀ d : Fin m →₀ ℕ, (Q.coeff d : ℂ) ∈ L := by
      intro d
      by_cases hd : d ∈ Q.support
      · exact hS (Q.coeff d) (Finset.mem_image_of_mem Q.coeff hd)
      · have h0 : Q.coeff d = 0 := (MvPolynomial.notMem_support_iff).mp hd
        rw [h0]
        exact L.zero_mem
    let Q' : MvPolynomial (Fin m) L :=
      ∑ d ∈ Q.support, MvPolynomial.monomial d ⟨(Q.coeff d : ℂ), hcoeff_mem d⟩
    have hmap_eq : MvPolynomial.map (algebraMap L ℂ) Q' =
        MvPolynomial.map (algebraMap ℬ ℂ) Q := by
      conv_rhs => rw [Q.as_sum]
      simp only [Q', map_sum, MvPolynomial.map_monomial]
      rfl
    have hQ'0 : MvPolynomial.aeval x Q' = 0 := by
      have h1 : MvPolynomial.aeval x Q' =
          MvPolynomial.eval x (MvPolynomial.map (algebraMap L ℂ) Q') := by
        rw [MvPolynomial.eval_map]; rfl
      rw [h1, hmap_eq, MvPolynomial.eval_map]
      exact hQ
    have hQ'_zero : Q' = 0 := (algebraicIndependent_iff.mp hind) Q' hQ'0
    have hQmap0 : MvPolynomial.map (algebraMap ℬ ℂ) Q = 0 := by
      rw [← hmap_eq, hQ'_zero, map_zero]
    exact MvPolynomial.map_injective (algebraMap ℬ ℂ) Subtype.val_injective
      (by simpa using hQmap0)
  · intro ι ι' ℬ f hf
    constructor
    · intro g hg
      exact hf.comp g hg
    · intro σ lam hlam
      have hfσ : AlgebraicIndependent ℬ (f ∘ σ) := hf.comp σ σ.injective
      rw [algebraicIndependent_iff]
      intro Q hQ
      let c : ι' → ℬ := fun i => ⟨lam i, (hlam i).1⟩
      let cInv : ι' → ℬ := fun i => (c i)⁻¹
      have hc_ne : ∀ i : ι', c i ≠ 0 := fun i h =>
        (hlam i).2 (congr_arg Subtype.val h)
      let fwd : MvPolynomial ι' ℬ →ₐ[ℬ] MvPolynomial ι' ℬ :=
        MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i)
      let bwd : MvPolynomial ι' ℬ →ₐ[ℬ] MvPolynomial ι' ℬ :=
        MvPolynomial.aeval (fun i => MvPolynomial.C (cInv i) * MvPolynomial.X i)
      have hfwd_comp : (MvPolynomial.aeval (f ∘ σ)).comp fwd =
          MvPolynomial.aeval (fun i => lam i * f (σ i)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [fwd, c]
        left
        rfl
      have hfwd_eval : MvPolynomial.aeval (f ∘ σ) (fwd Q) =
          MvPolynomial.aeval (fun i => lam i * f (σ i)) Q :=
        AlgHom.congr_fun hfwd_comp Q
      have hfwd_zero : fwd Q = 0 :=
        (algebraicIndependent_iff.mp hfσ) (fwd Q) (hfwd_eval.trans hQ)
      have hbwd_fwd : bwd (fwd Q) = Q := by
        have hcomp : bwd.comp fwd = AlgHom.id ℬ (MvPolynomial ι' ℬ) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, MvPolynomial.aeval_X,
            map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, ← map_mul, mul_comm (c i), inv_mul_cancel₀ (hc_ne i), map_one, one_mul]
        exact AlgHom.congr_fun hcomp Q
      rw [← hbwd_fwd, hfwd_zero, map_zero]

end ModularLValues
