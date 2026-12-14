-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.Ring

/-! # Unipotent-orbit algebraic independence and affine-linear transcendence-degree classification

This standalone formalization extends the transcendence-theoretic core in
Section 5.5 (Proof of Theorems 1.1 and 1.2) and Corollary 1.5(2) (Section 6) of
*All Non-Critical Modular L-Values Are Algebraically Independent Over Pure
Geometric and Mixed Tate Periods*.

It establishes four coupled, unconditional pure-Mathlib results:
1. **Faithful block unipotent translation representation** (over any
   commutative ring `R` and any block dimensions `m, n : ℕ`): `v ↦ blockNv v`
   is an injective homomorphism from the additive group `(Fin m → R, +)` into
   the multiplicative unit group of block matrices over `R`, acting on
   block-upper-triangular comparison matrices `blockCW cV z cM` by exact
   coordinate translation `blockNv v * blockCW cV z cM = blockCW cV (z + v) cM`
   while fixing both `cV` and `cM`.
2. **Exact three-way orbit-invariance characterization over small subfields
   `K₀(y)`** (over any field `E`, any subfield `K₀ ≤ E`, any possibly
   dependent finite base tuple `y : Fin k → E`, any `x : Fin m → E`, and any
   family `S : Fin m → Set E` with each `S i` infinite — forcing `E` infinite
   whenever `m > 0`, e.g., `ℚ^m` or `ℤ^m` in characteristic zero, or `E^m` over
   any infinite field): `AlgebraicIndependent (IntermediateField.adjoin K₀ (Set.range y)) x`
   holds if and only if every `K₀`-polynomial vanishing at `(y, x)` vanishes on
   the full translated `x`-fiber `(y, x + v)` (`v : Fin m → E`, with `y`
   fixed), and if and only if it vanishes on the Zariski-dense grid `(y, x + v)`
   in the translated `x`-fiber for all `v` with `∀ i, v i ∈ S i`.
3. **Exact finite-coverage base-field descent** (for any intermediate base
   subfield `K₀ ≤ ℬ ≤ E`, including base fields of arbitrary or uncountable
   transcendence degree over `K₀`, and any family `S : Fin m → Set E` with each
   `S i` infinite): `AlgebraicIndependent ℬ x` holds if and only if every
   finite subset `F ⊆ ℬ` is contained in `K₀(y)` for some finite tuple
   `y : Fin k → E` satisfying `OrbitInvariantOn K₀ y x S`.
4. **Affine-linear transcendence-degree rank law and sharp independence
   classification** (for any field extension `E / K`, any algebraically
   independent inputs `x : Fin t → E` over `K`, any matrix
   `α : Matrix (Fin s) (Fin t) K`, and any shift `β : Fin s → K`):
   - `Algebra.trdeg K (IntermediateField.adjoin K (Set.range (affineComb α β x))) = α.rank`,
   - `AlgebraicIndependent K (affineComb α β x) ↔ LinearIndependent K (fun a : Fin s => α a)`,
   - `LinearIndependent K (fun a : Fin s => α a) ↔ α.rank = s`.

This comparison covers the algebraic orbit-transfer engine of Section 5.5 and
the algebraic rank law in Corollary 1.5(2). The geometric Mumford–Tate group
`MT(W)`, `G_ℚ`-normality, `K_f`-multiplicity closure, Lie-algebra Goursat
inside `MHS_ℚ`, Deligne/Beilinson modular regulators, Carlson period
extraction, the geometric period-orbit input, and the actual modular `L`-value
specializations of Theorems 1.1–1.2 and Corollaries 1.3–1.5(1)–(2) remain
outside this comparison.
-/

@[expose] public section

namespace UnipotentOrbit

universe u

open scoped BigOperators Matrix

/-- Index type `(Fin m ⊕ Unit) ⊕ Fin n` for block comparison matrices
`diag([[cV, z], [0, 1]], cM)` of a fiber-product extension plus base realization. -/
abbrev BlockIdx (m n : ℕ) := (Fin m ⊕ Unit) ⊕ Fin n

/-- Upper-triangular extension block `[[cV, z], [0, 1]]` on `Fin m ⊕ Unit`. -/
def extBlock {R : Type*} [CommRing R] {m : ℕ}
    (cV : Matrix (Fin m) (Fin m) R) (z : Fin m → R) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) R :=
  Matrix.fromBlocks cV (Matrix.of fun i (_ : Unit) => z i) 0 1

/-- Unipotent translation block `[[1, v], [0, 1]]` on `Fin m ⊕ Unit`. -/
def unipBlock {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) R :=
  Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) => v i) 0 1

/-- Full block comparison matrix `diag([[cV, z], [0, 1]], cM)`. -/
def blockCW {R : Type*} [CommRing R] {m n : ℕ}
    (cV : Matrix (Fin m) (Fin m) R) (z : Fin m → R) (cM : Matrix (Fin n) (Fin n) R) :
    Matrix (BlockIdx m n) (BlockIdx m n) R :=
  Matrix.fromBlocks (extBlock cV z) 0 0 cM

/-- Full block unipotent translation matrix `diag([[1, v], [0, 1]], 1)`. -/
def blockNv {R : Type*} [CommRing R] {m n : ℕ} (v : Fin m → R) :
    Matrix (BlockIdx m n) (BlockIdx m n) R :=
  Matrix.fromBlocks (unipBlock v) 0 0 1

/-- Orbit invariance of `K₀`-polynomial relations on `(y, x)` under coordinate
translations `x ↦ x + v` with `v i ∈ S i` for every `i : Fin m`. -/
def OrbitInvariantOn {E : Type*} [Field E] (K0 : Subfield E) {k m : ℕ}
    (y : Fin k → E) (x : Fin m → E) (S : Fin m → Set E) : Prop :=
  ∀ P : MvPolynomial (Fin k ⊕ Fin m) K0,
    MvPolynomial.aeval (Sum.elim y x) P = 0 →
    ∀ v : Fin m → E, (∀ i : Fin m, v i ∈ S i) →
      MvPolynomial.aeval (Sum.elim y (x + v)) P = 0

/-- Finite `K`-affine-linear combinations `μ_a = ∑_b α_{ab} x_b + β_a`. -/
def affineComb {K E : Type*} [Field K] [Field E] [Algebra K E] {s t : ℕ}
    (α : Matrix (Fin s) (Fin t) K) (β : Fin s → K) (x : Fin t → E) (a : Fin s) : E :=
  (∑ b : Fin t, algebraMap K E (α a b) * x b) + algebraMap K E (β a)

/-! ### Part 1 Helpers: Block Unipotent Translation Representation -/

private lemma unipBlock_zero {R : Type*} [CommRing R] {m : ℕ} :
    unipBlock (R := R) (0 : Fin m → R) = 1 := by
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
    simp [unipBlock, Matrix.fromBlocks, Matrix.one_apply]

private lemma unipBlock_add {R : Type*} [CommRing R] {m : ℕ} (v1 v2 : Fin m → R) :
    unipBlock (v1 + v2) = unipBlock v1 * unipBlock v2 := by
  unfold unipBlock
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i u
  simp [add_comm]

private lemma blockNv_zero {R : Type*} [CommRing R] {m n : ℕ} :
    blockNv (R := R) (m := m) (n := n) 0 = 1 := by
  unfold blockNv
  rw [unipBlock_zero]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

private lemma blockNv_add {R : Type*} [CommRing R] {m n : ℕ} (v1 v2 : Fin m → R) :
    blockNv (R := R) (m := m) (n := n) (v1 + v2) =
      blockNv (R := R) (m := m) (n := n) v1 * blockNv (R := R) (m := m) (n := n) v2 := by
  unfold blockNv
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
    ← unipBlock_add]

private lemma blockNv_injective {R : Type*} [CommRing R] {m n : ℕ} :
    Function.Injective (blockNv (R := R) (m := m) (n := n)) := by
  intro v1 v2 h
  ext i
  have hij := congrArg (fun M : Matrix (BlockIdx m n) (BlockIdx m n) R =>
    M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ()))) h
  simpa [blockNv, unipBlock, Matrix.fromBlocks] using hij

private lemma blockNv_mul_blockCW {R : Type*} [CommRing R] {m n : ℕ}
    (cV : Matrix (Fin m) (Fin m) R) (z v : Fin m → R) (cM : Matrix (Fin n) (Fin n) R) :
    blockNv v * blockCW cV z cM = blockCW cV (z + v) cM := by
  unfold blockNv blockCW unipBlock extBlock
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  congr 1

/-! ### Part 2 Helpers: Zariski-Dense Infinite-Grid Vanishing & Orbit Transfer -/

private lemma poly_eq_zero_of_eval_infinite {E : Type*} [Field E]
    (g : Polynomial E) (T : Set E) (hT : T.Infinite) (hg : ∀ a ∈ T, g.eval a = 0) :
    g = 0 := by
  classical
  by_contra hne
  have hsub : T ⊆ (g.roots.toFinset : Set E) := by
    intro a ha
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hg a ha
  exact hT (g.roots.toFinset.finite_toSet.subset hsub)

private lemma mvpoly_eq_zero_of_eval_grid {E : Type*} [Field E] :
    ∀ (m : ℕ) (S : Fin m → Set E), (∀ i : Fin m, (S i).Infinite) →
      ∀ Q : MvPolynomial (Fin m) E,
        (∀ w : Fin m → E, (∀ i : Fin m, w i ∈ S i) → MvPolynomial.eval w Q = 0) →
        Q = 0
  | 0, _, _, Q, hQ => by
      have h0 : MvPolynomial.eval Fin.elim0 Q = 0 := hQ Fin.elim0 (fun i => Fin.elim0 i)
      ext d
      have hd : d = 0 := by ext i; exact Fin.elim0 i
      subst hd
      have hconst : MvPolynomial.eval Fin.elim0 Q = Q.coeff 0 := by
        rw [MvPolynomial.eval_eq']
        have hsupp : Q.support ⊆ {0} := by
          intro e _
          rw [Finset.mem_singleton]
          ext i
          exact Fin.elim0 i
        rw [Finset.sum_subset hsupp]
        · simp
        · intro e _ he
          simp [(MvPolynomial.notMem_support_iff).mp he]
      simp [← hconst, h0]
  | m + 1, S, hS, Q, hQ => by
      let f : Polynomial (MvPolynomial (Fin m) E) := MvPolynomial.finSuccEquiv E m Q
      have hf : f = 0 := by
        refine Polynomial.ext fun k => ?_
        rw [Polynomial.coeff_zero]
        apply mvpoly_eq_zero_of_eval_grid m (fun i => S i.succ) (fun i => hS i.succ)
        intro w' hw'
        let g : Polynomial E := f.map (MvPolynomial.eval w')
        have hg0 : g = 0 := by
          apply poly_eq_zero_of_eval_infinite g (S 0) (hS 0)
          intro a ha
          have hmem : ∀ i : Fin (m + 1), (Fin.cons (α := fun _ => E) a w') i ∈ S i := by
            intro i
            refine Fin.cases ?_ ?_ i
            · exact ha
            · intro j; exact hw' j
          have heval := hQ (Fin.cons (α := fun _ => E) a w') hmem
          have hconv : MvPolynomial.eval (Fin.cons (α := fun _ => E) a w') Q =
              Polynomial.eval a (Polynomial.map (MvPolynomial.eval w')
                (MvPolynomial.finSuccEquiv E m Q)) := by
            simpa [Polynomial.eval_map] using
              (MvPolynomial.eval_eq_eval_mv_eval' (s := w') (y := a) (f := Q))
          rw [← hconv]
          exact heval
        have hcoeff := congrArg (fun p : Polynomial E => p.coeff k) hg0
        simpa [g, Polynomial.coeff_map] using hcoeff
      exact (MvPolynomial.finSuccEquiv E m).injective (by simpa [f] using hf)

private lemma mvpoly_eq_zero_of_eval_shift_grid {E : Type*} [Field E] {m : ℕ}
    (x : Fin m → E) (S : Fin m → Set E) (hS : ∀ i : Fin m, (S i).Infinite)
    (Q : MvPolynomial (Fin m) E)
    (hQ : ∀ v : Fin m → E, (∀ i : Fin m, v i ∈ S i) → MvPolynomial.eval (x + v) Q = 0) :
    Q = 0 := by
  let T : Fin m → Set E := fun i => (fun t => x i + t) '' S i
  have hT : ∀ i : Fin m, (T i).Infinite := fun i =>
    (hS i).image (fun a _ b _ hab => add_left_cancel hab)
  apply mvpoly_eq_zero_of_eval_grid m T hT Q
  intro w hw
  have hv_mem : ∀ i : Fin m, (w - x) i ∈ S i := by
    intro i
    rcases hw i with ⟨t, ht, hxt⟩
    have : w i - x i = t := by rw [← hxt]; ring
    simpa [Pi.sub_apply, this] using ht
  have hadd : x + (w - x) = w := by ext i; simp
  rw [← hadd]
  exact hQ (w - x) hv_mem

private lemma mvpoly_lift_adjoin {E : Type*} [Field E] {K0 : Subfield E} {k m : ℕ}
    (y : Fin k → E)
    (Q : MvPolynomial (Fin m) (Algebra.adjoin K0 (Set.range y))) :
    ∃ P : MvPolynomial (Fin k ⊕ Fin m) K0,
      ∀ w : Fin m → E,
        MvPolynomial.aeval (Sum.elim y w) P =
          MvPolynomial.eval w (MvPolynomial.map (algebraMap (Algebra.adjoin K0 (Set.range y)) E) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
      have ha : (a : E) ∈ (MvPolynomial.aeval (R := K0) y).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact a.2
      rcases ha with ⟨p, hp⟩
      refine ⟨MvPolynomial.rename Sum.inl p, fun w => ?_⟩
      rw [MvPolynomial.aeval_rename, MvPolynomial.map_C, MvPolynomial.eval_C]
      have hcomp : Sum.elim y w ∘ Sum.inl = y := by ext i; rfl
      rw [hcomp]
      exact hp
  | add Q1 Q2 h1 h2 =>
      rcases h1 with ⟨P1, hP1⟩
      rcases h2 with ⟨P2, hP2⟩
      refine ⟨P1 + P2, fun w => ?_⟩
      simp only [map_add, hP1 w, hP2 w]
  | mul_X Q1 i h1 =>
      rcases h1 with ⟨P1, hP1⟩
      refine ⟨P1 * MvPolynomial.X (Sum.inr i), fun w => ?_⟩
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X,
        Sum.elim_inr, hP1 w]

private lemma orbit_to_indep {E : Type*} [Field E] (K0 : Subfield E) {k m : ℕ}
    (y : Fin k → E) (x : Fin m → E) (S : Fin m → Set E)
    (hS : ∀ i : Fin m, (S i).Infinite)
    (horbit : OrbitInvariantOn K0 y x S) :
    AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x := by
  rw [IntermediateField.algebraicIndependent_adjoin_iff]
  rw [algebraicIndependent_iff]
  intro Q hQ
  rcases mvpoly_lift_adjoin y Q with ⟨P, hP⟩
  have hP0 : MvPolynomial.aeval (Sum.elim y x) P = 0 := by
    rw [hP x, MvPolynomial.eval_map]
    exact hQ
  have hQmap0 : MvPolynomial.map (algebraMap (Algebra.adjoin K0 (Set.range y)) E) Q = 0 := by
    apply mvpoly_eq_zero_of_eval_shift_grid x S hS
    intro v hv
    rw [← hP (x + v)]
    exact horbit P hP0 v hv
  exact MvPolynomial.map_injective (algebraMap (Algebra.adjoin K0 (Set.range y)) E)
    Subtype.val_injective (by simpa using hQmap0)

private lemma indep_to_orbit_univ {E : Type*} [Field E] (K0 : Subfield E) {k m : ℕ}
    (y : Fin k → E) (x : Fin m → E)
    (hind : AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x) :
    OrbitInvariantOn K0 y x (fun _ => Set.univ) := by
  let L := IntermediateField.adjoin K0 (Set.range y)
  let Ψ : MvPolynomial (Fin k ⊕ Fin m) K0 →ₐ[K0] MvPolynomial (Fin m) L :=
    MvPolynomial.aeval
      (Sum.elim
        (fun j : Fin k => MvPolynomial.C ⟨y j, IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩⟩)
        (fun i : Fin m => MvPolynomial.X i))
  have hcomp : ∀ w : Fin m → E,
      ((MvPolynomial.aeval (R := L) w).restrictScalars K0).comp Ψ =
        MvPolynomial.aeval (R := K0) (Sum.elim y w) := by
    intro w
    apply MvPolynomial.algHom_ext
    rintro (j | i) <;> simp [Ψ, L]
  intro P hP v _
  have hΨ0 : MvPolynomial.aeval (R := L) x (Ψ P) = 0 := by
    have h1 := AlgHom.congr_fun (hcomp x) P
    simpa using h1.trans hP
  have hPzero : Ψ P = 0 := (algebraicIndependent_iff.mp hind) (Ψ P) hΨ0
  have h2 := AlgHom.congr_fun (hcomp (x + v)) P
  rw [← h2]
  change MvPolynomial.aeval (R := L) (x + v) (Ψ P) = 0
  rw [hPzero, map_zero]

/-! ### Part 3 Helpers: Exact Finite-Coverage Base-Field Descent -/

private lemma indep_of_finite_coverage {E : Type*} [Field E] (K0 ℬ : Subfield E) {m : ℕ}
    (x : Fin m → E) (S : Fin m → Set E) (hS : ∀ i : Fin m, (S i).Infinite)
    (hcov : ∀ F : Finset ℬ, ∃ (k : ℕ) (y : Fin k → E),
      (∀ c ∈ F, (c : E) ∈ IntermediateField.adjoin K0 (Set.range y)) ∧
      OrbitInvariantOn K0 y x S) :
    AlgebraicIndependent ℬ x := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  let F : Finset ℬ := Q.support.image Q.coeff
  rcases hcov F with ⟨k, y, hF, horbit⟩
  have hind := orbit_to_indep K0 y x S hS horbit
  let L := IntermediateField.adjoin K0 (Set.range y)
  have hcoeff_mem : ∀ d : Fin m →₀ ℕ, (Q.coeff d : E) ∈ L := by
    intro d
    by_cases hd : d ∈ Q.support
    · exact hF (Q.coeff d) (Finset.mem_image_of_mem Q.coeff hd)
    · have h0 : Q.coeff d = 0 := (MvPolynomial.notMem_support_iff).mp hd
      rw [h0]
      exact L.zero_mem
  let Q' : MvPolynomial (Fin m) L :=
    ∑ d ∈ Q.support, MvPolynomial.monomial d ⟨(Q.coeff d : E), hcoeff_mem d⟩
  have hmap_eq : MvPolynomial.map (algebraMap L E) Q' =
      MvPolynomial.map (algebraMap ℬ E) Q := by
    conv_rhs => rw [Q.as_sum]
    simp only [Q', map_sum, MvPolynomial.map_monomial]
    rfl
  have hQ'0 : MvPolynomial.aeval x Q' = 0 := by
    have h1 : MvPolynomial.aeval x Q' =
        MvPolynomial.eval x (MvPolynomial.map (algebraMap L E) Q') := by
      rw [MvPolynomial.eval_map]; rfl
    rw [h1, hmap_eq, MvPolynomial.eval_map]
    exact hQ
  have hQ'_zero : Q' = 0 := (algebraicIndependent_iff.mp hind) Q' hQ'0
  have hQmap0 : MvPolynomial.map (algebraMap ℬ E) Q = 0 := by
    rw [← hmap_eq, hQ'_zero, map_zero]
  exact MvPolynomial.map_injective (algebraMap ℬ E) Subtype.val_injective
    (by simpa using hQmap0)

private lemma finite_coverage_of_indep {E : Type*} [Field E] (K0 ℬ : Subfield E) {m : ℕ}
    (x : Fin m → E) (S : Fin m → Set E) (hK0B : K0 ≤ ℬ)
    (hind : AlgebraicIndependent ℬ x) :
    ∀ F : Finset ℬ, ∃ (k : ℕ) (y : Fin k → E),
      (∀ c ∈ F, (c : E) ∈ IntermediateField.adjoin K0 (Set.range y)) ∧
      OrbitInvariantOn K0 y x S := by
  intro F
  let e : Fin F.card ≃ F := F.equivFin.symm
  let y : Fin F.card → E := fun j => ((e j : ℬ) : E)
  refine ⟨F.card, y, ?_, ?_⟩
  · intro c hc
    have hmem : (c : E) ∈ Set.range y :=
      ⟨e.symm ⟨c, hc⟩, by simp [y]⟩
    exact IntermediateField.subset_adjoin K0 _ hmem
  · let L := IntermediateField.adjoin K0 (Set.range y)
    have hL_le : L.toSubfield ≤ ℬ := by
      intro a ha
      have hsub : L ≤ IntermediateField.adjoin K0 (ℬ : Set E) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact IntermediateField.subset_adjoin K0 (ℬ : Set E) (e j).1.2
      have hmem : a ∈ IntermediateField.adjoin K0 (ℬ : Set E) := hsub ha
      let ℬ' : IntermediateField K0 E :=
        { ℬ with
          algebraMap_mem' := fun r => hK0B r.2 }
      have hle' : IntermediateField.adjoin K0 (ℬ : Set E) ≤ ℬ' := by
        rw [IntermediateField.adjoin_le_iff]
        intro b hb
        exact hb
      exact hle' hmem
    have hindL : AlgebraicIndependent L x := by
      rw [algebraicIndependent_iff]
      intro P hP
      let ι : L →+* ℬ :=
        { toFun := fun a => ⟨a.1, hL_le a.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hP'0 : MvPolynomial.aeval x (MvPolynomial.map ι P) = 0 := by
        have h1 : MvPolynomial.aeval x (MvPolynomial.map ι P) = MvPolynomial.aeval x P := by
          rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          rfl
        rw [h1]
        exact hP
      have hmap0 : MvPolynomial.map ι P = 0 := (algebraicIndependent_iff.mp hind) _ hP'0
      have hι_inj : Function.Injective ι := fun a b hab =>
        Subtype.ext (congrArg (Subtype.val : ℬ → E) hab)
      exact MvPolynomial.map_injective ι hι_inj (by simpa using hmap0)
    intro P hP v _
    exact indep_to_orbit_univ K0 y x hindL P hP v (fun _ => Set.mem_univ _)

/-! ### Part 4 Helpers: Affine-Linear Transcendence-Degree Rank Law & Sharp Independence -/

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

private lemma algebraicIndependent_add_const {K E : Type u} [Field K] [Field E] [Algebra K E]
    {s : ℕ} (y : Fin s → E) (β : Fin s → K) (hy : AlgebraicIndependent K y) :
    AlgebraicIndependent K (fun a : Fin s => y a + algebraMap K E (β a)) := by
  let Φ : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
    MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (β a))
  let Ψ : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
    MvPolynomial.aeval (fun a => MvPolynomial.X a - MvPolynomial.C (β a))
  have hleft : ∀ P : MvPolynomial (Fin s) K, Ψ (Φ P) = P := by
    have hcomp : Ψ.comp Φ = AlgHom.id K (MvPolynomial (Fin s) K) := by
      apply MvPolynomial.algHom_ext
      intro a
      simp [Φ, Ψ]
    intro P
    exact AlgHom.congr_fun hcomp P
  have haeval : ∀ P : MvPolynomial (Fin s) K,
      MvPolynomial.aeval y (Φ P) = MvPolynomial.aeval (fun a => y a + algebraMap K E (β a)) P := by
    have hcomp : (MvPolynomial.aeval y).comp Φ =
        MvPolynomial.aeval (fun a => y a + algebraMap K E (β a)) := by
      apply MvPolynomial.algHom_ext
      intro a
      simp [Φ]
    intro P
    exact AlgHom.congr_fun hcomp P
  rw [algebraicIndependent_iff]
  intro P hP
  have hΦ0 : Φ P = 0 := (algebraicIndependent_iff.mp hy) (Φ P) (by rw [haeval, hP])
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

private lemma affine_trdeg_rank {K E : Type u} [Field K] [Field E] [Algebra K E]
    (s t : ℕ) (x : Fin t → E) (α : Matrix (Fin s) (Fin t) K) (β : Fin s → K)
    (hx : AlgebraicIndependent K x) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (affineComb α β x))) =
      (α.rank : Cardinal.{u}) := by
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

private lemma linearIndependent_rows_iff_rank_eq {K : Type u} [Field K]
    {s t : ℕ} (α : Matrix (Fin s) (Fin t) K) :
    LinearIndependent K (fun a : Fin s => α a) ↔ α.rank = s := by
  have htr : α.rank = Module.finrank K (LinearMap.range αᵀ.mulVecLin) := by
    have := Matrix.rank_transpose α
    simpa [Matrix.rank] using this.symm
  have hker_iff : LinearIndependent K (fun a : Fin s => α a) ↔
      LinearMap.ker αᵀ.mulVecLin = ⊥ := by
    rw [Fintype.linearIndependent_iff, LinearMap.ker_eq_bot']
    constructor
    · intro h c hc
      ext a
      apply h c
      ext b
      have hb := congrFun hc b
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hb
    · intro h c hc a
      have h0 : c = 0 := h c (by
        ext b
        have hb := congrFun hc b
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hb)
      exact congrFun h0 a
  rw [hker_iff, htr]
  have hnull := LinearMap.finrank_range_add_finrank_ker αᵀ.mulVecLin
  have hdom : Module.finrank K (Fin s → K) = s := by simp
  rw [hdom] at hnull
  constructor
  · intro hbot
    rw [hbot, finrank_bot, add_zero] at hnull
    exact hnull
  · intro hrank
    have hker0 : Module.finrank K (LinearMap.ker αᵀ.mulVecLin) = 0 := by omega
    exact (Submodule.finrank_eq_zero).mp hker0

private lemma affine_indep_iff_rows_indep {K E : Type u} [Field K] [Field E] [Algebra K E]
    (s t : ℕ) (x : Fin t → E) (α : Matrix (Fin s) (Fin t) K) (β : Fin s → K)
    (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K (affineComb α β x) ↔
      LinearIndependent K (fun a : Fin s => α a) := by
  constructor
  · intro haff
    rw [Fintype.linearIndependent_iff]
    intro c hc a0
    let P : MvPolynomial (Fin s) K :=
      (∑ a : Fin s, MvPolynomial.C (c a) * MvPolynomial.X a) -
        MvPolynomial.C (∑ a : Fin s, c a * β a)
    have hP0 : MvPolynomial.aeval (affineComb α β x) P = 0 := by
      simp only [P, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        affineComb]
      have hsum : ∑ a : Fin s, algebraMap K E (c a) *
          ((∑ b : Fin t, algebraMap K E (α a b) * x b) + algebraMap K E (β a)) =
          ∑ a : Fin s, algebraMap K E (c a) * algebraMap K E (β a) := by
        calc ∑ a : Fin s, algebraMap K E (c a) *
              ((∑ b : Fin t, algebraMap K E (α a b) * x b) + algebraMap K E (β a))
            = (∑ a : Fin s, ∑ b : Fin t, algebraMap K E (c a * α a b) * x b) +
                ∑ a : Fin s, algebraMap K E (c a) * algebraMap K E (β a) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [mul_add, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [map_mul, mul_assoc]
          _ = (∑ b : Fin t, algebraMap K E (∑ a : Fin s, c a * α a b) * x b) +
                ∑ a : Fin s, algebraMap K E (c a) * algebraMap K E (β a) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [map_sum, Finset.sum_mul]
          _ = ∑ a : Fin s, algebraMap K E (c a) * algebraMap K E (β a) := by
              have hzero : ∀ b : Fin t, ∑ a : Fin s, c a * α a b = 0 := fun b => by
                have hb := congrFun hc b
                simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hb
              simp [hzero]
      rw [hsum, sub_eq_zero]
    have hPzero : P = 0 := (algebraicIndependent_iff.mp haff) P hP0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin s) K =>
      q.coeff (Finsupp.single a0 1)) hPzero
    have hne0 : (0 : Fin s →₀ ℕ) ≠ Finsupp.single a0 1 := by
      intro h
      have := Finsupp.ext_iff.mp h a0
      simp at this
    have hval : P.coeff (Finsupp.single a0 1) = c a0 := by
      simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hC0 : (if (0 : Fin s →₀ ℕ) = Finsupp.single a0 1 then ∑ a : Fin s, c a * β a else 0) = 0 := by
        simp [hne0]
      rw [hC0, sub_zero]
      rw [Finset.sum_eq_single a0]
      · simp
      · intro a _ hne
        have : Finsupp.single a 1 ≠ Finsupp.single a0 1 := by
          intro heq
          have := Finsupp.ext_iff.mp heq a
          simp [hne] at this
        simp [this]
      · intro h; exact (h (Finset.mem_univ a0)).elim
    simp only [hval, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact hcoeff
  · intro hlin
    have hker : LinearMap.ker αᵀ.mulVecLin = ⊥ := by
      rw [Fintype.linearIndependent_iff] at hlin
      rw [LinearMap.ker_eq_bot']
      intro c hc
      ext a
      apply hlin c
      ext b
      have hb := congrFun hc b
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hb
    rcases LinearMap.exists_leftInverse_of_injective αᵀ.mulVecLin hker with ⟨L, hL⟩
    let N : Matrix (Fin t) (Fin s) K := fun b a => L (Pi.single b 1) a
    have hαN : α * N = 1 := by
      ext a1 a2
      have hvec : ∀ v : Fin t → K, L v a2 = ∑ b : Fin t, v b * N b a2 := by
        intro v
        have hv : v = ∑ b : Fin t, v b • Pi.single b (1 : K) := by
          ext b'
          simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        simp [map_sum, map_smul, N, smul_eq_mul]
      have h1 := congrFun (LinearMap.congr_fun hL (Pi.single a1 (1 : K))) a2
      have hmul : αᵀ.mulVecLin (Pi.single a1 (1 : K)) = α a1 := by
        ext b
        simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      rw [LinearMap.comp_apply, hmul, hvec (α a1)] at h1
      change (∑ b : Fin t, α a1 b * N b a2) = (1 : Matrix (Fin s) (Fin s) K) a1 a2
      rw [h1]
      by_cases h : a1 = a2
      · subst h; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne h, Pi.single_eq_of_ne (Ne.symm h)]
    have hlin_indep : AlgebraicIndependent K
        (fun a : Fin s => ∑ b : Fin t, algebraMap K E (α a b) * x b) :=
      algebraicIndependent_linear_change x hx α N hαN
    exact algebraicIndependent_add_const _ β hlin_indep

/-! ### Main Theorem -/

/-- Main standalone comparison theorem: faithful block unipotent translation
action, exact three-way Zariski-dense translated-`x`-fiber characterization of
algebraic independence over `K₀(y)` (with each `S i` infinite), exact
finite-coverage base-field descent to arbitrary subfields `ℬ ≥ K₀` (with each
`S i` infinite), and the affine-linear transcendence-degree rank law with sharp
row-independence classification for algebraically independent inputs `x`. -/
theorem unipotent_orbit_transcendence_classification :
    (∀ {R : Type u} [CommRing R] (m n : ℕ),
      blockNv (R := R) (m := m) (n := n) 0 = 1 ∧
      (∀ v1 v2 : Fin m → R,
        blockNv (R := R) (m := m) (n := n) (v1 + v2) =
          blockNv (R := R) (m := m) (n := n) v1 * blockNv (R := R) (m := m) (n := n) v2) ∧
      (∀ v : Fin m → R,
        blockNv (R := R) (m := m) (n := n) v * blockNv (R := R) (m := m) (n := n) (-v) = 1 ∧
        blockNv (R := R) (m := m) (n := n) (-v) * blockNv (R := R) (m := m) (n := n) v = 1) ∧
      Function.Injective (blockNv (R := R) (m := m) (n := n)) ∧
      ∀ (cV : Matrix (Fin m) (Fin m) R) (z v : Fin m → R) (cM : Matrix (Fin n) (Fin n) R),
        blockNv v * blockCW cV z cM = blockCW cV (z + v) cM) ∧
    (∀ {E : Type u} [Field E] (K0 : Subfield E) (k m : ℕ)
        (y : Fin k → E) (x : Fin m → E) (S : Fin m → Set E),
      (∀ i : Fin m, (S i).Infinite) →
      (AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x ↔
        OrbitInvariantOn K0 y x (fun _ => Set.univ)) ∧
      (AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x ↔
        OrbitInvariantOn K0 y x S)) ∧
    (∀ {E : Type u} [Field E] (K0 ℬ : Subfield E) (m : ℕ)
        (x : Fin m → E) (S : Fin m → Set E),
      K0 ≤ ℬ →
      (∀ i : Fin m, (S i).Infinite) →
      (AlgebraicIndependent ℬ x ↔
        ∀ F : Finset ℬ, ∃ (k : ℕ) (y : Fin k → E),
          (∀ c ∈ F, (c : E) ∈ IntermediateField.adjoin K0 (Set.range y)) ∧
          OrbitInvariantOn K0 y x S)) ∧
    (∀ {K E : Type u} [Field K] [Field E] [Algebra K E]
        (s t : ℕ) (x : Fin t → E) (α : Matrix (Fin s) (Fin t) K) (β : Fin s → K),
      AlgebraicIndependent K x →
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (affineComb α β x))) =
        (α.rank : Cardinal.{u}) ∧
      (AlgebraicIndependent K (affineComb α β x) ↔
        LinearIndependent K (fun a : Fin s => α a)) ∧
      (LinearIndependent K (fun a : Fin s => α a) ↔ α.rank = s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ m n
    refine ⟨blockNv_zero, blockNv_add, ?_, blockNv_injective, blockNv_mul_blockCW⟩
    intro v
    constructor
    · rw [← blockNv_add, add_neg_cancel, blockNv_zero]
    · rw [← blockNv_add, neg_add_cancel, blockNv_zero]
  · intro E _ K0 k m y x S hS
    have h1 : AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x →
        OrbitInvariantOn K0 y x (fun _ => Set.univ) := indep_to_orbit_univ K0 y x
    have h2 : OrbitInvariantOn K0 y x (fun _ => Set.univ) → OrbitInvariantOn K0 y x S :=
      fun h P hP v _ => h P hP v (fun _ => Set.mem_univ _)
    have h3 : OrbitInvariantOn K0 y x S →
        AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x :=
      orbit_to_indep K0 y x S hS
    exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩
  · intro E _ K0 ℬ m x S hK0B hS
    exact ⟨finite_coverage_of_indep K0 ℬ x S hK0B, indep_of_finite_coverage K0 ℬ x S hS⟩
  · intro K E _ _ _ s t x α β hx
    exact ⟨affine_trdeg_rank s t x α β hx,
      affine_indep_iff_rows_indep s t x α β hx,
      linearIndependent_rows_iff_rank_eq α⟩

end UnipotentOrbit
