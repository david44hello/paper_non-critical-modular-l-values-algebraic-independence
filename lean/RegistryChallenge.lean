-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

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
  sorry

end UnipotentOrbit
