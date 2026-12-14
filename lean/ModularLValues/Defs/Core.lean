/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Core Pure-Mathlib Definitions for Non-Critical Modular L-Values

Shared definitions for the unconditional pure-Mathlib mathematical engines and
typed external-input records:
- Unipotent translation predicate on short exact sequences (`IsUnipotentTranslation`)
- Goursat Lie ideal kernel (`goursatKernel`) for Lie subalgebras of a product
- Block-upper-triangular comparison and unipotent-translation matrices (`blockCW`, `blockNv`)
- Oriented cusp labels (`cuspLabel`) and `H_μ(M)` matrices (`hMuMat`) in `GL₂(ℤ/Mℤ)`
- Hecke power sequence (`heckeSeq`) and local Rankin--Selberg series (`localRankinSeries`)
- Orbit-preserving involution (`orbitTheta`) and coordinate tuple packaging (`coordTuple`,
  `doubledCoord`, `mixedCoordTuple`, `affineComb`)
-/

@[expose] public section

namespace ModularLValues

open scoped BigOperators Matrix TensorProduct

/-! ### 1. Unipotent Translation Maps on Short Exact Sequences -/

/-- A `K`-linear endomorphism `u` of `E` is a unipotent translation relative to
`0 → V → E → K → 0` if it fixes every element of `i(V)` and preserves `π`. -/
def IsUnipotentTranslation {K V E : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
    (i : V →ₗ[K] E) (π : E →ₗ[K] K) (u : E →ₗ[K] E) : Prop :=
  (∀ v : V, u (i v) = i v) ∧ (∀ x : E, π (u x) = π x)

/-! ### 2. Lie-Algebra Goursat Kernel -/

/-- For a Lie subalgebra `u ≤ L₁ × L₂` whose second projection is surjective and with
`L₂` abelian, the kernel `{ v ∈ L₂ | (0, v) ∈ u }` is a Lie ideal of `L₂`. -/
def goursatKernel {K L₁ L₂ : Type*} [CommRing K]
    [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    [IsLieAbelian L₂] (u : LieSubalgebra K (L₁ × L₂)) : LieIdeal K L₂ where
  carrier := { v : L₂ | ((0 : L₁), v) ∈ u }
  add_mem' {a b} ha hb := by
    change ((0 : L₁), a + b) ∈ u
    have h := u.add_mem ha hb
    simpa only [Prod.mk_add_mk, add_zero] using h
  zero_mem' := u.zero_mem
  smul_mem' c {v} hv := by
    change ((0 : L₁), c • v) ∈ u
    have h := u.smul_mem c hv
    simpa only [Prod.smul_mk, smul_zero] using h
  lie_mem {x v} _ := by
    change ((0 : L₁), ⁅x, v⁆) ∈ u
    rw [trivial_lie_zero]
    exact u.zero_mem

/-! ### 3. Block-Upper-Triangular Comparison and Unipotent Translation Matrices -/

/-- Index type `(Fin n ⊕ Unit) ⊕ Fin m` for block comparison matrices of `E ⊕ M_base`. -/
abbrev BlockIdx (n m : ℕ) := (Fin n ⊕ Unit) ⊕ Fin m

/-- Upper-triangular extension block `[[cV, z], [0, 1]]` on `Fin n ⊕ Unit`. -/
def extBlock {R : Type*} [CommRing R] {n : ℕ}
    (cV : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
  Matrix.fromBlocks cV (Matrix.of fun i (_ : Unit) => z i) 0 1

/-- Unipotent translation block `[[1, v], [0, 1]]` on `Fin n ⊕ Unit`. -/
def unipBlock {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
  Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) => v i) 0 1

/-- Full block comparison matrix `diag([[cV, z], [0, 1]], cM)` of `W = E ⊕ M_base`. -/
def blockCW {R : Type*} [CommRing R] {n m : ℕ}
    (cV : Matrix (Fin n) (Fin n) R) (z : Fin n → R) (cM : Matrix (Fin m) (Fin m) R) :
    Matrix (BlockIdx n m) (BlockIdx n m) R :=
  Matrix.fromBlocks (extBlock cV z) 0 0 cM

/-- Full block unipotent translation matrix `diag([[1, v], [0, 1]], 1)` acting on `W`. -/
def blockNv {R : Type*} [CommRing R] {n m : ℕ} (v : Fin n → R) :
    Matrix (BlockIdx n m) (BlockIdx n m) R :=
  Matrix.fromBlocks (unipBlock v) 0 0 1

/-! ### 4. Oriented Cusp Labels and `H_μ(M)` in `GL₂(ℤ/Mℤ)` -/

/-- Upper-triangular matrix `[[1, t], [0, u]]` in `GL₂(ℤ/Mℤ)` generating `H_μ(M)`. -/
def hMuMat {M : ℕ} (t : ZMod M) (u : (ZMod M)ˣ) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod M) where
  val := !![1, t; 0, (u : ZMod M)]
  inv := !![1, -t * (u⁻¹ : (ZMod M)ˣ).val; 0, (u⁻¹ : (ZMod M)ˣ).val]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Units.mul_inv]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Units.inv_mul]

/-- Oriented cusp label `v(g) = (c, d') / det(g) ∈ (ℤ/Mℤ)²` for `g ∈ GL₂(ℤ/Mℤ)`. -/
def cuspLabel {M : ℕ} (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M)) :
    ZMod M × ZMod M :=
  ((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0, (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1)

/-! ### 5. Hecke Power Sequence and Local Rankin--Selberg Series -/

/-- Hecke prime-power eigenvalue sequence `a_{p^e} = ∑_{i=0}^e α^i β^{e-i}` for Satake
parameters `α, β`. -/
def heckeSeq {R : Type*} [CommRing R] (α β : R) (e : ℕ) : R :=
  ∑ i ∈ Finset.range (e + 1), α ^ i * β ^ (e - i)

/-- Local Rankin--Selberg formal power series `∑_{e ≥ 0} a_{p^e} (1 + D + ⋯ + D^e) T^e`. -/
def localRankinSeries {R : Type*} [CommRing R] (α β D : R) : PowerSeries R :=
  PowerSeries.mk fun e => heckeSeq α β e * ∑ i ∈ Finset.range (e + 1), D ^ i

/-! ### 6. Orbit Involution, Coordinate Tuples, and Affine Combinations -/

/-- Orbit-preserving involution `ϑ(g) = g^c` if `w(g) = 2` and `ϑ(g) = g` otherwise. -/
def orbitTheta {F : Type*} (w : F → ℕ) (conjForm : F → F) (g : F) : F :=
  if w g = 2 then conjForm g else g

/-- Pack the `2D` complex coordinates `(ζ⁺, ζ⁻)` for a finite tuple of pairs `(g_i, m_i)`. -/
def coordTuple {F : Type*} {w : F → ℕ}
    (zetaPlus zetaMinus : F → ℕ → ℂ) {D : ℕ}
    (pairs : Fin D → { p : F × ℕ // w p.1 ≤ p.2 }) : Fin (2 * D) → ℂ :=
  fun k =>
    if h : k.1 < D then
      zetaPlus (pairs ⟨k.1, h⟩).1.1 (pairs ⟨k.1, h⟩).1.2
    else
      zetaMinus (pairs ⟨k.1 - D, by omega⟩).1.1 (pairs ⟨k.1 - D, by omega⟩).1.2

/-- Full doubled family `{ ζ⁺_{g, m}, ζ⁻_{g, m} : g ∈ F, m ≥ w(g) }` indexed by `Bool`. -/
def doubledCoord {F : Type*} {w : F → ℕ}
    (zetaPlus zetaMinus : F → ℕ → ℂ) :
    { p : F × ℕ // w p.1 ≤ p.2 } × Bool → ℂ :=
  fun ⟨p, b⟩ => if b then zetaPlus p.1.1 p.1.2 else zetaMinus p.1.1 p.1.2

/-- Pack the `2D` mixed tuple `(L(f_1, m_1), ..., L(f_D, m_D), ζ⁺_{ϑ(f_1), m_1}, ..., ζ⁺_{ϑ(f_D), m_D})`. -/
def mixedCoordTuple {F : Type*} {w : F → ℕ}
    (conjForm : F → F) (Lval zetaPlus : F → ℕ → ℂ) {D : ℕ}
    (pairs : Fin D → { p : F × ℕ // w p.1 ≤ p.2 }) : Fin (2 * D) → ℂ :=
  fun k =>
    if h : k.1 < D then
      Lval (pairs ⟨k.1, h⟩).1.1 (pairs ⟨k.1, h⟩).1.2
    else
      zetaPlus (orbitTheta w conjForm (pairs ⟨k.1 - D, by omega⟩).1.1)
        (pairs ⟨k.1 - D, by omega⟩).1.2

/-- Finite `K`-affine-linear combinations `μ_a = ∑_b α_{ab} x_b + β_a`. -/
def affineComb {K E : Type*} [Field K] [Field E] [Algebra K E] {s t : ℕ}
    (α : Matrix (Fin s) (Fin t) K) (β : Fin s → K) (x : Fin t → E) (a : Fin s) : E :=
  (∑ b : Fin t, algebraMap K E (α a b) * x b) + algebraMap K E (β a)

end ModularLValues
