/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ModularLValues.Defs.Core
public import ModularLValues.Defs.Inputs
import ModularLValues.Engines.CarlsonAndGalois
import ModularLValues.Engines.UnipotentAndOrbit
import ModularLValues.Engines.RankAndModular
import ModularLValues.Engines.ResidueAndAvoidance
import ModularLValues.Headlines.MainTheorems

/-!
# Public Statements for Non-Critical Modular L-Values

All 18 mapped public declarations (`11` unconditional pure-Mathlib mathematical
engines, `3` non-vacuity consistency witnesses, and `4` conditional headline
applications), sharing exact definitional signatures with `../comparator/Challenge.lean`.
-/

@[expose] public section

namespace ModularLValues

universe u

open scoped BigOperators Matrix TensorProduct

/-! ### Part 1: Eleven Unconditional Pure-Mathlib Mathematical Engines -/

/-- Section 4.1, Proposition 4.1 (Carlson real-structure lifts, real/imaginary splitting,
lift-invariance of `z⁻`, and `(2πi)`-twist parity flip):
(1) for any `ℚ`-linear exact sequence `0 → V → E → ℚ → 0`, a subspace `F⁰E ≤ E`
surjecting onto `ℚ` with `F⁰E ∩ i(V) = 0` yields a unique lift `e_dR ∈ F⁰E` of `1`,
and any involution `F_∞` intertwining `π` with `id` yields a `F_∞`-invariant lift
`e_B ∈ E⁺` of `1` unique modulo `V⁺`;
(2) for any `(F_∞ ⊗ conj)`-fixed coordinates `z⁺, z⁻ : Fin d → ℂ` (`star z⁺ = z⁺`,
`star z⁻ = -z⁻`), `z⁺` is real, `z⁻` is purely imaginary, shifting `z⁺` by any rational
vector `v⁺` preserves `(z⁺ - v⁺).im = 0` (leaving `z⁻` untouched), and for every `m ≥ 1`,
`2πi · z⁻` is real with `(2πi)^m · z⁻ = (2πi)^{m-1} · (2πi · z⁻)`. -/
theorem carlson_real_structure_and_twist_extraction :
    (∀ {V E : Type u} [AddCommGroup V] [Module ℚ V] [AddCommGroup E] [Module ℚ E]
        (i : V →ₗ[ℚ] E) (π : E →ₗ[ℚ] ℚ),
      Function.Injective i → Function.Surjective π → LinearMap.range i = LinearMap.ker π →
      (∀ F0E : Submodule ℚ E,
        F0E.map π = ⊤ → F0E ⊓ LinearMap.range i = ⊥ →
        ∃! e_dR : E, e_dR ∈ F0E ∧ π e_dR = 1) ∧
      (∀ F_inf : E →ₗ[ℚ] E,
        F_inf.comp F_inf = LinearMap.id → π.comp F_inf = π →
        (∃ e_B : E, F_inf e_B = e_B ∧ π e_B = 1) ∧
        ∀ e1 e2 : E, F_inf e1 = e1 → π e1 = 1 → F_inf e2 = e2 → π e2 = 1 →
          ∃ v : V, i v = e1 - e2 ∧ F_inf (i v) = i v)) ∧
    (∀ (d : ℕ) (zPlus zMinus : Fin d → ℂ),
      (∀ s : Fin d, star (zPlus s) = zPlus s) →
      (∀ s : Fin d, star (zMinus s) = -(zMinus s)) →
      (∀ s : Fin d, (zPlus s).im = 0 ∧ (zMinus s).re = 0) ∧
      (∀ (vPlus : Fin d → ℚ) (s : Fin d), (zPlus s - (vPlus s : ℂ)).im = 0) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ s : Fin d,
        (2 * (Real.pi : ℂ) * Complex.I * zMinus s).im = 0 ∧
        (2 * (Real.pi : ℂ) * Complex.I) ^ m * zMinus s =
          (2 * (Real.pi : ℂ) * Complex.I) ^ (m - 1) *
            (2 * (Real.pi : ℂ) * Complex.I * zMinus s))) :=
  carlson_real_structure_and_twist_extraction_proof

/-- Section 5.1, Lemma 5.1 (Unipotent translation subgroup and full `G_ℚ`-normality
conjugation equivariance): for any exact sequence `0 → V → E → K → 0` over a field `K`:
(1) every unipotent translation `u` satisfies `(u - id)² = 0`, has linear inverse
`2 • id - u`, and `u e - e ∈ i(V)` is independent of the lift `e` of `1`;
(2) fixing a lift `e` of `1`, `u ↦ u e - e` is injective on unipotent translations,
maps `id ↦ 0`, converts composition into addition (so unipotent translations commute),
and maps `2 • id - u ↦ -(u e - e)`;
(3) for any automorphism `ρ : E ≃ₗ[K] E` stabilizing `i(V)` and fixing `π`, conjugation
`u ↦ ρ ∘ u ∘ ρ⁻¹` preserves unipotent translations and satisfies
`(ρ ∘ u ∘ ρ⁻¹) e - e = ρ (u e - e)`. -/
theorem translation_subgroup_and_galois_equivariance :
    ∀ {K V E : Type u} [Field K]
      [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
      (i : V →ₗ[K] E) (π : E →ₗ[K] K),
      Function.Injective i → Function.Surjective π → LinearMap.range i = LinearMap.ker π →
      (∀ u : E →ₗ[K] E, IsUnipotentTranslation i π u →
        (u - LinearMap.id).comp (u - LinearMap.id) = 0 ∧
        u.comp (2 • LinearMap.id - u) = LinearMap.id ∧
        (2 • LinearMap.id - u).comp u = LinearMap.id ∧
        IsUnipotentTranslation i π (2 • LinearMap.id - u) ∧
        ∀ e1 e2 : E, π e1 = 1 → π e2 = 1 →
          u e1 - e1 = u e2 - e2 ∧ u e1 - e1 ∈ LinearMap.range i) ∧
      (∀ e : E, π e = 1 →
        IsUnipotentTranslation i π LinearMap.id ∧
        (LinearMap.id : E →ₗ[K] E) e - e = 0 ∧
        (∀ u1 u2 : E →ₗ[K] E,
          IsUnipotentTranslation i π u1 → IsUnipotentTranslation i π u2 →
          (u1 e - e = u2 e - e → u1 = u2) ∧
          IsUnipotentTranslation i π (u1.comp u2) ∧
          (u1.comp u2) e - e = (u1 e - e) + (u2 e - e) ∧
          u1.comp u2 = u2.comp u1) ∧
        (∀ u : E →ₗ[K] E, IsUnipotentTranslation i π u →
          ((2 : ℕ) • (LinearMap.id : E →ₗ[K] E) - u) e - e = -(u e - e)) ∧
        (∀ (ρ : E ≃ₗ[K] E),
          (∀ v : V, ∃ v' : V, ρ (i v) = i v') → (∀ x : E, π (ρ x) = π x) →
          ∀ u : E →ₗ[K] E, IsUnipotentTranslation i π u →
            let conjU : E →ₗ[K] E := ρ.toLinearMap.comp (u.comp ρ.symm.toLinearMap)
            IsUnipotentTranslation i π conjU ∧ conjU e - e = ρ (u e - e))) :=
  translation_subgroup_and_galois_equivariance_proof

/-- Section 5.2, Proposition 5.2 & Appendix A.2 (Irreducibility lower inequality,
Hodge--Tate weight separation, and parabolic Hecke projector existence):
(1) for `w ≥ 2`, `ℓ ≥ 7`, and unit-modulus `ζ₁, ζ₂ ∈ ℂ`,
`2 ℓ^{(w-1)/2} < ‖ζ₁ + ζ₂ ℓ^{w-1}‖`;
(2) equality of unordered Hodge--Tate multisets `{w₁ - 1 - m₁, -m₁} = {w₂ - 1 - m₂, -m₂}`
with `w₁, w₂ ≥ 2` forces `m₁ = m₂` and `w₁ = w₂`, and `m ≥ w ≥ 2` forces both weights
strictly negative with sum `w - 1 - 2m ≤ -w - 1`;
(3) for `k ≥ 1` and `p ≥ 7`, `2 p^{(k+1)/2} < 1 + p^{k+1}`, and over any field `K`,
whenever `f(c) ≠ 0` for `f : K[X]`, there exists `P : K[X]` with `P(c) = 0` and
`f ∣ (P - 1)`. -/
theorem ramanujan_bound_and_hodge_tate_separation :
    (∀ (w : ℕ) (ℓ : ℝ) (ζ1 ζ2 : ℂ),
      2 ≤ w → 7 ≤ ℓ → ‖ζ1‖ = 1 → ‖ζ2‖ = 1 →
      2 * ℓ ^ (((w : ℝ) - 1) / 2) < ‖ζ1 + ζ2 * (ℓ : ℂ) ^ (w - 1)‖) ∧
    (∀ (w1 w2 : ℕ) (m1 m2 : ℤ), 2 ≤ w1 → 2 ≤ w2 →
      ({(w1 : ℤ) - 1 - m1, -m1} : Multiset ℤ) = {(w2 : ℤ) - 1 - m2, -m2} →
      m1 = m2 ∧ w1 = w2) ∧
    (∀ (w : ℕ) (m : ℤ), 2 ≤ w → (w : ℤ) ≤ m →
      (w : ℤ) - 1 - m ≤ -1 ∧ -m ≤ -2 ∧ (w : ℤ) - 1 - 2 * m ≤ -(w : ℤ) - 1) ∧
    (∀ (k : ℕ) (p : ℝ), 1 ≤ k → 7 ≤ p →
      2 * p ^ (((k : ℝ) + 1) / 2) < 1 + p ^ (k + 1)) ∧
    (∀ {K : Type u} [Field K] (f : Polynomial K) (c : K),
      f.eval c ≠ 0 → ∃ P : Polynomial K, P.eval c = 0 ∧ f ∣ (P - 1)) :=
  ramanujan_bound_and_hodge_tate_separation_proof

/-- Section 5.3, Proposition 5.3 (Rational `K_f`-action descent, uniform embedding
multiplicity dichotomy, and reductive real-Frobenius splitting):
(1) for a field extension `K / ℚ`, a `K`-vector space `V`, and a field `L / ℚ`, any
`ℚ`-subspace `U ≤ V` whose base change `U ⊗_ℚ L ⊆ V ⊗_ℚ L` is stable under `(k • ·) ⊗ id_L`
is already `K`-stable;
(2) for any finite-dimensional `K`-space `U` and field embedding `σ : K →+* L` (via
`Algebra K L`), `finrank_L (L ⊗_K U) = finrank_K U`, and consequently for a nonempty
finite index set `Emb`, `ν ≤ 2`, and `I ⊆ Emb`, if `(if σ ∈ I then 2 else 0) = ν` for all
`σ ∈ Emb`, then `(ν = 0 ∧ I = ∅) ∨ (ν = 2 ∧ I = univ)`;
(3) for any `π : E →ₗ[ℚ] ℚ` and involution `F_∞` stabilizing `F⁰E` and preserving `π`,
any section `s` with `π (s 1) = 1` and `s 1 ∈ F⁰E` averages to an `F_∞`-invariant
splitting vector in `F⁰E`. -/
theorem kf_multiplicity_closure_and_full_radical :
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
        ∃ e : E, e ∈ F0E ∧ F_inf e = e ∧ π e = 1) :=
  kf_multiplicity_closure_and_full_radical_proof

/-- Section 5.4, Proposition 5.4 (Equivariant Lie-algebra Goursat lemma and diagonal vs.
off-diagonal bigraded Hodge vanishing):
(1) for any Lie algebras `L₁, L₂` over a field `K` with `L₂` abelian and any Lie
subalgebra `u ≤ L₁ × L₂` surjecting onto both factors, letting `n := goursatKernel u`
and `L₁_ab := L₁ ⧸ ⁅(⊤ : LieIdeal K L₁), ⊤⁆`, there exists a surjective Lie-algebra
morphism `φ : L₁_ab →ₗ⁅K⁆ L₂ ⧸ n` satisfying `φ (mk x) = mk v` for all `(x, v) ∈ u`;
moreover, for any family of Lie automorphisms `α₁, α₂` indexed by `H` stabilizing `u`,
`n` is `H`-invariant and `φ` is `H`-equivariant, and if `φ = 0` then `∀ v : L₂, (0, v) ∈ u`;
(2) for any `ℤ × ℤ`-bigraded `ℂ`-vector spaces `A, B` with `A` spanned by diagonal pieces
(`p = q`) and `B` having trivial diagonal pieces (`B_{p,p} = 0`), every bidegree-preserving
`ℂ`-linear map `f : A →ₗ[ℂ] B` is identically `0`. -/
theorem lie_goursat_and_hodge_off_diagonal_vanishing :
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
      f = 0) :=
  lie_goursat_and_hodge_off_diagonal_vanishing_proof

/-- Section 5.5, Proof of Theorems 1.1 & 1.2 (Block-upper-triangular left translation,
multivariate polynomial vanishing on translations, small-field joint `(y, x)` orbit
transfer and base-field descent to `AlgebraicIndependent`, and `Bcomp^\times`-rescaling &
bijection invariance):
(1) `blockNv v * blockCW cV z cM = blockCW cV (z + v) cM` over any commutative ring `R`;
(2) over `ℂ`, any `Q : MvPolynomial (Fin m) ℂ` vanishing on `x₀ + v` for all `v : Fin m → ℂ`
is identically `0`;
(3) for any small subfield `K0 ≤ ℂ`, finite base comparison entries `y : Fin k → ℂ`, and
selected coordinates `x : Fin m → ℂ`, if every `K0`-polynomial on `(y, x)` vanishing at
`Sum.elim y x` also vanishes at `Sum.elim y (x + v)` for all `v : Fin m → ℂ`, then
`AlgebraicIndependent (IntermediateField.adjoin K0 (Set.range y)) x`;
(4) if `K0 ≤ ℬ ≤ ℂ` and every finite subset `S ⊆ ℬ` lies in `K0(y)` for some `y` over
which `x` is algebraically independent, then `AlgebraicIndependent ℬ x`;
(5) `AlgebraicIndependent ℬ` is preserved under composition with any injection, and under
simultaneous bijection `σ : ι' ≃ ι` and coordinatewise multiplication by nonzero scalars
in `ℬ`. -/
theorem unipotent_orbit_polynomial_vanishing_and_independence :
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
        AlgebraicIndependent ℬ (fun i => lam i * f (σ i)))) :=
  unipotent_orbit_polynomial_vanishing_and_independence_proof

/-- Section 1.3 & Section 6, Corollary 1.5(2) (Affine-linear transcendence-degree rank law):
for any field extension `E / K`, any algebraically independent tuple `x : Fin t → E` over
`K`, and any `K`-affine-linear forms `μ_a = ∑_b α_{ab} x_b + β_a` (`a : Fin s`), the
transcendence degree of `K(μ_1, ..., μ_s)` over `K` equals the `K`-rank of the matrix `α`. -/
theorem affine_linear_transcendence_degree_rank_law :
    ∀ {K E : Type u} [Field K] [Field E] [Algebra K E]
      (s t : ℕ) (x : Fin t → E) (α : Matrix (Fin s) (Fin t) K) (β : Fin s → K),
      AlgebraicIndependent K x →
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (affineComb α β x))) =
        (α.rank : Cardinal.{u}) :=
  affine_linear_transcendence_degree_rank_law_proof

/-- Appendix A.1 & A.3 (Oriented cusp label invariance, `φ₂` support characterization,
single-cusp collapse of `φ₁(γ g)`, and degree-zero character sum):
(1) `cuspLabel (hMuMat t u * g) = cuspLabel g` for all `hMuMat t u ∈ H_μ(M)` and `g ∈ GL₂(ℤ/Mℤ)`;
(2) `cuspLabel g = (0, 1) ↔ g 1 0 = 0 ∧ g 0 0 = 1`, and
`cuspLabel g = (0, -1) ↔ g 1 0 = 0 ∧ g 0 0 = -1`;
(3) for `M = N * q` (`N ≥ 1`, `q` prime), `γ ∈ SL₂(ℤ/Mℤ)`, and `g = hMuMat t a`,
`cuspLabel (γ * g) = (a⁻¹ c_γ, d_γ + a⁻¹ t c_γ)`, so mod `q` the first coordinate vanishes
iff `c_γ ≡ 0 (mod q)`, in which case the second coordinate mod `q` equals `d_γ`
independently of `(t, a)`;
(4) for any finite group `G` and nontrivial character `χ : G →* ℂˣ`, `∑ x : G, (χ x : ℂ) = 0`. -/
theorem cusp_label_invariance_and_single_cusp_support :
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
      (∃ u : G, χ u ≠ 1) → ∑ x : G, (χ x : ℂ) = 0) :=
  cusp_label_invariance_and_single_cusp_support_proof

/-- Appendix A.4 (Rankin--Selberg formal power series local Euler identity at every prime,
character parity, and convergence/unitary-edge range):
(1) `heckeSeq α β` satisfies the Hecke recurrence and reduces to `a^e` when `β = 0`;
(2) over any commutative ring `R`,
`(1 - αT)(1 - βT)(1 - αDT)(1 - βDT) · localRankinSeries α β D = 1 - αβD T²`;
(3) the ramified (`β = 0`, including supercuspidal `a = 0`) and auxiliary (`D = 0`)
specializations simplify with zero omitted factors to `1`;
(4) character parity `(-1)^w (-1)^j = (-1)^{w+j}` and convergence/unitary-edge
inequalities hold for all `w ≥ 2`, `m ≥ w`. -/
theorem rankin_selberg_local_euler_identity :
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
    (((3 : ℝ) + 1) / 2 = (3 : ℝ) - 1) :=
  rankin_selberg_local_euler_identity_proof

/-- Section 4.2, Lemma 4.2 (Gamma simple-pole residue and functional-equation derivative
extraction at non-positive integers `s = -j`):
(1) for every `j : ℕ`, `(s + j) * Γ(s) → (-1)^j / j!` as `s → -j` (`s ≠ -j`);
(2) for any `w ≥ 2`, `j : ℕ`, integer conductor `N ≥ 1`, `W ∈ ℂ`, `L` differentiable at
`-j` with derivative `L'`, and `Lc` continuous at `w + j` satisfying the completed
functional equation on a punctured neighborhood of `-j`, we have `L(-j) = 0` and
`L' = (-1)^j W N^{w/2 + j} (j! (w+j-1)! / (2π)^{w+2j}) Lc(w + j)`;
moreover, if `W ≠ 0` and `Lc(w + j) ≠ 0`, then `L' ≠ 0`, and for any subfield `B ≤ ℂ`
containing `W`, `N^{w/2}`, and `π`, the ratio `L' / Lc(w + j)` is a nonzero element of `B`. -/
theorem functional_equation_residue_and_nonvanishing_ratio :
    (∀ j : ℕ,
      Filter.Tendsto (fun s : ℂ => (s + (j : ℂ)) * Complex.Gamma s)
        (nhdsWithin (-(j : ℂ)) {-(j : ℂ)}ᶜ)
        (nhds (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ)))) ∧
    (∀ (w j N : ℕ) (W L' : ℂ) (L Lc : ℂ → ℂ),
      2 ≤ w → 1 ≤ N →
      HasDerivAt L L' (-(j : ℂ)) →
      ContinuousAt Lc ((w + j : ℕ) : ℂ) →
      (∀ᶠ s in nhdsWithin (-(j : ℂ)) {-(j : ℂ)}ᶜ,
        (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s =
          W * (N : ℂ) ^ (((w : ℂ) - s) / 2) * (2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s)) *
            Complex.Gamma ((w : ℂ) - s) * Lc ((w : ℂ) - s)) →
      L (-(j : ℂ)) = 0 ∧
      L' = (-1 : ℂ) ^ j * W * (N : ℂ) ^ (((w : ℂ) / 2) + (j : ℂ)) *
        ((Nat.factorial j : ℂ) * (Nat.factorial (w + j - 1) : ℂ) /
          (2 * (Real.pi : ℂ)) ^ (w + 2 * j)) * Lc ((w + j : ℕ) : ℂ) ∧
      (W ≠ 0 → Lc ((w + j : ℕ) : ℂ) ≠ 0 →
        L' ≠ 0 ∧
        ∀ B : Subfield ℂ,
          W ∈ B → (N : ℂ) ^ ((w : ℂ) / 2) ∈ B → (Real.pi : ℂ) ∈ B →
          L' / Lc ((w + j : ℕ) : ℂ) ∈ B ∧ L' / Lc ((w + j : ℕ) : ℂ) ≠ 0)) :=
  functional_equation_residue_and_nonvanishing_ratio_proof

/-- Section 3.1 & Section 1.2 (Finite proper subspace avoidance over infinite fields and
orbit-preserving involution `ϑ`):
(1) over any infinite field `K`, a vector space is never covered by finitely many proper
subspaces (used to select a single rational motivic class `ξ ∈ W_m` with nonzero regulator
on every Galois conjugate `g ∈ [f]`);
(2) `orbitTheta w conjForm` is a weight-preserving involution and bijection on `F`. -/
theorem orbit_involution_and_subspace_avoidance :
    (∀ {K W ι : Type u} [Field K] [Infinite K] [AddCommGroup W] [Module K W] [Finite ι]
        (S : ι → Submodule K W),
      (∀ i : ι, S i ≠ ⊤) → ∃ x : W, ∀ i : ι, x ∉ S i) ∧
    (∀ {F : Type u} (w : F → ℕ) (conjForm : F → F),
      (∀ g : F, conjForm (conjForm g) = g) →
      (∀ g : F, w (conjForm g) = w g) →
      (∀ g : F, orbitTheta w conjForm (orbitTheta w conjForm g) = g) ∧
      Function.Bijective (orbitTheta w conjForm) ∧
      (∀ g : F, w (orbitTheta w conjForm g) = w g)) :=
  orbit_involution_and_subspace_avoidance_proof

/-! ### Part 2: Three Non-Vacuity Consistency Witnesses -/

/-- Non-vacuity consistency witness inhabiting `ModularPeriodFramework`. -/
theorem nv_modular_period_framework : Nonempty ModularPeriodFramework :=
  nv_modular_period_framework_proof

/-- Non-vacuity consistency witness inhabiting `EllipticAndDeltaInput`. -/
theorem nv_elliptic_and_delta_input : Nonempty EllipticAndDeltaInput :=
  nv_elliptic_and_delta_input_proof

/-- Non-vacuity consistency witness inhabiting `MahlerMeasureInput`. -/
theorem nv_mahler_measure_input : Nonempty MahlerMeasureInput :=
  nv_mahler_measure_input_proof

/-! ### Part 3: Four Conditional Headline Applications (Theorems 1.1--1.2, Corollaries 1.3--1.5) -/

/-- Theorem 1.2 (Two-dimensional unipotent independence and companion extension periods,
conditional on `ModularPeriodFramework`):
(1) the entire doubled family `{ ζ⁺_{g, m}, ζ⁻_{g, m} : g ∈ F, m ≥ w(g) }` is
algebraically independent over `ℬ = K_pure · K_MT`;
(2) for every finite tuple of pairwise distinct pairs `(f_1, m_1), ..., (f_D, m_D)` with
`m_i ≥ w(f_i)`, the `2D` complex numbers `L(f_1, m_1), ..., L(f_D, m_D),
ζ⁺_{ϑ(f_1), m_1}, ..., ζ⁺_{ϑ(f_D), m_D}` are algebraically independent over `ℬ`. -/
theorem thm_2d_unipotent_independence
    (F : ModularPeriodFramework) :
    AlgebraicIndependent F.Bcomp (doubledCoord (w := F.weight) F.zetaPlus F.zetaMinus) ∧
    ∀ {D : ℕ} (pairs : Fin D → { p : F.Form × ℕ // F.weight p.1 ≤ p.2 }),
      Function.Injective pairs →
      AlgebraicIndependent F.Bcomp
        (mixedCoordTuple (w := F.weight) F.conjForm F.Lval F.zetaPlus pairs) :=
  thm_2d_unipotent_independence_proof F

/-- Theorem 1.1 (Joint algebraic independence of all non-critical modular `L`-values,
conditional on `ModularPeriodFramework`):
(1) the family `{ L(f, m) : f ∈ F, m ≥ w(f) }` is algebraically independent over `ℬ`;
(2) equivalently, the family `{ L'(f, -j) : f ∈ F, j ≥ 0 }` is algebraically independent
over `ℬ`. -/
theorem thm_main_noncritical_L_independence
    (F : ModularPeriodFramework) :
    AlgebraicIndependent F.Bcomp
      (fun p : { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } => F.Lval p.1.1 p.1.2) ∧
    AlgebraicIndependent F.Bcomp
      (fun p : F.Form × ℕ => F.Lderiv p.1 p.2) :=
  thm_main_noncritical_L_independence_proof F

/-- Corollaries 1.3 & 1.4 (All elliptic curves over `ℚ` and Ramanujan's `Δ`-function,
conditional on `EllipticAndDeltaInput`):
(1) `{ L(E, m) : E ∈ E_Q, m ≥ 2 }` and `{ L'(E, -j) : E ∈ E_Q, j ≥ 0 }` are each
algebraically independent over `ℬ`;
(2) `{ L(Δ, m) : m ≥ 12 }` and `{ L'(Δ, -j) : j ≥ 0 }` are each algebraically independent
over `ℬ`. -/
theorem cor_elliptic_and_ramanujan_delta
    (I : EllipticAndDeltaInput) :
    AlgebraicIndependent I.F.Bcomp
      (fun p : I.EllClass × ℕ => I.Lell p.1 (p.2 + 2)) ∧
    AlgebraicIndependent I.F.Bcomp
      (fun p : I.EllClass × ℕ => I.LellDeriv p.1 p.2) ∧
    AlgebraicIndependent I.F.Bcomp
      (fun j : ℕ => I.F.Lval I.deltaForm (j + 12)) ∧
    AlgebraicIndependent I.F.Bcomp
      (fun j : ℕ => I.F.Lderiv I.deltaForm j) :=
  cor_elliptic_and_ramanujan_delta_proof I

/-- Corollary 1.5 (Elliptic logarithmic Mahler measures and `ℬ`-affine-linear
transcendence-degree rank law, conditional on `MahlerMeasureInput` and
`ModularPeriodFramework`):
(1) logarithmic Mahler measures `m(P_1), ..., m(P_r)` attached to pairwise distinct
`ℚ`-isogeny classes are algebraically independent over `ℬ`;
(2) for any finite family of `ℬ`-affine combinations
`μ_a = ∑_b α_{ab} L(f_b, m_b) + β_a` of pairwise distinct non-critical pairs `(f_b, m_b)`,
`trdeg_ℬ ℬ(μ_1, ..., μ_s) = rank_ℬ (α)`. -/
theorem cor_mahler_measures_and_rank_law
    (M : MahlerMeasureInput) :
    AlgebraicIndependent M.ED.F.Bcomp M.mahler ∧
    ∀ (s t : ℕ) (pairs : Fin t → { p : M.ED.F.Form × ℕ // M.ED.F.weight p.1 ≤ p.2 })
      (α : Matrix (Fin s) (Fin t) M.ED.F.Bcomp) (β : Fin s → M.ED.F.Bcomp),
      Function.Injective pairs →
      Algebra.trdeg M.ED.F.Bcomp
        (IntermediateField.adjoin M.ED.F.Bcomp
          (Set.range (affineComb α β
            (fun b => M.ED.F.Lval (pairs b).1.1 (pairs b).1.2)))) =
        (α.rank : Cardinal.{0}) :=
  cor_mahler_measures_and_rank_law_proof M

end ModularLValues
