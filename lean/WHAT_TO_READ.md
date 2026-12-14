# Reading the unipotent-orbit algebraic independence and rank-law theorem

[UnipotentOrbit.unipotent_orbit_transcendence_classification](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) extends the algebraic orbit-transfer engine in Section 5.5 and the algebraic rank law in Corollary 1.5(2) of [*All Non-Critical Modular L-Values Are Algebraically Independent Over Pure Geometric and Mixed Tate Periods*](https://doi.org/10.5281/zenodo.25177875) (also available at [Hexagon 2612.01963](https://hexagonmath.org/2612.01963)). See the [public v1.02 source](https://github.com/david44hello/paper_non-critical-modular-l-values-algebraic-independence/blob/v1.02/P_124A_v1.02.tex), lines 353–356, 855–883, and 896.

## Setting and block comparison matrices

Fix block dimensions `m, n : ℕ`. On the index type `BlockIdx m n := (Fin m ⊕ Unit) ⊕ Fin n`, define the block-upper-triangular comparison matrix
```text
blockCW cV z cM = diag([[cV, z], [0, 1]], cM)
```
and the left block unipotent translation matrix
```text
blockNv v = diag([[1, v], [0, 1]], 1)
```
over any commutative ring `R`. For a field `E`, a subfield `K₀ ≤ E`, a finite base tuple `y : Fin k → E` (allowing arbitrary algebraic relations among `y` over `K₀`), a tuple `x : Fin m → E`, and a family of subsets `S : Fin m → Set E`, define `OrbitInvariantOn K₀ y x S` to mean that every polynomial `P : MvPolynomial (Fin k ⊕ Fin m) K₀` vanishing at `(y, x)` also vanishes on the translated `x`-fiber `(y, x + v)` (with `y` fixed) for all `v : Fin m → E` satisfying `∀ i, v i ∈ S i`. For a field extension `E / K`, a matrix `α : Matrix (Fin s) (Fin t) K`, and a shift `β : Fin s → K`, define the `K`-affine-linear forms `affineComb α β x a = ∑ b, α a b · x b + β a`.

## Structure of the theorem

The single compared theorem proves four coupled parts:

1. **Faithful block unipotent translation representation (any `CommRing R`, any `m, n : ℕ`).** `v ↦ blockNv v` is an injective additive-to-multiplicative homomorphism (`blockNv 0 = 1`, `blockNv (v₁ + v₂) = blockNv v₁ * blockNv v₂`, two-sided inverse `blockNv (-v)`) satisfying `blockNv v * blockCW cV z cM = blockCW cV (z + v) cM`, shifting the extension column `z` by `v` while fixing both diagonal blocks `cV` and `cM`.
2. **Exact three-way Zariski-dense translated-`x`-fiber characterization over `K₀(y)` (any field `E`, subfield `K₀ ≤ E`, possibly dependent `y : Fin k → E`, `x : Fin m → E`, and any family `S : Fin m → Set E` with each `S i` infinite).** Whenever `m > 0`, infinitude of `S i` forces `E` infinite (for example `ℚ^m` or `ℤ^m` in characteristic zero, or `E^m` over any infinite field); when `m = 0`, both sides hold vacuously even for finite `E`. The theorem proves the exact three-way equivalence:
   - `AlgebraicIndependent (IntermediateField.adjoin K₀ (Set.range y)) x`,
   - `OrbitInvariantOn K₀ y x (fun _ => Set.univ)` (invariance on the full translated `x`-fiber with `y` fixed),
   - `OrbitInvariantOn K₀ y x S` (invariance on the Zariski-dense grid `∏ i, (x i + S i)` in the translated `x`-fiber).
   The backward implication clears denominators from `K₀(y)` to `K₀[y]` via `IntermediateField.algebraicIndependent_adjoin_iff`, lifts `K₀[y]`-relations to `K₀[Y, X]` via `Algebra.adjoin_range_eq_range_aeval`, and applies inductive multivariate polynomial vanishing on products of infinite shifted sets (`MvPolynomial.finSuccEquiv` + finiteness of roots of nonzero univariate polynomials). The forward implication evaluates the `Fin k` variables of `P` in `K₀(y)` to obtain a polynomial in `K₀(y)[X]` that vanishes identically.
3. **Exact finite-coverage base-field descent (any intermediate subfield `K₀ ≤ ℬ ≤ E` and any family `S : Fin m → Set E` with each `S i` infinite).** `AlgebraicIndependent ℬ x` holds if and only if every finite subset `F ⊆ ℬ` is contained in `K₀(y)` for some finite tuple `y : Fin k → E` satisfying `OrbitInvariantOn K₀ y x S`. This descends algebraic independence from finitely generated subfields `K₀(y)` to arbitrarily large (including uncountable-transcendence-degree) base fields `ℬ`.
4. **Affine-linear transcendence-degree rank law and sharp independence classification (any field extension `E / K` and algebraically independent inputs `x : Fin t → E`).** For any `s, t : ℕ`, any matrix `α : Matrix (Fin s) (Fin t) K`, and any shift `β : Fin s → K`, `Algebra.trdeg K (IntermediateField.adjoin K (Set.range (affineComb α β x))) = α.rank`, and `AlgebraicIndependent K (affineComb α β x) ↔ LinearIndependent K (fun a : Fin s => α a) ↔ α.rank = s`.

## Scope boundary and supporting library

This comparison covers the algebraic orbit-transfer engine of Section 5.5 and the algebraic rank law in Corollary 1.5(2) (assuming algebraically independent inputs `x`). The geometric Mumford–Tate group `MT(W)`, `G_ℚ`-normality, `K_f`-multiplicity closure, Lie-algebra Goursat inside `MHS_ℚ`, Deligne/Beilinson modular regulators, Carlson period extraction, the geometric period-orbit input, and the actual modular `L`-value specializations of Theorems 1.1–1.2 and Corollaries 1.3–1.5(1)–(2) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the compared theorem plus 18 separate supporting declarations in `ModularLValues`: 11 unconditional supporting engines (Carlson real-structure lifts and `(2πi)`-twist extraction, unipotent translation subgroups and conjugation equivariance, Ramanujan-bound inequality and Hodge–Tate separation, rational `K`-action descent and uniform multiplicity dichotomy, equivariant Lie-algebra Goursat and off-diagonal Hodge vanishing, complex unipotent-orbit vanishing and descent, affine-linear transcendence-degree rank law, oriented cusp-label invariance and single-cusp collapse, formal Rankin–Selberg local Euler identity, `Complex.Gamma` simple-pole residue and functional-equation derivative ratio, and infinite-field subspace avoidance plus `orbitTheta` involution), 3 abstract non-vacuity consistency witnesses, and 4 abstract conditional headline derivations. The compared [proof](RegistrySolution.lean) imports only Mathlib and does not import `ModularLValues`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning and is excluded from proof replay; the solution and supporting library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 10 proof modules (`ModularLValues`, its 8 submodules, and `RegistrySolution`). All 290 requested safe names (290 distinct safe names, 127 private) were covered with 0 missing and 0 skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (53,380 declarations), `con-leche` (53,383 declarations), `con-ron` (53,383 declarations), and bundled NanoDa (55,468 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `ModularLValues_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `2776dbbfc6de7dd333b89758d41374bfe2298ee11a8c912de501db6763109d5c` (53,383 declaration records, 375,806,884 bytes). Both versions of NanoDa reported 55,468 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
