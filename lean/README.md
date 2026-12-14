# Unipotent-orbit algebraic independence and affine-linear transcendence-degree classification

The [single compared theorem](RegistryChallenge.lean) extends the algebraic orbit-transfer engine of Section 5.5 and the algebraic rank law in [Corollary 1.5(2)](https://doi.org/10.5281/zenodo.25177875) to arbitrary fields and Zariski-dense translated `x`-fibers. Over any commutative ring `R` and block sizes `m, n : ℕ`, it proves `v ↦ blockNv v` is an injective additive-to-multiplicative representation acting on `blockCW cV z cM` by `blockNv v * blockCW cV z cM = blockCW cV (z + v) cM`. Over any field `E`, subfield `K₀ ≤ E`, possibly dependent `y : Fin k → E`, `x : Fin m → E`, and any family `S : Fin m → Set E` with each `S i` infinite (forcing `E` infinite when `m > 0`), it proves the exact three-way equivalence between `AlgebraicIndependent K₀(y) x`, polynomial invariance on the full translated `x`-fiber `(y, x + v)` (`y` fixed), and invariance on the grid `∀ i, v i ∈ S i`; proves exact finite-coverage base-field descent to any intermediate subfield `K₀ ≤ ℬ ≤ E` (with each `S i` infinite); and for algebraically independent inputs `x : Fin t → E` over a field `K` proves `Algebra.trdeg K K(affineComb α β x) = α.rank` and `AlgebraicIndependent K (affineComb α β x) ↔ LinearIndependent K (fun a => α a) ↔ α.rank = s`.

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains the algebraic construction and lists the [18 separate supporting declarations](CLAIM_MAP.tsv). The comparison excludes the geometric Mumford–Tate group `MT(W)`, `G_ℚ`-normality, `K_f`-multiplicity closure, Lie-algebra Goursat inside `MHS_ℚ`, Deligne/Beilinson modular regulators, Carlson period extraction, the geometric period-orbit input, and the actual modular `L`-value specializations of Theorems 1.1–1.2 and Corollaries 1.3–1.5(1)–(2).

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 19 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
