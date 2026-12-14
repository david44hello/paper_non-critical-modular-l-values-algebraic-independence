# Unconditional analytic Rankin–Selberg Euler product, single-cusp collapse, and functional-equation residue

The [single compared theorem](RegistryChallenge.lean) proves the unconditional convergent analytic Rankin–Selberg Euler product over `ℂ` across all prime regimes (unramified, Steinberg/ramified, supercuspidal, and auxiliary prime `q`) with zero omitted primes, sharp right half-plane absolute convergence, and Euler-product nonvanishing, together with the `GL₂(ℤ/Nqℤ)` oriented cusp-label single-cusp collapse, finite-group nontrivial character vanishing, and the Lemma 4.2 Gamma simple-pole residue and completed functional-equation derivative extraction, formalizing [Appendix A (Eqs. (A.1)–(A.2), (A.4)–(A.5), lines 934–944, 1001–1008, 1019–1040) and Section 4.2 Lemma 4.2 (Eq. (4.5), lines 612–622)](https://doi.org/10.5281/zenodo.25177875) (also posted on [Hexagon](https://hexagonmath.org/2612.01963)).

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the three unconditional component modules `ModularRankinSelberg.T01_RankinSelbergEuler`, `T02_SingleCuspCollapse`, and `T03_GammaResidueFuncEq`. The [guide](WHAT_TO_READ.md) explains the divisor-count growth bound `d(n) ≤ C(η) n^η`, Dirichlet convolution and all-prime Euler products, logarithmic exponential nonvanishing, `GL₂(ℤ/Nqℤ)` single-cusp collapse, and Gamma residue extraction, and lists the [7 mapped declarations](CLAIM_MAP.tsv). Geometric Kuga–Sato Eisenstein symbols, Deligne regulator integral unfolding, Hecke analytic continuation, Carlson period extraction, `MT(W)` monodromy, Lie-algebra Goursat, and Theorems 1.1–1.2 / Corollaries 1.3–1.5 remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and component library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 7 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
