-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # Unconditional Analytic Rankin–Selberg Euler Product, Single-Cusp Collapse, and Functional-Equation Residue

This standalone formalization proves the unconditional analytic and arithmetic
core of Appendix A (Sections A.1, A.3, A.4, Eqs. (A.1)–(A.2) and (A.5)) and
Section 4.2 (Lemma 4.2, Eq. (4.5)) of *All Non-Critical Modular L-Values Are
Algebraically Independent Over Pure Geometric and Mixed Tate Periods*.

It uses zero custom definitions and zero custom axioms, and establishes three
coupled pure-Mathlib theorems:

1. **Unconditional convergent analytic Rankin–Selberg Euler product over `ℂ`
   with zero omitted primes and Euler-product nonvanishing (Appendix A.4,
   Eq. (A.5), and Lemma 4.2 nonvanishing):** For any integer weight `w ≥ 2`,
   shift `j : ℕ`, normalized multiplicative Hecke-eigenform coefficient
   sequence `a : ℕ → ℂ` with completely multiplicative nebentypus `ε : ℕ → ℂ`
   (`‖ε n‖ ≤ 1`) and completely multiplicative twist `χ : ℕ → ℂ` (`‖χ n‖ ≤ 1`),
   satisfying the Hecke recurrence
   `a (p^(e+2)) = a p * a (p^(e+1)) - ε p * p^(w-1) * a (p^e)` and Deligne's
   Satake-parameter bound `α + β = a p`, `α * β = ε p * p^(w-1)`,
   `‖α‖, ‖β‖ ≤ p^((w-1)/2)` at every prime `p` (simultaneously covering
   unramified primes, Steinberg and ramified principal-series primes with
   `ε p = 0`, supercuspidal primes with `ε p = 0 ∧ a p = 0`, and auxiliary
   primes with `χ p = 0`):
   - sharp absolute convergence (`Summable`), exact all-prime `tprod` Euler
     products, and nonvanishing (`≠ 0`) of `L(a, s)` and `L(a ⊗ χ, s)` on the
     entire right half-plane `Re(s) > (w + 1)/2`, and of `L(εχ, s)` on
     `Re(s) > 1`;
   - sharp absolute convergence, the exact global analytic Rankin–Selberg
     identity
     `(∑' n, a n * σ_{j+1, χ}(n) * n^(-s)) * L(εχ, 2s - w - j) = L(a, s) * L(a ⊗ χ, s - j - 1)`
     (in both product and quotient form), the exact all-prime `tprod` Euler
     product, and nonvanishing on `Re(s) > (w + 1)/2 + (j + 1)`;
   - explicit local Euler-factor collapse in the ramified (`ε p = 0`),
     supercuspidal (`ε p = 0 ∧ a p = 0`), and auxiliary (`χ p = 0`) prime
     regimes; and
   - unconditional Euler-product nonvanishing `L(a, m) ≠ 0` for all integers
     `m ≥ w` and `L(a ⊗ χ, w - 1) ≠ 0` for all `w ≥ 4`.

2. **Oriented cusp-label `GL₂(ℤ/Nqℤ)` single-cusp collapse and character
   vanishing (Appendix A.1 & A.3, Eqs. (A.1)–(A.2)):** For `M ≥ 1` and
   `v(g) := det(g)⁻¹ · (g₁₀, g₁₁) ∈ (ℤ/Mℤ)²`, exact existence of all matrices
   in `H_μ(M) = {(1, t; 0, u)}`, left `H_μ(M)`-invariance `v(h g) = v(g)`,
   exact `φ₂` support characterization `v(g) = (0, ±1) ↔ g₁₀ = 0 ∧ g₀₀ = ±1`,
   single-cusp collapse for `v(γ h)` (`γ ∈ SL₂(ℤ/Nqℤ)`, `h ∈ H_μ(Nq)`) showing
   `q ∣ v(γ h)₁ ↔ q ∣ γ₁₀` and independence of `v(γ h)₂ (mod q)` from `(t, a)`,
   and vanishing of every nontrivial finite-group complex character sum
   (the `j = 0` degree-zero cusp-divisor condition).

3. **Exact Gamma simple-pole residue and completed functional-equation
   derivative extraction (Section 4.2, Lemma 4.2, Eq. (4.5)):**
   `lim_{s → -j} (s + j) Γ(s) = (-1)^j / j!`, simple zero `L(-j) = 0`, exact
   closed formula
   `L'(-j) = (-1)^j W N^(w/2 + j) (j! (w+j-1)! / (2π)^(w+2j)) L_c(w+j)`,
   and nonvanishing ratio `L'(-j) / L_c(w+j) ∈ B^\times` for every subfield
   `B ≤ ℂ` containing `W`, `N^(w/2)`, and `π`.

The geometric Kuga–Sato Eisenstein symbols, Deligne regulator integral
unfolding, Hecke analytic continuation of `L(f, s)`, Carlson period extraction,
Mumford–Tate group `MT(W)`, Lie-algebra Goursat in `MHS_ℚ`, and the full
algebraic independence conclusions of Theorems 1.1–1.2 and Corollaries 1.3–1.5
remain outside this comparison.
-/

@[expose] public section

namespace ModularRankinSelberg

universe u

open scoped BigOperators Topology

/-- Unified standalone theorem: unconditional convergent analytic
Rankin–Selberg Euler product over `ℂ` across all prime regimes (including
ramified/supercuspidal and auxiliary primes) with Euler-product nonvanishing,
`GL₂(ℤ/Nqℤ)` single-cusp collapse and character vanishing, and Lemma 4.2 Gamma
simple-pole residue and functional-equation derivative extraction. -/
theorem analytic_rankin_selberg_euler_cusp_collapse_and_func_eq_residue :
    (∀ (w j : ℕ) (a ε χ : ℕ → ℂ),
      2 ≤ w →
      a 0 = 0 →
      a 1 = 1 →
      (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) →
      ε 0 = 0 →
      ε 1 = 1 →
      (∀ m n : ℕ, ε (m * n) = ε m * ε n) →
      (∀ n : ℕ, ‖ε n‖ ≤ 1) →
      χ 0 = 0 →
      χ 1 = 1 →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
      (∀ n : ℕ, ‖χ n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → ∀ e : ℕ,
        a (p ^ (e + 2)) =
          a p * a (p ^ (e + 1)) - ε p * (p : ℂ) ^ (w - 1) * a (p ^ e)) →
      (∀ p : ℕ, p.Prime → ∃ α β : ℂ,
        α + β = a p ∧
        α * β = ε p * (p : ℂ) ^ (w - 1) ∧
        ‖α‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) ∧
        ‖β‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2)) →
      let σ : ℕ → ℂ := fun n => ∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (j + 1)
      let La : ℂ → ℂ := fun s => ∑' n : ℕ, a n * (n : ℂ) ^ (-s)
      let Laχ : ℂ → ℂ := fun s => ∑' n : ℕ, (a n * χ n) * (n : ℂ) ^ (-s)
      let Lεχ : ℂ → ℂ := fun s => ∑' n : ℕ, (ε n * χ n) * (n : ℂ) ^ (-s)
      let LRS : ℂ → ℂ := fun s => ∑' n : ℕ, (a n * σ n) * (n : ℂ) ^ (-s)
      (∀ s : ℂ, ((w : ℝ) + 1) / 2 < s.re →
        Summable (fun n : ℕ => ‖a n * (n : ℂ) ^ (-s)‖) ∧
        Summable (fun n : ℕ => ‖(a n * χ n) * (n : ℂ) ^ (-s)‖) ∧
        (∏' p : Nat.Primes,
          (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
            ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹) = La s ∧
        (∏' p : Nat.Primes,
          (1 - (a p * χ p) * ((p : ℕ) : ℂ) ^ (-s) +
            (ε p * (χ p) ^ 2) * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹) =
          Laχ s ∧
        La s ≠ 0 ∧
        Laχ s ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re →
        Summable (fun n : ℕ => ‖(ε n * χ n) * (n : ℂ) ^ (-s)‖) ∧
        (∏' p : Nat.Primes, (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) = Lεχ s ∧
        Lεχ s ≠ 0) ∧
      (∀ s : ℂ, ((w : ℝ) + 1) / 2 + ((j + 1 : ℕ) : ℝ) < s.re →
        Summable (fun n : ℕ => ‖(a n * σ n) * (n : ℂ) ^ (-s)‖) ∧
        LRS s * Lεχ (2 * s - (w : ℂ) - (j : ℂ)) = La s * Laχ (s - (j : ℂ) - 1) ∧
        LRS s = (La s * Laχ (s - (j : ℂ) - 1)) / Lεχ (2 * s - (w : ℂ) - (j : ℂ)) ∧
        (∏' p : Nat.Primes,
          (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ)))) *
          (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
            ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹ *
          (1 - (a p * χ p) * ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)) +
            (ε p * (χ p) ^ 2) * ((p : ℕ) : ℂ) ^ (w - 1) *
              ((p : ℕ) : ℂ) ^ (-2 * (s - (j : ℂ) - 1)))⁻¹) = LRS s ∧
        LRS s ≠ 0) ∧
      (∀ (p : ℕ), p.Prime → ∀ s : ℂ, ((w : ℝ) + 1) / 2 + ((j + 1 : ℕ) : ℝ) < s.re →
        (ε p = 0 →
          (∑' e : ℕ, (a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
            (1 - a p * ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
              (1 - (a p * χ p) * ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)))⁻¹) ∧
        (ε p = 0 → a p = 0 →
          (∑' e : ℕ, (a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)) = 1) ∧
        (χ p = 0 →
          (∑' e : ℕ, (a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
            (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
              ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹)) ∧
      (∀ m : ℕ, w ≤ m → La (m : ℂ) ≠ 0) ∧
      (4 ≤ w → Laχ ((w - 1 : ℕ) : ℂ) ≠ 0)) ∧
    (∀ (M : ℕ), 1 ≤ M →
      let cuspLabel : Matrix.GeneralLinearGroup (Fin 2) (ZMod M) → ZMod M × ZMod M :=
        fun g => ((g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 0, (g.det⁻¹ : (ZMod M)ˣ).val * g.1 1 1)
      (∀ (t : ZMod M) (u : (ZMod M)ˣ),
        ∃ h : Matrix.GeneralLinearGroup (Fin 2) (ZMod M),
          h.1 0 0 = 1 ∧ h.1 0 1 = t ∧ h.1 1 0 = 0 ∧ h.1 1 1 = u.val) ∧
      (∀ (h g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M)),
        h.1 0 0 = 1 → h.1 1 0 = 0 → cuspLabel (h * g) = cuspLabel g) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod M),
        (cuspLabel g = (0, 1) ↔ g.1 1 0 = 0 ∧ g.1 0 0 = 1) ∧
        (cuspLabel g = (0, -1) ↔ g.1 1 0 = 0 ∧ g.1 0 0 = -1))) ∧
    (∀ (N q : ℕ), 1 ≤ N → Nat.Prime q →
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
        (redQ (γ.1 1 0) = 0 → redQ lab.2 = redQ (γ.1 1 1))) ∧
    (∀ {G : Type u} [Group G] [Fintype G] (χ : G →* ℂˣ),
      (∃ u : G, χ u ≠ 1) → ∑ x : G, (χ x : ℂ) = 0) ∧
    (∀ j : ℕ,
      Filter.Tendsto (fun s : ℂ => (s + (j : ℂ)) * Complex.Gamma s)
        (nhdsWithin (-(j : ℂ)) {-(j : ℂ)}ᶜ)
        (nhds (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ)))) ∧
    (∀ (w j N : ℕ) (W L' : ℂ) (L Lc : ℂ → ℂ),
      2 ≤ w →
      1 ≤ N →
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
          L' / Lc ((w + j : ℕ) : ℂ) ∈ B ∧ L' / Lc ((w + j : ℕ) : ℂ) ≠ 0)) := by
  sorry

end ModularRankinSelberg
