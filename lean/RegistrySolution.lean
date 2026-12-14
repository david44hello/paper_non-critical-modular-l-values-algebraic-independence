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
import ModularRankinSelberg.T01_RankinSelbergEuler
import ModularRankinSelberg.T02_SingleCuspCollapse
import ModularRankinSelberg.T03_GammaResidueFuncEq

/-! # Solution: Unconditional Analytic Rankin–Selberg Euler Product, Single-Cusp Collapse, and Functional-Equation Residue

Proves `ModularRankinSelberg.analytic_rankin_selberg_euler_cusp_collapse_and_func_eq_residue`
using zero custom definitions and zero custom axioms by assembling the three
modular pure-Mathlib components (`T01_RankinSelbergEuler`,
`T02_SingleCuspCollapse`, `T03_GammaResidueFuncEq`).
-/

@[expose] public section

namespace ModularRankinSelberg

universe u

open scoped BigOperators Topology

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
          L' / Lc ((w + j : ℕ) : ℂ) ∈ B ∧ L' / Lc ((w + j : ℕ) : ℂ) ≠ 0)) :=
  ⟨analytic_rankin_selberg_euler_product_all_primes,
   cusp_label_hMu_invariance_and_phi2_support,
   single_cusp_collapse_mod_q,
   finite_group_nontrivial_char_sum_zero,
   gamma_simple_pole_residue,
   functional_equation_derivative_extraction⟩

end ModularRankinSelberg
