-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Part 3: Gamma Simple-Pole Residue and Functional-Equation Derivative Extraction

Pure-Mathlib proof of Section 4.2, Lemma 4.2, Eq. (4.5).
-/

@[expose] public section

namespace ModularRankinSelberg

open scoped BigOperators Topology

private lemma natCast_mem_subfield (B : Subfield ℂ) (n : ℕ) : (n : ℂ) ∈ B := by
  induction n with
  | zero => simp [B.zero_mem]
  | succ k ih => simpa using B.add_mem ih B.one_mem

private lemma gamma_shift_prod (j : ℕ) (s : ℂ)
    (hne : ∀ k : ℕ, k ≤ j → s + (k : ℂ) ≠ 0) :
    Complex.Gamma (s + (j : ℂ) + 1) =
      (∏ k ∈ Finset.range (j + 1), (s + (k : ℂ))) * Complex.Gamma s := by
  induction j with
  | zero =>
      rw [Nat.cast_zero, add_zero, zero_add, Finset.range_one, Finset.prod_singleton,
        Nat.cast_zero, add_zero]
      exact Complex.Gamma_add_one s (by simpa using hne 0 (le_refl 0))
  | succ j ih =>
      have hne' : ∀ k : ℕ, k ≤ j → s + (k : ℂ) ≠ 0 := fun k hk => hne k (Nat.le_succ_of_le hk)
      have htop : s + ((j + 1 : ℕ) : ℂ) ≠ 0 := hne (j + 1) (le_refl (j + 1))
      have hstep : Complex.Gamma (s + ((j + 1 : ℕ) : ℂ) + 1) =
          (s + ((j + 1 : ℕ) : ℂ)) * Complex.Gamma (s + ((j + 1 : ℕ) : ℂ)) :=
        Complex.Gamma_add_one _ htop
      rw [hstep]
      have hcast : s + ((j + 1 : ℕ) : ℂ) = s + (j : ℂ) + 1 := by
        push_cast; ring
      rw [hcast, ih hne', Finset.prod_range_succ (n := j + 1)]
      push_cast
      ring

private lemma prod_neg_nat_range (j : ℕ) :
    (∏ k ∈ Finset.range j, (-(j : ℂ) + (k : ℂ))) = (-1 : ℂ) ^ j * (Nat.factorial j : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.prod_range_succ']
      have hterm0 : -(↑(j + 1) : ℂ) + (0 : ℕ) = -((j + 1 : ℕ) : ℂ) := by simp
      have hshift : ∀ k ∈ Finset.range j,
          -(↑(j + 1) : ℂ) + ((k + 1 : ℕ) : ℂ) = -(j : ℂ) + (k : ℂ) := by
        intro k _
        push_cast
        ring
      rw [Finset.prod_congr rfl hshift, ih, hterm0, Nat.factorial_succ]
      push_cast
      ring

/-- Proof of Part 3a: exact simple-pole residue of `Complex.Gamma` at `s = -j`. -/
theorem gamma_simple_pole_residue :
    ∀ j : ℕ,
      Filter.Tendsto (fun s : ℂ => (s + (j : ℂ)) * Complex.Gamma s)
        (nhdsWithin (-(j : ℂ)) {-(j : ℂ)}ᶜ)
        (nhds (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ))) := by
  intro j
  have hprod_ne : (∏ k ∈ Finset.range j, (-(j : ℂ) + (k : ℂ))) ≠ 0 := by
    rw [prod_neg_nat_range]
    exact mul_ne_zero (pow_ne_zero j (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  have hGamma1 : Filter.Tendsto (fun s : ℂ => Complex.Gamma (s + (j : ℂ) + 1))
      (nhdsWithin (-(j : ℂ)) {-(j : ℂ)}ᶜ) (nhds 1) := by
    have hdiff : DifferentiableAt ℂ Complex.Gamma 1 :=
      Complex.differentiableAt_Gamma 1 (fun m => by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith)
    have hcont : ContinuousAt (fun s : ℂ => Complex.Gamma (s + (j : ℂ) + 1)) (-(j : ℂ)) := by
      have h1 : (-(j : ℂ)) + (j : ℂ) + 1 = 1 := by ring
      have hcontG : ContinuousAt Complex.Gamma ((-(j : ℂ)) + (j : ℂ) + 1) := by
        simpa [h1] using hdiff.continuousAt
      have hlin : ContinuousAt (fun s : ℂ => s + (j : ℂ) + 1) (-(j : ℂ)) := by fun_prop
      exact ContinuousAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s + (j : ℂ) + 1) hcontG hlin
    simpa [Complex.Gamma_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun s : ℂ => ∏ k ∈ Finset.range j, (s + (k : ℂ)))
      (nhdsWithin (-(j : ℂ)) {-(j : ℂ)}ᶜ)
      (nhds (∏ k ∈ Finset.range j, (-(j : ℂ) + (k : ℂ)))) := by
    have hcont : Continuous (fun s : ℂ => ∏ k ∈ Finset.range j, (s + (k : ℂ))) := by
      fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Filter.Tendsto
      (fun s : ℂ => Complex.Gamma (s + (j : ℂ) + 1) / (∏ k ∈ Finset.range j, (s + (k : ℂ))))
      (nhdsWithin (-(j : ℂ)) {-(j : ℂ)}ᶜ)
      (nhds (1 / ((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)))) := by
    rw [← prod_neg_nat_range]
    exact hGamma1.div hden hprod_ne
  have hval_eq : (1 : ℂ) / ((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)) =
      ((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ) := by
    have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 : ℂ) / ((-1 : ℂ) ^ j * (Nat.factorial j : ℂ))
        = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) / ((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)) := by rw [hsq]
      _ = ((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ) :=
          mul_div_mul_left _ _ (pow_ne_zero j (by norm_num : (-1 : ℂ) ≠ 0))
  rw [hval_eq] at hdiv
  refine hdiv.congr' ?_
  have hev_ne : ∀ᶠ s : ℂ in nhdsWithin (-(j : ℂ)) {-(j : ℂ)}ᶜ,
      ∀ k : ℕ, k ≤ j → s + (k : ℂ) ≠ 0 := by
    have hball : Metric.ball (-(j : ℂ)) (1 / 2) ∈ nhds (-(j : ℂ)) :=
      Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with s hs_ball hs_ne k hk
    by_cases hkj : k = j
    · subst hkj
      intro h0
      exact hs_ne (eq_neg_of_add_eq_zero_left h0)
    · intro h0
      have hs_eq : s = -(k : ℂ) := eq_neg_of_add_eq_zero_left h0
      have hdist : dist s (-(j : ℂ)) < 1 / 2 := hs_ball
      rw [hs_eq, Complex.dist_eq] at hdist
      have hre : |(-(k : ℝ)) - (-(j : ℝ))| ≤ ‖-(k : ℂ) - -(j : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (-(k : ℂ) - -(j : ℂ))
      have hdiff : (1 : ℝ) ≤ (j : ℝ) - (k : ℝ) := by
        have hkj' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j)
        linarith
      have habs : (1 : ℝ) ≤ |-(k : ℝ) - -(j : ℝ)| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      linarith
  filter_upwards [hev_ne] with s hs
  have hG := gamma_shift_prod j s hs
  rw [Finset.prod_range_succ] at hG
  have hprod_s_ne : (∏ k ∈ Finset.range j, (s + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk =>
      hs k (le_of_lt (Finset.mem_range.mp hk))
  rw [hG]
  field_simp [hprod_s_ne]

private lemma cpow_continuous_of_ne_zero (a : ℂ) (ha : a ≠ 0) :
    Continuous (fun s : ℂ => a ^ s) := by
  have heq : (fun s : ℂ => a ^ s) = fun s => Complex.exp (Complex.log a * s) :=
    funext fun s => Complex.cpow_def_of_ne_zero ha s
  rw [heq]
  fun_prop

/-- Proof of Part 3b: completed functional-equation derivative extraction and
nonvanishing ratio `L'(-j) / L_c(w + j) ∈ B^\times` (Section 4.2, Lemma 4.2, Eq. (4.5)). -/
theorem functional_equation_derivative_extraction :
    ∀ (w j N : ℕ) (W L' : ℂ) (L Lc : ℂ → ℂ),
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
          L' / Lc ((w + j : ℕ) : ℂ) ∈ B ∧ L' / Lc ((w + j : ℕ) : ℂ) ≠ 0) := by
  intro w j N W L' L Lc hw hN hderiv hcontLc hfeq
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h2pipos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pine : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h2pipos
  set s0 : ℂ := -(j : ℂ)
  set wj : ℂ := ((w + j : ℕ) : ℂ)
  have hwj_eq : (w : ℂ) - s0 = wj := by simp [s0, wj]
  have hres := gamma_simple_pole_residue j
  have hLcont : Filter.Tendsto L (nhdsWithin s0 {s0}ᶜ) (nhds (L s0)) :=
    hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hN_lhs : Filter.Tendsto (fun s : ℂ => (N : ℂ) ^ (s / 2))
      (nhdsWithin s0 {s0}ᶜ) (nhds ((N : ℂ) ^ (s0 / 2))) := by
    have hcont : Continuous (fun s : ℂ => (N : ℂ) ^ (s / 2)) :=
      (cpow_continuous_of_ne_zero (N : ℂ) hNne).comp (by fun_prop)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpi_lhs : Filter.Tendsto (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s))
      (nhdsWithin s0 {s0}ᶜ) (nhds ((2 * (Real.pi : ℂ)) ^ (-s0))) := by
    have hcont : Continuous (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s)) :=
      (cpow_continuous_of_ne_zero (2 * (Real.pi : ℂ)) h2pine).comp (by fun_prop)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hN_rhs : Filter.Tendsto (fun s : ℂ => (N : ℂ) ^ (((w : ℂ) - s) / 2))
      (nhdsWithin s0 {s0}ᶜ) (nhds ((N : ℂ) ^ (((w : ℂ) - s0) / 2))) := by
    have hcont : Continuous (fun s : ℂ => (N : ℂ) ^ (((w : ℂ) - s) / 2)) :=
      (cpow_continuous_of_ne_zero (N : ℂ) hNne).comp (by fun_prop)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpi_rhs : Filter.Tendsto (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s)))
      (nhdsWithin s0 {s0}ᶜ) (nhds ((2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s0)))) := by
    have hcont : Continuous (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s))) :=
      (cpow_continuous_of_ne_zero (2 * (Real.pi : ℂ)) h2pine).comp (by fun_prop)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hGamma_rhs : Filter.Tendsto (fun s : ℂ => Complex.Gamma ((w : ℂ) - s))
      (nhdsWithin s0 {s0}ᶜ) (nhds (Complex.Gamma wj)) := by
    have hdiff : DifferentiableAt ℂ Complex.Gamma wj :=
      Complex.differentiableAt_Gamma wj (fun m => by
        intro h
        have hre := congrArg Complex.re h
        simp [wj] at hre
        have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith)
    have hcont : ContinuousAt (fun s : ℂ => Complex.Gamma ((w : ℂ) - s)) s0 := by
      have hlin : ContinuousAt (fun s : ℂ => (w : ℂ) - s) s0 := by fun_prop
      exact (hwj_eq ▸ hdiff.continuousAt).comp hlin
    simpa [hwj_eq] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hLc_rhs : Filter.Tendsto (fun s : ℂ => Lc ((w : ℂ) - s))
      (nhdsWithin s0 {s0}ᶜ) (nhds (Lc wj)) := by
    have hlin : ContinuousAt (fun s : ℂ => (w : ℂ) - s) s0 := by fun_prop
    have hcomp : ContinuousAt (fun s : ℂ => Lc ((w : ℂ) - s)) s0 :=
      (hwj_eq ▸ hcontLc).comp hlin
    simpa [hwj_eq] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
  set Rlim : ℂ :=
    W * (N : ℂ) ^ (((w : ℂ) - s0) / 2) * (2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s0)) *
      Complex.Gamma wj * Lc wj
  have hRHS_lim : Filter.Tendsto
      (fun s : ℂ => W * (N : ℂ) ^ (((w : ℂ) - s) / 2) *
        (2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s)) *
        Complex.Gamma ((w : ℂ) - s) * Lc ((w : ℂ) - s))
      (nhdsWithin s0 {s0}ᶜ) (nhds Rlim) :=
    (((tendsto_const_nhds.mul hN_rhs).mul hpi_rhs).mul hGamma_rhs).mul hLc_rhs
  have hN_lhs_ne : (N : ℂ) ^ (s0 / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hNne]
    exact Complex.exp_ne_zero _
  have hpi_lhs_ne : (2 * (Real.pi : ℂ)) ^ (-s0) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2pine]
    exact Complex.exp_ne_zero _
  have hres_ne : ((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero j (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  have hL0 : L s0 = 0 := by
    have hmul0 : Filter.Tendsto (fun s : ℂ => (s + (j : ℂ)) *
        (W * (N : ℂ) ^ (((w : ℂ) - s) / 2) * (2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s)) *
          Complex.Gamma ((w : ℂ) - s) * Lc ((w : ℂ) - s)))
        (nhdsWithin s0 {s0}ᶜ) (nhds 0) := by
      have hs0 : Filter.Tendsto (fun s : ℂ => s + (j : ℂ))
          (nhdsWithin s0 {s0}ᶜ) (nhds 0) := by
        have hcont : ContinuousAt (fun s : ℂ => s + (j : ℂ)) s0 := by fun_prop
        simpa [s0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hs0.mul hRHS_lim
    have hmul_lhs : Filter.Tendsto
        (fun s : ℂ => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
          ((s + (j : ℂ)) * Complex.Gamma s) * L s)
        (nhdsWithin s0 {s0}ᶜ)
        (nhds ((N : ℂ) ^ (s0 / 2) * (2 * (Real.pi : ℂ)) ^ (-s0) *
          (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ)) * L s0)) :=
      ((hN_lhs.mul hpi_lhs).mul hres).mul hLcont
    have hmul_lhs' : Filter.Tendsto
        (fun s : ℂ => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
          ((s + (j : ℂ)) * Complex.Gamma s) * L s)
        (nhdsWithin s0 {s0}ᶜ) (nhds 0) := by
      refine hmul0.congr' ?_
      filter_upwards [hfeq] with s hs
      linear_combination (s + (j : ℂ)) * hs.symm
    have heq0 : (N : ℂ) ^ (s0 / 2) * (2 * (Real.pi : ℂ)) ^ (-s0) *
        (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ)) * L s0 = 0 :=
      tendsto_nhds_unique hmul_lhs hmul_lhs'
    have hcne : (N : ℂ) ^ (s0 / 2) * (2 * (Real.pi : ℂ)) ^ (-s0) *
        (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hN_lhs_ne hpi_lhs_ne) hres_ne
    exact (mul_eq_zero.mp heq0).resolve_left hcne
  have hslope : Filter.Tendsto (fun s : ℂ => (L s - L s0) / (s - s0))
      (nhdsWithin s0 {s0}ᶜ) (nhds L') := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hfun : slope L s0 = fun s : ℂ => (L s - L s0) / (s - s0) := by
      ext s
      simp [slope, div_eq_inv_mul]
    rwa [hfun] at h1
  have hLHS_lim : Filter.Tendsto
      (fun s : ℂ => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
        Complex.Gamma s * L s)
      (nhdsWithin s0 {s0}ᶜ)
      (nhds ((N : ℂ) ^ (s0 / 2) * (2 * (Real.pi : ℂ)) ^ (-s0) *
        (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ)) * L')) := by
    have hprod := ((hN_lhs.mul hpi_lhs).mul hres).mul hslope
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s + (j : ℂ) ≠ 0 := by
      intro h0
      exact hs (eq_neg_of_add_eq_zero_left h0)
    have hsub : s - s0 = s + (j : ℂ) := by simp [s0, sub_neg_eq_add]
    rw [hL0, sub_zero, hsub]
    field_simp [hne]
  have hLHS_lim' : Filter.Tendsto
      (fun s : ℂ => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
        Complex.Gamma s * L s)
      (nhdsWithin s0 {s0}ᶜ) (nhds Rlim) :=
    hRHS_lim.congr' (hfeq.mono fun _ h => h.symm)
  have heq_lim : (N : ℂ) ^ (s0 / 2) * (2 * (Real.pi : ℂ)) ^ (-s0) *
      (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ)) * L' = Rlim :=
    tendsto_nhds_unique hLHS_lim hLHS_lim'
  have hGamma_wj : Complex.Gamma wj = (Nat.factorial (w + j - 1) : ℂ) := by
    have hwj1 : w + j = (w + j - 1) + 1 := by omega
    have hcast : wj = ((w + j - 1 : ℕ) : ℂ) + 1 := by
      simp only [wj]
      exact_mod_cast hwj1
    rw [hcast, Complex.Gamma_nat_eq_factorial]
  have hN_div : (N : ℂ) ^ (((w : ℂ) - s0) / 2) / (N : ℂ) ^ (s0 / 2) =
      (N : ℂ) ^ (((w : ℂ) / 2) + (j : ℂ)) := by
    rw [← Complex.cpow_sub _ _ hNne]
    congr 1
    simp only [s0]
    ring
  have hpi_div : (2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s0)) / (2 * (Real.pi : ℂ)) ^ (-s0) =
      1 / (2 * (Real.pi : ℂ)) ^ (w + 2 * j) := by
    rw [← Complex.cpow_sub _ _ h2pine]
    have hexp : -((w : ℂ) - s0) - -s0 = -((w + 2 * j : ℕ) : ℂ) := by
      simp only [s0]; push_cast; ring
    rw [hexp, Complex.cpow_neg, Complex.cpow_natCast, one_div]
  have hL'_eq : L' = (-1 : ℂ) ^ j * W * (N : ℂ) ^ (((w : ℂ) / 2) + (j : ℂ)) *
      ((Nat.factorial j : ℂ) * (Nat.factorial (w + j - 1) : ℂ) /
        (2 * (Real.pi : ℂ)) ^ (w + 2 * j)) * Lc wj := by
    have hfac : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hsign_sq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have h1 : L' = Rlim / ((N : ℂ) ^ (s0 / 2) * (2 * (Real.pi : ℂ)) ^ (-s0) *
        (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ))) := by
      have hcne : (N : ℂ) ^ (s0 / 2) * (2 * (Real.pi : ℂ)) ^ (-s0) *
          (((-1 : ℂ) ^ j) / (Nat.factorial j : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hN_lhs_ne hpi_lhs_ne) hres_ne
      exact eq_div_of_mul_eq hcne (by rw [mul_comm]; exact heq_lim)
    rw [h1]
    simp only [Rlim, hGamma_wj]
    have hstep :
        W * (N : ℂ) ^ (((w : ℂ) - s0) / 2) * (2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s0)) *
          (Nat.factorial (w + j - 1) : ℂ) * Lc wj /
          ((N : ℂ) ^ (s0 / 2) * (2 * (Real.pi : ℂ)) ^ (-s0) *
            ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ))) =
        ((-1 : ℂ) ^ j)⁻¹ * W *
          ((N : ℂ) ^ (((w : ℂ) - s0) / 2) / (N : ℂ) ^ (s0 / 2)) *
          ((2 * (Real.pi : ℂ)) ^ (-((w : ℂ) - s0)) / (2 * (Real.pi : ℂ)) ^ (-s0)) *
          ((Nat.factorial j : ℂ) * (Nat.factorial (w + j - 1) : ℂ)) * Lc wj := by
      field_simp [hN_lhs_ne, hpi_lhs_ne, hfac, pow_ne_zero j (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [hstep, hN_div, hpi_div]
    have hinv_sign : ((-1 : ℂ) ^ j)⁻¹ = (-1 : ℂ) ^ j :=
      inv_eq_of_mul_eq_one_right hsign_sq
    rw [hinv_sign]
    ring
  refine ⟨hL0, hL'_eq, ?_⟩
  intro hW hLc
  have hNpow_ne : (N : ℂ) ^ (((w : ℂ) / 2) + (j : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hNne]
    exact Complex.exp_ne_zero _
  have hfac_ne : ((Nat.factorial j : ℂ) * (Nat.factorial (w + j - 1) : ℂ) /
      (2 * (Real.pi : ℂ)) ^ (w + 2 * j)) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (pow_ne_zero _ h2pine)
  have hratio_ne : (-1 : ℂ) ^ j * W * (N : ℂ) ^ (((w : ℂ) / 2) + (j : ℂ)) *
      ((Nat.factorial j : ℂ) * (Nat.factorial (w + j - 1) : ℂ) /
        (2 * (Real.pi : ℂ)) ^ (w + 2 * j)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num)) hW) hNpow_ne) hfac_ne
  have hL'_ne : L' ≠ 0 := by
    rw [hL'_eq]
    exact mul_ne_zero hratio_ne hLc
  refine ⟨hL'_ne, ?_⟩
  intro B hWB hNB hpiB
  have hratio_eq : L' / Lc wj = (-1 : ℂ) ^ j * W * (N : ℂ) ^ (((w : ℂ) / 2) + (j : ℂ)) *
      ((Nat.factorial j : ℂ) * (Nat.factorial (w + j - 1) : ℂ) /
        (2 * (Real.pi : ℂ)) ^ (w + 2 * j)) := by
    rw [hL'_eq, mul_div_cancel_right₀ _ hLc]
  rw [hratio_eq]
  refine ⟨?_, hratio_ne⟩
  have hNsplit : (N : ℂ) ^ (((w : ℂ) / 2) + (j : ℂ)) =
      (N : ℂ) ^ ((w : ℂ) / 2) * (N : ℂ) ^ j := by
    rw [Complex.cpow_add _ _ hNne, Complex.cpow_natCast]
  rw [hNsplit]
  refine B.mul_mem
    (B.mul_mem
      (B.mul_mem (B.pow_mem (B.neg_mem B.one_mem) j) hWB)
      (B.mul_mem hNB (B.pow_mem (natCast_mem_subfield B N) j)))
    (B.div_mem
      (B.mul_mem (natCast_mem_subfield B _) (natCast_mem_subfield B _))
      (B.pow_mem (B.mul_mem (natCast_mem_subfield B 2) hpiB) _))

end ModularRankinSelberg
