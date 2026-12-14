-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Part 1: Unconditional Analytic Rankin–Selberg Euler Product over `ℂ`

Pure-Mathlib proof of Appendix A.4, Eq. (A.5), and Lemma 4.2 Euler-product
nonvanishing across all prime regimes (unramified, Steinberg/ramified
principal series, supercuspidal, and auxiliary prime `q`) with zero omitted
primes.
-/

@[expose] public section

namespace ModularRankinSelberg

open scoped BigOperators Topology LSeries.notation

/-! ### Section 1: Pure Algebraic Hecke Recurrence and Formal Local Rankin–Selberg Identity -/

private def heckeSeq (α β : ℂ) (e : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (e + 1), α ^ r * β ^ (e - r)

private lemma heckeSeq_zero (α β : ℂ) : heckeSeq α β 0 = 1 := by
  simp [heckeSeq]

private lemma heckeSeq_one (α β : ℂ) : heckeSeq α β 1 = α + β := by
  simp [heckeSeq, Finset.sum_range_succ]
  ring

private lemma heckeSeq_succ (α β : ℂ) (e : ℕ) :
    heckeSeq α β (e + 1) = α * heckeSeq α β e + β ^ (e + 1) := by
  unfold heckeSeq
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ, Nat.add_sub_add_right]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma heckeSeq_rec (α β : ℂ) (e : ℕ) :
    heckeSeq α β (e + 2) = (α + β) * heckeSeq α β (e + 1) - (α * β) * heckeSeq α β e := by
  have h1 := heckeSeq_succ α β (e + 1)
  have h2 := heckeSeq_succ α β e
  have hβ : β ^ (e + 2) = β * β ^ (e + 1) := by rw [pow_succ']
  rw [h1, hβ]
  have hsub : β ^ (e + 1) = heckeSeq α β (e + 1) - α * heckeSeq α β e := by
    rw [h2]; ring
  rw [hsub]
  ring

private lemma eq_heckeSeq_of_rec {f : ℕ → ℂ} {α β : ℂ}
    (h0 : f 0 = 1) (h1 : f 1 = α + β)
    (hrec : ∀ e : ℕ, f (e + 2) = (α + β) * f (e + 1) - (α * β) * f e) :
    ∀ e : ℕ, f e = heckeSeq α β e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 => rw [h0, heckeSeq_zero]
      | 1 => rw [h1, heckeSeq_one]
      | k + 2 =>
          rw [hrec k, heckeSeq_rec, ih (k + 1) (by omega), ih k (by omega)]

private lemma norm_heckeSeq_le {α β : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hα : ‖α‖ ≤ B) (hβ : ‖β‖ ≤ B) (e : ℕ) :
    ‖heckeSeq α β e‖ ≤ ((e + 1 : ℕ) : ℝ) * B ^ e := by
  unfold heckeSeq
  calc ‖∑ r ∈ Finset.range (e + 1), α ^ r * β ^ (e - r)‖
      ≤ ∑ r ∈ Finset.range (e + 1), ‖α ^ r * β ^ (e - r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (e + 1), B ^ e := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hre : r ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖α‖ ^ r * ‖β‖ ^ (e - r)
            ≤ B ^ r * B ^ (e - r) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα r)
                (pow_le_pow_left₀ (norm_nonneg _) hβ (e - r))
                (pow_nonneg (norm_nonneg _) _) (pow_nonneg hB _)
          _ = B ^ e := by rw [← pow_add, Nat.add_sub_cancel' hre]
    _ = ((e + 1 : ℕ) : ℝ) * B ^ e := by simp

private lemma geomSum_rec (D : ℂ) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 3), D ^ i) =
      (1 + D) * (∑ i ∈ Finset.range (e + 2), D ^ i) -
        D * (∑ i ∈ Finset.range (e + 1), D ^ i) := by
  rw [Finset.sum_range_succ (n := e + 2), Finset.sum_range_succ (n := e + 1),
    pow_succ' D (e + 1)]
  ring

private lemma coeff_mul_linear_factor (c : ℂ) (f : PowerSeries ℂ) :
    ∀ n : ℕ, PowerSeries.coeff n ((1 - PowerSeries.C c * PowerSeries.X) * f) =
      match n with
      | 0 => PowerSeries.coeff 0 f
      | k + 1 => PowerSeries.coeff (k + 1) f - c * PowerSeries.coeff k f
  | 0 => by
      dsimp only
      rw [PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero,
        one_mul]
  | k + 1 => by
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]

private lemma localRankinSeries_main_id (α β D : ℂ) :
    (1 - PowerSeries.C α * PowerSeries.X) *
      (1 - PowerSeries.C β * PowerSeries.X) *
      (1 - PowerSeries.C (α * D) * PowerSeries.X) *
      (1 - PowerSeries.C (β * D) * PowerSeries.X) *
      PowerSeries.mk (fun e => heckeSeq α β e * ∑ i ∈ Finset.range (e + 1), D ^ i) =
      1 - PowerSeries.C (α * β * D) * PowerSeries.X ^ 2 := by
  let S : ℂ := α + β
  let P : ℂ := α * β
  let f : ℕ → ℂ := fun e => heckeSeq α β e * ∑ i ∈ Finset.range (e + 1), D ^ i
  let g0 : PowerSeries ℂ := PowerSeries.mk f
  let g1 : PowerSeries ℂ := (1 - PowerSeries.C (β * D) * PowerSeries.X) * g0
  let g2 : PowerSeries ℂ := (1 - PowerSeries.C (α * D) * PowerSeries.X) * g1
  let g3 : PowerSeries ℂ := (1 - PowerSeries.C β * PowerSeries.X) * g2
  let g4 : PowerSeries ℂ := (1 - PowerSeries.C α * PowerSeries.X) * g3
  have hlhs :
      (1 - PowerSeries.C α * PowerSeries.X) *
        (1 - PowerSeries.C β * PowerSeries.X) *
        (1 - PowerSeries.C (α * D) * PowerSeries.X) *
        (1 - PowerSeries.C (β * D) * PowerSeries.X) * g0 = g4 := by
    simp only [g4, g3, g2, g1, g0, mul_assoc]
  rw [hlhs]
  have hg0 : ∀ n, PowerSeries.coeff n g0 = f n := fun n => PowerSeries.coeff_mk n _
  have hc4 : ∀ n : ℕ, PowerSeries.coeff (n + 4) g4 =
      f (n + 4) - S * (1 + D) * f (n + 3) + (P * (1 + D ^ 2) + S ^ 2 * D) * f (n + 2) -
        P * S * D * (1 + D) * f (n + 1) + P ^ 2 * D ^ 2 * f n := by
    intro n
    simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, S, P]
    ring
  have hrec4 : ∀ n : ℕ,
      f (n + 4) - S * (1 + D) * f (n + 3) + (P * (1 + D ^ 2) + S ^ 2 * D) * f (n + 2) -
        P * S * D * (1 + D) * f (n + 1) + P ^ 2 * D ^ 2 * f n = 0 := by
    intro n
    have hs2 := heckeSeq_rec α β n
    have hs3 := heckeSeq_rec α β (n + 1)
    have hs4 := heckeSeq_rec α β (n + 2)
    have hd2 := geomSum_rec D n
    have hd3 := geomSum_rec D (n + 1)
    have hd4 := geomSum_rec D (n + 2)
    simp only [f, S, P]
    rw [hs4, hs3, hs2, hd4, hd3, hd2]
    ring
  have hf0 : f 0 = 1 := by simp [f, heckeSeq]
  have hf1 : f 1 = (α + β) * (1 + D) := by
    simp only [f, heckeSeq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  have hf2 : f 2 = (α ^ 2 + α * β + β ^ 2) * (1 + D + D ^ 2) := by
    simp only [f, heckeSeq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  have hf3 : f 3 = (α ^ 3 + α ^ 2 * β + α * β ^ 2 + β ^ 3) * (1 + D + D ^ 2 + D ^ 3) := by
    simp only [f, heckeSeq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  ext n
  match n with
  | 0 =>
      simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, hf0, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
  | 1 =>
      simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, hf0, hf1, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
      ring
  | 2 =>
      simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, hf0, hf1, hf2, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
      ring
  | 3 =>
      simp only [g4, g3, g2, g1, coeff_mul_linear_factor, hg0, hf0, hf1, hf2, hf3, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
      ring
  | k + 4 =>
      rw [hc4 k, hrec4 k]
      simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp

private lemma hecke_powerSeries_inv (α β : ℂ) :
    (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) *
      PowerSeries.mk (heckeSeq α β) = 1 := by
  have h := localRankinSeries_main_id α β 0
  have hmk : PowerSeries.mk (fun e => heckeSeq α β e * ∑ i ∈ Finset.range (e + 1), (0 : ℂ) ^ i) =
      PowerSeries.mk (heckeSeq α β) := by
    ext e
    simp only [PowerSeries.coeff_mk]
    have hsum : (∑ i ∈ Finset.range (e + 1), (0 : ℂ) ^ i) = 1 := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsum, mul_one]
  simpa [hmk, mul_zero, zero_mul, map_zero, sub_zero, mul_one] using h

private lemma even_powerSeries_inv (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun e => if Even e then c ^ (e / 2) else 0) = 1 := by
  let P : PowerSeries ℂ := PowerSeries.mk (fun e => if Even e then c ^ (e / 2) else 0)
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul]
  match n with
  | 0 =>
      have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
      simp only [PowerSeries.coeff_mk, hev0, ↓reduceIte, Nat.zero_div, pow_zero]
      have h0 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * P) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      rw [h0, mul_zero, sub_zero]
  | 1 =>
      simp only [PowerSeries.coeff_mk, show ¬ Even (1 : ℕ) by decide, ↓reduceIte, one_ne_zero]
      have h1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * P) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      rw [h1, mul_zero, sub_zero]
  | k + 2 =>
      rw [PowerSeries.coeff_X_pow_mul']
      simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel,
        show k + 2 ≠ 0 by omega, PowerSeries.coeff_mk]
      by_cases hk : Even k
      · have hk2 : Even (k + 2) := hk.add (by decide)
        simp only [hk2, hk, ↓reduceIte]
        have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
        rw [hdiv, pow_succ', sub_self]
      · have hk2 : ¬ Even (k + 2) := by
          intro h
          apply hk
          rcases h with ⟨m, hm⟩
          refine ⟨m - 1, by omega⟩
        simp only [hk2, hk, ↓reduceIte, mul_zero, sub_zero]

/-- Exact finite Cauchy-product identity at every prime power exponent `e : ℕ`. -/
private lemma localRankinSeries_coeff_conv (α β D : ℂ) (e : ℕ) :
    (∑ k ∈ Finset.range (e + 1),
      (heckeSeq α β k * ∑ i ∈ Finset.range (k + 1), D ^ i) *
        (if Even (e - k) then (α * β * D) ^ ((e - k) / 2) else 0)) =
    ∑ k ∈ Finset.range (e + 1),
      heckeSeq α β k * (heckeSeq α β (e - k) * D ^ (e - k)) := by
  let Pa : PowerSeries ℂ := PowerSeries.mk (heckeSeq α β)
  let Pb : PowerSeries ℂ := PowerSeries.mk (fun k => heckeSeq α β k * D ^ k)
  let Ph : PowerSeries ℂ := PowerSeries.mk (fun k => if Even k then (α * β * D) ^ (k / 2) else 0)
  let Pr : PowerSeries ℂ :=
    PowerSeries.mk (fun k => heckeSeq α β k * ∑ i ∈ Finset.range (k + 1), D ^ i)
  have ha : (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) * Pa = 1 :=
    hecke_powerSeries_inv α β
  have hb_eq : Pb = PowerSeries.mk (heckeSeq (α * D) (β * D)) := by
    ext k
    simp only [Pb, PowerSeries.coeff_mk, heckeSeq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mul_pow, mul_pow]
    have hD : D ^ r * D ^ (k - r) = D ^ k := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    calc α ^ r * β ^ (k - r) * D ^ k = α ^ r * β ^ (k - r) * (D ^ r * D ^ (k - r)) := by rw [hD]
      _ = α ^ r * D ^ r * (β ^ (k - r) * D ^ (k - r)) := by ring
  have hb : (1 - PowerSeries.C (α * D) * PowerSeries.X) *
      (1 - PowerSeries.C (β * D) * PowerSeries.X) * Pb = 1 := by
    rw [hb_eq]
    exact hecke_powerSeries_inv (α * D) (β * D)
  have hh : (1 - PowerSeries.C (α * β * D) * PowerSeries.X ^ 2) * Ph = 1 :=
    even_powerSeries_inv (α * β * D)
  have hmain := localRankinSeries_main_id α β D
  have hprod_eq : Pr * Ph = Pa * Pb := by
    have h1 := congrArg (fun x => x * (Pa * Pb * Ph)) hmain
    have hlhs :
        (1 - PowerSeries.C α * PowerSeries.X) *
          (1 - PowerSeries.C β * PowerSeries.X) *
          (1 - PowerSeries.C (α * D) * PowerSeries.X) *
          (1 - PowerSeries.C (β * D) * PowerSeries.X) * Pr * (Pa * Pb * Ph) =
        ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) * Pa) *
          ((1 - PowerSeries.C (α * D) * PowerSeries.X) *
            (1 - PowerSeries.C (β * D) * PowerSeries.X) * Pb) * (Pr * Ph) := by
      ring
    have hrhs :
        (1 - PowerSeries.C (α * β * D) * PowerSeries.X ^ 2) * (Pa * Pb * Ph) =
        ((1 - PowerSeries.C (α * β * D) * PowerSeries.X ^ 2) * Ph) * (Pa * Pb) := by
      ring
    rw [hlhs, hrhs, ha, hb, hh, one_mul, one_mul, one_mul] at h1
    exact h1
  have hc := congrArg (PowerSeries.coeff e) hprod_eq
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hc
  have h1 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i Pr * PowerSeries.coeff j Ph) e
  have h2 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i Pa * PowerSeries.coeff j Pb) e
  rw [h1, h2] at hc
  simpa [Pa, Pb, Ph, Pr, PowerSeries.coeff_mk] using hc

/-! ### Section 2: Sharp Divisor-Function Growth Bound `d(n) ≤ C(δ) · n^δ` -/

private lemma nat_succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih =>
      have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc ((k + 1 : ℕ) + 1 : ℝ) = (k + 1 : ℝ) + 1 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ k := add_le_add ih hk
        _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma bernoulli_real_pow {x : ℝ} (hx : 1 ≤ x) (e : ℕ) :
    1 + (e : ℝ) * (x - 1) ≤ x ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
      have hnonneg : 0 ≤ (k : ℝ) * (x - 1) ^ 2 := by positivity
      calc 1 + ((k + 1 : ℕ) : ℝ) * (x - 1)
          ≤ (1 + (k : ℝ) * (x - 1)) * x := by push_cast; nlinarith
        _ ≤ x ^ k * x := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = x ^ (k + 1) := by rw [pow_succ]

private lemma divisor_count_rpow_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ η := by
  let N0 : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / η)) + 1
  let S : Finset ℕ := (Finset.range N0).filter Nat.Prime
  let c : ℕ → ℝ := fun p => if hp : 1 < (p : ℝ) ^ η then max 1 (2 / ((p : ℝ) ^ η - 1)) else 1
  have hc_ge_one : ∀ p : ℕ, 1 ≤ c p := by
    intro p
    dsimp only [c]
    split_ifs
    · exact le_max_left _ _
    · exact le_refl 1
  have hprime_bound : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      ((e + 1 : ℕ) : ℝ) ≤ (if p ∈ S then c p else 1) * ((p ^ e : ℕ) : ℝ) ^ η := by
    intro p hp e
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpd_gt1 : (1 : ℝ) < (p : ℝ) ^ η := Real.one_lt_rpow hp1 hη
    have hpow_eq : ((p ^ e : ℕ) : ℝ) ^ η = ((p : ℝ) ^ η) ^ e := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos),
        mul_comm, Real.rpow_mul (le_of_lt hp_pos), Real.rpow_natCast]
    rw [hpow_eq]
    by_cases hpS : p ∈ S
    · simp only [hpS, ↓reduceIte]
      have hcp_eq : c p = max 1 (2 / ((p : ℝ) ^ η - 1)) := by
        simp only [c, hpd_gt1, ↓reduceDIte]
      have hcp1 : 1 ≤ c p := hc_ge_one p
      have hcp2 : 2 / ((p : ℝ) ^ η - 1) ≤ c p := hcp_eq ▸ le_max_right _ _
      cases e with
      | zero =>
          simp only [zero_add, Nat.cast_one, pow_zero, mul_one]
          exact hcp1
      | succ k =>
          have hbern := bernoulli_real_pow (le_of_lt hpd_gt1) (k + 1)
          have hdiff_pos : 0 < (p : ℝ) ^ η - 1 := sub_pos.mpr hpd_gt1
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have h1 : (((k + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          have h2 : 2 * ((k + 1 : ℕ) : ℝ) =
              (2 / ((p : ℝ) ^ η - 1)) * (((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ η - 1)) := by
            field_simp [ne_of_gt hdiff_pos]
          have h3 : ((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ η - 1) ≤ ((p : ℝ) ^ η) ^ (k + 1) := by
            linarith
          calc (((k + 1) + 1 : ℕ) : ℝ)
              ≤ (2 / ((p : ℝ) ^ η - 1)) * (((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ η - 1)) := by
                linarith
            _ ≤ c p * ((p : ℝ) ^ η) ^ (k + 1) :=
                mul_le_mul hcp2 h3 (by positivity) (by linarith)
    · simp only [hpS, ↓reduceIte, one_mul]
      have hp_ge : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
        have hnotlt : ¬ p < N0 := fun hlt => hpS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)
        have hceil : Nat.ceil ((2 : ℝ) ^ (1 / η)) ≤ p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt hη),
                Real.rpow_one]
          _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hp_ge (le_of_lt hη)
      have h2pow := (nat_succ_le_two_pow e).trans (pow_le_pow_left₀ (by norm_num) h2le e)
      simpa only [Nat.cast_add, Nat.cast_one] using h2pow
  refine ⟨∏ p ∈ S, c p, Finset.prod_pos fun p _ => lt_of_lt_of_le zero_lt_one (hc_ge_one p), ?_⟩
  intro n hn
  have hprod_bound : ∀ m : ℕ, 1 ≤ m →
      ((m.divisors.card : ℕ) : ℝ) ≤
        (∏ p ∈ m.primeFactors ∩ S, c p) * (m : ℝ) ^ η := by
    intro m
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => intro h; omega
    | one =>
        intro _
        simp
    | prime_pow p e hp he =>
        intro _
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have hpf : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
        rw [hpf]
        by_cases hpS : p ∈ S
        · have hinter : ({p} : Finset ℕ) ∩ S = {p} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hpS⟩⟩
          rw [hinter, Finset.prod_singleton]
          simpa [hpS] using hprime_bound p hp e
        · have hinter : ({p} : Finset ℕ) ∩ S = ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hx⟩; exact hpS hx
          rw [hinter, Finset.prod_empty]
          simpa [hpS] using hprime_bound p hp e
    | coprime a b ha hb hcop iha ihb =>
        intro _
        have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        have hdiv : (a * b).divisors.card = a.divisors.card * b.divisors.card := by
          simpa using congrArg Finset.card hcop.divisors_mul
        have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
          Nat.primeFactors_mul (by omega) (by omega)
        have hdisj : Disjoint (a.primeFactors ∩ S) (b.primeFactors ∩ S) := by
          rw [Finset.disjoint_left]
          intro p hpa hpb
          have hp_a : p.Prime ∧ p ∣ a := by
            have := Nat.mem_primeFactors.mp (Finset.mem_inter.mp hpa).1
            exact ⟨this.1, this.2.1⟩
          have hp_b : p ∣ b := (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hpb).1).2.1
          exact hp_a.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_a.2 hp_b)
        have hinter_union : (a * b).primeFactors ∩ S =
            (a.primeFactors ∩ S) ∪ (b.primeFactors ∩ S) := by
          rw [hpf, Finset.union_inter_distrib_right]
        rw [hdiv, Nat.cast_mul, hinter_union, Finset.prod_union hdisj, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
        have hnn : 0 ≤ (∏ p ∈ a.primeFactors ∩ S, c p) * (a : ℝ) ^ η :=
          mul_nonneg (Finset.prod_nonneg fun p _ => le_trans zero_le_one (hc_ge_one p))
            (Real.rpow_nonneg (Nat.cast_nonneg a) _)
        calc ((a.divisors.card : ℕ) : ℝ) * ((b.divisors.card : ℕ) : ℝ)
            ≤ ((∏ p ∈ a.primeFactors ∩ S, c p) * (a : ℝ) ^ η) *
                ((∏ p ∈ b.primeFactors ∩ S, c p) * (b : ℝ) ^ η) :=
              mul_le_mul (iha ha1) (ihb hb1) (Nat.cast_nonneg _) hnn
          _ = (∏ p ∈ a.primeFactors ∩ S, c p) * (∏ p ∈ b.primeFactors ∩ S, c p) *
                ((a : ℝ) ^ η * (b : ℝ) ^ η) := by ring
  have hone_le_prod : ∀ T : Finset ℕ, 1 ≤ ∏ p ∈ T, c p := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 := hc_ge_one a
        nlinarith
  have hsub : ∏ p ∈ n.primeFactors ∩ S, c p ≤ ∏ p ∈ S, c p := by
    have hsplit : ∏ p ∈ S, c p =
        (∏ p ∈ S \ (n.primeFactors ∩ S), c p) * (∏ p ∈ n.primeFactors ∩ S, c p) :=
      (Finset.prod_sdiff Finset.inter_subset_right).symm
    rw [hsplit]
    exact le_mul_of_one_le_left
      (le_trans zero_le_one (hone_le_prod _))
      (hone_le_prod _)
  exact (hprod_bound n hn).trans
    (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-! ### Section 3: Hecke-Eigenform Bounds, Absolute Convergence, Euler Product, and Nonvanishing -/

private lemma norm_hecke_coeff_le {w : ℕ} {a ε : ℕ → ℂ}
    (ha1 : a 1 = 1)
    (hamul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n)
    (harec : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      a (p ^ (e + 2)) = a p * a (p ^ (e + 1)) - ε p * (p : ℂ) ^ (w - 1) * a (p ^ e))
    (hsat : ∀ p : ℕ, p.Prime → ∃ α β : ℂ,
      α + β = a p ∧ α * β = ε p * (p : ℂ) ^ (w - 1) ∧
      ‖α‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) ∧ ‖β‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2))
    (n : ℕ) (hn : 1 ≤ n) :
    ‖a n‖ ≤ ((n.divisors.card : ℕ) : ℝ) * (n : ℝ) ^ (((w : ℝ) - 1) / 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
      simp [ha1]
  | prime_pow p e hp he =>
      rcases hsat p hp with ⟨α, β, hsum, hprod, hα, hβ⟩
      have hseq : ∀ k : ℕ, a (p ^ k) = heckeSeq α β k := by
        apply eq_heckeSeq_of_rec
        · simpa using ha1
        · simpa using hsum.symm
        · intro k
          rw [harec p hp k, hsum, hprod]
      rw [hseq e, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hB : 0 ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) := Real.rpow_nonneg (Nat.cast_nonneg p) _
      have hpow : ((p : ℝ) ^ (((w : ℝ) - 1) / 2)) ^ e = ((p ^ e : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
      rw [← hpow]
      exact norm_heckeSeq_le hB hα hβ e
  | coprime m k hm hk hcop ihm ihk =>
      have hdiv : (m * k).divisors.card = m.divisors.card * k.divisors.card := by
        simpa using congrArg Finset.card hcop.divisors_mul
      rw [hamul m k hcop, norm_mul, hdiv, Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg k)]
      calc ‖a m‖ * ‖a k‖
          ≤ (((m.divisors.card : ℕ) : ℝ) * (m : ℝ) ^ (((w : ℝ) - 1) / 2)) *
              (((k.divisors.card : ℕ) : ℝ) * (k : ℝ) ^ (((w : ℝ) - 1) / 2)) :=
            mul_le_mul (ihm (by omega)) (ihk (by omega)) (norm_nonneg _) (by positivity)
        _ = ((m.divisors.card : ℕ) : ℝ) * ((k.divisors.card : ℕ) : ℝ) *
              ((m : ℝ) ^ (((w : ℝ) - 1) / 2) * (k : ℝ) ^ (((w : ℝ) - 1) / 2)) := by ring

private lemma norm_sigma_le {j : ℕ} {χ : ℕ → ℂ} (hχnorm : ∀ n : ℕ, ‖χ n‖ ≤ 1) (n : ℕ) :
    ‖∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (j + 1)‖ ≤
      ((n.divisors.card : ℕ) : ℝ) * (n : ℝ) ^ (j + 1) := by
  calc ‖∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (j + 1)‖
      ≤ ∑ d ∈ n.divisors, ‖χ d * (d : ℂ) ^ (j + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (n : ℝ) ^ (j + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdle : d ≤ n :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        calc ‖χ d‖ * (d : ℝ) ^ (j + 1)
            ≤ 1 * (n : ℝ) ^ (j + 1) :=
              mul_le_mul (hχnorm d) (pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast hdle) _)
                (pow_nonneg (Nat.cast_nonneg d) _) zero_le_one
          _ = (n : ℝ) ^ (j + 1) := one_mul _
    _ = ((n.divisors.card : ℕ) : ℝ) * (n : ℝ) ^ (j + 1) := by simp

private lemma summable_hecke_LSeries {w : ℕ} {a ε : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (hamul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n)
    (harec : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      a (p ^ (e + 2)) = a p * a (p ^ (e + 1)) - ε p * (p : ℂ) ^ (w - 1) * a (p ^ e))
    (hsat : ∀ p : ℕ, p.Prime → ∃ α β : ℂ,
      α + β = a p ∧ α * β = ε p * (p : ℂ) ^ (w - 1) ∧
      ‖α‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) ∧ ‖β‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2))
    {s : ℂ} (hs : ((w : ℝ) + 1) / 2 < s.re) :
    Summable (fun n : ℕ => ‖a n * (n : ℂ) ^ (-s)‖) := by
  set η : ℝ := (s.re - ((w : ℝ) + 1) / 2) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  rcases divisor_count_rpow_bound hη with ⟨C, hCpos, hC⟩
  have hsum_ref : Summable (fun n : ℕ => C * ((n : ℝ) ^ (1 + η))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + η)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_ref
  cases n with
  | zero =>
      simp only [ha0, zero_mul, norm_zero]
      positivity
  | succ k =>
      have hn1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hnpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
      have ha_le := norm_hecke_coeff_le ha1 hamul harec hsat (k + 1) hn1
      have hd_le := hC (k + 1) hn1
      have hmul_le : ‖a (k + 1)‖ ≤ C * (((k + 1 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2)) := by
        calc ‖a (k + 1)‖
            ≤ (((k + 1).divisors.card : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) := ha_le
          _ ≤ (C * ((k + 1 : ℕ) : ℝ) ^ η) * ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) :=
              mul_le_mul_of_nonneg_right hd_le (Real.rpow_nonneg (le_of_lt hnpos) _)
          _ = C * (((k + 1 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2)) := by ring
      have hexp : η + ((w : ℝ) - 1) / 2 + -s.re = -(1 + η) := by dsimp only [η]; ring
      calc ‖a (k + 1)‖ * ((k + 1 : ℕ) : ℝ) ^ (-s.re)
          ≤ C * (((k + 1 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2)) *
              ((k + 1 : ℕ) : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right hmul_le (Real.rpow_nonneg (le_of_lt hnpos) _)
        _ = C * (((k + 1 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) *
              ((k + 1 : ℕ) : ℝ) ^ (-s.re)) := by ring
        _ = C * ((k + 1 : ℕ) : ℝ) ^ (-(1 + η)) := by
            rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos, hexp]
        _ = C * (((k + 1 : ℕ) : ℝ) ^ (1 + η))⁻¹ := by rw [Real.rpow_neg (le_of_lt hnpos)]

private lemma natCast_pow_cpow (p e : ℕ) (s : ℂ) :
    ((p ^ e : ℕ) : ℂ) ^ s = (((p : ℕ) : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

private lemma cpow_neg_two_mul (p : ℕ) (hp : p ≠ 0) (s : ℂ) :
    ((p : ℕ) : ℂ) ^ (-2 * s) = (((p : ℕ) : ℂ) ^ (-s)) ^ 2 := by
  have hpne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hexp : (-2 : ℂ) * s = (-s) + (-s) := by ring
  rw [hexp, Complex.cpow_add _ _ hpne, sq]

private lemma local_hecke_tsum {w : ℕ} {a ε : ℕ → ℂ} {p : ℕ} (hp : p.Prime)
    (ha1 : a 1 = 1)
    (harec : ∀ e : ℕ, a (p ^ (e + 2)) = a p * a (p ^ (e + 1)) - ε p * (p : ℂ) ^ (w - 1) * a (p ^ e))
    {α β : ℂ} (hsum : α + β = a p) (hprod : α * β = ε p * (p : ℂ) ^ (w - 1))
    (hα : ‖α‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2)) (hβ : ‖β‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2))
    {s : ℂ} (hs : ((w : ℝ) + 1) / 2 < s.re) :
    (∑' e : ℕ, a (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
      (1 - α * ((p : ℕ) : ℂ) ^ (-s))⁻¹ * (1 - β * ((p : ℕ) : ℂ) ^ (-s))⁻¹ ∧
    (1 - α * ((p : ℕ) : ℂ) ^ (-s))⁻¹ * (1 - β * ((p : ℕ) : ℂ) ^ (-s))⁻¹ =
      (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
        ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹ := by
  set T : ℂ := ((p : ℕ) : ℂ) ^ (-s)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hTnorm : ‖T‖ = (p : ℝ) ^ (-s.re) := by
    simpa [T, Complex.neg_re] using Complex.norm_natCast_cpow_of_pos hp.pos (-s)
  have hαT : ‖α * T‖ < 1 := by
    rw [norm_mul, hTnorm]
    calc ‖α‖ * (p : ℝ) ^ (-s.re)
        ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg (le_of_lt hp_pos) _)
      _ = (p : ℝ) ^ (((w : ℝ) - 1) / 2 + -s.re) := (Real.rpow_add hp_pos _ _).symm
      _ < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hβT : ‖β * T‖ < 1 := by
    rw [norm_mul, hTnorm]
    calc ‖β‖ * (p : ℝ) ^ (-s.re)
        ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hβ (Real.rpow_nonneg (le_of_lt hp_pos) _)
      _ = (p : ℝ) ^ (((w : ℝ) - 1) / 2 + -s.re) := (Real.rpow_add hp_pos _ _).symm
      _ < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hseq : ∀ e : ℕ, a (p ^ e) = heckeSeq α β e := by
    apply eq_heckeSeq_of_rec
    · simpa using ha1
    · simpa using hsum.symm
    · intro e; rw [harec e, hsum, hprod]
  have hsumα : Summable (fun e : ℕ => ‖(α * T) ^ e‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hαT
  have hsumβ : Summable (fun e : ℕ => ‖(β * T) ^ e‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hβT
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsumα hsumβ
  rw [tsum_geometric_of_norm_lt_one hαT, tsum_geometric_of_norm_lt_one hβT] at hcauchy
  have hterm : ∀ e : ℕ,
      (∑ k ∈ Finset.range (e + 1), (α * T) ^ k * (β * T) ^ (e - k)) =
        a (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s) := by
    intro e
    rw [hseq e, natCast_pow_cpow p e (-s), heckeSeq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hke : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow, mul_pow]
    have hTpow : T ^ k * T ^ (e - k) = T ^ e := by rw [← pow_add, Nat.add_sub_cancel' hke]
    calc α ^ k * T ^ k * (β ^ (e - k) * T ^ (e - k))
        = α ^ k * β ^ (e - k) * (T ^ k * T ^ (e - k)) := by ring
      _ = α ^ k * β ^ (e - k) * T ^ e := by rw [hTpow]
  refine ⟨by simpa only [hterm] using hcauchy.symm, ?_⟩
  rw [← mul_inv, cpow_neg_two_mul p hp.ne_zero s]
  congr 1
  calc (1 - α * T) * (1 - β * T)
      = 1 - (α + β) * T + (α * β) * T ^ 2 := by ring
    _ = 1 - a p * T + ε p * ((p : ℕ) : ℂ) ^ (w - 1) * T ^ 2 := by rw [hsum, hprod]

private lemma hecke_eulerProduct_and_ne_zero {w : ℕ} {a ε : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (hamul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n)
    (harec : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      a (p ^ (e + 2)) = a p * a (p ^ (e + 1)) - ε p * (p : ℂ) ^ (w - 1) * a (p ^ e))
    (hsat : ∀ p : ℕ, p.Prime → ∃ α β : ℂ,
      α + β = a p ∧ α * β = ε p * (p : ℂ) ^ (w - 1) ∧
      ‖α‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) ∧ ‖β‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2))
    {s : ℂ} (hs : ((w : ℝ) + 1) / 2 < s.re) :
    Summable (fun n : ℕ => ‖a n * (n : ℂ) ^ (-s)‖) ∧
    (∏' p : Nat.Primes,
      (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
        ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹) =
      (∑' n : ℕ, a n * (n : ℂ) ^ (-s)) ∧
    (∑' n : ℕ, a n * (n : ℂ) ^ (-s)) ≠ 0 := by
  have hsum := summable_hecke_LSeries ha0 ha1 hamul harec hsat hs
  let f : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-s)
  have hf0 : f 0 = 0 := by simp [f, ha0]
  have hf1 : f 1 = 1 := by simp [f, ha1]
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hcop
    simp only [f, hamul m n hcop, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have heuler := EulerProduct.eulerProduct_tprod hf1 hfmul hsum hf0
  have hlocal : ∀ p : Nat.Primes,
      (∑' e : ℕ, f ((p : ℕ) ^ e)) =
        (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
          ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹ := by
    intro p
    rcases hsat p p.prop with ⟨α, β, hsumαβ, hprodαβ, hα, hβ⟩
    have hloc := local_hecke_tsum p.prop ha1 (harec p p.prop) hsumαβ hprodαβ hα hβ hs
    exact hloc.1.trans hloc.2
  have htprod :
      (∏' p : Nat.Primes,
        (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
          ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹) =
        ∑' n : ℕ, f n := by
    simpa only [hlocal] using heuler
  -- Nonvanishing via `Complex.exp` of the summable prime-logarithm series
  let α : Nat.Primes → ℂ := fun p => Classical.choose (hsat p p.prop)
  let β : Nat.Primes → ℂ := fun p => Classical.choose (Classical.choose_spec (hsat p p.prop))
  have hαβ : ∀ p : Nat.Primes,
      α p + β p = a p ∧ α p * β p = ε p * ((p : ℕ) : ℂ) ^ (w - 1) ∧
      ‖α p‖ ≤ ((p : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) ∧
      ‖β p‖ ≤ ((p : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) :=
    fun p => Classical.choose_spec (Classical.choose_spec (hsat p p.prop))
  let u : Nat.Primes → ℂ := fun p => α p * ((p : ℕ) : ℂ) ^ (-s)
  let v : Nat.Primes → ℂ := fun p => β p * ((p : ℕ) : ℂ) ^ (-s)
  have hsum_rpow : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2 - s.re)) := by
    have hfull : Summable (fun n : ℕ => ((n : ℝ) ^ (s.re - ((w : ℝ) - 1) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    refine (hfull.subtype (fun n : ℕ => n.Prime)).congr fun p => ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_neg (Nat.cast_nonneg _)]
    congr 1
    ring
  have hsum_u : Summable u := by
    refine Summable.of_norm_bounded hsum_rpow fun p => ?_
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    dsimp only [u]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re, sub_eq_add_neg,
      Real.rpow_add hp_pos]
    exact mul_le_mul_of_nonneg_right (hαβ p).2.2.1 (Real.rpow_nonneg (le_of_lt hp_pos) _)
  have hsum_v : Summable v := by
    refine Summable.of_norm_bounded hsum_rpow fun p => ?_
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    dsimp only [v]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re, sub_eq_add_neg,
      Real.rpow_add hp_pos]
    exact mul_le_mul_of_nonneg_right (hαβ p).2.2.2 (Real.rpow_nonneg (le_of_lt hp_pos) _)
  have hu_lt1 : ∀ p : Nat.Primes, ‖u p‖ < 1 := by
    intro p
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
    dsimp only [u]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    calc ‖α p‖ * ((p : ℕ) : ℝ) ^ (-s.re)
        ≤ ((p : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) * ((p : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hαβ p).2.2.1 (Real.rpow_nonneg (le_of_lt hp_pos) _)
      _ = ((p : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2 + -s.re) := (Real.rpow_add hp_pos _ _).symm
      _ < ((p : ℕ) : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hv_lt1 : ∀ p : Nat.Primes, ‖v p‖ < 1 := by
    intro p
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
    dsimp only [v]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    calc ‖β p‖ * ((p : ℕ) : ℝ) ^ (-s.re)
        ≤ ((p : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) * ((p : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hαβ p).2.2.2 (Real.rpow_nonneg (le_of_lt hp_pos) _)
      _ = ((p : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2 + -s.re) := (Real.rpow_add hp_pos _ _).symm
      _ < ((p : ℕ) : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hlog_sum : Summable (fun p : Nat.Primes => -Complex.log (1 - u p) + -Complex.log (1 - v p)) :=
    hsum_u.clog_one_sub.neg.add hsum_v.clog_one_sub.neg
  have hexp_tprod := hlog_sum.hasSum.cexp.tprod_eq
  have hexp_term : ∀ p : Nat.Primes,
      Complex.exp (-Complex.log (1 - u p) + -Complex.log (1 - v p)) =
        (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
          ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹ := by
    intro p
    have hu1 : 1 - u p ≠ 0 := fun h => by
      have := sub_eq_zero.mp h
      have h1 : ‖u p‖ = 1 := by rw [← this, norm_one]
      linarith [hu_lt1 p]
    have hv1 : 1 - v p ≠ 0 := fun h => by
      have := sub_eq_zero.mp h
      have h1 : ‖v p‖ = 1 := by rw [← this, norm_one]
      linarith [hv_lt1 p]
    rw [Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_log hu1, Complex.exp_log hv1]
    have hloc := local_hecke_tsum p.prop ha1 (harec p p.prop)
      (hαβ p).1 (hαβ p).2.1 (hαβ p).2.2.1 (hαβ p).2.2.2 hs
    exact hloc.2
  have hne : ∑' n : ℕ, f n ≠ 0 := by
    rw [← htprod]
    have hEq : (∏' p : Nat.Primes,
        (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
          ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹) =
        Complex.exp (∑' p : Nat.Primes, (-Complex.log (1 - u p) + -Complex.log (1 - v p))) := by
      simpa only [Function.comp_apply, hexp_term] using hexp_tprod
    rw [hEq]
    exact Complex.exp_ne_zero _
  exact ⟨hsum, htprod, hne⟩

/-! ### Section 4: Completely Multiplicative Character `L(εχ, s)` and Rankin–Selberg Convolution -/

private lemma dirichlet_char_LSeries {ε χ : ℕ → ℂ}
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 1) (hεmul : ∀ m n, ε (m * n) = ε m * ε n) (hεnorm : ∀ n, ‖ε n‖ ≤ 1)
    (_hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1) (hχmul : ∀ m n, χ (m * n) = χ m * χ n) (hχnorm : ∀ n, ‖χ n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖(ε n * χ n) * (n : ℂ) ^ (-s)‖) ∧
    (∏' p : Nat.Primes, (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) =
      (∑' n : ℕ, (ε n * χ n) * (n : ℂ) ^ (-s)) ∧
    (∑' n : ℕ, (ε n * χ n) * (n : ℂ) ^ (-s)) ≠ 0 := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => (ε n * χ n) * (n : ℂ) ^ (-s)
      map_zero' := by simp [hε0]
      map_one' := by simp [hε1, hχ1]
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · simp [hm, hε0]
        by_cases hn : n = 0
        · simp [hn, hε0]
        simp only [hεmul, hχmul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring }
  have hsum : Summable (fun n : ℕ => ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (Real.summable_nat_rpow_inv.mpr hs)
    cases n with
    | zero =>
        simp [f, hε0]
        positivity
    | succ k =>
        have hn1 : 1 ≤ k + 1 := Nat.succ_pos k
        change ‖(ε (k + 1) * χ (k + 1)) * ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
          (((k + 1 : ℕ) : ℝ) ^ s.re)⁻¹
        rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re,
          Real.rpow_neg (Nat.cast_nonneg _)]
        have h1 : ‖ε (k + 1)‖ * ‖χ (k + 1)‖ ≤ 1 := by
          calc ‖ε (k + 1)‖ * ‖χ (k + 1)‖ ≤ 1 * 1 :=
                mul_le_mul (hεnorm _) (hχnorm _) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hbound := mul_le_mul_of_nonneg_right h1
          (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) s.re))
        rwa [one_mul] at hbound
  have htprod : (∏' p : Nat.Primes, (1 - f p)⁻¹) = ∑' n : ℕ, f n :=
    EulerProduct.eulerProduct_completely_multiplicative_tprod hsum
  have hexp : Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - f p)) = ∑' n : ℕ, f n :=
    EulerProduct.exp_tsum_primes_log_eq_tsum hsum
  exact ⟨hsum, htprod, hexp ▸ Complex.exp_ne_zero _⟩

private lemma sigma_one {j : ℕ} {χ : ℕ → ℂ} (hχ1 : χ 1 = 1) :
    (∑ d ∈ (1 : ℕ).divisors, χ d * (d : ℂ) ^ (j + 1)) = 1 := by
  simp [hχ1]

private lemma sigma_prime_pow {j : ℕ} {χ : ℕ → ℂ} (hχ1 : χ 1 = 1)
    (hχmul : ∀ m n, χ (m * n) = χ m * χ n) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ d ∈ (p ^ e).divisors, χ d * (d : ℂ) ^ (j + 1)) =
      ∑ r ∈ Finset.range (e + 1), (χ p * ((p : ℕ) : ℂ) ^ (j + 1)) ^ r := by
  have hχpow : ∀ r : ℕ, χ (p ^ r) = (χ p) ^ r := by
    intro r
    induction r with
    | zero => simpa using hχ1
    | succ k ih => rw [pow_succ, hχmul, ih, pow_succ]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.Embedding.coeFn_mk, hχpow r, Nat.cast_pow, mul_pow]
  rw [← pow_mul, ← pow_mul, mul_comm (j + 1) r]

private lemma sigma_mul_coprime {j : ℕ} {χ : ℕ → ℂ}
    (hχ1 : χ 1 = 1) (hχmul : ∀ m n, χ (m * n) = χ m * χ n) {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, χ d * (d : ℂ) ^ (j + 1)) =
      (∑ d ∈ m.divisors, χ d * (d : ℂ) ^ (j + 1)) *
        (∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (j + 1)) := by
  let af : ArithmeticFunction ℂ :=
    { toFun := fun d => if d = 0 then 0 else χ d * (d : ℂ) ^ (j + 1)
      map_zero' := rfl }
  let az : ArithmeticFunction ℂ :=
    { toFun := fun d => if d = 0 then 0 else 1
      map_zero' := rfl }
  have haf : af.IsMultiplicative := by
    refine ⟨by simp [af, hχ1], fun {a b} _ => ?_⟩
    by_cases ha : a = 0
    · simp [af, ha]
    by_cases hb : b = 0
    · simp [af, hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [af, ArithmeticFunction.coe_mk, ha, hb, hab, ↓reduceIte, hχmul, Nat.cast_mul, mul_pow]
    ring
  have haz : az.IsMultiplicative := by
    refine ⟨by simp [az], fun {a b} _ => ?_⟩
    by_cases ha : a = 0
    · simp [az, ha]
    by_cases hb : b = 0
    · simp [az, hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp [az, ha, hb, hab]
  have hmul : (af * az).IsMultiplicative := haf.mul haz
  have heval : ∀ k : ℕ, (af * az) k = ∑ d ∈ k.divisors, χ d * (d : ℂ) ^ (j + 1) := by
    intro k
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y => af x * az y)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have hkd0 : k / d ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd))
    simp [af, az, hd0, hkd0]
  rw [← heval (m * n), ← heval m, ← heval n]
  exact hmul.2 hcop

private lemma mult_eq_of_prime_pow {f g : ℕ → ℂ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hfmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    (hgmul : ∀ m n : ℕ, Nat.Coprime m n → g (m * n) = g m * g n)
    (hprime : ∀ p : ℕ, p.Prime → ∀ e : ℕ, f (p ^ e) = g (p ^ e)) :
    ∀ n : ℕ, f n = g n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => rw [hf0, hg0]
  | one => rw [hf1, hg1]
  | prime_pow p e hp _ => exact hprime p hp e
  | coprime a b _ _ hcop iha ihb => rw [hfmul a b hcop, hgmul a b hcop, iha, ihb]

private lemma conv_mul_coprime {f g : ℕ → ℂ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n)
    (hg0 : g 0 = 0) (hg1 : g 1 = 1) (hgmul : ∀ m n, Nat.Coprime m n → g (m * n) = g m * g n) :
    (f ⍟ g) 0 = 0 ∧ (f ⍟ g) 1 = 1 ∧
    ∀ m n : ℕ, Nat.Coprime m n → (f ⍟ g) (m * n) = (f ⍟ g) m * (f ⍟ g) n := by
  let af : ArithmeticFunction ℂ := ⟨f, hf0⟩
  let ag : ArithmeticFunction ℂ := ⟨g, hg0⟩
  have haf : af.IsMultiplicative := ⟨hf1, fun hcop => hfmul _ _ hcop⟩
  have hag : ag.IsMultiplicative := ⟨hg1, fun hcop => hgmul _ _ hcop⟩
  have hmul : (af * ag).IsMultiplicative := haf.mul hag
  have hcoe : f ⍟ g = ⇑(af * ag) := by
    change ⇑(toArithmeticFunction f * toArithmeticFunction g) = ⇑(af * ag)
    have h1 : toArithmeticFunction f = af := by ext n; by_cases h : n = 0 <;> simp [toArithmeticFunction, af, h, hf0]
    have h2 : toArithmeticFunction g = ag := by ext n; by_cases h : n = 0 <;> simp [toArithmeticFunction, ag, h, hg0]
    rw [h1, h2]
  refine ⟨LSeries.convolution_map_zero f g, ?_, ?_⟩
  · rw [hcoe]; exact hmul.1
  · intro m n hcop; rw [hcoe]; exact hmul.2 hcop

private lemma conv_prime_pow (f g : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (f ⍟ g) (p ^ e) = ∑ k ∈ Finset.range (e + 1), f (p ^ k) * g (p ^ (e - k)) := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y => f x * g y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hke : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hke hp.pos]

private lemma lseries_eq_tsum_of_zero {f : ℕ → ℂ} (hf0 : f 0 = 0) (s : ℂ) :
    LSeries f s = ∑' n : ℕ, f n * (n : ℂ) ^ (-s) := by
  unfold LSeries
  congr 1
  ext n
  by_cases hn : n = 0
  · simp [hn, hf0]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

private lemma lseriesSummable_iff_norm_of_zero {f : ℕ → ℂ} (hf0 : f 0 = 0) (s : ℂ) :
    LSeriesSummable f s ↔ Summable (fun n : ℕ => ‖f n * (n : ℂ) ^ (-s)‖) := by
  have heq : LSeries.term f s = fun n : ℕ => f n * (n : ℂ) ^ (-s) := by
    ext n
    by_cases hn : n = 0
    · simp [hn, hf0]
    · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
  unfold LSeriesSummable
  rw [heq, ← summable_norm_iff]

/-- Proof of Part 1: unconditional analytic Rankin–Selberg Euler product over `ℂ`
across all prime regimes (unramified, ramified/Steinberg, supercuspidal, and
auxiliary prime `q`) with Euler-product nonvanishing (Appendix A.4, Eq. (A.5),
and Lemma 4.2 nonvanishing). -/
theorem analytic_rankin_selberg_euler_product_all_primes :
    ∀ (w j : ℕ) (a ε χ : ℕ → ℂ),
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
      (4 ≤ w → Laχ ((w - 1 : ℕ) : ℂ) ≠ 0) := by
  intro w j a ε χ hw ha0 ha1 hamul hε0 hε1 hεmul hεnorm hχ0 hχ1 hχmul hχnorm harec hsat
  dsimp only
  let σ : ℕ → ℂ := fun n => ∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (j + 1)
  let La : ℂ → ℂ := fun s => ∑' n : ℕ, a n * (n : ℂ) ^ (-s)
  let Laχ : ℂ → ℂ := fun s => ∑' n : ℕ, (a n * χ n) * (n : ℂ) ^ (-s)
  let Lεχ : ℂ → ℂ := fun s => ∑' n : ℕ, (ε n * χ n) * (n : ℂ) ^ (-s)
  let LRS : ℂ → ℂ := fun s => ∑' n : ℕ, (a n * σ n) * (n : ℂ) ^ (-s)
  -- Verify twisted pair `(a * χ, ε * χ^2)` satisfies the exact same Hecke & Deligne hypotheses
  have hχpow : ∀ p r : ℕ, χ (p ^ r) = (χ p) ^ r := by
    intro p r
    induction r with
    | zero => simpa using hχ1
    | succ k ih => rw [pow_succ, hχmul, ih, pow_succ]
  have haχ0 : (fun n => a n * χ n) 0 = 0 := by simp [ha0]
  have haχ1 : (fun n => a n * χ n) 1 = 1 := by simp [ha1, hχ1]
  have haχmul : ∀ m n : ℕ, Nat.Coprime m n → (a (m * n) * χ (m * n)) = (a m * χ m) * (a n * χ n) := by
    intro m n hcop; rw [hamul m n hcop, hχmul]; ring
  have haχrec : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      a (p ^ (e + 2)) * χ (p ^ (e + 2)) =
        (a p * χ p) * (a (p ^ (e + 1)) * χ (p ^ (e + 1))) -
          (ε p * (χ p) ^ 2) * (p : ℂ) ^ (w - 1) * (a (p ^ e) * χ (p ^ e)) := by
    intro p hp e
    rw [harec p hp e, hχpow p (e + 2), hχpow p (e + 1), hχpow p e]
    ring
  have haχsat : ∀ p : ℕ, p.Prime → ∃ α β : ℂ,
      α + β = a p * χ p ∧
      α * β = (ε p * (χ p) ^ 2) * (p : ℂ) ^ (w - 1) ∧
      ‖α‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) ∧
      ‖β‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) := by
    intro p hp
    rcases hsat p hp with ⟨α, β, hsum, hprod, hα, hβ⟩
    refine ⟨α * χ p, β * χ p, by rw [← add_mul, hsum], ?_, ?_, ?_⟩
    · calc (α * χ p) * (β * χ p) = (α * β) * (χ p) ^ 2 := by ring
        _ = (ε p * (χ p) ^ 2) * (p : ℂ) ^ (w - 1) := by rw [hprod]; ring
    · rw [norm_mul]
      calc ‖α‖ * ‖χ p‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) * 1 :=
            mul_le_mul hα (hχnorm p) (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        _ = (p : ℝ) ^ (((w : ℝ) - 1) / 2) := mul_one _
    · rw [norm_mul]
      calc ‖β‖ * ‖χ p‖ ≤ (p : ℝ) ^ (((w : ℝ) - 1) / 2) * 1 :=
            mul_le_mul hβ (hχnorm p) (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        _ = (p : ℝ) ^ (((w : ℝ) - 1) / 2) := mul_one _
  -- Part (1a): La and Laχ on Re(s) > (w + 1)/2
  have h1a : ∀ s : ℂ, ((w : ℝ) + 1) / 2 < s.re →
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
      Laχ s ≠ 0 := by
    intro s hs
    have hA := hecke_eulerProduct_and_ne_zero ha0 ha1 hamul harec hsat hs
    have hAχ := hecke_eulerProduct_and_ne_zero haχ0 haχ1 haχmul haχrec haχsat hs
    exact ⟨hA.1, hAχ.1, hA.2.1, hAχ.2.1, hA.2.2, hAχ.2.2⟩
  -- Part (1b): Lεχ on Re(s) > 1
  have h1b : ∀ s : ℂ, 1 < s.re →
      Summable (fun n : ℕ => ‖(ε n * χ n) * (n : ℂ) ^ (-s)‖) ∧
      (∏' p : Nat.Primes, (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) = Lεχ s ∧
      Lεχ s ≠ 0 :=
    fun s hs => dirichlet_char_LSeries hε0 hε1 hεmul hεnorm hχ0 hχ1 hχmul hχnorm hs
  -- Helper: sharp summability of LRS on Re(s) > (w + 1)/2 + (j + 1)
  have hsum_LRS : ∀ s : ℂ, ((w : ℝ) + 1) / 2 + ((j + 1 : ℕ) : ℝ) < s.re →
      Summable (fun n : ℕ => ‖(a n * σ n) * (n : ℂ) ^ (-s)‖) := by
    intro s hs
    set η : ℝ := (s.re - (((w : ℝ) + 1) / 2 + ((j + 1 : ℕ) : ℝ))) / 4
    have hη : 0 < η := by dsimp only [η]; linarith
    rcases divisor_count_rpow_bound hη with ⟨C, hCpos, hC⟩
    have hsum_ref : Summable (fun n : ℕ => C ^ 2 * ((n : ℝ) ^ (1 + 2 * η))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + 2 * η)).mul_left (C ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_ref
    cases n with
    | zero =>
        simp only [ha0, zero_mul, norm_zero]
        positivity
    | succ k =>
        have hn1 : 1 ≤ k + 1 := Nat.succ_pos k
        have hnpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
        rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
        have ha_le := norm_hecke_coeff_le ha1 hamul harec hsat (k + 1) hn1
        have hσ_le : ‖σ (k + 1)‖ ≤ (((k + 1).divisors.card : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (j + 1) :=
          norm_sigma_le hχnorm (k + 1)
        have hd_le := hC (k + 1) hn1
        have hpow_j : ((k + 1 : ℕ) : ℝ) ^ (j + 1) = ((k + 1 : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ)) :=
          (Real.rpow_natCast _ _).symm
        have hprod_le :
            ‖a (k + 1)‖ * ‖σ (k + 1)‖ ≤
              C ^ 2 * (((k + 1 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ η *
                ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) *
                ((k + 1 : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ))) := by
          calc ‖a (k + 1)‖ * ‖σ (k + 1)‖
              ≤ ((((k + 1).divisors.card : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2)) *
                  ((((k + 1).divisors.card : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (j + 1)) :=
                mul_le_mul ha_le hσ_le (norm_nonneg _) (by positivity)
            _ ≤ ((C * ((k + 1 : ℕ) : ℝ) ^ η) * ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2)) *
                  ((C * ((k + 1 : ℕ) : ℝ) ^ η) * ((k + 1 : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ))) := by
                rw [hpow_j]
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_right hd_le (Real.rpow_nonneg (le_of_lt hnpos) _))
                  (mul_le_mul_of_nonneg_right hd_le (Real.rpow_nonneg (le_of_lt hnpos) _))
                  (by positivity) (by positivity)
            _ = C ^ 2 * (((k + 1 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ η *
                  ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) *
                  ((k + 1 : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ))) := by ring
        have hexp : η + η + ((w : ℝ) - 1) / 2 + ((j + 1 : ℕ) : ℝ) + -s.re = -(1 + 2 * η) := by
          dsimp only [η]; ring
        calc ‖a (k + 1)‖ * ‖σ (k + 1)‖ * ((k + 1 : ℕ) : ℝ) ^ (-s.re)
            ≤ C ^ 2 * (((k + 1 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ η *
                ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) *
                ((k + 1 : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ))) *
                ((k + 1 : ℕ) : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg (le_of_lt hnpos) _)
          _ = C ^ 2 * (((k + 1 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ η *
                ((k + 1 : ℕ) : ℝ) ^ (((w : ℝ) - 1) / 2) *
                ((k + 1 : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ)) *
                ((k + 1 : ℕ) : ℝ) ^ (-s.re)) := by ring
          _ = C ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(1 + 2 * η)) := by
              rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos,
                ← Real.rpow_add hnpos, hexp]
          _ = C ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (1 + 2 * η))⁻¹ := by
              rw [Real.rpow_neg (le_of_lt hnpos)]
  -- Helper: exact local prime-power Rankin-Selberg Euler factor at EVERY prime p
  have hlocal_RS : ∀ (p : ℕ), p.Prime → ∀ s : ℂ, ((w : ℝ) + 1) / 2 + ((j + 1 : ℕ) : ℝ) < s.re →
      (∑' e : ℕ, (a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
        (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ)))) *
        (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
          ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹ *
        (1 - (a p * χ p) * ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)) +
          (ε p * (χ p) ^ 2) * ((p : ℕ) : ℂ) ^ (w - 1) *
            ((p : ℕ) : ℂ) ^ (-2 * (s - (j : ℂ) - 1)))⁻¹ := by
    intro p hp s hs
    rcases hsat p hp with ⟨α, β, hsumαβ, hprodαβ, hα, hβ⟩
    have hseq : ∀ e : ℕ, a (p ^ e) = heckeSeq α β e := by
      apply eq_heckeSeq_of_rec
      · simpa using ha1
      · simpa using hsumαβ.symm
      · intro e; rw [harec p hp e, hsumαβ, hprodαβ]
    set T : ℂ := ((p : ℕ) : ℂ) ^ (-s)
    set D : ℂ := χ p * ((p : ℕ) : ℂ) ^ (j + 1)
    have hpne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hs1 : ((w : ℝ) + 1) / 2 < s.re := by
      have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hs2 : ((w : ℝ) + 1) / 2 < (s - (j : ℂ) - 1).re := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
      push_cast at hs
      linarith
    have hs3 : (1 : ℝ) < (2 * s - (w : ℂ) - (j : ℂ)).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, Complex.natCast_re]
      push_cast at hs
      linarith
    have hDT : D * T = χ p * ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)) := by
      dsimp only [D, T]
      have hexp : -(s - (j : ℂ) - 1) = ((j + 1 : ℕ) : ℂ) + (-s) := by push_cast; ring
      rw [hexp, Complex.cpow_add _ _ hpne, Complex.cpow_natCast, mul_assoc]
    have hαβDT2 : (α * β * D) * T ^ 2 =
        (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ))) := by
      rw [hprodαβ]
      dsimp only [D, T]
      have hexp : -(2 * s - (w : ℂ) - (j : ℂ)) =
          ((w - 1 : ℕ) : ℂ) + ((j + 1 : ℕ) : ℂ) + (-2 * s) := by
        have hw1 : ((w - 1 : ℕ) : ℂ) = (w : ℂ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ w)
        rw [hw1]; push_cast; ring
      rw [hexp, Complex.cpow_add _ _ hpne, Complex.cpow_add _ _ hpne,
        Complex.cpow_natCast, Complex.cpow_natCast, cpow_neg_two_mul p hp.ne_zero s]
      ring
    -- Local norm-summability of the four prime-power series
    have hRS_norm : Summable (fun e : ℕ => ‖(a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)‖) := by
      have hfull := hsum_LRS s hs
      exact hfull.comp_injective (Nat.pow_right_injective hp.two_le)
    have hH_norm_lt : ‖(α * β * D) * T ^ 2‖ < 1 := by
      rw [hαβDT2, norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      have h1 : ‖ε p * χ p‖ ≤ 1 := by
        rw [norm_mul]
        calc ‖ε p‖ * ‖χ p‖ ≤ 1 * 1 := mul_le_mul (hεnorm p) (hχnorm p) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h2 : (p : ℝ) ^ (-(2 * s - (w : ℂ) - (j : ℂ)).re) < 1 := by
        calc (p : ℝ) ^ (-(2 * s - (w : ℂ) - (j : ℂ)).re)
            < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
          _ = 1 := Real.rpow_zero _
      calc ‖ε p * χ p‖ * (p : ℝ) ^ (-(2 * s - (w : ℂ) - (j : ℂ)).re)
          ≤ 1 * (p : ℝ) ^ (-(2 * s - (w : ℂ) - (j : ℂ)).re) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hp_pos) _)
        _ < 1 := by linarith
    let hTerm : ℕ → ℂ := fun e => (if Even e then (α * β * D) ^ (e / 2) else 0) * T ^ e
    have h2inj : Function.Injective (fun k : ℕ => 2 * k) := fun _ _ h => by
      dsimp only at h; omega
    have hTerm_zero : ∀ n ∉ Set.range (fun k : ℕ => 2 * k), hTerm n = 0 := by
      intro n hn
      have hnot : ¬ Even n := by
        rintro ⟨k, hk⟩
        exact hn ⟨k, by dsimp only; omega⟩
      simp [hTerm, hnot]
    have hTerm_even : ∀ k : ℕ, hTerm (2 * k) = ((α * β * D) * T ^ 2) ^ k := by
      intro k
      dsimp only [hTerm]
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simp only [hev, ↓reduceIte, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
      rw [pow_mul, ← mul_pow]
    have hH_sum : Summable (fun e : ℕ => ‖hTerm e‖) := by
      have hgeom : Summable (fun k : ℕ => ‖((α * β * D) * T ^ 2) ^ k‖) := by
        simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hH_norm_lt
      refine (h2inj.summable_iff (f := fun e : ℕ => ‖hTerm e‖) ?_).mp ?_
      · intro n hn; rw [hTerm_zero n hn, norm_zero]
      · exact hgeom.congr fun k => by dsimp only [Function.comp_apply]; rw [hTerm_even k]
    have hH_val : (∑' e : ℕ, hTerm e) =
        (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ))))⁻¹ := by
      rw [← hαβDT2, ← tsum_geometric_of_norm_lt_one hH_norm_lt]
      have hgeom_sum : HasSum (fun k : ℕ => hTerm (2 * k))
          (∑' k : ℕ, ((α * β * D) * T ^ 2) ^ k) := by
        simpa only [hTerm_even] using (summable_geometric_of_norm_lt_one hH_norm_lt).hasSum
      exact ((h2inj.hasSum_iff hTerm_zero).mp hgeom_sum).tsum_eq
    have hA_norm : Summable (fun e : ℕ => ‖a (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s)‖) :=
      (h1a s hs1).1.comp_injective (Nat.pow_right_injective hp.two_le)
    have hB_norm : Summable (fun e : ℕ => ‖(a (p ^ e) * χ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1))‖) :=
      (h1a (s - (j : ℂ) - 1) hs2).2.1.comp_injective (Nat.pow_right_injective hp.two_le)
    have hLHS_cauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hRS_norm hH_sum
    have hRHS_cauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hA_norm hB_norm
    have hconv_eq :
        (∑' e : ℕ, ∑ k ∈ Finset.range (e + 1),
          ((a (p ^ k) * σ (p ^ k)) * ((p ^ k : ℕ) : ℂ) ^ (-s)) * hTerm (e - k)) =
        (∑' e : ℕ, ∑ k ∈ Finset.range (e + 1),
          (a (p ^ k) * ((p ^ k : ℕ) : ℂ) ^ (-s)) *
            ((a (p ^ (e - k)) * χ (p ^ (e - k))) *
              ((p ^ (e - k) : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)))) := by
      congr 1
      ext e
      have hL : (∑ k ∈ Finset.range (e + 1),
          ((a (p ^ k) * σ (p ^ k)) * ((p ^ k : ℕ) : ℂ) ^ (-s)) * hTerm (e - k)) =
          (∑ k ∈ Finset.range (e + 1),
            (heckeSeq α β k * ∑ i ∈ Finset.range (k + 1), D ^ i) *
              (if Even (e - k) then (α * β * D) ^ ((e - k) / 2) else 0)) * T ^ e := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hke : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [σ, hTerm]
        rw [hseq k, sigma_prime_pow hχ1 hχmul hp k, natCast_pow_cpow p k (-s)]
        have hTpow : T ^ k * T ^ (e - k) = T ^ e := by rw [← pow_add, Nat.add_sub_cancel' hke]
        calc heckeSeq α β k * (∑ r ∈ Finset.range (k + 1), D ^ r) * T ^ k *
              ((if Even (e - k) then (α * β * D) ^ ((e - k) / 2) else 0) * T ^ (e - k))
            = heckeSeq α β k * (∑ r ∈ Finset.range (k + 1), D ^ r) *
                (if Even (e - k) then (α * β * D) ^ ((e - k) / 2) else 0) *
                (T ^ k * T ^ (e - k)) := by ring
          _ = heckeSeq α β k * (∑ r ∈ Finset.range (k + 1), D ^ r) *
                (if Even (e - k) then (α * β * D) ^ ((e - k) / 2) else 0) * T ^ e := by rw [hTpow]
      have hR : (∑ k ∈ Finset.range (e + 1),
          (a (p ^ k) * ((p ^ k : ℕ) : ℂ) ^ (-s)) *
            ((a (p ^ (e - k)) * χ (p ^ (e - k))) *
              ((p ^ (e - k) : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)))) =
          (∑ k ∈ Finset.range (e + 1),
            heckeSeq α β k * (heckeSeq α β (e - k) * D ^ (e - k))) * T ^ e := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hke : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hseq k, hseq (e - k), hχpow p (e - k),
          natCast_pow_cpow p k (-s),
          natCast_pow_cpow p (e - k) (-(s - (j : ℂ) - 1))]
        have hDTpow : (χ p) ^ (e - k) * (((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1))) ^ (e - k) =
            D ^ (e - k) * T ^ (e - k) := by
          rw [← mul_pow, ← hDT, mul_pow]
        have hTpow : T ^ k * T ^ (e - k) = T ^ e := by rw [← pow_add, Nat.add_sub_cancel' hke]
        calc heckeSeq α β k * T ^ k *
              (heckeSeq α β (e - k) * (χ p) ^ (e - k) *
                (((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1))) ^ (e - k))
            = heckeSeq α β k * heckeSeq α β (e - k) * T ^ k *
                ((χ p) ^ (e - k) * (((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1))) ^ (e - k)) := by ring
          _ = heckeSeq α β k * heckeSeq α β (e - k) * T ^ k * (D ^ (e - k) * T ^ (e - k)) := by
                rw [hDTpow]
          _ = heckeSeq α β k * (heckeSeq α β (e - k) * D ^ (e - k)) * (T ^ k * T ^ (e - k)) := by ring
          _ = heckeSeq α β k * (heckeSeq α β (e - k) * D ^ (e - k)) * T ^ e := by rw [hTpow]
      rw [hL, hR, localRankinSeries_coeff_conv α β D e]
    have hprod_tsum :
        (∑' e : ℕ, (a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)) *
          (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ))))⁻¹ =
        (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
          ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹ *
        (1 - (a p * χ p) * ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)) +
          (ε p * (χ p) ^ 2) * ((p : ℕ) : ℂ) ^ (w - 1) *
            ((p : ℕ) : ℂ) ^ (-2 * (s - (j : ℂ) - 1)))⁻¹ := by
      have hA_loc := local_hecke_tsum hp ha1 (harec p hp) hsumαβ hprodαβ hα hβ hs1
      rcases haχsat p hp with ⟨α', β', hsum', hprod', hα', hβ'⟩
      have hB_loc := local_hecke_tsum (a := fun n => a n * χ n) (ε := fun n => ε n * (χ n) ^ 2)
        hp haχ1 (haχrec p hp) hsum' hprod' hα' hβ' hs2
      rw [← hH_val, hLHS_cauchy, hconv_eq, ← hRHS_cauchy,
        hA_loc.1.trans hA_loc.2, hB_loc.1.trans hB_loc.2]
    have hden_ne : 1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ))) ≠ 0 := by
      intro h0
      have h1 : ‖(α * β * D) * T ^ 2‖ = 1 := by
        rw [hαβDT2, ← sub_eq_zero.mp h0, norm_one]
      linarith
    have hmul := congrArg (fun z => z * (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ))))) hprod_tsum
    rw [mul_assoc, inv_mul_cancel₀ hden_ne, mul_one] at hmul
    rw [hmul]
    ring
  -- Part (1c): Global analytic Rankin-Selberg identity, Euler product, and nonvanishing
  have h1c : ∀ s : ℂ, ((w : ℝ) + 1) / 2 + ((j + 1 : ℕ) : ℝ) < s.re →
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
      LRS s ≠ 0 := by
    intro s hs
    have hs1 : ((w : ℝ) + 1) / 2 < s.re := by
      have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hs2 : ((w : ℝ) + 1) / 2 < (s - (j : ℂ) - 1).re := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
      push_cast at hs; linarith
    have hs3 : (1 : ℝ) < (2 * s - (w : ℂ) - (j : ℂ)).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, Complex.natCast_re]
      push_cast at hs; linarith
    have hsumRS := hsum_LRS s hs
    have hLa := h1a s hs1
    have hLaχ := h1a (s - (j : ℂ) - 1) hs2
    have hLεχ := h1b (2 * s - (w : ℂ) - (j : ℂ)) hs3
    -- Set up the four multiplicative arithmetic sequences for Dirichlet convolution
    let F : ℕ → ℂ := fun n => a n * σ n
    let H : ℕ → ℂ := fun n =>
      if Nat.sqrt n * Nat.sqrt n = n then
        (ε (Nat.sqrt n) * χ (Nat.sqrt n)) * ((Nat.sqrt n : ℕ) : ℂ) ^ (w + j)
      else 0
    let A : ℕ → ℂ := a
    let B : ℕ → ℂ := fun n => (a n * χ n) * (n : ℂ) ^ (j + 1)
    have hF0 : F 0 = 0 := by simp [F, ha0]
    have hF1 : F 1 = 1 := by simp [F, ha1, hχ1, σ]
    have hFmul : ∀ m n : ℕ, Nat.Coprime m n → F (m * n) = F m * F n := by
      intro m n hcop
      simp only [F, hamul m n hcop, σ, sigma_mul_coprime hχ1 hχmul hcop]
      ring
    have hH0 : H 0 = 0 := by simp [H, hε0]
    have hH1 : H 1 = 1 := by simp [H, hε1, hχ1]
    have hsq_coprime_left : ∀ m n : ℕ, Nat.Coprime m n →
        Nat.sqrt (m * n) * Nat.sqrt (m * n) = m * n →
        Nat.sqrt m * Nat.sqrt m = m := by
      intro m n hcop hsq
      by_cases hm0 : m = 0
      · subst hm0; simp
      by_cases hn0 : n = 0
      · subst hn0
        have hm1 : m = 1 := by simpa using hcop
        subst hm1; simp
      set k := Nat.sqrt (m * n)
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hsq
        exact (mul_ne_zero hm0 hn0) hsq.symm
      set g := Nat.gcd k m
      have hg0 : g ≠ 0 := Nat.gcd_ne_zero_right hm0
      have hgm : g * g = m := by
        refine Nat.eq_of_factorization_eq (mul_ne_zero hg0 hg0) hm0 fun p => ?_
        rw [Nat.factorization_mul hg0 hg0, Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_gcd hk0 hm0, Finsupp.inf_apply]
        have hfac := congrArg (fun x : ℕ => x.factorization p) hsq
        rw [Nat.factorization_mul hk0 hk0, Nat.factorization_mul hm0 hn0,
          Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply] at hfac
        by_cases hmp : m.factorization p = 0
        · simp [hmp]
        · have hnp : n.factorization p = 0 := by
            have hpm : p ∣ m := Nat.dvd_of_factorization_pos hmp
            have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hmp)
            have hnotn : ¬ p ∣ n := fun hpn =>
              hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
            exact Nat.factorization_eq_zero_of_not_dvd hnotn
          rw [hnp, add_zero] at hfac
          have hle : k.factorization p ≤ m.factorization p := by omega
          rw [inf_eq_left.mpr hle]
          exact hfac
      rw [← hgm, Nat.sqrt_eq]
    have hHmul : ∀ m n : ℕ, Nat.Coprime m n → H (m * n) = H m * H n := by
      intro m n hcop
      dsimp only [H]
      by_cases hm : Nat.sqrt m * Nat.sqrt m = m
      · by_cases hn : Nat.sqrt n * Nat.sqrt n = n
        · have hmn_eq : (Nat.sqrt m * Nat.sqrt n) * (Nat.sqrt m * Nat.sqrt n) = m * n := by
            calc (Nat.sqrt m * Nat.sqrt n) * (Nat.sqrt m * Nat.sqrt n)
                = (Nat.sqrt m * Nat.sqrt m) * (Nat.sqrt n * Nat.sqrt n) := by ring
              _ = m * n := by rw [hm, hn]
          have hsqrt_mn : Nat.sqrt (m * n) = Nat.sqrt m * Nat.sqrt n := by
            rw [← hmn_eq, Nat.sqrt_eq]
          have hmn : Nat.sqrt (m * n) * Nat.sqrt (m * n) = m * n := by rw [hsqrt_mn, hmn_eq]
          simp only [hm, hn, hmn, ↓reduceIte]
          rw [hsqrt_mn, hεmul, hχmul, Nat.cast_mul, mul_pow]
          ring
        · have hmn : ¬ Nat.sqrt (m * n) * Nat.sqrt (m * n) = m * n := by
            intro hsq
            apply hn
            rw [mul_comm m n] at hsq
            exact hsq_coprime_left n m hcop.symm hsq
          simp only [hm, hn, hmn, ↓reduceIte, mul_zero]
      · have hmn : ¬ Nat.sqrt (m * n) * Nat.sqrt (m * n) = m * n := fun hsq =>
          hm (hsq_coprime_left m n hcop hsq)
        simp only [hm, hmn, ↓reduceIte, zero_mul]
    have hB0 : B 0 = 0 := by simp [B, ha0]
    have hB1 : B 1 = 1 := by simp [B, ha1, hχ1]
    have hBmul : ∀ m n : ℕ, Nat.Coprime m n → B (m * n) = B m * B n := by
      intro m n hcop
      simp only [B, hamul m n hcop, hχmul, Nat.cast_mul, mul_pow]
      ring
    -- Show F ⍟ H = A ⍟ B via multiplicativity + prime-power agreement
    have hFH_mult := conv_mul_coprime hF0 hF1 hFmul hH0 hH1 hHmul
    have hAB_mult := conv_mul_coprime ha0 ha1 hamul hB0 hB1 hBmul
    have hconv_pt : ∀ n : ℕ, (F ⍟ H) n = (A ⍟ B) n := by
      refine mult_eq_of_prime_pow hFH_mult.1 hAB_mult.1 hFH_mult.2.1 hAB_mult.2.1
        hFH_mult.2.2 hAB_mult.2.2 ?_
      intro p hp e
      rw [conv_prime_pow F H hp e, conv_prime_pow A B hp e]
      rcases hsat p hp with ⟨α, β, hsumαβ, hprodαβ, _, _⟩
      have hseq : ∀ k : ℕ, a (p ^ k) = heckeSeq α β k := by
        apply eq_heckeSeq_of_rec
        · simpa using ha1
        · simpa using hsumαβ.symm
        · intro k; rw [harec p hp k, hsumαβ, hprodαβ]
      have hεpow : ∀ r : ℕ, ε (p ^ r) = (ε p) ^ r := by
        intro r
        induction r with
        | zero => simpa using hε1
        | succ k ih => rw [pow_succ, hεmul, ih, pow_succ]
      set D : ℂ := χ p * ((p : ℕ) : ℂ) ^ (j + 1)
      have hH_pp : ∀ r : ℕ, H (p ^ r) = if Even r then (α * β * D) ^ (r / 2) else 0 := by
        intro r
        dsimp only [H]
        by_cases hr : Even r
        · rcases hr with ⟨k, hk⟩
          have hpow_eq : p ^ k * p ^ k = p ^ r := by rw [← pow_add, ← hk]
          have hsqrt : Nat.sqrt (p ^ r) = p ^ k := by rw [← hpow_eq, Nat.sqrt_eq]
          have hsq : Nat.sqrt (p ^ r) * Nat.sqrt (p ^ r) = p ^ r := by rw [hsqrt, hpow_eq]
          have hevr : Even r := ⟨k, hk⟩
          simp only [hsq, hevr, ↓reduceIte]
          rw [hsqrt, hεpow k, hχpow p k, show r / 2 = k by omega, hprodαβ]
          dsimp only [D]
          have hw1 : (w - 1) + (j + 1) = w + j := by omega
          calc (ε p) ^ k * (χ p) ^ k * ((p ^ k : ℕ) : ℂ) ^ (w + j)
              = (ε p * χ p) ^ k * (((p : ℕ) : ℂ) ^ (w + j)) ^ k := by
                  rw [mul_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm k (w + j)]
            _ = (ε p * χ p * ((p : ℕ) : ℂ) ^ (w + j)) ^ k := by rw [← mul_pow]
            _ = (ε p * ((p : ℕ) : ℂ) ^ (w - 1) * (χ p * ((p : ℕ) : ℂ) ^ (j + 1))) ^ k := by
                  congr 1; rw [← hw1, pow_add]; ring
        · have hnot : ¬ Nat.sqrt (p ^ r) * Nat.sqrt (p ^ r) = p ^ r := by
            intro hsq
            apply hr
            have hfac := congrArg (fun m : ℕ => m.factorization p) hsq
            rw [Nat.factorization_mul (by
                  intro h0; rw [h0, mul_zero] at hsq; exact (pow_ne_zero r hp.ne_zero) hsq.symm)
                (by intro h0; rw [h0, mul_zero] at hsq; exact (pow_ne_zero r hp.ne_zero) hsq.symm),
              Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow hp,
              Finsupp.single_eq_same] at hfac
            exact ⟨(Nat.sqrt (p ^ r)).factorization p, hfac.symm⟩
          simp only [hr, hnot, ↓reduceIte]
      have hLHS_eq :
          (∑ k ∈ Finset.range (e + 1), F (p ^ k) * H (p ^ (e - k))) =
          ∑ k ∈ Finset.range (e + 1),
            (heckeSeq α β k * ∑ i ∈ Finset.range (k + 1), D ^ i) *
              (if Even (e - k) then (α * β * D) ^ ((e - k) / 2) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [F, σ]
        rw [hseq k, sigma_prime_pow hχ1 hχmul hp k, hH_pp (e - k)]
      have hRHS_eq :
          (∑ k ∈ Finset.range (e + 1), A (p ^ k) * B (p ^ (e - k))) =
          ∑ k ∈ Finset.range (e + 1),
            heckeSeq α β k * (heckeSeq α β (e - k) * D ^ (e - k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [A, B, D]
        rw [hseq k, hseq (e - k), hχpow p (e - k), Nat.cast_pow, mul_pow,
          ← pow_mul, ← pow_mul, mul_comm (e - k) (j + 1)]
        ring
      rw [hLHS_eq, hRHS_eq, localRankinSeries_coeff_conv α β D e]
    have hconv_fun : F ⍟ H = A ⍟ B := funext hconv_pt
    -- Relate LSeries of F, H, A, B to LRS, Lεχ, La, Laχ
    have hLF_sum : LSeriesSummable F s := (lseriesSummable_iff_norm_of_zero hF0 s).mpr hsumRS
    have hLA_sum : LSeriesSummable A s := (lseriesSummable_iff_norm_of_zero ha0 s).mpr hLa.1
    have hB_term : ∀ n : ℕ, B n * (n : ℂ) ^ (-s) = (a n * χ n) * (n : ℂ) ^ (-(s - (j : ℂ) - 1)) := by
      intro n
      cases n with
      | zero => simp [B, ha0]
      | succ k =>
          have hn0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          dsimp only [B]
          have hexp : -(s - (j : ℂ) - 1) = ((j + 1 : ℕ) : ℂ) + (-s) := by push_cast; ring
          rw [hexp, Complex.cpow_add _ _ hn0, Complex.cpow_natCast, mul_assoc]
    have hLB_sum : LSeriesSummable B s := by
      rw [lseriesSummable_iff_norm_of_zero hB0 s]
      simpa only [hB_term] using hLaχ.2.1
    have hLB_eq : LSeries B s = Laχ (s - (j : ℂ) - 1) := by
      rw [lseries_eq_tsum_of_zero hB0 s]
      simp only [hB_term, Laχ]
    have hH_sq_term : ∀ k : ℕ,
        H (k * k) * ((k * k : ℕ) : ℂ) ^ (-s) =
          (ε k * χ k) * (k : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ))) := by
      intro k
      cases k with
      | zero => simp [H, hε0]
      | succ m =>
          have hk0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          dsimp only [H]
          simp only [Nat.sqrt_eq, ↓reduceIte]
          have hexp : -(2 * s - (w : ℂ) - (j : ℂ)) = ((w + j : ℕ) : ℂ) + (-s + -s) := by
            push_cast; ring
          rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, hexp, Complex.cpow_add _ _ hk0,
            Complex.cpow_add _ _ hk0, Complex.cpow_natCast]
          ring
    have hsq_inj : Function.Injective (fun k : ℕ => k * k) := fun x y hxy => by
      have h := congrArg Nat.sqrt hxy
      simpa [Nat.sqrt_eq] using h
    have hLH_norm : Summable (fun n : ℕ => ‖H n * (n : ℂ) ^ (-s)‖) := by
      refine (hsq_inj.summable_iff (f := fun n : ℕ => ‖H n * (n : ℂ) ^ (-s)‖) ?_).mp ?_
      · intro n hn
        have hnot : ¬ Nat.sqrt n * Nat.sqrt n = n := fun hsq => hn ⟨Nat.sqrt n, hsq⟩
        simp [H, hnot]
      · exact hLεχ.1.congr fun k => by
          dsimp only [Function.comp_apply]
          rw [hH_sq_term k]
    have hLH_sum : LSeriesSummable H s := (lseriesSummable_iff_norm_of_zero hH0 s).mpr hLH_norm
    have hLH_eq : LSeries H s = Lεχ (2 * s - (w : ℂ) - (j : ℂ)) := by
      rw [lseries_eq_tsum_of_zero hH0 s]
      have hzero : ∀ n ∉ Set.range (fun k : ℕ => k * k), H n * (n : ℂ) ^ (-s) = 0 := by
        intro n hn
        have hnot : ¬ Nat.sqrt n * Nat.sqrt n = n := fun hsq => hn ⟨Nat.sqrt n, hsq⟩
        simp [H, hnot]
      have hsum_k : HasSum (fun k : ℕ => H (k * k) * ((k * k : ℕ) : ℂ) ^ (-s))
          (Lεχ (2 * s - (w : ℂ) - (j : ℂ))) := by
        simpa only [hH_sq_term] using hLεχ.1.of_norm.hasSum
      exact ((hsq_inj.hasSum_iff hzero).mp hsum_k).tsum_eq
    -- Global Rankin-Selberg product identity via `LSeries_convolution'`
    have hglobal : LRS s * Lεχ (2 * s - (w : ℂ) - (j : ℂ)) = La s * Laχ (s - (j : ℂ) - 1) := by
      calc LRS s * Lεχ (2 * s - (w : ℂ) - (j : ℂ))
          = LSeries F s * LSeries H s := by rw [lseries_eq_tsum_of_zero hF0 s, hLH_eq]
        _ = LSeries (F ⍟ H) s := (LSeries_convolution' hLF_sum hLH_sum).symm
        _ = LSeries (A ⍟ B) s := by rw [hconv_fun]
        _ = LSeries A s * LSeries B s := LSeries_convolution' hLA_sum hLB_sum
        _ = La s * Laχ (s - (j : ℂ) - 1) := by rw [lseries_eq_tsum_of_zero ha0 s, hLB_eq]
    have hquot : LRS s = (La s * Laχ (s - (j : ℂ) - 1)) / Lεχ (2 * s - (w : ℂ) - (j : ℂ)) :=
      eq_div_of_mul_eq hLεχ.2.2 hglobal
    have hLRS_ne : LRS s ≠ 0 := by
      rw [hquot]
      exact div_ne_zero (mul_ne_zero hLa.2.2.2.2.1 hLaχ.2.2.2.2.2) hLεχ.2.2
    -- All-prime Euler product for LRS s via `EulerProduct.eulerProduct_tprod`
    let g : ℕ → ℂ := fun n => (a n * σ n) * (n : ℂ) ^ (-s)
    have hg0 : g 0 = 0 := by simp [g, ha0]
    have hg1 : g 1 = 1 := by simp [g, ha1, hχ1, σ]
    have hgmul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n := by
      intro m n hcop
      simp only [g, hamul m n hcop, σ, sigma_mul_coprime hχ1 hχmul hcop,
        Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    have heuler_RS := EulerProduct.eulerProduct_tprod hg1 hgmul hsumRS hg0
    have htprod_RS :
        (∏' p : Nat.Primes,
          (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ)))) *
          (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
            ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹ *
          (1 - (a p * χ p) * ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)) +
            (ε p * (χ p) ^ 2) * ((p : ℕ) : ℂ) ^ (w - 1) *
              ((p : ℕ) : ℂ) ^ (-2 * (s - (j : ℂ) - 1)))⁻¹) = LRS s := by
      have hcongr : (fun p : Nat.Primes => ∑' e : ℕ, g ((p : ℕ) ^ e)) =
          fun p : Nat.Primes =>
            (1 - (ε p * χ p) * ((p : ℕ) : ℂ) ^ (-(2 * s - (w : ℂ) - (j : ℂ)))) *
            (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
              ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹ *
            (1 - (a p * χ p) * ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)) +
              (ε p * (χ p) ^ 2) * ((p : ℕ) : ℂ) ^ (w - 1) *
                ((p : ℕ) : ℂ) ^ (-2 * (s - (j : ℂ) - 1)))⁻¹ :=
        funext fun p => hlocal_RS p p.prop s hs
      simpa only [hcongr] using heuler_RS
    exact ⟨hsumRS, hglobal, hquot, htprod_RS, hLRS_ne⟩
  -- Part (1d): Explicit local collapse in ramified, supercuspidal, and auxiliary regimes
  have h1d : ∀ (p : ℕ), p.Prime → ∀ s : ℂ, ((w : ℝ) + 1) / 2 + ((j + 1 : ℕ) : ℝ) < s.re →
      (ε p = 0 →
        (∑' e : ℕ, (a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
          (1 - a p * ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
            (1 - (a p * χ p) * ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ) - 1)))⁻¹) ∧
      (ε p = 0 → a p = 0 →
        (∑' e : ℕ, (a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)) = 1) ∧
      (χ p = 0 →
        (∑' e : ℕ, (a (p ^ e) * σ (p ^ e)) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
          (1 - a p * ((p : ℕ) : ℂ) ^ (-s) +
            ε p * ((p : ℕ) : ℂ) ^ (w - 1) * ((p : ℕ) : ℂ) ^ (-2 * s))⁻¹) := by
    intro p hp s hs
    have hloc := hlocal_RS p hp s hs
    refine ⟨?_, ?_, ?_⟩
    · intro hεp
      rw [hloc, hεp]
      simp
    · intro hεp hap
      rw [hloc, hεp, hap]
      simp
    · intro hχp
      rw [hloc, hχp]
      simp
  -- Non-critical & critical Euler-product nonvanishing corollaries
  have hnoncrit : ∀ m : ℕ, w ≤ m → La (m : ℂ) ≠ 0 := by
    intro m hm
    have hre : ((w : ℝ) + 1) / 2 < ((m : ℂ)).re := by
      simp only [Complex.natCast_re]
      have hw' : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      have hm' : (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact (h1a (m : ℂ) hre).2.2.2.2.1
  have hcrit : 4 ≤ w → Laχ ((w - 1 : ℕ) : ℂ) ≠ 0 := by
    intro hw4
    have hre : ((w : ℝ) + 1) / 2 < (((w - 1 : ℕ) : ℂ)).re := by
      simp only [Complex.natCast_re]
      have hw' : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw4
      have hsub : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ w)
      rw [hsub]
      linarith
    exact (h1a ((w - 1 : ℕ) : ℂ) hre).2.2.2.2.2
  exact ⟨h1a, h1b, h1c, h1d, hnoncrit, hcrit⟩

end ModularRankinSelberg
