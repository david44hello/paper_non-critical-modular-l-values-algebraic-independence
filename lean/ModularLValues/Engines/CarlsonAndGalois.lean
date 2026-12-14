/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ModularLValues.Defs.Core
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Carlson Real-Structure Lifts, Unipotent Translations, and Ramanujan/Hodge--Tate Separation

Pure-Mathlib proofs of:
- `carlson_real_structure_and_twist_extraction_proof` (Proposition 4.1)
- `translation_subgroup_and_galois_equivariance_proof` (Lemma 5.1)
- `ramanujan_bound_and_hodge_tate_separation_proof` (Proposition 5.2 & Appendix A.2)
-/

@[expose] public section

namespace ModularLValues

universe u

/-! ### Engine 1: Carlson Real-Structure Lifts and `(2πi)`-Twist Extraction -/

/-- Proof of `carlson_real_structure_and_twist_extraction`. -/
theorem carlson_real_structure_and_twist_extraction_proof :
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
            (2 * (Real.pi : ℂ) * Complex.I * zMinus s))) := by
  constructor
  · intro V E _ _ _ _ i π _ hsurj hexact
    constructor
    · intro F0E hmap hdisj
      have h1 : (1 : ℚ) ∈ F0E.map π := by rw [hmap]; trivial
      rcases Submodule.mem_map.mp h1 with ⟨e0, he0, hπe0⟩
      refine ⟨e0, ⟨he0, hπe0⟩, ?_⟩
      intro e ⟨he, hπe⟩
      have hsub_F : e - e0 ∈ F0E := F0E.sub_mem he he0
      have hsub_ker : e - e0 ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hπe, hπe0, sub_self]
      have hsub_ran : e - e0 ∈ LinearMap.range i := by
        rw [hexact]; exact hsub_ker
      have hbot : e - e0 ∈ (⊥ : Submodule ℚ E) := by
        rw [← hdisj]; exact ⟨hsub_F, hsub_ran⟩
      exact sub_eq_zero.mp ((Submodule.mem_bot ℚ).mp hbot)
    · intro F_inf hinv hπF
      constructor
      · rcases hsurj 1 with ⟨e0, he0⟩
        refine ⟨(1 / 2 : ℚ) • (e0 + F_inf e0), ?_, ?_⟩
        · have hFF : F_inf (F_inf e0) = e0 := by
            have := LinearMap.congr_fun hinv e0
            simpa using this
          rw [map_smul, map_add, hFF, add_comm]
        · have hπFe0 : π (F_inf e0) = 1 := by
            have := LinearMap.congr_fun hπF e0
            simpa [he0] using this
          rw [map_smul, map_add, he0, hπFe0]
          norm_num
      · intro e1 e2 hF1 hπ1 hF2 hπ2
        have hker : e1 - e2 ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hπ1, hπ2, sub_self]
        have hran : e1 - e2 ∈ LinearMap.range i := by
          rw [hexact]; exact hker
        rcases hran with ⟨v, hv⟩
        refine ⟨v, hv, ?_⟩
        rw [hv, map_sub, hF1, hF2]
  · intro d zPlus zMinus hP hM
    have hre_im : ∀ s : Fin d, (zPlus s).im = 0 ∧ (zMinus s).re = 0 := by
      intro s
      have hp := congr_arg Complex.im (hP s)
      have hm := congr_arg Complex.re (hM s)
      simp only [Complex.star_def, Complex.conj_im, Complex.conj_re, Complex.neg_re] at hp hm
      exact ⟨by linarith, by linarith⟩
    refine ⟨hre_im, ?_, ?_⟩
    · intro vPlus s
      simp [(hre_im s).1]
    · intro m hm s
      constructor
      · have hre : (zMinus s).re = 0 := (hre_im s).2
        simp [Complex.mul_im, Complex.mul_re, hre]
      · have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
        conv_lhs => rw [← hm']
        rw [pow_succ, mul_assoc]

/-! ### Engine 2: Unipotent Translation Subgroup and Full `G_ℚ`-Normality Equivariance -/

private lemma unip_formula {K V E : Type u} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
    (i : V →ₗ[K] E) (π : E →ₗ[K] K)
    (hexact : LinearMap.range i = LinearMap.ker π)
    (u : E →ₗ[K] E) (hu : IsUnipotentTranslation i π u)
    (e : E) (he : π e = 1) (x : E) :
    u x = x + π x • (u e - e) := by
  have hker : x - π x • e ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]
  have hran : x - π x • e ∈ LinearMap.range i := by
    rw [hexact]; exact hker
  rcases hran with ⟨v, hv⟩
  have hx : x = π x • e + i v := by
    rw [hv]; abel
  calc
    u x = u (π x • e + i v) := by conv_lhs => rw [hx]
    _ = π x • u e + i v := by rw [map_add, map_smul, hu.1 v]
    _ = (π x • e + i v) + π x • (u e - e) := by rw [smul_sub]; abel
    _ = x + π x • (u e - e) := by rw [← hx]

/-- Proof of `translation_subgroup_and_galois_equivariance`. -/
theorem translation_subgroup_and_galois_equivariance_proof :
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
            IsUnipotentTranslation i π conjU ∧ conjU e - e = ρ (u e - e))) := by
  intro K V E _ _ _ _ _ i π _ _ hexact
  have hmem_ran : ∀ (u : E →ₗ[K] E), IsUnipotentTranslation i π u →
      ∀ x : E, u x - x ∈ LinearMap.range i := by
    intro u hu x
    rw [hexact, LinearMap.mem_ker, map_sub, hu.2 x, sub_self]
  have hsq : ∀ (u : E →ₗ[K] E), IsUnipotentTranslation i π u →
      (u - LinearMap.id).comp (u - LinearMap.id) = 0 := by
    intro u hu
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply]
    rcases hmem_ran u hu x with ⟨v, hv⟩
    rw [← hv, hu.1 v, sub_self]
  constructor
  · intro u hu
    have hsq_u := hsq u hu
    have hsq_eq : ∀ x : E, u (u x) = u x + (u x - x) := by
      intro x
      have h := LinearMap.congr_fun hsq_u x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.zero_apply, map_sub] at h
      have h1 : u (u x) - u x = u x - x := sub_eq_zero.mp h
      calc
        u (u x) = (u (u x) - u x) + u x := by abel
        _ = (u x - x) + u x := by rw [h1]
        _ = u x + (u x - x) := by abel
    refine ⟨hsq_u, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, two_smul, LinearMap.add_apply,
        LinearMap.id_apply, map_sub, map_add, hsq_eq x]
      abel
    · ext x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, two_smul, LinearMap.add_apply,
        LinearMap.id_apply, hsq_eq x]
      abel
    · constructor
      · intro v
        simp only [LinearMap.sub_apply, two_smul, LinearMap.add_apply, LinearMap.id_apply, hu.1 v]
        abel
      · intro x
        simp only [LinearMap.sub_apply, two_smul, LinearMap.add_apply, LinearMap.id_apply,
          map_sub, map_add, hu.2 x]
        ring
    · intro e1 e2 he1 he2
      constructor
      · have hker : e1 - e2 ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, he1, he2, sub_self]
        rcases (hexact ▸ hker) with ⟨v, hv⟩
        have hfix : u e1 - u e2 = e1 - e2 := by
          rw [← map_sub, ← hv, hu.1 v]
        have hsub : (u e1 - e1) - (u e2 - e2) = (u e1 - u e2) - (e1 - e2) := by abel
        rw [hfix, sub_self] at hsub
        exact sub_eq_zero.mp hsub
      · exact hmem_ran u hu e1
  · intro e he
    refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, sub_self e, ?_, ?_, ?_⟩
    · intro u1 u2 hu1 hu2
      have hinj : u1 e - e = u2 e - e → u1 = u2 := by
        intro heq
        ext x
        rw [unip_formula i π hexact u1 hu1 e he x, unip_formula i π hexact u2 hu2 e he x, heq]
      have hcomp_unip : IsUnipotentTranslation i π (u1.comp u2) :=
        ⟨fun v => by simp [hu2.1 v, hu1.1 v], fun x => by simp [hu1.2, hu2.2]⟩
      have hcomp_add : (u1.comp u2) e - e = (u1 e - e) + (u2 e - e) := by
        rcases hmem_ran u2 hu2 e with ⟨v, hv⟩
        have he2 : u2 e = e + i v := by rw [hv]; abel
        simp only [LinearMap.comp_apply, he2, map_add, hu1.1 v]
        rw [hv]
        abel
      refine ⟨hinj, hcomp_unip, hcomp_add, ?_⟩
      ext x
      have hcomp_unip' : IsUnipotentTranslation i π (u2.comp u1) :=
        ⟨fun v => by simp [hu1.1 v, hu2.1 v], fun x => by simp [hu2.2, hu1.2]⟩
      have hcomp_add' : (u2.comp u1) e - e = (u2 e - e) + (u1 e - e) := by
        rcases hmem_ran u1 hu1 e with ⟨v, hv⟩
        have he1 : u1 e = e + i v := by rw [hv]; abel
        simp only [LinearMap.comp_apply, he1, map_add, hu2.1 v]
        rw [hv]
        abel
      rw [unip_formula i π hexact (u1.comp u2) hcomp_unip e he x,
          unip_formula i π hexact (u2.comp u1) hcomp_unip' e he x,
          hcomp_add, hcomp_add', add_comm (u1 e - e)]
    · intro u _
      simp only [LinearMap.sub_apply, two_smul, LinearMap.add_apply, LinearMap.id_apply]
      abel
    · intro ρ _ hπρ u hu
      have hπsymm : ∀ x : E, π (ρ.symm x) = π x := by
        intro x
        simpa [ρ.apply_symm_apply] using (hπρ (ρ.symm x)).symm
      constructor
      · constructor
        · intro v
          have hker : ρ.symm (i v) ∈ LinearMap.ker π := by
            rw [LinearMap.mem_ker, hπsymm]
            have : i v ∈ LinearMap.range i := ⟨v, rfl⟩
            rw [hexact, LinearMap.mem_ker] at this
            exact this
          rcases (hexact ▸ hker) with ⟨v', hv'⟩
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hv', hu.1 v']
          rw [hv', ρ.apply_symm_apply]
        · intro x
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hπρ, hu.2, hπsymm]
      · have hsymm_e : π (ρ.symm e) = 1 := by rw [hπsymm, he]
        have hlift : u (ρ.symm e) - ρ.symm e = u e - e := by
          have hker : ρ.symm e - e ∈ LinearMap.ker π := by
            rw [LinearMap.mem_ker, map_sub, hsymm_e, he, sub_self]
          rcases (hexact ▸ hker) with ⟨v, hv⟩
          have hfix : u (ρ.symm e) - u e = ρ.symm e - e := by
            rw [← map_sub, ← hv, hu.1 v]
          have hsub : (u (ρ.symm e) - ρ.symm e) - (u e - e) =
              (u (ρ.symm e) - u e) - (ρ.symm e - e) := by abel
          rw [hfix, sub_self] at hsub
          exact sub_eq_zero.mp hsub
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        calc
          ρ (u (ρ.symm e)) - e = ρ (u (ρ.symm e)) - ρ (ρ.symm e) := by rw [ρ.apply_symm_apply]
          _ = ρ (u (ρ.symm e) - ρ.symm e) := (map_sub ρ _ _).symm
          _ = ρ (u e - e) := by rw [hlift]

/-! ### Engine 3: Ramanujan Irreducibility Bound, Hodge--Tate Separation, Parabolic Projector -/

/-- Proof of `ramanujan_bound_and_hodge_tate_separation`. -/
theorem ramanujan_bound_and_hodge_tate_separation_proof :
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
      f.eval c ≠ 0 → ∃ P : Polynomial K, P.eval c = 0 ∧ f ∣ (P - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w ℓ ζ1 ζ2 hw hℓ hζ1 hζ2
    have hℓ_pos : 0 < ℓ := by linarith
    have hℓ_nonneg : 0 ≤ ℓ := le_of_lt hℓ_pos
    set t : ℝ := ℓ ^ (((w : ℝ) - 1) / 2)
    have ht_sq : t ^ 2 = ℓ ^ (w - 1) := by
      have hw1 : ((w : ℝ) - 1) = ((w - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one]
      calc
        t ^ 2 = (ℓ ^ (((w : ℝ) - 1) / 2)) ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = ℓ ^ ((((w : ℝ) - 1) / 2) * 2) := (Real.rpow_mul hℓ_nonneg _ _).symm
        _ = ℓ ^ ((w - 1 : ℕ) : ℝ) := by rw [div_mul_cancel₀ _ two_ne_zero, hw1]
        _ = ℓ ^ (w - 1) := Real.rpow_natCast ℓ (w - 1)
    have ht_nonneg : 0 ≤ t := Real.rpow_nonneg hℓ_nonneg _
    have hpow_ge7 : 7 ≤ ℓ ^ (w - 1) := by
      have hw1 : 1 ≤ w - 1 := by omega
      calc
        (7 : ℝ) ≤ ℓ := hℓ
        _ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ (w - 1) := pow_le_pow_right₀ (by linarith) hw1
    have ht_gt : (26 / 10 : ℝ) < t := by
      nlinarith [ht_sq, hpow_ge7, ht_nonneg]
    have hquad : 2 * t < ℓ ^ (w - 1) - 1 := by
      rw [← ht_sq]
      nlinarith [ht_gt]
    have htri : ‖ζ2 * (ℓ : ℂ) ^ (w - 1)‖ - ‖ζ1‖ ≤ ‖ζ1 + ζ2 * (ℓ : ℂ) ^ (w - 1)‖ := by
      have h3 := norm_sub_norm_le (ζ2 * (ℓ : ℂ) ^ (w - 1)) (-ζ1)
      simp only [sub_neg_eq_add, norm_neg] at h3
      rw [add_comm] at h3
      exact h3
    have hnorm_term : ‖ζ2 * (ℓ : ℂ) ^ (w - 1)‖ = ℓ ^ (w - 1) := by
      rw [norm_mul, hζ2, one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hℓ_nonneg]
    rw [hnorm_term, hζ1] at htri
    linarith
  · intro w1 w2 m1 m2 hw1 hw2 hms
    have hmem1 : (w1 : ℤ) - 1 - m1 ∈ ({(w2 : ℤ) - 1 - m2, -m2} : Multiset ℤ) := by
      rw [← hms]; simp
    have hmem2 : (-m1 : ℤ) ∈ ({(w2 : ℤ) - 1 - m2, -m2} : Multiset ℤ) := by
      rw [← hms]; simp
    have hsum : ((w1 : ℤ) - 1 - m1) + (-m1) = ((w2 : ℤ) - 1 - m2) + (-m2) := by
      have hs := congr_arg Multiset.sum hms
      simpa using hs
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2 <;> omega
  · intro w m hw hm
    omega
  · intro k p hk hp
    have hp_pos : 0 < p := by linarith
    have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
    set t : ℝ := p ^ (((k : ℝ) + 1) / 2)
    have ht_sq : t ^ 2 = p ^ (k + 1) := by
      have hk1 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
      calc
        t ^ 2 = (p ^ (((k : ℝ) + 1) / 2)) ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = p ^ ((((k : ℝ) + 1) / 2) * 2) := (Real.rpow_mul hp_nonneg _ _).symm
        _ = p ^ ((k + 1 : ℕ) : ℝ) := by rw [div_mul_cancel₀ _ two_ne_zero, hk1]
        _ = p ^ (k + 1) := Real.rpow_natCast p (k + 1)
    have ht_nonneg : 0 ≤ t := Real.rpow_nonneg hp_nonneg _
    have hpow_ge : 7 ≤ p ^ (k + 1) := by
      calc
        (7 : ℝ) ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have ht_gt : (1 : ℝ) < t := by
      nlinarith [ht_sq, hpow_ge, ht_nonneg]
    rw [← ht_sq]
    nlinarith [ht_gt]
  · intro K _ f c hfc
    have hndvd : ¬ (Polynomial.X - Polynomial.C c ∣ f) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      exact hfc
    have hcop : IsCoprime (Polynomial.X - Polynomial.C c) f :=
      (Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr hndvd
    rcases hcop with ⟨a, b, hab⟩
    refine ⟨a * (Polynomial.X - Polynomial.C c), ?_, ?_⟩
    · simp [Polynomial.eval_mul, Polynomial.eval_sub]
    · refine ⟨-b, ?_⟩
      have : a * (Polynomial.X - Polynomial.C c) - 1 = f * (-b) := by
        linear_combination hab
      exact this

end ModularLValues
