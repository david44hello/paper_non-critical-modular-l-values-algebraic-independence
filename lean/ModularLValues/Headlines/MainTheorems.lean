/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ModularLValues.Defs.Core
public import ModularLValues.Defs.Inputs
import ModularLValues.Engines.UnipotentAndOrbit
import ModularLValues.Engines.RankAndModular
import ModularLValues.Engines.ResidueAndAvoidance
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Consistency Witnesses and Conditional Headline Deductions (Theorems 1.1--1.2, Corollaries 1.3--1.5)

Pure-Mathlib proofs of:
- `nv_modular_period_framework_proof`, `nv_elliptic_and_delta_input_proof`,
  `nv_mahler_measure_input_proof` (genuinely infinite, nonempty abstract consistency
  witnesses over `ℚ ⊂ ℂ` built from a transcendence basis of `ℂ / ℚ`)
- `thm_2d_unipotent_independence_proof` (Theorem 1.2)
- `thm_main_noncritical_L_independence_proof` (Theorem 1.1)
- `cor_elliptic_and_ramanujan_delta_proof` (Corollaries 1.3 & 1.4)
- `cor_mahler_measures_and_rank_law_proof` (Corollary 1.5)
-/

@[expose] public section

namespace ModularLValues

open scoped Cardinal

/-! ### Part 2: Concrete Infinite Consistency Witnesses (`#12`--`#14`) -/

private noncomputable def witnessRatSubfield : Subfield ℂ :=
  (Rat.castHom ℂ).fieldRange

private lemma witnessRatSubfield_countable : Countable witnessRatSubfield := by
  have hsurj : Function.Surjective
      (fun q : ℚ => (⟨(q : ℂ), ⟨q, rfl⟩⟩ : witnessRatSubfield)) := by
    rintro ⟨_, q, rfl⟩
    exact ⟨q, rfl⟩
  exact hsurj.countable

private lemma exists_transcendence_embedding :
    ∃ (f : ((Bool × ℕ) × ℕ × Bool) → ℂ), AlgebraicIndependent witnessRatSubfield f := by
  rcases exists_isTranscendenceBasis (R := witnessRatSubfield) (A := ℂ) with ⟨s, hs⟩
  have : Countable witnessRatSubfield := witnessRatSubfield_countable
  have hle_al0 : #witnessRatSubfield ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have halt : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have hcard_eq : #ℂ = #s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      ((↑) : s → ℂ) hs hle_al0 halt
  have hidx_le : #((Bool × ℕ) × ℕ × Bool) ≤ #s := by
    rw [← hcard_eq]
    exact le_of_lt (lt_of_le_of_lt Cardinal.mk_le_aleph0 halt)
  rcases (Cardinal.le_def _ _).mp hidx_le with ⟨emb⟩
  refine ⟨fun idx => (emb idx).1, ?_⟩
  exact hs.1.comp emb emb.injective

private lemma witness_mahler_pack : Nonempty MahlerMeasureInput := by
  rcases exists_transcendence_embedding with ⟨tval, htval⟩
  let w : Bool × ℕ → ℕ := fun p => if p.1 then 2 else 12
  let zPlus : (Bool × ℕ) → ℕ → ℂ := fun p m => tval (p, m, true)
  let zMinus : (Bool × ℕ) → ℕ → ℂ := fun p m => tval (p, m, false)
  let Lval : (Bool × ℕ) → ℕ → ℂ := zMinus
  let Lderiv : (Bool × ℕ) → ℕ → ℂ := fun p j => Lval p (w p + j)
  let F : ModularPeriodFramework :=
    { K0 := witnessRatSubfield
      B := witnessRatSubfield
      Bcomp := witnessRatSubfield
      hK0_le := le_rfl
      hB_le := le_rfl
      Form := Bool × ℕ
      weight := w
      hweight_ge2 := fun p => by
        dsimp [w]; split_ifs <;> omega
      conjForm := id
      hconj_invol := fun _ => rfl
      hconj_weight := fun _ => rfl
      Lval := Lval
      Lderiv := Lderiv
      zetaPlus := zPlus
      zetaMinus := zMinus
      hcoord_extract := fun g m _ => by
        refine ⟨1, witnessRatSubfield.one_mem, one_ne_zero, ?_⟩
        have hθ : orbitTheta w id g = g := by
          unfold orbitTheta; split_ifs <;> rfl
        rw [hθ, one_mul]
      hfunc_eq_ratio := fun f j =>
        ⟨1, witnessRatSubfield.one_mem, one_ne_zero, by simp [Lderiv]⟩
      hsmall_orbit_vanishing := by
        intro D pairs S hpairs
        refine ⟨0, Fin.elim0, ?_, ?_⟩
        · intro c _
          exact IntermediateField.algebraMap_mem
            (IntermediateField.adjoin witnessRatSubfield (Set.range (Fin.elim0 : Fin 0 → ℂ)))
            ⟨c.1, c.2⟩
        · intro P hP v
          let gIdx : Fin 0 ⊕ Fin (2 * D) → (Bool × ℕ) × ℕ × Bool :=
            Sum.elim Fin.elim0 (fun k : Fin (2 * D) =>
              if h : k.1 < D then
                ((pairs ⟨k.1, h⟩).1.1, (pairs ⟨k.1, h⟩).1.2, true)
              else
                ((pairs ⟨k.1 - D, by omega⟩).1.1, (pairs ⟨k.1 - D, by omega⟩).1.2, false))
          have hg_inj : Function.Injective gIdx := by
            rintro (a | k1) (b | k2) hEq
            · exact Fin.elim0 a
            · exact Fin.elim0 a
            · exact Fin.elim0 b
            · simp only [gIdx, Sum.elim_inr] at hEq
              by_cases h1 : k1.1 < D <;> by_cases h2 : k2.1 < D
              · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true] at hEq
                have hp : pairs ⟨k1.1, h1⟩ = pairs ⟨k2.1, h2⟩ :=
                  Subtype.ext (Prod.ext hEq.1 hEq.2)
                have hfin : (⟨k1.1, h1⟩ : Fin D) = ⟨k2.1, h2⟩ := hpairs hp
                have hval : k1.1 = k2.1 := congrArg (Fin.val (n := D)) hfin
                exact congrArg Sum.inr (Fin.ext hval)
              · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hEq
                exact absurd hEq.2.2 (by decide)
              · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hEq
                exact absurd hEq.2.2 (by decide)
              · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true] at hEq
                have hp : pairs ⟨k1.1 - D, by omega⟩ = pairs ⟨k2.1 - D, by omega⟩ :=
                  Subtype.ext (Prod.ext hEq.1 hEq.2)
                have hfin : (⟨k1.1 - D, by omega⟩ : Fin D) = ⟨k2.1 - D, by omega⟩ := hpairs hp
                have hval : k1.1 - D = k2.1 - D := congrArg Fin.val hfin
                exact congrArg Sum.inr (Fin.ext (by omega))
          have hcomp_eq : Sum.elim (Fin.elim0 : Fin 0 → ℂ)
              (coordTuple zPlus zMinus pairs) = tval ∘ gIdx := by
            funext x
            cases x with
            | inl a => exact Fin.elim0 a
            | inr k =>
                by_cases h : k.1 < D <;>
                  simp [Sum.elim_inr, Function.comp_apply, gIdx, coordTuple, zPlus, zMinus, h]
          have hind : AlgebraicIndependent witnessRatSubfield
              (Sum.elim (Fin.elim0 : Fin 0 → ℂ) (coordTuple zPlus zMinus pairs)) := by
            rw [hcomp_eq]
            exact htval.comp gIdx hg_inj
          have hP0 : P = 0 := algebraicIndependent_iff.mp hind P hP
          rw [hP0, map_zero, map_zero] }
  let ED : EllipticAndDeltaInput :=
    { F := F
      EllClass := ℕ
      formOfEll := fun n => (true, n)
      hformOfEll_inj := fun _ _ h => (Prod.mk.inj h).2
      hformOfEll_weight := fun _ => rfl
      Lell := fun n m => F.Lval (true, n) m
      LellDeriv := fun n j => F.Lderiv (true, n) j
      hLell_eq := fun _ _ => rfl
      hLellDeriv_eq := fun _ _ => rfl
      deltaForm := (false, 0)
      hdelta_weight := rfl }
  exact ⟨{
    ED := ED
    r := 2
    mahler := fun i => ED.LellDeriv i.1 0
    ell := fun i => i.1
    hell_inj := fun _ _ h => Fin.ext h
    coeff := fun _ => 1
    hcoeff_mem := fun _ => witnessRatSubfield.one_mem
    hcoeff_ne := fun _ => one_ne_zero
    hmahler_eq := fun _ => (one_mul _).symm }⟩

/-- Proof of `nv_modular_period_framework`. -/
theorem nv_modular_period_framework_proof : Nonempty ModularPeriodFramework := by
  rcases witness_mahler_pack with ⟨M⟩
  exact ⟨M.ED.F⟩

/-- Proof of `nv_elliptic_and_delta_input`. -/
theorem nv_elliptic_and_delta_input_proof : Nonempty EllipticAndDeltaInput := by
  rcases witness_mahler_pack with ⟨M⟩
  exact ⟨M.ED⟩

/-- Proof of `nv_mahler_measure_input`. -/
theorem nv_mahler_measure_input_proof : Nonempty MahlerMeasureInput :=
  witness_mahler_pack

/-! ### Part 3: Conditional Headline Applications (`#15`--`#18`) -/

private lemma finite_coordTuple_independent (F : ModularPeriodFramework)
    {D : ℕ} (pairs : Fin D → { p : F.Form × ℕ // F.weight p.1 ≤ p.2 })
    (hpairs : Function.Injective pairs) :
    AlgebraicIndependent F.Bcomp (coordTuple F.zetaPlus F.zetaMinus pairs) := by
  have h6 := unipotent_orbit_polynomial_vanishing_and_independence_proof.{0}
  apply h6.2.2.2.1 F.K0 F.Bcomp (2 * D) (coordTuple F.zetaPlus F.zetaMinus pairs)
    (le_trans F.hK0_le F.hB_le)
  intro S
  rcases F.hsmall_orbit_vanishing pairs S hpairs with ⟨k, y, hcov, horb⟩
  refine ⟨k, y, hcov, ?_⟩
  exact h6.2.2.1 F.K0 k (2 * D) y (coordTuple F.zetaPlus F.zetaMinus pairs) horb

/-- Proof of `thm_2d_unipotent_independence` (Theorem 1.2). -/
theorem thm_2d_unipotent_independence_proof
    (F : ModularPeriodFramework) :
    AlgebraicIndependent F.Bcomp (doubledCoord (w := F.weight) F.zetaPlus F.zetaMinus) ∧
    ∀ {D : ℕ} (pairs : Fin D → { p : F.Form × ℕ // F.weight p.1 ≤ p.2 }),
      Function.Injective pairs →
      AlgebraicIndependent F.Bcomp
        (mixedCoordTuple (w := F.weight) F.conjForm F.Lval F.zetaPlus pairs) := by
  have h6 := unipotent_orbit_polynomial_vanishing_and_independence_proof.{0}
  have h11 := orbit_involution_and_subspace_avoidance_proof.{0}.2 F.weight F.conjForm
    F.hconj_invol F.hconj_weight
  have hdoubled :
      AlgebraicIndependent F.Bcomp (doubledCoord (w := F.weight) F.zetaPlus F.zetaMinus) := by
    classical
    refine algebraicIndependent_of_finite_type (fun t ht => ?_)
    let T : Finset { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } := ht.toFinset.image Prod.fst
    set D : ℕ := T.card
    let eT : Fin D ≃ T := T.equivFin.symm
    let pairs : Fin D → { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } := fun i => (eT i).1
    have hpairs : Function.Injective pairs := fun i j h => eT.injective (Subtype.ext h)
    have hfin := finite_coordTuple_independent F pairs hpairs
    let emb : t → Fin (2 * D) := fun x =>
      let hxT : x.1.1 ∈ T := Finset.mem_image_of_mem Prod.fst (ht.mem_toFinset.mpr x.2)
      let i : Fin D := eT.symm ⟨x.1.1, hxT⟩
      if x.1.2 then ⟨i.1, by omega⟩ else ⟨i.1 + D, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro x1 x2 hEq
      have hx1T : x1.1.1 ∈ T := Finset.mem_image_of_mem Prod.fst (ht.mem_toFinset.mpr x1.2)
      have hx2T : x2.1.1 ∈ T := Finset.mem_image_of_mem Prod.fst (ht.mem_toFinset.mpr x2.2)
      let i1 : Fin D := eT.symm ⟨x1.1.1, hx1T⟩
      let i2 : Fin D := eT.symm ⟨x2.1.1, hx2T⟩
      have hval : (emb x1).1 = (emb x2).1 := congrArg Fin.val hEq
      cases hb1 : x1.1.2 <;> cases hb2 : x2.1.2
      · have h1 : (emb x1).1 = i1.1 + D := by simp [emb, hb1, i1]
        have h2 : (emb x2).1 = i2.1 + D := by simp [emb, hb2, i2]
        have hi : i1 = i2 := Fin.ext (by omega)
        have hp : x1.1.1 = x2.1.1 := congrArg Subtype.val (eT.symm.injective hi)
        exact Subtype.ext (Prod.ext hp (by rw [hb1, hb2]))
      · have h1 : (emb x1).1 = i1.1 + D := by simp [emb, hb1, i1]
        have h2 : (emb x2).1 = i2.1 := by simp [emb, hb2, i2]
        have := i2.2
        omega
      · have h1 : (emb x1).1 = i1.1 := by simp [emb, hb1, i1]
        have h2 : (emb x2).1 = i2.1 + D := by simp [emb, hb2, i2]
        have := i1.2
        omega
      · have h1 : (emb x1).1 = i1.1 := by simp [emb, hb1, i1]
        have h2 : (emb x2).1 = i2.1 := by simp [emb, hb2, i2]
        have hi : i1 = i2 := Fin.ext (by omega)
        have hp : x1.1.1 = x2.1.1 := congrArg Subtype.val (eT.symm.injective hi)
        exact Subtype.ext (Prod.ext hp (by rw [hb1, hb2]))
    have hcomp : (fun x : t => doubledCoord (w := F.weight) F.zetaPlus F.zetaMinus x.1) =
        coordTuple F.zetaPlus F.zetaMinus pairs ∘ emb := by
      funext x
      have hxT : x.1.1 ∈ T := Finset.mem_image_of_mem Prod.fst (ht.mem_toFinset.mpr x.2)
      let i : Fin D := eT.symm ⟨x.1.1, hxT⟩
      have hi_eq : pairs i = x.1.1 := by simp [pairs, i]
      cases hb : x.1.2
      · have hnotlt : ¬ ((eT.symm ⟨x.1.1, hxT⟩).1 + D < D) := by omega
        have hsub : (⟨(eT.symm ⟨x.1.1, hxT⟩).1 + D - D, by omega⟩ : Fin D) = i :=
          Fin.ext (by show (eT.symm ⟨x.1.1, hxT⟩).1 + D - D = i.1; dsimp [i]; omega)
        simp only [Function.comp_apply, emb, hb, Bool.false_eq_true, ↓reduceIte, coordTuple,
          doubledCoord]
        rw [dite_eq_right_of_eq_false (eq_false hnotlt)]
        rw [hsub, hi_eq]
      · have hlt : (eT.symm ⟨x.1.1, hxT⟩).1 < D := (eT.symm ⟨x.1.1, hxT⟩).2
        have hsub : (⟨(eT.symm ⟨x.1.1, hxT⟩).1, hlt⟩ : Fin D) = i := Fin.ext rfl
        simp only [Function.comp_apply, emb, hb, ↓reduceIte, coordTuple, doubledCoord]
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        rw [hsub, hi_eq]
    rw [hcomp]
    exact (h6.2.2.2.2 F.Bcomp _ hfin).1 emb hemb_inj
  refine ⟨hdoubled, ?_⟩
  intro D pairs hpairs
  let θ := orbitTheta F.weight F.conjForm
  have hθ_inj : Function.Injective θ := h11.2.1.1
  have hθ_w : ∀ g : F.Form, F.weight (θ g) = F.weight g := h11.2.2
  let gEmb : Fin (2 * D) → { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } × Bool :=
    fun k =>
      if h : k.1 < D then
        let p := pairs ⟨k.1, h⟩
        (⟨(θ p.1.1, p.1.2), by rw [hθ_w]; exact p.2⟩, false)
      else
        let p := pairs ⟨k.1 - D, by omega⟩
        (⟨(θ p.1.1, p.1.2), by rw [hθ_w]; exact p.2⟩, true)
  have hgEmb_inj : Function.Injective gEmb := by
    intro k1 k2 hEq
    by_cases h1 : k1.1 < D <;> by_cases h2 : k2.1 < D
    · simp only [gEmb, h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true] at hEq
      have hv : (θ (pairs ⟨k1.1, h1⟩).1.1, (pairs ⟨k1.1, h1⟩).1.2) =
          (θ (pairs ⟨k2.1, h2⟩).1.1, (pairs ⟨k2.1, h2⟩).1.2) := congrArg Subtype.val hEq
      have hpair : pairs ⟨k1.1, h1⟩ = pairs ⟨k2.1, h2⟩ :=
        Subtype.ext (Prod.ext (hθ_inj (Prod.mk.inj hv).1) (Prod.mk.inj hv).2)
      have hfin : (⟨k1.1, h1⟩ : Fin D) = ⟨k2.1, h2⟩ := hpairs hpair
      exact Fin.ext (congrArg (Fin.val (n := D)) hfin)
    · simp only [gEmb, h1, h2, ↓reduceDIte, Prod.mk.injEq] at hEq
      exact absurd hEq.2 (by decide)
    · simp only [gEmb, h1, h2, ↓reduceDIte, Prod.mk.injEq] at hEq
      exact absurd hEq.2 (by decide)
    · simp only [gEmb, h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true] at hEq
      have hv : (θ (pairs ⟨k1.1 - D, by omega⟩).1.1, (pairs ⟨k1.1 - D, by omega⟩).1.2) =
          (θ (pairs ⟨k2.1 - D, by omega⟩).1.1, (pairs ⟨k2.1 - D, by omega⟩).1.2) :=
        congrArg Subtype.val hEq
      have hpair : pairs ⟨k1.1 - D, by omega⟩ = pairs ⟨k2.1 - D, by omega⟩ :=
        Subtype.ext (Prod.ext (hθ_inj (Prod.mk.inj hv).1) (Prod.mk.inj hv).2)
      have hfin : (⟨k1.1 - D, by omega⟩ : Fin D) = ⟨k2.1 - D, by omega⟩ := hpairs hpair
      have hval : k1.1 - D = k2.1 - D := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hind_base :
      AlgebraicIndependent F.Bcomp
        (doubledCoord (w := F.weight) F.zetaPlus F.zetaMinus ∘ gEmb) :=
    (h6.2.2.2.2 F.Bcomp _ hdoubled).1 gEmb hgEmb_inj
  let lam : Fin (2 * D) → ℂ := fun k =>
    if h : k.1 < D then
      (Classical.choose (F.hcoord_extract (pairs ⟨k.1, h⟩).1.1 (pairs ⟨k.1, h⟩).1.2
        (pairs ⟨k.1, h⟩).2))⁻¹
    else 1
  have hlam : ∀ k : Fin (2 * D), lam k ∈ F.Bcomp ∧ lam k ≠ 0 := by
    intro k
    by_cases h : k.1 < D
    · simp only [lam, h, ↓reduceDIte]
      have hspec := Classical.choose_spec
        (F.hcoord_extract (pairs ⟨k.1, h⟩).1.1 (pairs ⟨k.1, h⟩).1.2 (pairs ⟨k.1, h⟩).2)
      exact ⟨F.Bcomp.inv_mem (F.hB_le hspec.1), inv_ne_zero hspec.2.1⟩
    · simp only [lam, h, ↓reduceDIte]
      exact ⟨F.Bcomp.one_mem, one_ne_zero⟩
  have hscaled := (h6.2.2.2.2 F.Bcomp _ hind_base).2 (Equiv.refl _) lam hlam
  simp only [Equiv.refl_apply] at hscaled
  have hfun_eq : (fun k : Fin (2 * D) =>
      lam k * (doubledCoord (w := F.weight) F.zetaPlus F.zetaMinus ∘ gEmb) k) =
      mixedCoordTuple (w := F.weight) F.conjForm F.Lval F.zetaPlus pairs := by
    funext k
    by_cases h : k.1 < D
    · simp only [lam, gEmb, doubledCoord, mixedCoordTuple, Function.comp_apply, h, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte]
      set p := pairs ⟨k.1, h⟩
      have hspec := Classical.choose_spec (F.hcoord_extract p.1.1 p.1.2 p.2)
      set c := Classical.choose (F.hcoord_extract p.1.1 p.1.2 p.2)
      have hc_eq : F.zetaMinus (θ p.1.1) p.1.2 = c * F.Lval p.1.1 p.1.2 := hspec.2.2
      rw [hc_eq, inv_mul_cancel_left₀ hspec.2.1]
    · simp only [lam, gEmb, doubledCoord, mixedCoordTuple, Function.comp_apply, h, ↓reduceDIte,
        ↓reduceIte, one_mul]
      rfl
  rw [← hfun_eq]
  exact hscaled

/-- Proof of `thm_main_noncritical_L_independence` (Theorem 1.1). -/
theorem thm_main_noncritical_L_independence_proof
    (F : ModularPeriodFramework) :
    AlgebraicIndependent F.Bcomp
      (fun p : { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } => F.Lval p.1.1 p.1.2) ∧
    AlgebraicIndependent F.Bcomp
      (fun p : F.Form × ℕ => F.Lderiv p.1 p.2) := by
  have h6 := unipotent_orbit_polynomial_vanishing_and_independence_proof.{0}
  have h11 := orbit_involution_and_subspace_avoidance_proof.{0}.2 F.weight F.conjForm
    F.hconj_invol F.hconj_weight
  have hdoubled := (thm_2d_unipotent_independence_proof F).1
  let θ := orbitTheta F.weight F.conjForm
  have hθ_inj : Function.Injective θ := h11.2.1.1
  have hθ_w : ∀ g : F.Form, F.weight (θ g) = F.weight g := h11.2.2
  let embL : { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } →
      { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } × Bool :=
    fun p => (⟨(θ p.1.1, p.1.2), by rw [hθ_w]; exact p.2⟩, false)
  have hembL_inj : Function.Injective embL := by
    intro p1 p2 hEq
    have hv : (θ p1.1.1, p1.1.2) = (θ p2.1.1, p2.1.2) :=
      congrArg (fun x => x.1.1) hEq
    exact Subtype.ext (Prod.ext (hθ_inj (Prod.mk.inj hv).1) (Prod.mk.inj hv).2)
  have hindZ :
      AlgebraicIndependent F.Bcomp
        (doubledCoord (w := F.weight) F.zetaPlus F.zetaMinus ∘ embL) :=
    (h6.2.2.2.2 F.Bcomp _ hdoubled).1 embL hembL_inj
  let lamL : { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } → ℂ :=
    fun p => (Classical.choose (F.hcoord_extract p.1.1 p.1.2 p.2))⁻¹
  have hlamL : ∀ p, lamL p ∈ F.Bcomp ∧ lamL p ≠ 0 := by
    intro p
    have hs := Classical.choose_spec (F.hcoord_extract p.1.1 p.1.2 p.2)
    exact ⟨F.Bcomp.inv_mem (F.hB_le hs.1), inv_ne_zero hs.2.1⟩
  have hLval :
      AlgebraicIndependent F.Bcomp
        (fun p : { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } => F.Lval p.1.1 p.1.2) := by
    have hsc := (h6.2.2.2.2 F.Bcomp _ hindZ).2 (Equiv.refl _) lamL hlamL
    simp only [Equiv.refl_apply] at hsc
    have heq : (fun p => lamL p *
        (doubledCoord (w := F.weight) F.zetaPlus F.zetaMinus ∘ embL) p) =
        fun p : { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } => F.Lval p.1.1 p.1.2 := by
      funext p
      have hs := Classical.choose_spec (F.hcoord_extract p.1.1 p.1.2 p.2)
      set c := Classical.choose (F.hcoord_extract p.1.1 p.1.2 p.2)
      have hc_eq : F.zetaMinus (θ p.1.1) p.1.2 = c * F.Lval p.1.1 p.1.2 := hs.2.2
      change c⁻¹ * F.zetaMinus (θ p.1.1) p.1.2 = F.Lval p.1.1 p.1.2
      rw [hc_eq, inv_mul_cancel_left₀ hs.2.1]
    rwa [heq] at hsc
  refine ⟨hLval, ?_⟩
  let embD : F.Form × ℕ → { p : F.Form × ℕ // F.weight p.1 ≤ p.2 } :=
    fun p => ⟨(F.conjForm p.1, F.weight p.1 + p.2), by rw [F.hconj_weight]; omega⟩
  have hembD_inj : Function.Injective embD := by
    intro p1 p2 hEq
    have h1 : (F.conjForm p1.1, F.weight p1.1 + p1.2) =
        (F.conjForm p2.1, F.weight p2.1 + p2.2) := congrArg Subtype.val hEq
    have hf : p1.1 = p2.1 := by
      have := congrArg F.conjForm (Prod.mk.inj h1).1
      simpa [F.hconj_invol] using this
    have hj : p1.2 = p2.2 := by
      have hm := (Prod.mk.inj h1).2
      rw [hf] at hm
      omega
    exact Prod.ext hf hj
  have hindD := (h6.2.2.2.2 F.Bcomp _ hLval).1 embD hembD_inj
  let rD : F.Form × ℕ → ℂ := fun p => Classical.choose (F.hfunc_eq_ratio p.1 p.2)
  have hrD : ∀ p, rD p ∈ F.Bcomp ∧ rD p ≠ 0 := by
    intro p
    have hs := Classical.choose_spec (F.hfunc_eq_ratio p.1 p.2)
    exact ⟨F.hB_le hs.1, hs.2.1⟩
  have hscD := (h6.2.2.2.2 F.Bcomp _ hindD).2 (Equiv.refl _) rD hrD
  simp only [Equiv.refl_apply] at hscD
  have heqD : (fun p : F.Form × ℕ => rD p *
      ((fun q : { q : F.Form × ℕ // F.weight q.1 ≤ q.2 } => F.Lval q.1.1 q.1.2) ∘ embD) p) =
      fun p : F.Form × ℕ => F.Lderiv p.1 p.2 := by
    funext p
    have hs := Classical.choose_spec (F.hfunc_eq_ratio p.1 p.2)
    exact hs.2.2.symm
  rwa [heqD] at hscD

/-- Proof of `cor_elliptic_and_ramanujan_delta` (Corollaries 1.3 & 1.4). -/
theorem cor_elliptic_and_ramanujan_delta_proof
    (I : EllipticAndDeltaInput) :
    AlgebraicIndependent I.F.Bcomp
      (fun p : I.EllClass × ℕ => I.Lell p.1 (p.2 + 2)) ∧
    AlgebraicIndependent I.F.Bcomp
      (fun p : I.EllClass × ℕ => I.LellDeriv p.1 p.2) ∧
    AlgebraicIndependent I.F.Bcomp
      (fun j : ℕ => I.F.Lval I.deltaForm (j + 12)) ∧
    AlgebraicIndependent I.F.Bcomp
      (fun j : ℕ => I.F.Lderiv I.deltaForm j) := by
  have h6 := unipotent_orbit_polynomial_vanishing_and_independence_proof.{0}
  rcases thm_main_noncritical_L_independence_proof I.F with ⟨hLval, hLderiv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · let g1 : I.EllClass × ℕ → { p : I.F.Form × ℕ // I.F.weight p.1 ≤ p.2 } :=
      fun p => ⟨(I.formOfEll p.1, p.2 + 2), by rw [I.hformOfEll_weight]; omega⟩
    have hg1 : Function.Injective g1 := by
      intro p1 p2 hEq
      have h1 : (I.formOfEll p1.1, p1.2 + 2) = (I.formOfEll p2.1, p2.2 + 2) :=
        congrArg Subtype.val hEq
      exact Prod.ext (I.hformOfEll_inj (Prod.mk.inj h1).1) (by
        have := (Prod.mk.inj h1).2; omega)
    have h := (h6.2.2.2.2 I.F.Bcomp _ hLval).1 g1 hg1
    have heq : (fun p : I.EllClass × ℕ => I.Lell p.1 (p.2 + 2)) =
        (fun q : { q : I.F.Form × ℕ // I.F.weight q.1 ≤ q.2 } => I.F.Lval q.1.1 q.1.2) ∘ g1 := by
      funext p; exact I.hLell_eq p.1 (p.2 + 2)
    rwa [heq]
  · let g2 : I.EllClass × ℕ → I.F.Form × ℕ := fun p => (I.formOfEll p.1, p.2)
    have hg2 : Function.Injective g2 := fun p1 p2 hEq =>
      Prod.ext (I.hformOfEll_inj (Prod.mk.inj hEq).1) (Prod.mk.inj hEq).2
    have h := (h6.2.2.2.2 I.F.Bcomp _ hLderiv).1 g2 hg2
    have heq : (fun p : I.EllClass × ℕ => I.LellDeriv p.1 p.2) =
        (fun q : I.F.Form × ℕ => I.F.Lderiv q.1 q.2) ∘ g2 := by
      funext p; exact I.hLellDeriv_eq p.1 p.2
    rwa [heq]
  · let g3 : ℕ → { p : I.F.Form × ℕ // I.F.weight p.1 ≤ p.2 } :=
      fun j => ⟨(I.deltaForm, j + 12), by rw [I.hdelta_weight]; omega⟩
    have hg3 : Function.Injective g3 := fun j1 j2 hEq => by
      have h1 : j1 + 12 = j2 + 12 := (Prod.mk.inj (congrArg Subtype.val hEq)).2
      omega
    exact (h6.2.2.2.2 I.F.Bcomp _ hLval).1 g3 hg3
  · let g4 : ℕ → I.F.Form × ℕ := fun j => (I.deltaForm, j)
    have hg4 : Function.Injective g4 := fun _ _ hEq => (Prod.mk.inj hEq).2
    exact (h6.2.2.2.2 I.F.Bcomp _ hLderiv).1 g4 hg4

/-- Proof of `cor_mahler_measures_and_rank_law` (Corollary 1.5). -/
theorem cor_mahler_measures_and_rank_law_proof
    (M : MahlerMeasureInput) :
    AlgebraicIndependent M.ED.F.Bcomp M.mahler ∧
    ∀ (s t : ℕ) (pairs : Fin t → { p : M.ED.F.Form × ℕ // M.ED.F.weight p.1 ≤ p.2 })
      (α : Matrix (Fin s) (Fin t) M.ED.F.Bcomp) (β : Fin s → M.ED.F.Bcomp),
      Function.Injective pairs →
      Algebra.trdeg M.ED.F.Bcomp
        (IntermediateField.adjoin M.ED.F.Bcomp
          (Set.range (affineComb α β
            (fun b => M.ED.F.Lval (pairs b).1.1 (pairs b).1.2)))) =
        (α.rank : Cardinal.{0}) := by
  have h6 := unipotent_orbit_polynomial_vanishing_and_independence_proof.{0}
  refine ⟨?_, ?_⟩
  · have hEllDeriv := (cor_elliptic_and_ramanujan_delta_proof M.ED).2.1
    let g : Fin M.r → M.ED.EllClass × ℕ := fun i => (M.ell i, 0)
    have hg : Function.Injective g := fun i j hEq => M.hell_inj (Prod.mk.inj hEq).1
    have hind := (h6.2.2.2.2 M.ED.F.Bcomp _ hEllDeriv).1 g hg
    have hsc := (h6.2.2.2.2 M.ED.F.Bcomp _ hind).2 (Equiv.refl _) M.coeff
      (fun i => ⟨M.hcoeff_mem i, M.hcoeff_ne i⟩)
    simp only [Equiv.refl_apply] at hsc
    have heq : (fun i : Fin M.r => M.coeff i *
        ((fun p : M.ED.EllClass × ℕ => M.ED.LellDeriv p.1 p.2) ∘ g) i) = M.mahler := by
      funext i
      exact (M.hmahler_eq i).symm
    rwa [heq] at hsc
  · intro s t pairs α β hpairs
    have hLval := (thm_main_noncritical_L_independence_proof M.ED.F).1
    have hind : AlgebraicIndependent M.ED.F.Bcomp
        (fun b : Fin t => M.ED.F.Lval (pairs b).1.1 (pairs b).1.2) :=
      (h6.2.2.2.2 M.ED.F.Bcomp _ hLval).1 pairs hpairs
    exact affine_linear_transcendence_degree_rank_law_proof.{0} s t _ α β hind

end ModularLValues
