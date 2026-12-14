/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import ModularLValues.Defs.Core

/-!
# Explicit External-Input Records for Non-Critical Modular L-Values

This file isolates all unformalized motivic, Tannakian, geometric-realization,
regulator, modularity, and Mahler-measure ingredients into three explicit typed
structures (`ModularPeriodFramework`, `EllipticAndDeltaInput`, `MahlerMeasureInput`).
Each structure is paired with a concrete consistency witness (`nv_*`) in
`ModularLValues.Headlines.MainTheorems` proving abstract inhabitance.

Importantly, `ModularPeriodFramework` does NOT pre-assume `AlgebraicIndependent` or
orbit transfer over the large period field `Bcomp`: following `[M]` Theorem 7.3 and
Propositions 5.3--5.4, `hsmall_orbit_vanishing` supplies small-field (`K0`) joint
polynomial orbit transfer on `(y, x)` for finite base-period generators `y` covering
any finite subset of `Bcomp` via `IntermediateField.adjoin K0 (Set.range y)`. Lean
proves base-field descent and `AlgebraicIndependent Bcomp` directly via engine `#6`.
-/

@[expose] public section

namespace ModularLValues

/-- External geometric/motivic period and small-field orbit framework (Sections 1--5).
Packages the small algebraic coefficient field `K0 ≤ B = K_pure ≤ Bcomp = K_pure · K_MT ⊂ ℂ`,
the set of normalized primitive cuspidal Hecke eigenforms `Form`, their weights `w ≥ 2`,
complex conjugation `conjForm`, non-critical special values `Lval` and leading derivatives
`Lderiv`, Carlson extension coordinates `(zetaPlus, zetaMinus)`, and the three external
bridges:
- `hcoord_extract` (Propositions 3.1, 4.1, 4.3: Beilinson regulator extraction)
- `hfunc_eq_ratio` (Lemma 4.2: Hecke functional equation ratio in `B^\times`)
- `hsmall_orbit_vanishing` (Corollary 2.2 + Propositions 5.3--5.4: for any finite
  injective tuple of pairs and any finite set `S` of base periods in `Bcomp`, there exist
  finite base comparison entries `y` whose `K0`-rational field `K0(y)` contains `S`, such
  that every `K0`-polynomial relation on the joint comparison point `(y, x)` vanishes on
  all unipotent translates `(y, x + v)` fixing `y`). -/
structure ModularPeriodFramework where
  K0 : Subfield ℂ
  B : Subfield ℂ
  Bcomp : Subfield ℂ
  hK0_le : K0 ≤ B
  hB_le : B ≤ Bcomp
  Form : Type
  weight : Form → ℕ
  hweight_ge2 : ∀ f : Form, 2 ≤ weight f
  conjForm : Form → Form
  hconj_invol : ∀ f : Form, conjForm (conjForm f) = f
  hconj_weight : ∀ f : Form, weight (conjForm f) = weight f
  Lval : Form → ℕ → ℂ
  Lderiv : Form → ℕ → ℂ
  zetaPlus : Form → ℕ → ℂ
  zetaMinus : Form → ℕ → ℂ
  hcoord_extract : ∀ (g : Form) (m : ℕ), weight g ≤ m →
    ∃ lam : ℂ, lam ∈ B ∧ lam ≠ 0 ∧
      zetaMinus (orbitTheta weight conjForm g) m = lam * Lval g m
  hfunc_eq_ratio : ∀ (f : Form) (j : ℕ),
    ∃ r : ℂ, r ∈ B ∧ r ≠ 0 ∧
      Lderiv f j = r * Lval (conjForm f) (weight f + j)
  hsmall_orbit_vanishing : ∀ {D : ℕ}
    (pairs : Fin D → { p : Form × ℕ // weight p.1 ≤ p.2 })
    (S : Finset Bcomp),
    Function.Injective pairs →
    ∃ (k : ℕ) (y : Fin k → ℂ),
      (∀ c ∈ S, (c : ℂ) ∈ IntermediateField.adjoin K0 (Set.range y)) ∧
      (∀ P : MvPolynomial (Fin k ⊕ Fin (2 * D)) K0,
        MvPolynomial.aeval (Sum.elim y (coordTuple zetaPlus zetaMinus pairs)) P = 0 →
        ∀ v : Fin (2 * D) → ℂ,
          MvPolynomial.eval (Sum.elim y (coordTuple zetaPlus zetaMinus pairs + v))
            (MvPolynomial.map (algebraMap K0 ℂ) P) = 0)

/-- External inputs for Corollaries 1.3 and 1.4: modularity `[BCDT01]` + Faltings's
isogeny theorem `[Fal83]` injecting `ℚ`-isogeny classes of elliptic curves over `ℚ`
into weight-2 primitive eigenforms, together with Ramanujan's discriminant form `Δ`
of weight `12`. -/
structure EllipticAndDeltaInput where
  F : ModularPeriodFramework
  EllClass : Type
  formOfEll : EllClass → F.Form
  hformOfEll_inj : Function.Injective formOfEll
  hformOfEll_weight : ∀ E : EllClass, F.weight (formOfEll E) = 2
  Lell : EllClass → ℕ → ℂ
  LellDeriv : EllClass → ℕ → ℂ
  hLell_eq : ∀ (E : EllClass) (m : ℕ), Lell E m = F.Lval (formOfEll E) m
  hLellDeriv_eq : ∀ (E : EllClass) (j : ℕ), LellDeriv E j = F.Lderiv (formOfEll E) j
  deltaForm : F.Form
  hdelta_weight : F.weight deltaForm = 12

/-- External inputs for Corollary 1.5(1): Laurent polynomials `P_1, ..., P_r` whose
logarithmic Mahler measures satisfy `m(P_i) = c_i * L'(E_i, 0)` with `c_i ∈ Bcomp^\times`
for elliptic curves `E_1, ..., E_r` in pairwise distinct `ℚ`-isogeny classes. -/
structure MahlerMeasureInput where
  ED : EllipticAndDeltaInput
  r : ℕ
  mahler : Fin r → ℂ
  ell : Fin r → ED.EllClass
  hell_inj : Function.Injective ell
  coeff : Fin r → ℂ
  hcoeff_mem : ∀ i : Fin r, coeff i ∈ ED.F.Bcomp
  hcoeff_ne : ∀ i : Fin r, coeff i ≠ 0
  hmahler_eq : ∀ i : Fin r, mahler i = coeff i * ED.LellDeriv (ell i) 0

end ModularLValues
