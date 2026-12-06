module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
public import Papers.arxiv_2510_01015.Defs
public import Papers.arxiv_2510_01015.TorusGrid

/-!
# Unbalanced Kantorovich–Rubinstein Definitions

Defines the unbalanced `(p, C)` Kantorovich–Rubinstein distance `\mathrm{KR}_{p,C}` on canonical
subcouplings `MeasureTheory.IsSubCoupling` via `MeasureTheory.unbalancedTransportCost`, its Mainini
signed extension `\mathrm{KR}_{p,C}^\pm`, and the cutoff scale `\ell^*` for Appendix B
of Lager, Mordant, and Moscovich (`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_01015.isSubCoupling_add`, `isSubCoupling_univ_le_left`,
  `isSubCoupling_univ_le_right`: subcoupling closure and marginal mass bounds.
- `Papers.arxiv_2510_01015.krUnbalancedCost` (specializing
  `MeasureTheory.unbalancedTransportCost` over `MeasureTheory.IsSubCoupling`), `krUnbalancedEDist`,
  `krUnbalancedDist`, `signedKrUnbalancedDist`, `krCutoffLevel`, and their basic API lemmas.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Subcouplings, unbalanced KR distance, and cutoff level -/

section Definitions

/-- Subcouplings are closed under addition. -/
theorem isSubCoupling_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π₁ π₂ : Measure (X × Y)} {μ₁ μ₂ : Measure X} {ν₁ ν₂ : Measure Y}
    (h₁ : IsSubCoupling π₁ μ₁ ν₁) (h₂ : IsSubCoupling π₂ μ₂ ν₂) :
    IsSubCoupling (π₁ + π₂) (μ₁ + μ₂) (ν₁ + ν₂) := by
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · have h : (π₁ + π₂).fst = π₁.fst + π₂.fst := by
      ext t ht; simp only [Measure.fst_apply ht, add_apply]
    rw [h, add_apply, add_apply]; exact add_le_add (h₁.fst_le s) (h₂.fst_le s)
  · have h : (π₁ + π₂).snd = π₁.snd + π₂.snd := by
      ext t ht; simp only [Measure.snd_apply ht, add_apply]
    rw [h, add_apply, add_apply]; exact add_le_add (h₁.snd_le s) (h₂.snd_le s)

/-- Total mass of a subcoupling is bounded by its left marginal total mass. -/
theorem isSubCoupling_univ_le_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (h : IsSubCoupling π μ ν) :
    π Set.univ ≤ μ Set.univ := by
  simpa [Measure.fst_apply MeasurableSet.univ] using h.fst_le Set.univ

/-- Total mass of a subcoupling is bounded by its right marginal total mass. -/
theorem isSubCoupling_univ_le_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (h : IsSubCoupling π μ ν) :
    π Set.univ ≤ ν Set.univ := by
  simpa [Measure.snd_apply MeasurableSet.univ] using h.snd_le Set.univ

/-- Unbalanced `(p, C)` Kantorovich–Rubinstein cost before taking the `1 / p`-th power. -/
@[nolint defsWithUnderscore]
def krUnbalancedCost {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  MeasureTheory.unbalancedTransportCost
    (fun z : X × X ↦ edist z.1 z.2 ^ p) (ENNReal.ofReal (C ^ p / 2)) μ ν

/-- Extended unbalanced `(p, C)` Kantorovich–Rubinstein distance `\mathrm{KR}_{p,C}(\mu, \nu)`. -/
@[nolint defsWithUnderscore]
def krUnbalancedEDist {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  (krUnbalancedCost p C μ ν) ^ (1 / p)

/-- Real-valued unbalanced `(p, C)` Kantorovich–Rubinstein distance. -/
@[nolint defsWithUnderscore]
def krUnbalancedDist {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) : ℝ :=
  (krUnbalancedEDist p C μ ν).toReal

/-- Definitional equation for `krUnbalancedCost`. -/
theorem krUnbalancedCost_def {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) :
    krUnbalancedCost p C μ ν =
      ⨅ (π : Measure (X × X)) (_ : IsSubCoupling π μ ν),
        (∫⁻ z, edist z.1 z.2 ^ p ∂π +
          ENNReal.ofReal (C ^ p / 2) * ((μ Set.univ - π Set.univ) +
            (ν Set.univ - π Set.univ))) :=
  unbalancedTransportCost_def (fun z : X × X ↦ edist z.1 z.2 ^ p)
    (ENNReal.ofReal (C ^ p / 2)) μ ν

/-- Definitional equation for `krUnbalancedEDist`. -/
theorem krUnbalancedEDist_def {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) :
    krUnbalancedEDist p C μ ν = (krUnbalancedCost p C μ ν) ^ (1 / p) := by
  unfold krUnbalancedEDist; rfl

/-- Definitional equation for `krUnbalancedDist`. -/
theorem krUnbalancedDist_def {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) :
    krUnbalancedDist p C μ ν = (krUnbalancedEDist p C μ ν).toReal := by
  unfold krUnbalancedDist; rfl

/-- Real-valued unbalanced KR distance is nonnegative. -/
theorem krUnbalancedDist_nonneg {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) : 0 ≤ krUnbalancedDist p C μ ν := by
  rw [krUnbalancedDist_def]; exact ENNReal.toReal_nonneg

/-- Any subcoupling bounds `krUnbalancedCost` from above. -/
theorem krUnbalancedCost_le {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) {μ ν : Measure X} {π : Measure (X × X)} (hπ : IsSubCoupling π μ ν) :
    krUnbalancedCost p C μ ν ≤
      ∫⁻ z, edist z.1 z.2 ^ p ∂π +
        ENNReal.ofReal (C ^ p / 2) * ((μ Set.univ - π Set.univ) + (ν Set.univ - π Set.univ)) :=
  unbalancedTransportCost_le (c := fun z : X × X ↦ edist z.1 z.2 ^ p)
    (lam := ENNReal.ofReal (C ^ p / 2)) hπ

/-- Testing `π = 0` bounds `krUnbalancedCost` by the uncoupled-mass penalty. -/
theorem krUnbalancedCost_le_zero_coupling {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) :
    krUnbalancedCost p C μ ν ≤ ENNReal.ofReal (C ^ p / 2) * (μ Set.univ + ν Set.univ) :=
  unbalancedTransportCost_le_mul_add_univ (fun z : X × X ↦ edist z.1 z.2 ^ p)
    (ENNReal.ofReal (C ^ p / 2)) μ ν

/-- For finite measures `μ` and `ν`, `krUnbalancedCost p C μ ν` is finite. -/
theorem krUnbalancedCost_ne_top {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    krUnbalancedCost p C μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨measure_ne_top μ Set.univ, measure_ne_top ν Set.univ⟩))
    (krUnbalancedCost_le_zero_coupling p C μ ν)

/-- For `0 < p`, `krUnbalancedDist p C μ ν ^ p = (krUnbalancedCost p C μ ν).toReal`. -/
theorem krUnbalancedDist_rpow_eq {X : Type*} [MeasurableSpace X] [EDist X]
    {p : ℝ} (hp : 0 < p) (C : ℝ) (μ ν : Measure X) :
    krUnbalancedDist p C μ ν ^ p = (krUnbalancedCost p C μ ν).toReal := by
  rw [krUnbalancedDist_def, krUnbalancedEDist_def, ENNReal.toReal_rpow,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Signed unbalanced `(p, C)` Kantorovich–Rubinstein discrepancy `\mathrm{KR}_{p,C}^\pm`. -/
@[nolint defsWithUnderscore]
def signedKrUnbalancedDist {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : SignedMeasure X) : ℝ :=
  krUnbalancedDist p C
    (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart)
    (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart)

/-- Definitional equation for `signedKrUnbalancedDist`. -/
theorem signedKrUnbalancedDist_def {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : SignedMeasure X) :
    signedKrUnbalancedDist p C μ ν =
      krUnbalancedDist p C
        (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart)
        (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart) := by
  unfold signedKrUnbalancedDist; rfl

/-- The signed unbalanced KR discrepancy is nonnegative. -/
theorem signedKrUnbalancedDist_nonneg {X : Type*} [MeasurableSpace X] [EDist X]
    (p C : ℝ) (μ ν : SignedMeasure X) : 0 ≤ signedKrUnbalancedDist p C μ ν := by
  rw [signedKrUnbalancedDist_def]; exact krUnbalancedDist_nonneg _ _ _ _

/-- On `TorusGrid n`, `signedKrUnbalancedDist` reduces to `krUnbalancedDist` on split measures. -/
theorem signedKrUnbalancedDist_discreteSignedMeasure {n : ℕ} (p C : ℝ) (μ ν : TorusGrid n → ℝ) :
    signedKrUnbalancedDist p C (discreteSignedMeasure μ) (discreteSignedMeasure ν) =
      krUnbalancedDist p C (splitPosPartMeasure μ ν) (splitNegPartMeasure μ ν) := by
  rw [signedKrUnbalancedDist_def, splitPosPartMeasure_def, splitNegPartMeasure_def,
    gridMeasure_eq_posPart μ, gridMeasure_neg_eq_negPart ν,
    gridMeasure_eq_posPart ν, gridMeasure_neg_eq_negPart μ]

/-- Cutoff scale `\ell^* = 1 + \min(\eta - 1, \lfloor \max(0, \log_2(2 D / C)) \rfloor)`. -/
@[nolint defsWithUnderscore]
def krCutoffLevel (η : ℕ) (D C : ℝ) : ℕ :=
  1 + min (η - 1) (Nat.floor (max 0 (Real.logb 2 (2 * D / C))))

/-- Definitional equation for `krCutoffLevel`. -/
theorem krCutoffLevel_def (η : ℕ) (D C : ℝ) :
    krCutoffLevel η D C = 1 + min (η - 1) (Nat.floor (max 0 (Real.logb 2 (2 * D / C)))) := by
  unfold krCutoffLevel; rfl

/-- The cutoff level is always at least `1`. -/
theorem one_le_krCutoffLevel (η : ℕ) (D C : ℝ) : 1 ≤ krCutoffLevel η D C := by
  rw [krCutoffLevel_def]; omega

/-- For `1 ≤ η`, the cutoff level is at most `η`. -/
theorem krCutoffLevel_le {η : ℕ} (hη : 1 ≤ η) (D C : ℝ) : krCutoffLevel η D C ≤ η := by
  rw [krCutoffLevel_def]; have := min_le_left (η - 1) ⌊max 0 (Real.logb 2 (2 * D / C))⌋₊; omega

end Definitions

end Papers.arxiv_2510_01015
