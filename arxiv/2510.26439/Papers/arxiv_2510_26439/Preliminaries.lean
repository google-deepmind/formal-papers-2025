module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Mengyu Luo, and Jie Zhang,
"When is the operation $\tau_{_{T,L}}$ a triangle function on $\Delta^+$?",
arXiv:2510.26439 (v2), https://arxiv.org/abs/2510.26439.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilisticMetric.LingMostertShields
public import PaperLib.Probability.ProbabilisticMetric.TriangleConvolution

/-!
# Preliminaries on $\Delta^+$, T-Norms, T-Conorms, and $\tau_{T, L}$ (`arXiv:2510.26439v2`)

This module completes the formalization of Section 2 of Hongliang Lai, Mengyu Luo, and Jie Zhang,
*"When is the operation $\tau_{_{T,L}}$ a triangle function on $\Delta^+$?"* (`arXiv:2510.26439v2`,
excluding Example 2.13, which is formalized separately in `ExampleDrastic.lean`). The core
definitions and foundational results on distance distribution functions $\Delta^+$, t-norms,
t-conorms, exponential–logarithmic duality, idempotent blocks, the Ling–Mostert–Shields
classification, and supremum convolutions $\tau_{T, L}$ live in
`PaperLib.Probability.ProbabilisticMetric` (`TNorm`, `TConormDuality`, `IdempotentBlock`,
`Archimedean`, `LingMostertShields`, `DistanceDistribution`, `CanonicalDistributions`,
`SibleyMetric`, `TriangleFunction`, and `TriangleConvolution`); this module supplies the exact
paper-level closed forms, classification bundles, `(LS)` sufficiency corollary, and erratum
counterexample from Section 2.

## Main declarations

* `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_one_sub_min`,
  `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_max`,
  `Papers.arxiv_2510_26439.misprintedLukasiewiczDual`,
  `Papers.arxiv_2510_26439.erratum_lukasiewicz_tconorm_formula_false`,
  `Papers.arxiv_2510_26439.not_isTConorm_misprintedLukasiewiczDual`: repaired closed-form formulas
  for the dual Łukasiewicz t-conorm $W^*$ together with a counterexample showing that the formula
  $-\ln(1 - \min\{e^{-x} + e^{-y}, 1\})$ printed in Section 2 disagrees with $W^*$ and fails to
  be a t-conorm.
* `Papers.arxiv_2510_26439.orderedOpIso_tconormAdd_or_lukasiewicz_of_no_nontrivial_idempotent`,
  `Papers.arxiv_2510_26439.archimedean_tconorm_classification_and_strictness`: paper-level
  formulations of the global continuous t-conorm classification without nontrivial idempotents and
  the combined Archimedean classification and `(LCS)`/`(LS)` characterization.
* `Papers.arxiv_2510_26439.tauOp_monotone_and_top_and_mono_args`: bundled monotone and boundary
  properties of $\tau_{T, L}$ for $T \in \mathcal{T}$ and $L \in \mathcal{L}$.
* `Papers.arxiv_2510_26439.tauTriangleFunOfSatisfiesLS`,
  `Papers.arxiv_2510_26439.isTriangleFunction_tauTriangleFunOfSatisfiesLS`,
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_isLeftContinuousOp_of_satisfiesLS`:
  sufficient condition for $\tau_{T, L}$ to be a triangle function on $\Delta^+$ when $T$ is a
  left-continuous t-norm and $L$ is a continuous t-conorm satisfying `(LS)`.

## Source correspondence

* Definition 2.1 and order-embedding properties (1)–(2) (`main.tex`, lines 585–619):
  `ProbabilityTheory.DistanceDistributionFun`,
  `ProbabilityTheory.DistanceDistributionFun.step`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior`,
  `ProbabilityTheory.DistanceDistributionFun.step_le_step_iff`,
  `ProbabilityTheory.DistanceDistributionFun.step_sSup`,
  `ProbabilityTheory.DistanceDistributionFun.step_sInf`,
  `ProbabilityTheory.DistanceDistributionFun.step_iSup`,
  `ProbabilityTheory.DistanceDistributionFun.step_iInf`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_le_constInterior_iff`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_sSup`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_sInf`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_iSup`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_iInf`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_one_eq_step_zero`, and
  `ProbabilityTheory.DistanceDistributionFun.constInterior_zero_eq_step_top`.
* Definition 2.2 (`main.tex`, lines 621–622): `ProbabilityTheory.IsTriangleFunction`.
* Definition 2.3 and basic t-norms (`main.tex`, lines 624–657): `ProbabilityTheory.IsTNormPreOp`,
  `IsTNorm`, `ProbabilityTheory.IsLeftContinuousOp`,
  `ProbabilityTheory.IsWeaklyLeftContinuousOp`, `TNorm.godel`, `TNorm.product`,
  `TNorm.lukasiewicz`, `TNorm.nilpotentMin`, `TNorm.drastic`,
  `ProbabilityTheory.tnormClosedNilpotentMin`, `ProbabilityTheory.IsTNormPreOp.drastic_le`,
  `ProbabilityTheory.IsTNormPreOp.le_min`, `ProbabilityTheory.isLeftContinuousOp_nilpotentMin`,
  `TNorm.not_continuous_nilpotentMin`, `ProbabilityTheory.isWeaklyLeftContinuousOp_drastic`,
  `ProbabilityTheory.not_isLeftContinuousOp_drastic`, and
  `ProbabilityTheory.tnormClosedNilpotentMin_half_ne_iSup`.
* Definition 2.4 and Proposition 2.5 (`main.tex`, lines 663–674):
  `ProbabilityTheory.IsTConormPreOp` and `ProbabilityTheory.continuous_of_isTConormPreOp_zero_id`.
* `(LS)`, `(LCS)`, t-conorms, and exponential–logarithmic duality (`main.tex`, lines 676–702):
  `ProbabilityTheory.SatisfiesLS`, `ProbabilityTheory.SatisfiesLCS`, `ProbabilityTheory.IsTConorm`,
  `ProbabilityTheory.tnormDual`, `ProbabilityTheory.tconormMax`, `ProbabilityTheory.tconormAdd`,
  `ProbabilityTheory.tconormLukasiewicz`, `ProbabilityTheory.tconormDrastic`,
  `ProbabilityTheory.IsTConorm.max_le_and_le_drastic`,
  `ProbabilityTheory.satisfiesLCS_tconormMax`, `ProbabilityTheory.satisfiesLCS_tconormAdd`,
  `ProbabilityTheory.satisfiesLCS_tconormLukasiewicz`,
  `ProbabilityTheory.not_satisfiesLS_tconormLukasiewicz`,
  `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_one_sub_min`, and
  `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_max`.
* Proposition 2.6 (`main.tex`, lines 711–712):
  `ProbabilityTheory.ling_mostert_shields_tnorm_block` and
  `ProbabilityTheory.ling_mostert_shields_tnorm`.
* Proposition 2.7 (`main.tex`, lines 715–716):
  `ProbabilityTheory.ling_mostert_shields_block_lukasiewicz` and
  `Papers.arxiv_2510_26439.orderedOpIso_tconormAdd_or_lukasiewicz_of_no_nontrivial_idempotent`.
* Archimedean characterization and truncated addition isomorphism (`main.tex`, lines 718–720):
  `ProbabilityTheory.IsArchimedeanTConorm`,
  `ProbabilityTheory.isArchimedeanTConorm_iff_forall_not_isIdempotentElem`,
  `SNorm.lukasiewicz`, `ProbabilityTheory.truncAddIsoLukasiewicz`, and
  `ProbabilityTheory.isOrderedOpIso_truncAddIsoLukasiewicz`.
* Corollary 2.8 (`main.tex`, lines 722–724):
  `ProbabilityTheory.ling_mostert_shields_archimedean`,
  `ProbabilityTheory.satisfiesLCS_of_isArchimedeanTConorm`,
  `ProbabilityTheory.satisfiesLS_iff_orderedOpIso_tconormAdd_of_isArchimedean`, and
  `Papers.arxiv_2510_26439.archimedean_tconorm_classification_and_strictness`.
* Corollary 2.9 (`main.tex`, lines 726–729):
  `ProbabilityTheory.satisfiesLS_iff_forall_block_orderedOpIso_tconormAdd` and
  `ProbabilityTheory.satisfiesLCS_iff_forall_block_orderedOpIso_tconormAdd`.
* Definition 2.10 and Proposition 2.11 (`main.tex`, lines 732–744):
  `ProbabilityTheory.tauOp`, `ProbabilityTheory.tauAddOp`, `ProbabilityTheory.tauOp_monotone`,
  `ProbabilityTheory.tauOp_top`, `ProbabilityTheory.tauOp_mono_args`, and
  `Papers.arxiv_2510_26439.tauOp_monotone_and_top_and_mono_args`.
* Theorem 2.12 (`main.tex`, lines 759–761):
  `Papers.arxiv_2510_26439.tauTriangleFunOfSatisfiesLS`,
  `Papers.arxiv_2510_26439.isTriangleFunction_tauTriangleFunOfSatisfiesLS`, and
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_of_isLeftContinuousOp_of_satisfiesLS`.

## Formalization Notes

* In `main.tex`, line 693 (`arXiv:2510.26439v2`, Section 2), the dual Łukasiewicz t-conorm
  $W^*(x, y) = -\ln W(e^{-x}, e^{-y})$ is displayed as
  $-\ln(1 - \min\{e^{-x} + e^{-y}, 1\})$. Under this printed expression
  (`Papers.arxiv_2510_26439.misprintedLukasiewiczDual`), at $(x, y) = (0, 1)$ we obtain $\infty$
  rather than $W^*(0, 1) = 1$, so $0$ is not an identity and the printed operation is not a
  t-conorm; see `Papers.arxiv_2510_26439.erratum_lukasiewicz_tconorm_formula_false` and
  `Papers.arxiv_2510_26439.not_isTConorm_misprintedLukasiewiczDual`. The intended expression
  applies $t \mapsto 1 - t$ to each exponential term before truncated addition, yielding
  $W^*(x, y) = -\ln(1 - \min\{(1 - e^{-x}) + (1 - e^{-y}), 1\}) =
  -\ln(\max\{e^{-x} + e^{-y} - 1, 0\})$;
  see `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_one_sub_min` and
  `Papers.arxiv_2510_26439.tconormLukasiewicz_eq_negLog_max`.
* In `main.tex`, line 723 (`arXiv:2510.26439v2`, Corollary 2.8, second sentence), the carrier of
  $L$ is written as $[0, 1]$ ("each continuous Archimedean t-conorm $L$ on $[0, 1]$") where the
  first sentence of the same corollary and the surrounding definitions of `(LS)` and `(LCS)` take
  $L$ to be a continuous Archimedean t-conorm on $[0, \infty]$. The formalization states this
  result on the intended carrier `ℝ≥0∞` (`[0, ∞]`).
-/

public section

noncomputable section

open Set ProbabilityTheory ProbabilityTheory.DistanceDistributionFun
open scoped ENNReal unitInterval

namespace Papers.arxiv_2510_26439

/-! ### 1. Closed Forms of $W^*$ and Erratum Witness for the Printed Display -/

/-- Repaired closed-form identity for the dual Łukasiewicz t-conorm via truncated addition:
`W^*(x, y) = -ln(1 - min((1 - e^{-x}) + (1 - e^{-y}), 1))`. -/
theorem tconormLukasiewicz_eq_negLog_one_sub_min (x y : ℝ≥0∞) :
    tconormLukasiewicz x y =
      negLogUnit (σ (SNorm.lukasiewicz (σ (expNegUnit x)) (σ (expNegUnit y)))) := by
  rw [tconormLukasiewicz_def, tnormDual_def, symm_snormLukasiewicz, unitInterval.symm_symm,
    unitInterval.symm_symm]

/-- Repaired closed-form identity for the dual Łukasiewicz t-conorm via `max`:
`W^*(x, y) = -ln(max(e^{-x} + e^{-y} - 1, 0))`. -/
theorem tconormLukasiewicz_eq_negLog_max (x y : ℝ≥0∞) :
    tconormLukasiewicz x y =
      negLogUnit
        ⟨max ((expNegUnit x : ℝ) + (expNegUnit y : ℝ) - 1) 0, le_max_right _ _,
          max_le (by linarith [(expNegUnit x).2.2, (expNegUnit y).2.2]) zero_le_one⟩ := by
  rw [tconormLukasiewicz_def, tnormDual_def]
  congr 1; apply Subtype.ext; rw [TNorm.coe_lukasiewicz, max_comm]

/-- Literal expression `x, y ↦ -ln(1 - min(e^{-x} + e^{-y}, 1))` printed for $W^*$ in Section 2 of
`arXiv:2510.26439v2`. -/
def misprintedLukasiewiczDual (x y : ℝ≥0∞) : ℝ≥0∞ :=
  negLogUnit (σ (SNorm.lukasiewicz (expNegUnit x) (expNegUnit y)))

/-- Definitional unfolding of `misprintedLukasiewiczDual`. -/
theorem misprintedLukasiewiczDual_def (x y : ℝ≥0∞) :
    misprintedLukasiewiczDual x y =
      negLogUnit (σ (SNorm.lukasiewicz (expNegUnit x) (expNegUnit y))) := by
  rw [misprintedLukasiewiczDual]

/-- Evaluation of `misprintedLukasiewiczDual` at `(0, 1)`: it equals `⊤`, whereas
`tconormLukasiewicz 0 1 = 1`. -/
theorem misprintedLukasiewiczDual_zero_one : misprintedLukasiewiczDual 0 1 = ⊤ := by
  have h1 : SNorm.lukasiewicz 1 (expNegUnit 1) = 1 := by
    apply Subtype.ext
    rw [SNorm.coe_lukasiewicz, min_eq_left]
    · rfl
    · simp [(expNegUnit 1).2.1]
  rw [misprintedLukasiewiczDual_def, expNegUnit_zero, h1, unitInterval.symm_one, negLogUnit_zero]

/-- Counterexample showing that the literal expression `misprintedLukasiewiczDual` disagrees with
the dual Łukasiewicz t-conorm `tconormLukasiewicz` at `(0, 1)`. -/
theorem erratum_lukasiewicz_tconorm_formula_false :
    misprintedLukasiewiczDual 0 1 ≠ tconormLukasiewicz 0 1 := by
  rw [misprintedLukasiewiczDual_zero_one, isTConorm_tconormLukasiewicz.zero_left 1]
  exact ENNReal.top_ne_one

/-- The literal expression `misprintedLukasiewiczDual` does not satisfy the t-conorm axioms, since
`0` is not an identity element (`misprintedLukasiewiczDual 0 1 = ⊤ ≠ 1`). -/
theorem not_isTConorm_misprintedLukasiewiczDual : ¬ IsTConorm misprintedLukasiewiczDual := by
  intro hL
  have h1 := hL.zero_left 1
  rw [misprintedLukasiewiczDual_zero_one] at h1
  exact ENNReal.top_ne_one h1

/-! ### 2. Continuous T-Conorm Classification and Archimedean Strictness -/

/-- A continuous t-conorm on `ℝ≥0∞` having no nontrivial idempotents in `(0, ⊤)` is isomorphic as
an ordered monoid either to `(ℝ≥0∞, tconormAdd)` or to `(ℝ≥0∞, tconormLukasiewicz)`. -/
theorem orderedOpIso_tconormAdd_or_lukasiewicz_of_no_nontrivial_idempotent
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (hc : Continuous (Function.uncurry L))
    (hNo : ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ¬ IsIdempotentElem L x) :
    OrderedOpIso L tconormAdd ∨ OrderedOpIso L tconormLukasiewicz :=
  ling_mostert_shields_archimedean_lukasiewicz hL hc
    ((isArchimedeanTConorm_iff_forall_not_isIdempotentElem hL hc).mpr hNo)

/-- Combined classification and strictness characterization for continuous Archimedean t-conorms on
`ℝ≥0∞`: every such `L` is ordered-monoid isomorphic either to `(ℝ≥0∞, tconormAdd)` or to
`(I, ⇑SNorm.lukasiewicz)`, always satisfies `(LCS)`, and satisfies `(LS)` if and only if it is
isomorphic to `(ℝ≥0∞, tconormAdd)`. -/
theorem archimedean_tconorm_classification_and_strictness {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hc : Continuous (Function.uncurry L)) (hArch : IsArchimedeanTConorm L) :
    (OrderedOpIso L tconormAdd ∨ OrderedOpIso L (⇑SNorm.lukasiewicz)) ∧
      SatisfiesLCS L ∧
      (SatisfiesLS L ↔ OrderedOpIso L tconormAdd) :=
  ⟨ling_mostert_shields_archimedean hL hc hArch,
    satisfiesLCS_of_isArchimedeanTConorm hL hc hArch,
    satisfiesLS_iff_orderedOpIso_tconormAdd_of_isArchimedean hL hc hArch⟩

/-! ### 3. Basic Properties and `(LS)` Triangle-Function Sufficiency for $\tau_{T, L}$ -/

/-- For any `T ∈ 𝒯` and `L ∈ ℒ`, `tauOp T L f g` is monotone on `[0, ⊤]` with top value `1`, and
`tauOp T L` is coordinatewise monotone in `(f, g)` on `Δ⁺ × Δ⁺`. -/
theorem tauOp_monotone_and_top_and_mono_args {T : I → I → I} (hT : IsTNormPreOp T)
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConormPreOp L) :
    (∀ f g : DistanceDistributionFun, Monotone (tauOp T L f g) ∧ tauOp T L f g ⊤ = 1) ∧
      ∀ ⦃f₁ f₂ g₁ g₂ : DistanceDistributionFun⦄, f₁ ≤ f₂ → g₁ ≤ g₂ →
        ∀ x : ℝ≥0∞, tauOp T L f₁ g₁ x ≤ tauOp T L f₂ g₂ x :=
  ⟨fun f g ↦ ⟨tauOp_monotone hT hL f g, tauOp_top hT hL f g⟩,
    fun _ _ _ _ hf hg x ↦ tauOp_mono_args hT L hf hg x⟩

/-- The bundled triangle function `τ_{T, L} : Δ⁺ → Δ⁺ → Δ⁺` associated with a left-continuous
t-norm `T` and a continuous t-conorm `L` satisfying `(LS)`. -/
def tauTriangleFunOfSatisfiesLS (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (hT : IsTNorm T)
    (hlc : IsLeftContinuousOp T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLS : SatisfiesLS L) :
    DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun :=
  tauTriangleFun T L hT hlc hL hcL hLS.satisfiesLCS

/-- Definitional unfolding of `tauTriangleFunOfSatisfiesLS`. -/
theorem tauTriangleFunOfSatisfiesLS_def (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (hT : IsTNorm T)
    (hlc : IsLeftContinuousOp T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLS : SatisfiesLS L) :
    tauTriangleFunOfSatisfiesLS T L hT hlc hL hcL hLS =
      tauTriangleFun T L hT hlc hL hcL hLS.satisfiesLCS := by
  rw [tauTriangleFunOfSatisfiesLS]

@[simp, grind =]
theorem tauTriangleFunOfSatisfiesLS_apply (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (hT : IsTNorm T)
    (hlc : IsLeftContinuousOp T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLS : SatisfiesLS L) (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauTriangleFunOfSatisfiesLS T L hT hlc hL hcL hLS f g x = tauOp T L f g x := by
  rw [tauTriangleFunOfSatisfiesLS_def, tauTriangleFun_apply]

/-- If `T` is a left-continuous t-norm on `[0, 1]` and `L` is a continuous t-conorm on `[0, ⊤]`
satisfying `(LS)`, then the bundled operation `tauTriangleFunOfSatisfiesLS` is a triangle function
on `Δ⁺`. -/
theorem isTriangleFunction_tauTriangleFunOfSatisfiesLS {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNorm T) (hlc : IsLeftContinuousOp T) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLS : SatisfiesLS L) :
    IsTriangleFunction (tauTriangleFunOfSatisfiesLS T L hT hlc hL hcL hLS) := by
  rw [tauTriangleFunOfSatisfiesLS_def]
  exact isTriangleFunction_tauTriangleFun hT hlc hL hcL hLS.satisfiesLCS

/-- If `T` is a left-continuous t-norm on `[0, 1]` and `L` is a continuous t-conorm on `[0, ⊤]`
satisfying `(LS)`, then `tauOp T L` defines a raw triangle function on `Δ⁺`. -/
theorem isRawTriangleFunction_tauOp_of_isLeftContinuousOp_of_satisfiesLS {T : I → I → I}
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNorm T) (hlc : IsLeftContinuousOp T) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLS : SatisfiesLS L) :
    IsRawTriangleFunction (tauOp T L) :=
  isRawTriangleFunction_tauOp hT hlc hL hcL hLS.satisfiesLCS

end Papers.arxiv_2510_26439

end
