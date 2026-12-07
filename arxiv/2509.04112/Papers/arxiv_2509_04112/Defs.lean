module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Matteo Zecchin,
   Osvaldo Simeone, "Synthetic Counterfactual Labels for Efficient Conformal Counterfactual
   Inference", arXiv:2509.04112 (v3), https://arxiv.org/abs/2509.04112. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Definitions and Structural API for SP-CCI

This module formalizes the mathematical definitions, constructions, and analytical properties of
synthetic data-powered conformal counterfactual inference (SP-CCI) and SP-CCI++ from
Farzaneh, Zecchin, and Simeone (`arXiv:2509.04112v3`).

## Main declarations

- `Papers.arxiv_2509_04112.treatedArmIndices`, `Papers.arxiv_2509_04112.controlArmIndices`,
  `Papers.arxiv_2509_04112.cqrScore`, `Papers.arxiv_2509_04112.cciInterval`,
  `Papers.arxiv_2509_04112.cciWidening`: calibration arm partition and conformal counterfactual
  inference (CCI) baseline.
- `Papers.arxiv_2509_04112.spcciInterval`, `Papers.arxiv_2509_04112.miscoverageLoss`,
  `Papers.arxiv_2509_04112.expectedMiscoverageLoss`: prediction interval $\Gamma_\eta(x)$,
  binary miscoverage loss $\ell_\eta(x, y)$, and expected miscoverage probability $L_\eta$.
- `Papers.arxiv_2509_04112.groupSize`, `Papers.arxiv_2509_04112.groupMember`,
  `Papers.arxiv_2509_04112.treatedWeight`, `Papers.arxiv_2509_04112.controlWeight`,
  `Papers.arxiv_2509_04112.groupDebiasedLoss`, `Papers.arxiv_2509_04112.debiasedLossEst`,
  `Papers.arxiv_2509_04112.hoeffdingRangeConst`, `Papers.arxiv_2509_04112.hoeffdingRadius`,
  `Papers.arxiv_2509_04112.debiasedLossUCB`, `Papers.arxiv_2509_04112.spcciWidening`:
  grouping scheme, importance weights, debiased estimator $\hat{L}_\eta$, Hoeffding upper
  confidence bound $\hat{L}^+_\eta$, and widening parameter $\hat{\eta}$.
- `Papers.arxiv_2509_04112.approxDebiasedLossEst`,
  `Papers.arxiv_2509_04112.approxSpcciWidening`: approximate-weight estimator $\tilde{L}_\eta$
  and calibrated widening parameter.
- `Papers.arxiv_2509_04112.weightedGroupDebiasedLoss`,
  `Papers.arxiv_2509_04112.weightedDebiasedLossEst`,
  `Papers.arxiv_2509_04112.spcciExpProcess`,
  `Papers.arxiv_2509_04112.spcciMixtureProcess`,
  `Papers.arxiv_2509_04112.spcciPPWidening`: SP-CCI++ weighted estimator and mixture e-process.
- `Papers.arxiv_2509_04112.gespiWidening`,
  `Papers.arxiv_2509_04112.counterfactualRegret`: GESPI aggregation widening and counterfactual
  policy regret.

## Source correspondence

Compiled source `neurips_2026.tex` (`arXiv:2509.04112v3`):
- Section 2 (lines 137–164): potential outcomes $(Y(0), Y(1))$, binary treatment
  $T \in \{0, 1\}$ (`Bool`), SUTVA (`ProbabilityTheory.realizedOutcome`), and strong
  ignorability (`ProbabilityTheory.IsUnconfounded`).
- Section 3, Eqs. (5)–(8) (lines 168–209): `treatedArmIndices`, `controlArmIndices`,
  `cqrScore`, `cciWeight`, `cciInterval`, `cciWidening`.
- Section 4, Eqs. (11)–(19) (lines 248–318): `spcciInterval`, `miscoverageLoss`,
  `expectedMiscoverageLoss`, `groupSize`, `groupMember`, `treatedWeight`, `controlWeight`,
  `groupDebiasedLoss`, `debiasedLossEst`, `hoeffdingRangeConst`, `hoeffdingRadius`,
  `debiasedLossUCB`, `spcciWideningRaw`, `spcciWidening`.
- Proposition 4.2, Eqs. (21)–(22) (lines 345–358): `approxDebiasedLossEst`,
  `approxSpcciWideningRaw`, `approxSpcciWidening`.
- Appendix E, Eqs. (29)–(31) (lines 801–832): `weightedGroupDebiasedLoss`,
  `weightedDebiasedLossEst`, `spcciExpProcess`, `spcciMixtureProcess`, `spcciPPWidening`.
- Appendix M (lines 971–993) and Appendix N, Eq. (34) (lines 998–1008): `gespiWidening`,
  `counterfactualRegret`.

## Calibration threshold remarks

Because the synthetic bias-correction term $-w_i \ell_\eta(X_i, \hat{Y}_i)$ can cause
$\eta \mapsto \hat{L}^+_\eta$ to increase at thresholds where $\hat{Y}_i$ enters the interval
before $Y_i(1)$, `spcciWidening` and `approxSpcciWidening` impose the upward-closed condition
$\forall \eta' \ge \eta$ (matching Appendix E, Eq. (31)), while `approxSpcciWidening` includes
the Hoeffding support range factor $C = 2/e_{\min} + 1/(1 - e_{\max})$ from Section 4.2,
Eq. (17). In `spcciExpProcess`, the exponential tilting scales by $1/C$ and sums sequentially
over the group index $t$.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_04112

public section

/-! ### 1. Calibration split, CQR nonconformity score, and CCI baseline -/

section Baseline

variable {α : Type*}

/-- Treated calibration index set $\mathcal{D}_1 = \{i \in \mathrm{Fin}\,n : T_i = 1\}$. -/
def treatedArmIndices {n : ℕ} (T : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ T i = true

/-- Control calibration index set $\mathcal{D}_0 = \{i \in \mathrm{Fin}\,n : T_i = 0\}$. -/
def controlArmIndices {n : ℕ} (T : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ T i = false

/-- Membership in `treatedArmIndices` holds iff `T i = true`. -/
@[simp] lemma mem_treatedArmIndices_iff {n : ℕ} {T : Fin n → Bool} {i : Fin n} :
    i ∈ treatedArmIndices T ↔ T i = true := by
  simp [treatedArmIndices]

/-- Membership in `controlArmIndices` holds iff `T i = false`. -/
@[simp] lemma mem_controlArmIndices_iff {n : ℕ} {T : Fin n → Bool} {i : Fin n} :
    i ∈ controlArmIndices T ↔ T i = false := by
  simp [controlArmIndices]

/-- The control and treated index sets partition `Fin n`, so $n_0 + n_1 = n$. -/
theorem card_controlArmIndices_add_card_treatedArmIndices {n : ℕ} (T : Fin n → Bool) :
    (controlArmIndices T).card + (treatedArmIndices T).card = n := by
  have hcomp : controlArmIndices T = (treatedArmIndices T)ᶜ := by
    ext i
    cases T i <;> simp
  rw [hcomp, Finset.card_compl_add_card, Fintype.card_fin]

/-- Conformalized quantile regression (CQR) nonconformity score
$S(x, y) = \max\{\hat{q}_{\mathrm{lo}}(x) - y,\, y - \hat{q}_{\mathrm{hi}}(x)\}$. -/
def cqrScore (qLo qHi : α → ℝ) (x : α) (y : ℝ) : ℝ :=
  max (qLo x - y) (y - qHi x)

/-- Definitional expansion of `cqrScore`. -/
lemma cqrScore_def (qLo qHi : α → ℝ) (x : α) (y : ℝ) :
    cqrScore qLo qHi x y = max (qLo x - y) (y - qHi x) := by rfl

/-- Characterization of `cqrScore qLo qHi x y ≤ η` as interval membership. -/
theorem cqrScore_le_iff_mem_Icc (qLo qHi : α → ℝ) (x : α) (y η : ℝ) :
    cqrScore qLo qHi x y ≤ η ↔ y ∈ Set.Icc (qLo x - η) (qHi x + η) := by
  simp only [cqrScore, max_le_iff, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- CCI inverse propensity weight $w^{\mathrm{CCI}}(x) = 1 / e(x)$. -/
noncomputable def cciWeight (e : α → ℝ) (x : α) : ℝ :=
  1 / e x

/-- Definitional expansion of `cciWeight`. -/
lemma cciWeight_def (e : α → ℝ) (x : α) : cciWeight e x = 1 / e x := by rfl

/-- Prediction interval $\Gamma_\eta(x) = [\hat{q}_{\mathrm{lo}}(x) - \eta,\,
\hat{q}_{\mathrm{hi}}(x) + \eta]$. -/
@[expose] def spcciInterval (qLo qHi : α → ℝ) (η : ℝ) (x : α) : Set ℝ :=
  Set.Icc (qLo x - η) (qHi x + η)

/-- Definitional expansion of `spcciInterval`. -/
lemma spcciInterval_def (qLo qHi : α → ℝ) (η : ℝ) (x : α) :
    spcciInterval qLo qHi η x = Set.Icc (qLo x - η) (qHi x + η) := by rfl

/-- Membership characterization for `spcciInterval`. -/
@[simp] lemma mem_spcciInterval_iff {qLo qHi : α → ℝ} {η : ℝ} {x : α} {y : ℝ} :
    y ∈ spcciInterval qLo qHi η x ↔ qLo x - η ≤ y ∧ y ≤ qHi x + η :=
  Set.mem_Icc

/-- `spcciInterval` is monotone in the widening parameter `η`. -/
theorem spcciInterval_mono (qLo qHi : α → ℝ) (x : α) {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) :
    spcciInterval qLo qHi η₁ x ⊆ spcciInterval qLo qHi η₂ x := by
  intro y hy
  rw [mem_spcciInterval_iff] at hy ⊢
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- CCI widening parameter $\eta^{\mathrm{CCI}}(x)$ defined by the weighted empirical quantile
of the CQR nonconformity scores over $\mathcal{D}_1$. -/
noncomputable def cciWidening {n₁ : ℕ} (X₁ : Fin n₁ → α) (Y₁ : Fin n₁ → ℝ)
    (qLo qHi e : α → ℝ) (αLevel : ℝ) (x : α) : ℝ :=
  let _ : DecidablePred (fun t : ℝ ↦
      (∑ i : Fin n₁,
        (if cqrScore qLo qHi (X₁ i) (Y₁ i) ≤ t then (1 : ℝ) else 0) * cciWeight e (X₁ i)) /
      ((∑ i : Fin n₁, cciWeight e (X₁ i)) + cciWeight e x) ≥ 1 - αLevel) :=
    Classical.decPred _
  sInf {t : ℝ |
    (∑ i : Fin n₁,
      (if cqrScore qLo qHi (X₁ i) (Y₁ i) ≤ t then (1 : ℝ) else 0) * cciWeight e (X₁ i)) /
    ((∑ i : Fin n₁, cciWeight e (X₁ i)) + cciWeight e x) ≥ 1 - αLevel}

/-- Definitional expansion of `cciWidening`. -/
lemma cciWidening_def {n₁ : ℕ} (X₁ : Fin n₁ → α) (Y₁ : Fin n₁ → ℝ)
    (qLo qHi e : α → ℝ) (αLevel : ℝ) (x : α) :
    cciWidening X₁ Y₁ qLo qHi e αLevel x =
      let _ : DecidablePred (fun t : ℝ ↦
          (∑ i : Fin n₁,
            (if cqrScore qLo qHi (X₁ i) (Y₁ i) ≤ t then (1 : ℝ) else 0) * cciWeight e (X₁ i)) /
          ((∑ i : Fin n₁, cciWeight e (X₁ i)) + cciWeight e x) ≥ 1 - αLevel) :=
        Classical.decPred _
      sInf {t : ℝ |
        (∑ i : Fin n₁,
          (if cqrScore qLo qHi (X₁ i) (Y₁ i) ≤ t then (1 : ℝ) else 0) * cciWeight e (X₁ i)) /
        ((∑ i : Fin n₁, cciWeight e (X₁ i)) + cciWeight e x) ≥ 1 - αLevel} := by rfl

/-- CCI prediction interval $\Gamma^{\mathrm{CCI}}(x)$ at test covariate `x`. -/
noncomputable def cciInterval {n₁ : ℕ} (X₁ : Fin n₁ → α) (Y₁ : Fin n₁ → ℝ)
    (qLo qHi e : α → ℝ) (αLevel : ℝ) (x : α) : Set ℝ :=
  spcciInterval qLo qHi (cciWidening X₁ Y₁ qLo qHi e αLevel x) x

/-- Definitional expansion of `cciInterval`. -/
lemma cciInterval_def {n₁ : ℕ} (X₁ : Fin n₁ → α) (Y₁ : Fin n₁ → ℝ)
    (qLo qHi e : α → ℝ) (αLevel : ℝ) (x : α) :
    cciInterval X₁ Y₁ qLo qHi e αLevel x =
      spcciInterval qLo qHi (cciWidening X₁ Y₁ qLo qHi e αLevel x) x := by rfl

end Baseline

/-! ### 2. Binary miscoverage loss and expected miscoverage probability -/

section MiscoverageLoss

variable {α Ω : Type*}

/-- Binary miscoverage loss $\ell_\eta(x, y) \in \{0, 1\}$, equal to $0$ when
$y \in [\hat{q}_{\mathrm{lo}}(x) - \eta, \hat{q}_{\mathrm{hi}}(x) + \eta]$ and $1$ otherwise. -/
noncomputable def miscoverageLoss (qLo qHi : α → ℝ) (η : ℝ) (x : α) (y : ℝ) : ℝ :=
  by classical exact if y ∈ spcciInterval qLo qHi η x then 0 else 1

/-- Definitional expansion of `miscoverageLoss`. -/
lemma miscoverageLoss_def (qLo qHi : α → ℝ) (η : ℝ) (x : α) (y : ℝ) :
    miscoverageLoss qLo qHi η x y =
      by classical exact if y ∈ spcciInterval qLo qHi η x then 0 else 1 := by rfl

/-- `miscoverageLoss` vanishes iff `y ∈ spcciInterval qLo qHi η x`. -/
@[simp] lemma miscoverageLoss_eq_zero_iff {qLo qHi : α → ℝ} {η : ℝ} {x : α} {y : ℝ} :
    miscoverageLoss qLo qHi η x y = 0 ↔ y ∈ spcciInterval qLo qHi η x := by
  classical
  simp only [miscoverageLoss, ite_eq_left_iff, one_ne_zero, imp_false, not_not]

/-- `miscoverageLoss` equals `1` iff `y ∉ spcciInterval qLo qHi η x`. -/
@[simp] lemma miscoverageLoss_eq_one_iff {qLo qHi : α → ℝ} {η : ℝ} {x : α} {y : ℝ} :
    miscoverageLoss qLo qHi η x y = 1 ↔ y ∉ spcciInterval qLo qHi η x := by
  classical
  simp only [miscoverageLoss, ite_eq_right_iff, zero_ne_one, imp_false]

/-- `miscoverageLoss` is always nonnegative. -/
lemma miscoverageLoss_nonneg (qLo qHi : α → ℝ) (η : ℝ) (x : α) (y : ℝ) :
    0 ≤ miscoverageLoss qLo qHi η x y := by
  classical
  simp only [miscoverageLoss]
  split_ifs <;> norm_num

/-- `miscoverageLoss` is always at most `1`. -/
lemma miscoverageLoss_le_one (qLo qHi : α → ℝ) (η : ℝ) (x : α) (y : ℝ) :
    miscoverageLoss qLo qHi η x y ≤ 1 := by
  classical
  simp only [miscoverageLoss]
  split_ifs <;> norm_num

/-- `miscoverageLoss` belongs to `[0, 1]`. -/
lemma miscoverageLoss_mem_Icc (qLo qHi : α → ℝ) (η : ℝ) (x : α) (y : ℝ) :
    miscoverageLoss qLo qHi η x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨miscoverageLoss_nonneg qLo qHi η x y, miscoverageLoss_le_one qLo qHi η x y⟩

/-- `miscoverageLoss` is antitone in the widening parameter `η`. -/
theorem miscoverageLoss_antitone (qLo qHi : α → ℝ) (x : α) (y : ℝ) :
    Antitone (fun η ↦ miscoverageLoss qLo qHi η x y) := by
  intro η₁ η₂ hη
  dsimp only
  by_cases h1 : y ∈ spcciInterval qLo qHi η₁ x
  · have h2 : y ∈ spcciInterval qLo qHi η₂ x := spcciInterval_mono qLo qHi x hη h1
    rw [miscoverageLoss_eq_zero_iff.mpr h1, miscoverageLoss_eq_zero_iff.mpr h2]
  · rw [miscoverageLoss_eq_one_iff.mpr h1]
    exact miscoverageLoss_le_one qLo qHi η₂ x y

/-- Indicator representation of `miscoverageLoss` on a sample space `Ω`. -/
theorem miscoverageLoss_eq_indicator (X : Ω → α) (Y : Ω → ℝ)
    (qLo qHi : α → ℝ) (η : ℝ) :
    (fun ω ↦ miscoverageLoss qLo qHi η (X ω) (Y ω)) =
      {ω | Y ω ∉ spcciInterval qLo qHi η (X ω)}.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases h : Y ω ∈ spcciInterval qLo qHi η (X ω)
  · rw [miscoverageLoss_eq_zero_iff.mpr h, Set.indicator_of_notMem (not_not.mpr h)]
  · rw [miscoverageLoss_eq_one_iff.mpr h, Set.indicator_of_mem h]

/-- Joint measurability of `(x, y) ↦ miscoverageLoss qLo qHi η x y` when `qLo` and `qHi` are
measurable. -/
theorem measurable_miscoverageLoss [MeasurableSpace α] {qLo qHi : α → ℝ}
    (hqLo : Measurable qLo) (hqHi : Measurable qHi) (η : ℝ) :
    Measurable (fun p : α × ℝ ↦ miscoverageLoss qLo qHi η p.1 p.2) := by
  classical
  have hs : MeasurableSet {p : α × ℝ | p.2 ∈ spcciInterval qLo qHi η p.1} := by
    simp only [mem_spcciInterval_iff]
    exact (measurableSet_le (hqLo.comp measurable_fst |>.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (hqHi.comp measurable_fst |>.add measurable_const))
  exact Measurable.ite hs measurable_const measurable_const

/-- Pointwise right-continuity of `η ↦ miscoverageLoss qLo qHi η x y` along decreasing sequences. -/
theorem tendsto_miscoverageLoss_of_antitone (qLo qHi : α → ℝ) (x : α) (y : ℝ)
    {u : ℕ → ℝ} {η : ℝ} (hu_anti : Antitone u) (hu_lim : Tendsto u atTop (𝓝 η)) :
    Tendsto (fun k ↦ miscoverageLoss qLo qHi (u k) x y) atTop
      (𝓝 (miscoverageLoss qLo qHi η x y)) := by
  by_cases hmem : y ∈ spcciInterval qLo qHi η x
  · have heq : ∀ k, miscoverageLoss qLo qHi (u k) x y = 0 := fun k ↦
      miscoverageLoss_eq_zero_iff.mpr
        (spcciInterval_mono qLo qHi x (hu_anti.le_of_tendsto hu_lim k) hmem)
    simp [heq, miscoverageLoss_eq_zero_iff.mpr hmem]
  · rw [mem_spcciInterval_iff, not_and_or, not_le, not_le] at hmem
    have hev : ∀ᶠ k in atTop, y ∉ spcciInterval qLo qHi (u k) x := by
      rcases hmem with hlt | hgt
      · have hlt' : qLo x - η > y := hlt
        filter_upwards [(tendsto_const_nhds.sub hu_lim).eventually (lt_mem_nhds hlt')] with k hk
        rw [mem_spcciInterval_iff, not_and_or]
        exact Or.inl (not_le.mpr hk)
      · filter_upwards [(hu_lim.const_add (qHi x)).eventually (gt_mem_nhds hgt)] with k hk
        rw [mem_spcciInterval_iff, not_and_or]
        exact Or.inr (not_le.mpr hk)
    have hev0 : ∀ᶠ k in atTop,
        miscoverageLoss qLo qHi (u k) x y = miscoverageLoss qLo qHi η x y := by
      filter_upwards [hev] with k hk
      rw [miscoverageLoss_eq_one_iff.mpr hk,
        miscoverageLoss_eq_one_iff.mpr (by
          rw [mem_spcciInterval_iff, not_and_or, not_le, not_le]; exact hmem)]
    exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)

/-- Expected miscoverage probability $L_\eta = \mathbb{E}[\ell_\eta(X, Y(1))]
= \Pr(Y(1) \notin \Gamma_\eta(X))$. -/
noncomputable def expectedMiscoverageLoss [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y₁ : Ω → ℝ) (qLo qHi : α → ℝ) (η : ℝ) : ℝ :=
  ∫ ω, miscoverageLoss qLo qHi η (X ω) (Y₁ ω) ∂μ

/-- Definitional expansion of `expectedMiscoverageLoss`. -/
lemma expectedMiscoverageLoss_def [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y₁ : Ω → ℝ) (qLo qHi : α → ℝ) (η : ℝ) :
    expectedMiscoverageLoss μ X Y₁ qLo qHi η =
      ∫ ω, miscoverageLoss qLo qHi η (X ω) (Y₁ ω) ∂μ := by rfl

/-- `expectedMiscoverageLoss` equals the real measure of the miscoverage event
`{ω | Y₁ ω ∉ spcciInterval qLo qHi η (X ω)}`. -/
theorem expectedMiscoverageLoss_eq_measureReal [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ} {η : ℝ}
    (hm : MeasurableSet {ω | Y₁ ω ∉ spcciInterval qLo qHi η (X ω)}) :
    expectedMiscoverageLoss μ X Y₁ qLo qHi η =
      μ.real {ω | Y₁ ω ∉ spcciInterval qLo qHi η (X ω)} := by
  rw [expectedMiscoverageLoss_def, miscoverageLoss_eq_indicator]
  exact integral_indicator_one hm

/-- On a probability space, `expectedMiscoverageLoss ≤ αLevel` is equivalent to marginal coverage
`1 - αLevel ≤ μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi η (X ω)}`. -/
theorem expectedMiscoverageLoss_le_iff_coverage [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ} {η αLevel : ℝ}
    (hm : MeasurableSet {ω | Y₁ ω ∈ spcciInterval qLo qHi η (X ω)}) :
    expectedMiscoverageLoss μ X Y₁ qLo qHi η ≤ αLevel ↔
      1 - αLevel ≤ μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi η (X ω)} := by
  have hcompl : {ω | Y₁ ω ∉ spcciInterval qLo qHi η (X ω)} =
      {ω | Y₁ ω ∈ spcciInterval qLo qHi η (X ω)}ᶜ := by rfl
  rw [expectedMiscoverageLoss_eq_measureReal hm.compl, hcompl, measureReal_compl hm, probReal_univ]
  constructor <;> intro h <;> linarith

/-- `expectedMiscoverageLoss` is antitone in `η`. -/
theorem expectedMiscoverageLoss_antitone [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ}
    (hint : ∀ η, Integrable (fun ω ↦ miscoverageLoss qLo qHi η (X ω) (Y₁ ω)) μ) :
    Antitone (expectedMiscoverageLoss μ X Y₁ qLo qHi) := by
  intro η₁ η₂ hη
  exact integral_mono (hint η₂) (hint η₁) fun ω ↦
    miscoverageLoss_antitone qLo qHi (X ω) (Y₁ ω) hη

/-- Right-continuity of `η ↦ expectedMiscoverageLoss μ X Y₁ qLo qHi η` along decreasing
sequences via dominated convergence. -/
theorem tendsto_expectedMiscoverageLoss_of_antitone [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ}
    (hmeas : ∀ η, AEStronglyMeasurable (fun ω ↦ miscoverageLoss qLo qHi η (X ω) (Y₁ ω)) μ)
    {u : ℕ → ℝ} {η : ℝ} (hu_anti : Antitone u) (hu_lim : Tendsto u atTop (𝓝 η)) :
    Tendsto (fun k ↦ expectedMiscoverageLoss μ X Y₁ qLo qHi (u k)) atTop
      (𝓝 (expectedMiscoverageLoss μ X Y₁ qLo qHi η)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ hmeas (u k)) (integrable_const 1)
    (fun k ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (miscoverageLoss_nonneg _ _ _ _ _)]
      exact miscoverageLoss_le_one _ _ _ _ _)
    (Eventually.of_forall fun ω ↦
      tendsto_miscoverageLoss_of_antitone qLo qHi (X ω) (Y₁ ω) hu_anti hu_lim)

end MiscoverageLoss

/-! ### 3. SP-CCI grouping, importance weights, debiased estimator, and Hoeffding UCB -/

section SpcciEstimator

variable {α : Type*}

/-- Group size $r = \lfloor n_0 / n_1 \rfloor$ partitioning $\tilde{\mathcal{D}}_1$ into
$n_1$ disjoint groups of $r$ synthetic examples each. -/
@[expose] def groupSize (n₀ n₁ : ℕ) : ℕ :=
  n₀ / n₁

/-- Definitional expansion of `groupSize`. -/
lemma groupSize_def (n₀ n₁ : ℕ) : groupSize n₀ n₁ = n₀ / n₁ := by rfl

/-- When $0 < n_1$ and $n_1 \le n_0$, the group size $r = \lfloor n_0 / n_1 \rfloor$ is
positive. -/
theorem groupSize_pos {n₀ n₁ : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀) :
    0 < groupSize n₀ n₁ :=
  Nat.div_pos hle hn₁

/-- Index in `Fin n₀` of the `k`-th synthetic sample (`k : Fin r`) in group `i : Fin n₁`
when `r = groupSize n₀ n₁`. -/
@[expose] def groupMember {n₀ n₁ r : ℕ}
    (hr : r = groupSize n₀ n₁) (i : Fin n₁) (k : Fin r) : Fin n₀ :=
  ⟨r * i.1 + k.1, by
    have hmul : r * n₁ ≤ n₀ := hr ▸ Nat.div_mul_le_self n₀ n₁
    have hlt1 : r * i.1 + k.1 < r * (i.1 + 1) := by
      rw [Nat.mul_add, mul_one]
      exact Nat.add_lt_add_left k.2 (r * i.1)
    have hlt2 : r * (i.1 + 1) ≤ r * n₁ := Nat.mul_le_mul_left r (Nat.succ_le_of_lt i.2)
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt1 hlt2) hmul⟩

/-- Distinct `(i, k)` pairs map to distinct synthetic indices in `Fin n₀` (disjointness of
the $n_1$ groups $\tilde{\mathcal{D}}_{1,i}$). -/
theorem groupMember_injective {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁) :
    Function.Injective (fun p : Fin n₁ × Fin r ↦ groupMember hr p.1 p.2) := by
  rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
  have hval : r * i₁.1 + k₁.1 = r * i₂.1 + k₂.1 := congrArg Fin.val h
  have hi : i₁ = i₂ := by
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : r * (i₁.1 + 1) ≤ r * i₂.1 := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_add, mul_one] at this
      omega
    · have : r * (i₂.1 + 1) ≤ r * i₁.1 := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_add, mul_one] at this
      omega
  subst hi
  have hk : k₁ = k₂ := by
    ext
    omega
  exact Prod.ext rfl hk

/-- Treated-arm importance weight $w(x) = P_T(1) / e(x)$. -/
@[expose] noncomputable def treatedWeight (p₁ : ℝ) (e : α → ℝ) (x : α) : ℝ :=
  p₁ / e x

/-- Definitional expansion of `treatedWeight`. -/
lemma treatedWeight_def (p₁ : ℝ) (e : α → ℝ) (x : α) : treatedWeight p₁ e x = p₁ / e x := by rfl

/-- Control-arm importance weight $\tilde{w}(x) = P_T(0) / (1 - e(x))$. -/
@[expose] noncomputable def controlWeight (p₀ : ℝ) (e : α → ℝ) (x : α) : ℝ :=
  p₀ / (1 - e x)

/-- Definitional expansion of `controlWeight`. -/
lemma controlWeight_def (p₀ : ℝ) (e : α → ℝ) (x : α) :
    controlWeight p₀ e x = p₀ / (1 - e x) := by rfl

/-- Fundamental weight identity $e(x) w(x) + (1 - e(x)) \tilde{w}(x) = p_1 + p_0$. -/
theorem mul_treatedWeight_add_mul_controlWeight {p₁ p₀ : ℝ} {e : α → ℝ} {x : α}
    (he₀ : e x ≠ 0) (he₁ : 1 - e x ≠ 0) :
    e x * treatedWeight p₁ e x + (1 - e x) * controlWeight p₀ e x = p₁ + p₀ := by
  rw [treatedWeight_def, controlWeight_def, mul_div_cancel₀ _ he₀, mul_div_cancel₀ _ he₁]

/-- Per-group debiased miscoverage estimate $\hat{\ell}_{i,\eta}$ combining the $i$-th
synthetic group average with the $i$-th real treated correction term. -/
@[expose] noncomputable def groupDebiasedLoss {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (η : ℝ) (i : Fin n₁) : ℝ :=
  ((r : ℝ)⁻¹ * ∑ k : Fin r,
      w₀ (groupMember hr i k) *
        miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))) -
    w₁ i * (miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) - miscoverageLoss qLo qHi η (X₁ i) (Y₁ i))

/-- Definitional expansion of `groupDebiasedLoss`. -/
lemma groupDebiasedLoss_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (η : ℝ) (i : Fin n₁) :
    groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i =
      ((r : ℝ)⁻¹ * ∑ k : Fin r,
          w₀ (groupMember hr i k) *
            miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))) -
        w₁ i * (miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
          miscoverageLoss qLo qHi η (X₁ i) (Y₁ i)) := by rfl

/-- Debiased empirical miscoverage estimator
$\hat{L}_\eta = \frac{1}{n_1} \sum_{i=1}^{n_1} \hat{\ell}_{i,\eta}$. -/
@[expose] noncomputable def debiasedLossEst {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (η : ℝ) : ℝ :=
  (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i

/-- Definitional expansion of `debiasedLossEst`. -/
lemma debiasedLossEst_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (η : ℝ) :
    debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η =
      (n₁ : ℝ)⁻¹ *
        ∑ i : Fin n₁, groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i := by rfl

/-- Hoeffding range constant $C = 2 / e_{\min} + 1 / (1 - e_{\max})$ bounding the width
of the almost-sure support interval of $\hat{\ell}_{i,\eta}$. -/
noncomputable def hoeffdingRangeConst (eMin eMax : ℝ) : ℝ :=
  2 / eMin + 1 / (1 - eMax)

/-- Definitional expansion of `hoeffdingRangeConst`. -/
lemma hoeffdingRangeConst_def (eMin eMax : ℝ) :
    hoeffdingRangeConst eMin eMax = 2 / eMin + 1 / (1 - eMax) := by rfl

/-- `hoeffdingRangeConst` is strictly positive whenever `0 < eMin` and `eMax < 1`. -/
theorem hoeffdingRangeConst_pos {eMin eMax : ℝ} (hMin : 0 < eMin) (hMax : eMax < 1) :
    0 < hoeffdingRangeConst eMin eMax := by
  rw [hoeffdingRangeConst_def]
  have h1 : 0 < 2 / eMin := div_pos zero_lt_two hMin
  have h2 : 0 < 1 / (1 - eMax) := div_pos zero_lt_one (sub_pos.mpr hMax)
  linarith

/-- Hoeffding confidence radius $C \sqrt{\frac{1}{2 n_1} \log(1 / \delta)}$. -/
noncomputable def hoeffdingRadius (C : ℝ) (n₁ : ℕ) (δ : ℝ) : ℝ :=
  C * Real.sqrt ((1 / (2 * (n₁ : ℝ))) * Real.log (1 / δ))

/-- Definitional expansion of `hoeffdingRadius`. -/
lemma hoeffdingRadius_def (C : ℝ) (n₁ : ℕ) (δ : ℝ) :
    hoeffdingRadius C n₁ δ = C * Real.sqrt ((1 / (2 * (n₁ : ℝ))) * Real.log (1 / δ)) := by rfl

/-- Upper confidence bound $\hat{L}^+_\eta = \hat{L}_\eta + C \sqrt{\frac{1}{2 n_1} \log(1/\delta)}$
on the expected miscoverage probability $L_\eta$. -/
@[expose] noncomputable def debiasedLossUCB {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (C δ η : ℝ) : ℝ :=
  debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η + hoeffdingRadius C n₁ δ

/-- Definitional expansion of `debiasedLossUCB`. -/
lemma debiasedLossUCB_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (C δ η : ℝ) :
    debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η =
      debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η + hoeffdingRadius C n₁ δ := by rfl

/-- Raw SP-CCI widening parameter $\inf\{\eta \ge 0 : \hat{L}^+_\eta \le \alpha\}$ as written in
Section 4.2, Eq. (19) of `arXiv:2509.04112v3` (without the upward-closed quantifier
$\forall \eta' \ge \eta$). -/
@[expose] noncomputable def spcciWideningRaw {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (C δ αLevel : ℝ) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧ debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η ≤ αLevel}

/-- Upward-closed RCPS widening parameter
$\hat{\eta} = \inf\{\eta \ge 0 : \forall \eta' \ge \eta,\, \hat{L}^+_{\eta'} \le \alpha\}$. -/
@[expose] noncomputable def spcciWidening {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (C δ αLevel : ℝ) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧
    ∀ η' ≥ η, debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η' ≤ αLevel}

/-- Definitional expansion of `spcciWidening`. -/
lemma spcciWidening_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (C δ αLevel : ℝ) :
    spcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel =
      sInf {η : ℝ | 0 ≤ η ∧
        ∀ η' ≥ η, debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η' ≤ αLevel} := by rfl

/-- Approximate-weight debiased miscoverage estimator $\tilde{L}_\eta$ computed using estimated
importance weights $\hat{w}_i$ and $\hat{\tilde{w}}_j$. -/
@[expose] noncomputable def approxDebiasedLossEst {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (wHat₁ : Fin n₁ → ℝ) (wHat₀ : Fin n₀ → ℝ) (η : ℝ) : ℝ :=
  debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η

/-- Definitional expansion of `approxDebiasedLossEst`. -/
lemma approxDebiasedLossEst_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (wHat₁ : Fin n₁ → ℝ) (wHat₀ : Fin n₀ → ℝ) (η : ℝ) :
    approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η =
      debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η := by rfl

/-- Raw approximate-weight widening parameter as printed in Proposition 4.2, Eq. (22) of
`arXiv:2509.04112v3` (omitting the Hoeffding range factor $C$ and upward-closed monotonicity). -/
@[expose] noncomputable def approxSpcciWideningRaw {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (wHat₁ : Fin n₁ → ℝ) (wHat₀ : Fin n₀ → ℝ)
    (eps₁ eps₀ δ αLevel : ℝ) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧
    approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η +
      eps₁ + eps₀ + hoeffdingRadius 1 n₁ δ ≤ αLevel}

/-- Calibrated approximate-weight widening parameter incorporating both the Hoeffding range
factor $C$ and the upward-closed RCPS condition $\forall \eta' \ge \eta$. -/
@[expose] noncomputable def approxSpcciWidening {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (wHat₁ : Fin n₁ → ℝ) (wHat₀ : Fin n₀ → ℝ)
    (eps₁ eps₀ C δ αLevel : ℝ) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
    approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η' +
      eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel}

/-- Definitional expansion of `approxSpcciWidening`. -/
lemma approxSpcciWidening_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (wHat₁ : Fin n₁ → ℝ) (wHat₀ : Fin n₀ → ℝ)
    (eps₁ eps₀ C δ αLevel : ℝ) :
    approxSpcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ eps₁ eps₀ C δ αLevel =
      sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
        approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η' +
          eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel} := by rfl

end SpcciEstimator

/-! ### 4. SP-CCI++, GESPI aggregation, and counterfactual policy regret -/

section SpcciPPAndBenchmarks

variable {α : Type*}

/-- Weighted per-group debiased miscoverage loss $\hat{\ell}_{i,\eta}(\lambda)$ for
$\lambda \in [0, 1]$ (Appendix E, Eq. (29) of `arXiv:2509.04112v3`). -/
@[expose] noncomputable def weightedGroupDebiasedLoss {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (lam η : ℝ) (i : Fin n₁) : ℝ :=
  ((r : ℝ)⁻¹ * ∑ k : Fin r,
      lam * w₀ (groupMember hr i k) *
        miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))) -
    w₁ i * (lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
      miscoverageLoss qLo qHi η (X₁ i) (Y₁ i))

/-- Weighted debiased miscoverage estimator
$\hat{L}_\eta(\lambda) = \frac{1}{n_1} \sum_{i=1}^{n_1} \hat{\ell}_{i,\eta}(\lambda)$. -/
@[expose] noncomputable def weightedDebiasedLossEst {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (lam η : ℝ) : ℝ :=
  (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁,
    weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η i

/-- At `lam = 0`, `weightedGroupDebiasedLoss` reduces to the real-data-only weighted loss
`w₁ i * miscoverageLoss qLo qHi η (X₁ i) (Y₁ i)`. -/
@[simp] theorem weightedGroupDebiasedLoss_zero {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (η : ℝ) (i : Fin n₁) :
    weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 0 η i =
      w₁ i * miscoverageLoss qLo qHi η (X₁ i) (Y₁ i) := by
  simp [weightedGroupDebiasedLoss]

/-- At `lam = 1`, `weightedGroupDebiasedLoss` recovers `groupDebiasedLoss`. -/
@[simp] theorem weightedGroupDebiasedLoss_one {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (η : ℝ) (i : Fin n₁) :
    weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 1 η i =
      groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i := by
  simp [weightedGroupDebiasedLoss, groupDebiasedLoss]

/-- At `lam = 1`, `weightedDebiasedLossEst` recovers `debiasedLossEst`. -/
@[simp] theorem weightedDebiasedLossEst_one {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (η : ℝ) :
    weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 1 η =
      debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η := by
  simp [weightedDebiasedLossEst, debiasedLossEst]

/-- When `w₁ i ≥ 0` for all `i`, the real-data-only estimator `weightedDebiasedLossEst ... 0`
is antitone in `η`. -/
theorem weightedDebiasedLossEst_zero_antitone {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) {w₁ : Fin n₁ → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (w₀ : Fin n₀ → ℝ) :
    Antitone (weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ 0) := by
  intro η₁ η₂ hη
  simp only [weightedDebiasedLossEst, weightedGroupDebiasedLoss_zero]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (miscoverageLoss_antitone qLo qHi (X₁ i) (Y₁ i) hη) (hw₁ i)

/-- Canonical exponential e-process $E^\lambda_k(\eta)$ for testing $H_{0,\eta} : L_\eta \ge \alpha$
with range scale $C > 0$ and sequential step index $t$ (Appendix E, Eq. (30) of
`arXiv:2509.04112v3`). -/
noncomputable def spcciExpProcess {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (C δ αLevel lam η : ℝ) (k : ℕ) : ℝ :=
  Real.exp (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) *
    (∑ t ∈ Finset.range k,
      if ht : t < n₁ then
        αLevel - weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η ⟨t, ht⟩
      else 0) -
    (Real.log (1 / δ) / (n₁ : ℝ)) * (k : ℝ))

/-- Definitional expansion of `spcciExpProcess`. -/
lemma spcciExpProcess_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (C δ αLevel lam η : ℝ) (k : ℕ) :
    spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η k =
      Real.exp (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) *
        (∑ t ∈ Finset.range k,
          if ht : t < n₁ then
            αLevel - weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η ⟨t, ht⟩
          else 0) -
        (Real.log (1 / δ) / (n₁ : ℝ)) * (k : ℝ)) := by rfl

/-- Every coordinate of `spcciExpProcess` is strictly positive. -/
theorem spcciExpProcess_pos {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (C δ αLevel lam η : ℝ) (k : ℕ) :
    0 < spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η k :=
  Real.exp_pos _

/-- At horizon `k = n₁` (for `n₁ ≠ 0`), `spcciExpProcess` expresses directly in terms of
the empirical weighted estimator `weightedDebiasedLossEst`. -/
theorem spcciExpProcess_horizon {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁) (hn₁ : n₁ ≠ 0)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (C δ αLevel lam η : ℝ) :
    spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η n₁ =
      Real.exp (Real.sqrt (8 * Real.log (1 / δ) / ((n₁ : ℝ) * C ^ 2)) * (n₁ : ℝ) *
        (αLevel - weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η) -
        Real.log (1 / δ)) := by
  have hn₁_real : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁
  rw [spcciExpProcess_def, weightedDebiasedLossEst]
  have hsum : (∑ t ∈ Finset.range n₁,
      if ht : t < n₁ then
        αLevel - weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η ⟨t, ht⟩
      else 0) =
      (n₁ : ℝ) * αLevel - ∑ i : Fin n₁,
        weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [Finset.sum_sub_distrib]
  rw [hsum, div_mul_cancel₀ _ hn₁_real]
  congr 1
  field_simp [hn₁_real]

/-- Prior-weighted mixture e-process
$E_k(\eta) = \sum_{\lambda \in \Lambda} p(\lambda) E^\lambda_k(\eta)$ over a finite grid
$\Lambda \subset [0, 1]$ (Appendix E, preceding Eq. (31) of `arXiv:2509.04112v3`). -/
@[expose] noncomputable def spcciMixtureProcess {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (Λ : Finset ℝ) (prior : ℝ → ℝ) (C δ αLevel η : ℝ) (k : ℕ) : ℝ :=
  ∑ lam ∈ Λ, prior lam * spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η k

/-- Definitional expansion of `spcciMixtureProcess`. -/
lemma spcciMixtureProcess_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (Λ : Finset ℝ) (prior : ℝ → ℝ) (C δ αLevel η : ℝ) (k : ℕ) :
    spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ Λ prior C δ αLevel η k =
      ∑ lam ∈ Λ,
        prior lam * spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η k := by
  rfl

/-- SP-CCI++ widening parameter
$\hat{\eta}^{++} = \inf\{\eta \ge 0 : \forall \eta' \ge \eta,\, E_{n_1}(\eta') \ge 1 / \delta\}$
(Appendix E, Eq. (31) of `arXiv:2509.04112v3`). -/
@[expose] noncomputable def spcciPPWidening {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (Λ : Finset ℝ) (prior : ℝ → ℝ) (C δ αLevel : ℝ) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
    1 / δ ≤ spcciMixtureProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ Λ prior C δ αLevel η' n₁}

/-- Single-component widening parameter $\hat{\eta}(\lambda)$ using only component $\lambda$
(at $\lambda = 0$, this gives the real-data-only baseline $\hat{\eta}(0)$ in Theorem E.1). -/
@[expose] noncomputable def spcciSingleWidening {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (C δ αLevel lam : ℝ) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
    1 / δ ≤ spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁}

/-- Definitional expansion of `spcciSingleWidening`. -/
lemma spcciSingleWidening_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)
    (C δ αLevel lam : ℝ) :
    spcciSingleWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam =
      sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
        1 / δ ≤
          spcciExpProcess hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel lam η' n₁} := by
  rfl

/-- GESPI interval aggregation widening parameter $\hat{\eta}^{\mathrm{GESPI}} =
\max(\eta_1, \eta_2, \eta_3)$ corresponding to intersecting the three conformal intervals
in Appendix M of `arXiv:2509.04112v3`. -/
@[expose] def gespiWidening (η₁ η₂ η₃ : ℝ) : ℝ :=
  max η₁ (max η₂ η₃)

/-- Each of the three component intervals `spcciInterval qLo qHi η_k x` (`k = 1, 2, 3`) is
contained in `spcciInterval qLo qHi (gespiWidening η₁ η₂ η₃) x`. -/
theorem spcciInterval_subset_gespiWidening (qLo qHi : α → ℝ) (η₁ η₂ η₃ : ℝ) (x : α) :
    spcciInterval qLo qHi η₁ x ∪ (spcciInterval qLo qHi η₂ x ∪ spcciInterval qLo qHi η₃ x) ⊆
      spcciInterval qLo qHi (gespiWidening η₁ η₂ η₃) x := by
  have hm1 : η₁ ≤ gespiWidening η₁ η₂ η₃ := le_max_left _ _
  have hm2 : η₂ ≤ gespiWidening η₁ η₂ η₃ := (le_max_left _ _).trans (le_max_right _ _)
  have hm3 : η₃ ≤ gespiWidening η₁ η₂ η₃ := (le_max_right _ _).trans (le_max_right _ _)
  rintro y (hy | hy | hy)
  · exact spcciInterval_mono qLo qHi x hm1 hy
  · exact spcciInterval_mono qLo qHi x hm2 hy
  · exact spcciInterval_mono qLo qHi x hm3 hy

/-- Counterfactual policy regret $\ell(\pi; y_0, y_1) = y_{1 - \pi(x)} - y_{\pi(x)}$ from
Appendix N, Eq. (34) of `arXiv:2509.04112v3`. -/
def counterfactualRegret (π : α → Bool) (y₀ y₁ : ℝ) (x : α) : ℝ :=
  if π x then y₀ - y₁ else y₁ - y₀

/-- Definitional expansion of `counterfactualRegret`. -/
lemma counterfactualRegret_def (π : α → Bool) (y₀ y₁ : ℝ) (x : α) :
    counterfactualRegret π y₀ y₁ x = if π x then y₀ - y₁ else y₁ - y₀ := by rfl

end SpcciPPAndBenchmarks

end

end Papers.arxiv_2509_04112
