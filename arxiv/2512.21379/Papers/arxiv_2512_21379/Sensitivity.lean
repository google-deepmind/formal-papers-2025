module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Knaeble, Qinyun Lin, Erich
   Kummerfeld, Kenneth A. Frank, "Sensitivity Analysis of the Consistency Assumption",
   arXiv:2512.21379 (v1), https://arxiv.org/abs/2512.21379. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2512_21379.Model

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Two-Staged Sensitivity Analysis for Background and Version Confounding (`arXiv:2512.21379v1`)

This module formalizes Section 3 ("Mathematical methods") of Brian Knaeble, Qinyun Lin, Erich
Kummerfeld, and Kenneth A. Frank, *"Sensitivity Analysis of the Consistency Assumption"*
(`arXiv:2512.21379v1`).

  - Section 3.1 (`probs`): `UnitCube3`, `cubePrognosis`, `ContingencyData`,
    `IsBackgroundLPFeasible`, `lpObjective`.
  - Section 3.1 (`psibound`): `lpMinBound`, `lpMaxBound`, `lpMinBound_le_lpObjective`,
    `lpObjective_le_lpMaxBound`, `nonCausalEstimand_mem_bounds`,
    `lpObjective_eq_riskDiff_of_f_eq_zero`, `lpBounds_eq_riskDiff_of_f_eq_zero`.
  - Section 3.2 (`senspar2`, `maininterval`): `IndividualTrial.versionBias`,
    `PopulationStudy.versionBias`, `PopulationStudy.causalEstimand_eq_nonCausal_sub_versionBias`,
    `PopulationStudy.causalEstimand_mem_shifted_bounds` (repaired `≤`),
    `PopulationStudy.causalEstimand_mem_strict_shifted_bounds`,
    `PopulationStudy.cornfield_versionBias_lower`, `PopulationStudy.cornfield_versionBias_upper`.
  - Section 3.2 (`AA`–`DD`, `AAA`, `BBB`): `IntermediateIso.condPotPrognosis`,
    `IntermediateIso.intvPrognosis_eq_cond_law_of_total`, `IntermediateIso.inconsistencyBias`,
    `IntermediateIso.versionEffectBias`, `IntermediateIso.versionBias_eq_add_decomposition`,
    `IntermediateIso.versionEffectBias_pos_of_asymmetry`,
    `IntermediateIso.condPotPrognosis_eq_intvPrognosis_of_isInterventionalVersionUnconfounded`,
    `IntermediateIso.versionBias_eq_zero_of_isInterventionalVersionUnconfounded_of_isConsistent`.

## Source correspondence

Source: `Short.tex` (`arXiv:2512.21379v1`).

- Section 3.1, lines 311–337, Eq. (13) (`Short.tex:319–337`): `UnitCube3`, `cubePrognosis`,
  `ContingencyData`, `IsBackgroundLPFeasible`, `lpObjective`.
- Section 3.1, lines 345–347, Eq. (14) (`Short.tex:345`): `lpMinBound`, `lpMaxBound`,
  `lpMinBound_le_lpObjective`, `lpObjective_le_lpMaxBound`,
  `nonCausalEstimand_mem_bounds`, `lpObjective_eq_riskDiff_of_f_eq_zero`,
  `lpBounds_eq_riskDiff_of_f_eq_zero`.
- Section 3.2, lines 348–360, Eq. (16) (`Short.tex:356–359`):
  `IndividualTrial.versionBias`, `PopulationStudy.versionBias`,
  `PopulationStudy.causalEstimand_eq_nonCausal_sub_versionBias`,
  `PopulationStudy.causalEstimand_mem_shifted_bounds`,
  `PopulationStudy.cornfield_versionBias_lower`, `PopulationStudy.cornfield_versionBias_upper`.
- Section 3.2, lines 366–410, Eqs. (17a)–(17d) (`Short.tex:374–377`), Eq. (18)
  (`Short.tex:400`), Eq. (19) (`Short.tex:405`):
  `IntermediateIso.condPotPrognosis`, `IntermediateIso.intvPrognosis_eq_cond_law_of_total`,
  `IntermediateIso.inconsistencyBias`, `IntermediateIso.versionEffectBias`,
  `IntermediateIso.versionBias_eq_add_decomposition`,
  `IntermediateIso.versionEffectBias_pos_of_asymmetry`.

## Formalization Notes

- `Short.tex:358`: the source prints strict inequalities
  $L - K < \tau < U - K$, which fail at equality points $L = \psi$ or $\psi = U$ (including the
  randomized-trial case $f = 0$ where $L = \psi = U$ in line 347); formalized here with non-strict
  $L - K \le \tau \le U - K$, with a counterexample in `Applications.lean`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_21379

/-! ### 1. Open Unit 3-Cube and Contingency Table Data (Section 3.1) -/

/-- Open unit 3-cube $C = \{(\pi, r_0, r_1) \in \mathbb{R}^3 : 0 < \pi, r_0, r_1 < 1\}$
(Section 3.1, line 311). -/
abbrev UnitCube3 : Type :=
  { p : ℝ × ℝ × ℝ // 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.1 ∧ p.2.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 < 1 }

namespace UnitCube3

/-- Propensity coordinate $\pi$ on `UnitCube3`. -/
@[expose] def pi (p : UnitCube3) : ℝ := p.1.1

/-- Control conditional prognosis coordinate $r_0$ on `UnitCube3`. -/
@[expose] def r0 (p : UnitCube3) : ℝ := p.1.2.1

/-- Active conditional prognosis coordinate $r_1$ on `UnitCube3`. -/
@[expose] def r1 (p : UnitCube3) : ℝ := p.1.2.2

/-- Overall expected prognosis $r := \pi r_1 + (1 - \pi) r_0$ (Section 3.1, line 314). -/
@[expose] def cubePrognosis (p : UnitCube3) : ℝ :=
  p.pi * p.r1 + (1 - p.pi) * p.r0

theorem cubePrognosis_def (p : UnitCube3) :
    p.cubePrognosis = p.pi * p.r1 + (1 - p.pi) * p.r0 := rfl

/-- Constructor for points in `UnitCube3`. -/
@[expose] def mk (π r₀ r₁ : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1)
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) : UnitCube3 :=
  ⟨(π, r₀, r₁), hπ0, hπ1, hr₀0, hr₀1, hr₁0, hr₁1⟩

@[simp]
theorem pi_mk (π r₀ r₁ : ℝ) (hπ0 hπ1 hr₀0 hr₀1 hr₁0 hr₁1) :
    (mk π r₀ r₁ hπ0 hπ1 hr₀0 hr₀1 hr₁0 hr₁1).pi = π := rfl

@[simp]
theorem r0_mk (π r₀ r₁ : ℝ) (hπ0 hπ1 hr₀0 hr₀1 hr₁0 hr₁1) :
    (mk π r₀ r₁ hπ0 hπ1 hr₀0 hr₀1 hr₁0 hr₁1).r0 = r₀ := rfl

@[simp]
theorem r1_mk (π r₀ r₁ : ℝ) (hπ0 hπ1 hr₀0 hr₀1 hr₁0 hr₁1) :
    (mk π r₀ r₁ hπ0 hπ1 hr₀0 hr₀1 hr₁0 hr₁1).r1 = r₁ := rfl

theorem pi_pos (p : UnitCube3) : 0 < p.pi := p.2.1

theorem pi_lt_one (p : UnitCube3) : p.pi < 1 := p.2.2.1

theorem r0_pos (p : UnitCube3) : 0 < p.r0 := p.2.2.2.1

theorem r0_lt_one (p : UnitCube3) : p.r0 < 1 := p.2.2.2.2.1

theorem r1_pos (p : UnitCube3) : 0 < p.r1 := p.2.2.2.2.2.1

theorem r1_lt_one (p : UnitCube3) : p.r1 < 1 := p.2.2.2.2.2.2

theorem cubePrognosis_pos (p : UnitCube3) : 0 < p.cubePrognosis := by
  have h1 : 0 < p.pi * p.r1 := mul_pos p.pi_pos p.r1_pos
  have h2 : 0 < (1 - p.pi) * p.r0 := mul_pos (sub_pos.mpr p.pi_lt_one) p.r0_pos
  unfold cubePrognosis
  linarith

theorem cubePrognosis_lt_one (p : UnitCube3) : p.cubePrognosis < 1 := by
  have h1 : p.pi * p.r1 < p.pi * 1 := mul_lt_mul_of_pos_left p.r1_lt_one p.pi_pos
  have h2 : (1 - p.pi) * p.r0 < (1 - p.pi) * 1 :=
    mul_lt_mul_of_pos_left p.r0_lt_one (sub_pos.mpr p.pi_lt_one)
  unfold cubePrognosis
  linarith

theorem abs_r1_sub_r0_le_one (p : UnitCube3) : |p.r1 - p.r0| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [p.r0_pos, p.r0_lt_one, p.r1_pos, p.r1_lt_one]

theorem measurable_pi : Measurable pi :=
  continuous_fst.measurable.comp measurable_subtype_coe

theorem measurable_r0 : Measurable r0 :=
  (continuous_fst.comp continuous_snd).measurable.comp measurable_subtype_coe

theorem measurable_r1 : Measurable r1 :=
  (continuous_snd.comp continuous_snd).measurable.comp measurable_subtype_coe

theorem measurable_cubePrognosis : Measurable cubePrognosis :=
  (measurable_pi.mul measurable_r1).add ((measurable_const.sub measurable_pi).mul measurable_r0)

end UnitCube3

/-- Boundedness and integrability on any `ProbabilityMeasure UnitCube3` for bounded measurable
functions. -/
private theorem integrable_of_bounded_unitCube3 {g : UnitCube3 → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ p : UnitCube3, |g p| ≤ B) (μ : ProbabilityMeasure UnitCube3) :
    Integrable g (μ : Measure UnitCube3) :=
  Integrable.of_bound hg.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hB p)

/-- Empirical $2 \times 2$ contingency table cell proportions $(p_{01}, p_{11}, p_{00}, p_{10})$
summing to $1$ (`probs`, Section 3.1). -/
@[ext]
structure ContingencyData where
  /-- $\mathrm{Pr}(x = 0, y = 1)$. -/
  p01 : ℝ
  /-- $\mathrm{Pr}(x = 1, y = 1)$. -/
  p11 : ℝ
  /-- $\mathrm{Pr}(x = 0, y = 0)$. -/
  p00 : ℝ
  /-- $\mathrm{Pr}(x = 1, y = 0)$. -/
  p10 : ℝ
  /-- Nonnegativity of $\mathrm{Pr}(x = 0, y = 1)$. -/
  p01_nonneg : 0 ≤ p01
  /-- Nonnegativity of $\mathrm{Pr}(x = 1, y = 1)$. -/
  p11_nonneg : 0 ≤ p11
  /-- Nonnegativity of $\mathrm{Pr}(x = 0, y = 0)$. -/
  p00_nonneg : 0 ≤ p00
  /-- Nonnegativity of $\mathrm{Pr}(x = 1, y = 0)$. -/
  p10_nonneg : 0 ≤ p10
  /-- Partition of unity $p_{01} + p_{11} + p_{00} + p_{10} = 1$. -/
  sum_eq_one : p01 + p11 + p00 + p10 = 1

namespace ContingencyData

variable (D : ContingencyData)

/-- Marginal treatment proportion $\mathrm{Pr}(x = 1) = p_{11} + p_{10}$. -/
def treatProb : ℝ := D.p11 + D.p10

theorem treatProb_def : D.treatProb = D.p11 + D.p10 := by rfl

/-- Marginal outcome proportion $\mathrm{Pr}(y = 1) = p_{01} + p_{11}$. -/
def outcomeProb : ℝ := D.p01 + D.p11

theorem outcomeProb_def : D.outcomeProb = D.p01 + D.p11 := by rfl

/-- Marginal control proportion $\mathrm{Pr}(x = 0) = p_{01} + p_{00} = 1 - \mathrm{Pr}(x = 1)$. -/
theorem one_sub_treatProb : 1 - D.treatProb = D.p01 + D.p00 := by
  unfold treatProb
  linarith [D.sum_eq_one]

/-- Observed treated risk $\mathrm{Pr}(y = 1 \mid x = 1) = p_{11} / (p_{11} + p_{10})$. -/
noncomputable def treatedRisk : ℝ := D.p11 / D.treatProb

theorem treatedRisk_def : D.treatedRisk = D.p11 / D.treatProb := by rfl

/-- Observed control risk $\mathrm{Pr}(y = 1 \mid x = 0) = p_{01} / (p_{01} + p_{00})$. -/
noncomputable def controlRisk : ℝ := D.p01 / (1 - D.treatProb)

theorem controlRisk_def : D.controlRisk = D.p01 / (1 - D.treatProb) := by rfl

/-- Observed risk difference $\mathrm{RD} = p_{11}/p_x - p_{01}/(1 - p_x)$. -/
noncomputable def riskDiff : ℝ := D.treatedRisk - D.controlRisk

theorem riskDiff_def : D.riskDiff = D.treatedRisk - D.controlRisk := by rfl

/-- Observed relative risk $\mathrm{RR} = \mathrm{Pr}(y = 1 \mid x = 1) / \mathrm{Pr}(y = 1 \mid
x = 0)$. -/
noncomputable def relativeRisk : ℝ := D.treatedRisk / D.controlRisk

theorem relativeRisk_def : D.relativeRisk = D.treatedRisk / D.controlRisk := by rfl

theorem treatProb_nonneg : 0 ≤ D.treatProb := add_nonneg D.p11_nonneg D.p10_nonneg

theorem treatProb_le_one : D.treatProb ≤ 1 := by
  unfold treatProb
  linarith [D.p01_nonneg, D.p00_nonneg, D.sum_eq_one]

theorem outcomeProb_nonneg : 0 ≤ D.outcomeProb := add_nonneg D.p01_nonneg D.p11_nonneg

theorem outcomeProb_le_one : D.outcomeProb ≤ 1 := by
  unfold outcomeProb
  linarith [D.p00_nonneg, D.p10_nonneg, D.sum_eq_one]

/-- Canonical interior point `(p_x, p_{01}/(1-p_x), p_{11}/p_x)` in `UnitCube3` whenever all
four contingency table cells are strictly positive. -/
noncomputable def interiorCenter (h01 : 0 < D.p01) (h11 : 0 < D.p11) (h00 : 0 < D.p00)
    (h10 : 0 < D.p10) : UnitCube3 :=
  have hpx0 : 0 < D.treatProb := add_pos h11 h10
  have hpx1 : D.treatProb < 1 := by unfold treatProb; linarith [D.sum_eq_one]
  have hctrl0 : 0 < 1 - D.treatProb := sub_pos.mpr hpx1
  have hr0_0 : 0 < D.p01 / (1 - D.treatProb) := div_pos h01 hctrl0
  have hr0_1 : D.p01 / (1 - D.treatProb) < 1 := by
    rw [div_lt_one hctrl0, D.one_sub_treatProb]; linarith
  have hr1_0 : 0 < D.p11 / D.treatProb := div_pos h11 hpx0
  have hr1_1 : D.p11 / D.treatProb < 1 := by
    rw [div_lt_one hpx0]; unfold treatProb; linarith
  UnitCube3.mk D.treatProb (D.p01 / (1 - D.treatProb)) (D.p11 / D.treatProb)
    hpx0 hpx1 hr0_0 hr0_1 hr1_0 hr1_1

/-- Construct `ContingencyData` from a finite population `PopulationStudy`. -/
noncomputable def ofPopulationStudy {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*}
    (P : PopulationStudy N Ω Ω₀ Ω₁) : ContingencyData where
  p01 := P.obsJointProb false true
  p11 := P.obsJointProb true true
  p00 := P.obsJointProb false false
  p10 := P.obsJointProb true false
  p01_nonneg := by rw [PopulationStudy.obsJointProb_def]; exact measureReal_nonneg
  p11_nonneg := by rw [PopulationStudy.obsJointProb_def]; exact measureReal_nonneg
  p00_nonneg := by rw [PopulationStudy.obsJointProb_def]; exact measureReal_nonneg
  p10_nonneg := by rw [PopulationStudy.obsJointProb_def]; exact measureReal_nonneg
  sum_eq_one := P.obsJointProb_sum_eq_one

@[simp]
theorem ofPopulationStudy_p01 {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*}
    (P : PopulationStudy N Ω Ω₀ Ω₁) :
    (ofPopulationStudy P).p01 = P.obsJointProb false true := by rfl

@[simp]
theorem ofPopulationStudy_p11 {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*}
    (P : PopulationStudy N Ω Ω₀ Ω₁) :
    (ofPopulationStudy P).p11 = P.obsJointProb true true := by rfl

@[simp]
theorem ofPopulationStudy_p00 {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*}
    (P : PopulationStudy N Ω Ω₀ Ω₁) :
    (ofPopulationStudy P).p00 = P.obsJointProb false false := by rfl

@[simp]
theorem ofPopulationStudy_p10 {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*}
    (P : PopulationStudy N Ω Ω₀ Ω₁) :
    (ofPopulationStudy P).p10 = P.obsJointProb true false := by rfl

@[simp]
theorem ofPopulationStudy_treatProb {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*}
    (P : PopulationStudy N Ω Ω₀ Ω₁) :
    (ofPopulationStudy P).treatProb = P.obsTreatProb := by
  simp [treatProb, ofPopulationStudy, PopulationStudy.obsTreatProb_eq_add]

@[simp]
theorem ofPopulationStudy_outcomeProb {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*}
    (P : PopulationStudy N Ω Ω₀ Ω₁) :
    (ofPopulationStudy P).outcomeProb = P.obsOutcomeProb := by
  simp [outcomeProb, ofPopulationStudy, PopulationStudy.obsOutcomeProb_eq_add]

end ContingencyData

/-! ### 2. Background Linear Program `(13)` and Partial Identification (Section 3.1) -/

/-- LP feasibility constraints (`13c`–`13h`, lines 325–336) for a probability measure
$\mu \in \mathcal{P}(C)$ given contingency table data `D` and variance bounds `f`, `g`. -/
structure IsBackgroundLPFeasible (D : ContingencyData) (f g : ℝ)
    (μ : ProbabilityMeasure UnitCube3) : Prop where
  /-- Line 325 (`13c`): $\int_C (1 - \pi) r_0\, d\mu = \mathrm{Pr}(x = 0, y = 1)$. -/
  eq_p01 : ∫ p : UnitCube3, (1 - p.pi) * p.r0 ∂(μ : Measure UnitCube3) = D.p01
  /-- Line 327 (`13d`): $\int_C \pi r_1\, d\mu = \mathrm{Pr}(x = 1, y = 1)$. -/
  eq_p11 : ∫ p : UnitCube3, p.pi * p.r1 ∂(μ : Measure UnitCube3) = D.p11
  /-- Line 329 (`13e`): $\int_C (1 - \pi)(1 - r_0)\, d\mu = \mathrm{Pr}(x = 0, y = 0)$. -/
  eq_p00 : ∫ p : UnitCube3, (1 - p.pi) * (1 - p.r0) ∂(μ : Measure UnitCube3) = D.p00
  /-- Line 331 (`13f`): $\int_C \pi(1 - r_1)\, d\mu = \mathrm{Pr}(x = 1, y = 0)$. -/
  eq_p10 : ∫ p : UnitCube3, p.pi * (1 - p.r1) ∂(μ : Measure UnitCube3) = D.p10
  /-- Line 333 (`13g`): $\int_C (\pi - \mathrm{Pr}(x = 1))^2\, d\mu \le f$. -/
  var_pi_le : ∫ p : UnitCube3, (p.pi - D.treatProb) ^ 2 ∂(μ : Measure UnitCube3) ≤ f
  /-- Line 335 (`13h`): $\int_C (r - \mathrm{Pr}(y = 1))^2\, d\mu \le g$. -/
  var_r_le : ∫ p : UnitCube3, (p.cubePrognosis - D.outcomeProb) ^ 2 ∂(μ : Measure UnitCube3) ≤ g

/-- Objective functional $\int_C (r_1 - r_0)\, d\mu$ of the background LP (`integrand`, eq. 13b,
line 323). -/
noncomputable def lpObjective (μ : ProbabilityMeasure UnitCube3) : ℝ :=
  ∫ p : UnitCube3, (p.r1 - p.r0) ∂(μ : Measure UnitCube3)

theorem lpObjective_def (μ : ProbabilityMeasure UnitCube3) :
    lpObjective μ = ∫ p : UnitCube3, (p.r1 - p.r0) ∂(μ : Measure UnitCube3) := by rfl

/-- Boundedness of the LP objective in `[-1, 1]`. -/
theorem abs_lpObjective_le_one (μ : ProbabilityMeasure UnitCube3) : |lpObjective μ| ≤ 1 := by
  let m : Measure UnitCube3 := μ
  have _ : IsProbabilityMeasure m := μ.prop
  have hint : Integrable (fun p : UnitCube3 ↦ p.r1 - p.r0) m :=
    integrable_of_bounded_unitCube3 (UnitCube3.measurable_r1.sub UnitCube3.measurable_r0)
      UnitCube3.abs_r1_sub_r0_le_one μ
  calc
    |lpObjective μ| = ‖∫ p : UnitCube3, (p.r1 - p.r0) ∂m‖ := by
        rw [lpObjective_def, Real.norm_eq_abs]
    _ ≤ ∫ p : UnitCube3, ‖p.r1 - p.r0‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitCube3, (1 : ℝ) ∂m := by
        refine integral_mono hint.norm (integrable_const (1 : ℝ)) fun p ↦ ?_
        rw [Real.norm_eq_abs]
        exact UnitCube3.abs_r1_sub_r0_le_one p
    _ = 1 := by simp

theorem neg_one_le_lpObjective (μ : ProbabilityMeasure UnitCube3) : -1 ≤ lpObjective μ :=
  (abs_le.mp (abs_lpObjective_le_one μ)).1

theorem lpObjective_le_one (μ : ProbabilityMeasure UnitCube3) : lpObjective μ ≤ 1 :=
  (abs_le.mp (abs_lpObjective_le_one μ)).2

/-- Set of feasible objective values in `[-1, 1]`. -/
noncomputable def lpFeasibleObjectives (D : ContingencyData) (f g : ℝ) : Set ℝ :=
  lpObjective '' { μ : ProbabilityMeasure UnitCube3 | IsBackgroundLPFeasible D f g μ }

/-- Lower partial-identification bound $L := \psi_{\min} = \inf \{\int_C (r_1 - r_0)\, d\mu :
\mu \text{ feasible for } (13)\}$ (line 345). -/
noncomputable def lpMinBound (D : ContingencyData) (f g : ℝ) : ℝ :=
  sInf (lpFeasibleObjectives D f g)

/-- Upper partial-identification bound $U := \psi_{\max} = \sup \{\int_C (r_1 - r_0)\, d\mu :
\mu \text{ feasible for } (13)\}$ (line 345). -/
noncomputable def lpMaxBound (D : ContingencyData) (f g : ℝ) : ℝ :=
  sSup (lpFeasibleObjectives D f g)

theorem lpFeasibleObjectives_bddBelow (D : ContingencyData) (f g : ℝ) :
    BddBelow (lpFeasibleObjectives D f g) :=
  ⟨-1, fun _ ⟨μ, _, hμ⟩ ↦ hμ ▸ neg_one_le_lpObjective μ⟩

theorem lpFeasibleObjectives_bddAbove (D : ContingencyData) (f g : ℝ) :
    BddAbove (lpFeasibleObjectives D f g) :=
  ⟨1, fun _ ⟨μ, _, hμ⟩ ↦ hμ ▸ lpObjective_le_one μ⟩

/-- For any LP-feasible $\mu \in \mathcal{P}(C)$, $L \le \int_C (r_1 - r_0)\, d\mu$. -/
theorem lpMinBound_le_lpObjective {D : ContingencyData} {f g : ℝ}
    {μ : ProbabilityMeasure UnitCube3} (hμ : IsBackgroundLPFeasible D f g μ) :
    lpMinBound D f g ≤ lpObjective μ :=
  csInf_le (lpFeasibleObjectives_bddBelow D f g) ⟨μ, hμ, rfl⟩

/-- For any LP-feasible $\mu \in \mathcal{P}(C)$, $\int_C (r_1 - r_0)\, d\mu \le U$. -/
theorem lpObjective_le_lpMaxBound {D : ContingencyData} {f g : ℝ}
    {μ : ProbabilityMeasure UnitCube3} (hμ : IsBackgroundLPFeasible D f g μ) :
    lpObjective μ ≤ lpMaxBound D f g :=
  le_csSup (lpFeasibleObjectives_bddAbove D f g) ⟨μ, hμ, rfl⟩

/-- Dual/universal lower bound for `lpMinBound` when the LP feasible set is nonempty. -/
theorem le_lpMinBound {D : ContingencyData} {f g c : ℝ}
    (hne : ∃ μ : ProbabilityMeasure UnitCube3, IsBackgroundLPFeasible D f g μ)
    (hc : ∀ μ : ProbabilityMeasure UnitCube3, IsBackgroundLPFeasible D f g μ → c ≤ lpObjective μ) :
    c ≤ lpMinBound D f g := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  refine le_csInf ⟨lpObjective μ₀, ⟨μ₀, hμ₀, rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact hc μ hμ

/-- Dual/universal upper bound for `lpMaxBound` when the LP feasible set is nonempty. -/
theorem lpMaxBound_le {D : ContingencyData} {f g c : ℝ}
    (hne : ∃ μ : ProbabilityMeasure UnitCube3, IsBackgroundLPFeasible D f g μ)
    (hc : ∀ μ : ProbabilityMeasure UnitCube3, IsBackgroundLPFeasible D f g μ → lpObjective μ ≤ c) :
    lpMaxBound D f g ≤ c := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  refine csSup_le ⟨lpObjective μ₀, ⟨μ₀, hμ₀, rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact hc μ hμ

/-- When the LP feasible set is nonempty, $L \le U$. -/
theorem lpMinBound_le_lpMaxBound {D : ContingencyData} {f g : ℝ}
    (hne : ∃ μ : ProbabilityMeasure UnitCube3, IsBackgroundLPFeasible D f g μ) :
    lpMinBound D f g ≤ lpMaxBound D f g := by
  obtain ⟨μ, hμ⟩ := hne
  exact (lpMinBound_le_lpObjective hμ).trans (lpObjective_le_lpMaxBound hμ)

/-- Interior Dirac witness: when all four cells are positive and `0 ≤ f`, `0 ≤ g`, the point mass
at `(p_x, p_{01}/(1-p_x), p_{11}/p_x)` is LP-feasible, ensuring nonemptiness of `(13)`. -/
theorem interiorCenter_dirac_feasible {D : ContingencyData} {f g : ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (h01 : 0 < D.p01) (h11 : 0 < D.p11) (h00 : 0 < D.p00)
    (h10 : 0 < D.p10) :
    IsBackgroundLPFeasible D f g
      ⟨Measure.dirac (D.interiorCenter h01 h11 h00 h10), Measure.dirac.isProbabilityMeasure⟩ := by
  set c := D.interiorCenter h01 h11 h00 h10
  have hpx0 : D.treatProb ≠ 0 := (add_pos h11 h10).ne'
  have hpx1 : 1 - D.treatProb ≠ 0 := by
    rw [D.one_sub_treatProb]; exact (add_pos h01 h00).ne'
  have hpi : c.pi = D.treatProb := rfl
  have hr0 : c.r0 = D.p01 / (1 - D.treatProb) := rfl
  have hr1 : c.r1 = D.p11 / D.treatProb := rfl
  have hc_prog : c.cubePrognosis = D.outcomeProb := by
    rw [UnitCube3.cubePrognosis, hpi, hr0, hr1, mul_div_cancel₀ _ hpx0,
      mul_div_cancel₀ _ hpx1, ContingencyData.outcomeProb, add_comm]
  constructor <;> simp only [ProbabilityMeasure.coe_mk, integral_dirac]
  · rw [hpi, hr0, mul_div_cancel₀ _ hpx1]
  · rw [hpi, hr1, mul_div_cancel₀ _ hpx0]
  · rw [hpi, hr0]
    have hp01' : (1 - D.treatProb) * (D.p01 / (1 - D.treatProb)) = D.p01 :=
      mul_div_cancel₀ _ hpx1
    have hp_sub : 1 - D.treatProb = D.p01 + D.p00 := D.one_sub_treatProb
    linarith [mul_sub (1 - D.treatProb) 1 (D.p01 / (1 - D.treatProb))]
  · rw [hpi, hr1]
    have hp11' : D.treatProb * (D.p11 / D.treatProb) = D.p11 := mul_div_cancel₀ _ hpx0
    have hp_add : D.treatProb = D.p11 + D.p10 := rfl
    linarith [mul_sub D.treatProb 1 (D.p11 / D.treatProb)]
  · simpa [hpi] using hf
  · simpa [hc_prog] using hg

/-- Corollary: `L ≤ U` whenever all four contingency cells are positive and `0 ≤ f`, `0 ≤ g`. -/
theorem lpMinBound_le_lpMaxBound_of_pos {D : ContingencyData} {f g : ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (h01 : 0 < D.p01) (h11 : 0 < D.p11) (h00 : 0 < D.p00)
    (h10 : 0 < D.p10) :
    lpMinBound D f g ≤ lpMaxBound D f g :=
  lpMinBound_le_lpMaxBound ⟨_, interiorCenter_dirac_feasible hf hg h01 h11 h00 h10⟩

private theorem integrable_pi (μ : ProbabilityMeasure UnitCube3) :
    Integrable UnitCube3.pi (μ : Measure UnitCube3) :=
  integrable_of_bounded_unitCube3 UnitCube3.measurable_pi
    (fun p ↦ by rw [abs_of_pos p.pi_pos]; exact p.pi_lt_one.le) μ

private theorem integrable_one_sub_pi_mul_r0 (μ : ProbabilityMeasure UnitCube3) :
    Integrable (fun p : UnitCube3 ↦ (1 - p.pi) * p.r0) (μ : Measure UnitCube3) :=
  integrable_of_bounded_unitCube3
    ((measurable_const.sub UnitCube3.measurable_pi).mul UnitCube3.measurable_r0)
    (fun p ↦ by
      have hpos : 0 < (1 - p.pi) * p.r0 := mul_pos (sub_pos.mpr p.pi_lt_one) p.r0_pos
      have hle : (1 - p.pi) * p.r0 ≤ 1 :=
        (mul_le_mul_of_nonneg_right (sub_le_self 1 p.pi_pos.le) p.r0_pos.le).trans
          (by simpa using p.r0_lt_one.le)
      change |(1 - p.pi) * p.r0| ≤ 1
      rw [abs_of_pos hpos]
      exact hle) μ

private theorem integrable_pi_mul_r1 (μ : ProbabilityMeasure UnitCube3) :
    Integrable (fun p : UnitCube3 ↦ p.pi * p.r1) (μ : Measure UnitCube3) :=
  integrable_of_bounded_unitCube3 (UnitCube3.measurable_pi.mul UnitCube3.measurable_r1)
    (fun p ↦ by
      have hpos : 0 < p.pi * p.r1 := mul_pos p.pi_pos p.r1_pos
      have hle : p.pi * p.r1 ≤ 1 :=
        (mul_le_mul_of_nonneg_right p.pi_lt_one.le p.r1_pos.le).trans
          (by simpa using p.r1_lt_one.le)
      change |p.pi * p.r1| ≤ 1
      rw [abs_of_pos hpos]
      exact hle) μ

private theorem integrable_pi_mul_one_sub_r1 (μ : ProbabilityMeasure UnitCube3) :
    Integrable (fun p : UnitCube3 ↦ p.pi * (1 - p.r1)) (μ : Measure UnitCube3) :=
  integrable_of_bounded_unitCube3
    (UnitCube3.measurable_pi.mul (measurable_const.sub UnitCube3.measurable_r1))
    (fun p ↦ by
      have hpos : 0 < p.pi * (1 - p.r1) := mul_pos p.pi_pos (sub_pos.mpr p.r1_lt_one)
      have hle : p.pi * (1 - p.r1) ≤ 1 :=
        (mul_le_mul_of_nonneg_right p.pi_lt_one.le (sub_nonneg.mpr p.r1_lt_one.le)).trans
          (by simpa using sub_le_self 1 p.r1_pos.le)
      change |p.pi * (1 - p.r1)| ≤ 1
      rw [abs_of_pos hpos]
      exact hle) μ

private theorem integrable_pi_sub_sq (D : ContingencyData) (μ : ProbabilityMeasure UnitCube3) :
    Integrable (fun p : UnitCube3 ↦ (p.pi - D.treatProb) ^ 2) (μ : Measure UnitCube3) :=
  integrable_of_bounded_unitCube3
    ((UnitCube3.measurable_pi.sub measurable_const).pow_const 2)
    (fun p ↦ by
      change |(p.pi - D.treatProb) ^ 2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [p.pi_pos, p.pi_lt_one, D.treatProb_nonneg, D.treatProb_le_one]) μ

private theorem integrable_prog_sub_sq (D : ContingencyData) (μ : ProbabilityMeasure UnitCube3) :
    Integrable (fun p : UnitCube3 ↦ (p.cubePrognosis - D.outcomeProb) ^ 2)
      (μ : Measure UnitCube3) :=
  integrable_of_bounded_unitCube3
    ((UnitCube3.measurable_cubePrognosis.sub measurable_const).pow_const 2)
    (fun p ↦ by
      change |(p.cubePrognosis - D.outcomeProb) ^ 2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [p.cubePrognosis_pos, p.cubePrognosis_lt_one,
        D.outcomeProb_nonneg, D.outcomeProb_le_one]) μ

/-- Helper lemma: integral of `(p.pi - D.treatProb)` is zero for any LP-feasible `μ`. -/
private theorem integral_pi_sub_treatProb {D : ContingencyData} {f g : ℝ}
    {μ : ProbabilityMeasure UnitCube3} (hμ : IsBackgroundLPFeasible D f g μ) :
    ∫ p : UnitCube3, (p.pi - D.treatProb) ∂(μ : Measure UnitCube3) = 0 := by
  let m : Measure UnitCube3 := μ
  have _ : IsProbabilityMeasure m := μ.prop
  have heq : (fun p : UnitCube3 ↦ p.pi) = fun p ↦ p.pi * p.r1 + p.pi * (1 - p.r1) := by
    ext p; ring
  have hmean : ∫ p : UnitCube3, p.pi ∂m = D.treatProb := by
    rw [heq, integral_add (integrable_pi_mul_r1 μ) (integrable_pi_mul_one_sub_r1 μ),
      hμ.eq_p11, hμ.eq_p10, ContingencyData.treatProb]
  rw [integral_sub (integrable_pi μ) (integrable_const D.treatProb), integral_const, smul_eq_mul,
    probReal_univ, one_mul, hmean, sub_self]

/-- **Section 3.1 Identification (`psibound`, line 345)** via the empirical law: when the
population's unit tuples $(\pi_i, r_{i|0}, r_{i|1}) \in C$ push forward under the uniform
population measure $\mathrm{Pr}$ to an LP-feasible measure in $\mathcal{P}(C)$, the non-causal
estimand $\psi$ satisfies $L \le \psi \le U$. -/
theorem PopulationStudy.nonCausalEstimand_mem_bounds {N : ℕ} [NeZero N]
    {Ω Ω₀ Ω₁ : Fin N → Type*} (P : PopulationStudy N Ω Ω₀ Ω₁)
    (unitPoint : Fin N → UnitCube3)
    (hpt : ∀ i : Fin N,
      (unitPoint i).pi = (P.unit i).propensity ∧
      (unitPoint i).r0 = (P.unit i).natCondPrognosis false ∧
      (unitPoint i).r1 = (P.unit i).natCondPrognosis true)
    {D : ContingencyData} {f g : ℝ}
    (hfeas : IsBackgroundLPFeasible D f g
      ⟨(PopulationStudy.popMeasure N).map unitPoint, inferInstance⟩) :
    lpMinBound D f g ≤ P.nonCausalEstimand ∧ P.nonCausalEstimand ≤ lpMaxBound D f g := by
  let μemp : ProbabilityMeasure UnitCube3 :=
    ⟨(PopulationStudy.popMeasure N).map unitPoint, inferInstance⟩
  have hobj : lpObjective μemp = P.nonCausalEstimand := by
    rw [lpObjective_def, ProbabilityMeasure.coe_mk]
    have hmap := integral_map (φ := unitPoint) (μ := PopulationStudy.popMeasure N)
      (f := fun p : UnitCube3 ↦ p.r1 - p.r0) Measurable.of_discrete.aemeasurable
      (UnitCube3.measurable_r1.sub UnitCube3.measurable_r0).aestronglyMeasurable
    rw [hmap, P.nonCausalEstimand_eq_integral]
    congr 1; ext i
    rcases hpt i with ⟨_, hr0, hr1⟩
    rw [hr0, hr1]
  rw [← hobj]
  exact ⟨lpMinBound_le_lpObjective hfeas, lpObjective_le_lpMaxBound hfeas⟩

/-- **Randomized-trial point identification (Section 3.1, line 347)**: when $f = 0$ and
$0 < \mathrm{Pr}(x = 1) < 1$, any LP-feasible measure $\mu \in \mathcal{P}(C)$ forces
$\pi = \mathrm{Pr}(x = 1)$ $\mu$-a.e., hence $\int_C (r_1 - r_0)\, d\mu = \mathrm{Pr}(y=1\mid
x=1) - \mathrm{Pr}(y=1\mid x=0) = p_{11}/p_x - p_{01}/(1 - p_x)$. -/
theorem lpObjective_eq_riskDiff_of_f_eq_zero {D : ContingencyData} {g : ℝ}
    {μ : ProbabilityMeasure UnitCube3} (hμ : IsBackgroundLPFeasible D 0 g μ)
    (hpx0 : 0 < D.treatProb) (hpx1 : D.treatProb < 1) :
    lpObjective μ = D.riskDiff := by
  let m : Measure UnitCube3 := μ
  have _ : IsProbabilityMeasure m := μ.prop
  have hsq_nonneg : 0 ≤ᵐ[m] fun p : UnitCube3 ↦ (p.pi - D.treatProb) ^ 2 :=
    Filter.Eventually.of_forall fun p ↦ sq_nonneg _
  have hint_zero : ∫ p : UnitCube3, (p.pi - D.treatProb) ^ 2 ∂m = 0 :=
    le_antisymm hμ.var_pi_le (integral_nonneg_of_ae hsq_nonneg)
  have hae_sq : (fun p : UnitCube3 ↦ (p.pi - D.treatProb) ^ 2) =ᵐ[m] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsq_nonneg (integrable_pi_sub_sq D μ)).mp hint_zero
  have hae_pi : ∀ᵐ p ∂m, p.pi = D.treatProb := by
    filter_upwards [hae_sq] with p hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  have hr1_int : Integrable UnitCube3.r1 m :=
    integrable_of_bounded_unitCube3 UnitCube3.measurable_r1
      (fun p ↦ by rw [abs_of_pos p.r1_pos]; exact p.r1_lt_one.le) μ
  have hr0_int : Integrable UnitCube3.r0 m :=
    integrable_of_bounded_unitCube3 UnitCube3.measurable_r0
      (fun p ↦ by rw [abs_of_pos p.r0_pos]; exact p.r0_lt_one.le) μ
  have hae_m1 : (fun p : UnitCube3 ↦ p.pi * p.r1) =ᵐ[m] fun p ↦ D.treatProb * p.r1 := by
    filter_upwards [hae_pi] with p hp; rw [hp]
  have hae_m0 :
      (fun p : UnitCube3 ↦ (1 - p.pi) * p.r0) =ᵐ[m] fun p ↦ (1 - D.treatProb) * p.r0 := by
    filter_upwards [hae_pi] with p hp; rw [hp]
  have hm1 : D.treatProb * ∫ p : UnitCube3, p.r1 ∂m = D.p11 := by
    calc
      D.treatProb * ∫ p : UnitCube3, p.r1 ∂m
        = ∫ p : UnitCube3, D.treatProb * p.r1 ∂m := (integral_const_mul _ _).symm
      _ = ∫ p : UnitCube3, p.pi * p.r1 ∂m := integral_congr_ae hae_m1.symm
      _ = D.p11 := hμ.eq_p11
  have hm0 : (1 - D.treatProb) * ∫ p : UnitCube3, p.r0 ∂m = D.p01 := by
    calc
      (1 - D.treatProb) * ∫ p : UnitCube3, p.r0 ∂m
        = ∫ p : UnitCube3, (1 - D.treatProb) * p.r0 ∂m := (integral_const_mul _ _).symm
      _ = ∫ p : UnitCube3, (1 - p.pi) * p.r0 ∂m := integral_congr_ae hae_m0.symm
      _ = D.p01 := hμ.eq_p01
  have hEr1 : ∫ p : UnitCube3, p.r1 ∂m = D.p11 / D.treatProb :=
    eq_div_of_mul_eq hpx0.ne' (by linarith)
  have hEr0 : ∫ p : UnitCube3, p.r0 ∂m = D.p01 / (1 - D.treatProb) :=
    eq_div_of_mul_eq (sub_pos.mpr hpx1).ne' (by linarith)
  rw [lpObjective_def, integral_sub hr1_int hr0_int, hEr1, hEr0,
    ContingencyData.riskDiff, ContingencyData.treatedRisk, ContingencyData.controlRisk]

/-- When $f = 0$ and all four contingency cells are positive and $0 \le g$, the feasible interval
collapses to $L = \mathrm{RD} = U$ (Section 3.1, line 347). -/
theorem lpBounds_eq_riskDiff_of_f_eq_zero {D : ContingencyData} {g : ℝ} (hg : 0 ≤ g)
    (h01 : 0 < D.p01) (h11 : 0 < D.p11) (h00 : 0 < D.p00) (h10 : 0 < D.p10) :
    lpMinBound D 0 g = D.riskDiff ∧ lpMaxBound D 0 g = D.riskDiff := by
  have hpx0 : 0 < D.treatProb := add_pos h11 h10
  have hpx1 : D.treatProb < 1 := by
    unfold ContingencyData.treatProb; linarith [D.sum_eq_one]
  have hfeas := interiorCenter_dirac_feasible le_rfl hg h01 h11 h00 h10
  have hne : (lpFeasibleObjectives D 0 g).Nonempty := ⟨_, ⟨_, hfeas, rfl⟩⟩
  have heq : ∀ y ∈ lpFeasibleObjectives D 0 g, y = D.riskDiff := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact lpObjective_eq_riskDiff_of_f_eq_zero hμ hpx0 hpx1
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact csInf_le (lpFeasibleObjectives_bddBelow D 0 g) ⟨_, hfeas,
      lpObjective_eq_riskDiff_of_f_eq_zero hfeas hpx0 hpx1⟩
  · exact le_csInf hne fun y hy ↦ (heq y hy).ge
  · exact csSup_le hne fun y hy ↦ (heq y hy).le
  · exact le_csSup (lpFeasibleObjectives_bddAbove D 0 g) ⟨_, hfeas,
      lpObjective_eq_riskDiff_of_f_eq_zero hfeas hpx0 hpx1⟩

/-! ### 3. Dual Certificate Bounding and Finite Discrete Feasibility Witnesses -/

/-- General **lower dual certificate** for `(13)`: if multipliers `(a₁, a₂, a₃)` and
nonnegative multipliers `b₁ ≥ 0`, `b₂ ≥ 0` yield a pointwise lower bound on `r₁ - r₀` over
`UnitCube3`, then `c ≤ lpObjective μ` for every LP-feasible `μ`. -/
theorem lpObjective_ge_of_dual {D : ContingencyData} {f g : ℝ}
    {μ : ProbabilityMeasure UnitCube3} (hμ : IsBackgroundLPFeasible D f g μ)
    (c a₁ a₂ a₃ b₁ b₂ : ℝ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hpt : ∀ p : UnitCube3,
      c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
        a₃ * (p.pi * p.r1 - D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f) -
        b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g) ≤ p.r1 - p.r0) :
    c ≤ lpObjective μ := by
  let m : Measure UnitCube3 := μ
  have _ : IsProbabilityMeasure m := μ.prop
  have hi_pi : Integrable (fun p : UnitCube3 ↦ p.pi - D.treatProb) m :=
    (integrable_pi μ).sub (integrable_const _)
  have hi_m0 : Integrable (fun p : UnitCube3 ↦ (1 - p.pi) * p.r0 - D.p01) m :=
    (integrable_one_sub_pi_mul_r0 μ).sub (integrable_const _)
  have hi_m1 : Integrable (fun p : UnitCube3 ↦ p.pi * p.r1 - D.p11) m :=
    (integrable_pi_mul_r1 μ).sub (integrable_const _)
  have hi_vp : Integrable (fun p : UnitCube3 ↦ (p.pi - D.treatProb) ^ 2 - f) m :=
    (integrable_pi_sub_sq D μ).sub (integrable_const _)
  have hi_vr : Integrable (fun p : UnitCube3 ↦ (p.cubePrognosis - D.outcomeProb) ^ 2 - g) m :=
    (integrable_prog_sub_sq D μ).sub (integrable_const _)
  have hi_rhs : Integrable (fun p : UnitCube3 ↦ p.r1 - p.r0) m :=
    integrable_of_bounded_unitCube3 (UnitCube3.measurable_r1.sub UnitCube3.measurable_r0)
      UnitCube3.abs_r1_sub_r0_le_one μ
  have hi_lhs : Integrable (fun p : UnitCube3 ↦
      c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
        a₃ * (p.pi * p.r1 - D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f) -
        b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) m :=
    (((((integrable_const c).add (hi_pi.const_mul a₁)).add (hi_m0.const_mul a₂)).add
      (hi_m1.const_mul a₃)).sub (hi_vp.const_mul b₁)).sub (hi_vr.const_mul b₂)
  have hmono := integral_mono hi_lhs hi_rhs hpt
  have hpi0 : ∫ p : UnitCube3, (p.pi - D.treatProb) ∂m = 0 := integral_pi_sub_treatProb hμ
  have hm00 : ∫ p : UnitCube3, ((1 - p.pi) * p.r0 - D.p01) ∂m = 0 := by
    rw [integral_sub (integrable_one_sub_pi_mul_r0 μ) (integrable_const _), hμ.eq_p01,
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hm10 : ∫ p : UnitCube3, (p.pi * p.r1 - D.p11) ∂m = 0 := by
    rw [integral_sub (integrable_pi_mul_r1 μ) (integrable_const _), hμ.eq_p11, integral_const,
      smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hvp_nonpos : ∫ p : UnitCube3, ((p.pi - D.treatProb) ^ 2 - f) ∂m ≤ 0 := by
    rw [integral_sub (integrable_pi_sub_sq D μ) (integrable_const _), integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    linarith [hμ.var_pi_le]
  have hvr_nonpos : ∫ p : UnitCube3, ((p.cubePrognosis - D.outcomeProb) ^ 2 - g) ∂m ≤ 0 := by
    rw [integral_sub (integrable_prog_sub_sq D μ) (integrable_const _), integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    linarith [hμ.var_r_le]
  have h123 : Integrable (fun p : UnitCube3 ↦
      c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
        a₃ * (p.pi * p.r1 - D.p11)) m :=
    (((integrable_const c).add (hi_pi.const_mul a₁)).add (hi_m0.const_mul a₂)).add
      (hi_m1.const_mul a₃)
  have h12 : Integrable (fun p : UnitCube3 ↦
      c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01)) m :=
    ((integrable_const c).add (hi_pi.const_mul a₁)).add (hi_m0.const_mul a₂)
  have h1 : Integrable (fun p : UnitCube3 ↦ c + a₁ * (p.pi - D.treatProb)) m :=
    (integrable_const c).add (hi_pi.const_mul a₁)
  have hid : ∫ p : UnitCube3,
      (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
        a₃ * (p.pi * p.r1 - D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f) -
        b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) ∂m =
      c - b₁ * ∫ p : UnitCube3, ((p.pi - D.treatProb) ^ 2 - f) ∂m -
        b₂ * ∫ p : UnitCube3, ((p.cubePrognosis - D.outcomeProb) ^ 2 - g) ∂m := by
    have hsplit1 : ∫ p : UnitCube3,
        (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
          a₃ * (p.pi * p.r1 - D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f) -
          b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) ∂m =
        ∫ p : UnitCube3,
          (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
            a₃ * (p.pi * p.r1 - D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ∂m -
          ∫ p : UnitCube3, (b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) ∂m :=
      integral_sub (h123.sub (hi_vp.const_mul b₁)) (hi_vr.const_mul b₂)
    have hsplit2 : ∫ p : UnitCube3,
        (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
          a₃ * (p.pi * p.r1 - D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ∂m =
        ∫ p : UnitCube3,
          (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
            a₃ * (p.pi * p.r1 - D.p11)) ∂m -
          ∫ p : UnitCube3, (b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ∂m :=
      integral_sub h123 (hi_vp.const_mul b₁)
    have hsplit3 : ∫ p : UnitCube3,
        (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
          a₃ * (p.pi * p.r1 - D.p11)) ∂m =
        ∫ p : UnitCube3,
          (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01)) ∂m +
          ∫ p : UnitCube3, (a₃ * (p.pi * p.r1 - D.p11)) ∂m :=
      integral_add h12 (hi_m1.const_mul a₃)
    have hsplit4 : ∫ p : UnitCube3,
        (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01)) ∂m =
        ∫ p : UnitCube3, (c + a₁ * (p.pi - D.treatProb)) ∂m +
          ∫ p : UnitCube3, (a₂ * ((1 - p.pi) * p.r0 - D.p01)) ∂m :=
      integral_add h1 (hi_m0.const_mul a₂)
    have hsplit5 : ∫ p : UnitCube3, (c + a₁ * (p.pi - D.treatProb)) ∂m =
        ∫ _ : UnitCube3, c ∂m + ∫ p : UnitCube3, (a₁ * (p.pi - D.treatProb)) ∂m :=
      integral_add (integrable_const c) (hi_pi.const_mul a₁)
    rw [hsplit1, hsplit2, hsplit3, hsplit4, hsplit5, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
      probReal_univ, one_mul, hpi0, hm00, hm10]
    ring
  rw [lpObjective_def]
  have hb₁' : b₁ * ∫ p : UnitCube3, ((p.pi - D.treatProb) ^ 2 - f) ∂m ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb₁ hvp_nonpos
  have hb₂' : b₂ * ∫ p : UnitCube3, ((p.cubePrognosis - D.outcomeProb) ^ 2 - g) ∂m ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb₂ hvr_nonpos
  linarith

/-- General **upper dual certificate** for `(13)`: if multipliers `(a₁, a₂, a₃)` and
nonnegative multipliers `b₁ ≥ 0`, `b₂ ≥ 0` yield a pointwise upper bound on `r₁ - r₀` over
`UnitCube3`, then `lpObjective μ ≤ c` for every LP-feasible `μ`. -/
theorem lpObjective_le_of_dual {D : ContingencyData} {f g : ℝ}
    {μ : ProbabilityMeasure UnitCube3} (hμ : IsBackgroundLPFeasible D f g μ)
    (c a₁ a₂ a₃ b₁ b₂ : ℝ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hpt : ∀ p : UnitCube3,
      p.r1 - p.r0 ≤
        c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
          a₃ * (p.pi * p.r1 - D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f) +
          b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) :
    lpObjective μ ≤ c := by
  let m : Measure UnitCube3 := μ
  have _ : IsProbabilityMeasure m := μ.prop
  have hi_pi : Integrable (fun p : UnitCube3 ↦ p.pi - D.treatProb) m :=
    (integrable_pi μ).sub (integrable_const _)
  have hi_m0 : Integrable (fun p : UnitCube3 ↦ (1 - p.pi) * p.r0 - D.p01) m :=
    (integrable_one_sub_pi_mul_r0 μ).sub (integrable_const _)
  have hi_m1 : Integrable (fun p : UnitCube3 ↦ p.pi * p.r1 - D.p11) m :=
    (integrable_pi_mul_r1 μ).sub (integrable_const _)
  have hi_vp : Integrable (fun p : UnitCube3 ↦ (p.pi - D.treatProb) ^ 2 - f) m :=
    (integrable_pi_sub_sq D μ).sub (integrable_const _)
  have hi_vr : Integrable (fun p : UnitCube3 ↦ (p.cubePrognosis - D.outcomeProb) ^ 2 - g) m :=
    (integrable_prog_sub_sq D μ).sub (integrable_const _)
  have hi_lhs : Integrable (fun p : UnitCube3 ↦ p.r1 - p.r0) m :=
    integrable_of_bounded_unitCube3 (UnitCube3.measurable_r1.sub UnitCube3.measurable_r0)
      UnitCube3.abs_r1_sub_r0_le_one μ
  have hi_rhs : Integrable (fun p : UnitCube3 ↦
      c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
        a₃ * (p.pi * p.r1 - D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f) +
        b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) m :=
    (((((integrable_const c).add (hi_pi.const_mul a₁)).add (hi_m0.const_mul a₂)).add
      (hi_m1.const_mul a₃)).add (hi_vp.const_mul b₁)).add (hi_vr.const_mul b₂)
  have hmono := integral_mono hi_lhs hi_rhs hpt
  have hpi0 : ∫ p : UnitCube3, (p.pi - D.treatProb) ∂m = 0 := integral_pi_sub_treatProb hμ
  have hm00 : ∫ p : UnitCube3, ((1 - p.pi) * p.r0 - D.p01) ∂m = 0 := by
    rw [integral_sub (integrable_one_sub_pi_mul_r0 μ) (integrable_const _), hμ.eq_p01,
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hm10 : ∫ p : UnitCube3, (p.pi * p.r1 - D.p11) ∂m = 0 := by
    rw [integral_sub (integrable_pi_mul_r1 μ) (integrable_const _), hμ.eq_p11, integral_const,
      smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hvp_nonpos : ∫ p : UnitCube3, ((p.pi - D.treatProb) ^ 2 - f) ∂m ≤ 0 := by
    rw [integral_sub (integrable_pi_sub_sq D μ) (integrable_const _), integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    linarith [hμ.var_pi_le]
  have hvr_nonpos : ∫ p : UnitCube3, ((p.cubePrognosis - D.outcomeProb) ^ 2 - g) ∂m ≤ 0 := by
    rw [integral_sub (integrable_prog_sub_sq D μ) (integrable_const _), integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    linarith [hμ.var_r_le]
  have h123 : Integrable (fun p : UnitCube3 ↦
      c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
        a₃ * (p.pi * p.r1 - D.p11)) m :=
    (((integrable_const c).add (hi_pi.const_mul a₁)).add (hi_m0.const_mul a₂)).add
      (hi_m1.const_mul a₃)
  have h12 : Integrable (fun p : UnitCube3 ↦
      c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01)) m :=
    ((integrable_const c).add (hi_pi.const_mul a₁)).add (hi_m0.const_mul a₂)
  have h1 : Integrable (fun p : UnitCube3 ↦ c + a₁ * (p.pi - D.treatProb)) m :=
    (integrable_const c).add (hi_pi.const_mul a₁)
  have hid : ∫ p : UnitCube3,
      (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
        a₃ * (p.pi * p.r1 - D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f) +
        b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) ∂m =
      c + b₁ * ∫ p : UnitCube3, ((p.pi - D.treatProb) ^ 2 - f) ∂m +
        b₂ * ∫ p : UnitCube3, ((p.cubePrognosis - D.outcomeProb) ^ 2 - g) ∂m := by
    have hsplit1 : ∫ p : UnitCube3,
        (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
          a₃ * (p.pi * p.r1 - D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f) +
          b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) ∂m =
        ∫ p : UnitCube3,
          (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
            a₃ * (p.pi * p.r1 - D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ∂m +
          ∫ p : UnitCube3, (b₂ * ((p.cubePrognosis - D.outcomeProb) ^ 2 - g)) ∂m :=
      integral_add (h123.add (hi_vp.const_mul b₁)) (hi_vr.const_mul b₂)
    have hsplit2 : ∫ p : UnitCube3,
        (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
          a₃ * (p.pi * p.r1 - D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ∂m =
        ∫ p : UnitCube3,
          (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
            a₃ * (p.pi * p.r1 - D.p11)) ∂m +
          ∫ p : UnitCube3, (b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ∂m :=
      integral_add h123 (hi_vp.const_mul b₁)
    have hsplit3 : ∫ p : UnitCube3,
        (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01) +
          a₃ * (p.pi * p.r1 - D.p11)) ∂m =
        ∫ p : UnitCube3,
          (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01)) ∂m +
          ∫ p : UnitCube3, (a₃ * (p.pi * p.r1 - D.p11)) ∂m :=
      integral_add h12 (hi_m1.const_mul a₃)
    have hsplit4 : ∫ p : UnitCube3,
        (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) * p.r0 - D.p01)) ∂m =
        ∫ p : UnitCube3, (c + a₁ * (p.pi - D.treatProb)) ∂m +
          ∫ p : UnitCube3, (a₂ * ((1 - p.pi) * p.r0 - D.p01)) ∂m :=
      integral_add h1 (hi_m0.const_mul a₂)
    have hsplit5 : ∫ p : UnitCube3, (c + a₁ * (p.pi - D.treatProb)) ∂m =
        ∫ _ : UnitCube3, c ∂m + ∫ p : UnitCube3, (a₁ * (p.pi - D.treatProb)) ∂m :=
      integral_add (integrable_const c) (hi_pi.const_mul a₁)
    rw [hsplit1, hsplit2, hsplit3, hsplit4, hsplit5, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
      probReal_univ, one_mul, hpi0, hm00, hm10]
    ring
  rw [lpObjective_def]
  have hb₁' : b₁ * ∫ p : UnitCube3, ((p.pi - D.treatProb) ^ 2 - f) ∂m ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb₁ hvp_nonpos
  have hb₂' : b₂ * ∫ p : UnitCube3, ((p.cubePrognosis - D.outcomeProb) ^ 2 - g) ∂m ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb₂ hvr_nonpos
  linarith

/-- Specialization of `lpObjective_ge_of_dual` when `b₂ = 0` and `(r₀, r₁)` linearity leaves
verification solely at the 4 corners `(r₀, r₁) ∈ {0, 1}²` as quadratics in `π ∈ (0, 1)`. -/
theorem lpObjective_ge_of_four_corner_dual {D : ContingencyData} {f g : ℝ}
    {μ : ProbabilityMeasure UnitCube3} (hμ : IsBackgroundLPFeasible D f g μ)
    (c a₁ a₂ a₃ b₁ : ℝ) (hb₁ : 0 ≤ b₁)
    (h00 : ∀ π : ℝ, 0 < π → π < 1 →
      c + a₁ * (π - D.treatProb) + a₂ * (-D.p01) + a₃ * (-D.p11) -
        b₁ * ((π - D.treatProb) ^ 2 - f) ≤ 0)
    (h10 : ∀ π : ℝ, 0 < π → π < 1 →
      c + a₁ * (π - D.treatProb) + a₂ * ((1 - π) - D.p01) + a₃ * (-D.p11) -
        b₁ * ((π - D.treatProb) ^ 2 - f) ≤ -1)
    (h01 : ∀ π : ℝ, 0 < π → π < 1 →
      c + a₁ * (π - D.treatProb) + a₂ * (-D.p01) + a₃ * (π - D.p11) -
        b₁ * ((π - D.treatProb) ^ 2 - f) ≤ 1)
    (h11 : ∀ π : ℝ, 0 < π → π < 1 →
      c + a₁ * (π - D.treatProb) + a₂ * ((1 - π) - D.p01) + a₃ * (π - D.p11) -
        b₁ * ((π - D.treatProb) ^ 2 - f) ≤ 0) :
    c ≤ lpObjective μ := by
  refine lpObjective_ge_of_dual hμ c a₁ a₂ a₃ b₁ 0 hb₁ le_rfl fun p ↦ ?_
  have hc00 := h00 p.pi p.pi_pos p.pi_lt_one
  have hc10 := h10 p.pi p.pi_pos p.pi_lt_one
  have hc01 := h01 p.pi p.pi_pos p.pi_lt_one
  have hc11 := h11 p.pi p.pi_pos p.pi_lt_one
  have hr0_nonneg : 0 ≤ p.r0 := p.r0_pos.le
  have hr0_compl : 0 ≤ 1 - p.r0 := sub_nonneg.mpr p.r0_lt_one.le
  have hr1_nonneg : 0 ≤ p.r1 := p.r1_pos.le
  have hr1_compl : 0 ≤ 1 - p.r1 := sub_nonneg.mpr p.r1_lt_one.le
  have h1 : (1 - p.r0) * (1 - p.r1) * (c + a₁ * (p.pi - D.treatProb) + a₂ * (-D.p01) +
      a₃ * (-D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ≤
      (1 - p.r0) * (1 - p.r1) * 0 :=
    mul_le_mul_of_nonneg_left hc00 (mul_nonneg hr0_compl hr1_compl)
  have h2 : p.r0 * (1 - p.r1) * (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) - D.p01) +
      a₃ * (-D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ≤
      p.r0 * (1 - p.r1) * (-1) :=
    mul_le_mul_of_nonneg_left hc10 (mul_nonneg hr0_nonneg hr1_compl)
  have h3 : (1 - p.r0) * p.r1 * (c + a₁ * (p.pi - D.treatProb) + a₂ * (-D.p01) +
      a₃ * (p.pi - D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ≤
      (1 - p.r0) * p.r1 * 1 :=
    mul_le_mul_of_nonneg_left hc01 (mul_nonneg hr0_compl hr1_nonneg)
  have h4 : p.r0 * p.r1 * (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) - D.p01) +
      a₃ * (p.pi - D.p11) - b₁ * ((p.pi - D.treatProb) ^ 2 - f)) ≤
      p.r0 * p.r1 * 0 :=
    mul_le_mul_of_nonneg_left hc11 (mul_nonneg hr0_nonneg hr1_nonneg)
  linarith

/-- Specialization of `lpObjective_le_of_dual` when `b₂ = 0` and `(r₀, r₁)` linearity reduces
pointwise verification to the 4 corners `(r₀, r₁) ∈ {0, 1}²` for `π ∈ (0, 1)`. -/
theorem lpObjective_le_of_four_corner_dual {D : ContingencyData} {f g : ℝ}
    {μ : ProbabilityMeasure UnitCube3} (hμ : IsBackgroundLPFeasible D f g μ)
    (c a₁ a₂ a₃ b₁ : ℝ) (hb₁ : 0 ≤ b₁)
    (h00 : ∀ π : ℝ, 0 < π → π < 1 →
      0 ≤ c + a₁ * (π - D.treatProb) + a₂ * (-D.p01) + a₃ * (-D.p11) +
        b₁ * ((π - D.treatProb) ^ 2 - f))
    (h10 : ∀ π : ℝ, 0 < π → π < 1 →
      -1 ≤ c + a₁ * (π - D.treatProb) + a₂ * ((1 - π) - D.p01) + a₃ * (-D.p11) +
        b₁ * ((π - D.treatProb) ^ 2 - f))
    (h01 : ∀ π : ℝ, 0 < π → π < 1 →
      1 ≤ c + a₁ * (π - D.treatProb) + a₂ * (-D.p01) + a₃ * (π - D.p11) +
        b₁ * ((π - D.treatProb) ^ 2 - f))
    (h11 : ∀ π : ℝ, 0 < π → π < 1 →
      0 ≤ c + a₁ * (π - D.treatProb) + a₂ * ((1 - π) - D.p01) + a₃ * (π - D.p11) +
        b₁ * ((π - D.treatProb) ^ 2 - f)) :
    lpObjective μ ≤ c := by
  refine lpObjective_le_of_dual hμ c a₁ a₂ a₃ b₁ 0 hb₁ le_rfl fun p ↦ ?_
  have hc00 := h00 p.pi p.pi_pos p.pi_lt_one
  have hc10 := h10 p.pi p.pi_pos p.pi_lt_one
  have hc01 := h01 p.pi p.pi_pos p.pi_lt_one
  have hc11 := h11 p.pi p.pi_pos p.pi_lt_one
  have hr0_nonneg : 0 ≤ p.r0 := p.r0_pos.le
  have hr0_compl : 0 ≤ 1 - p.r0 := sub_nonneg.mpr p.r0_lt_one.le
  have hr1_nonneg : 0 ≤ p.r1 := p.r1_pos.le
  have hr1_compl : 0 ≤ 1 - p.r1 := sub_nonneg.mpr p.r1_lt_one.le
  have h1 : (1 - p.r0) * (1 - p.r1) * 0 ≤
      (1 - p.r0) * (1 - p.r1) * (c + a₁ * (p.pi - D.treatProb) + a₂ * (-D.p01) +
        a₃ * (-D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f)) :=
    mul_le_mul_of_nonneg_left hc00 (mul_nonneg hr0_compl hr1_compl)
  have h2 : p.r0 * (1 - p.r1) * (-1) ≤
      p.r0 * (1 - p.r1) * (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) - D.p01) +
        a₃ * (-D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f)) :=
    mul_le_mul_of_nonneg_left hc10 (mul_nonneg hr0_nonneg hr1_compl)
  have h3 : (1 - p.r0) * p.r1 * 1 ≤
      (1 - p.r0) * p.r1 * (c + a₁ * (p.pi - D.treatProb) + a₂ * (-D.p01) +
        a₃ * (p.pi - D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f)) :=
    mul_le_mul_of_nonneg_left hc01 (mul_nonneg hr0_compl hr1_nonneg)
  have h4 : p.r0 * p.r1 * 0 ≤
      p.r0 * p.r1 * (c + a₁ * (p.pi - D.treatProb) + a₂ * ((1 - p.pi) - D.p01) +
        a₃ * (p.pi - D.p11) + b₁ * ((p.pi - D.treatProb) ^ 2 - f)) :=
    mul_le_mul_of_nonneg_left hc11 (mul_nonneg hr0_nonneg hr1_nonneg)
  linarith

/-- Finite discrete measure $\sum_{k=0}^{n-1} w_k \delta_{p_k}$ on `UnitCube3` given nonnegative
weights summing to `1`. -/
noncomputable def discreteCubeMeasure {n : ℕ} (w : Fin n → ℝ) (pts : Fin n → UnitCube3) :
    Measure UnitCube3 :=
  ∑ k : Fin n, ENNReal.ofReal (w k) • Measure.dirac (pts k)

theorem isProbabilityMeasure_discreteCubeMeasure {n : ℕ} {w : Fin n → ℝ}
    (hw_nonneg : ∀ k : Fin n, 0 ≤ w k) (hw_sum : ∑ k : Fin n, w k = 1)
    (pts : Fin n → UnitCube3) :
    IsProbabilityMeasure (discreteCubeMeasure w pts) := by
  constructor
  have hterm (k : Fin n) : (ENNReal.ofReal (w k) • Measure.dirac (pts k)) Set.univ =
      ENNReal.ofReal (w k) := by
    rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [discreteCubeMeasure]
  have hsum : ∀ s : Finset (Fin n),
      (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (pts k)) Set.univ =
        ∑ k ∈ s, (ENNReal.ofReal (w k) • Measure.dirac (pts k)) Set.univ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih]
  rw [hsum, Finset.sum_congr rfl fun k _ ↦ hterm k,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nonneg k), hw_sum, ENNReal.ofReal_one]

/-- Exact integration identity for finite discrete probability measures on `UnitCube3`. -/
theorem integral_discreteCubeMeasure {n : ℕ} {w : Fin n → ℝ} (hw_nonneg : ∀ k : Fin n, 0 ≤ w k)
    (pts : Fin n → UnitCube3) (F : UnitCube3 → ℝ) :
    ∫ p : UnitCube3, F p ∂(discreteCubeMeasure w pts) = ∑ k : Fin n, w k * F (pts k) := by
  have hfin (k : Fin n) : Integrable F (ENNReal.ofReal (w k) • Measure.dirac (pts k)) := by
    by_cases hk : ENNReal.ofReal (w k) = 0
    · rw [hk, zero_smul]; exact integrable_zero_measure
    · rw [integrable_smul_measure hk ENNReal.ofReal_ne_top]
      exact integrable_dirac (by simp)
  rw [discreteCubeMeasure, integral_finsetSum_measure (fun k _ ↦ hfin k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nonneg k), smul_eq_mul]

/-- Discrete LP feasibility check reduced to algebraic sums over `Fin n`. -/
theorem discreteCubeMeasure_feasible {n : ℕ} (D : ContingencyData) (f g : ℝ)
    {w : Fin n → ℝ} (hw_nonneg : ∀ k : Fin n, 0 ≤ w k) (hw_sum : ∑ k : Fin n, w k = 1)
    (pts : Fin n → UnitCube3)
    (hp01 : ∑ k : Fin n, w k * ((1 - (pts k).pi) * (pts k).r0) = D.p01)
    (hp11 : ∑ k : Fin n, w k * ((pts k).pi * (pts k).r1) = D.p11)
    (hp00 : ∑ k : Fin n, w k * ((1 - (pts k).pi) * (1 - (pts k).r0)) = D.p00)
    (hp10 : ∑ k : Fin n, w k * ((pts k).pi * (1 - (pts k).r1)) = D.p10)
    (hvp : ∑ k : Fin n, w k * ((pts k).pi - D.treatProb) ^ 2 ≤ f)
    (hvr : ∑ k : Fin n, w k * ((pts k).cubePrognosis - D.outcomeProb) ^ 2 ≤ g) :
    IsBackgroundLPFeasible D f g
      ⟨discreteCubeMeasure w pts,
        isProbabilityMeasure_discreteCubeMeasure hw_nonneg hw_sum pts⟩ := by
  constructor <;> simp only [ProbabilityMeasure.coe_mk, integral_discreteCubeMeasure hw_nonneg]
  · exact hp01
  · exact hp11
  · exact hp00
  · exact hp10
  · exact hvp
  · exact hvr

/-! ### 4. Version Confounding Sensitivity Parameter $K$ and Repaired Interval (Section 3.2) -/

namespace IndividualTrial

variable {Ω Ω₀ Ω₁ : Type*} (T : IndividualTrial Ω Ω₀ Ω₁)

/-- Individual version-confounding bias parameter
$K_i := (r_{i|1} - r_i(1)) - (r_{i|0} - r_i(0))$ (Section 3.2, line 349). -/
noncomputable def versionBias : ℝ :=
  (T.natCondPrognosis true - T.intvPrognosis true) -
    (T.natCondPrognosis false - T.intvPrognosis false)

theorem versionBias_def :
    T.versionBias =
      (T.natCondPrognosis true - T.intvPrognosis true) -
        (T.natCondPrognosis false - T.intvPrognosis false) := by rfl

/-- Under consistency (`0consdef`) and probabilistic assignment, $K_i = 0$. -/
theorem versionBias_eq_zero_of_isConsistent (hcons : T.IsConsistent)
    (hpos : 0 < T.propensity) (hlt : T.propensity < 1) :
    T.versionBias = 0 := by
  have hi := (T.isConsistent_iff_prognosis_eq hpos hlt).mp hcons
  rw [versionBias_def, hi true, hi false, sub_self, sub_self, sub_zero]

end IndividualTrial

namespace PopulationStudy

variable {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*} (P : PopulationStudy N Ω Ω₀ Ω₁)

/-- Population version-confounding sensitivity parameter
$K := \frac{1}{N} \sum_{i=1}^N K_i$ (`senspar2`, eq. 15, line 352). -/
noncomputable def versionBias : ℝ :=
  (∑ i : Fin N, (P.unit i).versionBias) / N

theorem versionBias_def :
    P.versionBias = (∑ i : Fin N, (P.unit i).versionBias) / N := by rfl

/-- Integral representation of $K$ against `popMeasure N`. -/
theorem versionBias_eq_integral :
    P.versionBias = ∫ i, (P.unit i).versionBias ∂(popMeasure N) :=
  (integral_popMeasure _).symm

/-- Exact population decomposition identity $\tau = \psi - K$. -/
theorem causalEstimand_eq_nonCausal_sub_versionBias :
    P.causalEstimand = P.nonCausalEstimand - P.versionBias := by
  rw [causalEstimand_def, nonCausalEstimand_def, versionBias_def, ← sub_div,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [IndividualTrial.versionBias_def]
  ring

/-- **Shifted Causal Identification Interval (`maininterval`, eq. 16, line 358, repaired to `≤`)**:
whenever $L \le \psi \le U$ (e.g. $L = \mathrm{lpMinBound}\,D\,f\,g$ and
$U = \mathrm{lpMaxBound}\,D\,f\,g$), the causal estimand $\tau$ satisfies
$L - K \le \tau \le U - K$. -/
theorem causalEstimand_mem_shifted_bounds {D : ContingencyData} {f g : ℝ}
    (hL : lpMinBound D f g ≤ P.nonCausalEstimand)
    (hU : P.nonCausalEstimand ≤ lpMaxBound D f g) :
    lpMinBound D f g - P.versionBias ≤ P.causalEstimand ∧
      P.causalEstimand ≤ lpMaxBound D f g - P.versionBias := by
  rw [P.causalEstimand_eq_nonCausal_sub_versionBias]
  exact ⟨sub_le_sub_right hL P.versionBias, sub_le_sub_right hU P.versionBias⟩

/-- Strict-interior version of Eq. (16) (`Short.tex:358`): when $L < \psi < U$, the strict
shifted bounds $L - K < \tau < U - K$ hold. -/
theorem causalEstimand_mem_strict_shifted_bounds {D : ContingencyData} {f g : ℝ}
    (hL : lpMinBound D f g < P.nonCausalEstimand)
    (hU : P.nonCausalEstimand < lpMaxBound D f g) :
    lpMinBound D f g - P.versionBias < P.causalEstimand ∧
      P.causalEstimand < lpMaxBound D f g - P.versionBias := by
  rw [P.causalEstimand_eq_nonCausal_sub_versionBias]
  exact ⟨sub_lt_sub_right hL P.versionBias, sub_lt_sub_right hU P.versionBias⟩

/-- Empirical population bridge for `maininterval`: if the empirical pushforward on `UnitCube3`
satisfies `(13)`, then $L - K \le \tau \le U - K$. -/
theorem causalEstimand_mem_lp_shifted_bounds (unitPoint : Fin N → UnitCube3)
    (hpt : ∀ i : Fin N,
      (unitPoint i).pi = (P.unit i).propensity ∧
      (unitPoint i).r0 = (P.unit i).natCondPrognosis false ∧
      (unitPoint i).r1 = (P.unit i).natCondPrognosis true)
    {D : ContingencyData} {f g : ℝ}
    (hfeas : IsBackgroundLPFeasible D f g
      ⟨(PopulationStudy.popMeasure N).map unitPoint, inferInstance⟩) :
    lpMinBound D f g - P.versionBias ≤ P.causalEstimand ∧
      P.causalEstimand ≤ lpMaxBound D f g - P.versionBias := by
  obtain ⟨hL, hU⟩ := P.nonCausalEstimand_mem_bounds unitPoint hpt hfeas
  exact P.causalEstimand_mem_shifted_bounds hL hU

/-- Cornfield-style null implication (positive lower bound, line 360): if $L \le \psi$ and
$\tau = 0$, then $K \ge L$. -/
theorem cornfield_versionBias_lower {D : ContingencyData} {f g : ℝ}
    (hL : lpMinBound D f g ≤ P.nonCausalEstimand) (htau : P.causalEstimand = 0) :
    lpMinBound D f g ≤ P.versionBias := by
  have h := P.causalEstimand_eq_nonCausal_sub_versionBias
  linarith

/-- Cornfield-style null implication (negative upper bound, line 360): if $\psi \le U$ and
$\tau = 0$, then $K \le U$. -/
theorem cornfield_versionBias_upper {D : ContingencyData} {f g : ℝ}
    (hU : P.nonCausalEstimand ≤ lpMaxBound D f g) (htau : P.causalEstimand = 0) :
    P.versionBias ≤ lpMaxBound D f g := by
  have h := P.causalEstimand_eq_nonCausal_sub_versionBias
  linarith

end PopulationStudy

/-! ### 5. Decomposition $K_i = \delta_{i,1} + \delta_{i,2}$ under (`first`) (Section 3.2) -/

namespace IntermediateIso

variable {Ω Ω₀ Ω₁ : Type*} {T : IndividualTrial Ω Ω₀ Ω₁} (h : IntermediateIso T)

/-- Conditional expectation $E(Y_{i,x} \mid X_i = b)$ of the interventional potential outcome
given the transported natural treatment event $\{X_i = b\}$ under (`first`). -/
noncomputable def condPotPrognosis (x b : Bool) : ℝ :=
  match x with
  | false =>
      let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
      ⨍ ω₀ in {ω₀ | h.intvTreatFalse ω₀ = b}, boolToReal (T.potFalse ω₀) ∂T.intvFalse.prob
  | true =>
      let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
      ⨍ ω₁ in {ω₁ | h.intvTreatTrue ω₁ = b}, boolToReal (T.potTrue ω₁) ∂T.intvTrue.prob

theorem condPotPrognosis_false_def (b : Bool) :
    h.condPotPrognosis false b =
      (let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
       ⨍ ω₀ in {ω₀ | h.intvTreatFalse ω₀ = b}, boolToReal (T.potFalse ω₀) ∂T.intvFalse.prob) := by
  rfl

theorem condPotPrognosis_true_def (b : Bool) :
    h.condPotPrognosis true b =
      (let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
       ⨍ ω₁ in {ω₁ | h.intvTreatTrue ω₁ = b}, boolToReal (T.potTrue ω₁) ∂T.intvTrue.prob) := by
  rfl

/-- Law of total expectation on $\Omega_{i,x}$ under (`first`):
$r_i(x) = \pi_i E(Y_{i,x} \mid X_i = 1) + (1 - \pi_i) E(Y_{i,x} \mid X_i = 0)$. -/
theorem intvPrognosis_eq_cond_law_of_total (x : Bool)
    (hpos : 0 < T.propensity) (hlt : T.propensity < 1) :
    T.intvPrognosis x =
      T.propensity * h.condPotPrognosis x true +
        (1 - T.propensity) * h.condPotPrognosis x false := by
  have hpi_t : T.nat.prob.real (T.treatEvent true) = T.propensity := T.propensity_def.symm
  have hpi_f : T.nat.prob.real (T.treatEvent false) = 1 - T.propensity := by
    rw [← T.treatArmProb_def, T.treatArmProb_false]
  cases x
  · let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
    have _ : IsProbabilityMeasure T.intvFalse.prob := T.intvFalse.isProb
    have hs0 : MeasurableSet {ω₀ | h.intvTreatFalse ω₀ = false} :=
      h.measurable_intvTreatFalse (measurableSet_singleton false)
    have hunion : {ω₀ | h.intvTreatFalse ω₀ = true} ∪ {ω₀ | h.intvTreatFalse ω₀ = false} =
        Set.univ := by
      ext ω₀; cases h.intvTreatFalse ω₀ <;> simp
    have hdisj : Disjoint {ω₀ | h.intvTreatFalse ω₀ = true}
        {ω₀ | h.intvTreatFalse ω₀ = false} := by
      rw [Set.disjoint_left]; rintro ω₀ h1 h0
      rw [Set.mem_ofPred_eq] at h1 h0
      rw [h1] at h0; exact Bool.noConfusion h0
    have hint : Integrable (fun ω₀ ↦ boolToReal (T.potFalse ω₀)) T.intvFalse.prob := by
      refine Integrable.of_bound
        (measurable_boolToReal.comp T.measurable_potFalse).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
      exact boolToReal_le_one _
    have hm1 : T.intvFalse.prob.real {ω₀ | h.intvTreatFalse ω₀ = true} = T.propensity := by
      rw [measureReal_def, h.prob_intvTreatFalse_eq true, ← IndividualTrial.treatEvent_def]
      exact hpi_t
    have hm0 : T.intvFalse.prob.real {ω₀ | h.intvTreatFalse ω₀ = false} = 1 - T.propensity := by
      rw [measureReal_def, h.prob_intvTreatFalse_eq false, ← IndividualTrial.treatEvent_def]
      exact hpi_f
    have hset1 : T.propensity * h.condPotPrognosis false true =
        ∫ ω₀ in {ω₀ | h.intvTreatFalse ω₀ = true},
          boolToReal (T.potFalse ω₀) ∂T.intvFalse.prob := by
      rw [condPotPrognosis_false_def, setAverage_eq, smul_eq_mul, ← hm1,
        mul_inv_cancel_left₀ (by rw [hm1]; exact hpos.ne')]
    have hset0 : (1 - T.propensity) * h.condPotPrognosis false false =
        ∫ ω₀ in {ω₀ | h.intvTreatFalse ω₀ = false},
          boolToReal (T.potFalse ω₀) ∂T.intvFalse.prob := by
      rw [condPotPrognosis_false_def, setAverage_eq, smul_eq_mul, ← hm0,
        mul_inv_cancel_left₀ (by rw [hm0]; exact (sub_pos.mpr hlt).ne')]
    rw [IndividualTrial.intvPrognosis_def, hset1, hset0,
      ← setIntegral_union hdisj hs0 hint.integrableOn hint.integrableOn, hunion, setIntegral_univ]
  · let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
    have _ : IsProbabilityMeasure T.intvTrue.prob := T.intvTrue.isProb
    have hs0 : MeasurableSet {ω₁ | h.intvTreatTrue ω₁ = false} :=
      h.measurable_intvTreatTrue (measurableSet_singleton false)
    have hunion : {ω₁ | h.intvTreatTrue ω₁ = true} ∪ {ω₁ | h.intvTreatTrue ω₁ = false} =
        Set.univ := by
      ext ω₁; cases h.intvTreatTrue ω₁ <;> simp
    have hdisj : Disjoint {ω₁ | h.intvTreatTrue ω₁ = true}
        {ω₁ | h.intvTreatTrue ω₁ = false} := by
      rw [Set.disjoint_left]; rintro ω₁ h1 h0
      rw [Set.mem_ofPred_eq] at h1 h0
      rw [h1] at h0; exact Bool.noConfusion h0
    have hint : Integrable (fun ω₁ ↦ boolToReal (T.potTrue ω₁)) T.intvTrue.prob := by
      refine Integrable.of_bound
        (measurable_boolToReal.comp T.measurable_potTrue).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω₁ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
      exact boolToReal_le_one _
    have hm1 : T.intvTrue.prob.real {ω₁ | h.intvTreatTrue ω₁ = true} = T.propensity := by
      rw [measureReal_def, h.prob_intvTreatTrue_eq true, ← IndividualTrial.treatEvent_def]
      exact hpi_t
    have hm0 : T.intvTrue.prob.real {ω₁ | h.intvTreatTrue ω₁ = false} = 1 - T.propensity := by
      rw [measureReal_def, h.prob_intvTreatTrue_eq false, ← IndividualTrial.treatEvent_def]
      exact hpi_f
    have hset1 : T.propensity * h.condPotPrognosis true true =
        ∫ ω₁ in {ω₁ | h.intvTreatTrue ω₁ = true},
          boolToReal (T.potTrue ω₁) ∂T.intvTrue.prob := by
      rw [condPotPrognosis_true_def, setAverage_eq, smul_eq_mul, ← hm1,
        mul_inv_cancel_left₀ (by rw [hm1]; exact hpos.ne')]
    have hset0 : (1 - T.propensity) * h.condPotPrognosis true false =
        ∫ ω₁ in {ω₁ | h.intvTreatTrue ω₁ = false},
          boolToReal (T.potTrue ω₁) ∂T.intvTrue.prob := by
      rw [condPotPrognosis_true_def, setAverage_eq, smul_eq_mul, ← hm0,
        mul_inv_cancel_left₀ (by rw [hm0]; exact (sub_pos.mpr hlt).ne')]
    rw [IndividualTrial.intvPrognosis_def, hset1, hset0,
      ← setIntegral_union hdisj hs0 hint.integrableOn hint.integrableOn, hunion, setIntegral_univ]

/-- Individual inconsistency bias $\delta_{i,1}$ (`AAA`, eq. 18, lines 399–400):
$\delta_{i,1} := \pi_i(r_{i|1} - E(Y_{i,1} \mid X_i = 1)) -
(1 - \pi_i)(r_{i|0} - E(Y_{i,0} \mid X_i = 0))$. -/
noncomputable def inconsistencyBias : ℝ :=
  T.propensity * (T.natCondPrognosis true - h.condPotPrognosis true true) -
    (1 - T.propensity) * (T.natCondPrognosis false - h.condPotPrognosis false false)

theorem inconsistencyBias_def :
    h.inconsistencyBias =
      T.propensity * (T.natCondPrognosis true - h.condPotPrognosis true true) -
        (1 - T.propensity) * (T.natCondPrognosis false - h.condPotPrognosis false false) := by
  rfl

/-- Individual expected effect of versions on outcome prognosis $\delta_{i,2}$ (`BBB`, eq. 19,
lines 404–405):
$\delta_{i,2} := (1 - \pi_i)(r_{i|1} - E(Y_{i,1} \mid X_i = 0)) -
\pi_i(r_{i|0} - E(Y_{i,0} \mid X_i = 1))$. -/
noncomputable def versionEffectBias : ℝ :=
  (1 - T.propensity) * (T.natCondPrognosis true - h.condPotPrognosis true false) -
    T.propensity * (T.natCondPrognosis false - h.condPotPrognosis false true)

theorem versionEffectBias_def :
    h.versionEffectBias =
      (1 - T.propensity) * (T.natCondPrognosis true - h.condPotPrognosis true false) -
        T.propensity * (T.natCondPrognosis false - h.condPotPrognosis false true) := by rfl

/-- **Four-term decomposition (`AA`–`DD`, eq. 17a–d, lines 369–377)** under (`first`) and
$0 < \pi_i < 1$. -/
theorem versionBias_eq_four_terms (hpos : 0 < T.propensity) (hlt : T.propensity < 1) :
    T.versionBias =
      T.propensity * (T.natCondPrognosis true - h.condPotPrognosis true true) -
        (1 - T.propensity) * (T.natCondPrognosis false - h.condPotPrognosis false false) +
        (1 - T.propensity) * (T.natCondPrognosis true - h.condPotPrognosis true false) -
        T.propensity * (T.natCondPrognosis false - h.condPotPrognosis false true) := by
  rw [IndividualTrial.versionBias_def, h.intvPrognosis_eq_cond_law_of_total true hpos hlt,
    h.intvPrognosis_eq_cond_law_of_total false hpos hlt]
  ring

/-- **Main decomposition $K_i = \delta_{i,1} + \delta_{i,2}$ (Section 3.2, line 407)** under
(`first`) and $0 < \pi_i < 1$. -/
theorem versionBias_eq_add_decomposition (hpos : 0 < T.propensity) (hlt : T.propensity < 1) :
    T.versionBias = h.inconsistencyBias + h.versionEffectBias := by
  rw [h.versionBias_eq_four_terms hpos hlt, inconsistencyBias, versionEffectBias]
  ring

/-- Sign criterion for $\delta_{i,2}$ (used in Section 4.1 Golf & Section 4.3 Vaccines, lines 441
and 509): if $r_{i|1} > E(Y_{i,1} \mid X_i = 0)$ and $r_{i|0} < E(Y_{i,0} \mid X_i = 1)$ and
$0 < \pi_i < 1$, then $\delta_{i,2} > 0$. -/
theorem versionEffectBias_pos_of_asymmetry (hpos : 0 < T.propensity) (hlt : T.propensity < 1)
    (h1 : h.condPotPrognosis true false < T.natCondPrognosis true)
    (h0 : T.natCondPrognosis false < h.condPotPrognosis false true) :
    0 < h.versionEffectBias := by
  unfold versionEffectBias
  have ht1 : 0 < (1 - T.propensity) * (T.natCondPrognosis true - h.condPotPrognosis true false) :=
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h1)
  have ht2 : T.propensity * (T.natCondPrognosis false - h.condPotPrognosis false true) < 0 :=
    mul_neg_of_pos_of_neg hpos (sub_neg.mpr h0)
  linarith

/-- Non-negative lower bound on $\delta_{i,2}$ from asymmetric version effects. -/
theorem versionEffectBias_ge_of_bounds {a b : ℝ} (hpos : 0 ≤ T.propensity) (hlt : T.propensity ≤ 1)
    (ha : a ≤ T.natCondPrognosis true - h.condPotPrognosis true false)
    (hb : T.natCondPrognosis false - h.condPotPrognosis false true ≤ b) :
    (1 - T.propensity) * a - T.propensity * b ≤ h.versionEffectBias := by
  unfold versionEffectBias
  have ht1 : (1 - T.propensity) * a ≤
      (1 - T.propensity) * (T.natCondPrognosis true - h.condPotPrognosis true false) :=
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hlt)
  have ht2 : T.propensity * (T.natCondPrognosis false - h.condPotPrognosis false true) ≤
      T.propensity * b :=
    mul_le_mul_of_nonneg_left hb hpos
  linarith

/-- Under non-collapsing interventional stage-`1` version unconfounding
(`IntermediateIso.IsInterventionalVersionUnconfounded`) and $0 < \pi_i < 1$,
$E(Y_{i,x} \mid X_i = b) = r_i(x)$ for all $x, b \in \{0, 1\}$. -/
theorem condPotPrognosis_eq_intvPrognosis_of_isInterventionalVersionUnconfounded
    (hunc : h.IsInterventionalVersionUnconfounded) (hpos : 0 < T.propensity)
    (hlt : T.propensity < 1) (x b : Bool) :
    h.condPotPrognosis x b = T.intvPrognosis x := by
  have hb_ne : T.nat.prob.real (T.treatEvent b) ≠ 0 := by
    rw [← T.treatArmProb_def]
    cases b
    · rw [T.treatArmProb_false]; exact (sub_pos.mpr hlt).ne'
    · rw [T.treatArmProb_true]; exact hpos.ne'
  cases x
  · let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
    have _ : IsProbabilityMeasure T.intvFalse.prob := T.intvFalse.isProb
    have _ : SigmaFinite (T.intvFalse.prob.trim T.intvFalse.hm₁₂) :=
      (isFiniteMeasure_trim T.intvFalse.hm₁₂).toSigmaFinite
    have hint : Integrable (boolToReal ∘ T.potFalse) T.intvFalse.prob := by
      refine Integrable.of_bound
        (measurable_boolToReal.comp T.measurable_potFalse).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
      exact boolToReal_le_one _
    have hS_m₁ : MeasurableSet[T.intvFalse.m₁] {ω₀ | h.intvTreatFalse ω₀ = b} :=
      h.measurable_intvTreatFalse_m₁ (measurableSet_singleton b)
    have hS_comap :
        MeasurableSet[MeasurableSpace.comap h.intvTreatFalse inferInstance]
          {ω₀ | h.intvTreatFalse ω₀ = b} :=
      ⟨{b}, measurableSet_singleton b, rfl⟩
    have hprob_b :
        T.intvFalse.prob.real {ω₀ | h.intvTreatFalse ω₀ = b} =
          T.nat.prob.real (T.treatEvent b) := by
      simp only [measureReal_def, IndividualTrial.treatEvent_def]
      exact congrArg ENNReal.toReal (h.prob_intvTreatFalse_eq b)
    have hprob_ne : T.intvFalse.prob.real {ω₀ | h.intvTreatFalse ω₀ = b} ≠ 0 := by
      rw [hprob_b]; exact hb_ne
    let R := condExp T.intvFalse.m₁ T.intvFalse.prob (boolToReal ∘ T.potFalse)
    have hR_int : Integrable R T.intvFalse.prob := integrable_condExp
    have hind : IndepFun h.intvTreatFalse R T.intvFalse.prob :=
      (h.isInterventionalVersionUnconfounded_def.mp hunc).1.symm
    have hset :
        ∫ ω₀ in {ω₀ | h.intvTreatFalse ω₀ = b}, R ω₀ ∂T.intvFalse.prob =
          ∫ ω₀ in {ω₀ | h.intvTreatFalse ω₀ = b},
            boolToReal (T.potFalse ω₀) ∂T.intvFalse.prob :=
      setIntegral_condExp T.intvFalse.hm₁₂ hint hS_m₁
    have hind_int := Indep.setIntegral_eq_smul (f := id) h.measurable_intvTreatFalse.comap_le
      hind hR_int.aemeasurable hS_comap
      hR_int.aestronglyMeasurable.aestronglyMeasurable_id_map
    dsimp only [id_eq] at hind_int
    rw [condPotPrognosis_false_def, setAverage_eq, ← hset, hind_int, inv_smul_smul₀ hprob_ne,
      integral_condExp T.intvFalse.hm₁₂]
    exact (T.intvPrognosis_def false).symm
  · let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
    have _ : IsProbabilityMeasure T.intvTrue.prob := T.intvTrue.isProb
    have _ : SigmaFinite (T.intvTrue.prob.trim T.intvTrue.hm₁₂) :=
      (isFiniteMeasure_trim T.intvTrue.hm₁₂).toSigmaFinite
    have hint : Integrable (boolToReal ∘ T.potTrue) T.intvTrue.prob := by
      refine Integrable.of_bound
        (measurable_boolToReal.comp T.measurable_potTrue).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω₁ ↦ ?_)
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg _)]
      exact boolToReal_le_one _
    have hS_m₁ : MeasurableSet[T.intvTrue.m₁] {ω₁ | h.intvTreatTrue ω₁ = b} :=
      h.measurable_intvTreatTrue_m₁ (measurableSet_singleton b)
    have hS_comap :
        MeasurableSet[MeasurableSpace.comap h.intvTreatTrue inferInstance]
          {ω₁ | h.intvTreatTrue ω₁ = b} :=
      ⟨{b}, measurableSet_singleton b, rfl⟩
    have hprob_b :
        T.intvTrue.prob.real {ω₁ | h.intvTreatTrue ω₁ = b} =
          T.nat.prob.real (T.treatEvent b) := by
      simp only [measureReal_def, IndividualTrial.treatEvent_def]
      exact congrArg ENNReal.toReal (h.prob_intvTreatTrue_eq b)
    have hprob_ne : T.intvTrue.prob.real {ω₁ | h.intvTreatTrue ω₁ = b} ≠ 0 := by
      rw [hprob_b]; exact hb_ne
    let R := condExp T.intvTrue.m₁ T.intvTrue.prob (boolToReal ∘ T.potTrue)
    have hR_int : Integrable R T.intvTrue.prob := integrable_condExp
    have hind : IndepFun h.intvTreatTrue R T.intvTrue.prob :=
      (h.isInterventionalVersionUnconfounded_def.mp hunc).2.symm
    have hset :
        ∫ ω₁ in {ω₁ | h.intvTreatTrue ω₁ = b}, R ω₁ ∂T.intvTrue.prob =
          ∫ ω₁ in {ω₁ | h.intvTreatTrue ω₁ = b},
            boolToReal (T.potTrue ω₁) ∂T.intvTrue.prob :=
      setIntegral_condExp T.intvTrue.hm₁₂ hint hS_m₁
    have hind_int := Indep.setIntegral_eq_smul (f := id) h.measurable_intvTreatTrue.comap_le
      hind hR_int.aemeasurable hS_comap
      hR_int.aestronglyMeasurable.aestronglyMeasurable_id_map
    dsimp only [id_eq] at hind_int
    rw [condPotPrognosis_true_def, setAverage_eq, ← hset, hind_int, inv_smul_smul₀ hprob_ne,
      integral_condExp T.intvTrue.hm₁₂]
    exact (T.intvPrognosis_def true).symm

/-- Under `IntermediateIso.IsInterventionalVersionUnconfounded` and consistency (`IsConsistent`),
inconsistency bias $\delta_{i,1}$, version-effect bias $\delta_{i,2}$, and total version bias
$K_i$ all vanish without forcing $\tau_i = 0$ or $\psi_i = 0$. -/
theorem versionBias_eq_zero_of_isInterventionalVersionUnconfounded_of_isConsistent
    (hunc : h.IsInterventionalVersionUnconfounded) (hcons : T.IsConsistent)
    (hpos : 0 < T.propensity) (hlt : T.propensity < 1) :
    h.inconsistencyBias = 0 ∧ h.versionEffectBias = 0 ∧ T.versionBias = 0 := by
  have hK : T.versionBias = 0 := T.versionBias_eq_zero_of_isConsistent hcons hpos hlt
  have hr := (T.isConsistent_iff_prognosis_eq hpos hlt).mp hcons
  have hcf0 := h.condPotPrognosis_eq_intvPrognosis_of_isInterventionalVersionUnconfounded hunc
    hpos hlt false false
  have hcf1 := h.condPotPrognosis_eq_intvPrognosis_of_isInterventionalVersionUnconfounded hunc
    hpos hlt false true
  have hct0 := h.condPotPrognosis_eq_intvPrognosis_of_isInterventionalVersionUnconfounded hunc
    hpos hlt true false
  have hct1 := h.condPotPrognosis_eq_intvPrognosis_of_isInterventionalVersionUnconfounded hunc
    hpos hlt true true
  refine ⟨?_, ?_, hK⟩
  · rw [inconsistencyBias_def, hr true, hr false, hct1, hcf0]
    ring
  · rw [versionEffectBias_def, hr true, hr false, hct0, hcf1]
    ring

end IntermediateIso

end Papers.arxiv_2512_21379

end
