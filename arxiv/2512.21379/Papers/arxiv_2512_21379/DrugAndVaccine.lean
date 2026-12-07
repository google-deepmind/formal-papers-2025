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

public import Papers.arxiv_2512_21379.Applications

import Mathlib.Tactic

/-!
# Marijuana and Vaccine Applications (`arXiv:2512.21379v1`, Sections 4.2–4.3)

This module formalizes Section 4.2 ("Does marijuana cause hard drug use?", Table 2) and
Section 4.3 ("On the effectiveness of vaccines", Table 3) of Brian Knaeble, Qinyun Lin,
Erich Kummerfeld, and Kenneth A. Frank,
*"Sensitivity Analysis of the Consistency Assumption"* (`arXiv:2512.21379v1`).

## Main declarations

- **Section 4.2 — Marijuana and hard drug use (PATH study, Table 2)**:
  - `Papers.arxiv_2512_21379.drugData`, `drugF`, `drugG`, `drugData_relativeRisk_bounds`
    ($RR = 613369 / 53998 \in (113/10, 115/10)$, matching $RR \approx 11.4$).
  - `Papers.arxiv_2512_21379.seven_fiftieths_le_lpMinBound_drug` ($0 < 7/50 \le L$),
    `lpMinBound_drug_le` ($L \le 4/25 = 0.16$), `lpMaxBound_drug_ge` ($0.515 = 103/200 \le U$),
    and `lpMaxBound_drug_le` ($U \le 53/100 = 0.53$), bracketing the paper's $0 < L \approx 0.15 \le
    \psi \le 0.52 \approx U$.
  - `Papers.arxiv_2512_21379.drugTrial`, `drugTrialIso`, `drugTrial_inconsistency_confounding`:
    concrete trial with $\delta_{i,1} \neq 0$, null causal effect $\tau_i = 0$, and $K_i = 3/5 \ge
    15/100$.
- **Section 4.3 — Vaccine effectiveness (BNT162b2 trial, Table 3)**:
  - `Papers.arxiv_2512_21379.vaccineData`, `vaccineData_treatedRisk`, `vaccineData_controlRisk`,
    `vaccineData_relativeRisk`, `vaccineData_riskDiff_eq`, and Counterexample 3
    `vaccineData_riskDiff_ne_neg_sixty_four_ten_thousandths` ($\mathrm{RD} = -4357/614495 \approx
    -0.709\%$ vs rounded $-0.64\%$).
  - `Papers.arxiv_2512_21379.lpBounds_vaccine_eq_riskDiff` and double-blind identification
    `causalEstimand_eq_vaccine_riskDiff_of_doubleBlind`.
  - `Papers.arxiv_2512_21379.bias_toward_null_of_open_label_order`,
    `vaccineOpenLabelTrial`, and `vaccineOpenLabelTrial_properties` ($\delta_{i,1} = 0$,
    $\delta_{i,2} > 0$, $\psi_i = 0$, $\tau_i < 0$).

## Source correspondence

Source: `Short.tex` (`arXiv:2512.21379v1`), Section 4.2
(lines 457–480) and Section 4.3 (lines 481–509), under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_21379

/-! ### 1. Section 4.2: Marijuana and Hard Drug Use (Table 2) -/

/-- Contingency table data from Table 2 (`Short.tex:464–474`, $N = 6{,}605$):
`p01 = 114/6605`, `p11 = 978/6605`, `p00 = 3649/6605`, `p10 = 1864/6605`. -/
noncomputable def drugData : ContingencyData where
  p01 := 114 / 6605
  p11 := 978 / 6605
  p00 := 3649 / 6605
  p10 := 1864 / 6605
  p01_nonneg := by norm_num
  p11_nonneg := by norm_num
  p00_nonneg := by norm_num
  p10_nonneg := by norm_num
  sum_eq_one := by norm_num

/-- Treatment variance bound $f = 0.03 = 3/100$ from twin discordance (`Short.tex:477`). -/
noncomputable def drugF : ℝ := 3 / 100

/-- Outcome prognosis variance bound $g = 0.04 = 4/100$ from twin discordance (`Short.tex:477`). -/
noncomputable def drugG : ℝ := 4 / 100

theorem drugData_treatProb : drugData.treatProb = 2842 / 6605 := by
  rw [ContingencyData.treatProb_def, drugData]; norm_num

theorem drugData_outcomeProb : drugData.outcomeProb = 1092 / 6605 := by
  rw [ContingencyData.outcomeProb_def, drugData]; norm_num

theorem drugData_treatedRisk : drugData.treatedRisk = 978 / 2842 := by
  rw [ContingencyData.treatedRisk_def, drugData_treatProb, drugData]; norm_num

theorem drugData_controlRisk : drugData.controlRisk = 114 / 3763 := by
  rw [ContingencyData.controlRisk_def, drugData_treatProb, drugData]; norm_num

/-- Exact Table 2 relative risk $RR = 613369 / 53998 \approx 11.359 \in (11.3, 11.5)$
(`Short.tex:459`: $RR \approx 11.4$). -/
theorem drugData_relativeRisk : drugData.relativeRisk = 613369 / 53998 := by
  rw [ContingencyData.relativeRisk_def, drugData_treatedRisk, drugData_controlRisk]; norm_num

theorem drugData_relativeRisk_bounds :
    (113 / 10 : ℝ) < drugData.relativeRisk ∧ drugData.relativeRisk < 115 / 10 := by
  rw [drugData_relativeRisk]; constructor <;> norm_num

private theorem drug_quartic_one_nonneg {π : ℝ} (hπ : 89 / 250 ≤ π) :
    let p01 : ℝ := 114 / 6605
    let p11 : ℝ := 978 / 6605
    let px : ℝ := 2842 / 6605
    let py : ℝ := 1092 / 6605
    let f : ℝ := 3 / 100
    let g : ℝ := 4 / 100
    let a1 : ℝ := -(83 / 100)
    let a2 : ℝ := -(201 / 100)
    let a3 : ℝ := 473 / 200
    let b1 : ℝ := 88 / 25
    let b2 : ℝ := 67 / 50
    let c : ℝ := 7 / 50
    let Q : ℝ := -c - a1 * (π - px) + a2 * p01 + a3 * p11 + b1 * ((π - px) ^ 2 - f) - b2 * g
    0 ≤ -(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) + 4 * b2 * π ^ 2 * Q := by
  intro p01 p11 px py f g a1 a2 a3 b1 b2 c Q
  set t : ℝ := π - 89 / 250
  have ht : 0 ≤ t := sub_nonneg.mpr hπ
  have hπ_eq : π = t + 89 / 250 := by ring
  have hid :
      -(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) + 4 * b2 * π ^ 2 * Q =
        (9907 / 1000) * (t ^ 2 - 21 / 1000) ^ 2 +
          (15045 / 1000) * t * (t - 128 / 1000) ^ 2 +
          (394298428445794239 / 136331328125000000000) +
          (640944162580551 / 136331328125000000) * t +
          (2841250504677 / 1090650625000000) * t ^ 2 +
          (28345143 / 825625000) * t ^ 3 +
          (44801 / 5000) * t ^ 4 := by
    rw [hπ_eq]
    dsimp only [Q, p01, p11, px, py, f, g, a1, a2, a3, b1, b2, c]
    ring
  rw [hid]
  have hs1 : 0 ≤ (9907 / 1000 : ℝ) * (t ^ 2 - 21 / 1000) ^ 2 := by positivity
  have hs2 : 0 ≤ (15045 / 1000 : ℝ) * t * (t - 128 / 1000) ^ 2 := by positivity
  have hp1 : 0 ≤ (640944162580551 / 136331328125000000 : ℝ) * t := by positivity
  have hp2 : 0 ≤ (2841250504677 / 1090650625000000 : ℝ) * t ^ 2 := by positivity
  have hp3 : 0 ≤ (28345143 / 825625000 : ℝ) * t ^ 3 := by positivity
  have hp4 : 0 ≤ (44801 / 5000 : ℝ) * t ^ 4 := by positivity
  linarith

private theorem drug_quartic_two_nonneg {π : ℝ} (hπ : 16 / 25 ≤ π) :
    let p01 : ℝ := 114 / 6605
    let p11 : ℝ := 978 / 6605
    let px : ℝ := 2842 / 6605
    let py : ℝ := 1092 / 6605
    let f : ℝ := 3 / 100
    let g : ℝ := 4 / 100
    let a1 : ℝ := -(83 / 100)
    let a2 : ℝ := -(201 / 100)
    let a3 : ℝ := 473 / 200
    let b1 : ℝ := 88 / 25
    let b2 : ℝ := 67 / 50
    let c : ℝ := 7 / 50
    let Q : ℝ := -c - a1 * (π - px) + a2 * p01 + a3 * p11 + b1 * ((π - px) ^ 2 - f) - b2 * g
    0 ≤ -(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) + 4 * b2 * π ^ 2 * Q +
      4 * b2 * π ^ 2 * (-1 - a2 * (1 - π)) - 4 * b2 * π * (1 - a3 * π) * (1 - π) := by
  intro p01 p11 px py f g a1 a2 a3 b1 b2 c Q
  set t : ℝ := π - 16 / 25
  have ht : 0 ≤ t := sub_nonneg.mpr hπ
  have hπ_eq : π = t + 16 / 25 := by ring
  have hid :
      -(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) + 4 * b2 * π ^ 2 * Q +
          4 * b2 * π ^ 2 * (-1 - a2 * (1 - π)) - 4 * b2 * π * (1 - a3 * π) * (1 - π) =
        (1839 / 100) * (t ^ 2 + (285 / 1000) * t - 109 / 1000) ^ 2 +
          (2555 / 1000) * t * (t - 266 / 1000) ^ 2 +
          (1276597871537337 / 109065062500000000) +
          (1162869679949 / 136331328125000) * t +
          (2382205847557 / 174504100000000) * t ^ 2 +
          (8312703 / 330250000) * t ^ 3 +
          (1193 / 2500) * t ^ 4 := by
    rw [hπ_eq]
    dsimp only [Q, p01, p11, px, py, f, g, a1, a2, a3, b1, b2, c]
    ring
  rw [hid]
  have hs1 : 0 ≤ (1839 / 100 : ℝ) * (t ^ 2 + (285 / 1000) * t - 109 / 1000) ^ 2 := by positivity
  have hs2 : 0 ≤ (2555 / 1000 : ℝ) * t * (t - 266 / 1000) ^ 2 := by positivity
  have hp1 : 0 ≤ (1162869679949 / 136331328125000 : ℝ) * t := by positivity
  have hp2 : 0 ≤ (2382205847557 / 174504100000000 : ℝ) * t ^ 2 := by positivity
  have hp3 : 0 ≤ (8312703 / 330250000 : ℝ) * t ^ 3 := by positivity
  have hp4 : 0 ≤ (1193 / 2500 : ℝ) * t ^ 4 := by positivity
  linarith

private theorem drug_lower_dual_pointwise (p : UnitCube3) :
    (7 / 50 : ℝ) + (-(83 / 100)) * (p.pi - drugData.treatProb) +
      (-(201 / 100)) * ((1 - p.pi) * p.r0 - drugData.p01) +
      (473 / 200) * (p.pi * p.r1 - drugData.p11) -
      (88 / 25) * ((p.pi - drugData.treatProb) ^ 2 - drugF) -
      (67 / 50) * ((p.cubePrognosis - drugData.outcomeProb) ^ 2 - drugG) ≤
      p.r1 - p.r0 := by
  rw [drugData_treatProb, drugData_outcomeProb, UnitCube3.cubePrognosis_def, drugF, drugG,
    drugData]
  dsimp only
  set π : ℝ := p.pi
  set r₀ : ℝ := p.r0
  set r₁ : ℝ := p.r1
  have hπ0 : 0 < π := p.pi_pos
  have hr0_0 : 0 < r₀ := p.r0_pos
  have hr0_1 : r₀ < 1 := p.r0_lt_one
  have hr1_0 : 0 < r₁ := p.r1_pos
  set p01 : ℝ := 114 / 6605
  set p11 : ℝ := 978 / 6605
  set px : ℝ := 2842 / 6605
  set py : ℝ := 1092 / 6605
  set f : ℝ := 3 / 100
  set g : ℝ := 4 / 100
  set a1 : ℝ := -(83 / 100)
  set a2 : ℝ := -(201 / 100)
  set a3 : ℝ := 473 / 200
  set b1 : ℝ := 88 / 25
  set b2 : ℝ := 67 / 50
  set c : ℝ := 7 / 50
  set Q : ℝ := -c - a1 * (π - px) + a2 * p01 + a3 * p11 + b1 * ((π - px) ^ 2 - f) - b2 * g
  suffices hgoal :
      0 ≤ b2 * (π * r₁ + (1 - π) * r₀ - py) ^ 2 +
        (1 - a3 * π) * r₁ + (-1 - a2 * (1 - π)) * r₀ + Q by
    linarith
  by_cases hπ : π ≤ 89 / 250
  · have hsq : 0 ≤ b2 * (π * r₁ + (1 - π) * r₀) ^ 2 := by positivity
    have hcr1 : 0 ≤ (1 - (a3 + 2 * b2 * py) * π) * r₁ := by
      refine mul_nonneg ?_ hr1_0.le
      dsimp only [a3, b2, py]; linarith
    have hcr0 : 0 ≤ (-1 + (-a2 - 2 * b2 * py) * (1 - π)) * r₀ := by
      refine mul_nonneg ?_ hr0_0.le
      dsimp only [a2, b2, py]; linarith
    have hquad : 0 ≤ b2 * py ^ 2 + Q := by
      dsimp only [Q, p01, p11, px, py, f, g, a1, a2, a3, b1, b2, c]
      nlinarith [sq_nonneg (π - 29 / 100)]
    linarith
  · push Not at hπ
    have hπ_ge : 89 / 250 ≤ π := hπ.le
    set u : ℝ := π * r₁ + (1 - π) * r₀ - py
    set cr0 : ℝ := -1 - a2 * (1 - π) - ((1 - a3 * π) / π) * (1 - π)
    have hdenom_pos : 0 < 4 * b2 * π ^ 2 := by
      dsimp only [b2]; positivity
    have hsq_u : 0 ≤ b2 * (u + (1 - a3 * π) / (2 * b2 * π)) ^ 2 := by positivity
    have hdecomp :
        b2 * (π * r₁ + (1 - π) * r₀ - py) ^ 2 + (1 - a3 * π) * r₁ +
            (-1 - a2 * (1 - π)) * r₀ + Q =
          b2 * (u + (1 - a3 * π) / (2 * b2 * π)) ^ 2 +
            (-(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) + 4 * b2 * π ^ 2 * Q) /
              (4 * b2 * π ^ 2) + cr0 * r₀ := by
      have hb2_ne : b2 ≠ 0 := by dsimp only [b2]; norm_num
      have hπ_ne : π ≠ 0 := hπ0.ne'
      dsimp only [u, cr0]
      field_simp
      ring
    rw [hdecomp]
    by_cases hcr : 0 ≤ cr0
    · have h1 : 0 ≤ (-(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) +
          4 * b2 * π ^ 2 * Q) / (4 * b2 * π ^ 2) :=
        div_nonneg (drug_quartic_one_nonneg hπ_ge) hdenom_pos.le
      have h2 : 0 ≤ cr0 * r₀ := mul_nonneg hcr hr0_0.le
      linarith
    · push Not at hcr
      have hπ_cr : π * cr0 < 0 := mul_neg_of_pos_of_neg hπ0 hcr
      have hπ_cr_id : π * cr0 = -((35 * π ^ 2 - 35 * π + 8) / 8) := by
        have hπ_ne : π ≠ 0 := hπ0.ne'
        dsimp only [cr0, a2, a3]
        field_simp
        ring
      have hquad_pos : 0 < 35 * π ^ 2 - 35 * π + 8 := by linarith
      have hπ_1625 : 16 / 25 ≤ π := by
        by_contra hlt
        push Not at hlt
        have hprod : 0 ≤ (π - 89 / 250) * (16 / 25 - π) :=
          mul_nonneg (sub_nonneg.mpr hπ_ge) (sub_nonneg.mpr hlt.le)
        nlinarith
      have hcr_r0 : cr0 ≤ cr0 * r₀ := by
        have h1 : cr0 * 1 ≤ cr0 * r₀ := mul_le_mul_of_nonpos_left hr0_1.le hcr.le
        simpa using h1
      have hrem_id :
          (-(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) + 4 * b2 * π ^ 2 * Q) /
              (4 * b2 * π ^ 2) + cr0 =
            (-(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) + 4 * b2 * π ^ 2 * Q +
              4 * b2 * π ^ 2 * (-1 - a2 * (1 - π)) - 4 * b2 * π * (1 - a3 * π) * (1 - π)) /
              (4 * b2 * π ^ 2) := by
        have hb2_ne : b2 ≠ 0 := by dsimp only [b2]; norm_num
        have hπ_ne : π ≠ 0 := hπ0.ne'
        dsimp only [cr0]
        field_simp
        ring
      have hnum_nonneg := drug_quartic_two_nonneg hπ_1625
      have hdiv_nonneg :
          0 ≤ (-(1 - a3 * π) ^ 2 + 4 * b2 * py * π * (1 - a3 * π) + 4 * b2 * π ^ 2 * Q) /
            (4 * b2 * π ^ 2) + cr0 := by
        rw [hrem_id]
        exact div_nonneg hnum_nonneg hdenom_pos.le
      linarith

private noncomputable def drugMinWeights : Fin 3 → ℝ :=
  ![90853 / 174372, 402113 / 1089825, 11 / 100]

private noncomputable def drugMinPts : Fin 3 → UnitCube3 :=
  ![UnitCube3.mk (31 / 100) (34899 / 20880100) (1 / 500) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    UnitCube3.mk (19 / 40) (34899 / 20880100) (1288143557 / 2343218500) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    UnitCube3.mk (17 / 20) (99 / 100) (1288143557 / 2343218500) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

private theorem drugMinWeights_nonneg : ∀ k : Fin 3, 0 ≤ drugMinWeights k := by
  intro k; fin_cases k <;> simp [drugMinWeights] <;> norm_num

private theorem drugMinWeights_sum : ∑ k : Fin 3, drugMinWeights k = 1 := by
  norm_num [Fin.sum_univ_three, drugMinWeights]

private theorem drugMinWitness_feasible :
    IsBackgroundLPFeasible drugData drugF drugG
      ⟨discreteCubeMeasure drugMinWeights drugMinPts,
        isProbabilityMeasure_discreteCubeMeasure drugMinWeights_nonneg drugMinWeights_sum
          drugMinPts⟩ := by
  refine discreteCubeMeasure_feasible drugData drugF drugG
    drugMinWeights_nonneg drugMinWeights_sum drugMinPts ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [Fin.sum_univ_three, drugMinWeights, drugMinPts, drugData]
  · norm_num [Fin.sum_univ_three, drugMinWeights, drugMinPts, drugData]
  · norm_num [Fin.sum_univ_three, drugMinWeights, drugMinPts, drugData]
  · norm_num [Fin.sum_univ_three, drugMinWeights, drugMinPts, drugData]
  · rw [drugData_treatProb, drugF]
    norm_num [Fin.sum_univ_three, drugMinWeights, drugMinPts]
  · rw [drugData_outcomeProb, drugG]
    norm_num [Fin.sum_univ_three, drugMinWeights, drugMinPts, UnitCube3.cubePrognosis_def]

/-- **Section 4.2 Strictly Positive Lower Bound (Eq. (20), `Short.tex:478`)**:
$0 < 7/50 \le L \le 4/25$ ($0.14 \le L \le 0.16$, bracketing $L \approx 0.15$). -/
theorem seven_fiftieths_le_lpMinBound_drug :
    (7 / 50 : ℝ) ≤ lpMinBound drugData drugF drugG := by
  refine le_lpMinBound ⟨_, drugMinWitness_feasible⟩ fun μ hμ ↦ ?_
  exact lpObjective_ge_of_dual hμ (7 / 50) (-(83 / 100)) (-(201 / 100)) (473 / 200)
    (88 / 25) (67 / 50) (by norm_num) (by norm_num) drug_lower_dual_pointwise

theorem lpMinBound_drug_le : lpMinBound drugData drugF drugG ≤ 4 / 25 := by
  have hle := lpMinBound_le_lpObjective drugMinWitness_feasible
  have hobj :
      lpObjective ⟨discreteCubeMeasure drugMinWeights drugMinPts,
        isProbabilityMeasure_discreteCubeMeasure drugMinWeights_nonneg drugMinWeights_sum
          drugMinPts⟩ =
        ∑ k : Fin 3, drugMinWeights k * ((drugMinPts k).r1 - (drugMinPts k).r0) :=
    (lpObjective_def _).trans (integral_discreteCubeMeasure drugMinWeights_nonneg drugMinPts _)
  have hval : ∑ k : Fin 3, drugMinWeights k * ((drugMinPts k).r1 - (drugMinPts k).r0) =
      49753801379218631 / 323160434755219250 := by
    norm_num [Fin.sum_univ_three, drugMinWeights, drugMinPts]
  exact (hle.trans hobj.le).trans (by rw [hval]; norm_num)

private noncomputable def drugMaxWeights : Fin 3 → ℝ :=
  ![17 / 1000, 115575551 / 220607000, 10128113 / 22060700]

private noncomputable def drugMaxPts : Fin 3 → UnitCube3 :=
  ![UnitCube3.mk (1 / 10) (99 / 100) (99 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    UnitCube3.mk (14 / 50) (2790813 / 732388700) (99 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    UnitCube3.mk (307 / 500) (2790813 / 732388700) (1281878409 / 310933069100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

private theorem drugMaxWeights_nonneg : ∀ k : Fin 3, 0 ≤ drugMaxWeights k := by
  intro k; fin_cases k <;> simp [drugMaxWeights] <;> norm_num

private theorem drugMaxWeights_sum : ∑ k : Fin 3, drugMaxWeights k = 1 := by
  norm_num [Fin.sum_univ_three, drugMaxWeights]

private theorem drugMaxWitness_feasible :
    IsBackgroundLPFeasible drugData drugF drugG
      ⟨discreteCubeMeasure drugMaxWeights drugMaxPts,
        isProbabilityMeasure_discreteCubeMeasure drugMaxWeights_nonneg drugMaxWeights_sum
          drugMaxPts⟩ := by
  refine discreteCubeMeasure_feasible drugData drugF drugG
    drugMaxWeights_nonneg drugMaxWeights_sum drugMaxPts ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [Fin.sum_univ_three, drugMaxWeights, drugMaxPts, drugData]
  · norm_num [Fin.sum_univ_three, drugMaxWeights, drugMaxPts, drugData]
  · norm_num [Fin.sum_univ_three, drugMaxWeights, drugMaxPts, drugData]
  · norm_num [Fin.sum_univ_three, drugMaxWeights, drugMaxPts, drugData]
  · rw [drugData_treatProb, drugF]
    norm_num [Fin.sum_univ_three, drugMaxWeights, drugMaxPts]
  · rw [drugData_outcomeProb, drugG]
    norm_num [Fin.sum_univ_three, drugMaxWeights, drugMaxPts, UnitCube3.cubePrognosis_def]

/-- **Section 4.2 Upper Bound Bracket (Eq. (20), `Short.tex:478`)**:
$103/200 \le U \le 53/100$ ($0.515 \le U \le 0.53$, matching $U \approx 0.52$). -/
theorem lpMaxBound_drug_ge : (103 / 200 : ℝ) ≤ lpMaxBound drugData drugF drugG := by
  have hle := lpObjective_le_lpMaxBound drugMaxWitness_feasible
  have hobj :
      lpObjective ⟨discreteCubeMeasure drugMaxWeights drugMaxPts,
        isProbabilityMeasure_discreteCubeMeasure drugMaxWeights_nonneg drugMaxWeights_sum
          drugMaxPts⟩ =
        ∑ k : Fin 3, drugMaxWeights k * ((drugMaxPts k).r1 - (drugMaxPts k).r0) :=
    (lpObjective_def _).trans (integral_discreteCubeMeasure drugMaxWeights_nonneg drugMaxPts _)
  have hval : ∑ k : Fin 3, drugMaxWeights k * ((drugMaxPts k).r1 - (drugMaxPts k).r0) =
      76750337983737 / 148509020059450 := by
    norm_num [Fin.sum_univ_three, drugMaxWeights, drugMaxPts]
  exact (by rw [hval]; norm_num : (103 / 200 : ℝ) ≤ _).trans (hobj.symm.le.trans hle)

theorem lpMaxBound_drug_le : lpMaxBound drugData drugF drugG ≤ 53 / 100 := by
  refine lpMaxBound_le ⟨_, drugMaxWitness_feasible⟩ fun μ hμ ↦ ?_
  refine lpObjective_le_of_four_corner_dual hμ (53 / 100) (-(126 / 100)) (-(123 / 100))
    (219 / 100) (316 / 100) (by norm_num) ?_ ?_ ?_ ?_
  · intro π _ _; rw [drugData_treatProb, drugData, drugF]; nlinarith [sq_nonneg (π - 3 / 5)]
  · intro π _ _; rw [drugData_treatProb, drugData, drugF]; nlinarith [sq_nonneg (π - 2 / 5)]
  · intro π _ _; rw [drugData_treatProb, drugData, drugF]; nlinarith [sq_nonneg (π - 1 / 4)]
  · intro π _ _; rw [drugData_treatProb, drugData, drugF]; nlinarith [sq_nonneg (π - 1 / 16)]

/-- Marijuana-use natural indicator (`v = 1` uses marijuana). -/
def drugX (_b : Bool) (v : Fin 2) : Bool := decide (v.val = 1)

/-- Hard-drug outcome threshold under natural regime ($r_{i|0} = 1/5, r_{i|1} = 4/5$). -/
def drugYNat (_b : Bool) (v : Fin 2) : ℕ := if v.val = 1 then 16 else 4

/-- Hard-drug outcome threshold under prohibited-marijuana intervention ($r_i(0) = 7/20$). -/
def drugYFalse (_b : Bool) (v : Fin 2) : ℕ := if v.val = 1 then 8 else 6

/-- Hard-drug outcome threshold under forced-marijuana intervention ($r_i(1) = 7/20$). -/
def drugYTrue (_b : Bool) (v : Fin 2) : ℕ := if v.val = 1 then 8 else 6

/-- Individual trial illustrating Section 4.2 (`Short.tex:424, 480`): $\delta_{i,1} = 1/4 \neq 0$
(inconsistency bias between natural and interventional marijuana regimes), null causal effect
$r_i(1) = r_i(0) = 7/20$, and $K_i = 3/5 \ge 15/100$. -/
noncomputable def drugTrial :
    IndividualTrial (FiniteStageSpace 2 20) (FiniteStageSpace 2 20) (FiniteStageSpace 2 20) :=
  mkThresholdTrial 2 20 drugX drugYNat drugYFalse drugYTrue

/-- Intermediate-time isomorphism (`first`) for `drugTrial`. -/
noncomputable def drugTrialIso : IntermediateIso drugTrial :=
  mkThresholdIso 2 20 drugX drugYNat drugYFalse drugYTrue

theorem drugTrial_inconsistency_confounding :
    drugTrial.propensity = 1 / 2 ∧
      drugTrialIso.inconsistencyBias = 1 / 4 ∧
      drugTrialIso.inconsistencyBias ≠ 0 ∧
      drugTrial.intvPrognosis true = drugTrial.intvPrognosis false ∧
      drugTrial.versionBias = 3 / 5 ∧
      (15 / 100 : ℝ) ≤ drugTrial.versionBias := by
  have hpi : drugTrial.propensity = 1 / 2 := by
    rw [drugTrial, mkThresholdTrial_propensity]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, drugX]; norm_num
  have hr0 : drugTrial.natCondPrognosis false = 1 / 5 := by
    rw [drugTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, drugX, drugYNat]; norm_num
  have hr1 : drugTrial.natCondPrognosis true = 4 / 5 := by
    rw [drugTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, drugX, drugYNat]; norm_num
  have hir0 : drugTrial.intvPrognosis false = 7 / 20 := by
    rw [drugTrial, mkThresholdTrial_intvPrognosis_false _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, drugYFalse]; norm_num
  have hir1 : drugTrial.intvPrognosis true = 7 / 20 := by
    rw [drugTrial, mkThresholdTrial_intvPrognosis_true _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, drugYTrue]; norm_num
  have hcf0 : drugTrialIso.condPotPrognosis false false = 3 / 10 := by
    dsimp only [drugTrialIso, drugTrial]
    rw [mkThresholdIso_condPotPrognosis_false _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, drugX, drugYFalse]; norm_num
  have hct1 : drugTrialIso.condPotPrognosis true true = 2 / 5 := by
    dsimp only [drugTrialIso, drugTrial]
    rw [mkThresholdIso_condPotPrognosis_true _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, drugX, drugYTrue]; norm_num
  have hd1 : drugTrialIso.inconsistencyBias = 1 / 4 := by
    rw [IntermediateIso.inconsistencyBias_def, hpi, hr0, hr1, hcf0, hct1]; norm_num
  have hK : drugTrial.versionBias = 3 / 5 := by
    rw [IndividualTrial.versionBias_def, hr0, hr1, hir0, hir1]; norm_num
  refine ⟨hpi, hd1, by rw [hd1]; norm_num, by rw [hir0, hir1], hK, by linarith⟩

/-! ### 2. Section 4.3: Effectiveness of Vaccines (Table 3) -/

/-- Contingency table data from Table 3 (`Short.tex:491–501`, $N = 43{,}448$):
`p01 = 162/43448`, `p11 = 8/43448`, `p00 = 21558/43448`, `p10 = 21720/43448`. -/
noncomputable def vaccineData : ContingencyData where
  p01 := 162 / 43448
  p11 := 8 / 43448
  p00 := 21558 / 43448
  p10 := 21720 / 43448
  p01_nonneg := by norm_num
  p11_nonneg := by norm_num
  p00_nonneg := by norm_num
  p10_nonneg := by norm_num
  sum_eq_one := by norm_num

theorem vaccineData_treatProb : vaccineData.treatProb = 21728 / 43448 := by
  rw [ContingencyData.treatProb_def, vaccineData]; norm_num

/-- Vaccinated risk $8 / 21728 \approx 0.0368\%$ (`Short.tex:486`: $\approx 0.04\%$). -/
theorem vaccineData_treatedRisk : vaccineData.treatedRisk = 8 / 21728 := by
  rw [ContingencyData.treatedRisk_def, vaccineData_treatProb, vaccineData]; norm_num

/-- Unvaccinated risk $162 / 21720 \approx 0.7459\%$ (`Short.tex:486`: $\approx 0.7\%$). -/
theorem vaccineData_controlRisk : vaccineData.controlRisk = 162 / 21720 := by
  rw [ContingencyData.controlRisk_def, vaccineData_treatProb, vaccineData]; norm_num

/-- Relative risk $RR = 905 / 18333 \approx 0.04936$ (`Short.tex:486`: $RR \approx 0.05$,
$1 - RR > 95\%$). -/
theorem vaccineData_relativeRisk : vaccineData.relativeRisk = 905 / 18333 := by
  rw [ContingencyData.relativeRisk_def, vaccineData_treatedRisk, vaccineData_controlRisk]; norm_num

theorem vaccineData_efficacy_gt : (95 / 100 : ℝ) < 1 - vaccineData.relativeRisk := by
  rw [vaccineData_relativeRisk]; norm_num

/-- **Exact Table 3 Risk Difference & Counterexample 3 (`Short.tex:486, 504`)**:
$\mathrm{RD} = 8/21728 - 162/21720 = -4357 / 614495 \approx -0.709\%$, whereas subtracting the
rounded arm risks $0.04\% - 0.7\%$ gives $-0.66\%$ and the text prints $-0.64\%$. -/
theorem vaccineData_riskDiff_eq : vaccineData.riskDiff = -(4357 / 614495) := by
  rw [ContingencyData.riskDiff_def, vaccineData_treatedRisk, vaccineData_controlRisk]; norm_num

theorem vaccineData_riskDiff_ne_neg_sixty_four_ten_thousandths :
    vaccineData.riskDiff ≠ -(64 / 10000) := by
  rw [vaccineData_riskDiff_eq]; norm_num

/-- **Randomized Trial Point Identification (`Short.tex:504`)**: at $f = 0$ and any $g \ge 0$,
$L = \mathrm{RD} = U$ for `vaccineData`. -/
theorem lpBounds_vaccine_eq_riskDiff {g : ℝ} (hg : 0 ≤ g) :
    lpMinBound vaccineData 0 g = vaccineData.riskDiff ∧
      lpMaxBound vaccineData 0 g = vaccineData.riskDiff :=
  lpBounds_eq_riskDiff_of_f_eq_zero hg (by dsimp [vaccineData]; norm_num)
    (by dsimp [vaccineData]; norm_num) (by dsimp [vaccineData]; norm_num)
    (by dsimp [vaccineData]; norm_num)

/-- Under double-blinding ($K = 0$) in the randomized trial ($f = 0$), $\tau = \mathrm{RD} < 0$. -/
theorem causalEstimand_eq_vaccine_riskDiff_of_doubleBlind
    {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*} (P : PopulationStudy N Ω Ω₀ Ω₁)
    {g : ℝ} (hg : 0 ≤ g)
    (hL : lpMinBound vaccineData 0 g ≤ P.nonCausalEstimand)
    (hU : P.nonCausalEstimand ≤ lpMaxBound vaccineData 0 g)
    (hK : P.versionBias = 0) :
    P.causalEstimand = vaccineData.riskDiff ∧ P.causalEstimand < 0 := by
  obtain ⟨hbL, hbU⟩ := lpBounds_vaccine_eq_riskDiff hg
  obtain ⟨hlow, hhigh⟩ := P.causalEstimand_mem_shifted_bounds (D := vaccineData) (f := 0) (g := g)
    hL hU
  rw [hbL, hK, sub_zero] at hlow
  rw [hbU, hK, sub_zero] at hhigh
  have heq : P.causalEstimand = vaccineData.riskDiff := le_antisymm hhigh hlow
  refine ⟨heq, ?_⟩
  rw [heq, vaccineData_riskDiff_eq]
  norm_num

/-- **Open-Label Bias Toward the Null (Eq. (21), `Short.tex:507`)**:
when $r_i(0) > r_{i|0} = r_{i|1} > r_i(1)$ across the population, apparent effectiveness vanishes
($\psi = 0$) even though the true causal effect is strictly protective ($\tau = -K < 0$). -/
theorem bias_toward_null_of_open_label_order
    {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*} (P : PopulationStudy N Ω Ω₀ Ω₁)
    (hord : ∀ i : Fin N,
      (P.unit i).intvPrognosis true < (P.unit i).natCondPrognosis true ∧
      (P.unit i).natCondPrognosis true = (P.unit i).natCondPrognosis false ∧
      (P.unit i).natCondPrognosis false < (P.unit i).intvPrognosis false) :
    P.nonCausalEstimand = 0 ∧ 0 < P.versionBias ∧ P.causalEstimand < 0 ∧
      P.causalEstimand = -P.versionBias := by
  have hpsi : P.nonCausalEstimand = 0 := by
    rw [PopulationStudy.nonCausalEstimand_def]
    have hsum : ∑ i : Fin N,
        ((P.unit i).natCondPrognosis true - (P.unit i).natCondPrognosis false) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(hord i).2.1, sub_self]
    rw [hsum, zero_div]
  have hKpos : 0 < P.versionBias := by
    rw [PopulationStudy.versionBias_def]
    refine div_pos ?_ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    rw [IndividualTrial.versionBias_def]
    linarith [(hord i).1, (hord i).2.1, (hord i).2.2]
  have htau_eq : P.causalEstimand = -P.versionBias := by
    rw [P.causalEstimand_eq_nonCausal_sub_versionBias, hpsi, zero_sub]
  exact ⟨hpsi, hKpos, by linarith, htau_eq⟩

/-- Open-label randomization assignment (`v = 1` assigned vaccine). -/
def vacX (_b : Bool) (v : Fin 2) : Bool := decide (v.val = 1)

/-- Open-label control potential outcome threshold (`v = 0` precautionary hand-washing: `2/5`,
`v = 1` unblinded vaccine awareness / risky behavior: `4/5`). -/
def vacYFalse (_b : Bool) (v : Fin 2) : ℕ := if v.val = 1 then 4 else 2

/-- Open-label active potential outcome threshold (`v = 0` precautionary awareness: `1/5`,
`v = 1` unblinded vaccine awareness: `2/5`). -/
def vacYTrue (_b : Bool) (v : Fin 2) : ℕ := if v.val = 1 then 2 else 1

/-- Open-label natural outcome threshold (`v = 0` placebo + precaution: `2/5`,
`v = 1` vaccine + risky behavior: `2/5`). -/
def vacYNat (b : Bool) (v : Fin 2) : ℕ := if vacX b v then vacYTrue b v else vacYFalse b v

/-- Concrete open-label vaccine trial (`Short.tex:424, 507–509`) satisfying (`negvers`)
$r_i(0) = 3/5 > r_{i|0} = r_{i|1} = 2/5 > r_i(1) = 3/10$, $\delta_{i,1} = 0$, and
$K_i = \delta_{i,2} = 3/10 > 0$. -/
noncomputable def vaccineOpenLabelTrial :
    IndividualTrial (FiniteStageSpace 2 5) (FiniteStageSpace 2 5) (FiniteStageSpace 2 5) :=
  mkThresholdTrial 2 5 vacX vacYNat vacYFalse vacYTrue

/-- Intermediate-time isomorphism (`first`) for `vaccineOpenLabelTrial` (`Short.tex:509`). -/
noncomputable def vaccineOpenLabelIso : IntermediateIso vaccineOpenLabelTrial :=
  mkThresholdIso 2 5 vacX vacYNat vacYFalse vacYTrue

theorem vaccineOpenLabelTrial_properties :
    vaccineOpenLabelTrial.propensity = 1 / 2 ∧
      vaccineOpenLabelTrial.intvPrognosis true < vaccineOpenLabelTrial.natCondPrognosis true ∧
      vaccineOpenLabelTrial.natCondPrognosis true =
        vaccineOpenLabelTrial.natCondPrognosis false ∧
      vaccineOpenLabelTrial.natCondPrognosis false <
        vaccineOpenLabelTrial.intvPrognosis false ∧
      vaccineOpenLabelIso.inconsistencyBias = 0 ∧
      0 < vaccineOpenLabelIso.versionEffectBias ∧
      vaccineOpenLabelIso.versionEffectBias ≠ 0 ∧
      vaccineOpenLabelTrial.versionBias = 3 / 10 := by
  have hpi : vaccineOpenLabelTrial.propensity = 1 / 2 := by
    rw [vaccineOpenLabelTrial, mkThresholdTrial_propensity]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacX]; norm_num
  have hr0 : vaccineOpenLabelTrial.natCondPrognosis false = 2 / 5 := by
    rw [vaccineOpenLabelTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacX, vacYNat, vacYFalse, vacYTrue]
    norm_num
  have hr1 : vaccineOpenLabelTrial.natCondPrognosis true = 2 / 5 := by
    rw [vaccineOpenLabelTrial, mkThresholdTrial_natCondPrognosis _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacX, vacYNat, vacYFalse, vacYTrue]
    norm_num
  have hir0 : vaccineOpenLabelTrial.intvPrognosis false = 3 / 5 := by
    rw [vaccineOpenLabelTrial, mkThresholdTrial_intvPrognosis_false _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacYFalse]; norm_num
  have hir1 : vaccineOpenLabelTrial.intvPrognosis true = 3 / 10 := by
    rw [vaccineOpenLabelTrial, mkThresholdTrial_intvPrognosis_true _ _ _ _ (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacYTrue]; norm_num
  have hcf0 : vaccineOpenLabelIso.condPotPrognosis false false = 2 / 5 := by
    dsimp only [vaccineOpenLabelIso, vaccineOpenLabelTrial]
    rw [mkThresholdIso_condPotPrognosis_false _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacX, vacYFalse]; norm_num
  have hcf1 : vaccineOpenLabelIso.condPotPrognosis false true = 4 / 5 := by
    dsimp only [vaccineOpenLabelIso, vaccineOpenLabelTrial]
    rw [mkThresholdIso_condPotPrognosis_false _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacX, vacYFalse]; norm_num
  have hct0 : vaccineOpenLabelIso.condPotPrognosis true false = 1 / 5 := by
    dsimp only [vaccineOpenLabelIso, vaccineOpenLabelTrial]
    rw [mkThresholdIso_condPotPrognosis_true _ _ _ _ false (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacX, vacYTrue]; norm_num
  have hct1 : vaccineOpenLabelIso.condPotPrognosis true true = 2 / 5 := by
    dsimp only [vaccineOpenLabelIso, vaccineOpenLabelTrial]
    rw [mkThresholdIso_condPotPrognosis_true _ _ _ _ true (by decide)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vacX, vacYTrue]; norm_num
  have hd1 : vaccineOpenLabelIso.inconsistencyBias = 0 := by
    rw [IntermediateIso.inconsistencyBias_def, hpi, hr0, hr1, hcf0, hct1]; norm_num
  have hd2 : vaccineOpenLabelIso.versionEffectBias = 3 / 10 := by
    rw [IntermediateIso.versionEffectBias_def, hpi, hr0, hr1, hcf1, hct0]; norm_num
  have hK : vaccineOpenLabelTrial.versionBias = 3 / 10 := by
    rw [IndividualTrial.versionBias_def, hr0, hr1, hir0, hir1]; norm_num
  refine ⟨hpi, by linarith, by linarith, by linarith, hd1, by linarith,
    by rw [hd2]; norm_num, hK⟩

end Papers.arxiv_2512_21379

end
