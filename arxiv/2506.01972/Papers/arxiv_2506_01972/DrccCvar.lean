module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziye Jia, Can Cui, Chao Dong, Qihui Wu,
   Zhuang Ling, Dusit Niyato, Zhu Han, "Distributionally Robust Optimization for Aerial
   Multi-access Edge Computing via Cooperation of UAVs and HAPs", arXiv:2506.01972 (v1),
   https://arxiv.org/abs/2506.01972v1, DOI: https://doi.org/10.1109/TMC.2025.3571023. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Decision.TailQuantile
public import PaperLib.Probability.Moments.Cantelli
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2506_01972.SystemModel

/-!
# Problem P1, Distributionally Robust Chance Constraints, and CVaR Safe Approximation

Formalization of the first part of Section IV-B of `arXiv:2506.01972v1`:
- Problem **P1** after UAV pre-deployment and its distributionally robust chance constraint (DRCC)
  over `momentAmbiguitySet`, bridged to `ChanceConstrained.IsDRJCCFeasible`;
- Conditional value-at-risk via `ProbabilityTheory.rvExpectedShortfall` and
  `ProbabilityTheory.rockafellarUryasevObj`, unconditional tail-probability bound via
  `ProbabilityTheory.tailQuantile`, conservative DRCC implication, and
  a nonlinear counterexample refuting the converse (`⇐`) of `final.tex` lines 327-328.

## Main declarations

- `Papers.arxiv_2506_01972.IsP1Feasible`, `Papers.arxiv_2506_01972.IsTaskDrccFeasible`,
  `Papers.arxiv_2506_01972.isDRJCCFeasible_of_isTaskDrccFeasible`,
  `Papers.arxiv_2506_01972.isTaskDrccFeasible_iff_isDRJCCFeasible_of_pos`: Problem **P1** and
  DRCC bridges.
- `Papers.arxiv_2506_01972.worstCaseCvar`,
  `Papers.arxiv_2506_01972.rockafellarUryasevObj_map_eq`,
  `Papers.arxiv_2506_01972.rvExpectedShortfall_le_rockafellarUryasevObj_map`,
  `Papers.arxiv_2506_01972.prob_le_rvExpectedShortfall_ge`,
  `Papers.arxiv_2506_01972.drcc_of_forall_rvExpectedShortfall_nonpos`,
  `Papers.arxiv_2506_01972.drcc_of_worstCaseCvar_nonpos`,
  `Papers.arxiv_2506_01972.exists_drcc_true_worstCaseCvar_pos_nonlinear`: CVaR tail-probability
  bound, conservative DRCC guarantee, and nonlinear counterexample.

## Source correspondence

- `final.tex`, Section IV-B:
  - Problem **P1** (Eq. (26)) and Eq. (27): `IsP1Feasible`, `IsTaskDrccFeasible`.
  - Eq. (28) and CVaR-DRCC relation: `prob_le_rvExpectedShortfall_ge`,
    `drcc_of_forall_rvExpectedShortfall_nonpos`, `drcc_of_worstCaseCvar_nonpos`,
    `exists_drcc_true_worstCaseCvar_pos_nonlinear`.

## Formalization Notes

- `final.tex` (Section IV-B, lines 327-328) states an unconditional
  equivalence `\sup_{P ∈ \mathcal{P}} P-CVaR_α(φ(ξ)) ≤ 0 ⇔ \inf_{P ∈ \mathcal{P}} P{φ(ξ) ≤ 0} ≥ α`.
  Only the forward conservative direction (`⇒`) holds in general; the converse fails for nonlinear
  loss functions (`exists_drcc_true_worstCaseCvar_pos_nonlinear`). The sharp affine equivalence is
  proved in `Papers/arxiv_2506_01972/CvarSocp.lean`.
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Problem P1 and Distributionally Robust Chance Constraint (DRCC) -/

section ProblemP1AndDRCC

variable {M N : ℕ}

/-- Feasibility predicate for Problem **P1** over task offloading decision `lam` and resource
allocation `f` for fixed UAV positions `v` and GU-UAV connections `δ`. -/
def IsP1Feasible (P : Fin M → Measure ℝ)
    (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) : Prop :=
  (∀ m, IsTaskChanceFeasible (P m) B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m) ∧
  IsFlowConserved δ lam ∧
  (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
  hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
  IsHapCapacityFeasible lam H ∧
  IsUavFreqFeasible δ lam f F_max_uav ∧
  IsHapFreqFeasible lam f F_max_h ∧
  IsBinaryMatrix lam ∧
  (∀ m, 0 ≤ f m)

/-- Definitional unfolding of `IsP1Feasible`. -/
theorem isP1Feasible_def (P : Fin M → Measure ℝ)
    (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f : Fin M → ℝ) :
    IsP1Feasible P B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α δ lam f ↔
      (∀ m, IsTaskChanceFeasible (P m) B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m) ∧
      IsFlowConserved δ lam ∧
      (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
      hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
      IsHapCapacityFeasible lam H ∧
      IsUavFreqFeasible δ lam f F_max_uav ∧
      IsHapFreqFeasible lam f F_max_h ∧
      IsBinaryMatrix lam ∧
      (∀ m, 0 ≤ f m) := Iff.rfl

/-- Distributionally robust chance constraint (DRCC) for task `m` over the moment ambiguity set
`momentAmbiguitySet (μ m) (σ m)`:
`\inf_{P \in \mathcal{P}} \mathbf{Pr}_P\{t_m^{total}(\Delta_m) ≤ T_m^{max}\} ≥ \alpha_m`. -/
def IsTaskDrccFeasible (μ σ : Fin M → ℝ) (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max α : Fin M → ℝ)
    (m : Fin M) : Prop :=
  ∀ P ∈ momentAmbiguitySet (μ m) (σ m),
    IsTaskChanceFeasible P B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m

/-- Definitional unfolding of `IsTaskDrccFeasible`. -/
theorem isTaskDrccFeasible_def (μ σ : Fin M → ℝ) (B_u p_u n_0 : ℝ) (gBar_u : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (r_h : Fin N → ℝ) (c L f T_max α : Fin M → ℝ)
    (m : Fin M) :
    IsTaskDrccFeasible μ σ B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m ↔
      ∀ P ∈ momentAmbiguitySet (μ m) (σ m),
        IsTaskChanceFeasible P B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m := Iff.rfl

@[simp, grind =]
theorem isTaskDrccFeasible_iff {μ σ : Fin M → ℝ} {B_u p_u n_0 : ℝ} {gBar_u : Fin M → ℝ}
    {δ lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ} {c L f T_max α : Fin M → ℝ}
    {m : Fin M} :
    IsTaskDrccFeasible μ σ B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m ↔
      ∀ P ∈ momentAmbiguitySet (μ m) (σ m),
        IsTaskChanceFeasible P B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m := Iff.rfl

/-- Unconditional implication from the physically-guarded `IsTaskDrccFeasible` to the shared
carrier `ChanceConstrained.IsDRJCCFeasible` from `PaperLib.Optimization.ChanceConstrained.Basic`.
-/
theorem isDRJCCFeasible_of_isTaskDrccFeasible {μ σ : Fin M → ℝ} {B_u p_u n_0 : ℝ}
    {gBar_u : Fin M → ℝ} {δ lam : Fin M → Fin N → ℝ} {r_h : Fin N → ℝ}
    {c L f T_max α : Fin M → ℝ} {m : Fin M}
    (h : IsTaskDrccFeasible μ σ B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m) :
    ChanceConstrained.IsDRJCCFeasible (momentAmbiguitySet (μ m) (σ m))
      (fun (_ : Fin 1) (_ : Unit) (Δ_m : ℝ) ↦
        totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m - T_max m)
      (1 - α m) () := by
  rw [ChanceConstrained.isDRJCCFeasible_iff]
  intro P hP
  have : IsProbabilityMeasure P := (mem_momentAmbiguitySet_iff.mp hP).1
  rw [ChanceConstrained.isMeasureJCCFeasible_fin_one_iff]
  have hP' := (isTaskDrccFeasible_iff.mp h) P hP
  rw [isTaskChanceFeasible_iff] at hP'
  have hsub : {Δ_m : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m} ⊆
      {Δ_m : ℝ | totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m - T_max m ≤ 0} := by
    intro Δ_m hΔ
    exact sub_nonpos.mpr (isTaskDelayEvent_iff.mp hΔ).2.2.2.2
  have hmono : P.real {Δ_m : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m} ≤
      P.real {Δ_m : ℝ | totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m - T_max m ≤ 0} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  linarith

/-- Exact equivalence between `IsTaskDrccFeasible` and `ChanceConstrained.IsDRJCCFeasible` on the
positive-gain physical domain `0 < \bar{g}_m^u + \Delta_m` under positive communication and
computation parameters (`B_u, p_u, n_0, r_h, f_m > 0`). -/
theorem isTaskDrccFeasible_iff_isDRJCCFeasible_of_pos {μ σ : Fin M → ℝ} {B_u p_u n_0 : ℝ}
    (hB : 0 < B_u) (hp : 0 < p_u) (hn0 : 0 < n_0)
    (gBar_u : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ) {r_h : Fin N → ℝ}
    (c L f T_max α : Fin M → ℝ) (m : Fin M)
    (hrh : ∀ n, lam m n ≠ 0 → 0 < r_h n) (hf : 0 < f m) :
    IsTaskDrccFeasible μ σ B_u p_u n_0 gBar_u δ lam r_h c L f T_max α m ↔
      ChanceConstrained.IsDRJCCFeasible (momentAmbiguitySet (μ m) (σ m))
        (fun (_ : Fin 1) (_ : Unit) (Δ_m : ℝ) ↦
          if 0 < gBar_u m + Δ_m then
            totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m - T_max m
          else 1)
        (1 - α m) () := by
  have hev : {Δ_m : ℝ | IsTaskDelayEvent B_u p_u n_0 gBar_u δ lam r_h c L f T_max m Δ_m} =
      {Δ_m : ℝ | (if 0 < gBar_u m + Δ_m then
        totalTaskDelay B_u p_u n_0 gBar_u δ lam r_h c L f m Δ_m - T_max m else 1) ≤ 0} := by
    ext Δ_m
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hΔ
      have hgpos : 0 < gBar_u m + Δ_m := gBar_add_pos_of_isTaskDelayEvent hB hp hn0 hΔ
      simp only [hgpos, ↓reduceIte]
      exact sub_nonpos.mpr (isTaskDelayEvent_iff.mp hΔ).2.2.2.2
    · intro hle
      by_cases hgpos : 0 < gBar_u m + Δ_m
      · simp only [hgpos, ↓reduceIte] at hle
        have hsnr : 0 < p_u * (gBar_u m + Δ_m) / (n_0 * B_u) :=
          div_pos (mul_pos hp hgpos) (mul_pos hn0 hB)
        refine isTaskDelayEvent_iff.mpr
          ⟨by linarith, g2uRate_pos hB hp hn0 hgpos, hrh, hf, sub_nonpos.mp hle⟩
      · simp only [hgpos, ↓reduceIte] at hle
        norm_num at hle
  simp only [isTaskDrccFeasible_iff, isTaskChanceFeasible_iff,
    ChanceConstrained.isDRJCCFeasible_iff, ChanceConstrained.isMeasureJCCFeasible_fin_one_iff,
    sub_sub_cancel, hev]

end ProblemP1AndDRCC

/-! ### Conditional Value-at-Risk (Expected Shortfall) and Tail-Probability Guarantee -/

section RiskMeasureAndCVaR

/-- Worst-case CVaR `\sup_{P \in \mathcal{P}} \mathbb{P}\text{-CVaR}_\alpha(\phi(\xi))` over the
moment ambiguity set `momentAmbiguitySet μ σ`, defined via `ProbabilityTheory.rvExpectedShortfall`.
-/
noncomputable def worstCaseCvar (μ σ : ℝ) (φ : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup ((fun P ↦ rvExpectedShortfall P α φ) '' momentAmbiguitySet μ σ)

/-- Definitional unfolding of `worstCaseCvar`. -/
theorem worstCaseCvar_def (μ σ : ℝ) (φ : ℝ → ℝ) (α : ℝ) :
    worstCaseCvar μ σ φ α =
      sSup ((fun P ↦ rvExpectedShortfall P α φ) '' momentAmbiguitySet μ σ) := by
  rw [worstCaseCvar]

/-- Pushforward unfolding of `ProbabilityTheory.rockafellarUryasevObj`:
`rockafellarUryasevObj (P.map φ) α β = β + (1 - α)⁻¹ * ∫ ξ, max (φ ξ - β) 0 ∂P`. -/
theorem rockafellarUryasevObj_map_eq {P : Measure ℝ} {φ : ℝ → ℝ}
    (hφ : Integrable φ P) (α β : ℝ) :
    rockafellarUryasevObj (P.map φ) α β = β + (1 - α)⁻¹ * ∫ ξ, max (φ ξ - β) 0 ∂P := by
  rw [rockafellarUryasevObj_apply,
    integral_map hφ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Rockafellar–Uryasev variational upper bound on `rvExpectedShortfall` for `0 ≤ α < 1`:
`rvExpectedShortfall P α φ ≤ β + (1 - α)⁻¹ * ∫ ξ, max (φ ξ - β) 0 ∂P`. -/
theorem rvExpectedShortfall_le_rockafellarUryasevObj_map {P : Measure ℝ} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : Integrable φ P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (β : ℝ) :
    rvExpectedShortfall P α φ ≤ β + (1 - α)⁻¹ * ∫ ξ, max (φ ξ - β) 0 ∂P := by
  have hprob_map : IsProbabilityMeasure (P.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr ‹_›
  have hid_map : Integrable id (P.map φ) :=
    (integrable_map_measure aestronglyMeasurable_id hφ.aemeasurable).mpr hφ
  rw [← rockafellarUryasevObj_map_eq hφ α β]
  rcases hα0.eq_or_lt with rfl | hα_pos
  · rw [rvExpectedShortfall_apply, expectedShortfall_zero,
      show (∫ x, x ∂P.map φ) = ∫ x, id x ∂P.map φ from rfl,
      integral_map hφ.aemeasurable aestronglyMeasurable_id, rockafellarUryasevObj_map_eq hφ 0 β,
      sub_zero, inv_one, one_mul]
    have hint_sub : Integrable (fun ξ ↦ φ ξ - β) P := hφ.sub (integrable_const β)
    have hint_max : Integrable (fun ξ ↦ max (φ ξ - β) 0) P :=
      hint_sub.sup (integrable_const 0)
    have hmono : ∫ ξ, (φ ξ - β) ∂P ≤ ∫ ξ, max (φ ξ - β) 0 ∂P :=
      integral_mono hint_sub hint_max fun ξ ↦ le_max_left _ _
    have hsub_eq : ∫ ξ, (φ ξ - β) ∂P = (∫ ξ, φ ξ ∂P) - β := by
      rw [integral_sub hφ (integrable_const β), integral_const, probReal_univ, one_smul]
    simp only [id_eq]
    linarith
  · rw [rvExpectedShortfall_apply]
    exact expectedShortfall_le_rockafellarUryasevObj hid_map ⟨hα_pos, hα1⟩ β

/-- Unconditional CVaR tail-probability guarantee: for any probability
measure `P`, integrable loss `φ`, and `0 ≤ α < 1`,
`\mathbf{Pr}_P\{\phi(\xi) ≤ \mathbb{P}\text{-CVaR}_\alpha(\phi(\xi))\} ≥ \alpha`. -/
theorem prob_le_rvExpectedShortfall_ge {P : Measure ℝ} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : Integrable φ P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    α ≤ P.real {ξ : ℝ | φ ξ ≤ rvExpectedShortfall P α φ} := by
  rcases hα0.eq_or_lt with rfl | hα_pos
  · exact measureReal_nonneg
  · have hu : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα1, by linarith⟩
    have hq_prob := measureReal_le_tailQuantile_ge hu hφ.aemeasurable
    have hq_le : tailQuantile P (1 - α) φ ≤ rvExpectedShortfall P α φ := by
      have h := tailQuantile_le_rvExpectedShortfall hu hφ
      rwa [sub_sub_cancel] at h
    have hsub : {ξ : ℝ | φ ξ ≤ tailQuantile P (1 - α) φ} ⊆
        {ξ : ℝ | φ ξ ≤ rvExpectedShortfall P α φ} := fun _ hξ ↦ hξ.trans hq_le
    have hmono : P.real {ξ : ℝ | φ ξ ≤ tailQuantile P (1 - α) φ} ≤
        P.real {ξ : ℝ | φ ξ ≤ rvExpectedShortfall P α φ} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    linarith

/-- Conservative DRCC guarantee from per-distribution CVaR feasibility: if
`rvExpectedShortfall P α φ ≤ 0` for every `P ∈ momentAmbiguitySet μ σ` (with `0 ≤ α < 1`), then
the DRCC `\inf_{P \in \mathcal{P}} \mathbf{Pr}_P\{\phi(\xi) ≤ 0\} ≥ \alpha` holds. -/
theorem drcc_of_forall_rvExpectedShortfall_nonpos {μ σ α : ℝ} {φ : ℝ → ℝ}
    (hφ_int : ∀ P ∈ momentAmbiguitySet μ σ, Integrable φ P)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (h : ∀ P ∈ momentAmbiguitySet μ σ, rvExpectedShortfall P α φ ≤ 0) :
    ∀ P ∈ momentAmbiguitySet μ σ, α ≤ P.real {ξ : ℝ | φ ξ ≤ 0} := by
  intro P hP
  have : IsProbabilityMeasure P := (mem_momentAmbiguitySet_iff.mp hP).1
  have hprob := prob_le_rvExpectedShortfall_ge (hφ_int P hP) hα0 hα1
  have hsub : {ξ : ℝ | φ ξ ≤ rvExpectedShortfall P α φ} ⊆ {ξ : ℝ | φ ξ ≤ 0} :=
    fun _ hξ ↦ hξ.trans (h P hP)
  exact hprob.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))

/-- Conservative DRCC guarantee from bounded worst-case CVaR `worstCaseCvar μ σ φ α ≤ 0`. -/
theorem drcc_of_worstCaseCvar_nonpos {μ σ α : ℝ} {φ : ℝ → ℝ}
    (hφ_int : ∀ P ∈ momentAmbiguitySet μ σ, Integrable φ P)
    (hbdd : BddAbove ((fun P ↦ rvExpectedShortfall P α φ) '' momentAmbiguitySet μ σ))
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hwc : worstCaseCvar μ σ φ α ≤ 0) :
    ∀ P ∈ momentAmbiguitySet μ σ, α ≤ P.real {ξ : ℝ | φ ξ ≤ 0} := by
  refine drcc_of_forall_rvExpectedShortfall_nonpos hφ_int hα0 hα1 fun P hP ↦ ?_
  rw [worstCaseCvar_def] at hwc
  exact (le_csSup hbdd ⟨P, hP, rfl⟩).trans hwc

/-- Counterexample refuting the converse direction (`⇐`) of `final.tex` lines 327-328 for general
nonlinear losses: for `μ = 0`, `σ = 1`, `α = 1 / 2`, and `φ ξ = max (ξ - 2) 0`, every distribution
`P ∈ momentAmbiguitySet 0 1` satisfies the DRCC `1 / 2 ≤ P.real {ξ | φ ξ ≤ 0}` (by Cantelli's
inequality, in fact `4 / 5 ≤ P.real {ξ | φ ξ ≤ 0}`), yet `worstCaseCvar 0 1 φ (1 / 2) ≥ 4 / 29 > 0`
(attained on `bernoulliMeasure (5 / 2) (-2 / 5) (4 / 29)`). -/
theorem exists_drcc_true_worstCaseCvar_pos_nonlinear :
    ∃ (μ σ α : ℝ) (φ : ℝ → ℝ),
      0 < σ ∧ 0 < α ∧ α < 1 ∧
      Continuous φ ∧ Measurable φ ∧ ConvexOn ℝ Set.univ φ ∧
      (∀ P ∈ momentAmbiguitySet μ σ, Integrable φ P) ∧
      (∀ P ∈ momentAmbiguitySet μ σ, α ≤ P.real {ξ : ℝ | φ ξ ≤ 0}) ∧
      0 < worstCaseCvar μ σ φ α := by
  let φ : ℝ → ℝ := fun ξ ↦ max (ξ - 2) 0
  have hcont : Continuous φ := (continuous_id.sub continuous_const).max continuous_const
  have hmeas : Measurable φ := hcont.measurable
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [φ, smul_eq_mul]
    have hlin : a * x + b * y - 2 = a * (x - 2) + b * (y - 2) := by
      calc
        a * x + b * y - 2 = a * x + b * y - 2 * (a + b) := by rw [hab, mul_one]
        _ = a * (x - 2) + b * (y - 2) := by ring
    rw [hlin]
    refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) ?_
    exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have hint : ∀ Q ∈ momentAmbiguitySet 0 1, Integrable φ Q := fun Q hQ ↦ by
    rcases mem_momentAmbiguitySet_iff.mp hQ with ⟨_, hQ_Lp, _, _⟩
    exact ((hQ_Lp.integrable one_le_two).sub (integrable_const (2 : ℝ))).sup (integrable_const 0)
  refine ⟨0, 1, 1 / 2, φ, by norm_num, by norm_num, by norm_num, hcont, hmeas, hconv, hint, ?_, ?_⟩
  · intro P hP
    rcases mem_momentAmbiguitySet_iff.mp hP with ⟨hprob, hLp, hmean, hvar⟩
    have hvar' : variance id P = 1 := by simpa using hvar
    have hcant := add_sq_mul_measureReal_sub_integral_ge_le_variance hLp (t := 2) (by norm_num)
    simp only [id_eq, hmean, hvar', sub_zero] at hcant
    have h5 : P.real {ξ : ℝ | 2 ≤ ξ} ≤ 1 / 5 := by linarith
    have hlt_le : {ξ : ℝ | 2 < ξ} ⊆ {ξ : ℝ | 2 ≤ ξ} := by
      intro ξ hξ
      exact le_of_lt (Set.mem_ofPred_eq.mp hξ)
    have hlt_real : P.real {ξ : ℝ | 2 < ξ} ≤ P.real {ξ : ℝ | 2 ≤ ξ} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hlt_le)
    have hmeas_lt : MeasurableSet {ξ : ℝ | 2 < ξ} := measurableSet_lt measurable_const measurable_id
    have hset : {ξ : ℝ | φ ξ ≤ 0} = ({ξ : ℝ | 2 < ξ})ᶜ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, φ, max_le_iff, sub_nonpos, le_refl,
        and_true]
    rw [hset, probReal_compl_eq_one_sub hmeas_lt]
    linarith
  · let p : unitInterval := ⟨4 / 29, by norm_num, by norm_num⟩
    let P : Measure ℝ := bernoulliMeasure (5 / 2 : ℝ) (-2 / 5 : ℝ) p
    have : IsProbabilityMeasure P := inferInstance
    have hP_Lp : MemLp id 2 P :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
        (integrable_bernoulliMeasure _ _ p fun x ↦ x ^ 2)
    have hP_mean : (∫ x, x ∂P) = 0 := by
      dsimp [P]; rw [integral_bernoulliMeasure]; simp [p]; norm_num
    have hP_var : variance id P = 1 ^ 2 := by
      rw [variance_eq_integral measurable_id.aemeasurable]
      simp only [id_eq, hP_mean, sub_zero]
      dsimp [P]; rw [integral_bernoulliMeasure]; simp [p]; norm_num
    have hP_mem : P ∈ momentAmbiguitySet 0 1 :=
      mem_momentAmbiguitySet_iff.mpr ⟨inferInstance, hP_Lp, hP_mean, hP_var⟩
    have hφ_int_P : Integrable φ P := integrable_bernoulliMeasure _ _ p φ
    have hP_map_prob : IsProbabilityMeasure (P.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ_int_P.aemeasurable).mpr inferInstance
    have hP_map_int : Integrable id (P.map φ) :=
      (integrable_map_measure aestronglyMeasurable_id hφ_int_P.aemeasurable).mpr hφ_int_P
    have hRU_val : rvExpectedShortfall P (1 / 2) φ =
        rockafellarUryasevObj (P.map φ) (1 / 2) (valueAtRisk (P.map φ) (1 / 2)) := by
      rw [rvExpectedShortfall_apply]
      exact (rockafellarUryasevObj_valueAtRisk hP_map_int (by norm_num)).symm
    have hP_es_ge : (4 / 29 : ℝ) ≤ rvExpectedShortfall P (1 / 2) φ := by
      rw [hRU_val, rockafellarUryasevObj_map_eq hφ_int_P]
      dsimp [P]; rw [integral_bernoulliMeasure]; simp only [smul_eq_mul, p]
      have hφ1 : φ (5 / 2) = 1 / 2 := by dsimp [φ]; norm_num
      have hφ0 : φ (-2 / 5) = 0 := by dsimp [φ]; norm_num
      rw [hφ1, hφ0]
      set t := valueAtRisk (P.map φ) (1 / 2)
      have hmax1 : 1 / 2 - t ≤ max (1 / 2 - t) 0 := le_max_left _ _
      have hmax1_nn : 0 ≤ max (1 / 2 - t) 0 := le_max_right _ _
      have hmax0 : -t ≤ max (0 - t) 0 := by linarith [le_max_left (0 - t) 0]
      have hmax0_nn : 0 ≤ max (0 - t) 0 := le_max_right _ _
      rcases le_or_gt t 0 with ht | ht
      · have hlin : t + (1 - (1 / 2 : ℝ))⁻¹ *
            ((4 / 29 : ℝ) * (1 / 2 - t) + (1 - 4 / 29) * (-t)) = 4 / 29 - t := by ring
        have hstep : 4 / 29 - t ≤ t + (1 - (1 / 2 : ℝ))⁻¹ *
            ((4 / 29 : ℝ) * max (1 / 2 - t) 0 + (1 - 4 / 29) * max (0 - t) 0) := by
          nlinarith
        linarith
      · have hstep : t ≤ t + (1 - (1 / 2 : ℝ))⁻¹ *
            ((4 / 29 : ℝ) * max (1 / 2 - t) 0 + (1 - 4 / 29) * max (0 - t) 0) := by
          nlinarith
        rcases le_or_gt t (1 / 2) with ht' | ht'
        · have hstep2 : t + (1 - (1 / 2 : ℝ))⁻¹ * ((4 / 29 : ℝ) * (1 / 2 - t)) ≤
              t + (1 - (1 / 2 : ℝ))⁻¹ *
                ((4 / 29 : ℝ) * max (1 / 2 - t) 0 + (1 - 4 / 29) * max (0 - t) 0) := by
            nlinarith
          linarith
        · linarith
    have hbdd : BddAbove ((fun Q ↦ rvExpectedShortfall Q (1 / 2) φ) '' momentAmbiguitySet 0 1) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      rcases mem_momentAmbiguitySet_iff.mp hQ with ⟨hQ_prob, hQ_Lp, _, _⟩
      have hint_id : Integrable (fun ξ : ℝ ↦ ξ) Q := hQ_Lp.integrable one_le_two
      have hint_sq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) Q := hQ_Lp.integrable_sq
      have hint_φ : Integrable φ Q :=
        (hint_id.sub (integrable_const (2 : ℝ))).sup (integrable_const 0)
      have hle0 := rvExpectedShortfall_le_rockafellarUryasevObj_map hint_φ (α := 1 / 2)
        (by norm_num) (by norm_num) 0
      have hpt : ∀ ξ : ℝ, max (φ ξ - 0) 0 ≤ (ξ ^ 2 + 1) / 2 := fun ξ ↦ by
        simp only [sub_zero, φ]
        have hsq : 0 ≤ (ξ - 1) ^ 2 := sq_nonneg _
        exact max_le (max_le (by linarith) (by positivity)) (by positivity)
      have hint_le : ∫ ξ, max (φ ξ - 0) 0 ∂Q ≤ ∫ ξ, (ξ ^ 2 + 1) / 2 ∂Q :=
        integral_mono (hint_φ.sub (integrable_const 0) |>.sup (integrable_const 0))
          ((hint_sq.add (integrable_const 1)).div_const 2) hpt
      have hquad : ∫ ξ, (ξ ^ 2 + 1) / 2 ∂Q = 1 := by
        rw [integral_div, integral_add hint_sq (integrable_const 1),
          integral_sq_of_mem_momentAmbiguitySet hQ, integral_const, probReal_univ, one_smul]
        norm_num
      linarith
    rw [worstCaseCvar_def]
    have hlt := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 29) hP_es_ge
    exact lt_of_lt_of_le hlt (le_csSup hbdd ⟨P, hP_mem, rfl⟩)

end RiskMeasureAndCVaR

end Papers.arxiv_2506_01972
