module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah,
and Micah Nehring, "A Multiobjective Optimization Framework for Irrigation Water Allocation",
arXiv:2509.19629, https://arxiv.org/abs/2509.19629v3. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical models, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_2509_19629.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Economic–Environmental Trade-Off Theory for Models 1–3

Formalizes the structural relationships, extreme-point characterizations, and parametric EFD
trade-off frontier between Model 1, Model 2,
Model 1 under the target flow constraint, and Model 3
from Section 5, Section 6, and Section 7 of
`MOPWA.tex` (`arXiv:2509.19629`):

- **Box-constrained single-objective predicates**: `IsBoxModel1Opt`, `IsBoxModel1TargetOpt`, and
  `IsBoxModel2Opt` over `boxFeasibleSet maxCrop maxEnv` (Case Study 7.1).
- **Extreme boundary characterizations (Section 6, Case Study 6.1 `\label{ex1}`)**: whenever
  groundwater pumping is strictly costlier than surface conveyance (`C_w < C_p`), any optimal
  Model 1 solution allocates `E_m = 0` in every period (attaining `theoreticalMaxEFD`); any
  optimal target-constrained Model 1 solution hits the target boundary `E_m = Tar.Env.Flow_m`
  when `Tar.Env.Flow_m ≥ 0`; and profit drops by exactly `(C_p - C_w) * ∑ m, Tar.Env.Flow_m`
  under `\eqref{tarcon}` when `(p₁.1, targetEnvFlow)` is feasible.
- **Model 2 characterization**: whenever `targetConstrainedSet.Nonempty`, Model 2 attains global
  minimum EFD zero, and `IsModel2Opt` holds iff `p ∈ targetConstrainedSet`.
- **Model 3 Pareto trade-off frontier**:
  * No Pareto-efficient Model 3 point wastes excess water beyond `max (Tar.Env.Flow_m) 0`;
  * Model 1 and target-constrained Model 1 optima belong to the Model 3 Pareto frontier;
  * Strict profit-vs-EFD monotonicity along the Pareto frontier:
    `f₁(p₁) < f₁(p₂) ↔ f₂(p₁.2) < f₂(p₂.2)`;
  * Parametric EFD-budget trade-off curve
    `tradeoffProfit S δ := sSup (b.netBenefit '' efdBudgetSet S δ)`:
    Weierstrass attainment on compact `S`, monotonicity on `δ`, and global concavity `ConcaveOn ℝ`
    over `{δ | (efdBudgetSet S δ).Nonempty}` when `S` is compact and convex.

## Main declarations

* `Papers.arxiv_2509_19629.IrrigationBasin.IsBoxModel1Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.IsBoxModel1TargetOpt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.IsBoxModel2Opt`.
* `Papers.arxiv_2509_19629.IrrigationBasin.envFlow_eq_zero_of_isModel1Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.envFlow_eq_zero_of_isBoxModel1Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.envFlowDeficit_eq_theoreticalMax_of_isModel1Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.envFlow_eq_target_of_isModel1TargetOpt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.envFlow_eq_target_of_isBoxModel1TargetOpt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.netBenefit_le_model1Opt_of_mem`,
  `Papers.arxiv_2509_19629.IrrigationBasin.netBenefit_le_boxModel1Opt_of_mem`,
  `Papers.arxiv_2509_19629.IrrigationBasin.netBenefit_le_model1Opt_sub_targetCost`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isModel1TargetOpt_of_isModel1Opt_replace`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isBoxModel1TargetOpt_of_isBoxModel1Opt_replace`,
  `Papers.arxiv_2509_19629.IrrigationBasin.netBenefit_sub_targetOpt_eq`,
  `Papers.arxiv_2509_19629.IrrigationBasin.netBenefit_sub_boxTargetOpt_eq`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isModel2Opt_iff_mem_targetConstrainedSet`.
* `Papers.arxiv_2509_19629.IrrigationBasin.envFlow_le_max_target_of_isModel3Efficient`,
  `Papers.arxiv_2509_19629.IrrigationBasin.envFlow_le_max_target_of_isBoxModel3Efficient`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isModel3Efficient_of_isModel1Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isBoxModel3Efficient_of_isBoxModel1Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isModel3Efficient_of_isModel1TargetOpt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isBoxModel3Efficient_of_isBoxModel1TargetOpt`,
  `IrrigationBasin.netBenefit_lt_iff_envFlowDeficit_lt_of_isModel3Efficient`.
* `Papers.arxiv_2509_19629.IrrigationBasin.efdBudgetSet`,
  `Papers.arxiv_2509_19629.IrrigationBasin.tradeoffProfit`,
  `Papers.arxiv_2509_19629.IrrigationBasin.exists_isMaxOn_efdBudgetSet`,
  `Papers.arxiv_2509_19629.IrrigationBasin.tradeoffProfit_monoOn`,
  `Papers.arxiv_2509_19629.IrrigationBasin.concaveOn_tradeoffProfit`.

## Source correspondence

* `MOPWA.tex` (`arXiv:2509.19629`), Section 5 (`\label{Moo}`,
  Models 1–3, lines 292–368), Section 6 (`\label{NuExp}`, Case Study 6.1 `\label{ex1}`, boundary
  trade-off behavior and target constraint `\eqref{tarcon}`, lines 377–519), and Section 7
  (`\label{MOP}`, Case Study 7.1 `\label{ex2}` box bounds, lines 558–566).

## Formalization Notes

None for the structural Model 1–3 boundary and trade-off theorems below; case-study table
discrepancies are formalized in `Papers/arxiv_2509_19629/MuhuriCaseStudy.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2509_19629

open Multiobjective

namespace IrrigationBasin

section BoxModels

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

/-- Box-constrained **Model 1** (`\label{eqmathemodel1}` + Case Study 7.1 `\label{ex2}` upper
bounds): `pStar` maximizes net benefit `f₁` over `boxFeasibleSet maxCrop maxEnv`. -/
def IsBoxModel1Opt (maxCrop maxEnv : ℝ) (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∧
    IsMaxOn b.netBenefit (b.boxFeasibleSet maxCrop maxEnv) pStar

theorem isBoxModel1Opt_def (maxCrop maxEnv : ℝ) (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsBoxModel1Opt maxCrop maxEnv pStar =
      (pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∧
        IsMaxOn b.netBenefit (b.boxFeasibleSet maxCrop maxEnv) pStar) := rfl

@[simp, grind =]
theorem isBoxModel1Opt_iff {maxCrop maxEnv : ℝ} {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsBoxModel1Opt maxCrop maxEnv pStar ↔
      pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∧
        IsMaxOn b.netBenefit (b.boxFeasibleSet maxCrop maxEnv) pStar := Iff.rfl

/-- Box-constrained **Model 1 under `\eqref{tarcon}`**: `pStar` maximizes `f₁` over
`boxFeasibleSet maxCrop maxEnv ∩ targetConstrainedSet`. -/
def IsBoxModel1TargetOpt (maxCrop maxEnv : ℝ) (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet ∧
    IsMaxOn b.netBenefit (b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet) pStar

theorem isBoxModel1TargetOpt_def (maxCrop maxEnv : ℝ) (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsBoxModel1TargetOpt maxCrop maxEnv pStar =
      (pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet ∧
        IsMaxOn b.netBenefit (b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet) pStar) :=
  rfl

@[simp, grind =]
theorem isBoxModel1TargetOpt_iff {maxCrop maxEnv : ℝ} {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsBoxModel1TargetOpt maxCrop maxEnv pStar ↔
      pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet ∧
        IsMaxOn b.netBenefit (b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet) pStar :=
  Iff.rfl

/-- Box-constrained **Model 2**: `pStar` minimizes EFD `f₂` over `boxFeasibleSet maxCrop maxEnv`. -/
def IsBoxModel2Opt (maxCrop maxEnv : ℝ) (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∧
    IsMinOn (fun p ↦ b.envFlowDeficit p.2) (b.boxFeasibleSet maxCrop maxEnv) pStar

theorem isBoxModel2Opt_def (maxCrop maxEnv : ℝ) (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsBoxModel2Opt maxCrop maxEnv pStar =
      (pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∧
        IsMinOn (fun p ↦ b.envFlowDeficit p.2) (b.boxFeasibleSet maxCrop maxEnv) pStar) := rfl

@[simp, grind =]
theorem isBoxModel2Opt_iff {maxCrop maxEnv : ℝ} {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsBoxModel2Opt maxCrop maxEnv pStar ↔
      pStar ∈ b.boxFeasibleSet maxCrop maxEnv ∧
        IsMinOn (fun p ↦ b.envFlowDeficit p.2) (b.boxFeasibleSet maxCrop maxEnv) pStar :=
  Iff.rfl

end BoxModels

section BoundaryAndMonotonicity

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

private lemma pumpedWater_sum_le_of_le {X : C → ℝ} {E E' : M → ℝ}
    (hpump : ∑ m : M, b.pumpedWater X E m ≤ b.totalPump) (hle : ∀ m, E' m ≤ E m) :
    ∑ m : M, b.pumpedWater X E' m ≤ b.totalPump := by
  rw [b.sum_pumpedWater_eq] at hpump ⊢
  have hsum : ∑ m : M, E' m ≤ ∑ m : M, E m := Finset.sum_le_sum fun m _ ↦ hle m
  linarith

private lemma netBenefit_lt_of_flow_le {X : C → ℝ} {E E' : M → ℝ}
    (hcost : b.surfCost < b.pumpCost) (hle : ∀ m, E' m ≤ E m) (m₀ : M) (hlt : E' m₀ < E m₀) :
    b.netBenefit (X, E) < b.netBenefit (X, E') := by
  have hdiff := b.netBenefit_sub_eq_of_eq_crops X E' E
  have hpos_sum : 0 < ∑ m : M, (E m - E' m) := by
    have hsum_lt : ∑ m : M, (0 : ℝ) < ∑ m : M, (E m - E' m) :=
      Finset.sum_lt_sum (fun m _ ↦ sub_nonneg.mpr (hle m))
        ⟨m₀, Finset.mem_univ m₀, sub_pos.mpr hlt⟩
    simpa using hsum_lt
  have hpos_prod : 0 < (b.pumpCost - b.surfCost) * ∑ m : M, (E m - E' m) :=
    mul_pos (sub_pos.mpr hcost) hpos_sum
  linarith

private lemma feasible_replace_flow {p : (C → ℝ) × (M → ℝ)} (hp : p ∈ b.feasibleSet)
    {E' : M → ℝ} (hle : ∀ m, E' m ≤ p.2 m) (hnn : ∀ m, 0 ≤ E' m) :
    (p.1, E') ∈ b.feasibleSet := by
  rw [b.mem_feasibleSet_iff] at hp ⊢
  exact ⟨b.pumpedWater_sum_le_of_le hp.1 hle, hp.2.1, hp.2.2.1, hp.2.2.2.1, hnn⟩

private lemma feasible_zero_of_mem {p : (C → ℝ) × (M → ℝ)} (hp : p ∈ b.feasibleSet) :
    (p.1, (0 : M → ℝ)) ∈ b.feasibleSet :=
  b.feasible_replace_flow hp ((b.mem_feasibleSet_iff).mp hp).2.2.2.2 fun _ ↦ le_rfl

private lemma boxFeasible_replace_flow {maxCrop maxEnv : ℝ} {p : (C → ℝ) × (M → ℝ)}
    (hp : p ∈ b.boxFeasibleSet maxCrop maxEnv) {E' : M → ℝ}
    (hle : ∀ m, E' m ≤ p.2 m) (hnn : ∀ m, 0 ≤ E' m) :
    (p.1, E') ∈ b.boxFeasibleSet maxCrop maxEnv :=
  ⟨b.feasible_replace_flow hp.1 hle hnn, hp.2.1, fun m ↦ (hle m).trans (hp.2.2 m)⟩

private lemma boxFeasible_zero_of_mem {maxCrop maxEnv : ℝ} {p : (C → ℝ) × (M → ℝ)}
    (hp : p ∈ b.boxFeasibleSet maxCrop maxEnv) :
    (p.1, (0 : M → ℝ)) ∈ b.boxFeasibleSet maxCrop maxEnv :=
  b.boxFeasible_replace_flow hp ((b.mem_feasibleSet_iff).mp hp.1).2.2.2.2 fun _ ↦ le_rfl

private lemma envFlow_eq_lower_of_isMaxOn {S : Set ((C → ℝ) × (M → ℝ))}
    {pStar : (C → ℝ) × (M → ℝ)} {L : M → ℝ} (hcost : b.surfCost < b.pumpCost)
    (hmax : IsMaxOn b.netBenefit S pStar) (hle : ∀ m, L m ≤ pStar.2 m)
    (hL_mem : (pStar.1, L) ∈ S) :
    ∀ m : M, pStar.2 m = L m := by
  intro m₀
  by_contra hne
  have hgt : L m₀ < pStar.2 m₀ := lt_of_le_of_ne (hle m₀) (Ne.symm hne)
  have hlt : b.netBenefit pStar < b.netBenefit (pStar.1, L) :=
    b.netBenefit_lt_of_flow_le (X := pStar.1) hcost hle m₀ hgt
  exact not_lt_of_ge (hmax hL_mem) hlt

/-- Whenever `C_w < C_p`, any optimal solution of Model 1 sets `Env.Flow_m = 0` in every month. -/
theorem envFlow_eq_zero_of_isModel1Opt {pStar : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (hopt : b.IsModel1Opt pStar) :
    ∀ m : M, pStar.2 m = 0 :=
  b.envFlow_eq_lower_of_isMaxOn (L := 0) hcost hopt.2
    ((b.mem_feasibleSet_iff).mp hopt.1).2.2.2.2 (b.feasible_zero_of_mem hopt.1)

/-- Whenever `C_w < C_p`, any box-constrained Model 1 optimum sets `Env.Flow_m = 0` everywhere. -/
theorem envFlow_eq_zero_of_isBoxModel1Opt {maxCrop maxEnv : ℝ} {pStar : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (hopt : b.IsBoxModel1Opt maxCrop maxEnv pStar) :
    ∀ m : M, pStar.2 m = 0 :=
  b.envFlow_eq_lower_of_isMaxOn (L := 0) hcost hopt.2
    ((b.mem_feasibleSet_iff).mp hopt.1.1).2.2.2.2 (b.boxFeasible_zero_of_mem hopt.1)

/-- Under `C_w < C_p`, every Model 1 optimum attains the theoretical maximum annual EFD. -/
theorem envFlowDeficit_eq_theoreticalMax_of_isModel1Opt {pStar : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (hopt : b.IsModel1Opt pStar) :
    b.envFlowDeficit pStar.2 = b.theoreticalMaxEFD := by
  have hpE : ∀ m, 0 ≤ pStar.2 m := ((b.mem_feasibleSet_iff).mp hopt.1).2.2.2.2
  rw [b.envFlowDeficit_eq_theoreticalMax_iff hpE]
  intro m _
  exact b.envFlow_eq_zero_of_isModel1Opt hcost hopt m

/-- Whenever `C_w < C_p` and `Tar.Env.Flow_m ≥ 0`, any optimal solution of Model 1 under
`\eqref{tarcon}` meets the environmental flow target with equality
(`Env.Flow_m = Tar.Env.Flow_m`). -/
theorem envFlow_eq_target_of_isModel1TargetOpt {pStar : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (htar : ∀ m, 0 ≤ b.targetEnvFlow m)
    (hopt : b.IsModel1TargetOpt pStar) :
    ∀ m : M, pStar.2 m = b.targetEnvFlow m :=
  b.envFlow_eq_lower_of_isMaxOn hcost hopt.2 hopt.1.2
    ⟨b.feasible_replace_flow hopt.1.1 hopt.1.2 htar, fun _ ↦ le_rfl⟩

/-- Whenever `C_w < C_p` and `Tar.Env.Flow_m ≥ 0`, any box-constrained Model 1 optimum under
`\eqref{tarcon}` satisfies `Env.Flow_m = Tar.Env.Flow_m` in every period. -/
theorem envFlow_eq_target_of_isBoxModel1TargetOpt {maxCrop maxEnv : ℝ}
    {pStar : (C → ℝ) × (M → ℝ)} (hcost : b.surfCost < b.pumpCost)
    (htar : ∀ m, 0 ≤ b.targetEnvFlow m) (hopt : b.IsBoxModel1TargetOpt maxCrop maxEnv pStar) :
    ∀ m : M, pStar.2 m = b.targetEnvFlow m := by
  have hbox : (pStar.1, b.targetEnvFlow) ∈ b.boxFeasibleSet maxCrop maxEnv :=
    b.boxFeasible_replace_flow hopt.1.1 hopt.1.2.2 htar
  exact b.envFlow_eq_lower_of_isMaxOn hcost hopt.2 hopt.1.2.2 ⟨hbox, hbox.1, fun _ ↦ le_rfl⟩

/-- Upper bound on net benefit of any feasible decision relative to Model 1 optimum `p₁` plus
the flow savings cost `(C_p - C_w) * ∑ m, p.2 m`. -/
theorem netBenefit_le_model1Opt_of_mem {p₁ p : (C → ℝ) × (M → ℝ)}
    (hopt : b.IsModel1Opt p₁) (hp : p ∈ b.feasibleSet) :
    b.netBenefit p ≤ b.netBenefit p₁ - (b.pumpCost - b.surfCost) * ∑ m : M, p.2 m := by
  have h1 : b.netBenefit (p.1, (0 : M → ℝ)) ≤ b.netBenefit p₁ :=
    hopt.2 (b.feasible_zero_of_mem hp)
  have hdiff := b.netBenefit_sub_eq_of_eq_crops p.1 0 p.2
  simp only [Pi.zero_apply, sub_zero] at hdiff
  linarith

/-- Box-constrained analogue of `netBenefit_le_model1Opt_of_mem`. -/
theorem netBenefit_le_boxModel1Opt_of_mem {maxCrop maxEnv : ℝ} {p₁ p : (C → ℝ) × (M → ℝ)}
    (hopt : b.IsBoxModel1Opt maxCrop maxEnv p₁) (hp : p ∈ b.boxFeasibleSet maxCrop maxEnv) :
    b.netBenefit p ≤ b.netBenefit p₁ - (b.pumpCost - b.surfCost) * ∑ m : M, p.2 m := by
  have h1 : b.netBenefit (p.1, (0 : M → ℝ)) ≤ b.netBenefit p₁ :=
    hopt.2 (b.boxFeasible_zero_of_mem hp)
  have hdiff := b.netBenefit_sub_eq_of_eq_crops p.1 0 p.2
  simp only [Pi.zero_apply, sub_zero] at hdiff
  linarith

/-- Whenever `C_w ≤ C_p` and `p ∈ targetConstrainedSet`, net benefit drops by at least
`(C_p - C_w) * ∑ m, Tar.Env.Flow_m` below Model 1's global optimum. -/
theorem netBenefit_le_model1Opt_sub_targetCost {p₁ p : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost ≤ b.pumpCost) (hopt : b.IsModel1Opt p₁)
    (hp : p ∈ b.targetConstrainedSet) :
    b.netBenefit p ≤
      b.netBenefit p₁ - (b.pumpCost - b.surfCost) * ∑ m : M, b.targetEnvFlow m := by
  have hle := b.netBenefit_le_model1Opt_of_mem hopt hp.1
  have hsum : ∑ m : M, b.targetEnvFlow m ≤ ∑ m : M, p.2 m :=
    Finset.sum_le_sum fun m _ ↦ hp.2 m
  have hmul : (b.pumpCost - b.surfCost) * ∑ m : M, b.targetEnvFlow m ≤
      (b.pumpCost - b.surfCost) * ∑ m : M, p.2 m :=
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hcost)
  linarith

private lemma netBenefit_target_eq_of_zero_le {p₁ : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost ≤ b.pumpCost) (hp1E : ∀ m, 0 ≤ p₁.2 m)
    (hle0 : b.netBenefit (p₁.1, 0) ≤ b.netBenefit p₁) :
    b.netBenefit (p₁.1, b.targetEnvFlow) =
      b.netBenefit p₁ - (b.pumpCost - b.surfCost) * ∑ m : M, b.targetEnvFlow m := by
  have hdiff1 := b.netBenefit_sub_eq_of_eq_crops p₁.1 0 p₁.2
  have hdiff2 := b.netBenefit_sub_eq_of_eq_crops p₁.1 0 b.targetEnvFlow
  simp only [Pi.zero_apply, sub_zero] at hdiff1 hdiff2
  have hnn : 0 ≤ (b.pumpCost - b.surfCost) * ∑ m : M, p₁.2 m :=
    mul_nonneg (sub_nonneg.mpr hcost) (Finset.sum_nonneg fun m _ ↦ hp1E m)
  have hp1_eq : b.netBenefit (p₁.1, p₁.2) = b.netBenefit p₁ := rfl
  linarith

/-- Whenever `C_w ≤ C_p`, `p₁` solves Model 1, and `(p₁.1, Tar.Env.Flow)` lies in
`targetConstrainedSet`, replacing `p₁`'s environmental flow with `Tar.Env.Flow` yields an optimal
solution of Model 1 under `\eqref{tarcon}`. -/
theorem isModel1TargetOpt_of_isModel1Opt_replace {p₁ : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost ≤ b.pumpCost) (hopt : b.IsModel1Opt p₁)
    (hfeas : (p₁.1, b.targetEnvFlow) ∈ b.targetConstrainedSet) :
    b.IsModel1TargetOpt (p₁.1, b.targetEnvFlow) := by
  have heq := b.netBenefit_target_eq_of_zero_le hcost
    ((b.mem_feasibleSet_iff).mp hopt.1).2.2.2.2 (hopt.2 (b.feasible_zero_of_mem hopt.1))
  refine ⟨hfeas, fun q hq ↦ ?_⟩
  exact (b.netBenefit_le_model1Opt_sub_targetCost hcost hopt hq).trans_eq heq.symm

/-- Box-constrained analogue of `isModel1TargetOpt_of_isModel1Opt_replace`: whenever `C_w ≤ C_p`,
`p₁` solves box-constrained Model 1 over `boxFeasibleSet maxCrop maxEnv`, and
`(p₁.1, Tar.Env.Flow)` lies in `boxFeasibleSet maxCrop maxEnv ∩ targetConstrainedSet`, the shifted
decision `(p₁.1, Tar.Env.Flow)` solves box-constrained Model 1 under `\eqref{tarcon}`. -/
theorem isBoxModel1TargetOpt_of_isBoxModel1Opt_replace {maxCrop maxEnv : ℝ}
    {p₁ : (C → ℝ) × (M → ℝ)} (hcost : b.surfCost ≤ b.pumpCost)
    (hopt : b.IsBoxModel1Opt maxCrop maxEnv p₁)
    (hfeas :
      (p₁.1, b.targetEnvFlow) ∈ b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet) :
    b.IsBoxModel1TargetOpt maxCrop maxEnv (p₁.1, b.targetEnvFlow) := by
  have heq := b.netBenefit_target_eq_of_zero_le hcost
    ((b.mem_feasibleSet_iff).mp hopt.1.1).2.2.2.2 (hopt.2 (b.boxFeasible_zero_of_mem hopt.1))
  refine ⟨hfeas, fun q hq ↦ ?_⟩
  have hle := b.netBenefit_le_boxModel1Opt_of_mem hopt hq.1
  have hsum : ∑ m : M, b.targetEnvFlow m ≤ ∑ m : M, q.2 m :=
    Finset.sum_le_sum fun m _ ↦ hq.2.2 m
  have hmul : (b.pumpCost - b.surfCost) * ∑ m : M, b.targetEnvFlow m ≤
      (b.pumpCost - b.surfCost) * ∑ m : M, q.2 m :=
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hcost)
  change b.netBenefit q ≤ b.netBenefit (p₁.1, b.targetEnvFlow)
  linarith

/-- When shifting `(p₁.1, Tar.Env.Flow)` remains feasible under Model 1's pumping capacity, the
exact profit gap between unconstrained Model 1 and `\eqref{tarcon}`-constrained Model 1 equals
`(C_p - C_w) * ∑ m, Tar.Env.Flow_m`. -/
theorem netBenefit_sub_targetOpt_eq {p₁ p₂ : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (hopt₁ : b.IsModel1Opt p₁)
    (hopt₂ : b.IsModel1TargetOpt p₂) (hfeas : (p₁.1, b.targetEnvFlow) ∈ b.targetConstrainedSet) :
    b.netBenefit p₁ - b.netBenefit p₂ =
      (b.pumpCost - b.surfCost) * ∑ m : M, b.targetEnvFlow m := by
  have h1 : b.netBenefit (p₁.1, b.targetEnvFlow) ≤ b.netBenefit p₂ := hopt₂.2 hfeas
  have h2 := b.netBenefit_le_model1Opt_sub_targetCost hcost.le hopt₁ hopt₂.1
  have hE1 : p₁.2 = 0 := funext (b.envFlow_eq_zero_of_isModel1Opt hcost hopt₁)
  have hdiff := b.netBenefit_sub_eq_of_eq_crops p₁.1 0 b.targetEnvFlow
  simp only [Pi.zero_apply, sub_zero] at hdiff
  have hp1_eq : (p₁.1, (0 : M → ℝ)) = p₁ := by
    ext x <;> simp [hE1]
  rw [hp1_eq] at hdiff
  linarith

/-- Box-constrained exact profit-drop identity when `(p₁.1, Tar.Env.Flow)` remains feasible. -/
theorem netBenefit_sub_boxTargetOpt_eq {maxCrop maxEnv : ℝ} {p₁ p₂ : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (hopt₁ : b.IsBoxModel1Opt maxCrop maxEnv p₁)
    (hopt₂ : b.IsBoxModel1TargetOpt maxCrop maxEnv p₂)
    (hfeas : (p₁.1, b.targetEnvFlow) ∈ b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet) :
    b.netBenefit p₁ - b.netBenefit p₂ =
      (b.pumpCost - b.surfCost) * ∑ m : M, b.targetEnvFlow m := by
  have h1 : b.netBenefit (p₁.1, b.targetEnvFlow) ≤ b.netBenefit p₂ := hopt₂.2 hfeas
  have h2 : b.netBenefit p₂ ≤
      b.netBenefit p₁ - (b.pumpCost - b.surfCost) * ∑ m : M, b.targetEnvFlow m := by
    have hle := b.netBenefit_le_boxModel1Opt_of_mem hopt₁ hopt₂.1.1
    have hsum : ∑ m : M, b.targetEnvFlow m ≤ ∑ m : M, p₂.2 m :=
      Finset.sum_le_sum fun m _ ↦ hopt₂.1.2.2 m
    have hmul : (b.pumpCost - b.surfCost) * ∑ m : M, b.targetEnvFlow m ≤
        (b.pumpCost - b.surfCost) * ∑ m : M, p₂.2 m :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hcost.le)
    linarith
  have hE1 : p₁.2 = 0 := funext (b.envFlow_eq_zero_of_isBoxModel1Opt hcost hopt₁)
  have hdiff := b.netBenefit_sub_eq_of_eq_crops p₁.1 0 b.targetEnvFlow
  simp only [Pi.zero_apply, sub_zero] at hdiff
  have hp1_eq : (p₁.1, (0 : M → ℝ)) = p₁ := by
    ext x <;> simp [hE1]
  rw [hp1_eq] at hdiff
  linarith

/-- Whenever `targetConstrainedSet` is nonempty, `IsModel2Opt p` holds if and only if
`p ∈ targetConstrainedSet` (equivalently `p ∈ feasibleSet ∧ envFlowDeficit p.2 = 0`). -/
theorem isModel2Opt_iff_mem_targetConstrainedSet
    (hne : b.targetConstrainedSet.Nonempty) {p : (C → ℝ) × (M → ℝ)} :
    b.IsModel2Opt p ↔ p ∈ b.targetConstrainedSet := by
  obtain ⟨q₀, hq₀⟩ := hne
  have hq₀_efd : b.envFlowDeficit q₀.2 = 0 := (b.envFlowDeficit_eq_zero_iff q₀.2).mpr hq₀.2
  constructor
  · rintro ⟨hp, hmin⟩
    have hle : b.envFlowDeficit p.2 ≤ b.envFlowDeficit q₀.2 := hmin hq₀.1
    rw [hq₀_efd] at hle
    have hp0 : b.envFlowDeficit p.2 = 0 := le_antisymm hle (b.envFlowDeficit_nonneg p.2)
    exact ⟨hp, (b.envFlowDeficit_eq_zero_iff p.2).mp hp0⟩
  · intro hp
    refine ⟨hp.1, fun q _ ↦ ?_⟩
    change b.envFlowDeficit p.2 ≤ b.envFlowDeficit q.2
    rw [(b.envFlowDeficit_eq_zero_iff p.2).mpr hp.2]
    exact b.envFlowDeficit_nonneg q.2

end BoundaryAndMonotonicity

section ParetoTradeoff

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

omit [Fintype C] in
private lemma envFlowDeficit_min_max_zero (E : M → ℝ) :
    b.envFlowDeficit (fun m ↦ min (E m) (max (b.targetEnvFlow m) 0)) = b.envFlowDeficit E := by
  simp only [envFlowDeficit_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : E m ≤ max (b.targetEnvFlow m) 0
  · simp [min_eq_left h]
  · have hlt : max (b.targetEnvFlow m) 0 < E m := lt_of_not_ge h
    have ht_lt : b.targetEnvFlow m < E m := (le_max_left _ _).trans_lt hlt
    have ht_le : b.targetEnvFlow m ≤ min (E m) (max (b.targetEnvFlow m) 0) :=
      le_min ht_lt.le (le_max_left _ _)
    rw [max_eq_right (sub_nonpos.mpr ht_le), max_eq_right (sub_nonpos.mpr ht_lt.le)]

private lemma envFlow_le_max_target_of_isModel3EfficientOn {S : Set ((C → ℝ) × (M → ℝ))}
    {pStar : (C → ℝ) × (M → ℝ)} (hcost : b.surfCost < b.pumpCost)
    (hEff : b.IsModel3EfficientOn S pStar) (hpE : ∀ m, 0 ≤ pStar.2 m)
    (hrep : ∀ E' : M → ℝ, (∀ m, E' m ≤ pStar.2 m) → (∀ m, 0 ≤ E' m) → (pStar.1, E') ∈ S) :
    ∀ m : M, pStar.2 m ≤ max (b.targetEnvFlow m) 0 := by
  intro m₀
  by_contra hgt
  have hgt' : max (b.targetEnvFlow m₀) 0 < pStar.2 m₀ := lt_of_not_ge hgt
  let E' : M → ℝ := fun m ↦ min (pStar.2 m) (max (b.targetEnvFlow m) 0)
  have hE'_nonneg : ∀ m, 0 ≤ E' m := fun m ↦ le_min (hpE m) (le_max_right _ _)
  have hE'_le : ∀ m, E' m ≤ pStar.2 m := fun m ↦ min_le_left _ _
  have hmem : (pStar.1, E') ∈ S := hrep E' hE'_le hE'_nonneg
  have hEm₀ : E' m₀ < pStar.2 m₀ := by simpa [E'] using hgt'
  have hlt_profit : b.netBenefit (pStar.1, pStar.2) < b.netBenefit (pStar.1, E') :=
    b.netBenefit_lt_of_flow_le (X := pStar.1) hcost hE'_le m₀ hEm₀
  have hpi : b.biObjective (pStar.1, E') < b.biObjective pStar := by
    rw [Pi.lt_def]
    refine ⟨fun i ↦ ?_, 0, ?_⟩
    · fin_cases i
      · exact neg_le_neg hlt_profit.le
      · simp [biObjective_one, E', b.envFlowDeficit_min_max_zero]
    · simp only [biObjective_zero, neg_lt_neg_iff]
      exact hlt_profit
  exact hEff.not_lt hmem hpi

/-- Whenever `C_w < C_p`, no Pareto-efficient point of Model 3 on `feasibleSet` wastes excess
environmental flow above `max (Tar.Env.Flow_m) 0` (in particular, `E_m ≤ Tar.Env.Flow_m` whenever
`0 ≤ Tar.Env.Flow_m`). -/
theorem envFlow_le_max_target_of_isModel3Efficient {pStar : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (hEff : b.IsModel3EfficientOn b.feasibleSet pStar) :
    ∀ m : M, pStar.2 m ≤ max (b.targetEnvFlow m) 0 :=
  b.envFlow_le_max_target_of_isModel3EfficientOn hcost hEff
    ((b.mem_feasibleSet_iff).mp hEff.mem).2.2.2.2
    fun _ hle hnn ↦ b.feasible_replace_flow hEff.mem hle hnn

/-- Box-constrained analogue of `envFlow_le_max_target_of_isModel3Efficient` under `C_w < C_p`. -/
theorem envFlow_le_max_target_of_isBoxModel3Efficient {maxCrop maxEnv : ℝ}
    {pStar : (C → ℝ) × (M → ℝ)} (hcost : b.surfCost < b.pumpCost)
    (hEff : b.IsModel3EfficientOn (b.boxFeasibleSet maxCrop maxEnv) pStar) :
    ∀ m : M, pStar.2 m ≤ max (b.targetEnvFlow m) 0 :=
  b.envFlow_le_max_target_of_isModel3EfficientOn hcost hEff
    ((b.mem_feasibleSet_iff).mp hEff.mem.1).2.2.2.2
    fun _ hle hnn ↦ b.boxFeasible_replace_flow hEff.mem hle hnn

private lemma isModel3EfficientOn_of_le_of_dominates {S : Set ((C → ℝ) × (M → ℝ))}
    {pStar : (C → ℝ) × (M → ℝ)} (hp : pStar ∈ S)
    (hdom : ∀ q ∈ S, b.netBenefit pStar ≤ b.netBenefit q →
      b.envFlowDeficit q.2 ≤ b.envFlowDeficit pStar.2 →
      b.netBenefit q ≤ b.netBenefit pStar ∧
        b.envFlowDeficit pStar.2 ≤ b.envFlowDeficit q.2) :
    b.IsModel3EfficientOn S pStar := by
  refine ⟨hp, fun q hq hlt ↦ ?_⟩
  rw [Pi.lt_def] at hlt
  rcases hlt with ⟨hle, i₀, hi₀⟩
  have hq0 : b.netBenefit pStar ≤ b.netBenefit q := by
    simpa only [biObjective_zero, neg_le_neg_iff] using hle 0
  have hq1 : b.envFlowDeficit q.2 ≤ b.envFlowDeficit pStar.2 := by
    simpa only [biObjective_one] using hle 1
  obtain ⟨hnb, hefd⟩ := hdom q hq hq0 hq1
  fin_cases i₀
  · have hlt0 : b.netBenefit pStar < b.netBenefit q := by
      simpa [biObjective_zero, neg_lt_neg_iff] using hi₀
    exact not_lt_of_ge hnb hlt0
  · have hlt1 : b.envFlowDeficit q.2 < b.envFlowDeficit pStar.2 := by
      simpa [biObjective_one] using hi₀
    exact not_lt_of_ge hefd hlt1

/-- Under `C_w < C_p`, any Model 1 optimum is Pareto efficient for Model 3 on `feasibleSet`. -/
theorem isModel3Efficient_of_isModel1Opt {pStar : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (hopt : b.IsModel1Opt pStar) :
    b.IsModel3EfficientOn b.feasibleSet pStar := by
  refine b.isModel3EfficientOn_of_le_of_dominates hopt.1 fun q hq hq0 _ ↦ ⟨hopt.2 hq, ?_⟩
  have hq_opt : b.IsModel1Opt q := ⟨hq, fun r hr ↦ (hopt.2 hr).trans hq0⟩
  have hq0_flow : q.2 = 0 := funext (b.envFlow_eq_zero_of_isModel1Opt hcost hq_opt)
  have hp0_flow : pStar.2 = 0 := funext (b.envFlow_eq_zero_of_isModel1Opt hcost hopt)
  rw [hq0_flow, hp0_flow]

/-- Under `C_w < C_p`, box-constrained Model 1 optima are Pareto efficient for Model 3 on
`boxFeasibleSet maxCrop maxEnv`. -/
theorem isBoxModel3Efficient_of_isBoxModel1Opt {maxCrop maxEnv : ℝ} {pStar : (C → ℝ) × (M → ℝ)}
    (hcost : b.surfCost < b.pumpCost) (hopt : b.IsBoxModel1Opt maxCrop maxEnv pStar) :
    b.IsModel3EfficientOn (b.boxFeasibleSet maxCrop maxEnv) pStar := by
  refine b.isModel3EfficientOn_of_le_of_dominates hopt.1 fun q hq hq0 _ ↦ ⟨hopt.2 hq, ?_⟩
  have hq_opt : b.IsBoxModel1Opt maxCrop maxEnv q := ⟨hq, fun r hr ↦ (hopt.2 hr).trans hq0⟩
  have hq0_flow : q.2 = 0 := funext (b.envFlow_eq_zero_of_isBoxModel1Opt hcost hq_opt)
  have hp0_flow : pStar.2 = 0 := funext (b.envFlow_eq_zero_of_isBoxModel1Opt hcost hopt)
  rw [hq0_flow, hp0_flow]

/-- Any optimal solution of Model 1 under `\eqref{tarcon}` is Pareto efficient for Model 3 on
`feasibleSet`. -/
theorem isModel3Efficient_of_isModel1TargetOpt {pStar : (C → ℝ) × (M → ℝ)}
    (hopt : b.IsModel1TargetOpt pStar) :
    b.IsModel3EfficientOn b.feasibleSet pStar := by
  refine b.isModel3EfficientOn_of_le_of_dominates hopt.1.1 fun q hq _ hq1 ↦ ?_
  have hp_efd : b.envFlowDeficit pStar.2 = 0 :=
    (b.envFlowDeficit_eq_zero_iff pStar.2).mpr hopt.1.2
  have hq_efd : b.envFlowDeficit q.2 = 0 :=
    le_antisymm (hq1.trans_eq hp_efd) (b.envFlowDeficit_nonneg q.2)
  have hq_tar : q ∈ b.targetConstrainedSet := ⟨hq, (b.envFlowDeficit_eq_zero_iff q.2).mp hq_efd⟩
  exact ⟨hopt.2 hq_tar, by rw [hp_efd, hq_efd]⟩

/-- Box-constrained target-constrained Model 1 optima are Pareto efficient for Model 3 on
`boxFeasibleSet maxCrop maxEnv`. -/
theorem isBoxModel3Efficient_of_isBoxModel1TargetOpt {maxCrop maxEnv : ℝ}
    {pStar : (C → ℝ) × (M → ℝ)} (hopt : b.IsBoxModel1TargetOpt maxCrop maxEnv pStar) :
    b.IsModel3EfficientOn (b.boxFeasibleSet maxCrop maxEnv) pStar := by
  refine b.isModel3EfficientOn_of_le_of_dominates hopt.1.1 fun q hq _ hq1 ↦ ?_
  have hp_efd : b.envFlowDeficit pStar.2 = 0 :=
    (b.envFlowDeficit_eq_zero_iff pStar.2).mpr hopt.1.2.2
  have hq_efd : b.envFlowDeficit q.2 = 0 :=
    le_antisymm (hq1.trans_eq hp_efd) (b.envFlowDeficit_nonneg q.2)
  have hq_tar : q ∈ b.boxFeasibleSet maxCrop maxEnv ∩ b.targetConstrainedSet :=
    ⟨hq, hq.1, (b.envFlowDeficit_eq_zero_iff q.2).mp hq_efd⟩
  exact ⟨hopt.2 hq_tar, by rw [hp_efd, hq_efd]⟩

/-- **Strict economic–ecological trade-off law along the Model 3 Pareto frontier**:
for any two Pareto-efficient points `p₁, p₂ ∈ S`, higher profit strictly requires higher EFD:
`f₁(p₁) < f₁(p₂) ↔ f₂(p₁.2) < f₂(p₂.2)`. -/
theorem netBenefit_lt_iff_envFlowDeficit_lt_of_isModel3Efficient
    {S : Set ((C → ℝ) × (M → ℝ))} {p₁ p₂ : (C → ℝ) × (M → ℝ)}
    (hp₁ : b.IsModel3EfficientOn S p₁) (hp₂ : b.IsModel3EfficientOn S p₂) :
    b.netBenefit p₁ < b.netBenefit p₂ ↔ b.envFlowDeficit p₁.2 < b.envFlowDeficit p₂.2 := by
  constructor
  · intro hlt
    by_contra hle
    have hge : b.envFlowDeficit p₂.2 ≤ b.envFlowDeficit p₁.2 := not_lt.mp hle
    have hpi : b.biObjective p₂ < b.biObjective p₁ := by
      rw [Pi.lt_def]
      refine ⟨fun i ↦ ?_, 0, by simp [biObjective_zero, hlt]⟩
      fin_cases i
      · exact neg_le_neg hlt.le
      · exact hge
    exact hp₁.not_lt hp₂.mem hpi
  · intro hlt
    by_contra hle
    have hge : b.netBenefit p₂ ≤ b.netBenefit p₁ := not_lt.mp hle
    have hpi : b.biObjective p₁ < b.biObjective p₂ := by
      rw [Pi.lt_def]
      refine ⟨fun i ↦ ?_, 1, by simp [biObjective_one, hlt]⟩
      fin_cases i
      · exact neg_le_neg hge
      · exact hlt.le
    exact hp₂.not_lt hp₁.mem hpi

end ParetoTradeoff

section ParametricFrontier

variable {C M : Type*} [Fintype M] (b : IrrigationBasin C M)

/-- EFD-budgeted feasible slice `{p ∈ S | b.envFlowDeficit p.2 ≤ δ}`. -/
def efdBudgetSet (S : Set ((C → ℝ) × (M → ℝ))) (δ : ℝ) : Set ((C → ℝ) × (M → ℝ)) :=
  {p ∈ S | b.envFlowDeficit p.2 ≤ δ}

theorem efdBudgetSet_def (S : Set ((C → ℝ) × (M → ℝ))) (δ : ℝ) :
    b.efdBudgetSet S δ = {p ∈ S | b.envFlowDeficit p.2 ≤ δ} := rfl

@[simp, grind =]
theorem mem_efdBudgetSet_iff {S : Set ((C → ℝ) × (M → ℝ))} {δ : ℝ} {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.efdBudgetSet S δ ↔ p ∈ S ∧ b.envFlowDeficit p.2 ≤ δ := Iff.rfl

theorem efdBudgetSet_subset (S : Set ((C → ℝ) × (M → ℝ))) (δ : ℝ) :
    b.efdBudgetSet S δ ⊆ S := fun _ hp ↦ hp.1

theorem efdBudgetSet_mono {S : Set ((C → ℝ) × (M → ℝ))} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    b.efdBudgetSet S δ₁ ⊆ b.efdBudgetSet S δ₂ :=
  fun _ hp ↦ ⟨hp.1, hp.2.trans hδ⟩

/-- `efdBudgetSet S δ` is compact whenever `S` is compact. -/
theorem isCompact_efdBudgetSet {S : Set ((C → ℝ) × (M → ℝ))} (hS : IsCompact S) (δ : ℝ) :
    IsCompact (b.efdBudgetSet S δ) := by
  have hclosed_slice : IsClosed {p : (C → ℝ) × (M → ℝ) | b.envFlowDeficit p.2 ≤ δ} :=
    isClosed_Iic.preimage (b.continuous_envFlowDeficit.comp continuous_snd)
  have heq : b.efdBudgetSet S δ = S ∩ {p : (C → ℝ) × (M → ℝ) | b.envFlowDeficit p.2 ≤ δ} := rfl
  rw [heq]
  exact hS.inter_right hclosed_slice

/-- `efdBudgetSet S δ` is convex whenever `S` is convex. -/
theorem convex_efdBudgetSet {S : Set ((C → ℝ) × (M → ℝ))} (hS : Convex ℝ S) (δ : ℝ) :
    Convex ℝ (b.efdBudgetSet S δ) := by
  rintro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ hsum
  refine ⟨hS hp₁.1 hp₂.1 ht₁ ht₂ hsum, ?_⟩
  have hconv := b.convexOn_envFlowDeficit.2 (Set.mem_univ p₁.2) (Set.mem_univ p₂.2) ht₁ ht₂ hsum
  simp only [smul_eq_mul] at hconv
  calc b.envFlowDeficit (t₁ • p₁ + t₂ • p₂).2
      ≤ t₁ * b.envFlowDeficit p₁.2 + t₂ * b.envFlowDeficit p₂.2 := hconv
    _ ≤ t₁ * δ + t₂ * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁.2 ht₁) (mul_le_mul_of_nonneg_left hp₂.2 ht₂)
    _ = δ := by rw [← add_mul, hsum, one_mul]

section FrontierValue

variable [Fintype C]

/-- Parametric economic–environmental trade-off function:
`tradeoffProfit S δ := sSup (b.netBenefit '' b.efdBudgetSet S δ)`. -/
noncomputable def tradeoffProfit (S : Set ((C → ℝ) × (M → ℝ))) (δ : ℝ) : ℝ :=
  sSup (b.netBenefit '' b.efdBudgetSet S δ)

theorem tradeoffProfit_def (S : Set ((C → ℝ) × (M → ℝ))) (δ : ℝ) :
    b.tradeoffProfit S δ = sSup (b.netBenefit '' b.efdBudgetSet S δ) := rfl

/-- Exact Weierstrass attainment on the EFD-budgeted slice `efdBudgetSet S δ`. -/
theorem exists_isMaxOn_efdBudgetSet {S : Set ((C → ℝ) × (M → ℝ))} (hSc : IsCompact S)
    {δ : ℝ} (hne : (b.efdBudgetSet S δ).Nonempty) :
    ∃ pStar ∈ b.efdBudgetSet S δ,
      IsMaxOn b.netBenefit (b.efdBudgetSet S δ) pStar ∧
        b.netBenefit pStar = b.tradeoffProfit S δ := by
  obtain ⟨pStar, hpStar, hmax⟩ :=
    (b.isCompact_efdBudgetSet hSc δ).exists_isMaxOn hne b.continuous_netBenefit.continuousOn
  refine ⟨pStar, hpStar, hmax, ?_⟩
  rw [tradeoffProfit_def]
  have himg : IsCompact (b.netBenefit '' b.efdBudgetSet S δ) :=
    (b.isCompact_efdBudgetSet hSc δ).image b.continuous_netBenefit
  exact le_antisymm (le_csSup himg.bddAbove ⟨pStar, hpStar, rfl⟩)
    (csSup_le (Set.image_nonempty.mpr hne) fun _ ⟨q, hq, hqeq⟩ ↦ hqeq ▸ hmax hq)

/-- **Monotonicity of the trade-off curve**: relaxing the EFD budget `δ` never decreases attainable
net agricultural benefit. -/
theorem tradeoffProfit_monoOn {S : Set ((C → ℝ) × (M → ℝ))} (hSc : IsCompact S) :
    MonotoneOn (b.tradeoffProfit S) {δ | (b.efdBudgetSet S δ).Nonempty} := by
  intro δ₁ hne₁ δ₂ hne₂ hle
  obtain ⟨p₁, hp₁, -, hp₁_eq⟩ := b.exists_isMaxOn_efdBudgetSet hSc hne₁
  obtain ⟨p₂, -, hmax₂, hp₂_eq⟩ := b.exists_isMaxOn_efdBudgetSet hSc hne₂
  rw [← hp₁_eq, ← hp₂_eq]
  exact hmax₂ (b.efdBudgetSet_mono hle hp₁)

/-- **Concavity of the economic–environmental trade-off frontier**: whenever `S` is compact and
convex, `tradeoffProfit S` is concave on `{δ | (efdBudgetSet S δ).Nonempty}` (increasing EFD
exhibits nonincreasing marginal economic returns). -/
theorem concaveOn_tradeoffProfit {S : Set ((C → ℝ) × (M → ℝ))}
    (hSc : IsCompact S) (hSv : Convex ℝ S) :
    ConcaveOn ℝ {δ | (b.efdBudgetSet S δ).Nonempty} (b.tradeoffProfit S) := by
  refine ⟨?_, fun δ₁ hne₁ δ₂ hne₂ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  · rintro δ₁ ⟨p₁, hp₁⟩ δ₂ ⟨p₂, hp₂⟩ t₁ t₂ ht₁ ht₂ hsum
    refine ⟨t₁ • p₁ + t₂ • p₂, hSv hp₁.1 hp₂.1 ht₁ ht₂ hsum, ?_⟩
    have hconv := b.convexOn_envFlowDeficit.2 (Set.mem_univ p₁.2) (Set.mem_univ p₂.2) ht₁ ht₂ hsum
    simp only [smul_eq_mul] at hconv
    calc b.envFlowDeficit (t₁ • p₁ + t₂ • p₂).2
        ≤ t₁ * b.envFlowDeficit p₁.2 + t₂ * b.envFlowDeficit p₂.2 := hconv
      _ ≤ t₁ * δ₁ + t₂ * δ₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁.2 ht₁) (mul_le_mul_of_nonneg_left hp₂.2 ht₂)
  · obtain ⟨p₁, hp₁, -, hp₁_eq⟩ := b.exists_isMaxOn_efdBudgetSet hSc hne₁
    obtain ⟨p₂, hp₂, -, hp₂_eq⟩ := b.exists_isMaxOn_efdBudgetSet hSc hne₂
    have hp_mem : t₁ • p₁ + t₂ • p₂ ∈ b.efdBudgetSet S (t₁ • δ₁ + t₂ • δ₂) := by
      refine ⟨hSv hp₁.1 hp₂.1 ht₁ ht₂ hsum, ?_⟩
      have hconv :=
        b.convexOn_envFlowDeficit.2 (Set.mem_univ p₁.2) (Set.mem_univ p₂.2) ht₁ ht₂ hsum
      simp only [smul_eq_mul] at hconv
      calc b.envFlowDeficit (t₁ • p₁ + t₂ • p₂).2
          ≤ t₁ * b.envFlowDeficit p₁.2 + t₂ * b.envFlowDeficit p₂.2 := hconv
        _ ≤ t₁ * δ₁ + t₂ * δ₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hp₁.2 ht₁)
              (mul_le_mul_of_nonneg_left hp₂.2 ht₂)
    obtain ⟨pStar, -, hmaxStar, hpStar_eq⟩ :=
      b.exists_isMaxOn_efdBudgetSet hSc ⟨t₁ • p₁ + t₂ • p₂, hp_mem⟩
    rw [← hp₁_eq, ← hp₂_eq, ← hpStar_eq]
    calc t₁ • b.netBenefit p₁ + t₂ • b.netBenefit p₂
        = b.netBenefit (t₁ • p₁ + t₂ • p₂) :=
          (b.affine_netBenefit_comb p₁ p₂ t₁ t₂ hsum).symm
      _ ≤ b.netBenefit pStar := hmaxStar hp_mem

end FrontierValue

end ParametricFrontier

end IrrigationBasin

end Papers.arxiv_2509_19629
