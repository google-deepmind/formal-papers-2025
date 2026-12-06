module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raj Kiriti Velicheti, Subhonmesh Bose,
   Tamer Başar, "Harnessing Information in Incentive Design", arXiv:2509.02493 (v1),
   https://arxiv.org/abs/2509.02493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02493.Defs
public import Papers.arxiv_2509_02493.MatrixGames

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Matrix-Game Worked Examples and Polytope Extreme Points

Complete formalization of both two-state, two-action matrix-game examples from Section 3 of
Velicheti, Bose, and Başar, *Harnessing Information in Incentive Design* (`arXiv:2509.02493v1`):
full-information (`G₁`), Bayesian (`G₂`), persuasion (`G₃`), costly monitoring (`G₄`),
extreme-point enumeration of `Ξ_{ij}`, and compiling witnesses for Section 3 discrepancies.

## Main declarations

* `ex1Game`, `ex1Prior`: first example (`eq:ex.costs`) and prior `(2/5, 3/5)`, with `G₁`–`G₃`
  results (`optCostPG1_ex1Game_ex1Prior`, `optCostAG1_ex1Game_ex1Prior`, `optCostPG2_ex1Game`,
  `concaveOn_optCostPG2Fun_ex1Game`, `optCostAG2_ex1Game`, `convexOn_optCostAG2Fun_ex1Game`,
  `optCostAG3_ex1Game`, `ex1_G3_uninformative_at_ex1Prior`).
* `extremePoints_ex1_feasibleG2_{00,01,10,11}`, `ex1_extremePoints_union_card`,
  `ex1OmittedRecSignal{01,10,11}`, `unifPairKernel`, `ex1_unifPair_infeasible`,
  `ex1_unifPair_suboptimal`: exact `Ξ_{ij}` extreme sets, proof of `6` distinct vertices, and
  refutation of the uniform-pair randomization claim at line 666.
* `ex2Game`, `ex2Prior`, `optCostPG1_ex2Game`, `feasibleG2_ex2Game_one_zero_empty`,
  `optCostPG2_ex2Game`, `optCostAG2_ex2Game`, `simplexBiconjugate_optCostAG2Fun_ex2Game`,
  `optCostAG3_ex2Game`, `ex2_G3_fullRevelation_at_ex2Prior`: second example (`eq:ex.costs1`),
  infeasible `(v₂, v₁)` polytope, persuasion gain at `(3/4, 1/4)`, and full revelation.
* `ex2PaperSplitKernel`, `ex2PaperSplit_agent_cost`, `ex2PaperSplit_principal_g4_gt`,
  `ex2_g4_channel_lower_bound`, `lt_optCostPG4_ex2Game`, `ex2ImprovedSplitKernel`,
  `optCostPG4_ex2Game_lt_optCostPG2`, `ex2_G3_strictly_better_than_G4`: `G₄` bounds showing
  `188 / 100 < J_{P,4}^\star(μ₀) < 2 = J_{P,2}^\star(μ₀)` and `1 = J_{P,3}^\star < J_{P,4}^\star`.

## Source correspondence

* `\label{eq:ex.costs}` (`arxivCDC.tex`, lines 418–461, 504–513,
  526–532, 626–679): Example 1 definitions, `G₁`–`G₃`, and `Ξ_{ij}` extreme points.
* `\label{eq:ex.costs1}` (`arxivCDC.tex`, lines 698–729, 787–797):
  Example 2 definitions, `G₂`–`G₄`, full revelation, and `κ = 2` channel analysis.

## Formalization Notes

* `arxivCDC.tex` (`arXiv:2509.02493v1`), lines 626–666 omits
  `(1/2, 0)` from `Ξ_{1,2}` and `Ξ_{2,2}` and `(1, 1)` from `Ξ_{2,1}`, claiming `4` distinct
  extreme matrices instead of `6` (`ex1_extremePoints_union_card`), and asserts that uniformly
  randomizing across any two elements of `⋃ Ξ_{ij}` solves `prog: g3_agent`, whereas pairs can
  be `isRecLPFeasible`-infeasible (`ex1_unifPair_infeasible`) or suboptimal
  (`ex1_unifPair_suboptimal`).
* Line 787 claims under `ex2Game` (`μ₀(θ₁) = 0.75`, `κ = 2`) that the `(0.01, 0.87)` split yields
  Principal cost `1.88` and Agent cost `1.75` (same as `G₂` Agent cost `1.75`). In fact,
  `optCostAG2 ex2Game ex2Prior = 2 ≠ 7/4`, that split gives Agent cost `4003 / 2150 ≠ 7/4` and
  Principal `G₄` cost `> 199 / 100`, and `188 / 100 < optCostPG4 ex2Game 2 ex2Prior ... < 2`.
-/

public section

open Filter Set
open scoped BigOperators

namespace Papers.arxiv_2509_02493

/-! ### Private `Fin 2` Matrix, Simplex, and Policy Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private noncomputable def binSimplex (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Convexity.StdSimplex ℝ (Fin 2) :=
  GameTheory.simplexOfWeights (fun i : Fin 2 ↦ if i = 0 then p else 1 - p)
    (fun i ↦ by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])

@[simp] private lemma binSimplex_weights_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binSimplex p hp0 hp1).weights 0 = p := by simp [binSimplex]

@[simp] private lemma binSimplex_weights_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binSimplex p hp0 hp1).weights 1 = 1 - p := by simp [binSimplex]

private noncomputable def binPolicy (p₁ p₂ : ℝ) (h10 : 0 ≤ p₁) (h11 : p₁ ≤ 1)
    (h20 : 0 ≤ p₂) (h21 : p₂ ≤ 1) : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  fun v ↦ if v = 0 then binSimplex p₁ h10 h11 else binSimplex p₂ h20 h21

@[simp] private lemma binPolicy_zero (p₁ p₂ : ℝ) {h10 : 0 ≤ p₁} {h11 : p₁ ≤ 1} {h20 : 0 ≤ p₂}
    {h21 : p₂ ≤ 1} : binPolicy p₁ p₂ h10 h11 h20 h21 0 = binSimplex p₁ h10 h11 := rfl

@[simp] private lemma binPolicy_one (p₁ p₂ : ℝ) {h10 : 0 ≤ p₁} {h11 : p₁ ≤ 1} {h20 : 0 ≤ p₂}
    {h21 : p₂ ≤ 1} : binPolicy p₁ p₂ h10 h11 h20 h21 1 = binSimplex p₂ h20 h21 := rfl

private lemma simplex_fin2_weights_one (q : Convexity.StdSimplex ℝ (Fin 2)) :
    q.weights 1 = 1 - q.weights 0 := by
  have ht := q.total_of_fintype; rw [Fin.sum_univ_two] at ht; linarith

private lemma simplex_fin2_weights_mem_Icc (q : Convexity.StdSimplex ℝ (Fin 2)) :
    q.weights 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨q.weights_nonneg 0, q.weights_apply_le_one 0⟩

private lemma expectedMatrixCost_mat2 (a b c d : ℝ) (q : Convexity.StdSimplex ℝ (Fin 2))
    (v : Fin 2) :
    expectedMatrixCost (mat2 a b c d) q v =
      if v = 0 then q.weights 0 * a + (1 - q.weights 0) * c
      else q.weights 0 * b + (1 - q.weights 0) * d := by
  rw [expectedMatrixCost_apply, Fin.sum_univ_two, simplex_fin2_weights_one q]
  rcases fin2_cases v with rfl | rfl <;> simp [mat2]

private lemma csInf_eq_of_mem_of_le {S : Set ℝ} {c : ℝ} (hc : c ∈ S) (hle : ∀ x ∈ S, c ≤ x) :
    sInf S = c := le_antisymm (csInf_le ⟨c, hle⟩ hc) (le_csInf ⟨c, hc⟩ hle)

/-! ### Example 1 (`eq:ex.costs`): Definitions and Coordinate Reductions -/

/-- Cost matrices for the first Section 3 example (`eq:ex.costs`). -/
def ex1Game : MatrixGame (Fin 2) (Fin 2) (Fin 2) where
  costP θ := if θ = 0 then mat2 5 5 5 1 else mat2 5 1 5 5
  costA θ := if θ = 0 then mat2 4 3 2 3 else mat2 2 3 4 2

/-- Coordinate evaluation for `ex1Game.costP`. -/
@[simp] theorem ex1Game_costP_apply (θ i j : Fin 2) : ex1Game.costP θ i j =
    if θ = 0 then (if i = 0 then 5 else if j = 0 then 5 else 1)
    else (if i = 0 then (if j = 0 then 5 else 1) else 5) := by
  unfold ex1Game mat2; rcases fin2_cases θ with rfl | rfl <;>
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp

/-- Coordinate evaluation for `ex1Game.costA`. -/
@[simp] theorem ex1Game_costA_apply (θ i j : Fin 2) : ex1Game.costA θ i j =
    if θ = 0 then (if i = 0 then (if j = 0 then 4 else 3) else (if j = 0 then 2 else 3))
    else (if i = 0 then (if j = 0 then 2 else 3) else (if j = 0 then 4 else 2)) := by
  unfold ex1Game mat2; rcases fin2_cases θ with rfl | rfl <;>
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp

/-- Prior belief `(2/5, 3/5)` for the first Section 3 example. -/
noncomputable def ex1Prior : Convexity.StdSimplex ℝ (Fin 2) :=
  binSimplex (2 / 5) (by norm_num) (by norm_num)

/-- Evaluation of `ex1Prior` at state `0`. -/
@[simp] theorem ex1Prior_weights_zero : ex1Prior.weights 0 = 2 / 5 := by simp [ex1Prior]

/-- Evaluation of `ex1Prior` at state `1`. -/
@[simp] theorem ex1Prior_weights_one : ex1Prior.weights 1 = 3 / 5 := by simp [ex1Prior]; norm_num

private lemma ex1_expP_eval (θ v : Fin 2) (q : Convexity.StdSimplex ℝ (Fin 2)) :
    expectedMatrixCost (ex1Game.costP θ) q v = match θ, v with
      | 0, 0 => 5 | 0, 1 => 1 + 4 * q.weights 0
      | 1, 0 => 5 | 1, 1 => 5 - 4 * q.weights 0 := by
  unfold ex1Game; rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero] <;> rw [expectedMatrixCost_mat2] <;> simp <;> ring

private lemma ex1_expA_eval (θ v : Fin 2) (q : Convexity.StdSimplex ℝ (Fin 2)) :
    expectedMatrixCost (ex1Game.costA θ) q v = match θ, v with
      | 0, 0 => 2 + 2 * q.weights 0 | 0, 1 => 3
      | 1, 0 => 4 - 2 * q.weights 0 | 1, 1 => 2 + q.weights 0 := by
  unfold ex1Game; rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero] <;> rw [expectedMatrixCost_mat2] <;> simp <;> ring

private lemma ex1_feasibleG1_iff (γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (θ v : Fin 2) :
    γ ∈ feasibleG1 ex1Game θ v ↔ match θ, v with
      | 0, 0 => (γ 0).weights 0 ≤ 1 / 2
      | 0, 1 => 1 / 2 ≤ (γ 0).weights 0
      | 1, 0 => 2 ≤ 2 * (γ 0).weights 0 + (γ 1).weights 0
      | 1, 1 => 2 * (γ 0).weights 0 + (γ 1).weights 0 ≤ 2 := by
  rw [mem_feasibleG1_iff, Fin.forall_fin_two]
  rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
    simp only [ex1_expA_eval] <;> exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-! ### Example 1, Game `G₁` -/

/-- Optimal `G₁` policy in state `0` for `ex1Game`: `γ(v₁; θ₁) = (1/2, 1/2), γ(v₂; θ₁) = (0, 1)`. -/
noncomputable def ex1OptPolicyG1State0 : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Optimal `G₁` policy in state `1` for `ex1Game`: `γ(v₁; θ₂) = (0, 1), γ(v₂; θ₂) = (1, 0)`. -/
noncomputable def ex1OptPolicyG1State1 : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `ex1OptPolicyG1State0` induces agent response `1` (`v₂`) in state `0`. -/
theorem ex1OptPolicyG1State0_mem_feasibleG1 : ex1OptPolicyG1State0 ∈ feasibleG1 ex1Game 0 1 := by
  rw [ex1_feasibleG1_iff]; simp [ex1OptPolicyG1State0]

/-- `ex1OptPolicyG1State1` induces agent response `1` (`v₂`) in state `1`. -/
theorem ex1OptPolicyG1State1_mem_feasibleG1 : ex1OptPolicyG1State1 ∈ feasibleG1 ex1Game 1 1 := by
  rw [ex1_feasibleG1_iff]; simp [ex1OptPolicyG1State1]

/-- In `ex1Game`, Principal's optimal `G₁` cost in state `0` is `1`. -/
theorem optCostPG1State_ex1Game_zero : optCostPG1State ex1Game 0 = 1 := by
  rw [optCostPG1State_def]; refine csInf_eq_of_mem_of_le ⟨1, ex1OptPolicyG1State0,
    ex1OptPolicyG1State0_mem_feasibleG1, by rw [ex1_expP_eval]; simp [ex1OptPolicyG1State0]⟩ ?_
  rintro c ⟨v, γ, -, rfl⟩; rcases fin2_cases v with rfl | rfl <;>
    rw [ex1_expP_eval] <;> [norm_num; linarith [(γ 1).weights_nonneg 0]]

/-- In `ex1Game`, Principal's optimal `G₁` cost in state `1` is `1`. -/
theorem optCostPG1State_ex1Game_one : optCostPG1State ex1Game 1 = 1 := by
  rw [optCostPG1State_def]; refine csInf_eq_of_mem_of_le ⟨1, ex1OptPolicyG1State1,
    ex1OptPolicyG1State1_mem_feasibleG1,
    by rw [ex1_expP_eval]; simp [ex1OptPolicyG1State1]; norm_num⟩ ?_
  rintro c ⟨v, γ, -, rfl⟩; rcases fin2_cases v with rfl | rfl <;>
    rw [ex1_expP_eval] <;> [norm_num; linarith [(γ 1).weights_apply_le_one 0]]

/-- In `ex1Game` under `ex1Prior`, Principal's optimal `G₁` cost is `1`. -/
theorem optCostPG1_ex1Game_ex1Prior : optCostPG1 ex1Game ex1Prior = 1 := by
  rw [optCostPG1_apply, Fin.sum_univ_two, optCostPG1State_ex1Game_zero,
    optCostPG1State_ex1Game_one]; simp; norm_num

/-- In `ex1Game`, Agent's optimistic `G₁` cost in state `0` is `3`. -/
theorem optCostAG1State_ex1Game_zero : optCostAG1State ex1Game 0 = 3 := by
  rw [optCostAG1State_def]; refine csInf_eq_of_mem_of_le ⟨1, ex1OptPolicyG1State0,
    ex1OptPolicyG1State0_mem_feasibleG1,
    by rw [optCostPG1State_ex1Game_zero, ex1_expP_eval]; simp [ex1OptPolicyG1State0],
    by rw [ex1_expA_eval]⟩ ?_
  rintro a ⟨v, γ, -, hP, rfl⟩; rw [optCostPG1State_ex1Game_zero] at hP
  rcases fin2_cases v with rfl | rfl
  · rw [ex1_expP_eval] at hP; norm_num at hP
  · rw [ex1_expA_eval]

/-- In `ex1Game`, Agent's optimistic `G₁` cost in state `1` is `3`. -/
theorem optCostAG1State_ex1Game_one : optCostAG1State ex1Game 1 = 3 := by
  rw [optCostAG1State_def]; refine csInf_eq_of_mem_of_le ⟨1, ex1OptPolicyG1State1,
    ex1OptPolicyG1State1_mem_feasibleG1,
    by rw [optCostPG1State_ex1Game_one, ex1_expP_eval]; simp [ex1OptPolicyG1State1]; norm_num,
    by rw [ex1_expA_eval]; simp [ex1OptPolicyG1State1]; norm_num⟩ ?_
  rintro a ⟨v, γ, -, hP, rfl⟩; rw [optCostPG1State_ex1Game_one] at hP
  rcases fin2_cases v with rfl | rfl
  · rw [ex1_expP_eval] at hP; norm_num at hP
  · rw [ex1_expP_eval] at hP; rw [ex1_expA_eval]; linarith

/-- In `ex1Game` under `ex1Prior`, Agent's optimistic `G₁` cost is `3`. -/
theorem optCostAG1_ex1Game_ex1Prior : optCostAG1 ex1Game ex1Prior = 3 := by
  rw [optCostAG1_apply, Fin.sum_univ_two, optCostAG1State_ex1Game_zero,
    optCostAG1State_ex1Game_one]; simp; norm_num

/-! ### Example 1, Games `G₂` and `G₃` -/

/-- Optimal `G₂` policy for `ex1Game` at `ex1Prior`: `γ(v₁) = (0, 1)`, `γ(v₂) = (1, 0)`. -/
noncomputable def ex1OptPolicyG2 : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Agent response profile `(v₁, v₂)` (`fun θ ↦ θ`) paired with `ex1OptPolicyG2`. -/
def ex1OptRespG2 : Fin 2 → Fin 2 := fun θ ↦ θ

private noncomputable def ex1AltPolicyG2 : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def ex1AltRespG2 : Fin 2 → Fin 2 := fun θ ↦ if θ = 0 then 1 else 0

/-- `ex1OptPolicyG2` is `G₂`-feasible for agent response profile `ex1OptRespG2 = (0, 1)`. -/
theorem ex1OptPolicyG2_mem_feasibleG2 : ex1OptPolicyG2 ∈ feasibleG2 ex1Game ex1OptRespG2 := by
  rw [feasibleG2_def, Set.mem_ofPred_eq]; intro θ; rcases fin2_cases θ with rfl | rfl <;>
    rw [ex1_feasibleG1_iff] <;> simp [ex1OptPolicyG2, ex1OptRespG2]

private lemma ex1AltPolicyG2_mem_feasibleG2 : ex1AltPolicyG2 ∈ feasibleG2 ex1Game ex1AltRespG2 := by
  rw [feasibleG2_def, Set.mem_ofPred_eq]; intro θ; rcases fin2_cases θ with rfl | rfl <;>
    rw [ex1_feasibleG1_iff] <;> simp [ex1AltPolicyG2, ex1AltRespG2]; norm_num

private lemma policyCostP_fin2 (G : MatrixGame (Fin 2) (Fin 2) (Fin 2)) (x : Fin 2 → ℝ)
    (σ : Fin 2 → Fin 2) (γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) :
    policyCostP G x σ γ = x 0 * expectedMatrixCost (G.costP 0) (γ (σ 0)) (σ 0) +
      x 1 * expectedMatrixCost (G.costP 1) (γ (σ 1)) (σ 1) := by
  rw [policyCostP_apply, Fin.sum_univ_two]

private lemma policyCostA_fin2 (G : MatrixGame (Fin 2) (Fin 2) (Fin 2)) (x : Fin 2 → ℝ)
    (σ : Fin 2 → Fin 2) (γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) :
    policyCostA G x σ γ = x 0 * expectedMatrixCost (G.costA 0) (γ (σ 0)) (σ 0) +
      x 1 * expectedMatrixCost (G.costA 1) (γ (σ 1)) (σ 1) := by
  rw [policyCostA_apply, Fin.sum_univ_two]

private lemma ex1_policyCostP_le_of_feasible (μ : Convexity.StdSimplex ℝ (Fin 2))
    {σ : Fin 2 → Fin 2} {γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)} :
    min (1 + 4 * μ.weights 0) (5 - 4 * μ.weights 0) ≤ policyCostP ex1Game μ.weights σ γ := by
  set q := μ.weights 0; have ⟨hq0, hq1⟩ : 0 ≤ q ∧ q ≤ 1 := simplex_fin2_weights_mem_Icc μ
  have ⟨hp20, hp21⟩ := simplex_fin2_weights_mem_Icc (γ 1)
  rw [policyCostP_fin2, simplex_fin2_weights_one μ]
  rcases fin2_cases (σ 0) with hσ0 | hσ0 <;> rcases fin2_cases (σ 1) with hσ1 | hσ1 <;>
    rw [hσ0, hσ1, ex1_expP_eval, ex1_expP_eval]
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_left_le (by nlinarith)
  · exact min_le_of_right_le (by nlinarith)
  · by_cases hqhalf : q ≤ 1 / 2
    · have : 0 ≤ (1 - 2 * q) * (1 - (γ 1).weights 0) := mul_nonneg (by linarith) (by linarith)
      exact min_le_of_left_le (by nlinarith)
    · have : 0 ≤ (2 * q - 1) * (γ 1).weights 0 := mul_nonneg (by linarith) hp20
      exact min_le_of_right_le (by nlinarith)

private lemma ex1OptPolicyG2_costs (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    policyCostP ex1Game μ.weights ex1OptRespG2 ex1OptPolicyG2 = 1 + 4 * μ.weights 0 ∧
      policyCostA ex1Game μ.weights ex1OptRespG2 ex1OptPolicyG2 = 3 - μ.weights 0 := by
  rw [policyCostP_fin2, policyCostA_fin2, simplex_fin2_weights_one μ]
  simp only [ex1OptRespG2, ex1_expP_eval, ex1_expA_eval]
  simp [ex1OptPolicyG2]; constructor <;> ring

private lemma ex1AltPolicyG2_costs (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    policyCostP ex1Game μ.weights ex1AltRespG2 ex1AltPolicyG2 = 5 - 4 * μ.weights 0 ∧
      policyCostA ex1Game μ.weights ex1AltRespG2 ex1AltPolicyG2 = 2 + μ.weights 0 := by
  rw [policyCostP_fin2, policyCostA_fin2, simplex_fin2_weights_one μ]
  simp only [ex1AltRespG2, ↓reduceIte, one_ne_zero, ex1_expP_eval, ex1_expA_eval]
  simp [ex1AltPolicyG2]; constructor <;> ring

/-- Closed-form Principal `G₂` optimal cost for `ex1Game` across all simplex beliefs `μ`. -/
theorem optCostPG2_ex1Game (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    optCostPG2 ex1Game μ = min (1 + 4 * μ.weights 0) (5 - 4 * μ.weights 0) := by
  rw [optCostPG2_apply, optCostPG2Fun_def]; refine csInf_eq_of_mem_of_le ?_ (fun c hc ↦ by
    rcases hc with ⟨σ, γ, -, rfl⟩; exact ex1_policyCostP_le_of_feasible μ)
  by_cases hq : μ.weights 0 ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact ⟨ex1OptRespG2, ex1OptPolicyG2, mem_bayesFeasibleG2_iff.mpr ex1OptPolicyG2_mem_feasibleG2,
      (ex1OptPolicyG2_costs μ).1.symm⟩
  · rw [min_eq_right (by linarith)]
    exact ⟨ex1AltRespG2, ex1AltPolicyG2, mem_bayesFeasibleG2_iff.mpr ex1AltPolicyG2_mem_feasibleG2,
      (ex1AltPolicyG2_costs μ).1.symm⟩

/-- Concavity of `optCostPG2Fun ex1Game` on the standard simplex (Figure `principal_cost1`). -/
theorem concaveOn_optCostPG2Fun_ex1Game :
    ConcaveOn ℝ (Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦ (μ.weights : Fin 2 → ℝ))
      (optCostPG2Fun ex1Game) := by
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 2), ?_⟩
  rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
  obtain ⟨μ, hμ⟩ := (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 2))
    ⟨μ₁, rfl⟩ ⟨μ₂, rfl⟩ ha hb hab
  rw [← hμ, ← optCostPG2_apply, ← optCostPG2_apply, ← optCostPG2_apply,
    optCostPG2_ex1Game μ, optCostPG2_ex1Game μ₁, optCostPG2_ex1Game μ₂]
  have h0 : μ.weights 0 = a * μ₁.weights 0 + b * μ₂.weights 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hμ 0
  rw [h0]; set q₁ := μ₁.weights 0; set q₂ := μ₂.weights 0
  simp only [smul_eq_mul]; refine le_min ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (1 + 4 * q₁) (5 - 4 * q₁)) ha,
      mul_le_mul_of_nonneg_left (min_le_left (1 + 4 * q₂) (5 - 4 * q₂)) hb]
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_right (1 + 4 * q₁) (5 - 4 * q₁)) ha,
      mul_le_mul_of_nonneg_left (min_le_right (1 + 4 * q₂) (5 - 4 * q₂)) hb]

/-- Continuity of `optCostPG2Fun ex1Game` on the standard simplex. -/
theorem continuousOn_optCostPG2Fun_ex1Game :
    ContinuousOn (optCostPG2Fun ex1Game)
      (Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦ (μ.weights : Fin 2 → ℝ)) := by
  have hg : Continuous (fun x : Fin 2 → ℝ ↦ min (1 + 4 * x 0) (5 - 4 * x 0)) := by fun_prop
  exact hg.continuousOn.congr (by rintro _ ⟨μ, rfl⟩; rw [← optCostPG2_apply, optCostPG2_ex1Game μ])

/-- At `ex1Prior` (`q = 2/5`), `ex1OptPolicyG2` with response `(0, 1)` attains `G₂` Principal
and Agent equilibrium costs `13 / 5`. -/
theorem optCostPG2_ex1Game_ex1Prior : optCostPG2 ex1Game ex1Prior = 13 / 5 ∧
    policyCostP ex1Game ex1Prior.weights ex1OptRespG2 ex1OptPolicyG2 = 13 / 5 ∧
    policyCostA ex1Game ex1Prior.weights ex1OptRespG2 ex1OptPolicyG2 = 13 / 5 := by
  have ⟨hP, hA⟩ := ex1OptPolicyG2_costs ex1Prior
  rw [ex1Prior_weights_zero] at hP hA
  exact ⟨by rw [optCostPG2_ex1Game, ex1Prior_weights_zero]; norm_num, by linarith, by linarith⟩

/-- `optCostPG2 ex1Game` peaks at `3` at uniform prior and equals `1` at Dirac beliefs. -/
theorem optCostPG2_ex1Game_endpoints : optCostPG2 ex1Game (refPriorUniform (Fin 2)) = 3 ∧
    optCostPG2 ex1Game (Convexity.StdSimplex.single 0) = 1 ∧
    optCostPG2 ex1Game (Convexity.StdSimplex.single 1) = 1 := by
  simp only [optCostPG2_ex1Game, refPriorUniform_apply, Fintype.card_fin,
    Convexity.StdSimplex.weights_single]; norm_num

private lemma ex1_policyCostA_le_of_optP (μ : Convexity.StdSimplex ℝ (Fin 2))
    {σ : Fin 2 → Fin 2} {γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)}
    (hγ : γ ∈ feasibleG2 ex1Game σ)
    (hP : policyCostP ex1Game μ.weights σ γ = optCostPG2 ex1Game μ) :
    (if μ.weights 0 ≤ 1 / 2 then 3 - μ.weights 0 else 2 + μ.weights 0) ≤
      policyCostA ex1Game μ.weights σ γ := by
  set q := μ.weights 0; have ⟨hq0, hq1⟩ : 0 ≤ q ∧ q ≤ 1 := simplex_fin2_weights_mem_Icc μ
  have ⟨hp10, hp11⟩ := simplex_fin2_weights_mem_Icc (γ 0)
  have ⟨hp20, hp21⟩ := simplex_fin2_weights_mem_Icc (γ 1)
  rw [optCostPG2_ex1Game] at hP; rw [feasibleG2_def, Set.mem_ofPred_eq] at hγ
  have h0 := (ex1_feasibleG1_iff γ 0 (σ 0)).mp (hγ 0)
  have h1 := (ex1_feasibleG1_iff γ 1 (σ 1)).mp (hγ 1)
  rw [policyCostP_fin2, simplex_fin2_weights_one μ] at hP
  rw [policyCostA_fin2, simplex_fin2_weights_one μ]
  rcases fin2_cases (σ 0) with hσ0 | hσ0 <;> rcases fin2_cases (σ 1) with hσ1 | hσ1 <;>
    simp only [hσ0, hσ1] at h0 h1 <;> simp only [hσ0, hσ1, ex1_expP_eval] at hP <;>
    simp only [hσ0, hσ1, ex1_expA_eval]
  · rw [show (γ 0).weights 0 = 1 / 2 by linarith]; split_ifs <;> linarith
  · split_ifs with hq
    · rw [min_eq_left (by linarith)] at hP
      have hp2 : (γ 1).weights 0 = 1 := by
        rcases mul_eq_zero.mp (by linarith : (1 - q) * (1 - (γ 1).weights 0) = 0) with h | h <;>
          linarith
      rw [hp2]; nlinarith [mul_nonneg hq0 hp10]
    · rw [min_eq_right (by linarith)] at hP
      nlinarith [show 1 + 4 * q ≤ 5 - 4 * (1 - q) * (γ 1).weights 0 by nlinarith]
  · split_ifs with hq
    · rw [min_eq_left (by linarith)] at hP
      rcases eq_or_lt_of_le hq with hq_eq | hq_lt
      · dsimp only [q] at hq_eq; rw [hq_eq] at hP ⊢
        rw [show (γ 0).weights 0 = 1 by linarith]; linarith
      · have : 5 - 4 * q ≤ q * (1 + 4 * (γ 1).weights 0) + (1 - q) * 5 := by nlinarith
        linarith
    · rw [min_eq_right (by linarith)] at hP
      have hp2 : (γ 1).weights 0 = 0 :=
        (mul_eq_zero.mp (by nlinarith : q * (γ 1).weights 0 = 0)).resolve_left (by linarith)
      rw [show (γ 0).weights 0 = 1 by linarith]; ring_nf; linarith
  · split_ifs with hq
    · rw [min_eq_left (by linarith)] at hP
      rcases eq_or_lt_of_le hq with hq_eq | hq_lt
      · dsimp only [q] at hq_eq; rw [hq_eq] at hP ⊢; linarith
      · have hp2 : (γ 1).weights 0 = 1 := by
          rcases mul_eq_zero.mp (by linarith : (1 - 2 * q) * (1 - (γ 1).weights 0) = 0) with
            h | h <;> linarith
        rw [hp2]; linarith
    · nlinarith [mul_nonneg (show 0 ≤ 1 - q by linarith) hp20]

/-- Closed-form optimistic Agent `G₂` cost for `ex1Game` across all simplex beliefs `μ`. -/
theorem optCostAG2_ex1Game (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    optCostAG2 ex1Game μ = if μ.weights 0 ≤ 1 / 2 then 3 - μ.weights 0 else 2 + μ.weights 0 := by
  rw [optCostAG2_apply, optCostAG2Fun_def]; refine csInf_eq_of_mem_of_le ?_ ?_
  · by_cases hq : μ.weights 0 ≤ 1 / 2
    · simp only [hq, ↓reduceIte]; refine ⟨ex1OptRespG2, ex1OptPolicyG2,
        mem_bayesFeasibleG2_iff.mpr ex1OptPolicyG2_mem_feasibleG2, ?_,
        (ex1OptPolicyG2_costs μ).2.symm⟩
      rw [← optCostPG2_apply, optCostPG2_ex1Game, min_eq_left (by linarith)]
      exact (ex1OptPolicyG2_costs μ).1
    · simp only [hq, ↓reduceIte]; refine ⟨ex1AltRespG2, ex1AltPolicyG2,
        mem_bayesFeasibleG2_iff.mpr ex1AltPolicyG2_mem_feasibleG2, ?_,
        (ex1AltPolicyG2_costs μ).2.symm⟩
      rw [← optCostPG2_apply, optCostPG2_ex1Game, min_eq_right (by linarith)]
      exact (ex1AltPolicyG2_costs μ).1
  · rintro a ⟨σ, γ, hγ, hP, rfl⟩
    exact ex1_policyCostA_le_of_optP μ (mem_bayesFeasibleG2_iff.mp hγ)
      (by simpa only [optCostPG2_apply] using hP)

/-- Rewrite `optCostAG2 ex1Game μ` as the pointwise maximum `max (3 - q) (2 + q)`. -/
theorem optCostAG2_ex1Game_eq_max (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    optCostAG2 ex1Game μ = max (3 - μ.weights 0) (2 + μ.weights 0) := by
  rw [optCostAG2_ex1Game]; split_ifs <;>
    [exact (max_eq_left (by linarith)).symm; exact (max_eq_right (by linarith)).symm]

/-- At `ex1Prior` (`q = 2/5`), Agent's `G₂` equilibrium cost is `13 / 5`. -/
theorem optCostAG2_ex1Game_ex1Prior : optCostAG2 ex1Game ex1Prior = 13 / 5 := by
  rw [optCostAG2_ex1Game, ex1Prior_weights_zero]; norm_num

/-- Convexity of `optCostAG2Fun ex1Game` on the standard simplex. -/
theorem convexOn_optCostAG2Fun_ex1Game :
    ConvexOn ℝ (Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦ (μ.weights : Fin 2 → ℝ))
      (optCostAG2Fun ex1Game) := by
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 2), ?_⟩
  rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
  obtain ⟨μ, hμ⟩ := (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 2))
    ⟨μ₁, rfl⟩ ⟨μ₂, rfl⟩ ha hb hab
  rw [← hμ, ← optCostAG2_apply, ← optCostAG2_apply, ← optCostAG2_apply,
    optCostAG2_ex1Game_eq_max μ, optCostAG2_ex1Game_eq_max μ₁, optCostAG2_ex1Game_eq_max μ₂]
  have h0 : μ.weights 0 = a * μ₁.weights 0 + b * μ₂.weights 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hμ 0
  rw [h0]; set q₁ := μ₁.weights 0; set q₂ := μ₂.weights 0
  simp only [smul_eq_mul]; refine max_le ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (3 - q₁) (2 + q₁)) ha,
      mul_le_mul_of_nonneg_left (le_max_left (3 - q₂) (2 + q₂)) hb]
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_right (3 - q₁) (2 + q₁)) ha,
      mul_le_mul_of_nonneg_left (le_max_right (3 - q₂) (2 + q₂)) hb]

/-- Continuity of `optCostAG2Fun ex1Game` on the standard simplex. -/
theorem continuousOn_optCostAG2Fun_ex1Game :
    ContinuousOn (optCostAG2Fun ex1Game)
      (Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦ (μ.weights : Fin 2 → ℝ)) := by
  have hg : Continuous (fun x : Fin 2 → ℝ ↦ max (3 - x 0) (2 + x 0)) := by fun_prop
  exact hg.continuousOn.congr
    (by rintro _ ⟨μ, rfl⟩; rw [← optCostAG2_apply, optCostAG2_ex1Game_eq_max μ])

/-- In `ex1Game`, persuasion offers zero advantage for the Agent: `J_{A,3}^\star = J_{A,2}^\star`
everywhere, attained by uninformative signaling. -/
theorem optCostAG3_ex1Game (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    optCostAG3 ex1Game μ = optCostAG2 ex1Game μ := by
  have hbdd : BddAbove ((optCostAG2Fun ex1Game) ''
      Set.range fun ν : Convexity.StdSimplex ℝ (Fin 2) ↦ (ν.weights : Fin 2 → ℝ)) :=
    ⟨3, by rintro _ ⟨_, ⟨ν, rfl⟩, rfl⟩; rw [← optCostAG2_apply, optCostAG2_ex1Game_eq_max ν]
           exact max_le (by linarith [ν.weights_nonneg 0]) (by linarith [ν.weights_apply_le_one 0])⟩
  rw [optCostAG3_def, GameTheory.persuasionValue_eq_simplexBiconjugate hbdd
    continuousOn_optCostAG2Fun_ex1Game.lowerSemicontinuousOn μ,
    GameTheory.simplexBiconjugate_eq_self_of_convexOn convexOn_optCostAG2Fun_ex1Game
      continuousOn_optCostAG2Fun_ex1Game.lowerSemicontinuousOn μ, optCostAG2_apply]

/-- At `ex1Prior`, uninformative signaling attains `optCostAG3 ex1Game ex1Prior = 13 / 5` and
leaves Principal cost at `13 / 5`. -/
theorem ex1_G3_uninformative_at_ex1Prior :
    optCostAG3 ex1Game ex1Prior = 13 / 5 ∧ GameTheory.expectedPosteriorVal ex1Prior
        (GameTheory.uninformativeKernel (0 : Fin 2)) (optCostAG2Fun ex1Game) = 13 / 5 ∧
      GameTheory.expectedPosteriorVal ex1Prior (GameTheory.uninformativeKernel (0 : Fin 2))
        (optCostPG2Fun ex1Game) = 13 / 5 := by
  rw [optCostAG3_ex1Game, GameTheory.expectedPosteriorVal_uninformativeKernel,
    GameTheory.expectedPosteriorVal_uninformativeKernel, ← optCostAG2_apply, ← optCostPG2_apply,
    optCostAG2_ex1Game_ex1Prior, optCostPG2_ex1Game_ex1Prior.1]; exact ⟨rfl, rfl, rfl⟩

/-! ### Example 1, Extreme Points `Ξ_{ij}` and Errata Item 1 -/

/-- Vertex `(1/2, 1)` (`[[0.5, 1], [0.5, 0]]`) of `ex1Game`. -/
noncomputable def ex1VertHalfOne : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Vertex `(0, 0)` (`[[0, 0], [1, 1]]`) of `ex1Game`. -/
noncomputable def ex1VertZeroZero : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Vertex `(0, 1)` (`[[0, 1], [1, 0]]`) of `ex1Game`. -/
noncomputable def ex1VertZeroOne : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Vertex `(1/2, 0)` (`[[0.5, 0], [0.5, 1]]`) omitted from `Ξ_{1,2}` and `Ξ_{2,2}`. -/
noncomputable def ex1VertHalfZero : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Vertex `(1, 0)` (`[[1, 0], [0, 1]]`) of `ex1Game`. -/
noncomputable def ex1VertOneZero : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Vertex `(1, 1)` (`[[1, 1], [0, 0]]`) omitted from `Ξ_{2,1}`. -/
noncomputable def ex1VertOneOne : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma mem_toMatrixVec_image_iff {σ : Fin 2 → Fin 2} {x : Fin 2 → Fin 2 → ℝ} :
    x ∈ toMatrixVec '' feasibleG2 ex1Game σ ↔
      (x 0 0 ∈ Set.Icc 0 1 ∧ x 1 0 ∈ Set.Icc 0 1 ∧ x 0 1 = 1 - x 0 0 ∧ x 1 1 = 1 - x 1 0) ∧
        (if σ 0 = 0 then x 0 0 ≤ 1 / 2 else 1 / 2 ≤ x 0 0) ∧
        (if σ 1 = 0 then 2 ≤ 2 * x 0 0 + x 1 0 else 2 * x 0 0 + x 1 0 ≤ 2) := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩; rw [feasibleG2_def, Set.mem_ofPred_eq] at hγ
    have h0 := (ex1_feasibleG1_iff γ 0 (σ 0)).mp (hγ 0)
    have h1 := (ex1_feasibleG1_iff γ 1 (σ 1)).mp (hγ 1)
    simp only [toMatrixVec_apply]
    refine ⟨⟨simplex_fin2_weights_mem_Icc (γ 0), simplex_fin2_weights_mem_Icc (γ 1),
      simplex_fin2_weights_one (γ 0), simplex_fin2_weights_one (γ 1)⟩, ?_, ?_⟩
    · rcases fin2_cases (σ 0) with hσ0 | hσ0 <;>
        simp only [hσ0, ↓reduceIte, one_ne_zero] at h0 ⊢ <;> exact h0
    · rcases fin2_cases (σ 1) with hσ1 | hσ1 <;>
        simp only [hσ1, ↓reduceIte, one_ne_zero] at h1 ⊢ <;> exact h1
  · rintro ⟨⟨⟨h00, h01⟩, ⟨h10, h11⟩, hs0, hs1⟩, hg0, hg1⟩
    refine ⟨binPolicy (x 0 0) (x 1 0) h00 h01 h10 h11, ?_, ?_⟩
    · rw [feasibleG2_def, Set.mem_ofPred_eq]; intro θ
      rcases fin2_cases θ with rfl | rfl <;> rw [ex1_feasibleG1_iff]
      · rcases fin2_cases (σ 0) with hσ0 | hσ0 <;>
          simp only [hσ0, ↓reduceIte, one_ne_zero] at hg0 ⊢ <;> simpa using hg0
      · rcases fin2_cases (σ 1) with hσ1 | hσ1 <;>
          simp only [hσ1, ↓reduceIte, one_ne_zero] at hg1 ⊢ <;> simpa using hg1
    · ext v u; rcases fin2_cases v with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
        simp [hs0, hs1]

private lemma ex1_extreme_box {σ : Fin 2 → Fin 2}
    {γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)} (hγ : γ ∈ feasibleG2 ex1Game σ)
    (l₁ u₁ l₂ u₂ : ℝ) (hbd : ∀ x ∈ toMatrixVec '' feasibleG2 ex1Game σ,
      l₁ ≤ x 0 0 ∧ x 0 0 ≤ u₁ ∧ l₂ ≤ x 1 0 ∧ x 1 0 ≤ u₂)
    (hc1 : (γ 0).weights 0 = l₁ ∨ (γ 0).weights 0 = u₁)
    (hc2 : (γ 1).weights 0 = l₂ ∨ (γ 1).weights 0 = u₂) :
    toMatrixVec γ ∈ extremePoints ℝ (toMatrixVec '' feasibleG2 ex1Game σ) := by
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨γ, hγ, rfl⟩, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have h00 : a * x₁ 0 0 + b * x₂ 0 0 = (γ 0).weights 0 := by
    simpa using congrFun (congrFun hcomb 0) 0
  have h10 : a * x₁ 1 0 + b * x₂ 1 0 = (γ 1).weights 0 := by
    simpa using congrFun (congrFun hcomb 1) 0
  obtain ⟨h1l₁, h1u₁, h1l₂, h1u₂⟩ := hbd x₁ hx₁; obtain ⟨h2l₁, h2u₁, h2l₂, h2u₂⟩ := hbd x₂ hx₂
  have hline : ∀ {z₁ z₂ l u p : ℝ}, l ≤ z₁ → z₁ ≤ u → l ≤ z₂ → z₂ ≤ u →
      p = l ∨ p = u → a * z₁ + b * z₂ = p → z₁ = p := by
    intro z₁ z₂ l u p hz1l hz1u hz2l hz2u hpu hsum
    have hp : a * p + b * p = p := by rw [← add_mul, hab, one_mul]
    rcases hpu with rfl | rfl
    · have := mul_nonneg hb.le (sub_nonneg.mpr hz2l)
      exact le_antisymm (le_of_mul_le_mul_left (by linarith) ha) hz1l
    · have := mul_nonneg hb.le (sub_nonneg.mpr hz2u)
      exact le_antisymm hz1u (le_of_mul_le_mul_left (by linarith) ha)
  have e0 := hline h1l₁ h1u₁ h2l₁ h2u₁ hc1 h00; have e1 := hline h1l₂ h1u₂ h2l₂ h2u₂ hc2 h10
  obtain ⟨⟨-, -, hs0, hs1⟩, -, -⟩ := mem_toMatrixVec_image_iff.mp hx₁
  ext v u; rcases fin2_cases v with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
    simp [e0, e1, hs0, hs1, simplex_fin2_weights_one]

private lemma ex1_not_extreme_of_seg {σ : Fin 2 → Fin 2} {x : Fin 2 → Fin 2 → ℝ}
    (hx : x ∈ extremePoints ℝ (toMatrixVec '' feasibleG2 ex1Game σ))
    (γ₁ γ₂ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (h1 : γ₁ ∈ feasibleG2 ex1Game σ)
    (h2 : γ₂ ∈ feasibleG2 ex1Game σ) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (h0 : a * (γ₁ 0).weights 0 + (1 - a) * (γ₂ 0).weights 0 = x 0 0)
    (h1w : a * (γ₁ 1).weights 0 + (1 - a) * (γ₂ 1).weights 0 = x 1 0)
    (hne : (γ₁ 0).weights 0 ≠ x 0 0 ∨ (γ₁ 1).weights 0 ≠ x 1 0) : False := by
  obtain ⟨⟨-, -, hs0, hs1⟩, -, -⟩ := mem_toMatrixVec_image_iff.mp (extremePoints_subset hx)
  rw [mem_extremePoints_iff_left] at hx
  have hseg : x ∈ openSegment ℝ (toMatrixVec γ₁) (toMatrixVec γ₂) := by
    refine ⟨a, 1 - a, ha0, sub_pos.mpr ha1, by ring, ?_⟩
    ext v u; rcases fin2_cases v with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
      simp [simplex_fin2_weights_one, hs0, hs1] <;> linarith
  have heq := hx.2 (toMatrixVec γ₁) ⟨γ₁, h1, rfl⟩ (toMatrixVec γ₂) ⟨γ₂, h2, rfl⟩ hseg
  rcases hne with h0' | h1'
  · exact h0' (by simpa using congrFun (congrFun heq 0) 0)
  · exact h1' (by simpa using congrFun (congrFun heq 1) 0)

private lemma eq_toMatrixVec_of_coords {x : Fin 2 → Fin 2 → ℝ}
    {γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)} (h0 : x 0 0 = (γ 0).weights 0)
    (h1 : x 1 0 = (γ 1).weights 0) (hs0 : x 0 1 = 1 - x 0 0) (hs1 : x 1 1 = 1 - x 1 0) :
    x = toMatrixVec γ := by
  ext v u; rcases fin2_cases v with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
    simp [h0, h1, hs0, hs1, simplex_fin2_weights_one]

private lemma ex1_vert_pair {σ : Fin 2 → Fin 2} {x : Fin 2 → Fin 2 → ℝ}
    (hx : x ∈ extremePoints ℝ (toMatrixVec '' feasibleG2 ex1Game σ))
    (γ₀ γ₁ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (hγ₀ : γ₀ ∈ feasibleG2 ex1Game σ)
    (hγ₁ : γ₁ ∈ feasibleG2 ex1Game σ) (h00 : (γ₀ 0).weights 0 = x 0 0)
    (h10 : (γ₁ 0).weights 0 = x 0 0) (h01 : (γ₀ 1).weights 0 = 0) (h11 : (γ₁ 1).weights 0 = 1) :
    x = toMatrixVec γ₀ ∨ x = toMatrixVec γ₁ := by
  obtain ⟨⟨-, ⟨hx0, hx1⟩, hs0, hs1⟩, -, -⟩ := mem_toMatrixVec_image_iff.mp (extremePoints_subset hx)
  by_cases hp0 : x 1 0 = 0
  · exact Or.inl (eq_toMatrixVec_of_coords h00.symm (by rw [h01, hp0]) hs0 hs1)
  · by_cases hp1 : x 1 0 = 1
    · exact Or.inr (eq_toMatrixVec_of_coords h10.symm (by rw [h11, hp1]) hs0 hs1)
    · exact False.elim <| ex1_not_extreme_of_seg hx γ₀ γ₁ hγ₀ hγ₁ (1 - x 1 0)
        (sub_pos.mpr (lt_of_le_of_ne hx1 hp1)) (by linarith [lt_of_le_of_ne hx0 (Ne.symm hp0)])
        (by rw [h00, h10]; ring) (by rw [h01, h11]; ring) (Or.inr (by rw [h01]; exact Ne.symm hp0))

private lemma ex1_bd_of_one {σ : Fin 2 → Fin 2} (hσ0 : σ 0 = 1) {x : Fin 2 → Fin 2 → ℝ}
    (hx : x ∈ toMatrixVec '' feasibleG2 ex1Game σ) :
    1 / 2 ≤ x 0 0 ∧ x 0 0 ≤ 1 ∧ 0 ≤ x 1 0 ∧ x 1 0 ≤ 1 := by
  obtain ⟨⟨⟨-, h01⟩, ⟨h10, h11⟩, -, -⟩, hg0, -⟩ := mem_toMatrixVec_image_iff.mp hx
  exact ⟨by simpa [hσ0] using hg0, h01, h10, h11⟩

private lemma ex1_feasibleG2_iff (σ : Fin 2 → Fin 2) (γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) :
    γ ∈ feasibleG2 ex1Game σ ↔
      (if σ 0 = 0 then (γ 0).weights 0 ≤ 1 / 2 else 1 / 2 ≤ (γ 0).weights 0) ∧
      (if σ 1 = 0 then 2 ≤ 2 * (γ 0).weights 0 + (γ 1).weights 0
        else 2 * (γ 0).weights 0 + (γ 1).weights 0 ≤ 2) := by
  rw [feasibleG2_def, Set.mem_ofPred_eq, Fin.forall_fin_two, ex1_feasibleG1_iff, ex1_feasibleG1_iff]
  rcases fin2_cases (σ 0) with h0 | h0 <;> rcases fin2_cases (σ 1) with h1 | h1 <;> simp [h0, h1]

/-- Exact extreme points `Ξ_{1,1}` of `feasibleG2 ex1Game (0, 0)`: singleton `{(1/2, 1)}`. -/
theorem extremePoints_ex1_feasibleG2_00 : extremePoints ℝ
    (toMatrixVec '' feasibleG2 ex1Game (fun _ ↦ 0)) = {toMatrixVec ex1VertHalfOne} := by
  have himg : toMatrixVec '' feasibleG2 ex1Game (fun _ ↦ 0) = {toMatrixVec ex1VertHalfOne} := by
    ext x; rw [mem_toMatrixVec_image_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨⟨-, -⟩, ⟨-, h11⟩, hs0, hs1⟩, hg0, hg1⟩; simp only [↓reduceIte] at hg0 hg1
      exact eq_toMatrixVec_of_coords (by simp [ex1VertHalfOne]; linarith)
        (by simp [ex1VertHalfOne]; linarith) hs0 hs1
    · rintro rfl
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp [ex1VertHalfOne] <;> norm_num
  rw [himg, extremePoints_singleton]

/-- Exact extreme points `Ξ_{1,2}` of `feasibleG2 ex1Game (0, 1)`: all four corners
`{(0, 0), (0, 1), (1/2, 1), (1/2, 0)}`, exposing the omission of `(1/2, 0)`. -/
theorem extremePoints_ex1_feasibleG2_01 :
    extremePoints ℝ (toMatrixVec '' feasibleG2 ex1Game (fun i ↦ if i = 0 then 0 else 1)) =
      {toMatrixVec ex1VertZeroZero, toMatrixVec ex1VertZeroOne,
       toMatrixVec ex1VertHalfOne, toMatrixVec ex1VertHalfZero} := by
  let σ : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  have hmem : ∀ γ, γ ∈ feasibleG2 ex1Game σ ↔ (γ 0).weights 0 ≤ 1 / 2 := fun γ ↦ by
    rw [ex1_feasibleG2_iff]; simp only [σ, ↓reduceIte, one_ne_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [(γ 1).weights_apply_le_one 0]⟩⟩
  have hbd : ∀ x ∈ toMatrixVec '' feasibleG2 ex1Game σ,
      0 ≤ x 0 0 ∧ x 0 0 ≤ 1 / 2 ∧ 0 ≤ x 1 0 ∧ x 1 0 ≤ 1 := fun x hx ↦ by
    obtain ⟨⟨⟨h00, -⟩, ⟨h10, h11⟩, -, -⟩, hg0, -⟩ := mem_toMatrixVec_image_iff.mp hx
    exact ⟨h00, by simpa [σ] using hg0, h10, h11⟩
  ext x; constructor
  · intro hx
    obtain ⟨⟨⟨h00, -⟩, ⟨h10, h11⟩, -, -⟩, hg0, -⟩ :=
      mem_toMatrixVec_image_iff.mp (extremePoints_subset hx)
    simp only [↓reduceIte] at hg0
    by_cases hp1_0 : x 0 0 = 0
    · rcases ex1_vert_pair hx ex1VertZeroZero ex1VertZeroOne
          ((hmem _).mpr (by simp [ex1VertZeroZero])) ((hmem _).mpr (by simp [ex1VertZeroOne]))
          (by simp [ex1VertZeroZero, hp1_0]) (by simp [ex1VertZeroOne, hp1_0])
          (by simp [ex1VertZeroZero]) (by simp [ex1VertZeroOne]) with rfl | rfl <;> simp
    · by_cases hp1_half : x 0 0 = 1 / 2
      · rcases ex1_vert_pair hx ex1VertHalfZero ex1VertHalfOne
            ((hmem _).mpr (by simp [ex1VertHalfZero])) ((hmem _).mpr (by simp [ex1VertHalfOne]))
            (by simp [ex1VertHalfZero, hp1_half]) (by simp [ex1VertHalfOne, hp1_half])
            (by simp [ex1VertHalfZero]) (by simp [ex1VertHalfOne]) with rfl | rfl <;> simp
      · exact False.elim <| ex1_not_extreme_of_seg hx
          (binPolicy 0 (x 1 0) (by norm_num) (by norm_num) h10 h11)
          (binPolicy (1 / 2) (x 1 0) (by norm_num) (by norm_num) h10 h11)
          ((hmem _).mpr (by simp)) ((hmem _).mpr (by simp)) (1 - 2 * x 0 0)
          (by linarith [lt_of_le_of_ne hg0 hp1_half])
          (by linarith [lt_of_le_of_ne h00 (Ne.symm hp1_0)]) (by simp; ring) (by simp; ring)
          (Or.inl (by simp only [binPolicy_zero, binSimplex_weights_zero]; exact Ne.symm hp1_0))
  · rintro (rfl | rfl | rfl | rfl) <;> refine ex1_extreme_box
      ((hmem _).mpr (by simp [ex1VertZeroZero, ex1VertZeroOne, ex1VertHalfOne, ex1VertHalfZero]))
      0 (1 / 2) 0 1 hbd (by simp [ex1VertZeroZero, ex1VertZeroOne, ex1VertHalfOne, ex1VertHalfZero])
      (by simp [ex1VertZeroZero, ex1VertZeroOne, ex1VertHalfOne, ex1VertHalfZero])

/-- Exact extreme points `Ξ_{2,1}` of `feasibleG2 ex1Game (1, 0)`: all three corners
`{(1/2, 1), (1, 0), (1, 1)}`, exposing the omission of `(1, 1)`. -/
theorem extremePoints_ex1_feasibleG2_10 :
    extremePoints ℝ (toMatrixVec '' feasibleG2 ex1Game (fun i ↦ if i = 0 then 1 else 0)) =
      {toMatrixVec ex1VertHalfOne, toMatrixVec ex1VertOneZero, toMatrixVec ex1VertOneOne} := by
  let σ : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  have hmem : ∀ γ, γ ∈ feasibleG2 ex1Game σ ↔
      1 / 2 ≤ (γ 0).weights 0 ∧ 2 ≤ 2 * (γ 0).weights 0 + (γ 1).weights 0 := fun γ ↦ by
    rw [ex1_feasibleG2_iff]; simp [σ]
  have hbd : ∀ x ∈ toMatrixVec '' feasibleG2 ex1Game σ,
      1 / 2 ≤ x 0 0 ∧ x 0 0 ≤ 1 ∧ 0 ≤ x 1 0 ∧ x 1 0 ≤ 1 := fun x hx ↦ ex1_bd_of_one rfl hx
  ext x; constructor
  · intro hx
    obtain ⟨⟨⟨-, h01⟩, ⟨-, h11⟩, hs0, hs1⟩, hg0, hg1⟩ :=
      mem_toMatrixVec_image_iff.mp (extremePoints_subset hx)
    simp only [↓reduceIte, one_ne_zero] at hg0 hg1
    by_cases hp1_half : x 0 0 = 1 / 2
    · exact Or.inl (eq_toMatrixVec_of_coords (by simp [ex1VertHalfOne, hp1_half])
        (by simp [ex1VertHalfOne]; linarith) hs0 hs1)
    · by_cases hp1_1 : x 0 0 = 1
      · rcases ex1_vert_pair hx ex1VertOneZero ex1VertOneOne
            ((hmem _).mpr ⟨by simp [ex1VertOneZero]; norm_num, by simp [ex1VertOneZero]⟩)
            ((hmem _).mpr ⟨by simp [ex1VertOneOne]; norm_num, by simp [ex1VertOneOne]⟩)
            (by simp [ex1VertOneZero, hp1_1]) (by simp [ex1VertOneOne, hp1_1])
            (by simp [ex1VertOneZero]) (by simp [ex1VertOneOne]) with rfl | rfl <;> simp
      · set a := 2 * (1 - x 0 0); set q₂ := (x 1 0 - a) / (1 - a)
        have ha0 : 0 < a := by linarith [lt_of_le_of_ne h01 hp1_1]
        have ha1 : a < 1 := by linarith [lt_of_le_of_ne hg0 (Ne.symm hp1_half)]
        have hq2_0 : 0 ≤ q₂ := div_nonneg (by dsimp [a]; linarith) (by linarith)
        have hq2_1 : q₂ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        exact False.elim <| ex1_not_extreme_of_seg hx ex1VertHalfOne
          (binPolicy 1 q₂ (by norm_num) (by norm_num) hq2_0 hq2_1)
          ((hmem _).mpr ⟨by simp [ex1VertHalfOne], by simp [ex1VertHalfOne]; norm_num⟩)
          ((hmem _).mpr ⟨by simp; norm_num, by simp; linarith [hq2_0]⟩) a ha0 ha1
          (by simp [ex1VertHalfOne]; dsimp [a]; ring)
          (by simp only [ex1VertHalfOne, binPolicy_one, binSimplex_weights_zero]
              dsimp [q₂]; field_simp [show 1 - a ≠ 0 by linarith]; ring)
          (Or.inl (by simp only [ex1VertHalfOne, binPolicy_zero, binSimplex_weights_zero]
                      exact fun h ↦ hp1_half (by linarith)))
  · rintro (rfl | rfl | rfl) <;> refine ex1_extreme_box
      ((hmem _).mpr (by simp [ex1VertHalfOne, ex1VertOneZero, ex1VertOneOne]; norm_num))
      (1 / 2) 1 0 1 hbd (by simp [ex1VertHalfOne, ex1VertOneZero, ex1VertOneOne])
      (by simp [ex1VertHalfOne, ex1VertOneZero, ex1VertOneOne])

/-- Exact extreme points `Ξ_{2,2}` of `feasibleG2 ex1Game (1, 1)`: all three corners
`{(1/2, 1), (1, 0), (1/2, 0)}`, exposing the omission of `(1/2, 0)`. -/
theorem extremePoints_ex1_feasibleG2_11 :
    extremePoints ℝ (toMatrixVec '' feasibleG2 ex1Game (fun _ ↦ 1)) =
      {toMatrixVec ex1VertHalfOne, toMatrixVec ex1VertOneZero, toMatrixVec ex1VertHalfZero} := by
  let σ : Fin 2 → Fin 2 := fun _ ↦ 1
  have hmem : ∀ γ, γ ∈ feasibleG2 ex1Game σ ↔
      1 / 2 ≤ (γ 0).weights 0 ∧ 2 * (γ 0).weights 0 + (γ 1).weights 0 ≤ 2 := fun γ ↦ by
    rw [ex1_feasibleG2_iff]; simp [σ]
  have hbd : ∀ x ∈ toMatrixVec '' feasibleG2 ex1Game σ,
      1 / 2 ≤ x 0 0 ∧ x 0 0 ≤ 1 ∧ 0 ≤ x 1 0 ∧ x 1 0 ≤ 1 := fun x hx ↦ ex1_bd_of_one rfl hx
  ext x; constructor
  · intro hx
    obtain ⟨⟨⟨-, -⟩, ⟨h10, -⟩, hs0, hs1⟩, hg0, hg1⟩ :=
      mem_toMatrixVec_image_iff.mp (extremePoints_subset hx)
    simp only [one_ne_zero, ↓reduceIte] at hg0 hg1
    by_cases hp1_1 : x 0 0 = 1
    · exact Or.inr (Or.inl (eq_toMatrixVec_of_coords (by simp [ex1VertOneZero, hp1_1])
        (by simp [ex1VertOneZero]; linarith) hs0 hs1))
    · by_cases hp1_half : x 0 0 = 1 / 2
      · rcases ex1_vert_pair hx ex1VertHalfZero ex1VertHalfOne
            ((hmem _).mpr ⟨by simp [ex1VertHalfZero], by simp [ex1VertHalfZero]⟩)
            ((hmem _).mpr ⟨by simp [ex1VertHalfOne], by simp [ex1VertHalfOne]; norm_num⟩)
            (by simp [ex1VertHalfZero, hp1_half]) (by simp [ex1VertHalfOne, hp1_half])
            (by simp [ex1VertHalfZero]) (by simp [ex1VertHalfOne]) with rfl | rfl <;> simp
      · set b := 2 * x 0 0 - 1; set q₂ := x 1 0 / (1 - b)
        have hb0 : 0 < b := by linarith [lt_of_le_of_ne hg0 (Ne.symm hp1_half)]
        have hb1 : b < 1 := by linarith [lt_of_le_of_ne (by linarith : x 0 0 ≤ 1) hp1_1]
        have hq2_0 : 0 ≤ q₂ := div_nonneg h10 (by linarith)
        have hq2_1 : q₂ ≤ 1 := (div_le_one (by linarith)).mpr (by dsimp [b]; linarith)
        exact False.elim <| ex1_not_extreme_of_seg hx
          (binPolicy (1 / 2) q₂ (by norm_num) (by norm_num) hq2_0 hq2_1) ex1VertOneZero
          ((hmem _).mpr ⟨by simp, by simp; linarith [hq2_1]⟩)
          ((hmem _).mpr ⟨by simp [ex1VertOneZero]; norm_num, by simp [ex1VertOneZero]⟩)
          (1 - b) (sub_pos.mpr hb1) (by linarith) (by simp [ex1VertOneZero]; dsimp [b]; ring)
          (by simp only [ex1VertOneZero, binPolicy_one, binSimplex_weights_zero]
              dsimp [q₂]; field_simp [show 1 - b ≠ 0 by linarith]; ring)
          (Or.inl (by simp only [binPolicy_zero, binSimplex_weights_zero]
                      exact fun h ↦ hp1_half (by linarith)))
  · rintro (rfl | rfl | rfl) <;> refine ex1_extreme_box ((hmem _).mpr (by
        simp only [ex1VertHalfOne, ex1VertOneZero, ex1VertHalfZero, binPolicy_zero, binPolicy_one,
          binSimplex_weights_zero]; norm_num))
      (1 / 2) 1 0 1 hbd (by simp [ex1VertHalfOne, ex1VertOneZero, ex1VertHalfZero])
      (by simp [ex1VertHalfOne, ex1VertOneZero, ex1VertHalfZero])

/-- Concrete `RecSignal ex1Game` witness for `(1/2, 0)` omitted from `Ξ_{1,2}`. -/
noncomputable def ex1OmittedRecSignal01 : RecSignal ex1Game where
  resp := fun i ↦ if i = 0 then 0 else 1
  policy := ex1VertHalfZero
  isExtreme := by rw [extremePoints_ex1_feasibleG2_01]; simp

/-- Concrete `RecSignal ex1Game` witness for `(1, 1)` omitted from `Ξ_{2,1}`. -/
noncomputable def ex1OmittedRecSignal10 : RecSignal ex1Game where
  resp := fun i ↦ if i = 0 then 1 else 0
  policy := ex1VertOneOne
  isExtreme := by rw [extremePoints_ex1_feasibleG2_10]; simp

/-- Concrete `RecSignal ex1Game` witness for `(1/2, 0)` omitted from `Ξ_{2,2}`. -/
noncomputable def ex1OmittedRecSignal11 : RecSignal ex1Game where
  resp := fun _ ↦ 1
  policy := ex1VertHalfZero
  isExtreme := by rw [extremePoints_ex1_feasibleG2_11]; simp

/-- The union of the extreme points across all four response profiles `σ` has `6` pairwise
distinct matrices (not `4` as claimed at line 666). -/
theorem ex1_extremePoints_union_card :
    let V : Fin 6 → (Fin 2 → Fin 2 → ℝ) :=
      ![toMatrixVec ex1VertHalfOne, toMatrixVec ex1VertZeroZero, toMatrixVec ex1VertZeroOne,
        toMatrixVec ex1VertHalfZero, toMatrixVec ex1VertOneZero, toMatrixVec ex1VertOneOne]
    Function.Injective V ∧
      Set.range V =
        ⋃ σ : Fin 2 → Fin 2, extremePoints ℝ (toMatrixVec '' feasibleG2 ex1Game σ) := by
  intro V; have hinj : Function.Injective V := by
    intro i j hij; have h0 := congrFun (congrFun hij 0) 0; have h1 := congrFun (congrFun hij 1) 0
    fin_cases i <;> fin_cases j <;> simp [V, ex1VertHalfOne, ex1VertZeroZero, ex1VertZeroOne,
      ex1VertHalfZero, ex1VertOneZero, ex1VertOneOne] at h0 h1 ⊢
  refine ⟨hinj, ?_⟩; ext x; simp only [Set.mem_range, Set.mem_iUnion]
  have hfun : ∀ σ : Fin 2 → Fin 2, σ = (fun _ ↦ 0) ∨ σ = (fun i ↦ if i = 0 then 0 else 1) ∨
      σ = (fun i ↦ if i = 0 then 1 else 0) ∨ σ = (fun _ ↦ 1) := fun σ ↦ by
    rcases fin2_cases (σ 0) with h0 | h0 <;> rcases fin2_cases (σ 1) with h1 | h1 <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      (ext i; rcases fin2_cases i with rfl | rfl <;> simp [h0, h1])
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> solve
      | (refine ⟨fun i ↦ if i = 0 then 0 else 1, ?_⟩
         rw [extremePoints_ex1_feasibleG2_01]; simp [V])
      | (refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
         rw [extremePoints_ex1_feasibleG2_10]; simp [V])
  · rintro ⟨σ, hx⟩; rcases hfun σ with rfl | rfl | rfl | rfl
    · rw [extremePoints_ex1_feasibleG2_00, Set.mem_singleton_iff] at hx; subst hx; exact ⟨0, rfl⟩
    · rw [extremePoints_ex1_feasibleG2_01] at hx; rcases hx with rfl | rfl | rfl | rfl <;>
        [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨3, rfl⟩]
    · rw [extremePoints_ex1_feasibleG2_10] at hx; rcases hx with rfl | rfl | rfl <;>
        [exact ⟨0, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]
    · rw [extremePoints_ex1_feasibleG2_11] at hx; rcases hx with rfl | rfl | rfl <;>
        [exact ⟨0, rfl⟩; exact ⟨4, rfl⟩; exact ⟨3, rfl⟩]

/-- Uniform randomization across two recommendation signals `s₁, s₂ : RecSignal ex1Game`. -/
noncomputable def unifPairKernel (s₁ s₂ : RecSignal ex1Game) :
    Fin 2 → Convexity.StdSimplex ℝ (RecSignal ex1Game) := by
  classical
  exact fun _ ↦ GameTheory.simplexOfWeights (fun s ↦ (if s = s₁ then (1 / 2 : ℝ) else 0) +
    if s = s₂ then 1 / 2 else 0) (fun _ ↦ by positivity)
    (by simp [Finset.sum_add_distrib]; norm_num)

private lemma recProb_unifPair_left {s₁ s₂ : RecSignal ex1Game} (hne : s₁ ≠ s₂) (θ : Fin 2) :
    recProb (unifPairKernel s₁ s₂) θ s₁ = 1 / 2 := by
  simp [recProb_apply, unifPairKernel, GameTheory.simplexOfWeights_apply, hne]

private lemma recProb_unifPair_right {s₁ s₂ : RecSignal ex1Game} (hne : s₁ ≠ s₂) (θ : Fin 2) :
    recProb (unifPairKernel s₁ s₂) θ s₂ = 1 / 2 := by
  simp [recProb_apply, unifPairKernel, GameTheory.simplexOfWeights_apply, hne.symm]

private lemma recProb_unifPair_ne {s₁ s₂ s : RecSignal ex1Game} (h1 : s ≠ s₁) (h2 : s ≠ s₂)
    (θ : Fin 2) : recProb (unifPairKernel s₁ s₂) θ s = 0 := by
  simp [recProb_apply, unifPairKernel, GameTheory.simplexOfWeights_apply, h1, h2]

private lemma recLPObj_unifPair (s₁ s₂ : RecSignal ex1Game) :
    recLPObj ex1Game ex1Prior (unifPairKernel s₁ s₂) = (policyCostA ex1Game ex1Prior.weights
      s₁.resp s₁.policy + policyCostA ex1Game ex1Prior.weights s₂.resp s₂.policy) / 2 := by
  classical
  rw [recLPObj_apply, Finset.sum_comm]; simp only [recProb_apply, unifPairKernel,
    GameTheory.simplexOfWeights_apply]
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true, policyCostA_apply, Fin.sum_univ_two]; ring

private lemma optCostAG3RecLP_ex1Prior : optCostAG3RecLP ex1Game ex1Prior = 13 / 5 := by
  rw [← optCostAG3_eq_optCostAG3RecLP, optCostAG3_ex1Game, optCostAG2_ex1Game_ex1Prior]

/-- Refutation of `arxivCDC.tex`, line 666: `unifPairKernel s₁ s₂` can fail `prog: g3_agent`
feasibility and give objective `5 / 2 ≠ optCostAG3RecLP ex1Game ex1Prior = 13 / 5`. -/
theorem ex1_unifPair_infeasible : ∃ s₁ s₂ : RecSignal ex1Game, s₁ ≠ s₂ ∧
    ¬ isRecLPFeasible ex1Game ex1Prior (unifPairKernel s₁ s₂) ∧
    recLPObj ex1Game ex1Prior (unifPairKernel s₁ s₂) = 5 / 2 ∧
    optCostAG3RecLP ex1Game ex1Prior = 13 / 5 := by
  let s₁ : RecSignal ex1Game :=
    ⟨fun _ ↦ 0, ex1VertHalfOne, by rw [extremePoints_ex1_feasibleG2_00]; simp⟩
  let s₂ : RecSignal ex1Game := ⟨fun i ↦ if i = 0 then 0 else 1, ex1VertZeroZero,
    by rw [extremePoints_ex1_feasibleG2_01]; simp⟩
  let sOpt : RecSignal ex1Game := ⟨fun i ↦ if i = 0 then 0 else 1, ex1VertZeroOne,
    by rw [extremePoints_ex1_feasibleG2_01]; simp⟩
  have hne : s₁ ≠ s₂ := fun h ↦ absurd (congrArg (fun s ↦ s.resp 1) h) (by simp [s₁, s₂])
  refine ⟨s₁, s₂, hne, fun hfeas ↦ ?_, ?_, optCostAG3RecLP_ex1Prior⟩
  · rw [isRecLPFeasible_def] at hfeas; have h := hfeas s₁ sOpt
    simp_rw [Fin.sum_univ_two, recProb_unifPair_left hne, ex1Prior_weights_zero,
      ex1Prior_weights_one, s₁, sOpt, ex1_expP_eval] at h
    simp [ex1VertZeroOne] at h; norm_num at h
  · rw [recLPObj_unifPair, policyCostA_fin2, policyCostA_fin2]
    simp [s₁, s₂, ex1VertHalfOne, ex1VertZeroZero]; norm_num

/-- Even among `prog: g3_agent`-feasible pairs in `Ξ_{1,2}`, uniform randomization fails
optimality at `ex1Prior` (`arxivCDC.tex`, line 666). -/
theorem ex1_unifPair_suboptimal : ∃ s₁ s₂ : RecSignal ex1Game, s₁ ≠ s₂ ∧
    isRecLPFeasible ex1Game ex1Prior (unifPairKernel s₁ s₂) ∧
    optCostAG3RecLP ex1Game ex1Prior = 13 / 5 ∧
    recLPObj ex1Game ex1Prior (unifPairKernel s₁ s₂) = 14 / 5 ∧
    optCostAG3RecLP ex1Game ex1Prior < recLPObj ex1Game ex1Prior (unifPairKernel s₁ s₂) := by
  let s₁ : RecSignal ex1Game := ⟨fun i ↦ if i = 0 then 0 else 1, ex1VertHalfOne,
    by rw [extremePoints_ex1_feasibleG2_01]; simp⟩
  let s₂ : RecSignal ex1Game := ⟨fun i ↦ if i = 0 then 0 else 1, ex1VertZeroOne,
    by rw [extremePoints_ex1_feasibleG2_01]; simp⟩
  have hne : s₁ ≠ s₂ := fun h ↦ by
    have := congrArg (fun s ↦ (s.policy 0).weights 0) h
    simp [s₁, s₂, ex1VertHalfOne, ex1VertZeroOne] at this
  have hobj : recLPObj ex1Game ex1Prior (unifPairKernel s₁ s₂) = 14 / 5 := by
    rw [recLPObj_unifPair, policyCostA_fin2, policyCostA_fin2]
    simp [s₁, s₂, ex1VertHalfOne, ex1VertZeroOne]; norm_num
  refine ⟨s₁, s₂, hne, ?_, optCostAG3RecLP_ex1Prior, hobj,
    by rw [optCostAG3RecLP_ex1Prior, hobj]; norm_num⟩
  rw [isRecLPFeasible_def]; intro s s'
  have hge : 13 / 5 ≤ policyCostP ex1Game ex1Prior.weights s'.resp s'.policy := by
    have hmin := ex1_policyCostP_le_of_feasible ex1Prior (σ := s'.resp) (γ := s'.policy)
    rw [ex1Prior_weights_zero] at hmin
    exact le_trans (by norm_num : (13 / 5 : ℝ) ≤ min (1 + 4 * (2 / 5)) (5 - 4 * (2 / 5))) hmin
  by_cases hs1 : s = s₁
  · subst hs1; simp_rw [Fin.sum_univ_two, recProb_unifPair_left hne, mul_assoc, ← mul_add,
      ← policyCostP_fin2]
    linarith [show policyCostP ex1Game ex1Prior.weights s₁.resp s₁.policy = 13 / 5 by
      rw [policyCostP_fin2]; simp [s₁, ex1VertHalfOne]; norm_num]
  · by_cases hs2 : s = s₂
    · subst hs2; simp_rw [Fin.sum_univ_two, recProb_unifPair_right hne, mul_assoc, ← mul_add,
        ← policyCostP_fin2]
      linarith [show policyCostP ex1Game ex1Prior.weights s₂.resp s₂.policy = 13 / 5 by
        rw [policyCostP_fin2]; simp [s₂, ex1VertZeroOne]; norm_num]
    · simp only [Fin.sum_univ_two, recProb_unifPair_ne hs1 hs2, zero_mul, add_zero, le_refl]

/-! ### Example 2 (`eq:ex.costs1`): Definitions and Coordinate Reductions -/

/-- Cost matrices for the second Section 3 example (`eq:ex.costs1`). -/
noncomputable def ex2Game : MatrixGame (Fin 2) (Fin 2) (Fin 2) where
  costP θ := if θ = 0 then mat2 (99 / 20) 5 5 1 else mat2 5 1 5 5
  costA θ := if θ = 0 then mat2 2 5 1 2 else mat2 3 1 1 2

/-- Coordinate evaluation for `ex2Game.costP`. -/
@[simp] theorem ex2Game_costP_apply (θ i j : Fin 2) : ex2Game.costP θ i j =
    if θ = 0 then (if i = 0 then (if j = 0 then 99 / 20 else 5) else (if j = 0 then 5 else 1))
    else (if i = 0 then (if j = 0 then 5 else 1) else 5) := by
  unfold ex2Game mat2; rcases fin2_cases θ with rfl | rfl <;>
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp

/-- Coordinate evaluation for `ex2Game.costA`. -/
@[simp] theorem ex2Game_costA_apply (θ i j : Fin 2) : ex2Game.costA θ i j =
    if θ = 0 then (if i = 0 then (if j = 0 then 2 else 5) else (if j = 0 then 1 else 2))
    else (if i = 0 then (if j = 0 then 3 else 1) else (if j = 0 then 1 else 2)) := by
  unfold ex2Game mat2; rcases fin2_cases θ with rfl | rfl <;>
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp

/-- Prior belief `(3/4, 1/4)` for the second Section 3 example. -/
noncomputable def ex2Prior : Convexity.StdSimplex ℝ (Fin 2) :=
  binSimplex (3 / 4) (by norm_num) (by norm_num)

/-- Evaluation of `ex2Prior` at state `0`. -/
@[simp] theorem ex2Prior_weights_zero : ex2Prior.weights 0 = 3 / 4 := by simp [ex2Prior]

/-- Evaluation of `ex2Prior` at state `1`. -/
@[simp] theorem ex2Prior_weights_one : ex2Prior.weights 1 = 1 / 4 := by simp [ex2Prior]; norm_num

private lemma ex2_expP_eval (θ v : Fin 2) (q : Convexity.StdSimplex ℝ (Fin 2)) :
    expectedMatrixCost (ex2Game.costP θ) q v = match θ, v with
      | 0, 0 => 5 - q.weights 0 / 20 | 0, 1 => 1 + 4 * q.weights 0
      | 1, 0 => 5 | 1, 1 => 5 - 4 * q.weights 0 := by
  unfold ex2Game; rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero] <;> rw [expectedMatrixCost_mat2] <;> simp <;> ring

private lemma ex2_expA_eval (θ v : Fin 2) (q : Convexity.StdSimplex ℝ (Fin 2)) :
    expectedMatrixCost (ex2Game.costA θ) q v = match θ, v with
      | 0, 0 => 1 + q.weights 0 | 0, 1 => 2 + 3 * q.weights 0
      | 1, 0 => 1 + 2 * q.weights 0 | 1, 1 => 2 - q.weights 0 := by
  unfold ex2Game; rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero] <;> rw [expectedMatrixCost_mat2] <;> simp <;> ring

private lemma ex2_feasibleG1_iff (γ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (θ v : Fin 2) :
    γ ∈ feasibleG1 ex2Game θ v ↔ match θ, v with
      | 0, 0 => (γ 0).weights 0 ≤ 1 + 3 * (γ 1).weights 0
      | 0, 1 => 1 + 3 * (γ 1).weights 0 ≤ (γ 0).weights 0
      | 1, 0 => 2 * (γ 0).weights 0 + (γ 1).weights 0 ≤ 1
      | 1, 1 => 1 ≤ 2 * (γ 0).weights 0 + (γ 1).weights 0 := by
  rw [mem_feasibleG1_iff, Fin.forall_fin_two]
  rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
    simp only [ex2_expA_eval] <;> exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-! ### Example 2, Games `G₁`, `G₂`, and `G₃` -/

/-- In `ex2Game`, Principal's optimal `G₁` cost is `1` in both states and under `ex2Prior`. -/
theorem optCostPG1_ex2Game :
    optCostPG1State ex2Game 0 = 1 ∧ optCostPG1State ex2Game 1 = 1 ∧
      optCostPG1 ex2Game ex2Prior = 1 := by
  have h0 : optCostPG1State ex2Game 0 = 1 := by
    rw [optCostPG1State_def]; refine csInf_eq_of_mem_of_le ⟨1, ex1AltPolicyG2,
      (ex2_feasibleG1_iff _ _ _).mpr (by simp [ex1AltPolicyG2]),
      by rw [ex2_expP_eval]; simp [ex1AltPolicyG2]⟩ ?_
    rintro c ⟨v, γ, -, rfl⟩; rcases fin2_cases v with rfl | rfl <;> rw [ex2_expP_eval] <;>
      [linarith [(γ 0).weights_apply_le_one 0]; linarith [(γ 1).weights_nonneg 0]]
  have h1 : optCostPG1State ex2Game 1 = 1 := by
    rw [optCostPG1State_def]; refine csInf_eq_of_mem_of_le ⟨1, ex1VertOneOne,
      (ex2_feasibleG1_iff _ _ _).mpr (by simp [ex1VertOneOne]),
      by rw [ex2_expP_eval]; simp [ex1VertOneOne]; norm_num⟩ ?_
    rintro c ⟨v, γ, -, rfl⟩; rcases fin2_cases v with rfl | rfl <;>
      rw [ex2_expP_eval] <;> [norm_num; linarith [(γ 1).weights_apply_le_one 0]]
  refine ⟨h0, h1, ?_⟩; rw [optCostPG1_apply, Fin.sum_univ_two, h0, h1]; simp; norm_num

/-- In `ex2Game`, the response profile `(v₂, v₁)` has empty `G₂`-feasible polytope. -/
theorem feasibleG2_ex2Game_one_zero_empty :
    feasibleG2 ex2Game (fun i ↦ if i = 0 then 1 else 0) = ∅ := by
  ext γ; simp only [Set.mem_empty_iff_false, iff_false]; intro hγ
  rw [feasibleG2_def, Set.mem_ofPred_eq] at hγ
  have h0 := (ex2_feasibleG1_iff γ 0 1).mp (hγ 0); have h1 := (ex2_feasibleG1_iff γ 1 0).mp (hγ 1)
  linarith [(γ 0).weights_apply_le_one 0, (γ 1).weights_nonneg 0]

private noncomputable def ex2Policy01 : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) := ex1VertOneOne

private def ex2Resp01 : Fin 2 → Fin 2 := fun θ ↦ θ

private noncomputable def ex2Policy11 : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) := ex1VertOneZero

private def ex2Resp11 : Fin 2 → Fin 2 := fun _ ↦ 1

private lemma ex2Policy01_mem_feasibleG2 : ex2Policy01 ∈ feasibleG2 ex2Game ex2Resp01 := by
  rw [feasibleG2_def, Set.mem_ofPred_eq]; intro θ
  rcases fin2_cases θ with rfl | rfl <;> rw [ex2_feasibleG1_iff] <;>
    simp [ex2Policy01, ex1VertOneOne, ex2Resp01]

private lemma ex2Policy11_mem_feasibleG2 : ex2Policy11 ∈ feasibleG2 ex2Game ex2Resp11 := by
  rw [feasibleG2_def, Set.mem_ofPred_eq]; intro θ
  rcases fin2_cases θ with rfl | rfl <;> rw [ex2_feasibleG1_iff] <;>
    simp [ex2Policy11, ex1VertOneZero, ex2Resp11]

private lemma ex2Policy01_costs (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    policyCostP ex2Game μ.weights ex2Resp01 ex2Policy01 = 1 + (79 / 20) * μ.weights 0 ∧
      policyCostA ex2Game μ.weights ex2Resp01 ex2Policy01 = 1 + μ.weights 0 := by
  rw [policyCostP_fin2, policyCostA_fin2, simplex_fin2_weights_one μ]
  simp only [ex2Resp01, ex2_expP_eval, ex2_expA_eval]
  simp [ex2Policy01, ex1VertOneOne]; constructor <;> ring

private lemma ex2Policy11_costs (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    policyCostP ex2Game μ.weights ex2Resp11 ex2Policy11 = 5 - 4 * μ.weights 0 ∧
      policyCostA ex2Game μ.weights ex2Resp11 ex2Policy11 = 2 := by
  rw [policyCostP_fin2, policyCostA_fin2, simplex_fin2_weights_one μ]
  simp only [ex2Resp11, ex2_expP_eval, ex2_expA_eval]
  simp [ex2Policy11, ex1VertOneZero]; constructor <;> ring

/-- Closed-form Principal `G₂` optimal cost for `ex2Game` across all simplex beliefs `μ`. -/
theorem optCostPG2_ex2Game (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    optCostPG2 ex2Game μ = min (1 + (79 / 20) * μ.weights 0) (5 - 4 * μ.weights 0) := by
  set q := μ.weights 0
  have hq0 : 0 ≤ q := μ.weights_nonneg 0; have hq1 : q ≤ 1 := μ.weights_apply_le_one 0
  rw [optCostPG2_apply, optCostPG2Fun_def]; refine csInf_eq_of_mem_of_le ?_ ?_
  · by_cases hq : q ≤ 80 / 159
    · rw [min_eq_left (by linarith)]
      exact ⟨ex2Resp01, ex2Policy01, mem_bayesFeasibleG2_iff.mpr ex2Policy01_mem_feasibleG2,
        (ex2Policy01_costs μ).1.symm⟩
    · rw [min_eq_right (by linarith)]
      exact ⟨ex2Resp11, ex2Policy11, mem_bayesFeasibleG2_iff.mpr ex2Policy11_mem_feasibleG2,
        (ex2Policy11_costs μ).1.symm⟩
  · rintro c ⟨σ, γ, hγ, rfl⟩
    rw [mem_bayesFeasibleG2_iff, feasibleG2_def, Set.mem_ofPred_eq] at hγ
    have h0 := (ex2_feasibleG1_iff γ 0 (σ 0)).mp (hγ 0)
    have h1 := (ex2_feasibleG1_iff γ 1 (σ 1)).mp (hγ 1)
    have ⟨hp10, hp11⟩ := simplex_fin2_weights_mem_Icc (γ 0)
    have ⟨hp20, hp21⟩ := simplex_fin2_weights_mem_Icc (γ 1)
    rw [policyCostP_fin2, simplex_fin2_weights_one μ]
    rcases fin2_cases (σ 0) with hσ0 | hσ0 <;> rcases fin2_cases (σ 1) with hσ1 | hσ1 <;>
      simp only [hσ0, hσ1] at h0 h1 <;> rw [hσ0, hσ1, ex2_expP_eval, ex2_expP_eval]
    · have : 0 ≤ q * (1 - (γ 0).weights 0 / 20) := mul_nonneg hq0 (by linarith)
      exact min_le_of_left_le (by nlinarith)
    · have : 0 ≤ q * (1 - (γ 0).weights 0) / 20 := by nlinarith
      have : 0 ≤ (1 - q) * (1 - (γ 1).weights 0) := by nlinarith
      exact min_le_of_left_le (by nlinarith)
    · exfalso; linarith
    · have hp2 : (γ 1).weights 0 = 0 := by linarith
      rw [hp2]; exact min_le_of_right_le (by linarith)

/-- Closed-form optimistic Agent `G₂` cost for `ex2Game` across all simplex beliefs `μ`. -/
theorem optCostAG2_ex2Game (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    optCostAG2 ex2Game μ = if μ.weights 0 ≤ 80 / 159 then 1 + μ.weights 0 else 2 := by
  set q := μ.weights 0
  have hq0 : 0 ≤ q := μ.weights_nonneg 0; have hq1 : q ≤ 1 := μ.weights_apply_le_one 0
  rw [optCostAG2_apply, optCostAG2Fun_def]; refine csInf_eq_of_mem_of_le ?_ ?_
  · by_cases hq : q ≤ 80 / 159
    · simp only [hq, ↓reduceIte]; refine ⟨ex2Resp01, ex2Policy01,
        mem_bayesFeasibleG2_iff.mpr ex2Policy01_mem_feasibleG2, ?_, (ex2Policy01_costs μ).2.symm⟩
      rw [← optCostPG2_apply, optCostPG2_ex2Game, min_eq_left (by linarith)]
      exact (ex2Policy01_costs μ).1
    · simp only [hq, ↓reduceIte]; refine ⟨ex2Resp11, ex2Policy11,
        mem_bayesFeasibleG2_iff.mpr ex2Policy11_mem_feasibleG2, ?_, (ex2Policy11_costs μ).2.symm⟩
      rw [← optCostPG2_apply, optCostPG2_ex2Game, min_eq_right (by linarith)]
      exact (ex2Policy11_costs μ).1
  · rintro a ⟨σ, γ, hγ, hP, rfl⟩
    rw [mem_bayesFeasibleG2_iff, feasibleG2_def, Set.mem_ofPred_eq] at hγ
    have h0 := (ex2_feasibleG1_iff γ 0 (σ 0)).mp (hγ 0)
    have h1 := (ex2_feasibleG1_iff γ 1 (σ 1)).mp (hγ 1)
    have ⟨hp10, hp11⟩ := simplex_fin2_weights_mem_Icc (γ 0)
    have ⟨hp20, hp21⟩ := simplex_fin2_weights_mem_Icc (γ 1)
    rw [← optCostPG2_apply, optCostPG2_ex2Game, policyCostP_fin2, simplex_fin2_weights_one μ] at hP
    rw [policyCostA_fin2, simplex_fin2_weights_one μ]
    rcases fin2_cases (σ 0) with hσ0 | hσ0 <;> rcases fin2_cases (σ 1) with hσ1 | hσ1 <;>
      simp only [hσ0, hσ1] at h0 h1 <;> simp only [hσ0, hσ1, ex2_expP_eval] at hP <;>
      simp only [hσ0, hσ1, ex2_expA_eval]
    · rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
      · dsimp only [q] at hq_zero; rw [← hq_zero] at hP; norm_num at hP
      · have : min (1 + (79 / 20) * q) (5 - 4 * q) ≤ 5 - 4 * q := min_le_right _ _
        nlinarith [show 5 - q / 40 ≤ q * (5 - (γ 0).weights 0 / 20) + (1 - q) * 5 by nlinarith]
    · split_ifs with hq
      · rw [min_eq_left (by linarith)] at hP
        have : 0 ≤ q * (1 - (γ 0).weights 0) := mul_nonneg hq0 (by linarith)
        have : 0 ≤ (1 - q) * (1 - (γ 1).weights 0) := mul_nonneg (by linarith) (by linarith)
        have hp2 : (γ 1).weights 0 = 1 := by
          rcases mul_eq_zero.mp (by linarith : (1 - q) * (1 - (γ 1).weights 0) = 0) with h | h <;>
            linarith
        rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
        · dsimp only [q] at hq_zero; rw [← hq_zero, hp2]; ring_nf; linarith
        · have hp1 : (γ 0).weights 0 = 1 := by
            rcases mul_eq_zero.mp (by linarith : q * (1 - (γ 0).weights 0) = 0) with h | h <;>
              linarith
          rw [hp1, hp2]; linarith
      · rw [min_eq_right (by linarith)] at hP
        nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - (γ 0).weights 0 by linarith),
          mul_nonneg (show 0 ≤ 1 - q by linarith) (show 0 ≤ 1 - (γ 1).weights 0 by linarith)]
    · exfalso; linarith
    · rw [show (γ 1).weights 0 = 0 by linarith]; split_ifs <;> linarith

/-- At `ex2Prior` (`q = 3/4`), both `G₂` optimal costs equal `2`. -/
theorem optCost_ex2Game_G2_ex2Prior :
    optCostPG2 ex2Game ex2Prior = 2 ∧ optCostAG2 ex2Game ex2Prior = 2 := by
  rw [optCostPG2_ex2Game, optCostAG2_ex2Game, ex2Prior_weights_zero]
  exact ⟨by rw [min_eq_right] <;> norm_num,
    by simp only [show ¬ ((3 / 4 : ℝ) ≤ 80 / 159) by norm_num, ↓reduceIte]⟩

private lemma ex2_AG2_lb (ν : Convexity.StdSimplex ℝ (Fin 2)) :
    1 + ν.weights 0 ≤ optCostAG2Fun ex2Game ν.weights := by
  rw [← optCostAG2_apply, optCostAG2_ex2Game]; split_ifs <;> linarith [ν.weights_apply_le_one 0]

private lemma ex2_AG2_bddBelow : BddBelow ((optCostAG2Fun ex2Game) ''
    Set.range fun ν : Convexity.StdSimplex ℝ (Fin 2) ↦ (ν.weights : Fin 2 → ℝ)) :=
  ⟨1, by rintro _ ⟨_, ⟨ν, rfl⟩, rfl⟩; linarith [ex2_AG2_lb ν, ν.weights_nonneg 0]⟩

private lemma ex2_fullRev_AG2 (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    GameTheory.expectedPosteriorVal μ GameTheory.fullRevelationKernel
      (optCostAG2Fun ex2Game) = 1 + μ.weights 0 := by
  rw [GameTheory.expectedPosteriorVal_fullRevelationKernel, Fin.sum_univ_two,
    simplex_fin2_weights_one μ, ← optCostAG2_apply, ← optCostAG2_apply, optCostAG2_ex2Game,
    optCostAG2_ex2Game]
  simp only [Convexity.StdSimplex.weights_single, Finsupp.single_eq_same, Finsupp.single_apply,
    Fin.isValue]; norm_num; ring

/-- Convex biconjugate of `optCostAG2Fun ex2Game` equals `1 + μ.weights 0` everywhere on the
simplex (Figure `g3_agent`). -/
theorem simplexBiconjugate_optCostAG2Fun_ex2Game (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    GameTheory.simplexBiconjugate (optCostAG2Fun ex2Game) μ.weights = 1 + μ.weights 0 := by
  have hle : GameTheory.simplexBiconjugate (optCostAG2Fun ex2Game) μ.weights ≤ 1 + μ.weights 0 :=
    (GameTheory.simplexBiconjugate_le_expectedPosteriorVal ex2_AG2_bddBelow μ
      GameTheory.fullRevelationKernel).trans_eq (ex2_fullRev_AG2 μ)
  have hge : 1 + μ.weights 0 ≤ GameTheory.simplexBiconjugate (optCostAG2Fun ex2Game) μ.weights := by
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hbddA : BddAbove (Set.range fun z : Fin 2 → ℝ ↦ GameTheory.dotPairing (Fin 2) μ.weights z -
        GameTheory.simplexConjugate (optCostAG2Fun ex2Game) z) := by
      refine ⟨optCostAG2Fun ex2Game μ.weights, ?_⟩; rintro _ ⟨z, rfl⟩
      have hbdd_conj : BddAbove (Set.range fun ν : Convexity.StdSimplex ℝ (Fin 2) ↦
          GameTheory.dotPairing (Fin 2) ν.weights z - optCostAG2Fun ex2Game ν.weights) := by
        refine ⟨(∑ θ, |z θ|) - 1, ?_⟩; rintro _ ⟨ν, rfl⟩
        have hdot : GameTheory.dotPairing (Fin 2) ν.weights z ≤ ∑ θ, |z θ| := by
          rw [GameTheory.dotPairing_apply]; exact Finset.sum_le_sum fun θ _ ↦
            (mul_le_mul_of_nonneg_left (le_abs_self _) (ν.weights_nonneg θ)).trans
              (by simpa using mul_le_mul_of_nonneg_right (ν.weights_apply_le_one θ) (abs_nonneg _))
        linarith [ex2_AG2_lb ν, ν.weights_nonneg 0]
      linarith [GameTheory.simplexConjugate_eq_sSup_range (optCostAG2Fun ex2Game) z ▸
        le_csSup hbdd_conj ⟨μ, rfl⟩]
    have hconj : GameTheory.simplexConjugate (optCostAG2Fun ex2Game) y ≤ -1 := by
      rw [GameTheory.simplexConjugate_eq_sSup_range]; refine csSup_le ⟨_, μ, rfl⟩ ?_
      rintro _ ⟨ν, rfl⟩; dsimp only; rw [GameTheory.dotPairing_apply, Fin.sum_univ_two]
      simp only [y, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero]; linarith [ex2_AG2_lb ν]
    have hdot_y : GameTheory.dotPairing (Fin 2) μ.weights y = μ.weights 0 := by
      rw [GameTheory.dotPairing_apply, Fin.sum_univ_two]; simp [y]
    have hsup := (GameTheory.simplexBiconjugate_def (optCostAG2Fun ex2Game) μ.weights).symm ▸
      le_csSup hbddA ⟨y, rfl⟩
    dsimp only at hsup; rw [hdot_y] at hsup; linarith
  exact le_antisymm hle hge

/-- In `ex2Game`, Agent's `G₃` optimal persuasion cost equals `1 + μ.weights 0` everywhere on the
simplex. -/
theorem optCostAG3_ex2Game (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    optCostAG3 ex2Game μ = 1 + μ.weights 0 := by
  rw [optCostAG3_def]; refine csInf_eq_of_mem_of_le
    ⟨2, inferInstance, GameTheory.fullRevelationKernel, (ex2_fullRev_AG2 μ).symm⟩ ?_
  rintro _ ⟨n, _, π, rfl⟩; rw [← simplexBiconjugate_optCostAG2Fun_ex2Game μ]
  exact GameTheory.simplexBiconjugate_le_expectedPosteriorVal ex2_AG2_bddBelow μ π

/-- At `ex2Prior` (`q = 3/4`), full revelation achieves `J_{A,3}^\star = 7/4` (a `1/4` gain over
`J_{A,2}^\star = 2`) and simultaneously lowers Principal cost from `2` to `1 = J_{P,1}^\star`. -/
theorem ex2_G3_fullRevelation_at_ex2Prior : optCostAG3 ex2Game ex2Prior = 7 / 4 ∧
    optCostAG2 ex2Game ex2Prior - optCostAG3 ex2Game ex2Prior = 1 / 4 ∧
    GameTheory.expectedPosteriorVal ex2Prior GameTheory.fullRevelationKernel
      (optCostAG2Fun ex2Game) = 7 / 4 ∧
    GameTheory.expectedPosteriorVal ex2Prior GameTheory.fullRevelationKernel
      (optCostPG2Fun ex2Game) = 1 ∧
    GameTheory.expectedPosteriorVal ex2Prior GameTheory.fullRevelationKernel
      (optCostPG2Fun ex2Game) = optCostPG1 ex2Game ex2Prior := by
  have hA3 : optCostAG3 ex2Game ex2Prior = 7 / 4 := by simp [optCostAG3_ex2Game]; norm_num
  have hPfull : GameTheory.expectedPosteriorVal ex2Prior GameTheory.fullRevelationKernel
      (optCostPG2Fun ex2Game) = 1 := by
    rw [GameTheory.expectedPosteriorVal_fullRevelationKernel, Fin.sum_univ_two, ← optCostPG2_apply,
      ← optCostPG2_apply, optCostPG2_ex2Game, optCostPG2_ex2Game]
    simp only [ex2Prior_weights_zero, ex2Prior_weights_one, Convexity.StdSimplex.weights_single,
      Finsupp.single_eq_same, Finsupp.single_apply, Fin.isValue]; norm_num
  exact ⟨hA3, by rw [hA3, optCost_ex2Game_G2_ex2Prior.2]; norm_num,
    by rw [ex2_fullRev_AG2, ex2Prior_weights_zero]; norm_num, hPfull,
    hPfull.trans optCostPG1_ex2Game.2.2.symm⟩

/-! ### Example 2, Game `G₄` and Errata Item 2 -/

/-- Bayes-plausible signal weights `(6/43, 37/43)` for the `(0.01, 0.87)` split of `ex2Prior`. -/
noncomputable def ex2PaperSplitWeights : Convexity.StdSimplex ℝ (Fin 2) :=
  binSimplex (6 / 43) (by norm_num) (by norm_num)

/-- Target posteriors `μ_s^-(θ₁) = 1/100` and `μ_s^+(θ₁) = 87/100` from line 787. -/
noncomputable def ex2PaperSplitPosteriors : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy (1 / 100) (87 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Bayes plausibility of the `(1/100, 87/100)` split for `ex2Prior`. -/
theorem ex2PaperSplit_isBayesPlausible :
    GameTheory.IsBayesPlausible ex2Prior ex2PaperSplitWeights ex2PaperSplitPosteriors := by
  rw [GameTheory.isBayesPlausible_iff]; intro θ; fin_cases θ <;>
    simp [Fin.sum_univ_two, ex2PaperSplitWeights, ex2PaperSplitPosteriors] <;> norm_num

/-- Signaling kernel realizing the `(1/100, 87/100)` split of `ex2Prior` from line 787. -/
noncomputable def ex2PaperSplitKernel : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  GameTheory.splittingKernel ex2Prior ex2PaperSplitWeights ex2PaperSplitPosteriors
    ex2PaperSplit_isBayesPlausible

/-- Under `ex2PaperSplitKernel`, Agent's expected equilibrium cost is `4003 / 2150 ≠ 7 / 4`, and
`optCostAG2 ex2Game ex2Prior = 2 ≠ 7 / 4` (refuting both `1.75` claims at line 787). -/
theorem ex2PaperSplit_agent_cost :
    GameTheory.expectedPosteriorVal ex2Prior ex2PaperSplitKernel (optCostAG2Fun ex2Game) =
      4003 / 2150 ∧ (4003 / 2150 : ℝ) ≠ 7 / 4 ∧ optCostAG2 ex2Game ex2Prior = 2 ∧
      (2 : ℝ) ≠ 7 / 4 := by
  refine ⟨?_, by norm_num, optCost_ex2Game_G2_ex2Prior.2, by norm_num⟩
  rw [ex2PaperSplitKernel, GameTheory.expectedPosteriorVal_splittingKernel, Fin.sum_univ_two,
    ← optCostAG2_apply, ← optCostAG2_apply, optCostAG2_ex2Game, optCostAG2_ex2Game]
  simp only [ex2PaperSplitWeights, ex2PaperSplitPosteriors, binPolicy_zero, binPolicy_one,
    binSimplex_weights_zero, binSimplex_weights_one, show (1 / 100 : ℝ) ≤ 80 / 159 by norm_num,
    ↓reduceIte, show ¬ ((87 / 100 : ℝ) ≤ 80 / 159) by norm_num]; norm_num

private lemma ex2Prior_pos (θ : Fin 2) : 0 < ex2Prior.weights θ := by
  rcases fin2_cases θ with rfl | rfl <;> simp

private lemma refPriorUniform_pos (θ : Fin 2) : 0 < (refPriorUniform (Fin 2)).weights θ := by
  simp only [refPriorUniform_apply, Fintype.card_fin]; norm_num

private lemma ex2_priorRatioWeight_eq (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    GameTheory.priorRatioWeight ex2Prior (refPriorUniform (Fin 2)) μ.weights =
      2 * (3 - 2 * μ.weights 0) / 3 := by
  rw [GameTheory.priorRatioWeight_apply, Fin.sum_univ_two, simplex_fin2_weights_one μ]
  simp [ex2Prior_weights_zero, ex2Prior_weights_one, refPriorUniform_apply, Fintype.card_fin]; ring

private lemma ex2_reweightPosterior_zero (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    (GameTheory.reweightPosterior ex2Prior (refPriorUniform (Fin 2)) ex2Prior_pos
      refPriorUniform_pos μ).weights 0 = μ.weights 0 / (3 - 2 * μ.weights 0) := by
  have hden : 0 < 3 - 2 * μ.weights 0 := by linarith [μ.weights_apply_le_one 0]
  rw [GameTheory.reweightPosterior_apply]; change _ / GameTheory.priorRatioWeight _ _ _ = _
  rw [ex2_priorRatioWeight_eq, ex2Prior_weights_zero, refPriorUniform_apply, Fintype.card_fin]
  field_simp [hden.ne']; ring

private lemma binaryPinsker_half_div_log_two (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    2 * (μ.weights 0 - 1 / 2) ^ 2 / Real.log 2 ≤ 1 - binaryEntropy μ.weights := by
  set p := μ.weights 0; have ⟨hp0, hp1⟩ : 0 ≤ p ∧ p ≤ 1 := simplex_fin2_weights_mem_Icc μ
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hkl := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL ⟨p, hp0, hp1⟩ half
  rw [InformationTheory.binaryKL_of_pos_of_lt_one ⟨p, hp0, hp1⟩ (by norm_num) (by norm_num)] at hkl
  have h0 : ∀ t : ℝ, 0 ≤ t → t * Real.log (t / (1 / 2)) = t * Real.log 2 - Real.negMulLog t := by
    intro t ht0; rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · rw [Real.log_div ht_pos.ne' (by norm_num), one_div, Real.log_inv, Real.negMulLog]; ring
  have hlog_eq : p * Real.log (p / half) + (1 - p) * Real.log ((1 - p) / (1 - half)) =
      Real.log 2 - (Real.negMulLog p + Real.negMulLog (1 - p)) := by
    change p * Real.log (p / (1 / 2)) + (1 - p) * Real.log ((1 - p) / (1 - 1 / 2)) = _
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, h0 p hp0, h0 (1 - p) (sub_nonneg.mpr hp1)]
    ring
  rw [hlog_eq, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr
    (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p ▸ Real.binEntropy_le_log_two))] at hkl
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [binaryEntropy_apply, Fin.sum_univ_two, simplex_fin2_weights_one μ]
  change 2 * (p - 1 / 2) ^ 2 ≤ _ at hkl
  rw [div_le_iff₀ hlog2, sub_mul, div_mul_cancel₀ _ hlog2.ne']; linarith

private lemma ex2_term_g4_pinsker_lower (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    optCostPG2Fun ex2Game μ.weights +
        (20 / 7 : ℝ) * (4 * μ.weights 0 - 3) ^ 2 / (3 * (3 - 2 * μ.weights 0)) ≤
      optCostPG2Fun ex2Game μ.weights + 2 * (GameTheory.priorRatioWeight ex2Prior
        (refPriorUniform (Fin 2)) μ.weights * (1 - binaryEntropy (GameTheory.reweightPosterior
          ex2Prior (refPriorUniform (Fin 2)) ex2Prior_pos refPriorUniform_pos μ).weights)) := by
  set q := μ.weights 0; have hden : 0 < 3 - 2 * q := by linarith [μ.weights_apply_le_one 0]
  set L := GameTheory.priorRatioWeight ex2Prior (refPriorUniform (Fin 2)) μ.weights
  set r := GameTheory.reweightPosterior ex2Prior (refPriorUniform (Fin 2))
    ex2Prior_pos refPriorUniform_pos μ
  have hL : L = 2 * (3 - 2 * q) / 3 := ex2_priorRatioWeight_eq μ
  have halg : L * (2 * (r.weights 0 - 1 / 2) ^ 2) = (4 * q - 3) ^ 2 / (3 * (3 - 2 * q)) := by
    dsimp only [q] at hden; rw [hL, ex2_reweightPosterior_zero μ]; dsimp only [q]
    field_simp [hden.ne']; ring
  have hinv_lt : (10 / 7 : ℝ) < (Real.log 2)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (Real.log_pos one_lt_two)]; linarith [Real.log_two_lt_d9]
  have hstep : 2 * (L * (2 * (r.weights 0 - 1 / 2) ^ 2 / Real.log 2)) ≤
      2 * (L * (1 - binaryEntropy r.weights)) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (binaryPinsker_half_div_log_two r) (by rw [hL]; positivity))
    (by norm_num)
  have hbound : (20 / 7 : ℝ) * (4 * q - 3) ^ 2 / (3 * (3 - 2 * q)) ≤
      2 * (L * (2 * (r.weights 0 - 1 / 2) ^ 2 / Real.log 2)) := by
    rw [show 2 * (L * (2 * (r.weights 0 - 1 / 2) ^ 2 / Real.log 2)) =
        2 * ((4 * q - 3) ^ 2 / (3 * (3 - 2 * q))) * (Real.log 2)⁻¹ by rw [← halg]; ring]
    exact (show _ = 2 * ((4 * q - 3) ^ 2 / (3 * (3 - 2 * q))) * (10 / 7) by ring).trans_le
      (mul_le_mul_of_nonneg_left hinv_lt.le (by positivity))
  exact add_le_add le_rfl (hbound.trans hstep)

private lemma channelCost_reweight_ex2 (n : ℕ) (π : Fin 2 → Convexity.StdSimplex ℝ (Fin n)) :
    channelCost (refPriorUniform (Fin 2)) π = ∑ s : Fin n,
      (GameTheory.signalMarginal ex2Prior π).weights s * (GameTheory.priorRatioWeight ex2Prior
        (refPriorUniform (Fin 2)) (GameTheory.bayesUpdate ex2Prior π s).weights *
        (1 - binaryEntropy (GameTheory.reweightPosterior ex2Prior (refPriorUniform (Fin 2))
          ex2Prior_pos refPriorUniform_pos (GameTheory.bayesUpdate ex2Prior π s)).weights)) := by
  conv_lhs => rw [channelCost_def, binaryEntropy_refPriorUniform_fin_two,
    ← GameTheory.expectedPosteriorVal_const (refPriorUniform (Fin 2)) π 1,
    ← GameTheory.expectedPosteriorVal_sub, GameTheory.expectedPosteriorVal_other_prior_reweight
      ex2Prior_pos refPriorUniform_pos π (fun x ↦ 1 - binaryEntropy x)]

private lemma splittingKernel_eval_two {μ₀ w : Convexity.StdSimplex ℝ (Fin 2)}
    {p : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)} (hp : GameTheory.IsBayesPlausible μ₀ w p)
    (π : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (hπ : π = GameTheory.splittingKernel μ₀ w p hp)
    (hw0 : w.weights 0 ≠ 0) (hw1 : w.weights 1 ≠ 0) :
    GameTheory.signalMarginal μ₀ π = w ∧ GameTheory.bayesUpdate μ₀ π 0 = p 0 ∧
      GameTheory.bayesUpdate μ₀ π 1 = p 1 := by
  subst hπ; exact ⟨GameTheory.signalMarginal_splittingKernel _ _ _ _,
    GameTheory.bayesUpdate_splittingKernel _ _ _ _ hw0,
    GameTheory.bayesUpdate_splittingKernel _ _ _ _ hw1⟩

/-- Under `ex2PaperSplitKernel`, Principal's `G₄` objective exceeds `199 / 100 > 188 / 100`. -/
theorem ex2PaperSplit_principal_g4_gt :
    (199 / 100 : ℝ) < GameTheory.expectedPosteriorVal ex2Prior ex2PaperSplitKernel
        (optCostPG2Fun ex2Game) + 2 * channelCost (refPriorUniform (Fin 2)) ex2PaperSplitKernel ∧
      (188 / 100 : ℝ) < 199 / 100 := by
  refine ⟨?_, by norm_num⟩
  rw [GameTheory.expectedPosteriorVal_def, channelCost_reweight_ex2 2 ex2PaperSplitKernel,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum_ge := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
    (mul_le_mul_of_nonneg_left (ex2_term_g4_pinsker_lower
      (GameTheory.bayesUpdate ex2Prior ex2PaperSplitKernel s))
      ((GameTheory.signalMarginal ex2Prior ex2PaperSplitKernel).weights_nonneg s)).trans_eq
      (by rw [mul_add, mul_left_comm _ (2 : ℝ)])
  obtain ⟨hm, hb0, hb1⟩ := splittingKernel_eval_two ex2PaperSplit_isBayesPlausible
    ex2PaperSplitKernel rfl (by simp [ex2PaperSplitWeights])
    (by simp [ex2PaperSplitWeights]; norm_num)
  simp only [Fin.sum_univ_two, hm, hb0, hb1] at hsum_ge ⊢
  refine lt_of_lt_of_le ?_ hsum_ge
  rw [← optCostPG2_apply, ← optCostPG2_apply, optCostPG2_ex2Game, optCostPG2_ex2Game]
  simp only [ex2PaperSplitWeights, ex2PaperSplitPosteriors, binPolicy_zero, binPolicy_one,
    binSimplex_weights_zero, binSimplex_weights_one]; norm_num

private lemma ex2_g4_supporting_line (μ : Convexity.StdSimplex ℝ (Fin 2)) :
    17 / 5 - 2 * μ.weights 0 ≤ optCostPG2Fun ex2Game μ.weights +
      (20 / 7 : ℝ) * (4 * μ.weights 0 - 3) ^ 2 / (3 * (3 - 2 * μ.weights 0)) := by
  set q := μ.weights 0; have hden : 0 < 3 * (3 - 2 * q) := by linarith [μ.weights_apply_le_one 0]
  rw [← optCostPG2_apply, optCostPG2_ex2Game, ← sub_le_iff_le_add', le_div_iff₀ hden]
  by_cases hq : q ≤ 80 / 159
  · rw [min_eq_left (by linarith)]; linarith [sq_nonneg (q - 87 / 2804)]
  · rw [min_eq_right (by linarith)]; linarith [sq_nonneg (q - 1683 / 2020)]

/-- Universal `G₄` lower bound at `ex2Prior` with `κ = 2`: every finite channel `π` achieves
objective at least `19 / 10` (hence strictly above `188 / 100`). -/
theorem ex2_g4_channel_lower_bound {n : ℕ} (π : Fin 2 → Convexity.StdSimplex ℝ (Fin n)) :
    (19 / 10 : ℝ) ≤ GameTheory.expectedPosteriorVal ex2Prior π (optCostPG2Fun ex2Game) +
      2 * channelCost (refPriorUniform (Fin 2)) π := by
  rw [GameTheory.expectedPosteriorVal_def, channelCost_reweight_ex2 n π, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
    (mul_le_mul_of_nonneg_left ((ex2_g4_supporting_line (GameTheory.bayesUpdate ex2Prior π s)).trans
      (ex2_term_g4_pinsker_lower (GameTheory.bayesUpdate ex2Prior π s)))
      ((GameTheory.signalMarginal ex2Prior π).weights_nonneg s)).trans_eq
      (by rw [mul_add, mul_left_comm _ (2 : ℝ)])
  have hmart : ∑ s : Fin n, (GameTheory.signalMarginal ex2Prior π).weights s *
      (17 / 5 - 2 * (GameTheory.bayesUpdate ex2Prior π s).weights 0) = 19 / 10 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (GameTheory.signalMarginal ex2Prior π).total_of_fintype, one_mul, mul_left_comm _ (2 : ℝ),
      ← Finset.mul_sum, GameTheory.sum_signalMarginal_mul_bayesUpdate ex2Prior π 0,
      ex2Prior_weights_zero]; norm_num
  linarith

/-- In `ex2Game`, Principal's true optimal `G₄` cost at `κ = 2` strictly exceeds `188 / 100`. -/
theorem lt_optCostPG4_ex2Game :
    (188 / 100 : ℝ) < optCostPG4 ex2Game 2 ex2Prior (refPriorUniform (Fin 2)) := by
  rw [optCostPG4_def]; refine lt_of_lt_of_le (by norm_num : (188 / 100 : ℝ) < 19 / 10) ?_
  exact le_csInf ⟨_, 2, inferInstance, ex2PaperSplitKernel, rfl⟩
    fun _ ⟨n, _, π, h⟩ ↦ h ▸ ex2_g4_channel_lower_bound π

/-- Bayes-plausible weights `(1/20, 19/20)` for the `(9/50, 39/50)` split of `ex2Prior`. -/
noncomputable def ex2ImprovedSplitWeights : Convexity.StdSimplex ℝ (Fin 2) :=
  binSimplex (1 / 20) (by norm_num) (by norm_num)

/-- Target posteriors `9/50` (`0.18`) and `39/50` (`0.78`) witnessing `J_{P,4}^\star < 2`. -/
noncomputable def ex2ImprovedSplitPosteriors : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  binPolicy (9 / 50) (39 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Bayes plausibility of the `(0.18, 0.78)` split for `ex2Prior`. -/
theorem ex2ImprovedSplit_isBayesPlausible :
    GameTheory.IsBayesPlausible ex2Prior ex2ImprovedSplitWeights ex2ImprovedSplitPosteriors := by
  rw [GameTheory.isBayesPlausible_iff]; intro θ; fin_cases θ <;>
    simp [Fin.sum_univ_two, ex2ImprovedSplitWeights, ex2ImprovedSplitPosteriors] <;> norm_num

/-- Binary signaling kernel realizing the `(0.18, 0.78)` split of `ex2Prior`. -/
noncomputable def ex2ImprovedSplitKernel : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
  GameTheory.splittingKernel ex2Prior ex2ImprovedSplitWeights ex2ImprovedSplitPosteriors
    ex2ImprovedSplit_isBayesPlausible

private lemma binaryEntropy_compl_sub (μ : Convexity.StdSimplex ℝ (Fin 2)) (hp0 : 0 < μ.weights 0)
    (hp1 : μ.weights 0 < 1) : 1 - binaryEntropy μ.weights = (μ.weights 0 *
      Real.log (2 * μ.weights 0) + (1 - μ.weights 0) * Real.log (2 * (1 - μ.weights 0))) /
      Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [binaryEntropy_apply, Fin.sum_univ_two, simplex_fin2_weights_one μ, Real.negMulLog,
    Real.negMulLog, Real.log_mul (by norm_num) hp0.ne',
    Real.log_mul (by norm_num) (sub_pos.mpr hp1).ne']; field_simp; ring

private lemma improved_kl_minus_bound :
    (3 / 44 : ℝ) * Real.log (2 * (3 / 44)) + (1 - 3 / 44) * Real.log (2 * (1 - 3 / 44)) ≤
      (8 / 11 : ℝ) * Real.log 2 - 111 / 1936 := by
  have h1 : Real.log (2 * (3 / 44 : ℝ)) ≤ 1 / 11 - 3 * Real.log 2 := by
    rw [show (2 * (3 / 44 : ℝ)) = (12 / 11) / (2 ^ 3 : ℝ) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12 / 11)]
  have h2 : Real.log (2 * (1 - (3 / 44 : ℝ))) ≤ Real.log 2 - 3 / 44 := by
    rw [show (2 * (1 - (3 / 44 : ℝ))) = 2 * (41 / 44) by norm_num, Real.log_mul (by norm_num)
      (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 41 / 44)]
  nlinarith

private lemma improved_kl_plus_bound :
    (13 / 24 : ℝ) * Real.log (2 * (13 / 24)) + (1 - 13 / 24) * Real.log (2 * (1 - 13 / 24)) ≤
      13 / 3168 := by
  have hprod : Real.log (13 / 12 : ℝ) + Real.log (11 / 12) ≤ -1 / 144 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (13 / 12) * (11 / 12))]
  have hquot : Real.log (13 / 12 : ℝ) - Real.log (11 / 12) ≤ 2 / 11 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (13 / 12) / (11 / 12))]
  linarith [show (13 / 24 : ℝ) * Real.log (2 * (13 / 24)) + (1 - 13 / 24) * Real.log (2 *
      (1 - 13 / 24)) = (1 / 2 : ℝ) * (Real.log (13 / 12) + Real.log (11 / 12)) +
      (1 / 24 : ℝ) * (Real.log (13 / 12) - Real.log (11 / 12)) by norm_num; ring]

/-- The concrete binary split `(0.18, 0.78)` strictly improves on `G₂` (`< 2`). -/
theorem ex2ImprovedSplit_principal_g4_lt :
    GameTheory.expectedPosteriorVal ex2Prior ex2ImprovedSplitKernel (optCostPG2Fun ex2Game) +
      2 * channelCost (refPriorUniform (Fin 2)) ex2ImprovedSplitKernel < 2 := by
  have hJp2 : GameTheory.expectedPosteriorVal ex2Prior ex2ImprovedSplitKernel
      (optCostPG2Fun ex2Game) = 37431 / 20000 := by
    rw [ex2ImprovedSplitKernel, GameTheory.expectedPosteriorVal_splittingKernel, Fin.sum_univ_two,
      ← optCostPG2_apply, ← optCostPG2_apply, optCostPG2_ex2Game, optCostPG2_ex2Game]
    simp only [ex2ImprovedSplitWeights, ex2ImprovedSplitPosteriors, binPolicy_zero, binPolicy_one,
      binSimplex_weights_zero, binSimplex_weights_one, min_eq_left (by norm_num : (1 : ℝ) +
      79 / 20 * (9 / 50) ≤ 5 - 4 * (9 / 50)), min_eq_right (by norm_num : (5 : ℝ) - 4 * (39 / 50)
      ≤ 1 + 79 / 20 * (39 / 50))]; norm_num
  set r0 := GameTheory.reweightPosterior ex2Prior (refPriorUniform (Fin 2)) ex2Prior_pos
    refPriorUniform_pos (ex2ImprovedSplitPosteriors 0)
  set r1 := GameTheory.reweightPosterior ex2Prior (refPriorUniform (Fin 2)) ex2Prior_pos
    refPriorUniform_pos (ex2ImprovedSplitPosteriors 1)
  have hr0 : r0.weights 0 = 3 / 44 := by
    dsimp only [r0]; rw [ex2_reweightPosterior_zero]; simp [ex2ImprovedSplitPosteriors]; norm_num
  have hr1 : r1.weights 0 = 13 / 24 := by
    dsimp only [r1]; rw [ex2_reweightPosterior_zero]; simp [ex2ImprovedSplitPosteriors]; norm_num
  obtain ⟨hm, hb0, hb1⟩ := splittingKernel_eval_two ex2ImprovedSplit_isBayesPlausible
    ex2ImprovedSplitKernel rfl (by simp [ex2ImprovedSplitWeights])
    (by simp [ex2ImprovedSplitWeights]; norm_num)
  have hcc : channelCost (refPriorUniform (Fin 2)) ex2ImprovedSplitKernel < 8 / 125 := by
    rw [channelCost_reweight_ex2 2 ex2ImprovedSplitKernel, Fin.sum_univ_two, hm, hb0, hb1]
    change _ * (_ * (1 - binaryEntropy r0.weights)) + _ * (_ * (1 - binaryEntropy r1.weights)) < _
    rw [ex2_priorRatioWeight_eq, ex2_priorRatioWeight_eq, binaryEntropy_compl_sub r0 (by linarith)
      (by linarith), binaryEntropy_compl_sub r1 (by linarith) (by linarith), hr0, hr1]
    simp only [ex2ImprovedSplitPosteriors, ex2ImprovedSplitWeights, binPolicy_zero, binPolicy_one,
      binSimplex_weights_zero, binSimplex_weights_one]
    set k0 := (3 / 44 : ℝ) * Real.log (2 * (3 / 44)) + (1 - 3 / 44) * Real.log (2 * (1 - 3 / 44))
    set k1 := (13 / 24 : ℝ) * Real.log (2 * (13 / 24)) +
      (1 - 13 / 24) * Real.log (2 * (1 - 13 / 24))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnum : (1 / 20 : ℝ) * ((44 / 25) * k0) + (19 / 20) * ((24 / 25) * k1) <
        (8 / 125 : ℝ) * Real.log 2 := by
      dsimp only [k0, k1]; linarith [improved_kl_minus_bound, improved_kl_plus_bound]
    have hdiv := (div_lt_div_of_pos_right hnum hlog2).trans_eq (mul_div_cancel_right₀ _ hlog2.ne')
    linarith [show (1 / 20 : ℝ) * (2 * (3 - 2 * (9 / 50)) / 3 * (k0 / Real.log 2)) + (1 - 1 / 20) *
      (2 * (3 - 2 * (39 / 50)) / 3 * (k1 / Real.log 2)) = ((1 / 20 : ℝ) * ((44 / 25) * k0) +
      (19 / 20) * ((24 / 25) * k1)) / Real.log 2 by ring]
  linarith

/-- Principal strictly benefits from `G₄` costly monitoring over `G₂` (`< 2`). -/
theorem optCostPG4_ex2Game_lt_optCostPG2 :
    optCostPG4 ex2Game 2 ex2Prior (refPriorUniform (Fin 2)) < optCostPG2 ex2Game ex2Prior := by
  rw [optCost_ex2Game_G2_ex2Prior.1, optCostPG4_def]
  refine lt_of_le_of_lt (csInf_le ⟨19 / 10, ?_⟩ ⟨2, inferInstance, ex2ImprovedSplitKernel, rfl⟩)
    ex2ImprovedSplit_principal_g4_lt
  rintro _ ⟨n, _, π, rfl⟩; exact ex2_g4_channel_lower_bound π

/-- Principal strictly prefers `G₃` (`1`) to `G₄` (`> 1.88`) at `κ = 2`. -/
theorem ex2_G3_strictly_better_than_G4 :
    GameTheory.expectedPosteriorVal ex2Prior GameTheory.fullRevelationKernel
      (optCostPG2Fun ex2Game) < optCostPG4 ex2Game 2 ex2Prior (refPriorUniform (Fin 2)) := by
  rw [ex2_G3_fullRevelation_at_ex2Prior.2.2.2.1]; exact lt_trans (by norm_num) lt_optCostPG4_ex2Game

end Papers.arxiv_2509_02493
