module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Yuan Zhang, Joschka Boedecker,
   "Inverse Reinforcement Learning via Convex Optimization", arXiv:2501.15957 (v2),
   https://arxiv.org/abs/2501.15957v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15957.Defs
public import Papers.arxiv_2501_15957.Hyperparameters
public import Papers.arxiv_2501_15957.EpigraphLP
public import Papers.arxiv_2501_15957.Subgoal
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Convex Inverse Reinforcement Learning: Gridworld Constructions and Sharpness Witnesses

Formalizes Section 4 of Hao Zhu, Yuan Zhang, and Joschka Boedecker,
*Inverse Reinforcement Learning via Convex Optimization* (`arXiv:2501.15957v2`), together with
concrete non-vacuity and sharpness witnesses for the main CIRL theorems:

1. **Parametric 5-action noisy gridworld (`main.tex` lines 233–235, 271–276)**: action space
   `GridAction` (`left`, `right`, `up`, `down`, `stay`), boundary-clamped deterministic step
   `gridStep H W`, noisy transition matrix `gridTransition H W ε a` combining `(1 - ε)` intended
   step with uniform `ε / 5` action perturbation, and universal row-stochasticity for `0 ≤ ε ≤ 1`.
2. **Paper gridworld instances (`main.tex` lines 232–280)**:
   * Static `16 × 16` noisy gridworld (`ε = 1 / 10`, `λ = 2`, `rMax = 100`) with existence of
     global CIRL and epigraph LP minimizers (`exists_isMinOn_cirlObj`,
     `exists_isMinOn_regLPFeasibleSet`).
   * Nonstationary `48 × 48` greedy-snake gridworld (`ε = 1 / 10`, `λ = 1 / 2`, `rMax = 100`)
     with row-stochastic subgoal-renormalized transition matrices `subgoalNormalizedP` and
     segment-wise CIRL / epigraph LP minimizers on conflicting multi-subgoal trajectories.
3. **Concrete non-vacuity and sharpness witnesses**:
   * Nontrivial `Fin 2` MDP witnessing exact resolvent inversion, closed-form margin objective
     `J(r) = -2 r₀ + 2 r₁`, critical threshold `λ^max = 2`, strict sub-threshold non-zero
     reward optimality with nonpositive epigraph slack at `λ = 1 < 2`, and zero-reward
     optimality at `λ = 3 ≥ 2`.
   * Constrained vs. unconstrained critical threshold separation witness on `Fin 2` where
     Bellman feasibility forces `r₀ = r₁` and `J(r) = 0`, yielding
     `cirlConstrainedLambdaMax = 0 < 2 / 3 = cirlLambdaMax`.
   * Deterministic `Fin 3` subgoal submatrix witness (`main.tex` lines 205–209) where
     `subgoalSubmatrix = 0` is not row-stochastic, `I - (1 / 2) • subgoalSubmatrix = 1` remains
     invertible, and barrier renormalization installs self-loops `subgoalNormalizedP = 1`.

## Main declarations

* `Papers.arxiv_2501_15957.GridAction`, `Papers.arxiv_2501_15957.gridStep`,
  `Papers.arxiv_2501_15957.gridTransition`,
  `Papers.arxiv_2501_15957.gridTransition_mem_rowStochastic`.
* `Papers.arxiv_2501_15957.gridworldEx1P`,
  `Papers.arxiv_2501_15957.gridworldEx1_exists_isMinOn_cirlObj`,
  `Papers.arxiv_2501_15957.gridworldEx1_exists_isMinOn_regLPFeasibleSet`,
  `Papers.arxiv_2501_15957.gridworldEx2P`,
  `Papers.arxiv_2501_15957.gridworldEx2_subgoalNormalizedP_mem_rowStochastic`,
  `Papers.arxiv_2501_15957.gridworldEx2_subgoal_exists_isMinOn_cirlObj`,
  `Papers.arxiv_2501_15957.gridworldEx2_subgoal_exists_isMinOn_regLPFeasibleSet`.
* `Papers.arxiv_2501_15957.witnessMdp1`, `Papers.arxiv_2501_15957.witnessMdp1_cirlLambdaMax`,
  `Papers.arxiv_2501_15957.witnessMdp1_minimizer_ne_zero`,
  `Papers.arxiv_2501_15957.witnessMdp1_threshold_isMinOn_zero`.
* `Papers.arxiv_2501_15957.witnessMdp2`,
  `Papers.arxiv_2501_15957.witnessMdp2_cirlConstrainedLambdaMax_lt_cirlLambdaMax`.
* `Papers.arxiv_2501_15957.witnessMdp3`,
  `Papers.arxiv_2501_15957.witnessMdp3_isUnit_one_sub_smul_subgoalSubmatrix`,
  `Papers.arxiv_2501_15957.witnessMdp3_subgoalNormalizedP_true_eq_one`.

## Source correspondence

* `main.tex` (`arXiv:2501.15957v2`):
  *  (lines 224–295): `16 × 16` static gridworld (`lines 232–257`),
    `48 × 48` greedy snake nonstationary trajectory subgoal IRL (,
    lines 259–295), and barrier renormalization on zero submatrix rows (lines 205–209).

## Formalization Notes

None for Section 4 (`arXiv:2501.15957v2`).
-/

public section

namespace Papers.arxiv_2501_15957

open PaperLib
open scoped BigOperators Matrix

/-! ### 1. Parametric 5-action noisy gridworld (`main.tex` lines 233–235, 271–276) -/

section Gridworld

/-- Five-action movement set for the gridworld environments (`main.tex` lines 233, 275):
`left`, `right`, `up`, `down`, and `stay`. -/
inductive GridAction
  | left
  | right
  | up
  | down
  | stay
  deriving DecidableEq, Repr

instance : Fintype GridAction where
  elems := {.left, .right, .up, .down, .stay}
  complete a := by cases a <;> simp

instance : Inhabited GridAction := ⟨.stay⟩

instance : Nontrivial GridAction := ⟨⟨.left, .stay, by decide⟩⟩

/-- Cardinality of `GridAction` equals `5`. -/
theorem card_gridAction : Fintype.card GridAction = 5 := rfl

/-- Boundary-clamped deterministic grid step on `Fin H × Fin W` (`main.tex` lines 233–234,
275–276). -/
@[expose] def gridStep (H W : ℕ) [NeZero H] [NeZero W] (s : Fin H × Fin W) (a : GridAction) :
    Fin H × Fin W :=
  match a with
  | .left => (s.1, ⟨s.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2.2⟩)
  | .right => (s.1, ⟨min (s.2.1 + 1) (W - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos W) Nat.one_pos)⟩)
  | .up => (⟨s.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.1.2⟩, s.2)
  | .down => (⟨min (s.1.1 + 1) (H - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos H) Nat.one_pos)⟩, s.2)
  | .stay => s

/-- Definitional formula for `gridStep`. -/
theorem gridStep_def (H W : ℕ) [NeZero H] [NeZero W] (s : Fin H × Fin W) (a : GridAction) :
    gridStep H W s a =
      match a with
      | .left => (s.1, ⟨s.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2.2⟩)
      | .right => (s.1, ⟨min (s.2.1 + 1) (W - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos W) Nat.one_pos)⟩)
      | .up => (⟨s.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.1.2⟩, s.2)
      | .down => (⟨min (s.1.1 + 1) (H - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos H) Nat.one_pos)⟩, s.2)
      | .stay => s := by
  rfl

/-- Evaluation of `gridStep` on `.left`. -/
@[simp]
theorem gridStep_left (H W : ℕ) [NeZero H] [NeZero W] (s : Fin H × Fin W) :
    gridStep H W s .left = (s.1, ⟨s.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2.2⟩) := by
  rfl

/-- Evaluation of `gridStep` on `.right`. -/
@[simp]
theorem gridStep_right (H W : ℕ) [NeZero H] [NeZero W] (s : Fin H × Fin W) :
    gridStep H W s .right = (s.1, ⟨min (s.2.1 + 1) (W - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos W) Nat.one_pos)⟩) := by
  rfl

/-- Evaluation of `gridStep` on `.up`. -/
@[simp]
theorem gridStep_up (H W : ℕ) [NeZero H] [NeZero W] (s : Fin H × Fin W) :
    gridStep H W s .up = (⟨s.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.1.2⟩, s.2) := by
  rfl

/-- Evaluation of `gridStep` on `.down`. -/
@[simp]
theorem gridStep_down (H W : ℕ) [NeZero H] [NeZero W] (s : Fin H × Fin W) :
    gridStep H W s .down =
      (⟨min (s.1.1 + 1) (H - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos H) Nat.one_pos)⟩,
       s.2) := by
  rfl

/-- Evaluation of `gridStep` on `.stay`. -/
@[simp]
theorem gridStep_stay (H W : ℕ) [NeZero H] [NeZero W] (s : Fin H × Fin W) :
    gridStep H W s .stay = s := by
  rfl

/-- Parametric noisy gridworld transition matrix with action slip probability `ε`
(`main.tex` lines 234, 276): with probability `1 - ε` the agent executes `gridStep H W s a`,
and with probability `ε` it moves uniformly among all `5` actions in `GridAction`. -/
@[expose] noncomputable def gridTransition (H W : ℕ) [NeZero H] [NeZero W] (ε : ℝ)
    (a : GridAction) : Matrix (Fin H × Fin W) (Fin H × Fin W) ℝ :=
  Matrix.of fun s s' ↦
    (1 - ε) * (if s' = gridStep H W s a then 1 else 0) +
      (ε / 5) * ∑ b : GridAction, (if s' = gridStep H W s b then 1 else 0)

/-- Definitional formula for `gridTransition`. -/
theorem gridTransition_def (H W : ℕ) [NeZero H] [NeZero W] (ε : ℝ) (a : GridAction) :
    gridTransition H W ε a = Matrix.of fun s s' ↦
      (1 - ε) * (if s' = gridStep H W s a then 1 else 0) +
        (ε / 5) * ∑ b : GridAction, (if s' = gridStep H W s b then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `gridTransition`. -/
@[simp, grind =]
theorem gridTransition_apply (H W : ℕ) [NeZero H] [NeZero W] (ε : ℝ) (a : GridAction)
    (s s' : Fin H × Fin W) :
    gridTransition H W ε a s s' =
      (1 - ε) * (if s' = gridStep H W s a then 1 else 0) +
        (ε / 5) * ∑ b : GridAction, (if s' = gridStep H W s b then 1 else 0) := by
  rfl

/-- Entrywise nonnegativity of `gridTransition` for `0 ≤ ε ≤ 1`. -/
theorem gridTransition_nonneg (H W : ℕ) [NeZero H] [NeZero W] {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (a : GridAction) (s s' : Fin H × Fin W) :
    0 ≤ gridTransition H W ε a s s' := by
  rw [gridTransition_apply]
  have h1 : 0 ≤ (1 - ε) * (if s' = gridStep H W s a then (1 : ℝ) else 0) := by
    refine mul_nonneg (sub_nonneg.mpr hε₁) ?_
    split_ifs <;> norm_num
  have h2 : 0 ≤ (ε / 5) * ∑ b : GridAction, (if s' = gridStep H W s b then (1 : ℝ) else 0) := by
    refine mul_nonneg (by linarith) (Finset.sum_nonneg fun b _ ↦ ?_)
    split_ifs <;> norm_num
  linarith

/-- Every row of `gridTransition H W ε a` sums to `1`. -/
theorem gridTransition_rowSum (H W : ℕ) [NeZero H] [NeZero W] (ε : ℝ) (a : GridAction)
    (s : Fin H × Fin W) :
    ∑ s' : Fin H × Fin W, gridTransition H W ε a s s' = 1 := by
  simp only [gridTransition_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdet : ∀ b : GridAction,
      ∑ s' : Fin H × Fin W, (if s' = gridStep H W s b then (1 : ℝ) else 0) = 1 := by
    intro b
    simp
  rw [hdet a, Finset.sum_comm]
  simp only [hdet, Finset.sum_const, Finset.card_univ, card_gridAction]
  norm_num

/-- Every transition matrix `gridTransition H W ε a` is row-stochastic whenever `0 ≤ ε ≤ 1`. -/
theorem gridTransition_mem_rowStochastic (H W : ℕ) [NeZero H] [NeZero W] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (a : GridAction) :
    gridTransition H W ε a ∈ Matrix.rowStochastic ℝ (Fin H × Fin W) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨gridTransition_nonneg H W hε₀ hε₁ a, gridTransition_rowSum H W ε a⟩

end Gridworld

/-! ### 2. Gridworld CIRL and greedy-snake subgoal instances (`main.tex` lines 232–280) -/

section GridworldInstances

/-- Transition matrices for the `16 × 16` gridworld with `10%` action noise
(`main.tex` lines 233–234). -/
@[expose] noncomputable def gridworldEx1P :
    GridAction → Matrix (Fin 16 × Fin 16) (Fin 16 × Fin 16) ℝ :=
  gridTransition 16 16 (1 / 10)

/-- Definitional formula for `gridworldEx1P`. -/
theorem gridworldEx1P_def : gridworldEx1P = gridTransition 16 16 (1 / 10) := by rfl

/-- Row-stochasticity of the `16 × 16` gridworld transition matrices. -/
theorem gridworldEx1P_mem_rowStochastic (a : GridAction) :
    gridworldEx1P a ∈ Matrix.rowStochastic ℝ (Fin 16 × Fin 16) :=
  gridTransition_mem_rowStochastic 16 16 (by norm_num) (by norm_num) a

/-- Existence of a global CIRL minimizer on the `16 × 16` gridworld with `λ = 2` and
`rMax = 100` (`main.tex` line 252). -/
theorem gridworldEx1_exists_isMinOn_cirlObj (aStar : GridAction) (γ : ℝ) :
    ∃ r ∈ cirlFeasibleSet gridworldEx1P aStar γ 100,
      IsMinOn (cirlObj gridworldEx1P aStar γ 2)
        (cirlFeasibleSet gridworldEx1P aStar γ 100) r :=
  exists_isMinOn_cirlObj gridworldEx1P aStar γ (by norm_num) 2

/-- Existence of a global epigraph LP minimizer `\eqref{prob:reglp}` on the `16 × 16` gridworld
with `λ = 2` and `rMax = 100` (`main.tex` line 252). -/
theorem gridworldEx1_exists_isMinOn_regLPFeasibleSet (aStar : GridAction) (γ : ℝ) :
    ∃ rs ∈ regLPFeasibleSet gridworldEx1P aStar γ 100,
      IsMinOn (regLPObj 2) (regLPFeasibleSet gridworldEx1P aStar γ 100) rs :=
  exists_isMinOn_regLPFeasibleSet gridworldEx1P aStar γ (by norm_num) 2

/-- Transition matrices for the `48 × 48` greedy-snake gridworld with `10%` action noise
(`main.tex` lines 271–276). -/
@[expose] noncomputable def gridworldEx2P :
    GridAction → Matrix (Fin 48 × Fin 48) (Fin 48 × Fin 48) ℝ :=
  gridTransition 48 48 (1 / 10)

/-- Definitional formula for `gridworldEx2P`. -/
theorem gridworldEx2P_def : gridworldEx2P = gridTransition 48 48 (1 / 10) := by rfl

/-- Row-stochasticity of the `48 × 48` gridworld transition matrices. -/
theorem gridworldEx2P_mem_rowStochastic (a : GridAction) :
    gridworldEx2P a ∈ Matrix.rowStochastic ℝ (Fin 48 × Fin 48) :=
  gridTransition_mem_rowStochastic 48 48 (by norm_num) (by norm_num) a

/-- Barrier-renormalized subgoal transition matrices `subgoalNormalizedP gridworldEx2P U a` are
row-stochastic on every visited-state subset `U` (`main.tex` lines 206–210, 277–280). -/
theorem gridworldEx2_subgoalNormalizedP_mem_rowStochastic (U : Finset (Fin 48 × Fin 48))
    (a : GridAction) :
    subgoalNormalizedP gridworldEx2P U a ∈ Matrix.rowStochastic ℝ U :=
  subgoalNormalizedP_mem_rowStochastic (gridworldEx2P_mem_rowStochastic a) U

/-- Existence of a CIRL minimizer on each trajectory segment of the `48 × 48` greedy-snake
environment with `λ = 1 / 2` and `rMax = 100` (`main.tex` line 280). -/
theorem gridworldEx2_subgoal_exists_isMinOn_cirlObj {p : ℕ}
    (D : List ((Fin 48 × Fin 48) × GridAction)) (t : Fin (p + 1) → ℕ) (j : Fin p)
    (aStar : GridAction) (γ : ℝ) :
    ∃ r ∈ cirlFeasibleSet
        (subgoalNormalizedP gridworldEx2P (visitedStates (subgoalSegment D t j))) aStar γ 100,
      IsMinOn (cirlObj
          (subgoalNormalizedP gridworldEx2P (visitedStates (subgoalSegment D t j)))
          aStar γ (1 / 2))
        (cirlFeasibleSet
          (subgoalNormalizedP gridworldEx2P (visitedStates (subgoalSegment D t j)))
          aStar γ 100) r :=
  subgoal_exists_isMinOn_cirlObj gridworldEx2P (subgoalSegment D t j) aStar γ
    (by norm_num) (1 / 2)

/-- Existence of an epigraph LP minimizer on each trajectory segment of the `48 × 48`
greedy-snake environment with `λ = 1 / 2` and `rMax = 100` (`main.tex` lines 279–280). -/
theorem gridworldEx2_subgoal_exists_isMinOn_regLPFeasibleSet {p : ℕ}
    (D : List ((Fin 48 × Fin 48) × GridAction)) (t : Fin (p + 1) → ℕ) (j : Fin p)
    (aStar : GridAction) (γ : ℝ) :
    ∃ rs ∈ regLPFeasibleSet
        (subgoalNormalizedP gridworldEx2P (visitedStates (subgoalSegment D t j))) aStar γ 100,
      IsMinOn (regLPObj (1 / 2))
        (regLPFeasibleSet
          (subgoalNormalizedP gridworldEx2P (visitedStates (subgoalSegment D t j)))
          aStar γ 100) rs :=
  exists_isMinOn_regLPFeasibleSet
    (subgoalNormalizedP gridworldEx2P (visitedStates (subgoalSegment D t j))) aStar γ
    (by norm_num) (1 / 2)

/-- Concrete nonstationary demonstration trajectory on the `48 × 48` gridworld alternating
between conflicting subgoals at `(0, 1)` and `(0, 0)` (`main.tex` lines 273–278). -/
@[expose] def snakeDemoEx2 : List ((Fin 48 × Fin 48) × GridAction) :=
  [((0, 0), .right), ((0, 1), .stay), ((0, 1), .left), ((0, 0), .stay)]

/-- Two-segment partition indices `![0, 2, 4]` splitting `snakeDemoEx2` at the reward switch. -/
@[expose] def snakePartitionEx2 : Fin 3 → ℕ := ![0, 2, 4]

/-- First segment of `snakeDemoEx2` moves toward subgoal `(0, 1)`. -/
theorem snakeDemoEx2_segment0 :
    subgoalSegment snakeDemoEx2 snakePartitionEx2 0 = [((0, 0), .right), ((0, 1), .stay)] := by
  decide

/-- Second segment of `snakeDemoEx2` moves back toward subgoal `(0, 0)`. -/
theorem snakeDemoEx2_segment1 :
    subgoalSegment snakeDemoEx2 snakePartitionEx2 1 = [((0, 1), .left), ((0, 0), .stay)] := by
  decide

/-- Segment-wise subgoal CIRL minimizer existence on both conflicting segments of
`snakeDemoEx2`. -/
theorem snakeDemoEx2_segments_exists_isMinOn_cirlObj (γ : ℝ) :
    (∃ r ∈ cirlFeasibleSet
        (subgoalNormalizedP gridworldEx2P
          (visitedStates (subgoalSegment snakeDemoEx2 snakePartitionEx2 0))) .right γ 100,
      IsMinOn (cirlObj
          (subgoalNormalizedP gridworldEx2P
            (visitedStates (subgoalSegment snakeDemoEx2 snakePartitionEx2 0)))
          .right γ (1 / 2))
        (cirlFeasibleSet
          (subgoalNormalizedP gridworldEx2P
            (visitedStates (subgoalSegment snakeDemoEx2 snakePartitionEx2 0)))
          .right γ 100) r) ∧
    (∃ r ∈ cirlFeasibleSet
        (subgoalNormalizedP gridworldEx2P
          (visitedStates (subgoalSegment snakeDemoEx2 snakePartitionEx2 1))) .left γ 100,
      IsMinOn (cirlObj
          (subgoalNormalizedP gridworldEx2P
            (visitedStates (subgoalSegment snakeDemoEx2 snakePartitionEx2 1)))
          .left γ (1 / 2))
        (cirlFeasibleSet
          (subgoalNormalizedP gridworldEx2P
            (visitedStates (subgoalSegment snakeDemoEx2 snakePartitionEx2 1)))
          .left γ 100) r) :=
  ⟨gridworldEx2_subgoal_exists_isMinOn_cirlObj snakeDemoEx2 snakePartitionEx2 0 .right γ,
   gridworldEx2_subgoal_exists_isMinOn_cirlObj snakeDemoEx2 snakePartitionEx2 1 .left γ⟩

end GridworldInstances

/-! ### 3. Primary `Fin 2` nontrivial MDP non-vacuity and threshold witness -/

section PrimaryFin2Witness

/-- Nontrivial two-state, two-action MDP with `witnessMdp1 true = !![1, 0; 1/2, 1/2]` and
`witnessMdp1 false = !![0, 1; 0, 1]`. -/
@[expose] noncomputable def witnessMdp1 : Bool → Matrix (Fin 2) (Fin 2) ℝ
  | true => !![1, 0; 1 / 2, 1 / 2]
  | false => !![0, 1; 0, 1]

/-- Evaluation of `witnessMdp1` on `true`. -/
@[simp]
theorem witnessMdp1_true : witnessMdp1 true = !![1, 0; 1 / 2, 1 / 2] := by rfl

/-- Evaluation of `witnessMdp1` on `false`. -/
@[simp]
theorem witnessMdp1_false : witnessMdp1 false = !![0, 1; 0, 1] := by rfl

/-- Both transition matrices of `witnessMdp1` are row-stochastic. -/
theorem witnessMdp1_mem_rowStochastic (a : Bool) :
    witnessMdp1 a ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  cases a <;>
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;>
    (try fin_cases j) <;>
    norm_num [Fin.sum_univ_two]

/-- Exact resolvent inverse `(I - (1/2) • witnessMdp1 true)⁻¹ = !![2, 0; 2/3, 4/3]`. -/
theorem witnessMdp1_resolvent_inv :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • witnessMdp1 true)⁻¹ =
      !![2, 0; 2 / 3, 4 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Closed-form discounted value vector `mdpValue witnessMdp1 true (1 / 2) r`. -/
theorem witnessMdp1_mdpValue (r : Fin 2 → ℝ) :
    mdpValue witnessMdp1 true (1 / 2) r = ![2 * r 0, (2 / 3) * r 0 + (4 / 3) * r 1] := by
  rw [mdpValue_def, witnessMdp1_resolvent_inv]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- State-0 policy-advantage margin `cirlMarginDiff witnessMdp1 true (1 / 2) false r 0`. -/
theorem witnessMdp1_cirlMarginDiff_false_zero (r : Fin 2 → ℝ) :
    cirlMarginDiff witnessMdp1 true (1 / 2) false r 0 = (4 / 3) * r 0 - (4 / 3) * r 1 := by
  rw [cirlMarginDiff_def, witnessMdp1_mdpValue]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- State-1 policy-advantage margin `cirlMarginDiff witnessMdp1 true (1 / 2) false r 1`. -/
theorem witnessMdp1_cirlMarginDiff_false_one (r : Fin 2 → ℝ) :
    cirlMarginDiff witnessMdp1 true (1 / 2) false r 1 = (2 / 3) * r 0 - (2 / 3) * r 1 := by
  rw [cirlMarginDiff_def, witnessMdp1_mdpValue]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Closed-form margin objective
`cirlMarginObj witnessMdp1 true (1 / 2) r = -2 * r 0 + 2 * r 1`. -/
theorem witnessMdp1_cirlMarginObj (r : Fin 2 → ℝ) :
    cirlMarginObj witnessMdp1 true (1 / 2) r = -2 * r 0 + 2 * r 1 := by
  have herase : (Finset.univ.erase true : Finset Bool) = {false} := by decide
  rw [cirlMarginObj_def]
  simp only [herase, Finset.inf'_singleton, Fin.sum_univ_two,
    witnessMdp1_cirlMarginDiff_false_zero, witnessMdp1_cirlMarginDiff_false_one]
  ring

/-- The subdifferential `cirlMarginSubdiffAtZero witnessMdp1 true (1 / 2)` is the singleton
`{![-2, 2]}`. -/
theorem witnessMdp1_mem_cirlMarginSubdiffAtZero_iff {z : Fin 2 → ℝ} :
    z ∈ cirlMarginSubdiffAtZero witnessMdp1 true (1 / 2) ↔ z = ![-2, 2] := by
  rw [mem_cirlMarginSubdiffAtZero_iff]
  simp only [Fin.sum_univ_two, witnessMdp1_cirlMarginObj]
  constructor
  · intro h
    have h0pos := h ![1, 0]
    have h0neg := h ![-1, 0]
    have h1pos := h ![0, 1]
    have h1neg := h ![0, -1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0pos h0neg h1pos h1neg
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> linarith
  · rintro rfl r
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- Exact critical threshold `cirlLambdaMax witnessMdp1 true (1 / 2) = 2`. -/
theorem witnessMdp1_cirlLambdaMax :
    cirlLambdaMax witnessMdp1 true (1 / 2) = 2 := by
  have himg : (norm '' cirlMarginSubdiffAtZero witnessMdp1 true (1 / 2)) =
      {‖(![-2, 2] : Fin 2 → ℝ)‖} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff,
      witnessMdp1_mem_cirlMarginSubdiffAtZero_iff, exists_eq_left, eq_comm]
  rw [cirlLambdaMax_def, himg, csInf_singleton]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  · exact (norm_le_pi_norm (![-2, 2] : Fin 2 → ℝ) 0).trans' (by norm_num)

/-- The nonzero reward vector `![0, -1]` lies in `cirlFeasibleSet witnessMdp1 true (1 / 2) 1`. -/
theorem witnessMdp1_witness_mem_cirlFeasibleSet :
    (![0, -1] : Fin 2 → ℝ) ∈ cirlFeasibleSet witnessMdp1 true (1 / 2) 1 := by
  rw [mem_cirlFeasibleSet_iff]
  refine ⟨fun a ha i ↦ ?_, fun s ↦ ?_⟩
  · have hfalse : a = false := by cases a <;> simp_all
    subst hfalse
    fin_cases i
    · have h0 := witnessMdp1_cirlMarginDiff_false_zero (![0, -1] : Fin 2 → ℝ)
      rw [← cirlMarginDiff_def]
      norm_num at h0 ⊢
      linarith
    · have h1 := witnessMdp1_cirlMarginDiff_false_one (![0, -1] : Fin 2 → ℝ)
      rw [← cirlMarginDiff_def]
      norm_num at h1 ⊢
      linarith
  · fin_cases s <;> norm_num

/-- At `λ = 1 < 2 = λ^max`, `cirlObj witnessMdp1 true (1 / 2) 1 ![0, -1] = -1 < 0`. -/
theorem witnessMdp1_cirlObj_witness_lt_zero :
    cirlObj witnessMdp1 true (1 / 2) 1 (![0, -1] : Fin 2 → ℝ) = -1 ∧
      cirlObj witnessMdp1 true (1 / 2) 1 (![0, -1] : Fin 2 → ℝ) < 0 := by
  have heq : cirlObj witnessMdp1 true (1 / 2) 1 (![0, -1] : Fin 2 → ℝ) = -1 := by
    rw [cirlObj_def, witnessMdp1_cirlMarginObj, Optimization.l1Norm_def, Fin.sum_univ_two]
    norm_num
  exact ⟨heq, by linarith⟩

/-- Every minimizer of `cirlObj witnessMdp1 true (1 / 2) 1` on `cirlFeasibleSet ... 1` is
strictly nonzero (`r ≠ 0`). -/
theorem witnessMdp1_minimizer_ne_zero {r : Fin 2 → ℝ}
    (hmin : IsMinOn (cirlObj witnessMdp1 true (1 / 2) 1)
      (cirlFeasibleSet witnessMdp1 true (1 / 2) 1) r) :
    r ≠ 0 := by
  intro hr0
  subst hr0
  have hle : cirlObj witnessMdp1 true (1 / 2) 1 0 ≤
      cirlObj witnessMdp1 true (1 / 2) 1 (![0, -1] : Fin 2 → ℝ) :=
    hmin witnessMdp1_witness_mem_cirlFeasibleSet
  rw [cirlObj_zero] at hle
  linarith [witnessMdp1_cirlObj_witness_lt_zero.2]

/-- Epigraph LP witness `(![0, -1], optSlack ... ![0, -1])` is feasible for `\eqref{prob:reglp}`,
attains objective `-1 < 0`, and has entrywise nonpositive slack. -/
theorem witnessMdp1_regLP_witness_feasible_and_slack_nonpos :
    ((![0, -1] : Fin 2 → ℝ), optSlack witnessMdp1 true (1 / 2) (![0, -1] : Fin 2 → ℝ)) ∈
        regLPFeasibleSet witnessMdp1 true (1 / 2) 1 ∧
      regLPObj 1
          ((![0, -1] : Fin 2 → ℝ), optSlack witnessMdp1 true (1 / 2) (![0, -1] : Fin 2 → ℝ)) =
        -1 ∧
      ∀ i : Fin 2, optSlack witnessMdp1 true (1 / 2) (![0, -1] : Fin 2 → ℝ) i ≤ 0 := by
  refine ⟨mem_regLPFeasibleSet_optSlack_iff.mpr witnessMdp1_witness_mem_cirlFeasibleSet, ?_, ?_⟩
  · rw [regLPObj_optSlack]
    exact witnessMdp1_cirlObj_witness_lt_zero.1
  · exact optSlack_nonpos_of_mem_cirlFeasibleSet witnessMdp1_witness_mem_cirlFeasibleSet

/-- Above the threshold (`λ = 3 ≥ 2 = λ^max`), `r = 0` minimizes `cirlObj` on
`cirlFeasibleSet witnessMdp1 true (1 / 2) 1`. -/
theorem witnessMdp1_threshold_isMinOn_zero :
    IsMinOn (cirlObj witnessMdp1 true (1 / 2) 3)
      (cirlFeasibleSet witnessMdp1 true (1 / 2) 1) 0 :=
  (isMinOn_cirlFeasibleSet_zero_of_cirlLambdaMax_le witnessMdp1 true (1 / 2)
    (by norm_num) (by rw [witnessMdp1_cirlLambdaMax]; norm_num)).2

/-- Above the threshold (`λ = 3 ≥ 2`), `cirlOptVal witnessMdp1 true (1 / 2) 1 3 = 0`. -/
theorem witnessMdp1_threshold_cirlOptVal :
    cirlOptVal witnessMdp1 true (1 / 2) 1 3 = 0 :=
  (cirlOptVal_eq_zero_iff_isMinOn_zero witnessMdp1 true (1 / 2) (by norm_num) 3).mpr
    witnessMdp1_threshold_isMinOn_zero

end PrimaryFin2Witness

/-! ### 4. Constrained vs. unconstrained `λ^max` separation witness -/

section ConstrainedSeparationWitness

/-- Two-state, two-action MDP with `witnessMdp2 true = !![1, 0; 1/2, 1/2]` and
`witnessMdp2 false = !![0, 1; 1, 0]`, exhibiting strict separation between
`cirlConstrainedLambdaMax` and `cirlLambdaMax`. -/
@[expose] noncomputable def witnessMdp2 : Bool → Matrix (Fin 2) (Fin 2) ℝ
  | true => !![1, 0; 1 / 2, 1 / 2]
  | false => !![0, 1; 1, 0]

/-- Evaluation of `witnessMdp2` on `true`. -/
@[simp]
theorem witnessMdp2_true : witnessMdp2 true = !![1, 0; 1 / 2, 1 / 2] := by rfl

/-- Evaluation of `witnessMdp2` on `false`. -/
@[simp]
theorem witnessMdp2_false : witnessMdp2 false = !![0, 1; 1, 0] := by rfl

/-- Both transition matrices of `witnessMdp2` are row-stochastic. -/
theorem witnessMdp2_mem_rowStochastic (a : Bool) :
    witnessMdp2 a ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  cases a <;>
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;>
    (try fin_cases j) <;>
    norm_num [Fin.sum_univ_two]

/-- Closed-form discounted value vector `mdpValue witnessMdp2 true (1 / 2) r`. -/
theorem witnessMdp2_mdpValue (r : Fin 2 → ℝ) :
    mdpValue witnessMdp2 true (1 / 2) r = ![2 * r 0, (2 / 3) * r 0 + (4 / 3) * r 1] := by
  have heq : witnessMdp2 true = witnessMdp1 true := rfl
  rw [mdpValue_def, heq, ← mdpValue_def, witnessMdp1_mdpValue]

/-- State-0 policy-advantage margin `cirlMarginDiff witnessMdp2 true (1 / 2) false r 0`. -/
theorem witnessMdp2_cirlMarginDiff_false_zero (r : Fin 2 → ℝ) :
    cirlMarginDiff witnessMdp2 true (1 / 2) false r 0 = (4 / 3) * r 0 - (4 / 3) * r 1 := by
  rw [cirlMarginDiff_def, witnessMdp2_mdpValue]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- State-1 policy-advantage margin `cirlMarginDiff witnessMdp2 true (1 / 2) false r 1`. -/
theorem witnessMdp2_cirlMarginDiff_false_one (r : Fin 2 → ℝ) :
    cirlMarginDiff witnessMdp2 true (1 / 2) false r 1 = -(2 / 3) * r 0 + (2 / 3) * r 1 := by
  rw [cirlMarginDiff_def, witnessMdp2_mdpValue]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Closed-form unconstrained margin objective
`cirlMarginObj witnessMdp2 true (1 / 2) r = -(2 / 3) * r 0 + (2 / 3) * r 1`. -/
theorem witnessMdp2_cirlMarginObj (r : Fin 2 → ℝ) :
    cirlMarginObj witnessMdp2 true (1 / 2) r = -(2 / 3) * r 0 + (2 / 3) * r 1 := by
  have herase : (Finset.univ.erase true : Finset Bool) = {false} := by decide
  rw [cirlMarginObj_def]
  simp only [herase, Finset.inf'_singleton, Fin.sum_univ_two,
    witnessMdp2_cirlMarginDiff_false_zero, witnessMdp2_cirlMarginDiff_false_one]
  ring

/-- Bellman feasibility in `witnessMdp2` forces `r 0 = r 1`. -/
theorem witnessMdp2_eq_of_mem_cirlFeasibleSet {rMax : ℝ} {r : Fin 2 → ℝ}
    (hr : r ∈ cirlFeasibleSet witnessMdp2 true (1 / 2) rMax) :
    r 0 = r 1 := by
  have hbell := (mem_cirlFeasibleSet_iff.mp hr).1 false (by decide)
  have h0 : 0 ≤ (4 / 3) * r 0 - (4 / 3) * r 1 := by
    have h0' := hbell 0
    rw [Pi.zero_apply, ← cirlMarginDiff_def, witnessMdp2_cirlMarginDiff_false_zero] at h0'
    exact h0'
  have h1 : 0 ≤ -(2 / 3) * r 0 + (2 / 3) * r 1 := by
    have h1' := hbell 1
    rw [Pi.zero_apply, ← cirlMarginDiff_def, witnessMdp2_cirlMarginDiff_false_one] at h1'
    exact h1'
  linarith

/-- `cirlMarginObj witnessMdp2 true (1 / 2)` vanishes identically on `cirlFeasibleSet`. -/
theorem witnessMdp2_cirlMarginObj_eq_zero_of_mem {rMax : ℝ} {r : Fin 2 → ℝ}
    (hr : r ∈ cirlFeasibleSet witnessMdp2 true (1 / 2) rMax) :
    cirlMarginObj witnessMdp2 true (1 / 2) r = 0 := by
  have h01 := witnessMdp2_eq_of_mem_cirlFeasibleSet hr
  rw [witnessMdp2_cirlMarginObj, h01]
  ring

/-- The constrained critical threshold `cirlConstrainedLambdaMax witnessMdp2 true (1 / 2) 1`
equals `0`. -/
theorem witnessMdp2_cirlConstrainedLambdaMax :
    cirlConstrainedLambdaMax witnessMdp2 true (1 / 2) 1 = 0 := by
  refine le_antisymm ?_ (cirlConstrainedLambdaMax_nonneg witnessMdp2 true (1 / 2) 1)
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun r hr ↦ ?_⟩
  rw [cirlObj_zero]
  change 0 ≤ cirlObj witnessMdp2 true (1 / 2) 0 r
  rw [cirlObj_def, witnessMdp2_cirlMarginObj_eq_zero_of_mem hr, zero_mul, add_zero]

/-- The unconstrained subdifferential `cirlMarginSubdiffAtZero witnessMdp2 true (1 / 2)` is the
singleton `{![-2 / 3, 2 / 3]}`. -/
theorem witnessMdp2_mem_cirlMarginSubdiffAtZero_iff {z : Fin 2 → ℝ} :
    z ∈ cirlMarginSubdiffAtZero witnessMdp2 true (1 / 2) ↔ z = ![-2 / 3, 2 / 3] := by
  rw [mem_cirlMarginSubdiffAtZero_iff]
  simp only [Fin.sum_univ_two, witnessMdp2_cirlMarginObj]
  constructor
  · intro h
    have h0pos := h ![1, 0]
    have h0neg := h ![-1, 0]
    have h1pos := h ![0, 1]
    have h1neg := h ![0, -1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0pos h0neg h1pos h1neg
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> linarith
  · rintro rfl r
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- The unconstrained critical threshold `cirlLambdaMax witnessMdp2 true (1 / 2)`
equals `2 / 3`. -/
theorem witnessMdp2_cirlLambdaMax :
    cirlLambdaMax witnessMdp2 true (1 / 2) = 2 / 3 := by
  have himg : (norm '' cirlMarginSubdiffAtZero witnessMdp2 true (1 / 2)) =
      {‖(![-2 / 3, 2 / 3] : Fin 2 → ℝ)‖} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff,
      witnessMdp2_mem_cirlMarginSubdiffAtZero_iff, exists_eq_left, eq_comm]
  rw [cirlLambdaMax_def, himg, csInf_singleton]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  · exact (norm_le_pi_norm (![-2 / 3, 2 / 3] : Fin 2 → ℝ) 0).trans' (by norm_num)

/-- Strict separation `cirlConstrainedLambdaMax < cirlLambdaMax` (`0 < 2 / 3`)
on `witnessMdp2`. -/
theorem witnessMdp2_cirlConstrainedLambdaMax_lt_cirlLambdaMax :
    cirlConstrainedLambdaMax witnessMdp2 true (1 / 2) 1 <
      cirlLambdaMax witnessMdp2 true (1 / 2) := by
  rw [witnessMdp2_cirlConstrainedLambdaMax, witnessMdp2_cirlLambdaMax]
  norm_num

end ConstrainedSeparationWitness

/-! ### 5. Deterministic subgoal submatrix & zero-row invertibility witness
(`main.tex` lines 205–209) -/

section DeterministicSubgoalWitness

/-- Deterministic three-state MDP where `true` jumps from every state directly to state `2`,
while `false` keeps every state fixed. -/
@[expose] def witnessMdp3 : Bool → Matrix (Fin 3) (Fin 3) ℝ
  | true => !![0, 0, 1; 0, 0, 1; 0, 0, 1]
  | false => !![1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- Evaluation of `witnessMdp3` on `true`. -/
@[simp]
theorem witnessMdp3_true : witnessMdp3 true = !![0, 0, 1; 0, 0, 1; 0, 0, 1] := by rfl

/-- Evaluation of `witnessMdp3` on `false`. -/
@[simp]
theorem witnessMdp3_false : witnessMdp3 false = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by rfl

/-- Both transition matrices of `witnessMdp3` are row-stochastic. -/
theorem witnessMdp3_mem_rowStochastic (a : Bool) :
    witnessMdp3 a ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  cases a <;>
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;>
    (try fin_cases j) <;>
    norm_num [Fin.sum_univ_three]

/-- Demonstration trajectory `[(0, true), (1, true)]` visiting `{0, 1}` in `Fin 3`. -/
@[expose] def witnessTraj3 : List (Fin 3 × Bool) := [(0, true), (1, true)]

/-- Definitional formula for `witnessTraj3`. -/
theorem witnessTraj3_def : witnessTraj3 = [(0, true), (1, true)] := by rfl

/-- Visited-state subset `U = {0, 1}` of `witnessTraj3`. -/
@[expose] def witnessSubgoal3 : Finset (Fin 3) := visitedStates witnessTraj3

/-- Explicit enumeration `witnessSubgoal3 = {0, 1}`. -/
theorem witnessSubgoal3_eq : witnessSubgoal3 = {0, 1} := by
  decide

/-- Every entry of `subgoalSubmatrix witnessMdp3 witnessSubgoal3 true` is zero (`main.tex`
line 208). -/
theorem witnessMdp3_subgoalSubmatrix_true_eq_zero :
    subgoalSubmatrix witnessMdp3 witnessSubgoal3 true = 0 := by
  ext i j
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rw [witnessSubgoal3_eq] at hi hj
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

/-- The unrenormalized submatrix `subgoalSubmatrix witnessMdp3 witnessSubgoal3 true` fails to be
row-stochastic (`main.tex` line 204). -/
theorem witnessMdp3_subgoalSubmatrix_true_not_mem_rowStochastic :
    subgoalSubmatrix witnessMdp3 witnessSubgoal3 true ∉
      Matrix.rowStochastic ℝ witnessSubgoal3 := by
  rw [witnessMdp3_subgoalSubmatrix_true_eq_zero, Matrix.mem_rowStochastic_iff_sum]
  rintro ⟨_, hsum⟩
  have h0 := hsum ⟨0, by rw [witnessSubgoal3_eq]; decide⟩
  simp at h0

/-- The unrenormalized resolvent `I - (1 / 2) • subgoalSubmatrix witnessMdp3 witnessSubgoal3 true`
equals the identity matrix `1`. -/
theorem witnessMdp3_one_sub_smul_subgoalSubmatrix_eq_one :
    (1 : Matrix witnessSubgoal3 witnessSubgoal3 ℝ) -
      (1 / 2 : ℝ) • subgoalSubmatrix witnessMdp3 witnessSubgoal3 true = 1 := by
  rw [witnessMdp3_subgoalSubmatrix_true_eq_zero, smul_zero, sub_zero]

/-- `I - (1 / 2) • subgoalSubmatrix witnessMdp3 witnessSubgoal3 true` is invertible (`IsUnit`),
concretely illustrating `isUnit_one_sub_smul_subgoalSubmatrix` and why `main.tex` line 205
cannot produce a singular resolvent under `|γ| < 1`. -/
theorem witnessMdp3_isUnit_one_sub_smul_subgoalSubmatrix :
    IsUnit ((1 : Matrix witnessSubgoal3 witnessSubgoal3 ℝ) -
      (1 / 2 : ℝ) • subgoalSubmatrix witnessMdp3 witnessSubgoal3 true) :=
  isUnit_one_sub_smul_subgoalSubmatrix (witnessMdp3_mem_rowStochastic true) witnessSubgoal3
    (by norm_num)

/-- Barrier renormalization `subgoalNormalizedP witnessMdp3 witnessSubgoal3 true` replaces the
zero rows of `subgoalSubmatrix` with self-loops, yielding the identity matrix `1` (`main.tex`
lines 208–209). -/
theorem witnessMdp3_subgoalNormalizedP_true_eq_one :
    subgoalNormalizedP witnessMdp3 witnessSubgoal3 true = 1 := by
  ext i j
  rw [subgoalNormalizedP_def, witnessMdp3_subgoalSubmatrix_true_eq_zero,
    renormalizeRowStochastic_apply]
  simp [Matrix.one_apply]

/-- Both barrier-renormalized subgoal transition matrices `subgoalNormalizedP witnessMdp3
witnessSubgoal3 a` are row-stochastic. -/
theorem witnessMdp3_subgoalNormalizedP_mem_rowStochastic (a : Bool) :
    subgoalNormalizedP witnessMdp3 witnessSubgoal3 a ∈
      Matrix.rowStochastic ℝ witnessSubgoal3 :=
  subgoalNormalizedP_mem_rowStochastic (witnessMdp3_mem_rowStochastic a) witnessSubgoal3

end DeterministicSubgoalWitness

end Papers.arxiv_2501_15957
