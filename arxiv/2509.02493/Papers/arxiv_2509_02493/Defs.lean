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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.GameTheory.BayesianPersuasion
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Basic

/-!
# Matrix-Game Incentive Design Definitions

Shared canonical definitions for matrix-game feedback Stackelberg incentive design under complete
information (`G₁`), Bayesian asymmetric information (`G₂`), agent-chosen Bayesian persuasion
(`G₃`), and principal-chosen costly information acquisition (`G₄`), following Velicheti, Bose, and
Başar, *Harnessing Information in Incentive Design* (`arXiv:2509.02493v1`).

## Main declarations

* `MatrixGame`: finite-action, state-dependent principal-agent cost matrices
  `(C_P : Θ → Matrix U V ℝ)` and `(C_A : Θ → Matrix U V ℝ)` with nonempty action and state spaces.
* `expectedMatrixCost`: expected bilinear matrix cost under a mixed policy `γ : V → StdSimplex`.
* `feasibleG1`, `optCostPG1`, `optCostAG1`: full-information feedback Stackelberg linear-program
  feasible sets, principal equilibrium value, and optimistic agent equilibrium value.
* `feasibleG2`, `bayesFeasibleG2`, `optCostPG2`, `optCostAG2`, `optCostPG2Fun`, `optCostAG2Fun`:
  Bayesian feedback Stackelberg feasible polytopes, sender-preferred optimal costs, and belief maps.
* `RecSignal`, `toMatrixVec`, `recProb`, `isRecLPFeasible`, `recLPObj`, `optCostAG3RecLP`,
  `optCostAG3`: action-recommendation linear program (`prog: g3_agent`) and sender persuasion
  cost `J_{A,3}^*`.
* `binaryEntropy`, `refPriorUniform`, `channelCost`, `weightedRefEntropy`, `unweightedRefEntropy`,
  `optCostPG4`: base-2 Shannon entropy, reference-prior channel cost, Alonso–Câmara transformed
  entropy functional, and principal costly-monitoring equilibrium cost `J_{P,4}^*`.

## Source correspondence

* `\label{Sec: MatrixGames}`, `\label{Subsec: g1_g2_matrix}`
  (`arxivCDC.tex`, lines 374–416, 464–503): `MatrixGame`,
  `expectedMatrixCost`, `feasibleG1`, `optCostPG1`, `optCostAG1`, `feasibleG2`, `bayesFeasibleG2`,
  `optCostPG2`, `optCostAG2`.
* `\label{Subsec: g3_g4_matrix}`, `\label{prog: g3_agent}` (lines 515–604):
  `optCostPG2Fun`, `optCostAG2Fun`, `optCostAG3`, `toMatrixVec`, `RecSignal`, `recProb`,
  `isRecLPFeasible`, `recLPObj`, `optCostAG3RecLP`.
* `\label{eq: g4_agent_min}` (lines 740–764): `binaryEntropy`, `refPriorUniform`, `channelCost`,
  `weightedRefEntropy`, `unweightedRefEntropy`, `optCostPG4`. Both `weightedRefEntropy` (including
  the Alonso–Câmara likelihood-ratio weight `GameTheory.priorRatioWeight`) and
  `unweightedRefEntropy` (matching the unweighted formula at line 759) are defined here so
  `MatrixGames.lean` and `MatrixExamples.lean` can compare the two; see `README.md`
  (`## Formalization Notes`) for details.
-/

public section

open Filter Set
open scoped BigOperators

namespace Papers.arxiv_2509_02493

/-! ### Core Matrix-Game Structures and Expected Matrix Costs -/

/-- A finite principal-agent matrix game parameterized by a finite state space `Θ`, principal
action set `U`, agent action set `V`, and state-dependent cost matrices `C_P` and `C_A`. -/
structure MatrixGame (U V Θ : Type*) where
  /-- Principal's cost matrix `[C_P(θ)]_{i,j}` for each state `θ`. -/
  costP : Θ → Matrix U V ℝ
  /-- Agent's cost matrix `[C_A(θ)]_{i,j}` for each state `θ`. -/
  costA : Θ → Matrix U V ℝ

/-- Definitional extensionality for `MatrixGame`. -/
@[ext]
theorem MatrixGame.ext {U V Θ : Type*} {G₁ G₂ : MatrixGame U V Θ}
    (hP : G₁.costP = G₂.costP) (hA : G₁.costA = G₂.costA) : G₁ = G₂ := by
  cases G₁; cases G₂; cases hP; cases hA; rfl

/-- Expected cost `(γ v)ᵀ M e_v = ∑ u, (γ v).weights u * M u v` under mixed strategy `γ v`. -/
def expectedMatrixCost {U V : Type*} [Fintype U] (M : Matrix U V ℝ)
    (q : Convexity.StdSimplex ℝ U) (v : V) : ℝ :=
  ∑ u : U, q.weights u * M u v

/-- Definitional equality for `expectedMatrixCost`. -/
theorem expectedMatrixCost_def {U V : Type*} [Fintype U] (M : Matrix U V ℝ)
    (q : Convexity.StdSimplex ℝ U) (v : V) :
    expectedMatrixCost M q v = ∑ u : U, q.weights u * M u v := by rfl

/-- Evaluation lemma for `expectedMatrixCost`. -/
@[simp] theorem expectedMatrixCost_apply {U V : Type*} [Fintype U] (M : Matrix U V ℝ)
    (q : Convexity.StdSimplex ℝ U) (v : V) :
    expectedMatrixCost M q v = ∑ u : U, q.weights u * M u v := by rfl

/-- Continuity of `q ↦ expectedMatrixCost M q v` on `Convexity.StdSimplex ℝ U`. -/
@[fun_prop]
theorem continuous_expectedMatrixCost {U V : Type*} [Fintype U] (M : Matrix U V ℝ) (v : V) :
    Continuous (fun q : Convexity.StdSimplex ℝ U ↦ expectedMatrixCost M q v) := by
  have heq : (fun q : Convexity.StdSimplex ℝ U ↦ expectedMatrixCost M q v) =
      fun q ↦ ∑ u : U, q.weights u * M u v :=
    funext fun q ↦ expectedMatrixCost_apply M q v
  rw [heq]; fun_prop

/-- Continuity of `γ ↦ expectedMatrixCost M (γ v) v` on `V → Convexity.StdSimplex ℝ U`. -/
@[fun_prop]
theorem continuous_policy_expectedMatrixCost {U V : Type*} [Fintype U] (M : Matrix U V ℝ)
    (v : V) :
    Continuous (fun γ : V → Convexity.StdSimplex ℝ U ↦ expectedMatrixCost M (γ v) v) :=
  (continuous_expectedMatrixCost M v).comp (_root_.continuous_apply v)

/-! ### Game `G₁`: Complete-Information Feedback Stackelberg Game -/

/-- Set of feedback policies `γ : V → Convexity.StdSimplex ℝ U` inducing agent best response `v`
in state `θ`. -/
def feasibleG1 {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (θ : Θ) (v : V) :
    Set (V → Convexity.StdSimplex ℝ U) :=
  {γ | ∀ l : V, expectedMatrixCost (G.costA θ) (γ v) v ≤
    expectedMatrixCost (G.costA θ) (γ l) l}

/-- Definitional equality for `feasibleG1`. -/
theorem feasibleG1_def {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (θ : Θ) (v : V) :
    feasibleG1 G θ v = {γ | ∀ l : V, expectedMatrixCost (G.costA θ) (γ v) v ≤
      expectedMatrixCost (G.costA θ) (γ l) l} := by rfl

/-- Membership characterization for `feasibleG1`. -/
@[simp] theorem mem_feasibleG1_iff {U V Θ : Type*} [Fintype U] {G : MatrixGame U V Θ} {θ : Θ}
    {v : V} {γ : V → Convexity.StdSimplex ℝ U} :
    γ ∈ feasibleG1 G θ v ↔ ∀ l : V, expectedMatrixCost (G.costA θ) (γ v) v ≤
      expectedMatrixCost (G.costA θ) (γ l) l := by rfl

/-- Optimal statewise Principal cost `J_{P,1}^\star(θ)` in `G₁`. -/
noncomputable def optCostPG1State {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (θ : Θ) :
    ℝ :=
  sInf {c : ℝ | ∃ (v : V) (γ : V → Convexity.StdSimplex ℝ U),
    γ ∈ feasibleG1 G θ v ∧ c = expectedMatrixCost (G.costP θ) (γ v) v}

/-- Definitional equality for `optCostPG1State`. -/
theorem optCostPG1State_def {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (θ : Θ) :
    optCostPG1State G θ = sInf {c : ℝ | ∃ (v : V) (γ : V → Convexity.StdSimplex ℝ U),
      γ ∈ feasibleG1 G θ v ∧ c = expectedMatrixCost (G.costP θ) (γ v) v} := by rfl

/-- Expected Principal equilibrium cost `J_{P,1}^\star(μ₀) = ∑ θ, μ₀(θ) J_{P,1}^\star(θ)` in
`G₁`. -/
noncomputable def optCostPG1 {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) : ℝ :=
  ∑ θ : Θ, μ₀.weights θ * optCostPG1State G θ

/-- Definitional equality for `optCostPG1`. -/
theorem optCostPG1_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostPG1 G μ₀ = ∑ θ : Θ, μ₀.weights θ * optCostPG1State G θ := by rfl

/-- Evaluation lemma for `optCostPG1`. -/
@[simp] theorem optCostPG1_apply {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostPG1 G μ₀ = ∑ θ : Θ, μ₀.weights θ * optCostPG1State G θ := by rfl

/-- Statewise optimistic Agent equilibrium cost `J_{A,1}^\star(θ)` when Principal breaks ties in
favor of the Agent among `G₁`-optimal policies. -/
noncomputable def optCostAG1State {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (θ : Θ) :
    ℝ :=
  sInf {a : ℝ | ∃ (v : V) (γ : V → Convexity.StdSimplex ℝ U),
    γ ∈ feasibleG1 G θ v ∧ expectedMatrixCost (G.costP θ) (γ v) v = optCostPG1State G θ ∧
      a = expectedMatrixCost (G.costA θ) (γ v) v}

/-- Definitional equality for `optCostAG1State`. -/
theorem optCostAG1State_def {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (θ : Θ) :
    optCostAG1State G θ = sInf {a : ℝ | ∃ (v : V) (γ : V → Convexity.StdSimplex ℝ U),
      γ ∈ feasibleG1 G θ v ∧ expectedMatrixCost (G.costP θ) (γ v) v = optCostPG1State G θ ∧
        a = expectedMatrixCost (G.costA θ) (γ v) v} := by rfl

/-- Expected optimistic Agent equilibrium cost `J_{A,1}^\star(μ₀)` in `G₁`. -/
noncomputable def optCostAG1 {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) : ℝ :=
  ∑ θ : Θ, μ₀.weights θ * optCostAG1State G θ

/-- Definitional equality for `optCostAG1`. -/
theorem optCostAG1_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostAG1 G μ₀ = ∑ θ : Θ, μ₀.weights θ * optCostAG1State G θ := by rfl

/-- Evaluation lemma for `optCostAG1`. -/
@[simp] theorem optCostAG1_apply {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostAG1 G μ₀ = ∑ θ : Θ, μ₀.weights θ * optCostAG1State G θ := by rfl

/-! ### Game `G₂`: Bayesian Feedback Stackelberg Game -/

/-- Polytope `Ξ_σ` of belief-independent policies `γ : V → Convexity.StdSimplex ℝ U` inducing agent
response profile `σ : Θ → V`. -/
def feasibleG2 {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (σ : Θ → V) :
    Set (V → Convexity.StdSimplex ℝ U) :=
  {γ | ∀ θ : Θ, γ ∈ feasibleG1 G θ (σ θ)}

/-- Definitional equality for `feasibleG2`. -/
theorem feasibleG2_def {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (σ : Θ → V) :
    feasibleG2 G σ = {γ | ∀ θ : Θ, γ ∈ feasibleG1 G θ (σ θ)} := by rfl

/-- Membership characterization for `feasibleG2`. -/
@[simp] theorem mem_feasibleG2_iff {U V Θ : Type*} [Fintype U] {G : MatrixGame U V Θ} {σ : Θ → V}
    {γ : V → Convexity.StdSimplex ℝ U} :
    γ ∈ feasibleG2 G σ ↔ ∀ θ : Θ, ∀ l : V, expectedMatrixCost (G.costA θ) (γ (σ θ)) (σ θ) ≤
      expectedMatrixCost (G.costA θ) (γ l) l := by rfl

/-- Set of feasible pairs `(σ, γ)` of state-contingent agent responses and incentive policies in
`G₂`. -/
def bayesFeasibleG2 {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) :
    Set ((Θ → V) × (V → Convexity.StdSimplex ℝ U)) :=
  {p | p.2 ∈ feasibleG2 G p.1}

/-- Definitional equality for `bayesFeasibleG2`. -/
theorem bayesFeasibleG2_def {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) :
    bayesFeasibleG2 G = {p | p.2 ∈ feasibleG2 G p.1} := by rfl

/-- Membership characterization for `bayesFeasibleG2`. -/
@[simp] theorem mem_bayesFeasibleG2_iff {U V Θ : Type*} [Fintype U] {G : MatrixGame U V Θ}
    {σ : Θ → V} {γ : V → Convexity.StdSimplex ℝ U} :
    (σ, γ) ∈ bayesFeasibleG2 G ↔ γ ∈ feasibleG2 G σ := by rfl

/-- Expected Principal cost for policy `γ` and agent response profile `σ` at belief `x : Θ → ℝ`.
-/
def policyCostP {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ) (x : Θ → ℝ)
    (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U) : ℝ :=
  ∑ θ : Θ, x θ * expectedMatrixCost (G.costP θ) (γ (σ θ)) (σ θ)

/-- Definitional equality for `policyCostP`. -/
theorem policyCostP_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ) (x : Θ → ℝ)
    (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U) :
    policyCostP G x σ γ = ∑ θ : Θ, x θ * expectedMatrixCost (G.costP θ) (γ (σ θ)) (σ θ) := by rfl

/-- Evaluation lemma for `policyCostP`. -/
@[simp] theorem policyCostP_apply {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (x : Θ → ℝ) (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U) :
    policyCostP G x σ γ = ∑ θ : Θ, x θ * expectedMatrixCost (G.costP θ) (γ (σ θ)) (σ θ) := by rfl

/-- Expected Agent cost for policy `γ` and agent response profile `σ` at belief `x : Θ → ℝ`. -/
def policyCostA {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ) (x : Θ → ℝ)
    (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U) : ℝ :=
  ∑ θ : Θ, x θ * expectedMatrixCost (G.costA θ) (γ (σ θ)) (σ θ)

/-- Definitional equality for `policyCostA`. -/
theorem policyCostA_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ) (x : Θ → ℝ)
    (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U) :
    policyCostA G x σ γ = ∑ θ : Θ, x θ * expectedMatrixCost (G.costA θ) (γ (σ θ)) (σ θ) := by rfl

/-- Evaluation lemma for `policyCostA`. -/
@[simp] theorem policyCostA_apply {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (x : Θ → ℝ) (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U) :
    policyCostA G x σ γ = ∑ θ : Θ, x θ * expectedMatrixCost (G.costA θ) (γ (σ θ)) (σ θ) := by rfl

/-- Optimal Principal equilibrium cost `J_{P,2}^\star(x)` in `G₂` at belief `x : Θ → ℝ`. -/
noncomputable def optCostPG2Fun {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (x : Θ → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U),
    (σ, γ) ∈ bayesFeasibleG2 G ∧ c = policyCostP G x σ γ}

/-- Definitional equality for `optCostPG2Fun`. -/
theorem optCostPG2Fun_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (x : Θ → ℝ) :
    optCostPG2Fun G x = sInf {c : ℝ | ∃ (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U),
      (σ, γ) ∈ bayesFeasibleG2 G ∧ c = policyCostP G x σ γ} := by rfl

/-- Optimal Principal equilibrium cost `J_{P,2}^\star(μ)` in `G₂` on `Convexity.StdSimplex ℝ Θ`.
-/
noncomputable def optCostPG2 {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ : Convexity.StdSimplex ℝ Θ) : ℝ :=
  optCostPG2Fun G μ.weights

/-- Definitional equality for `optCostPG2`. -/
theorem optCostPG2_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ : Convexity.StdSimplex ℝ Θ) :
    optCostPG2 G μ = optCostPG2Fun G μ.weights := by rfl

/-- Evaluation lemma for `optCostPG2`. -/
@[simp] theorem optCostPG2_apply {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ : Convexity.StdSimplex ℝ Θ) :
    optCostPG2 G μ = optCostPG2Fun G μ.weights := by rfl

/-- Optimistic Agent equilibrium cost `J_{A,2}^\star(x)` in `G₂` at belief `x : Θ → ℝ`,
breaking Principal indifferences in favor of the Agent. -/
noncomputable def optCostAG2Fun {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (x : Θ → ℝ) : ℝ :=
  sInf {a : ℝ | ∃ (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U),
    (σ, γ) ∈ bayesFeasibleG2 G ∧ policyCostP G x σ γ = optCostPG2Fun G x ∧
      a = policyCostA G x σ γ}

/-- Definitional equality for `optCostAG2Fun`. -/
theorem optCostAG2Fun_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (x : Θ → ℝ) :
    optCostAG2Fun G x = sInf {a : ℝ | ∃ (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U),
      (σ, γ) ∈ bayesFeasibleG2 G ∧ policyCostP G x σ γ = optCostPG2Fun G x ∧
        a = policyCostA G x σ γ} := by rfl

/-- Optimistic Agent equilibrium cost `J_{A,2}^\star(μ)` in `G₂` on
`Convexity.StdSimplex ℝ Θ`. -/
noncomputable def optCostAG2 {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ : Convexity.StdSimplex ℝ Θ) : ℝ :=
  optCostAG2Fun G μ.weights

/-- Definitional equality for `optCostAG2`. -/
theorem optCostAG2_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ : Convexity.StdSimplex ℝ Θ) :
    optCostAG2 G μ = optCostAG2Fun G μ.weights := by rfl

/-- Evaluation lemma for `optCostAG2`. -/
@[simp] theorem optCostAG2_apply {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ : Convexity.StdSimplex ℝ Θ) :
    optCostAG2 G μ = optCostAG2Fun G μ.weights := by rfl

/-! ### Game `G₃`: Agent Persuasion and Action-Recommendation Linear Program -/

/-- Agent's optimal Bayesian persuasion cost `J_{A,3}^\star(μ₀)` over all nonempty finite signal
alphabets `Fin n`. -/
noncomputable def optCostAG3 {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) : ℝ :=
  sInf {v : ℝ | ∃ (n : ℕ) (_ : NeZero n) (π : Θ → Convexity.StdSimplex ℝ (Fin n)),
    v = GameTheory.expectedPosteriorVal μ₀ π (optCostAG2Fun G)}

/-- Definitional equality for `optCostAG3`. -/
theorem optCostAG3_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostAG3 G μ₀ = sInf {v : ℝ | ∃ (n : ℕ) (_ : NeZero n)
      (π : Θ → Convexity.StdSimplex ℝ (Fin n)),
      v = GameTheory.expectedPosteriorVal μ₀ π (optCostAG2Fun G)} := by rfl

/-- Euclidean matrix-vector representation `v u ↦ (γ v).weights u` of a feedback policy `γ`. -/
def toMatrixVec {U V : Type*} (γ : V → Convexity.StdSimplex ℝ U) (v : V) (u : U) : ℝ :=
  (γ v).weights u

/-- Definitional equality for `toMatrixVec`. -/
theorem toMatrixVec_def {U V : Type*} :
    (toMatrixVec : (V → Convexity.StdSimplex ℝ U) → V → U → ℝ) =
      fun γ v u ↦ (γ v).weights u := by
  rfl

/-- Evaluation lemma for `toMatrixVec`. -/
@[simp] theorem toMatrixVec_apply {U V : Type*} (γ : V → Convexity.StdSimplex ℝ U)
    (v : V) (u : U) :
    toMatrixVec γ v u = (γ v).weights u := by
  rfl

/-- Injectivity of `toMatrixVec`. -/
theorem toMatrixVec_injective {U V : Type*} :
    Function.Injective (toMatrixVec (U := U) (V := V)) := by
  intro γ₁ γ₂ h
  ext v u
  exact congrFun (congrFun h v) u

/-- Candidate action-recommendation signals `(σ, γ)` where `γ` is an extreme point of the polytope
`feasibleG2 G σ`. -/
@[ext]
structure RecSignal {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) where
  /-- State-contingent Agent response profile `σ : Θ → V`. -/
  resp : Θ → V
  /-- Principal incentive policy `γ : V → Convexity.StdSimplex ℝ U`. -/
  policy : V → Convexity.StdSimplex ℝ U
  /-- Witness that the vectorized policy is an extreme point of `feasibleG2 G resp`. -/
  isExtreme : toMatrixVec policy ∈ Set.extremePoints ℝ (toMatrixVec '' feasibleG2 G resp)

/-- Probability weight `π(s | θ)` assigned to recommendation signal `s` in state `θ`. -/
def recProb {U V Θ : Type*} [Fintype U] {G : MatrixGame U V Θ}
    (π : Θ → Convexity.StdSimplex ℝ (RecSignal G)) (θ : Θ) (s : RecSignal G) : ℝ :=
  (π θ).weights s

/-- Evaluation lemma for `recProb`. -/
@[simp] theorem recProb_apply {U V Θ : Type*} [Fintype U] {G : MatrixGame U V Θ}
    (π : Θ → Convexity.StdSimplex ℝ (RecSignal G)) (θ : Θ) (s : RecSignal G) :
    recProb π θ s = (π θ).weights s := by rfl

/-- Obedience (incentive-compatibility) linear-program constraints (`prog: g3_agent`) for the
Agent's action-recommendation mechanism `π : Θ → Convexity.StdSimplex ℝ (RecSignal G)`. -/
def isRecLPFeasible {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ (RecSignal G)) : Prop :=
  ∀ s s' : RecSignal G,
    ∑ θ : Θ, recProb π θ s * μ₀.weights θ *
        expectedMatrixCost (G.costP θ) (s.policy (s.resp θ)) (s.resp θ) ≤
      ∑ θ : Θ, recProb π θ s * μ₀.weights θ *
        expectedMatrixCost (G.costP θ) (s'.policy (s'.resp θ)) (s'.resp θ)

/-- Definitional equality for `isRecLPFeasible`. -/
theorem isRecLPFeasible_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ (RecSignal G)) :
    isRecLPFeasible G μ₀ π =
      (∀ s s' : RecSignal G,
        ∑ θ : Θ, recProb π θ s * μ₀.weights θ *
            expectedMatrixCost (G.costP θ) (s.policy (s.resp θ)) (s.resp θ) ≤
          ∑ θ : Θ, recProb π θ s * μ₀.weights θ *
            expectedMatrixCost (G.costP θ) (s'.policy (s'.resp θ)) (s'.resp θ)) := by rfl

/-- Linear objective of `prog: g3_agent` for recommendation mechanism `π`. -/
def recLPObj {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    [Fintype (RecSignal G)] (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ (RecSignal G)) : ℝ :=
  ∑ s : RecSignal G, ∑ θ : Θ,
    recProb π θ s * μ₀.weights θ *
      expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ)

/-- Definitional equality for `recLPObj`. -/
theorem recLPObj_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    [Fintype (RecSignal G)] (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ (RecSignal G)) :
    recLPObj G μ₀ π = ∑ s : RecSignal G, ∑ θ : Θ,
      recProb π θ s * μ₀.weights θ *
        expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ) := by rfl

/-- Evaluation lemma for `recLPObj`. -/
@[simp] theorem recLPObj_apply {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    [Fintype (RecSignal G)] (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ (RecSignal G)) :
    recLPObj G μ₀ π = ∑ s : RecSignal G, ∑ θ : Θ,
      recProb π θ s * μ₀.weights θ *
        expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ) := by rfl

/-- Optimal value of the action-recommendation linear program (`prog: g3_agent`). -/
noncomputable def optCostAG3RecLP {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    [Fintype (RecSignal G)] (μ₀ : Convexity.StdSimplex ℝ Θ) : ℝ :=
  sInf {v : ℝ | ∃ π : Θ → Convexity.StdSimplex ℝ (RecSignal G),
    isRecLPFeasible G μ₀ π ∧ v = recLPObj G μ₀ π}

/-- Definitional equality for `optCostAG3RecLP`. -/
theorem optCostAG3RecLP_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    [Fintype (RecSignal G)] (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostAG3RecLP G μ₀ = sInf {v : ℝ | ∃ π : Θ → Convexity.StdSimplex ℝ (RecSignal G),
      isRecLPFeasible G μ₀ π ∧ v = recLPObj G μ₀ π} := by rfl

/-! ### Game `G₄`: Binary Entropy, Reference-Prior Cost, and Costly Monitoring -/

/-- Base-2 Shannon entropy `H(μ) = (∑ θ, Real.negMulLog (μ θ)) / Real.log 2` in bits, normalized so
the uniform distribution on two states has entropy `1`. -/
noncomputable def binaryEntropy {Θ : Type*} [Fintype Θ] (μ : Θ → ℝ) : ℝ :=
  (∑ θ : Θ, Real.negMulLog (μ θ)) / Real.log 2

/-- Definitional equality for `binaryEntropy`. -/
theorem binaryEntropy_def {Θ : Type*} [Fintype Θ] :
    (binaryEntropy : (Θ → ℝ) → ℝ) = fun μ ↦ (∑ θ : Θ, Real.negMulLog (μ θ)) / Real.log 2 := by
  rfl

/-- Evaluation lemma for `binaryEntropy`. -/
@[simp] theorem binaryEntropy_apply {Θ : Type*} [Fintype Θ] (μ : Θ → ℝ) :
    binaryEntropy μ = (∑ θ : Θ, Real.negMulLog (μ θ)) / Real.log 2 := by rfl

/-- Continuity of `binaryEntropy`. -/
@[fun_prop]
theorem continuous_binaryEntropy {Θ : Type*} [Fintype Θ] :
    Continuous (binaryEntropy : (Θ → ℝ) → ℝ) := by
  have heq : (binaryEntropy : (Θ → ℝ) → ℝ) =
      fun μ ↦ (∑ θ : Θ, Real.negMulLog (μ θ)) / Real.log 2 := by
    ext μ; rfl
  rw [heq]; fun_prop

/-- Relation between `binaryEntropy` and `InformationTheory.pmfShannonEntropyReal`. -/
theorem binaryEntropy_eq_pmfShannonEntropyReal_div_log_two {Θ : Type*} [Fintype Θ]
    (μ : Convexity.StdSimplex ℝ Θ) (p : PMF Θ) (hp : ∀ θ, (p θ).toReal = μ.weights θ) :
    binaryEntropy μ.weights = InformationTheory.pmfShannonEntropyReal p / Real.log 2 := by
  simp only [binaryEntropy_apply, InformationTheory.pmfShannonEntropyReal_def, hp]

/-- Uniform reference prior `μ₀' := StdSimplex.barycenter` on `Θ`. -/
noncomputable def refPriorUniform (Θ : Type*) [Fintype Θ] [Nonempty Θ] :
    Convexity.StdSimplex ℝ Θ :=
  Convexity.StdSimplex.barycenter

/-- Evaluation lemma for `refPriorUniform`. -/
@[simp] theorem refPriorUniform_apply {Θ : Type*} [Fintype Θ] [Nonempty Θ] (θ : Θ) :
    (refPriorUniform Θ).weights θ = (Fintype.card Θ : ℝ)⁻¹ := by
  simp [refPriorUniform, Convexity.StdSimplex.weights_barycenter_apply]

/-- Binary uniform reference prior `refPriorUniform (Fin 2)` has entropy `1`. -/
theorem binaryEntropy_refPriorUniform_fin_two :
    binaryEntropy (refPriorUniform (Fin 2)).weights = 1 := by
  simp only [binaryEntropy_apply, Fin.sum_univ_two, refPriorUniform_apply, Fintype.card_fin]
  norm_num [Real.negMulLog]
  rw [one_div, Real.log_inv]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp; ring

/-- Mutual-information channel cost `H(μ₀') - E_{τ(μ₀', π)}[H(μ_s')]` under reference prior `μ₀'`.
-/
noncomputable def channelCost {Θ S : Type*} [Fintype Θ] [Fintype S]
    (μ₀' : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S) : ℝ :=
  binaryEntropy μ₀'.weights -
    GameTheory.expectedPosteriorVal μ₀' π (fun x ↦ binaryEntropy x)

/-- Definitional equality for `channelCost`. -/
theorem channelCost_def {Θ S : Type*} [Fintype Θ] [Fintype S]
    (μ₀' : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S) :
    channelCost μ₀' π =
      binaryEntropy μ₀'.weights - GameTheory.expectedPosteriorVal μ₀' π binaryEntropy := by rfl

/-- Likelihood-weighted transformed entropy `L(μ) * H(reweightPosterior μ₀ μ₀' μ)` appearing in
the sharp Alonso–Câmara Bayes-rule identity. -/
noncomputable def weightedRefEntropy {Θ : Type*} [Fintype Θ] (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ)
    (x : Θ → ℝ) : ℝ :=
  GameTheory.priorRatioWeight μ₀ μ₀' x *
    binaryEntropy (fun θ ↦ x θ * (μ₀'.weights θ / μ₀.weights θ) /
      GameTheory.priorRatioWeight μ₀ μ₀' x)

/-- Definitional equality for `weightedRefEntropy`. -/
theorem weightedRefEntropy_def {Θ : Type*} [Fintype Θ] (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ)
    (x : Θ → ℝ) :
    weightedRefEntropy μ₀ μ₀' x =
      GameTheory.priorRatioWeight μ₀ μ₀' x *
        binaryEntropy (fun θ ↦ x θ * (μ₀'.weights θ / μ₀.weights θ) /
          GameTheory.priorRatioWeight μ₀ μ₀' x) := by rfl

/-- Unweighted transformed entropy `H(μ_s')` omitting the likelihood-ratio Jacobian
`GameTheory.priorRatioWeight` (corresponding to `arxivCDC.tex`, line 759). -/
noncomputable def unweightedRefEntropy {Θ : Type*} [Fintype Θ] (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ)
    (x : Θ → ℝ) : ℝ :=
  binaryEntropy (fun θ ↦ x θ * (μ₀'.weights θ / μ₀.weights θ) /
    GameTheory.priorRatioWeight μ₀ μ₀' x)

/-- Definitional equality for `unweightedRefEntropy`. -/
theorem unweightedRefEntropy_def {Θ : Type*} [Fintype Θ] (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ)
    (x : Θ → ℝ) :
    unweightedRefEntropy μ₀ μ₀' x =
      binaryEntropy (fun θ ↦ x θ * (μ₀'.weights θ / μ₀.weights θ) /
        GameTheory.priorRatioWeight μ₀ μ₀' x) := by rfl

/-- Principal's costly monitoring equilibrium cost `J_{P,4}^\star(μ₀)` minimizing the expected
`G₂` game cost plus `κ * channelCost μ₀' π` over all finite signal spaces `Fin n`. -/
noncomputable def optCostPG4 {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (κ : ℝ) (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ) : ℝ :=
  sInf {v : ℝ | ∃ (n : ℕ) (_ : NeZero n) (π : Θ → Convexity.StdSimplex ℝ (Fin n)),
    v = GameTheory.expectedPosteriorVal μ₀ π (optCostPG2Fun G) + κ * channelCost μ₀' π}

/-- Definitional equality for `optCostPG4`. -/
theorem optCostPG4_def {U V Θ : Type*} [Fintype U] [Fintype Θ] (G : MatrixGame U V Θ)
    (κ : ℝ) (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ) :
    optCostPG4 G κ μ₀ μ₀' =
      sInf {v : ℝ | ∃ (n : ℕ) (_ : NeZero n) (π : Θ → Convexity.StdSimplex ℝ (Fin n)),
        v = GameTheory.expectedPosteriorVal μ₀ π (optCostPG2Fun G) + κ * channelCost μ₀' π} := by
  rfl

end Papers.arxiv_2509_02493
