module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Junca, Esteban Leiva,
   "Apprenticeship learning with prior beliefs using inverse optimization", arXiv:2505.21639
   (v2), https://arxiv.org/abs/2505.21639, DOI: https://doi.org/10.1007/s10994-026-07019-9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.CostLinearProgramming
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.SaddlePoint

/-!
# Core Definitions and Value Bounds for Inverse-Optimization Apprenticeship Learning

This module formalizes the foundational objects and problem formulations of Mauricio Junca and
Esteban Leiva, *"Apprenticeship learning with prior beliefs using inverse optimization"*
(`arXiv:2505.21639v2`), stated on canonical shared carriers
(`ProbabilityTheory.IsMDPTransitionKernel`, `ProbabilityTheory.IsStochasticMatrix`,
`ProbabilityTheory.IsProbDist`, `ProbabilityTheory.mdpPolicyValue`,
`ProbabilityTheory.mdpOptimalValue`, `EuclideanSpace`, `Matrix`, and `MeasureTheory.Measure`),
together with the normalized value-function bound (`lemma:boundValueFunction`).

## Main declarations

* `Papers.«arxiv-2505.21639».normValueFun`, `optNormValueFun`, `expectedDiscountedCost`,
  `optExpectedDiscountedCost`, `IsOptimalPolicy`: normalized value functions and the reinforcement
  learning objective (`eq:RLgoal`).
* `Papers.«arxiv-2505.21639».occupancyMeasure`, `mdpSourceMatrix`, `mdpTransMatrix`,
  `mdpFlowMatrix`, `mdpNormFlowMatrix`, `occupancyPolyhedron`, `inducedPolicy`: normalized
  state-action occupancy measures, flow matrices, polyhedron $\mathcal{F}$, and induced stationary
  Markov policy.
* `Papers.«arxiv-2505.21639».IsMdpPrimalOptimal`, `IsMdpDualFeasible`, `IsMdpDualOptimal`:
  primal and dual MDP linear programs (`eq:MDP-P`, `eq:MDP-D`).
* `Papers.«arxiv-2505.21639».lfdBetaStar`, `IsApprenticePolicy`, `convexHullCostClass`,
  `fopOptSet`, `invFeasibleSet`, `IsInvOptOptimal`, `mdpInvFeasibleSet`, `IsIRLIOFeasible`,
  `IsIRLIOOptimal`, `dualALObj`, `dualALFeasibleSet`, `dualALArgmax`, `IsIRLIOProjOptimal`,
  `ioALObj`, `IsIOALFeasible`, `IsIOALOptimal`: apprenticeship learning, general inverse
  optimization, and regularized inverse-optimization formulations (`eq:lfd`, `eq:FOP`,
  `eq:INVOPT`, `eq:IO-IRL`, `eq:dualAL`, `eq:IRL-IOproj`, `eq:IO-AL`).
* `Papers.«arxiv-2505.21639».rlfdLagrangian`, `rlfdGap`, `IsEpsApproxRLfDSolution`,
  `IsExpectedEpsApproxRLfDSolution`, `IsBoundedEstimator`, `simplexLocalNormSq`,
  `simplexLocalNorm`, `IsSimplexBoundedEstimator`: regularized min-max Lagrangian (`eq:newproblem`),
  $\epsilon$-approximate solution definition, and bounded gradient estimator definitions
  (`def:bounded_estimator`).
* `Papers.«arxiv-2505.21639».linfBox`, `euclidSimplex`, `uniformEuclidSimplex`,
  `IsLinfL1ConvexConcaveProblem`, `minmaxSaddleOp`, `minmaxPointwiseGap`, `minmaxGap`:
  $\ell_\infty$-$\ell_1$ convex-concave min-max problem (`eq:convconc`) and duality gap.
* `Papers.«arxiv-2505.21639».abs_normValueFun_le_norm`, `norm_normValueFun_le`,
  `normValueFun_le_one`: normalized value-function bounds (`lemma:boundValueFunction`).

## Source correspondence

* `main.tex` lines 125–201: infinite-horizon MDPs (`eq:RLgoal`, `eq:MDP-P`, `eq:MDP-D`), LfD/AL
  (`eq:lfd`), and forward/inverse optimization (`eq:FOP`, `eq:INVOPT`).
* `main.tex` lines 212–370: inverse-optimization IRL (`eq:IO-IRL`, `eq:dualAL`, `eq:IRL-IOproj`,
  `eq:IO-AL`) and min-max reformulation (`eq:newproblem`).
* `main.tex` lines 374–398: $\epsilon$-approximate solution definition and bounded estimator
  definition (`def:bounded_estimator`).
* `main.tex` lines 745–756: normalized value-function bound (`lemma:boundValueFunction`).
* `main.tex` lines 829–837: $\ell_\infty$-$\ell_1$ convex-concave min-max problem (`eq:convconc`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_21639

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

section MDPDefs

variable {S A : Type*}

/-- Normalized state value function
$V^\pi_c(s) = (1-\gamma)\mathbb{E}^\pi_s[\sum_{t=0}^\infty \gamma^t c(s_t,a_t)]$ of a stationary
Markov policy $\pi$ under stage cost $c : S \times A \to \mathbb{R}$. -/
def normValueFun [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (c : S × A → ℝ)
    (π : Matrix S A ℝ) : S → ℝ :=
  (1 - γ) • mdpPolicyValue P (Function.curry c) γ π

theorem normValueFun_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (c : S × A → ℝ)
    (π : Matrix S A ℝ) :
    normValueFun P γ c π = (1 - γ) • mdpPolicyValue P (Function.curry c) γ π := by rfl

@[simp]
theorem normValueFun_apply [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (c : S × A → ℝ)
    (π : Matrix S A ℝ) (s : S) :
    normValueFun P γ c π s = (1 - γ) * mdpPolicyValue P (Function.curry c) γ π s := by rfl

/-- Optimal normalized value function $V^*_c = (1-\gamma) V^*_{\mathrm{unnorm}, c}$ for an
infinite-horizon discounted MDP (`eq:RLgoal`). -/
def optNormValueFun [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (γ : ℝ)
    (c : S × A → ℝ) : S → ℝ :=
  (1 - γ) • mdpOptimalValue P (Function.curry c) γ

theorem optNormValueFun_def [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (γ : ℝ)
    (c : S × A → ℝ) :
    optNormValueFun P γ c = (1 - γ) • mdpOptimalValue P (Function.curry c) γ := by rfl

@[simp]
theorem optNormValueFun_apply [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (γ : ℝ)
    (c : S × A → ℝ) (s : S) :
    optNormValueFun P γ c s = (1 - γ) * mdpOptimalValue P (Function.curry c) γ s := by rfl

/-- Total expected normalized discounted cost $\rho_c(\pi) = \langle \nu_0, V^\pi_c \rangle$
under initial state distribution $\nu_0$ (`eq:RLgoal`). -/
def expectedDiscountedCost [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ)
    (c : S × A → ℝ) (π : Matrix S A ℝ) : ℝ :=
  ν₀ ⬝ᵥ normValueFun P γ c π

theorem expectedDiscountedCost_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) (c : S × A → ℝ) (π : Matrix S A ℝ) :
    expectedDiscountedCost P ν₀ γ c π = ν₀ ⬝ᵥ normValueFun P γ c π := by rfl

@[simp]
theorem expectedDiscountedCost_eq_sum [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) (c : S × A → ℝ) (π : Matrix S A ℝ) :
    expectedDiscountedCost P ν₀ γ c π = ∑ s, ν₀ s * normValueFun P γ c π s := by rfl

/-- Optimal expected normalized discounted cost $\rho^*_c = \inf_{\pi \in \Pi_0} \rho_c(\pi)$
(`eq:RLgoal`). -/
def optExpectedDiscountedCost [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) (c : S × A → ℝ) : ℝ :=
  sInf (expectedDiscountedCost P ν₀ γ c '' {π : Matrix S A ℝ | IsStochasticMatrix π})

theorem optExpectedDiscountedCost_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) (c : S × A → ℝ) :
    optExpectedDiscountedCost P ν₀ γ c =
      sInf (expectedDiscountedCost P ν₀ γ c '' {π : Matrix S A ℝ | IsStochasticMatrix π}) := by rfl

/-- Optimality of a stationary Markov policy $\pi \in \Pi_0$ for $\mathrm{RL}_c$ (`eq:RLgoal`). -/
def IsOptimalPolicy [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ)
    (c : S × A → ℝ) (π : Matrix S A ℝ) : Prop :=
  IsStochasticMatrix π ∧
    ∀ π' : Matrix S A ℝ, IsStochasticMatrix π' →
      expectedDiscountedCost P ν₀ γ c π ≤ expectedDiscountedCost P ν₀ γ c π'

theorem isOptimalPolicy_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ)
    (c : S × A → ℝ) (π : Matrix S A ℝ) :
    IsOptimalPolicy P ν₀ γ c π =
      (IsStochasticMatrix π ∧
        ∀ π' : Matrix S A ℝ, IsStochasticMatrix π' →
          expectedDiscountedCost P ν₀ γ c π ≤ expectedDiscountedCost P ν₀ γ c π') := by rfl

@[simp]
theorem isOptimalPolicy_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ}
    {c : S × A → ℝ} {π : Matrix S A ℝ} :
    IsOptimalPolicy P ν₀ γ c π ↔
      IsStochasticMatrix π ∧
        ∀ π' : Matrix S A ℝ, IsStochasticMatrix π' →
          expectedDiscountedCost P ν₀ γ c π ≤ expectedDiscountedCost P ν₀ γ c π' := by rfl

/-- Normalized state-action occupancy measure
$\mu_\pi(s,a) = (1-\gamma)\sum_{t=0}^\infty \gamma^t \mathbb{P}^\pi_{\nu_0}[s_t = s, a_t = a]$
of a stationary Markov policy $\pi$ from initial distribution $\nu_0$. -/
def occupancyMeasure [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) (π : Matrix S A ℝ) : S × A → ℝ :=
  fun sa ↦ (1 - γ) * ∑' t : ℕ,
    γ ^ t * ((((mdpPolicyTransitionMatrix P π)ᵀ ^ t) *ᵥ ν₀) sa.1 * π sa.1 sa.2)

theorem occupancyMeasure_def [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (ν₀ : S → ℝ) (γ : ℝ) (π : Matrix S A ℝ) :
    occupancyMeasure P ν₀ γ π = fun sa ↦ (1 - γ) * ∑' t : ℕ,
      γ ^ t * ((((mdpPolicyTransitionMatrix P π)ᵀ ^ t) *ᵥ ν₀) sa.1 * π sa.1 sa.2) := by rfl

@[simp]
theorem occupancyMeasure_apply [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (ν₀ : S → ℝ) (γ : ℝ) (π : Matrix S A ℝ) (s : S) (a : A) :
    occupancyMeasure P ν₀ γ π (s, a) = (1 - γ) * ∑' t : ℕ,
      γ ^ t * ((((mdpPolicyTransitionMatrix P π)ᵀ ^ t) *ᵥ ν₀) s * π s a) := by rfl

/-- Binary state-incidence matrix $B \in \mathbb{R}^{|S| \times |S||A|}$ with
$B_{s',(s,a)} = \delta_{s',s}$. -/
def mdpSourceMatrix : Matrix S (S × A) ℝ :=
  Matrix.of fun s' sa ↦ by classical exact if s' = sa.1 then 1 else 0

theorem mdpSourceMatrix_def :
    (mdpSourceMatrix : Matrix S (S × A) ℝ) =
      Matrix.of fun s' sa ↦ by classical exact if s' = sa.1 then 1 else 0 := by rfl

@[simp]
theorem mdpSourceMatrix_apply [DecidableEq S] (s' : S) (sa : S × A) :
    (mdpSourceMatrix : Matrix S (S × A) ℝ) s' sa = if s' = sa.1 then 1 else 0 := by
  simp only [mdpSourceMatrix, of_apply]
  split_ifs <;> rfl

/-- Transition matrix $\bm{P} \in \mathbb{R}^{|S| \times |S||A|}$ with
$\bm{P}_{s',(s,a)} = P(s' \mid s,a)$. -/
def mdpTransMatrix (P : S → A → S → ℝ) : Matrix S (S × A) ℝ :=
  Matrix.of fun s' sa ↦ P sa.1 sa.2 s'

theorem mdpTransMatrix_def (P : S → A → S → ℝ) :
    mdpTransMatrix P = Matrix.of fun s' sa ↦ P sa.1 sa.2 s' := by rfl

@[simp]
theorem mdpTransMatrix_apply (P : S → A → S → ℝ) (s' : S) (sa : S × A) :
    mdpTransMatrix P s' sa = P sa.1 sa.2 s' := by rfl

/-- Unnormalized Bellman flow matrix $\bm{T} = \bm{B} - \gamma \bm{P}$. -/
def mdpFlowMatrix (P : S → A → S → ℝ) (γ : ℝ) : Matrix S (S × A) ℝ :=
  mdpSourceMatrix - γ • mdpTransMatrix P

theorem mdpFlowMatrix_def (P : S → A → S → ℝ) (γ : ℝ) :
    mdpFlowMatrix P γ = mdpSourceMatrix - γ • mdpTransMatrix P := by rfl

@[simp]
theorem mdpFlowMatrix_apply [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ) (s' : S) (sa : S × A) :
    mdpFlowMatrix P γ s' sa = (if s' = sa.1 then 1 else 0) - γ * P sa.1 sa.2 s' := by
  simp [mdpFlowMatrix]

/-- Normalized Bellman flow matrix $\bm{T}_\gamma = \frac{1}{1-\gamma}(\bm{B} - \gamma\bm{P})$. -/
def mdpNormFlowMatrix (P : S → A → S → ℝ) (γ : ℝ) : Matrix S (S × A) ℝ :=
  (1 / (1 - γ)) • mdpFlowMatrix P γ

theorem mdpNormFlowMatrix_def (P : S → A → S → ℝ) (γ : ℝ) :
    mdpNormFlowMatrix P γ = (1 / (1 - γ)) • mdpFlowMatrix P γ := by rfl

@[simp]
theorem mdpNormFlowMatrix_apply [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ) (s' : S)
    (sa : S × A) :
    mdpNormFlowMatrix P γ s' sa =
      ((if s' = sa.1 then 1 else 0) - γ * P sa.1 sa.2 s') / (1 - γ) := by
  simp [mdpNormFlowMatrix, mdpFlowMatrix, div_eq_inv_mul]

/-- Occupancy-measure polyhedron
$\mathcal{F} = \{\mu \in \mathbb{R}^{|S||A|} \mid \bm{T}_\gamma \mu = \nu_0, \mu \ge 0\}$. -/
def occupancyPolyhedron [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ) :
    Set (S × A → ℝ) :=
  {μ | mdpNormFlowMatrix P γ *ᵥ μ = ν₀ ∧ ∀ sa, 0 ≤ μ sa}

theorem occupancyPolyhedron_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) :
    occupancyPolyhedron P ν₀ γ =
      {μ | mdpNormFlowMatrix P γ *ᵥ μ = ν₀ ∧ ∀ sa, 0 ≤ μ sa} := by rfl

@[simp]
theorem mem_occupancyPolyhedron_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {ν₀ : S → ℝ}
    {γ : ℝ} {μ : S × A → ℝ} :
    μ ∈ occupancyPolyhedron P ν₀ γ ↔
      mdpNormFlowMatrix P γ *ᵥ μ = ν₀ ∧ ∀ sa, 0 ≤ μ sa := by rfl

/-- Stationary Markov policy $\pi_\mu$ induced by a nonnegative state-action measure $\mu$:
$\pi_\mu(a \mid x) = \mu(x,a) / \sum_{a'} \mu(x,a')$ whenever $\sum_{a'} \mu(x,a') \ne 0$, and
the uniform distribution on $A$ when $\sum_{a'} \mu(x,a') = 0$ (which never occurs for
$\mu \in \mathcal{F}$ when $\nu_0 > 0$, and ensures $\pi_\mu \in \Pi_0$ for arbitrary
$\mu \in \Delta^{|S||A|}$ in `prop:epsilonapproxOptimality`). -/
def inducedPolicy [Fintype A] (μ : S × A → ℝ) : Matrix S A ℝ :=
  Matrix.of fun x a ↦
    if ∑ a' : A, μ (x, a') = 0 then (Fintype.card A : ℝ)⁻¹
    else μ (x, a) / ∑ a' : A, μ (x, a')

theorem inducedPolicy_def [Fintype A] (μ : S × A → ℝ) :
    inducedPolicy μ = Matrix.of fun x a ↦
      if ∑ a' : A, μ (x, a') = 0 then (Fintype.card A : ℝ)⁻¹
      else μ (x, a) / ∑ a' : A, μ (x, a') := by rfl

@[simp]
theorem inducedPolicy_apply [Fintype A] (μ : S × A → ℝ) (x : S) (a : A) :
    inducedPolicy μ x a =
      if ∑ a' : A, μ (x, a') = 0 then (Fintype.card A : ℝ)⁻¹
      else μ (x, a) / ∑ a' : A, μ (x, a') := by rfl

/-- Primal optimality in the MDP linear program $\mathrm{MDP\text{-}P}_c$ (`eq:MDP-P`):
$\min_{\mu \in \Delta^{|S||A|}} \{\langle \mu, c \rangle \mid \bm{T}_\gamma \mu = \nu_0,
\mu \ge 0\}$. -/
def IsMdpPrimalOptimal [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ)
    (c μ : S × A → ℝ) : Prop :=
  IsProbDist μ ∧ μ ∈ occupancyPolyhedron P ν₀ γ ∧
    ∀ μ' : S × A → ℝ, IsProbDist μ' → μ' ∈ occupancyPolyhedron P ν₀ γ → μ ⬝ᵥ c ≤ μ' ⬝ᵥ c

theorem isMdpPrimalOptimal_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ)
    (c μ : S × A → ℝ) :
    IsMdpPrimalOptimal P ν₀ γ c μ =
      (IsProbDist μ ∧ μ ∈ occupancyPolyhedron P ν₀ γ ∧
        ∀ μ' : S × A → ℝ, IsProbDist μ' → μ' ∈ occupancyPolyhedron P ν₀ γ →
          μ ⬝ᵥ c ≤ μ' ⬝ᵥ c) := by rfl

@[simp]
theorem isMdpPrimalOptimal_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ}
    {c μ : S × A → ℝ} :
    IsMdpPrimalOptimal P ν₀ γ c μ ↔
      IsProbDist μ ∧ μ ∈ occupancyPolyhedron P ν₀ γ ∧
        ∀ μ' : S × A → ℝ, IsProbDist μ' → μ' ∈ occupancyPolyhedron P ν₀ γ →
          μ ⬝ᵥ c ≤ μ' ⬝ᵥ c := by rfl

/-- Dual feasibility in $\mathrm{MDP\text{-}D}_c$ (`eq:MDP-D`): $c - \bm{T}_\gamma^\top u \ge 0$. -/
def IsMdpDualFeasible [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (c : S × A → ℝ) (u : S → ℝ) :
    Prop :=
  ∀ sa : S × A, 0 ≤ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) sa

theorem isMdpDualFeasible_def [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (c : S × A → ℝ)
    (u : S → ℝ) :
    IsMdpDualFeasible P γ c u =
      ∀ sa : S × A, 0 ≤ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) sa := by rfl

@[simp]
theorem isMdpDualFeasible_iff [Fintype S] {P : S → A → S → ℝ} {γ : ℝ} {c : S × A → ℝ}
    {u : S → ℝ} :
    IsMdpDualFeasible P γ c u ↔
      ∀ sa : S × A, 0 ≤ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) sa := by rfl

/-- Dual optimality in $\mathrm{MDP\text{-}D}_c$ (`eq:MDP-D`):
$\max_{u \in \mathbb{R}^{|S|}} \{\langle \nu_0, u \rangle \mid c - \bm{T}_\gamma^\top u \ge 0\}$. -/
def IsMdpDualOptimal [Fintype S] (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ) (c : S × A → ℝ)
    (u : S → ℝ) : Prop :=
  IsMdpDualFeasible P γ c u ∧ ∀ u' : S → ℝ, IsMdpDualFeasible P γ c u' → ν₀ ⬝ᵥ u' ≤ ν₀ ⬝ᵥ u

theorem isMdpDualOptimal_def [Fintype S] (P : S → A → S → ℝ) (ν₀ : S → ℝ) (γ : ℝ)
    (c : S × A → ℝ) (u : S → ℝ) :
    IsMdpDualOptimal P ν₀ γ c u =
      (IsMdpDualFeasible P γ c u ∧
        ∀ u' : S → ℝ, IsMdpDualFeasible P γ c u' → ν₀ ⬝ᵥ u' ≤ ν₀ ⬝ᵥ u) := by rfl

@[simp]
theorem isMdpDualOptimal_iff [Fintype S] {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ}
    {c : S × A → ℝ} {u : S → ℝ} :
    IsMdpDualOptimal P ν₀ γ c u ↔
      IsMdpDualFeasible P γ c u ∧
        ∀ u' : S → ℝ, IsMdpDualFeasible P γ c u' → ν₀ ⬝ᵥ u' ≤ ν₀ ⬝ᵥ u := by rfl

end MDPDefs

section ValueFunctionBound

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma abs_mdpPolicyCost_le_norm (c : S × A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (s : S) :
    |mdpPolicyCost (Function.curry c) π s| ≤ ‖c‖ := by
  rw [mdpPolicyCost_apply]
  calc
    |∑ a : A, c (s, a) * π s a| ≤ ∑ a : A, |c (s, a) * π s a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, |c (s, a)| * π s a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hπ.nonneg s a)]
    _ ≤ ∑ a : A, ‖c‖ * π s a := by
      refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ (hπ.nonneg s a)
      exact norm_le_pi_norm c (s, a)
    _ = ‖c‖ * ∑ a : A, π s a := by rw [← Finset.mul_sum]
    _ = ‖c‖ := by rw [hπ.row_sum s, mul_one]

private lemma abs_iterate_mdpPolicyTransitionMatrix_le {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    {v : S → ℝ} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ s, |v s| ≤ M) :
    ∀ t : ℕ, ∀ s : S, |((fun w ↦ mdpPolicyTransitionMatrix P π *ᵥ w)^[t] v) s| ≤ M
  | 0, s => hv s
  | t + 1, s => by
    rw [Function.iterate_succ_apply']
    have hMstoch := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
    simp only [mulVec, dotProduct]
    calc
      |∑ s', mdpPolicyTransitionMatrix P π s s' *
          ((fun w ↦ mdpPolicyTransitionMatrix P π *ᵥ w)^[t] v) s'|
        ≤ ∑ s', |mdpPolicyTransitionMatrix P π s s' *
            ((fun w ↦ mdpPolicyTransitionMatrix P π *ᵥ w)^[t] v) s'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s', mdpPolicyTransitionMatrix P π s s' *
            |((fun w ↦ mdpPolicyTransitionMatrix P π *ᵥ w)^[t] v) s'| := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hMstoch.nonneg s s')]
      _ ≤ ∑ s', mdpPolicyTransitionMatrix P π s s' * M := by
          refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ (hMstoch.nonneg s s')
          exact abs_iterate_mdpPolicyTransitionMatrix_le hP hπ hM hv t s'
      _ = (∑ s', mdpPolicyTransitionMatrix P π s s') * M := by rw [← Finset.sum_mul]
      _ = M := by rw [hMstoch.row_sum s, one_mul]

/-- Two-sided $\ell_\infty$ bound on the normalized value function (`lemma:boundValueFunction`):
$|V^\pi_c(s)| \le \Vert c\Vert_\infty$ for every stationary Markov policy $\pi \in \Pi_0$, state
$s \in S$, and discount factor $\gamma \in (0,1)$. -/
theorem abs_normValueFun_le_norm {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (s : S) :
    |normValueFun P γ c π s| ≤ ‖c‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [normValueFun_apply, abs_mul, abs_of_pos h1γ, mdpPolicyValue_apply]
  have hterm : ∀ t : ℕ,
      |γ ^ t * ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t]
        (mdpPolicyCost (Function.curry c) π)) s| ≤ γ ^ t * ‖c‖ := by
    intro t
    rw [abs_mul, abs_of_pos (pow_pos hγ₀ t)]
    exact mul_le_mul_of_nonneg_left
      (abs_iterate_mdpPolicyTransitionMatrix_le hP hπ (norm_nonneg c)
        (abs_mdpPolicyCost_le_norm c hπ) t s)
      (le_of_lt (pow_pos hγ₀ t))
  have hsum_geom : Summable (fun t : ℕ ↦ γ ^ t * ‖c‖) :=
    (summable_geometric_of_lt_one hγ₀.le hγ₁).mul_right ‖c‖
  have hsum : Summable (fun t : ℕ ↦ γ ^ t * ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t]
      (mdpPolicyCost (Function.curry c) π)) s) :=
    Summable.of_norm_bounded hsum_geom hterm
  calc
    (1 - γ) * |∑' t : ℕ, γ ^ t * ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t]
        (mdpPolicyCost (Function.curry c) π)) s|
      ≤ (1 - γ) * ∑' t : ℕ, |γ ^ t * ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t]
          (mdpPolicyCost (Function.curry c) π)) s| :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum.norm) h1γ.le
    _ ≤ (1 - γ) * ∑' t : ℕ, (γ ^ t * ‖c‖) :=
        mul_le_mul_of_nonneg_left (hsum.abs.tsum_le_tsum hterm hsum_geom) h1γ.le
    _ = (1 - γ) * ((1 - γ)⁻¹ * ‖c‖) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀.le hγ₁]
    _ = ‖c‖ := by field_simp [h1γ.ne']

/-- Sup-norm bound $\Vert V^\pi_c\Vert_\infty \le \Vert c\Vert_\infty$
(`lemma:boundValueFunction`). -/
theorem norm_normValueFun_le {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    ‖normValueFun P γ c π‖ ≤ ‖c‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun s ↦ abs_normValueFun_le_norm hP hγ₀ hγ₁ c hπ s

/-- Unit-box value-function upper bound $V^\pi_c(s) \le \Vert c\Vert_\infty \le 1$
(`lemma:boundValueFunction` in Appendix A.1). -/
theorem normValueFun_le_one {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {c : S × A → ℝ} (hc : c ∈ Metric.closedBall 0 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    normValueFun P γ c π s ≤ 1 := by
  have hc1 : ‖c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hc
  exact (le_abs_self _).trans ((abs_normValueFun_le_norm hP hγ₀ hγ₁ c hπ s).trans hc1)

/-- For any cost vector $c \in \mathbb{B}_1^{|S||A|}$, $V^\pi_c \in \mathbb{B}_1^{|S|}$. -/
theorem normValueFun_mem_closedBall_one {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {c : S × A → ℝ} (hc : c ∈ Metric.closedBall 0 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    normValueFun P γ c π ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hc1 : ‖c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hc
  exact (norm_normValueFun_le hP hγ₀ hγ₁ c hπ).trans hc1

/-- Sup-norm bound $\Vert V^*_c\Vert_\infty \le \Vert c\Vert_\infty$ on the optimal normalized
value function. -/
theorem norm_optNormValueFun_le [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : S × A → ℝ) :
    ‖optNormValueFun P γ c‖ ≤ ‖c‖ := by
  have hd := isStochasticMatrix_deterministicPolicyMatrix
    (mdpGreedyRule P (Function.curry c) γ)
  have hval : optNormValueFun P γ c =
      normValueFun P γ c (deterministicPolicyMatrix (mdpGreedyRule P (Function.curry c) γ)) := by
    rw [optNormValueFun_def, normValueFun_def,
      mdpPolicyValue_mdpGreedyRule hP (Function.curry c) hγ₀.le hγ₁]
  rw [hval]
  exact norm_normValueFun_le hP hγ₀ hγ₁ c hd

/-- For any cost vector $c \in \mathbb{B}_1^{|S||A|}$, $V^*_c \in \mathbb{B}_1^{|S|}$. -/
theorem optNormValueFun_mem_closedBall_one [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {c : S × A → ℝ}
    (hc : c ∈ Metric.closedBall 0 1) :
    optNormValueFun P γ c ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hc1 : ‖c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hc
  exact (norm_optNormValueFun_le hP hγ₀ hγ₁ c).trans hc1

end ValueFunctionBound

section InverseOptAndALDefs

variable {S A : Type*}

/-- Apprenticeship learning min-max value
$\beta^* = \inf_{\pi \in \Pi_0} \sup_{c \in \mathcal{C}} \langle \mu_\pi - \mu_{\pi_E}, c \rangle$
(`eq:lfd`). -/
def lfdBetaStar [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) (C : Set (S × A → ℝ)) (πE : Matrix S A ℝ) : ℝ :=
  sInf ((fun π : Matrix S A ℝ ↦
    sSup ((fun c : S × A → ℝ ↦
      (occupancyMeasure P ν₀ γ π - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C)) ''
    {π : Matrix S A ℝ | IsStochasticMatrix π})

theorem lfdBetaStar_def [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) (C : Set (S × A → ℝ)) (πE : Matrix S A ℝ) :
    lfdBetaStar P ν₀ γ C πE =
      sInf ((fun π : Matrix S A ℝ ↦
        sSup ((fun c : S × A → ℝ ↦
          (occupancyMeasure P ν₀ γ π - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C)) ''
        {π : Matrix S A ℝ | IsStochasticMatrix π}) := by rfl

/-- An apprentice policy $\pi_A \in \Pi_0$ solving the apprenticeship learning min-max problem
(`eq:lfd`). -/
def IsApprenticePolicy [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ) (ν₀ : S → ℝ)
    (γ : ℝ) (C : Set (S × A → ℝ)) (πE πA : Matrix S A ℝ) : Prop :=
  IsStochasticMatrix πA ∧
    ∀ π : Matrix S A ℝ, IsStochasticMatrix π →
      sSup ((fun c : S × A → ℝ ↦
        (occupancyMeasure P ν₀ γ πA - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C) ≤
      sSup ((fun c : S × A → ℝ ↦
        (occupancyMeasure P ν₀ γ π - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C)

theorem isApprenticePolicy_def [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (ν₀ : S → ℝ) (γ : ℝ) (C : Set (S × A → ℝ)) (πE πA : Matrix S A ℝ) :
    IsApprenticePolicy P ν₀ γ C πE πA =
      (IsStochasticMatrix πA ∧
        ∀ π : Matrix S A ℝ, IsStochasticMatrix π →
          sSup ((fun c : S × A → ℝ ↦
            (occupancyMeasure P ν₀ γ πA - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C) ≤
          sSup ((fun c : S × A → ℝ ↦
            (occupancyMeasure P ν₀ γ π - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C)) := by rfl

/-- Convex-hull cost class
$\mathcal{C}_{\mathrm{conv}} = \{\sum_{i=1}^{n_c} w_i c_i \mid w \in \Delta^{n_c}\}$ generated by
a finite family of basis cost vectors $c : I \to (S \times A \to \mathbb{R})$. -/
def convexHullCostClass {I : Type*} [Fintype I] (basis : I → (S × A → ℝ)) : Set (S × A → ℝ) :=
  (fun w : I → ℝ ↦ ∑ i : I, w i • basis i) '' {w : I → ℝ | IsProbDist w}

theorem convexHullCostClass_def {I : Type*} [Fintype I] (basis : I → (S × A → ℝ)) :
    convexHullCostClass basis =
      (fun w : I → ℝ ↦ ∑ i : I, w i • basis i) '' {w : I → ℝ | IsProbDist w} := by rfl

/-- Forward optimal solution set
$X^{\mathrm{opt}}(\theta) = \arg\min_{x \in X(\theta)} f(x,\theta)$ (`eq:FOP`). -/
def fopOptSet {X Θ : Type*} (feas : Θ → Set X) (f : X → Θ → ℝ) (θ : Θ) : Set X :=
  {x ∈ feas θ | ∀ x' ∈ feas θ, f x θ ≤ f x' θ}

theorem fopOptSet_def {X Θ : Type*} (feas : Θ → Set X) (f : X → Θ → ℝ) (θ : Θ) :
    fopOptSet feas f θ = {x ∈ feas θ | ∀ x' ∈ feas θ, f x θ ≤ f x' θ} := by rfl

@[simp]
theorem mem_fopOptSet_iff {X Θ : Type*} {feas : Θ → Set X} {f : X → Θ → ℝ} {θ : Θ} {x : X} :
    x ∈ fopOptSet feas f θ ↔ x ∈ feas θ ∧ ∀ x' ∈ feas θ, f x θ ≤ f x' θ := by rfl

/-- General inverse-feasible set
$\Theta^{\mathrm{inv}}(\hat{x}) = \{\theta \in \Gamma \mid \hat{x} \in X^{\mathrm{opt}}(\theta)\}$.
-/
def invFeasibleSet {X Θ : Type*} (Γ : Set Θ) (feas : Θ → Set X) (f : X → Θ → ℝ)
    (xHat : X) : Set Θ :=
  {θ ∈ Γ | xHat ∈ fopOptSet feas f θ}

theorem invFeasibleSet_def {X Θ : Type*} (Γ : Set Θ) (feas : Θ → Set X) (f : X → Θ → ℝ)
    (xHat : X) :
    invFeasibleSet Γ feas f xHat = {θ ∈ Γ | xHat ∈ fopOptSet feas f θ} := by rfl

@[simp]
theorem mem_invFeasibleSet_iff {X Θ : Type*} {Γ : Set Θ} {feas : Θ → Set X} {f : X → Θ → ℝ}
    {xHat : X} {θ : Θ} :
    θ ∈ invFeasibleSet Γ feas f xHat ↔ θ ∈ Γ ∧ xHat ∈ fopOptSet feas f θ := by rfl

/-- Optimality in the general inverse optimization problem
$\min_{\theta \in \Gamma} \{F(\theta) \mid \theta \in \Theta^{\mathrm{inv}}(\hat{x})\}$
(`eq:INVOPT`). -/
def IsInvOptOptimal {X Θ : Type*} (Γ : Set Θ) (feas : Θ → Set X) (f : X → Θ → ℝ)
    (F : Θ → ℝ) (xHat : X) (θStar : Θ) : Prop :=
  θStar ∈ invFeasibleSet Γ feas f xHat ∧
    ∀ θ ∈ invFeasibleSet Γ feas f xHat, F θStar ≤ F θ

theorem isInvOptOptimal_def {X Θ : Type*} (Γ : Set Θ) (feas : Θ → Set X) (f : X → Θ → ℝ)
    (F : Θ → ℝ) (xHat : X) (θStar : Θ) :
    IsInvOptOptimal Γ feas f F xHat θStar =
      (θStar ∈ invFeasibleSet Γ feas f xHat ∧
        ∀ θ ∈ invFeasibleSet Γ feas f xHat, F θStar ≤ F θ) := by rfl

/-- MDP inverse-feasible set $\Theta^{\mathrm{inv}}(\mu_{\pi_E}) = \{c \in \mathcal{C} \mid
\exists u \in \mathbb{R}^{|S|},\; c - \bm{T}_\gamma^\top u \ge 0 \;\wedge\;
\langle \mu_{\pi_E}, c - \bm{T}_\gamma^\top u \rangle = 0\}$. -/
def mdpInvFeasibleSet [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (C : Set (S × A → ℝ)) (μE : S × A → ℝ) : Set (S × A → ℝ) :=
  {c ∈ C | ∃ u : S → ℝ, IsMdpDualFeasible P γ c u ∧ μE ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0}

theorem mdpInvFeasibleSet_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (C : Set (S × A → ℝ)) (μE : S × A → ℝ) :
    mdpInvFeasibleSet P γ C μE =
      {c ∈ C | ∃ u : S → ℝ,
        IsMdpDualFeasible P γ c u ∧ μE ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0} := by rfl

@[simp]
theorem mem_mdpInvFeasibleSet_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {γ : ℝ}
    {C : Set (S × A → ℝ)} {μE c : S × A → ℝ} :
    c ∈ mdpInvFeasibleSet P γ C μE ↔
      c ∈ C ∧ ∃ u : S → ℝ,
        IsMdpDualFeasible P γ c u ∧ μE ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0 := by rfl

/-- Feasibility of a pair $(c, u)$ in $\mathrm{IRL\text{-}IO}$ (`eq:IO-IRL`) and
$\mathrm{IRL\text{-}IO}_{\hat{c}}$ (`eq:IRL-IOproj`). -/
def IsIRLIOFeasible [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (C : Set (S × A → ℝ))
    (μE c : S × A → ℝ) (u : S → ℝ) : Prop :=
  c ∈ C ∧ IsMdpDualFeasible P γ c u ∧ μE ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0

theorem isIRLIOFeasible_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (C : Set (S × A → ℝ)) (μE c : S × A → ℝ) (u : S → ℝ) :
    IsIRLIOFeasible P γ C μE c u =
      (c ∈ C ∧ IsMdpDualFeasible P γ c u ∧ μE ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0) := by
  rfl

@[simp]
theorem isIRLIOFeasible_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {γ : ℝ}
    {C : Set (S × A → ℝ)} {μE c : S × A → ℝ} {u : S → ℝ} :
    IsIRLIOFeasible P γ C μE c u ↔
      c ∈ C ∧ IsMdpDualFeasible P γ c u ∧ μE ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) = 0 := by
  rfl

/-- Optimality of $(c, u)$ for $\mathrm{IRL\text{-}IO}$ (`eq:IO-IRL`). -/
def IsIRLIOOptimal [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (C : Set (S × A → ℝ))
    (μE : S × A → ℝ) (F : (S × A → ℝ) → ℝ) (c : S × A → ℝ) (u : S → ℝ) : Prop :=
  IsIRLIOFeasible P γ C μE c u ∧
    ∀ (c' : S × A → ℝ) (u' : S → ℝ), IsIRLIOFeasible P γ C μE c' u' → F c ≤ F c'

theorem isIRLIOOptimal_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (C : Set (S × A → ℝ)) (μE : S × A → ℝ) (F : (S × A → ℝ) → ℝ) (c : S × A → ℝ) (u : S → ℝ) :
    IsIRLIOOptimal P γ C μE F c u =
      (IsIRLIOFeasible P γ C μE c u ∧
        ∀ (c' : S × A → ℝ) (u' : S → ℝ), IsIRLIOFeasible P γ C μE c' u' → F c ≤ F c') := by rfl

/-- Objective $\langle \mu_{\pi_E}, \bm{T}_\gamma^\top u - c \rangle$ of the dual AL problem
$\mathrm{D}_{\pi_E}$ (`eq:dualAL`). -/
def dualALObj [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (μE : S × A → ℝ)
    (cu : (S × A → ℝ) × (S → ℝ)) : ℝ :=
  μE ⬝ᵥ ((mdpNormFlowMatrix P γ)ᵀ *ᵥ cu.2 - cu.1)

theorem dualALObj_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (μE : S × A → ℝ)
    (cu : (S × A → ℝ) × (S → ℝ)) :
    dualALObj P γ μE cu = μE ⬝ᵥ ((mdpNormFlowMatrix P γ)ᵀ *ᵥ cu.2 - cu.1) := by rfl

@[simp]
theorem dualALObj_apply [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (μE : S × A → ℝ)
    (c : S × A → ℝ) (u : S → ℝ) :
    dualALObj P γ μE (c, u) = μE ⬝ᵥ ((mdpNormFlowMatrix P γ)ᵀ *ᵥ u - c) := by rfl

/-- Feasible set $\{(c, u) \mid c \in \mathcal{C},\; c - \bm{T}_\gamma^\top u \ge 0\}$ of
$\mathrm{D}_{\pi_E}$ (`eq:dualAL`) and $\mathrm{IO\text{-}AL}_\alpha$ (`eq:IO-AL`). -/
def dualALFeasibleSet [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (C : Set (S × A → ℝ)) :
    Set ((S × A → ℝ) × (S → ℝ)) :=
  {cu | cu.1 ∈ C ∧ IsMdpDualFeasible P γ cu.1 cu.2}

theorem dualALFeasibleSet_def [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (C : Set (S × A → ℝ)) :
    dualALFeasibleSet P γ C = {cu | cu.1 ∈ C ∧ IsMdpDualFeasible P γ cu.1 cu.2} := by rfl

@[simp]
theorem mem_dualALFeasibleSet_iff [Fintype S] {P : S → A → S → ℝ} {γ : ℝ}
    {C : Set (S × A → ℝ)} {cu : (S × A → ℝ) × (S → ℝ)} :
    cu ∈ dualALFeasibleSet P γ C ↔ cu.1 ∈ C ∧ IsMdpDualFeasible P γ cu.1 cu.2 := by rfl

/-- Set of maximizers $\arg\max_{(c,u)} \{\langle \mu_{\pi_E}, \bm{T}_\gamma^\top u - c \rangle
\mid c \in \mathcal{C},\; c - \bm{T}_\gamma^\top u \ge 0\}$ (`eq:dualAL`, `theorem:IO-IRL`). -/
def dualALArgmax [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (C : Set (S × A → ℝ))
    (μE : S × A → ℝ) : Set ((S × A → ℝ) × (S → ℝ)) :=
  {cu ∈ dualALFeasibleSet P γ C |
    ∀ cu' ∈ dualALFeasibleSet P γ C, dualALObj P γ μE cu' ≤ dualALObj P γ μE cu}

theorem dualALArgmax_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (C : Set (S × A → ℝ)) (μE : S × A → ℝ) :
    dualALArgmax P γ C μE =
      {cu ∈ dualALFeasibleSet P γ C |
        ∀ cu' ∈ dualALFeasibleSet P γ C, dualALObj P γ μE cu' ≤ dualALObj P γ μE cu} := by rfl

@[simp]
theorem mem_dualALArgmax_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {γ : ℝ}
    {C : Set (S × A → ℝ)} {μE : S × A → ℝ} {cu : (S × A → ℝ) × (S → ℝ)} :
    cu ∈ dualALArgmax P γ C μE ↔
      cu ∈ dualALFeasibleSet P γ C ∧
        ∀ cu' ∈ dualALFeasibleSet P γ C, dualALObj P γ μE cu' ≤ dualALObj P γ μE cu := by rfl

/-- Optimality of $(c_A, u_A)$ for the prior-projection problem $\mathrm{IRL\text{-}IO}_{\hat{c}}$
(`eq:IRL-IOproj`): minimizing $\Vert c - \hat{c}\Vert_2^2$ subject to `IsIRLIOFeasible`. -/
def IsIRLIOProjOptimal [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (C : Set (S × A → ℝ)) (μE cHat cA : S × A → ℝ) (uA : S → ℝ) : Prop :=
  IsIRLIOOptimal P γ C μE (fun c ↦ ‖WithLp.toLp 2 (c - cHat)‖ ^ 2) cA uA

theorem isIRLIOProjOptimal_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (C : Set (S × A → ℝ)) (μE cHat cA : S × A → ℝ) (uA : S → ℝ) :
    IsIRLIOProjOptimal P γ C μE cHat cA uA =
      IsIRLIOOptimal P γ C μE (fun c ↦ ‖WithLp.toLp 2 (c - cHat)‖ ^ 2) cA uA := by rfl

@[simp]
theorem isIRLIOProjOptimal_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {γ : ℝ}
    {C : Set (S × A → ℝ)} {μE cHat cA : S × A → ℝ} {uA : S → ℝ} :
    IsIRLIOProjOptimal P γ C μE cHat cA uA ↔
      IsIRLIOFeasible P γ C μE cA uA ∧
        ∀ (c' : S × A → ℝ) (u' : S → ℝ), IsIRLIOFeasible P γ C μE c' u' →
          ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 ≤ ‖WithLp.toLp 2 (c' - cHat)‖ ^ 2 := by rfl

/-- Objective $\alpha \Vert c - \hat{c}\Vert_2^2 +
\langle \mu_{\pi_E}, c - \bm{T}_\gamma^\top u \rangle$ of $\mathrm{IO\text{-}AL}_\alpha$
(`eq:IO-AL`). -/
def ioALObj [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ) (cHat μE c : S × A → ℝ)
    (u : S → ℝ) : ℝ :=
  α * ‖WithLp.toLp 2 (c - cHat)‖ ^ 2 + μE ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u)

theorem ioALObj_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE c : S × A → ℝ) (u : S → ℝ) :
    ioALObj P γ α cHat μE c u =
      α * ‖WithLp.toLp 2 (c - cHat)‖ ^ 2 + μE ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) := by rfl

/-- Feasibility of $(c, u)$ in $\mathrm{IO\text{-}AL}_\alpha$ (`eq:IO-AL`):
$c \in \mathcal{C}$ and $c - \bm{T}_\gamma^\top u \ge 0$. -/
def IsIOALFeasible [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (C : Set (S × A → ℝ))
    (c : S × A → ℝ) (u : S → ℝ) : Prop :=
  (c, u) ∈ dualALFeasibleSet P γ C

theorem isIOALFeasible_def [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (C : Set (S × A → ℝ))
    (c : S × A → ℝ) (u : S → ℝ) :
    IsIOALFeasible P γ C c u = ((c, u) ∈ dualALFeasibleSet P γ C) := by rfl

@[simp]
theorem isIOALFeasible_iff [Fintype S] {P : S → A → S → ℝ} {γ : ℝ} {C : Set (S × A → ℝ)}
    {c : S × A → ℝ} {u : S → ℝ} :
    IsIOALFeasible P γ C c u ↔ c ∈ C ∧ IsMdpDualFeasible P γ c u := by rfl

/-- Optimality of $(c_A, u_A)$ for $\mathrm{IO\text{-}AL}_\alpha$ (`eq:IO-AL`). -/
def IsIOALOptimal [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ) (C : Set (S × A → ℝ))
    (cHat μE cA : S × A → ℝ) (uA : S → ℝ) : Prop :=
  IsIOALFeasible P γ C cA uA ∧
    ∀ (c' : S × A → ℝ) (u' : S → ℝ), IsIOALFeasible P γ C c' u' →
      ioALObj P γ α cHat μE cA uA ≤ ioALObj P γ α cHat μE c' u'

theorem isIOALOptimal_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (C : Set (S × A → ℝ)) (cHat μE cA : S × A → ℝ) (uA : S → ℝ) :
    IsIOALOptimal P γ α C cHat μE cA uA =
      (IsIOALFeasible P γ C cA uA ∧
        ∀ (c' : S × A → ℝ) (u' : S → ℝ), IsIOALFeasible P γ C c' u' →
          ioALObj P γ α cHat μE cA uA ≤ ioALObj P γ α cHat μE c' u') := by rfl

@[simp]
theorem isIOALOptimal_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {γ α : ℝ}
    {C : Set (S × A → ℝ)} {cHat μE cA : S × A → ℝ} {uA : S → ℝ} :
    IsIOALOptimal P γ α C cHat μE cA uA ↔
      IsIOALFeasible P γ C cA uA ∧
        ∀ (c' : S × A → ℝ) (u' : S → ℝ), IsIOALFeasible P γ C c' u' →
          ioALObj P γ α cHat μE cA uA ≤ ioALObj P γ α cHat μE c' u' := by rfl

end InverseOptAndALDefs

section MinMaxAndEstimatorDefs

variable {S A : Type*}

/-- Regularized Lagrangian
$\mathcal{L}((c,u),\mu) = \alpha \Vert c - \hat{c}\Vert_2^2 +
\langle \mu_{\pi_E} - \mu, c - \bm{T}_\gamma^\top u \rangle$ (`eq:newproblem`). -/
def rlfdLagrangian [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (cu : (S × A → ℝ) × (S → ℝ)) (μ : S × A → ℝ) : ℝ :=
  α * ‖WithLp.toLp 2 (cu.1 - cHat)‖ ^ 2 +
    (μE - μ) ⬝ᵥ (cu.1 - (mdpNormFlowMatrix P γ)ᵀ *ᵥ cu.2)

theorem rlfdLagrangian_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (cu : (S × A → ℝ) × (S → ℝ)) (μ : S × A → ℝ) :
    rlfdLagrangian P γ α cHat μE cu μ =
      α * ‖WithLp.toLp 2 (cu.1 - cHat)‖ ^ 2 +
        (μE - μ) ⬝ᵥ (cu.1 - (mdpNormFlowMatrix P γ)ᵀ *ᵥ cu.2) := by rfl

@[simp]
theorem rlfdLagrangian_apply [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE c : S × A → ℝ) (u : S → ℝ) (μ : S × A → ℝ) :
    rlfdLagrangian P γ α cHat μE (c, u) μ =
      α * ‖WithLp.toLp 2 (c - cHat)‖ ^ 2 +
        (μE - μ) ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) := by rfl

/-- Primal unit-box product domain $\mathbb{B}_1^{|S||A|} \times \mathbb{B}_1^{|S|}$ of
$\mathrm{RLfD}_\alpha$ (`eq:newproblem`). -/
def rlfdPrimalSet [Fintype S] [Fintype A] : Set ((S × A → ℝ) × (S → ℝ)) :=
  Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

theorem rlfdPrimalSet_def [Fintype S] [Fintype A] :
    (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) =
      Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 := by rfl

@[simp]
theorem mem_rlfdPrimalSet_iff [Fintype S] [Fintype A] {cu : (S × A → ℝ) × (S → ℝ)} :
    cu ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) ↔
      cu.1 ∈ Metric.closedBall 0 1 ∧ cu.2 ∈ Metric.closedBall 0 1 := by rfl

/-- Optimal saddle-point solution $((c_A, u_A), \mu_A)$ of $\mathrm{RLfD}_\alpha$
(`eq:newproblem`): $(c_A, u_A)$ minimizes $\mathcal{L}(\cdot, \mu_A)$ on `rlfdPrimalSet` and
$\mu_A$ maximizes $\mathcal{L}((c_A, u_A), \cdot)$ on `{μ | IsProbDist μ}`. -/
def IsRLfDOptimalSolution [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (cuA : (S × A → ℝ) × (S → ℝ)) (μA : S × A → ℝ) : Prop :=
  cuA ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) ∧
    IsProbDist μA ∧
    (∀ μ' : S × A → ℝ, IsProbDist μ' →
      rlfdLagrangian P γ α cHat μE cuA μ' ≤ rlfdLagrangian P γ α cHat μE cuA μA) ∧
    (∀ cu' ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))),
      rlfdLagrangian P γ α cHat μE cuA μA ≤ rlfdLagrangian P γ α cHat μE cu' μA)

theorem isRLfDOptimalSolution_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (cuA : (S × A → ℝ) × (S → ℝ)) (μA : S × A → ℝ) :
    IsRLfDOptimalSolution P γ α cHat μE cuA μA =
      (cuA ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) ∧
        IsProbDist μA ∧
        (∀ μ' : S × A → ℝ, IsProbDist μ' →
          rlfdLagrangian P γ α cHat μE cuA μ' ≤ rlfdLagrangian P γ α cHat μE cuA μA) ∧
        (∀ cu' ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))),
          rlfdLagrangian P γ α cHat μE cuA μA ≤ rlfdLagrangian P γ α cHat μE cu' μA)) := by rfl

@[simp]
theorem isRLfDOptimalSolution_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {γ α : ℝ}
    {cHat μE : S × A → ℝ} {cuA : (S × A → ℝ) × (S → ℝ)} {μA : S × A → ℝ} :
    IsRLfDOptimalSolution P γ α cHat μE cuA μA ↔
      cuA ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) ∧
        IsProbDist μA ∧
        (∀ μ' : S × A → ℝ, IsProbDist μ' →
          rlfdLagrangian P γ α cHat μE cuA μ' ≤ rlfdLagrangian P γ α cHat μE cuA μA) ∧
        (∀ cu' ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))),
          rlfdLagrangian P γ α cHat μE cuA μA ≤ rlfdLagrangian P γ α cHat μE cu' μA) := by rfl

/-- Duality gap $\mathrm{Gap}((c,u),\mu) = \sup_{\mu' \in \Delta^{|S||A|}} \mathcal{L}((c,u),\mu')
- \inf_{(c',u') \in \mathbb{B}_1^{|S||A|} \times \mathbb{B}_1^{|S|}} \mathcal{L}((c',u'),\mu)$
for $\mathrm{RLfD}_\alpha$ (`eq:newproblem`). -/
def rlfdGap [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ) (cHat μE : S × A → ℝ)
    (cu : (S × A → ℝ) × (S → ℝ)) (μ : S × A → ℝ) : ℝ :=
  sSup (rlfdLagrangian P γ α cHat μE cu '' {μ' : S × A → ℝ | IsProbDist μ'}) -
    sInf ((fun cu' ↦ rlfdLagrangian P γ α cHat μE cu' μ) ''
      (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))))

theorem rlfdGap_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ) (cHat μE : S × A → ℝ)
    (cu : (S × A → ℝ) × (S → ℝ)) (μ : S × A → ℝ) :
    rlfdGap P γ α cHat μE cu μ =
      sSup (rlfdLagrangian P γ α cHat μE cu '' {μ' : S × A → ℝ | IsProbDist μ'}) -
        sInf ((fun cu' ↦ rlfdLagrangian P γ α cHat μE cu' μ) ''
          (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ)))) := by rfl

/-- Deterministic $\epsilon$-approximate solution of $\mathrm{RLfD}_\alpha$ (Definition 1,
`main.tex` lines 374–377). -/
def IsEpsApproxRLfDSolution [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (ε : ℝ) (cu : (S × A → ℝ) × (S → ℝ)) (μ : S × A → ℝ) : Prop :=
  cu ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) ∧
    IsProbDist μ ∧
    rlfdGap P γ α cHat μE cu μ ≤ ε

theorem isEpsApproxRLfDSolution_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (ε : ℝ) (cu : (S × A → ℝ) × (S → ℝ)) (μ : S × A → ℝ) :
    IsEpsApproxRLfDSolution P γ α cHat μE ε cu μ =
      (cu ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) ∧
        IsProbDist μ ∧
        rlfdGap P γ α cHat μE cu μ ≤ ε) := by rfl

@[simp]
theorem isEpsApproxRLfDSolution_iff [Fintype S] [Fintype A] {P : S → A → S → ℝ} {γ α : ℝ}
    {cHat μE : S × A → ℝ} {ε : ℝ} {cu : (S × A → ℝ) × (S → ℝ)} {μ : S × A → ℝ} :
    IsEpsApproxRLfDSolution P γ α cHat μE ε cu μ ↔
      cu ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) ∧
        IsProbDist μ ∧
        rlfdGap P γ α cHat μE cu μ ≤ ε := by rfl

/-- Expected $\epsilon$-approximate solution $((c^\epsilon, u^\epsilon), \mu^\epsilon)$ of
$\mathrm{RLfD}_\alpha$ on a probability space $(\Omega, \mu_{\mathrm{prob}})$: feasible and
satisfying $\mathbb{E}[\mathrm{Gap}((c^\epsilon,u^\epsilon),\mu^\epsilon)] \le \epsilon$. -/
def IsExpectedEpsApproxRLfDSolution {Ω : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype A]
    (μP : Measure Ω) (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (ε : ℝ) (cu : Ω → (S × A → ℝ) × (S → ℝ)) (μ : Ω → S × A → ℝ) :
    Prop :=
  IsProbabilityMeasure μP ∧
    (∀ ω, cu ω ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ)))) ∧
    (∀ ω, IsProbDist (μ ω)) ∧
    Integrable (fun ω ↦ (cu ω).1) μP ∧
    Integrable (fun ω ↦ (cu ω).2) μP ∧
    Integrable μ μP ∧
    Integrable (fun ω ↦ rlfdGap P γ α cHat μE (cu ω) (μ ω)) μP ∧
    (∫ ω, rlfdGap P γ α cHat μE (cu ω) (μ ω) ∂μP ≤ ε)

theorem isExpectedEpsApproxRLfDSolution_def {Ω : Type*} [MeasurableSpace Ω] [Fintype S]
    [Fintype A] (μP : Measure Ω) (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (ε : ℝ) (cu : Ω → (S × A → ℝ) × (S → ℝ)) (μ : Ω → S × A → ℝ) :
    IsExpectedEpsApproxRLfDSolution μP P γ α cHat μE ε cu μ =
      (IsProbabilityMeasure μP ∧
        (∀ ω, cu ω ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ)))) ∧
        (∀ ω, IsProbDist (μ ω)) ∧
        Integrable (fun ω ↦ (cu ω).1) μP ∧
        Integrable (fun ω ↦ (cu ω).2) μP ∧
        Integrable μ μP ∧
        Integrable (fun ω ↦ rlfdGap P γ α cHat μE (cu ω) (μ ω)) μP ∧
        (∫ ω, rlfdGap P γ α cHat μE (cu ω) (μ ω) ∂μP ≤ ε)) := by rfl

/-- Primal $c$-block gradient $2\alpha(c - \hat{c}) + \mu_{\pi_E} - \mu$ of $\mathcal{L}$. -/
def lagrangianGradC (α : ℝ) (cHat μE c μ : S × A → ℝ) : S × A → ℝ :=
  (2 * α) • (c - cHat) + μE - μ

theorem lagrangianGradC_def (α : ℝ) (cHat μE c μ : S × A → ℝ) :
    lagrangianGradC α cHat μE c μ = (2 * α) • (c - cHat) + μE - μ := by rfl

@[simp]
theorem lagrangianGradC_apply (α : ℝ) (cHat μE c μ : S × A → ℝ) (sa : S × A) :
    lagrangianGradC α cHat μE c μ sa = 2 * α * (c sa - cHat sa) + μE sa - μ sa := by rfl

/-- Primal $u$-block gradient $\bm{T}_\gamma \mu - \bm{T}_\gamma \mu_{\pi_E}$ of $\mathcal{L}$. -/
def lagrangianGradU [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ) (μE μ : S × A → ℝ) :
    S → ℝ :=
  mdpNormFlowMatrix P γ *ᵥ μ - mdpNormFlowMatrix P γ *ᵥ μE

theorem lagrangianGradU_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (μE μ : S × A → ℝ) :
    lagrangianGradU P γ μE μ = mdpNormFlowMatrix P γ *ᵥ μ - mdpNormFlowMatrix P γ *ᵥ μE := by rfl

@[simp]
theorem lagrangianGradU_apply [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ : ℝ)
    (μE μ : S × A → ℝ) (s : S) :
    lagrangianGradU P γ μE μ s =
      (mdpNormFlowMatrix P γ *ᵥ μ) s - (mdpNormFlowMatrix P γ *ᵥ μE) s := by rfl

/-- Dual $\mu$-descent direction $g^\mu((c,u),\mu) = -\nabla_\mu \mathcal{L}((c,u),\mu) =
c - \bm{T}_\gamma^\top u$. -/
def lagrangianGradMu [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (c : S × A → ℝ) (u : S → ℝ) :
    S × A → ℝ :=
  c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u

theorem lagrangianGradMu_def [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (c : S × A → ℝ)
    (u : S → ℝ) :
    lagrangianGradMu P γ c u = c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u := by rfl

@[simp]
theorem lagrangianGradMu_apply [Fintype S] (P : S → A → S → ℝ) (γ : ℝ) (c : S × A → ℝ)
    (u : S → ℝ) (sa : S × A) :
    lagrangianGradMu P γ c u sa = c sa - ((mdpNormFlowMatrix P γ)ᵀ *ᵥ u) sa := by rfl

/-- Isometric packing of $(c, u) \in \mathbb{R}^{|S||A|} \times \mathbb{R}^{|S|}$ into
`EuclideanSpace ℝ ((S × A) ⊕ S)`. -/
def packCU (c : S × A → ℝ) (u : S → ℝ) : EuclideanSpace ℝ ((S × A) ⊕ S) :=
  WithLp.toLp 2 (Sum.elim c u)

theorem packCU_def (c : S × A → ℝ) (u : S → ℝ) :
    packCU c u = WithLp.toLp 2 (Sum.elim c u) := by rfl

@[simp]
theorem packCU_inl (c : S × A → ℝ) (u : S → ℝ) (sa : S × A) :
    packCU c u (Sum.inl sa) = c sa := by rfl

@[simp]
theorem packCU_inr (c : S × A → ℝ) (u : S → ℝ) (s : S) :
    packCU c u (Sum.inr s) = u s := by rfl

/-- Extraction of the $c$-block from `EuclideanSpace ℝ ((S × A) ⊕ S)`. -/
def unpackC (x : EuclideanSpace ℝ ((S × A) ⊕ S)) : S × A → ℝ :=
  fun sa ↦ x (Sum.inl sa)

theorem unpackC_def (x : EuclideanSpace ℝ ((S × A) ⊕ S)) :
    unpackC x = fun sa ↦ x (Sum.inl sa) := by rfl

@[simp]
theorem unpackC_apply (x : EuclideanSpace ℝ ((S × A) ⊕ S)) (sa : S × A) :
    unpackC x sa = x (Sum.inl sa) := by rfl

/-- Extraction of the $u$-block from `EuclideanSpace ℝ ((S × A) ⊕ S)`. -/
def unpackU (x : EuclideanSpace ℝ ((S × A) ⊕ S)) : S → ℝ :=
  fun s ↦ x (Sum.inr s)

theorem unpackU_def (x : EuclideanSpace ℝ ((S × A) ⊕ S)) :
    unpackU x = fun s ↦ x (Sum.inr s) := by rfl

@[simp]
theorem unpackU_apply (x : EuclideanSpace ℝ ((S × A) ⊕ S)) (s : S) :
    unpackU x s = x (Sum.inr s) := by rfl

@[simp]
theorem unpackC_packCU (c : S × A → ℝ) (u : S → ℝ) : unpackC (packCU c u) = c := by rfl

@[simp]
theorem unpackU_packCU (c : S × A → ℝ) (u : S → ℝ) : unpackU (packCU c u) = u := by rfl

@[simp]
theorem packCU_unpack (x : EuclideanSpace ℝ ((S × A) ⊕ S)) :
    packCU (unpackC x) (unpackU x) = x := by
  ext i
  cases i <;> rfl

theorem norm_packCU_sq [Fintype S] [Fintype A] (c : S × A → ℝ) (u : S → ℝ) :
    ‖packCU c u‖ ^ 2 = (∑ sa : S × A, (c sa) ^ 2) + ∑ s : S, (u s) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rfl

/-- Combined Euclidean gradient $g^{(c,u)}((c,u),\mu) = \nabla_{(c,u)} \mathcal{L}((c,u),\mu)$
(`main.tex` lines 381–384; note that $\mathcal{L}$ is affine in $u$, so $\nabla_{(c,u)}\mathcal{L}$
depends only on $c$ and $\mu$). -/
def lagrangianGradCU [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE c μ : S × A → ℝ) : EuclideanSpace ℝ ((S × A) ⊕ S) :=
  packCU (lagrangianGradC α cHat μE c μ) (lagrangianGradU P γ μE μ)

theorem lagrangianGradCU_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE c μ : S × A → ℝ) :
    lagrangianGradCU P γ α cHat μE c μ =
      packCU (lagrangianGradC α cHat μE c μ) (lagrangianGradU P γ μE μ) := by rfl

end MinMaxAndEstimatorDefs

section BoundedEstimatorsAndConvConc

/-- A $(v, \Vert\cdot\Vert)$-bounded estimator $\tilde{g} : \Omega \to E$ of $g \in E$ on a
probability space $(\Omega, \mu_{\mathrm{prob}})$ (`def:bounded_estimator`, properties 1 and 3):
unbiased ($\mathbb{E}[\tilde{g}] = g$) with second moment
$\mathbb{E}[\Vert\tilde{g}\Vert^2] \le v$. -/
def IsBoundedEstimator {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μP : Measure Ω) (gTil : Ω → E) (g : E) (v : ℝ) : Prop :=
  IsProbabilityMeasure μP ∧ Integrable gTil μP ∧ Integrable (fun ω ↦ ‖gTil ω‖ ^ 2) μP ∧
    (∫ ω, gTil ω ∂μP = g) ∧ (∫ ω, ‖gTil ω‖ ^ 2 ∂μP ≤ v)

theorem isBoundedEstimator_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μP : Measure Ω) (gTil : Ω → E) (g : E) (v : ℝ) :
    IsBoundedEstimator μP gTil g v =
      (IsProbabilityMeasure μP ∧ Integrable gTil μP ∧ Integrable (fun ω ↦ ‖gTil ω‖ ^ 2) μP ∧
        (∫ ω, gTil ω ∂μP = g) ∧ (∫ ω, ‖gTil ω‖ ^ 2 ∂μP ≤ v)) := by rfl

@[simp]
theorem isBoundedEstimator_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μP : Measure Ω} {gTil : Ω → E} {g : E} {v : ℝ} :
    IsBoundedEstimator μP gTil g v ↔
      IsProbabilityMeasure μP ∧ Integrable gTil μP ∧ Integrable (fun ω ↦ ‖gTil ω‖ ^ 2) μP ∧
        (∫ ω, gTil ω ∂μP = g) ∧ (∫ ω, ‖gTil ω‖ ^ 2 ∂μP ≤ v) := by rfl

/-- Squared simplex local norm $\Vert g\Vert_w^2 = \sum_i w_i g_i^2$ for $w \in \Delta^m$. -/
def simplexLocalNormSq {κ : Type*} [Fintype κ] (w g : κ → ℝ) : ℝ :=
  ∑ i : κ, w i * (g i) ^ 2

theorem simplexLocalNormSq_def {κ : Type*} [Fintype κ] (w g : κ → ℝ) :
    simplexLocalNormSq w g = ∑ i : κ, w i * (g i) ^ 2 := by rfl

@[simp]
theorem simplexLocalNormSq_apply {κ : Type*} [Fintype κ] (w g : κ → ℝ) :
    simplexLocalNormSq w g = ∑ i : κ, w i * (g i) ^ 2 := by rfl

/-- Simplex local norm $\Vert g\Vert_w = \sqrt{\sum_i w_i g_i^2}$ for $w \in \Delta^m$. -/
def simplexLocalNorm {κ : Type*} [Fintype κ] (w g : κ → ℝ) : ℝ :=
  Real.sqrt (simplexLocalNormSq w g)

theorem simplexLocalNorm_def {κ : Type*} [Fintype κ] (w g : κ → ℝ) :
    simplexLocalNorm w g = Real.sqrt (simplexLocalNormSq w g) := by rfl

/-- A $(z, v, \Vert\cdot\Vert_{\Delta^m})$-bounded estimator
$\tilde{g} : \Omega \to (\kappa \to \mathbb{R})$ of $g$ on $(\Omega, \mu_{\mathrm{prob}})$
(`def:bounded_estimator`, properties 1–3): unbiased ($\mathbb{E}[\tilde{g}] = g$), almost surely
$\ell_\infty$-bounded ($\Vert\tilde{g}\Vert_\infty \le z$ a.s.), and satisfying
$\mathbb{E}[\Vert\tilde{g}\Vert_w^2] \le v$ for every $w \in \Delta^m$. -/
def IsSimplexBoundedEstimator {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μP : Measure Ω) (gTil : Ω → (κ → ℝ)) (g : κ → ℝ) (z v : ℝ) : Prop :=
  IsProbabilityMeasure μP ∧ Integrable gTil μP ∧ (∫ ω, gTil ω ∂μP = g) ∧
    (∀ᵐ ω ∂μP, ‖gTil ω‖ ≤ z) ∧
    ∀ w : κ → ℝ, IsProbDist w →
      Integrable (fun ω ↦ simplexLocalNormSq w (gTil ω)) μP ∧
        (∫ ω, simplexLocalNormSq w (gTil ω) ∂μP ≤ v)

theorem isSimplexBoundedEstimator_def {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μP : Measure Ω) (gTil : Ω → (κ → ℝ)) (g : κ → ℝ) (z v : ℝ) :
    IsSimplexBoundedEstimator μP gTil g z v =
      (IsProbabilityMeasure μP ∧ Integrable gTil μP ∧ (∫ ω, gTil ω ∂μP = g) ∧
        (∀ᵐ ω ∂μP, ‖gTil ω‖ ≤ z) ∧
        ∀ w : κ → ℝ, IsProbDist w →
          Integrable (fun ω ↦ simplexLocalNormSq w (gTil ω)) μP ∧
            (∫ ω, simplexLocalNormSq w (gTil ω) ∂μP ≤ v)) := by rfl

@[simp]
theorem isSimplexBoundedEstimator_iff {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μP : Measure Ω} {gTil : Ω → (κ → ℝ)} {g : κ → ℝ} {z v : ℝ} :
    IsSimplexBoundedEstimator μP gTil g z v ↔
      IsProbabilityMeasure μP ∧ Integrable gTil μP ∧ (∫ ω, gTil ω ∂μP = g) ∧
        (∀ᵐ ω ∂μP, ‖gTil ω‖ ≤ z) ∧
        ∀ w : κ → ℝ, IsProbDist w →
          Integrable (fun ω ↦ simplexLocalNormSq w (gTil ω)) μP ∧
            (∫ ω, simplexLocalNormSq w (gTil ω) ∂μP ≤ v) := by rfl

/-- Coordinate $\ell_\infty$ box $\mathbb{B}_b^\iota = \{x \in \mathbb{R}^\iota \mid
\forall i,\; |x_i| \le b\}$ inside `EuclideanSpace ℝ ι`. -/
def linfBox (ι : Type*) (b : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i : ι, |x i| ≤ b}

theorem linfBox_def (ι : Type*) (b : ℝ) :
    linfBox ι b = {x : EuclideanSpace ℝ ι | ∀ i : ι, |x i| ≤ b} := by rfl

@[simp]
theorem mem_linfBox_iff {ι : Type*} {b : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ linfBox ι b ↔ ∀ i : ι, |x i| ≤ b := by rfl

/-- Probability simplex $\Delta^\kappa$ embedded in `EuclideanSpace ℝ κ`. -/
def euclidSimplex (κ : Type*) [Fintype κ] : Set (EuclideanSpace ℝ κ) :=
  {y | IsProbDist (WithLp.ofLp y)}

theorem euclidSimplex_def (κ : Type*) [Fintype κ] :
    euclidSimplex κ = {y : EuclideanSpace ℝ κ | IsProbDist (WithLp.ofLp y)} := by rfl

@[simp]
theorem mem_euclidSimplex_iff {κ : Type*} [Fintype κ] {y : EuclideanSpace ℝ κ} :
    y ∈ euclidSimplex κ ↔ IsProbDist (WithLp.ofLp y) := by rfl

/-- Uniform distribution $(1/|\kappa|, \dots, 1/|\kappa|)$ in `EuclideanSpace ℝ κ`. -/
def uniformEuclidSimplex (κ : Type*) [Fintype κ] : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹

theorem uniformEuclidSimplex_def (κ : Type*) [Fintype κ] :
    uniformEuclidSimplex κ = WithLp.toLp 2 fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹ := by rfl

@[simp]
theorem uniformEuclidSimplex_apply {κ : Type*} [Fintype κ] (j : κ) :
    uniformEuclidSimplex κ j = (Fintype.card κ : ℝ)⁻¹ := by rfl

/-- An $\ell_\infty$-$\ell_1$ convex-concave min-max problem (`eq:convconc`, `main.tex`
lines 829–834): $\min_{x \in \mathbb{B}_b^n} \max_{y \in \Delta^m} f(x,y)$ where
$f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$ is differentiable, convex in $x$, and
concave in $y$. -/
def IsLinfL1ConvexConcaveProblem {ι κ : Type*} (b : ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) : Prop :=
  0 ≤ b ∧
    Differentiable ℝ (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ f z.fst z.snd) ∧
    (∀ y : EuclideanSpace ℝ κ, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
    (∀ x : EuclideanSpace ℝ ι, ConcaveOn ℝ Set.univ (fun y ↦ f x y))

theorem isLinfL1ConvexConcaveProblem_def {ι κ : Type*} (b : ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) :
    IsLinfL1ConvexConcaveProblem b f =
      (0 ≤ b ∧
        Differentiable ℝ
          (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ f z.fst z.snd) ∧
        (∀ y : EuclideanSpace ℝ κ, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
        (∀ x : EuclideanSpace ℝ ι, ConcaveOn ℝ Set.univ (fun y ↦ f x y))) := by rfl

@[simp]
theorem isLinfL1ConvexConcaveProblem_iff {ι κ : Type*} {b : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} :
    IsLinfL1ConvexConcaveProblem b f ↔
      0 ≤ b ∧
        Differentiable ℝ
          (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ f z.fst z.snd) ∧
        (∀ y : EuclideanSpace ℝ κ, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
        (∀ x : EuclideanSpace ℝ ι, ConcaveOn ℝ Set.univ (fun y ↦ f x y)) := by rfl

/-- Saddle gradient operator
$G(x,y) = (\nabla_x f(x,y), -\nabla_y f(x,y))$ (`main.tex` line 836). -/
def minmaxSaddleOp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  WithLp.toLp 2 (gradient (fun x ↦ f x z.snd) z.fst, -gradient (fun y ↦ f z.fst y) z.snd)

theorem minmaxSaddleOp_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    minmaxSaddleOp f z =
      WithLp.toLp 2
        (gradient (fun x ↦ f x z.snd) z.fst, -gradient (fun y ↦ f z.fst y) z.snd) := by rfl

@[simp]
theorem minmaxSaddleOp_fst {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    (minmaxSaddleOp f z).fst = gradient (fun x ↦ f x z.snd) z.fst := by rfl

@[simp]
theorem minmaxSaddleOp_snd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    (minmaxSaddleOp f z).snd = -gradient (fun y ↦ f z.fst y) z.snd := by rfl

/-- Pointwise saddle gap $\mathrm{gap}(z; u) = f(z^x, u^y) - f(u^x, z^y)$ (`main.tex` line 845). -/
def minmaxPointwiseGap {ι κ : Type*}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z u : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) : ℝ :=
  f z.fst u.snd - f u.fst z.snd

theorem minmaxPointwiseGap_def {ι κ : Type*}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z u : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    minmaxPointwiseGap f z u = f z.fst u.snd - f u.fst z.snd := by rfl

@[simp]
theorem minmaxPointwiseGap_apply {ι κ : Type*}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z u : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    minmaxPointwiseGap f z u = f z.fst u.snd - f u.fst z.snd := by rfl

/-- Duality gap $\mathrm{Gap}(x,y) = \sup_{y' \in \Delta^\kappa} f(x,y') -
\inf_{x' \in \mathbb{B}_b^\iota} f(x',y)$ for the $\ell_\infty$-$\ell_1$ min-max problem
(`eq:convconc`, `lemma:Gap`). -/
def minmaxGap {ι κ : Type*} [Fintype κ] (b : ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) : ℝ :=
  sSup ((fun y' ↦ f z.fst y') '' euclidSimplex κ) -
    sInf ((fun x' ↦ f x' z.snd) '' linfBox ι b)

theorem minmaxGap_def {ι κ : Type*} [Fintype κ] (b : ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    minmaxGap b f z =
      sSup ((fun y' ↦ f z.fst y') '' euclidSimplex κ) -
        sInf ((fun x' ↦ f x' z.snd) '' linfBox ι b) := by rfl

end BoundedEstimatorsAndConvConc

end Papers.arxiv_2505_21639

end
