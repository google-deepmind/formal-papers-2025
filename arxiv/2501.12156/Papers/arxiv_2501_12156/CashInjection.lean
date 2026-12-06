module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Stella, Dario Bauso, Franco
   Blanchini, and Patrizio Colaneri, "Characterization of Invariance, Periodic Solutions and
   Optimization of Dynamic Financial Networks", arXiv:2501.12156 (v1),
   https://arxiv.org/abs/2501.12156. Original paper copyright (c) 2025 Leonardo Stella, Dario
   Bauso, Franco Blanchini, and Patrizio Colaneri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2501_12156.Defs

/-!
# Dynamic Financial Networks: Minimal Cash Injection and Asset Allocation Optimization

This module formalizes Section VI of the paper on minimal cash injection and dynamic asset
allocation for bringing a financial network with failing organizations into the maximal positive
invariant region $\mathcal{M}^+$ of the healthy orthant $\mathcal{X}^0$.

We define the maximal positive invariant region $\mathcal{M}^+$ of the healthy orthant
$\mathcal{X}^0$ under the shifted state dynamics $x(t + 1) = C x(t) + r - B \phi(x(t))$, prove its
forward invariance and maximality among subsets of $\mathcal{X}^0$, and show that
$\mathcal{M}^+ = \mathcal{X}^0$ if and only if $r \ge 0$. We then formalize the minimal cash
injection optimization problem
$$\min_v \mathbb{1}_n^\top v \quad \text{s.t.} \quad x + v \in \mathcal{M}^+,$$
its closed-form solution for lower-bounded regions $\{y \mid b \le y\}$ (including
$\mathcal{M}^+ = \mathcal{X}^0$), and the $10$-dimensional numerical sample pair $(x(0), v)$.

Next, we formalize the step-by-step asset allocation optimization problem over
$D \in \mathbb{R}^{n \times m}$ with objective $\|Dp - v\|_2 + \|\mathbb{1}_n^\top D\|_2$ and
constraints $\mathbb{1}_n^\top D \le \mathbb{1}_m^\top$, $D \ge 0$, and
$(I_n - C)^{-1} Dp - \underline{V} > 0$, proving the algebraic identity
$$(I_n - C)^{-1}\bigl((C - I_n)\underline{V} + Dp\bigr) = (I_n - C)^{-1} Dp - \underline{V}$$
that connects the equilibrium constraint to the existence and positivity of the healthy-orthant
equilibrium $\overline{x}^{[0]}$. Finally, we formalize the state-and-investment update step of the
iterative cash-injection algorithm and the $10$-organization uniform cross-holding network example
$C = \frac{1}{n + 2}(\mathbb{1}_n \mathbb{1}_n^\top - I_n)$.

## Main declarations

* `Papers.arxiv_2501_12156.maximalPositiveInvariantRegion`: the maximal positive invariant region
  $\mathcal{M}^+ = \{x_0 \in \mathbb{R}^n \mid \forall t \ge 0,\, x(t) \ge 0\}$ of the healthy
  orthant $\mathcal{X}^0$.
* `Papers.arxiv_2501_12156.maximalPositiveInvariantRegion_subset_closedOrthant_zero`,
  `Papers.arxiv_2501_12156.isForwardInvariant_maximalPositiveInvariantRegion`,
  `Papers.arxiv_2501_12156.maximalPositiveInvariantRegion_maximal`,
  `Papers.arxiv_2501_12156.maximalPositiveInvariantRegion_eq_closedOrthant_zero_iff`: inclusion in
  $\mathcal{X}^0$, forward invariance, maximality, and characterization of
  $\mathcal{M}^+ = \mathcal{X}^0 \leftrightarrow r \ge 0$.
* `Papers.arxiv_2501_12156.totalCashInjection`,
  `Papers.arxiv_2501_12156.IsFeasibleCashInjection`,
  `Papers.arxiv_2501_12156.IsMinimalCashInjection`: the linear objective $\mathbb{1}_n^\top v$,
  feasibility $x + v \in \mathcal{M}^+$, and optimality of a cash injection vector $v$.
* `Papers.arxiv_2501_12156.isMinimalCashInjection_lowerBox`,
  `Papers.arxiv_2501_12156.isMinimalCashInjection_closedOrthant_zero`: closed-form minimal cash
  injection $v = b - x$ for $\{y \mid b \le y\}$ and $v = -x$ for $\mathcal{X}^0$.
* `Papers.arxiv_2501_12156.sampleX0`, `Papers.arxiv_2501_12156.sampleV`,
  `Papers.arxiv_2501_12156.sampleX0_add_sampleV_nonneg`: the $10$-dimensional numerical sample
  initial state $x(0)$ and cash injection $v$ satisfying $x(0) + v \ge 0$.
* `Papers.arxiv_2501_12156.l2Norm`,
  `Papers.arxiv_2501_12156.assetAllocationObjective`: Euclidean $\ell_2$ norm and step-by-step
  objective $\|Dp - v\|_2 + \|\mathbb{1}_n^\top D\|_2$.
* `Papers.arxiv_2501_12156.HasColSumsAtMostOne`, `Matrix.IsEntrywiseNonneg`,
  `Papers.arxiv_2501_12156.SatisfiesEquilibriumConstraint`,
  `Papers.arxiv_2501_12156.IsFeasibleAssetMatrix`: the three constraints on the asset allocation
  matrix $D$ and their conjunction.
* `Papers.arxiv_2501_12156.inv_one_sub_mulVec_driftVec_eq`,
  `Papers.arxiv_2501_12156.satisfiesEquilibriumConstraint_iff_pos_orthantEquilibriumX`,
  `Papers.arxiv_2501_12156.isEquilibriumX_and_mem_openOrthant_of_satisfiesEquilibriumConstraint`:
  equivalence between $(I_n - C)^{-1} Dp - \underline{V} > 0$ and strict positivity of the
  healthy-orthant equilibrium $\overline{x}^{[0]} = (I_n - C)^{-1} r > 0$.
* `Papers.arxiv_2501_12156.Alg1State`, `Papers.arxiv_2501_12156.alg1Step`,
  `Papers.arxiv_2501_12156.alg1Traj`: state-and-investment pair $(x(t), v(t))$ and single-step /
  multi-step updates of the iterative cash injection algorithm.
* `Papers.arxiv_2501_12156.uniformCrossHoldingMatrix`,
  `Papers.arxiv_2501_12156.uniformCrossHoldingMatrix_isCrossHoldingMatrix`,
  `Papers.arxiv_2501_12156.inv_one_sub_uniformCrossHoldingMatrix_mulVec_oneVec`: the uniform
  cross-holding matrix $C = \frac{1}{n + 2}(\mathbb{1}_n \mathbb{1}_n^\top - I_n)$, its
  cross-holding verification, and the closed-form identity
  $(I_n - C)^{-1} \mathbb{1}_n = \frac{n + 2}{3} \mathbb{1}_n$.
* `Papers.arxiv_2501_12156.ex3C`, `Papers.arxiv_2501_12156.ex3UbarV`,
  `Papers.arxiv_2501_12156.ex3p`, `Papers.arxiv_2501_12156.ex3β`,
  `Papers.arxiv_2501_12156.ex3SampleD_isFeasibleAssetMatrix`: parameters and feasibility witness
  for the $10$-organization numerical benchmark.

## Source correspondence

* Section VI (minimal cash injection problem, Eq. (14)–(15)):
  `Papers.arxiv_2501_12156.maximalPositiveInvariantRegion`,
  `Papers.arxiv_2501_12156.maximalPositiveInvariantRegion_subset_closedOrthant_zero`,
  `Papers.arxiv_2501_12156.isForwardInvariant_maximalPositiveInvariantRegion`,
  `Papers.arxiv_2501_12156.maximalPositiveInvariantRegion_maximal`,
  `Papers.arxiv_2501_12156.maximalPositiveInvariantRegion_eq_closedOrthant_zero_iff`,
  `Papers.arxiv_2501_12156.totalCashInjection`,
  `Papers.arxiv_2501_12156.IsFeasibleCashInjection`,
  `Papers.arxiv_2501_12156.IsMinimalCashInjection`,
  `Papers.arxiv_2501_12156.isMinimalCashInjection_lowerBox`,
  `Papers.arxiv_2501_12156.isMinimalCashInjection_closedOrthant_zero`,
  `Papers.arxiv_2501_12156.sampleX0`, `Papers.arxiv_2501_12156.sampleV`,
  `Papers.arxiv_2501_12156.sampleX0_add_sampleV_nonneg`.
* Section VI (step-by-step asset allocation problem, Eq. (16)–(19)):
  `Papers.arxiv_2501_12156.l2Norm`,
  `Papers.arxiv_2501_12156.assetAllocationObjective`,
  `Papers.arxiv_2501_12156.HasColSumsAtMostOne`, `Matrix.IsEntrywiseNonneg`,
  `Papers.arxiv_2501_12156.SatisfiesEquilibriumConstraint`,
  `Papers.arxiv_2501_12156.IsFeasibleAssetMatrix`,
  `Papers.arxiv_2501_12156.inv_one_sub_mulVec_driftVec_eq`,
  `Papers.arxiv_2501_12156.satisfiesEquilibriumConstraint_iff_pos_orthantEquilibriumX`,
  `Papers.arxiv_2501_12156.isEquilibriumX_and_mem_openOrthant_of_satisfiesEquilibriumConstraint`.
* Section VI (Algorithm 1):
  `Papers.arxiv_2501_12156.Alg1State`, `Papers.arxiv_2501_12156.alg1Step`,
  `Papers.arxiv_2501_12156.alg1Step_fst`, `Papers.arxiv_2501_12156.alg1Step_snd`,
  `Papers.arxiv_2501_12156.alg1Traj`.
* Section VI (Example 3):
  `Papers.arxiv_2501_12156.uniformCrossHoldingMatrix`,
  `Papers.arxiv_2501_12156.uniformCrossHoldingMatrix_apply_same`,
  `Papers.arxiv_2501_12156.uniformCrossHoldingMatrix_apply_ne`,
  `Papers.arxiv_2501_12156.uniformCrossHoldingMatrix_colSum`,
  `Papers.arxiv_2501_12156.uniformCrossHoldingMatrix_isCrossHoldingMatrix`,
  `Papers.arxiv_2501_12156.uniformCrossHoldingMatrix_mulVec_oneVec`,
  `Papers.arxiv_2501_12156.inv_one_sub_uniformCrossHoldingMatrix_mulVec_oneVec`,
  `Papers.arxiv_2501_12156.ex3C`, `Papers.arxiv_2501_12156.ex3UbarV`,
  `Papers.arxiv_2501_12156.ex3p`, `Papers.arxiv_2501_12156.ex3β`,
  `Papers.arxiv_2501_12156.ex3C_isCrossHoldingMatrix`,
  `Papers.arxiv_2501_12156.uniformSampleD_satisfiesEquilibriumConstraint`,
  `Papers.arxiv_2501_12156.ex3SampleD_isFeasibleAssetMatrix`.
-/

public section

namespace Papers.arxiv_2501_12156

open Matrix BigOperators

/-! ### Section VI: Maximal Positive Invariant Region and Minimal Cash Injection Problem -/

/-- The maximal positive invariant region $\mathcal{M}^+$ of the healthy orthant
$\mathcal{X}^0 = \{x \in \mathbb{R}^n \mid x \ge 0\}$ under the shifted state dynamics
$x(t + 1) = C x(t) + r - B \phi(x(t))$, consisting of all initial states $x_0 \in \mathbb{R}^n$
whose forward trajectory satisfies $x(t) \ge 0$ for all $t \in \mathbb{N}$. -/
def maximalPositiveInvariantRegion {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x₀ | ∀ t : ℕ, 0 ≤ shiftedTraj C r β x₀ t}

theorem maximalPositiveInvariantRegion_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) :
    maximalPositiveInvariantRegion C r β = {x₀ | ∀ t : ℕ, 0 ≤ shiftedTraj C r β x₀ t} := by rfl

@[simp, grind =]
theorem mem_maximalPositiveInvariantRegion_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {r β x₀ : Fin n → ℝ} :
    x₀ ∈ maximalPositiveInvariantRegion C r β ↔ ∀ t : ℕ, 0 ≤ shiftedTraj C r β x₀ t := by rfl

/-- Shifting the initial state of `shiftedTraj` by one step of `shiftedStep` advances the trajectory
time index by $1$. -/
theorem shiftedTraj_shiftedStep {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β x₀ : Fin n → ℝ) (t : ℕ) :
    shiftedTraj C r β (shiftedStep C r β x₀) t = shiftedTraj C r β x₀ (t + 1) := by
  induction t with
  | zero => rw [shiftedTraj_zero, shiftedTraj_succ, shiftedTraj_zero]
  | succ t ih => rw [shiftedTraj_succ, ih, ← shiftedTraj_succ]

/-- The maximal positive invariant region $\mathcal{M}^+$ is contained in the healthy orthant
$\mathcal{X}^0 = \{x \mid x \ge 0\}$. -/
theorem maximalPositiveInvariantRegion_subset_closedOrthant_zero {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (r β : Fin n → ℝ) :
    maximalPositiveInvariantRegion C r β ⊆ closedOrthant n 0 := by
  rw [closedOrthant_zero_eq]
  intro x₀ hx₀
  simpa using hx₀ 0

/-- The maximal positive invariant region $\mathcal{M}^+$ is forward invariant under the shifted
state update map `shiftedStep`. -/
theorem isForwardInvariant_maximalPositiveInvariantRegion {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (r β : Fin n → ℝ) :
    ∀ x ∈ maximalPositiveInvariantRegion C r β,
      shiftedStep C r β x ∈ maximalPositiveInvariantRegion C r β := by
  intro x hx
  rw [mem_maximalPositiveInvariantRegion_iff] at hx ⊢
  intro t
  rw [shiftedTraj_shiftedStep]
  exact hx (t + 1)

/-- Every forward-invariant subset $S \subseteq \mathcal{X}^0$ of the healthy orthant is contained
in $\mathcal{M}^+$. -/
theorem maximalPositiveInvariantRegion_maximal {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (r β : Fin n → ℝ) {S : Set (Fin n → ℝ)}
    (hS_sub : S ⊆ closedOrthant n 0) (hS_inv : ∀ x ∈ S, shiftedStep C r β x ∈ S) :
    S ⊆ maximalPositiveInvariantRegion C r β := by
  have hS_nonneg : ∀ x ∈ S, 0 ≤ x := by
    rw [closedOrthant_zero_eq] at hS_sub
    exact fun x hx ↦ hS_sub hx
  intro x₀ hx₀
  rw [mem_maximalPositiveInvariantRegion_iff]
  have hmem : ∀ t : ℕ, shiftedTraj C r β x₀ t ∈ S := by
    intro t
    induction t with
    | zero => simpa using hx₀
    | succ t ih =>
      rw [shiftedTraj_succ]
      exact hS_inv _ ih
  exact fun t ↦ hS_nonneg _ (hmem t)

/-- If $C \ge 0$ and $\beta \ge 0$, the maximal positive invariant region $\mathcal{M}^+$ is upward
closed: if $x \in \mathcal{M}^+$ and $x \le y$, then $y \in \mathcal{M}^+$. -/
theorem mem_maximalPositiveInvariantRegion_of_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (r : Fin n → ℝ) {β : Fin n → ℝ} (hβ : 0 ≤ β)
    {x y : Fin n → ℝ} (hx : x ∈ maximalPositiveInvariantRegion C r β) (hxy : x ≤ y) :
    y ∈ maximalPositiveInvariantRegion C r β := by
  rw [mem_maximalPositiveInvariantRegion_iff] at hx ⊢
  exact fun t ↦ le_trans (hx t) (shiftedTraj_mono hC r hβ hxy t)

/-- For a nonnegative matrix $C$, the maximal positive invariant region $\mathcal{M}^+$ coincides
with the entire healthy orthant $\mathcal{X}^0$ if and only if the drift vector satisfies
$r \ge 0$. -/
theorem maximalPositiveInvariantRegion_eq_closedOrthant_zero_iff {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j) (r β : Fin n → ℝ) :
    maximalPositiveInvariantRegion C r β = closedOrthant n 0 ↔ 0 ≤ r := by
  constructor
  · intro h
    have h0_orth : (0 : Fin n → ℝ) ∈ closedOrthant n 0 := by
      rw [closedOrthant_zero_eq]
      exact fun _ ↦ le_rfl
    have h0_mem : (0 : Fin n → ℝ) ∈ maximalPositiveInvariantRegion C r β := h.symm ▸ h0_orth
    have h1 := (mem_maximalPositiveInvariantRegion_iff.mp h0_mem) 1
    rw [shiftedTraj_succ, shiftedTraj_zero] at h1
    have hphi0 : phi (0 : Fin n → ℝ) = 0 := (phi_eq_zero_iff (0 : Fin n → ℝ)).mpr le_rfl
    intro i
    have h1i := h1 i
    rw [Pi.zero_apply, shiftedStep_apply, hphi0, mulVec_zero, Pi.zero_apply, zero_add, mul_zero,
      sub_zero] at h1i
    exact h1i
  · intro hr
    refine Set.Subset.antisymm
      (maximalPositiveInvariantRegion_subset_closedOrthant_zero C r β)
      (maximalPositiveInvariantRegion_maximal C r β Set.Subset.rfl ?_)
    rw [closedOrthant_zero_eq]
    intro x hx i
    have hphix : phi x = 0 := (phi_eq_zero_iff x).mpr hx
    rw [Pi.zero_apply, shiftedStep_apply, hphix, Pi.zero_apply, mul_zero, sub_zero]
    have hCx : 0 ≤ (C *ᵥ x) i := by simpa using mulVec_mono_of_nonneg hC hx i
    exact add_nonneg hCx (hr i)

/-- The total cash injection $\mathbb{1}_n^\top v = \sum_{i=1}^n v_i$ of an investment vector
$v \in \mathbb{R}^n$. -/
def totalCashInjection {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i

theorem totalCashInjection_def {n : ℕ} (v : Fin n → ℝ) :
    totalCashInjection v = ∑ i, v i := by rfl

/-- The total cash injection equals the dot product $\mathbb{1}_n^\top v$. -/
theorem totalCashInjection_eq_dotProduct_oneVec {n : ℕ} (v : Fin n → ℝ) :
    totalCashInjection v = oneVec n ⬝ᵥ v := by
  simp [totalCashInjection_def, dotProduct]

@[simp]
theorem totalCashInjection_zero (n : ℕ) : totalCashInjection (0 : Fin n → ℝ) = 0 := by
  simp [totalCashInjection]

@[simp]
theorem totalCashInjection_add {n : ℕ} (u v : Fin n → ℝ) :
    totalCashInjection (u + v) = totalCashInjection u + totalCashInjection v := by
  simp [totalCashInjection, Finset.sum_add_distrib]

@[simp]
theorem totalCashInjection_neg {n : ℕ} (v : Fin n → ℝ) :
    totalCashInjection (-v) = -totalCashInjection v := by
  simp [totalCashInjection]

@[simp]
theorem totalCashInjection_sub {n : ℕ} (u v : Fin n → ℝ) :
    totalCashInjection (u - v) = totalCashInjection u - totalCashInjection v := by
  simp [totalCashInjection, Finset.sum_sub_distrib]

@[simp]
theorem totalCashInjection_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    totalCashInjection (c • v) = c * totalCashInjection v := by
  simp [totalCashInjection, ← Finset.mul_sum]

theorem totalCashInjection_mono {n : ℕ} {u v : Fin n → ℝ} (huv : u ≤ v) :
    totalCashInjection u ≤ totalCashInjection v :=
  Finset.sum_le_sum fun i _ ↦ huv i

/-- A cash injection vector $v \in \mathbb{R}^n$ is feasible for state $x \in \mathbb{R}^n$ and
target invariant region $\mathcal{M}^+$ if $x + v \in \mathcal{M}^+$. -/
def IsFeasibleCashInjection {n : ℕ} (MPlus : Set (Fin n → ℝ)) (x v : Fin n → ℝ) : Prop :=
  x + v ∈ MPlus

@[simp, grind =]
theorem isFeasibleCashInjection_iff {n : ℕ} (MPlus : Set (Fin n → ℝ)) (x v : Fin n → ℝ) :
    IsFeasibleCashInjection MPlus x v ↔ x + v ∈ MPlus := by rfl

/-- A cash injection vector $v \in \mathbb{R}^n$ is a minimal cash injection for state
$x \in \mathbb{R}^n$ and target invariant region $\mathcal{M}^+$ if $x + v \in \mathcal{M}^+$ and
$\mathbb{1}_n^\top v \le \mathbb{1}_n^\top v'$ for every $v'$ satisfying
$x + v' \in \mathcal{M}^+$. -/
def IsMinimalCashInjection {n : ℕ} (MPlus : Set (Fin n → ℝ)) (x v : Fin n → ℝ) : Prop :=
  x + v ∈ MPlus ∧ ∀ v', x + v' ∈ MPlus → totalCashInjection v ≤ totalCashInjection v'

@[grind =]
theorem isMinimalCashInjection_iff {n : ℕ} (MPlus : Set (Fin n → ℝ)) (x v : Fin n → ℝ) :
    IsMinimalCashInjection MPlus x v ↔
      x + v ∈ MPlus ∧ ∀ v', x + v' ∈ MPlus → totalCashInjection v ≤ totalCashInjection v' := by rfl

theorem IsMinimalCashInjection.isFeasibleCashInjection {n : ℕ} {MPlus : Set (Fin n → ℝ)}
    {x v : Fin n → ℝ} (h : IsMinimalCashInjection MPlus x v) :
    IsFeasibleCashInjection MPlus x v := h.1

theorem IsMinimalCashInjection.totalCashInjection_le {n : ℕ} {MPlus : Set (Fin n → ℝ)}
    {x v v' : Fin n → ℝ} (h : IsMinimalCashInjection MPlus x v) (hv' : x + v' ∈ MPlus) :
    totalCashInjection v ≤ totalCashInjection v' := h.2 v' hv'

/-- Any two minimal cash injections for the same state $x$ and region $\mathcal{M}^+$ achieve the
same optimal total cash injection $\mathbb{1}_n^\top v$. -/
theorem IsMinimalCashInjection.totalCashInjection_eq {n : ℕ} {MPlus : Set (Fin n → ℝ)}
    {x v₁ v₂ : Fin n → ℝ} (h₁ : IsMinimalCashInjection MPlus x v₁)
    (h₂ : IsMinimalCashInjection MPlus x v₂) :
    totalCashInjection v₁ = totalCashInjection v₂ :=
  le_antisymm (h₁.2 v₂ h₂.1) (h₂.2 v₁ h₁.1)

/-- For any lower-bounded orthant region $\{y \in \mathbb{R}^n \mid b \le y\}$, the cash injection
$v = b - x$ is feasible ($x + v = b$) and minimizes $\mathbb{1}_n^\top v$. -/
theorem isMinimalCashInjection_lowerBox {n : ℕ} (b x : Fin n → ℝ) :
    IsMinimalCashInjection {y | b ≤ y} x (b - x) := by
  refine ⟨by simp, fun v' hv' ↦ totalCashInjection_mono fun i ↦ ?_⟩
  have hi : b i ≤ x i + v' i := hv' i
  simp only [Pi.sub_apply]
  linarith

/-- For the healthy orthant $\mathcal{X}^0 = \{y \in \mathbb{R}^n \mid 0 \le y\}$, the vector
$v = -x$ is a minimal cash injection bringing $x$ to $x + (-x) = 0 \in \mathcal{X}^0$. -/
theorem isMinimalCashInjection_closedOrthant_zero {n : ℕ} (x : Fin n → ℝ) :
    IsMinimalCashInjection (closedOrthant n 0) x (-x) := by
  rw [closedOrthant_zero_eq]
  simpa using isMinimalCashInjection_lowerBox 0 x

/-- When $C \ge 0$ and $r \ge 0$ (so that $\mathcal{M}^+ = \mathcal{X}^0$), the cash injection
$v = -x$ is a minimal cash injection into $\mathcal{M}^+$. -/
theorem isMinimalCashInjection_maximalPositiveInvariantRegion_of_nonneg_drift {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j) {r : Fin n → ℝ} (hr : 0 ≤ r)
    (β x : Fin n → ℝ) :
    IsMinimalCashInjection (maximalPositiveInvariantRegion C r β) x (-x) := by
  rw [(maximalPositiveInvariantRegion_eq_closedOrthant_zero_iff hC r β).mpr hr]
  exact isMinimalCashInjection_closedOrthant_zero x

/-- The $10$-dimensional sample initial state $x(0)$ with failing organizations from Section VI. -/
def sampleX0 : Fin 10 → ℝ :=
  ![-0.2943, -1.0177, -0.0024, 0.4985, -0.0982, 0.0954, -0.0425, 0.4426, -0.7542, -1.3096]

/-- The $10$-dimensional sample minimal cash injection vector $v$ corresponding to `sampleX0` in
Section VI. -/
def sampleV : Fin 10 → ℝ :=
  ![0.2943, 1.0177, 0.0024, -0.4985, 0.0982, -0.0954, 0.0425, 5.5322, 0.7542, 5.1135]

/-- The sample initial state `sampleX0` does not lie in the healthy orthant $\mathcal{X}^0$ because
several organizations have negative shifted equity (for example, $x_1(0) = -0.2943 < 0$). -/
theorem sampleX0_not_mem_closedOrthant_zero : sampleX0 ∉ closedOrthant 10 0 := by
  rw [closedOrthant_zero_eq, Set.mem_ofPred_eq]
  intro h
  have h0 := h 0
  norm_num [sampleX0] at h0

/-- Adding the cash injection `sampleV` to `sampleX0` makes every organization healthy:
$x(0) + v \ge 0$. -/
theorem sampleX0_add_sampleV_nonneg : 0 ≤ sampleX0 + sampleV := by
  intro i
  fin_cases i <;> norm_num [sampleX0, sampleV]

/-- After applying the cash injection `sampleV`, the shifted state `sampleX0 + sampleV` lies in the
healthy orthant $\mathcal{X}^0$. -/
theorem sampleX0_add_sampleV_mem_closedOrthant_zero :
    sampleX0 + sampleV ∈ closedOrthant 10 0 := by
  rw [closedOrthant_zero_eq]
  exact sampleX0_add_sampleV_nonneg

/-- The total cash injection $\mathbb{1}_{10}^\top v$ for `sampleV` equals $12.2611$. -/
theorem totalCashInjection_sampleV : totalCashInjection sampleV = 122611 / 10000 := by
  simp [totalCashInjection, Fin.sum_univ_succ, sampleV]
  norm_num

/-! ### Step-by-Step Asset Allocation Optimization Problem -/

/-- The Euclidean $\ell_2$ norm $\|u\|_2 = \sqrt{\sum_{i=1}^k u_i^2}$ of a vector
$u \in \mathbb{R}^k$. -/
noncomputable def l2Norm {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ i, (u i) ^ 2)

theorem l2Norm_def {k : ℕ} (u : Fin k → ℝ) :
    l2Norm u = Real.sqrt (∑ i, (u i) ^ 2) := by rfl

theorem l2Norm_nonneg {k : ℕ} (u : Fin k → ℝ) : 0 ≤ l2Norm u :=
  Real.sqrt_nonneg _

@[simp]
theorem l2Norm_zero (k : ℕ) : l2Norm (0 : Fin k → ℝ) = 0 := by
  simp [l2Norm]

@[simp]
theorem l2Norm_neg {k : ℕ} (u : Fin k → ℝ) : l2Norm (-u) = l2Norm u := by
  simp [l2Norm]

@[simp]
theorem l2Norm_eq_zero_iff {k : ℕ} (u : Fin k → ℝ) : l2Norm u = 0 ↔ u = 0 := by
  rw [l2Norm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (u i))]
  simp [funext_iff]

/-- The $j$-th component of the row-vector product $\mathbb{1}_n^\top D$ is the $j$-th column sum
$\sum_{i=1}^n D_{ij}$ of $D$. -/
@[simp, grind =]
theorem vecMul_oneVec_apply {n m : ℕ} (D : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    Matrix.vecMul (oneVec n) D j = ∑ i, D i j := by
  simp [Matrix.vecMul, dotProduct]

/-- The step-by-step asset allocation objective function
$\|D p - v\|_2 + \|\mathbb{1}_n^\top D\|_2$. -/
noncomputable def assetAllocationObjective {n m : ℕ} (p : Fin m → ℝ) (v : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  l2Norm (D *ᵥ p - v) + l2Norm (Matrix.vecMul (oneVec n) D)

theorem assetAllocationObjective_def {n m : ℕ} (p : Fin m → ℝ) (v : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) :
    assetAllocationObjective p v D =
      l2Norm (D *ᵥ p - v) + l2Norm (Matrix.vecMul (oneVec n) D) := by rfl

theorem assetAllocationObjective_nonneg {n m : ℕ} (p : Fin m → ℝ) (v : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ assetAllocationObjective p v D :=
  add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)

/-- Column-sum constraint $\mathbb{1}_n^\top D \le \mathbb{1}_m^\top$ requiring each column of the
asset allocation matrix $D \in \mathbb{R}^{n \times m}$ to sum to at most $1$. -/
def HasColSumsAtMostOne {n m : ℕ} (D : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ j, ∑ i, D i j ≤ 1

@[simp, grind =]
theorem hasColSumsAtMostOne_iff {n m : ℕ} (D : Matrix (Fin n) (Fin m) ℝ) :
    HasColSumsAtMostOne D ↔ ∀ j, ∑ i, D i j ≤ 1 := by rfl

/-- The column-sum constraint `HasColSumsAtMostOne D` is equivalent to the vector inequality
$\mathbb{1}_n^\top D \le \mathbb{1}_m^\top$. -/
theorem hasColSumsAtMostOne_iff_vecMul_oneVec_le {n m : ℕ} (D : Matrix (Fin n) (Fin m) ℝ) :
    HasColSumsAtMostOne D ↔ Matrix.vecMul (oneVec n) D ≤ oneVec m := by
  simp [HasColSumsAtMostOne, Pi.le_def]

/-- Equilibrium positivity constraint $(I_n - C)^{-1} D p - \underline{V} > 0$ on the asset
allocation matrix $D \in \mathbb{R}^{n \times m}$. -/
def SatisfiesEquilibriumConstraint {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin m → ℝ) (ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ i, 0 < (((1 - C)⁻¹ *ᵥ (D *ᵥ p) : Fin n → ℝ) - ubarV) i

@[simp, grind =]
theorem satisfiesEquilibriumConstraint_iff {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin m → ℝ) (ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) :
    SatisfiesEquilibriumConstraint C p ubarV D ↔
      ∀ i, 0 < (((1 - C)⁻¹ *ᵥ (D *ᵥ p) : Fin n → ℝ) - ubarV) i := by rfl

/-- An asset allocation matrix $D \in \mathbb{R}^{n \times m}$ is feasible for the step-by-step
optimization problem if its column sums are at most $1$, its entries are nonnegative, and it
satisfies the strict equilibrium positivity constraint $(I_n - C)^{-1} D p - \underline{V} > 0$. -/
def IsFeasibleAssetMatrix {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin m → ℝ) (ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  HasColSumsAtMostOne D ∧ D.IsEntrywiseNonneg ∧ SatisfiesEquilibriumConstraint C p ubarV D

@[grind =]
theorem isFeasibleAssetMatrix_iff {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin m → ℝ) (ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) :
    IsFeasibleAssetMatrix C p ubarV D ↔
      HasColSumsAtMostOne D ∧ D.IsEntrywiseNonneg ∧ SatisfiesEquilibriumConstraint C p ubarV D := by
  rfl

theorem IsFeasibleAssetMatrix.hasColSumsAtMostOne {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin m → ℝ} {ubarV : Fin n → ℝ} {D : Matrix (Fin n) (Fin m) ℝ}
    (h : IsFeasibleAssetMatrix C p ubarV D) : HasColSumsAtMostOne D := h.1

theorem IsFeasibleAssetMatrix.isEntrywiseNonneg {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin m → ℝ} {ubarV : Fin n → ℝ} {D : Matrix (Fin n) (Fin m) ℝ}
    (h : IsFeasibleAssetMatrix C p ubarV D) : D.IsEntrywiseNonneg := h.2.1

theorem IsFeasibleAssetMatrix.satisfiesEquilibriumConstraint {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {p : Fin m → ℝ} {ubarV : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin m) ℝ}
    (h : IsFeasibleAssetMatrix C p ubarV D) : SatisfiesEquilibriumConstraint C p ubarV D := h.2.2

/-- For a cross-holding matrix $C$ and drift vector $r = (C - I_n)\underline{V} + D p$,
$(I_n - C)^{-1} r = (I_n - C)^{-1} D p - \underline{V}$. -/
theorem inv_one_sub_mulVec_driftVec_eq {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (ubarV : Fin n → ℝ) :
    (1 - C)⁻¹ *ᵥ driftVec C D p ubarV = (1 - C)⁻¹ *ᵥ (D *ᵥ p) - ubarV := by
  have hsub : (C - 1) *ᵥ ubarV = -((1 - C) *ᵥ ubarV) := by
    rw [← neg_mulVec, neg_sub]
  rw [driftVec_def, mulVec_add, hsub, mulVec_neg, inv_one_sub_mulVec_one_sub hC, neg_add_eq_sub]

/-- For a cross-holding matrix $C$, the healthy-orthant candidate shifted equilibrium
$\overline{x}^{[0]} = (I_n - C)^{-1} r$ with drift $r = (C - I_n)\underline{V} + D p$ equals
$(I_n - C)^{-1} D p - \underline{V}$. -/
theorem orthantEquilibriumX_zero_driftVec_eq {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) :
    orthantEquilibriumX C (driftVec C D p ubarV) β 0 =
      (1 - C)⁻¹ *ᵥ (D *ᵥ p) - ubarV := by
  rw [orthantEquilibriumX_def, phiVec_zero, mulVec_zero, sub_zero,
    inv_one_sub_mulVec_driftVec_eq hC]

/-- For a cross-holding matrix $C$, the optimization constraint
$(I_n - C)^{-1} D p - \underline{V} > 0$ holds if and only if the healthy-orthant candidate
equilibrium $\overline{x}^{[0]}$ is strictly positive in every component. -/
theorem satisfiesEquilibriumConstraint_iff_pos_orthantEquilibriumX {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) :
    SatisfiesEquilibriumConstraint C p ubarV D ↔
      ∀ i, 0 < orthantEquilibriumX C (driftVec C D p ubarV) β 0 i := by
  rw [satisfiesEquilibriumConstraint_iff, orthantEquilibriumX_zero_driftVec_eq hC]

/-- When $D$ satisfies the equilibrium constraint $(I_n - C)^{-1} D p - \underline{V} > 0$, the
healthy-orthant candidate $\overline{x}^{[0]}$ is a genuine equilibrium of the shifted state
dynamics and lies in the open positive orthant $\mathrm{int}(\mathcal{X}^0)$ (so that it is locally
asymptotically stable). -/
theorem isEquilibriumX_and_mem_openOrthant_of_satisfiesEquilibriumConstraint {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    {D : Matrix (Fin n) (Fin m) ℝ} {p : Fin m → ℝ} (β : Fin n → ℝ) {ubarV : Fin n → ℝ}
    (hD : SatisfiesEquilibriumConstraint C p ubarV D) :
    IsEquilibriumX C (driftVec C D p ubarV) β
      (orthantEquilibriumX C (driftVec C D p ubarV) β 0) ∧
    orthantEquilibriumX C (driftVec C D p ubarV) β 0 ∈ openOrthant n 0 := by
  have hopen : orthantEquilibriumX C (driftVec C D p ubarV) β 0 ∈ openOrthant n 0 := by
    rw [mem_openOrthant_iff, signDiag_zero, one_mulVec]
    exact (satisfiesEquilibriumConstraint_iff_pos_orthantEquilibriumX hC D p β ubarV).mp hD
  have hswitch : orthantEquilibriumX C (driftVec C D p ubarV) β 0 ∈ switchOrthant n 0 :=
    openOrthant_subset_switchOrthant n 0 hopen
  exact ⟨(isEquilibriumX_iff_eq_orthantEquilibriumX hC (driftVec C D p ubarV) β hswitch).mpr rfl,
    hopen⟩

/-! ### Iterative Cash-Injection and Asset-Allocation Algorithm -/

/-- State pair $(x(t), v(t)) \in \mathbb{R}^n \times \mathbb{R}^n$ of the iterative cash injection
algorithm, tracking the current shifted state $x(t)$ and remaining target investment $v(t)$. -/
abbrev Alg1State (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- One iteration of the cash-injection loop body: given the chosen asset matrix $D$ at the current
step, update the state to $x(t + 1) = C x(t) + r - B \phi(x(t))$ with
$r = (C - I_n)\underline{V} + D p$, and update the remaining investment via
$v \leftarrow v - x(t + 1)$. -/
noncomputable def alg1Step {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) (st : Alg1State n) : Alg1State n :=
  let xNext := shiftedStep C (driftVec C D p ubarV) β st.1
  (xNext, st.2 - xNext)

theorem alg1Step_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) (st : Alg1State n) :
    alg1Step C p β ubarV D st =
      (shiftedStep C (driftVec C D p ubarV) β st.1,
        st.2 - shiftedStep C (driftVec C D p ubarV) β st.1) := by rfl

@[simp, grind =]
theorem alg1Step_fst {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) (st : Alg1State n) :
    (alg1Step C p β ubarV D st).1 = shiftedStep C (driftVec C D p ubarV) β st.1 := by rfl

@[simp, grind =]
theorem alg1Step_snd {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) (st : Alg1State n) :
    (alg1Step C p β ubarV D st).2 = st.2 - shiftedStep C (driftVec C D p ubarV) β st.1 := by rfl

/-- Multi-step execution of the cash-injection algorithm driven by a sequence of asset allocation
matrices $D(0), D(1), \dots$. -/
noncomputable def alg1Traj {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (DSeq : ℕ → Matrix (Fin n) (Fin m) ℝ) (st₀ : Alg1State n) :
    ℕ → Alg1State n
  | 0 => st₀
  | t + 1 => alg1Step C p β ubarV (DSeq t) (alg1Traj C p β ubarV DSeq st₀ t)

@[simp, grind =]
theorem alg1Traj_zero {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (DSeq : ℕ → Matrix (Fin n) (Fin m) ℝ) (st₀ : Alg1State n) :
    alg1Traj C p β ubarV DSeq st₀ 0 = st₀ := by rfl

@[simp, grind =]
theorem alg1Traj_succ {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (DSeq : ℕ → Matrix (Fin n) (Fin m) ℝ) (st₀ : Alg1State n) (t : ℕ) :
    alg1Traj C p β ubarV DSeq st₀ (t + 1) =
      alg1Step C p β ubarV (DSeq t) (alg1Traj C p β ubarV DSeq st₀ t) := by rfl

/-- For a constant asset matrix $D$, the state component of `alg1Traj` coincides with the shifted
state trajectory `shiftedTraj`. -/
theorem alg1Traj_const_fst {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (D : Matrix (Fin n) (Fin m) ℝ) (st₀ : Alg1State n) (t : ℕ) :
    (alg1Traj C p β ubarV (fun _ ↦ D) st₀ t).1 =
      shiftedTraj C (driftVec C D p ubarV) β st₀.1 t := by
  induction t with
  | zero => rw [alg1Traj_zero, shiftedTraj_zero]
  | succ t ih => rw [alg1Traj_succ, alg1Step_fst, ih, shiftedTraj_succ]

/-- After $t$ iterations of `alg1Traj`, the remaining investment vector equals the initial
investment $v(0)$ minus the sum of the updated states $\sum_{s=0}^{t-1} x(s + 1)$. -/
theorem alg1Traj_snd_eq {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (DSeq : ℕ → Matrix (Fin n) (Fin m) ℝ) (st₀ : Alg1State n) (t : ℕ) :
    (alg1Traj C p β ubarV DSeq st₀ t).2 =
      st₀.2 - ∑ s ∈ Finset.range t, (alg1Traj C p β ubarV DSeq st₀ (s + 1)).1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ← ih]
    rfl

/-! ### Uniform Cross-Holding Network and 10-Organization Benchmark -/

/-- The $n \times n$ uniform cross-holding matrix
$C = \frac{1}{n + 2}(\mathbb{1}_n \mathbb{1}_n^\top - I_n)$, whose diagonal entries are $0$ and
off-diagonal entries are $\frac{1}{n + 2}$. -/
noncomputable def uniformCrossHoldingMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 : ℝ) / ((n : ℝ) + 2)) • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1)

theorem uniformCrossHoldingMatrix_def (n : ℕ) :
    uniformCrossHoldingMatrix n =
      ((1 : ℝ) / ((n : ℝ) + 2)) • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1) := by rfl

@[simp, grind =]
theorem uniformCrossHoldingMatrix_apply_same {n : ℕ} (i : Fin n) :
    uniformCrossHoldingMatrix n i i = 0 := by
  simp [uniformCrossHoldingMatrix]

@[simp, grind =]
theorem uniformCrossHoldingMatrix_apply_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    uniformCrossHoldingMatrix n i j = 1 / ((n : ℝ) + 2) := by
  simp [uniformCrossHoldingMatrix, Matrix.one_apply_ne hij]

theorem uniformCrossHoldingMatrix_apply_pos {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    0 < uniformCrossHoldingMatrix n i j := by
  rw [uniformCrossHoldingMatrix_apply_ne hij]
  positivity

theorem uniformCrossHoldingMatrix_apply_nonneg {n : ℕ} (i j : Fin n) :
    0 ≤ uniformCrossHoldingMatrix n i j := by
  by_cases hij : i = j
  · subst hij; simp
  · exact le_of_lt (uniformCrossHoldingMatrix_apply_pos hij)

/-- Every column of `uniformCrossHoldingMatrix n` sums to $\frac{n - 1}{n + 2}$. -/
theorem uniformCrossHoldingMatrix_colSum {n : ℕ} (j : Fin n) :
    ∑ i : Fin n, uniformCrossHoldingMatrix n i j = ((n : ℝ) - 1) / ((n : ℝ) + 2) := by
  have hone : (∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Matrix.one_apply_ne hij
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hterm : ∀ i : Fin n,
      uniformCrossHoldingMatrix n i j =
        (1 / ((n : ℝ) + 2)) * (1 - (1 : Matrix (Fin n) (Fin n) ℝ) i j) := fun i ↦ rfl
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hone]
  ring

/-- Every row of `uniformCrossHoldingMatrix n` sums to $\frac{n - 1}{n + 2}$. -/
theorem uniformCrossHoldingMatrix_rowSum {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, uniformCrossHoldingMatrix n i j = ((n : ℝ) - 1) / ((n : ℝ) + 2) := by
  have hone : (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact Matrix.one_apply_ne (Ne.symm hji)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hterm : ∀ j : Fin n,
      uniformCrossHoldingMatrix n i j =
        (1 / ((n : ℝ) + 2)) * (1 - (1 : Matrix (Fin n) (Fin n) ℝ) i j) := fun j ↦ rfl
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hone]
  ring

/-- For every $n \in \mathbb{N}$, `uniformCrossHoldingMatrix n` is a valid cross-holding matrix
($C_{ij} \ge 0$, $C_{ii} = 0$, and column sums $\frac{n - 1}{n + 2} < 1$). -/
theorem uniformCrossHoldingMatrix_isCrossHoldingMatrix (n : ℕ) :
    IsCrossHoldingMatrix (uniformCrossHoldingMatrix n) := by
  rw [isCrossHoldingMatrix_iff]
  refine ⟨uniformCrossHoldingMatrix_apply_nonneg, uniformCrossHoldingMatrix_apply_same, fun j ↦ ?_⟩
  rw [uniformCrossHoldingMatrix_colSum j, div_lt_iff₀ (by positivity)]
  linarith

/-- The all-ones vector $\mathbb{1}_n$ is an eigenvector of `uniformCrossHoldingMatrix n` with
eigenvalue $\frac{n - 1}{n + 2}$. -/
theorem uniformCrossHoldingMatrix_mulVec_oneVec (n : ℕ) :
    uniformCrossHoldingMatrix n *ᵥ oneVec n = (((n : ℝ) - 1) / ((n : ℝ) + 2)) • oneVec n := by
  ext i
  simp [mulVec, dotProduct, uniformCrossHoldingMatrix_rowSum]

/-- Multiplication of $\mathbb{1}_n$ by $I_n - C$ scales $\mathbb{1}_n$ by $\frac{3}{n + 2}$. -/
theorem one_sub_uniformCrossHoldingMatrix_mulVec_oneVec (n : ℕ) :
    (1 - uniformCrossHoldingMatrix n) *ᵥ oneVec n = (3 / ((n : ℝ) + 2)) • oneVec n := by
  ext i
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, uniformCrossHoldingMatrix_mulVec_oneVec]
  simp only [Pi.smul_apply, oneVec_apply, smul_eq_mul, mul_one]
  have hne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Multiplication of $\mathbb{1}_n$ by $(I_n - C)^{-1}$ scales $\mathbb{1}_n$ by
$\frac{n + 2}{3}$. -/
theorem inv_one_sub_uniformCrossHoldingMatrix_mulVec_oneVec (n : ℕ) :
    (1 - uniformCrossHoldingMatrix n)⁻¹ *ᵥ oneVec n = (((n : ℝ) + 2) / 3) • oneVec n := by
  have hC := uniformCrossHoldingMatrix_isCrossHoldingMatrix n
  apply mulVec_one_sub_injective hC
  rw [one_sub_mulVec_inv_one_sub hC, mulVec_smul,
    one_sub_uniformCrossHoldingMatrix_mulVec_oneVec, smul_smul]
  have hne : (n : ℝ) + 2 ≠ 0 := by positivity
  have hmul : ((n : ℝ) + 2) / 3 * (3 / ((n : ℝ) + 2)) = 1 := by
    field_simp
  rw [hmul, one_smul]

/-- The $10 \times 10$ uniform cross-holding matrix
$C = \frac{1}{12}(\mathbb{1}_{10} \mathbb{1}_{10}^\top - I_{10})$ from the numerical example in
Section VI. -/
noncomputable def ex3C : Matrix (Fin 10) (Fin 10) ℝ :=
  uniformCrossHoldingMatrix 10

/-- The threshold vector $\underline{V} = 0.5\,\mathbb{1}_{10}$ from the numerical example in
Section VI. -/
noncomputable def ex3UbarV : Fin 10 → ℝ :=
  (1 / 2 : ℝ) • oneVec 10

/-- The external asset price vector $p = \mathbb{1}_{10}$ from the numerical example in
Section VI. -/
def ex3p : Fin 10 → ℝ :=
  oneVec 10

/-- The failure-cost vector $\beta = 0.4\,\mathbb{1}_{10}$
(so $B = \mathrm{diag}(\beta) = 0.4 I_{10}$) from the numerical example in Section VI. -/
noncomputable def ex3β : Fin 10 → ℝ :=
  (2 / 5 : ℝ) • oneVec 10

/-- The diagonal failure-cost matrix $B = \mathrm{diag}(\beta)$ in the numerical example equals
$0.4 I_{10}$. -/
theorem ex3_failureMatrix :
    failureMatrix ex3β = (2 / 5 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  ext i j
  rw [failureMatrix_def, ex3β]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem ex3C_isCrossHoldingMatrix : IsCrossHoldingMatrix ex3C :=
  uniformCrossHoldingMatrix_isCrossHoldingMatrix 10

@[simp]
theorem ex3C_apply_same (i : Fin 10) : ex3C i i = 0 :=
  uniformCrossHoldingMatrix_apply_same i

theorem ex3C_apply_ne {i j : Fin 10} (hij : i ≠ j) : ex3C i j = 1 / 12 := by
  rw [ex3C, uniformCrossHoldingMatrix_apply_ne hij]
  norm_num

theorem ex3C_colSum (j : Fin 10) : ∑ i : Fin 10, ex3C i j = 3 / 4 := by
  rw [ex3C, uniformCrossHoldingMatrix_colSum j]
  norm_num

theorem inv_one_sub_ex3C_mulVec_oneVec :
    (1 - ex3C)⁻¹ *ᵥ oneVec 10 = (4 : ℝ) • oneVec 10 := by
  rw [ex3C, inv_one_sub_uniformCrossHoldingMatrix_mulVec_oneVec]
  norm_num

/-- A concrete feasible asset allocation matrix $D = \frac{1}{5} I_{10}$ for the $10$-organization
benchmark in Section VI. -/
noncomputable def ex3SampleD : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 5 : ℝ) • 1

theorem ex3SampleD_hasColSumsAtMostOne : HasColSumsAtMostOne ex3SampleD := by
  intro j
  have hone : (∑ i : Fin 10, (1 : Matrix (Fin 10) (Fin 10) ℝ) i j) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Matrix.one_apply_ne hij
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hterm : ∀ i : Fin 10, ex3SampleD i j = (1 / 5 : ℝ) * (1 : Matrix (Fin 10) (Fin 10) ℝ) i j :=
    fun i ↦ rfl
  simp_rw [hterm, ← Finset.mul_sum, hone]
  norm_num

theorem ex3SampleD_isEntrywiseNonneg : ex3SampleD.IsEntrywiseNonneg := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp [ex3SampleD]
  · simp [ex3SampleD, Matrix.one_apply_ne hij]

/-- For $n \ge 6$, the uniform asset matrix $\frac{1}{5} I_n$ satisfies the equilibrium
positivity constraint $(I_n - C)^{-1} D p - \underline{V} > 0$ for the uniform benchmark with
$C = \frac{1}{n + 2}(\mathbb{1}_n\mathbb{1}_n^\top - I_n)$, $p = \mathbb{1}_n$, and
$\underline{V} = 0.5\,\mathbb{1}_n$. -/
theorem uniformSampleD_satisfiesEquilibriumConstraint {n : ℕ} (hn : 6 ≤ n) :
    SatisfiesEquilibriumConstraint (uniformCrossHoldingMatrix n) (oneVec n)
      ((1 / 2 : ℝ) • oneVec n) ((1 / 5 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro i
  have hDp : ((1 / 5 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ oneVec n =
      (1 / 5 : ℝ) • oneVec n := by
    simp [smul_mulVec]
  rw [hDp, mulVec_smul, inv_one_sub_uniformCrossHoldingMatrix_mulVec_oneVec]
  simp only [Pi.sub_apply, Pi.smul_apply, oneVec_apply, smul_eq_mul, mul_one]
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- For $D = \frac{1}{5} I_{10}$, we have
$(I_{10} - C)^{-1} D p - \underline{V} = (\frac{4}{5} - \frac{1}{2})\mathbb{1}_{10} =
\frac{3}{10}\mathbb{1}_{10} > 0$. -/
theorem ex3SampleD_satisfiesEquilibriumConstraint {n : ℕ} (hn : n = 10) :
    SatisfiesEquilibriumConstraint (uniformCrossHoldingMatrix n) (oneVec n)
      ((1 / 2 : ℝ) • oneVec n) ((1 / 5 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  uniformSampleD_satisfiesEquilibriumConstraint (hn ▸ by decide)

/-- The asset allocation matrix $D = \frac{1}{5} I_{10}$ satisfies all three constraints of the
step-by-step optimization problem in the $10$-organization benchmark. -/
theorem ex3SampleD_isFeasibleAssetMatrix :
    IsFeasibleAssetMatrix ex3C ex3p ex3UbarV ex3SampleD :=
  ⟨ex3SampleD_hasColSumsAtMostOne,
    ex3SampleD_isEntrywiseNonneg,
    ex3SampleD_satisfiesEquilibriumConstraint rfl⟩

/-- The feasible set of the step-by-step asset allocation optimization problem is nonempty for the
$10$-organization benchmark. -/
theorem ex3_exists_feasibleAssetMatrix :
    ∃ D : Matrix (Fin 10) (Fin 10) ℝ, IsFeasibleAssetMatrix ex3C ex3p ex3UbarV D :=
  ⟨ex3SampleD, ex3SampleD_isFeasibleAssetMatrix⟩

/-- Joint non-degeneracy witness establishing that the standing Section II–VI hypotheses
($n = 2$, $C$ a nonsingular cross-holding matrix, $D > 0$, $p > 0$, $\beta > 0$,
$\underline{V} > 0$, $Dp - \beta \ge 0$, healthy-orthant invariance, and interior orthant
equilibrium stability) are simultaneously satisfied on a concrete non-degenerate network. -/
theorem nonvacuity_financial_network_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (p β ubarV x₀ : Fin 2 → ℝ),
      IsCrossHoldingMatrix C ∧ C.det ≠ 0 ∧ C.IsSchurStable ∧
      (∀ i j, 0 < D i j) ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < ubarV i) ∧
      0 ≤ D *ᵥ p - β ∧
      0 ≤ (C - 1) *ᵥ ubarV + D *ᵥ p ∧
      (∀ x ∈ closedOrthant 2 0, shiftedStep C (driftVec C D p ubarV) β x ∈ closedOrthant 2 0) ∧
      IsEquilibriumX C (driftVec C D p ubarV) β
        (orthantEquilibriumX C (driftVec C D p ubarV) β 0) ∧
      orthantEquilibriumX C (driftVec C D p ubarV) β 0 ∈ openOrthant 2 0 ∧
      x₀ ∈ maximalPositiveInvariantRegion C (driftVec C D p ubarV) β := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), (1 : ℝ)], ![(1 : ℝ), (1 : ℝ)]]
  let p : Fin 2 → ℝ := oneVec 2
  let β : Fin 2 → ℝ := oneVec 2
  let ubarV : Fin 2 → ℝ := oneVec 2
  let x₀ : Fin 2 → ℝ := oneVec 2
  have hC : IsCrossHoldingMatrix C := by
    rw [isCrossHoldingMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [C]
    · fin_cases i <;> norm_num [C]
    · fin_cases j <;> norm_num [C, Fin.sum_univ_two]
  have hdet : C.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [C]
  have hD : ∀ i j, 0 < D i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [D]
  have hDp_eq : ∀ i, (D *ᵥ p) i = 2 := fun i ↦ by
    fin_cases i <;> simp [D, p, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hDp_sub_β : 0 ≤ D *ᵥ p - β := fun i ↦ by
    simp only [Pi.zero_apply, Pi.sub_apply, hDp_eq i, β, oneVec_apply]
    norm_num
  have hr_eq : ∀ i, driftVec C D p ubarV i = 3 / 2 := fun i ↦ by
    rw [driftVec_apply]
    fin_cases i <;>
      simp [C, D, p, ubarV, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hr_nonneg : 0 ≤ (C - 1) *ᵥ ubarV + D *ᵥ p := fun i ↦ by
    rw [← driftVec_def]
    simp only [Pi.zero_apply, hr_eq i]
    norm_num
  have hinv : ∀ x ∈ closedOrthant 2 0,
      shiftedStep C (driftVec C D p ubarV) β x ∈ closedOrthant 2 0 := by
    intro x hx
    rw [closedOrthant_zero_eq, Set.mem_ofPred_eq] at hx ⊢
    have hphi : phi x = 0 := (phi_eq_zero_iff x).mpr hx
    rw [shiftedStep_def, hphi, mulVec_zero, sub_zero]
    intro i
    have hCx : 0 ≤ (C *ᵥ x) i := by simpa using mulVec_mono_of_nonneg hC.nonneg hx i
    exact add_nonneg hCx (by rw [hr_eq i]; norm_num)
  have heqbar : orthantEquilibriumX C (driftVec C D p ubarV) β 0 = (3 : ℝ) • oneVec 2 := by
    apply (mulVec_one_sub_injective hC)
    rw [one_sub_mulVec_orthantEquilibriumX hC, phiVec_zero, mulVec_zero, sub_zero]
    ext i
    rw [hr_eq i]
    fin_cases i <;>
      simp [C, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hopen : orthantEquilibriumX C (driftVec C D p ubarV) β 0 ∈ openOrthant 2 0 := by
    rw [mem_openOrthant_iff, signDiag_zero, one_mulVec, heqbar]
    intro i
    simp
  have heq : IsEquilibriumX C (driftVec C D p ubarV) β
      (orthantEquilibriumX C (driftVec C D p ubarV) β 0) :=
    (isEquilibriumX_iff_eq_orthantEquilibriumX hC (driftVec C D p ubarV) β
      (openOrthant_subset_switchOrthant 2 0 hopen)).mpr rfl
  have hmplus : x₀ ∈ maximalPositiveInvariantRegion C (driftVec C D p ubarV) β := by
    have hm_eq := maximalPositiveInvariantRegion_eq_closedOrthant_zero_iff hC.nonneg
      (driftVec C D p ubarV) β
    rw [hm_eq.mpr (by rw [driftVec_def]; exact hr_nonneg), closedOrthant_zero_eq]
    exact zero_le_oneVec 2
  exact ⟨C, D, p, β, ubarV, x₀, hC, hdet, hC.isSchurStable, hD,
    fun i ↦ by simp [p], fun i ↦ by simp [β], fun i ↦ by simp [ubarV],
    hDp_sub_β, hr_nonneg, hinv, heq, hopen, hmplus⟩

attribute [nolint defsWithUnderscore]
  maximalPositiveInvariantRegion totalCashInjection IsFeasibleCashInjection
  IsMinimalCashInjection sampleX0 sampleV l2Norm assetAllocationObjective HasColSumsAtMostOne
  SatisfiesEquilibriumConstraint IsFeasibleAssetMatrix Alg1State alg1Step alg1Traj
  uniformCrossHoldingMatrix ex3C ex3UbarV ex3p ex3β ex3SampleD

end Papers.arxiv_2501_12156
