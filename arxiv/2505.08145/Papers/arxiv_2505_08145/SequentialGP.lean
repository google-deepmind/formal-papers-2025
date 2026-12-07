module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_08145.ComplementaryGP

import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# AGMA Sequential Geometric Programming Procedure

This module formalizes the arithmetic-geometric mean approximation (AGMA) condensation weights,
weighted AM-GM inner-approximation bound, expansion-point tangency, monotonic objective descent and
convergence across sequential geometric programming iterations, and standard-form
`Optimization.GeometricProgram` subproblem representations for `arXiv:2505.08145v2` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.agmaBeta0`, `agmaBetaLayer`, `agmaDenom`, `agmaRatio`,
  `agmaDenom_le_cgpMinus_add`, `cgpRatio_le_agmaRatio`, `agmaDenom_self`, `agmaRatio_self`:
  AGMA condensation weights, weighted AM-GM conservative inner approximation, and iterate tangency.
* `Papers.arxiv_2505_08145.IsAgmaSubproblemFeasible`, `IsAgmaSubproblemOpt`,
  `agma_improving_step_descent`, `agma_opt_step_descent`, `IsAgmaTrace`,
  `IsAgmaTrace.antitone_delta`, `IsAgmaTrace.tendsto_delta`: sequential GP step descent and
  monotone convergence guarantees.
* `Papers.arxiv_2505_08145.agmaRatioPosynomial`, `agmaGeometricProgram`,
  `fullAgmaGeometricProgram`: standard-form `Optimization.GeometricProgram` subproblems with
  convex log-space feasible sets.

## Source correspondence

* Section V, Eq. (34) (`QMLHFL_Revised2.tex:618–659`), and
  Algorithm 2: `agmaBeta0`, `agmaBetaLayer`,
  `agmaBeta0_add_sum_agmaBetaLayer`, `agmaDenom`, `agmaRatio`, `agmaDenom_le_cgpMinus_add`,
  `cgpRatio_le_agmaRatio`, `agmaDenom_self`, `agmaRatio_self`, `agma_opt_step_descent`,
  `IsAgmaTrace`, `agmaRatioPosynomial`, `agmaGeometricProgram`, `fullAgmaGeometricProgram`.

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2505_08145

/-! ### Private Algebraic Helpers -/

private theorem rpow_sum_eq_prod {κ : Type*} (s : Finset κ) (g : κ → ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (∑ k ∈ s, g k) = ∏ k ∈ s, x ^ (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Real.rpow_add hx, Finset.prod_insert ha, ih]

private theorem prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (b : ℝ) :
    (∏ i ∈ s, f i) ^ b = ∏ i ∈ s, (f i) ^ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem prod_rpow_ite_const {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (b : ℝ) :
    (∏ i : ι, (x i) ^ (if p i then b else 0)) = (∏ i ∈ Finset.univ.filter p, x i) ^ b := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p
    (fun i ↦ (x i) ^ (if p i then b else 0))]
  have h1 : (∏ i ∈ Finset.univ.filter p, (x i) ^ (if p i then b else 0)) =
      (∏ i ∈ Finset.univ.filter p, x i) ^ b := by
    rw [prod_rpow_of_nonneg _ _ (fun i _ ↦ hx i)]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), (x i) ^ (if p i then b else 0)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2, mul_one]

/-! ### AGMA Surrogate, Convex GP Subproblems, and Sequential Monotonic Descent -/

section AGMA

variable {N : ℕ}

/-- Zeroth AGMA condensation weight
$\beta_0^{l+1} = (1 - \alpha + \delta^l) / (J^-(\boldsymbol{\tau}^l) + \delta^l)$ evaluated at
iterate `(τPrev, δPrev)`. -/
@[expose]
noncomputable def agmaBeta0 (α : ℝ) (H : Hierarchy N) (q τPrev : Fin N → ℝ) (δPrev : ℝ) : ℝ :=
  (1 - α + δPrev) / (cgpMinus α H q τPrev + δPrev)

/-- Definitional unfolding of `agmaBeta0`. -/
theorem agmaBeta0_def (α : ℝ) (H : Hierarchy N) (q τPrev : Fin N → ℝ) (δPrev : ℝ) :
    agmaBeta0 α H q τPrev δPrev = (1 - α + δPrev) / (cgpMinus α H q τPrev + δPrev) := rfl

/-- Layer-`k` AGMA condensation weight dividing `cgpMinusTerm α H q τPrev k` by
`cgpMinus α H q τPrev + δPrev` at iterate `(τPrev, δPrev)`. -/
@[expose]
noncomputable def agmaBetaLayer (α : ℝ) (H : Hierarchy N) (q τPrev : Fin N → ℝ)
    (δPrev : ℝ) (k : Fin N) : ℝ :=
  cgpMinusTerm α H q τPrev k / (cgpMinus α H q τPrev + δPrev)

/-- Definitional unfolding of `agmaBetaLayer`. -/
theorem agmaBetaLayer_def (α : ℝ) (H : Hierarchy N) (q τPrev : Fin N → ℝ)
    (δPrev : ℝ) (k : Fin N) :
    agmaBetaLayer α H q τPrev δPrev k =
      cgpMinusTerm α H q τPrev k / (cgpMinus α H q τPrev + δPrev) := rfl

/-- Strict positivity of `agmaBeta0` when `α ≤ 1`, `∀ m, 0 ≤ q m`, `τPrev` lies in the positive
orthant, and `0 < δPrev`. -/
theorem agmaBeta0_pos {α : ℝ} (H : Hierarchy N) {q τPrev : Fin N → ℝ} {δPrev : ℝ}
    (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τPrev ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < δPrev) :
    0 < agmaBeta0 α H q τPrev δPrev :=
  div_pos (by linarith) (cgpMinus_add_pos H hα1 hq hτ hδ)

/-- Strict positivity of `agmaBetaLayer` when `α < 1`, `∀ m, 0 ≤ q m`, `τPrev` lies in the
positive orthant, and `0 < δPrev`. -/
theorem agmaBetaLayer_pos {α : ℝ} (H : Hierarchy N) {q τPrev : Fin N → ℝ} {δPrev : ℝ}
    (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τPrev ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < δPrev) (k : Fin N) :
    0 < agmaBetaLayer α H q τPrev δPrev k :=
  div_pos (cgpMinusTerm_pos H hα1 hq hτ k) (cgpMinus_add_pos H hα1.le hq hτ hδ)

/-- Partition-of-unity identity `agmaBeta0 + ∑ k ≠ 0, agmaBetaLayer k = 1` for the AGMA weights. -/
theorem agmaBeta0_add_sum_agmaBetaLayer [NeZero N] {α : ℝ} (H : Hierarchy N)
    {q τPrev : Fin N → ℝ} {δPrev : ℝ} (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τPrev ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < δPrev) :
    agmaBeta0 α H q τPrev δPrev +
      ∑ k ∈ Finset.univ.erase (0 : Fin N), agmaBetaLayer α H q τPrev δPrev k = 1 := by
  have hDenom : cgpMinus α H q τPrev + δPrev ≠ 0 := (cgpMinus_add_pos H hα1 hq hτ hδ).ne'
  simp only [agmaBeta0_def, agmaBetaLayer_def, ← Finset.sum_div, ← add_div]
  rw [div_eq_one_iff_eq hDenom, cgpMinus_eq_sum_cgpMinusTerm,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)), cgpMinusTerm_zero]
  ring

/-- Condensed AGMA denominator combining `((1 - α + δ) / β₀) ^ β₀` with the weighted geometric
product of `(cgpMinusTerm α H q τ k / β k) ^ (β k)` across layers `k ≠ 0`. -/
@[expose]
noncomputable def agmaDenom [NeZero N] (β₀ : ℝ) (β : Fin N → ℝ) (α : ℝ) (H : Hierarchy N)
    (q τ : Fin N → ℝ) (δ : ℝ) : ℝ :=
  ((1 - α + δ) / β₀) ^ β₀ *
    ∏ k ∈ Finset.univ.erase (0 : Fin N), (cgpMinusTerm α H q τ k / β k) ^ (β k)

/-- Definitional unfolding of `agmaDenom`. -/
theorem agmaDenom_def [NeZero N] (β₀ : ℝ) (β : Fin N → ℝ) (α : ℝ) (H : Hierarchy N)
    (q τ : Fin N → ℝ) (δ : ℝ) :
    agmaDenom β₀ β α H q τ δ =
      ((1 - α + δ) / β₀) ^ β₀ *
        ∏ k ∈ Finset.univ.erase (0 : Fin N), (cgpMinusTerm α H q τ k / β k) ^ (β k) := rfl

/-- Strict positivity of `agmaDenom` when `0 < β₀`, `∀ k ≠ 0, 0 < β k`, `α < 1`, `∀ m, 0 ≤ q m`,
`τ ∈ Optimization.positiveOrthant (Fin N)`, and `0 < 1 - α + δ`. -/
theorem agmaDenom_pos [NeZero N] {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ} (H : Hierarchy N)
    {q τ : Fin N → ℝ} {δ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τ ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < 1 - α + δ) :
    0 < agmaDenom β₀ β α H q τ δ := by
  rw [agmaDenom_def]
  refine mul_pos (Real.rpow_pos_of_pos (div_pos hδ hβ₀) β₀) (Finset.prod_pos fun k hk ↦ ?_)
  exact Real.rpow_pos_of_pos (div_pos (cgpMinusTerm_pos H hα1 hq hτ k) (hβ k hk)) (β k)

/-- Condensed AGMA surrogate ratio dividing `cgpPlus α H q τ` by `agmaDenom β₀ β α H q τ δ`. -/
@[expose]
noncomputable def agmaRatio [NeZero N] (β₀ : ℝ) (β : Fin N → ℝ) (α : ℝ) (H : Hierarchy N)
    (q τ : Fin N → ℝ) (δ : ℝ) : ℝ :=
  cgpPlus α H q τ / agmaDenom β₀ β α H q τ δ

/-- Definitional unfolding of `agmaRatio`. -/
theorem agmaRatio_def [NeZero N] (β₀ : ℝ) (β : Fin N → ℝ) (α : ℝ) (H : Hierarchy N)
    (q τ : Fin N → ℝ) (δ : ℝ) :
    agmaRatio β₀ β α H q τ δ = cgpPlus α H q τ / agmaDenom β₀ β α H q τ δ := rfl

/-- Weighted AM-GM upper bound `agmaDenom β₀ β α H q τ δ ≤ cgpMinus α H q τ + δ` for any positive
weights `(β₀, β)` summing to `1`. -/
theorem agmaDenom_le_cgpMinus_add [NeZero N] {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ}
    (H : Hierarchy N) {q τ : Fin N → ℝ} {δ : ℝ}
    (hβ₀ : 0 < β₀) (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k)
    (hSum : β₀ + ∑ k ∈ Finset.univ.erase (0 : Fin N), β k = 1)
    (hα1 : α ≤ 1) (hq : ∀ m, 0 ≤ q m) (hτ : τ ∈ Optimization.positiveOrthant (Fin N))
    (hδ : 0 ≤ 1 - α + δ) :
    agmaDenom β₀ β α H q τ δ ≤ cgpMinus α H q τ + δ := by
  let w : Fin N → ℝ := fun k ↦ if k = 0 then β₀ else β k
  let z : Fin N → ℝ :=
    fun k ↦ if k = 0 then (1 - α + δ) / β₀ else cgpMinusTerm α H q τ k / β k
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w k := fun k _ ↦ by
    by_cases hk : k = 0
    · simp [w, hk, hβ₀.le]
    · simp [w, hk, (hβ k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)).le]
  have hw_sum : ∑ k ∈ (Finset.univ : Finset (Fin N)), w k = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)), ← hSum]
    simp only [w, ↓reduceIte]
    exact congrArg (β₀ + ·)
      (Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1])
  have hz_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ z k := fun k _ ↦ by
    by_cases hk : k = 0
    · simp [z, hk, div_nonneg hδ hβ₀.le]
    · have hβk := hβ k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      simp [z, hk, div_nonneg (cgpMinusTerm_nonneg H hα1 hq (fun m ↦ (hτ m).le) k) hβk.le]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nonneg hw_sum hz_nonneg
  have hlhs : ∏ k ∈ (Finset.univ : Finset (Fin N)), z k ^ w k = agmaDenom β₀ β α H q τ δ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N)), agmaDenom_def]
    simp only [w, z, ↓reduceIte]
    exact congrArg (((1 - α + δ) / β₀) ^ β₀ * ·)
      (Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1])
  have hrhs : ∑ k ∈ (Finset.univ : Finset (Fin N)), w k * z k = cgpMinus α H q τ + δ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
    simp only [w, z, ↓reduceIte]
    rw [mul_div_cancel₀ _ hβ₀.ne']
    have hrest :
        (∑ k ∈ Finset.univ.erase (0 : Fin N),
          (if k = 0 then β₀ else β k) *
            (if k = 0 then (1 - α + δ) / β₀ else cgpMinusTerm α H q τ k / β k)) =
        ∑ k ∈ Finset.univ.erase (0 : Fin N), cgpMinusTerm α H q τ k :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte]
        exact mul_div_cancel₀ _ (hβ k hk).ne'
    rw [hrest, cgpMinus_eq_sum_cgpMinusTerm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)), cgpMinusTerm_zero]
    ring
  rwa [hlhs, hrhs] at hamgm

/-- Conservative upper-bound property `cgpRatio α H q τ δ ≤ agmaRatio β₀ β α H q τ δ` of the AGMA
surrogate ratio. -/
theorem cgpRatio_le_agmaRatio [NeZero N] {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ}
    (H : Hierarchy N) {q τ : Fin N → ℝ} {δ : ℝ}
    (hβ₀ : 0 < β₀) (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k)
    (hSum : β₀ + ∑ k ∈ Finset.univ.erase (0 : Fin N), β k = 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τ ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < δ) :
    cgpRatio α H q τ δ ≤ agmaRatio β₀ β α H q τ δ :=
  div_le_div_of_nonneg_left (cgpPlus_nonneg H hα0 hα1.le hq hτ)
    (agmaDenom_pos H hβ₀ hβ hα1 hq hτ (by linarith))
    (agmaDenom_le_cgpMinus_add H hβ₀ hβ hSum hα1.le hq hτ (by linarith))

/-- Inner-approximation feasibility guarantee: every `(τ, δ)` satisfying `agmaRatio ≤ 1` also
satisfies `cgpRatio α H q τ δ ≤ 1` and `optObjective α H q τ ≤ δ`. -/
theorem agmaRatio_le_one_imp_cgpRatio_and_obj_le [NeZero N] {β₀ : ℝ} {β : Fin N → ℝ}
    {α : ℝ} (H : Hierarchy N) {q τ : Fin N → ℝ} {δ : ℝ}
    (hβ₀ : 0 < β₀) (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k)
    (hSum : β₀ + ∑ k ∈ Finset.univ.erase (0 : Fin N), β k = 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τ ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < δ)
    (hAgma : agmaRatio β₀ β α H q τ δ ≤ 1) :
    cgpRatio α H q τ δ ≤ 1 ∧ optObjective α H q τ ≤ δ := by
  have hcgp : cgpRatio α H q τ δ ≤ 1 :=
    (cgpRatio_le_agmaRatio H hβ₀ hβ hSum hα0 hα1 hq hτ hδ).trans hAgma
  exact ⟨hcgp, (cgpRatio_le_one_iff (cgpMinus_add_pos H hα1.le hq hτ hδ)).mp hcgp⟩

/-- Exact denominator tangency at the expansion point `(τPrev, δPrev)`: with weights
`agmaBeta0 α H q τPrev δPrev` and `agmaBetaLayer α H q τPrev δPrev`, `agmaDenom` equals
`cgpMinus α H q τPrev + δPrev`. -/
theorem agmaDenom_self [NeZero N] {α : ℝ} (H : Hierarchy N) {q τPrev : Fin N → ℝ} {δPrev : ℝ}
    (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τPrev ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < δPrev) :
    agmaDenom (agmaBeta0 α H q τPrev δPrev) (agmaBetaLayer α H q τPrev δPrev)
      α H q τPrev δPrev = cgpMinus α H q τPrev + δPrev := by
  let D : ℝ := cgpMinus α H q τPrev + δPrev
  have hD : 0 < D := cgpMinus_add_pos H hα1.le hq hτ hδ
  rw [agmaDenom_def]
  have h0 : (1 - α + δPrev) / agmaBeta0 α H q τPrev δPrev = D := by
    rw [agmaBeta0_def, div_div_cancel₀ (by linarith : 1 - α + δPrev ≠ 0)]
  have hprod :
      (∏ k ∈ Finset.univ.erase (0 : Fin N),
        (cgpMinusTerm α H q τPrev k / agmaBetaLayer α H q τPrev δPrev k) ^
          (agmaBetaLayer α H q τPrev δPrev k)) =
      D ^ (∑ k ∈ Finset.univ.erase (0 : Fin N), agmaBetaLayer α H q τPrev δPrev k) := by
    rw [rpow_sum_eq_prod _ _ hD]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [agmaBetaLayer_def, div_div_cancel₀ (cgpMinusTerm_pos H hα1 hq hτ k).ne']
  rw [h0, hprod, ← Real.rpow_add hD, agmaBeta0_add_sum_agmaBetaLayer H hα1.le hq hτ hδ,
    Real.rpow_one]

/-- Exact ratio tangency at the expansion point `(τPrev, δPrev)`: `agmaRatio` with weights updated
at `(τPrev, δPrev)` coincides with `cgpRatio α H q τPrev δPrev`. -/
theorem agmaRatio_self [NeZero N] {α : ℝ} (H : Hierarchy N) {q τPrev : Fin N → ℝ} {δPrev : ℝ}
    (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τPrev ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < δPrev) :
    agmaRatio (agmaBeta0 α H q τPrev δPrev) (agmaBetaLayer α H q τPrev δPrev)
      α H q τPrev δPrev = cgpRatio α H q τPrev δPrev := by
  rw [agmaRatio_def, agmaDenom_self H hα1 hq hτ hδ, cgpRatio_def]

/-- Feasibility of `(τ, δ)` for the AGMA GP subproblem with fixed weights `(β₀, β)`. -/
def IsAgmaSubproblemFeasible [NeZero N] (T deadline tCP : ℝ) (tComm : Fin N → ℝ)
    (β₀ : ℝ) (β : Fin N → ℝ) (α : ℝ) (H : Hierarchy N) (q τ : Fin N → ℝ) (δ : ℝ) : Prop :=
  τ ∈ Optimization.positiveOrthant (Fin N) ∧ 0 < δ ∧
    deadlineConstraint T deadline tCP tComm τ ≤ 1 ∧ agmaRatio β₀ β α H q τ δ ≤ 1

/-- Global optimality of `(τNext, δNext)` for the AGMA GP subproblem with weights `(β₀, β)`. -/
def IsAgmaSubproblemOpt [NeZero N] (T deadline tCP : ℝ) (tComm : Fin N → ℝ)
    (β₀ : ℝ) (β : Fin N → ℝ) (α : ℝ) (H : Hierarchy N) (q τNext : Fin N → ℝ)
    (δNext : ℝ) : Prop :=
  IsAgmaSubproblemFeasible T deadline tCP tComm β₀ β α H q τNext δNext ∧
    ∀ τ δ, IsAgmaSubproblemFeasible T deadline tCP tComm β₀ β α H q τ δ → δNext ≤ δ

/-- Concrete non-vacuity witness for `IsAgmaSubproblemOpt` on any 1-layer hierarchy with
`T = 1`, `deadline = 3`, `tCP = 1`, `tComm = ![1]`, `α = 1 / 2`, `q = ![0]`, `β₀ = 1`,
optimal step count `τNext = ![1]`, and optimal value `δNext = 1 / 2`. -/
theorem exists_isAgmaSubproblemOpt_example (H : Hierarchy 1) :
    ∃ τNext : Fin 1 → ℝ, ∃ δNext : ℝ,
      IsAgmaSubproblemOpt 1 3 1 ![1] 1 (fun _ ↦ 1) (1 / 2) H ![0] τNext δNext := by
  have hlt0 : Finset.univ.filter (fun m : Fin 1 ↦ (0 : Fin 1) < m) = ∅ := by
    ext m; fin_cases m; simp
  have hlt0' : Finset.univ.filter (fun m : Fin 1 ↦ m < (0 : Fin 1)) = ∅ := by
    ext m; fin_cases m; simp
  have hle0 : Finset.univ.filter (fun m : Fin 1 ↦ m ≤ (0 : Fin 1)) = {0} := by
    ext m; fin_cases m; simp
  refine ⟨![1], 1 / 2, ?_, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i; norm_num, by norm_num, ?_, ?_⟩
    · rw [deadlineConstraint_def, roundLatency_def, Fin.prod_univ_one, Fin.sum_univ_one, hlt0,
        Finset.prod_empty]
      norm_num
    · have hplus : cgpPlus (1 / 2) H ![0] (![1] : Fin 1 → ℝ) = 1 := by
        rw [cgpPlus_def, Fin.prod_univ_one, Fin.sum_univ_one]
        have hcard : H.layerCard (0 : Fin 1).castSucc = H.totalDevices := H.layerCard_zero
        simp only [Fin.isValue, Matrix.cons_val_zero, hcard,
          div_self H.cast_totalDevices_ne_zero, hlt0', hle0, Finset.prod_empty,
          Finset.prod_singleton]
        norm_num
      have hdenom : agmaDenom 1 (fun _ ↦ 1) (1 / 2) H ![0] (![1] : Fin 1 → ℝ) (1 / 2) = 1 := by
        rw [agmaDenom_def]
        have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by ext i; fin_cases i; simp
        rw [herase, Finset.prod_empty, mul_one]
        norm_num
      rw [agmaRatio_def, hplus, hdenom, div_one]
  · rintro τ δ ⟨hτ, hδ, _, hRatio⟩
    have hτpos : 0 < τ 0 := hτ 0
    have hplus : cgpPlus (1 / 2) H ![0] τ = (1 / 2) * (τ 0)⁻¹ + (1 / 2) * τ 0 := by
      rw [cgpPlus_def, Fin.prod_univ_one, Fin.sum_univ_one]
      have hcard : H.layerCard (0 : Fin 1).castSucc = H.totalDevices := H.layerCard_zero
      simp only [Fin.isValue, hcard, div_self H.cast_totalDevices_ne_zero,
        hlt0', hle0, Finset.prod_empty, Finset.prod_singleton]
      ring
    have hdenom : agmaDenom 1 (fun _ ↦ 1) (1 / 2) H ![0] τ δ = 1 / 2 + δ := by
      rw [agmaDenom_def]
      have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by ext i; fin_cases i; simp
      rw [herase, Finset.prod_empty, mul_one, div_one, Real.rpow_one]
      ring
    have hDpos : 0 < 1 / 2 + δ := by linarith
    rw [agmaRatio_def, hplus, hdenom, div_le_one hDpos] at hRatio
    have hamgm : (1 : ℝ) ≤ (1 / 2) * (τ 0)⁻¹ + (1 / 2) * τ 0 := by
      have hsq : 0 ≤ (τ 0 - 1) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ (τ 0 - 1) ^ 2 * (τ 0)⁻¹ := mul_nonneg hsq (inv_nonneg.mpr hτpos.le)
      have hid : (1 / 2 : ℝ) * (τ 0)⁻¹ + (1 / 2) * τ 0 - 1 =
          (1 / 2) * ((τ 0 - 1) ^ 2 * (τ 0)⁻¹) := by
        field_simp [hτpos.ne']
        ring
      linarith
    linarith

/-- Any epigraph-feasible iterate `(τCurr, δCurr)` is automatically feasible for the next AGMA GP
subproblem expanded at `(τCurr, δCurr)`. -/
theorem epigraphFeasible_imp_agmaSubproblemFeasible_self [NeZero N]
    {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {α : ℝ} {H : Hierarchy N} {q τCurr : Fin N → ℝ} {δCurr : ℝ}
    (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hCurr : IsEpigraphFeasible T deadline tCP tComm α H q τCurr δCurr) :
    IsAgmaSubproblemFeasible T deadline tCP tComm
      (agmaBeta0 α H q τCurr δCurr) (agmaBetaLayer α H q τCurr δCurr)
      α H q τCurr δCurr := by
  obtain ⟨hτ, hδ, hDead, hRatio⟩ := hCurr
  exact ⟨hτ, hδ, hDead, (agmaRatio_self H hα1 hq hτ hδ).trans_le hRatio⟩

/-- Single-step sequential GP guarantee for any objective-improving subproblem iterate: if
`(τCurr, δCurr)` is epigraph-feasible and `(τNext, δNext)` is feasible for the AGMA subproblem at
`(τCurr, δCurr)` with `δNext ≤ δCurr`, then `(τNext, δNext)` is epigraph-feasible for the original
CGP, satisfies `optObjective α H q τNext ≤ δNext`, and monotonically decreases `δ`. -/
theorem agma_improving_step_descent [NeZero N] {T deadline tCP : ℝ} {tComm : Fin N → ℝ} {α : ℝ}
    {H : Hierarchy N} {q τCurr τNext : Fin N → ℝ} {δCurr δNext : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hCurr : IsEpigraphFeasible T deadline tCP tComm α H q τCurr δCurr)
    (hNext : IsAgmaSubproblemFeasible T deadline tCP tComm
      (agmaBeta0 α H q τCurr δCurr) (agmaBetaLayer α H q τCurr δCurr)
      α H q τNext δNext)
    (hImprove : δNext ≤ δCurr) :
    IsEpigraphFeasible T deadline tCP tComm α H q τNext δNext ∧
      optObjective α H q τNext ≤ δNext ∧ δNext ≤ δCurr := by
  obtain ⟨hτC, hδC, _, _⟩ := hCurr
  obtain ⟨hτN, hδN, hDeadN, hAgmaN⟩ := hNext
  obtain ⟨hCgpN, hObjN⟩ := agmaRatio_le_one_imp_cgpRatio_and_obj_le H
    (agmaBeta0_pos H hα1.le hq hτC hδC) (fun k _ ↦ agmaBetaLayer_pos H hα1 hq hτC hδC k)
    (agmaBeta0_add_sum_agmaBetaLayer H hα1.le hq hτC hδC) hα0 hα1 hq hτN hδN hAgmaN
  exact ⟨⟨hτN, hδN, hDeadN, hCgpN⟩, hObjN, hImprove⟩

/-- Single-step sequential GP guarantee for an exact subproblem minimizer: if `(τCurr, δCurr)` is
epigraph-feasible and `(τNext, δNext)` solves the AGMA GP subproblem at `(τCurr, δCurr)`, then
`(τNext, δNext)` satisfies `deadlineConstraint ... τNext ≤ 1`, `cgpRatio α H q τNext δNext ≤ 1`,
`optObjective α H q τNext ≤ δNext`, and `δNext ≤ δCurr`. -/
theorem agma_opt_step_descent [NeZero N] {T deadline tCP : ℝ} {tComm : Fin N → ℝ} {α : ℝ}
    {H : Hierarchy N} {q τCurr τNext : Fin N → ℝ} {δCurr δNext : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hCurr : IsEpigraphFeasible T deadline tCP tComm α H q τCurr δCurr)
    (hOpt : IsAgmaSubproblemOpt T deadline tCP tComm
      (agmaBeta0 α H q τCurr δCurr) (agmaBetaLayer α H q τCurr δCurr)
      α H q τNext δNext) :
    IsEpigraphFeasible T deadline tCP tComm α H q τNext δNext ∧
      optObjective α H q τNext ≤ δNext ∧ δNext ≤ δCurr :=
  agma_improving_step_descent hα0 hα1 hq hCurr hOpt.1
    (hOpt.2 τCurr δCurr (epigraphFeasible_imp_agmaSubproblemFeasible_self hα1 hq hCurr))

/-- Multi-step sequential AGMA execution trace starting from an epigraph-feasible initialization
`(τSeq 0, δSeq 0)` and producing subproblem-feasible objective-nonincreasing iterates at every
iteration `l`. -/
def IsAgmaTrace [NeZero N] (T deadline tCP : ℝ) (tComm : Fin N → ℝ) (α : ℝ)
    (H : Hierarchy N) (q : Fin N → ℝ) (τSeq : ℕ → Fin N → ℝ) (δSeq : ℕ → ℝ) : Prop :=
  IsEpigraphFeasible T deadline tCP tComm α H q (τSeq 0) (δSeq 0) ∧
    ∀ l : ℕ,
      IsAgmaSubproblemFeasible T deadline tCP tComm
        (agmaBeta0 α H q (τSeq l) (δSeq l)) (agmaBetaLayer α H q (τSeq l) (δSeq l))
        α H q (τSeq (l + 1)) (δSeq (l + 1)) ∧
      δSeq (l + 1) ≤ δSeq l

/-- Every iterate `(τSeq l, δSeq l)` of an `IsAgmaTrace` remains epigraph-feasible for the true CGP
and satisfies `optObjective α H q (τSeq l) ≤ δSeq l`. -/
theorem IsAgmaTrace.epigraphFeasible_and_obj_le [NeZero N]
    {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {α : ℝ} {H : Hierarchy N} {q : Fin N → ℝ} {τSeq : ℕ → Fin N → ℝ} {δSeq : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hTrace : IsAgmaTrace T deadline tCP tComm α H q τSeq δSeq) (l : ℕ) :
    IsEpigraphFeasible T deadline tCP tComm α H q (τSeq l) (δSeq l) ∧
      optObjective α H q (τSeq l) ≤ δSeq l := by
  induction l with
  | zero =>
    exact ⟨hTrace.1,
      (cgpRatio_le_one_iff (cgpMinus_add_pos H hα1.le hq hTrace.1.1 hTrace.1.2.1)).mp
        hTrace.1.2.2.2⟩
  | succ l ih =>
    exact ⟨(agma_improving_step_descent hα0 hα1 hq ih.1 (hTrace.2 l).1 (hTrace.2 l).2).1,
      (agma_improving_step_descent hα0 hα1 hq ih.1 (hTrace.2 l).1 (hTrace.2 l).2).2.1⟩

/-- Every sequence generated by solving the AGMA GP subproblem to global optimality at each step
from an epigraph-feasible initialization forms an `IsAgmaTrace`. -/
theorem isAgmaTrace_of_subproblemOpt_seq [NeZero N] {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {α : ℝ} {H : Hierarchy N} {q : Fin N → ℝ} {τSeq : ℕ → Fin N → ℝ} {δSeq : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hInit : IsEpigraphFeasible T deadline tCP tComm α H q (τSeq 0) (δSeq 0))
    (hStep : ∀ l : ℕ,
      IsAgmaSubproblemOpt T deadline tCP tComm
        (agmaBeta0 α H q (τSeq l) (δSeq l)) (agmaBetaLayer α H q (τSeq l) (δSeq l))
        α H q (τSeq (l + 1)) (δSeq (l + 1))) :
    IsAgmaTrace T deadline tCP tComm α H q τSeq δSeq := by
  have hEpiAll : ∀ l : ℕ, IsEpigraphFeasible T deadline tCP tComm α H q (τSeq l) (δSeq l) :=
    Nat.rec hInit fun l ih ↦ (agma_opt_step_descent hα0 hα1 hq ih (hStep l)).1
  exact ⟨hInit,
    fun l ↦ ⟨(hStep l).1, (agma_opt_step_descent hα0 hα1 hq (hEpiAll l) (hStep l)).2.2⟩⟩

/-- Monotonic descent (`Antitone δSeq`) of auxiliary objective values across any `IsAgmaTrace`. -/
theorem IsAgmaTrace.antitone_delta [NeZero N] {T deadline tCP : ℝ} {tComm : Fin N → ℝ} {α : ℝ}
    {H : Hierarchy N} {q : Fin N → ℝ} {τSeq : ℕ → Fin N → ℝ} {δSeq : ℕ → ℝ}
    (hTrace : IsAgmaTrace T deadline tCP tComm α H q τSeq δSeq) :
    Antitone δSeq :=
  antitone_nat_of_succ_le fun l ↦ (hTrace.2 l).2

/-- Convergence of the auxiliary objective sequence `δSeq` to its greatest lower bound `⨅ l, δSeq l`
along any `IsAgmaTrace`. -/
theorem IsAgmaTrace.tendsto_delta [NeZero N] {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {α : ℝ} {H : Hierarchy N} {q : Fin N → ℝ} {τSeq : ℕ → Fin N → ℝ} {δSeq : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hTrace : IsAgmaTrace T deadline tCP tComm α H q τSeq δSeq) :
    Filter.Tendsto δSeq Filter.atTop (nhds (⨅ l, δSeq l)) :=
  tendsto_atTop_ciInf hTrace.antitone_delta
    ⟨0, by rintro _ ⟨l, rfl⟩; exact (hTrace.epigraphFeasible_and_obj_le hα0 hα1 hq l).1.2.1.le⟩

/-! #### Standard-Form Posynomial and Geometric Program Representations on `Option (Fin N)` -/

/-- Augmented decision vector on `Option (Fin N)` placing `δVal` at `none` and `τ m` at `some m`. -/
@[expose]
def augVec (δVal : ℝ) (τ : Fin N → ℝ) : Option (Fin N) → ℝ
  | none => δVal
  | some m => τ m

@[simp, grind =]
theorem augVec_none (δVal : ℝ) (τ : Fin N → ℝ) : augVec δVal τ none = δVal := rfl

@[simp, grind =]
theorem augVec_some (δVal : ℝ) (τ : Fin N → ℝ) (m : Fin N) : augVec δVal τ (some m) = τ m := rfl

/-- `augVec δVal τ` belongs to `Optimization.positiveOrthant (Option (Fin N))` if and only if
`0 < δVal` and `τ ∈ Optimization.positiveOrthant (Fin N)`. -/
theorem augVec_mem_positiveOrthant_iff {δVal : ℝ} {τ : Fin N → ℝ} :
    augVec δVal τ ∈ Optimization.positiveOrthant (Option (Fin N)) ↔
      0 < δVal ∧ τ ∈ Optimization.positiveOrthant (Fin N) := by
  simp only [Optimization.mem_positiveOrthant_iff, Option.forall, augVec_none, augVec_some]

/-- Term-by-term quotient of a posynomial `p` by a monomial `den` over a common variable index
type `ι`. -/
noncomputable def posynomialDivMonomial {ι κ : Type*}
    (p : Optimization.Posynomial ι κ) (den : Optimization.Monomial ι) :
    Optimization.Posynomial ι κ where
  terms k :=
    { coeff := (p.terms k).coeff / den.coeff
      coeff_pos := div_pos (p.terms k).coeff_pos den.coeff_pos
      exp := fun i ↦ (p.terms k).exp i - den.exp i }

/-- On `Optimization.positiveOrthant ι`, `posynomialDivMonomial p den` evaluates to
`p.eval x / den.eval x`. -/
theorem posynomialDivMonomial_eval {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : Optimization.Posynomial ι κ) (den : Optimization.Monomial ι)
    {x : ι → ℝ} (hx : x ∈ Optimization.positiveOrthant ι) :
    (posynomialDivMonomial p den).eval x = p.eval x / den.eval x := by
  rw [Optimization.Posynomial.eval_def, Optimization.Posynomial.eval_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [posynomialDivMonomial, Optimization.Monomial.eval_def]
  have hprod :
      (∏ i : ι, (x i) ^ ((p.terms k).exp i - den.exp i)) =
        (∏ i : ι, (x i) ^ ((p.terms k).exp i)) / (∏ i : ι, (x i) ^ (den.exp i)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_sub (hx i) _ _
  rw [hprod, div_mul_div_comm]

/-- Lifting of a posynomial on `Fin N` to `Option (Fin N)` by assigning exponent `0` to `none`. -/
noncomputable def liftPosynomialOption {κ : Type*}
    (p : Optimization.Posynomial (Fin N) κ) : Optimization.Posynomial (Option (Fin N)) κ where
  terms k := ⟨(p.terms k).coeff, (p.terms k).coeff_pos, fun o ↦ Option.casesOn o 0 (p.terms k).exp⟩

/-- Evaluating `liftPosynomialOption p` at `augVec δVal τ` recovers `p.eval τ`. -/
@[simp, grind =]
theorem liftPosynomialOption_eval {κ : Type*} [Fintype κ]
    (p : Optimization.Posynomial (Fin N) κ) (δVal : ℝ) (τ : Fin N → ℝ) :
    (liftPosynomialOption p).eval (augVec δVal τ) = p.eval τ := by
  simp only [liftPosynomialOption, Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def,
    Fintype.prod_option, augVec_none, augVec_some, Real.rpow_zero, one_mul]

/-- Monomial representation of `agmaDenom` on `Option (Fin N)` in the shifted positive auxiliary
coordinate `x none = 1 - α + δ` and layer coordinates `x (some m) = τ m`. -/
noncomputable def agmaDenomMonomial [NeZero N] {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ}
    (H : Hierarchy N) {q : Fin N → ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Optimization.Monomial (Option (Fin N)) where
  coeff :=
    (1 / β₀) ^ β₀ *
      ∏ k ∈ Finset.univ.erase (0 : Fin N),
        (((1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
          ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) / β k) ^ (β k)
  coeff_pos :=
    mul_pos (Real.rpow_pos_of_pos (div_pos zero_lt_one hβ₀) β₀)
      (Finset.prod_pos fun k hk ↦ Real.rpow_pos_of_pos (div_pos
        (mul_pos (mul_pos (by linarith)
          (div_pos (Nat.cast_pos.mpr (H.layerCard_pos _)) H.cast_totalDevices_pos))
          (Finset.prod_pos fun m _ ↦ by linarith [hq m])) (hβ k hk)) (β k))
  exp
    | none => β₀
    | some m => ∑ k ∈ Finset.univ.erase (0 : Fin N), if m < k then β k else 0

/-- `agmaDenomMonomial` evaluates to `agmaDenom β₀ β α H q τ δ` at `augVec (1 - α + δ) τ`. -/
theorem agmaDenomMonomial_eval [NeZero N] {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ}
    (H : Hierarchy N) {q τ : Fin N → ℝ} {δ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τ ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < 1 - α + δ) :
    (agmaDenomMonomial H hβ₀ hβ hα1 hq).eval (augVec (1 - α + δ) τ) =
      agmaDenom β₀ β α H q τ δ := by
  rw [Optimization.Monomial.eval_def, Fintype.prod_option]
  simp only [agmaDenomMonomial, augVec_none, augVec_some]
  have hnone : (1 / β₀) ^ β₀ * (1 - α + δ) ^ β₀ = ((1 - α + δ) / β₀) ^ β₀ := by
    rw [← Real.mul_rpow (by positivity) hδ.le]; ring_nf
  have htau_prod :
      (∏ m : Fin N, (τ m) ^ (∑ k ∈ Finset.univ.erase (0 : Fin N), if m < k then β k else 0)) =
        ∏ k ∈ Finset.univ.erase (0 : Fin N),
          (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) ^ (β k) := by
    have hstep :
        (∏ m : Fin N, (τ m) ^ (∑ k ∈ Finset.univ.erase (0 : Fin N), if m < k then β k else 0)) =
          ∏ m : Fin N, ∏ k ∈ Finset.univ.erase (0 : Fin N),
            (τ m) ^ (if m < k then β k else 0) :=
      Finset.prod_congr rfl fun m _ ↦ rpow_sum_eq_prod _ _ (hτ m)
    rw [hstep, Finset.prod_comm]
    exact Finset.prod_congr rfl fun k _ ↦ prod_rpow_ite_const (· < k) (fun m ↦ (hτ m).le) (β k)
  rw [htau_prod]
  have hcomb :
      (∏ k ∈ Finset.univ.erase (0 : Fin N),
        (((1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
          ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) / β k) ^ (β k)) *
      (∏ k ∈ Finset.univ.erase (0 : Fin N),
        (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) ^ (β k)) =
      ∏ k ∈ Finset.univ.erase (0 : Fin N), (cgpMinusTerm α H q τ k / β k) ^ (β k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hc_nonneg :
        0 ≤ ((1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
          ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) / β k :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
        (Finset.prod_nonneg fun m _ ↦ by linarith [hq m])) (hβ k hk).le
    rw [← Real.mul_rpow hc_nonneg (Finset.prod_nonneg fun m _ ↦ (hτ m).le),
      div_mul_eq_mul_div, cgpMinusTerm_def]
  calc
    (1 / β₀) ^ β₀ *
        (∏ k ∈ Finset.univ.erase (0 : Fin N),
          (((1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
            ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) / β k) ^ (β k)) *
        ((1 - α + δ) ^ β₀ *
          ∏ k ∈ Finset.univ.erase (0 : Fin N),
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) ^ (β k))
      = ((1 / β₀) ^ β₀ * (1 - α + δ) ^ β₀) *
          ((∏ k ∈ Finset.univ.erase (0 : Fin N),
            (((1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
              ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) / β k) ^ (β k)) *
          (∏ k ∈ Finset.univ.erase (0 : Fin N),
            (∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), τ m) ^ (β k))) := by ring
    _ = agmaDenom β₀ β α H q τ δ := by rw [hnone, hcomb, agmaDenom_def]

/-- Canonical `Optimization.Posynomial` representation of `agmaRatio` on `Option (Fin N)` obtained
as the monomial-by-monomial quotient of `cgpPlusPosynomial` by `agmaDenomMonomial`. -/
noncomputable def agmaRatioPosynomial [NeZero N] {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ}
    (H : Hierarchy N) {q : Fin N → ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k)
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Optimization.Posynomial (Option (Fin N)) (Option (Fin N)) :=
  posynomialDivMonomial
    (liftPosynomialOption (cgpPlusPosynomial H hα0 hα1 hq))
    (agmaDenomMonomial H hβ₀ hβ hα1 hq)

/-- `agmaRatioPosynomial` evaluates identically to `agmaRatio β₀ β α H q τ δ` at
`augVec (1 - α + δ) τ` whenever `τ ∈ Optimization.positiveOrthant (Fin N)` and `0 < 1 - α + δ`. -/
theorem agmaRatioPosynomial_eval [NeZero N] {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ}
    (H : Hierarchy N) {q τ : Fin N → ℝ} {δ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k)
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m)
    (hτ : τ ∈ Optimization.positiveOrthant (Fin N)) (hδ : 0 < 1 - α + δ) :
    (agmaRatioPosynomial H hβ₀ hβ hα0 hα1 hq).eval (augVec (1 - α + δ) τ) =
      agmaRatio β₀ β α H q τ δ := by
  have haug : augVec (1 - α + δ) τ ∈ Optimization.positiveOrthant (Option (Fin N)) :=
    augVec_mem_positiveOrthant_iff.mpr ⟨hδ, hτ⟩
  rw [agmaRatioPosynomial, posynomialDivMonomial_eval _ _ haug, liftPosynomialOption_eval,
    cgpPlusPosynomial_eval, agmaDenomMonomial_eval H hβ₀ hβ hα1 hq hτ hδ, agmaRatio_def]

/-- Standard-form `Optimization.GeometricProgram` encoding the AGMA GP subproblem on
`Option (Fin N)` (with shifted auxiliary coordinate `x none = 1 - α + δ` and layer coordinates
`x (some m) = τ m`), minimizing `x none` subject to `deadlinePosynomial ≤ 1` and
`agmaRatioPosynomial ≤ 1`. -/
noncomputable def agmaGeometricProgram [NeZero N] {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k)
    (hβ₀ : 0 < β₀) (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k)
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Optimization.GeometricProgram (Option (Fin N)) (Fin 1) Empty (Fin 2)
      (fun _ ↦ Option (Fin N)) where
  obj := ⟨fun _ ↦ ⟨1, zero_lt_one, fun o ↦ Option.casesOn o 1 (fun _ ↦ 0)⟩⟩
  eqCon := Empty.elim
  ineqCon := Fin.cases
    (liftPosynomialOption (deadlinePosynomial hT hTd htCP htComm))
    (fun _ ↦ agmaRatioPosynomial H hβ₀ hβ hα0 hα1 hq)

/-- Primal feasibility of `augVec (1 - α + δ) τ` in `agmaGeometricProgram` is equivalent to the
AGMA subproblem inequalities `deadlineConstraint ... τ ≤ 1` and `agmaRatio ... τ δ ≤ 1`. -/
theorem agmaGeometricProgram_isFeasible_iff [NeZero N] {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ} (H : Hierarchy N) {q τ : Fin N → ℝ} {δ : ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k)
    (hβ₀ : 0 < β₀) (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k)
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) (hδ : 0 < δ) :
    (agmaGeometricProgram H hT hTd htCP htComm hβ₀ hβ hα0 hα1 hq).IsFeasible
      (augVec (1 - α + δ) τ) ↔
      τ ∈ Optimization.positiveOrthant (Fin N) ∧
        deadlineConstraint T deadline tCP tComm τ ≤ 1 ∧
        agmaRatio β₀ β α H q τ δ ≤ 1 := by
  have hshift : 0 < 1 - α + δ := by linarith
  simp only [Optimization.GeometricProgram.isFeasible_iff, augVec_mem_positiveOrthant_iff,
    IsEmpty.forall_iff, true_and, Fin.forall_fin_two]
  have hc0 :
      ((agmaGeometricProgram H hT hTd htCP htComm hβ₀ hβ hα0 hα1 hq).ineqCon 0).eval
        (augVec (1 - α + δ) τ) = deadlineConstraint T deadline tCP tComm τ := by
    change (liftPosynomialOption (deadlinePosynomial hT hTd htCP htComm)).eval
      (augVec (1 - α + δ) τ) = _
    rw [liftPosynomialOption_eval, deadlinePosynomial_eval]
  constructor
  · rintro ⟨⟨_, hτ⟩, h0, h1⟩
    have hc1 :
        ((agmaGeometricProgram H hT hTd htCP htComm hβ₀ hβ hα0 hα1 hq).ineqCon 1).eval
          (augVec (1 - α + δ) τ) = agmaRatio β₀ β α H q τ δ :=
      agmaRatioPosynomial_eval H hβ₀ hβ hα0 hα1 hq hτ hshift
    rw [hc0] at h0
    rw [hc1] at h1
    exact ⟨hτ, h0, h1⟩
  · rintro ⟨hτ, h0, h1⟩
    have hc1 :
        ((agmaGeometricProgram H hT hTd htCP htComm hβ₀ hβ hα0 hα1 hq).ineqCon 1).eval
          (augVec (1 - α + δ) τ) = agmaRatio β₀ β α H q τ δ :=
      agmaRatioPosynomial_eval H hβ₀ hβ hα0 hα1 hq hτ hshift
    refine ⟨⟨hshift, hτ⟩, ?_, ?_⟩
    · rwa [hc0]
    · rwa [hc1]

/-- Convexity of the log-space feasible set of `agmaGeometricProgram`. -/
theorem convex_agmaGeometricProgram_logFeasibleSet [NeZero N] {T deadline tCP : ℝ}
    {tComm : Fin N → ℝ} {β₀ : ℝ} {β : Fin N → ℝ} {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k)
    (hβ₀ : 0 < β₀) (hβ : ∀ k ∈ Finset.univ.erase (0 : Fin N), 0 < β k)
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Convex ℝ (agmaGeometricProgram H hT hTd htCP htComm hβ₀ hβ hα0 hα1 hq).logFeasibleSet :=
  (agmaGeometricProgram H hT hTd htCP htComm hβ₀ hβ hα0 hα1 hq).convex_logFeasibleSet

/-- Fully condensed unshifted AGMA denominator on `Option (Fin N)` directly in `(δ, τ)` coordinates
(`augVec δ τ`), condensing `δ` with weight `βδ > 0` and each layer term `cgpMinusTerm α H q τ k`
with weight `β k > 0`. -/
noncomputable def fullAgmaDenomMonomial {βδ : ℝ} {β : Fin N → ℝ} {α : ℝ}
    (H : Hierarchy N) {q : Fin N → ℝ}
    (hβδ : 0 < βδ) (hβ : ∀ k : Fin N, 0 < β k) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Optimization.Monomial (Option (Fin N)) where
  coeff :=
    (1 / βδ) ^ βδ *
      ∏ k : Fin N,
        (((1 - α) * ((H.layerCard k.castSucc : ℝ) / (H.totalDevices : ℝ)) *
          ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < k), (1 + q m)) / β k) ^ (β k)
  coeff_pos :=
    mul_pos (Real.rpow_pos_of_pos (div_pos zero_lt_one hβδ) βδ)
      (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (div_pos
        (mul_pos (mul_pos (by linarith)
          (div_pos (Nat.cast_pos.mpr (H.layerCard_pos _)) H.cast_totalDevices_pos))
          (Finset.prod_pos fun m _ ↦ by linarith [hq m])) (hβ k)) (β k))
  exp
    | none => βδ
    | some m => ∑ k : Fin N, if m < k then β k else 0

/-- Standard-form `Optimization.GeometricProgram` directly on unshifted `(δ, τ)` coordinates in
`Optimization.positiveOrthant (Option (Fin N))`, minimizing `δ` (`x none`) subject to
`deadlinePosynomial ≤ 1` and `(cgpPlusPosynomial / fullAgmaDenomMonomial) ≤ 1`. -/
noncomputable def fullAgmaGeometricProgram {T deadline tCP : ℝ} {tComm : Fin N → ℝ}
    {βδ : ℝ} {β : Fin N → ℝ} {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k)
    (hβδ : 0 < βδ) (hβ : ∀ k : Fin N, 0 < β k)
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Optimization.GeometricProgram (Option (Fin N)) (Fin 1) Empty (Fin 2)
      (fun _ ↦ Option (Fin N)) where
  obj := ⟨fun _ ↦ ⟨1, zero_lt_one, fun o ↦ Option.casesOn o 1 (fun _ ↦ 0)⟩⟩
  eqCon := Empty.elim
  ineqCon := Fin.cases
    (liftPosynomialOption (deadlinePosynomial hT hTd htCP htComm))
    (fun _ ↦ posynomialDivMonomial
      (liftPosynomialOption (cgpPlusPosynomial H hα0 hα1 hq))
      (fullAgmaDenomMonomial H hβδ hβ hα1 hq))

/-- Convexity of the log-space feasible set of `fullAgmaGeometricProgram`. -/
theorem convex_fullAgmaGeometricProgram_logFeasibleSet {T deadline tCP : ℝ}
    {tComm : Fin N → ℝ} {βδ : ℝ} {β : Fin N → ℝ} {α : ℝ} (H : Hierarchy N) {q : Fin N → ℝ}
    (hT : 0 < T) (hTd : 0 < deadline) (htCP : 0 < tCP) (htComm : ∀ k, 0 < tComm k)
    (hβδ : 0 < βδ) (hβ : ∀ k : Fin N, 0 < β k)
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ m, 0 ≤ q m) :
    Convex ℝ (fullAgmaGeometricProgram H hT hTd htCP htComm hβδ hβ hα0 hα1 hq).logFeasibleSet :=
  (fullAgmaGeometricProgram H hT hTd htCP htComm hβδ hβ hα0 hα1 hq).convex_logFeasibleSet

end AGMA

end Papers.arxiv_2505_08145
