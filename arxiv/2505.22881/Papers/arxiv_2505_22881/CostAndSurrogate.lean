module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungki Im, Wyame Benslimane, Paul Grigas,
   "Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust
   Constraints", arXiv:2505.22881 (v1), https://arxiv.org/abs/2505.22881v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Order.Compact

/-!
# Cost Metrics, Smart Surrogate Losses, and Robust Reformulations

This module formalizes the problem formulation, cost and surrogate metrics, SPO-RC and SPO-RC+
loss functions, and robust dual-norm problem reformulations from Sections 2 and 4 (and Appendix C)
of *Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust Constraints*
(`arXiv:2505.22881v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_22881.robustFeasibleSet`, `Papers.arxiv_2505_22881.contextFeasibleSet`:
  robust feasible set $\mathcal{S}(\hat{\mathcal{U}}) = \{\mathbf{w} \in S \mid \forall \mathbf{a}
  \in \hat{\mathcal{U}},\, h(\mathbf{w}; \mathbf{a}) \le 0\}$ and context-indexed
  $\mathcal{S}(\mathbf{x}) = \mathcal{S}(\mathcal{U}(\mathbf{x}))$.
- `Papers.arxiv_2505_22881.isClosed_robustFeasibleSet`,
  `Papers.arxiv_2505_22881.isCompact_robustFeasibleSet`,
  `Papers.arxiv_2505_22881.convex_robustFeasibleSet`: closedness, compactness, and convexity.
- `Papers.arxiv_2505_22881.integral_inner_cost_eq`,
  `Papers.arxiv_2505_22881.conditional_chance_feasible_of_robust`,
  `Papers.arxiv_2505_22881.marginal_chance_feasible_of_robust`: objective linearity of
  expectation and conditional/marginal robust-to-chance feasibility guarantees.
- `Papers.arxiv_2505_22881.optimalSolutionSet`, `Papers.arxiv_2505_22881.IsValidOracle`,
  `Papers.arxiv_2505_22881.optimalOracle`: optimal solution set
  $W^*(\hat{\mathbf{c}}, \hat{\mathcal{U}})$, valid oracle predicate, and selection oracle.
- `Papers.arxiv_2505_22881.costMetric`, `Papers.arxiv_2505_22881.costPlusMetric`,
  `Papers.arxiv_2505_22881.costMetric_le_costPlusMetric`,
  `Papers.arxiv_2505_22881.costPlusMetric_subgradient`,
  `Papers.arxiv_2505_22881.convexOn_costPlusMetric`: decision cost metric $\mathrm{cost}$,
  surrogate $\mathrm{cost}_+$, upper bound, explicit subgradient, and convexity.
- `Papers.arxiv_2505_22881.singletonUncertainty`, `Papers.arxiv_2505_22881.objectiveSpread`,
  `Papers.arxiv_2505_22881.sporcLoss`, `Papers.arxiv_2505_22881.sporcPlusLoss`,
  `Papers.arxiv_2505_22881.normSporcTest`: hindsight singleton uncertainty $\delta_{\mathbf{a}}$,
  objective spread $\Delta_S(\mathcal{C})$, SPO-RC and SPO-RC+ losses, and normalized test metric.
- `Papers.arxiv_2505_22881.knapsack_l2_robust_iff_socp`,
  `Papers.arxiv_2505_22881.knapsack_l1_robust_iff_lp`,
  `Papers.arxiv_2505_22881.alloy_l2_robust_iff_socp`, `Papers.arxiv_2505_22881.toyMeanC1`,
  `Papers.arxiv_2505_22881.toyMeanC2`, `Papers.arxiv_2505_22881.toyXBar1`,
  `Papers.arxiv_2505_22881.toyXBar2`: SOCP/LP robust counterparts and toy expectation curves.

## Source correspondence

- Section 2 (`arXiv-cspo1.tex:1-21`): chance-constrained problem (1), robust counterpart (2),
  linearity of expectation, and Remark 2.1.
- Section 2.1 (`arXiv-cspo2.tex:1-33`): robust problem $\mathcal{P}(\hat{\mathbf{c}},
  \hat{\mathcal{U}})$, optimal solution set $W^*(\hat{\mathbf{c}}, \hat{\mathcal{U}})$, cost
  metrics $\mathrm{cost}$ and $\mathrm{cost}_+$, and Proposition 2.2.
- Section 2.3 (`arXiv-cspo2.tex:67-91`): singleton uncertainty set $\delta_{\mathbf{a}}$, objective
  spread $\Delta_S(\mathcal{C})$, and SPO-RC / SPO-RC+ losses.
- Section 4 & Appendix C (`arXiv-numerical.tex:4-6`, `arXiv-knapsack.tex:20-24`,
  `arXiv-knapsack_l1.tex:1-2`, `arXiv-cover.tex:1-5`, `arXiv-supp.tex:167-238`): normalized test
  metric $\mathrm{NormSPORCTest}$, SOCP/LP robust counterparts, and two-item toy curves.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2505_22881

open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

variable {d m l p : ℕ}

/-! ### Section 2: Robust Feasible Sets and Chance-Constrained Guarantees -/

/-- The robust feasible set $\mathcal{S}(\hat{\mathcal{U}}) = \{\mathbf{w} \in S \mid \forall
\mathbf{a} \in \hat{\mathcal{U}}, \, h(\mathbf{w}; \mathbf{a}) \le 0\}$ for base domain $S \subseteq
\mathbb{R}^d$, constraint map $h : \mathbb{R}^d \times \mathbb{R}^m \to \mathbb{R}^l$, and
uncertainty set $U \subseteq \mathbb{R}^m$. -/
@[expose] def robustFeasibleSet (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (U : Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w ∈ S | ∀ a ∈ U, h w a ≤ 0}

/-- Definitional unfolding of `robustFeasibleSet`. -/
theorem robustFeasibleSet_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    robustFeasibleSet S h U = {w ∈ S | ∀ a ∈ U, h w a ≤ 0} := rfl

/-- Membership characterization for `robustFeasibleSet`. -/
@[simp, grind =] theorem mem_robustFeasibleSet_iff {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ robustFeasibleSet S h U ↔ w ∈ S ∧ ∀ a ∈ U, h w a ≤ 0 := Iff.rfl

/-- With an empty uncertainty set, the robust feasible set coincides with the base domain $S$. -/
@[simp] theorem robustFeasibleSet_empty (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)) :
    robustFeasibleSet S h ∅ = S := by ext w; simp

/-- Every robust feasible solution belongs to the base domain $S$. -/
theorem robustFeasibleSet_subset {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} : robustFeasibleSet S h U ⊆ S := fun _ hw ↦ hw.1

/-- Enlarging the uncertainty set shrinks the robust feasible set. -/
theorem robustFeasibleSet_anti {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin m))} (hU : U₁ ⊆ U₂) :
    robustFeasibleSet S h U₂ ⊆ robustFeasibleSet S h U₁ :=
  fun _ hw ↦ ⟨hw.1, fun a ha ↦ hw.2 a (hU ha)⟩

/-- Monotonicity of `robustFeasibleSet` in the base set $S$. -/
theorem robustFeasibleSet_mono_set {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hS : S₁ ⊆ S₂) :
    robustFeasibleSet S₁ h U ⊆ robustFeasibleSet S₂ h U := fun _ hw ↦ ⟨hS hw.1, hw.2⟩

/-- The context-dependent robust feasible set $\mathcal{S}(\mathbf{x}) =
\mathcal{S}(\mathcal{U}(\mathbf{x}))$ induced by a context-indexed uncertainty set family
$\mathcal{U} : \mathbb{R}^p \to \mathcal{P}(\mathbb{R}^m)$. -/
@[expose] def contextFeasibleSet (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin d)) := robustFeasibleSet S h (U x)

/-- Definitional unfolding of `contextFeasibleSet`. -/
theorem contextFeasibleSet_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin p)) :
    contextFeasibleSet S h U x = robustFeasibleSet S h (U x) := rfl

/-- Evaluation of `contextFeasibleSet` at a context vector $x$. -/
@[simp, grind =] theorem contextFeasibleSet_apply (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin p)) :
    contextFeasibleSet S h U x = {w ∈ S | ∀ a ∈ U x, h w a ≤ 0} := rfl

/-- Membership characterization for `contextFeasibleSet`. -/
theorem mem_contextFeasibleSet_iff {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin p)} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ contextFeasibleSet S h U x ↔ w ∈ S ∧ ∀ a ∈ U x, h w a ≤ 0 := Iff.rfl

private theorem robustFeasibleSet_eq_inter_iInter (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (U : Set (EuclideanSpace ℝ (Fin m))) : robustFeasibleSet S h U =
      S ∩ ⋂ a ∈ U, ⋂ k : Fin l, (fun w ↦ h w a k) ⁻¹' Iic 0 := by
  ext w; simp [robustFeasibleSet, Pi.le_def]

/-- If the base set $S$ is closed and each scalar constraint component $w \mapsto h(w; a)_k$ is
continuous for every $a \in U$, then `robustFeasibleSet S h U` is closed. -/
theorem isClosed_robustFeasibleSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hS : IsClosed S)
    (hh : ∀ a ∈ U, ∀ k : Fin l, Continuous (fun w ↦ h w a k)) :
    IsClosed (robustFeasibleSet S h U) := by
  rw [robustFeasibleSet_eq_inter_iInter]; exact hS.inter (isClosed_biInter fun a ha ↦
    isClosed_iInter fun k ↦ isClosed_Iic.preimage (hh a ha k))

/-- If the base set $S$ is compact and each scalar constraint component $w \mapsto h(w; a)_k$ is
continuous for every $a \in U$, then `robustFeasibleSet S h U` is compact. -/
theorem isCompact_robustFeasibleSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hS : IsCompact S)
    (hh : ∀ a ∈ U, ∀ k : Fin l, Continuous (fun w ↦ h w a k)) :
    IsCompact (robustFeasibleSet S h U) :=
  hS.of_isClosed_subset (isClosed_robustFeasibleSet hS.isClosed hh) robustFeasibleSet_subset

/-- If the base set $S$ is convex and each scalar constraint component $w \mapsto h(w; a)_k$ is
convex on $S$ for every $a \in U$, then `robustFeasibleSet S h U` is convex. -/
theorem convex_robustFeasibleSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hS : Convex ℝ S)
    (hh : ∀ a ∈ U, ∀ k : Fin l, ConvexOn ℝ S (fun w ↦ h w a k)) :
    Convex ℝ (robustFeasibleSet S h U) := by
  intro w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ ht
  refine ⟨hS hw₁.1 hw₂.1 ht₁ ht₂ ht, fun a ha k ↦ ?_⟩
  calc
    h (t₁ • w₁ + t₂ • w₂) a k ≤ t₁ * h w₁ a k + t₂ * h w₂ a k :=
      (hh a ha k).2 hw₁.1 hw₂.1 ht₁ ht₂ ht
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht₁ (hw₁.2 a ha k))
      (mul_nonpos_of_nonneg_of_nonpos ht₂ (hw₂.2 a ha k))

/-- Linearity of expectation for the linear objective: $\int \langle \mathbf{c},
\mathbf{w}\rangle\,\mathrm{d}\nu(\mathbf{c}) = \langle \int \mathbf{c}\,\mathrm{d}\nu(\mathbf{c}),
\mathbf{w}\rangle$ for any measure $\nu$ with $\mathrm{id}$ integrable. -/
theorem integral_inner_cost_eq (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) ν) (w : EuclideanSpace ℝ (Fin d)) :
    (∫ c, ⟪c, w⟫ ∂ν) = ⟪∫ c, c ∂ν, w⟫ := by
  have hcomm : ∀ c : EuclideanSpace ℝ (Fin d), ⟪c, w⟫ = innerSL ℝ w c := by
    intro c; rw [real_inner_comm]; rfl
  simp_rw [hcomm]; exact ContinuousLinearMap.integral_comp_comm (innerSL ℝ w) hint

/-- Pointwise inclusion underlying the robust-to-chance feasibility guarantee: if $w \in
\mathcal{S}(U)$, then $U \subseteq \{a \mid h(w; a) \le 0\}$. -/
theorem subset_feasibleParamSet_of_mem_robustFeasibleSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ robustFeasibleSet S h U) : U ⊆ {a | h w a ≤ 0} := fun a ha ↦ hw.2 a ha

/-- Conditional robust-to-chance feasibility guarantee: if a decision $w$ is robust feasible for
$\mathcal{U}(x)$ and $\mathcal{U}(x)$ has conditional probability at least $1 - \alpha$ under
$\nu_a$, then $w \in S$ and $h(w; a) \le 0$ holds with probability at least $1 - \alpha$ under
$\nu_a$. -/
theorem conditional_chance_feasible_of_robust {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin p)} {w : EuclideanSpace ℝ (Fin d)}
    (νa : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure νa] {α : ℝ}
    (hw : w ∈ robustFeasibleSet S h (U x)) (hcov : 1 - α ≤ νa.real (U x)) :
    w ∈ S ∧ 1 - α ≤ νa.real {a | h w a ≤ 0} := ⟨hw.1, hcov.trans (measureReal_mono
    (subset_feasibleParamSet_of_mem_robustFeasibleSet hw) (measure_ne_top νa _))⟩

/-- Marginal robust-to-chance feasibility guarantee: if a contextual decision rule $x \mapsto w(x)$
is robust feasible for $\mathcal{U}(x)$ at every context $x$ and the marginal coverage event $a \in
\mathcal{U}(x)$ has probability at least $1 - \alpha$ under the joint distribution $D$ of $(x, c,
a)$, then $w(x) \in S$ and $h(w(x); a) \le 0$ holds with joint probability at least $1 - \alpha$. -/
theorem marginal_chance_feasible_of_robust {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {w : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    (D : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure D] {α : ℝ}
    (hw : ∀ x, w x ∈ robustFeasibleSet S h (U x)) (hcov : 1 - α ≤ D.real {z | z.2.2 ∈ U z.1}) :
    1 - α ≤ D.real {z | w z.1 ∈ S ∧ h (w z.1) z.2.2 ≤ 0} := hcov.trans (measureReal_mono
    (fun z hz ↦ ⟨(hw z.1).1, (hw z.1).2 z.2.2 hz⟩) (measure_ne_top D _))

/-! ### Section 2.1: Optimal Solution Sets, Oracles, `cost`, `cost_+`, and Subgradients -/

/-- The optimal solution set $W^*(\hat{\mathbf{c}}, \hat{\mathcal{U}}) = \arg\min_{\mathbf{w} \in
\mathcal{S}(\hat{\mathcal{U}})} \hat{\mathbf{c}}^\top \mathbf{w}$ of the robust optimization problem
$\mathcal{P}(\hat{\mathbf{c}}, \hat{\mathcal{U}})$. -/
@[expose] def optimalSolutionSet (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (cHat : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin d)) := {w ∈ robustFeasibleSet S h U |
    ∀ w' ∈ robustFeasibleSet S h U, ⟪cHat, w⟫ ≤ ⟪cHat, w'⟫}

/-- Definitional unfolding of `optimalSolutionSet`. -/
theorem optimalSolutionSet_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (cHat : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) :
    optimalSolutionSet S h cHat U = {w ∈ robustFeasibleSet S h U |
        ∀ w' ∈ robustFeasibleSet S h U, ⟪cHat, w⟫ ≤ ⟪cHat, w'⟫} := rfl

/-- Membership characterization for `optimalSolutionSet`. -/
@[simp, grind =] theorem mem_optimalSolutionSet_iff {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {cHat : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    {w : EuclideanSpace ℝ (Fin d)} : w ∈ optimalSolutionSet S h cHat U ↔
      w ∈ robustFeasibleSet S h U ∧
        ∀ w' ∈ robustFeasibleSet S h U, ⟪cHat, w⟫ ≤ ⟪cHat, w'⟫ := Iff.rfl

/-- Every optimal solution is robust feasible. -/
theorem optimalSolutionSet_subset_robustFeasibleSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {cHat : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))} :
    optimalSolutionSet S h cHat U ⊆ robustFeasibleSet S h U := fun _ hw ↦ hw.1

/-- Every optimal solution belongs to the base domain $S$. -/
theorem optimalSolutionSet_subset_base {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {cHat : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))} :
    optimalSolutionSet S h cHat U ⊆ S :=
  optimalSolutionSet_subset_robustFeasibleSet.trans robustFeasibleSet_subset

/-- Any two optimal solutions in $W^*(\hat{\mathbf{c}}, \hat{\mathcal{U}})$ achieve the same
objective value with respect to $\hat{\mathbf{c}}$. -/
theorem inner_eq_of_mem_optimalSolutionSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {cHat : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ optimalSolutionSet S h cHat U)
    (hw₂ : w₂ ∈ optimalSolutionSet S h cHat U) : ⟪cHat, w₁⟫ = ⟪cHat, w₂⟫ :=
  le_antisymm (hw₁.2 w₂ hw₂.1) (hw₂.2 w₁ hw₁.1)

/-- If the robust feasible set $\mathcal{S}(U)$ is convex, then the optimal solution set
$W^*(\hat{\mathbf{c}}, U)$ is convex for every cost vector $\hat{\mathbf{c}}$. -/
theorem convex_optimalSolutionSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (cHat : EuclideanSpace ℝ (Fin d))
    (hconv : Convex ℝ (robustFeasibleSet S h U)) : Convex ℝ (optimalSolutionSet S h cHat U) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨hconv hw₁.1 hw₂.1 ha hb hab, fun w' hw' ↦ ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    a * ⟪cHat, w₁⟫ + b * ⟪cHat, w₂⟫ ≤ a * ⟪cHat, w'⟫ + b * ⟪cHat, w'⟫ :=
      add_le_add (mul_le_mul_of_nonneg_left (hw₁.2 w' hw') ha)
        (mul_le_mul_of_nonneg_left (hw₂.2 w' hw') hb)
    _ = ⟪cHat, w'⟫ := by rw [← add_mul, hab, one_mul]

/-- If the robust feasible set $\mathcal{S}(U)$ is nonempty and compact, then the optimal solution
set $W^*(\hat{\mathbf{c}}, U)$ is nonempty for every predicted cost vector $\hat{\mathbf{c}}$. -/
theorem optimalSolutionSet_nonempty {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (cHat : EuclideanSpace ℝ (Fin d))
    (hne : (robustFeasibleSet S h U).Nonempty) (hcomp : IsCompact (robustFeasibleSet S h U)) :
    (optimalSolutionSet S h cHat U).Nonempty := by
  have hcont : ContinuousOn (fun w ↦ ⟪cHat, w⟫) (robustFeasibleSet S h U) :=
    (continuous_const.inner continuous_id).continuousOn
  rcases hcomp.exists_isMinOn hne hcont with ⟨w, hw, hmin⟩; exact ⟨w, hw, fun w' hw' ↦ hmin hw'⟩

/-- Predicate stating that a selection map $w^* : \mathbb{R}^d \times \mathcal{P}(\mathbb{R}^m) \to
\mathbb{R}^d$ returns an optimal solution $w^*(\hat{\mathbf{c}}, U) \in W^*(\hat{\mathbf{c}}, U)$
whenever the robust feasible set $\mathcal{S}(U)$ is nonempty and compact. -/
@[expose] def IsValidOracle (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)) :
    Prop := ∀ cHat U, (robustFeasibleSet S h U).Nonempty →
    IsCompact (robustFeasibleSet S h U) → wStar cHat U ∈ optimalSolutionSet S h cHat U

/-- Definitional unfolding of `IsValidOracle`. -/
theorem isValidOracle_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)) :
    IsValidOracle S h wStar ↔ ∀ cHat U, (robustFeasibleSet S h U).Nonempty →
      IsCompact (robustFeasibleSet S h U) → wStar cHat U ∈ optimalSolutionSet S h cHat U := Iff.rfl

/-- Canonical optimization oracle selecting a minimizer from $W^*(\hat{\mathbf{c}}, U)$ whenever it
is nonempty, and returning $0$ otherwise. -/
@[expose] noncomputable def optimalOracle (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (cHat : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) :
    EuclideanSpace ℝ (Fin d) := by
  classical exact if hne : (optimalSolutionSet S h cHat U).Nonempty then hne.some else 0

/-- Definitional unfolding of `optimalOracle`. -/
theorem optimalOracle_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (cHat : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) :
    optimalOracle S h cHat U =
      (by classical exact if hne : (optimalSolutionSet S h cHat U).Nonempty then hne.some else 0) :=
  rfl

/-- Whenever the robust feasible set $\mathcal{S}(U)$ is nonempty and compact, `optimalOracle`
selects an element of $W^*(\hat{\mathbf{c}}, U)$. -/
theorem optimalOracle_mem_optimalSolutionSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (cHat : EuclideanSpace ℝ (Fin d))
    (hne : (robustFeasibleSet S h U).Nonempty) (hcomp : IsCompact (robustFeasibleSet S h U)) :
    optimalOracle S h cHat U ∈ optimalSolutionSet S h cHat U := by
  classical
  have hopt : (optimalSolutionSet S h cHat U).Nonempty := optimalSolutionSet_nonempty cHat hne hcomp
  simp only [optimalOracle_def, hopt, ↓reduceDIte]; exact hopt.some_mem

/-- The canonical `optimalOracle` satisfies `IsValidOracle`. -/
theorem isValidOracle_optimalOracle (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)) :
    IsValidOracle S h (optimalOracle S h) :=
  fun cHat _ hne hcomp ↦ optimalOracle_mem_optimalSolutionSet cHat hne hcomp

/-- The true decision cost metric $\mathrm{cost}(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}}) :=
\mathbf{c}^\top w^*(\hat{\mathbf{c}}, \hat{\mathcal{U}})$ evaluating the oracle decision
$w^*(\hat{\mathbf{c}}, \hat{\mathcal{U}})$ under the realized cost vector $\mathbf{c}$. -/
@[expose] noncomputable def costMetric
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ⟪c, wStar cHat U⟫

/-- Definitional unfolding of `costMetric`. -/
theorem costMetric_def
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) :
    costMetric wStar cHat c U = ⟪c, wStar cHat U⟫ := rfl

/-- Evaluation of `costMetric`. -/
@[simp, grind =] theorem costMetric_apply
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) :
    costMetric wStar cHat c U = ⟪c, wStar cHat U⟫ := rfl

/-- The cost metric is minimized when the predicted cost vector $\hat{\mathbf{c}}$ equals the true
cost vector $\mathbf{c}$. -/
theorem costMetric_self_le {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hc : wStar c U ∈ optimalSolutionSet S h c U) (hcHat : wStar cHat U ∈ robustFeasibleSet S h U) :
    costMetric wStar c c U ≤ costMetric wStar cHat c U := hc.2 (wStar cHat U) hcHat

/-- The tractable convex surrogate cost metric $\mathrm{cost}_+(\hat{\mathbf{c}}, \mathbf{c};
\hat{\mathcal{U}}) := \sup_{\mathbf{w} \in \mathcal{S}(\hat{\mathcal{U}})} (\mathbf{c} -
2\hat{\mathbf{c}})^\top \mathbf{w} + 2\hat{\mathbf{c}}^\top w^*(\mathbf{c}, \hat{\mathcal{U}})$. -/
@[expose] noncomputable def costPlusMetric (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  sSup ((fun w ↦ ⟪c - (2 : ℝ) • cHat, w⟫) '' robustFeasibleSet S h U) + 2 * ⟪cHat, wStar c U⟫

/-- Definitional unfolding of `costPlusMetric`. -/
theorem costPlusMetric_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m))) :
    costPlusMetric S h wStar cHat c U =
      sSup ((fun w ↦ ⟪c - (2 : ℝ) • cHat, w⟫) '' robustFeasibleSet S h U) +
        2 * ⟪cHat, wStar c U⟫ := rfl

private theorem bddAbove_image_inner_of_isBounded
    {T : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded T)
    (v : EuclideanSpace ℝ (Fin d)) : BddAbove ((fun w ↦ ⟪v, w⟫) '' T) := by
  rcases hbdd.subset_closedBall 0 with ⟨R, hR⟩
  refine ⟨‖v‖ * R, fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ (real_inner_le_norm v w).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hw)) (norm_nonneg v))⟩

private theorem le_sSup_image_inner_of_isBounded
    {T : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded T)
    (v : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ T) :
    ⟪v, w⟫ ≤ sSup ((fun w' ↦ ⟪v, w'⟫) '' T) :=
  le_csSup (bddAbove_image_inner_of_isBounded hbdd v) ⟨w, hw, rfl⟩

/-- When $w^*(2\hat{\mathbf{c}} - \mathbf{c}, U) \in W^*(2\hat{\mathbf{c}} - \mathbf{c}, U)$, it
maximizes $(\mathbf{c} - 2\hat{\mathbf{c}})^\top \mathbf{w}$ over $\mathcal{S}(U)$, so the supremum
in $\mathrm{cost}_+$ equals $(\mathbf{c} - 2\hat{\mathbf{c}})^\top w^*(2\hat{\mathbf{c}} -
\mathbf{c}, U)$. -/
theorem sSup_inner_eq_of_mem_optimalSolutionSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ optimalSolutionSet S h ((2 : ℝ) • cHat - c) U) :
    sSup ((fun w ↦ ⟪c - (2 : ℝ) • cHat, w⟫) '' robustFeasibleSet S h U) =
      ⟪c - (2 : ℝ) • cHat, w₀⟫ := by
  refine IsGreatest.csSup_eq ⟨⟨w₀, hw₀.1, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩; dsimp only
  have hle : ⟪(2 : ℝ) • cHat - c, w₀⟫ ≤ ⟪(2 : ℝ) • cHat - c, w⟫ := hw₀.2 w hw
  have hneg : c - (2 : ℝ) • cHat = -((2 : ℝ) • cHat - c) := by abel
  rw [hneg, inner_neg_left, inner_neg_left]; exact neg_le_neg hle

/-- Oracle evaluation formula for $\mathrm{cost}_+$: when $w^*(2\hat{\mathbf{c}} - \mathbf{c}, U)
\in W^*(2\hat{\mathbf{c}} - \mathbf{c}, U)$, $\mathrm{cost}_+(\hat{\mathbf{c}}, \mathbf{c}; U) =
(\mathbf{c} - 2\hat{\mathbf{c}})^\top w^*(2\hat{\mathbf{c}} - \mathbf{c}, U) +
2\hat{\mathbf{c}}^\top w^*(\mathbf{c}, U)$. -/
theorem costPlusMetric_eq_of_mem_optimalSolutionSet {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hw₀ : wStar ((2 : ℝ) • cHat - c) U ∈ optimalSolutionSet S h ((2 : ℝ) • cHat - c) U) :
    costPlusMetric S h wStar cHat c U = ⟪c - (2 : ℝ) • cHat, wStar ((2 : ℝ) • cHat - c) U⟫ +
        2 * ⟪cHat, wStar c U⟫ := by
  rw [costPlusMetric_def, sSup_inner_eq_of_mem_optimalSolutionSet hw₀]

/-- The convex surrogate $\mathrm{cost}_+$ upper bounds the true decision cost metric
$\mathrm{cost}$: $\mathrm{cost}(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}}) \le
\mathrm{cost}_+(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}})$ for all $\hat{\mathbf{c}} \in
\mathbb{R}^d$. -/
theorem costMetric_le_costPlusMetric {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hwHat : wStar cHat U ∈ optimalSolutionSet S h cHat U)
    (hwc : wStar c U ∈ robustFeasibleSet S h U)
    (hbdd : Bornology.IsBounded (robustFeasibleSet S h U)) :
    costMetric wStar cHat c U ≤ costPlusMetric S h wStar cHat c U := by
  have h1 : ⟪c - (2 : ℝ) • cHat, wStar cHat U⟫ ≤
      sSup ((fun w ↦ ⟪c - (2 : ℝ) • cHat, w⟫) '' robustFeasibleSet S h U) :=
    le_sSup_image_inner_of_isBounded hbdd (c - (2 : ℝ) • cHat) hwHat.1
  have h2 : ⟪cHat, wStar cHat U⟫ ≤ ⟪cHat, wStar c U⟫ := hwHat.2 (wStar c U) hwc
  have hexp : ⟪c, wStar cHat U⟫ =
      ⟪c - (2 : ℝ) • cHat, wStar cHat U⟫ + 2 * ⟪cHat, wStar cHat U⟫ := by
    rw [inner_sub_left, real_inner_smul_left]; ring
  rw [costMetric_def, costPlusMetric_def, hexp]; linarith

/-- Subgradient inequality for $\mathrm{cost}_+$: the vector $2(w^*(\mathbf{c}, \hat{\mathcal{U}}) -
w^*(2\hat{\mathbf{c}} - \mathbf{c}, \hat{\mathcal{U}}))$ is a subgradient of $\hat{\mathbf{c}}
\mapsto \mathrm{cost}_+(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}})$ at $\hat{\mathbf{c}}$. -/
theorem costPlusMetric_subgradient {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hw₀ : wStar ((2 : ℝ) • cHat - c) U ∈ optimalSolutionSet S h ((2 : ℝ) • cHat - c) U)
    (hbdd : Bornology.IsBounded (robustFeasibleSet S h U)) (cHat' : EuclideanSpace ℝ (Fin d)) :
    costPlusMetric S h wStar cHat c U +
      ⟪(2 : ℝ) • (wStar c U - wStar ((2 : ℝ) • cHat - c) U), cHat' - cHat⟫ ≤
      costPlusMetric S h wStar cHat' c U := by
  set w₀ := wStar ((2 : ℝ) • cHat - c) U
  have hEq : costPlusMetric S h wStar cHat c U = ⟪c - (2 : ℝ) • cHat, w₀⟫ + 2 * ⟪cHat, wStar c U⟫ :=
    costPlusMetric_eq_of_mem_optimalSolutionSet hw₀
  have hle : ⟪c - (2 : ℝ) • cHat', w₀⟫ ≤
      sSup ((fun w ↦ ⟪c - (2 : ℝ) • cHat', w⟫) '' robustFeasibleSet S h U) :=
    le_sSup_image_inner_of_isBounded hbdd (c - (2 : ℝ) • cHat') hw₀.1
  have halg : (⟪c - (2 : ℝ) • cHat, w₀⟫ + 2 * ⟪cHat, wStar c U⟫) +
      ⟪(2 : ℝ) • (wStar c U - w₀), cHat' - cHat⟫ =
      ⟪c - (2 : ℝ) • cHat', w₀⟫ + 2 * ⟪cHat', wStar c U⟫ := by
    rw [real_inner_smul_left, inner_sub_right, inner_sub_left, inner_sub_left,
      inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (wStar c U) cHat', real_inner_comm (wStar c U) cHat,
      real_inner_comm w₀ cHat', real_inner_comm w₀ cHat]; ring
  rw [hEq, halg, costPlusMetric_def]; linarith

/-- The surrogate cost metric $\hat{\mathbf{c}} \mapsto \mathrm{cost}_+(\hat{\mathbf{c}},
\mathbf{c}; \hat{\mathcal{U}})$ is a convex function on $\mathbb{R}^d$ whenever the robust feasible
set $\mathcal{S}(\hat{\mathcal{U}})$ is nonempty and compact and $w^*$ is a valid oracle. -/
theorem convexOn_costPlusMetric {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    (c : EuclideanSpace ℝ (Fin d)) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hne : (robustFeasibleSet S h U).Nonempty) (hcomp : IsCompact (robustFeasibleSet S h U))
    (hwStar : IsValidOracle S h wStar) :
    ConvexOn ℝ univ (fun cHat ↦ costPlusMetric S h wStar cHat c U) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y; set g := (2 : ℝ) • (wStar c U - wStar ((2 : ℝ) • z - c) U)
  have hsub := costPlusMetric_subgradient (hwStar ((2 : ℝ) • z - c) U hne hcomp) hcomp.isBounded
  have hx : costPlusMetric S h wStar z c U + ⟪g, x - z⟫ ≤ costPlusMetric S h wStar x c U := hsub x
  have hy : costPlusMetric S h wStar z c U + ⟪g, y - z⟫ ≤ costPlusMetric S h wStar y c U := hsub y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    dsimp [z]; rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have hinner : a * ⟪g, x - z⟫ + b * ⟪g, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hmulx := mul_le_mul_of_nonneg_left hx ha; have hmuly := mul_le_mul_of_nonneg_left hy hb
  have hz : (a + b) * costPlusMetric S h wStar z c U = costPlusMetric S h wStar z c U := by
    rw [hab, one_mul]
  change costPlusMetric S h wStar z c U ≤
    a * costPlusMetric S h wStar x c U + b * costPlusMetric S h wStar y c U
  linarith

/-! ### Section 2.3: SPO-RC and SPO-RC+ Loss Functions -/

/-- The singleton uncertainty set $\delta_{\mathbf{a}} := \{\tilde{\mathbf{a}} \mid
\tilde{\mathbf{a}} = \mathbf{a}\} = \{\mathbf{a}\}$ representing hindsight knowledge of the realized
constraint parameter $\mathbf{a}$. -/
@[expose]
def singletonUncertainty (a : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) := {a}

/-- Definitional unfolding of `singletonUncertainty`. -/
theorem singletonUncertainty_def (a : EuclideanSpace ℝ (Fin m)) :
    singletonUncertainty a = {a} := rfl

/-- Membership characterization for `singletonUncertainty`. -/
@[simp, grind =] theorem mem_singletonUncertainty_iff {a b : EuclideanSpace ℝ (Fin m)} :
    b ∈ singletonUncertainty a ↔ b = a := Iff.rfl

/-- If the realized constraint parameter $\mathbf{a}$ lies in the uncertainty set $U$, then every
robust feasible solution in $\mathcal{S}(U)$ is also feasible for the hindsight singleton
uncertainty set $\delta_{\mathbf{a}}$. -/
theorem robustFeasibleSet_subset_singletonUncertainty {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ U) :
    robustFeasibleSet S h U ⊆ robustFeasibleSet S h (singletonUncertainty a) :=
  robustFeasibleSet_anti (singleton_subset_iff.mpr ha)

/-- The worst-case objective value spread $\Delta_S(\mathcal{C}) := \sup_{\mathbf{c} \in
\mathcal{C}} \left(\sup_{\mathbf{w} \in S} \mathbf{c}^\top \mathbf{w} - \inf_{\mathbf{w} \in S}
\mathbf{c}^\top \mathbf{w}\right)$ over decisions in $S$ and cost vectors in $\mathcal{C}$. -/
@[expose] noncomputable def objectiveSpread (S C : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun c ↦ sSup ((fun w ↦ ⟪c, w⟫) '' S) - sInf ((fun w ↦ ⟪c, w⟫) '' S)) '' C)

/-- Definitional unfolding of `objectiveSpread`. -/
theorem objectiveSpread_def (S C : Set (EuclideanSpace ℝ (Fin d))) : objectiveSpread S C =
      sSup ((fun c ↦ sSup ((fun w ↦ ⟪c, w⟫) '' S) - sInf ((fun w ↦ ⟪c, w⟫) '' S)) '' C) := rfl

private theorem bddBelow_image_inner_of_isBounded
    {T : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded T)
    (v : EuclideanSpace ℝ (Fin d)) : BddBelow ((fun w ↦ ⟪v, w⟫) '' T) := by
  rcases hbdd.subset_closedBall 0 with ⟨R, hR⟩
  refine ⟨-(‖v‖ * R), ?_⟩
  rintro _ ⟨w, hw, rfl⟩; have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hR hw)
  have h1 : -⟪v, w⟫ = ⟪-v, w⟫ := by rw [inner_neg_left]
  have h2 : ⟪-v, w⟫ ≤ ‖v‖ * R := by
    calc
      ⟪-v, w⟫ ≤ ‖-v‖ * ‖w‖ := real_inner_le_norm (-v) w
      _ = ‖v‖ * ‖w‖ := by rw [norm_neg]
      _ ≤ ‖v‖ * R := mul_le_mul_of_nonneg_left hwR (norm_nonneg v)
  linarith

private theorem inner_le_max_mul_max_of_mem_closedBall {u v : EuclideanSpace ℝ (Fin d)} {Ru Rv : ℝ}
    (hu : u ∈ Metric.closedBall 0 Ru) (hv : v ∈ Metric.closedBall 0 Rv) :
    ⟪u, v⟫ ≤ max Ru 0 * max Rv 0 := (real_inner_le_norm u v).trans (mul_le_mul
    ((mem_closedBall_zero_iff.mp hu).trans (le_max_left Ru 0))
    ((mem_closedBall_zero_iff.mp hv).trans (le_max_left Rv 0)) (norm_nonneg v) (le_max_right Ru 0))

private theorem bddAbove_spread_image_of_isBounded {S C : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) (hC : Bornology.IsBounded C) :
    BddAbove ((fun c ↦ sSup ((fun w ↦ ⟪c, w⟫) '' S) - sInf ((fun w ↦ ⟪c, w⟫) '' S)) '' C) := by
  rcases hS.subset_closedBall 0 with ⟨Rs, hRs⟩; rcases hC.subset_closedBall 0 with ⟨Rc, hRc⟩
  refine ⟨2 * (max Rc 0 * max Rs 0), ?_⟩
  rintro _ ⟨c, hc, rfl⟩; dsimp only
  by_cases hSne : S.Nonempty
  · have hsup : sSup ((fun w ↦ ⟪c, w⟫) '' S) ≤ max Rc 0 * max Rs 0 :=
      csSup_le (hSne.image _) fun _ ⟨w, hw, hEq⟩ ↦
        hEq ▸ inner_le_max_mul_max_of_mem_closedBall (hRc hc) (hRs hw)
    have hinf : -(max Rc 0 * max Rs 0) ≤ sInf ((fun w ↦ ⟪c, w⟫) '' S) := by
      refine le_csInf (hSne.image _) ?_; rintro _ ⟨w, hw, rfl⟩
      have hnegc : -c ∈ Metric.closedBall 0 Rc := by
        simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp (hRc hc)
      have hneg := inner_le_max_mul_max_of_mem_closedBall hnegc (hRs hw)
      rw [inner_neg_left] at hneg; linarith
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hSne, image_empty, Real.sSup_empty, Real.sInf_empty, sub_zero]
    positivity

/-- For any cost vector $c \in \mathcal{C}$ and decisions $w_1, w_2 \in S$ in bounded sets $S,
\mathcal{C}$, the objective difference $\mathbf{c}^\top \mathbf{w}_1 - \mathbf{c}^\top \mathbf{w}_2$
is bounded above by $\Delta_S(\mathcal{C})$. -/
theorem inner_sub_inner_le_objectiveSpread {S C : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) (hC : Bornology.IsBounded C) {c : EuclideanSpace ℝ (Fin d)}
    (hc : c ∈ C) {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    ⟪c, w₁⟫ - ⟪c, w₂⟫ ≤ objectiveSpread S C := by
  have h1 : ⟪c, w₁⟫ ≤ sSup ((fun w ↦ ⟪c, w⟫) '' S) := le_sSup_image_inner_of_isBounded hS c hw₁
  have h2 : sInf ((fun w ↦ ⟪c, w⟫) '' S) ≤ ⟪c, w₂⟫ :=
    csInf_le (bddBelow_image_inner_of_isBounded hS c) ⟨w₂, hw₂, rfl⟩
  have h3 : sSup ((fun w ↦ ⟪c, w⟫) '' S) - sInf ((fun w ↦ ⟪c, w⟫) '' S) ≤ objectiveSpread S C :=
    le_csSup (bddAbove_spread_image_of_isBounded hS hC) ⟨c, hc, rfl⟩
  linarith

/-- The worst-case objective spread $\Delta_S(\mathcal{C})$ is nonnegative whenever $S$ and
$\mathcal{C}$ are nonempty and bounded. -/
theorem objectiveSpread_nonneg {S C : Set (EuclideanSpace ℝ (Fin d))} (hSne : S.Nonempty)
    (hCne : C.Nonempty) (hS : Bornology.IsBounded S) (hC : Bornology.IsBounded C) :
    0 ≤ objectiveSpread S C := by
  rcases hSne with ⟨w, hw⟩; rcases hCne with ⟨c, hc⟩
  have h0 : (0 : ℝ) = ⟪c, w⟫ - ⟪c, w⟫ := (sub_self _).symm
  exact h0 ▸ inner_sub_inner_le_objectiveSpread hS hC hc hw hw

/-- The SPO Robust Constraint (SPO-RC) loss function $\ell_{\mathrm{SPO-RC}}(\hat{\mathbf{c}},
\mathbf{c}; \hat{\mathcal{U}}, \mathbf{a})$, equal to $\mathrm{cost}(\hat{\mathbf{c}}, \mathbf{c};
\hat{\mathcal{U}}) - \mathbf{c}^\top w^*(\mathbf{c}, \delta_{\mathbf{a}})$ when $\mathbf{a} \in
\hat{\mathcal{U}}$ and $\Delta_S(\mathcal{C})$ otherwise. -/
@[expose] noncomputable def sporcLoss (S C : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) : ℝ := by
  classical exact if a ∈ U then
    costMetric wStar cHat c U - ⟪c, wStar c (singletonUncertainty a)⟫ else objectiveSpread S C

/-- Definitional unfolding of `sporcLoss`. -/
theorem sporcLoss_def (S C : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) : sporcLoss S C wStar cHat c U a =
      (by
        classical
        exact if a ∈ U then
          costMetric wStar cHat c U - ⟪c, wStar c (singletonUncertainty a)⟫ else
          objectiveSpread S C) := rfl

/-- Evaluation of `sporcLoss` in the covered regime $\mathbf{a} \in \hat{\mathcal{U}}$. -/
@[simp, grind =] theorem sporcLoss_of_mem (S C : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) {U : Set (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ U) : sporcLoss S C wStar cHat c U a =
      costMetric wStar cHat c U - ⟪c, wStar c (singletonUncertainty a)⟫ := by
  simp [sporcLoss_def, ha]

/-- Evaluation of `sporcLoss` in the uncovered regime $\mathbf{a} \notin \hat{\mathcal{U}}$. -/
@[simp, grind =] theorem sporcLoss_of_notMem (S C : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) {U : Set (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ∉ U) :
    sporcLoss S C wStar cHat c U a = objectiveSpread S C := by simp [sporcLoss_def, ha]

/-- The SPO-RC loss is always nonnegative: when $\mathbf{a} \in \hat{\mathcal{U}}$, the robust
decision $w^*(\hat{\mathbf{c}}, \hat{\mathcal{U}})$ is feasible for $\delta_{\mathbf{a}}$, so its
cost is at least the hindsight optimal cost $\mathbf{c}^\top w^*(\mathbf{c}, \delta_{\mathbf{a}})$;
when $\mathbf{a} \notin \hat{\mathcal{U}}$, the fallback value $\Delta_S(\mathcal{C})$ is
nonnegative. -/
theorem sporcLoss_nonneg {S C : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (hSne : S.Nonempty) (hCne : C.Nonempty)
    (hS : Bornology.IsBounded S) (hC : Bornology.IsBounded C)
    (hwHat : a ∈ U → wStar cHat U ∈ robustFeasibleSet S h U)
    (hwa : a ∈ U → wStar c (singletonUncertainty a) ∈
      optimalSolutionSet S h c (singletonUncertainty a)) : 0 ≤ sporcLoss S C wStar cHat c U a := by
  by_cases ha : a ∈ U
  · rw [sporcLoss_of_mem S C wStar cHat c ha, costMetric_def, sub_nonneg]
    exact (hwa ha).2 (wStar cHat U) (robustFeasibleSet_subset_singletonUncertainty ha (hwHat ha))
  · rw [sporcLoss_of_notMem S C wStar cHat c ha]; exact objectiveSpread_nonneg hSne hCne hS hC

/-- The SPO-RC loss is bounded above by the objective spread $\Delta_S(\mathcal{C})$ whenever $c \in
\mathcal{C}$ and the oracle decisions belong to $S$. -/
theorem sporcLoss_le_objectiveSpread {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (hS : Bornology.IsBounded S) (hC : Bornology.IsBounded C)
    (hc : c ∈ C) (hwHat : wStar cHat U ∈ S) (hwa : wStar c (singletonUncertainty a) ∈ S) :
    sporcLoss S C wStar cHat c U a ≤ objectiveSpread S C := by
  by_cases ha : a ∈ U
  · rw [sporcLoss_of_mem S C wStar cHat c ha, costMetric_def]
    exact inner_sub_inner_le_objectiveSpread hS hC hc hwHat hwa
  · rw [sporcLoss_of_notMem S C wStar cHat c ha]

/-- The SPO-RC+ surrogate loss function $\ell_{\mathrm{SPO-RC+}}(\hat{\mathbf{c}}, \mathbf{c};
\hat{\mathcal{U}}, \mathbf{a}) := \mathrm{cost}_+(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}}) -
\mathbf{c}^\top w^*(\mathbf{c}, \delta_{\mathbf{a}})$. -/
@[expose] noncomputable def sporcPlusLoss (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) : ℝ :=
  costPlusMetric S h wStar cHat c U - ⟪c, wStar c (singletonUncertainty a)⟫

/-- Definitional unfolding of `sporcPlusLoss`. -/
theorem sporcPlusLoss_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) : sporcPlusLoss S h wStar cHat c U a =
      costPlusMetric S h wStar cHat c U - ⟪c, wStar c (singletonUncertainty a)⟫ := rfl

/-- Evaluation of `sporcPlusLoss`. -/
@[simp, grind =] theorem sporcPlusLoss_apply (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (cHat c : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) : sporcPlusLoss S h wStar cHat c U a =
      costPlusMetric S h wStar cHat c U - ⟪c, wStar c (singletonUncertainty a)⟫ := rfl

/-- In the covered region $\mathbf{a} \in \hat{\mathcal{U}}$, the SPO-RC+ surrogate loss is a valid
upper bound on the SPO-RC loss: $\ell_{\mathrm{SPO-RC}}(\hat{\mathbf{c}}, \mathbf{c};
\hat{\mathcal{U}}, \mathbf{a}) \le \ell_{\mathrm{SPO-RC+}}(\hat{\mathbf{c}}, \mathbf{c};
\hat{\mathcal{U}}, \mathbf{a})$. -/
theorem sporcLoss_le_sporcPlusLoss_of_mem {S C : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ U)
    (hwHat : wStar cHat U ∈ optimalSolutionSet S h cHat U)
    (hwc : wStar c U ∈ robustFeasibleSet S h U)
    (hbdd : Bornology.IsBounded (robustFeasibleSet S h U)) :
    sporcLoss S C wStar cHat c U a ≤ sporcPlusLoss S h wStar cHat c U a := by
  rw [sporcLoss_of_mem S C wStar cHat c ha, sporcPlusLoss_def]
  exact sub_le_sub_right (costMetric_le_costPlusMetric hwHat hwc hbdd) _

/-- The SPO-RC+ surrogate loss $\hat{\mathbf{c}} \mapsto \ell_{\mathrm{SPO-RC+}}(\hat{\mathbf{c}},
\mathbf{c}; \hat{\mathcal{U}}, \mathbf{a})$ is convex on $\mathbb{R}^d$. -/
theorem convexOn_sporcPlusLoss {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    (c : EuclideanSpace ℝ (Fin d)) {U : Set (EuclideanSpace ℝ (Fin m))}
    (a : EuclideanSpace ℝ (Fin m)) (hne : (robustFeasibleSet S h U).Nonempty)
    (hcomp : IsCompact (robustFeasibleSet S h U)) (hwStar : IsValidOracle S h wStar) :
    ConvexOn ℝ univ (fun cHat ↦ sporcPlusLoss S h wStar cHat c U a) := by
  refine ⟨convex_univ, fun x hx y hy t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hconv := (convexOn_costPlusMetric c hne hcomp hwStar).2 hx hy ht₁ ht₂ ht
  have hconst : (t₁ + t₂) * ⟪c, wStar c (singletonUncertainty a)⟫ =
      ⟪c, wStar c (singletonUncertainty a)⟫ := by rw [ht, one_mul]
  change costPlusMetric S h wStar (t₁ • x + t₂ • y) c U - ⟪c, wStar c (singletonUncertainty a)⟫ ≤
    t₁ * (costPlusMetric S h wStar x c U - ⟪c, wStar c (singletonUncertainty a)⟫) +
      t₂ * (costPlusMetric S h wStar y c U - ⟪c, wStar c (singletonUncertainty a)⟫)
  change costPlusMetric S h wStar (t₁ • x + t₂ • y) c U ≤
    t₁ * costPlusMetric S h wStar x c U + t₂ * costPlusMetric S h wStar y c U at hconv
  linarith

/-! ### Section 4 & Appendix C: Evaluation Metric, Dual-Norm Reformulations, and Toy Curves -/

/-- The normalized SPO-RC out-of-sample test metric $\mathrm{NormSPORCTest}(\mathcal{Z}^n) :=
\frac{\sum_{i=1}^n \ell_{\mathrm{SPO-RC}}(f(\mathbf{x}_i), \mathbf{c}_i; \mathcal{U}(\mathbf{x}_i),
\mathbf{a}_i)}{\sum_{i=1}^n |\mathbf{c}_i^\top w^*(\mathbf{c}_i, \delta_{\mathbf{a}_i})|}$ over an
$n$-sample test dataset $\mathcal{Z}^n = \{(\mathbf{x}_i, \mathbf{c}_i, \mathbf{a}_i)\}_{i=1}^n$. -/
@[expose] noncomputable def normSporcTest {n : ℕ} (S C : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (c : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i : Fin n, sporcLoss S C wStar (f (x i)) (c i) (U (x i)) (a i)) /
    (∑ i : Fin n, |⟪c i, wStar (c i) (singletonUncertainty (a i))⟫|)

/-- Definitional unfolding of `normSporcTest`. -/
theorem normSporcTest_def {n : ℕ} (S C : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (c : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) : normSporcTest S C wStar f U x c a =
      (∑ i : Fin n, sporcLoss S C wStar (f (x i)) (c i) (U (x i)) (a i)) /
        (∑ i : Fin n, |⟪c i, wStar (c i) (singletonUncertainty (a i))⟫|) := rfl

/-- Exact SOCP reformulation of the $\ell_2$-conformal fractional knapsack robust capacity
constraint: for radius $q \ge 0$, $(\forall \mathbf{a} \in \mathbb{R}^d,\, \|\mathbf{a} -
\hat{\mathbf{a}}\|_2 \le q \implies \mathbf{a}^\top \mathbf{w} \le b) \iff q \|\mathbf{w}\|_2 \le b
- \hat{\mathbf{a}}^\top \mathbf{w}$. -/
theorem knapsack_l2_robust_iff_socp (aHat w : EuclideanSpace ℝ (Fin d)) {q : ℝ} (hq : 0 ≤ q)
    (b : ℝ) :
    (∀ a : EuclideanSpace ℝ (Fin d), ‖a - aHat‖ ≤ q → ⟪a, w⟫ ≤ b) ↔ q * ‖w‖ ≤ b - ⟪aHat, w⟫ := by
  constructor
  · intro h
    by_cases hw : ‖w‖ = 0
    · rw [hw, mul_zero, sub_nonneg]; exact h aHat (by simpa using hq)
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      let a : EuclideanSpace ℝ (Fin d) := aHat + (q / ‖w‖) • w
      have hnorm : ‖a - aHat‖ ≤ q := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hq hwpos.le), div_mul_cancel₀ q hw]
      have hle := h a hnorm
      have hexp : ⟪a, w⟫ = ⟪aHat, w⟫ + q * ‖w‖ := by
        dsimp [a]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hcancel : (q / ‖w‖) * ‖w‖ ^ 2 = q * ‖w‖ := by field_simp [hw]
        linarith
      linarith
  · intro h a ha
    have hcs : ⟪a - aHat, w⟫ ≤ q * ‖w‖ := (real_inner_le_norm (a - aHat) w).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg w))
    have hexp : ⟪a, w⟫ = ⟪aHat, w⟫ + ⟪a - aHat, w⟫ := by rw [← inner_add_left, add_sub_cancel]
    linarith

/-- The $\ell_1$-norm $\|\mathbf{v}\|_1 = \sum_{i=1}^d |v_i|$ of a vector in $\mathbb{R}^d$. -/
@[expose] def l1Norm (v : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, |v i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (v : EuclideanSpace ℝ (Fin d)) : l1Norm v = ∑ i : Fin d, |v i| := rfl

/-- Evaluation of `l1Norm`. -/
@[simp, grind =] theorem l1Norm_apply (v : EuclideanSpace ℝ (Fin d)) :
    l1Norm v = ∑ i : Fin d, |v i| := rfl

/-- The $\ell_\infty$-norm $\|\mathbf{v}\|_\infty = \max(\sup_i |v_i|, 0)$ of a vector in
$\mathbb{R}^d$. -/
@[expose] noncomputable def lInfNorm (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (range fun i : Fin d ↦ |v i|) ⊔ 0

/-- Definitional unfolding of `lInfNorm`. -/
theorem lInfNorm_def (v : EuclideanSpace ℝ (Fin d)) :
    lInfNorm v = sSup (range fun i : Fin d ↦ |v i|) ⊔ 0 := rfl

/-- Nonnegativity of `lInfNorm`. -/
theorem lInfNorm_nonneg (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ lInfNorm v := le_sup_right

/-- Every coordinate magnitude $|v_i|$ is bounded above by $\|\mathbf{v}\|_\infty$. -/
theorem abs_le_lInfNorm (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |v i| ≤ lInfNorm v :=
  (le_csSup (finite_range (fun j : Fin d ↦ |v j|)).bddAbove (mem_range_self i)).trans le_sup_left

/-- Hölder's inequality for $(\ell_1, \ell_\infty)$ on $\mathbb{R}^d$: $\langle \mathbf{u},
\mathbf{v}\rangle \le \|\mathbf{u}\|_1 \|\mathbf{v}\|_\infty$. -/
theorem inner_le_l1Norm_mul_lInfNorm (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ ≤ l1Norm u * lInfNorm v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, l1Norm_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (v i) (u i)]
  exact (le_abs_self _).trans ((abs_mul (u i) (v i)).le.trans
    (mul_le_mul_of_nonneg_left (abs_le_lInfNorm v i) (abs_nonneg _)))

/-- Exact LP reformulation of the $\ell_1$-conformal fractional knapsack robust capacity constraint
via the dual $\ell_\infty$-norm: for radius $q \ge 0$, $(\forall \mathbf{a} \in \mathbb{R}^d,\,
\|\mathbf{a} - \hat{\mathbf{a}}\|_1 \le q \implies \mathbf{a}^\top \mathbf{w} \le b) \iff q
\|\mathbf{w}\|_\infty \le b - \hat{\mathbf{a}}^\top \mathbf{w}$. -/
theorem knapsack_l1_robust_iff_lp (aHat w : EuclideanSpace ℝ (Fin d)) {q : ℝ} (hq : 0 ≤ q) (b : ℝ) :
    (∀ a : EuclideanSpace ℝ (Fin d), l1Norm (a - aHat) ≤ q → ⟪a, w⟫ ≤ b) ↔
      q * lInfNorm w ≤ b - ⟪aHat, w⟫ := by
  constructor
  · intro h
    by_cases hne : Nonempty (Fin d)
    · rcases (range_nonempty fun i : Fin d ↦ |w i|).csSup_mem (finite_range _) with ⟨i₀, hi₀⟩
      dsimp at hi₀
      have hlInf : lInfNorm w = |w i₀| := by
        rw [lInfNorm_def, sup_eq_left.mpr (hi₀ ▸ abs_nonneg (w i₀)), ← hi₀]
      let s : ℝ := if 0 ≤ w i₀ then 1 else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> simp
      have hs_mul : s * w i₀ = |w i₀| := by
        dsimp [s]; split_ifs with hpos
        · rw [one_mul, abs_of_nonneg hpos]
        · push Not at hpos; rw [neg_one_mul, abs_of_neg hpos]
      let a : EuclideanSpace ℝ (Fin d) := aHat + q • EuclideanSpace.single i₀ s
      have hl1 : l1Norm (a - aHat) ≤ q := by
        rw [add_sub_cancel_left, l1Norm_def, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
        simp [abs_mul, abs_of_nonneg hq, hs_abs]
      have hle := h a hl1
      have hexp : ⟪a, w⟫ = ⟪aHat, w⟫ + q * lInfNorm w := by
        dsimp [a]; rw [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
          conj_trivial, hs_mul, hlInf]
      linarith
    · have : IsEmpty (Fin d) := not_nonempty_iff.mp hne
      have hlInf0 : lInfNorm w = 0 := by
        rw [lInfNorm_def, range_eq_empty, Real.sSup_empty, sup_idem]
      have hle := h aHat (by simpa [l1Norm_def] using hq)
      rw [hlInf0, mul_zero]; linarith
  · intro h a ha
    have hholder : ⟪a - aHat, w⟫ ≤ q * lInfNorm w :=
      (inner_le_l1Norm_mul_lInfNorm (a - aHat) w).trans
        (mul_le_mul_of_nonneg_right ha (lInfNorm_nonneg w))
    have hexp : ⟪a, w⟫ = ⟪aHat, w⟫ + ⟪a - aHat, w⟫ := by rw [← inner_add_left, add_sub_cancel]
    linarith

/-- Exact SOCP reformulation of the $\ell_2$-conformal alloy production covering constraints: for
radius $q \ge 0$, $(\forall j,\, \forall \mathbf{a}_j \in \mathbb{R}^d,\, \|\mathbf{a}_j -
\hat{\mathbf{a}}_j\|_2 \le q \implies \mathbf{a}_j^\top \mathbf{w} \ge h_j) \iff \forall j,\, q
\|\mathbf{w}\|_2 \le \hat{\mathbf{a}}_j^\top \mathbf{w} - h_j$. -/
theorem alloy_l2_robust_iff_socp (aHat : Fin m → EuclideanSpace ℝ (Fin d)) (req : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) {q : ℝ} (hq : 0 ≤ q) :
    (∀ j : Fin m, ∀ a : EuclideanSpace ℝ (Fin d), ‖a - aHat j‖ ≤ q → req j ≤ ⟪a, w⟫) ↔
      ∀ j : Fin m, q * ‖w‖ ≤ ⟪aHat j, w⟫ - req j := by
  refine forall_congr' fun j ↦ ?_; have hs := knapsack_l2_robust_iff_socp (aHat j) (-w) hq (-req j)
  have h1 : (∀ a : EuclideanSpace ℝ (Fin d), ‖a - aHat j‖ ≤ q → req j ≤ ⟪a, w⟫) ↔
      (∀ a : EuclideanSpace ℝ (Fin d), ‖a - aHat j‖ ≤ q → ⟪a, -w⟫ ≤ -req j) :=
    forall_congr' fun a ↦ imp_congr_right fun _ ↦ by rw [inner_neg_right, neg_le_neg_iff]
  rw [h1, hs, norm_neg, inner_neg_right, sub_neg_eq_add, add_comm]; rfl

/-- Conditional expectation $\mathbb{E}[c_1 \mid x] = -4x^2 + 4$ for item 1 in the two-item
fractional knapsack toy example. -/
@[expose] def toyMeanC1 (x : ℝ) : ℝ := -4 * x ^ 2 + 4

/-- Definitional unfolding of `toyMeanC1`. -/
theorem toyMeanC1_def (x : ℝ) : toyMeanC1 x = -4 * x ^ 2 + 4 := rfl

/-- Evaluation of `toyMeanC1`. -/
@[simp, grind =] theorem toyMeanC1_apply (x : ℝ) : toyMeanC1 x = -4 * x ^ 2 + 4 := rfl

/-- Conditional expectation $\mathbb{E}[c_2 \mid x] = \frac{1}{8}(x + 1)^2 + 2.75$ for item 2 in the
two-item fractional knapsack toy example. -/
@[expose] noncomputable def toyMeanC2 (x : ℝ) : ℝ := (1 / 8 : ℝ) * (x + 1) ^ 2 + (11 / 4 : ℝ)

/-- Definitional unfolding of `toyMeanC2`. -/
theorem toyMeanC2_def (x : ℝ) : toyMeanC2 x = (1 / 8 : ℝ) * (x + 1) ^ 2 + (11 / 4 : ℝ) := rfl

/-- Evaluation of `toyMeanC2`. -/
@[simp, grind =] theorem toyMeanC2_apply (x : ℝ) :
    toyMeanC2 x = (1 / 8 : ℝ) * (x + 1) ^ 2 + (11 / 4 : ℝ) := rfl

/-- Left intersection point $\bar{x}_1 = \frac{-1 - \sqrt{298}}{33} \in [-1, 1]$ of the conditional
expectation curves $\mathbb{E}[c_1 \mid x]$ and $\mathbb{E}[c_2 \mid x]$. -/
@[expose] noncomputable def toyXBar1 : ℝ := (-1 - √298) / 33

/-- Definitional unfolding of `toyXBar1`. -/
theorem toyXBar1_def : toyXBar1 = (-1 - √298) / 33 := rfl

/-- Right intersection point $\bar{x}_2 = \frac{-1 + \sqrt{298}}{33} \in [-1, 1]$ of the conditional
expectation curves $\mathbb{E}[c_1 \mid x]$ and $\mathbb{E}[c_2 \mid x]$. -/
@[expose] noncomputable def toyXBar2 : ℝ := (-1 + √298) / 33

/-- Definitional unfolding of `toyXBar2`. -/
theorem toyXBar2_def : toyXBar2 = (-1 + √298) / 33 := rfl

/-- Exact factored form of the difference $\mathbb{E}[c_1 \mid x] - \mathbb{E}[c_2 \mid x]$ in terms
of the two intersection points $\bar{x}_1$ and $\bar{x}_2$. -/
theorem toyMeanC1_sub_toyMeanC2 (x : ℝ) :
    toyMeanC1 x - toyMeanC2 x = -(33 / 8 : ℝ) * (x - toyXBar1) * (x - toyXBar2) := by
  have hsq : √298 ^ 2 = (298 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [toyMeanC1_def, toyMeanC2_def, toyXBar1_def, toyXBar2_def]
  linear_combination -(1 / 264 : ℝ) * hsq

/-- The two intersection points satisfy $\bar{x}_1 < \bar{x}_2$. -/
theorem toyXBar1_lt_toyXBar2 : toyXBar1 < toyXBar2 := by
  rw [toyXBar1_def, toyXBar2_def]; have hpos : (0 : ℝ) < √298 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The left intersection point $\bar{x}_1$ lies in the context interval $[-1, 1]$. -/
theorem toyXBar1_mem_Icc : toyXBar1 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, toyXBar1_def]; have hpos : (0 : ℝ) ≤ √298 := Real.sqrt_nonneg 298
  have hub : √298 ≤ 18 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18)]; exact Real.sqrt_le_sqrt (by norm_num)
  constructor <;> linarith

/-- The right intersection point $\bar{x}_2$ lies in the context interval $[-1, 1]$. -/
theorem toyXBar2_mem_Icc : toyXBar2 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, toyXBar2_def]; have hpos : (0 : ℝ) ≤ √298 := Real.sqrt_nonneg 298
  have hub : √298 ≤ 18 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18)]; exact Real.sqrt_le_sqrt (by norm_num)
  constructor <;> linarith

/-- The conditional expectation curves $\mathbb{E}[c_1 \mid x]$ and $\mathbb{E}[c_2 \mid x]$
intersect if and only if $x = \bar{x}_1$ or $x = \bar{x}_2$. -/
theorem toyMeanC1_eq_toyMeanC2_iff (x : ℝ) :
    toyMeanC1 x = toyMeanC2 x ↔ x = toyXBar1 ∨ x = toyXBar2 := by
  rw [← sub_eq_zero, toyMeanC1_sub_toyMeanC2, mul_assoc, mul_eq_zero, mul_eq_zero]
  simp [sub_eq_zero]

/-- On the middle region $B = (\bar{x}_1, \bar{x}_2)$, item 1 has strictly larger conditional mean
than item 2: $\mathbb{E}[c_2 \mid x] < \mathbb{E}[c_1 \mid x]$. -/
theorem toyMeanC2_lt_toyMeanC1_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo toyXBar1 toyXBar2) :
    toyMeanC2 x < toyMeanC1 x := by
  rw [← sub_pos, toyMeanC1_sub_toyMeanC2]; have h1 : 0 < x - toyXBar1 := sub_pos.mpr hx.1
  have h2 : x - toyXBar2 < 0 := sub_neg.mpr hx.2; nlinarith

/-- On the left outer region $x < \bar{x}_1$ (containing $[-1, \bar{x}_1)$), item 1 has strictly
smaller conditional mean than item 2: $\mathbb{E}[c_1 \mid x] < \mathbb{E}[c_2 \mid x]$. -/
theorem toyMeanC1_lt_toyMeanC2_of_lt_toyXBar1 {x : ℝ} (hx : x < toyXBar1) :
    toyMeanC1 x < toyMeanC2 x := by
  rw [← sub_neg, toyMeanC1_sub_toyMeanC2]; have h1 : x - toyXBar1 < 0 := sub_neg.mpr hx
  have h2 : x - toyXBar2 < 0 := sub_neg.mpr (hx.trans toyXBar1_lt_toyXBar2); nlinarith

/-- On the right outer region $\bar{x}_2 < x$ (containing $(\bar{x}_2, 1]$), item 1 has strictly
smaller conditional mean than item 2: $\mathbb{E}[c_1 \mid x] < \mathbb{E}[c_2 \mid x]$. -/
theorem toyMeanC1_lt_toyMeanC2_of_toyXBar2_lt {x : ℝ} (hx : toyXBar2 < x) :
    toyMeanC1 x < toyMeanC2 x := by
  rw [← sub_neg, toyMeanC1_sub_toyMeanC2]
  have h1 : 0 < x - toyXBar1 := sub_pos.mpr (toyXBar1_lt_toyXBar2.trans hx)
  have h2 : 0 < x - toyXBar2 := sub_pos.mpr hx; nlinarith

end Papers.arxiv_2505_22881
