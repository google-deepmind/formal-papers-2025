module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Hu, Shamsulhaq Basir, Inanc Senocak,
   "Conditionally adaptive augmented Lagrangian method for physics-informed learning of forward
   and inverse problems", arXiv:2508.15695 (v2), https://arxiv.org/abs/2508.15695v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constrained Optimization Formulation, Proximal Derivation, and Constraint Aggregation

Formalization of the constrained optimization formulation, heterogeneous augmented Lagrangian,
minimax weak duality, coordinate dual derivative, proximal-regularization derivation of ALM,
exact point-wise vs. constraint-aggregation variance identity, and intended-domain witness from
`arXiv:2508.15695v2` (Sections 2–3 and Appendix C.0–C.1).

## Main declarations

- **Constrained programs and augmented Lagrangians**: `eqConstrainedProgram`, `classicalLagrangian`,
  `bddAbove_classicalLagrangian_iff`, `heteroAugLagrangian`, `scalarAugLagrangian`,
  `heteroAugLagrangian_eq_of_isFeasible`, `heteroAugLagrangian_const_eq_scalar`,
  `hasDerivAt_heteroAugLagrangian_lam`.
- **Minimax weak duality**: `augLagrangian_maximin_le_minimax`,
  `augLagrangian_completeLattice_weak_duality`, `augLagrangian_maximin_le_feasible`.
- **Proximal derivation and non-vacuity witness**: `proxLagrangian`,
  `proxLagrangian_eq_heteroAugLagrangian_sub`, `proxLagrangian_le_heteroAugLagrangian`,
  `proxLagrangian_eq_heteroAugLagrangian_iff`, `hasDerivAt_proxLagrangian_coord`,
  `deriv_proxLagrangian_coord_eq_zero_iff`, `isMaxOn_proxLagrangian_update`,
  `augLagrangian_intended_domain_witness`.
- **Point-wise vs. aggregation decomposition**: `pointwiseAugLoss`, `aggregatedAugLoss`,
  `mean_sq_eq_sampleMean_sq_add_sampleVariance`,
  `pointwiseAugLoss_eq_card_mul_aggregatedAugLoss_add_var`,
  `card_mul_aggregatedAugLoss_le_pointwiseAugLoss`,
  `card_mul_aggregatedAugLoss_eq_pointwiseAugLoss_iff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2508.15695v2`):
- Eq. (1) (`main.tex:185`), Section 2 minimax:
  `eqConstrainedProgram`, `scalarAugLagrangian`, `augLagrangian_maximin_le_minimax`,
  `augLagrangian_completeLattice_weak_duality`, `augLagrangian_maximin_le_feasible`.
- Eq. (5) (`main.tex:297`) and dual gradient (`main.tex:309`): `heteroAugLagrangian`,
  `hasDerivAt_heteroAugLagrangian_lam`.
- Appendix C Eqs. (45), (48) (`main.tex:1625-1651`): `classicalLagrangian`,
  `bddAbove_classicalLagrangian_iff`,
  `proxLagrangian`, `proxLagrangian_eq_heteroAugLagrangian_sub`,
  `proxLagrangian_le_heteroAugLagrangian`, `proxLagrangian_eq_heteroAugLagrangian_iff`,
  `hasDerivAt_proxLagrangian_coord`, `deriv_proxLagrangian_coord_eq_zero_iff`,
  `isMaxOn_proxLagrangian_update`, `augLagrangian_intended_domain_witness`.
- Appendix C.1, Eq. (54) (`main.tex:1666-1715`): `pointwiseAugLoss`,
  `aggregatedAugLoss`, `mean_sq_eq_sampleMean_sq_add_sampleVariance`,
  `pointwiseAugLoss_eq_card_mul_aggregatedAugLoss_add_var`,
  `card_mul_aggregatedAugLoss_le_pointwiseAugLoss`,
  `card_mul_aggregatedAugLoss_eq_pointwiseAugLoss_iff`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2508_15695

open Set
open scoped BigOperators

section ConstrainedAndAugmentedLagrangian

variable {E ι : Type*}

/-- Equality-constrained optimization problem $\min_\theta J(\theta)$ subject to
$C_i(\theta) = 0$ for all $i : \iota$, packaged via the canonical
`Optimization.NonlinearProgram E ι Empty` carrier. -/
def eqConstrainedProgram (J : E → ℝ) (C : ι → E → ℝ) :
    Optimization.NonlinearProgram E ι Empty where
  obj := J
  eqCon := C
  ineqCon := Empty.elim

/-- Definitional unfolding of `eqConstrainedProgram`. -/
theorem eqConstrainedProgram_def (J : E → ℝ) (C : ι → E → ℝ) :
    eqConstrainedProgram J C = ⟨J, C, Empty.elim⟩ := by rfl

/-- Objective field of `eqConstrainedProgram J C` equals `J`. -/
@[simp, grind =]
theorem eqConstrainedProgram_obj (J : E → ℝ) (C : ι → E → ℝ) :
    (eqConstrainedProgram J C).obj = J := by rfl

/-- Equality-constraint field of `eqConstrainedProgram J C` equals `C`. -/
@[simp, grind =]
theorem eqConstrainedProgram_eqCon (J : E → ℝ) (C : ι → E → ℝ) :
    (eqConstrainedProgram J C).eqCon = C := by rfl

/-- Feasibility characterization for `eqConstrainedProgram`: since there are no inequality
constraints, feasibility reduces to `∀ i, C i θ = 0`. -/
@[grind =]
theorem isFeasible_eqConstrainedProgram_iff (J : E → ℝ) (C : ι → E → ℝ) (θ : E) :
    (eqConstrainedProgram J C).IsFeasible θ ↔ ∀ i, C i θ = 0 := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, eqConstrainedProgram_eqCon,
    and_iff_left_iff_imp]
  intro _ j
  exact j.elim

variable [Fintype ι]

/-- Classical (unregularized) Lagrangian
$\mathcal{L}_{\mathrm{cl}}(\theta, \bar{\lambda}) = J(\theta) + \sum_i \bar{\lambda}_i C_i(\theta)$
from Appendix C, Eq. (45) (`main.tex:1625`). -/
def classicalLagrangian (J : E → ℝ) (C : ι → E → ℝ) (θ : E) (barLam : ι → ℝ) : ℝ :=
  J θ + ∑ i : ι, barLam i * C i θ

/-- Definitional unfolding of `classicalLagrangian`. -/
theorem classicalLagrangian_def (J : E → ℝ) (C : ι → E → ℝ) (θ : E) (barLam : ι → ℝ) :
    classicalLagrangian J C θ barLam = J θ + ∑ i : ι, barLam i * C i θ := by rfl

/-- Unboundedness of the classical inner maximization unless feasibility holds (Appendix C.0):
`barLam ↦ classicalLagrangian J C θ barLam` is bounded above if and only if
`∀ i, C i θ = 0`. -/
theorem bddAbove_classicalLagrangian_iff (J : E → ℝ) (C : ι → E → ℝ) (θ : E) :
    BddAbove (Set.range (classicalLagrangian J C θ)) ↔ ∀ i, C i θ = 0 := by
  classical
  constructor
  · rintro ⟨M, hM⟩ i
    by_contra hne
    let t : ℝ := (M - J θ + 1) / C i θ
    have hmem : classicalLagrangian J C θ (Function.update 0 i t) ∈
        Set.range (classicalLagrangian J C θ) := ⟨Function.update 0 i t, rfl⟩
    have hle := hM hmem
    rw [classicalLagrangian_def,
      Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [Function.update_of_ne hj])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Function.update_self] at hle
    have hmul : t * C i θ = M - J θ + 1 := by
      dsimp only [t]
      exact div_mul_cancel₀ _ hne
    linarith
  · intro hfeas
    refine ⟨J θ, ?_⟩
    rintro _ ⟨barLam, rfl⟩
    simp [classicalLagrangian_def, hfeas]

/-- Heterogeneous-penalty augmented Lagrangian
$\mathcal{L}(\theta, \lambda; \mu) = J(\theta) + \sum_i \lambda_i C_i(\theta) +
\frac{1}{2} \sum_i \mu_i C_i(\theta)^2$ assigning an independent penalty parameter $\mu_i$ to
each equality constraint $C_i$. -/
noncomputable def heteroAugLagrangian (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (lam μ : ι → ℝ) : ℝ :=
  J θ + ∑ i : ι, lam i * C i θ + (1 / 2 : ℝ) * ∑ i : ι, μ i * C i θ ^ 2

/-- Definitional unfolding of `heteroAugLagrangian`. -/
theorem heteroAugLagrangian_def (J : E → ℝ) (C : ι → E → ℝ) (θ : E) (lam μ : ι → ℝ) :
    heteroAugLagrangian J C θ lam μ =
      J θ + ∑ i : ι, lam i * C i θ + (1 / 2 : ℝ) * ∑ i : ι, μ i * C i θ ^ 2 := by rfl

/-- Scalar-penalty augmented Lagrangian
$\mathcal{L}(\theta; \lambda, \mu) = J(\theta) + \sum_i \lambda_i C_i(\theta) +
\frac{1}{2} \mu \sum_i C_i(\theta)^2$ with a single shared penalty parameter $\mu$. -/
noncomputable def scalarAugLagrangian (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (lam : ι → ℝ) (μ : ℝ) : ℝ :=
  heteroAugLagrangian J C θ lam (fun _ ↦ μ)

/-- Definitional unfolding of `scalarAugLagrangian`. -/
theorem scalarAugLagrangian_def (J : E → ℝ) (C : ι → E → ℝ) (θ : E) (lam : ι → ℝ) (μ : ℝ) :
    scalarAugLagrangian J C θ lam μ =
      J θ + ∑ i : ι, lam i * C i θ + (1 / 2 : ℝ) * ∑ i : ι, μ * C i θ ^ 2 := by rfl

/-- When all constraint-specific penalties equal a constant $\mu$, `heteroAugLagrangian`
reduces to `scalarAugLagrangian`. -/
theorem heteroAugLagrangian_const_eq_scalar (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (lam : ι → ℝ) (μ : ℝ) :
    heteroAugLagrangian J C θ lam (fun _ ↦ μ) = scalarAugLagrangian J C θ lam μ := by rfl

/-- Expanding `scalarAugLagrangian` with the scalar penalty factored out of the sum. -/
theorem scalarAugLagrangian_eq (J : E → ℝ) (C : ι → E → ℝ) (θ : E) (lam : ι → ℝ) (μ : ℝ) :
    scalarAugLagrangian J C θ lam μ =
      J θ + ∑ i : ι, lam i * C i θ + (1 / 2 : ℝ) * μ * ∑ i : ι, C i θ ^ 2 := by
  rw [scalarAugLagrangian_def, ← Finset.mul_sum, mul_assoc]

/-- At any feasible point of `eqConstrainedProgram J C`, `heteroAugLagrangian` equals `J θ`
for every multiplier vector `lam` and penalty vector `μ`. -/
theorem heteroAugLagrangian_eq_of_isFeasible {J : E → ℝ} {C : ι → E → ℝ} {θ : E}
    (hfeas : (eqConstrainedProgram J C).IsFeasible θ) (lam μ : ι → ℝ) :
    heteroAugLagrangian J C θ lam μ = J θ := by
  have hc : ∀ i, C i θ = 0 := (isFeasible_eqConstrainedProgram_iff J C θ).mp hfeas
  simp [heteroAugLagrangian_def, hc]

/-- Coordinate derivative of `heteroAugLagrangian` with respect to $\lambda_i$ (`main.tex`,
Section 3, Eq. (5)):
$\frac{\partial \mathcal{L}(\theta, \lambda; \mu)}{\partial \lambda_i} = C_i(\theta)$,
showing that the dual update $\lambda \leftarrow \lambda + \mu \odot C(\theta)$ moves along
the exact coordinate-gradient direction of $\mathcal{L}$ with respect to $\lambda$. -/
theorem hasDerivAt_heteroAugLagrangian_lam [DecidableEq ι] (J : E → ℝ) (C : ι → E → ℝ)
    (θ : E) (lam μ : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ heteroAugLagrangian J C θ (Function.update lam i t) μ)
      (C i θ) (lam i) := by
  have hsplit : (fun t : ℝ ↦ heteroAugLagrangian J C θ (Function.update lam i t) μ) =
      fun t : ℝ ↦ t * C i θ + (J θ + (∑ j ∈ Finset.univ.erase i, lam j * C j θ) +
        (1 / 2 : ℝ) * ∑ j : ι, μ j * C j θ ^ 2) := by
    ext t
    rw [heteroAugLagrangian_def, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ Function.update lam i t j * C j θ) (Finset.mem_univ i)]
    have hother : ∑ j ∈ Finset.univ.erase i, Function.update lam i t j * C j θ =
        ∑ j ∈ Finset.univ.erase i, lam j * C j θ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hother, Function.update_self]
    ring
  rw [hsplit]
  exact (((hasDerivAt_id' (lam i)).mul_const (C i θ)).congr_deriv (one_mul _)).add_const _

/-- **Minimax weak duality for the augmented Lagrangian** on domains `Θ` and `Λ`, stated via
`GameTheory.maximinValue` and `GameTheory.minimaxValue`:
$\sup_{\lambda \in \Lambda} \inf_{\theta \in \Theta} \mathcal{L}(\theta, \lambda; \mu) \le
\inf_{\theta \in \Theta} \sup_{\lambda \in \Lambda} \mathcal{L}(\theta, \lambda; \mu)$. -/
theorem augLagrangian_maximin_le_minimax {J : E → ℝ} {C : ι → E → ℝ} {μ : ι → ℝ}
    {Θ : Set E} {Λ : Set (ι → ℝ)} (hΘ : Θ.Nonempty) (hΛ : Λ.Nonempty)
    (hbdd_below : ∀ lam ∈ Λ,
      BddBelow ((fun θ ↦ heteroAugLagrangian J C θ lam μ) '' Θ))
    (hbdd_above : ∀ θ ∈ Θ,
      BddAbove ((fun lam ↦ heteroAugLagrangian J C θ lam μ) '' Λ)) :
    GameTheory.maximinValue Θ Λ (fun θ lam ↦ heteroAugLagrangian J C θ lam μ) ≤
      GameTheory.minimaxValue Θ Λ (fun θ lam ↦ heteroAugLagrangian J C θ lam μ) :=
  GameTheory.maximinValue_le_minimaxValue hΘ hΛ hbdd_below hbdd_above

/-- Complete-lattice (`EReal`) weak minimax inequality for `heteroAugLagrangian` without
boundedness side conditions, via `Optimization.iSup_iInf_le_iInf_iSup`. -/
theorem augLagrangian_completeLattice_weak_duality (J : E → ℝ) (C : ι → E → ℝ) (μ : ι → ℝ)
    (Θ : Set E) (Λ : Set (ι → ℝ)) :
    (⨆ lam ∈ Λ, ⨅ θ ∈ Θ, (heteroAugLagrangian J C θ lam μ : EReal)) ≤
      ⨅ θ ∈ Θ, ⨆ lam ∈ Λ, (heteroAugLagrangian J C θ lam μ : EReal) :=
  Optimization.iSup_iInf_le_iInf_iSup Θ Λ (fun θ lam ↦ (heteroAugLagrangian J C θ lam μ : EReal))

/-- Dual lower bound against feasible solutions: for any feasible point `θStar` and any dual set
`Λ` whose column infima exist on `Θ`, `maximinValue Θ Λ L ≤ J θStar`. -/
theorem augLagrangian_maximin_le_feasible {J : E → ℝ} {C : ι → E → ℝ} {μ : ι → ℝ}
    {Θ : Set E} {Λ : Set (ι → ℝ)} (hΛ : Λ.Nonempty)
    {θStar : E} (hθStar : θStar ∈ Θ) (hfeas : (eqConstrainedProgram J C).IsFeasible θStar)
    (hbdd_below : ∀ lam ∈ Λ,
      BddBelow ((fun θ ↦ heteroAugLagrangian J C θ lam μ) '' Θ)) :
    GameTheory.maximinValue Θ Λ (fun θ lam ↦ heteroAugLagrangian J C θ lam μ) ≤ J θStar := by
  rw [GameTheory.maximinValue_def]
  refine csSup_le (hΛ.image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  calc
    sInf ((fun θ ↦ heteroAugLagrangian J C θ lam μ) '' Θ)
      ≤ heteroAugLagrangian J C θStar lam μ := csInf_le (hbdd_below lam hlam) ⟨θStar, hθStar, rfl⟩
    _ = J θStar := heteroAugLagrangian_eq_of_isFeasible hfeas lam μ

end ConstrainedAndAugmentedLagrangian

section ProximalDerivation

section ProximalCore

variable {E ι : Type*}

/-- First-order optimality condition for `proxLagrangian`: vanishing coordinate derivative at
every $i$ holds if and only if $\bar{\lambda}_i = \lambda_i + \mu_i C_i(\theta)$ ($\mu_i \neq 0$).
-/
theorem deriv_proxLagrangian_coord_eq_zero_iff (C : ι → E → ℝ) (θ : E)
    (barLam lam : ι → ℝ) {μ : ι → ℝ} (hμ : ∀ i, μ i ≠ 0) (i : ι) :
    C i θ - (1 / μ i) * (barLam i - lam i) = 0 ↔ barLam i = lam i + μ i * C i θ := by
  have hμi : μ i ≠ 0 := hμ i
  constructor <;> intro h
  · have hmul : μ i * (C i θ - (1 / μ i) * (barLam i - lam i)) = 0 := by rw [h, mul_zero]
    have hexp : μ i * C i θ - (barLam i - lam i) = 0 := by
      calc μ i * C i θ - (barLam i - lam i)
          = μ i * (C i θ - (1 / μ i) * (barLam i - lam i)) := by field_simp [hμi]
        _ = 0 := hmul
    linarith
  · rw [h]
    field_simp [hμi]
    ring

end ProximalCore

variable {E ι : Type*} [Fintype ι]

/-- Proximal-regularized classical Lagrangian
$\mathcal{L}_{\mathrm{prox}}(\theta, \bar{\lambda}; \lambda, \mu) =
J(\theta) + \sum_i \bar{\lambda}_i C_i(\theta) -
\sum_i \frac{1}{2 \mu_i} (\bar{\lambda}_i - \lambda_i)^2$. -/
noncomputable def proxLagrangian (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (barLam lam μ : ι → ℝ) : ℝ :=
  J θ + ∑ i : ι, barLam i * C i θ -
    ∑ i : ι, (1 / (2 * μ i)) * (barLam i - lam i) ^ 2

/-- Definitional unfolding of `proxLagrangian`. -/
theorem proxLagrangian_def (J : E → ℝ) (C : ι → E → ℝ) (θ : E) (barLam lam μ : ι → ℝ) :
    proxLagrangian J C θ barLam lam μ =
      J θ + ∑ i : ι, barLam i * C i θ -
        ∑ i : ι, (1 / (2 * μ i)) * (barLam i - lam i) ^ 2 := by rfl

/-- Exact completion-of-squares identity expressing the proximal-regularized Lagrangian as
`heteroAugLagrangian` minus a nonnegative quadratic proximal penalty around `lam + μ * C θ`. -/
theorem proxLagrangian_eq_heteroAugLagrangian_sub (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (barLam lam : ι → ℝ) {μ : ι → ℝ} (hμ : ∀ i, μ i ≠ 0) :
    proxLagrangian J C θ barLam lam μ =
      heteroAugLagrangian J C θ lam μ -
        ∑ i : ι, (1 / (2 * μ i)) * (barLam i - (lam i + μ i * C i θ)) ^ 2 := by
  rw [proxLagrangian_def, heteroAugLagrangian_def]
  have hsum :
      ∑ i : ι, (barLam i * C i θ - (1 / (2 * μ i)) * (barLam i - lam i) ^ 2) =
        ∑ i : ι, (lam i * C i θ + (1 / 2 : ℝ) * (μ i * C i θ ^ 2) -
          (1 / (2 * μ i)) * (barLam i - (lam i + μ i * C i θ)) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hμi : μ i ≠ 0 := hμ i
    field_simp [hμi]
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- For positive penalty parameters `∀ i, 0 < μ i`, the proximal-regularized Lagrangian never
exceeds `heteroAugLagrangian`. -/
theorem proxLagrangian_le_heteroAugLagrangian (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (barLam lam : ι → ℝ) {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) :
    proxLagrangian J C θ barLam lam μ ≤ heteroAugLagrangian J C θ lam μ := by
  rw [proxLagrangian_eq_heteroAugLagrangian_sub J C θ barLam lam (fun i ↦ (hμ i).ne')]
  have hnonneg :
      0 ≤ ∑ i : ι, (1 / (2 * μ i)) * (barLam i - (lam i + μ i * C i θ)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity [hμ i]) (sq_nonneg _)
  linarith

/-- For positive penalty parameters `∀ i, 0 < μ i`, `proxLagrangian` attains
`heteroAugLagrangian` if and only if $\bar{\lambda}_i = \lambda_i + \mu_i C_i(\theta)$ for
every constraint $i$. -/
theorem proxLagrangian_eq_heteroAugLagrangian_iff (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (barLam lam : ι → ℝ) {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) :
    proxLagrangian J C θ barLam lam μ = heteroAugLagrangian J C θ lam μ ↔
      ∀ i, barLam i = lam i + μ i * C i θ := by
  rw [proxLagrangian_eq_heteroAugLagrangian_sub J C θ barLam lam (fun i ↦ (hμ i).ne'),
    sub_eq_self, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_const, mul_eq_zero]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · rcases h i with hzero | hsq
      · have hpos : (0 : ℝ) < 1 / (2 * μ i) := by positivity [hμ i]
        exact absurd hzero hpos.ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · right; simp [h i]
  · intro i _
    exact mul_nonneg (by positivity [hμ i]) (sq_nonneg _)

/-- Exact dual update `lam + μ * C θ` attains the global maximum of `proxLagrangian` over all
`barLam : ι → ℝ`, recovering `heteroAugLagrangian`. -/
theorem isMaxOn_proxLagrangian_update (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (lam : ι → ℝ) {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) :
    IsMaxOn (fun barLam ↦ proxLagrangian J C θ barLam lam μ) Set.univ
        (fun i ↦ lam i + μ i * C i θ) ∧
      proxLagrangian J C θ (fun i ↦ lam i + μ i * C i θ) lam μ =
        heteroAugLagrangian J C θ lam μ := by
  have heq :
      proxLagrangian J C θ (fun i ↦ lam i + μ i * C i θ) lam μ =
        heteroAugLagrangian J C θ lam μ :=
    (proxLagrangian_eq_heteroAugLagrangian_iff J C θ _ lam hμ).mpr fun _ ↦ rfl
  refine ⟨fun barLam _ ↦ ?_, heq⟩
  dsimp only
  rw [heq]
  exact proxLagrangian_le_heteroAugLagrangian J C θ barLam lam hμ

/-- Coordinate derivative of `proxLagrangian` with respect to $\bar{\lambda}_i$
(Appendix C, Eq. (47)):
$\frac{\partial \mathcal{L}_{\mathrm{prox}}}{\partial \bar{\lambda}_i} =
C_i(\theta) - \frac{1}{\mu_i}(\bar{\lambda}_i - \lambda_i)$ for $\mu_i \neq 0$. -/
theorem hasDerivAt_proxLagrangian_coord [DecidableEq ι] (J : E → ℝ) (C : ι → E → ℝ) (θ : E)
    (barLam lam : ι → ℝ) {μ : ι → ℝ} (hμ : ∀ j, μ j ≠ 0) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ proxLagrangian J C θ (Function.update barLam i t) lam μ)
      (C i θ - (1 / μ i) * (barLam i - lam i)) (barLam i) := by
  have h1 : HasDerivAt
      (fun t : ℝ ↦ J θ + ∑ j : ι, Function.update barLam i t j * C j θ)
      (C i θ) (barLam i) := by
    have hsplit : (fun t : ℝ ↦ J θ + ∑ j : ι, Function.update barLam i t j * C j θ) =
        fun t : ℝ ↦ (J θ + ∑ j ∈ Finset.univ.erase i, barLam j * C j θ) + t * C i θ := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ Function.update barLam i t j * C j θ) (Finset.mem_univ i)]
      have hother : ∑ j ∈ Finset.univ.erase i, Function.update barLam i t j * C j θ =
          ∑ j ∈ Finset.univ.erase i, barLam j * C j θ :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hother, Function.update_self]
      ring
    rw [hsplit]
    exact (((hasDerivAt_id' (barLam i)).mul_const (C i θ)).congr_deriv (one_mul _)).const_add _
  have h2 : HasDerivAt
      (fun t : ℝ ↦ ∑ j : ι, (1 / (2 * μ j)) * (Function.update barLam i t j - lam j) ^ 2)
      ((1 / μ i) * (barLam i - lam i)) (barLam i) := by
    have hsplit : ∀ t : ℝ,
        ∑ j : ι, (1 / (2 * μ j)) * (Function.update barLam i t j - lam j) ^ 2 =
          (∑ j ∈ Finset.univ.erase i, (1 / (2 * μ j)) * (barLam j - lam j) ^ 2) +
            (1 / (2 * μ i)) * (t - lam i) ^ 2 := by
      intro t
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ (1 / (2 * μ j)) * (Function.update barLam i t j - lam j) ^ 2)
        (Finset.mem_univ i)]
      have hother : ∑ j ∈ Finset.univ.erase i,
            (1 / (2 * μ j)) * (Function.update barLam i t j - lam j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (1 / (2 * μ j)) * (barLam j - lam j) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hother, Function.update_self, add_comm]
    simp_rw [hsplit]
    have hpow : HasDerivAt (fun t : ℝ ↦ (t - lam i) ^ 2)
        (2 * (barLam i - lam i)) (barLam i) := by
      convert ((hasDerivAt_id' (barLam i)).sub_const (lam i)).fun_pow 2 using 1
      ring
    have hmul : HasDerivAt (fun t : ℝ ↦ (1 / (2 * μ i)) * (t - lam i) ^ 2)
        ((1 / μ i) * (barLam i - lam i)) (barLam i) := by
      have hcoeff : (1 / (2 * μ i)) * (2 * (barLam i - lam i)) =
          (1 / μ i) * (barLam i - lam i) := by
        have hμi := hμ i
        field_simp [hμi]
      exact hcoeff ▸ hpow.const_mul (1 / (2 * μ i))
    exact hmul.const_add _
  rw [show (fun t : ℝ ↦ proxLagrangian J C θ (Function.update barLam i t) lam μ) =
      fun t ↦ (J θ + ∑ j : ι, Function.update barLam i t j * C j θ) -
        ∑ j : ι, (1 / (2 * μ j)) * (Function.update barLam i t j - lam j) ^ 2
    from funext fun t ↦ proxLagrangian_def _ _ _ _ _ _]
  exact h1.fun_sub h2

/-- **Intended-domain non-vacuity witness** for `augLagrangian_maximin_le_minimax`,
`augLagrangian_maximin_le_feasible`, and `isMaxOn_proxLagrangian_update` on the smooth
two-constraint program $\min_{(x, y) \in [0, 3]^2} (x - 2)^2 + (y - 3)^2$ s.t. $x - 1 = 0$ and
$y - 1 = 0$, $\Lambda = [-10, 10]^2$, and heterogeneous penalties $\mu = (2, 3)$ ($\mu_0 \ne
\mu_1$):
$(1, 1) \in \Theta$ is feasible and globally minimal on $\Theta$ with $J(1, 1) = 5$,
$(2, 3) \in \Theta$ is infeasible with $J(2, 3) < J(1, 1)$, and all duality and proximal-update
hypotheses and conclusions hold jointly. -/
theorem augLagrangian_intended_domain_witness :
    let J : ℝ × ℝ → ℝ := fun p ↦ (p.1 - 2) ^ 2 + (p.2 - 3) ^ 2
    let C : Fin 2 → ℝ × ℝ → ℝ
      | 0, p => p.1 - 1
      | 1, p => p.2 - 1
    let Θ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 3
    let Λ : Set (Fin 2 → ℝ) := {lam | ∀ i, lam i ∈ Set.Icc (-10 : ℝ) 10}
    let μ : Fin 2 → ℝ
      | 0 => 2
      | 1 => 3
    Θ.Nonempty ∧ Λ.Nonempty ∧ μ 0 ≠ μ 1 ∧ (∀ i, 0 < μ i) ∧
      ((1 : ℝ), (1 : ℝ)) ∈ Θ ∧ (eqConstrainedProgram J C).IsFeasible (1, 1) ∧
      (∀ θ ∈ Θ, (eqConstrainedProgram J C).IsFeasible θ → J (1, 1) ≤ J θ) ∧
      J (1, 1) = 5 ∧
      (((2 : ℝ), (3 : ℝ)) ∈ Θ ∧ ¬(eqConstrainedProgram J C).IsFeasible (2, 3) ∧
        J (2, 3) < J (1, 1)) ∧
      (∀ lam ∈ Λ, BddBelow ((fun θ ↦ heteroAugLagrangian J C θ lam μ) '' Θ)) ∧
      (∀ θ ∈ Θ, BddAbove ((fun lam ↦ heteroAugLagrangian J C θ lam μ) '' Λ)) ∧
      GameTheory.maximinValue Θ Λ (fun θ lam ↦ heteroAugLagrangian J C θ lam μ) ≤
        GameTheory.minimaxValue Θ Λ (fun θ lam ↦ heteroAugLagrangian J C θ lam μ) ∧
      GameTheory.maximinValue Θ Λ (fun θ lam ↦ heteroAugLagrangian J C θ lam μ) ≤ J (1, 1) ∧
      (∀ θ : ℝ × ℝ, ∀ lam : Fin 2 → ℝ,
        IsMaxOn (fun barLam ↦ proxLagrangian J C θ barLam lam μ) Set.univ
            (fun i ↦ lam i + μ i * C i θ) ∧
          proxLagrangian J C θ (fun i ↦ lam i + μ i * C i θ) lam μ =
            heteroAugLagrangian J C θ lam μ) := by
  intro J C Θ Λ μ
  have hΘ : Θ.Nonempty := ⟨(1, 1), by norm_num [Θ]⟩
  have hΛ : Λ.Nonempty := ⟨fun _ ↦ 0, fun _ ↦ by norm_num⟩
  have hμ_ne : μ 0 ≠ μ 1 := by norm_num [μ]
  have hμ : ∀ i : Fin 2, 0 < μ i := fun i ↦ by fin_cases i <;> norm_num [μ]
  have h1_mem : ((1 : ℝ), (1 : ℝ)) ∈ Θ := by norm_num [Θ]
  have h1_feas : (eqConstrainedProgram J C).IsFeasible (1, 1) :=
    (isFeasible_eqConstrainedProgram_iff J C (1, 1)).mpr fun i ↦ by
      fin_cases i <;> norm_num [C]
  have h1_min : ∀ θ ∈ Θ, (eqConstrainedProgram J C).IsFeasible θ → J (1, 1) ≤ J θ := by
    rintro ⟨x, y⟩ _ hf
    have hfx : x - 1 = 0 := by
      simpa [C] using (isFeasible_eqConstrainedProgram_iff J C (x, y)).mp hf 0
    have hfy : y - 1 = 0 := by
      simpa [C] using (isFeasible_eqConstrainedProgram_iff J C (x, y)).mp hf 1
    rw [show x = 1 by linarith, show y = 1 by linarith]
  have h2_nondeg :
      ((2 : ℝ), (3 : ℝ)) ∈ Θ ∧ ¬(eqConstrainedProgram J C).IsFeasible (2, 3) ∧
        J (2, 3) < J (1, 1) :=
    ⟨by norm_num [Θ], fun h ↦ by
      have h0 := (isFeasible_eqConstrainedProgram_iff J C (2, 3)).mp h 0
      norm_num [C] at h0, by norm_num [J]⟩
  have hbdd_below : ∀ lam ∈ Λ,
      BddBelow ((fun θ ↦ heteroAugLagrangian J C θ lam μ) '' Θ) := by
    intro lam _
    refine ⟨-(lam 0) ^ 2 / 4 - (lam 1) ^ 2 / 6, ?_⟩
    rintro _ ⟨⟨x, y⟩, _, rfl⟩
    simp only [heteroAugLagrangian_def, Fin.sum_univ_two, J, C, μ]
    nlinarith [sq_nonneg (x - 2), sq_nonneg (y - 3),
      sq_nonneg (x - 1 + lam 0 / 2), sq_nonneg (y - 1 + lam 1 / 3)]
  have hbdd_above : ∀ θ ∈ Θ,
      BddAbove ((fun lam ↦ heteroAugLagrangian J C θ lam μ) '' Λ) := by
    rintro ⟨x, y⟩ _
    refine ⟨(x - 2) ^ 2 + (y - 3) ^ 2 + 10 * |x - 1| + 10 * |y - 1| +
        (x - 1) ^ 2 + (3 / 2 : ℝ) * (y - 1) ^ 2, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    have hmul0 : lam 0 * (x - 1) ≤ 10 * |x - 1| :=
      (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
        mul_le_mul_of_nonneg_right (abs_le.mpr (hlam 0)) (abs_nonneg _)
    have hmul1 : lam 1 * (y - 1) ≤ 10 * |y - 1| :=
      (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
        mul_le_mul_of_nonneg_right (abs_le.mpr (hlam 1)) (abs_nonneg _)
    simp only [heteroAugLagrangian_def, Fin.sum_univ_two, J, C, μ]
    linarith
  exact ⟨hΘ, hΛ, hμ_ne, hμ, h1_mem, h1_feas, h1_min, by norm_num [J], h2_nondeg,
    hbdd_below, hbdd_above,
    augLagrangian_maximin_le_minimax hΘ hΛ hbdd_below hbdd_above,
    augLagrangian_maximin_le_feasible hΛ h1_mem h1_feas hbdd_below,
    fun θ lam ↦ isMaxOn_proxLagrangian_update J C θ lam hμ⟩

end ProximalDerivation

section PointwiseVsAggregation

variable {ιF ιB : Type*} [Fintype ιF] [Fintype ιB]

/-- Point-wise augmented Lagrangian loss
$\mathcal{L}_{\mathrm{pw}} = \sum_i J_F^{(i)} + \sum_j \lambda_j C_B^{(j)} +
\frac{1}{2} \sum_j \mu_j (C_B^{(j)})^2$. -/
noncomputable def pointwiseAugLoss (JF : ιF → ℝ) (CB lam μ : ιB → ℝ) : ℝ :=
  (∑ i : ιF, JF i) + (∑ j : ιB, lam j * CB j) + (1 / 2 : ℝ) * ∑ j : ιB, μ j * CB j ^ 2

/-- Definitional unfolding of `pointwiseAugLoss`. -/
theorem pointwiseAugLoss_def (JF : ιF → ℝ) (CB lam μ : ιB → ℝ) :
    pointwiseAugLoss JF CB lam μ =
      (∑ i : ιF, JF i) + (∑ j : ιB, lam j * CB j) + (1 / 2 : ℝ) * ∑ j : ιB, μ j * CB j ^ 2 := by
  rfl

/-- Constraint-aggregation augmented Lagrangian loss
$\mathcal{L}_{\mathrm{avg}} = \bar{J}_F + \lambda_B \bar{C}_B +
\frac{1}{2} \mu_B \bar{C}_B^2$ defined on the canonical sample mean
`ProbabilityTheory.sampleMean`. -/
noncomputable def aggregatedAugLoss (JF : ιF → ℝ) (CB : ιB → ℝ) (lamB μB : ℝ) : ℝ :=
  ProbabilityTheory.sampleMean JF + lamB * ProbabilityTheory.sampleMean CB +
    (1 / 2 : ℝ) * μB * ProbabilityTheory.sampleMean CB ^ 2

/-- Definitional unfolding of `aggregatedAugLoss`. -/
theorem aggregatedAugLoss_def (JF : ιF → ℝ) (CB : ιB → ℝ) (lamB μB : ℝ) :
    aggregatedAugLoss JF CB lamB μB =
      ProbabilityTheory.sampleMean JF + lamB * ProbabilityTheory.sampleMean CB +
        (1 / 2 : ℝ) * μB * ProbabilityTheory.sampleMean CB ^ 2 := by rfl

/-- Mean-of-squares variance identity:
$\frac{1}{N_B} \sum_j (C_B^{(j)})^2 = \bar{C}_B^2 + \mathrm{sampleVariance}(C_B)$,
proved directly from `NumericalAnalysis.sampleVariance_eq_meanGridValue_sq_sub_sq`. -/
theorem mean_sq_eq_sampleMean_sq_add_sampleVariance (CB : ιB → ℝ) :
    NumericalAnalysis.meanGridValue (fun j ↦ CB j ^ 2) =
      ProbabilityTheory.sampleMean CB ^ 2 + ProbabilityTheory.sampleVariance CB := by
  rw [NumericalAnalysis.sampleVariance_eq_meanGridValue_sq_sub_sq,
    NumericalAnalysis.meanGridValue_eq_sampleMean,
    NumericalAnalysis.meanGridValue_eq_sampleMean]
  ring

/-- **Point-wise vs. constraint-aggregation equivalence**:
when $\lambda_j = c_\lambda$, $\mu_j = c_\mu$ for all boundary points $j$, and
$\lambda_B = c_\lambda N_B / N_F$, $\mu_B = c_\mu N_B / N_F$ (with $N_F > 0$, $N_B > 0$),
$\mathcal{L}_{\mathrm{pw}} = N_F \left[\mathcal{L}_{\mathrm{avg}} +
\frac{1}{2} \mu_B \, \mathrm{sampleVariance}(C_B)\right]$. -/
theorem pointwiseAugLoss_eq_card_mul_aggregatedAugLoss_add_var [Nonempty ιF] [Nonempty ιB]
    (JF : ιF → ℝ) (CB : ιB → ℝ) (cLam cMu : ℝ) :
    let nF : ℝ := Fintype.card ιF
    let nB : ℝ := Fintype.card ιB
    let lamB : ℝ := cLam * nB / nF
    let μB : ℝ := cMu * nB / nF
    pointwiseAugLoss JF CB (fun _ ↦ cLam) (fun _ ↦ cMu) =
      nF * (aggregatedAugLoss JF CB lamB μB +
        (1 / 2 : ℝ) * μB * ProbabilityTheory.sampleVariance CB) := by
  intro nF nB lamB μB
  have hnF : nF ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnB : nB ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsumJ : ∑ i : ιF, JF i = nF * ProbabilityTheory.sampleMean JF := by
    rw [ProbabilityTheory.sampleMean_apply]
    change ∑ i : ιF, JF i = nF * ((∑ i : ιF, JF i) / nF)
    field_simp [hnF]
  have hsumC : ∑ j : ιB, CB j = nB * ProbabilityTheory.sampleMean CB := by
    rw [ProbabilityTheory.sampleMean_apply]
    change ∑ j : ιB, CB j = nB * ((∑ j : ιB, CB j) / nB)
    field_simp [hnB]
  have hsumC2 : ∑ j : ιB, CB j ^ 2 =
      nB * (ProbabilityTheory.sampleMean CB ^ 2 + ProbabilityTheory.sampleVariance CB) := by
    have hm := mean_sq_eq_sampleMean_sq_add_sampleVariance CB
    rw [NumericalAnalysis.meanGridValue_def] at hm
    change (∑ j : ιB, CB j ^ 2) / nB =
      ProbabilityTheory.sampleMean CB ^ 2 + ProbabilityTheory.sampleVariance CB at hm
    rw [← hm]
    field_simp [hnB]
  rw [pointwiseAugLoss_def, aggregatedAugLoss_def, ← Finset.mul_sum, ← Finset.mul_sum,
    hsumJ, hsumC, hsumC2]
  dsimp only [lamB, μB]
  field_simp [hnF]
  ring

/-- With nonnegative penalty `0 ≤ cMu`, the point-wise loss dominates `N_F * L_avg`. -/
theorem card_mul_aggregatedAugLoss_le_pointwiseAugLoss [Nonempty ιF] [Nonempty ιB]
    (JF : ιF → ℝ) (CB : ιB → ℝ) (cLam : ℝ) {cMu : ℝ} (hcMu : 0 ≤ cMu) :
    let nF : ℝ := Fintype.card ιF
    let nB : ℝ := Fintype.card ιB
    nF * aggregatedAugLoss JF CB (cLam * nB / nF) (cMu * nB / nF) ≤
      pointwiseAugLoss JF CB (fun _ ↦ cLam) (fun _ ↦ cMu) := by
  intro nF nB
  rw [pointwiseAugLoss_eq_card_mul_aggregatedAugLoss_add_var]
  have hnonneg :
      0 ≤ nF * ((1 / 2 : ℝ) * (cMu * nB / nF) * ProbabilityTheory.sampleVariance CB) := by
    have hvar := ProbabilityTheory.sampleVariance_nonneg CB
    positivity
  linarith

/-- For strictly positive penalty `0 < cMu`, `N_F * L_avg = L_pw` holds if and only if all
boundary residuals `CB j` are pairwise equal. -/
theorem card_mul_aggregatedAugLoss_eq_pointwiseAugLoss_iff [Nonempty ιF] [Nonempty ιB]
    (JF : ιF → ℝ) (CB : ιB → ℝ) (cLam : ℝ) {cMu : ℝ} (hcMu : 0 < cMu) :
    let nF : ℝ := Fintype.card ιF
    let nB : ℝ := Fintype.card ιB
    (nF * aggregatedAugLoss JF CB (cLam * nB / nF) (cMu * nB / nF) =
        pointwiseAugLoss JF CB (fun _ ↦ cLam) (fun _ ↦ cMu)) ↔
      ∀ j₁ j₂ : ιB, CB j₁ = CB j₂ := by
  intro nF nB
  have hnF : (0 : ℝ) < nF := Nat.cast_pos.mpr Fintype.card_pos
  have hnB : (0 : ℝ) < nB := Nat.cast_pos.mpr Fintype.card_pos
  rw [pointwiseAugLoss_eq_card_mul_aggregatedAugLoss_add_var, mul_add, eq_comm, add_eq_left,
    mul_eq_zero, mul_eq_zero, or_iff_right hnF.ne', or_iff_right]
  · exact ProbabilityTheory.sampleVariance_eq_zero_iff CB
  · have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (cMu * nB / nF) := by positivity
    exact hpos.ne'

end PointwiseVsAggregation

end Papers.arxiv_2508_15695
