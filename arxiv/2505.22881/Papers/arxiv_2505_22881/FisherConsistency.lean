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

public import Papers.arxiv_2505_22881.ConformalAndReweighting
public import Papers.arxiv_2505_22881.CostAndSurrogate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fisher Consistency of Smart Surrogate Losses under Robust Constraints

This module formalizes Section 2.2, Appendix A.1, and the importance-reweighted truncated Fisher
consistency results of Section 3.2 from Hyungki Im, Wyame Benslimane, and Paul Grigas,
*Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust Constraints*
(`arXiv:2505.22881v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_22881.condMeanCost`, `Papers.arxiv_2505_22881.condCostRisk`,
  `Papers.arxiv_2505_22881.condCostPlusRisk`, `Papers.arxiv_2505_22881.popCostRisk`,
  `Papers.arxiv_2505_22881.popCostPlusRisk`, `Papers.arxiv_2505_22881.condMeanPredictor`:
  conditional mean cost $\bar{\mathbf{c}} = \mathbb{E}_{\mathbf{c}}[\mathbf{c} \mid \mathbf{x}_0]$,
  conditional risks $R_{\mathrm{cost}}$ and $R_{\mathrm{cost}_+}$, population risks, and the
  conditional expectation predictor $\mathbf{x} \mapsto \mathbb{E}[\mathbf{c} \mid \mathbf{x}]$.
- `Papers.arxiv_2505_22881.isMin_condCostRisk_iff_mem_optimalSolutionSet`,
  `Papers.arxiv_2505_22881.optimalSolutionSet_subset_of_forall_oracle_isMin_condCostRisk`,
  `Papers.arxiv_2505_22881.optimalSolutionSet_subset_of_subsingleton_isMin_condCostRisk`,
  `Papers.arxiv_2505_22881.isMin_condCostRisk_of_subset`,
  `Papers.arxiv_2505_22881.isMin_condCostRisk_iff_subset_of_subsingleton`,
  `Papers.arxiv_2505_22881.isMin_condCostRisk_of_subsingleton_subset`: characterization of
  minimizers of the conditional decision cost risk $R_{\mathrm{cost}}$.
- `Papers.arxiv_2505_22881.meanReflection`, `Papers.arxiv_2505_22881.IsCentrallySymmetric`,
  `Papers.arxiv_2505_22881.SatisfiesPointwiseFisherAssumption`,
  `Papers.arxiv_2505_22881.SatisfiesFisherAssumption`: central symmetry about the conditional mean
  and Fisher consistency conditions on the conditional cost distribution and robust feasible set.
- `Papers.arxiv_2505_22881.condCostPlusRisk_sub_condMeanCost_eq_integral`,
  `Papers.arxiv_2505_22881.condCostPlusRisk_condMeanCost_le`,
  `Papers.arxiv_2505_22881.condCostPlusRisk_condMeanCost_lt_of_ne`,
  `Papers.arxiv_2505_22881.isUniqueMin_condCostPlusRisk_condMeanCost`: unique minimization of the
  conditional surrogate risk $R_{\mathrm{cost}_+}$ at $\bar{\mathbf{c}}$.
- `Papers.arxiv_2505_22881.fisher_consistency_pointwise`,
  `Papers.arxiv_2505_22881.fisher_consistency_population`: pointwise and population Fisher
  consistency of $\mathrm{cost}_+$ with respect to $\mathrm{cost}$.
- `Papers.arxiv_2505_22881.condSporcRisk`, `Papers.arxiv_2505_22881.condSporcPlusRisk`,
  `Papers.arxiv_2505_22881.isUniqueMin_condSporcPlusRisk_condMeanCost`,
  `Papers.arxiv_2505_22881.isMin_condSporcRisk_condMeanCost`,
  `Papers.arxiv_2505_22881.reweightedTruncatedPopCostRisk`,
  `Papers.arxiv_2505_22881.reweightedTruncatedPopCostPlusRisk`,
  `Papers.arxiv_2505_22881.reweighted_truncated_fisher_consistency`: preservation of risk
  minimizers under SPO-RC / SPO-RC+ regret shifts in the covered regime and Fisher consistency
  under covariate-shift importance reweighting on truncated data.
- `Papers.arxiv_2505_22881.exists_nontrivial_fisher_instance_fin2`: concrete 2-dimensional
  intended-domain witness on the Euclidean unit ball.

## Source correspondence

- Section 2.2 (`arXiv-cspo2.tex:34-65`): Equations (3)–(4), Assumption 2.3, and Theorem 2.4.
- Appendix A.1 (`arXiv-supp.tex:3-34`): Equation (6), Proposition A.1,
  Proposition A.2, and the proof of Theorem 2.4.
- Section 3.2 (`arXiv-importance-sampling.tex:4,19-24`): invariance of population minimizers under
  SPO-RC / SPO-RC+ losses and Fisher consistency of the importance-reweighted truncated objective.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_22881

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace BigOperators ENNReal

variable {p d m l : ℕ} {S C : Set (EuclideanSpace ℝ (Fin d))}
  {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
  {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
  {μc : Measure (EuclideanSpace ℝ (Fin d))} {U₀ : Set (EuclideanSpace ℝ (Fin m))}

/-! ### Section 2.2 & Appendix A.1: Conditional and Population Risks -/

/-- The conditional mean cost vector $\bar{\mathbf{c}} = \mathbb{E}_{\mathbf{c}}[\mathbf{c} \mid
\mathbf{x}_0] = \int \mathbf{c}\,\mathrm{d}\mu_c(\mathbf{c})$ under a conditional cost measure
$\mu_c$ on $\mathbb{R}^d$. -/
@[expose] noncomputable def condMeanCost (μc : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := ∫ c, c ∂μc

/-- Definitional unfolding of `condMeanCost`. -/
theorem condMeanCost_def (μc : Measure (EuclideanSpace ℝ (Fin d))) :
    condMeanCost μc = ∫ c, c ∂μc := rfl

/-- The expected inner product $\int \langle \mathbf{c}, \mathbf{w}\rangle\,\mathrm{d}\mu_c$ equals
$\langle \bar{\mathbf{c}}, \mathbf{w}\rangle$ whenever the identity map is $\mu_c$-integrable. -/
theorem inner_condMeanCost_eq (μc : Measure (EuclideanSpace ℝ (Fin d)))
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (w : EuclideanSpace ℝ (Fin d)) : (∫ c, ⟪c, w⟫ ∂μc) = ⟪condMeanCost μc, w⟫ :=
  integral_inner_cost_eq μc hint w

/-- The conditional decision cost risk $R_{\mathrm{cost}}(\hat{\mathbf{c}}) :=
\mathbb{E}_{\mathbf{c}}[\mathrm{cost}(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}}_0)]$. -/
@[expose] noncomputable def condCostRisk
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (cHat : EuclideanSpace ℝ (Fin d))
    (U₀ : Set (EuclideanSpace ℝ (Fin m))) : ℝ := ∫ c, costMetric wStar cHat c U₀ ∂μc

/-- Definitional unfolding of `condCostRisk`. -/
theorem condCostRisk_def
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (cHat : EuclideanSpace ℝ (Fin d))
    (U₀ : Set (EuclideanSpace ℝ (Fin m))) :
    condCostRisk wStar μc cHat U₀ = ∫ c, costMetric wStar cHat c U₀ ∂μc := rfl

/-- When the identity map is $\mu_c$-integrable, $\mathbf{c} \mapsto \mathrm{cost}(\hat{\mathbf{c}},
\mathbf{c}; \hat{\mathcal{U}}_0)$ is $\mu_c$-integrable. -/
theorem integrable_costMetric
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d)))
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (cHat : EuclideanSpace ℝ (Fin d)) (U₀ : Set (EuclideanSpace ℝ (Fin m))) :
    Integrable (fun c ↦ costMetric wStar cHat c U₀) μc := by
  have hEq : (fun c ↦ costMetric wStar cHat c U₀) = fun c ↦ innerSL ℝ (wStar cHat U₀) c := by
    ext c; simp [real_inner_comm]
  rw [hEq]; exact (innerSL ℝ (wStar cHat U₀)).integrable_comp hint

/-- Linearity of expectation for the conditional decision cost risk:
$R_{\mathrm{cost}}(\hat{\mathbf{c}}) = \langle \bar{\mathbf{c}}, w^*(\hat{\mathbf{c}},
\hat{\mathcal{U}}_0)\rangle$. -/
theorem condCostRisk_eq_inner_condMeanCost
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d)))
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (cHat : EuclideanSpace ℝ (Fin d)) (U₀ : Set (EuclideanSpace ℝ (Fin m))) :
    condCostRisk wStar μc cHat U₀ = ⟪condMeanCost μc, wStar cHat U₀⟫ :=
  integral_inner_cost_eq μc hint (wStar cHat U₀)

/-- The conditional surrogate risk $R_{\mathrm{cost}_+}(\hat{\mathbf{c}}) :=
\mathbb{E}_{\mathbf{c}}[\mathrm{cost}_+(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}}_0)]$. -/
@[expose] noncomputable def condCostPlusRisk (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (cHat : EuclideanSpace ℝ (Fin d))
    (U₀ : Set (EuclideanSpace ℝ (Fin m))) : ℝ := ∫ c, costPlusMetric S h wStar cHat c U₀ ∂μc

/-- Definitional unfolding of `condCostPlusRisk`. -/
theorem condCostPlusRisk_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (cHat : EuclideanSpace ℝ (Fin d))
    (U₀ : Set (EuclideanSpace ℝ (Fin m))) :
    condCostPlusRisk S h wStar μc cHat U₀ = ∫ c, costPlusMetric S h wStar cHat c U₀ ∂μc := rfl

/-- The conditional surrogate risk $R_{\mathrm{cost}_+}(\hat{\mathbf{c}})$ upper-bounds
$R_{\mathrm{cost}}(\hat{\mathbf{c}})$. -/
theorem condCostRisk_le_condCostPlusRisk {cHat : EuclideanSpace ℝ (Fin d)}
    (hwHat : wStar cHat U₀ ∈ optimalSolutionSet S h cHat U₀)
    (hwc : ∀ c, wStar c U₀ ∈ robustFeasibleSet S h U₀)
    (hbdd : Bornology.IsBounded (robustFeasibleSet S h U₀))
    (hintCost : Integrable (fun c ↦ costMetric wStar cHat c U₀) μc)
    (hintPlus : Integrable (fun c ↦ costPlusMetric S h wStar cHat c U₀) μc) :
    condCostRisk wStar μc cHat U₀ ≤ condCostPlusRisk S h wStar μc cHat U₀ :=
  integral_mono hintCost hintPlus fun c ↦ costMetric_le_costPlusMetric hwHat (hwc c) hbdd

/-- The population decision cost risk $\mathbb{E}_{(\mathbf{x}, \mathbf{c})}[\mathrm{cost}(
f(\mathbf{x}), \mathbf{c}; \mathcal{U}(\mathbf{x}))]$ of a predictor $f$. -/
@[expose] noncomputable def popCostRisk
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, condCostRisk wStar (κc x) (f x) (U x) ∂μx

/-- Definitional unfolding of `popCostRisk`. -/
theorem popCostRisk_def
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    popCostRisk wStar μx κc U f = ∫ x, condCostRisk wStar (κc x) (f x) (U x) ∂μx := rfl

/-- The population surrogate cost+ risk $\mathbb{E}_{(\mathbf{x}, \mathbf{c})}[\mathrm{cost}_+(
f(\mathbf{x}), \mathbf{c}; \mathcal{U}(\mathbf{x}))]$ of a predictor $f$. -/
@[expose] noncomputable def popCostPlusRisk (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, condCostPlusRisk S h wStar (κc x) (f x) (U x) ∂μx

/-- Definitional unfolding of `popCostPlusRisk`. -/
theorem popCostPlusRisk_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    popCostPlusRisk S h wStar μx κc U f =
      ∫ x, condCostPlusRisk S h wStar (κc x) (f x) (U x) ∂μx := rfl

/-- The true conditional expectation predictor $f^*(\mathbf{x}) = \mathbb{E}[\mathbf{c} \mid
\mathbf{x}]$. -/
@[expose] noncomputable def condMeanPredictor
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin d) := condMeanCost (κc x)

/-- Definitional unfolding of `condMeanPredictor`. -/
theorem condMeanPredictor_def (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin p)) : condMeanPredictor κc x = condMeanCost (κc x) := rfl

/-- Evaluation of `condMeanPredictor` at a context vector $\mathbf{x}$. -/
@[simp, grind =] theorem condMeanPredictor_apply
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin p)) : condMeanPredictor κc x = condMeanCost (κc x) := rfl

/-! ### Appendix A.1: Characterization of Conditional Cost Risk Minimizers -/

/-- For a valid optimization oracle $w^*$, $\mathbf{c}^*$ minimizes $R_{\mathrm{cost}}(\cdot)$ if
and only if $w^*(\mathbf{c}^*, \hat{\mathcal{U}}_0) \in W^*(\bar{\mathbf{c}},
\hat{\mathcal{U}}_0)$. -/
theorem isMin_condCostRisk_iff_mem_optimalSolutionSet {cStar : EuclideanSpace ℝ (Fin d)}
    (hne : (robustFeasibleSet S h U₀).Nonempty) (hcomp : IsCompact (robustFeasibleSet S h U₀))
    (hwStar : IsValidOracle S h wStar)
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc) :
    (∀ cHat, condCostRisk wStar μc cStar U₀ ≤ condCostRisk wStar μc cHat U₀) ↔
      wStar cStar U₀ ∈ optimalSolutionSet S h (condMeanCost μc) U₀ := by
  have hwStar_feas : ∀ cHat, wStar cHat U₀ ∈ robustFeasibleSet S h U₀ :=
    fun cHat ↦ (hwStar cHat U₀ hne hcomp).1
  have hwMean := hwStar (condMeanCost μc) U₀ hne hcomp
  constructor
  · intro hmin; refine ⟨hwStar_feas cStar, fun w' hw' ↦ ?_⟩
    have hle := hmin (condMeanCost μc)
    rw [condCostRisk_eq_inner_condMeanCost wStar μc hint cStar U₀,
      condCostRisk_eq_inner_condMeanCost wStar μc hint (condMeanCost μc) U₀] at hle
    exact hle.trans (hwMean.2 w' hw')
  · intro hopt cHat
    rw [condCostRisk_eq_inner_condMeanCost wStar μc hint cStar U₀,
      condCostRisk_eq_inner_condMeanCost wStar μc hint cHat U₀]
    exact hopt.2 (wStar cHat U₀) (hwStar_feas cHat)

/-- If $\mathbf{c}^*$ minimizes $R_{\mathrm{cost}}(\cdot)$ for every valid selection oracle $w^*$,
then $W^*(\mathbf{c}^*, \hat{\mathcal{U}}_0) \subseteq W^*(\bar{\mathbf{c}},
\hat{\mathcal{U}}_0)$. -/
theorem optimalSolutionSet_subset_of_forall_oracle_isMin_condCostRisk
    {cStar : EuclideanSpace ℝ (Fin d)} (hne : (robustFeasibleSet S h U₀).Nonempty)
    (hcomp : IsCompact (robustFeasibleSet S h U₀))
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (hmin : ∀ wStar, IsValidOracle S h wStar →
      ∀ cHat, condCostRisk wStar μc cStar U₀ ≤ condCostRisk wStar μc cHat U₀) :
    optimalSolutionSet S h cStar U₀ ⊆ optimalSolutionSet S h (condMeanCost μc) U₀ := by
  intro w₀ hw₀; classical
  let wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin d) :=
    fun cHat U ↦ if cHat = cStar ∧ U = U₀ then w₀ else optimalOracle S h cHat U
  have hwStar : IsValidOracle S h wStar := by
    intro cHat U hne' hcomp'; dsimp [wStar]; split_ifs with hEq
    · rcases hEq with ⟨rfl, rfl⟩; exact hw₀
    · exact optimalOracle_mem_optimalSolutionSet cHat hne' hcomp'
  have hmem :=
    (isMin_condCostRisk_iff_mem_optimalSolutionSet hne hcomp hwStar hint).mp (hmin wStar hwStar)
  have hEq : wStar cStar U₀ = w₀ := by simp [wStar]
  rwa [hEq] at hmem

/-- For a fixed valid oracle $w^*$, if $W^*(\mathbf{c}^*, \hat{\mathcal{U}}_0)$ is a subsingleton
and $\mathbf{c}^*$ minimizes $R_{\mathrm{cost}}(\cdot)$, then $W^*(\mathbf{c}^*,
\hat{\mathcal{U}}_0) \subseteq W^*(\bar{\mathbf{c}}, \hat{\mathcal{U}}_0)$. -/
theorem optimalSolutionSet_subset_of_subsingleton_isMin_condCostRisk
    {cStar : EuclideanSpace ℝ (Fin d)} (hne : (robustFeasibleSet S h U₀).Nonempty)
    (hcomp : IsCompact (robustFeasibleSet S h U₀)) (hwStar : IsValidOracle S h wStar)
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (hsub : (optimalSolutionSet S h cStar U₀).Subsingleton)
    (hmin : ∀ cHat, condCostRisk wStar μc cStar U₀ ≤ condCostRisk wStar μc cHat U₀) :
    optimalSolutionSet S h cStar U₀ ⊆ optimalSolutionSet S h (condMeanCost μc) U₀ := by
  intro w₀ hw₀
  have hEq : w₀ = wStar cStar U₀ := hsub hw₀ (hwStar cStar U₀ hne hcomp)
  rw [hEq]; exact (isMin_condCostRisk_iff_mem_optimalSolutionSet hne hcomp hwStar hint).mp hmin

/-- If $W^*(\mathbf{c}^*, \hat{\mathcal{U}}_0) \subseteq W^*(\bar{\mathbf{c}},
\hat{\mathcal{U}}_0)$, then $\mathbf{c}^*$ minimizes $R_{\mathrm{cost}}(\cdot)$. -/
theorem isMin_condCostRisk_of_subset {cStar : EuclideanSpace ℝ (Fin d)}
    (hne : (robustFeasibleSet S h U₀).Nonempty) (hcomp : IsCompact (robustFeasibleSet S h U₀))
    (hwStar : IsValidOracle S h wStar)
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (hsubset : optimalSolutionSet S h cStar U₀ ⊆ optimalSolutionSet S h (condMeanCost μc) U₀) :
    ∀ cHat, condCostRisk wStar μc cStar U₀ ≤ condCostRisk wStar μc cHat U₀ :=
  (isMin_condCostRisk_iff_mem_optimalSolutionSet hne hcomp hwStar hint).mpr
    (hsubset (hwStar cStar U₀ hne hcomp))

/-- When $W^*(\mathbf{c}^*, \hat{\mathcal{U}}_0)$ is a singleton, $\mathbf{c}^*$ minimizes
$R_{\mathrm{cost}}(\cdot)$ if and only if $W^*(\mathbf{c}^*, \hat{\mathcal{U}}_0) \subseteq
W^*(\bar{\mathbf{c}}, \hat{\mathcal{U}}_0)$. -/
theorem isMin_condCostRisk_iff_subset_of_subsingleton {cStar : EuclideanSpace ℝ (Fin d)}
    (hne : (robustFeasibleSet S h U₀).Nonempty) (hcomp : IsCompact (robustFeasibleSet S h U₀))
    (hwStar : IsValidOracle S h wStar)
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (hsub : (optimalSolutionSet S h cStar U₀).Subsingleton) :
    (∀ cHat, condCostRisk wStar μc cStar U₀ ≤ condCostRisk wStar μc cHat U₀) ↔
      optimalSolutionSet S h cStar U₀ ⊆ optimalSolutionSet S h (condMeanCost μc) U₀ :=
  ⟨optimalSolutionSet_subset_of_subsingleton_isMin_condCostRisk hne hcomp hwStar hint hsub,
    isMin_condCostRisk_of_subset hne hcomp hwStar hint⟩

/-- If $W^*(\mathbf{c}^*, \hat{\mathcal{U}}_0)$ is a singleton and $W^*(\mathbf{c}^*,
\hat{\mathcal{U}}_0) \subseteq W^*(\bar{\mathbf{c}}, \hat{\mathcal{U}}_0)$, then $\mathbf{c}^*$
minimizes $R_{\mathrm{cost}}(\cdot)$. -/
theorem isMin_condCostRisk_of_subsingleton_subset {cStar : EuclideanSpace ℝ (Fin d)}
    (hne : (robustFeasibleSet S h U₀).Nonempty) (hcomp : IsCompact (robustFeasibleSet S h U₀))
    (hwStar : IsValidOracle S h wStar)
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (hsub : (optimalSolutionSet S h cStar U₀).Subsingleton)
    (hsubset : optimalSolutionSet S h cStar U₀ ⊆ optimalSolutionSet S h (condMeanCost μc) U₀) :
    ∀ cHat, condCostRisk wStar μc cStar U₀ ≤ condCostRisk wStar μc cHat U₀ :=
  (isMin_condCostRisk_iff_subset_of_subsingleton hne hcomp hwStar hint hsub).mpr hsubset

/-! ### Section 2.2 & Appendix A.1: Central Symmetry and Fisher Consistency Assumptions -/

/-- Reflection $\mathbf{c} \mapsto 2\bar{\mathbf{c}} - \mathbf{c}$ across $\bar{\mathbf{c}} =
\mathrm{condMeanCost}(\mu_c)$. -/
@[expose] noncomputable def meanReflection (μc : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • condMeanCost μc - c

/-- Definitional unfolding of `meanReflection`. -/
theorem meanReflection_def (μc : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) : meanReflection μc c = (2 : ℝ) • condMeanCost μc - c := rfl

/-- Evaluation of `meanReflection`. -/
@[simp, grind =] theorem meanReflection_apply (μc : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) : meanReflection μc c = (2 : ℝ) • condMeanCost μc - c := rfl

/-- Reflection across the conditional mean is an involution. -/
theorem meanReflection_meanReflection (μc : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) : meanReflection μc (meanReflection μc c) = c := by
  simp only [meanReflection_apply]; abel

/-- Reflection across the conditional mean is continuous. -/
theorem continuous_meanReflection (μc : Measure (EuclideanSpace ℝ (Fin d))) :
    Continuous (meanReflection μc) := by unfold meanReflection; fun_prop

/-- Reflection across the conditional mean is measurable. -/
theorem measurable_meanReflection (μc : Measure (EuclideanSpace ℝ (Fin d))) :
    Measurable (meanReflection μc) := (continuous_meanReflection μc).measurable

private noncomputable def meanReflectionMeasurableEquiv
    (μc : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) where
  toFun := meanReflection μc
  invFun := meanReflection μc
  left_inv := meanReflection_meanReflection μc
  right_inv := meanReflection_meanReflection μc
  measurable_toFun := measurable_meanReflection μc
  measurable_invFun := measurable_meanReflection μc

/-- Central symmetry of a conditional cost measure $\mu_c$ about its mean $\bar{\mathbf{c}}$. -/
@[expose] def IsCentrallySymmetric (μc : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  Measure.map (meanReflection μc) μc = μc

/-- Definitional unfolding of `IsCentrallySymmetric`. -/
theorem isCentrallySymmetric_def (μc : Measure (EuclideanSpace ℝ (Fin d))) :
    IsCentrallySymmetric μc ↔ Measure.map (meanReflection μc) μc = μc := Iff.rfl

/-- Characterization of `IsCentrallySymmetric`. -/
@[simp, grind =] theorem isCentrallySymmetric_iff (μc : Measure (EuclideanSpace ℝ (Fin d))) :
    IsCentrallySymmetric μc ↔ Measure.map (meanReflection μc) μc = μc := Iff.rfl

/-- Under `IsCentrallySymmetric μc`, reflection across the mean is measure-preserving. -/
theorem IsCentrallySymmetric.measurePreserving (hsym : IsCentrallySymmetric μc) :
    MeasurePreserving (meanReflection μc) μc μc := ⟨measurable_meanReflection μc, hsym⟩

/-- Under `IsCentrallySymmetric μc`, integrating after mean reflection preserves the integral. -/
theorem IsCentrallySymmetric.integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hsym : IsCentrallySymmetric μc) (g : EuclideanSpace ℝ (Fin d) → E) :
    (∫ c, g (meanReflection μc c) ∂μc) = ∫ c, g c ∂μc :=
  MeasurePreserving.integral_comp' ⟨(meanReflectionMeasurableEquiv μc).measurable, hsym⟩ g

/-- Pointwise Fisher consistency assumptions on $(\mu_c, \hat{\mathcal{U}}_0)$: unique optimal
solution at the mean cost, centrally symmetric probability distribution with integrable identity
and positive measure on nonempty open sets, and compact convex robust feasible set with nonempty
interior. -/
@[expose] def SatisfiesPointwiseFisherAssumption (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (U₀ : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  (optimalSolutionSet S h (condMeanCost μc) U₀).Subsingleton ∧
    IsProbabilityMeasure μc ∧ Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc ∧
    IsCentrallySymmetric μc ∧
    (∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → 0 < μc V) ∧
    IsCompact (robustFeasibleSet S h U₀) ∧ Convex ℝ (robustFeasibleSet S h U₀) ∧
    (interior (robustFeasibleSet S h U₀)).Nonempty

/-- Definitional unfolding of `SatisfiesPointwiseFisherAssumption`. -/
theorem satisfiesPointwiseFisherAssumption_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (U₀ : Set (EuclideanSpace ℝ (Fin m))) :
    SatisfiesPointwiseFisherAssumption S h μc U₀ ↔
      (optimalSolutionSet S h (condMeanCost μc) U₀).Subsingleton ∧
        IsProbabilityMeasure μc ∧ Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc ∧
        IsCentrallySymmetric μc ∧
        (∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → 0 < μc V) ∧
        IsCompact (robustFeasibleSet S h U₀) ∧ Convex ℝ (robustFeasibleSet S h U₀) ∧
        (interior (robustFeasibleSet S h U₀)).Nonempty := Iff.rfl

/-- Characterization of `SatisfiesPointwiseFisherAssumption`. -/
@[simp, grind =] theorem satisfiesPointwiseFisherAssumption_iff
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (U₀ : Set (EuclideanSpace ℝ (Fin m))) :
    SatisfiesPointwiseFisherAssumption S h μc U₀ ↔
      (optimalSolutionSet S h (condMeanCost μc) U₀).Subsingleton ∧
        IsProbabilityMeasure μc ∧ Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc ∧
        IsCentrallySymmetric μc ∧
        (∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → 0 < μc V) ∧
        IsCompact (robustFeasibleSet S h U₀) ∧ Convex ℝ (robustFeasibleSet S h U₀) ∧
        (interior (robustFeasibleSet S h U₀)).Nonempty := Iff.rfl

/-- Uniqueness of the optimal solution at the conditional mean cost. -/
theorem SatisfiesPointwiseFisherAssumption.unique_mean_opt
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) :
    (optimalSolutionSet S h (condMeanCost μc) U₀).Subsingleton := hA.1

/-- Probability measure property of $\mu_c$. -/
theorem SatisfiesPointwiseFisherAssumption.isProb
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) : IsProbabilityMeasure μc := hA.2.1

/-- Integrability of the identity under `SatisfiesPointwiseFisherAssumption`. -/
theorem SatisfiesPointwiseFisherAssumption.integrable_id
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) :
    Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc := hA.2.2.1

/-- Central symmetry of $\mu_c$ under `SatisfiesPointwiseFisherAssumption`. -/
theorem SatisfiesPointwiseFisherAssumption.centrally_symmetric
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) : IsCentrallySymmetric μc := hA.2.2.2.1

/-- Positivity of $\mu_c$ on nonempty open sets. -/
theorem SatisfiesPointwiseFisherAssumption.open_pos
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hne : V.Nonempty) :
    0 < μc V := hA.2.2.2.2.1 V hV hne

/-- Compactness of the robust feasible set. -/
theorem SatisfiesPointwiseFisherAssumption.compact_feasible
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) :
    IsCompact (robustFeasibleSet S h U₀) := hA.2.2.2.2.2.1

/-- Convexity of the robust feasible set. -/
theorem SatisfiesPointwiseFisherAssumption.convex_feasible
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) :
    Convex ℝ (robustFeasibleSet S h U₀) := hA.2.2.2.2.2.2.1

/-- Nonemptiness of the interior of the robust feasible set. -/
theorem SatisfiesPointwiseFisherAssumption.interior_nonempty
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) :
    (interior (robustFeasibleSet S h U₀)).Nonempty := hA.2.2.2.2.2.2.2

/-- Nonemptiness of the robust feasible set. -/
theorem SatisfiesPointwiseFisherAssumption.feasible_nonempty
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) :
    (robustFeasibleSet S h U₀).Nonempty := hA.interior_nonempty.mono interior_subset

/-- Contextual Fisher consistency assumption across a context domain $\mathcal{X} \subseteq
\mathbb{R}^p$. -/
@[expose] def SatisfiesFisherAssumption (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (X : Set (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ x ∈ X, SatisfiesPointwiseFisherAssumption S h (κc x) (U x)

/-- Definitional unfolding of `SatisfiesFisherAssumption`. -/
theorem satisfiesFisherAssumption_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (X : Set (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) :
    SatisfiesFisherAssumption S h X κc U ↔
      ∀ x ∈ X, SatisfiesPointwiseFisherAssumption S h (κc x) (U x) := Iff.rfl

/-- Characterization of `SatisfiesFisherAssumption`. -/
@[simp, grind =] theorem satisfiesFisherAssumption_iff (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (X : Set (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) :
    SatisfiesFisherAssumption S h X κc U ↔
      ∀ x ∈ X, SatisfiesPointwiseFisherAssumption S h (κc x) (U x) := Iff.rfl

/-! ### Appendix A.1: Unique Minimization of the Conditional Surrogate Risk -/

private theorem integrable_inner_of_bounded
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Integrable f μc) (hg : Measurable g) {R : ℝ} (hR : ∀ c, ‖g c‖ ≤ R) :
    Integrable (fun c ↦ ⟪f c, g c⟫) μc := by
  have hmeas : AEStronglyMeasurable (fun c ↦ ⟪f c, g c⟫) μc :=
    continuous_inner.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine (hf.norm.mul_const (max R 0)).mono' hmeas (Filter.Eventually.of_forall fun c ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (f c) (g c)).trans
    (mul_le_mul_of_nonneg_left ((hR c).trans (le_max_left R 0)) (norm_nonneg (f c)))

private theorem sSup_inner_eq_of_neg_mem_optimalSolutionSet
    {v w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ optimalSolutionSet S h (-v) U₀) :
    sSup ((fun w ↦ ⟪v, w⟫) '' robustFeasibleSet S h U₀) = ⟪v, w₀⟫ := by
  refine IsGreatest.csSup_eq ⟨⟨w₀, hw₀.1, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩; dsimp only
  have hle : ⟪-v, w₀⟫ ≤ ⟪-v, w⟫ := hw₀.2 w hw
  rw [inner_neg_left, inner_neg_left] at hle; linarith

/-- Under `SatisfiesPointwiseFisherAssumption`, $\mathbf{c} \mapsto w^*(\mathbf{c},
\hat{\mathcal{U}}_0)$ is $\mu_c$-integrable. -/
theorem integrable_wStar_of_pointwiseFisher (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (hmeas : Measurable (fun c ↦ wStar c U₀)) :
    Integrable (fun c ↦ wStar c U₀) μc := by
  have := hA.isProb
  rcases hA.compact_feasible.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable R (Filter.Eventually.of_forall fun c ↦ ?_)
  exact mem_closedBall_zero_iff.mp (hR (hwStar c U₀ hA.feasible_nonempty hA.compact_feasible).1)

/-- Under `SatisfiesPointwiseFisherAssumption`, $\mathbf{c} \mapsto
\mathrm{cost}_+(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}}_0)$ is $\mu_c$-integrable. -/
theorem integrable_costPlusMetric_of_pointwiseFisher
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (hmeas : Measurable (fun c ↦ wStar c U₀))
    (cHat : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun c ↦ costPlusMetric S h wStar cHat c U₀) μc := by
  have := hA.isProb
  rcases hA.compact_feasible.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hbound : ∀ c, ‖wStar c U₀‖ ≤ R := fun c ↦
    mem_closedBall_zero_iff.mp (hR (hwStar c U₀ hA.feasible_nonempty hA.compact_feasible).1)
  have hEq : (fun c ↦ costPlusMetric S h wStar cHat c U₀) =
      fun c ↦ ⟪c - (2 : ℝ) • cHat, wStar ((2 : ℝ) • cHat - c) U₀⟫ + 2 * ⟪cHat, wStar c U₀⟫ := by
    ext c; exact costPlusMetric_eq_of_mem_optimalSolutionSet
      (hwStar ((2 : ℝ) • cHat - c) U₀ hA.feasible_nonempty hA.compact_feasible)
  rw [hEq]
  exact (integrable_inner_of_bounded (hA.integrable_id.sub (integrable_const _))
      (hmeas.comp (measurable_const.sub measurable_id))
      (fun c ↦ hbound ((2 : ℝ) • cHat - c))).add
    ((integrable_inner_of_bounded (integrable_const cHat) hmeas hbound).const_mul 2)

/-- Convexity of the conditional surrogate risk $\hat{\mathbf{c}} \mapsto
R_{\mathrm{cost}_+}(\hat{\mathbf{c}})$ on $\mathbb{R}^d$. -/
theorem convexOn_condCostPlusRisk (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (hmeas : Measurable (fun c ↦ wStar c U₀)) :
    ConvexOn ℝ univ (fun cHat ↦ condCostPlusRisk S h wStar μc cHat U₀) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only; simp only [smul_eq_mul]
  have hintx := integrable_costPlusMetric_of_pointwiseFisher hA hwStar hmeas x
  have hinty := integrable_costPlusMetric_of_pointwiseFisher hA hwStar hmeas y
  have hintz := integrable_costPlusMetric_of_pointwiseFisher hA hwStar hmeas (a • x + b • y)
  rw [condCostPlusRisk_def, condCostPlusRisk_def, condCostPlusRisk_def, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hintx.const_mul a) (hinty.const_mul b)]
  refine integral_mono hintz ((hintx.const_mul a).add (hinty.const_mul b)) fun c ↦ ?_
  exact (convexOn_costPlusMetric c hA.feasible_nonempty hA.compact_feasible hwStar).2
    hx hy ha hb hab

/-- Exact integral representation of the surrogate risk difference
$R_{\mathrm{cost}_+}(\hat{\mathbf{c}}) - R_{\mathrm{cost}_+}(\bar{\mathbf{c}})$ under central
symmetry. -/
theorem condCostPlusRisk_sub_condMeanCost_eq_integral
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (hmeas : Measurable (fun c ↦ wStar c U₀))
    (cHat : EuclideanSpace ℝ (Fin d)) :
    condCostPlusRisk S h wStar μc cHat U₀ -
        condCostPlusRisk S h wStar μc (condMeanCost μc) U₀ =
      ∫ c, (sSup ((fun w ↦ ⟪-c - (2 : ℝ) • (cHat - condMeanCost μc), w⟫) ''
              robustFeasibleSet S h U₀) -
            ⟪-c - (2 : ℝ) • (cHat - condMeanCost μc), wStar c U₀⟫) ∂μc := by
  have := hA.isProb
  rcases hA.compact_feasible.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hbound : ∀ c, ‖wStar c U₀‖ ≤ R := fun c ↦
    mem_closedBall_zero_iff.mp (hR (hwStar c U₀ hA.feasible_nonempty hA.compact_feasible).1)
  set cBar := condMeanCost μc; set Δ := cHat - cBar
  have hsup_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      sSup ((fun w ↦ ⟪v, w⟫) '' robustFeasibleSet S h U₀) = ⟪v, wStar (-v) U₀⟫ := fun v ↦
    sSup_inner_eq_of_neg_mem_optimalSolutionSet
      (hwStar (-v) U₀ hA.feasible_nonempty hA.compact_feasible)
  have hint_sup : ∀ a : EuclideanSpace ℝ (Fin d),
      Integrable
        (fun c ↦ sSup ((fun w ↦ ⟪c - (2 : ℝ) • a, w⟫) '' robustFeasibleSet S h U₀)) μc := by
    intro a
    have hEq : (fun c ↦ sSup ((fun w ↦ ⟪c - (2 : ℝ) • a, w⟫) '' robustFeasibleSet S h U₀)) =
        fun c ↦ ⟪c - (2 : ℝ) • a, wStar ((2 : ℝ) • a - c) U₀⟫ := by
      ext c; exact sSup_inner_eq_of_mem_optimalSolutionSet
        (hwStar ((2 : ℝ) • a - c) U₀ hA.feasible_nonempty hA.compact_feasible)
    rw [hEq]
    exact integrable_inner_of_bounded (hA.integrable_id.sub (integrable_const _))
      (hmeas.comp (measurable_const.sub measurable_id)) (fun c ↦ hbound ((2 : ℝ) • a - c))
  have hint_lin : ∀ a : EuclideanSpace ℝ (Fin d),
      Integrable (fun c ↦ 2 * ⟪a, wStar c U₀⟫) μc := fun a ↦
    (integrable_inner_of_bounded (integrable_const a) hmeas hbound).const_mul 2
  have hRisk : ∀ a : EuclideanSpace ℝ (Fin d),
      condCostPlusRisk S h wStar μc a U₀ =
        (∫ c, sSup ((fun w ↦ ⟪c - (2 : ℝ) • a, w⟫) '' robustFeasibleSet S h U₀) ∂μc) +
          ∫ c, 2 * ⟪a, wStar c U₀⟫ ∂μc := by
    intro a; rw [condCostPlusRisk_def]; simp_rw [costPlusMetric_def]
    exact integral_add (hint_sup a) (hint_lin a)
  have hrefl_cHat :
      (∫ c, sSup ((fun w ↦ ⟪c - (2 : ℝ) • cHat, w⟫) '' robustFeasibleSet S h U₀) ∂μc) =
        ∫ c, sSup ((fun w ↦ ⟪-c - (2 : ℝ) • Δ, w⟫) '' robustFeasibleSet S h U₀) ∂μc := by
    rw [← hA.centrally_symmetric.integral_comp
      (fun c ↦ sSup ((fun w ↦ ⟪c - (2 : ℝ) • cHat, w⟫) '' robustFeasibleSet S h U₀))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
    have halg : meanReflection μc c - (2 : ℝ) • cHat = -c - (2 : ℝ) • Δ := by
      ext i; simp [meanReflection, Δ, cBar]; ring
    dsimp only; rw [halg]
  have hrefl_cBar :
      (∫ c, sSup ((fun w ↦ ⟪c - (2 : ℝ) • cBar, w⟫) '' robustFeasibleSet S h U₀) ∂μc) =
        ∫ c, ⟪-c, wStar c U₀⟫ ∂μc := by
    rw [← hA.centrally_symmetric.integral_comp
      (fun c ↦ sSup ((fun w ↦ ⟪c - (2 : ℝ) • cBar, w⟫) '' robustFeasibleSet S h U₀))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
    have halg : meanReflection μc c - (2 : ℝ) • cBar = -c := by
      ext i; simp [meanReflection, cBar]
    dsimp only; rw [halg, hsup_eq (-c), neg_neg]
  have hint_sup_refl :
      Integrable
        (fun c ↦ sSup ((fun w ↦ ⟪-c - (2 : ℝ) • Δ, w⟫) '' robustFeasibleSet S h U₀)) μc := by
    have hEq : (fun c ↦ sSup ((fun w ↦ ⟪-c - (2 : ℝ) • Δ, w⟫) '' robustFeasibleSet S h U₀)) =
        fun c ↦ ⟪-c - (2 : ℝ) • Δ, wStar (c + (2 : ℝ) • Δ) U₀⟫ := by
      ext c; rw [hsup_eq (-c - (2 : ℝ) • Δ)]
      have hneg : -(-c - (2 : ℝ) • Δ) = c + (2 : ℝ) • Δ := by abel
      rw [hneg]
    rw [hEq]
    exact integrable_inner_of_bounded (hA.integrable_id.neg.sub (integrable_const _))
      (hmeas.comp (measurable_id.add measurable_const)) (fun c ↦ hbound (c + (2 : ℝ) • Δ))
  have hint_negc : Integrable (fun c ↦ ⟪-c, wStar c U₀⟫) μc :=
    integrable_inner_of_bounded hA.integrable_id.neg hmeas hbound
  have hint_comb : Integrable (fun c ↦ ⟪-c - (2 : ℝ) • Δ, wStar c U₀⟫) μc :=
    integrable_inner_of_bounded (hA.integrable_id.neg.sub (integrable_const _)) hmeas hbound
  rw [hRisk cHat, hRisk cBar, hrefl_cHat, hrefl_cBar]
  have hlin_combine :
      (∫ c, 2 * ⟪cHat, wStar c U₀⟫ ∂μc) -
        ((∫ c, ⟪-c, wStar c U₀⟫ ∂μc) + ∫ c, 2 * ⟪cBar, wStar c U₀⟫ ∂μc) =
        -∫ c, ⟪-c - (2 : ℝ) • Δ, wStar c U₀⟫ ∂μc := by
    have hpt : (fun c ↦ 2 * ⟪cHat, wStar c U₀⟫) =
        fun c ↦ (⟪-c, wStar c U₀⟫ + 2 * ⟪cBar, wStar c U₀⟫) - ⟪-c - (2 : ℝ) • Δ, wStar c U₀⟫ := by
      ext c; dsimp [Δ]
      rw [inner_sub_left, real_inner_smul_left, inner_sub_left, inner_neg_left]; ring
    have hint_sum : Integrable (fun c ↦ ⟪-c, wStar c U₀⟫ + 2 * ⟪cBar, wStar c U₀⟫) μc :=
      hint_negc.add (hint_lin cBar)
    have h1 : (∫ c, 2 * ⟪cHat, wStar c U₀⟫ ∂μc) =
        (∫ c, (⟪-c, wStar c U₀⟫ + 2 * ⟪cBar, wStar c U₀⟫) ∂μc) -
          ∫ c, ⟪-c - (2 : ℝ) • Δ, wStar c U₀⟫ ∂μc := by
      rw [hpt, integral_sub hint_sum hint_comb]
    have h2 := integral_add hint_negc (hint_lin cBar)
    linarith
  rw [integral_sub hint_sup_refl hint_comb]; linarith

/-- Under `SatisfiesPointwiseFisherAssumption`, $\bar{\mathbf{c}} = \mathrm{condMeanCost}(\mu_c)$
minimizes $R_{\mathrm{cost}_+}(\cdot)$. -/
theorem condCostPlusRisk_condMeanCost_le (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (hmeas : Measurable (fun c ↦ wStar c U₀))
    (cHat : EuclideanSpace ℝ (Fin d)) :
    condCostPlusRisk S h wStar μc (condMeanCost μc) U₀ ≤
      condCostPlusRisk S h wStar μc cHat U₀ := by
  rw [← sub_nonneg, condCostPlusRisk_sub_condMeanCost_eq_integral hA hwStar hmeas cHat]
  refine integral_nonneg fun c ↦ sub_nonneg.mpr ?_
  have hbdd : BddAbove
      ((fun w ↦ ⟪-c - (2 : ℝ) • (cHat - condMeanCost μc), w⟫) '' robustFeasibleSet S h U₀) := by
    rcases hA.compact_feasible.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    refine ⟨‖-c - (2 : ℝ) • (cHat - condMeanCost μc)‖ * R, ?_⟩; rintro _ ⟨w, hw, rfl⟩
    exact (real_inner_le_norm _ w).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp (hR hw)) (norm_nonneg _))
  exact le_csSup hbdd ⟨wStar c U₀, (hwStar c U₀ hA.feasible_nonempty hA.compact_feasible).1, rfl⟩

private theorem inner_add_radius_le_sSup_of_closedBall_subset
    {T : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded T)
    {w₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall w₀ r ⊆ T) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, w₀⟫ + r * ‖v‖ ≤ sSup ((fun w ↦ ⟪v, w⟫) '' T) := by
  have hBdd : BddAbove ((fun w ↦ ⟪v, w⟫) '' T) := by
    rcases hbdd.subset_closedBall 0 with ⟨R, hR⟩
    refine ⟨‖v‖ * R, ?_⟩; rintro _ ⟨w, hw, rfl⟩
    exact (real_inner_le_norm v w).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp (hR hw)) (norm_nonneg v))
  by_cases hv : v = 0
  · subst hv; rw [inner_zero_left, norm_zero, mul_zero, add_zero]
    exact le_csSup hBdd ⟨w₀, hball (Metric.mem_closedBall_self hr.le), by simp⟩
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnorm_ne : ‖v‖ ≠ 0 := ne_of_gt hnorm_pos
    let w := w₀ + (r / ‖v‖) • v
    have hw_ball : w ∈ Metric.closedBall w₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left w₀ _, norm_smul,
        Real.norm_eq_abs, abs_of_pos (div_pos hr hnorm_pos), div_mul_cancel₀ r hnorm_ne]
    have hexp : ⟪v, w⟫ = ⟪v, w₀⟫ + r * ‖v‖ := by
      dsimp [w]; rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hcancel : (r / ‖v‖) * ‖v‖ ^ 2 = r * ‖v‖ := by field_simp [hnorm_ne]
      linarith
    rw [← hexp]; exact le_csSup hBdd ⟨w, hball hw_ball, rfl⟩

/-- Strict uniqueness of the conditional surrogate risk minimizer: for every
$\hat{\mathbf{c}} \ne \bar{\mathbf{c}}$, $R_{\mathrm{cost}_+}(\bar{\mathbf{c}}) <
R_{\mathrm{cost}_+}(\hat{\mathbf{c}})$. -/
theorem condCostPlusRisk_condMeanCost_lt_of_ne
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (hmeas : Measurable (fun c ↦ wStar c U₀))
    {cHat : EuclideanSpace ℝ (Fin d)} (hne : cHat ≠ condMeanCost μc) :
    condCostPlusRisk S h wStar μc (condMeanCost μc) U₀ <
      condCostPlusRisk S h wStar μc cHat U₀ := by
  have := hA.isProb
  rw [← sub_pos, condCostPlusRisk_sub_condMeanCost_eq_integral hA hwStar hmeas cHat]
  set cBar := condMeanCost μc; set Δ := cHat - cBar
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rcases hA.interior_nonempty with ⟨w₀, hw₀_int⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₀_int) with ⟨r₀, hr₀_pos, hr₀_sub⟩
  let r := r₀ / 2; have hr_pos : 0 < r := half_pos hr₀_pos
  have hball : Metric.closedBall w₀ r ⊆ robustFeasibleSet S h U₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  rcases hA.compact_feasible.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hbound : ∀ c, ‖wStar c U₀‖ ≤ R := fun c ↦
    mem_closedBall_zero_iff.mp (hR (hwStar c U₀ hA.feasible_nonempty hA.compact_feasible).1)
  let M := ‖w₀‖ + max R 0 + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ‖w₀‖ + max R 0 := add_nonneg (norm_nonneg w₀) (le_max_right R 0)
    linarith
  have hw₀_diff : ∀ c, ‖w₀ - wStar c U₀‖ ≤ M := fun c ↦
    (norm_sub_le w₀ (wStar c U₀)).trans
      ((add_le_add_right ((hbound c).trans (le_max_left R 0)) ‖w₀‖).trans (by dsimp [M]; linarith))
  let D : EuclideanSpace ℝ (Fin d) → ℝ := fun c ↦
    sSup ((fun w ↦ ⟪-c - (2 : ℝ) • Δ, w⟫) '' robustFeasibleSet S h U₀) -
      ⟪-c - (2 : ℝ) • Δ, wStar c U₀⟫
  have hD_nonneg : ∀ c, 0 ≤ D c := by
    intro c; dsimp [D]; rw [sub_nonneg]
    have hBdd : BddAbove ((fun w ↦ ⟪-c - (2 : ℝ) • Δ, w⟫) '' robustFeasibleSet S h U₀) := by
      refine ⟨‖-c - (2 : ℝ) • Δ‖ * R, ?_⟩; rintro _ ⟨w, hw, rfl⟩
      exact (real_inner_le_norm _ w).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp (hR hw)) (norm_nonneg _))
    exact le_csSup hBdd ⟨wStar c U₀, (hwStar c U₀ hA.feasible_nonempty hA.compact_feasible).1, rfl⟩
  have hD_int : Integrable D μc := by
    have hEq : D = fun c ↦
        ⟪-c - (2 : ℝ) • Δ, wStar (c + (2 : ℝ) • Δ) U₀⟫ - ⟪-c - (2 : ℝ) • Δ, wStar c U₀⟫ := by
      ext c; dsimp [D]
      have hneg : -(-c - (2 : ℝ) • Δ) = c + (2 : ℝ) • Δ := by abel
      have hw := hwStar (c + (2 : ℝ) • Δ) U₀ hA.feasible_nonempty hA.compact_feasible
      rw [sSup_inner_eq_of_neg_mem_optimalSolutionSet (hneg.symm ▸ hw), hneg]
    rw [hEq]
    exact (integrable_inner_of_bounded (hA.integrable_id.neg.sub (integrable_const _))
        (hmeas.comp (measurable_id.add measurable_const))
        (fun c ↦ hbound (c + (2 : ℝ) • Δ))).sub
      (integrable_inner_of_bounded (hA.integrable_id.neg.sub (integrable_const _)) hmeas hbound)
  let ε := r * ‖Δ‖ / (2 * M)
  have hε_pos : 0 < ε := div_pos (mul_pos hr_pos hΔ_pos) (mul_pos two_pos hM_pos)
  let V := Metric.ball (-Δ) ε
  have hD_ball : ∀ c ∈ V, r * ‖Δ‖ ≤ D c := by
    intro c hc
    have hdist : ‖c + Δ‖ < ε := by
      simpa [V, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hc
    have hsup1 :=
      inner_add_radius_le_sSup_of_closedBall_subset hA.compact_feasible.isBounded hr_pos hball
        (-c - (2 : ℝ) • Δ)
    have hsup2 : ⟪-c, w₀⟫ + r * ‖-c‖ ≤ ⟪-c, wStar c U₀⟫ := by
      have hs := inner_add_radius_le_sSup_of_closedBall_subset hA.compact_feasible.isBounded hr_pos
        hball (-c)
      have hw := hwStar c U₀ hA.feasible_nonempty hA.compact_feasible
      have hEq : sSup ((fun w ↦ ⟪-c, w⟫) '' robustFeasibleSet S h U₀) = ⟪-c, wStar c U₀⟫ :=
        sSup_inner_eq_of_neg_mem_optimalSolutionSet ((neg_neg c).symm ▸ hw)
      rwa [hEq] at hs
    have hinner_id : ⟪-c - (2 : ℝ) • Δ, w₀⟫ - ⟪-c - (2 : ℝ) • Δ, wStar c U₀⟫ =
        (⟪-c, wStar c U₀⟫ - ⟪-c, w₀⟫) - 2 * ⟪c + Δ, w₀ - wStar c U₀⟫ := by
      have hvec : -c - (2 : ℝ) • Δ = c - (2 : ℝ) • (c + Δ) := by ext i; simp; ring
      rw [← inner_sub_right, hvec, inner_sub_left, real_inner_smul_left,
        inner_neg_left, inner_neg_left, inner_sub_right]; ring
    have hcs : ⟪c + Δ, w₀ - wStar c U₀⟫ ≤ ‖c + Δ‖ * M :=
      (real_inner_le_norm (c + Δ) (w₀ - wStar c U₀)).trans
        (mul_le_mul_of_nonneg_left (hw₀_diff c) (norm_nonneg (c + Δ)))
    have hcs_bound : 2 * ⟪c + Δ, w₀ - wStar c U₀⟫ ≤ r * ‖Δ‖ := by
      calc
        2 * ⟪c + Δ, w₀ - wStar c U₀⟫ ≤ 2 * (‖c + Δ‖ * M) := by linarith
        _ ≤ 2 * (ε * M) := by linarith [mul_le_mul_of_nonneg_right hdist.le hM_pos.le]
        _ = r * ‖Δ‖ := by dsimp [ε]; field_simp [ne_of_gt hM_pos]
    have htri : 2 * ‖Δ‖ ≤ ‖-c‖ + ‖-c - (2 : ℝ) • Δ‖ := by
      have h1 := norm_sub_le (-c) (-c - (2 : ℝ) • Δ)
      have h2 : (-c) - (-c - (2 : ℝ) • Δ) = (2 : ℝ) • Δ := by abel
      rw [h2, norm_smul, Real.norm_of_nonneg zero_le_two] at h1; exact h1
    have hrad : 2 * (r * ‖Δ‖) ≤ r * ‖-c‖ + r * ‖-c - (2 : ℝ) • Δ‖ := by
      linarith [mul_le_mul_of_nonneg_left htri hr_pos.le]
    dsimp [D]; linarith
  have hInd_le : ∀ c, V.indicator (fun _ ↦ r * ‖Δ‖) c ≤ D c := by
    intro c; by_cases hc : c ∈ V
    · rw [indicator_of_mem hc]; exact hD_ball c hc
    · rw [indicator_of_notMem hc]; exact hD_nonneg c
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_pos : 0 < μc.real V :=
    ENNReal.toReal_pos (ne_of_gt (hA.open_pos hV_open ⟨-Δ, Metric.mem_ball_self hε_pos⟩))
      (measure_ne_top μc V)
  have hint_ind : Integrable (V.indicator (fun _ ↦ r * ‖Δ‖)) μc :=
    (integrable_const (r * ‖Δ‖)).indicator hV_open.measurableSet
  calc
    0 < μc.real V * (r * ‖Δ‖) := mul_pos hV_pos (mul_pos hr_pos hΔ_pos)
    _ = ∫ c, V.indicator (fun _ ↦ r * ‖Δ‖) c ∂μc := by
      rw [integral_indicator_const (r * ‖Δ‖) hV_open.measurableSet, smul_eq_mul]
    _ ≤ ∫ c, D c ∂μc := integral_mono hint_ind hD_int hInd_le

/-- Under `SatisfiesPointwiseFisherAssumption`, $\bar{\mathbf{c}} = \mathrm{condMeanCost}(\mu_c)$
is the unique minimizer of $R_{\mathrm{cost}_+}(\cdot)$. -/
theorem isUniqueMin_condCostPlusRisk_condMeanCost
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (hmeas : Measurable (fun c ↦ wStar c U₀))
    (cHat : EuclideanSpace ℝ (Fin d)) :
    (∀ cHat', condCostPlusRisk S h wStar μc cHat U₀ ≤
        condCostPlusRisk S h wStar μc cHat' U₀) ↔ cHat = condMeanCost μc := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · by_contra hne
    exact not_lt_of_ge (hmin (condMeanCost μc))
      (condCostPlusRisk_condMeanCost_lt_of_ne hA hwStar hmeas hne)
  · rintro rfl; exact condCostPlusRisk_condMeanCost_le hA hwStar hmeas

/-- Under `SatisfiesPointwiseFisherAssumption`, $\bar{\mathbf{c}} = \mathrm{condMeanCost}(\mu_c)$
minimizes $R_{\mathrm{cost}}(\cdot)$. -/
theorem isMin_condCostRisk_condMeanCost (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (cHat : EuclideanSpace ℝ (Fin d)) :
    condCostRisk wStar μc (condMeanCost μc) U₀ ≤ condCostRisk wStar μc cHat U₀ :=
  isMin_condCostRisk_of_subset hA.feasible_nonempty hA.compact_feasible hwStar hA.integrable_id
    Subset.rfl cHat

/-! ### Section 2.2: Pointwise and Population Fisher Consistency -/

/-- Pointwise Fisher consistency across the context domain $\mathcal{X}$. -/
theorem fisher_consistency_pointwise {X : Set (EuclideanSpace ℝ (Fin p))}
    {κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    (hFisher : SatisfiesFisherAssumption S h X κc U) (hwStar : IsValidOracle S h wStar)
    (hmeas : ∀ x ∈ X, Measurable (fun c ↦ wStar c (U x)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    ((∀ x ∈ X, ∀ cHat, condCostPlusRisk S h wStar (κc x) (f x) (U x) ≤
        condCostPlusRisk S h wStar (κc x) cHat (U x)) ↔
      ∀ x ∈ X, f x = condMeanPredictor κc x) ∧
    (∀ x ∈ X, ∀ cHat, condCostRisk wStar (κc x) (condMeanPredictor κc x) (U x) ≤
      condCostRisk wStar (κc x) cHat (U x)) := by
  refine ⟨⟨fun hmin x hx ↦ ?_, fun hEq x hx cHat ↦ ?_⟩, fun x hx cHat ↦ ?_⟩
  · exact (isUniqueMin_condCostPlusRisk_condMeanCost (hFisher x hx) hwStar (hmeas x hx) (f x)).mp
      (hmin x hx)
  · rw [hEq x hx, condMeanPredictor_apply]
    exact condCostPlusRisk_condMeanCost_le (hFisher x hx) hwStar (hmeas x hx) cHat
  · rw [condMeanPredictor_apply]; exact isMin_condCostRisk_condMeanCost (hFisher x hx) hwStar cHat

/-- Population Fisher consistency of `popCostPlusRisk` with respect to `popCostRisk`. -/
theorem fisher_consistency_population {μx : Measure (EuclideanSpace ℝ (Fin p))}
    {κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    (hFisher : ∀ x, SatisfiesPointwiseFisherAssumption S h (κc x) (U x))
    (hwStar : IsValidOracle S h wStar) (hmeas : ∀ x, Measurable (fun c ↦ wStar c (U x)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (hintPlus_mean : Integrable
      (fun x ↦ condCostPlusRisk S h wStar (κc x) (condMeanPredictor κc x) (U x)) μx)
    (hintPlus_f : Integrable (fun x ↦ condCostPlusRisk S h wStar (κc x) (f x) (U x)) μx)
    (hintCost_mean : Integrable
      (fun x ↦ condCostRisk wStar (κc x) (condMeanPredictor κc x) (U x)) μx)
    (hintCost_f : Integrable (fun x ↦ condCostRisk wStar (κc x) (f x) (U x)) μx) :
    popCostPlusRisk S h wStar μx κc U (condMeanPredictor κc) ≤
        popCostPlusRisk S h wStar μx κc U f ∧
      popCostRisk wStar μx κc U (condMeanPredictor κc) ≤ popCostRisk wStar μx κc U f ∧
      (popCostPlusRisk S h wStar μx κc U f ≤
          popCostPlusRisk S h wStar μx κc U (condMeanPredictor κc) →
        (f =ᵐ[μx] condMeanPredictor κc) ∧
          popCostRisk wStar μx κc U f = popCostRisk wStar μx κc U (condMeanPredictor κc)) := by
  have hlePlus : ∀ x,
      condCostPlusRisk S h wStar (κc x) (condMeanPredictor κc x) (U x) ≤
        condCostPlusRisk S h wStar (κc x) (f x) (U x) := fun x ↦
    condCostPlusRisk_condMeanCost_le (hFisher x) hwStar (hmeas x) (f x)
  have hleCost : ∀ x,
      condCostRisk wStar (κc x) (condMeanPredictor κc x) (U x) ≤
        condCostRisk wStar (κc x) (f x) (U x) := fun x ↦
    isMin_condCostRisk_condMeanCost (hFisher x) hwStar (f x)
  refine ⟨integral_mono hintPlus_mean hintPlus_f hlePlus,
    integral_mono hintCost_mean hintCost_f hleCost, fun hOpt ↦ ?_⟩
  have hIntEq :
      (∫ x, (condCostPlusRisk S h wStar (κc x) (f x) (U x) -
          condCostPlusRisk S h wStar (κc x) (condMeanPredictor κc x) (U x)) ∂μx) = 0 := by
    rw [integral_sub hintPlus_f hintPlus_mean]
    have hge := integral_mono hintPlus_mean hintPlus_f hlePlus
    rw [popCostPlusRisk_def, popCostPlusRisk_def] at hOpt; linarith
  have hSubNonneg : ∀ᵐ x ∂μx,
      0 ≤ condCostPlusRisk S h wStar (κc x) (f x) (U x) -
        condCostPlusRisk S h wStar (κc x) (condMeanPredictor κc x) (U x) :=
    Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hlePlus x)
  have hAeZero :
      (fun x ↦ condCostPlusRisk S h wStar (κc x) (f x) (U x) -
        condCostPlusRisk S h wStar (κc x) (condMeanPredictor κc x) (U x)) =ᵐ[μx] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hSubNonneg (hintPlus_f.sub hintPlus_mean)).mp hIntEq
  have hAeEq : f =ᵐ[μx] condMeanPredictor κc := by
    filter_upwards [hAeZero] with x hx; dsimp at hx; by_contra hne
    have hlt := condCostPlusRisk_condMeanCost_lt_of_ne (hFisher x) hwStar (hmeas x) hne
    linarith
  refine ⟨hAeEq, ?_⟩
  rw [popCostRisk_def, popCostRisk_def]; refine integral_congr_ae ?_
  filter_upwards [hAeEq] with x hx; rw [hx]

/-! ### Section 2.3 & Section 3.2: SPO-RC / SPO-RC+ Shift Invariance and Reweighted Consistency -/

/-- The conditional SPO-RC risk $\mathbb{E}_{\mathbf{c}}[\ell_{\mathrm{SPO-RC}}(\hat{\mathbf{c}},
\mathbf{c}; \hat{\mathcal{U}}_0, \mathbf{a})]$ at a realized constraint parameter $\mathbf{a}$. -/
@[expose] noncomputable def condSporcRisk (S C : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (cHat : EuclideanSpace ℝ (Fin d))
    (U₀ : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ c, sporcLoss S C wStar cHat c U₀ a ∂μc

/-- Definitional unfolding of `condSporcRisk`. -/
theorem condSporcRisk_def (S C : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (cHat : EuclideanSpace ℝ (Fin d))
    (U₀ : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    condSporcRisk S C wStar μc cHat U₀ a = ∫ c, sporcLoss S C wStar cHat c U₀ a ∂μc := rfl

/-- The conditional SPO-RC+ surrogate risk
$\mathbb{E}_{\mathbf{c}}[\ell_{\mathrm{SPO-RC+}}(\hat{\mathbf{c}}, \mathbf{c};
\hat{\mathcal{U}}_0, \mathbf{a})]$ at a realized constraint parameter $\mathbf{a}$. -/
@[expose] noncomputable def condSporcPlusRisk (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (cHat : EuclideanSpace ℝ (Fin d))
    (U₀ : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ c, sporcPlusLoss S h wStar cHat c U₀ a ∂μc

/-- Definitional unfolding of `condSporcPlusRisk`. -/
theorem condSporcPlusRisk_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μc : Measure (EuclideanSpace ℝ (Fin d))) (cHat : EuclideanSpace ℝ (Fin d))
    (U₀ : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    condSporcPlusRisk S h wStar μc cHat U₀ a = ∫ c, sporcPlusLoss S h wStar cHat c U₀ a ∂μc := rfl

/-- In the covered regime $\mathbf{a} \in \hat{\mathcal{U}}_0$, `condSporcRisk` differs from
`condCostRisk` by the $\hat{\mathbf{c}}$-independent hindsight optimal cost. -/
theorem condSporcRisk_of_mem_eq (cHat : EuclideanSpace ℝ (Fin d))
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ U₀)
    (hint : Integrable (fun c : EuclideanSpace ℝ (Fin d) ↦ c) μc)
    (hintHindsight : Integrable (fun c ↦ ⟪c, wStar c (singletonUncertainty a)⟫) μc) :
    condSporcRisk S C wStar μc cHat U₀ a =
      condCostRisk wStar μc cHat U₀ - ∫ c, ⟪c, wStar c (singletonUncertainty a)⟫ ∂μc := by
  rw [condSporcRisk_def, condCostRisk_def]; simp_rw [sporcLoss_of_mem S C wStar cHat _ ha]
  exact integral_sub (integrable_costMetric wStar μc hint cHat U₀) hintHindsight

/-- `condSporcPlusRisk` differs from `condCostPlusRisk` by the $\hat{\mathbf{c}}$-independent
hindsight optimal cost. -/
theorem condSporcPlusRisk_eq (cHat : EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin m))
    (hintPlus : Integrable (fun c ↦ costPlusMetric S h wStar cHat c U₀) μc)
    (hintHindsight : Integrable (fun c ↦ ⟪c, wStar c (singletonUncertainty a)⟫) μc) :
    condSporcPlusRisk S h wStar μc cHat U₀ a =
      condCostPlusRisk S h wStar μc cHat U₀ - ∫ c, ⟪c, wStar c (singletonUncertainty a)⟫ ∂μc := by
  rw [condSporcPlusRisk_def, condCostPlusRisk_def]; simp_rw [sporcPlusLoss_def]
  exact integral_sub hintPlus hintHindsight

/-- Under `SatisfiesPointwiseFisherAssumption`, $\bar{\mathbf{c}} = \mathrm{condMeanCost}(\mu_c)$
is the unique minimizer of `condSporcPlusRisk`. -/
theorem isUniqueMin_condSporcPlusRisk_condMeanCost
    (a : EuclideanSpace ℝ (Fin m)) (hA : SatisfiesPointwiseFisherAssumption S h μc U₀)
    (hwStar : IsValidOracle S h wStar) (hmeas : Measurable (fun c ↦ wStar c U₀))
    (hintHindsight : Integrable (fun c ↦ ⟪c, wStar c (singletonUncertainty a)⟫) μc)
    (cHat : EuclideanSpace ℝ (Fin d)) :
    (∀ cHat', condSporcPlusRisk S h wStar μc cHat U₀ a ≤
        condSporcPlusRisk S h wStar μc cHat' U₀ a) ↔ cHat = condMeanCost μc := by
  have hshift : ∀ c₁ c₂,
      condSporcPlusRisk S h wStar μc c₁ U₀ a ≤ condSporcPlusRisk S h wStar μc c₂ U₀ a ↔
        condCostPlusRisk S h wStar μc c₁ U₀ ≤ condCostPlusRisk S h wStar μc c₂ U₀ := fun c₁ c₂ ↦ by
    rw [condSporcPlusRisk_eq c₁ a
        (integrable_costPlusMetric_of_pointwiseFisher hA hwStar hmeas c₁) hintHindsight,
      condSporcPlusRisk_eq c₂ a
        (integrable_costPlusMetric_of_pointwiseFisher hA hwStar hmeas c₂) hintHindsight,
      sub_le_sub_iff_right]
  simp_rw [hshift]; exact isUniqueMin_condCostPlusRisk_condMeanCost hA hwStar hmeas cHat

/-- In the covered regime $\mathbf{a} \in \hat{\mathcal{U}}_0$, $\bar{\mathbf{c}} =
\mathrm{condMeanCost}(\mu_c)$ minimizes `condSporcRisk`. -/
theorem isMin_condSporcRisk_condMeanCost {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ U₀)
    (hA : SatisfiesPointwiseFisherAssumption S h μc U₀) (hwStar : IsValidOracle S h wStar)
    (hintHindsight : Integrable (fun c ↦ ⟪c, wStar c (singletonUncertainty a)⟫) μc)
    (cHat : EuclideanSpace ℝ (Fin d)) :
    condSporcRisk S C wStar μc (condMeanCost μc) U₀ a ≤ condSporcRisk S C wStar μc cHat U₀ a := by
  rw [condSporcRisk_of_mem_eq (condMeanCost μc) ha hA.integrable_id hintHindsight,
    condSporcRisk_of_mem_eq cHat ha hA.integrable_id hintHindsight, sub_le_sub_iff_right]
  exact isMin_condCostRisk_condMeanCost hA hwStar cHat

/-- The importance-reweighted truncated population decision cost risk
$\mathbb{E}_{(\mathbf{x}, \mathbf{c}) \sim \tilde{\mathcal{D}}_{\mathbf{x}, \mathbf{c}}}
[\beta(\mathbf{x})\,\mathrm{cost}(f(\mathbf{x}), \mathbf{c}; \mathcal{U}(\mathbf{x}))]$. -/
@[expose] noncomputable def reweightedTruncatedPopCostRisk
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, importanceWeight μx κa U x *
      (∫ c, costMetric wStar (f x) c (U x) ∂Measure.map Prod.fst
        (ProbabilityTheory.cond ((κc x).prod (κa x)) (Set.univ ×ˢ U x)))
    ∂truncatedContextMeasure μx κa U

/-- Definitional unfolding of `reweightedTruncatedPopCostRisk`. -/
theorem reweightedTruncatedPopCostRisk_def
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    reweightedTruncatedPopCostRisk wStar μx κc κa U f =
      ∫ x, importanceWeight μx κa U x *
          (∫ c, costMetric wStar (f x) c (U x) ∂Measure.map Prod.fst
            (ProbabilityTheory.cond ((κc x).prod (κa x)) (Set.univ ×ˢ U x)))
        ∂truncatedContextMeasure μx κa U := rfl

/-- The importance-reweighted truncated population surrogate cost+ risk
$\mathbb{E}_{(\mathbf{x}, \mathbf{c}) \sim \tilde{\mathcal{D}}_{\mathbf{x}, \mathbf{c}}}
[\beta(\mathbf{x})\,\mathrm{cost}_+(f(\mathbf{x}), \mathbf{c}; \mathcal{U}(\mathbf{x}))]$. -/
@[expose] noncomputable def reweightedTruncatedPopCostPlusRisk (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, importanceWeight μx κa U x *
      (∫ c, costPlusMetric S h wStar (f x) c (U x) ∂Measure.map Prod.fst
        (ProbabilityTheory.cond ((κc x).prod (κa x)) (Set.univ ×ˢ U x)))
    ∂truncatedContextMeasure μx κa U

/-- Definitional unfolding of `reweightedTruncatedPopCostPlusRisk`. -/
theorem reweightedTruncatedPopCostPlusRisk_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    reweightedTruncatedPopCostPlusRisk S h wStar μx κc κa U f =
      ∫ x, importanceWeight μx κa U x *
          (∫ c, costPlusMetric S h wStar (f x) c (U x) ∂Measure.map Prod.fst
            (ProbabilityTheory.cond ((κc x).prod (κa x)) (Set.univ ×ˢ U x)))
        ∂truncatedContextMeasure μx κa U := rfl

/-- Under conditional independence of $(\mathbf{c}, \mathbf{a})$ given $\mathbf{x}$ and positive
acceptance probability, `reweightedTruncatedPopCostRisk` equals `popCostRisk`. -/
theorem reweightedTruncatedPopCostRisk_eq_popCostRisk
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    [∀ x, IsProbabilityMeasure (κc x)] [∀ x, IsProbabilityMeasure (κa x)]
    (hU_meas : ∀ x, MeasurableSet (U x)) (h_acc_meas : Measurable (truncationAcceptanceProb κa U))
    (h_acc_pos : ∀ x, 0 < truncationAcceptanceProb κa U x)
    (hZ_pos : 0 < ∫ x', truncationAcceptanceProb κa U x' ∂μx) :
    reweightedTruncatedPopCostRisk wStar μx κc κa U f = popCostRisk wStar μx κc U f :=
  covariate_shift_reweighting_integral_eq μx κc κa U
    (fun x c ↦ costMetric wStar (f x) c (U x)) hU_meas h_acc_meas h_acc_pos hZ_pos

/-- Under conditional independence of $(\mathbf{c}, \mathbf{a})$ given $\mathbf{x}$ and positive
acceptance probability, `reweightedTruncatedPopCostPlusRisk` equals `popCostPlusRisk`. -/
theorem reweightedTruncatedPopCostPlusRisk_eq_popCostPlusRisk
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    [∀ x, IsProbabilityMeasure (κc x)] [∀ x, IsProbabilityMeasure (κa x)]
    (hU_meas : ∀ x, MeasurableSet (U x)) (h_acc_meas : Measurable (truncationAcceptanceProb κa U))
    (h_acc_pos : ∀ x, 0 < truncationAcceptanceProb κa U x)
    (hZ_pos : 0 < ∫ x', truncationAcceptanceProb κa U x' ∂μx) :
    reweightedTruncatedPopCostPlusRisk S h wStar μx κc κa U f =
      popCostPlusRisk S h wStar μx κc U f :=
  covariate_shift_reweighting_integral_eq μx κc κa U
    (fun x c ↦ costPlusMetric S h wStar (f x) c (U x)) hU_meas h_acc_meas h_acc_pos hZ_pos

/-- Importance-reweighted truncated Fisher consistency: minimizing
`reweightedTruncatedPopCostPlusRisk` uniquely recovers $\mathbb{E}[\mathbf{c} \mid \mathbf{x}]$ up
to $\mu_x$-almost everywhere equality and minimizes both the reweighted truncated cost risk and the
true population cost risk. -/
theorem reweighted_truncated_fisher_consistency {μx : Measure (EuclideanSpace ℝ (Fin p))}
    {κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d))}
    {κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m))}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    [∀ x, IsProbabilityMeasure (κa x)]
    (hFisher : ∀ x, SatisfiesPointwiseFisherAssumption S h (κc x) (U x))
    (hwStar : IsValidOracle S h wStar) (hmeas : ∀ x, Measurable (fun c ↦ wStar c (U x)))
    (hU_meas : ∀ x, MeasurableSet (U x)) (h_acc_meas : Measurable (truncationAcceptanceProb κa U))
    (h_acc_pos : ∀ x, 0 < truncationAcceptanceProb κa U x)
    (hZ_pos : 0 < ∫ x', truncationAcceptanceProb κa U x' ∂μx)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (hintPlus_mean : Integrable
      (fun x ↦ condCostPlusRisk S h wStar (κc x) (condMeanPredictor κc x) (U x)) μx)
    (hintPlus_f : Integrable (fun x ↦ condCostPlusRisk S h wStar (κc x) (f x) (U x)) μx)
    (hintCost_mean : Integrable
      (fun x ↦ condCostRisk wStar (κc x) (condMeanPredictor κc x) (U x)) μx)
    (hintCost_f : Integrable (fun x ↦ condCostRisk wStar (κc x) (f x) (U x)) μx) :
    reweightedTruncatedPopCostPlusRisk S h wStar μx κc κa U (condMeanPredictor κc) ≤
        reweightedTruncatedPopCostPlusRisk S h wStar μx κc κa U f ∧
      reweightedTruncatedPopCostRisk wStar μx κc κa U (condMeanPredictor κc) ≤
        reweightedTruncatedPopCostRisk wStar μx κc κa U f ∧
      (reweightedTruncatedPopCostPlusRisk S h wStar μx κc κa U f ≤
          reweightedTruncatedPopCostPlusRisk S h wStar μx κc κa U (condMeanPredictor κc) →
        (f =ᵐ[μx] condMeanPredictor κc) ∧
          popCostRisk wStar μx κc U f =
            popCostRisk wStar μx κc U (condMeanPredictor κc)) := by
  have : ∀ x, IsProbabilityMeasure (κc x) := fun x ↦ (hFisher x).isProb
  rw [reweightedTruncatedPopCostPlusRisk_eq_popCostPlusRisk S h wStar μx κc κa U
      (condMeanPredictor κc) hU_meas h_acc_meas h_acc_pos hZ_pos,
    reweightedTruncatedPopCostPlusRisk_eq_popCostPlusRisk S h wStar μx κc κa U f
      hU_meas h_acc_meas h_acc_pos hZ_pos,
    reweightedTruncatedPopCostRisk_eq_popCostRisk wStar μx κc κa U
      (condMeanPredictor κc) hU_meas h_acc_meas h_acc_pos hZ_pos,
    reweightedTruncatedPopCostRisk_eq_popCostRisk wStar μx κc κa U f
      hU_meas h_acc_meas h_acc_pos hZ_pos]
  exact fisher_consistency_population hFisher hwStar hmeas f
    hintPlus_mean hintPlus_f hintCost_mean hintCost_f

/-! ### Non-Vacuity: Concrete 2D Intended-Domain Witness -/

/-- On the closed unit ball $S = \overline{B}(0, 1) \subseteq \mathbb{R}^2$ with zero constraints,
the robust feasible set is compact, convex, and has nonempty interior, and for the unit cost vector
$\bar{\mathbf{c}} = e_0 \in \mathbb{R}^2$, the optimal solution set $W^*(\bar{\mathbf{c}},
\emptyset)$ is the singleton $\{-e_0\}$. -/
theorem exists_nontrivial_fisher_instance_fin2 :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let U₀ : Set (EuclideanSpace ℝ (Fin 2)) := ∅
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    IsCompact (robustFeasibleSet S h U₀) ∧ Convex ℝ (robustFeasibleSet S h U₀) ∧
      (interior (robustFeasibleSet S h U₀)).Nonempty ∧
      optimalSolutionSet S h e₀ U₀ = {-e₀} ∧
      (optimalSolutionSet S h e₀ U₀).Subsingleton := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hfeas : robustFeasibleSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ (0 : ℝ)) ∅ =
      Metric.closedBall 0 1 := robustFeasibleSet_empty _ _
  have hint : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)⟩
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by dsimp [e₀]; simp
  have he₀_norm_sq : ‖e₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he₀_inner]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀, he₀_norm_sq]
  have hneg_mem : -e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg, he₀_norm]
  have hopt_eq : optimalSolutionSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ (0 : ℝ)) e₀ ∅ = {-e₀} := by
    ext w; rw [mem_optimalSolutionSet_iff, hfeas, mem_singleton_iff]; constructor
    · rintro ⟨hw_ball, hw_min⟩
      have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_ball
      have hle : ⟪e₀, w⟫ ≤ -1 := by
        have h1 := hw_min (-e₀) hneg_mem
        have h2 : ⟪e₀, -e₀⟫ = -1 := by rw [inner_neg_right, he₀_inner]
        linarith
      have hdiff : ‖w - (-e₀)‖ ^ 2 = 0 := by
        have hexp : ‖w + e₀‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪e₀, w⟫ + 1 := by
          rw [norm_add_sq_real, real_inner_comm, he₀_norm_sq]
        have hnorm_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        have hnonneg : 0 ≤ ‖w + e₀‖ ^ 2 := sq_nonneg _
        rw [sub_neg_eq_add]; linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    · rintro rfl; refine ⟨hneg_mem, fun w' hw' ↦ ?_⟩
      have hw'_norm : ‖w'‖ ≤ 1 := mem_closedBall_zero_iff.mp hw'
      have hcs : ⟪-e₀, w'⟫ ≤ 1 := by
        calc
          ⟪-e₀, w'⟫ ≤ ‖-e₀‖ * ‖w'‖ := real_inner_le_norm (-e₀) w'
          _ = 1 * ‖w'‖ := by rw [norm_neg, he₀_norm]
          _ ≤ 1 := by linarith
      rw [inner_neg_left] at hcs
      have hself : ⟪e₀, -e₀⟫ = -1 := by rw [inner_neg_right, he₀_inner]
      linarith
  rw [hfeas, hopt_eq]
  exact ⟨isCompact_closedBall 0 1, convex_closedBall 0 1, hint, rfl, subsingleton_singleton⟩

end Papers.arxiv_2505_22881
