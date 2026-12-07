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

public import Papers.arxiv_2505_21639.OccupancyAndDuality

import PaperLib.Optimization.GameTheory.ZeroSum
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Inverse Optimization Viewpoint, Apprenticeship Learning Duality, and Regularized Formulations

This module formalizes the apprenticeship-learning formalism, inverse-optimization bridges, dual
apprenticeship-learning equivalence, prior-belief projection, regularized inverse optimization for
suboptimal experts, and the conic and box-simplex min-max reformulations of Mauricio Junca and
Esteban Leiva, *"Apprenticeship learning with prior beliefs using inverse optimization"*
(`arXiv:2505.21639v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.21639».IsApprenticePolicy.dotProduct_occupancyMeasure_le_add_lfdBetaStar`,
  `IsApprenticePolicy.expectedDiscountedCost_le_add_lfdBetaStar`, `exists_isApprenticePolicy`,
  `convex_convexHullCostClass`, `isCompact_convexHullCostClass`, `lfdBetaStar_eq_sSup_dualALObj`,
  `lfdBetaStar_eq_neg_sInf_ioALObj_zero`: performance bounds (`eq:lfd`), apprentice existence,
  convex-hull cost class properties, and strong minimax duality (`eq:dualAL`).
* `Papers.«arxiv-2505.21639».mdpInvFeasibleSet_eq_invFeasibleSet`,
  `isIRLIOOptimal_iff_isInvOptOptimal`, `mdpInvFeasibleSet_eq_fst_image_dualALArgmax`,
  `mdpInvFeasibleSet_occupancyMeasure_eq_fst_image_dualALArgmax`: general IO bridges (`eq:FOP`,
  `eq:INVOPT`, `eq:IO-IRL`) and dual AL maximizer projection (`theorem:IO-IRL`).
* `Papers.«arxiv-2505.21639».isIRLIOFeasible_occupancyMeasure_iff`,
  `exists_optimal_for_cA_not_isIRLIOProjOptimal`, `isIRLIOProjOptimal_occupancyMeasure_iff`,
  `existsUnique_isIRLIOProjOptimal`: optimal-expert feasibility, genuine-MDP counterexample,
  sharp projection characterization (`cor:optimalExpert`), and unique existence.
* `Papers.«arxiv-2505.21639».IsIOALOptimal.exists_isOptimalPolicy_and_value`,
  `exists_optimalPolicy_optValue_not_isIOALOptimal`, `isIOALOptimal_occupancyMeasure_iff`,
  `exists_isIOALOptimal`, `sSup_rlfdLagrangian_nonneg_eq_ioALObj`,
  `not_bddAbove_rlfdLagrangian_nonneg_of_not_isMdpDualFeasible`, `exists_isRLfDOptimalSolution`:
  suboptimal-expert forward theorem, counterexample, KKT characterization (`prop:suboptimalexpert`),
  conic Lagrangian, and box-simplex min-max saddle-point equivalence (`eq:newproblem`).

## Source correspondence

* `main.tex` lines 172–242: `eq:lfd`, $\mathcal{C}_{\mathrm{conv}}$, `eq:FOP`, `eq:INVOPT`,
  `eq:IO-IRL`, `eq:dualAL`, and Theorem 1 (`theorem:IO-IRL`).
* `main.tex` lines 243–370: `eq:IRL-IOproj`, Corollary 1 (`cor:optimalExpert`), `eq:IO-AL`,
  Proposition 3 (`prop:suboptimalexpert`), conic Lagrangian, and `eq:newproblem`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_21639

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

private lemma dotProduct_slack_nonneg {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} {γ : ℝ} {μ c : S × A → ℝ} {u : S → ℝ}
    (hμ : ∀ sa, 0 ≤ μ sa) (hu : IsMdpDualFeasible P γ c u) :
    0 ≤ μ ⬝ᵥ (c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u) :=
  Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hμ sa) (isMdpDualFeasible_iff.mp hu sa)

/-! ### Learning from demonstrations, convex-hull cost classes, and dual AL strong duality -/

section ApprenticeshipLearning

variable {S A : Type*}

private lemma bddAbove_dotProduct_image [Fintype S] [Fintype A] (v : S × A → ℝ)
    {C : Set (S × A → ℝ)} (hC_bdd : Bornology.IsBounded C) :
    BddAbove ((fun c : S × A → ℝ ↦ v ⬝ᵥ c) '' C) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : S × A → ℝ) |>.mp hC_bdd
  refine ⟨(∑ sa : S × A, |v sa|) * max R 0, ?_⟩; rintro _ ⟨c, hc, rfl⟩
  have hcR : ‖c‖ ≤ max R 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hc : ‖c‖ ≤ R).trans
      (le_max_left R 0)
  calc v ⬝ᵥ c ≤ ∑ sa : S × A, |v sa * c sa| :=
        (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ sa : S × A, |v sa| * max R 0 := Finset.sum_le_sum fun sa _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm c sa).trans hcR) (abs_nonneg _)
    _ = (∑ sa : S × A, |v sa|) * max R 0 := (Finset.sum_mul _ _ _).symm

/-- Any apprentice policy $\pi_A$ attains the min-max value $\beta^*$. -/
theorem IsApprenticePolicy.sSup_eq_lfdBetaStar [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ} {C : Set (S × A → ℝ)} {πE πA : Matrix S A ℝ}
    (hApp : IsApprenticePolicy P ν₀ γ C πE πA) :
    sSup ((fun c : S × A → ℝ ↦
      (occupancyMeasure P ν₀ γ πA - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C) =
      lfdBetaStar P ν₀ γ C πE := by
  rcases isApprenticePolicy_def P ν₀ γ C πE πA ▸ hApp with ⟨hπA, hle⟩
  have hleast : IsLeast ((fun π : Matrix S A ℝ ↦ sSup ((fun c : S × A → ℝ ↦
      (occupancyMeasure P ν₀ γ π - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C)) ''
      {π : Matrix S A ℝ | IsStochasticMatrix π}) _ :=
    ⟨⟨πA, hπA, rfl⟩, by rintro _ ⟨π, hπ, rfl⟩; exact hle π hπ⟩
  rw [lfdBetaStar_def, hleast.csInf_eq]

/-- Occupancy-measure performance guarantee
$\langle \mu_{\pi_A}, c_{\mathrm{true}} \rangle \le \langle \mu_{\pi_E}, c_{\mathrm{true}} \rangle +
\beta^*$ for every $c_{\mathrm{true}} \in \mathcal{C}$. -/
theorem IsApprenticePolicy.dotProduct_occupancyMeasure_le_add_lfdBetaStar [Fintype S]
    [DecidableEq S] [Fintype A] {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ} {C : Set (S × A → ℝ)}
    (hC_bdd : Bornology.IsBounded C) {πE πA : Matrix S A ℝ}
    (hApp : IsApprenticePolicy P ν₀ γ C πE πA) {cTrue : S × A → ℝ} (hc : cTrue ∈ C) :
    occupancyMeasure P ν₀ γ πA ⬝ᵥ cTrue ≤
      occupancyMeasure P ν₀ γ πE ⬝ᵥ cTrue + lfdBetaStar P ν₀ γ C πE := by
  have hle : (occupancyMeasure P ν₀ γ πA - occupancyMeasure P ν₀ γ πE) ⬝ᵥ cTrue ≤
      lfdBetaStar P ν₀ γ C πE :=
    hApp.sSup_eq_lfdBetaStar ▸ le_csSup (bddAbove_dotProduct_image _ hC_bdd) ⟨cTrue, hc, rfl⟩
  rw [sub_dotProduct] at hle; linarith

/-- Expected discounted cost performance guarantee
$\rho_{c_{\mathrm{true}}}(\pi_A) \le \rho_{c_{\mathrm{true}}}(\pi_E) + \beta^*$. -/
theorem IsApprenticePolicy.expectedDiscountedCost_le_add_lfdBetaStar [Fintype S] [DecidableEq S]
    [Fintype A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)} (hC_bdd : Bornology.IsBounded C)
    {πE πA : Matrix S A ℝ} (hπE : IsStochasticMatrix πE)
    (hApp : IsApprenticePolicy P ν₀ γ C πE πA) {cTrue : S × A → ℝ} (hc : cTrue ∈ C) :
    expectedDiscountedCost P ν₀ γ cTrue πA ≤
      expectedDiscountedCost P ν₀ γ cTrue πE + lfdBetaStar P ν₀ γ C πE := by
  rw [expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ cTrue
      (isApprenticePolicy_def P ν₀ γ C πE πA ▸ hApp).1,
    expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ cTrue hπE]
  exact hApp.dotProduct_occupancyMeasure_le_add_lfdBetaStar hC_bdd hc

/-- Unit-box specialization of
`IsApprenticePolicy.dotProduct_occupancyMeasure_le_add_lfdBetaStar`. -/
theorem IsApprenticePolicy.dotProduct_occupancyMeasure_le_add_lfdBetaStar_of_subset_closedBall
    [Fintype S] [DecidableEq S] [Fintype A] {P : S → A → S → ℝ} {ν₀ : S → ℝ} {γ : ℝ}
    {C : Set (S × A → ℝ)} (hC : C ⊆ Metric.closedBall 0 1) {πE πA : Matrix S A ℝ}
    (hApp : IsApprenticePolicy P ν₀ γ C πE πA) {cTrue : S × A → ℝ} (hc : cTrue ∈ C) :
    occupancyMeasure P ν₀ γ πA ⬝ᵥ cTrue ≤
      occupancyMeasure P ν₀ γ πE ⬝ᵥ cTrue + lfdBetaStar P ν₀ γ C πE :=
  hApp.dotProduct_occupancyMeasure_le_add_lfdBetaStar (Metric.isBounded_closedBall.subset hC) hc

/-- Unit-box specialization of `IsApprenticePolicy.expectedDiscountedCost_le_add_lfdBetaStar`. -/
theorem IsApprenticePolicy.expectedDiscountedCost_le_add_lfdBetaStar_of_subset_closedBall
    [Fintype S] [DecidableEq S] [Fintype A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)}
    (hC : C ⊆ Metric.closedBall 0 1) {πE πA : Matrix S A ℝ} (hπE : IsStochasticMatrix πE)
    (hApp : IsApprenticePolicy P ν₀ γ C πE πA) {cTrue : S × A → ℝ} (hc : cTrue ∈ C) :
    expectedDiscountedCost P ν₀ γ cTrue πA ≤
      expectedDiscountedCost P ν₀ γ cTrue πE + lfdBetaStar P ν₀ γ C πE :=
  hApp.expectedDiscountedCost_le_add_lfdBetaStar hP hγ₀ hγ₁
    (Metric.isBounded_closedBall.subset hC) hπE hc

/-- Nonpositivity $\beta^* \le 0$ whenever $\pi_E \in \Pi_0$ and $\mathcal{C}$ is nonempty and
bounded. -/
theorem lfdBetaStar_le_zero [Fintype S] [DecidableEq S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {C : Set (S × A → ℝ)} (hC_ne : C.Nonempty) (hC_bdd : Bornology.IsBounded C)
    {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE) :
    lfdBetaStar P ν₀ γ C πE ≤ 0 := by
  obtain ⟨c₀, hc₀⟩ := hC_ne
  have hbd : ∀ {μ : S × A → ℝ}, IsProbDist μ → |μ ⬝ᵥ c₀| ≤ ‖c₀‖ := fun {μ} hμ ↦
    calc |μ ⬝ᵥ c₀| ≤ ∑ sa : S × A, |μ sa * c₀ sa| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ sa : S × A, μ sa * ‖c₀‖ := Finset.sum_le_sum fun sa _ ↦ by
          rw [abs_mul, abs_of_nonneg (hμ.nonneg sa)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c₀ sa) (hμ.nonneg sa)
      _ = ‖c₀‖ := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  have hbdd_outer : BddBelow ((fun π : Matrix S A ℝ ↦ sSup ((fun c : S × A → ℝ ↦
      (occupancyMeasure P ν₀ γ π - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C)) ''
      {π : Matrix S A ℝ | IsStochasticMatrix π}) := by
    refine ⟨-(2 * ‖c₀‖), ?_⟩; rintro _ ⟨π, hπ, rfl⟩
    have hlow : -(2 * ‖c₀‖) ≤ (occupancyMeasure P ν₀ γ π - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c₀ := by
      rw [sub_dotProduct]
      linarith [neg_le_of_abs_le (hbd (isProbDist_occupancyMeasure hP hν₀ hγ₀ hγ₁ hπ)),
        le_of_abs_le (hbd (isProbDist_occupancyMeasure hP hν₀ hγ₀ hγ₁ hπE))]
    exact hlow.trans (le_csSup (bddAbove_dotProduct_image _ hC_bdd) ⟨c₀, hc₀, rfl⟩)
  have himg : ((fun c : S × A → ℝ ↦
      (occupancyMeasure P ν₀ γ πE - occupancyMeasure P ν₀ γ πE) ⬝ᵥ c) '' C) = {0} := by
    ext y; simp only [sub_self, zero_dotProduct, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨c₀, hc₀, hy.symm⟩⟩
  rw [lfdBetaStar_def]
  exact (csInf_le hbdd_outer ⟨πE, hπE, rfl⟩).trans_eq (by dsimp only; rw [himg, csSup_singleton])

private lemma continuous_sSup_dotProduct [Fintype S] [Fintype A] (μE : S × A → ℝ)
    {C : Set (S × A → ℝ)} (hC_ne : C.Nonempty) (hC_bdd : Bornology.IsBounded C) :
    Continuous (fun μ : S × A → ℝ ↦ sSup ((fun c : S × A → ℝ ↦ (μ - μE) ⬝ᵥ c) '' C)) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : S × A → ℝ) |>.mp hC_bdd
  set M : ℝ := (Fintype.card (S × A) : ℝ) * max R 0
  have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (le_max_right R 0)
  have hstep : ∀ μ₁ μ₂ : S × A → ℝ,
      sSup ((fun c : S × A → ℝ ↦ (μ₁ - μE) ⬝ᵥ c) '' C) -
        sSup ((fun c : S × A → ℝ ↦ (μ₂ - μE) ⬝ᵥ c) '' C) ≤ M * ‖μ₁ - μ₂‖ := fun μ₁ μ₂ ↦ by
    suffices sSup ((fun c : S × A → ℝ ↦ (μ₁ - μE) ⬝ᵥ c) '' C) ≤
        sSup ((fun c : S × A → ℝ ↦ (μ₂ - μE) ⬝ᵥ c) '' C) + M * ‖μ₁ - μ₂‖ by linarith
    refine csSup_le (hC_ne.image _) ?_; rintro _ ⟨c, hc, rfl⟩
    have hcR : ‖c‖ ≤ max R 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hc : ‖c‖ ≤ R).trans
        (le_max_left R 0)
    have hdiff : (μ₁ - μE) ⬝ᵥ c - (μ₂ - μE) ⬝ᵥ c ≤ M * ‖μ₁ - μ₂‖ := by
      rw [← sub_dotProduct, sub_sub_sub_cancel_right]
      calc (μ₁ - μ₂) ⬝ᵥ c ≤ ∑ sa : S × A, |(μ₁ - μ₂) sa * c sa| :=
            (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _sa : S × A, ‖μ₁ - μ₂‖ * max R 0 := Finset.sum_le_sum fun sa _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm (μ₁ - μ₂) sa)
              ((norm_le_pi_norm c sa).trans hcR) (abs_nonneg _) (norm_nonneg _)
        _ = M * ‖μ₁ - μ₂‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]; ring
    linarith [le_csSup (bddAbove_dotProduct_image (μ₂ - μE) hC_bdd) ⟨c, hc, rfl⟩]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun μ₁ μ₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM_nn, abs_le]
  have hrev := hstep μ₂ μ₁; rw [norm_sub_rev] at hrev; exact ⟨by linarith, hstep μ₁ μ₂⟩

/-- Existence of an apprentice policy $\pi_A \in \Pi_0$ for any nonempty bounded cost class
$\mathcal{C}$. -/
theorem exists_isApprenticePolicy [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)} (hC_ne : C.Nonempty)
    (hC_bdd : Bornology.IsBounded C) (πE : Matrix S A ℝ) :
    ∃ πA : Matrix S A ℝ, IsApprenticePolicy P ν₀ γ C πE πA := by
  obtain ⟨μA, hμA, hmin⟩ := (isCompact_occupancyPolyhedron hP hν₀ hγ₁).exists_isMinOn
    (nonempty_occupancyPolyhedron hP hν₀ hγ₀ hγ₁)
    (continuous_sSup_dotProduct (occupancyMeasure P ν₀ γ πE) hC_ne hC_bdd).continuousOn
  refine ⟨inducedPolicy μA, (isApprenticePolicy_def P ν₀ γ C πE _).mpr
    ⟨isStochasticMatrix_inducedPolicy (mem_occupancyPolyhedron_iff.mp hμA).2, fun π hπ ↦ ?_⟩⟩
  rw [occupancyMeasure_inducedPolicy hP hγ₀ hγ₁ hμA]
  exact hmin (occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπ)

/-- Nonemptiness of `convexHullCostClass basis` for a nonempty finite index type $I$. -/
theorem nonempty_convexHullCostClass {I : Type*} [Fintype I] [Nonempty I]
    (basis : I → (S × A → ℝ)) : (convexHullCostClass basis).Nonempty := by
  rw [convexHullCostClass_def]
  refine ⟨∑ i : I, ((Fintype.card I : ℝ)⁻¹) • basis i,
    (fun _ : I ↦ (Fintype.card I : ℝ)⁻¹), ?_, rfl⟩
  rw [Set.mem_ofPred_eq, isProbDist_iff]
  exact ⟨fun _ ↦ by positivity, by simp [Finset.sum_const, Fintype.card_ne_zero]⟩

/-- Convexity of the convex-hull cost class $\mathcal{C}_{\mathrm{conv}}$. -/
theorem convex_convexHullCostClass {I : Type*} [Fintype I] (basis : I → (S × A → ℝ)) :
    Convex ℝ (convexHullCostClass basis) := by
  rw [convexHullCostClass_def]; rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
  refine ⟨a • w₁ + b • w₂, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, isProbDist_iff] at hw₁ hw₂ ⊢
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw₁.2, hw₂.2, mul_one, hab]
  · ext sa; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Compactness of the convex-hull cost class $\mathcal{C}_{\mathrm{conv}}$. -/
theorem isCompact_convexHullCostClass {I : Type*} [Fintype I] (basis : I → (S × A → ℝ)) :
    IsCompact (convexHullCostClass basis) := by
  rw [convexHullCostClass_def]; exact isCompact_setOf_isProbDist.image (by fun_prop)

/-- Containment $\mathcal{C}_{\mathrm{conv}} \subseteq \mathbb{B}_1^{|S||A|}$ whenever every basis
cost vector lies in $\mathbb{B}_1^{|S||A|}$. -/
theorem convexHullCostClass_subset_closedBall_one [Fintype S] [Fintype A] {I : Type*} [Fintype I]
    {basis : I → (S × A → ℝ)} (hbasis : ∀ i, basis i ∈ Metric.closedBall 0 1) :
    convexHullCostClass basis ⊆ Metric.closedBall 0 1 := by
  rw [convexHullCostClass_def]; rintro _ ⟨w, hw, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖∑ i : I, w i • basis i‖ ≤ ∑ i : I, ‖w i • basis i‖ := norm_sum_le _ _
    _ = ∑ i : I, w i * ‖basis i‖ := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw.nonneg i)]
    _ ≤ ∑ i : I, w i * 1 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hbasis i) (hw.nonneg i)
    _ = 1 := by simp [hw.sum_eq_one]

/-- Strong minimax duality between the apprenticeship-learning value $\beta^*$ and the dual
apprenticeship-learning supremum over `dualALFeasibleSet P γ C`. -/
theorem lfdBetaStar_eq_sSup_dualALObj [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {πE : Matrix S A ℝ}
    (hπE : IsStochasticMatrix πE) :
    lfdBetaStar P ν₀ γ C πE =
      sSup (dualALObj P γ (occupancyMeasure P ν₀ γ πE) '' dualALFeasibleSet P γ C) := by
  set μE := occupancyMeasure P ν₀ γ πE
  have hμE := occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE
  let f : (S × A → ℝ) → (S × A → ℝ) → ℝ := fun μ c ↦ (μ - μE) ⬝ᵥ c
  have hlfd : lfdBetaStar P ν₀ γ C πE =
      GameTheory.minimaxValue (occupancyPolyhedron P ν₀ γ) C f := by
    rw [lfdBetaStar_def, GameTheory.minimaxValue_def,
      occupancyPolyhedron_eq_image_occupancyMeasure hP hν₀ hγ₀ hγ₁, Set.image_image]
  have hcont : ContinuousOn (Function.uncurry f) (occupancyPolyhedron P ν₀ γ ×ˢ C) := by
    have hc : Continuous fun p : (S × A → ℝ) × (S × A → ℝ) ↦ ∑ sa, (p.1 sa - μE sa) * p.2 sa := by
      fun_prop
    exact hc.continuousOn
  have hqconv : ∀ c ∈ C, QuasiconvexOn ℝ (occupancyPolyhedron P ν₀ γ) (fun μ ↦ f μ c) := fun _ _ ↦
    ConvexOn.quasiconvexOn ⟨convex_occupancyPolyhedron P ν₀ γ, fun μ₁ _ μ₂ _ a b _ _ hab ↦ by
      have hb' : b = 1 - a := by linarith
      subst hb'
      have hlin : a • μ₁ + (1 - a) • μ₂ - μE = a • (μ₁ - μE) + (1 - a) • (μ₂ - μE) := by
        ext sa; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [f, hlin, add_dotProduct, smul_dotProduct, smul_eq_mul, le_refl]⟩
  have hqconc : ∀ μ ∈ occupancyPolyhedron P ν₀ γ, QuasiconcaveOn ℝ C (fun c ↦ f μ c) := fun _ _ ↦
    ConcaveOn.quasiconcaveOn ⟨hC_conv, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [f, dotProduct_add, dotProduct_smul, smul_eq_mul, le_refl]⟩
  rw [hlfd, (GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn
    (nonempty_occupancyPolyhedron hP hν₀ hγ₀ hγ₁) (isCompact_occupancyPolyhedron hP hν₀ hγ₁)
    hC_ne hC_comp hcont hqconv hqconc).symm, GameTheory.maximinValue_def]
  have dinner : ∀ c : S × A → ℝ, sInf ((fun μ ↦ f μ c) '' occupancyPolyhedron P ν₀ γ) =
      dualALObj P γ μE (c, optNormValueFun P γ c) := fun c ↦ by
    obtain ⟨μStar, hprim, hcost⟩ := exists_isMdpPrimalOptimal hP hν₀ hγ₀ hγ₁ c
    rw [optExpectedDiscountedCost_eq_dotProduct_optNormValueFun hP hν₀ hγ₀ hγ₁ c] at hcost
    rw [dualALObj_apply, dotProduct_sub, dotProduct_transpose_mdpNormFlowMatrix_mulVec hμE]
    refine IsLeast.csInf_eq ⟨⟨μStar, (isMdpPrimalOptimal_iff.mp hprim).2.1,
      by simp [f, sub_dotProduct, hcost]⟩, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩; simp only [f, sub_dotProduct]
    linarith [mdp_weak_duality hμ (isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c)]
  have hle_zero : ∀ c u, IsMdpDualFeasible P γ c u → dualALObj P γ μE (c, u) ≤ 0 := fun c u hu ↦ by
    have hnn := dotProduct_slack_nonneg (mem_occupancyPolyhedron_iff.mp hμE).2 hu
    rw [dualALObj_apply, dotProduct_sub]; rw [dotProduct_sub] at hnn; linarith
  have ⟨c₀, hc₀⟩ := hC_ne
  have hfeas_ne : (dualALObj P γ μE '' dualALFeasibleSet P γ C).Nonempty :=
    ⟨_, (c₀, optNormValueFun P γ c₀),
      mem_dualALFeasibleSet_iff.mpr ⟨hc₀, isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c₀⟩, rfl⟩
  have hfeas_bdd : BddAbove (dualALObj P γ μE '' dualALFeasibleSet P γ C) :=
    ⟨0, by rintro _ ⟨⟨c, u⟩, hm, rfl⟩; exact hle_zero c u (mem_dualALFeasibleSet_iff.mp hm).2⟩
  have hC_bdd : BddAbove ((fun c ↦ sInf ((fun μ ↦ f μ c) '' occupancyPolyhedron P ν₀ γ)) '' C) :=
    ⟨0, by rintro _ ⟨c, _, rfl⟩; dsimp only; rw [dinner c]
           exact hle_zero c _ (isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c)⟩
  refine le_antisymm (csSup_le (hC_ne.image _) ?_) (csSup_le hfeas_ne ?_)
  · rintro _ ⟨c, hc, rfl⟩; dsimp only; rw [dinner c]
    exact le_csSup hfeas_bdd ⟨(c, optNormValueFun P γ c),
      mem_dualALFeasibleSet_iff.mpr ⟨hc, isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c⟩, rfl⟩
  · rintro _ ⟨⟨c, u⟩, hmem, rfl⟩
    rcases mem_dualALFeasibleSet_iff.mp hmem with ⟨hc, hu⟩
    refine (?_ : dualALObj P γ μE (c, u) ≤
      sInf ((fun μ ↦ f μ c) '' occupancyPolyhedron P ν₀ γ)).trans (le_csSup hC_bdd ⟨c, hc, rfl⟩)
    rw [dinner c, dualALObj_apply, dualALObj_apply, dotProduct_sub, dotProduct_sub,
      dotProduct_transpose_mdpNormFlowMatrix_mulVec hμE,
      dotProduct_transpose_mdpNormFlowMatrix_mulVec hμE]
    have hν : ν₀ ⬝ᵥ u ≤ ν₀ ⬝ᵥ optNormValueFun P γ c := Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hu.le_optNormValueFun hP hγ₀ hγ₁ s) (hν₀.nonneg s)
    linarith

/-- Specialization of `lfdBetaStar_eq_sSup_dualALObj` to $\mathcal{C}_{\mathrm{conv}}$. -/
theorem lfdBetaStar_convexHullCostClass_eq_sSup_dualALObj [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] {I : Type*} [Fintype I] [Nonempty I] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (basis : I → (S × A → ℝ)) {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE) :
    lfdBetaStar P ν₀ γ (convexHullCostClass basis) πE =
      sSup (dualALObj P γ (occupancyMeasure P ν₀ γ πE) ''
        dualALFeasibleSet P γ (convexHullCostClass basis)) :=
  lfdBetaStar_eq_sSup_dualALObj hP hν₀ hγ₀ hγ₁ (nonempty_convexHullCostClass basis)
    (isCompact_convexHullCostClass basis) (convex_convexHullCostClass basis) hπE

/-- Unregularized ($\alpha = 0$) `ioALObj` infimum over `dualALFeasibleSet` equals $-\beta^*$. -/
theorem lfdBetaStar_eq_neg_sInf_ioALObj_zero [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (cHat : S × A → ℝ) {πE : Matrix S A ℝ}
    (hπE : IsStochasticMatrix πE) :
    lfdBetaStar P ν₀ γ C πE =
      -sInf ((fun cu ↦ ioALObj P γ 0 cHat (occupancyMeasure P ν₀ γ πE) cu.1 cu.2) ''
        dualALFeasibleSet P γ C) := by
  set μE := occupancyMeasure P ν₀ γ πE; set D := dualALFeasibleSet P γ C
  rw [lfdBetaStar_eq_sSup_dualALObj hP hν₀ hγ₀ hγ₁ hC_ne hC_comp hC_conv hπE]
  obtain ⟨c₀, hc₀⟩ := hC_ne
  have hD₀ : (c₀, optNormValueFun P γ c₀) ∈ D :=
    mem_dualALFeasibleSet_iff.mpr ⟨hc₀, isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c₀⟩
  have hμE := occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE
  have hneg : ∀ cu : (S × A → ℝ) × (S → ℝ),
      ioALObj P γ 0 cHat μE cu.1 cu.2 = -dualALObj P γ μE cu := fun ⟨c, u⟩ ↦ by
    simp only [ioALObj_def, zero_mul, zero_add, dualALObj_apply, dotProduct_sub]; ring
  have hdual_le : ∀ cu ∈ D, dualALObj P γ μE cu ≤ 0 := fun ⟨c, u⟩ hm ↦ by
    have hnn := dotProduct_slack_nonneg (mem_occupancyPolyhedron_iff.mp hμE).2
      (mem_dualALFeasibleSet_iff.mp hm).2
    rw [dualALObj_apply, dotProduct_sub]; rw [dotProduct_sub] at hnn; linarith
  have hA_bdd : BddAbove (dualALObj P γ μE '' D) :=
    ⟨0, by rintro _ ⟨cu, hcu, rfl⟩; exact hdual_le cu hcu⟩
  have hB_bdd : BddBelow ((fun cu ↦ ioALObj P γ 0 cHat μE cu.1 cu.2) '' D) :=
    ⟨0, by rintro _ ⟨cu, hcu, rfl⟩; dsimp only; rw [hneg cu]; linarith [hdual_le cu hcu]⟩
  refine le_antisymm (csSup_le ⟨_, _, hD₀, rfl⟩ ?_) ?_
  · rintro _ ⟨cu, hcu, rfl⟩
    have hle := csInf_le hB_bdd ⟨cu, hcu, rfl⟩; dsimp only at hle; rw [hneg cu] at hle; linarith
  · suffices -sSup (dualALObj P γ μE '' D) ≤
        sInf ((fun cu ↦ ioALObj P γ 0 cHat μE cu.1 cu.2) '' D) by linarith
    refine le_csInf ⟨_, _, hD₀, rfl⟩ fun _ ⟨cu, hcu, hEq⟩ ↦ ?_
    subst hEq; dsimp only; rw [hneg cu]; linarith [le_csSup hA_bdd ⟨cu, hcu, rfl⟩]

end ApprenticeshipLearning

/-! ### General inverse optimization to MDP IRL-IO and dual AL representation -/

section InverseOptAndDualAL

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Equivalence between `mdpInvFeasibleSet P γ C μE` and `invFeasibleSet` instantiated on the
occupancy polyhedron $\mathcal{F}$ with linear cost pairing $\langle \mu, c \rangle$. -/
theorem mdpInvFeasibleSet_eq_invFeasibleSet [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (C : Set (S × A → ℝ)) {μE : S × A → ℝ}
    (hμE : μE ∈ occupancyPolyhedron P ν₀ γ) :
    mdpInvFeasibleSet P γ C μE =
      invFeasibleSet C (fun _ ↦ occupancyPolyhedron P ν₀ γ) (fun μ c ↦ μ ⬝ᵥ c) μE := by
  ext c; rw [mem_mdpInvFeasibleSet_iff, mem_invFeasibleSet_iff, mem_fopOptSet_iff,
    ← isMdpPrimalOptimal_iff_exists_dual_compSlack hP hν₀ hγ₀ hγ₁ c hμE,
    isMdpPrimalOptimal_iff_mem_occupancyPolyhedron hP hν₀ hγ₁]

/-- Specialization of `mdpInvFeasibleSet_eq_invFeasibleSet` to $\mu_{\pi_E}$. -/
theorem mdpInvFeasibleSet_occupancyMeasure_eq_invFeasibleSet [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (C : Set (S × A → ℝ)) {πE : Matrix S A ℝ}
    (hπE : IsStochasticMatrix πE) :
    mdpInvFeasibleSet P γ C (occupancyMeasure P ν₀ γ πE) =
      invFeasibleSet C (fun _ ↦ occupancyPolyhedron P ν₀ γ) (fun μ c ↦ μ ⬝ᵥ c)
        (occupancyMeasure P ν₀ γ πE) :=
  mdpInvFeasibleSet_eq_invFeasibleSet hP hν₀ hγ₀ hγ₁ C
    (occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE)

/-- Convexity of $\Theta^{\mathrm{inv}}(\mu_E)$ whenever $\mathcal{C}$ is convex and
$\mu_E \in \mathcal{F}$. -/
theorem convex_mdpInvFeasibleSet [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {C : Set (S × A → ℝ)} (hC : Convex ℝ C) {μE : S × A → ℝ}
    (hμE : μE ∈ occupancyPolyhedron P ν₀ γ) :
    Convex ℝ (mdpInvFeasibleSet P γ C μE) := by
  rw [mdpInvFeasibleSet_eq_invFeasibleSet hP hν₀ hγ₀ hγ₁ C hμE]
  intro c₁ hc₁_mem c₂ hc₂_mem a b ha hb hab
  rw [mem_invFeasibleSet_iff, mem_fopOptSet_iff] at hc₁_mem hc₂_mem ⊢
  refine ⟨hC hc₁_mem.1 hc₂_mem.1 ha hb hab, hμE, fun μ' hμ' ↦ ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc₁_mem.2.2 μ' hμ') ha)
    (mul_le_mul_of_nonneg_left (hc₂_mem.2.2 μ' hμ') hb)

/-- Closedness of $\Theta^{\mathrm{inv}}(\mu_E)$ whenever $\mathcal{C}$ is closed and
$\mu_E \in \mathcal{F}$. -/
theorem isClosed_mdpInvFeasibleSet [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {C : Set (S × A → ℝ)} (hC : IsClosed C) {μE : S × A → ℝ}
    (hμE : μE ∈ occupancyPolyhedron P ν₀ γ) :
    IsClosed (mdpInvFeasibleSet P γ C μE) := by
  rw [mdpInvFeasibleSet_eq_invFeasibleSet hP hν₀ hγ₀ hγ₁ C hμE]
  have heq : invFeasibleSet C (fun _ ↦ occupancyPolyhedron P ν₀ γ) (fun μ c ↦ μ ⬝ᵥ c) μE =
      C ∩ ⋂ μ' ∈ occupancyPolyhedron P ν₀ γ, {c : S × A → ℝ | μE ⬝ᵥ c ≤ μ' ⬝ᵥ c} := by
    ext c; simp [mem_invFeasibleSet_iff, mem_fopOptSet_iff, hμE]
  rw [heq]; refine hC.inter (isClosed_biInter fun μ' _ ↦ isClosed_le ?_ ?_)
  · change Continuous fun c : S × A → ℝ ↦ ∑ sa, μE sa * c sa; fun_prop
  · change Continuous fun c : S × A → ℝ ↦ ∑ sa, μ' sa * c sa; fun_prop

/-- Equivalence between MDP inverse reinforcement learning `IsIRLIOOptimal` and general inverse
optimization `IsInvOptOptimal`. -/
theorem isIRLIOOptimal_iff_isInvOptOptimal [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (C : Set (S × A → ℝ)) {μE : S × A → ℝ}
    (hμE : μE ∈ occupancyPolyhedron P ν₀ γ) (F : (S × A → ℝ) → ℝ) (c : S × A → ℝ) :
    (∃ u : S → ℝ, IsIRLIOOptimal P γ C μE F c u) ↔
      IsInvOptOptimal C (fun _ ↦ occupancyPolyhedron P ν₀ γ) (fun μ c' ↦ μ ⬝ᵥ c') F μE c := by
  rw [isInvOptOptimal_def, ← mdpInvFeasibleSet_eq_invFeasibleSet hP hν₀ hγ₀ hγ₁ C hμE]
  simp only [isIRLIOOptimal_def, isIRLIOFeasible_iff, mem_mdpInvFeasibleSet_iff]
  exact ⟨fun ⟨u, ⟨hc, hu, hcs⟩, hmin⟩ ↦
      ⟨⟨hc, u, hu, hcs⟩, fun c' ⟨hc', u', hu', hcs'⟩ ↦ hmin c' u' ⟨hc', hu', hcs'⟩⟩,
    fun ⟨⟨hc, u, hu, hcs⟩, hmin⟩ ↦
      ⟨u, ⟨hc, hu, hcs⟩, fun c' u' ⟨hc', hu', hcs'⟩ ↦ hmin c' ⟨hc', u', hu', hcs'⟩⟩⟩

/-- Joint characterization of $(c, u)$ solving `IsIRLIOOptimal` under $\nu_0 > 0$: $c$ solves
`IsInvOptOptimal` and $u = V^*_c$. -/
theorem isIRLIOOptimal_iff_isInvOptOptimal_and_eq_optNormValueFun [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    (hν₀_pos : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (C : Set (S × A → ℝ))
    {μE : S × A → ℝ} (hμE : μE ∈ occupancyPolyhedron P ν₀ γ) (F : (S × A → ℝ) → ℝ)
    (c : S × A → ℝ) (u : S → ℝ) :
    IsIRLIOOptimal P γ C μE F c u ↔
      IsInvOptOptimal C (fun _ ↦ occupancyPolyhedron P ν₀ γ) (fun μ c' ↦ μ ⬝ᵥ c') F μE c ∧
        u = optNormValueFun P γ c := by
  rw [← isIRLIOOptimal_iff_isInvOptOptimal hP hν₀ hγ₀ hγ₁ C hμE F c]
  refine ⟨fun hopt ↦ ?_, ?_⟩
  · rcases isIRLIOFeasible_iff.mp (isIRLIOOptimal_def P γ C μE F c u ▸ hopt).1 with ⟨_, hu, hcs⟩
    exact ⟨⟨u, hopt⟩,
      eq_optNormValueFun_of_isMdpDualFeasible_of_compSlack hP hν₀_pos hγ₀ hγ₁ hμE hu hcs⟩
  · rintro ⟨⟨u₀, hopt₀⟩, rfl⟩
    rcases isIRLIOFeasible_iff.mp (isIRLIOOptimal_def P γ C μE F c u₀ ▸ hopt₀).1 with
      ⟨_, hu₀, hcs₀⟩
    rwa [← eq_optNormValueFun_of_isMdpDualFeasible_of_compSlack hP hν₀_pos hγ₀ hγ₁ hμE hu₀ hcs₀]

/-- Dual apprenticeship-learning representation of the inverse-feasible set: if $\mu_E$ is primal
optimal for $c \in \mathcal{C}$, then `mdpInvFeasibleSet P γ C μE` equals the first-coordinate
projection of `dualALArgmax P γ C μE`. -/
theorem mdpInvFeasibleSet_eq_fst_image_dualALArgmax [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {C : Set (S × A → ℝ)} {c : S × A → ℝ} (hc : c ∈ C) {μE : S × A → ℝ}
    (hopt : IsMdpPrimalOptimal P ν₀ γ c μE) :
    mdpInvFeasibleSet P γ C μE = Prod.fst '' dualALArgmax P γ C μE := by
  have hμE := (isMdpPrimalOptimal_iff.mp hopt).2.1
  obtain ⟨u₀, hu₀, hcs₀⟩ :=
    (isMdpPrimalOptimal_iff_exists_dual_compSlack hP hν₀ hγ₀ hγ₁ c hμE).mp hopt
  have hcu₀_feas : (c, u₀) ∈ dualALFeasibleSet P γ C := mem_dualALFeasibleSet_iff.mpr ⟨hc, hu₀⟩
  have hcu₀_zero : dualALObj P γ μE (c, u₀) = 0 := by
    rw [dualALObj_apply, dotProduct_sub]; rw [dotProduct_sub] at hcs₀; linarith
  have hle_zero : ∀ cu' ∈ dualALFeasibleSet P γ C, dualALObj P γ μE cu' ≤ 0 :=
    fun ⟨c', u'⟩ hmem ↦ by
      have hnn := dotProduct_slack_nonneg (mem_occupancyPolyhedron_iff.mp hμE).2
        (mem_dualALFeasibleSet_iff.mp hmem).2
      rw [dualALObj_apply, dotProduct_sub]; rw [dotProduct_sub] at hnn; linarith
  ext c'; rw [mem_mdpInvFeasibleSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hc', u', hu', hcs'⟩
    refine ⟨(c', u'), mem_dualALArgmax_iff.mpr ⟨mem_dualALFeasibleSet_iff.mpr ⟨hc', hu'⟩,
      fun cu'' hcu'' ↦ ?_⟩, rfl⟩
    have hzero' : dualALObj P γ μE (c', u') = 0 := by
      rw [dualALObj_apply, dotProduct_sub]; rw [dotProduct_sub] at hcs'; linarith
    exact (hle_zero cu'' hcu'').trans_eq hzero'.symm
  · rintro ⟨⟨c₁, u'⟩, hmax, rfl⟩
    rcases mem_dualALArgmax_iff.mp hmax with ⟨hfeas₁, hge⟩
    rcases mem_dualALFeasibleSet_iff.mp hfeas₁ with ⟨hc₁, hu'⟩
    have hzero' : dualALObj P γ μE (c₁, u') = 0 :=
      le_antisymm (hle_zero (c₁, u') hfeas₁) (hcu₀_zero ▸ hge (c, u₀) hcu₀_feas)
    rw [dualALObj_apply, dotProduct_sub] at hzero'
    exact ⟨hc₁, u', hu', by rw [dotProduct_sub]; linarith⟩

/-- Policy-occupancy specialization of `mdpInvFeasibleSet_eq_fst_image_dualALArgmax`. -/
theorem mdpInvFeasibleSet_occupancyMeasure_eq_fst_image_dualALArgmax [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)} {c : S × A → ℝ} (hc : c ∈ C)
    {πE : Matrix S A ℝ} (hopt : IsOptimalPolicy P ν₀ γ c πE) :
    mdpInvFeasibleSet P γ C (occupancyMeasure P ν₀ γ πE) =
      Prod.fst '' dualALArgmax P γ C (occupancyMeasure P ν₀ γ πE) :=
  mdpInvFeasibleSet_eq_fst_image_dualALArgmax hP hν₀ hγ₀ hγ₁ hc
    (((isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ c πE).mp hopt).2)

end InverseOptAndDualAL

/-! ### Prior-belief projection, optimal-expert characterization, and counterexample -/

section PriorBeliefProjection

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Feasibility characterization for inverse reinforcement learning under $\nu_0 > 0$:
$(c_A, u_A)$ is feasible for $\mu_{\pi_E}$ if and only if $c_A \in \mathcal{C}$, $\pi_E$ is optimal
for $c_A$, and $u_A = V^*_{c_A}$. -/
theorem isIRLIOFeasible_occupancyMeasure_iff [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    (hν₀_pos : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)}
    {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE) {cA : S × A → ℝ} {uA : S → ℝ} :
    IsIRLIOFeasible P γ C (occupancyMeasure P ν₀ γ πE) cA uA ↔
      cA ∈ C ∧ IsOptimalPolicy P ν₀ γ cA πE ∧ uA = optNormValueFun P γ cA := by
  have hμE := occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE
  rw [isIRLIOFeasible_iff, isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁,
    isMdpPrimalOptimal_occupancyMeasure_iff hP hν₀ hγ₀ hγ₁ cA hπE]
  refine ⟨fun ⟨hcA, huA, hcs⟩ ↦ ⟨hcA, ⟨hπE, uA, huA, hcs⟩,
      eq_optNormValueFun_of_isMdpDualFeasible_of_compSlack hP hν₀_pos hγ₀ hγ₁ hμE huA hcs⟩, ?_⟩
  rintro ⟨hcA, ⟨_, u, hu, hcs⟩, rfl⟩
  have hu_eq := eq_optNormValueFun_of_isMdpDualFeasible_of_compSlack hP hν₀_pos hγ₀ hγ₁ hμE hu hcs
  exact ⟨hcA, hu_eq ▸ hu, hu_eq ▸ hcs⟩

/-- Infeasibility of `IsIRLIOFeasible` when $\pi_E$ is suboptimal for every $c \in \mathcal{C}$. -/
theorem not_isIRLIOFeasible_of_forall_not_isOptimalPolicy [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {C : Set (S × A → ℝ)} {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE)
    (hsub : ∀ c ∈ C, ¬ IsOptimalPolicy P ν₀ γ c πE) (cA : S × A → ℝ) (uA : S → ℝ) :
    ¬ IsIRLIOFeasible P γ C (occupancyMeasure P ν₀ γ πE) cA uA := by
  intro hfeas; rcases isIRLIOFeasible_iff.mp hfeas with ⟨hcA, huA, hcs⟩
  exact hsub cA hcA ((isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁
    cA πE).mpr ⟨hπE, (isMdpPrimalOptimal_occupancyMeasure_iff hP hν₀ hγ₀ hγ₁ cA hπE).mpr
      ⟨uA, huA, hcs⟩⟩)

/-- Sharp characterization of optimal solutions $(c_A, u_A)$ to prior-belief projection
`IsIRLIOProjOptimal`: $(c_A, u_A)$ is optimal if and only if $c_A$ is the Euclidean projection of
$\hat{c}$ onto $\Theta^{\mathrm{inv}}(\mu_{\pi_E})$, $\pi_E$ is optimal for $c_A$, and
$u_A = V^*_{c_A}$. -/
theorem isIRLIOProjOptimal_occupancyMeasure_iff [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    (hν₀_pos : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)}
    {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE) {cHat cA : S × A → ℝ} {uA : S → ℝ} :
    IsIRLIOProjOptimal P γ C (occupancyMeasure P ν₀ γ πE) cHat cA uA ↔
      cA ∈ mdpInvFeasibleSet P γ C (occupancyMeasure P ν₀ γ πE) ∧
        (∀ c' ∈ mdpInvFeasibleSet P γ C (occupancyMeasure P ν₀ γ πE),
          ‖WithLp.toLp 2 (cA - cHat)‖ ≤ ‖WithLp.toLp 2 (c' - cHat)‖) ∧
        IsOptimalPolicy P ν₀ γ cA πE ∧ uA = optNormValueFun P γ cA := by
  rw [isIRLIOProjOptimal_iff, isIRLIOFeasible_occupancyMeasure_iff hP hν₀ hν₀_pos hγ₀ hγ₁ hπE]
  constructor
  · rintro ⟨⟨hcA, hoptA, rfl⟩, hmin⟩
    rcases isIRLIOFeasible_iff.mp ((isIRLIOFeasible_occupancyMeasure_iff hP hν₀ hν₀_pos hγ₀ hγ₁
      hπE).mpr ⟨hcA, hoptA, rfl⟩) with ⟨_, huA, hcsA⟩
    refine ⟨mem_mdpInvFeasibleSet_iff.mpr ⟨hcA, optNormValueFun P γ cA, huA, hcsA⟩,
      fun c' hc' ↦ ?_, hoptA, rfl⟩
    rcases mem_mdpInvFeasibleSet_iff.mp hc' with ⟨hc'C, u', hu', hcs'⟩
    have hsq := hmin c' u' (isIRLIOFeasible_iff.mpr ⟨hc'C, hu', hcs'⟩)
    nlinarith [norm_nonneg (WithLp.toLp 2 (cA - cHat)), norm_nonneg (WithLp.toLp 2 (c' - cHat))]
  · rintro ⟨hcAK, hproj, hoptA, rfl⟩
    refine ⟨⟨(mem_mdpInvFeasibleSet_iff.mp hcAK).1, hoptA, rfl⟩, fun c' u' hfeas' ↦ ?_⟩
    rcases isIRLIOFeasible_iff.mp hfeas' with ⟨hc', hu', hcs'⟩
    have hle := hproj c' (mem_mdpInvFeasibleSet_iff.mpr ⟨hc', u', hu', hcs'⟩)
    nlinarith [norm_nonneg (WithLp.toLp 2 (cA - cHat)), norm_nonneg (WithLp.toLp 2 (c' - cHat))]

/-- Existence and uniqueness of the optimal pair $(c_A, u_A)$ solving `IsIRLIOProjOptimal`
whenever $\mathcal{C}$ is closed and convex, $\nu_0 > 0$, and $\pi_E$ is optimal for some
$c \in \mathcal{C}$. -/
theorem existsUnique_isIRLIOProjOptimal [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    (hν₀_pos : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {C : Set (S × A → ℝ)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {c : S × A → ℝ} (hc : c ∈ C)
    {πE : Matrix S A ℝ} (hoptE : IsOptimalPolicy P ν₀ γ c πE) (cHat : S × A → ℝ) :
    ∃! cu : (S × A → ℝ) × (S → ℝ),
      IsIRLIOProjOptimal P γ C (occupancyMeasure P ν₀ γ πE) cHat cu.1 cu.2 := by
  set μE := occupancyMeasure P ν₀ γ πE; set K := mdpInvFeasibleSet P γ C μE
  have hπE := (isOptimalPolicy_iff.mp hoptE).1
  have hμE := occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE
  have hcK : c ∈ K := by
    obtain ⟨u, hu, hcs⟩ := (isMdpPrimalOptimal_occupancyMeasure_iff hP hν₀ hγ₀ hγ₁ c hπE).mp
      (((isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ c πE).mp hoptE).2)
    exact mem_mdpInvFeasibleSet_iff.mpr ⟨hc, u, hu, hcs⟩
  have hK_closed := isClosed_mdpInvFeasibleSet hP hν₀ hγ₀ hγ₁ hC_closed hμE
  have hK_conv := convex_mdpInvFeasibleSet hP hν₀ hγ₀ hγ₁ hC_conv hμE
  set K₂ : Set (EuclideanSpace ℝ (S × A)) := WithLp.ofLp ⁻¹' K
  obtain ⟨v, hvK₂, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex ⟨WithLp.toLp 2 c, hcK⟩
    (hK_closed.preimage (@PiLp.continuous_ofLp 2 (S × A) _ _)).isComplete
    (fun x hx y hy a b ha hb hab ↦ hK_conv hx hy ha hb hab) (WithLp.toLp 2 cHat)
  set cA : S × A → ℝ := WithLp.ofLp v
  have hcA_proj : ∀ c' ∈ K, ‖WithLp.toLp 2 (cA - cHat)‖ ≤ ‖WithLp.toLp 2 (c' - cHat)‖ := by
    intro c' hc'
    have hb : BddBelow (Set.range fun w : K₂ ↦ ‖WithLp.toLp 2 cHat - (w : EuclideanSpace ℝ _)‖) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    have h1 : ‖WithLp.toLp 2 (cA - cHat)‖ = ‖WithLp.toLp 2 cHat - v‖ := by
      rw [← norm_sub_rev]; rfl
    have h2 : ‖WithLp.toLp 2 (c' - cHat)‖ = ‖WithLp.toLp 2 cHat - WithLp.toLp 2 c'‖ := by
      rw [← norm_sub_rev]; rfl
    rw [h1, h2]; exact hv_min.trans_le (ciInf_le hb ⟨WithLp.toLp 2 c', hc'⟩)
  have hcA_optE : IsOptimalPolicy P ν₀ γ cA πE := by
    rcases mem_mdpInvFeasibleSet_iff.mp hvK₂ with ⟨_, u, hu, hcs⟩
    exact (isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ cA πE).mpr
      ⟨hπE, (isMdpPrimalOptimal_occupancyMeasure_iff hP hν₀ hγ₀ hγ₁ cA hπE).mpr ⟨u, hu, hcs⟩⟩
  refine ⟨(cA, optNormValueFun P γ cA),
    (isIRLIOProjOptimal_occupancyMeasure_iff hP hν₀ hν₀_pos hγ₀ hγ₁ hπE).mpr
      ⟨hvK₂, hcA_proj, hcA_optE, rfl⟩, ?_⟩
  rintro ⟨c₁, u₁⟩ h₁; dsimp only at h₁
  rcases (isIRLIOProjOptimal_occupancyMeasure_iff hP hν₀ hν₀_pos hγ₀ hγ₁ hπE).mp h₁ with
    ⟨hc₁K, hc₁_proj, _, rfl⟩
  have hnorm_eq : ‖WithLp.toLp 2 (c₁ - cHat)‖ = ‖WithLp.toLp 2 (cA - cHat)‖ :=
    le_antisymm (hc₁_proj cA hvK₂) (hcA_proj c₁ hc₁K)
  have hmK : (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • cA ∈ K :=
    hK_conv hc₁K hvK₂ (by norm_num) (by norm_num) (by norm_num)
  have hm_ge := hcA_proj _ hmK
  have hm_sq : ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (((1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • cA) - cHat)‖ ^ 2 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (cA - cHat)),
      norm_nonneg (WithLp.toLp 2 (((1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • cA) - cHat))]
  have hsq₁ : ∑ sa : S × A, (c₁ sa - cHat sa) ^ 2 = ∑ sa : S × A, (cA sa - cHat sa) ^ 2 := by
    have hsq := congrArg (· ^ 2) hnorm_eq
    rwa [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  have hpara : ∑ sa : S × A, ((((1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • cA) - cHat) sa) ^ 2 =
      (1 / 2 : ℝ) * (∑ sa : S × A, (c₁ sa - cHat sa) ^ 2) +
        (1 / 2 : ℝ) * (∑ sa : S × A, (cA sa - cHat sa) ^ 2) -
        (1 / 4 : ℝ) * (∑ sa : S × A, (c₁ sa - cA sa) ^ 2) := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun sa _ ↦ by ring
  have hm_sq' : ∑ sa : S × A, (cA sa - cHat sa) ^ 2 ≤
      ∑ sa : S × A, ((((1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • cA) - cHat) sa) ^ 2 := by
    simpa only [EuclideanSpace.real_norm_sq_eq, Pi.sub_apply] using hm_sq
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun sa _ ↦ sq_nonneg (c₁ sa - cA sa))).mp
    (le_antisymm (by linarith [hpara]) (Finset.sum_nonneg fun sa _ ↦ sq_nonneg (c₁ sa - cA sa)))
  have hc_eq : c₁ = cA := funext fun sa ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hall sa (Finset.mem_univ sa)))
  subst hc_eq; rfl

end PriorBeliefProjection

/-! ### Counterexamples on a concrete non-degenerate two-state, two-action MDP -/

section BoolMDPCounterexamples

private def boolTransKernel (s a s' : Bool) : ℝ :=
  if a then (if s' = !s then 1 else 0) else (if s' = s then 1 else 0)
private def boolUnifDist : Bool → ℝ := fun _ ↦ 1 / 2
private def boolStayPolicy : Matrix Bool Bool ℝ := Matrix.of fun _ a ↦ if a then 0 else 1
private def boolActionCost : Bool × Bool → ℝ := fun sa ↦ if sa.2 then 1 else 0

private lemma isMDPTransitionKernel_boolTransKernel : IsMDPTransitionKernel boolTransKernel :=
  isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s s' ↦ by cases a <;> cases s <;> cases s' <;> norm_num [boolTransKernel],
      fun s ↦ by cases a <;> cases s <;> norm_num [boolTransKernel, Fintype.sum_bool]⟩

private lemma isProbDist_boolUnifDist : IsProbDist boolUnifDist :=
  isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [boolUnifDist],
    by norm_num [boolUnifDist, Fintype.sum_bool]⟩

private lemma boolUnifDist_pos (s : Bool) : 0 < boolUnifDist s := by norm_num [boolUnifDist]

private lemma isStochasticMatrix_boolStayPolicy : IsStochasticMatrix boolStayPolicy := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun s a ↦ by cases s <;> cases a <;> norm_num [boolStayPolicy],
    fun s ↦ by cases s <;> norm_num [boolStayPolicy, Fintype.sum_bool]⟩

private lemma boolActionCost_mem_closedBall :
    boolActionCost ∈ Metric.closedBall (0 : Bool × Bool → ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨s, a⟩ ↦ by
    cases s <;> cases a <;> norm_num [boolActionCost]

private lemma norm_sq_boolActionCost :
    ‖WithLp.toLp 2 (boolActionCost - (0 : Bool × Bool → ℝ))‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [boolActionCost]; norm_num

private lemma isOptimalPolicy_boolActionCost :
    IsOptimalPolicy boolTransKernel boolUnifDist (1 / 2) boolActionCost boolStayPolicy := by
  have hP := isMDPTransitionKernel_boolTransKernel; have hπE := isStochasticMatrix_boolStayPolicy
  have hγ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hu0 : IsMdpDualFeasible boolTransKernel (1 / 2) boolActionCost 0 := by
    rw [isMdpDualFeasible_iff]; rintro ⟨s, a⟩; rw [mulVec_zero, sub_zero]
    cases s <;> cases a <;> norm_num [boolActionCost]
  have hcs0 : occupancyMeasure boolTransKernel boolUnifDist (1 / 2) boolStayPolicy ⬝ᵥ
      (boolActionCost - (mdpNormFlowMatrix boolTransKernel (1 / 2))ᵀ *ᵥ (0 : Bool → ℝ)) = 0 := by
    rw [mulVec_zero, sub_zero, dotProduct]; refine Finset.sum_eq_zero fun ⟨s, a⟩ _ ↦ ?_
    rw [occupancyMeasure_eq_inv_mulVec_mul hP boolUnifDist hγ₀ hγ₁ hπE]
    cases s <;> cases a <;> simp [boolStayPolicy, boolActionCost]
  exact (isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP isProbDist_boolUnifDist hγ₀
    hγ₁ boolActionCost boolStayPolicy).mpr ⟨hπE,
      (isMdpPrimalOptimal_occupancyMeasure_iff hP isProbDist_boolUnifDist hγ₀ hγ₁
        boolActionCost hπE).mpr ⟨0, hu0, hcs0⟩⟩

/-- Concrete two-state, two-action MDP counterexample showing that $\pi_E$ being optimal for
$c_A \in \mathcal{C}$ with $u_A = V^*_{c_A}$ does not imply `IsIRLIOProjOptimal` without
projection optimality onto $\Theta^{\mathrm{inv}}(\mu_{\pi_E})$. -/
theorem exists_optimal_for_cA_not_isIRLIOProjOptimal :
    ∃ (P : Bool → Bool → Bool → ℝ) (ν₀ : Bool → ℝ) (γ : ℝ) (C : Set (Bool × Bool → ℝ))
      (c cHat cA : Bool × Bool → ℝ) (uA : Bool → ℝ) (πE : Matrix Bool Bool ℝ),
      IsMDPTransitionKernel P ∧ IsProbDist ν₀ ∧ (∀ s, 0 < ν₀ s) ∧ 0 < γ ∧ γ < 1 ∧
      C = Metric.closedBall 0 1 ∧ c ∈ C ∧ IsOptimalPolicy P ν₀ γ c πE ∧
      cHat ∈ C ∧ cA ∈ C ∧ IsOptimalPolicy P ν₀ γ cA πE ∧ uA = optNormValueFun P γ cA ∧
      ¬ IsIRLIOProjOptimal P γ C (occupancyMeasure P ν₀ γ πE) cHat cA uA := by
  have hcHat : (0 : Bool × Bool → ℝ) ∈ Metric.closedBall (0 : Bool × Bool → ℝ) 1 :=
    Metric.mem_closedBall_self zero_le_one
  refine ⟨boolTransKernel, boolUnifDist, 1 / 2, Metric.closedBall 0 1, boolActionCost, 0,
    boolActionCost, optNormValueFun boolTransKernel (1 / 2) boolActionCost, boolStayPolicy,
    isMDPTransitionKernel_boolTransKernel, isProbDist_boolUnifDist, boolUnifDist_pos,
    by norm_num, by norm_num, rfl, boolActionCost_mem_closedBall, isOptimalPolicy_boolActionCost,
    hcHat, boolActionCost_mem_closedBall, isOptimalPolicy_boolActionCost, rfl, ?_⟩
  rw [isIRLIOProjOptimal_iff]; rintro ⟨_, hmin⟩
  have hle := hmin 0 0 (isIRLIOFeasible_iff.mpr
    ⟨hcHat, isMdpDualFeasible_iff.mpr fun _ ↦ by simp, by simp⟩)
  rw [norm_sq_boolActionCost] at hle; simp at hle; linarith

/-- Concrete two-state, two-action MDP counterexample showing that $\pi_A$ being optimal for
$c_A \in \mathcal{C}$ with $u_A = V^*_{c_A}$ does not imply `IsIOALOptimal` without first-order
variational stationarity on $\mathcal{C}$. -/
theorem exists_optimalPolicy_optValue_not_isIOALOptimal :
    ∃ (P : Bool → Bool → Bool → ℝ) (ν₀ : Bool → ℝ) (γ α : ℝ) (C : Set (Bool × Bool → ℝ))
      (cHat cA : Bool × Bool → ℝ) (uA : Bool → ℝ) (πE πA : Matrix Bool Bool ℝ),
      IsMDPTransitionKernel P ∧ IsProbDist ν₀ ∧ (∀ s, 0 < ν₀ s) ∧ 0 < γ ∧ γ < 1 ∧ α = 1 ∧
      C = Metric.closedBall 0 1 ∧ IsStochasticMatrix πE ∧ cHat ∈ C ∧ cA ∈ C ∧
      IsOptimalPolicy P ν₀ γ cA πA ∧ uA = optNormValueFun P γ cA ∧
      ¬ IsIOALOptimal P γ α C cHat (occupancyMeasure P ν₀ γ πE) cA uA := by
  have hcHat : (0 : Bool × Bool → ℝ) ∈ Metric.closedBall (0 : Bool × Bool → ℝ) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hγ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨boolTransKernel, boolUnifDist, 1 / 2, 1, Metric.closedBall 0 1, 0, boolActionCost,
    optNormValueFun boolTransKernel (1 / 2) boolActionCost, boolStayPolicy, boolStayPolicy,
    isMDPTransitionKernel_boolTransKernel, isProbDist_boolUnifDist, boolUnifDist_pos,
    hγ₀, hγ₁, rfl, rfl, isStochasticMatrix_boolStayPolicy, hcHat, boolActionCost_mem_closedBall,
    isOptimalPolicy_boolActionCost, rfl, ?_⟩
  rw [isIOALOptimal_iff]; rintro ⟨_, hmin⟩
  have hle := hmin 0 0 (isIOALFeasible_iff.mpr ⟨hcHat, isMdpDualFeasible_iff.mpr fun _ ↦ by simp⟩)
  have hμE := occupancyMeasure_mem_occupancyPolyhedron isMDPTransitionKernel_boolTransKernel
    isProbDist_boolUnifDist hγ₀ hγ₁ isStochasticMatrix_boolStayPolicy
  have hslack_nn := dotProduct_slack_nonneg (mem_occupancyPolyhedron_iff.mp hμE).2
    (isMdpDualFeasible_optNormValueFun isMDPTransitionKernel_boolTransKernel hγ₀ hγ₁
      boolActionCost)
  have hobj0 : ioALObj boolTransKernel (1 / 2) 1 0
      (occupancyMeasure boolTransKernel boolUnifDist (1 / 2) boolStayPolicy) 0 0 = 0 := by
    simp [ioALObj_def]
  rw [ioALObj_def, norm_sq_boolActionCost, hobj0] at hle; linarith

end BoolMDPCounterexamples

/-! ### Regularized IO-AL formulation, KKT characterization, and min-max reformulation -/

section RegularizedIOALAndMinMax

variable {S A : Type*} [Fintype S] [Fintype A]

private def ioALSaddleKernel (α : ℝ) (cHat μE c μ : S × A → ℝ) : ℝ :=
  α * ‖WithLp.toLp 2 (c - cHat)‖ ^ 2 + (μE - μ) ⬝ᵥ c

private lemma ioALSaddleKernel_line (α : ℝ) (cHat μE c d μ : S × A → ℝ) (t : ℝ) :
    ioALSaddleKernel α cHat μE ((1 - t) • c + t • d) μ =
      ioALSaddleKernel α cHat μE c μ + t * (lagrangianGradC α cHat μE c μ ⬝ᵥ (d - c)) +
        α * t ^ 2 * ‖WithLp.toLp 2 (d - c)‖ ^ 2 := by
  simp only [ioALSaddleKernel, EuclideanSpace.real_norm_sq_eq, dotProduct, lagrangianGradC_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun sa _ ↦ by ring

private lemma convexOn_ioALSaddleKernel {α : ℝ} (hα : 0 ≤ α) (cHat μE μ : S × A → ℝ)
    {C : Set (S × A → ℝ)} (hC : Convex ℝ C) :
    ConvexOn ℝ C (fun c ↦ ioALSaddleKernel α cHat μE c μ) := by
  refine ⟨hC, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hlin : a • x + (1 - a) • y = (1 - (1 - a)) • x + (1 - a) • y := by
    ext sa; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  dsimp only; rw [hlin, ioALSaddleKernel_line]
  have h1 : ioALSaddleKernel α cHat μE y μ = ioALSaddleKernel α cHat μE x μ +
      lagrangianGradC α cHat μE x μ ⬝ᵥ (y - x) + α * ‖WithLp.toLp 2 (y - x)‖ ^ 2 := by
    simpa using ioALSaddleKernel_line α cHat μE x y μ 1
  have hnn : 0 ≤ α * a * (1 - a) * ‖WithLp.toLp 2 (y - x)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hα ha) hb) (sq_nonneg _)
  simp only [smul_eq_mul]; nlinarith

private lemma variational_ineq_of_isMinOn_ioALSaddleKernel {α : ℝ} (hα : 0 ≤ α)
    (cHat μE cA μ : S × A → ℝ) {C : Set (S × A → ℝ)} (hC : Convex ℝ C) (hcA : cA ∈ C)
    (hmin : ∀ c' ∈ C, ioALSaddleKernel α cHat μE cA μ ≤ ioALSaddleKernel α cHat μE c' μ) :
    ∀ c' ∈ C, 0 ≤ lagrangianGradC α cHat μE cA μ ⬝ᵥ (c' - cA) := by
  intro c' hc'; by_contra hlt; push Not at hlt
  set g := lagrangianGradC α cHat μE cA μ ⬝ᵥ (c' - cA)
  set Q := α * ‖WithLp.toLp 2 (c' - cA)‖ ^ 2
  have hQ_nn : 0 ≤ Q := mul_nonneg hα (sq_nonneg _)
  set t := min (1 : ℝ) ((-g) / (2 * (Q + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ (-g) / (2 * (Q + 1)) := min_le_right _ _
  have hmem : (1 - t) • cA + t • c' ∈ C := hC hcA hc' (by linarith) ht_pos.le (by ring)
  have hineq := hmin _ hmem; rw [ioALSaddleKernel_line] at hineq
  have hstep1 : 0 ≤ t * (g + t * Q) := by
    have hrew : t * g + α * t ^ 2 * ‖WithLp.toLp 2 (c' - cA)‖ ^ 2 = t * (g + t * Q) := by
      simp only [Q]; ring
    linarith
  have hstep2 : 0 ≤ g + t * Q := by nlinarith
  have hQ1_ne : Q + 1 ≠ 0 := by linarith
  have hmul := mul_le_mul_of_nonneg_right ht_le_div (by linarith : 0 ≤ Q + 1)
  have hdiv : (-g) / (2 * (Q + 1)) * (Q + 1) = (-g) / 2 := by field_simp [hQ1_ne]
  have hstep3 : t * (Q + 1) ≤ (-g) / 2 := hmul.trans_eq hdiv
  nlinarith

private lemma ioALSaddleKernel_le_ioALObj_optNormValueFun [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (α : ℝ)
    (cHat : S × A → ℝ) {μE : S × A → ℝ} (hμE : μE ∈ occupancyPolyhedron P ν₀ γ)
    (c : S × A → ℝ) {μ : S × A → ℝ} (hμ : μ ∈ occupancyPolyhedron P ν₀ γ) :
    ioALSaddleKernel α cHat μE c μ ≤ ioALObj P γ α cHat μE c (optNormValueFun P γ c) := by
  rw [ioALSaddleKernel, sub_dotProduct, ioALObj_def, dotProduct_slack_eq_sub hμE]
  linarith [mdp_weak_duality hμ (isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ c)]

private lemma ioALObj_optNormValueFun_le_of_isMdpDualFeasible [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (α : ℝ) (cHat : S × A → ℝ) {μE : S × A → ℝ}
    (hμE : μE ∈ occupancyPolyhedron P ν₀ γ) {c : S × A → ℝ} {u : S → ℝ}
    (hu : IsMdpDualFeasible P γ c u) :
    ioALObj P γ α cHat μE c (optNormValueFun P γ c) ≤ ioALObj P γ α cHat μE c u := by
  rw [ioALObj_def, ioALObj_def, dotProduct_slack_eq_sub hμE, dotProduct_slack_eq_sub hμE]
  have hν : ν₀ ⬝ᵥ u ≤ ν₀ ⬝ᵥ optNormValueFun P γ c := Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (hu.le_optNormValueFun hP hγ₀ hγ₁ s) (hν₀.nonneg s)
  linarith

private lemma exists_saddle_ioALSaddleKernel [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {α : ℝ} (hα : 0 ≤ α) {C : Set (S × A → ℝ)} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (cHat : S × A → ℝ)
    {μE : S × A → ℝ} (hμE : μE ∈ occupancyPolyhedron P ν₀ γ) :
    ∃ cStar ∈ C, ∃ μStar ∈ occupancyPolyhedron P ν₀ γ,
      IsSaddlePointOn C (occupancyPolyhedron P ν₀ γ) (ioALSaddleKernel α cHat μE) cStar μStar ∧
      ioALObj P γ α cHat μE cStar (optNormValueFun P γ cStar) =
        ioALSaddleKernel α cHat μE cStar μStar := by
  have hcont : ContinuousOn (Function.uncurry (ioALSaddleKernel α cHat μE))
      (C ×ˢ occupancyPolyhedron P ν₀ γ) := by
    have hfun : Function.uncurry (ioALSaddleKernel α cHat μE) =
        fun p : (S × A → ℝ) × (S × A → ℝ) ↦
          α * (∑ sa, (p.1 sa - cHat sa) ^ 2) + ∑ sa, (μE sa - p.2 sa) * p.1 sa := by
      ext ⟨c, μ⟩; simp [ioALSaddleKernel, EuclideanSpace.real_norm_sq_eq, dotProduct]
    have hc : Continuous (Function.uncurry (ioALSaddleKernel α cHat μE)) := by rw [hfun]; fun_prop
    exact hc.continuousOn
  have hqconv : ∀ μ ∈ occupancyPolyhedron P ν₀ γ,
      QuasiconvexOn ℝ C (fun c ↦ ioALSaddleKernel α cHat μE c μ) :=
    fun μ _ ↦ (convexOn_ioALSaddleKernel hα cHat μE μ hC_conv).quasiconvexOn
  have hqconc : ∀ c ∈ C,
      QuasiconcaveOn ℝ (occupancyPolyhedron P ν₀ γ) (fun μ ↦ ioALSaddleKernel α cHat μE c μ) := by
    intro c _; refine ConcaveOn.quasiconcaveOn
      ⟨convex_occupancyPolyhedron P ν₀ γ, fun μ₁ _ μ₂ _ a b _ _ hab ↦ ?_⟩
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hlin : μE - (a • μ₁ + (1 - a) • μ₂) = a • (μE - μ₁) + (1 - a) • (μE - μ₂) := by
      ext sa; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [ioALSaddleKernel, hlin, add_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
  obtain ⟨cStar, hcStar, μStar, hμStar, hsaddle⟩ :=
    GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn hC_ne hC_comp
      (nonempty_occupancyPolyhedron hP hν₀ hγ₀ hγ₁) (isCompact_occupancyPolyhedron hP hν₀ hγ₁)
      hcont hqconv hqconc
  obtain ⟨μOpt, hprimOpt, hcostOpt⟩ := exists_isMdpPrimalOptimal hP hν₀ hγ₀ hγ₁ cStar
  rw [optExpectedDiscountedCost_eq_dotProduct_optNormValueFun hP hν₀ hγ₀ hγ₁ cStar] at hcostOpt
  refine ⟨cStar, hcStar, μStar, hμStar, hsaddle, le_antisymm ?_
    (ioALSaddleKernel_le_ioALObj_optNormValueFun hP hγ₀ hγ₁ α cHat hμE cStar hμStar)⟩
  have hEq : ioALObj P γ α cHat μE cStar (optNormValueFun P γ cStar) =
      ioALSaddleKernel α cHat μE cStar μOpt := by
    rw [ioALObj_def, dotProduct_slack_eq_sub hμE, ioALSaddleKernel, sub_dotProduct, hcostOpt]
  exact hEq.trans_le (hsaddle cStar hcStar μOpt (isMdpPrimalOptimal_iff.mp hprimOpt).2.1)

private lemma isIOALOptimal_of_minOn_ioALSaddleKernel [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (α : ℝ) {C : Set (S × A → ℝ)} (cHat : S × A → ℝ)
    {μE : S × A → ℝ} (hμE : μE ∈ occupancyPolyhedron P ν₀ γ)
    {cA : S × A → ℝ} (hcA : cA ∈ C) {μA : S × A → ℝ} (hμA : μA ∈ occupancyPolyhedron P ν₀ γ)
    (hvalA : ioALObj P γ α cHat μE cA (optNormValueFun P γ cA) =
      ioALSaddleKernel α cHat μE cA μA)
    (hmin : ∀ c' ∈ C, ioALSaddleKernel α cHat μE cA μA ≤ ioALSaddleKernel α cHat μE c' μA) :
    IsIOALOptimal P γ α C cHat μE cA (optNormValueFun P γ cA) := by
  rw [isIOALOptimal_iff]
  refine ⟨isIOALFeasible_iff.mpr ⟨hcA, isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ cA⟩,
    fun c' u' hfeas' ↦ ?_⟩
  rcases isIOALFeasible_iff.mp hfeas' with ⟨hc', hu'⟩
  exact (hvalA.trans_le (hmin c' hc')).trans
    ((ioALSaddleKernel_le_ioALObj_optNormValueFun hP hγ₀ hγ₁ α cHat hμE c' hμA).trans
      (ioALObj_optNormValueFun_le_of_isMdpDualFeasible hP hν₀ hγ₀ hγ₁ α cHat hμE hu'))

/-- Existence of an optimal pair $(c_A, u_A)$ solving `IsIOALOptimal` for any nonempty compact
convex cost class $\mathcal{C}$, $\alpha \ge 0$, and $\mu_E \in \mathcal{F}$. -/
theorem exists_isIOALOptimal [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {α : ℝ} (hα : 0 ≤ α)
    {C : Set (S × A → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (cHat : S × A → ℝ) {μE : S × A → ℝ} (hμE : μE ∈ occupancyPolyhedron P ν₀ γ) :
    ∃ (cA : S × A → ℝ) (uA : S → ℝ), IsIOALOptimal P γ α C cHat μE cA uA := by
  obtain ⟨cA, hcA, μA, hμA, hsaddle, hvalA⟩ :=
    exists_saddle_ioALSaddleKernel hP hν₀ hγ₀ hγ₁ hα hC_ne hC_comp hC_conv cHat hμE
  exact ⟨cA, optNormValueFun P γ cA, isIOALOptimal_of_minOn_ioALSaddleKernel hP hν₀ hγ₀ hγ₁ α
    cHat hμE hcA hμA hvalA fun c' hc' ↦ hsaddle c' hc' μA hμA⟩

/-- Forward optimality theorem for suboptimal experts: at any optimal pair $(c_A, u_A)$ of
`IsIOALOptimal` over a nonempty compact convex cost class $\mathcal{C}$ with $\alpha \ge 0$ and
$\nu_0 > 0$, $u_A = V^*_{c_A}$, the optimal value equals
$\alpha\Vert c_A - \hat{c}\Vert_2^2 + \rho_{c_A}(\pi_E) - \rho^*_{c_A}$, and there exists an
apprentice policy $\pi_A \in \Pi_0$ optimal for $c_A$ satisfying the first-order variational
inequality on $\mathcal{C}$ and attaining
$\alpha\Vert c_A - \hat{c}\Vert_2^2 + \rho_{c_A}(\pi_E) - \rho_{c_A}(\pi_A)$. -/
theorem IsIOALOptimal.exists_isOptimalPolicy_and_value [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    (hν₀_pos : ∀ s, 0 < ν₀ s) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {α : ℝ} (hα : 0 ≤ α)
    {C : Set (S × A → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {cHat cA : S × A → ℝ} {uA : S → ℝ} {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE)
    (hopt : IsIOALOptimal P γ α C cHat (occupancyMeasure P ν₀ γ πE) cA uA) :
    uA = optNormValueFun P γ cA ∧
      ioALObj P γ α cHat (occupancyMeasure P ν₀ γ πE) cA uA =
        α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
          expectedDiscountedCost P ν₀ γ cA πE - optExpectedDiscountedCost P ν₀ γ cA ∧
      ∃ πA : Matrix S A ℝ, IsOptimalPolicy P ν₀ γ cA πA ∧
        (∀ c' ∈ C, 0 ≤ lagrangianGradC α cHat (occupancyMeasure P ν₀ γ πE) cA
          (occupancyMeasure P ν₀ γ πA) ⬝ᵥ (c' - cA)) ∧
        ioALObj P γ α cHat (occupancyMeasure P ν₀ γ πE) cA uA =
          α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
            expectedDiscountedCost P ν₀ γ cA πE - expectedDiscountedCost P ν₀ γ cA πA := by
  set μE := occupancyMeasure P ν₀ γ πE
  have hμE := occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE
  rcases isIOALOptimal_iff.mp hopt with ⟨hfeasA, hmin⟩
  rcases isIOALFeasible_iff.mp hfeasA with ⟨hcA, huA⟩
  have huA_eq : uA = optNormValueFun P γ cA := by
    have hle := hmin cA (optNormValueFun P γ cA)
      (isIOALFeasible_iff.mpr ⟨hcA, isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ cA⟩)
    rw [ioALObj_def, ioALObj_def, dotProduct_slack_eq_sub hμE, dotProduct_slack_eq_sub hμE] at hle
    have hnn : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ ν₀ s * (optNormValueFun P γ cA s - uA s) :=
      fun s _ ↦ mul_nonneg (hν₀_pos s).le (sub_nonneg.mpr (huA.le_optNormValueFun hP hγ₀ hγ₁ s))
    have hsum_le : ∑ s : S, ν₀ s * (optNormValueFun P γ cA s - uA s) ≤ 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      change ν₀ ⬝ᵥ optNormValueFun P γ cA - ν₀ ⬝ᵥ uA ≤ 0; linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hsum_le (Finset.sum_nonneg hnn))
    exact funext fun s ↦ (sub_eq_zero.mp
      ((mul_eq_zero.mp (hall s (Finset.mem_univ s))).resolve_left (hν₀_pos s).ne')).symm
  subst huA_eq
  have hval_opt : ioALObj P γ α cHat μE cA (optNormValueFun P γ cA) =
      α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
        expectedDiscountedCost P ν₀ γ cA πE - optExpectedDiscountedCost P ν₀ γ cA := by
    rw [ioALObj_def, dotProduct_slack_eq_sub hμE,
      expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ cA hπE,
      optExpectedDiscountedCost_eq_dotProduct_optNormValueFun hP hν₀ hγ₀ hγ₁ cA]; ring
  obtain ⟨cStar, hcStar, μStar, hμStar, hsaddle, hcStar_val⟩ :=
    exists_saddle_ioALSaddleKernel hP hν₀ hγ₀ hγ₁ hα hC_ne hC_comp hC_conv cHat hμE
  have hchain1 := hmin cStar (optNormValueFun P γ cStar)
    (isIOALFeasible_iff.mpr ⟨hcStar, isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ cStar⟩)
  have hchain2 := hsaddle cA hcA μStar hμStar
  have hchain3 := ioALSaddleKernel_le_ioALObj_optNormValueFun hP hγ₀ hγ₁ α cHat hμE cA hμStar
  have heq_cA : ioALSaddleKernel α cHat μE cA μStar =
      ioALObj P γ α cHat μE cA (optNormValueFun P γ cA) :=
    le_antisymm hchain3 (hchain1.trans (hcStar_val.trans_le hchain2))
  have heq_Star : ioALSaddleKernel α cHat μE cStar μStar =
      ioALSaddleKernel α cHat μE cA μStar :=
    le_antisymm hchain2 ((hchain3.trans hchain1).trans_eq hcStar_val)
  have hprim_μStar : IsMdpPrimalOptimal P ν₀ γ cA μStar := by
    rw [isMdpPrimalOptimal_iff_exists_dual_compSlack hP hν₀ hγ₀ hγ₁ cA hμStar]
    refine ⟨optNormValueFun P γ cA, isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ cA, ?_⟩
    rw [dotProduct_slack_eq_sub hμStar]
    rw [ioALSaddleKernel, sub_dotProduct, ioALObj_def, dotProduct_slack_eq_sub hμE] at heq_cA
    linarith
  let πA := inducedPolicy μStar
  have hocc_πA := occupancyMeasure_inducedPolicy hP hγ₀ hγ₁ hμStar
  have hopt_πA : IsOptimalPolicy P ν₀ γ cA πA :=
    (isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ cA πA).mpr
      ⟨isStochasticMatrix_inducedPolicy (mem_occupancyPolyhedron_iff.mp hμStar).2,
        hocc_πA.symm ▸ hprim_μStar⟩
  have hvi := variational_ineq_of_isMinOn_ioALSaddleKernel hα cHat μE cA μStar hC_conv hcA
    fun c' hc' ↦ heq_Star ▸ hsaddle c' hc' μStar hμStar
  rw [← hocc_πA] at hvi
  exact ⟨rfl, hval_opt, πA, hopt_πA, hvi, by rw [hval_opt, hopt_πA.expectedDiscountedCost_eq]⟩

/-- Sharp KKT characterization of optimal solutions $(c_A, u_A)$ to `IsIOALOptimal`:
$(c_A, u_A)$ is optimal if and only if $c_A \in \mathcal{C}$, $u_A = V^*_{c_A}$, and there exists
an optimal policy $\pi_A$ for $c_A$ satisfying
$\langle 2\alpha(c_A - \hat{c}) + \mu_{\pi_E} - \mu_{\pi_A}, c' - c_A \rangle \ge 0$ for all
$c' \in \mathcal{C}$. -/
theorem isIOALOptimal_occupancyMeasure_iff [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) (hν₀_pos : ∀ s, 0 < ν₀ s)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {α : ℝ} (hα : 0 ≤ α) {C : Set (S × A → ℝ)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {cHat cA : S × A → ℝ} {uA : S → ℝ} {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE) :
    IsIOALOptimal P γ α C cHat (occupancyMeasure P ν₀ γ πE) cA uA ↔
      cA ∈ C ∧ uA = optNormValueFun P γ cA ∧
        ∃ πA : Matrix S A ℝ, IsOptimalPolicy P ν₀ γ cA πA ∧
          ∀ c' ∈ C, 0 ≤ lagrangianGradC α cHat (occupancyMeasure P ν₀ γ πE) cA
            (occupancyMeasure P ν₀ γ πA) ⬝ᵥ (c' - cA) := by
  constructor
  · intro hopt
    rcases hopt.exists_isOptimalPolicy_and_value hP hν₀ hν₀_pos hγ₀ hγ₁ hα hC_ne hC_comp
      hC_conv hπE with ⟨huA, _, πA, hoptA, hvi, _⟩
    exact ⟨(isIOALFeasible_iff.mp (isIOALOptimal_iff.mp hopt).1).1, huA, πA, hoptA, hvi⟩
  · rintro ⟨hcA, rfl, πA, hoptA, hvi⟩
    set μE := occupancyMeasure P ν₀ γ πE; set μA := occupancyMeasure P ν₀ γ πA
    have hμE := occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE
    have hprimA :=
      ((isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ cA πA).mp hoptA).2
    have hvalA : ioALObj P γ α cHat μE cA (optNormValueFun P γ cA) =
        ioALSaddleKernel α cHat μE cA μA := by
      have hcostA := hprimA.dotProduct_eq_optExpectedDiscountedCost hP hν₀ hγ₀ hγ₁
      rw [optExpectedDiscountedCost_eq_dotProduct_optNormValueFun hP hν₀ hγ₀ hγ₁ cA] at hcostA
      rw [ioALObj_def, dotProduct_slack_eq_sub hμE, ioALSaddleKernel, sub_dotProduct, hcostA]
    refine isIOALOptimal_of_minOn_ioALSaddleKernel hP hν₀ hγ₀ hγ₁ α cHat hμE hcA
      (isMdpPrimalOptimal_iff.mp hprimA).2.1 hvalA fun c' hc' ↦ ?_
    have hline := ioALSaddleKernel_line α cHat μE cA c' μA 1
    have h1 : (1 - (1 : ℝ)) • cA + (1 : ℝ) • c' = c' := by simp
    rw [h1, one_mul, one_pow, mul_one] at hline
    linarith [hvi c' hc', mul_nonneg hα (sq_nonneg ‖WithLp.toLp 2 (c' - cA)‖)]

/-- Conic Lagrangian supremum when $(c, u)$ is dual feasible:
$\sup_{\mu \ge 0} \mathcal{L}((c,u), \mu) = \mathrm{ioALObj}(c, u)$. -/
theorem sSup_rlfdLagrangian_nonneg_eq_ioALObj {P : S → A → S → ℝ} {γ α : ℝ}
    (cHat μE : S × A → ℝ) {c : S × A → ℝ} {u : S → ℝ} (hu : IsMdpDualFeasible P γ c u) :
    sSup (rlfdLagrangian P γ α cHat μE (c, u) '' {μ : S × A → ℝ | ∀ sa, 0 ≤ μ sa}) =
      ioALObj P γ α cHat μE c u := by
  refine IsGreatest.csSup_eq
    ⟨⟨0, fun _ ↦ le_refl 0, by simp [rlfdLagrangian_apply, ioALObj_def]⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩; rw [rlfdLagrangian_apply, sub_dotProduct, ioALObj_def]
  linarith [dotProduct_slack_nonneg hμ hu]

/-- Unboundedness above of $\mu \mapsto \mathcal{L}((c, u), \mu)$ over $\{\mu \ge 0\}$ whenever
$(c, u)$ violates dual feasibility. -/
theorem not_bddAbove_rlfdLagrangian_nonneg_of_not_isMdpDualFeasible {P : S → A → S → ℝ}
    {γ α : ℝ} (cHat μE : S × A → ℝ) {c : S × A → ℝ} {u : S → ℝ}
    (hnot : ¬ IsMdpDualFeasible P γ c u) :
    ¬ BddAbove (rlfdLagrangian P γ α cHat μE (c, u) '' {μ : S × A → ℝ | ∀ sa, 0 ≤ μ sa}) := by
  classical
  rw [isMdpDualFeasible_iff, not_forall] at hnot
  obtain ⟨sa₀, hsa₀⟩ := hnot; push Not at hsa₀
  rintro ⟨B, hB⟩; set r := c - (mdpNormFlowMatrix P γ)ᵀ *ᵥ u
  have hr_pos : 0 < -r sa₀ := neg_pos.mpr hsa₀
  set t := max (0 : ℝ) ((B - ioALObj P γ α cHat μE c u + 1) / (-r sa₀))
  let μ : S × A → ℝ := fun sa ↦ if sa = sa₀ then t else 0
  have hμ_nn : ∀ sa, 0 ≤ μ sa := fun sa ↦ by
    simp only [μ]; split_ifs
    · exact le_max_left _ _
    · exact le_refl 0
  have hle : rlfdLagrangian P γ α cHat μE (c, u) μ ≤ B := hB ⟨μ, hμ_nn, rfl⟩
  have hdot : μ ⬝ᵥ r = t * r sa₀ := by
    simp only [dotProduct, μ, ite_mul, zero_mul]
    rw [Finset.sum_eq_single sa₀]
    · simp
    · intro sa _ hsa; simp [hsa]
    · intro h; exact absurd (Finset.mem_univ sa₀) h
  rw [rlfdLagrangian_apply, sub_dotProduct, ← add_sub_assoc, ← ioALObj_def, hdot] at hle
  have ht_ge : (B - ioALObj P γ α cHat μE c u + 1) / (-r sa₀) ≤ t := le_max_right 0 _
  have hmul := mul_le_mul_of_nonneg_right ht_ge hr_pos.le
  rw [div_mul_cancel₀ _ hr_pos.ne'] at hmul; linarith

/-- Saddle-point existence and exact equivalence for the box-simplex min-max reformulation
$\mathrm{RLfD}_\alpha$: there exists a saddle point
$((c_A, u_A), \mu_A) \in (\mathbb{B}_1^{|S||A|} \times \mathbb{B}_1^{|S|}) \times \Delta^{|S||A|}$
with $\mu_A \in \mathcal{F}$, $u_A = V^*_{c_A}$, $(c_A, u_A)$ solving `IsIOALOptimal` on
$\mathbb{B}_1^{|S||A|}$, $\pi_{\mu_A}$ optimal for $c_A$, and
$\mathcal{L}((c_A, u_A), \mu_A) = \mathrm{ioALObj}(c_A, u_A)$. -/
theorem exists_isRLfDOptimalSolution [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {α : ℝ} (hα : 0 ≤ α) (cHat : S × A → ℝ) {πE : Matrix S A ℝ}
    (hπE : IsStochasticMatrix πE) :
    ∃ (cA : S × A → ℝ) (uA : S → ℝ) (μA : S × A → ℝ),
      IsRLfDOptimalSolution P γ α cHat (occupancyMeasure P ν₀ γ πE) (cA, uA) μA ∧
      μA ∈ occupancyPolyhedron P ν₀ γ ∧ uA = optNormValueFun P γ cA ∧
      IsIOALOptimal P γ α (Metric.closedBall 0 1) cHat (occupancyMeasure P ν₀ γ πE) cA uA ∧
      IsOptimalPolicy P ν₀ γ cA (inducedPolicy μA) ∧
      rlfdLagrangian P γ α cHat (occupancyMeasure P ν₀ γ πE) (cA, uA) μA =
        ioALObj P γ α cHat (occupancyMeasure P ν₀ γ πE) cA uA := by
  set μE := occupancyMeasure P ν₀ γ πE
  have hμE := occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE
  obtain ⟨cA, hcA, μA, hμA, hsaddle, hvalA⟩ :=
    exists_saddle_ioALSaddleKernel hP hν₀ hγ₀ hγ₁ hα ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      (isCompact_closedBall 0 1) (convex_closedBall 0 1) cHat hμE
  set uA := optNormValueFun P γ cA
  have huA_feas := isMdpDualFeasible_optNormValueFun hP hγ₀ hγ₁ cA
  have hcs_μA : μA ⬝ᵥ (cA - (mdpNormFlowMatrix P γ)ᵀ *ᵥ uA) = 0 := by
    rw [dotProduct_slack_eq_sub hμA]
    have hEq := hvalA
    rw [ioALObj_def, dotProduct_slack_eq_sub hμE, ioALSaddleKernel, sub_dotProduct] at hEq
    linarith
  have hlag_eq : rlfdLagrangian P γ α cHat μE (cA, uA) μA = ioALObj P γ α cHat μE cA uA := by
    rw [rlfdLagrangian_apply, sub_dotProduct, hcs_μA, sub_zero, ← ioALObj_def]
  have hprim_μA :=
    (isMdpPrimalOptimal_iff_exists_dual_compSlack hP hν₀ hγ₀ hγ₁ cA hμA).mpr ⟨uA, huA_feas, hcs_μA⟩
  have hopt_πA : IsOptimalPolicy P ν₀ γ cA (inducedPolicy μA) :=
    (isOptimalPolicy_iff_isMdpPrimalOptimal_occupancyMeasure hP hν₀ hγ₀ hγ₁ cA
      (inducedPolicy μA)).mpr
      ⟨isStochasticMatrix_inducedPolicy (mem_occupancyPolyhedron_iff.mp hμA).2,
        (occupancyMeasure_inducedPolicy hP hγ₀ hγ₁ hμA).symm ▸ hprim_μA⟩
  have hioAL_opt := isIOALOptimal_of_minOn_ioALSaddleKernel hP hν₀ hγ₀ hγ₁ α cHat hμE hcA hμA
    hvalA fun c' hc' ↦ hsaddle c' hc' μA hμA
  refine ⟨cA, uA, μA, isRLfDOptimalSolution_iff.mpr ⟨mem_rlfdPrimalSet_iff.mpr
    ⟨hcA, optNormValueFun_mem_closedBall_one hP hγ₀ hγ₁ hcA⟩,
    isProbDist_of_mem_occupancyPolyhedron hP hν₀ hγ₁ hμA,
    fun μ' hμ' ↦ ?_, fun ⟨c', u'⟩ hcu' ↦ ?_⟩, hμA, rfl, hioAL_opt, hopt_πA, hlag_eq⟩
  · rw [rlfdLagrangian_apply, sub_dotProduct, hlag_eq, ioALObj_def]
    linarith [dotProduct_slack_nonneg hμ'.nonneg huA_feas]
  · have hlag_u' : rlfdLagrangian P γ α cHat μE (c', u') μA =
        ioALSaddleKernel α cHat μE c' μA := by
      rw [rlfdLagrangian_apply, sub_dotProduct, dotProduct_slack_eq_sub hμE,
        dotProduct_slack_eq_sub hμA, ioALSaddleKernel, sub_dotProduct]; ring
    rw [hlag_eq, hvalA, hlag_u']; exact hsaddle c' (mem_rlfdPrimalSet_iff.mp hcu').1 μA hμA

/-- Any optimal saddle-point solution $((c_A, u_A), \mu_A)$ of `IsRLfDOptimalSolution` has zero
duality gap $\mathrm{Gap}((c_A, u_A), \mu_A) = 0$. -/
theorem IsRLfDOptimalSolution.rlfdGap_eq_zero {P : S → A → S → ℝ} {γ α : ℝ}
    {cHat μE : S × A → ℝ} {cuA : (S × A → ℝ) × (S → ℝ)} {μA : S × A → ℝ}
    (hopt : IsRLfDOptimalSolution P γ α cHat μE cuA μA) :
    rlfdGap P γ α cHat μE cuA μA = 0 := by
  rcases isRLfDOptimalSolution_iff.mp hopt with ⟨hcuA, hμA, hmax, hmin⟩
  have hsup : IsGreatest (rlfdLagrangian P γ α cHat μE cuA '' {μ' : S × A → ℝ | IsProbDist μ'})
      (rlfdLagrangian P γ α cHat μE cuA μA) :=
    ⟨⟨μA, hμA, rfl⟩, by rintro _ ⟨μ', hμ', rfl⟩; exact hmax μ' hμ'⟩
  have hinf : IsLeast ((fun cu' ↦ rlfdLagrangian P γ α cHat μE cu' μA) ''
      (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ)))) (rlfdLagrangian P γ α cHat μE cuA μA) :=
    ⟨⟨cuA, hcuA, rfl⟩, by rintro _ ⟨cu', hcu', rfl⟩; exact hmin cu' hcu'⟩
  rw [rlfdGap_def, hsup.csSup_eq, hinf.csInf_eq, sub_self]

end RegularizedIOALAndMinMax

end Papers.arxiv_2505_21639

end
