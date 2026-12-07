module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.FantopeTightness
public import Papers.arxiv_2505_00940.MirrorProxStablePCA

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Alternative Robust Multi-Source PCA: Prior Neighborhoods, SquaredPCA, FairPCA, and Algorithm 3

Formalizes Section 6, Appendix A.1, and Appendix A.3 / C.3 of Wang et al. (`arXiv:2505.00940v3`).

## Main declarations

- `priorUncertaintyClass`, `iInf_explainedVar_priorUncertaintyClass_eq`,
  `maximinValue_priorFantope_eq_minimaxValue`, `exists_optimal_priorFantope_and_dual`:
  prior-neighborhood StablePCA and Sion minimax duality.
- `squaredPCAObj`, `squaredPCASourceObj`, `integral_vecReconErrorSq_eq_trace_sub_traceInner`,
  `squaredPCAObj_eq_iSup_source`: SquaredPCA objective and source-extreme equivalence.
- `topKEigenSum`, `iInf_rankKProjectors_vecReconErrorSq_eq`, `fairRegret`, `fairPCAObj`,
  `fairPCASourceObj`, `fairPCAObj_eq_iSup_source`, `fairPCAObj_fin_two`:
  FairPCA regret and Lemma 3 equivalence.
- `squaredCovShift`, `fairCovShift`, `squaredPCAObj_eq_neg_worstCaseExplainedVar`,
  `fairPCAObj_eq_neg_worstCaseExplainedVar`: Proposition 2 shifted-covariance reformulations.
- `squaredPcaAvgM`, `squaredPcaProjM`, `squaredPcaCert`, `fairPcaAvgM`, `fairPcaProjM`,
  `fairPcaCert`, and convergence / optimality-gap bounds for Algorithm 3.

## Source correspondence

- `main.tex`: Section 6 (SquaredPCA, FairPCA, and Proposition 2), Appendix A.1 (prior-neighborhood
  StablePCA), Appendix A.3 / C.3 (Lemma 3, Fantope relaxations of SquaredPCA/FairPCA, and
  Algorithm 3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Prior-Neighborhood StablePCA (`\label{subsec: prior}`) -/

/-- Prior-anchored uncertainty class
$\mathcal{C}_{\mathcal{H}} = \{\sum_{l=1}^L \omega_l \mathbb{T}^{(l)} :
\omega \in \mathcal{H}_{\omega_0, \delta}\}$ (`\label{subsec: prior}`). -/
@[expose] def priorUncertaintyClass {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) (ω₀ : Fin L → ℝ)
    (δ : ℝ) : Set (Measure (Fin d → ℝ)) :=
  {Q | ∃ ω ∈ priorSimplexNeighborhood ω₀ δ, Q = sourceMixtureMeasure T ω}
/-- Definitional equation for `priorUncertaintyClass`. -/
theorem priorUncertaintyClass_def {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) (ω₀ : Fin L → ℝ)
    (δ : ℝ) : priorUncertaintyClass T ω₀ δ =
      {Q | ∃ ω ∈ priorSimplexNeighborhood ω₀ δ, Q = sourceMixtureMeasure T ω} := rfl

@[simp, grind =]
theorem mem_priorUncertaintyClass_iff {L d : ℕ} {T : Fin L → Measure (Fin d → ℝ)}
    {ω₀ : Fin L → ℝ} {δ : ℝ} {Q : Measure (Fin d → ℝ)} : Q ∈ priorUncertaintyClass T ω₀ δ ↔
      ∃ ω ∈ priorSimplexNeighborhood ω₀ δ, Q = sourceMixtureMeasure T ω := Iff.rfl

/-- Every measure in `priorUncertaintyClass T ω₀ δ` belongs to `uncertaintyClass T`. -/
theorem priorUncertaintyClass_subset_uncertaintyClass {L d : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) (ω₀ : Fin L → ℝ) (δ : ℝ) :
    priorUncertaintyClass T ω₀ δ ⊆ uncertaintyClass T :=
  fun _ ⟨ω, hω, hQ⟩ ↦ ⟨ω, priorSimplexNeighborhood_subset_probSimplex ω₀ δ hω, hQ⟩

/-- Measure-level equivalence for prior-neighborhood StablePCA (`\label{subsec: prior}`). -/
theorem iInf_explainedVar_priorUncertaintyClass_eq {L d k : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) {ω₀ : Fin L → ℝ} (hω₀ : ω₀ ∈ probSimplex L)
    {δ : ℝ} (hδ : 0 ≤ δ) (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    (⨅ Q : priorUncertaintyClass T ω₀ δ, ∫ x, (dotProduct x x - vecReconErrorSq P x) ∂Q.1) =
      ⨅ ω : priorSimplexNeighborhood ω₀ δ,
        traceInner (weightedCov (fun l ↦ secondMomentMatrix (T l)) ω.1) P := by
  have hself := self_mem_priorSimplexNeighborhood hω₀ hδ
  have : Nonempty (priorSimplexNeighborhood ω₀ δ) := ⟨⟨ω₀, hself⟩⟩
  have : Nonempty (priorUncertaintyClass T ω₀ δ) := ⟨⟨sourceMixtureMeasure T ω₀, ω₀, hself, rfl⟩⟩
  have hmix : ∀ {ω}, ω ∈ priorSimplexNeighborhood ω₀ δ →
      ∫ x, (dotProduct x x - vecReconErrorSq P x) ∂(sourceMixtureMeasure T ω) =
        traceInner (weightedCov (fun l ↦ secondMomentMatrix (T l)) ω) P := fun hω ↦
    integral_sub_vecReconErrorSq_sourceMixtureMeasure T (mem_probSimplex_iff_coords.mp
      (priorSimplexNeighborhood_subset_probSimplex ω₀ δ hω)).1 hint hP
  have hbdd_s : BddBelow (Set.range fun ω : priorSimplexNeighborhood ω₀ δ ↦
      traceInner (weightedCov (fun l ↦ secondMomentMatrix (T l)) ω.1) P) :=
    ⟨worstCaseExplainedVar _ P, by
      rintro _ ⟨ω, rfl⟩
      exact worstCaseExplainedVar_le_traceInner_weightedCov _ P
        (priorSimplexNeighborhood_subset_probSimplex ω₀ δ ω.2)⟩
  have hbdd_u : BddBelow (Set.range fun Q : priorUncertaintyClass T ω₀ δ ↦
      ∫ x, (dotProduct x x - vecReconErrorSq P x) ∂Q.1) :=
    ⟨worstCaseExplainedVar _ P, by
      rintro _ ⟨⟨_, ω, hω, rfl⟩, rfl⟩
      change worstCaseExplainedVar (fun l ↦ secondMomentMatrix (T l)) P ≤
        ∫ x, (dotProduct x x - vecReconErrorSq P x) ∂(sourceMixtureMeasure T ω)
      rw [hmix hω]; exact worstCaseExplainedVar_le_traceInner_weightedCov _ P
        (priorSimplexNeighborhood_subset_probSimplex ω₀ δ hω)⟩
  exact le_antisymm (le_ciInf fun ω ↦ (ciInf_le hbdd_u ⟨_, ω.1, ω.2, rfl⟩).trans_eq (hmix ω.2))
    (le_ciInf fun Q ↦ by
      rcases Q.2 with ⟨ω, hω, hQ⟩
      exact (ciInf_le hbdd_s ⟨ω, hω⟩).trans_eq (by rw [hQ, hmix hω]))

/-- Optimality equivalence for prior-neighborhood StablePCA (`\label{subsec: prior}`). -/
theorem isMaxOn_priorUncertaintyClass_iff {L d k : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) {ω₀ : Fin L → ℝ} (hω₀ : ω₀ ∈ probSimplex L)
    {δ : ℝ} (hδ : 0 ≤ δ) (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    IsMaxOn (fun Q ↦ ⨅ R : priorUncertaintyClass T ω₀ δ,
        ∫ x, (dotProduct x x - vecReconErrorSq Q x) ∂R.1) (rankKProjectors d k) P ↔
      IsMaxOn (fun Q ↦ ⨅ ω : priorSimplexNeighborhood ω₀ δ,
        traceInner (weightedCov (fun l ↦ secondMomentMatrix (T l)) ω.1) Q)
        (rankKProjectors d k) P := by
  have heq : ∀ Q ∈ rankKProjectors d k, (⨅ R : priorUncertaintyClass T ω₀ δ,
      ∫ x, (dotProduct x x - vecReconErrorSq Q x) ∂R.1) = ⨅ ω : priorSimplexNeighborhood ω₀ δ,
      traceInner (weightedCov (fun l ↦ secondMomentMatrix (T l)) ω.1) Q :=
    fun _ hQ ↦ iInf_explainedVar_priorUncertaintyClass_eq T hω₀ hδ hint hQ
  exact ⟨fun hm _ hb ↦ (heq _ hb).symm.le.trans ((hm hb).trans_eq (heq P hP)),
    fun hm _ hb ↦ (heq _ hb).le.trans ((hm hb).trans_eq (heq P hP).symm)⟩

private noncomputable def priorWeightedCovLinear {L d : ℕ}
    (S : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (Fin L → ℝ) →ₗ[ℝ] ℝ where
  toFun ω := traceInner (weightedCov S ω) M
  map_add' _ _ := by simp only [traceInner_weightedCov_left, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' _ _ := by simp only [traceInner_weightedCov_left, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← mul_sum, RingHom.id_apply]

private lemma continuous_prior_left {L d : ℕ} (S : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Continuous (fun ω ↦ traceInner (weightedCov S ω) M) := by
  simp_rw [traceInner_weightedCov_left]
  exact continuous_finsetSum _ fun _ _ ↦ (continuous_apply _).mul continuous_const

private lemma continuous_prior_right {L d : ℕ} (S : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin L → ℝ) : Continuous (fun M ↦ traceInner (weightedCov S ω) M) := by
  simp_rw [traceInner_apply]; exact continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id.matrix_elem i j)

private lemma concaveOn_prior_right {L d : ℕ} (S : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin L → ℝ) (k : ℕ) : ConcaveOn ℝ (fantope d k) (fun M ↦ traceInner (weightedCov S ω) M) :=
  ({ toFun := fun M ↦ traceInner (weightedCov S ω) M
     map_add' := fun _ _ ↦ traceInner_add_right _ _ _
     map_smul' := fun c M ↦ by simpa using traceInner_smul_right c (weightedCov S ω) M } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).concaveOn (convex_fantope d k)

private lemma bddBelow_prior_slice {L d : ℕ} (S : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (ω₀ : Fin L → ℝ) (δ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    BddBelow ((fun ω ↦ traceInner (weightedCov S ω) M) '' priorSimplexNeighborhood ω₀ δ) :=
  ⟨worstCaseExplainedVar S M, fun _ ⟨_, hω, h⟩ ↦ h ▸ worstCaseExplainedVar_le_traceInner_weightedCov
    S M (priorSimplexNeighborhood_subset_probSimplex ω₀ δ hω)⟩

/-- **Sion minimax equality for prior-neighborhood Fantope StablePCA** (`\label{subsec: prior}`). -/
theorem maximinValue_priorFantope_eq_minimaxValue {L d k : ℕ} (hk : k ≤ d)
    {ω₀ : Fin L → ℝ} (hω₀ : ω₀ ∈ probSimplex L) {δ : ℝ} (hδ : 0 ≤ δ)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    GameTheory.maximinValue (priorSimplexNeighborhood ω₀ δ) (fantope d k)
        (fun ω M ↦ traceInner (weightedCov Sigma ω) M) =
      sInf (dualEigenSum Sigma k '' priorSimplexNeighborhood ω₀ δ) := by
  simpa only [GameTheory.minimaxValue_def, ← dualEigenSum_def] using
    Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
      ⟨ω₀, self_mem_priorSimplexNeighborhood hω₀ hδ⟩ ((fantope_nonempty_iff d k).mpr hk)
      (isCompact_fantope d k) (fun M _ ↦ bddBelow_prior_slice Sigma ω₀ δ M)
      (fun M _ ↦ (continuous_prior_left Sigma M).continuousOn)
      (fun M _ ↦ (priorWeightedCovLinear Sigma M).convexOn (convex_priorSimplexNeighborhood ω₀ δ))
      (fun ω _ ↦ (continuous_prior_right Sigma ω).continuousOn)
      (fun ω _ ↦ concaveOn_prior_right Sigma ω k)

/-- **Sion minimax duality (subtype form)** for prior-neighborhood Fantope StablePCA. -/
theorem iSup_iInf_traceInner_priorFantope_eq_iInf_dualEigenSum {L d k : ℕ} (hk : k ≤ d)
    {ω₀ : Fin L → ℝ} (hω₀ : ω₀ ∈ probSimplex L) {δ : ℝ} (hδ : 0 ≤ δ)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    (⨆ M : fantope d k, ⨅ ω : priorSimplexNeighborhood ω₀ δ,
        traceInner (weightedCov Sigma ω.1) M.1) =
      ⨅ ω : priorSimplexNeighborhood ω₀ δ, dualEigenSum Sigma k ω.1 := by
  rw [← sInf_image' (f := dualEigenSum Sigma k),
    ← maximinValue_priorFantope_eq_minimaxValue hk hω₀ hδ,
    GameTheory.maximinValue_def, sSup_image']
  exact iSup_congr fun M ↦ (sInf_image' (f := fun ω ↦ traceInner (weightedCov Sigma ω) M.1)).symm

/-- **Existence of primal and dual optimizers** for prior-neighborhood Fantope StablePCA. -/
theorem exists_optimal_priorFantope_and_dual {L d k : ℕ} (hk : k ≤ d)
    {ω₀ : Fin L → ℝ} (hω₀ : ω₀ ∈ probSimplex L) {δ : ℝ} (hδ : 0 ≤ δ)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    ∃ MStar ∈ fantope d k, ∃ ωStar ∈ priorSimplexNeighborhood ω₀ δ,
      (∀ M ∈ fantope d k,
        (⨅ ω : priorSimplexNeighborhood ω₀ δ, traceInner (weightedCov Sigma ω.1) M) ≤
          ⨅ ω : priorSimplexNeighborhood ω₀ δ, traceInner (weightedCov Sigma ω.1) MStar) ∧
      (∀ ω ∈ priorSimplexNeighborhood ω₀ δ,
        dualEigenSum Sigma k ωStar ≤ dualEigenSum Sigma k ω) ∧
      (⨅ ω : priorSimplexNeighborhood ω₀ δ, traceInner (weightedCov Sigma ω.1) MStar) =
        dualEigenSum Sigma k ωStar := by
  have hself := self_mem_priorSimplexNeighborhood hω₀ hδ
  have hX_ne : (priorSimplexNeighborhood ω₀ δ).Nonempty := ⟨ω₀, hself⟩
  obtain ⟨MStar, hMStar, hMStar_sInf, hmaximin_eq⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn hX_ne
      ((fantope_nonempty_iff d k).mpr hk) (isCompact_fantope d k)
      (fun M _ ↦ bddBelow_prior_slice Sigma ω₀ δ M)
      (fun M _ ↦ (continuous_prior_left Sigma M).continuousOn.lowerSemicontinuousOn)
      (fun M _ ↦ ((priorWeightedCovLinear Sigma M).convexOn
        (convex_priorSimplexNeighborhood ω₀ δ)).quasiconvexOn)
      (fun ω _ ↦ (continuous_prior_right Sigma ω).continuousOn.upperSemicontinuousOn)
      (fun ω _ ↦ (concaveOn_prior_right Sigma ω k).quasiconcaveOn)
  obtain ⟨ωStar, hωStar, hωStar_min⟩ := (isCompact_priorSimplexNeighborhood ω₀ δ).exists_isMinOn
    hX_ne (continuous_dualEigenSum Sigma k).continuousOn
  have hωStar_val : sInf (dualEigenSum Sigma k '' priorSimplexNeighborhood ω₀ δ) =
      dualEigenSum Sigma k ωStar := le_antisymm
    (csInf_le ⟨_, by rintro _ ⟨_, hω, rfl⟩; exact hωStar_min hω⟩ ⟨ωStar, hωStar, rfl⟩)
    (le_csInf (hX_ne.image _) (by rintro _ ⟨_, hω, rfl⟩; exact hωStar_min hω))
  refine ⟨MStar, hMStar, ωStar, hωStar, fun M hM ↦ ?_, fun _ hω ↦ hωStar_min hω, ?_⟩
  · rw [← sInf_image' (f := fun ω ↦ traceInner (weightedCov Sigma ω) M),
      ← sInf_image' (f := fun ω ↦ traceInner (weightedCov Sigma ω) MStar),
      hMStar_sInf, ← hmaximin_eq, GameTheory.maximinValue_def]
    refine le_csSup ⟨dualEigenSum Sigma k ω₀, fun _ ⟨N, hN, h⟩ ↦ h ▸ ?_⟩ ⟨M, hM, rfl⟩
    exact (csInf_le (bddBelow_prior_slice Sigma ω₀ δ N) ⟨ω₀, hself, rfl⟩).trans
      (traceInner_weightedCov_le_dualEigenSum Sigma ω₀ hN)
  · rw [← sInf_image' (f := fun ω ↦ traceInner (weightedCov Sigma ω) MStar),
      hMStar_sInf, ← hωStar_val]; simp only [GameTheory.minimaxValue_def, ← dualEigenSum_def]

/-! ### 2. SquaredPCA (`\label{eq: squaredPCA}`) -/

/-- Worst-case squared reconstruction error over $\mathcal{C}$ (`\label{eq: squaredPCA}`). -/
@[expose] noncomputable def squaredPCAObj {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ))
    (P : Matrix (Fin d) (Fin d) ℝ) : ℝ := ⨆ Q : uncertaintyClass T, ∫ x, vecReconErrorSq P x ∂Q.1
/-- Definitional equation for `squaredPCAObj`. -/
theorem squaredPCAObj_def {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ))
    (P : Matrix (Fin d) (Fin d) ℝ) : squaredPCAObj T P =
      ⨆ Q : uncertaintyClass T, ∫ x, vecReconErrorSq P x ∂Q.1 := rfl

/-- Worst-case squared reconstruction error across the `L` sources (`\label{eq: squaredPCA}`). -/
@[expose] noncomputable def squaredPCASourceObj {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ))
    (P : Matrix (Fin d) (Fin d) ℝ) : ℝ := ⨆ l : Fin L, ∫ x, vecReconErrorSq P x ∂(T l)
/-- Definitional equation for `squaredPCASourceObj`. -/
theorem squaredPCASourceObj_def {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ))
    (P : Matrix (Fin d) (Fin d) ℝ) : squaredPCASourceObj T P =
      ⨆ l : Fin L, ∫ x, vecReconErrorSq P x ∂(T l) := rfl

/-- The second-moment matrix `secondMomentMatrix μ` is symmetric. -/
theorem isSymm_secondMomentMatrix {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    (secondMomentMatrix μ).IsSymm := by ext i j; simp [mul_comm]

/-- Mixture measure at a standard simplex vertex `Pi.single l 1` equals `T l`. -/
theorem sourceMixtureMeasure_single {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) (l : Fin L) :
    sourceMixtureMeasure T (Pi.single l (1 : ℝ)) = T l := by
  rw [sourceMixtureMeasure_def, Finset.sum_eq_single l]; · simp
  · intro r _ hrl; simp [hrl]
  · simp

/-- Every individual source measure `T l` belongs to `uncertaintyClass T`. -/
theorem mem_uncertaintyClass_source {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) (l : Fin L) :
    T l ∈ uncertaintyClass T :=
  ⟨Pi.single l 1, single_mem_probSimplex l, (sourceMixtureMeasure_single T l).symm⟩

/-- Pointwise `vecReconErrorSq P` is integrable when second moments of `μ` are integrable. -/
theorem integrable_vecReconErrorSq {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hint : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i * x j) μ)
    (P : Matrix (Fin d) (Fin d) ℝ) : Integrable (vecReconErrorSq P) μ := by
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hterm : (fun x : Fin d → ℝ ↦ (x i - (P *ᵥ x) i) ^ 2) = fun x ↦ x i * x i -
      2 * ∑ j : Fin d, P i j * (x i * x j) +
      ∑ j : Fin d, ∑ m : Fin d, (P i j * P i m) * (x j * x m) := by
    ext x; change (x i - ∑ j, P i j * x j) ^ 2 = _
    have h1 : 2 * x i * ∑ j, P i j * x j = 2 * ∑ j, P i j * (x i * x j) := by
      rw [mul_assoc, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ j, P i j * x j) ^ 2 = ∑ j, ∑ m, P i j * P i m * (x j * x m) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [sub_sq, sq (x i), h1, h2]
  rw [hterm]; exact ((hint i i).sub ((integrable_finsetSum _ fun j _ ↦
    (hint i j).const_mul (P i j)).const_mul 2)).add (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun m _ ↦ (hint j m).const_mul (P i j * P i m))

/-- Linearity of expected squared reconstruction error under nonnegative source weights. -/
theorem integral_vecReconErrorSq_sourceMixtureMeasure {L d : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) {ω : Fin L → ℝ} (hω : ∀ l, 0 ≤ ω l)
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    (P : Matrix (Fin d) (Fin d) ℝ) : ∫ x, vecReconErrorSq P x ∂(sourceMixtureMeasure T ω) =
      ∑ l : Fin L, ω l * ∫ x, vecReconErrorSq P x ∂(T l) := by
  rw [sourceMixtureMeasure_def, MeasureTheory.integral_finsetSum_measure
    (fun l _ ↦ (integrable_vecReconErrorSq (hint l) P).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [MeasureTheory.integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hω l)]

/-- For `P ∈ rankKProjectors d k`, expected squared reconstruction error under `μ` equals
`(secondMomentMatrix μ).trace - traceInner (secondMomentMatrix μ) P`. -/
theorem integral_vecReconErrorSq_eq_trace_sub_traceInner {d k : ℕ} {μ : Measure (Fin d → ℝ)}
    (hint : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i * x j) μ)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    ∫ x, vecReconErrorSq P x ∂μ =
      (secondMomentMatrix μ).trace - traceInner (secondMomentMatrix μ) P := by
  have hpt : vecReconErrorSq P = fun x : Fin d → ℝ ↦
      (∑ i : Fin d, x i * x i) - ∑ i : Fin d, ∑ j : Fin d, (x i * x j) * P i j := by
    ext x; have := dotProduct_sub_vecReconErrorSq_eq_traceInner hP x
    have htr : traceInner (Matrix.vecMulVec x x) P = ∑ i, ∑ j, (x i * x j) * P i j := by
      rw [traceInner_apply]; simp [Matrix.vecMulVec_apply]
    linarith [show dotProduct x x = ∑ i : Fin d, x i * x i from rfl]
  have hint_P : Integrable (fun x : Fin d → ℝ ↦ ∑ i, ∑ j, (x i * x j) * P i j) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const (P i j)
  rw [hpt, MeasureTheory.integral_sub (integrable_finsetSum _ fun i _ ↦ hint i i) hint_P]
  congr 1
  · rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i i, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ (secondMomentMatrix_apply μ i i).symm
  · rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint i j).mul_const (P i j), traceInner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint i j).mul_const (P i j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [MeasureTheory.integral_mul_const, secondMomentMatrix_apply]

/-- Expected squared reconstruction error equals `expectedReconError (secondMomentMatrix μ) P`. -/
theorem integral_vecReconErrorSq_eq_expectedReconError {d k : ℕ} {μ : Measure (Fin d → ℝ)}
    (hint : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i * x j) μ)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    ∫ x, vecReconErrorSq P x ∂μ = expectedReconError (secondMomentMatrix μ) P := by
  rw [integral_vecReconErrorSq_eq_trace_sub_traceInner hint hP,
    expectedReconError_eq_trace_sub_explainedVariance (isSymm_secondMomentMatrix μ) hP,
    explainedVariance_def]

private lemma iSup_uncertaintyClass_eq_iSup_source {L d : ℕ} (hL : 0 < L)
    (T : Fin L → Measure (Fin d → ℝ)) (f : Measure (Fin d → ℝ) → ℝ)
    (hconvex : ∀ ω ∈ probSimplex L, f (sourceMixtureMeasure T ω) ≤ ∑ l : Fin L, ω l * f (T l)) :
    (⨆ Q : uncertaintyClass T, f Q.1) = ⨆ l : Fin L, f (T l) := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  have : Nonempty (uncertaintyClass T) := ⟨⟨T ⟨0, hL⟩, mem_uncertaintyClass_source T ⟨0, hL⟩⟩⟩
  have hle_src : ∀ ω ∈ probSimplex L, f (sourceMixtureMeasure T ω) ≤ ⨆ l : Fin L, f (T l) := by
    intro ω hω; have hωc := mem_probSimplex_iff_coords.mp hω
    calc f (sourceMixtureMeasure T ω) ≤ ∑ l : Fin L, ω l * f (T l) := hconvex ω hω
      _ ≤ ∑ l : Fin L, ω l * (⨆ r : Fin L, f (T r)) := Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range fun r ↦ f (T r)) l) (hωc.1 l)
      _ = ⨆ r : Fin L, f (T r) := by rw [← Finset.sum_mul, hωc.2, one_mul]
  have hbdd : BddAbove (Set.range fun Q : uncertaintyClass T ↦ f Q.1) := ⟨⨆ l : Fin L, f (T l),
    by rintro _ ⟨⟨Q, ω, hω, hQ⟩, rfl⟩; change f Q ≤ _; rw [hQ]; exact hle_src ω hω⟩
  exact le_antisymm
    (ciSup_le fun Q ↦ by rcases Q.2 with ⟨ω, hω, hQ⟩; rw [hQ]; exact hle_src ω hω)
    (ciSup_le fun l ↦ le_ciSup hbdd ⟨T l, mem_uncertaintyClass_source T l⟩)

/-- **SquaredPCA source-extreme equivalence (`\label{eq: squaredPCA}`)**:
`squaredPCAObj T P = squaredPCASourceObj T P`. -/
theorem squaredPCAObj_eq_iSup_source {L d : ℕ} (hL : 0 < L) (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    (P : Matrix (Fin d) (Fin d) ℝ) : squaredPCAObj T P = squaredPCASourceObj T P :=
  iSup_uncertaintyClass_eq_iSup_source hL T (fun μ ↦ ∫ x, vecReconErrorSq P x ∂μ) fun _ hω ↦
    (integral_vecReconErrorSq_sourceMixtureMeasure T
      (mem_probSimplex_iff_coords.mp hω).1 hint P).le

/-- Minimizer equivalence for SquaredPCA (`\label{eq: squaredPCA}`) over `rankKProjectors d k`. -/
theorem isMinOn_squaredPCAObj_iff {L d k : ℕ} (hL : 0 < L) (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    (P : Matrix (Fin d) (Fin d) ℝ) : IsMinOn (squaredPCAObj T) (rankKProjectors d k) P ↔
      IsMinOn (squaredPCASourceObj T) (rankKProjectors d k) P := by
  rw [show squaredPCAObj T = squaredPCASourceObj T from
    funext fun Q ↦ squaredPCAObj_eq_iSup_source hL T hint Q]

/-! ### 3. FairPCA (`\label{eq: fairPCA}`) and Lemma 3 (`\label{lemma: fairpca equiv}`) -/

/-- Ky Fan top-`k` Fantope support value $\sup_{M \in \mathcal{F}^k} \langle A, M \rangle$. -/
@[expose] noncomputable def topKEigenSum {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun M ↦ traceInner A M) '' fantope d k)
/-- Definitional equation for `topKEigenSum`. -/
theorem topKEigenSum_def {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    topKEigenSum k A = sSup ((fun M ↦ traceInner A M) '' fantope d k) := rfl

/-- By Ky Fan's variational principle, `topKEigenSum k A` equals the top-`k` eigenvalue sum. -/
theorem topKEigenSum_eq_sum_top_eigenvalues {d k : ℕ} {A U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (heig : Matrix.IsSortedEigenDecomp A lam U) (hk : k ≤ d) :
    topKEigenSum k A = ∑ i : Fin k, lam (Fin.castLE hk i) :=
  sSup_traceInner_fantope_eq_sum_top_eigenvalues heig hk

/-- Bridge between `topKEigenSum` on `weightedCov Sigma ω` and `dualEigenSum Sigma k ω`. -/
theorem topKEigenSum_weightedCov_eq_dualEigenSum {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (ω : Fin L → ℝ) :
    topKEigenSum k (weightedCov Sigma ω) = dualEigenSum Sigma k ω := rfl

/-- Evaluating `dualEigenSum Sigma k` at `Pi.single l 1` yields `topKEigenSum k (Sigma l)`. -/
@[simp, grind =]
theorem dualEigenSum_single {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (l : Fin L) : dualEigenSum Sigma k (Pi.single l (1 : ℝ)) = topKEigenSum k (Sigma l) :=
  by rw [← topKEigenSum_weightedCov_eq_dualEigenSum, weightedCov_single]

/-- Optimal rank-`k` squared reconstruction error of `μ`:
`⨅ P' : rankKProjectors d k, ∫ x, vecReconErrorSq P'.1 x ∂μ = Tr(Σ_μ) - topKEigenSum k Σ_μ`. -/
theorem iInf_rankKProjectors_vecReconErrorSq_eq {d k : ℕ} (hk : k ≤ d) {μ : Measure (Fin d → ℝ)}
    (hint : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i * x j) μ) :
    (⨅ P' : rankKProjectors d k, ∫ x, vecReconErrorSq P'.1 x ∂μ) =
      (secondMomentMatrix μ).trace - topKEigenSum k (secondMomentMatrix μ) := by
  obtain ⟨lam, U, heig⟩ :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_secondMomentMatrix μ)).exists_isSortedEigenDecomp
  have htop : topKEigenSum k (secondMomentMatrix μ) = ∑ i : Fin k, lam (Fin.castLE hk i) :=
    topKEigenSum_eq_sum_top_eigenvalues heig hk
  have hPU_mem : topKProjector k U ∈ rankKProjectors d k :=
    topKProjector_mem_rankKProjectors hk (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have : Nonempty (rankKProjectors d k) := ⟨⟨topKProjector k U, hPU_mem⟩⟩
  have hlow : ∀ P' : rankKProjectors d k, (secondMomentMatrix μ).trace -
      topKEigenSum k (secondMomentMatrix μ) ≤ ∫ x, vecReconErrorSq P'.1 x ∂μ := fun P' ↦ by
    rw [integral_vecReconErrorSq_eq_trace_sub_traceInner hint P'.2, htop]
    exact sub_le_sub_left (traceInner_le_sum_top_eigenvalues_of_mem_fantope heig
      (rankKProjectors_subset_fantope d k P'.2) hk) _
  have hbdd : BddBelow (Set.range fun P' : rankKProjectors d k ↦
      ∫ x, vecReconErrorSq P'.1 x ∂μ) := ⟨_, by rintro _ ⟨P', rfl⟩; exact hlow P'⟩
  exact le_antisymm ((ciInf_le hbdd ⟨topKProjector k U, hPU_mem⟩).trans_eq (by
    rw [integral_vecReconErrorSq_eq_trace_sub_traceInner hint hPU_mem, htop,
      traceInner_topKProjector_eq_sum_top_eigenvalues heig hk])) (le_ciInf hlow)

/-- Second-moment integrability for a source mixture `sourceMixtureMeasure T ω`. -/
theorem integrable_mul_sourceMixtureMeasure {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ))
    (ω : Fin L → ℝ) (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    (i j : Fin d) : Integrable (fun x : Fin d → ℝ ↦ x i * x j) (sourceMixtureMeasure T ω) := by
  rw [sourceMixtureMeasure_def]
  exact integrable_finsetSum_measure.mpr fun l _ ↦ (hint l i j).smul_measure ENNReal.ofReal_ne_top

/-- Second-moment matrix of a nonnegative source mixture equals `weightedCov Sigma ω`. -/
theorem secondMomentMatrix_sourceMixtureMeasure {L d : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) {ω : Fin L → ℝ} (hω : ∀ l, 0 ≤ ω l)
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l)) :
    secondMomentMatrix (sourceMixtureMeasure T ω) =
      weightedCov (fun l ↦ secondMomentMatrix (T l)) ω := by
  ext i j; rw [secondMomentMatrix_apply, weightedCov_apply, sourceMixtureMeasure_def,
    MeasureTheory.integral_finsetSum_measure
      (fun l _ ↦ (hint l i j).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [MeasureTheory.integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hω l),
      secondMomentMatrix_apply]

/-- FairPCA reconstruction-error regret (`\label{eq: fairPCA}`) of `P` under `μ`. -/
@[expose] noncomputable def fairRegret {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : ℕ)
    (P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∫ x, vecReconErrorSq P x ∂μ) - ⨅ P' : rankKProjectors d k, ∫ x, vecReconErrorSq P'.1 x ∂μ
/-- Definitional equation for `fairRegret`. -/
theorem fairRegret_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (k : ℕ) (P : Matrix (Fin d) (Fin d) ℝ) :
    fairRegret μ k P = (∫ x, vecReconErrorSq P x ∂μ) -
      ⨅ P' : rankKProjectors d k, ∫ x, vecReconErrorSq P'.1 x ∂μ := rfl

/-- FairPCA worst-case regret over `uncertaintyClass T` (`\label{eq: fairPCA}`). -/
@[expose] noncomputable def fairPCAObj {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) (k : ℕ)
    (P : Matrix (Fin d) (Fin d) ℝ) : ℝ := ⨆ Q : uncertaintyClass T, fairRegret Q.1 k P
/-- Definitional equation for `fairPCAObj`. -/
theorem fairPCAObj_def {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) (k : ℕ)
    (P : Matrix (Fin d) (Fin d) ℝ) : fairPCAObj T k P =
      ⨆ Q : uncertaintyClass T, fairRegret Q.1 k P := rfl

/-- FairPCA worst-case regret across the `L` sources (`\label{lemma: fairpca equiv}`). -/
@[expose] noncomputable def fairPCASourceObj {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) (k : ℕ)
    (P : Matrix (Fin d) (Fin d) ℝ) : ℝ := ⨆ l : Fin L, fairRegret (T l) k P
/-- Definitional equation for `fairPCASourceObj`. -/
theorem fairPCASourceObj_def {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) (k : ℕ)
    (P : Matrix (Fin d) (Fin d) ℝ) : fairPCASourceObj T k P =
      ⨆ l : Fin L, fairRegret (T l) k P := rfl

/-- For `k ≤ d` and `P ∈ rankKProjectors d k`, `fairRegret μ k P` equals
`topKEigenSum k (secondMomentMatrix μ) - traceInner (secondMomentMatrix μ) P`. -/
theorem fairRegret_eq_topKEigenSum_sub_traceInner {d k : ℕ} (hk : k ≤ d)
    {μ : Measure (Fin d → ℝ)} (hint : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i * x j) μ)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) : fairRegret μ k P =
      topKEigenSum k (secondMomentMatrix μ) - traceInner (secondMomentMatrix μ) P := by
  rw [fairRegret_def, integral_vecReconErrorSq_eq_trace_sub_traceInner hint hP,
    iInf_rankKProjectors_vecReconErrorSq_eq hk hint]; ring

/-- Convexity Jensen bound for `fairRegret` under source mixtures
(`\label{proof of lemma: fairpca equiv}`). -/
theorem fairRegret_sourceMixtureMeasure_le {L d k : ℕ} (hk : k ≤ d)
    (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L) (P : Matrix (Fin d) (Fin d) ℝ) :
    fairRegret (sourceMixtureMeasure T ω) k P ≤ ∑ l : Fin L, ω l * fairRegret (T l) k P := by
  let Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ := fun l ↦ secondMomentMatrix (T l)
  have hωc := mem_probSimplex_iff_coords.mp hω
  have hSig := secondMomentMatrix_sourceMixtureMeasure T hωc.1 hint
  have htr : (secondMomentMatrix (sourceMixtureMeasure T ω)).trace =
      ∑ l, ω l * (Sigma l).trace := by
    rw [hSig, weightedCov_def, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.trace_smul, smul_eq_mul]
  have hjensen : dualEigenSum Sigma k ω ≤ ∑ l, ω l * topKEigenSum k (Sigma l) := by
    have hcomb : ∑ l : Fin L, ω l • Pi.single l (1 : ℝ) = ω := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hmap := (convexOn_dualEigenSum Sigma k).map_sum_le
      (fun l _ ↦ hωc.1 l) hωc.2 (fun _ _ ↦ Set.mem_univ _) (p := fun l ↦ Pi.single l (1 : ℝ))
    rw [hcomb] at hmap; simpa [smul_eq_mul, dualEigenSum_single] using hmap
  have hmix : fairRegret (sourceMixtureMeasure T ω) k P =
      (∑ l, ω l * ∫ x, vecReconErrorSq P x ∂(T l)) -
        ((∑ l, ω l * (Sigma l).trace) - dualEigenSum Sigma k ω) := by
    rw [fairRegret_def, integral_vecReconErrorSq_sourceMixtureMeasure T hωc.1 hint P,
      iInf_rankKProjectors_vecReconErrorSq_eq hk (integrable_mul_sourceMixtureMeasure T ω hint),
      htr, hSig, topKEigenSum_weightedCov_eq_dualEigenSum]
  have hsrc : ∑ l, ω l * fairRegret (T l) k P =
      (∑ l, ω l * ∫ x, vecReconErrorSq P x ∂(T l)) -
        ((∑ l, ω l * (Sigma l).trace) - ∑ l, ω l * topKEigenSum k (Sigma l)) := by
    have hterm : ∀ l, ω l * fairRegret (T l) k P = ω l * (∫ x, vecReconErrorSq P x ∂(T l)) -
        (ω l * (Sigma l).trace - ω l * topKEigenSum k (Sigma l)) := fun l ↦ by
      rw [fairRegret_def, iInf_rankKProjectors_vecReconErrorSq_eq hk (hint l)]; dsimp [Sigma]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
  linarith

/-- **Lemma 3 (`\label{lemma: fairpca equiv}`)**: `fairPCAObj T k P = fairPCASourceObj T k P`. -/
theorem fairPCAObj_eq_iSup_source {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    (P : Matrix (Fin d) (Fin d) ℝ) : fairPCAObj T k P = fairPCASourceObj T k P :=
  iSup_uncertaintyClass_eq_iSup_source hL T (fun μ ↦ fairRegret μ k P)
    fun _ hω ↦ fairRegret_sourceMixtureMeasure_le hk T hint hω P

/-- Minimizer equivalence for FairPCA (`\label{lemma: fairpca equiv}`) over
`rankKProjectors d k`. -/
theorem isMinOn_fairPCAObj_iff {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    (P : Matrix (Fin d) (Fin d) ℝ) : IsMinOn (fairPCAObj T k) (rankKProjectors d k) P ↔
      IsMinOn (fairPCASourceObj T k) (rankKProjectors d k) P := by
  rw [show fairPCAObj T k = fairPCASourceObj T k from
    funext fun Q ↦ fairPCAObj_eq_iSup_source hL hk T hint Q]

/-- Two-source specialization (`L = 2`) of FairPCA (`\label{subsec: dual appendix - connection}`).
-/
theorem fairPCAObj_fin_two {d k : ℕ} (hk : k ≤ d) (T : Fin 2 → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    (P : Matrix (Fin d) (Fin d) ℝ) :
    fairPCAObj T k P = max (fairRegret (T 0) k P) (fairRegret (T 1) k P) := by
  rw [fairPCAObj_eq_iSup_source Nat.zero_lt_two hk T hint P, fairPCASourceObj_def]
  exact le_antisymm
    (ciSup_le fun l ↦ match l with | 0 => le_max_left _ _ | 1 => le_max_right _ _)
    (max_le (le_ciSup (Finite.bddAbove_range fun l : Fin 2 ↦ fairRegret (T l) k P) 0)
      (le_ciSup (Finite.bddAbove_range fun l : Fin 2 ↦ fairRegret (T l) k P) 1))

/-! ### 4. Proposition 2: Shifted-Covariance Reformulations (`\label{prop: alternative
reformulation}`) -/

/-- Shifted source covariance $\Sigma^{(l)} - \frac{\mathrm{Tr}(\Sigma^{(l)})}{k} I_d$
for SquaredPCA (`\label{prop: alternative reformulation}`). -/
@[expose] noncomputable def squaredCovShift {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (l : Fin L) : Matrix (Fin d) (Fin d) ℝ :=
  Sigma l - ((Sigma l).trace / (k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
/-- Definitional equation for `squaredCovShift`. -/
theorem squaredCovShift_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ)
    (l : Fin L) : squaredCovShift Sigma k l =
      Sigma l - ((Sigma l).trace / (k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Shifted source covariance $\Sigma^{(l)} - \frac{1}{k}\left(\sum_{i=1}^k
\lambda_i^{(l)}\right) I_d$ for FairPCA (`\label{prop: alternative reformulation}`). -/
@[expose] noncomputable def fairCovShift {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (l : Fin L) : Matrix (Fin d) (Fin d) ℝ :=
  Sigma l - (topKEigenSum k (Sigma l) / (k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
/-- Definitional equation for `fairCovShift`. -/
theorem fairCovShift_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ)
    (l : Fin L) : fairCovShift Sigma k l =
      Sigma l - (topKEigenSum k (Sigma l) / (k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

private lemma isSymm_sub_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (c : ℝ) :
    (A - c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA.eq]

/-- Symmetry preservation for `squaredCovShift`. -/
theorem isSymm_squaredCovShift {L d : ℕ} {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l, (Sigma l).IsSymm) (k : ℕ) (l : Fin L) :
    (squaredCovShift Sigma k l).IsSymm := isSymm_sub_smul_one (hSigma l) _

/-- Symmetry preservation for `fairCovShift`. -/
theorem isSymm_fairCovShift {L d : ℕ} {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l, (Sigma l).IsSymm) (k : ℕ) (l : Fin L) :
    (fairCovShift Sigma k l).IsSymm := isSymm_sub_smul_one (hSigma l) _

/-- Eigenvalue-sum form of `squaredCovShift` (`\label{prop: alternative reformulation}`). -/
theorem squaredCovShift_eq_sum_eigenvalues {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) {l : Fin L}
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (Sigma l) lam U) : squaredCovShift Sigma k l =
      Sigma l - ((∑ i : Fin d, lam i) / (k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [squaredCovShift_def, sum_eigenvalues_eq_trace_of_isSortedEigenDecomp heig]

/-- Eigenvalue-sum form of `fairCovShift` (`\label{prop: alternative reformulation}`). -/
theorem fairCovShift_eq_sum_top_eigenvalues {L d k : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) {l : Fin L} {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hk : k ≤ d)
    (heig : Matrix.IsSortedEigenDecomp (Sigma l) lam U) : fairCovShift Sigma k l =
      Sigma l - ((∑ i : Fin k, lam (Fin.castLE hk i)) / (k : ℝ)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [fairCovShift_def, topKEigenSum_eq_sum_top_eigenvalues heig hk]

private lemma traceInner_sub_smul_one_of_mem_rankKProjectors {d k : ℕ} (hk0 : 0 < k)
    (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rankKProjectors d k) :
    traceInner (A - (c / (k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) P = traceInner A P - c := by
  have htr1 : traceInner (1 : Matrix (Fin d) (Fin d) ℝ) P = (k : ℝ) := by
    rw [traceInner_eq_trace_transpose_mul, Matrix.transpose_one, Matrix.one_mul,
      trace_of_mem_rankKProjectors hP]
  rw [traceInner_sub_left, traceInner_smul_left, htr1,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hk0).ne']

private lemma iSup_neg_eq_neg_iInf {ι : Type*} [Nonempty ι] [Finite ι] (f : ι → ℝ) :
    (⨆ i : ι, (-f i)) = -⨅ i : ι, f i := by
  refine le_antisymm (ciSup_le fun i ↦ neg_le_neg (ciInf_le (Finite.bddBelow_range _) i)) ?_
  rw [neg_le]
  exact le_ciInf fun i ↦ neg_le.mp (le_ciSup (Finite.bddAbove_range (fun j : ι ↦ -f j)) i)

private lemma isMinOn_iff_isMaxOn_of_eq_neg {α : Type*} (s : Set α) (f g : α → ℝ) {a : α}
    (ha : a ∈ s) (h : ∀ x ∈ s, f x = -g x) : IsMinOn f s a ↔ IsMaxOn g s a :=
  ⟨fun hmin b hb ↦ by
    have h1 : f a ≤ f b := hmin hb; rw [h a ha, h b hb] at h1; change g b ≤ g a; linarith,
   fun hmax b hb ↦ by change f a ≤ f b; rw [h a ha, h b hb]; exact neg_le_neg (hmax hb)⟩

/-- **Proposition 2 (SquaredPCA value identity, `\label{prop: alternative reformulation}`)**:
`squaredPCAObj T P = -worstCaseExplainedVar (squaredCovShift Sigma k) P`. -/
theorem squaredPCAObj_eq_neg_worstCaseExplainedVar {L d k : ℕ} (hL : 0 < L) (hk0 : 0 < k)
    (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) : squaredPCAObj T P =
      -worstCaseExplainedVar (squaredCovShift (fun l ↦ secondMomentMatrix (T l)) k) P := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [squaredPCAObj_eq_iSup_source hL T hint P, squaredPCASourceObj_def, worstCaseExplainedVar_def,
    ← iSup_neg_eq_neg_iInf]
  refine iSup_congr fun l ↦ ?_
  rw [integral_vecReconErrorSq_eq_trace_sub_traceInner (hint l) hP, squaredCovShift_def,
    traceInner_sub_smul_one_of_mem_rankKProjectors hk0 _ _ hP]; ring

/-- **Proposition 2 (SquaredPCA optimality equivalence)**. -/
theorem isMinOn_squaredPCAObj_iff_isMaxOn_worstCaseExplainedVar {L d k : ℕ}
    (hL : 0 < L) (hk0 : 0 < k) (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    IsMinOn (squaredPCAObj T) (rankKProjectors d k) P ↔
      IsMaxOn (worstCaseExplainedVar (squaredCovShift (fun l ↦ secondMomentMatrix (T l)) k))
        (rankKProjectors d k) P :=
  isMinOn_iff_isMaxOn_of_eq_neg (rankKProjectors d k) _ _ hP fun _ hQ ↦
    squaredPCAObj_eq_neg_worstCaseExplainedVar hL hk0 T hint hQ

/-- **Proposition 2 (SquaredPCA simplex-sum minimax form)**. -/
theorem isMinOn_squaredPCAObj_iff_iInf_sum {L d k : ℕ} (hL : 0 < L) (hk0 : 0 < k)
    (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    IsMinOn (squaredPCAObj T) (rankKProjectors d k) P ↔
      IsMaxOn (fun Q ↦ ⨅ ω : probSimplex L, ∑ l : Fin L,
        ω.1 l * traceInner (squaredCovShift (fun r ↦ secondMomentMatrix (T r)) k l) Q)
        (rankKProjectors d k) P := by
  simp_rw [← traceInner_weightedCov_left, iInf_traceInner_weightedCov_eq_worstCaseExplainedVar hL]
  exact isMinOn_squaredPCAObj_iff_isMaxOn_worstCaseExplainedVar hL hk0 T hint hP

/-- **Proposition 2 (FairPCA value identity, `\label{prop: alternative reformulation}`)**:
`fairPCAObj T k P = -worstCaseExplainedVar (fairCovShift Sigma k) P`. -/
theorem fairPCAObj_eq_neg_worstCaseExplainedVar {L d k : ℕ}
    (hL : 0 < L) (hk0 : 0 < k) (hk : k ≤ d) (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) : fairPCAObj T k P =
      -worstCaseExplainedVar (fairCovShift (fun l ↦ secondMomentMatrix (T l)) k) P := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [fairPCAObj_eq_iSup_source hL hk T hint P, fairPCASourceObj_def, worstCaseExplainedVar_def,
    ← iSup_neg_eq_neg_iInf]
  refine iSup_congr fun l ↦ ?_
  rw [fairRegret_eq_topKEigenSum_sub_traceInner hk (hint l) hP, fairCovShift_def,
    traceInner_sub_smul_one_of_mem_rankKProjectors hk0 _ _ hP]; ring

/-- **Proposition 2 (FairPCA optimality equivalence)**. -/
theorem isMinOn_fairPCAObj_iff_isMaxOn_worstCaseExplainedVar {L d k : ℕ}
    (hL : 0 < L) (hk0 : 0 < k) (hk : k ≤ d) (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    IsMinOn (fairPCAObj T k) (rankKProjectors d k) P ↔
      IsMaxOn (worstCaseExplainedVar (fairCovShift (fun l ↦ secondMomentMatrix (T l)) k))
        (rankKProjectors d k) P :=
  isMinOn_iff_isMaxOn_of_eq_neg (rankKProjectors d k) _ _ hP fun _ hQ ↦
    fairPCAObj_eq_neg_worstCaseExplainedVar hL hk0 hk T hint hQ

/-- **Proposition 2 (FairPCA simplex-sum minimax form)**. -/
theorem isMinOn_fairPCAObj_iff_iInf_sum {L d k : ℕ} (hL : 0 < L) (hk0 : 0 < k) (hk : k ≤ d)
    (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    IsMinOn (fairPCAObj T k) (rankKProjectors d k) P ↔
      IsMaxOn (fun Q ↦ ⨅ ω : probSimplex L, ∑ l : Fin L,
        ω.1 l * traceInner (fairCovShift (fun r ↦ secondMomentMatrix (T r)) k l) Q)
        (rankKProjectors d k) P := by
  simp_rw [← traceInner_weightedCov_left, iInf_traceInner_weightedCov_eq_worstCaseExplainedVar hL]
  exact isMinOn_fairPCAObj_iff_isMaxOn_worstCaseExplainedVar hL hk0 hk T hint hP

/-! ### 5. Fantope Relaxations and Algorithm 3 (`\label{eq: squaredpca - fantope}`,
`\label{eq: fairpca - fantope}`, `\label{algo: mp-alter}`) -/

/-- Averaged Fantope iterate $\widehat{M}_T^{\mathrm{sq}}$ of Algorithm 3. -/
@[expose] noncomputable def squaredPcaAvgM {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  stablePcaAvgM (squaredCovShift Sigma k) k ηM ηω T

/-- Projected rank-`k` output $\widehat{P}_T^{\mathrm{sq}}$ of Algorithm 3. -/
@[expose] noncomputable def squaredPcaProjM {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  stablePcaProjM (squaredCovShift Sigma k) k ηM ηω T

/-- Projection certificate $\tau^{\mathrm{sq}}$ of Algorithm 3 (`\label{algo: mp-alter}`). -/
@[expose] noncomputable def squaredPcaCert {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : ℝ := stablePcaCert (squaredCovShift Sigma k) k ηM ηω T

/-- Averaged Fantope iterate $\widehat{M}_T^{\mathrm{fair}}$ of Algorithm 3. -/
@[expose] noncomputable def fairPcaAvgM {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  stablePcaAvgM (fairCovShift Sigma k) k ηM ηω T

/-- Projected rank-`k` output $\widehat{P}_T^{\mathrm{fair}}$ of Algorithm 3. -/
@[expose] noncomputable def fairPcaProjM {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  stablePcaProjM (fairCovShift Sigma k) k ηM ηω T

/-- Projection certificate $\tau^{\mathrm{fair}}$ of Algorithm 3 (`\label{algo: mp-alter}`). -/
@[expose] noncomputable def fairPcaCert {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ηM ηω : ℝ) (T : ℕ) : ℝ := stablePcaCert (fairCovShift Sigma k) k ηM ηω T

/-- Rank-`k` projector feasibility of `squaredPcaProjM`. -/
theorem squaredPcaProjM_mem_rankKProjectors {L d k : ℕ} (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ηM ηω : ℝ) (T : ℕ) :
    squaredPcaProjM Sigma k ηM ηω T ∈ rankKProjectors d k :=
  stablePcaProjM_mem_rankKProjectors hk (squaredCovShift Sigma k) ηM ηω T

/-- Rank-`k` projector feasibility of `fairPcaProjM`. -/
theorem fairPcaProjM_mem_rankKProjectors {L d k : ℕ} (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ηM ηω : ℝ) (T : ℕ) :
    fairPcaProjM Sigma k ηM ηω T ∈ rankKProjectors d k :=
  stablePcaProjM_mem_rankKProjectors hk (fairCovShift Sigma k) ηM ηω T

/-- Sion minimax duality for Fantope-relaxed SquaredPCA (`\label{eq: squaredpca - fantope}`). -/
theorem iSup_iInf_squaredCovShift_fantope_eq {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    (⨆ M : fantope d k, ⨅ ω : probSimplex L,
        traceInner (weightedCov (squaredCovShift Sigma k) ω.1) M.1) =
      ⨅ ω : probSimplex L, dualEigenSum (squaredCovShift Sigma k) k ω.1 :=
  iSup_iInf_traceInner_fantope_eq_iInf_dualEigenSum hL hk (squaredCovShift Sigma k)

/-- Sion minimax duality for Fantope-relaxed FairPCA (`\label{eq: fairpca - fantope}`). -/
theorem iSup_iInf_fairCovShift_fantope_eq {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    (⨆ M : fantope d k, ⨅ ω : probSimplex L,
        traceInner (weightedCov (fairCovShift Sigma k) ω.1) M.1) =
      ⨅ ω : probSimplex L, dualEigenSum (fairCovShift Sigma k) k ω.1 :=
  iSup_iInf_traceInner_fantope_eq_iInf_dualEigenSum hL hk (fairCovShift Sigma k)

/-- **Algorithm 3 Fantope convergence rate for SquaredPCA**. -/
theorem squaredPca_mirrorProx_opt_gap {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l, (Sigma l).IsSymm) :
    let SigmaSq := squaredCovShift Sigma k
    let Mhat := squaredPcaAvgM Sigma k (stablePcaStepM SigmaSq k) (stablePcaStepOmega SigmaSq k) T
    0 ≤ (⨆ M : fantope d k, worstCaseExplainedVar SigmaSq M.1) -
        worstCaseExplainedVar SigmaSq Mhat ∧
      (⨆ M : fantope d k, worstCaseExplainedVar SigmaSq M.1) -
          worstCaseExplainedVar SigmaSq Mhat ≤
        8 * maxSourceOpNorm SigmaSq * (k : ℝ) *
          Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ) :=
  stablePca_mirrorProx_opt_gap hL hk0 hkd hT (isSymm_squaredCovShift hSigma k)

/-- **Algorithm 3 rank-`k` optimality gap for SquaredPCA** (`\label{algo: mp-alter}`). -/
theorem squaredPcaProjM_opt_gap_le {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l, (Sigma l).IsSymm) :
    let SigmaSq := squaredCovShift Sigma k
    let ηM := stablePcaStepM SigmaSq k; let ηω := stablePcaStepOmega SigmaSq k
    0 ≤ (⨆ Q : rankKProjectors d k, worstCaseExplainedVar SigmaSq Q.1) -
        worstCaseExplainedVar SigmaSq (squaredPcaProjM Sigma k ηM ηω T) ∧
      (⨆ Q : rankKProjectors d k, worstCaseExplainedVar SigmaSq Q.1) -
          worstCaseExplainedVar SigmaSq (squaredPcaProjM Sigma k ηM ηω T) ≤
        8 * maxSourceOpNorm SigmaSq * (k : ℝ) *
            Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ) +
          squaredPcaCert Sigma k ηM ηω T :=
  stablePcaProjM_opt_gap_le hL hk0 hkd hT (isSymm_squaredCovShift hSigma k)

/-- **Algorithm 3 Fantope convergence rate for FairPCA** (`\label{eq: fairpca - fantope}`). -/
theorem fairPca_mirrorProx_opt_gap {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l, (Sigma l).IsSymm) :
    let SigmaFair := fairCovShift Sigma k
    let Mhat := fairPcaAvgM Sigma k (stablePcaStepM SigmaFair k)
      (stablePcaStepOmega SigmaFair k) T
    0 ≤ (⨆ M : fantope d k, worstCaseExplainedVar SigmaFair M.1) -
        worstCaseExplainedVar SigmaFair Mhat ∧
      (⨆ M : fantope d k, worstCaseExplainedVar SigmaFair M.1) -
          worstCaseExplainedVar SigmaFair Mhat ≤
        8 * maxSourceOpNorm SigmaFair * (k : ℝ) *
          Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ) :=
  stablePca_mirrorProx_opt_gap hL hk0 hkd hT (isSymm_fairCovShift hSigma k)

/-- **Algorithm 3 rank-`k` optimality gap for FairPCA** (`\label{algo: mp-alter}`). -/
theorem fairPcaProjM_opt_gap_le {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l, (Sigma l).IsSymm) :
    let SigmaFair := fairCovShift Sigma k
    let ηM := stablePcaStepM SigmaFair k; let ηω := stablePcaStepOmega SigmaFair k
    0 ≤ (⨆ Q : rankKProjectors d k, worstCaseExplainedVar SigmaFair Q.1) -
        worstCaseExplainedVar SigmaFair (fairPcaProjM Sigma k ηM ηω T) ∧
      (⨆ Q : rankKProjectors d k, worstCaseExplainedVar SigmaFair Q.1) -
          worstCaseExplainedVar SigmaFair (fairPcaProjM Sigma k ηM ηω T) ≤
        8 * maxSourceOpNorm SigmaFair * (k : ℝ) *
            Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ) +
          fairPcaCert Sigma k ηM ηω T :=
  stablePcaProjM_opt_gap_le hL hk0 hkd hT (isSymm_fairCovShift hSigma k)

private lemma obj_sub_iInf_eq_iSup_sub_of_eq_neg {L d k : ℕ} (hL : 0 < L)
    (obj : Matrix (Fin d) (Fin d) ℝ → ℝ) (SigmaShift : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (heq : ∀ P ∈ rankKProjectors d k, obj P = -worstCaseExplainedVar SigmaShift P)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    obj P - (⨅ Q : rankKProjectors d k, obj Q.1) =
      (⨆ Q : rankKProjectors d k, worstCaseExplainedVar SigmaShift Q.1) -
        worstCaseExplainedVar SigmaShift P := by
  have : Nonempty (rankKProjectors d k) := ⟨⟨P, hP⟩⟩
  have hbdd_sup : BddAbove (Set.range fun Q : rankKProjectors d k ↦
      worstCaseExplainedVar SigmaShift Q.1) :=
    ⟨Matrix.spectralNorm (SigmaShift ⟨0, hL⟩) * (k : ℝ), by
      rintro _ ⟨Q, rfl⟩; change worstCaseExplainedVar SigmaShift Q.1 ≤ _
      exact (worstCaseExplainedVar_le SigmaShift Q.1 ⟨0, hL⟩).trans ((le_abs_self _).trans
        (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _
          (rankKProjectors_subset_fantope d k Q.2)))⟩
  have hbdd_inf : BddBelow (Set.range fun Q : rankKProjectors d k ↦ obj Q.1) :=
    ⟨-(⨆ Q : rankKProjectors d k, worstCaseExplainedVar SigmaShift Q.1), by
      rintro _ ⟨Q, rfl⟩; change _ ≤ obj Q.1
      rw [heq Q.1 Q.2]; exact neg_le_neg (le_ciSup hbdd_sup Q)⟩
  have hinf_eq : (⨅ Q : rankKProjectors d k, obj Q.1) =
      -(⨆ Q : rankKProjectors d k, worstCaseExplainedVar SigmaShift Q.1) := by
    refine le_antisymm (le_neg.mp (ciSup_le fun Q ↦ ?_))
      (le_ciInf fun Q ↦ by rw [heq Q.1 Q.2]; exact neg_le_neg (le_ciSup hbdd_sup Q))
    have h1 := ciInf_le hbdd_inf Q; rw [heq Q.1 Q.2] at h1; linarith
  rw [heq P hP, hinf_eq]; ring

/-- Measure-level SquaredPCA objective gap bound for `squaredPcaProjM`. -/
theorem squaredPcaProjM_obj_opt_gap_le {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) (T_meas : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T_meas l)) :
    let Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ := fun l ↦ secondMomentMatrix (T_meas l)
    let SigmaSq := squaredCovShift Sigma k; let ηM := stablePcaStepM SigmaSq k
    let ηω := stablePcaStepOmega SigmaSq k; let Phat := squaredPcaProjM Sigma k ηM ηω T
    0 ≤ squaredPCAObj T_meas Phat - (⨅ Q : rankKProjectors d k, squaredPCAObj T_meas Q.1) ∧
      squaredPCAObj T_meas Phat - (⨅ Q : rankKProjectors d k, squaredPCAObj T_meas Q.1) ≤
        8 * maxSourceOpNorm SigmaSq * (k : ℝ) *
            Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ) +
          squaredPcaCert Sigma k ηM ηω T := by
  intro Sigma SigmaSq ηM ηω Phat; have hL0 : 0 < L := lt_trans Nat.zero_lt_one hL
  rw [obj_sub_iInf_eq_iSup_sub_of_eq_neg hL0 (squaredPCAObj T_meas) SigmaSq
    (fun Q hQ ↦ squaredPCAObj_eq_neg_worstCaseExplainedVar hL0 hk0 T_meas hint hQ)
    (squaredPcaProjM_mem_rankKProjectors hkd.le Sigma ηM ηω T)]
  exact squaredPcaProjM_opt_gap_le hL hk0 hkd hT (fun l ↦ isSymm_secondMomentMatrix (T_meas l))

/-- Measure-level FairPCA objective gap bound for `fairPcaProjM` (`\label{eq: fairPCA}`). -/
theorem fairPcaProjM_obj_opt_gap_le {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k) (hkd : k < d)
    (hT : 0 < T) (T_meas : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T_meas l)) :
    let Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ := fun l ↦ secondMomentMatrix (T_meas l)
    let SigmaFair := fairCovShift Sigma k; let ηM := stablePcaStepM SigmaFair k
    let ηω := stablePcaStepOmega SigmaFair k; let Phat := fairPcaProjM Sigma k ηM ηω T
    0 ≤ fairPCAObj T_meas k Phat - (⨅ Q : rankKProjectors d k, fairPCAObj T_meas k Q.1) ∧
      fairPCAObj T_meas k Phat - (⨅ Q : rankKProjectors d k, fairPCAObj T_meas k Q.1) ≤
        8 * maxSourceOpNorm SigmaFair * (k : ℝ) *
            Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ) +
          fairPcaCert Sigma k ηM ηω T := by
  intro Sigma SigmaFair ηM ηω Phat; have hL0 : 0 < L := lt_trans Nat.zero_lt_one hL
  rw [obj_sub_iInf_eq_iSup_sub_of_eq_neg hL0 (fairPCAObj T_meas k) SigmaFair
    (fun Q hQ ↦ fairPCAObj_eq_neg_worstCaseExplainedVar hL0 hk0 hkd.le T_meas hint hQ)
    (fairPcaProjM_mem_rankKProjectors hkd.le Sigma ηM ηω T)]
  exact fairPcaProjM_opt_gap_le hL hk0 hkd hT (fun l ↦ isSymm_secondMomentMatrix (T_meas l))

end Papers.arxiv_2505_00940
