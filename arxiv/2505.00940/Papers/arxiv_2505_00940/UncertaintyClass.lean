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

public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_00940.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Probability Simplex $\Delta^L$, Distributional Uncertainty Class $\mathcal{C}$, and Worst-Case
Explained Variance

This module formalizes Section 2.2 and Appendix A.1 of Wang, Liu, Lei, Bach, and Guo
(`arXiv:2505.00940v3`) on canonical `Mathlib` and `PaperLib` carriers:

1. **Probability simplex $\Delta^L$ and interior $\Delta_+^L$**: `probSimplex` over
   `ProbabilityTheory.IsProbDist` (reusing `Optimization.SimplexMixture` convexity, closedness, and
   compactness), `posProbSimplex`, and `uniformWeights`.
2. **Weighted covariance and worst-case explained variance**: `weightedCov`,
   `worstCaseExplainedVar`, and the simplex minimax identity
   `iInf_traceInner_weightedCov_eq_worstCaseExplainedVar` (Equation (5)).
3. **Distributional uncertainty class $\mathcal{C}$ and prior neighborhood**:
   `sourceMixtureMeasure`, `uncertaintyClass` (Equation (3)),
   `secondMomentMatrix` (reusing `ProbabilityTheory.secondMomentMatrix`),
   `iInf_explainedVar_uncertaintyClass_eq_worstCaseExplainedVar`
   (Equations (4)–(5)), and
   `priorSimplexNeighborhood` (Appendix A.1).

## Main declarations

- `Papers.arxiv_2505_00940.probSimplex`, `Papers.arxiv_2505_00940.posProbSimplex`,
  `Papers.arxiv_2505_00940.uniformWeights`: probability simplex over
  `ProbabilityTheory.IsProbDist`, strictly positive simplex interior, and uniform prior weights.
- `Papers.arxiv_2505_00940.weightedCov`, `Papers.arxiv_2505_00940.worstCaseExplainedVar`,
  `Papers.arxiv_2505_00940.iInf_traceInner_weightedCov_eq_worstCaseExplainedVar`: weighted
  second-moment matrix $\Sigma(\omega)$ and worst-case explained variance.
- `Papers.arxiv_2505_00940.sourceMixtureMeasure`, `Papers.arxiv_2505_00940.uncertaintyClass`,
  `Papers.arxiv_2505_00940.secondMomentMatrix`,
  `Papers.arxiv_2505_00940.iInf_explainedVar_uncertaintyClass_eq_worstCaseExplainedVar`:
  distributional uncertainty class $\mathcal{C}$ and measure-level equivalence.
- `Papers.arxiv_2505_00940.priorSimplexNeighborhood`: prior-anchored $\ell_2$-ball neighborhood
  $\mathcal{H}_{\omega_0, \delta}$ with convexity, closedness, and compactness.

## Source correspondence

- `main.tex`:
  - Section 2.2 (Equations (3)–(5)) and Appendix A.1 (prior neighborhood): all declarations in
    this module.

## Formalization notes

- `secondMomentMatrix` abbreviates `ProbabilityTheory.secondMomentMatrix` from
  `PaperLib.Probability.Moments.SecondMomentMatrix` via `WithLp.toLp 2`.
-/

public section

namespace Papers.arxiv_2505_00940

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### Probability Simplex $\Delta^L$, Uncertainty Class $\mathcal{C}$, and Worst-Case
Explained Variance -/

section SimplexAndUncertaintyClass

/-- The `(L - 1)`-dimensional probability simplex
$\Delta^L = \{\omega \in \mathbb{R}_+^L : \sum_{l=1}^L \omega_l = 1\}$, defined over the
canonical finite probability distribution predicate `ProbabilityTheory.IsProbDist`. -/
@[expose] def probSimplex (L : ℕ) : Set (Fin L → ℝ) :=
  {ω | ProbabilityTheory.IsProbDist ω}

/-- Definitional equation for `probSimplex`. -/
theorem probSimplex_def (L : ℕ) :
    probSimplex L = {ω : Fin L → ℝ | ProbabilityTheory.IsProbDist ω} :=
  rfl

@[grind =]
theorem mem_probSimplex_iff {L : ℕ} {ω : Fin L → ℝ} :
    ω ∈ probSimplex L ↔ ProbabilityTheory.IsProbDist ω :=
  Iff.rfl

/-- Coordinate characterization of `probSimplex L`. -/
@[simp, grind =]
theorem mem_probSimplex_iff_coords {L : ℕ} {ω : Fin L → ℝ} :
    ω ∈ probSimplex L ↔ (∀ l, 0 ≤ ω l) ∧ ∑ l, ω l = 1 :=
  ProbabilityTheory.isProbDist_iff

/-- The strictly positive interior of the probability simplex
$\Delta_+^L = \{\omega \in \mathbb{R}_{>0}^L : \sum_{l=1}^L \omega_l = 1\}$. -/
@[expose] def posProbSimplex (L : ℕ) : Set (Fin L → ℝ) :=
  {ω | (∀ l, 0 < ω l) ∧ ∑ l, ω l = 1}

/-- Definitional equation for `posProbSimplex`. -/
theorem posProbSimplex_def (L : ℕ) :
    posProbSimplex L = {ω : Fin L → ℝ | (∀ l, 0 < ω l) ∧ ∑ l, ω l = 1} :=
  rfl

@[simp, grind =]
theorem mem_posProbSimplex_iff {L : ℕ} {ω : Fin L → ℝ} :
    ω ∈ posProbSimplex L ↔ (∀ l, 0 < ω l) ∧ ∑ l, ω l = 1 :=
  Iff.rfl

/-- Every point of `posProbSimplex L` lies in `probSimplex L`. -/
theorem posProbSimplex_subset_probSimplex (L : ℕ) :
    posProbSimplex L ⊆ probSimplex L :=
  fun _ hω ↦ mem_probSimplex_iff_coords.mpr ⟨fun l ↦ (hω.1 l).le, hω.2⟩

/-- Every coordinate of `ω ∈ probSimplex L` satisfies `ω l ≤ 1`. -/
theorem apply_le_one_of_mem_probSimplex {L : ℕ} {ω : Fin L → ℝ}
    (hω : ω ∈ probSimplex L) (l : Fin L) : ω l ≤ 1 :=
  (mem_probSimplex_iff.mp hω).le_one l

/-- Standard basis vertex `Pi.single l 1` belongs to `probSimplex L`. -/
theorem single_mem_probSimplex {L : ℕ} (l : Fin L) :
    Pi.single l (1 : ℝ) ∈ probSimplex L :=
  ProbabilityTheory.isProbDist_pi_single l

/-- The uniform weight vector $\omega^0 = \frac{1}{L} \mathbf{1}_L$. -/
@[expose] noncomputable def uniformWeights (L : ℕ) : Fin L → ℝ :=
  fun _ ↦ (1 : ℝ) / (L : ℝ)

/-- Definitional equation for `uniformWeights`. -/
theorem uniformWeights_def (L : ℕ) :
    uniformWeights L = fun _ : Fin L ↦ (1 : ℝ) / (L : ℝ) :=
  rfl

@[simp, grind =]
theorem uniformWeights_apply (L : ℕ) (l : Fin L) :
    uniformWeights L l = (1 : ℝ) / (L : ℝ) :=
  rfl

/-- For `0 < L`, `uniformWeights L` belongs to `posProbSimplex L`. -/
theorem uniformWeights_mem_posProbSimplex {L : ℕ} (hL : 0 < L) :
    uniformWeights L ∈ posProbSimplex L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨fun _ ↦ div_pos one_pos hLpos, ?_⟩
  simp [uniformWeights_apply, div_eq_inv_mul, hLpos.ne']

/-- For `0 < L`, `uniformWeights L` belongs to `probSimplex L`. -/
theorem uniformWeights_mem_probSimplex {L : ℕ} (hL : 0 < L) :
    uniformWeights L ∈ probSimplex L :=
  posProbSimplex_subset_probSimplex L (uniformWeights_mem_posProbSimplex hL)

/-- The probability simplex `probSimplex L` is convex. -/
theorem convex_probSimplex (L : ℕ) : Convex ℝ (probSimplex L) := by
  intro ω₁ hω₁ ω₂ hω₂ a b ha hb hab
  rw [mem_probSimplex_iff_coords] at hω₁ hω₂ ⊢
  refine ⟨fun l ↦ add_nonneg (mul_nonneg ha (hω₁.1 l)) (mul_nonneg hb (hω₂.1 l)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hω₁.2, hω₂.2, mul_one, hab]

/-- The probability simplex `probSimplex L` is closed in `Fin L → ℝ`. -/
theorem isClosed_probSimplex (L : ℕ) : IsClosed (probSimplex L) := by
  have heq : probSimplex L =
      (⋂ l : Fin L, {ω : Fin L → ℝ | 0 ≤ ω l}) ∩
        {ω : Fin L → ℝ | ∑ l : Fin L, ω l = 1} := by
    ext ω
    simp [mem_probSimplex_iff_coords]
  rw [heq]
  exact (isClosed_iInter fun l ↦ isClosed_le continuous_const (continuous_apply l)).inter
    (isClosed_eq (continuous_finsetSum Finset.univ fun l _ ↦ continuous_apply l) continuous_const)

/-- The probability simplex `probSimplex L` is compact in `Fin L → ℝ`. -/
theorem isCompact_probSimplex (L : ℕ) : IsCompact (probSimplex L) := by
  have hsub : probSimplex L ⊆ Set.univ.pi fun _ : Fin L ↦ Set.Icc (0 : ℝ) 1 := by
    intro ω hω l _
    exact ⟨(mem_probSimplex_iff_coords.mp hω).1 l, apply_le_one_of_mem_probSimplex hω l⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_probSimplex L) hsub

/-- Weighted mixture second-moment matrix $\Sigma(\omega) = \sum_{l=1}^L \omega_l \Sigma^{(l)}$. -/
@[expose] def weightedCov {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin L → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ l : Fin L, ω l • Sigma l

/-- Definitional equation for `weightedCov`. -/
theorem weightedCov_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin L → ℝ) :
    weightedCov Sigma ω = ∑ l : Fin L, ω l • Sigma l :=
  rfl

@[simp, grind =]
theorem weightedCov_apply {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin L → ℝ) (i j : Fin d) :
    weightedCov Sigma ω i j = ∑ l : Fin L, ω l * Sigma l i j := by
  rw [weightedCov_def, Matrix.sum_apply]
  rfl

@[simp, grind =]
theorem weightedCov_single {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (l : Fin L) :
    weightedCov Sigma (Pi.single l (1 : ℝ)) = Sigma l := by
  rw [weightedCov_def, Finset.sum_eq_single l]
  · simp
  · intro r _ hrl
    simp [hrl]
  · simp

/-- If every source matrix `Sigma l` is symmetric, then `weightedCov Sigma ω` is symmetric. -/
theorem isSymm_weightedCov {L d : ℕ} {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l, (Sigma l).IsSymm) (ω : Fin L → ℝ) :
    (weightedCov Sigma ω).IsSymm := by
  rw [Matrix.IsSymm, weightedCov_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.transpose_smul, (hSigma l).eq]

/-- If every source matrix `Sigma l` is Hermitian, then `weightedCov Sigma ω` is Hermitian. -/
theorem isHermitian_weightedCov {L d : ℕ} {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l, (Sigma l).IsHermitian) (ω : Fin L → ℝ) :
    (weightedCov Sigma ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_weightedCov (fun l ↦ Matrix.isHermitian_iff_isSymm.mp (hSigma l)) ω)

/-- If every source matrix `Sigma l` is positive semidefinite and `ω` is entrywise nonnegative,
then `weightedCov Sigma ω` is positive semidefinite. -/
theorem posSemidef_weightedCov {L d : ℕ} {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigma : ∀ l, (Sigma l).PosSemidef) {ω : Fin L → ℝ} (hω : ∀ l, 0 ≤ ω l) :
    (weightedCov Sigma ω).PosSemidef := by
  rw [weightedCov_def]
  exact Matrix.posSemidef_sum _ fun l _ ↦ (hSigma l).smul (hω l)

/-- Linearity of `traceInner` in the weighted covariance `weightedCov Sigma ω`:
`⟨Σ(ω), M⟩ = ∑ l, ω l * ⟨Σ^(l), M⟩`. -/
theorem traceInner_weightedCov_left {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    traceInner (weightedCov Sigma ω) M = ∑ l : Fin L, ω l * traceInner (Sigma l) M := by
  rw [weightedCov_def, traceInner_sum_left]
  exact Finset.sum_congr rfl fun l _ ↦ traceInner_smul_left (ω l) (Sigma l) M

/-- Right linearity of `traceInner` in the weighted covariance `weightedCov Sigma ω`. -/
theorem traceInner_weightedCov_right {L d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin L → ℝ) :
    traceInner M (weightedCov Sigma ω) = ∑ l : Fin L, ω l * traceInner M (Sigma l) := by
  rw [traceInner_comm, traceInner_weightedCov_left]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [traceInner_comm]

/-- Worst-case explained variance $\min_{1 \le l \le L} \langle \Sigma^{(l)}, P \rangle$ across the
`L` source second-moment matrices. -/
@[expose] noncomputable def worstCaseExplainedVar {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨅ l : Fin L, traceInner (Sigma l) P

/-- Definitional equation for `worstCaseExplainedVar`. -/
theorem worstCaseExplainedVar_def {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseExplainedVar Sigma P = ⨅ l : Fin L, traceInner (Sigma l) P :=
  rfl

/-- The worst-case explained variance is bounded above by the explained variance of each individual
source `l : Fin L`. -/
theorem worstCaseExplainedVar_le {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (l : Fin L) :
    worstCaseExplainedVar Sigma P ≤ traceInner (Sigma l) P := by
  rw [worstCaseExplainedVar_def]
  exact ciInf_le (Finite.bddBelow_range _) l

/-- For any mixture weight `ω ∈ probSimplex L`, the mixture explained variance
`traceInner (weightedCov Sigma ω) P` is bounded below by `worstCaseExplainedVar Sigma P`. -/
theorem worstCaseExplainedVar_le_traceInner_weightedCov {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L) :
    worstCaseExplainedVar Sigma P ≤ traceInner (weightedCov Sigma ω) P := by
  have hω_c := mem_probSimplex_iff_coords.mp hω
  rw [traceInner_weightedCov_left]
  calc worstCaseExplainedVar Sigma P
    _ = (∑ l : Fin L, ω l) * worstCaseExplainedVar Sigma P := by rw [hω_c.2, one_mul]
    _ = ∑ l : Fin L, ω l * worstCaseExplainedVar Sigma P := Finset.sum_mul _ _ _
    _ ≤ ∑ l : Fin L, ω l * traceInner (Sigma l) P :=
      Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (worstCaseExplainedVar_le Sigma P l) (hω_c.1 l)

/-- Distributional robustness identity (`\label{eq: def diStablePCA}`, Section 2.2): for `0 < L`,
the infimum of the mixture explained variance `⟨Σ(ω), P⟩` over the probability simplex `Δ^L` equals
the minimum explained variance `worstCaseExplainedVar Sigma P` across the `L` individual sources. -/
theorem iInf_traceInner_weightedCov_eq_worstCaseExplainedVar {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) P) =
      worstCaseExplainedVar Sigma P := by
  have hfin : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  have hsimp : Nonempty (probSimplex L) := ⟨⟨uniformWeights L, uniformWeights_mem_probSimplex hL⟩⟩
  have hbdd : BddBelow
      (Set.range fun ω : probSimplex L ↦ traceInner (weightedCov Sigma ω.1) P) := by
    refine ⟨worstCaseExplainedVar Sigma P, ?_⟩
    rintro _ ⟨ω, rfl⟩
    exact worstCaseExplainedVar_le_traceInner_weightedCov Sigma P ω.2
  refine le_antisymm ?_ ?_
  · rw [worstCaseExplainedVar_def]
    refine le_ciInf fun l ↦ ?_
    refine (ciInf_le hbdd ⟨Pi.single l 1, single_mem_probSimplex l⟩).trans_eq ?_
    simp [weightedCov_single]
  · exact le_ciInf fun ω ↦ worstCaseExplainedVar_le_traceInner_weightedCov Sigma P ω.2

/-- Set-infimum (`sInf`) form of the distributional robustness identity over `probSimplex L`. -/
theorem sInf_traceInner_weightedCov_eq_worstCaseExplainedVar {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    sInf ((fun ω ↦ traceInner (weightedCov Sigma ω) P) '' probSimplex L) =
      worstCaseExplainedVar Sigma P := by
  rw [sInf_image']
  exact iInf_traceInner_weightedCov_eq_worstCaseExplainedVar hL Sigma P

/-- Convex combination of source probability measures
$\mathbb{Q}(\omega) = \sum_{l=1}^L \omega_l \mathbb{T}^{(l)}$ (`\label{eq: uncertainty class}`). -/
@[expose] noncomputable def sourceMixtureMeasure {L d : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) (ω : Fin L → ℝ) : Measure (Fin d → ℝ) :=
  ∑ l : Fin L, ENNReal.ofReal (ω l) • T l

/-- Definitional equation for `sourceMixtureMeasure`. -/
theorem sourceMixtureMeasure_def {L d : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) (ω : Fin L → ℝ) :
    sourceMixtureMeasure T ω = ∑ l : Fin L, ENNReal.ofReal (ω l) • T l :=
  rfl

/-- Uncertainty class $\mathcal{C} = \{\sum_{l=1}^L \omega_l \mathbb{T}^{(l)} :
\omega \in \Delta^L\}$ of target mixtures (`\label{eq: uncertainty class}`, Section 2.2). -/
@[expose] def uncertaintyClass {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) :
    Set (Measure (Fin d → ℝ)) :=
  {Q | ∃ ω ∈ probSimplex L, Q = sourceMixtureMeasure T ω}

/-- Definitional equation for `uncertaintyClass`. -/
theorem uncertaintyClass_def {L d : ℕ} (T : Fin L → Measure (Fin d → ℝ)) :
    uncertaintyClass T = {Q | ∃ ω ∈ probSimplex L, Q = sourceMixtureMeasure T ω} :=
  rfl

@[simp, grind =]
theorem mem_uncertaintyClass_iff {L d : ℕ} {T : Fin L → Measure (Fin d → ℝ)}
    {Q : Measure (Fin d → ℝ)} :
    Q ∈ uncertaintyClass T ↔ ∃ ω ∈ probSimplex L, Q = sourceMixtureMeasure T ω :=
  Iff.rfl

/-- Second-moment matrix $\Sigma = \mathbb{E}_{X \sim \mu}[X X^T]$ of a measure `μ` on
$\mathbb{R}^d$, reusing `ProbabilityTheory.secondMomentMatrix`. -/
noncomputable abbrev secondMomentMatrix {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ProbabilityTheory.secondMomentMatrix μ (WithLp.toLp 2)

/-- Definitional equation for `secondMomentMatrix`. -/
theorem secondMomentMatrix_def {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    secondMomentMatrix μ = Matrix.of fun i j ↦ ∫ x, x i * x j ∂μ := by
  change ProbabilityTheory.secondMomentMatrix μ (WithLp.toLp 2) = _
  rw [ProbabilityTheory.secondMomentMatrix_def]
  ext i j
  simp only [Matrix.of_apply]

@[grind =]
theorem secondMomentMatrix_apply {d : ℕ} (μ : Measure (Fin d → ℝ)) (i j : Fin d) :
    secondMomentMatrix μ i j = ∫ x, x i * x j ∂μ :=
  ProbabilityTheory.secondMomentMatrix_apply μ (WithLp.toLp 2) i j

/-- For nonnegative weights `ω`, the expected explained variance under
$\mathbb{Q}(\omega) = \sum_{l=1}^L \omega_l \mathbb{T}^{(l)}$ equals
$\langle \Sigma(\omega), P \rangle$ (`\label{eq: stablepca-original}` to
`\label{eq: def diStablePCA}`). -/
theorem integral_sub_vecReconErrorSq_sourceMixtureMeasure {L d k : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) {ω : Fin L → ℝ} (hω : ∀ l, 0 ≤ ω l)
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    ∫ x, (dotProduct x x - vecReconErrorSq P x) ∂(sourceMixtureMeasure T ω) =
      traceInner (weightedCov (fun l ↦ secondMomentMatrix (T l)) ω) P := by
  have hpt : (fun x : Fin d → ℝ ↦ dotProduct x x - vecReconErrorSq P x) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (x i * x j) * P i j := by
    ext x
    rw [dotProduct_sub_vecReconErrorSq_eq_traceInner hP x, traceInner_apply]
    simp [Matrix.vecMulVec_apply]
  have hint_l : ∀ l : Fin L, Integrable
      (fun x : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, (x i * x j) * P i j) (T l) := by
    intro l
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    exact (hint l i j).mul_const (P i j)
  have hint_smul : ∀ l ∈ (Finset.univ : Finset (Fin L)), Integrable
      (fun x : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, (x i * x j) * P i j)
      (ENNReal.ofReal (ω l) • T l) :=
    fun l _ ↦ (hint_l l).smul_measure ENNReal.ofReal_ne_top
  rw [hpt, sourceMixtureMeasure_def, MeasureTheory.integral_finsetSum_measure hint_smul]
  have hterm : ∀ l : Fin L,
      (∫ x, (∑ i : Fin d, ∑ j : Fin d, (x i * x j) * P i j)
        ∂(ENNReal.ofReal (ω l) • T l)) =
      (ENNReal.ofReal (ω l)).toReal *
        traceInner (secondMomentMatrix (T l)) P := by
    intro l
    rw [MeasureTheory.integral_smul_measure, smul_eq_mul]
    congr 1
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint l i j).mul_const (P i j)]
    rw [traceInner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint l i j).mul_const (P i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, secondMomentMatrix_apply]
  rw [traceInner_weightedCov_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hterm l, ENNReal.toReal_ofReal (hω l)]

/-- Any mixture measure `sourceMixtureMeasure T ω` of probability measures `T l` with weights
`ω ∈ probSimplex L` is itself a probability measure. -/
theorem isProbabilityMeasure_sourceMixtureMeasure {L d : ℕ}
    (T : Fin L → Measure (Fin d → ℝ)) (hT : ∀ l, IsProbabilityMeasure (T l))
    {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L) :
    IsProbabilityMeasure (sourceMixtureMeasure T ω) := by
  have hω_c := mem_probSimplex_iff_coords.mp hω
  refine ⟨?_⟩
  rw [sourceMixtureMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, (hT _).measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hω_c.1 l), hω_c.2, ENNReal.ofReal_one]

/-- Exact equivalence between the measure-level distributional robustness infimum over
`uncertaintyClass T` (`\label{eq: stablepca-original}`) and `worstCaseExplainedVar` over the
source second-moment matrices (`\label{eq: def diStablePCA}`). -/
theorem iInf_explainedVar_uncertaintyClass_eq_worstCaseExplainedVar {L d k : ℕ} (hL : 0 < L)
    (T : Fin L → Measure (Fin d → ℝ))
    (hint : ∀ l i j, Integrable (fun x : Fin d → ℝ ↦ x i * x j) (T l))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rankKProjectors d k) :
    (⨅ Q : uncertaintyClass T, ∫ x, (dotProduct x x - vecReconErrorSq P x) ∂Q.1) =
      worstCaseExplainedVar (fun l ↦ secondMomentMatrix (T l)) P := by
  have hsimp : Nonempty (probSimplex L) := ⟨⟨uniformWeights L, uniformWeights_mem_probSimplex hL⟩⟩
  have hunc : Nonempty (uncertaintyClass T) :=
    ⟨⟨sourceMixtureMeasure T (uniformWeights L), uniformWeights L,
      uniformWeights_mem_probSimplex hL, rfl⟩⟩
  have hbdd_unc : BddBelow (Set.range fun Q : uncertaintyClass T ↦
      ∫ x, (dotProduct x x - vecReconErrorSq P x) ∂Q.1) := by
    refine ⟨worstCaseExplainedVar (fun l ↦ secondMomentMatrix (T l)) P, ?_⟩
    rintro _ ⟨⟨Q, ω, hω, rfl⟩, rfl⟩
    have hω_c := mem_probSimplex_iff_coords.mp hω
    change worstCaseExplainedVar (fun l ↦ secondMomentMatrix (T l)) P ≤
      ∫ x, (dotProduct x x - vecReconErrorSq P x) ∂(sourceMixtureMeasure T ω)
    rw [integral_sub_vecReconErrorSq_sourceMixtureMeasure T hω_c.1 hint hP]
    exact worstCaseExplainedVar_le_traceInner_weightedCov _ P hω
  have hbdd_simp : BddBelow (Set.range fun ω : probSimplex L ↦
      traceInner (weightedCov (fun l ↦ secondMomentMatrix (T l)) ω.1) P) := by
    refine ⟨worstCaseExplainedVar (fun l ↦ secondMomentMatrix (T l)) P, ?_⟩
    rintro _ ⟨ω, rfl⟩
    exact worstCaseExplainedVar_le_traceInner_weightedCov _ P ω.2
  rw [← iInf_traceInner_weightedCov_eq_worstCaseExplainedVar hL
    (fun l ↦ secondMomentMatrix (T l)) P]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun ω ↦ ?_
    have hω_c := mem_probSimplex_iff_coords.mp ω.2
    refine (ciInf_le hbdd_unc ⟨sourceMixtureMeasure T ω.1, ω.1, ω.2, rfl⟩).trans_eq ?_
    exact integral_sub_vecReconErrorSq_sourceMixtureMeasure T hω_c.1 hint hP
  · refine le_ciInf fun Q ↦ ?_
    rcases Q.2 with ⟨ω, hω, hQ⟩
    have hω_c := mem_probSimplex_iff_coords.mp hω
    refine (ciInf_le hbdd_simp ⟨ω, hω⟩).trans_eq ?_
    rw [hQ]
    exact (integral_sub_vecReconErrorSq_sourceMixtureMeasure T hω_c.1 hint hP).symm

/-- Prior-anchored $\ell_2$-ball neighborhood in the probability simplex (`\label{subsec: prior}`):
$\mathcal{H}_{\omega_0, \delta} = \{\omega \in \Delta^L : \|\omega - \omega_0\|_2 \le \delta\}$. -/
@[expose] def priorSimplexNeighborhood {L : ℕ} (ω₀ : Fin L → ℝ) (δ : ℝ) : Set (Fin L → ℝ) :=
  {ω ∈ probSimplex L | ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin L)) - WithLp.toLp 2 ω₀‖ ≤ δ}

/-- Definitional equation for `priorSimplexNeighborhood`. -/
theorem priorSimplexNeighborhood_def {L : ℕ} (ω₀ : Fin L → ℝ) (δ : ℝ) :
    priorSimplexNeighborhood ω₀ δ =
      {ω ∈ probSimplex L |
        ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin L)) - WithLp.toLp 2 ω₀‖ ≤ δ} :=
  rfl

@[simp, grind =]
theorem mem_priorSimplexNeighborhood_iff {L : ℕ} {ω₀ ω : Fin L → ℝ} {δ : ℝ} :
    ω ∈ priorSimplexNeighborhood ω₀ δ ↔
      ω ∈ probSimplex L ∧
        ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin L)) - WithLp.toLp 2 ω₀‖ ≤ δ :=
  Iff.rfl

/-- Coordinate square-root characterization of `priorSimplexNeighborhood`. -/
theorem mem_priorSimplexNeighborhood_iff_sqrt {L : ℕ} {ω₀ ω : Fin L → ℝ} {δ : ℝ} :
    ω ∈ priorSimplexNeighborhood ω₀ δ ↔
      ω ∈ probSimplex L ∧ Real.sqrt (∑ l : Fin L, (ω l - ω₀ l) ^ 2) ≤ δ := by
  rw [mem_priorSimplexNeighborhood_iff]
  have hnorm : ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin L)) - WithLp.toLp 2 ω₀‖ =
      Real.sqrt (∑ l : Fin L, (ω l - ω₀ l) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun l _ ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]

theorem priorSimplexNeighborhood_subset_probSimplex {L : ℕ} (ω₀ : Fin L → ℝ) (δ : ℝ) :
    priorSimplexNeighborhood ω₀ δ ⊆ probSimplex L :=
  fun _ h ↦ h.1

theorem self_mem_priorSimplexNeighborhood {L : ℕ} {ω₀ : Fin L → ℝ}
    (hω₀ : ω₀ ∈ probSimplex L) {δ : ℝ} (hδ : 0 ≤ δ) :
    ω₀ ∈ priorSimplexNeighborhood ω₀ δ := by
  refine ⟨hω₀, ?_⟩
  simpa using hδ

/-- Convexity of the prior simplex neighborhood `priorSimplexNeighborhood ω₀ δ`. -/
theorem convex_priorSimplexNeighborhood {L : ℕ} (ω₀ : Fin L → ℝ) (δ : ℝ) :
    Convex ℝ (priorSimplexNeighborhood ω₀ δ) := by
  have heq : priorSimplexNeighborhood ω₀ δ =
      probSimplex L ∩
        ((WithLp.linearEquiv 2 ℝ (Fin L → ℝ)).symm ⁻¹'
          Metric.closedBall (WithLp.toLp 2 ω₀) δ) := by
    ext ω
    simp [mem_priorSimplexNeighborhood_iff, dist_eq_norm]
  rw [heq]
  exact (convex_probSimplex L).inter ((convex_closedBall _ δ).linear_preimage _)

/-- Closedness of the prior simplex neighborhood `priorSimplexNeighborhood ω₀ δ`. -/
theorem isClosed_priorSimplexNeighborhood {L : ℕ} (ω₀ : Fin L → ℝ) (δ : ℝ) :
    IsClosed (priorSimplexNeighborhood ω₀ δ) := by
  have heq : priorSimplexNeighborhood ω₀ δ =
      probSimplex L ∩
        ((WithLp.toLp 2 : (Fin L → ℝ) → EuclideanSpace ℝ (Fin L)) ⁻¹'
          Metric.closedBall (WithLp.toLp 2 ω₀) δ) := by
    ext ω
    simp [mem_priorSimplexNeighborhood_iff, dist_eq_norm]
  rw [heq]
  exact (isClosed_probSimplex L).inter
    (Metric.isClosed_closedBall.preimage (PiLp.continuous_toLp 2 (fun _ ↦ ℝ)))

/-- Compactness of the prior simplex neighborhood `priorSimplexNeighborhood ω₀ δ`. -/
theorem isCompact_priorSimplexNeighborhood {L : ℕ} (ω₀ : Fin L → ℝ) (δ : ℝ) :
    IsCompact (priorSimplexNeighborhood ω₀ δ) :=
  (isCompact_probSimplex L).of_isClosed_subset (isClosed_priorSimplexNeighborhood ω₀ δ)
    (priorSimplexNeighborhood_subset_probSimplex ω₀ δ)

end SimplexAndUncertaintyClass

end Papers.arxiv_2505_00940
