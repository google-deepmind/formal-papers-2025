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

public import Papers.arxiv_2505_21639.InverseOptAndAL
public import Papers.arxiv_2505_21639.GradientEstimators
public import Papers.arxiv_2505_21639.MirrorDescentConvergence

import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Algorithm 1 (SMD-RLfD), Theorem 2, and Proposition 4

This module closes the end-to-end theory of Mauricio Junca and Esteban Leiva, *"Apprenticeship
learning with prior beliefs using inverse optimization"* (`arXiv:2505.21639v2`), instantiating
Algorithm 1 (`alg:our_alg`) with the stochastic gradient oracle of `GradientEstimators.lean` and
the mirror-descent convergence theorem of `MirrorDescentConvergence.lean`.

## Main declarations

* `Papers.«arxiv-2505.21639».rlfdInit`, `rlfdStepSizeCU`, `rlfdStepSizeMu`,
  `rlfdHorizonThreshold`, `rlfdSMDIterates`, `rlfdSMDOutput`, `rlfdSMDOutputCU`,
  `rlfdSMDOutputMu`, `rlfdSMDRolloutMeasure`: Algorithm 1 (SMD-RLfD, `alg:our_alg`).
* `Papers.«arxiv-2505.21639».isExpectedEpsApproxRLfDSolution_rlfdSMDOutput`,
  `rlfdHorizonThreshold_le`, `rlfdHorizonThreshold_alpha_zero_le`,
  `isExpectedEpsApproxRLfDSolution_rlfdSMDOutput_of_poly_bound`: Theorem 2
  (`theorem:algconvergence`) and the $\alpha = 0$ complexity reduction remark (`main.tex`
  line 487).
* `Papers.«arxiv-2505.21639».expected_ioAL_suboptimality_le_of_isExpectedEpsApproxRLfDSolution`,
  `expected_ioAL_suboptimality_rlfdSMDOutput_le`: Proposition 4 (`prop:epsilonapproxOptimality`)
  and its specialization to the Algorithm 1 output.
* `Papers.«arxiv-2505.21639».exists_nontrivial_rlfd_end_to_end_witness`: concrete non-degenerate
  two-state, two-action (`Fin 2`, `Fin 2`) witness satisfying all joint hypotheses of Theorem 2
  and Proposition 4.

## Source correspondence

* `main.tex` lines 430–473: Algorithm 1 (`alg:our_alg`, SMD-RLfD).
* `main.tex` lines 475–488 & 919: Theorem 2 (`theorem:algconvergence`) and the $\alpha = 0$
  complexity remark.
* `main.tex` lines 489–512: Proposition 4 (`prop:epsilonapproxOptimality`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_21639

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

section Algorithm1AndTheorem2

variable {S A : Type*}

/-- Centered initial iterate $((0, 0), \mathrm{Unif}(\Delta^{|S||A|}))$ for Algorithm 1
(SMD-RLfD, `alg:our_alg`). -/
def rlfdInit (S A : Type*) [Fintype S] [Fintype A] :
    WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) :=
  WithLp.toLp 2 (0, uniformEuclidSimplex (S × A))

theorem rlfdInit_def (S A : Type*) [Fintype S] [Fintype A] :
    rlfdInit S A = WithLp.toLp 2 (0, uniformEuclidSimplex (S × A)) := by rfl

/-- Primal $(c, u)$-block step size $\eta^{(c, u)} = \epsilon / (4 v^{(c, u)})$ in Theorem 2
(`theorem:algconvergence`). -/
def rlfdStepSizeCU (S A : Type*) [Fintype S] [Fintype A] (γ α ε : ℝ) : ℝ :=
  ε / (4 * cuVarBound S A γ α)

theorem rlfdStepSizeCU_def (S A : Type*) [Fintype S] [Fintype A] (γ α ε : ℝ) :
    rlfdStepSizeCU S A γ α ε = ε / (4 * cuVarBound S A γ α) := by rfl

/-- Dual $\mu$-block step size $\eta^\mu = \epsilon / (4 v^\mu)$ in Theorem 2
(`theorem:algconvergence`). -/
def rlfdStepSizeMu (S A : Type*) [Fintype S] [Fintype A] (γ ε : ℝ) : ℝ :=
  ε / (4 * muVarBound S A γ)

theorem rlfdStepSizeMu_def (S A : Type*) [Fintype S] [Fintype A] (γ ε : ℝ) :
    rlfdStepSizeMu S A γ ε = ε / (4 * muVarBound S A γ) := by rfl

/-- Iteration horizon threshold for Algorithm 1 (`alg:our_alg`) derived from Theorem 3
(`theorem:SMDconvergence`) with box radius $b = 1$, dimension $n = |S||A| + |S|$, and simplex
dimension $m = |S||A|$. -/
def rlfdHorizonThreshold (S A : Type*) [Fintype S] [Fintype A] (γ α ε : ℝ) : ℝ :=
  max (16 * (Fintype.card ((S × A) ⊕ S) : ℝ) / (ε * rlfdStepSizeCU S A γ α ε))
      (8 * Real.log (Fintype.card (S × A)) / (ε * rlfdStepSizeMu S A γ ε))

theorem rlfdHorizonThreshold_def (S A : Type*) [Fintype S] [Fintype A] (γ α ε : ℝ) :
    rlfdHorizonThreshold S A γ α ε =
      max (16 * (Fintype.card ((S × A) ⊕ S) : ℝ) / (ε * rlfdStepSizeCU S A γ α ε))
          (8 * Real.log (Fintype.card (S × A)) / (ε * rlfdStepSizeMu S A γ ε)) := by rfl

/-- Iteration-$t$ state of Algorithm 1 (SMD-RLfD, `alg:our_alg`) along an oracle history. -/
def rlfdSMDIterates [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α ε : ℝ) (cHat : S × A → ℝ) (t : ℕ) :
    SMDHistory (RLfDSample S A) t →
      WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) :=
  smdIterates 1 (rlfdStepSizeCU S A γ α ε) (rlfdStepSizeMu S A γ ε)
    (fun z ω ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu)
    (fun z ω ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu)
    (rlfdInit S A) t

theorem rlfdSMDIterates_def [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α ε : ℝ) (cHat : S × A → ℝ) (t : ℕ) :
    rlfdSMDIterates γ α ε cHat t =
      smdIterates 1 (rlfdStepSizeCU S A γ α ε) (rlfdStepSizeMu S A γ ε)
        (fun z ω ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu)
        (fun z ω ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu)
        (rlfdInit S A) t := by rfl

/-- Ergodic average output $z^\epsilon = \frac{1}{T} \sum_{t=0}^{T-1} z_t$ of Algorithm 1
(SMD-RLfD, `alg:our_alg`). -/
def rlfdSMDOutput [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α ε : ℝ) (cHat : S × A → ℝ) (T : ℕ) :
    SMDHistory (RLfDSample S A) T →
      WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) :=
  smdOutput 1 (rlfdStepSizeCU S A γ α ε) (rlfdStepSizeMu S A γ ε)
    (fun z ω ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu)
    (fun z ω ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu)
    (rlfdInit S A) T

theorem rlfdSMDOutput_def [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α ε : ℝ) (cHat : S × A → ℝ) (T : ℕ) :
    rlfdSMDOutput γ α ε cHat T =
      smdOutput 1 (rlfdStepSizeCU S A γ α ε) (rlfdStepSizeMu S A γ ε)
        (fun z ω ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu)
        (fun z ω ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu)
        (rlfdInit S A) T := by rfl

/-- Unpacked primal output $(c^\epsilon, u^\epsilon)$ of Algorithm 1 (`alg:our_alg`). -/
def rlfdSMDOutputCU [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α ε : ℝ) (cHat : S × A → ℝ) (T : ℕ)
    (h : SMDHistory (RLfDSample S A) T) : (S × A → ℝ) × (S → ℝ) :=
  (unpackC (rlfdSMDOutput γ α ε cHat T h).fst, unpackU (rlfdSMDOutput γ α ε cHat T h).fst)

theorem rlfdSMDOutputCU_def [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α ε : ℝ) (cHat : S × A → ℝ) (T : ℕ)
    (h : SMDHistory (RLfDSample S A) T) :
    rlfdSMDOutputCU γ α ε cHat T h =
      (unpackC (rlfdSMDOutput γ α ε cHat T h).fst,
       unpackU (rlfdSMDOutput γ α ε cHat T h).fst) := by rfl

/-- Unpacked dual output $\mu^\epsilon$ of Algorithm 1 (`alg:our_alg`). -/
def rlfdSMDOutputMu [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α ε : ℝ) (cHat : S × A → ℝ) (T : ℕ)
    (h : SMDHistory (RLfDSample S A) T) : S × A → ℝ :=
  WithLp.ofLp (rlfdSMDOutput γ α ε cHat T h).snd

theorem rlfdSMDOutputMu_def [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    (γ α ε : ℝ) (cHat : S × A → ℝ) (T : ℕ)
    (h : SMDHistory (RLfDSample S A) T) :
    rlfdSMDOutputMu γ α ε cHat T h = WithLp.ofLp (rlfdSMDOutput γ α ε cHat T h).snd := by rfl

/-- Joint probability measure over $T$-step histories generated by Algorithm 1 (SMD-RLfD,
`alg:our_alg`). -/
def rlfdSMDRolloutMeasure [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] (P : S → A → S → ℝ) (γ α ε : ℝ) (cHat μE : S × A → ℝ) (T : ℕ) :
    Measure (SMDHistory (RLfDSample S A) T) :=
  smdRolloutMeasure (rlfdOracleKernel P μE) 1 (rlfdStepSizeCU S A γ α ε)
    (rlfdStepSizeMu S A γ ε)
    (fun z ω ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu)
    (fun z ω ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu)
    (rlfdInit S A) T

theorem rlfdSMDRolloutMeasure_def [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (P : S → A → S → ℝ) (γ α ε : ℝ) (cHat μE : S × A → ℝ) (T : ℕ) :
    rlfdSMDRolloutMeasure P γ α ε cHat μE T =
      smdRolloutMeasure (rlfdOracleKernel P μE) 1 (rlfdStepSizeCU S A γ α ε)
        (rlfdStepSizeMu S A γ ε)
        (fun z ω ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu)
        (fun z ω ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu)
        (rlfdInit S A) T := by rfl

/-- `rlfdSMDRolloutMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRlfdSMDRolloutMeasure [DecidableEq S] [DecidableEq A] [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] (P : S → A → S → ℝ) (γ α ε : ℝ) (cHat μE : S × A → ℝ)
    (T : ℕ) :
    IsProbabilityMeasure (rlfdSMDRolloutMeasure P γ α ε cHat μE T) := by
  rw [rlfdSMDRolloutMeasure_def]; infer_instance

private lemma continuous_unpackC_fst :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
      unpackC z.fst) :=
  continuous_pi fun sa ↦ by
    simp_rw [unpackC_apply]
    exact (PiLp.continuous_apply 2 (fun _ : (S × A) ⊕ S ↦ ℝ) (Sum.inl sa)).comp
      (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)

private lemma continuous_unpackU_fst :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
      unpackU z.fst) :=
  continuous_pi fun s ↦ by
    simp_rw [unpackU_apply]
    exact (PiLp.continuous_apply 2 (fun _ : (S × A) ⊕ S ↦ ℝ) (Sum.inr s)).comp
      (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)

private lemma continuous_ofLp_snd :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ ((S × A) ⊕ S) × EuclideanSpace ℝ (S × A)) ↦
      WithLp.ofLp z.snd) :=
  (PiLp.continuous_ofLp 2 (fun _ : S × A ↦ ℝ)).comp
    (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)

private lemma norm_le_one_of_isProbDist [Fintype S] [Fintype A] {μ : S × A → ℝ}
    (hμ : IsProbDist μ) : ‖μ‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro sa
  rw [Real.norm_eq_abs, abs_of_nonneg (hμ.nonneg sa)]
  exact hμ.le_one sa

/-- **Theorem 2 (`theorem:algconvergence`, `main.tex` lines 475–485)**:
For any $\epsilon \in (0, 1)$, $\gamma \in (0, 1)$, $\alpha \ge 0$, prior
$\hat{c} \in \mathbb{B}_1^{|S||A|}$, and expert distribution $\mu_E \in \Delta^{|S||A|}$,
Algorithm 1 (`alg:our_alg`) with step sizes $\eta^{(c, u)} = \epsilon / (4 v^{(c, u)})$ and
$\eta^\mu = \epsilon / (4 v^\mu)$ outputs an expected $\epsilon$-approximate solution of
$\mathrm{RLfD}_\alpha$ (`eq:newproblem`) for every horizon
$T \ge \max(1, \mathrm{rlfdHorizonThreshold})$. -/
theorem isExpectedEpsApproxRLfDSolution_rlfdSMDOutput [DecidableEq S] [DecidableEq A] [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ α ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα : 0 ≤ α)
    {cHat : S × A → ℝ} (hcHat : cHat ∈ Metric.closedBall 0 1)
    {μE : S × A → ℝ} (hμE : IsProbDist μE)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {T : ℕ} (hT1 : 1 ≤ T)
    (hT : rlfdHorizonThreshold S A γ α ε ≤ (T : ℝ)) :
    IsExpectedEpsApproxRLfDSolution (rlfdSMDRolloutMeasure P γ α ε cHat μE T)
      P γ α cHat μE ε (rlfdSMDOutputCU γ α ε cHat T) (rlfdSMDOutputMu γ α ε cHat T) := by
  have hvX : 0 < cuVarBound S A γ α := cuVarBound_pos (S := S) (A := A) γ α
  have hvY : 0 < muVarBound S A γ := muVarBound_pos (S := S) (A := A) γ
  have hηX : 0 < rlfdStepSizeCU S A γ α ε := div_pos hε₀ (by positivity)
  have hηY : 0 < rlfdStepSizeMu S A γ ε := div_pos hε₀ (by positivity)
  have hgX := measurable_uncurry_cuGradEst (S := S) (A := A) γ α cHat
  have hgY := measurable_uncurry_muGradEst (S := S) (A := A) γ
  have hT' : max (16 * (Fintype.card ((S × A) ⊕ S) : ℝ) * (1 : ℝ) ^ 2 /
        (ε * rlfdStepSizeCU S A γ α ε))
      (8 * Real.log (Fintype.card (S × A)) / (ε * rlfdStepSizeMu S A γ ε)) ≤ (T : ℝ) := by
    simpa [rlfdHorizonThreshold_def] using hT
  have ⟨hint_gap, hgap_le⟩ := expected_minmaxGap_smdOutput_le
    (isLinfL1ConvexConcaveProblem_rlfdEuclidObj P γ hα cHat μE)
    (rlfdOracleKernel P μE) hgX hgY hε₀ hvX hvY hηX le_rfl hηY le_rfl
    (fun z hz ↦ isBoundedEstimator_cuGradEst_rlfdOracleKernel hP hγ₀ hγ₁ α hcHat hμE
      (mem_minmaxDomain_iff.mp hz).1 (mem_minmaxDomain_iff.mp hz).2)
    (fun z hz ↦ isSimplexBoundedEstimator_muGradEst_rlfdOracleKernel hP hγ₀ hγ₁ hε₀ hε₁ α cHat μE
      (mem_minmaxDomain_iff.mp hz).1)
    hT1 hT'
  have hmem : ∀ h : SMDHistory (RLfDSample S A) T,
      rlfdSMDOutput γ α ε cHat T h ∈ minmaxDomain ((S × A) ⊕ S) (S × A) 1 := fun h ↦ by
    rw [rlfdSMDOutput_def, rlfdInit_def]
    exact smdOutput_mem_minmaxDomain zero_le_one _ _ _ _ (zero_mem_linfBox zero_le_one) hT1 h
  have hcu_mem : ∀ h, rlfdSMDOutputCU γ α ε cHat T h ∈
      (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) := fun h ↦
    (unpack_mem_rlfdPrimalSet_iff _).mpr (mem_minmaxDomain_iff.mp (hmem h)).1
  have hμ_prob : ∀ h, IsProbDist (rlfdSMDOutputMu γ α ε cHat T h) := fun h ↦
    mem_euclidSimplex_iff.mp (mem_minmaxDomain_iff.mp (hmem h)).2
  have hm_out : Measurable (rlfdSMDOutput γ α ε cHat T) :=
    measurable_smdOutput 1 _ _ hgX hgY (rlfdInit S A) T
  have hgap_eq : (fun h ↦ rlfdGap P γ α cHat μE (rlfdSMDOutputCU γ α ε cHat T h)
        (rlfdSMDOutputMu γ α ε cHat T h)) =
      (fun h ↦ minmaxGap 1 (rlfdEuclidObj P γ α cHat μE)
        (smdOutput 1 (rlfdStepSizeCU S A γ α ε) (rlfdStepSizeMu S A γ ε)
          (fun z ω ↦ cuGradEst γ α cHat (unpackC z.fst) ω.cu)
          (fun z ω ↦ muGradEst γ (unpackC z.fst) (unpackU z.fst) ω.mu)
          (WithLp.toLp 2 (0, uniformEuclidSimplex (S × A))) T h)) := by
    funext h
    rw [rlfdSMDOutputCU_def, rlfdSMDOutputMu_def, ← minmaxGap_rlfdEuclidObj_eq_rlfdGap,
      packCU_unpack, rlfdSMDOutput_def, rlfdInit_def]
    exact congrArg (minmaxGap 1 (rlfdEuclidObj P γ α cHat μE)) rfl
  rw [isExpectedEpsApproxRLfDSolution_def]
  refine ⟨inferInstance, hcu_mem, hμ_prob, ?_, ?_, ?_, ?_, ?_⟩
  · exact Integrable.of_bound
      ((continuous_unpackC_fst.measurable.comp hm_out).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun h ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (mem_rlfdPrimalSet_iff.mp (hcu_mem h)).1)
  · exact Integrable.of_bound
      ((continuous_unpackU_fst.measurable.comp hm_out).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun h ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (mem_rlfdPrimalSet_iff.mp (hcu_mem h)).2)
  · exact Integrable.of_bound
      ((continuous_ofLp_snd.measurable.comp hm_out).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun h ↦ norm_le_one_of_isProbDist (hμ_prob h))
  · rw [hgap_eq, rlfdSMDRolloutMeasure_def, rlfdInit_def]; exact hint_gap
  · rw [hgap_eq, rlfdSMDRolloutMeasure_def, rlfdInit_def]; exact hgap_le

/-- Explicit polynomial upper bound on `rlfdHorizonThreshold S A γ α ε` matching Theorem 2
(`theorem:algconvergence`) with the corrected `(Fintype.card S * Fintype.card A) ^ 2` variance
factor from `isBoundedEstimator_cuGradEst`:
$$\mathrm{rlfdHorizonThreshold} \le \max\Bigl(
  (8192\,\alpha^2 |S|^3 |A|^3 + 128\,|S||A|(8 + 4(1+\gamma^2)/(1-\gamma)^2))/\epsilon^2,\;
  32\,|S||A|(2 + 4(1+\gamma^2)/(1-\gamma)^2)\log(|S||A|)/\epsilon^2\Bigr).$$ -/
theorem rlfdHorizonThreshold_le [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (γ α : ℝ) {ε : ℝ} (hε₀ : 0 < ε) :
    rlfdHorizonThreshold S A γ α ε ≤
      max ((8192 * α ^ 2 * ((Fintype.card S : ℝ) * Fintype.card A) ^ 3 +
            128 * ((Fintype.card S : ℝ) * Fintype.card A) *
              (8 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)) / ε ^ 2)
          (32 * ((Fintype.card S : ℝ) * Fintype.card A) *
            (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2) *
            Real.log ((Fintype.card S : ℝ) * Fintype.card A) / ε ^ 2) := by
  have hvX : 0 < cuVarBound S A γ α := cuVarBound_pos (S := S) (A := A) γ α
  have hvY : 0 < muVarBound S A γ := muVarBound_pos (S := S) (A := A) γ
  have hS : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr Fintype.card_pos
  have hA : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hcard_sum : (Fintype.card ((S × A) ⊕ S) : ℝ) ≤
      2 * ((Fintype.card S : ℝ) * Fintype.card A) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
    nlinarith
  rw [rlfdHorizonThreshold_def, rlfdStepSizeCU_def, rlfdStepSizeMu_def]
  refine max_le_max ?_ ?_
  · have hEq1 : 16 * (Fintype.card ((S × A) ⊕ S) : ℝ) / (ε * (ε / (4 * cuVarBound S A γ α))) =
        64 * (Fintype.card ((S × A) ⊕ S) : ℝ) * cuVarBound S A γ α / ε ^ 2 := by
      field_simp [hε₀.ne', hvX.ne']; ring
    rw [hEq1]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    have hmul : 64 * (Fintype.card ((S × A) ⊕ S) : ℝ) * cuVarBound S A γ α ≤
        128 * ((Fintype.card S : ℝ) * Fintype.card A) * cuVarBound S A γ α := by
      nlinarith [hvX]
    refine hmul.trans_eq ?_
    rw [cuVarBound_def]; ring
  · have hEq2 : 8 * Real.log (Fintype.card (S × A)) / (ε * (ε / (4 * muVarBound S A γ))) =
        32 * muVarBound S A γ * Real.log (Fintype.card (S × A)) / ε ^ 2 := by
      field_simp [hε₀.ne', hvY.ne']; ring
    rw [hEq2, Fintype.card_prod, Nat.cast_mul, muVarBound_def]
    exact le_of_eq (by ring)

/-- Complexity reduction remark (`main.tex` line 487): when $\alpha = 0$, the cubic
$|S|^3 |A|^3$ term vanishes from the iteration complexity bound, leaving
$\mathcal{O}(|S||A|\log(|S||A|) / ((1 - \gamma)^2 \epsilon^2))$. -/
theorem rlfdHorizonThreshold_alpha_zero_le [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (γ : ℝ) {ε : ℝ} (hε₀ : 0 < ε) :
    rlfdHorizonThreshold S A γ 0 ε ≤
      max (128 * ((Fintype.card S : ℝ) * Fintype.card A) *
            (8 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2) / ε ^ 2)
          (32 * ((Fintype.card S : ℝ) * Fintype.card A) *
            (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2) *
            Real.log ((Fintype.card S : ℝ) * Fintype.card A) / ε ^ 2) := by
  simpa using rlfdHorizonThreshold_le (S := S) (A := A) γ 0 hε₀

/-- Explicit polynomial-horizon corollary of Theorem 2 (`theorem:algconvergence`) when $\mu_E$ is
the occupancy measure $\mu_{\pi_E}$ of an expert policy $\pi_E \in \Pi_0$. -/
theorem isExpectedEpsApproxRLfDSolution_rlfdSMDOutput_of_poly_bound [DecidableEq S] [DecidableEq A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {γ α ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα : 0 ≤ α)
    {cHat : S × A → ℝ} (hcHat : cHat ∈ Metric.closedBall 0 1)
    {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {T : ℕ} (hT1 : 1 ≤ T)
    (hT : max ((8192 * α ^ 2 * ((Fintype.card S : ℝ) * Fintype.card A) ^ 3 +
            128 * ((Fintype.card S : ℝ) * Fintype.card A) *
              (8 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2)) / ε ^ 2)
          (32 * ((Fintype.card S : ℝ) * Fintype.card A) *
            (2 + 4 * (1 + γ ^ 2) / (1 - γ) ^ 2) *
            Real.log ((Fintype.card S : ℝ) * Fintype.card A) / ε ^ 2) ≤ (T : ℝ)) :
    IsExpectedEpsApproxRLfDSolution
      (rlfdSMDRolloutMeasure P γ α ε cHat (occupancyMeasure P ν₀ γ πE) T)
      P γ α cHat (occupancyMeasure P ν₀ γ πE) ε
      (rlfdSMDOutputCU γ α ε cHat T) (rlfdSMDOutputMu γ α ε cHat T) :=
  isExpectedEpsApproxRLfDSolution_rlfdSMDOutput hP hγ₀ hγ₁ hα hcHat
    (isProbDist_occupancyMeasure hP hν₀ hγ₀ hγ₁ hπE) hε₀ hε₁ hT1
    ((rlfdHorizonThreshold_le γ α hε₀).trans hT)

end Algorithm1AndTheorem2

section Proposition4

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma bddAbove_rlfdLagrangian_right (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE : S × A → ℝ) (cu : (S × A → ℝ) × (S → ℝ)) :
    BddAbove (rlfdLagrangian P γ α cHat μE cu '' {μ' : S × A → ℝ | IsProbDist μ'}) := by
  rcases cu with ⟨c, u⟩
  have hcont : Continuous (fun μ' : S × A → ℝ ↦ rlfdLagrangian P γ α cHat μE (c, u) μ') := by
    simp_rw [rlfdLagrangian_apply, dotProduct]
    refine continuous_const.add (continuous_finsetSum _ fun sa _ ↦ ?_)
    exact (continuous_const.sub (continuous_apply sa)).mul continuous_const
  exact (GameTheory.isCompact_isProbDist.image hcont).bddAbove

private lemma bddBelow_rlfdLagrangian_left (P : S → A → S → ℝ) (γ α : ℝ)
    (cHat μE μ : S × A → ℝ) :
    BddBelow ((fun cu' ↦ rlfdLagrangian P γ α cHat μE cu' μ) ''
      (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ)))) := by
  have hcont : Continuous (fun cu' : (S × A → ℝ) × (S → ℝ) ↦
      rlfdLagrangian P γ α cHat μE cu' μ) := by
    simp_rw [rlfdLagrangian_def, dotProduct, Pi.sub_apply]
    have hnorm : Continuous (fun cu' : (S × A → ℝ) × (S → ℝ) ↦
        α * ‖WithLp.toLp 2 (cu'.1 - cHat)‖ ^ 2) :=
      continuous_const.mul
        (((PiLp.continuous_toLp 2 _).comp (continuous_fst.sub continuous_const)).norm.pow 2)
    refine hnorm.add (continuous_finsetSum _ fun sa _ ↦ continuous_const.mul ?_)
    have hc : Continuous (fun cu' : (S × A → ℝ) × (S → ℝ) ↦ cu'.1 sa) :=
      (continuous_apply sa).comp continuous_fst
    have htu : Continuous (fun cu' : (S × A → ℝ) × (S → ℝ) ↦
        ((mdpNormFlowMatrix P γ)ᵀ *ᵥ cu'.2) sa) := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun s' _ ↦
        continuous_const.mul ((continuous_apply s').comp continuous_snd)
    exact hc.sub htu
  have hcomp : IsCompact (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) := by
    rw [rlfdPrimalSet_def]
    exact (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  exact (hcomp.image hcont).bddBelow

/-- Pointwise suboptimality inequality underlying Proposition 4 (`prop:epsilonapproxOptimality`):
for any feasible $((c^\epsilon, u^\epsilon), \mu^\epsilon)$, any $c_A \in \mathbb{B}_1^{|S||A|}$,
and any $\mu_A \in \Delta^{|S||A|}$ with induced policy $\pi_A = \pi_{\mu_A}$,
$$\alpha\Vert c^\epsilon - \hat{c}\Vert_2^2 + \rho_{c^\epsilon}(\pi_E) - \rho_{c^\epsilon}(\pi_A)
  \le \mathrm{Gap}((c^\epsilon, u^\epsilon), \mu^\epsilon)
    + \alpha\Vert c_A - \hat{c}\Vert_2^2 + \rho_{c_A}(\pi_E) - \rho^*_{c_A}.$$ -/
theorem ioAL_suboptimality_le_rlfdGap [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (α : ℝ) (cHat : S × A → ℝ) {πE : Matrix S A ℝ}
    (hπE : IsStochasticMatrix πE) {cA : S × A → ℝ} (hcA : cA ∈ Metric.closedBall 0 1)
    {μA : S × A → ℝ} (hμA : IsProbDist μA)
    (cuEps : (S × A → ℝ) × (S → ℝ)) {μEps : S × A → ℝ} (hμEps : IsProbDist μEps) :
    α * ‖WithLp.toLp 2 (cuEps.1 - cHat)‖ ^ 2 +
      expectedDiscountedCost P ν₀ γ cuEps.1 πE -
      expectedDiscountedCost P ν₀ γ cuEps.1 (inducedPolicy μA) ≤
    rlfdGap P γ α cHat (occupancyMeasure P ν₀ γ πE) cuEps μEps +
      α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
      expectedDiscountedCost P ν₀ γ cA πE -
      optExpectedDiscountedCost P ν₀ γ cA := by
  set μE := occupancyMeasure P ν₀ γ πE
  set πA := inducedPolicy μA
  set μA' := occupancyMeasure P ν₀ γ πA
  set πEps := inducedPolicy μEps
  set vEps := normValueFun P γ cA πEps
  have hμE_poly : μE ∈ occupancyPolyhedron P ν₀ γ :=
    occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπE
  have hπA : IsStochasticMatrix πA := isStochasticMatrix_inducedPolicy hμA.nonneg
  have hμA'_poly : μA' ∈ occupancyPolyhedron P ν₀ γ :=
    occupancyMeasure_mem_occupancyPolyhedron hP hν₀ hγ₀ hγ₁ hπA
  have hμA'_prob : IsProbDist μA' := isProbDist_of_mem_occupancyPolyhedron hP hν₀ hγ₁ hμA'_poly
  have hπEps : IsStochasticMatrix πEps := isStochasticMatrix_inducedPolicy hμEps.nonneg
  have hvEps_mem : (cA, vEps) ∈ (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ))) :=
    mem_rlfdPrimalSet_iff.mpr ⟨hcA, normValueFun_mem_closedBall_one hP hγ₀ hγ₁ hcA hπEps⟩
  have hsup : rlfdLagrangian P γ α cHat μE cuEps μA' ≤
      sSup (rlfdLagrangian P γ α cHat μE cuEps '' {μ' : S × A → ℝ | IsProbDist μ'}) :=
    le_csSup (bddAbove_rlfdLagrangian_right P γ α cHat μE cuEps) ⟨μA', hμA'_prob, rfl⟩
  have hinf : sInf ((fun cu' ↦ rlfdLagrangian P γ α cHat μE cu' μEps) ''
        (rlfdPrimalSet : Set ((S × A → ℝ) × (S → ℝ)))) ≤
      rlfdLagrangian P γ α cHat μE (cA, vEps) μEps :=
    csInf_le (bddBelow_rlfdLagrangian_left P γ α cHat μE μEps) ⟨(cA, vEps), hvEps_mem, rfl⟩
  have hlag1 : rlfdLagrangian P γ α cHat μE cuEps μA' =
      α * ‖WithLp.toLp 2 (cuEps.1 - cHat)‖ ^ 2 +
        expectedDiscountedCost P ν₀ γ cuEps.1 πE -
        expectedDiscountedCost P ν₀ γ cuEps.1 πA := by
    rw [rlfdLagrangian_def, sub_dotProduct, dotProduct_slack_eq_sub hμE_poly,
      dotProduct_slack_eq_sub hμA'_poly,
      ← expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ cuEps.1 hπE,
      ← expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ cuEps.1 hπA]
    ring
  have hlag2 : rlfdLagrangian P γ α cHat μE (cA, vEps) μEps =
      α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
        expectedDiscountedCost P ν₀ γ cA πE -
        expectedDiscountedCost P ν₀ γ cA πEps := by
    rw [rlfdLagrangian_apply, sub_dotProduct, dotProduct_slack_eq_sub hμE_poly,
      dotProduct_slack_normValueFun_inducedPolicy_eq_zero hP hγ₀ hγ₁ cA hμEps.nonneg, sub_zero,
      ← expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ cA hπE,
      ← expectedDiscountedCost_def]
    ring
  have hopt_le : optExpectedDiscountedCost P ν₀ γ cA ≤
      expectedDiscountedCost P ν₀ γ cA πEps :=
    optExpectedDiscountedCost_le_expectedDiscountedCost hP hν₀ hγ₀ hγ₁ cA hπEps
  rw [rlfdGap_def]
  linarith

/-- **Proposition 4 (`prop:epsilonapproxOptimality`, `main.tex` lines 489–511)**:
Let $((c^\epsilon, u^\epsilon), \mu^\epsilon)$ be any expected $\epsilon$-approximate solution of
$\mathrm{RLfD}_\alpha$ (`eq:newproblem`) on a probability space $(\Omega, \mu_P)$, and let
$((c_A, u_A), \mu_A)$ be any optimal solution of $\mathrm{RLfD}_\alpha$ with induced policy
$\pi_A = \pi_{\mu_A}$. Then
$$\mathbb{E}\!\left[\alpha\Vert c^\epsilon - \hat{c}\Vert_2^2 + \rho_{c^\epsilon}(\pi_E)
  - \rho_{c^\epsilon}(\pi_A)\right]
  \le \epsilon + \alpha\Vert c_A - \hat{c}\Vert_2^2 + \rho_{c_A}(\pi_E) - \rho^*_{c_A}.$$
Note that $\mu^\epsilon$ is not required to lie in the occupancy polyhedron $\mathcal{F}$. -/
theorem expected_ioAL_suboptimality_le_of_isExpectedEpsApproxRLfDSolution
    {Ω : Type*} [MeasurableSpace Ω] [DecidableEq S] [Nonempty A]
    {μP : Measure Ω} {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (α : ℝ) (cHat : S × A → ℝ) {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE)
    {ε : ℝ} {cuEps : Ω → (S × A → ℝ) × (S → ℝ)} {μEps : Ω → S × A → ℝ}
    (hEps : IsExpectedEpsApproxRLfDSolution μP P γ α cHat (occupancyMeasure P ν₀ γ πE) ε cuEps μEps)
    {cA : S × A → ℝ} {uA : S → ℝ} {μA : S × A → ℝ}
    (hOpt : IsRLfDOptimalSolution P γ α cHat (occupancyMeasure P ν₀ γ πE) (cA, uA) μA) :
    Integrable (fun ω ↦ α * ‖WithLp.toLp 2 ((cuEps ω).1 - cHat)‖ ^ 2 +
        expectedDiscountedCost P ν₀ γ (cuEps ω).1 πE -
        expectedDiscountedCost P ν₀ γ (cuEps ω).1 (inducedPolicy μA)) μP ∧
    ∫ ω, (α * ‖WithLp.toLp 2 ((cuEps ω).1 - cHat)‖ ^ 2 +
        expectedDiscountedCost P ν₀ γ (cuEps ω).1 πE -
        expectedDiscountedCost P ν₀ γ (cuEps ω).1 (inducedPolicy μA)) ∂μP ≤
      ε + α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
        expectedDiscountedCost P ν₀ γ cA πE -
        optExpectedDiscountedCost P ν₀ γ cA := by
  rw [isExpectedEpsApproxRLfDSolution_def] at hEps
  rcases hEps with ⟨hProb, hcu_mem, hμ_prob, hc_int, _, _, hgap_int, hgap_le⟩
  rcases isRLfDOptimalSolution_iff.mp hOpt with ⟨hcuA_mem, hμA_prob, _, _⟩
  have hcA : cA ∈ Metric.closedBall 0 1 := (mem_rlfdPrimalSet_iff.mp hcuA_mem).1
  have hπA : IsStochasticMatrix (inducedPolicy μA) :=
    isStochasticMatrix_inducedPolicy hμA_prob.nonneg
  let μE := occupancyMeasure P ν₀ γ πE
  let μA' := occupancyMeasure P ν₀ γ (inducedPolicy μA)
  let φ : (S × A → ℝ) → ℝ := fun c ↦
    α * ‖WithLp.toLp 2 (c - cHat)‖ ^ 2 + μE ⬝ᵥ c - μA' ⬝ᵥ c
  have hφ_eq : ∀ c : S × A → ℝ,
      α * ‖WithLp.toLp 2 (c - cHat)‖ ^ 2 +
        expectedDiscountedCost P ν₀ γ c πE -
        expectedDiscountedCost P ν₀ γ c (inducedPolicy μA) = φ c := fun c ↦ by
    simp only [φ, μE, μA',
      expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ c hπE,
      expectedDiscountedCost_eq_dotProduct_occupancyMeasure hP ν₀ hγ₀ hγ₁ c hπA]
  have hφ_cont : Continuous φ := by
    simp_rw [φ, dotProduct]
    refine ((continuous_const.mul
      (((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)).norm.pow 2)).add
      (continuous_finsetSum _ fun sa _ ↦ continuous_const.mul (continuous_apply sa))).sub
      (continuous_finsetSum _ fun sa _ ↦ continuous_const.mul (continuous_apply sa))
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (0 : S × A → ℝ) 1).image hφ_cont).isBounded.subset_closedBall 0
  have hφ_int : Integrable (fun ω ↦ φ (cuEps ω).1) μP :=
    Integrable.of_bound (hφ_cont.comp_aestronglyMeasurable hc_int.aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun ω ↦ by
        have hmem := hM ⟨(cuEps ω).1, (mem_rlfdPrimalSet_iff.mp (hcu_mem ω)).1, rfl⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
  simp_rw [hφ_eq]
  let C₀ : ℝ := α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
    expectedDiscountedCost P ν₀ γ cA πE - optExpectedDiscountedCost P ν₀ γ cA
  have hpw : ∀ ω, φ (cuEps ω).1 ≤
      rlfdGap P γ α cHat (occupancyMeasure P ν₀ γ πE) (cuEps ω) (μEps ω) + C₀ := fun ω ↦ by
    rw [← hφ_eq]
    have h := ioAL_suboptimality_le_rlfdGap hP hν₀ hγ₀ hγ₁ α cHat hπE hcA hμA_prob
      (cuEps ω) (hμ_prob ω)
    dsimp only [C₀]; linarith
  refine ⟨hφ_int, ?_⟩
  have hint_le : ∫ ω, φ (cuEps ω).1 ∂μP ≤
      ∫ ω, (rlfdGap P γ α cHat (occupancyMeasure P ν₀ γ πE) (cuEps ω) (μEps ω) + C₀) ∂μP :=
    integral_mono hφ_int (hgap_int.add (integrable_const C₀)) hpw
  rw [integral_add hgap_int (integrable_const C₀), integral_const, probReal_univ,
    one_smul] at hint_le
  dsimp only [C₀] at hint_le
  linarith

/-- End-to-end corollary combining `exists_isRLfDOptimalSolution`, Theorem 2
(`isExpectedEpsApproxRLfDSolution_rlfdSMDOutput`), and Proposition 4
(`expected_ioAL_suboptimality_le_of_isExpectedEpsApproxRLfDSolution`): the Algorithm 1
(SMD-RLfD) output achieves expected objective value within $\epsilon$ of an optimal RLfD saddle
point $((c_A, u_A), \mu_A)$ solving `IsIOALOptimal` on $\mathbb{B}_1^{|S||A|}$. -/
theorem expected_ioAL_suboptimality_rlfdSMDOutput_le [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {γ α ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα : 0 ≤ α)
    {cHat : S × A → ℝ} (hcHat : cHat ∈ Metric.closedBall 0 1)
    {πE : Matrix S A ℝ} (hπE : IsStochasticMatrix πE)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {T : ℕ} (hT1 : 1 ≤ T)
    (hT : rlfdHorizonThreshold S A γ α ε ≤ (T : ℝ)) :
    ∃ (cA : S × A → ℝ) (uA : S → ℝ) (μA : S × A → ℝ),
      IsRLfDOptimalSolution P γ α cHat (occupancyMeasure P ν₀ γ πE) (cA, uA) μA ∧
      IsIOALOptimal P γ α (Metric.closedBall 0 1) cHat (occupancyMeasure P ν₀ γ πE) cA uA ∧
      IsOptimalPolicy P ν₀ γ cA (inducedPolicy μA) ∧
      ∫ h, (α * ‖WithLp.toLp 2 ((rlfdSMDOutputCU γ α ε cHat T h).1 - cHat)‖ ^ 2 +
          expectedDiscountedCost P ν₀ γ (rlfdSMDOutputCU γ α ε cHat T h).1 πE -
          expectedDiscountedCost P ν₀ γ (rlfdSMDOutputCU γ α ε cHat T h).1 (inducedPolicy μA))
        ∂(rlfdSMDRolloutMeasure P γ α ε cHat (occupancyMeasure P ν₀ γ πE) T) ≤
        ε + α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
          expectedDiscountedCost P ν₀ γ cA πE -
          optExpectedDiscountedCost P ν₀ γ cA := by
  obtain ⟨cA, uA, μA, hOpt, _, _, hIOAL, hOptPol, _⟩ :=
    exists_isRLfDOptimalSolution hP hν₀ hγ₀ hγ₁ hα cHat hπE
  have hEps := isExpectedEpsApproxRLfDSolution_rlfdSMDOutput hP hγ₀ hγ₁ hα hcHat
    (isProbDist_occupancyMeasure hP hν₀ hγ₀ hγ₁ hπE) hε₀ hε₁ hT1 hT
  have ⟨_, hsub⟩ :=
    expected_ioAL_suboptimality_le_of_isExpectedEpsApproxRLfDSolution hP hν₀ hγ₀ hγ₁ α cHat hπE
      hEps hOpt
  exact ⟨cA, uA, μA, hOpt, hIOAL, hOptPol, hsub⟩

end Proposition4

section EndToEndWitness

/-- Joint non-vacuity witness on a non-degenerate two-state, two-action (`Fin 2`, `Fin 2`) MDP
with stochastic transitions, strictly positive initial distribution, non-constant prior cost
$\hat{c} \in \mathbb{B}_1^4$, regularization $\alpha = 1/2 > 0$, discount $\gamma = 1/2$,
accuracy $\epsilon = 1/2$, and finite horizon $T$: verifies all joint hypotheses and conclusions
of Theorem 2 (`isExpectedEpsApproxRLfDSolution_rlfdSMDOutput`) and Proposition 4
(`expected_ioAL_suboptimality_le_of_isExpectedEpsApproxRLfDSolution`). -/
theorem exists_nontrivial_rlfd_end_to_end_witness :
    ∃ (P : Fin 2 → Fin 2 → Fin 2 → ℝ) (ν₀ : Fin 2 → ℝ) (γ α ε : ℝ)
      (cHat : Fin 2 × Fin 2 → ℝ) (πE : Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ)
      (cA : Fin 2 × Fin 2 → ℝ) (uA : Fin 2 → ℝ) (μA : Fin 2 × Fin 2 → ℝ),
      IsMDPTransitionKernel P ∧ IsProbDist ν₀ ∧ (∀ s, 0 < ν₀ s) ∧
      0 < γ ∧ γ < 1 ∧ 0 < α ∧ 0 < ε ∧ ε < 1 ∧
      cHat ∈ Metric.closedBall 0 1 ∧ cHat (0, 0) ≠ cHat (0, 1) ∧
      IsStochasticMatrix πE ∧ 1 ≤ T ∧
      IsExpectedEpsApproxRLfDSolution
        (rlfdSMDRolloutMeasure P γ α ε cHat (occupancyMeasure P ν₀ γ πE) T)
        P γ α cHat (occupancyMeasure P ν₀ γ πE) ε
        (rlfdSMDOutputCU γ α ε cHat T) (rlfdSMDOutputMu γ α ε cHat T) ∧
      IsRLfDOptimalSolution P γ α cHat (occupancyMeasure P ν₀ γ πE) (cA, uA) μA ∧
      IsIOALOptimal P γ α (Metric.closedBall 0 1) cHat (occupancyMeasure P ν₀ γ πE) cA uA ∧
      IsOptimalPolicy P ν₀ γ cA (inducedPolicy μA) ∧
      ∫ h, (α * ‖WithLp.toLp 2 ((rlfdSMDOutputCU γ α ε cHat T h).1 - cHat)‖ ^ 2 +
          expectedDiscountedCost P ν₀ γ (rlfdSMDOutputCU γ α ε cHat T h).1 πE -
          expectedDiscountedCost P ν₀ γ (rlfdSMDOutputCU γ α ε cHat T h).1 (inducedPolicy μA))
        ∂(rlfdSMDRolloutMeasure P γ α ε cHat (occupancyMeasure P ν₀ γ πE) T) ≤
        ε + α * ‖WithLp.toLp 2 (cA - cHat)‖ ^ 2 +
          expectedDiscountedCost P ν₀ γ cA πE -
          optExpectedDiscountedCost P ν₀ γ cA := by
  let P : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s a s' ↦
    if a = 0 then (if s' = s then 3 / 4 else 1 / 4) else (if s' = s then 1 / 4 else 3 / 4)
  let ν₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let γ : ℝ := 1 / 2
  let α : ℝ := 1 / 2
  let ε : ℝ := 1 / 2
  let cHat : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.1 = sa.2 then -1 / 2 else 1 / 2
  let πE : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ a ↦ if a = 0 then 3 / 4 else 1 / 4
  have hP : IsMDPTransitionKernel P := isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s s' ↦ by fin_cases a <;> fin_cases s <;> fin_cases s' <;> norm_num [P],
      fun s ↦ by fin_cases a <;> fin_cases s <;> norm_num [P, Fin.sum_univ_two]⟩
  have hν₀ : IsProbDist ν₀ := isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num [ν₀], by norm_num [ν₀, Fin.sum_univ_two]⟩
  have hν₀_pos : ∀ s, 0 < ν₀ s := fun _ ↦ by norm_num [ν₀]
  have hγ₀ : (0 : ℝ) < γ := by norm_num [γ]
  have hγ₁ : γ < 1 := by norm_num [γ]
  have hα_pos : (0 : ℝ) < α := by norm_num [α]
  have hε₀ : (0 : ℝ) < ε := by norm_num [ε]
  have hε₁ : ε < 1 := by norm_num [ε]
  have hcHat : cHat ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    rintro ⟨s, a⟩; fin_cases s <;> fin_cases a <;> norm_num [cHat]
  have hπE : IsStochasticMatrix πE :=
    ⟨fun s a ↦ by fin_cases s <;> fin_cases a <;> norm_num [πE],
      fun s ↦ by fin_cases s <;> norm_num [πE, Fin.sum_univ_two]⟩
  let T : ℕ := max 1 ⌈rlfdHorizonThreshold (Fin 2) (Fin 2) γ α ε⌉₊
  have hT1 : 1 ≤ T := le_max_left 1 _
  have hT : rlfdHorizonThreshold (Fin 2) (Fin 2) γ α ε ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hEps := isExpectedEpsApproxRLfDSolution_rlfdSMDOutput hP hγ₀ hγ₁ hα_pos.le hcHat
    (isProbDist_occupancyMeasure hP hν₀ hγ₀ hγ₁ hπE) hε₀ hε₁ hT1 hT
  obtain ⟨cA, uA, μA, hOpt, hIOAL, hOptPol, hsub⟩ :=
    expected_ioAL_suboptimality_rlfdSMDOutput_le hP hν₀ hγ₀ hγ₁ hα_pos.le hcHat hπE hε₀ hε₁ hT1 hT
  exact ⟨P, ν₀, γ, α, ε, cHat, πE, T, cA, uA, μA, hP, hν₀, hν₀_pos, hγ₀, hγ₁, hα_pos, hε₀, hε₁,
    hcHat, by norm_num [cHat], hπE, hT1, hEps, hOpt, hIOAL, hOptPol, hsub⟩

end EndToEndWitness

end Papers.arxiv_2505_21639

end
