module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Sunmook Choi, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Sub-optimality of the Separation Principle for Quadratic Control
   from Bilinear Observations", arXiv:2504.11555v2, https://arxiv.org/abs/2504.11555. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11555.KalmanOptimality
public import Papers.arxiv_2504_11555.DynamicProgramming

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# General-Horizon $L^2(P)$ Trajectory Bounds and Tail Policy Replacement

Foundational $L^2(P)$ regularity and policy-replacement lemmas for finite-horizon closed-loop
$\mathrm{LDS\text{-}BO}$ trajectories (`newfile.tex:1254-1259`, Section 4.1
`newfile.tex:1403-1495`):

1. **$L^2(P)$ trajectory bounds**: `memLp_ldsbo_of_finiteCost` shows that any finite-cost
   admissible policy yields coordinatewise $L^2(P)$ states up to horizon $T$ and controls before
   $T$; `memLp_bilinearKalmanState_of_memLp_ldsboState` transfers $L^2(P)$ integrability to the
   Kalman state estimate $\hat{x}_{s|s-1}$.
2. **Tail policy replacement (`tailLQGStagePolicy`)**: replaces an admissible policy $\mu$ from
   stage $k$ onward by a stage-$k$ law $u_k$ and the optimal stage-$(k+1)$ LQG law
   $u_{k+1}^{\mathrm{LQG}}$, preserving measurability and prefix trajectories up to stage $k$.

## Main declarations

- `Papers.arxiv_2504_11555.memLp_ldsbo_of_finiteCost`,
  `Papers.arxiv_2504_11555.memLp_bilinearKalmanState_of_memLp_ldsboState`,
  `Papers.arxiv_2504_11555.tailLQGStagePolicy`,
  `Papers.arxiv_2504_11555.measurable_tailLQGStagePolicy`,
  `Papers.arxiv_2504_11555.ldsboHistory_tailLQGStagePolicy_eq`,
  `Papers.arxiv_2504_11555.ldsboState_tailLQGStagePolicy_eq`,
  `Papers.arxiv_2504_11555.ldsboControl_tailLQGStagePolicy_lt_eq`,
  `Papers.arxiv_2504_11555.ldsboControl_tailLQGStagePolicy_self_eq`,
  `Papers.arxiv_2504_11555.ldsboControl_tailLQGStagePolicy_succ_eq`.

## Source correspondence

Formalized from `newfile.tex` (`arXiv:2504.11555v2`):
- Eq. `(2.2)` (`newfile.tex:1254-1259`), Definition 1 (`newfile.tex:1265-1267`), and Section 4.1
  (`newfile.tex:1403-1495`): $L^2(P)$ regularity and tail-policy replacement infrastructure.
-/

public section

open MeasureTheory ProbabilityTheory WithLp Filter
open scoped BigOperators Matrix ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2504_11555

section GeneralTailHelpers

/-- Measurability of a quadratic form `v ω ⬝ᵥ (M *ᵥ v ω)`. -/
lemma measurable_dotProduct_mulVec_gh {d Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    (M : Matrix d d ℝ) {v : Ω → d → ℝ} (hv : Measurable v) :
    Measurable (fun ω ↦ v ω ⬝ᵥ (M *ᵥ v ω)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (measurable_pi_apply i |>.comp hv).mul
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j |>.comp hv))

private lemma exists_pos_dotProduct_mulVec_ge_norm_sq_gh {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : d → ℝ, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  obtain ⟨δ, hδ, hpos⟩ := Matrix.PosDef.exists_pos_posDef_sub_smul_one hM
  refine ⟨δ, hδ, fun v ↦ ?_⟩
  have h := hpos.posSemidef.dotProduct_mulVec_nonneg v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at h
  exact h

private lemma sq_coord_le_dotProduct_mulVec_gh {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : d → ℝ) (i : d), v i ^ 2 ≤ (v ⬝ᵥ (M *ᵥ v)) / δ := by
  obtain ⟨δ, hδ, hquad⟩ := exists_pos_dotProduct_mulVec_ge_norm_sq_gh hM
  refine ⟨δ, hδ, fun v i ↦ ?_⟩
  have hi : v i ^ 2 ≤ v ⬝ᵥ v := by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg (v j))
      (Finset.mem_univ i)
  exact (le_div_iff₀ hδ).mpr (by nlinarith [hquad v])

private lemma memLp_coord_of_integrable_posDef_quad_gh {d Ω : Type*} [Fintype d]
    [MeasurableSpace Ω] {P : Measure Ω} {M : Matrix d d ℝ} (hM : M.PosDef)
    {X : Ω → d → ℝ} (hX : Measurable X)
    (hInt : Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) P) (i : d) :
    MemLp (fun ω ↦ X ω i) 2 P := by
  obtain ⟨δ, hδ, hbd⟩ := sq_coord_le_dotProduct_mulVec_gh hM
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω i) P :=
    ((measurable_pi_apply i).comp hX).aestronglyMeasurable
  have hsq_int : Integrable (fun ω ↦ (X ω i) ^ 2) P := by
    refine (hInt.div_const δ).mono'
      (((measurable_pi_apply i).comp hX).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbd (X ω) i
  exact (memLp_two_iff_integrable_sq hmeas).mpr hsq_int

/-- Integrability of quadratic forms `X ω ⬝ᵥ (M *ᵥ X ω)` from coordinatewise $L^2(P)$ bounds. -/
lemma integrable_quad_of_memLp_gh {d Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    {P : Measure Ω} (M : Matrix d d ℝ) {X : Ω → d → ℝ}
    (hMemLp : ∀ i : d, MemLp (fun ω ↦ X ω i) 2 P) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) P := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  exact (((hMemLp i).integrable_mul (hMemLp j)).const_mul (M i j)).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

/-- Nonnegativity of `(M * S).trace` for positive semidefinite matrices `M` and `S`. -/
lemma trace_mul_nonneg_of_posSemidef_gh {n : Type*} [Fintype n]
    {M S : Matrix n n ℝ} (hM : M.PosSemidef) (hS : S.PosSemidef) :
    0 ≤ (M * S).trace := by
  classical
  open scoped MatrixOrder in
  set V := CFC.sqrt S
  have hV_psd : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hVH : Vᴴ = V := hV_psd.isHermitian.eq
  have hVV : V * V = S := by simpa only [sq] using CFC.sq_sqrt S
  have htr : (M * S).trace = (V * M * Vᴴ).trace := by
    rw [← hVV, ← Matrix.mul_assoc, Matrix.trace_mul_comm (M * V) V, hVH, Matrix.mul_assoc]
  rw [htr]
  exact (hM.mul_mul_conjTranspose_same V).trace_nonneg

/-- Coordinatewise $L^2$ integrability under `ProbabilityTheory.multivariateGaussian`. -/
lemma memLp_ofLp_multivariateGaussian_gh {d : Type*} [Fintype d] [DecidableEq d]
    (m : d → ℝ) (S : Matrix d d ℝ) (i : d) :
    MemLp (fun y : EuclideanSpace ℝ d ↦ y.ofLp i) 2
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) S) := by
  let proj_i : StrongDual ℝ (EuclideanSpace ℝ d) :=
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)).toContinuousLinearMap
  exact IsGaussian.memLp_dual (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) S)
    proj_i 2 (by simp)

/-- Mean vector of `fun y ↦ y.ofLp` under `ProbabilityTheory.multivariateGaussian`. -/
lemma vecMean_ofLp_multivariateGaussian_gh {d : Type*} [Fintype d] [DecidableEq d]
    (m : d → ℝ) (S : Matrix d d ℝ) :
    ProbabilityTheory.vecMean (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) S)
      (fun y : EuclideanSpace ℝ d ↦ y.ofLp) = m := by
  let ν := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) S
  ext i; rw [ProbabilityTheory.vecMean_apply]
  let proj_i : StrongDual ℝ (EuclideanSpace ℝ d) :=
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)).toContinuousLinearMap
  simpa [proj_i, ν, ProbabilityTheory.integral_id_multivariateGaussian] using
    proj_i.integral_comp_comm ((IsGaussian.memLp_id ν 1 (by simp)).integrable le_rfl)

/-- Covariance matrix of `fun y ↦ y.ofLp` under `ProbabilityTheory.multivariateGaussian`. -/
lemma vecCov_ofLp_multivariateGaussian_gh {d : Type*} [Fintype d] [DecidableEq d]
    (m : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosSemidef) :
    ProbabilityTheory.vecCov (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) S)
      (fun y : EuclideanSpace ℝ d ↦ y.ofLp) = S := by
  ext i j; rw [ProbabilityTheory.vecCov_apply]
  exact ProbabilityTheory.covariance_eval_multivariateGaussian hS i j

/-- Expansion of `(a + b) ⬝ᵥ (M *ᵥ (a + b))` for symmetric `M`. -/
lemma dotProduct_mulVec_add_symm_gh {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.IsSymm) (a b : d → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (M *ᵥ b) := by
  have hba : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec]
    conv_lhs => rw [← hM.eq, Matrix.vecMul_transpose, dotProduct_comm]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hba]; ring

/-- Mean shift for `ProbabilityTheory.vecMean` under subtracting a constant vector. -/
lemma vecMean_sub_const_gh {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ι → ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P)
    (c : ι → ℝ) :
    ProbabilityTheory.vecMean P (fun ω ↦ X ω - c) = ProbabilityTheory.vecMean P X - c := by
  ext i
  rw [Pi.sub_apply, ProbabilityTheory.vecMean_apply, ProbabilityTheory.vecMean_apply]
  simp_rw [Pi.sub_apply]
  rw [integral_sub (hX i) (integrable_const _), integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- Covariance additivity for independent $L^2(P)$ random vectors. -/
lemma vecCov_add_of_indepFun_gh {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hind : X ⟂ᵢ[P] Y) :
    ProbabilityTheory.vecCov P (fun ω ↦ X ω + Y ω) =
      ProbabilityTheory.vecCov P X + ProbabilityTheory.vecCov P Y := by
  ext i j
  rw [Matrix.add_apply, ProbabilityTheory.vecCov_apply, ProbabilityTheory.vecCov_apply,
    ProbabilityTheory.vecCov_apply]
  have h1 : cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] = 0 := by
    simpa only [Function.comp_def] using
      (hind.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero (hX i) (hY j)
  have h2 : cov[fun ω ↦ Y ω i, fun ω ↦ X ω j; P] = 0 := by
    simpa only [Function.comp_def] using
      (hind.symm.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
        (hY i) (hX j)
  change cov[(fun ω ↦ X ω i) + (fun ω ↦ Y ω i), (fun ω ↦ X ω j) + (fun ω ↦ Y ω j); P] = _
  rw [covariance_add_left (hX i) (hY i) ((hX j).add (hY j)),
    covariance_add_right (hX i) (hX j) (hY j),
    covariance_add_right (hY i) (hX j) (hY j), h1, h2]
  ring

end GeneralTailHelpers

section GeneralHorizonLpAndPolicy

/-- Finite-cost policies induce coordinatewise $L^2(P)$ states up to horizon `T` and controls
strictly before `T`. -/
lemma memLp_ldsbo_of_finiteCost.{u} {m n : Type u} {p Ω : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R) (_hCov : IsWellPosedNoiseCov cov₀ covW covZ)
    (xhat₀ : n → ℝ) {P : Measure Ω}
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    {T : ℕ} {μ : AdmissiblePolicy p m}
    (hFin : IsFiniteCostPolicy A B C₀ C Q Q_T R T P x₀ w z μ)
    (t : ℕ) (ht : t ≤ T) :
    (∀ i : n, MemLp
      (fun ω ↦ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t i) 2 P) ∧
    (t < T → ∀ j : p, MemLp
      (fun ω ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t j) 2 P) := by
  obtain ⟨hμ, hInt_cost⟩ := (isFiniteCostPolicy_iff A B C₀ C Q Q_T R T P x₀ w z μ).mp hFin
  obtain ⟨hQT, hQ, hR⟩ := isWellPosedCostMatrices_iff.mp hCost
  have hX_meas : ∀ s, Measurable
      (fun ω ↦ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) := fun s ↦
    measurable_ldsboState A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hμ s
  have hU_meas : ∀ s, Measurable
      (fun ω ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) := fun s ↦
    measurable_ldsboControl A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hμ s
  have hQ_nn : ∀ s ω, 0 ≤ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
      (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) := fun s ω ↦
    hQ.posSemidef.dotProduct_mulVec_nonneg _
  have hR_nn : ∀ s ω, 0 ≤ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
      (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) := fun s ω ↦
    hR.posSemidef.dotProduct_mulVec_nonneg _
  have hQT_nn : ∀ ω, 0 ≤ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ T ⬝ᵥ
      (Q_T *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ T) := fun ω ↦
    hQT.posSemidef.dotProduct_mulVec_nonneg _
  constructor
  · intro i
    have hQuad_int : Integrable (fun ω ↦
        ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t ⬝ᵥ
          (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)) P := by
      by_cases hlt : t < T
      · refine hInt_cost.mono' (measurable_dotProduct_mulVec_gh Q (hX_meas t)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (hQ_nn t ω), finiteHorizonQuadraticCost_def]
        have hsum_nn : 0 ≤ ∑ s ∈ Finset.range T,
            (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
              (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) +
            ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
              (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)) :=
          Finset.sum_nonneg fun s _ ↦ add_nonneg (hQ_nn s ω) (hR_nn s ω)
        have hterm : ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t ⬝ᵥ
              (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) ≤
            ∑ s ∈ Finset.range T,
              (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
                (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) +
              ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
                (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)) :=
          le_trans (le_add_of_nonneg_right (hR_nn t ω))
            (Finset.single_le_sum (f := fun s ↦
              ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
                (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) +
              ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
                (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s))
              (fun s _ ↦ add_nonneg (hQ_nn s ω) (hR_nn s ω)) (Finset.mem_range.mpr hlt))
        linarith [hQT_nn ω, hsum_nn]
      · have hteq : t = T := le_antisymm ht (not_lt.mp hlt)
        subst hteq
        have hXT_int : Integrable (fun ω ↦
            ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t ⬝ᵥ
              (Q_T *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)) P := by
          refine hInt_cost.mono'
            (measurable_dotProduct_mulVec_gh Q_T (hX_meas t)).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (hQT_nn ω), finiteHorizonQuadraticCost_def]
          have hsum_nn : 0 ≤ ∑ s ∈ Finset.range t,
              (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
                (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) +
              ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
                (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)) :=
            Finset.sum_nonneg fun s _ ↦ add_nonneg (hQ_nn s ω) (hR_nn s ω)
          linarith
        exact integrable_quad_of_memLp_gh Q (fun k ↦
          memLp_coord_of_integrable_posDef_quad_gh hQT (hX_meas t) hXT_int k)
    exact memLp_coord_of_integrable_posDef_quad_gh hQ (hX_meas t) hQuad_int i
  · intro hlt j
    have hQuad_int : Integrable (fun ω ↦
        ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t ⬝ᵥ
          (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)) P := by
      refine hInt_cost.mono' (measurable_dotProduct_mulVec_gh R (hU_meas t)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hR_nn t ω), finiteHorizonQuadraticCost_def]
      have hterm : ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t ⬝ᵥ
            (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) ≤
          ∑ s ∈ Finset.range T,
            (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
              (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) +
            ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
              (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)) :=
        le_trans (le_add_of_nonneg_left (hQ_nn t ω))
          (Finset.single_le_sum (f := fun s ↦
            ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
              (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) +
            ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s ⬝ᵥ
              (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s))
            (fun s _ ↦ add_nonneg (hQ_nn s ω) (hR_nn s ω)) (Finset.mem_range.mpr hlt))
      linarith [hQT_nn ω]
    exact memLp_coord_of_integrable_posDef_quad_gh hR (hU_meas t) hQuad_int j

/-- Conditional posterior mean `bilinearKalmanState ... s` inherits coordinatewise $L^2(P)$
integrability whenever `ldsboState ... s` is in $L^2(P)$. -/
lemma memLp_bilinearKalmanState_of_memLp_ldsboState.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    {ν : AdmissiblePolicy p m} (hν : IsMeasurableAdmissiblePolicy ν) (s : ℕ)
    (hXs_Lp : ∀ i : n, MemLp
      (fun ω ↦ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν s i) 2 P) :
    ∀ i : n, MemLp (fun ω ↦
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)
        (fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s i) 2 P := by
  let Is (ω : Ω) := ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν s
  let Xs (ω : Ω) := ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν s
  let Xts (ω : Ω) : EuclideanSpace ℝ n := WithLp.toLp 2 (Xs ω)
  let κs := kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ s
  have hIs_meas : Measurable Is :=
    measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hν s
  have hXts_meas : Measurable Xts :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      (measurable_ldsboState A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hν
        s)
  let q : InfoHistory p m s × EuclideanSpace ℝ n → ℝ := fun z ↦
    z.2.ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ z.2.ofLp)
  have hq_meas : Measurable q :=
    measurable_dotProduct_mulVec_gh 1
      ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp measurable_snd)
  have hq_int_P : Integrable (fun ω ↦ Xs ω ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ Xs ω)) P :=
    integrable_quad_of_memLp_gh 1 hXs_Lp
  have hq_comp_int : Integrable q ((P.map Is) ⊗ₘ κs) := by
    rw [← map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hν s]
    refine (integrable_map_measure hq_meas.aestronglyMeasurable
      (hIs_meas.prodMk hXts_meas).aemeasurable).mpr ?_
    change Integrable (fun ω ↦ q (Is ω, Xts ω)) P
    simpa only [q, Is, Xts, Xs] using hq_int_P
  have h_inner : ∀ h : InfoHistory p m s,
      (∫ y, q (h, y) ∂(κs h)) =
        ((1 : Matrix n n ℝ) * bilinearKalmanCov A C₀ C covW covZ cov₀
          (extendFinSeqZero h.1) s).trace +
        bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) s ⬝ᵥ
          bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero h.1) (extendFinSeqZero h.2) s := by
    intro h
    let xhat_h := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
      (extendFinSeqZero h.1) (extendFinSeqZero h.2) s
    let covX_h := bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) s
    have hcovX_psd : covX_h.PosSemidef :=
      posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero h.1) s
    have hLp_y : ∀ i : n, MemLp (fun y : EuclideanSpace ℝ n ↦ y.ofLp i) 2
        (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat_h) covX_h) :=
      memLp_ofLp_multivariateGaussian_gh xhat_h covX_h
    simp only [q, κs, kalmanPosteriorKernel_apply]
    change ∫ y, y.ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ y.ofLp) ∂(ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 xhat_h) covX_h) = _
    rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add (1 : Matrix n n ℝ) hLp_y,
      vecMean_ofLp_multivariateGaussian_gh, vecCov_ofLp_multivariateGaussian_gh _ hcovX_psd,
      Matrix.one_mulVec]
  have hsum_int : Integrable (fun ω ↦
      ((1 : Matrix n n ℝ) * bilinearKalmanCov A C₀ C covW covZ cov₀
        (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s).trace +
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)
        (fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s ⬝ᵥ
        bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)
          (fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s) P := by
    have h1 : Integrable (fun ω ↦ ∫ y, q (Is ω, y) ∂(κs (Is ω))) P :=
      (integrable_map_measure hq_comp_int.integral_compProd.aestronglyMeasurable
        hIs_meas.aemeasurable).mp hq_comp_int.integral_compProd
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [h_inner (Is ω)]
    dsimp only [Is]
    rw [bilinearKalmanCov_extendFinSeqZero_ldsboHistory,
      bilinearKalmanState_extendFinSeqZero_ldsboHistory]
  have h_ext_meas : Measurable (fun ω ↦
      (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r,
       fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)) := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun r ↦ ?_) (measurable_pi_iff.mpr fun r ↦ ?_)
    · exact measurable_ldsboControl A B C₀ C hReal.measurable_x₀ hReal.measurable_w
        hReal.measurable_z hν r
    · exact measurable_ldsboOutput A B C₀ C hReal.measurable_x₀ hReal.measurable_w
        hReal.measurable_z hν r
  have hxhat_meas : Measurable (fun ω ↦
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)
        (fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s) :=
    (measurable_bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ s).comp h_ext_meas
  have h_quad_int : Integrable (fun ω ↦
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)
        (fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s ⬝ᵥ
        ((1 : Matrix n n ℝ) *ᵥ
          bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)
            (fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s)) P := by
    refine hsum_int.mono' (measurable_dotProduct_mulVec_gh 1 hxhat_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hcov_nn : 0 ≤ ((1 : Matrix n n ℝ) * bilinearKalmanCov A C₀ C covW covZ cov₀
        (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s).trace :=
      trace_mul_nonneg_of_posSemidef_gh Matrix.PosSemidef.one
        (posSemidef_bilinearKalmanCov A C₀ C hCov _ s)
    have hdot_nn : 0 ≤ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)
        (fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s ⬝ᵥ
        bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (fun r ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r)
          (fun r ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) ν r) s :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [Matrix.one_mulVec, Real.norm_of_nonneg hdot_nn]
    linarith
  exact fun i ↦ memLp_coord_of_integrable_posDef_quad_gh Matrix.PosDef.one hxhat_meas h_quad_int i

/-- Policy agreeing with `μ` for stages `t < k`, applying `u_k` at stage `k`, applying the
last-stage LQG law $u_{k+1}^{\mathrm{LQG}}$ at stage `k + 1` (for horizon $T = k + 2$), and
applying `0` thereafter. -/
noncomputable def tailLQGStagePolicy {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) (μ : AdmissiblePolicy p m) (u_k : InfoHistory p m k → (p → ℝ)) :
    AdmissiblePolicy p m :=
  fun t h ↦
    if t < k then μ t h
    else if htk : t = k then u_k (htk ▸ h)
    else if t = k + 1 then
      lqgPolicyInput A B Q Q_T R (k + 2) (k + 1)
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) t)
    else 0

private lemma tailLQGStagePolicy_def {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) (μ : AdmissiblePolicy p m) (u_k : InfoHistory p m k → (p → ℝ))
    (t : ℕ) (h : InfoHistory p m t) :
    tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k t h =
      if t < k then μ t h
      else if htk : t = k then u_k (htk ▸ h)
      else if t = k + 1 then
        lqgPolicyInput A B Q Q_T R (k + 2) (k + 1)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero h.1) (extendFinSeqZero h.2) t)
      else 0 := rfl

/-- Measurability of `tailLQGStagePolicy` when `μ` and `u_k` are measurable. -/
lemma measurable_tailLQGStagePolicy {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ)
    {u_k : InfoHistory p m k → (p → ℝ)} (hu_k : Measurable u_k) :
    IsMeasurableAdmissiblePolicy
      (tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k) := by
  refine (isMeasurableAdmissiblePolicy_iff _).mpr fun t ↦ ?_
  by_cases hlt : t < k
  · have hfun : tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k t = μ t :=
      funext fun h ↦ by simp only [tailLQGStagePolicy_def, hlt, ↓reduceIte]
    rw [hfun]; exact (isMeasurableAdmissiblePolicy_iff μ).mp hμ t
  · by_cases htk : t = k
    · subst htk
      have hfun : tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ t μ u_k t = u_k :=
        funext fun h ↦ by
          simp only [tailLQGStagePolicy_def, lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
      rw [hfun]; exact hu_k
    · by_cases htk1 : t = k + 1
      · have hfun : tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k t =
            fun h ↦ lqgPolicyInput A B Q Q_T R (k + 2) (k + 1)
              (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
                (extendFinSeqZero h.1) (extendFinSeqZero h.2) t) :=
          funext fun h ↦ by
            rw [tailLQGStagePolicy_def]; split_ifs; rfl
        rw [hfun]
        simp_rw [lqgPolicyInput_def]
        have h_ext : Measurable (fun h : InfoHistory p m t ↦
            (extendFinSeqZero h.1, extendFinSeqZero h.2)) :=
          ((measurable_extendFinSeqZero t).comp measurable_fst).prodMk
            ((measurable_extendFinSeqZero t).comp measurable_snd)
        exact (measurable_mulVec_const _).comp
          ((measurable_bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ t).comp h_ext)
      · have hfun : tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k t =
            fun _ ↦ 0 :=
          funext fun h ↦ by
            rw [tailLQGStagePolicy_def]; split_ifs; rfl
        rw [hfun]; exact measurable_const

private lemma ldsboStep_congr_le {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ)
    {μ₁ μ₂ : AdmissiblePolicy p m} (k : ℕ)
    (h_agree : ∀ t < k, ∀ h : InfoHistory p m t, μ₁ t h = μ₂ t h)
    {t : ℕ} (ht : t ≤ k) :
    ldsboStep A B C₀ C x₀ w z μ₁ t = ldsboStep A B C₀ C x₀ w z μ₂ t := by
  induction t with
  | zero => rw [ldsboStep_zero, ldsboStep_zero]
  | succ s ih =>
    have ih' := ih (Nat.le_of_succ_le ht)
    simp only [ldsboStep_succ]
    have hhist : (ldsboStep A B C₀ C x₀ w z μ₁ s).1 = (ldsboStep A B C₀ C x₀ w z μ₂ s).1 :=
      congrArg Prod.fst ih'
    have hst : (ldsboStep A B C₀ C x₀ w z μ₁ s).2 = (ldsboStep A B C₀ C x₀ w z μ₂ s).2 :=
      congrArg Prod.snd ih'
    rw [hhist, hst, h_agree s (Nat.lt_of_succ_le ht)]

/-- Prefix invariance of `ldsboHistory` up to `t ≤ k` under `tailLQGStagePolicy`. -/
lemma ldsboHistory_tailLQGStagePolicy_eq {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) (μ : AdmissiblePolicy p m) (u_k : InfoHistory p m k → (p → ℝ))
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) {t : ℕ} (ht : t ≤ k) :
    ldsboHistory A B C₀ C x₀ w z
        (tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k) t =
      ldsboHistory A B C₀ C x₀ w z μ t := by
  simp only [ldsboHistory_def]
  rw [ldsboStep_congr_le (μ₂ := μ) A B C₀ C x₀ w z k
    (fun s hs h ↦ by simp only [tailLQGStagePolicy_def, hs, ↓reduceIte]) ht]

/-- Prefix invariance of `ldsboState` up to `t ≤ k` under `tailLQGStagePolicy`. -/
lemma ldsboState_tailLQGStagePolicy_eq {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) (μ : AdmissiblePolicy p m) (u_k : InfoHistory p m k → (p → ℝ))
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) {t : ℕ} (ht : t ≤ k) :
    ldsboState A B C₀ C x₀ w z
        (tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k) t =
      ldsboState A B C₀ C x₀ w z μ t := by
  simp only [ldsboState_def]
  rw [ldsboStep_congr_le (μ₂ := μ) A B C₀ C x₀ w z k
    (fun s hs h ↦ by simp only [tailLQGStagePolicy_def, hs, ↓reduceIte]) ht]

/-- Prefix invariance of `ldsboControl` for `t < k` under `tailLQGStagePolicy`. -/
lemma ldsboControl_tailLQGStagePolicy_lt_eq {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) (μ : AdmissiblePolicy p m) (u_k : InfoHistory p m k → (p → ℝ))
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) {t : ℕ} (ht : t < k) :
    ldsboControl A B C₀ C x₀ w z
        (tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k) t =
      ldsboControl A B C₀ C x₀ w z μ t := by
  simp only [ldsboControl_def]
  rw [ldsboHistory_tailLQGStagePolicy_eq A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k
    x₀ w z ht.le]
  simp only [tailLQGStagePolicy_def, ht, ↓reduceIte]

/-- Evaluation of `ldsboControl` at stage `k` under `tailLQGStagePolicy`. -/
lemma ldsboControl_tailLQGStagePolicy_self_eq {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) (μ : AdmissiblePolicy p m) (u_k : InfoHistory p m k → (p → ℝ))
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) :
    ldsboControl A B C₀ C x₀ w z
        (tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k) k =
      u_k (ldsboHistory A B C₀ C x₀ w z μ k) := by
  simp only [ldsboControl_def]
  rw [ldsboHistory_tailLQGStagePolicy_eq A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k
    x₀ w z le_rfl]
  simp only [tailLQGStagePolicy_def, lt_self_iff_false, ↓reduceIte, ↓reduceDIte]

/-- Evaluation of `ldsboControl` at stage `k + 1` under `tailLQGStagePolicy`. -/
lemma ldsboControl_tailLQGStagePolicy_succ_eq {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) (μ : AdmissiblePolicy p m) (u_k : InfoHistory p m k → (p → ℝ))
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) :
    let ν := tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k
    ldsboControl A B C₀ C x₀ w z ν (k + 1) =
      lqgPolicyInput A B Q Q_T R (k + 2) (k + 1)
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (ldsboControl A B C₀ C x₀ w z ν) (ldsboOutput A B C₀ C x₀ w z ν) (k + 1)) := by
  intro ν
  rw [ldsboControl_def]
  have hstep :
      ν (k + 1) (ldsboHistory A B C₀ C x₀ w z ν (k + 1)) =
        lqgPolicyInput A B Q Q_T R (k + 2) (k + 1)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero (ldsboHistory A B C₀ C x₀ w z ν (k + 1)).1)
            (extendFinSeqZero (ldsboHistory A B C₀ C x₀ w z ν (k + 1)).2) (k + 1)) := by
    simp only [ν, tailLQGStagePolicy_def, show ¬ (k + 1 < k) by omega, ↓reduceIte,
      show k + 1 ≠ k by omega, ↓reduceDIte]
  rw [hstep, bilinearKalmanState_extendFinSeqZero_ldsboHistory]

end GeneralHorizonLpAndPolicy

end Papers.arxiv_2504_11555
