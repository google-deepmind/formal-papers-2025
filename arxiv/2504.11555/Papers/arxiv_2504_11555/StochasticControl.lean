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
# Closed-Loop Dynamic Programming and Main Stochastic Control Theorems (`T = 2`)

End-to-end closed-loop stochastic optimal control theorems connecting `expectedFiniteHorizonCost`,
`IsFiniteCostPolicy`, `IsOptimalAdmissiblePolicy`, and `lqgAdmissiblePolicy` on
`CanonicalGaussianShockSpace` / general `IsGaussianLDSBORealization` probability spaces:

1. **Stage-1 and two-stage dynamic programming (`T = 2`)**: for every finite-cost measurable
   admissible policy `μ`, disintegrating the $T = 2$ closed-loop cost via
   `map_ldsboHistory_ldsboState_eq_compProd` and independence of $w_1$ yields exact Bellman
   representation `expectedFiniteHorizonCost ... μ = (Q * cov₀).trace + x₀ᵀ Q x₀ + R-term +
   𝔼[lastStageStepValue(..., μ 1 I₁)]`, proving pointwise and expected-cost optimality of the
   stage-1 LQG policy `μ₁ = lqgAdmissiblePolicy ... 1` (Eq. `(3.3)` / `newfile.tex:1413-1419`),
   together with the exact closed-loop expected cost formula `bellmanTwoStepObj A B C₀ C ...
   (μ 0 h₀) + (P₁ * covW).trace` when paired with stage-1 LQG feedback.
2. **Closed-loop Theorem 1 (`newfile.tex:1337-1339`)**: on the well-posed $1 \times 1$
   canonical Gaussian shock space matching `separation_principle_suboptimal`, for any affine policy
   $\mu_0(h_0) = L \hat{x}_0 + d, \mu_1(h_1) = L_1 \hat{x}_{1|0}(h_1) + d_1$, there exists
   $\hat{x}_0 \in \mathbb{R}$ and a measurable finite-cost policy achieving strictly lower
   `expectedFiniteHorizonCost` (`¬ ∀ xhat₀, IsOptimalAdmissiblePolicy ...`), and
   `lqgAdmissiblePolicy` is strictly suboptimal for Eq. `(2.2)` (generalized to all $T \ge 2$ in
   `GeneralHorizonControl.lean`).
3. **Closed-loop Theorem 2 (`newfile.tex:1342-1356`)**: under Theorem 2's scalar
   $T = 2$ regime ($\Sigma_z < C_1^2 A^2 \Sigma_0^2 P_1 / (B^2 K_1 + R)$ and
   $C_0 = -u_0^{\mathrm{LQG}} C_1$) on `CanonicalGaussianShockSpace`: (a) `lqgAdmissiblePolicy`
   strictly locally maximizes the stage-0 objective on `expectedFiniteHorizonCost` and is strictly
   suboptimal for `expectedFiniteHorizonCost`; (b) the nonlinear policies
   `(u_{0,±}^\star, u_1^{\mathrm{LQG}})` with `scalarNonlinearOptPlus`/`scalarNonlinearOptMinus`
   satisfy `IsOptimalAdmissiblePolicy` over all `IsFiniteCostPolicy` admissible policies.

## Main declarations

- `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_two_eq`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_two_bellman_ge`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_two_lqgStage1_eq`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_two_theorem1_suboptimal`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_two_lqg_suboptimal_theorem1`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_two_lqg_suboptimal_theorem2`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_two_lqg_strict_local_max_theorem2`,
  `Papers.arxiv_2504_11555.isOptimalAdmissiblePolicy_two_nonlinear_theorem2`.

## Source correspondence

Formalized from `newfile.tex` (`arXiv:2504.11555v2`):
- Eq. `(2.2)` (`newfile.tex:1254-1259`) & Eq. `(3.3)` (`newfile.tex:1324`, `T = 2`):
  `expectedFiniteHorizonCost_two_eq`, `expectedFiniteHorizonCost_two_bellman_ge`,
  `expectedFiniteHorizonCost_two_lqgStage1_eq`.
- Theorem 1 (`newfile.tex:1337-1339`):
  `expectedFiniteHorizonCost_two_theorem1_suboptimal`,
  `expectedFiniteHorizonCost_two_lqg_suboptimal_theorem1`.
- Theorem 2 (`newfile.tex:1342-1356`):
  `expectedFiniteHorizonCost_two_lqg_suboptimal_theorem2`,
  `expectedFiniteHorizonCost_two_lqg_strict_local_max_theorem2`,
  `isOptimalAdmissiblePolicy_two_nonlinear_theorem2`.
-/

public section

open MeasureTheory ProbabilityTheory WithLp Filter
open scoped BigOperators Matrix ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2504_11555

section QuadraticIntegrabilityHelpers

private lemma measurable_dotProduct_mulVec {d Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    (M : Matrix d d ℝ) {v : Ω → d → ℝ} (hv : Measurable v) :
    Measurable (fun ω ↦ v ω ⬝ᵥ (M *ᵥ v ω)) := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hv).mul
      ((measurable_pi_apply i).comp ((measurable_mulVec_const M).comp hv))

private lemma exists_pos_dotProduct_mulVec_ge_norm_sq {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : d → ℝ, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  obtain ⟨δ, hδ, hMsub⟩ := Matrix.PosDef.exists_pos_posDef_sub_smul_one hM
  refine ⟨δ, hδ, fun v ↦ ?_⟩
  have hnn := hMsub.posSemidef.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hnn
  exact hnn

private lemma sq_coord_le_dotProduct_mulVec {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : d → ℝ) (i : d), v i ^ 2 ≤ (v ⬝ᵥ (M *ᵥ v)) / δ := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_dotProduct_mulVec_ge_norm_sq hM
  refine ⟨δ, hδ, fun v i ↦ ?_⟩
  have hsq : v i ^ 2 ≤ v ⬝ᵥ v := by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact (le_div_iff₀ hδ).mpr (by
    rw [mul_comm]; exact ((mul_le_mul_of_nonneg_left hsq hδ.le).trans (hle v)))

private lemma memLp_coord_of_integrable_posDef_quad {d Ω : Type*} [Fintype d]
    [MeasurableSpace Ω] {P : Measure Ω} {M : Matrix d d ℝ} (hM : M.PosDef)
    {X : Ω → d → ℝ} (hX : Measurable X)
    (hInt : Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) P) (i : d) :
    MemLp (fun ω ↦ X ω i) 2 P := by
  obtain ⟨δ, hδ, hbd⟩ := sq_coord_le_dotProduct_mulVec hM
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω i) P :=
    ((measurable_pi_apply i).comp hX).aestronglyMeasurable
  have hsq_int : Integrable (fun ω ↦ ‖X ω i‖ ^ (2 : ℝ)) P := by
    refine (hInt.div_const δ).mono ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact ((measurable_pi_apply i).comp hX).norm.pow measurable_const |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two,
        Real.norm_eq_abs, sq_abs]
      have h0 : 0 ≤ (X ω ⬝ᵥ (M *ᵥ X ω)) / δ :=
        div_nonneg (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _)
          hδ.le
      rw [Real.norm_of_nonneg h0]
      exact hbd (X ω) i
  exact memLp_two_iff_integrable_sq_norm hmeas |>.mpr (by simpa [Real.rpow_two] using hsq_int)

private lemma integrable_quad_of_memLp {d Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    {P : Measure Ω} (M : Matrix d d ℝ) {X : Ω → d → ℝ}
    (hMemLp : ∀ i : d, MemLp (fun ω ↦ X ω i) 2 P) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) P := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  exact (((hMemLp i).integrable_mul (hMemLp j)).const_mul (M i j)).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private lemma memLp_ldsbo_of_finiteCost.{u} {m n : Type u} {p Ω : Type*} [Fintype n] [Fintype p]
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
  obtain ⟨hμ, hInt⟩ := (isFiniteCostPolicy_iff A B C₀ C Q Q_T R T P x₀ w z μ).mp hFin
  obtain ⟨hQT, hQ, hR⟩ := isWellPosedCostMatrices_iff.mp hCost
  let X (s : ℕ) (ω : Ω) : n → ℝ :=
    ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s
  let U (s : ℕ) (ω : Ω) : p → ℝ :=
    ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦
    measurable_ldsboState A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hμ s
  have hU_meas : ∀ s, Measurable (U s) := fun s ↦
    measurable_ldsboControl A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hμ s
  have hX_quad : Integrable (fun ω ↦ X t ω ⬝ᵥ ((if t = T then Q_T else Q) *ᵥ X t ω)) P := by
    refine hInt.mono ?_ (Eventually.of_forall fun ω ↦ ?_)
    · split_ifs
      · exact (measurable_dotProduct_mulVec Q_T (hX_meas t)).aestronglyMeasurable
      · exact (measurable_dotProduct_mulVec Q (hX_meas t)).aestronglyMeasurable
    · have hnn_tot := finiteHorizonQuadraticCost_nonneg hQT.posSemidef hQ.posSemidef
        hR.posSemidef T (fun s ↦ X s ω) (fun s ↦ U s ω)
      rw [Real.norm_of_nonneg hnn_tot]
      by_cases heq : t = T
      · rw [ite_eq_left heq]
        have hnn_term : 0 ≤ X t ω ⬝ᵥ (Q_T *ᵥ X t ω) := by
          simpa only [star_trivial] using hQT.posSemidef.dotProduct_mulVec_nonneg (X t ω)
        rw [Real.norm_of_nonneg hnn_term, finiteHorizonQuadraticCost_def, heq]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ add_nonneg
          (by simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (X s ω))
          (by simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (U s ω)))
      · have hlt : t < T := lt_of_le_of_ne ht heq
        have hnn_term : 0 ≤ X t ω ⬝ᵥ (Q *ᵥ X t ω) := by
          simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (X t ω)
        rw [ite_eq_right heq, Real.norm_of_nonneg hnn_term,
          finiteHorizonQuadraticCost_def]
        have hterm : X t ω ⬝ᵥ (Q *ᵥ X t ω) ≤
            ∑ s ∈ Finset.range T, (X s ω ⬝ᵥ (Q *ᵥ X s ω) + U s ω ⬝ᵥ (R *ᵥ U s ω)) :=
          (le_add_of_nonneg_right (by simpa only [star_trivial] using
            hR.posSemidef.dotProduct_mulVec_nonneg (U t ω))).trans
            (Finset.single_le_sum (fun s _ ↦ add_nonneg
              (by simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (X s ω))
              (by simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (U s ω)))
              (Finset.mem_range.mpr hlt))
        exact hterm.trans (le_add_of_nonneg_left
          (by simpa only [star_trivial] using hQT.posSemidef.dotProduct_mulVec_nonneg (X T ω)))
  have hX_memLp : ∀ i : n, MemLp (fun ω ↦ X t ω i) 2 P := by
    by_cases heq : t = T
    · rw [ite_eq_left heq] at hX_quad
      exact fun i ↦ memLp_coord_of_integrable_posDef_quad hQT (hX_meas t) hX_quad i
    · rw [ite_eq_right heq] at hX_quad
      exact fun i ↦ memLp_coord_of_integrable_posDef_quad hQ (hX_meas t) hX_quad i
  refine ⟨hX_memLp, fun hlt j ↦ ?_⟩
  have hU_quad : Integrable (fun ω ↦ U t ω ⬝ᵥ (R *ᵥ U t ω)) P := by
    refine hInt.mono (measurable_dotProduct_mulVec R (hU_meas t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn_tot := finiteHorizonQuadraticCost_nonneg hQT.posSemidef hQ.posSemidef
      hR.posSemidef T (fun s ↦ X s ω) (fun s ↦ U s ω)
    have hnn_term : 0 ≤ U t ω ⬝ᵥ (R *ᵥ U t ω) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (U t ω)
    rw [Real.norm_of_nonneg hnn_tot, Real.norm_of_nonneg hnn_term, finiteHorizonQuadraticCost_def]
    have hterm : U t ω ⬝ᵥ (R *ᵥ U t ω) ≤
        ∑ s ∈ Finset.range T, (X s ω ⬝ᵥ (Q *ᵥ X s ω) + U s ω ⬝ᵥ (R *ᵥ U s ω)) :=
      (le_add_of_nonneg_left (by simpa only [star_trivial] using
        hQ.posSemidef.dotProduct_mulVec_nonneg (X t ω))).trans
        (Finset.single_le_sum (fun s _ ↦ add_nonneg
          (by simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (X s ω))
          (by simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (U s ω)))
          (Finset.mem_range.mpr hlt))
    exact hterm.trans (le_add_of_nonneg_left
      (by simpa only [star_trivial] using hQT.posSemidef.dotProduct_mulVec_nonneg (X T ω)))
  exact memLp_coord_of_integrable_posDef_quad hR (hU_meas t) hU_quad j

end QuadraticIntegrabilityHelpers

/-! ### Section 1: Closed-loop dynamic programming for horizon `T = 2` -/

section ClosedLoopDynamicProgramming

private lemma dotProduct_mulVec_add_symm_sc {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.IsSymm) (a b : d → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (M *ᵥ b) := by
  have hab : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hM.eq, dotProduct_comm]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hab]; ring

private lemma bilinearKalmanCov_one_const.{u} {m n : Type u} {p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (cov₀ : Matrix n n ℝ) (u : ℕ → p → ℝ) :
    bilinearKalmanCov A C₀ C covW covZ cov₀ u 1 =
      bilinearKalmanCovStep A C₀ C covW covZ cov₀ (u 0) := by
  rw [bilinearKalmanCov_succ, bilinearKalmanCov_zero]

/-- Two-stage admissible policy applying `u₀` at stage `0` and the LQG feedback law `u₁^LQG`
at stage `1`. -/
noncomputable def twoStepStage1LQGPolicy.{u} {m n : Type u} {p : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (u₀ : p → ℝ) : AdmissiblePolicy p m := fun t h ↦
  match t with
  | 0 => u₀
  | 1 => lqgPolicyInput A B Q Q_T R 2 1
      (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (extendFinSeqZero h.1) (extendFinSeqZero h.2) 1)
  | _ => 0

/-- Two-stage admissibility and finite expected cost for `(u₀, u₁^LQG)`. -/
lemma isFiniteCostPolicy_two_lqgStage1.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq p] [DecidableEq m]
    [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (_hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    (u₀ : p → ℝ) :
    IsFiniteCostPolicy A B C₀ C Q Q_T R 2 P x₀ w z
      (twoStepStage1LQGPolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ u₀) := by
  let μ := twoStepStage1LQGPolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ u₀
  change IsFiniteCostPolicy A B C₀ C Q Q_T R 2 P x₀ w z μ
  have h_ext_meas : ∀ t : ℕ, Measurable (fun h : InfoHistory p m t ↦
      (extendFinSeqZero h.1, extendFinSeqZero h.2)) := fun t ↦
    ((measurable_extendFinSeqZero t).comp measurable_fst).prodMk
      ((measurable_extendFinSeqZero t).comp measurable_snd)
  have hμ : IsMeasurableAdmissiblePolicy μ := (isMeasurableAdmissiblePolicy_iff μ).mpr fun t ↦ by
    rcases t with _ | _ | _
    · exact measurable_const
    · have hfn : μ 1 = fun h ↦ lqgGain A B Q Q_T R 2 1 *ᵥ
          bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero h.1) (extendFinSeqZero h.2) 1 :=
        funext fun h ↦ by
          dsimp only [μ, twoStepStage1LQGPolicy]
          exact lqgPolicyInput_def A B Q Q_T R 2 1 _
      rw [hfn]
      exact (measurable_mulVec_const _).comp
        ((measurable_bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ 1).comp (h_ext_meas 1))
    · exact measurable_const
  rw [isFiniteCostPolicy_iff]
  refine ⟨hμ, ?_⟩
  have hX0_mem : ∀ i : n, MemLp (fun ω ↦
      ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 i) 2 P := fun i ↦ by
    simpa only [ldsboState_zero] using hReal.memLp_x₀ i
  have hU0_mem : ∀ j : p, MemLp (fun ω ↦
      ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 j) 2 P := fun j ↦ by
    simpa only [ldsboControl_def, μ, twoStepStage1LQGPolicy] using memLp_const (u₀ j)
  have hX1_eq : ∀ ω, ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1 =
      A *ᵥ x₀ ω + B *ᵥ u₀ + w 0 ω := fun ω ↦ by
    rw [ldsboState_succ, ldsboState_zero, ldsboControl_def]; rfl
  have hX1_mem : ∀ i : n, MemLp (fun ω ↦
      ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1 i) 2 P := fun i ↦ by
    simp_rw [hX1_eq, Pi.add_apply]
    have hAx := ProbabilityTheory.memLp_mulVec A (fun j ↦ hReal.memLp_x₀ j) i
    exact (hAx.add (memLp_const ((B *ᵥ u₀) i))).add (hReal.memLp_w 0 i)
  have hY0_eq : ∀ ω, ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 =
      bilinearObsMatrix C₀ C u₀ *ᵥ x₀ ω + z 0 ω := fun ω ↦ by
    rw [ldsboOutput_def, ldsboState_zero, ldsboControl_def]; rfl
  have hY0_mem : ∀ k : m, MemLp (fun ω ↦
      ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 k) 2 P := fun k ↦ by
    simp_rw [hY0_eq, Pi.add_apply]
    exact (ProbabilityTheory.memLp_mulVec (bilinearObsMatrix C₀ C u₀)
      (fun j ↦ hReal.memLp_x₀ j) k).add (hReal.memLp_z 0 k)
  have hU1_mem : ∀ j : p, MemLp (fun ω ↦
      ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1 j) 2 P := by
    have hxhat1_eq : ∀ ω,
        bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1).1)
          (extendFinSeqZero (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1).2)
          1 =
          bilinearKalmanStateStep A B C₀ C covZ xhat₀ cov₀ u₀
            (bilinearObsMatrix C₀ C u₀ *ᵥ x₀ ω + z 0 ω) := fun ω ↦ by
      rw [bilinearKalmanState_extendFinSeqZero_ldsboHistory, bilinearKalmanState_succ,
        bilinearKalmanState_zero, bilinearKalmanCov_zero, ldsboControl_def]
      dsimp only [μ, twoStepStage1LQGPolicy]; rw [← hY0_eq ω]; rfl
    have hxhat1_mem : ∀ i : n, MemLp (fun ω ↦
        bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1).1)
          (extendFinSeqZero (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1).2)
          1 i) 2 P := fun i ↦ by
      simp_rw [hxhat1_eq, bilinearKalmanStateStep_def, ← hY0_eq]
      let K := bilinearKalmanGain A C₀ C covZ cov₀ u₀
      let c0 := A *ᵥ xhat₀ + B *ᵥ u₀ + K *ᵥ (bilinearObsMatrix C₀ C u₀ *ᵥ xhat₀)
      have h_lin : (fun ω ↦ (A *ᵥ xhat₀ + B *ᵥ u₀ -
          K *ᵥ (ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 -
            bilinearObsMatrix C₀ C u₀ *ᵥ xhat₀)) i) =
          fun ω ↦ c0 i -
            (K *ᵥ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) i := by
        funext ω; simp only [c0, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring
      rw [h_lin]
      exact (memLp_const (c0 i)).sub (ProbabilityTheory.memLp_mulVec K hY0_mem i)
    intro j
    simpa only [ldsboControl_def, μ, twoStepStage1LQGPolicy, lqgPolicyInput_def] using
      ProbabilityTheory.memLp_mulVec (lqgGain A B Q Q_T R 2 1) hxhat1_mem j
  have hX2_eq : ∀ ω, ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 2 =
      A *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1 +
        B *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1 + w 1 ω := fun ω ↦
    ldsboState_succ A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1
  have hX2_mem : ∀ i : n, MemLp (fun ω ↦
      ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 2 i) 2 P := fun i ↦ by
    simp_rw [hX2_eq, Pi.add_apply]
    exact ((ProbabilityTheory.memLp_mulVec A hX1_mem i).add
      (ProbabilityTheory.memLp_mulVec B hU1_mem i)).add (hReal.memLp_w 1 i)
  simp_rw [finiteHorizonQuadraticCost_def, show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  refine (((integrable_quad_of_memLp Q_T hX2_mem).add
    ((integrable_quad_of_memLp Q hX0_mem).add (integrable_quad_of_memLp R hU0_mem))).add
    ((integrable_quad_of_memLp Q hX1_mem).add (integrable_quad_of_memLp R hU1_mem))).congr ?_
  exact Eventually.of_forall fun _ ↦ add_assoc _ _ _

/-- Exact closed-loop $T = 2$ expected quadratic cost decomposition in terms of the stage-$0$
action $u_0 = \mu_0(\mathcal{I}_0)$ and the stage-$1$ expected cost-to-go `lastStageStepValue`
averaged over $\mathcal{I}_1$. -/
theorem expectedFiniteHorizonCost_two_eq.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    {μ : AdmissiblePolicy p m}
    (hFin : IsFiniteCostPolicy A B C₀ C Q Q_T R 2 P x₀ w z μ) :
    let u₀ : p → ℝ := μ 0 (fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i)
    let cov₁ := bilinearKalmanCovStep A C₀ C covW covZ cov₀ u₀
    expectedFiniteHorizonCost A B C₀ C Q Q_T R 2 P x₀ w z μ =
      (Q * cov₀).trace + xhat₀ ⬝ᵥ (Q *ᵥ xhat₀) + u₀ ⬝ᵥ (R *ᵥ u₀) +
        ∫ ω, lastStageStepValue A B Q Q_T R covW
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
            (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) 1)
          cov₁
          (ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1) ∂P := by
  intro u₀ cov₁
  obtain ⟨hμ, _⟩ := (isFiniteCostPolicy_iff A B C₀ C Q Q_T R 2 P x₀ w z μ).mp hFin
  obtain ⟨hQT, _hQ, _hR⟩ := isWellPosedCostMatrices_iff.mp hCost
  have hQT_symm : Q_T.IsSymm := hQT.isHermitian.isSymm
  have h0 := memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin 0 (by omega)
  have h1 := memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin 1 (by omega)
  have hX0_Lp := h0.1
  have hX1_Lp := h1.1
  have hU1_Lp := h1.2 (by omega)
  let X1 (ω : Ω) := ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1
  let U1 (ω : Ω) := ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1
  let I1 (ω : Ω) := ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1
  let xhat1 (ω : Ω) := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
    (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
    (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) 1
  have hU0_const : ∀ ω, ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 = u₀ :=
    fun ω ↦ by rw [ldsboControl_def, ldsboHistory_zero]
  have hX0_int : Integrable (fun ω ↦
      ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
        (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0)) P :=
    integrable_quad_of_memLp Q hX0_Lp
  have hU0_int : Integrable (fun ω ↦
      ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
        (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0)) P := by
    simp_rw [hU0_const]; exact integrable_const _
  have hX1_int : Integrable (fun ω ↦ X1 ω ⬝ᵥ (Q *ᵥ X1 ω)) P := integrable_quad_of_memLp Q hX1_Lp
  have hU1_int : Integrable (fun ω ↦ U1 ω ⬝ᵥ (R *ᵥ U1 ω)) P := integrable_quad_of_memLp R hU1_Lp
  let Y1 (ω : Ω) : n → ℝ := A *ᵥ X1 ω + B *ᵥ U1 ω
  have hY1_Lp : ∀ i : n, MemLp (fun ω ↦ Y1 ω i) 2 P := fun i ↦ by
    simp only [Y1, Pi.add_apply]
    exact (ProbabilityTheory.memLp_mulVec A hX1_Lp i).add
      (ProbabilityTheory.memLp_mulVec B hU1_Lp i)
  have hW1_Lp : ∀ i : n, MemLp (fun ω ↦ w 1 ω i) 2 P := hReal.memLp_w 1
  have hX2_eq : ∀ ω, ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 2 =
      Y1 ω + w 1 ω := fun ω ↦ ldsboState_succ A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1
  have hY1_quad_int : Integrable (fun ω ↦ Y1 ω ⬝ᵥ (Q_T *ᵥ Y1 ω)) P :=
    integrable_quad_of_memLp Q_T hY1_Lp
  have hW1_quad_int : Integrable (fun ω ↦ w 1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω)) P :=
    integrable_quad_of_memLp Q_T hW1_Lp
  have hCross_int : Integrable (fun ω ↦ 2 * (Y1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω))) P := by
    refine Integrable.const_mul ?_ 2
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((hY1_Lp i).integrable_mul (hW1_Lp j)).const_mul (Q_T i j)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hX2_quad_eq : (fun ω ↦
      ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 2 ⬝ᵥ
        (Q_T *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 2)) =
      fun ω ↦ Y1 ω ⬝ᵥ (Q_T *ᵥ Y1 ω) + 2 * (Y1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω)) +
        w 1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω) := by
    funext ω; rw [hX2_eq, dotProduct_mulVec_add_symm_sc hQT_symm]
  obtain ⟨_, _, _, hX0_mean, hW_mean, _, hX0_cov, hW_cov, _⟩ :=
    (ProbabilityTheory.isSecondOrderRealization_iff _ _ _ _ _ _ _ _).mp
      (hReal.isSecondOrderRealization hCov)
  have hW1_exp : ∫ ω, w 1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω) ∂P = (Q_T * covW).trace := by
    have h := ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add Q_T hW1_Lp
    simpa only [hW_mean 1, hW_cov 1, Matrix.mulVec_zero, dotProduct_zero, add_zero] using h
  have hind_w1 : (w 1) ⟂ᵢ[P] Y1 := by
    obtain ⟨F, hF_meas, hF_eq⟩ := exists_measurable_ldsboStep_factor A B C₀ C hμ 1
    let g : (n → ℝ) × (Fin 1 → (n → ℝ) × (m → ℝ)) → n → ℝ := fun q ↦
      A *ᵥ (F q).2 + B *ᵥ μ 1 (F q).1
    have hg_meas : Measurable g :=
      ((measurable_mulVec_const A).comp (measurable_snd.comp hF_meas)).add
        ((measurable_mulVec_const B).comp (((isMeasurableAdmissiblePolicy_iff μ).mp hμ 1).comp
          (measurable_fst.comp hF_meas)))
    have hY1_eq : Y1 = g ∘ fun ω ↦ (x₀ ω, fun k : Fin 1 ↦ (w k ω, z k ω)) := by
      funext ω
      dsimp only [Y1, X1, U1, Function.comp_apply, g]
      rw [ldsboControl_def, ldsboState_def, ldsboHistory_def, hF_eq]
    rw [hY1_eq]
    exact (hReal.indepFun_noise_history 1).comp measurable_fst hg_meas
  have hCross_zero : ∫ ω, 2 * (Y1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω)) ∂P = 0 := by
    rw [integral_const_mul]
    have hdot : ∫ ω, Y1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω) ∂P =
        ∑ i : n, ∫ ω, Y1 ω i * (Q_T *ᵥ w 1 ω) i ∂P := by
      simp only [dotProduct]
      refine integral_finsetSum Finset.univ fun i _ ↦ ?_
      exact (hY1_Lp i).integrable_mul (ProbabilityTheory.memLp_mulVec Q_T hW1_Lp i)
    rw [hdot, Finset.sum_eq_zero, mul_zero]
    intro i _
    have hind_i : (fun ω ↦ Y1 ω i) ⟂ᵢ[P] (fun ω ↦ (Q_T *ᵥ w 1 ω) i) :=
      hind_w1.symm.comp (measurable_pi_apply i)
        ((measurable_pi_apply i).comp (measurable_mulVec_const Q_T))
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_i
      ((hY1_Lp i).integrable one_le_two).aestronglyMeasurable
      ((ProbabilityTheory.memLp_mulVec Q_T hW1_Lp i).integrable one_le_two).aestronglyMeasurable]
    have hQw : ∫ ω, (Q_T *ᵥ w 1 ω) i ∂P = 0 := by
      have hvec : ProbabilityTheory.vecMean P (fun ω ↦ Q_T *ᵥ w 1 ω) = 0 := by
        rw [ProbabilityTheory.vecMean_mulVec Q_T (fun j ↦ (hW1_Lp j).integrable one_le_two),
          hW_mean 1, Matrix.mulVec_zero]
      simpa only [ProbabilityTheory.vecMean_apply, Pi.zero_apply] using congrFun hvec i
    rw [hQw, mul_zero]
  have hX0_exp : ∫ ω, ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
      (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) ∂P =
      (Q * cov₀).trace + xhat₀ ⬝ᵥ (Q *ᵥ xhat₀) := by
    have hX0_m : ProbabilityTheory.vecMean P (fun ω ↦
        ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) = xhat₀ := by
      simpa only [ldsboState_zero] using hX0_mean
    have hX0_c : ProbabilityTheory.vecCov P (fun ω ↦
        ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) = cov₀ := by
      simpa only [ldsboState_zero] using hX0_cov
    simpa only [hX0_m, hX0_c] using
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add Q hX0_Lp
  have hCov1_eq : ∀ ω,
      bilinearKalmanCov A C₀ C covW covZ cov₀
        (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) 1 = cov₁ :=
    fun ω ↦ by rw [bilinearKalmanCov_one_const, hU0_const ω]
  have hcov_int : ∀ i j : n, Integrable (fun ω ↦ bilinearKalmanCov A C₀ C covW covZ cov₀
      (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) 1 i j) P :=
    fun i j ↦ by simp_rw [hCov1_eq]; exact integrable_const _
  have hX1_int_eq : ∫ ω, X1 ω ⬝ᵥ (Q *ᵥ X1 ω) ∂P =
      (Q * cov₁).trace + ∫ ω, xhat1 ω ⬝ᵥ (Q *ᵥ xhat1 ω) ∂P := by
    have hq := integral_quad_ldsboState_eq A B C₀ C hCov xhat₀ hReal hμ Q 1 hX1_Lp hcov_int
    have hmat : (Matrix.of fun i j ↦ ∫ ω, bilinearKalmanCov A C₀ C covW covZ cov₀
        (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) 1 i j ∂P) =
        cov₁ := by
      ext i j; simp_rw [hCov1_eq]; simp
    simpa only [hmat] using hq
  have hxhat1_eq : ∀ ω, xhat1 ω =
      A *ᵥ xhat₀ + B *ᵥ u₀ -
        bilinearKalmanGain A C₀ C covZ cov₀ u₀ *ᵥ
          (bilinearObsMatrix C₀ C u₀ *ᵥ (x₀ ω - xhat₀) + z 0 ω) := fun ω ↦ by
    dsimp only [xhat1]
    rw [bilinearKalmanState_succ, bilinearKalmanState_zero, bilinearKalmanCov_zero,
      bilinearKalmanStateStep_def, hU0_const ω, ldsboOutput_def, ldsboState_zero, hU0_const ω]
    congr 1; congr 1
    rw [Matrix.mulVec_sub]; abel
  have hxhat1_Lp : ∀ i : n, MemLp (fun ω ↦ xhat1 ω i) 2 P := fun i ↦ by
    let K := bilinearKalmanGain A C₀ C covZ cov₀ u₀
    let H := bilinearObsMatrix C₀ C u₀
    have hH_Lp : ∀ k : m, MemLp (fun ω ↦ (H *ᵥ (x₀ ω - xhat₀) + z 0 ω) k) 2 P := fun k ↦ by
      simp only [Pi.add_apply]
      have hx_sub : ∀ j : n, MemLp (fun ω ↦ (x₀ ω - xhat₀) j) 2 P := fun j ↦
        (hReal.memLp_x₀ j).sub (memLp_const (xhat₀ j))
      exact (ProbabilityTheory.memLp_mulVec H hx_sub k).add (hReal.memLp_z 0 k)
    simp_rw [hxhat1_eq, Pi.sub_apply]
    exact (memLp_const ((A *ᵥ xhat₀ + B *ᵥ u₀) i)).sub (ProbabilityTheory.memLp_mulVec K hH_Lp i)
  have hxhat1_Q_int : Integrable (fun ω ↦ xhat1 ω ⬝ᵥ (Q *ᵥ xhat1 ω)) P :=
    integrable_quad_of_memLp Q hxhat1_Lp
  let κ1 := kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ 1
  let Xt1 (ω : Ω) : EuclideanSpace ℝ n := WithLp.toLp 2 (X1 ω)
  have hI1_meas : Measurable I1 :=
    measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hμ 1
  have hXt1_meas : Measurable Xt1 :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      (measurable_ldsboState A B C₀ C
        hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hμ 1)
  let q : InfoHistory p m 1 × EuclideanSpace ℝ n → ℝ := fun z ↦
    (A *ᵥ z.2.ofLp + B *ᵥ μ 1 z.1) ⬝ᵥ (Q_T *ᵥ (A *ᵥ z.2.ofLp + B *ᵥ μ 1 z.1))
  have hq_meas : Measurable q := by
    have h_vec : Measurable (fun z : InfoHistory p m 1 × EuclideanSpace ℝ n ↦
        A *ᵥ z.2.ofLp + B *ᵥ μ 1 z.1) :=
      ((measurable_mulVec_const A).comp
        ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp measurable_snd)).add
        ((measurable_mulVec_const B).comp
          (((isMeasurableAdmissiblePolicy_iff μ).mp hμ 1).comp measurable_fst))
    exact measurable_dotProduct_mulVec Q_T h_vec
  have hq_P_eq : (fun ω ↦ Y1 ω ⬝ᵥ (Q_T *ᵥ Y1 ω)) = fun ω ↦ q (I1 ω, Xt1 ω) := by
    funext ω; dsimp only [q, Y1, X1, U1, I1, Xt1]; rw [ldsboControl_def]
  have hq_comp_int : Integrable q ((P.map I1) ⊗ₘ κ1) := by
    rw [← map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hμ 1]
    refine (integrable_map_measure hq_meas.aestronglyMeasurable
      (hI1_meas.prodMk hXt1_meas).aemeasurable).mpr ?_
    change Integrable (fun ω ↦ q (I1 ω, Xt1 ω)) P
    rwa [← hq_P_eq]
  have h_inner_eval : ∀ h : InfoHistory p m 1,
      (∫ y, q (h, y) ∂(κ1 h)) =
        (Q_T * (A * bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) 1 * Aᵀ)).trace +
          (A *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
              (extendFinSeqZero h.1) (extendFinSeqZero h.2) 1 + B *ᵥ μ 1 h) ⬝ᵥ
            (Q_T *ᵥ (A *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
              (extendFinSeqZero h.1) (extendFinSeqZero h.2) 1 + B *ᵥ μ 1 h)) := by
    intro h
    let xhat_h := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
      (extendFinSeqZero h.1) (extendFinSeqZero h.2) 1
    let covX_h := bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) 1
    have hcovX_psd : covX_h.PosSemidef :=
      posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero h.1) 1
    let νh := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat_h) covX_h
    have hLp_y : ∀ i : n, MemLp (fun y : EuclideanSpace ℝ n ↦ y.ofLp i) 2 νh := fun i ↦ by
      let proj_i : StrongDual ℝ (EuclideanSpace ℝ n) :=
        (ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
      exact IsGaussian.memLp_dual νh proj_i 2 (by simp)
    have hmean_y : ProbabilityTheory.vecMean νh (fun y : EuclideanSpace ℝ n ↦ y.ofLp) = xhat_h := by
      ext i; rw [ProbabilityTheory.vecMean_apply]
      let proj_i : StrongDual ℝ (EuclideanSpace ℝ n) :=
        (ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
      simpa [proj_i, νh, ProbabilityTheory.integral_id_multivariateGaussian] using
        proj_i.integral_comp_comm ((IsGaussian.memLp_id νh 1 (by simp)).integrable le_rfl)
    have hcov_y : ProbabilityTheory.vecCov νh (fun y : EuclideanSpace ℝ n ↦ y.ofLp) = covX_h := by
      ext i j; rw [ProbabilityTheory.vecCov_apply]
      exact ProbabilityTheory.covariance_eval_multivariateGaussian hcovX_psd i j
    let Yh : EuclideanSpace ℝ n → n → ℝ := fun y ↦ A *ᵥ y.ofLp + B *ᵥ μ 1 h
    have hYh_Lp : ∀ i : n, MemLp (fun y : EuclideanSpace ℝ n ↦ Yh y i) 2 νh := fun i ↦ by
      simp only [Yh, Pi.add_apply]
      exact (ProbabilityTheory.memLp_mulVec A hLp_y i).add (memLp_const ((B *ᵥ μ 1 h) i))
    have hYh_mean : ProbabilityTheory.vecMean νh Yh = A *ᵥ xhat_h + B *ᵥ μ 1 h := by
      simp only [Yh]
      rw [ProbabilityTheory.vecMean_add
          (X := fun y : EuclideanSpace ℝ n ↦ A *ᵥ y.ofLp)
          (Y := fun _ : EuclideanSpace ℝ n ↦ B *ᵥ μ 1 h)
          (fun i ↦ (ProbabilityTheory.memLp_mulVec A hLp_y i).integrable one_le_two)
          (fun i ↦ integrable_const _),
        ProbabilityTheory.vecMean_mulVec A (fun i ↦ (hLp_y i).integrable one_le_two),
        hmean_y, ProbabilityTheory.vecMean_const]
    have hYh_cov : ProbabilityTheory.vecCov νh Yh = A * covX_h * Aᵀ := by
      simp only [Yh]
      rw [ProbabilityTheory.vecCov_add_const
          (fun i ↦ (ProbabilityTheory.memLp_mulVec A hLp_y i).integrable one_le_two),
        ProbabilityTheory.vecCov_mulVec A hLp_y, hcov_y]
    simp only [κ1, kalmanPosteriorKernel_apply]
    change ∫ y, Yh y ⬝ᵥ (Q_T *ᵥ Yh y) ∂νh =
      (Q_T * (A * covX_h * Aᵀ)).trace + (A *ᵥ xhat_h + B *ᵥ μ 1 h) ⬝ᵥ
        (Q_T *ᵥ (A *ᵥ xhat_h + B *ᵥ μ 1 h))
    simpa only [hYh_mean, hYh_cov] using
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add (P := νh) Q_T hYh_Lp
  have h_eq_fn : (fun ω ↦ (Q_T * (A * cov₁ * Aᵀ)).trace +
      (A *ᵥ xhat1 ω + B *ᵥ U1 ω) ⬝ᵥ (Q_T *ᵥ (A *ᵥ xhat1 ω + B *ᵥ U1 ω))) =
      fun ω ↦ ∫ y, q (I1 ω, y) ∂(κ1 (I1 ω)) := by
    ext ω; rw [h_inner_eval (I1 ω)]; dsimp only [I1, U1, xhat1]
    rw [bilinearKalmanCov_extendFinSeqZero_ldsboHistory,
      bilinearKalmanState_extendFinSeqZero_ldsboHistory, hCov1_eq ω, ldsboControl_def]
  have h_sum_int : Integrable (fun ω ↦ ∫ y, q (I1 ω, y) ∂(κ1 (I1 ω))) P :=
    (integrable_map_measure hq_comp_int.integral_compProd.aestronglyMeasurable
      hI1_meas.aemeasurable).mp hq_comp_int.integral_compProd
  have hYhat1_QT_int : Integrable (fun ω ↦
      (A *ᵥ xhat1 ω + B *ᵥ U1 ω) ⬝ᵥ (Q_T *ᵥ (A *ᵥ xhat1 ω + B *ᵥ U1 ω))) P :=
    ((h_eq_fn ▸ h_sum_int).sub (integrable_const ((Q_T * (A * cov₁ * Aᵀ)).trace))).congr
      (Eventually.of_forall fun ω ↦ add_sub_cancel_left _ _)
  have h_pull : (∫ a, ∫ b, q (a, b) ∂(κ1 a) ∂(P.map I1)) =
      ∫ ω, ∫ b, q (I1 ω, b) ∂(κ1 (I1 ω)) ∂P :=
    integral_map hI1_meas.aemeasurable hq_comp_int.integral_compProd.aestronglyMeasurable
  have hY1_exp : ∫ ω, Y1 ω ⬝ᵥ (Q_T *ᵥ Y1 ω) ∂P =
      (Q_T * (A * cov₁ * Aᵀ)).trace +
        ∫ ω, (A *ᵥ xhat1 ω + B *ᵥ U1 ω) ⬝ᵥ (Q_T *ᵥ (A *ᵥ xhat1 ω + B *ᵥ U1 ω)) ∂P := by
    rw [hq_P_eq,
      ← integral_map (hI1_meas.prodMk hXt1_meas).aemeasurable hq_meas.aestronglyMeasurable,
      map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hμ 1,
      Measure.integral_compProd hq_comp_int, h_pull, ← h_eq_fn,
      integral_add (integrable_const _) hYhat1_QT_int]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [expectedFiniteHorizonCost_def]
  simp_rw [finiteHorizonQuadraticCost_def, funext_iff.mp hX2_quad_eq, show (2 : ℕ) = 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change ∫ ω,
      Y1 ω ⬝ᵥ (Q_T *ᵥ Y1 ω) + 2 * (Y1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω)) + w 1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω) +
        (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
              (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) +
            ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
              (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) +
          (X1 ω ⬝ᵥ (Q *ᵥ X1 ω) + U1 ω ⬝ᵥ (R *ᵥ U1 ω))) ∂P = _
  have hIntA1 : Integrable (fun ω ↦
      Y1 ω ⬝ᵥ (Q_T *ᵥ Y1 ω) + 2 * (Y1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω))) P := hY1_quad_int.add hCross_int
  have hIntA : Integrable (fun ω ↦
      Y1 ω ⬝ᵥ (Q_T *ᵥ Y1 ω) + 2 * (Y1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω)) + w 1 ω ⬝ᵥ (Q_T *ᵥ w 1 ω)) P :=
    hIntA1.add hW1_quad_int
  have hIntB0 : Integrable (fun ω ↦
      ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
          (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) +
        ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
          (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0)) P :=
    hX0_int.add hU0_int
  have hIntB1 : Integrable (fun ω ↦ X1 ω ⬝ᵥ (Q *ᵥ X1 ω) + U1 ω ⬝ᵥ (R *ᵥ U1 ω)) P :=
    hX1_int.add hU1_int
  have hIntB : Integrable (fun ω ↦
      ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
          (Q *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) +
        ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
          (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) +
      (X1 ω ⬝ᵥ (Q *ᵥ X1 ω) + U1 ω ⬝ᵥ (R *ᵥ U1 ω))) P :=
    hIntB0.add hIntB1
  rw [integral_add hIntA hIntB, integral_add hIntA1 hW1_quad_int,
      integral_add hY1_quad_int hCross_int, integral_add hIntB0 hIntB1,
      integral_add hX0_int hU0_int, integral_add hX1_int hU1_int,
      hY1_exp, hCross_zero, hW1_exp, hX0_exp,
      show ∫ ω, ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 ⬝ᵥ
        (R *ᵥ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) ∂P =
        u₀ ⬝ᵥ (R *ᵥ u₀) by simp_rw [hU0_const]; simp,
      hX1_int_eq]
  have h_stage1_int :
      ∫ ω, xhat1 ω ⬝ᵥ (Q *ᵥ xhat1 ω) ∂P + ∫ ω, U1 ω ⬝ᵥ (R *ᵥ U1 ω) ∂P +
        ∫ ω, (A *ᵥ xhat1 ω + B *ᵥ U1 ω) ⬝ᵥ (Q_T *ᵥ (A *ᵥ xhat1 ω + B *ᵥ U1 ω)) ∂P +
        (Q * cov₁).trace + (Q_T * (A * cov₁ * Aᵀ)).trace + (Q_T * covW).trace =
      ∫ ω, lastStageStepValue A B Q Q_T R covW (xhat1 ω) cov₁ (U1 ω) ∂P := by
    simp_rw [lastStageStepValue_def, ProbabilityTheory.trace_mul_secondMomentMatrix]
    have hS00 : Integrable (fun ω ↦ (Q * cov₁).trace + xhat1 ω ⬝ᵥ (Q *ᵥ xhat1 ω)) P :=
      (integrable_const _).add hxhat1_Q_int
    have hS0 : Integrable (fun ω ↦
        (Q * cov₁).trace + xhat1 ω ⬝ᵥ (Q *ᵥ xhat1 ω) + U1 ω ⬝ᵥ (R *ᵥ U1 ω)) P :=
      hS00.add hU1_int
    have hS01 : Integrable (fun ω ↦
        (Q * cov₁).trace + xhat1 ω ⬝ᵥ (Q *ᵥ xhat1 ω) + U1 ω ⬝ᵥ (R *ᵥ U1 ω) +
          (A *ᵥ xhat1 ω + B *ᵥ U1 ω) ⬝ᵥ (Q_T *ᵥ (A *ᵥ xhat1 ω + B *ᵥ U1 ω))) P :=
      hS0.add hYhat1_QT_int
    have hS012 : Integrable (fun ω ↦
        (Q * cov₁).trace + xhat1 ω ⬝ᵥ (Q *ᵥ xhat1 ω) + U1 ω ⬝ᵥ (R *ᵥ U1 ω) +
          (A *ᵥ xhat1 ω + B *ᵥ U1 ω) ⬝ᵥ (Q_T *ᵥ (A *ᵥ xhat1 ω + B *ᵥ U1 ω)) +
          (Q_T * (A * cov₁ * Aᵀ)).trace) P :=
      hS01.add (integrable_const _)
    rw [integral_add hS012 (integrable_const _), integral_add hS01 (integrable_const _),
        integral_add hS0 hYhat1_QT_int, integral_add hS00 hU1_int,
        integral_add (integrable_const _) hxhat1_Q_int]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  linarith [h_stage1_int]

private lemma vecMean_sub_const_sc {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ι → ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P)
    (c : ι → ℝ) :
    ProbabilityTheory.vecMean P (fun ω ↦ X ω - c) = ProbabilityTheory.vecMean P X - c := by
  ext i
  rw [Pi.sub_apply, ProbabilityTheory.vecMean_apply, ProbabilityTheory.vecMean_apply]
  simp_rw [Pi.sub_apply]
  rw [integral_sub (hX i) (integrable_const _), integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul]

private lemma vecCov_add_of_indepFun_sc {Ω ι : Type*} [MeasurableSpace Ω]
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

private lemma integral_lastStageValue_xhat1_eq.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq p] [DecidableEq m]
    [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    (μ : AdmissiblePolicy p m) :
    let u₀ : p → ℝ := μ 0 (fun i ↦ i.elim0, fun i ↦ i.elim0)
    let cov₁ : Matrix n n ℝ := bilinearKalmanCovStep A C₀ C covW covZ cov₀ u₀
    let xhat1 (ω : Ω) : n → ℝ :=
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
        (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) 1
    (Q * cov₀).trace + xhat₀ ⬝ᵥ (Q *ᵥ xhat₀) + u₀ ⬝ᵥ (R *ᵥ u₀) +
        ∫ ω, lastStageValue A B Q Q_T R covW 2 (xhat1 ω) cov₁ ∂P =
      bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ 2 xhat₀ cov₀ u₀ := by
  intro u₀ cov₁ xhat1
  obtain ⟨_, _, _, hX0_mean, _, hZ_mean, hX0_cov, _, hZ_cov, _⟩ :=
    (ProbabilityTheory.isSecondOrderRealization_iff _ _ _ _ _ _ _ _).mp
      (hReal.isSecondOrderRealization hCov)
  have hU0_const : ∀ ω,
      ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 = u₀ := fun ω ↦ by
    rw [ldsboControl_def, ldsboHistory_zero]
  let H := bilinearObsMatrix C₀ C u₀
  let L := bilinearKalmanGain A C₀ C covZ cov₀ u₀
  let inn (ω : Ω) : m → ℝ := H *ᵥ (x₀ ω - xhat₀) + z 0 ω
  have hxhat1_eq : ∀ ω, xhat1 ω = (A *ᵥ xhat₀ + B *ᵥ u₀) + (-L) *ᵥ inn ω := fun ω ↦ by
    dsimp only [xhat1, inn]
    rw [bilinearKalmanState_succ, bilinearKalmanState_zero, bilinearKalmanCov_zero,
      bilinearKalmanStateStep_def, hU0_const ω, ldsboOutput_def, ldsboState_zero, hU0_const ω]
    dsimp only [L, H]
    rw [sub_eq_add_neg, Matrix.neg_mulVec, Matrix.mulVec_sub (bilinearObsMatrix C₀ C u₀)]
    congr 2; abel_nf
  have hx_sub_Lp : ∀ j : n, MemLp (fun ω ↦ (x₀ ω - xhat₀) j) 2 P := fun j ↦
    (hReal.memLp_x₀ j).sub (memLp_const (xhat₀ j))
  have hinn_Lp : ∀ k : m, MemLp (fun ω ↦ inn ω k) 2 P := fun k ↦ by
    simp only [inn, Pi.add_apply]
    exact (ProbabilityTheory.memLp_mulVec H hx_sub_Lp k).add (hReal.memLp_z 0 k)
  have hxhat1_Lp : ∀ i : n, MemLp (fun ω ↦ xhat1 ω i) 2 P := fun i ↦ by
    simp_rw [hxhat1_eq, Pi.add_apply]
    exact (memLp_const ((A *ᵥ xhat₀ + B *ᵥ u₀) i)).add
      (ProbabilityTheory.memLp_mulVec (-L) hinn_Lp i)
  have hind_inn : (fun ω ↦ H *ᵥ (x₀ ω - xhat₀)) ⟂ᵢ[P] (z 0) := by
    have hz0 := (hReal.indepFun_noise_history 0).symm
    have hg_meas : Measurable (fun q : (n → ℝ) × (Fin 0 → (n → ℝ) × (m → ℝ)) ↦
        H *ᵥ (q.1 - xhat₀)) :=
      (measurable_mulVec_const H).comp (measurable_fst.sub measurable_const)
    exact hz0.comp hg_meas measurable_snd
  have hinn_mean : ProbabilityTheory.vecMean P inn = 0 := by
    simp only [inn]
    rw [ProbabilityTheory.vecMean_add
        (fun k ↦ (ProbabilityTheory.memLp_mulVec H hx_sub_Lp k).integrable one_le_two)
        (fun k ↦ (hReal.memLp_z 0 k).integrable one_le_two),
      ProbabilityTheory.vecMean_mulVec H (fun j ↦ (hx_sub_Lp j).integrable one_le_two),
      vecMean_sub_const_sc (fun j ↦ (hReal.memLp_x₀ j).integrable one_le_two) xhat₀,
      hX0_mean, sub_self, Matrix.mulVec_zero, hZ_mean 0, zero_add]
  have hinn_cov :
      ProbabilityTheory.vecCov P inn = ProbabilityTheory.kalmanInnovCov H covZ cov₀ := by
    simp only [inn]
    rw [vecCov_add_of_indepFun_sc (fun k ↦ ProbabilityTheory.memLp_mulVec H hx_sub_Lp k)
        (hReal.memLp_z 0) hind_inn,
      ProbabilityTheory.vecCov_mulVec H hx_sub_Lp,
      ProbabilityTheory.vecCov_sub_const
        (fun j ↦ (hReal.memLp_x₀ j).integrable one_le_two) xhat₀,
      hX0_cov, hZ_cov 0, ProbabilityTheory.kalmanInnovCov_def]
  have hxhat1_mean : ProbabilityTheory.vecMean P xhat1 = A *ᵥ xhat₀ + B *ᵥ u₀ := by
    ext i
    simp only [ProbabilityTheory.vecMean_apply, hxhat1_eq, Pi.add_apply]
    rw [integral_add (integrable_const _)
        ((ProbabilityTheory.memLp_mulVec (-L) hinn_Lp i).integrable one_le_two),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    have h0 : ∫ ω, (-L *ᵥ inn ω) i ∂P = 0 := by
      have h := congrFun (ProbabilityTheory.vecMean_mulVec (-L)
        (fun k ↦ (hinn_Lp k).integrable one_le_two)) i
      simpa only [ProbabilityTheory.vecMean_apply, hinn_mean, Matrix.mulVec_zero, Pi.zero_apply]
        using h
    rw [h0, add_zero]
  have hxhat1_cov : ProbabilityTheory.vecCov P xhat1 = A * cov₀ * Aᵀ + covW - cov₁ := by
    have hK_eq : -L = ProbabilityTheory.predictorKalmanGain A H covZ cov₀ := by
      dsimp only [L]
      rw [bilinearKalmanGain_def, ProbabilityTheory.predictorKalmanGain_def,
        ProbabilityTheory.kalmanFilterGain_def]
      ext i j; simp [H, Matrix.mul_assoc]
    obtain ⟨hcov₀_psd, _, hcovZ_pd⟩ := isWellPosedNoiseCov_iff.mp hCov
    have hS_unit : IsUnit (ProbabilityTheory.kalmanInnovCov H covZ cov₀) :=
      ProbabilityTheory.isUnit_kalmanInnovCov H hcov₀_psd hcovZ_pd
    have hK_tr : (ProbabilityTheory.predictorKalmanGain A H covZ cov₀)ᵀ =
        (ProbabilityTheory.kalmanInnovCov H covZ cov₀)⁻¹ * H * cov₀ * Aᵀ := by
      rw [ProbabilityTheory.predictorKalmanGain_def, ProbabilityTheory.kalmanFilterGain_def,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.isHermitian_iff_isSymm.mp hcov₀_psd.isHermitian,
        Matrix.isHermitian_iff_isSymm.mp hcovZ_pd.posSemidef.isHermitian,
        ← Matrix.mul_assoc H cov₀ Hᵀ, ← ProbabilityTheory.kalmanInnovCov_def,
        ← Matrix.mul_assoc ((ProbabilityTheory.kalmanInnovCov H covZ cov₀)⁻¹) H cov₀]
    have hGain_prod :
        ProbabilityTheory.predictorKalmanGain A H covZ cov₀ *
          ProbabilityTheory.kalmanInnovCov H covZ cov₀ *
          (ProbabilityTheory.predictorKalmanGain A H covZ cov₀)ᵀ =
        A * cov₀ * Aᵀ + covW - cov₁ := by
      rw [ProbabilityTheory.predictorKalmanGain_mul_kalmanInnovCov A H hS_unit, hK_tr,
        ← Matrix.mul_assoc (A * cov₀ * Hᵀ), ← Matrix.mul_assoc (A * cov₀ * Hᵀ),
        ← Matrix.mul_assoc (A * cov₀ * Hᵀ), Matrix.mul_assoc A cov₀ Hᵀ,
        Matrix.mul_assoc A (cov₀ * Hᵀ) _, ProbabilityTheory.kalmanInnovCov_def,
        ← ProbabilityTheory.kalmanFilterGain_def, ← ProbabilityTheory.predictorKalmanGain_def,
        show cov₁ = ProbabilityTheory.kalmanCovarianceStep A H covW covZ cov₀ from
          bilinearKalmanCovStep_def A C₀ C covW covZ cov₀ u₀,
        ProbabilityTheory.kalmanCovarianceStep_eq_sub_predictorKalmanGain]
      abel
    have hxhat1_eq'' : xhat1 = fun ω ↦ (-L *ᵥ inn ω) + (A *ᵥ xhat₀ + B *ᵥ u₀) :=
      funext fun ω ↦ by rw [hxhat1_eq, add_comm]
    rw [hxhat1_eq'', ProbabilityTheory.vecCov_add_const
        (fun i ↦ (ProbabilityTheory.memLp_mulVec (-L) hinn_Lp i).integrable one_le_two),
      ProbabilityTheory.vecCov_mulVec (-L) hinn_Lp, hinn_cov, hK_eq, hGain_prod]
  set K := lqgRiccatiK A B Q Q_T R 2 1
  set P1 := lqgRiccatiP A B Q Q_T R 2 1
  have hK_quad_int : Integrable (fun ω ↦ xhat1 ω ⬝ᵥ (K *ᵥ xhat1 ω)) P :=
    integrable_quad_of_memLp K hxhat1_Lp
  have hval_int : ∫ ω, lastStageValue A B Q Q_T R covW 2 (xhat1 ω) cov₁ ∂P =
      (K * ProbabilityTheory.secondMomentMatrix (A *ᵥ xhat₀ + B *ᵥ u₀)
        (A * cov₀ * Aᵀ + covW - cov₁)).trace +
      (Q_T * covW).trace + ((K + P1) * cov₁).trace := by
    simp_rw [lastStageValue_def]
    have h1 : Integrable (fun ω ↦ xhat1 ω ⬝ᵥ (K *ᵥ xhat1 ω) + (Q_T * covW).trace) P :=
      hK_quad_int.add (integrable_const _)
    rw [integral_add h1 (integrable_const _), integral_add hK_quad_int (integrable_const _)]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add K hxhat1_Lp,
      hxhat1_mean, hxhat1_cov, ProbabilityTheory.trace_mul_secondMomentMatrix]
  rw [hval_int, bellmanTwoStepObj_def, ProbabilityTheory.trace_mul_secondMomentMatrix,
    ProbabilityTheory.trace_mul_secondMomentMatrix]
  dsimp only [K, P1, cov₁]; ring

/-- Closed-loop $T = 2$ Bellman lower bound: for every finite-cost measurable admissible policy
`μ`, `bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ 2 xhat₀ cov₀ (μ 0 I₀) ≤
expectedFiniteHorizonCost ... μ`. -/
theorem expectedFiniteHorizonCost_two_bellman_ge.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq p] [DecidableEq m]
    [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    (μ : AdmissiblePolicy p m)
    (hFin : IsFiniteCostPolicy A B C₀ C Q Q_T R 2 P x₀ w z μ) :
    let u₀ : p → ℝ := μ 0 (fun i ↦ i.elim0, fun i ↦ i.elim0)
    bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ 2 xhat₀ cov₀ u₀ ≤
      expectedFiniteHorizonCost A B C₀ C Q Q_T R 2 P x₀ w z μ := by
  intro u₀
  let cov₁ : Matrix n n ℝ := bilinearKalmanCovStep A C₀ C covW covZ cov₀ u₀
  let xhat1 (ω : Ω) : n → ℝ :=
    bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
      (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
      (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) 1
  let U1 (ω : Ω) : p → ℝ := ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1
  have h1 := memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin 1 (by omega)
  have hX1_Lp := h1.1
  have hU1_Lp := h1.2 (by omega)
  have hU0_const : ∀ ω,
      ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0 = u₀ := fun ω ↦ by
    rw [ldsboControl_def, ldsboHistory_zero]
  have hxhat1_eq : ∀ ω, xhat1 ω =
      A *ᵥ xhat₀ + B *ᵥ u₀ -
        bilinearKalmanGain A C₀ C covZ cov₀ u₀ *ᵥ
          (bilinearObsMatrix C₀ C u₀ *ᵥ (x₀ ω - xhat₀) + z 0 ω) := fun ω ↦ by
    dsimp only [xhat1]
    rw [bilinearKalmanState_succ, bilinearKalmanState_zero, bilinearKalmanCov_zero,
      bilinearKalmanStateStep_def, hU0_const ω, ldsboOutput_def, ldsboState_zero, hU0_const ω]
    congr 1; congr 1; rw [Matrix.mulVec_sub]; abel
  have hxhat1_Lp : ∀ i : n, MemLp (fun ω ↦ xhat1 ω i) 2 P := fun i ↦ by
    let K := bilinearKalmanGain A C₀ C covZ cov₀ u₀
    let H := bilinearObsMatrix C₀ C u₀
    have hH_Lp : ∀ k : m, MemLp (fun ω ↦ (H *ᵥ (x₀ ω - xhat₀) + z 0 ω) k) 2 P := fun k ↦ by
      simp only [Pi.add_apply]
      have hx_sub : ∀ j : n, MemLp (fun ω ↦ (x₀ ω - xhat₀) j) 2 P := fun j ↦
        (hReal.memLp_x₀ j).sub (memLp_const (xhat₀ j))
      exact (ProbabilityTheory.memLp_mulVec H hx_sub k).add (hReal.memLp_z 0 k)
    simp_rw [hxhat1_eq, Pi.sub_apply]
    exact (memLp_const ((A *ᵥ xhat₀ + B *ᵥ u₀) i)).sub (ProbabilityTheory.memLp_mulVec K hH_Lp i)
  have hYhat1_Lp : ∀ i : n, MemLp (fun ω ↦ (A *ᵥ xhat1 ω + B *ᵥ U1 ω) i) 2 P := fun i ↦ by
    simp only [Pi.add_apply]
    exact (ProbabilityTheory.memLp_mulVec A hxhat1_Lp i).add
      (ProbabilityTheory.memLp_mulVec B hU1_Lp i)
  have hLHS_int : Integrable (fun ω ↦ lastStageValue A B Q Q_T R covW 2 (xhat1 ω) cov₁) P := by
    simp_rw [lastStageValue_def]
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · exact integrable_quad_of_memLp (lqgRiccatiK A B Q Q_T R 2 1) hxhat1_Lp
    · exact integrable_const _
    · exact integrable_const _
  have hRHS_int :
      Integrable (fun ω ↦ lastStageStepValue A B Q Q_T R covW (xhat1 ω) cov₁ (U1 ω)) P := by
    dsimp only [U1]
    simp_rw [lastStageStepValue_def, ProbabilityTheory.trace_mul_secondMomentMatrix]
    refine Integrable.add (Integrable.add (Integrable.add (Integrable.add ?_ ?_) ?_) ?_) ?_
    · exact (integrable_const _).add (integrable_quad_of_memLp Q hxhat1_Lp)
    · exact integrable_quad_of_memLp R hU1_Lp
    · exact integrable_quad_of_memLp Q_T hYhat1_Lp
    · exact integrable_const _
    · exact integrable_const _
  have hmono : ∫ ω, lastStageValue A B Q Q_T R covW 2 (xhat1 ω) cov₁ ∂P ≤
      ∫ ω, lastStageStepValue A B Q Q_T R covW (xhat1 ω) cov₁ (U1 ω) ∂P :=
    integral_mono hLHS_int hRHS_int fun ω ↦
      lastStageValue_le_lastStageStepValue A B hCost covW (by omega : 1 ≤ 2)
        (xhat1 ω) cov₁ (U1 ω)
  dsimp only [u₀]
  rw [← integral_lastStageValue_xhat1_eq A B C₀ C Q Q_T R hCov xhat₀ hReal μ,
    expectedFiniteHorizonCost_two_eq A B C₀ C hCost hCov xhat₀ hReal hFin]
  exact add_le_add (le_refl _) hmono

/-- Exact closed-loop $T = 2$ expected quadratic cost when stage $0$ applies $u_0$ and stage $1$
applies the separation-principle LQG feedback law $u_1^{\mathrm{LQG}}$
(Eq. `(3.1)`, `newfile.tex:1307, 1413-1419`). -/
theorem expectedFiniteHorizonCost_two_lqgStage1_eq.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq p] [DecidableEq m]
    [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    (u₀ : p → ℝ) :
    expectedFiniteHorizonCost A B C₀ C Q Q_T R 2 P x₀ w z
        (twoStepStage1LQGPolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ u₀) =
      bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ 2 xhat₀ cov₀ u₀ := by
  let μ := twoStepStage1LQGPolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ u₀
  have hFin := isFiniteCostPolicy_two_lqgStage1 A B C₀ C Q Q_T R hCov xhat₀ hReal u₀
  have hu0 :
      twoStepStage1LQGPolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ u₀
        0 (fun i ↦ i.elim0, fun i ↦ i.elim0) = u₀ := rfl
  conv_rhs => rw [← hu0]
  rw [expectedFiniteHorizonCost_two_eq A B C₀ C hCost hCov xhat₀ hReal hFin,
    ← integral_lastStageValue_xhat1_eq A B C₀ C Q Q_T R hCov xhat₀ hReal μ, hu0]
  dsimp only [μ]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hu1 :
      ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1 =
        lqgPolicyInput A B Q Q_T R 2 (2 - 1)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
            (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) 1) := by
    rw [ldsboControl_def]
    have hstep :
        μ 1 (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1) =
        lqgPolicyInput A B Q Q_T R 2 1
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero
              (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1).1)
            (extendFinSeqZero
              (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 1).2) 1) := rfl
    rw [hstep, bilinearKalmanState_extendFinSeqZero_ldsboHistory]
  exact (lastStageStepValue_eq_lastStageValue_iff A B hCost covW (by omega : 1 ≤ 2) _ _ _).mpr hu1

private lemma expectedFiniteHorizonCost_two_lqg_eq.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq p] [DecidableEq m]
    [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z) :
    let μ_lqg := lqgAdmissiblePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ 2
    IsFiniteCostPolicy A B C₀ C Q Q_T R 2 P x₀ w z μ_lqg ∧
      expectedFiniteHorizonCost A B C₀ C Q Q_T R 2 P x₀ w z μ_lqg =
        bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ 2 xhat₀ cov₀
          (lqgPolicyInput A B Q Q_T R 2 0 xhat₀) := by
  intro μ_lqg
  let u₀ := lqgPolicyInput A B Q Q_T R 2 0 xhat₀
  let μ_s1 := twoStepStage1LQGPolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ u₀
  have h_agree : ∀ (x₀' : n → ℝ) (w' : ℕ → n → ℝ) (z' : ℕ → m → ℝ),
      ldsboHistory A B C₀ C x₀' w' z' μ_lqg 0 = ldsboHistory A B C₀ C x₀' w' z' μ_s1 0 ∧
      ldsboState A B C₀ C x₀' w' z' μ_lqg 0 = ldsboState A B C₀ C x₀' w' z' μ_s1 0 ∧
      ldsboControl A B C₀ C x₀' w' z' μ_lqg 0 = ldsboControl A B C₀ C x₀' w' z' μ_s1 0 ∧
      ldsboState A B C₀ C x₀' w' z' μ_lqg 1 = ldsboState A B C₀ C x₀' w' z' μ_s1 1 ∧
      ldsboControl A B C₀ C x₀' w' z' μ_lqg 1 = ldsboControl A B C₀ C x₀' w' z' μ_s1 1 ∧
      ldsboState A B C₀ C x₀' w' z' μ_lqg 2 = ldsboState A B C₀ C x₀' w' z' μ_s1 2 := by
    intro x₀' w' z'
    have hH0 :
        ldsboHistory A B C₀ C x₀' w' z' μ_lqg 0 = ldsboHistory A B C₀ C x₀' w' z' μ_s1 0 := by
      rw [ldsboHistory_zero, ldsboHistory_zero]
    have hX0 : ldsboState A B C₀ C x₀' w' z' μ_lqg 0 = ldsboState A B C₀ C x₀' w' z' μ_s1 0 := by
      rw [ldsboState_zero, ldsboState_zero]
    have hU0 :
        ldsboControl A B C₀ C x₀' w' z' μ_lqg 0 = ldsboControl A B C₀ C x₀' w' z' μ_s1 0 := by
      rw [ldsboControl_def, ldsboControl_def]; dsimp only [μ_lqg, μ_s1, twoStepStage1LQGPolicy, u₀]
      rw [lqgAdmissiblePolicy_def, bilinearKalmanState_zero]; rfl
    have hX1 : ldsboState A B C₀ C x₀' w' z' μ_lqg 1 = ldsboState A B C₀ C x₀' w' z' μ_s1 1 := by
      rw [ldsboState_succ, ldsboState_succ, hX0, hU0]
    have hY0 : ldsboOutput A B C₀ C x₀' w' z' μ_lqg 0 = ldsboOutput A B C₀ C x₀' w' z' μ_s1 0 := by
      rw [ldsboOutput_def, ldsboOutput_def, hX0, hU0]
    have hH1 :
        ldsboHistory A B C₀ C x₀' w' z' μ_lqg 1 = ldsboHistory A B C₀ C x₀' w' z' μ_s1 1 := by
      rw [ldsboHistory_succ, ldsboHistory_succ, hH0, hU0, hY0]
    have hU1 :
        ldsboControl A B C₀ C x₀' w' z' μ_lqg 1 = ldsboControl A B C₀ C x₀' w' z' μ_s1 1 := by
      rw [ldsboControl_def, ldsboControl_def, hH1]
      dsimp only [μ_lqg, μ_s1, twoStepStage1LQGPolicy]; rw [lqgAdmissiblePolicy_def]; rfl
    have hX2 : ldsboState A B C₀ C x₀' w' z' μ_lqg 2 = ldsboState A B C₀ C x₀' w' z' μ_s1 2 := by
      rw [ldsboState_succ (t := 1), ldsboState_succ (t := 1), hX1, hU1]
    exact ⟨hH0, hX0, hU0, hX1, hU1, hX2⟩
  have hcost_eq : ∀ ω,
      finiteHorizonQuadraticCost Q Q_T R 2
        (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ_lqg)
        (ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ_lqg) =
      finiteHorizonQuadraticCost Q Q_T R 2
        (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ_s1)
        (ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ_s1) := fun ω ↦ by
    obtain ⟨_, hX0, hU0, hX1, hU1, hX2⟩ := h_agree (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω)
    simp only [finiteHorizonQuadraticCost_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [hX0, hU0, hX1, hU1, hX2]
  have hFin_s1 := (isFiniteCostPolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    (isFiniteCostPolicy_two_lqgStage1 A B C₀ C Q Q_T R hCov xhat₀ hReal u₀)
  have h_ext_meas : ∀ t : ℕ, Measurable (fun h : InfoHistory p m t ↦
      (extendFinSeqZero h.1, extendFinSeqZero h.2)) := fun t ↦
    ((measurable_extendFinSeqZero t).comp measurable_fst).prodMk
      ((measurable_extendFinSeqZero t).comp measurable_snd)
  have hμ_meas : IsMeasurableAdmissiblePolicy μ_lqg :=
    (isMeasurableAdmissiblePolicy_iff μ_lqg).mpr fun t ↦ by
      have hfn : μ_lqg t = fun h ↦ lqgPolicyInput A B Q Q_T R 2 t
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero h.1) (extendFinSeqZero h.2) t) :=
        funext fun h ↦ by dsimp only [μ_lqg]; rw [lqgAdmissiblePolicy_def]
      rw [hfn]; simp_rw [lqgPolicyInput_def]
      exact (measurable_mulVec_const _).comp
        ((measurable_bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ t).comp (h_ext_meas t))
  refine ⟨(isFiniteCostPolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hμ_meas, (funext hcost_eq) ▸ hFin_s1.2⟩, ?_⟩
  rw [expectedFiniteHorizonCost_def (μ := μ_lqg), funext hcost_eq,
    ← expectedFiniteHorizonCost_def (μ := μ_s1)]
  exact expectedFiniteHorizonCost_two_lqgStage1_eq A B C₀ C hCost hCov xhat₀ hReal u₀

end ClosedLoopDynamicProgramming

/-! ### Section 2: End-to-end closed-loop Theorems 1 and 2 on `CanonicalGaussianShockSpace` -/

section ClosedLoopMainTheorems

/-- **Theorem 1** (`newfile.tex:1337-1339`, full closed-loop statement for $T = 2$): on the
well-posed $1 \times 1$ $\mathrm{LDS\text{-}BO}$ with $T = 2$
($A = B = Q = Q_T = R = \Sigma_0 = \Sigma_w = C_1 = 1$, $C_0 = 0$, $\Sigma_z = 1/10$) realized on
`CanonicalGaussianShockSpace (Fin 1) (Fin 1)`, for every
affine policy $\mu_{\mathrm{aff}}$ with stage-$0$ law $\mu_{\mathrm{aff}, 0}(\mathcal{I}_0) =
L \hat{x}_0 + d$, there exist an initial mean $\hat{x}_0 \in \mathbb{R}$ and a finite-cost
measurable admissible policy $\mu_\star$ achieving strictly smaller closed-loop expected cost
$\mathcal{J}_2(\mu_\star) < \mathcal{J}_2(\mu_{\mathrm{aff}})$. -/
theorem expectedFiniteHorizonCost_two_theorem1_suboptimal
    (μ_aff : ℝ → AdmissiblePolicy (Fin 1) (Fin 1)) (L d : ℝ)
    (h_aff0 : ∀ xhat₀ : ℝ,
      μ_aff xhat₀ 0 (fun i ↦ i.elim0, fun i ↦ i.elim0) 0 = L * xhat₀ + d) :
    let AM := finOneMat 1; let BM := finOneMat 1; let C₀M := finOneMat 0
    let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat 1
    let QM := finOneMat 1; let QTM := finOneMat 1; let RM := finOneMat 1
    let covWM := finOneMat 1; let covZM := finOneMat (1 / 10 : ℝ); let cov₀M := finOneMat 1
    ∃ (xhat₀ : ℝ) (μstar : AdmissiblePolicy (Fin 1) (Fin 1)),
      let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
        (fun _ ↦ xhat₀) cov₀M covWM covZM
      IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise μstar ∧
      (IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM 2 P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise (μ_aff xhat₀) →
        expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM 2 P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise μstar <
        expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM 2 P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise (μ_aff xhat₀)) := by
  intro AM BM C₀M C₁M QM QTM RM covWM covZM cov₀M
  have hpos1 : (finOneMat 1).PosDef := posDef_finOneMat zero_lt_one
  have hCost : IsWellPosedCostMatrices QM QTM RM :=
    isWellPosedCostMatrices_iff.mpr ⟨hpos1, hpos1, hpos1⟩
  have hCov : IsWellPosedNoiseCov cov₀M covWM covZM :=
    isWellPosedNoiseCov_iff.mpr ⟨hpos1.posSemidef, hpos1.posSemidef, posDef_finOneMat (by norm_num)⟩
  obtain ⟨xhat₀, u₀, hu₀⟩ := separation_principle_suboptimal L d
  let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
    (fun _ ↦ xhat₀) cov₀M covWM covZM
  have hReal := isGaussianLDSBORealization_canonical (fun _ ↦ xhat₀) hCov
  let μstar := twoStepStage1LQGPolicy AM BM C₀M C₁M QM QTM RM covWM covZM
    (fun _ ↦ xhat₀) cov₀M (fun _ ↦ u₀)
  refine ⟨xhat₀, μstar,
    isFiniteCostPolicy_two_lqgStage1 AM BM C₀M C₁M QM QTM RM hCov (fun _ ↦ xhat₀) hReal
      (fun _ ↦ u₀),
    fun hFin_aff ↦ ?_⟩
  rw [expectedFiniteHorizonCost_two_lqgStage1_eq AM BM C₀M C₁M hCost hCov (fun _ ↦ xhat₀) hReal
    (fun _ ↦ u₀)]
  have hge := expectedFiniteHorizonCost_two_bellman_ge AM BM C₀M C₁M hCost hCov (fun _ ↦ xhat₀)
    hReal (μ_aff xhat₀) hFin_aff
  have hu0_aff : (μ_aff xhat₀ 0 (fun i ↦ i.elim0, fun i ↦ i.elim0)) = fun _ ↦ L * xhat₀ + d := by
    ext i; fin_cases i; exact h_aff0 xhat₀
  rw [hu0_aff] at hge
  exact lt_of_lt_of_le hu₀ hge

/-- **Theorem 1** specialized to the separation-principle LQG controller `lqgAdmissiblePolicy`:
for $T = 2$ on the $1 \times 1$ $\mathrm{LDS\text{-}BO}$ realized on `CanonicalGaussianShockSpace`,
`lqgAdmissiblePolicy` is strictly suboptimal for Eq. `(2.2)` (`newfile.tex:1254-1259`). -/
theorem expectedFiniteHorizonCost_two_lqg_suboptimal_theorem1 :
    let AM := finOneMat 1; let BM := finOneMat 1; let C₀M := finOneMat 0
    let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat 1
    let QM := finOneMat 1; let QTM := finOneMat 1; let RM := finOneMat 1
    let covWM := finOneMat 1; let covZM := finOneMat (1 / 10 : ℝ); let cov₀M := finOneMat 1
    ∃ xhat₀ : ℝ,
      let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
        (fun _ ↦ xhat₀) cov₀M covWM covZM
      ¬ IsOptimalAdmissiblePolicy AM BM C₀M C₁M QM QTM RM 2 P
          canonicalInitialState canonicalProcessNoise canonicalMeasNoise
          (lqgAdmissiblePolicy AM BM C₀M C₁M QM QTM RM covWM covZM (fun _ ↦ xhat₀) cov₀M 2) := by
  intro AM BM C₀M C₁M QM QTM RM covWM covZM cov₀M
  let L := lqgGain AM BM QM QTM RM 2 0 0 0
  obtain ⟨xhat₀, μstar, hFin_star, hlt⟩ :=
    expectedFiniteHorizonCost_two_theorem1_suboptimal
      (fun xhat₀ ↦ lqgAdmissiblePolicy AM BM C₀M C₁M QM QTM RM covWM covZM (fun _ ↦ xhat₀) cov₀M 2)
      L 0 (fun xhat₀ ↦ by
        rw [lqgAdmissiblePolicy_def, lqgPolicyInput_def, bilinearKalmanState_zero]
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, L, add_zero])
  refine ⟨xhat₀, fun hOpt ↦ ?_⟩
  obtain ⟨hFin_lqg, hmin_lqg⟩ := (isOptimalAdmissiblePolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hOpt
  exact not_lt_of_ge (hmin_lqg μstar hFin_star) (hlt hFin_lqg)

private lemma inv_finOneMat_sc {x : ℝ} (hx : x ≠ 0) : (finOneMat x)⁻¹ = finOneMat x⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i; fin_cases j
  simp [finOneMat_apply, Matrix.mul_apply, inv_mul_cancel₀ hx]

private lemma posSemidef_finOneMat_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (finOneMat c).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl), fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, finOneMat_apply]
  nlinarith [sq_nonneg (v 0)]

private lemma scalar_twoStep_stage0_lqg_eq (A B Q Q_T R xhat₀ : ℝ) :
    let AM := finOneMat A; let BM := finOneMat B; let QM := finOneMat Q
    let QTM := finOneMat Q_T; let RM := finOneMat R
    let K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
    lqgPolicyInput AM BM QM QTM RM 2 0 (fun _ : Fin 1 ↦ xhat₀) 0 =
      -((B * K * A) * xhat₀ / (B ^ 2 * K + R)) := by
  intro AM BM QM QTM RM K
  have hS : Matrix.lqrControlHessian BM RM (lqgRiccatiK AM BM QM QTM RM 2 1) =
      finOneMat (B ^ 2 * K + R) := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.lqrControlHessian_def, Matrix.add_apply, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply,
      BM, RM, finOneMat_apply, K]
    ring
  rw [lqgPolicyInput_def, lqgGain_def, Matrix.lqrGain_def, hS]
  by_cases hden : B ^ 2 * K + R = 0
  · simp [hden]
  · rw [inv_finOneMat_sc hden]
    simp only [Matrix.neg_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply, AM, BM, finOneMat_apply, K]
    field_simp [hden]

private lemma theorem2_scalar_setup {A B C₀ C₁ Q Q_T R covW covZ cov₀ : ℝ}
    (hQ : 0 < Q) (hQT : 0 < Q_T) (hR : 0 < R)
    (hcov₀ : 0 < cov₀) (hcovW : 0 ≤ covW) (hcovZ : 0 < covZ) (xhat₀ : ℝ)
    (hC₀ : C₀ = -(lqgPolicyInput (finOneMat A) (finOneMat B) (finOneMat Q) (finOneMat Q_T)
      (finOneMat R) 2 0 (fun _ ↦ xhat₀) 0) * C₁) :
    let AM := finOneMat A; let BM := finOneMat B
    let QM := finOneMat Q; let QTM := finOneMat Q_T; let RM := finOneMat R
    let covWM := finOneMat covW; let covZM := finOneMat covZ; let cov₀M := finOneMat cov₀
    let K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
    IsWellPosedCostMatrices QM QTM RM ∧
      IsWellPosedNoiseCov cov₀M covWM covZM ∧
      0 < B ^ 2 * K + R ∧
      0 < covZ * cov₀⁻¹ ∧
      C₀ = ((B * K * A) * xhat₀ / (B ^ 2 * K + R)) * C₁ := by
  intro AM BM QM QTM RM covWM covZM cov₀M K
  have hCost : IsWellPosedCostMatrices QM QTM RM :=
    isWellPosedCostMatrices_iff.mpr ⟨posDef_finOneMat hQT, posDef_finOneMat hQ, posDef_finOneMat hR⟩
  have hCov : IsWellPosedNoiseCov cov₀M covWM covZM :=
    isWellPosedNoiseCov_iff.mpr
      ⟨(posDef_finOneMat hcov₀).posSemidef, posSemidef_finOneMat_of_nonneg hcovW,
       posDef_finOneMat hcovZ⟩
  have hK_nn : 0 ≤ K := (posSemidef_lqgRiccatiK AM BM hCost 2 1).diag_nonneg
  have hC₀' : C₀ = ((B * K * A) * xhat₀ / (B ^ 2 * K + R)) * C₁ := by
    rw [hC₀, scalar_twoStep_stage0_lqg_eq]; ring
  exact ⟨hCost, hCov, by positivity, by positivity, hC₀'⟩

/-- **Theorem 2(a)** (`newfile.tex:1342-1356`, closed-loop sub-optimality of LQG):
in the $1 \times 1$ $\mathrm{LDS\text{-}BO}$ with $T = 2$ on `CanonicalGaussianShockSpace` when
$C_0 = -u_0^{\mathrm{LQG}} C_1$, $C_1 \neq 0$, and $\alpha \kappa^2 < \gamma C_1^2$ (i.e.,
$\Sigma_z < C_1^2 A^2 \Sigma_0^2 P_1 / (B^2 K_1 + R)$), `lqgAdmissiblePolicy` is strictly
suboptimal for Eq. `(2.2)` (`newfile.tex:1254-1259`). -/
theorem expectedFiniteHorizonCost_two_lqg_suboptimal_theorem2
    {A B C₀ C₁ Q Q_T R covW covZ cov₀ : ℝ}
    (hQ : 0 < Q) (hQT : 0 < Q_T) (hR : 0 < R)
    (hcov₀ : 0 < cov₀) (hcovW : 0 ≤ covW) (hcovZ : 0 < covZ) (hC₁ : C₁ ≠ 0) (xhat₀ : ℝ)
    (hC₀ : C₀ = -(lqgPolicyInput (finOneMat A) (finOneMat B) (finOneMat Q) (finOneMat Q_T)
      (finOneMat R) 2 0 (fun _ ↦ xhat₀) 0) * C₁)
    (hreg :
      let AM := finOneMat A; let BM := finOneMat B; let QM := finOneMat Q
      let QTM := finOneMat Q_T; let RM := finOneMat R
      let K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
      let P1 := lqgRiccatiP AM BM QM QTM RM 2 1 0 0
      (B ^ 2 * K + R) * (covZ * cov₀⁻¹) ^ 2 < (covZ * A ^ 2 * P1) * C₁ ^ 2) :
    let AM := finOneMat A; let BM := finOneMat B
    let C₀M := finOneMat C₀; let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat C₁
    let QM := finOneMat Q; let QTM := finOneMat Q_T; let RM := finOneMat R
    let covWM := finOneMat covW; let covZM := finOneMat covZ; let cov₀M := finOneMat cov₀
    let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
      (fun _ ↦ xhat₀) cov₀M covWM covZM
    ¬ IsOptimalAdmissiblePolicy AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise
        (lqgAdmissiblePolicy AM BM C₀M C₁M QM QTM RM covWM covZM (fun _ ↦ xhat₀) cov₀M 2) := by
  intro AM BM C₀M C₁M QM QTM RM covWM covZM cov₀M P hOpt
  obtain ⟨hCost, hCov, hα, hκ, hC₀'⟩ :=
    theorem2_scalar_setup hQ hQT hR hcov₀ hcovW hcovZ xhat₀ hC₀
  have hReal := isGaussianLDSBORealization_canonical (fun _ ↦ xhat₀) hCov
  set K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
  set P1 := lqgRiccatiP AM BM QM QTM RM 2 1 0 0
  have hmin := scalarTwoStepObj_nonlinear_minimizers hα hκ hC₁ hC₀' hreg
  have hloc := scalarTwoStepObj_lqg_strict_local_max hα hκ hC₁ hC₀' hreg
  obtain ⟨δ, hδ, hstrict⟩ := hloc.2.2.2
  let uLQG := -((B * K * A) * xhat₀ / (B ^ 2 * K + R))
  have hlt_scalar :
      scalarTwoStepObj (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P1) (covZ * cov₀⁻¹)
        C₀ C₁ xhat₀
        (scalarNonlinearOptPlus (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P1) (covZ * cov₀⁻¹)
          C₁ xhat₀) <
      scalarTwoStepObj (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P1) (covZ * cov₀⁻¹)
        C₀ C₁ xhat₀ uLQG := by
    have hle := hmin.2.1 (uLQG + δ / 2)
    have hlt1 := hstrict (uLQG + δ / 2)
      (by rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_pos hδ)
      (by rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    exact lt_of_le_of_lt hle hlt1
  let uplus := scalarNonlinearOptPlus (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P1)
    (covZ * cov₀⁻¹) C₁ xhat₀
  let μplus := twoStepStage1LQGPolicy AM BM C₀M C₁M QM QTM RM covWM covZM
    (fun _ ↦ xhat₀) cov₀M (fun _ ↦ uplus)
  have hFin_plus :
      IsFiniteCostPolicy AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise μplus :=
    isFiniteCostPolicy_two_lqgStage1 AM BM C₀M C₁M QM QTM RM hCov (fun _ ↦ xhat₀)
      hReal (fun _ ↦ uplus)
  have hCost_plus :
      expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise μplus =
      bellmanTwoStepObj AM BM C₀M C₁M QM QTM RM covWM covZM 2 (fun _ ↦ xhat₀) cov₀M
        (fun _ ↦ uplus) :=
    expectedFiniteHorizonCost_two_lqgStage1_eq AM BM C₀M C₁M hCost hCov
      (fun _ ↦ xhat₀) hReal (fun _ ↦ uplus)
  have hCost_lqg := (expectedFiniteHorizonCost_two_lqg_eq AM BM C₀M C₁M hCost hCov
    (fun _ ↦ xhat₀) hReal).2
  have hu0_lqg_vec : lqgPolicyInput AM BM QM QTM RM 2 0 (fun _ ↦ xhat₀) = fun _ ↦ uLQG := by
    ext i; fin_cases i; exact scalar_twoStep_stage0_lqg_eq A B Q Q_T R xhat₀
  rw [hu0_lqg_vec] at hCost_lqg
  have hBell_plus := bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM (posDef_finOneMat hcovZ)
    (posDef_finOneMat hcov₀) 2 (fun _ ↦ xhat₀) (fun _ ↦ uplus)
  have hBell_lqg := bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM (posDef_finOneMat hcovZ)
    (posDef_finOneMat hcov₀) 2 (fun _ ↦ xhat₀) (fun _ ↦ uLQG)
  have hRed_plus := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj A B C₀ C₁ Q Q_T R covZ cov₀
    hcovZ hcov₀ 2 xhat₀ uplus
  have hRed_lqg := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj A B C₀ C₁ Q Q_T R covZ cov₀
    hcovZ hcov₀ 2 xhat₀ uLQG
  simp only [Nat.reduceSub] at hRed_plus hRed_lqg
  dsimp only [K, P1, uplus, uLQG] at hlt_scalar hCost_plus hCost_lqg
  dsimp only [K, P1, uplus, uLQG] at hBell_plus hBell_lqg hRed_plus hRed_lqg
  obtain ⟨_, hmin_lqg⟩ := (isOptimalAdmissiblePolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hOpt
  have hlt_cost :
      expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise μplus <
      expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise
        (lqgAdmissiblePolicy AM BM C₀M C₁M QM QTM RM covWM covZM (fun _ ↦ xhat₀) cov₀M 2) := by
    linarith
  exact not_lt_of_ge (hmin_lqg μplus hFin_plus) hlt_cost

/-- **Theorem 2(a)** (`newfile.tex:1348`, local maximality of $u_0^{\mathrm{LQG}}$): in the
$1 \times 1$ $\mathrm{LDS\text{-}BO}$ with $T = 2$ on `CanonicalGaussianShockSpace` when
$C_0 = -u_0^{\mathrm{LQG}} C_1$, $C_1 \neq 0$, and $\alpha \kappa^2 < \gamma C_1^2$, there exists
$\delta > 0$ such that every nonzero stage-$0$ perturbation $u_0$ with
$0 < |u_0 - u_0^{\mathrm{LQG}}| < \delta$, paired with the optimal stage-$1$ LQG feedback law,
yields strictly smaller closed-loop expected cost in Eq. `(2.2)` (`newfile.tex:1254-1259`) than
`lqgAdmissiblePolicy`. -/
theorem expectedFiniteHorizonCost_two_lqg_strict_local_max_theorem2
    {A B C₀ C₁ Q Q_T R covW covZ cov₀ : ℝ}
    (hQ : 0 < Q) (hQT : 0 < Q_T) (hR : 0 < R)
    (hcov₀ : 0 < cov₀) (hcovW : 0 ≤ covW) (hcovZ : 0 < covZ) (hC₁ : C₁ ≠ 0) (xhat₀ : ℝ)
    (hC₀ : C₀ = -(lqgPolicyInput (finOneMat A) (finOneMat B) (finOneMat Q) (finOneMat Q_T)
      (finOneMat R) 2 0 (fun _ ↦ xhat₀) 0) * C₁)
    (hreg :
      let AM := finOneMat A; let BM := finOneMat B; let QM := finOneMat Q
      let QTM := finOneMat Q_T; let RM := finOneMat R
      let K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
      let P1 := lqgRiccatiP AM BM QM QTM RM 2 1 0 0
      (B ^ 2 * K + R) * (covZ * cov₀⁻¹) ^ 2 < (covZ * A ^ 2 * P1) * C₁ ^ 2) :
    let AM := finOneMat A; let BM := finOneMat B
    let C₀M := finOneMat C₀; let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat C₁
    let QM := finOneMat Q; let QTM := finOneMat Q_T; let RM := finOneMat R
    let covWM := finOneMat covW; let covZM := finOneMat covZ; let cov₀M := finOneMat cov₀
    let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
      (fun _ ↦ xhat₀) cov₀M covWM covZM
    let uLQG := lqgPolicyInput AM BM QM QTM RM 2 0 (fun _ ↦ xhat₀) 0
    ∃ δ : ℝ, 0 < δ ∧ ∀ u₀ : ℝ, 0 < |u₀ - uLQG| → |u₀ - uLQG| < δ →
      expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise
        (twoStepStage1LQGPolicy AM BM C₀M C₁M QM QTM RM covWM covZM
          (fun _ ↦ xhat₀) cov₀M (fun _ ↦ u₀)) <
      expectedFiniteHorizonCost AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise
        (lqgAdmissiblePolicy AM BM C₀M C₁M QM QTM RM covWM covZM (fun _ ↦ xhat₀) cov₀M 2) := by
  intro AM BM C₀M C₁M QM QTM RM covWM covZM cov₀M P uLQG
  obtain ⟨hCost, hCov, hα, hκ, hC₀'⟩ :=
    theorem2_scalar_setup hQ hQT hR hcov₀ hcovW hcovZ xhat₀ hC₀
  have hReal := isGaussianLDSBORealization_canonical (fun _ ↦ xhat₀) hCov
  set K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
  set P1 := lqgRiccatiP AM BM QM QTM RM 2 1 0 0
  have hloc := scalarTwoStepObj_lqg_strict_local_max hα hκ hC₁ hC₀' hreg
  obtain ⟨δ, hδ, hstrict⟩ := hloc.2.2.2
  have huLQG_eq : uLQG = -((B * K * A) * xhat₀ / (B ^ 2 * K + R)) :=
    scalar_twoStep_stage0_lqg_eq A B Q Q_T R xhat₀
  refine ⟨δ, hδ, fun u₀ hpos hlt ↦ ?_⟩
  rw [huLQG_eq] at hpos hlt
  have hlt_scalar := hstrict u₀ hpos hlt
  have hCost_u₀ := expectedFiniteHorizonCost_two_lqgStage1_eq AM BM C₀M C₁M hCost hCov
    (fun _ ↦ xhat₀) hReal (fun _ ↦ u₀)
  have hCost_lqg := (expectedFiniteHorizonCost_two_lqg_eq AM BM C₀M C₁M hCost hCov
    (fun _ ↦ xhat₀) hReal).2
  have hu0_lqg_vec : lqgPolicyInput AM BM QM QTM RM 2 0 (fun _ ↦ xhat₀) = fun _ ↦ uLQG := by
    ext i; fin_cases i; rfl
  rw [hu0_lqg_vec, huLQG_eq] at hCost_lqg
  have hBell_u₀ := bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM (posDef_finOneMat hcovZ)
    (posDef_finOneMat hcov₀) 2 (fun _ ↦ xhat₀) (fun _ ↦ u₀)
  have hBell_lqg := bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM (posDef_finOneMat hcovZ)
    (posDef_finOneMat hcov₀) 2 (fun _ ↦ xhat₀) (fun _ ↦ -((B * K * A) * xhat₀ / (B ^ 2 * K + R)))
  have hRed_u₀ := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj A B C₀ C₁ Q Q_T R covZ cov₀
    hcovZ hcov₀ 2 xhat₀ u₀
  have hRed_lqg := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj A B C₀ C₁ Q Q_T R covZ cov₀
    hcovZ hcov₀ 2 xhat₀ (-((B * K * A) * xhat₀ / (B ^ 2 * K + R)))
  simp only [Nat.reduceSub] at hRed_u₀ hRed_lqg
  dsimp only [K, P1] at hlt_scalar hCost_u₀ hCost_lqg hBell_u₀ hBell_lqg hRed_u₀ hRed_lqg
  linarith

/-- **Theorem 2(b)** (`newfile.tex:1342-1356`, closed-loop global optimality of the two nonlinear
policies): under the hypotheses of Theorem 2, both closed-loop policies
`(u_{0,+}^\star, u_1^{\mathrm{LQG}})` and `(u_{0,-}^\star, u_1^{\mathrm{LQG}})` with
`scalarNonlinearOptPlus` / `scalarNonlinearOptMinus` are globally optimal
(`IsOptimalAdmissiblePolicy`) over all finite-cost measurable admissible policies for Eq. `(2.2)`
(`newfile.tex:1254-1259`). -/
theorem isOptimalAdmissiblePolicy_two_nonlinear_theorem2
    {A B C₀ C₁ Q Q_T R covW covZ cov₀ : ℝ}
    (hQ : 0 < Q) (hQT : 0 < Q_T) (hR : 0 < R)
    (hcov₀ : 0 < cov₀) (hcovW : 0 ≤ covW) (hcovZ : 0 < covZ) (hC₁ : C₁ ≠ 0) (xhat₀ : ℝ)
    (hC₀ : C₀ = -(lqgPolicyInput (finOneMat A) (finOneMat B) (finOneMat Q) (finOneMat Q_T)
      (finOneMat R) 2 0 (fun _ ↦ xhat₀) 0) * C₁)
    (hreg :
      let AM := finOneMat A; let BM := finOneMat B; let QM := finOneMat Q
      let QTM := finOneMat Q_T; let RM := finOneMat R
      let K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
      let P1 := lqgRiccatiP AM BM QM QTM RM 2 1 0 0
      (B ^ 2 * K + R) * (covZ * cov₀⁻¹) ^ 2 < (covZ * A ^ 2 * P1) * C₁ ^ 2) :
    let AM := finOneMat A; let BM := finOneMat B
    let C₀M := finOneMat C₀; let C₁M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ finOneMat C₁
    let QM := finOneMat Q; let QTM := finOneMat Q_T; let RM := finOneMat R
    let covWM := finOneMat covW; let covZM := finOneMat covZ; let cov₀M := finOneMat cov₀
    let K := lqgRiccatiK AM BM QM QTM RM 2 1 0 0
    let P1 := lqgRiccatiP AM BM QM QTM RM 2 1 0 0
    let uplus := scalarNonlinearOptPlus (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P1)
      (covZ * cov₀⁻¹) C₁ xhat₀
    let uminus := scalarNonlinearOptMinus (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P1)
      (covZ * cov₀⁻¹) C₁ xhat₀
    let P := canonicalGaussianShockMeasure (n := Fin 1) (m := Fin 1)
      (fun _ ↦ xhat₀) cov₀M covWM covZM
    let mkPol (u₀ : ℝ) := twoStepStage1LQGPolicy AM BM C₀M C₁M QM QTM RM covWM covZM
      (fun _ ↦ xhat₀) cov₀M (fun _ ↦ u₀)
    IsOptimalAdmissiblePolicy AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise (mkPol uplus) ∧
      IsOptimalAdmissiblePolicy AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise (mkPol uminus) := by
  intro AM BM C₀M C₁M QM QTM RM covWM covZM cov₀M K P1 uplus uminus P mkPol
  obtain ⟨hCost, hCov, hα, hκ, hC₀'⟩ :=
    theorem2_scalar_setup hQ hQT hR hcov₀ hcovW hcovZ xhat₀ hC₀
  have hReal := isGaussianLDSBORealization_canonical (fun _ ↦ xhat₀) hCov
  have hmin := scalarTwoStepObj_nonlinear_minimizers hα hκ hC₁ hC₀' hreg
  have h_opt_of_min : ∀ u₀ : ℝ,
      scalarTwoStepObj (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P1) (covZ * cov₀⁻¹)
        C₀ C₁ xhat₀ u₀ =
      scalarTwoStepObj (B ^ 2 * K + R) (B * K * A) (covZ * A ^ 2 * P1) (covZ * cov₀⁻¹)
        C₀ C₁ xhat₀ uplus →
      IsOptimalAdmissiblePolicy AM BM C₀M C₁M QM QTM RM 2 P
        canonicalInitialState canonicalProcessNoise canonicalMeasNoise (mkPol u₀) := by
    intro u₀ hu₀_eq
    refine (isOptimalAdmissiblePolicy_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨isFiniteCostPolicy_two_lqgStage1 AM BM C₀M C₁M QM QTM RM hCov (fun _ ↦ xhat₀) hReal
        (fun _ ↦ u₀), fun μ hFin ↦ ?_⟩
    rw [expectedFiniteHorizonCost_two_lqgStage1_eq AM BM C₀M C₁M hCost hCov (fun _ ↦ xhat₀) hReal
      (fun _ ↦ u₀)]
    have hge := expectedFiniteHorizonCost_two_bellman_ge AM BM C₀M C₁M hCost hCov (fun _ ↦ xhat₀)
      hReal μ hFin
    set v₀ := μ 0 (fun i ↦ i.elim0, fun i ↦ i.elim0) 0
    have hv₀_vec : μ 0 (fun i ↦ i.elim0, fun i ↦ i.elim0) = fun _ ↦ v₀ := by
      ext i; fin_cases i; rfl
    rw [hv₀_vec] at hge
    have hBell_u₀ := bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM (posDef_finOneMat hcovZ)
      (posDef_finOneMat hcov₀) 2 (fun _ ↦ xhat₀) (fun _ ↦ u₀)
    have hBell_v₀ := bellmanTwoStepObj_eq_add AM BM C₀M C₁M hCost covWM (posDef_finOneMat hcovZ)
      (posDef_finOneMat hcov₀) 2 (fun _ ↦ xhat₀) (fun _ ↦ v₀)
    have hRed_u₀ := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj A B C₀ C₁ Q Q_T R covZ cov₀
      hcovZ hcov₀ 2 xhat₀ u₀
    have hRed_v₀ := bellmanTwoStepObj_finOne_eq_scalarTwoStepObj A B C₀ C₁ Q Q_T R covZ cov₀
      hcovZ hcov₀ 2 xhat₀ v₀
    have hle_v₀ := hmin.2.1 v₀
    simp only [Nat.reduceSub] at hRed_u₀ hRed_v₀
    dsimp only [K, P1, uplus] at hu₀_eq hle_v₀ hBell_u₀ hBell_v₀ hRed_u₀ hRed_v₀
    linarith
  exact ⟨h_opt_of_min uplus rfl, h_opt_of_min uminus ((hmin.2.2 uminus).mpr (Or.inr rfl))⟩

end ClosedLoopMainTheorems

end Papers.arxiv_2504_11555
