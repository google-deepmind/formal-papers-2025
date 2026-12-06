module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijun Ye, Chen-Song Zhang, Wansheng Wang,
   "Recurrent Neural Operators: Stable Long-Term PDE Prediction", arXiv:2505.20721 (v1),
   https://arxiv.org/abs/2505.20721v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2505_20721.Architecture

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal

/-!
# Boundedness of Multigrid Neural Operators and Universal Approximation

This module formalizes Proposition 1 and Lemma 1 from Appendix B of `arXiv:2505.20721v1`:

1. **Boundedness and Lipschitz continuity of Multigrid Neural Operators
   (`residualCorrection_bounded`, `multigridHierarchy_vCycle_bounded`,
   `deepNeuralOperator_lipschitz`, `mgno_bounded`)**:
   proves that residual correction iterations $\mathcal{I}_\kappa^{(a)}$, restriction operators
   $\mathcal{R}_a^b$, prolongation operators $\mathcal{P}_b^a$, and multi-level V-cycle operators
   $\mathcal{K}^l$ are bounded linear operators, and that composing $L + 1$ hidden layers with
   Lipschitz activations and affine biases yields a bounded, Lipschitz-continuous Multigrid Neural
   Operator $\mathcal{G}_\theta$ (Proposition 1).
2. **Universal approximation properties (`PeriodicSobolevNeuralOperator`,
   `exists_neuralOperator_approx_compact`, `exists_mgno_grid_approx_compact`)**:
   - constructs finite-band Fourier-encoded sigmoid neural operators on periodic Sobolev spaces
     $H^s_{\mathrm{per}}([0, 1]^2) \to H^r_{\mathrm{per}}([0, 1]^2)$
     (`UnitAddTorus.PeriodicSobolev 2 1`) and proves that every continuous operator
     $\mathcal{O}^* : H^s_{\mathrm{per}}([0, 1]^2) \to H^r_{\mathrm{per}}([0, 1]^2)$ can be
     uniformly approximated within $\epsilon > 0$ on any compact set
     $\mathcal{C} \subset H^s_{\mathrm{per}}([0, 1]^2)$ (`exists_neuralOperator_approx_compact`);
   - proves universal approximation on compact subsets of discretized 2D periodic grids
     `Fin (2 * h) × Fin (2 * w) → ℝ` (`0 < h`, `0 < w`) directly for the MgNO V-cycle
     architecture `mkMultigridNeuralOperator` with 2-level convolutional `MultigridHierarchy`
     V-cycles `gridConvVCycle` (`conv2DGridCLM`, `stridedRestrict2DCLM`, `transposedProlong2DCLM`
     on coarse grid `Fin h × Fin w → ℝ`), constant first-layer bias, `affineBias`, and pointwise
     `Real.sigmoid` activation (`exists_mgno_grid_approx_compact`).

## Main declarations

- `Papers.arxiv_2505_20721.residualCorrectionStep_norm_sub_le`,
  `Papers.arxiv_2505_20721.residualCorrection_bounded`,
  `Papers.arxiv_2505_20721.mgnoRestrict_norm_le`,
  `Papers.arxiv_2505_20721.mgnoProlong_norm_le`,
  `Papers.arxiv_2505_20721.multigridHierarchy_vCycle_bounded`,
  `Papers.arxiv_2505_20721.deepNeuralOperator_lipschitz`,
  `Papers.arxiv_2505_20721.mgno_bounded`,
  `Papers.arxiv_2505_20721.MultigridHierarchy.toContinuousLinearMap`,
  `Papers.arxiv_2505_20721.channelVCycleCLM`,
  `Papers.arxiv_2505_20721.mkMultigridNeuralOperator`,
  `Papers.arxiv_2505_20721.mgno_vCycle_bounded`,
  `Papers.arxiv_2505_20721.concreteGridVcycleHierarchy`,
  `Papers.arxiv_2505_20721.gridConvVCycle`.
- `Papers.arxiv_2505_20721.PeriodicSobolevNeuralOperator`,
  `Papers.arxiv_2505_20721.PeriodicSobolevNeuralOperator.eval`,
  `Papers.arxiv_2505_20721.PeriodicSobolevNeuralOperator.eval_def`,
  `Papers.arxiv_2505_20721.PeriodicSobolevNeuralOperator.continuous_eval`,
  `Papers.arxiv_2505_20721.exists_neuralOperator_approx_compact`,
  `Papers.arxiv_2505_20721.exists_mgno_grid_approx_compact`.

## Source correspondence

From `RNO.tex` (`arXiv:2505.20721v1`):

- Appendix B, Proposition 1 (`RNO.tex:464-466`): `residualCorrectionStep_norm_sub_le`,
  `residualCorrection_bounded`, `mgnoRestrict_norm_le`, `mgnoProlong_norm_le`,
  `multigridHierarchy_vCycle_bounded`, `deepNeuralOperator_lipschitz`, `mgno_bounded`,
  `mgno_vCycle_bounded`.
- Appendix B, Lemma 1 (`RNO.tex:468-476`): `PeriodicSobolevNeuralOperator`,
  `PeriodicSobolevNeuralOperator.eval`, `exists_neuralOperator_approx_compact`, and
  `exists_mgno_grid_approx_compact`.

## Formalization Notes

- **Appendix B Lemma 1 domain specialization and architecture (`RNO.tex:468-476`)**:
  `RNO.tex` states Lemma 1 for continuous operators $\mathcal{O}^* : H^s(\Omega) \to H^r(\Omega)$
  citing Theorem 3.1 of He et al. (2024) for MgNO. In `exists_neuralOperator_approx_compact`, the
  domain and codomain are specialized to the 2D periodic Sobolev spaces
  `PeriodicSobolev 2 1 s → PeriodicSobolev 2 1 r` on $\Omega = [0, 1]^2$ with integer orders
  `s, r : ℕ` (matching the 2D periodic benchmark PDE domain of Appendix C), and the approximating
  operator is realized as a finite-band Fourier encoder–sigmoid MLP–decoder
  (`PeriodicSobolevNeuralOperator`) rather than `mkMultigridNeuralOperator` (whose single-space
  `V → V` V-cycle structure does not change Sobolev regularity `s → r` and whose pointwise
  sigmoid activation on $H^r_{\mathrm{per}}$ for `r ≥ 1` requires higher-order Sobolev
  Nemytskii composition theorems). To establish universal approximation directly for the genuine
  MgNO V-cycle architecture, the companion theorem `exists_mgno_grid_approx_compact` proves
  compact-set universal approximation for `mkMultigridNeuralOperator` with 2-level convolutional
  `MultigridHierarchy` V-cycles `gridConvVCycle` on 2D periodic grids
  `Fin (2 * h) × Fin (2 * w) → ℝ` (coarse grid `Fin h × Fin w → ℝ`, `conv2DGridCLM`,
  `stridedRestrict2DCLM`, `transposedProlong2DCLM`), constant first-layer bias `b0`, `affineBias`,
  and pointwise `Real.sigmoid`.
-/

public section

namespace Papers.arxiv_2505_20721

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set UnitAddTorus

/-! ### 1. Boundedness of Multigrid V-Cycles and Multigrid Neural Operators (Proposition 1) -/

section MgNOBoundedness

/-- Difference bound for a single residual-correction smoothing step
`residualCorrectionStep A B f u = u + B (f - A u)` with continuous linear operators `A, B`. -/
lemma residualCorrectionStep_norm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →L[ℝ] V) (f₁ f₂ u₁ u₂ : V) :
    ‖residualCorrectionStep A B f₁ u₁ - residualCorrectionStep A B f₂ u₂‖ ≤
      (1 + ‖B‖ * ‖A‖) * ‖u₁ - u₂‖ + ‖B‖ * ‖f₁ - f₂‖ := by
  have hdecomp :
      residualCorrectionStep A B f₁ u₁ - residualCorrectionStep A B f₂ u₂ =
        (u₁ - u₂) + B (f₁ - f₂) - B (A (u₁ - u₂)) := by
    simp only [residualCorrectionStep_apply, map_sub]
    abel
  calc ‖residualCorrectionStep A B f₁ u₁ - residualCorrectionStep A B f₂ u₂‖
      = ‖(u₁ - u₂) + B (f₁ - f₂) - B (A (u₁ - u₂))‖ := by rw [hdecomp]
    _ ≤ ‖(u₁ - u₂) + B (f₁ - f₂)‖ + ‖B (A (u₁ - u₂))‖ := norm_sub_le _ _
    _ ≤ (‖u₁ - u₂‖ + ‖B (f₁ - f₂)‖) + ‖B‖ * ‖A (u₁ - u₂)‖ :=
        add_le_add (norm_add_le _ _) (B.le_opNorm _)
    _ ≤ (‖u₁ - u₂‖ + ‖B‖ * ‖f₁ - f₂‖) + ‖B‖ * (‖A‖ * ‖u₁ - u₂‖) := by
        refine add_le_add (add_le_add le_rfl (B.le_opNorm _)) ?_
        exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg B)
    _ = (1 + ‖B‖ * ‖A‖) * ‖u₁ - u₂‖ + ‖B‖ * ‖f₁ - f₂‖ := by ring

/-- Multi-step residual correction `residualCorrection` with continuous linear operators
`As, Bs` is jointly Lipschitz in `(u, f)` and vanishes at `(0, 0)`. -/
theorem residualCorrection_bounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (As Bs : List (V →L[ℝ] V)),
      ∃ (C_u C_f : ℝ), 0 ≤ C_u ∧ 0 ≤ C_f ∧
        (∀ f₁ f₂ u₁ u₂,
          ‖residualCorrection (As.map fun T ↦ (T : V → V))
              (Bs.map fun T ↦ (T : V → V)) f₁ u₁ -
            residualCorrection (As.map fun T ↦ (T : V → V))
              (Bs.map fun T ↦ (T : V → V)) f₂ u₂‖ ≤
            C_u * ‖u₁ - u₂‖ + C_f * ‖f₁ - f₂‖) ∧
        residualCorrection (As.map fun T ↦ (T : V → V))
          (Bs.map fun T ↦ (T : V → V)) 0 0 = 0
  | [], _ => ⟨1, 0, zero_le_one, le_rfl, fun _ _ u₁ u₂ ↦ by simp, by simp⟩
  | _ :: _, [] => ⟨1, 0, zero_le_one, le_rfl, fun _ _ u₁ u₂ ↦ by simp, by simp⟩
  | A :: As, B :: Bs => by
    obtain ⟨C_u', C_f', hCu', hCf', hrec, hzero⟩ := residualCorrection_bounded As Bs
    let α : ℝ := 1 + ‖B‖ * ‖A‖
    let β : ℝ := ‖B‖
    refine ⟨C_u' * α, C_u' * β + C_f', by positivity, by positivity, fun f₁ f₂ u₁ u₂ ↦ ?_, ?_⟩
    · change ‖residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
          ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) f₁ u₁ -
        residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
          ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) f₂ u₂‖ ≤
          C_u' * α * ‖u₁ - u₂‖ + (C_u' * β + C_f') * ‖f₁ - f₂‖
      rw [residualCorrection_cons, residualCorrection_cons]
      have h1 := hrec f₁ f₂ (residualCorrectionStep A B f₁ u₁) (residualCorrectionStep A B f₂ u₂)
      have h2 := residualCorrectionStep_norm_sub_le A B f₁ f₂ u₁ u₂
      have h3 : C_u' * ‖residualCorrectionStep A B f₁ u₁ - residualCorrectionStep A B f₂ u₂‖ ≤
          C_u' * (α * ‖u₁ - u₂‖ + β * ‖f₁ - f₂‖) :=
        mul_le_mul_of_nonneg_left h2 hCu'
      linarith [show C_u' * (α * ‖u₁ - u₂‖ + β * ‖f₁ - f₂‖) + C_f' * ‖f₁ - f₂‖ =
        C_u' * α * ‖u₁ - u₂‖ + (C_u' * β + C_f') * ‖f₁ - f₂‖ by ring]
    · change residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
          ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) 0 0 = 0
      simp only [residualCorrection_cons, residualCorrectionStep_apply, map_zero, sub_self,
        add_zero, hzero]

/-- Norm bound for the multigrid restriction operator
$\mathcal{R}_a^b(f^{(a)}, u^{(a)}) = (\mathcal{R}(f^{(a)} - \mathcal{A} u^{(a)}), 0)$. -/
theorem mgnoRestrict_norm_le {V_fine V_coarse : Type*}
    [NormedAddCommGroup V_fine] [NormedSpace ℝ V_fine]
    [NormedAddCommGroup V_coarse] [NormedSpace ℝ V_coarse]
    (A : V_fine →L[ℝ] V_fine) (R : V_fine →L[ℝ] V_coarse) (f u : V_fine) :
    ‖(mgnoRestrict A R f u).1‖ ≤ ‖R‖ * (‖f‖ + ‖A‖ * ‖u‖) := by
  rw [mgnoRestrict_fst]
  calc ‖R (f - A u)‖
      ≤ ‖R‖ * ‖f - A u‖ := R.le_opNorm _
    _ ≤ ‖R‖ * (‖f‖ + ‖A u‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg R)
    _ ≤ ‖R‖ * (‖f‖ + ‖A‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (A.le_opNorm u)) (norm_nonneg R)

/-- Norm bound for the multigrid prolongation operator
$\mathcal{P}_b^a((f^{(a)}, u^{(a)}), u^{(b)}) = (f^{(a)}, u^{(a)} + \mathcal{P} u^{(b)})$. -/
theorem mgnoProlong_norm_le {V_fine V_coarse : Type*}
    [NormedAddCommGroup V_fine] [NormedSpace ℝ V_fine]
    [NormedAddCommGroup V_coarse] [NormedSpace ℝ V_coarse]
    (P : V_coarse →L[ℝ] V_fine) (f_fine u_fine : V_fine) (u_coarse : V_coarse) :
    ‖(mgnoProlong P f_fine u_fine u_coarse).2‖ ≤ ‖u_fine‖ + ‖P‖ * ‖u_coarse‖ := by
  rw [mgnoProlong_snd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (P.le_opNorm u_coarse))

/-- Every `J`-level multigrid V-cycle operator `H.vCycleEval : V → V` is globally Lipschitz and
linearly bounded (`‖H.vCycleEval g‖ ≤ C_V * ‖g‖`). -/
theorem multigridHierarchy_vCycle_bounded :
    ∀ {J : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (H : MultigridHierarchy V J),
      ∃ C_V : ℝ, 0 ≤ C_V ∧
        (∀ g₁ g₂ : V, ‖H.vCycleEval g₁ - H.vCycleEval g₂‖ ≤ C_V * ‖g₁ - g₂‖) ∧
        (∀ g : V, ‖H.vCycleEval g‖ ≤ C_V * ‖g‖)
  | 0, V, _, _, MultigridHierarchy.coarsest level => by
    obtain ⟨_, C_f, _, hCf, hrec, hzero⟩ := residualCorrection_bounded level.preA level.preB
    refine ⟨C_f, hCf, fun g₁ g₂ ↦ ?_, fun g ↦ ?_⟩
    · rw [MultigridHierarchy.vCycleEval_coarsest, MultigridHierarchy.vCycleEval_coarsest]
      simpa using hrec g₁ g₂ 0 0
    · rw [MultigridHierarchy.vCycleEval_coarsest]
      have h1 := hrec g 0 0 0
      rw [hzero] at h1
      simpa using h1
  | J + 1, V_fine, _, _,
      MultigridHierarchy.refine fine restrictA restrictR prolongP coarse => by
    obtain ⟨_, C_pre, _, hCpre, hpre, hpre0⟩ := residualCorrection_bounded fine.preA fine.preB
    obtain ⟨C_u_post, C_f_post, hCu_post, hCf_post, hpost, hpost0⟩ :=
      residualCorrection_bounded fine.postA fine.postB
    obtain ⟨C_coarse, hC_coarse, hcoarse_lip, hcoarse0⟩ := multigridHierarchy_vCycle_bounded coarse
    let C_f_coarse : ℝ := ‖restrictR‖ * (1 + ‖restrictA‖ * C_pre)
    let C_prolong : ℝ := C_pre + ‖prolongP‖ * (C_coarse * C_f_coarse)
    let C_V : ℝ := C_u_post * C_prolong + C_f_post
    have hlip : ∀ g₁ g₂ : V_fine,
        ‖(MultigridHierarchy.refine fine restrictA restrictR prolongP coarse).vCycleEval g₁ -
          (MultigridHierarchy.refine fine restrictA restrictR prolongP coarse).vCycleEval g₂‖ ≤
            C_V * ‖g₁ - g₂‖ := by
      intro g₁ g₂
      rw [MultigridHierarchy.vCycleEval_refine, MultigridHierarchy.vCycleEval_refine]
      set u_pre₁ := residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
        (fine.preB.map fun T ↦ (T : V_fine → V_fine)) g₁ 0
      set u_pre₂ := residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
        (fine.preB.map fun T ↦ (T : V_fine → V_fine)) g₂ 0
      have h_upre : ‖u_pre₁ - u_pre₂‖ ≤ C_pre * ‖g₁ - g₂‖ := by
        simpa [u_pre₁, u_pre₂] using hpre g₁ g₂ 0 0
      set f_c₁ := (mgnoRestrict restrictA restrictR g₁ u_pre₁).1
      set f_c₂ := (mgnoRestrict restrictA restrictR g₂ u_pre₂).1
      have h_fc : ‖f_c₁ - f_c₂‖ ≤ C_f_coarse * ‖g₁ - g₂‖ := by
        have h_fc_eq : f_c₁ - f_c₂ =
            (mgnoRestrict restrictA restrictR (g₁ - g₂) (u_pre₁ - u_pre₂)).1 := by
          simp only [f_c₁, f_c₂, mgnoRestrict_fst, map_sub]; abel_nf
        rw [h_fc_eq]
        have hr := mgnoRestrict_norm_le restrictA restrictR (g₁ - g₂) (u_pre₁ - u_pre₂)
        have hmul : ‖restrictR‖ * (‖g₁ - g₂‖ + ‖restrictA‖ * ‖u_pre₁ - u_pre₂‖) ≤
            ‖restrictR‖ * (‖g₁ - g₂‖ + ‖restrictA‖ * (C_pre * ‖g₁ - g₂‖)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left h_upre (norm_nonneg restrictA)))
            (norm_nonneg restrictR)
        linarith [show ‖restrictR‖ * (‖g₁ - g₂‖ + ‖restrictA‖ * (C_pre * ‖g₁ - g₂‖)) =
          C_f_coarse * ‖g₁ - g₂‖ by dsimp [C_f_coarse]; ring]
      set u_c₁ := coarse.vCycleEval f_c₁
      set u_c₂ := coarse.vCycleEval f_c₂
      have h_uc : ‖u_c₁ - u_c₂‖ ≤ C_coarse * C_f_coarse * ‖g₁ - g₂‖ :=
        (hcoarse_lip f_c₁ f_c₂).trans
          ((mul_le_mul_of_nonneg_left h_fc hC_coarse).trans_eq (by ring))
      set u_p₁ := (mgnoProlong prolongP g₁ u_pre₁ u_c₁).2
      set u_p₂ := (mgnoProlong prolongP g₂ u_pre₂ u_c₂).2
      have h_up : ‖u_p₁ - u_p₂‖ ≤ C_prolong * ‖g₁ - g₂‖ := by
        have h_up_eq : u_p₁ - u_p₂ =
            (mgnoProlong prolongP (g₁ - g₂) (u_pre₁ - u_pre₂) (u_c₁ - u_c₂)).2 := by
          simp only [u_p₁, u_p₂, mgnoProlong_snd, map_sub]; abel
        rw [h_up_eq]
        have hp := mgnoProlong_norm_le prolongP (g₁ - g₂) (u_pre₁ - u_pre₂) (u_c₁ - u_c₂)
        have hmul : ‖u_pre₁ - u_pre₂‖ + ‖prolongP‖ * ‖u_c₁ - u_c₂‖ ≤
            C_pre * ‖g₁ - g₂‖ + ‖prolongP‖ * (C_coarse * C_f_coarse * ‖g₁ - g₂‖) :=
          add_le_add h_upre (mul_le_mul_of_nonneg_left h_uc (norm_nonneg prolongP))
        linarith [show C_pre * ‖g₁ - g₂‖ + ‖prolongP‖ * (C_coarse * C_f_coarse * ‖g₁ - g₂‖) =
          C_prolong * ‖g₁ - g₂‖ by dsimp [C_prolong]; ring]
      have hfinal := hpost g₁ g₂ u_p₁ u_p₂
      have hmul2 : C_u_post * ‖u_p₁ - u_p₂‖ ≤ C_u_post * (C_prolong * ‖g₁ - g₂‖) :=
        mul_le_mul_of_nonneg_left h_up hCu_post
      change ‖residualCorrection (fine.postA.map fun T ↦ (T : V_fine → V_fine))
          (fine.postB.map fun T ↦ (T : V_fine → V_fine)) g₁ u_p₁ -
        residualCorrection (fine.postA.map fun T ↦ (T : V_fine → V_fine))
          (fine.postB.map fun T ↦ (T : V_fine → V_fine)) g₂ u_p₂‖ ≤ C_V * ‖g₁ - g₂‖
      linarith [show C_u_post * (C_prolong * ‖g₁ - g₂‖) + C_f_post * ‖g₁ - g₂‖ =
        C_V * ‖g₁ - g₂‖ by dsimp [C_V]; ring]
    refine ⟨C_V, by positivity, hlip, fun g ↦ ?_⟩
    have h0 : (MultigridHierarchy.refine fine restrictA restrictR prolongP coarse).vCycleEval 0 =
        0 := by
      rw [MultigridHierarchy.vCycleEval_refine]
      have h_fc0 : (mgnoRestrict restrictA restrictR (0 : V_fine) 0).1 = 0 := by
        simp [mgnoRestrict_fst]
      have h_uc0 : coarse.vCycleEval 0 = 0 := by
        have h_le := hcoarse0 0; rw [norm_zero, mul_zero] at h_le; exact norm_le_zero_iff.mp h_le
      have h_up0 : (mgnoProlong prolongP (0 : V_fine) 0 0).2 = 0 := by simp [mgnoProlong_snd]
      simp only [hpre0, h_fc0, h_uc0, h_up0, hpost0]
    simpa [h0] using hlip g 0

/-- **Proposition 1 (Boundedness and Lipschitz Continuity of Deep / Multigrid Neural Operators)**:
if the activation $\sigma : U \to U$ is $L_\sigma$-Lipschitz and the bias maps $b^l$ are Lipschitz
(e.g., via `affineBias`), then $\mathcal{G}_\theta$ is globally Lipschitz and bounded
(`‖G.eval f‖ ≤ C_G * ‖f‖ + ‖G.eval 0‖`). -/
theorem deepNeuralOperator_lipschitz {F U : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L n : ℕ} (G : DeepNeuralOperator F U L n)
    {L_act L_b0 : ℝ} (hLact : 0 ≤ L_act) (hLb0 : 0 ≤ L_b0)
    (hact : ∀ x y : U, ‖G.activation x - G.activation y‖ ≤ L_act * ‖x - y‖)
    (hb0 : ∀ f₁ f₂ : F, ‖G.firstBias f₁ - G.firstBias f₂‖ ≤ L_b0 * ‖f₁ - f₂‖)
    (hbl : ∀ l : Fin L, ∃ L_bl : ℝ, 0 ≤ L_bl ∧
      ∀ g₁ g₂ : Fin n → U, ‖G.hiddenBias l g₁ - G.hiddenBias l g₂‖ ≤ L_bl * ‖g₁ - g₂‖) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ f₁ f₂ : F, ‖G.eval f₁ - G.eval f₂‖ ≤ C_G * ‖f₁ - f₂‖ := by
  have hchan : ∀ v₁ v₂ : Fin n → U, ‖G.channelAct v₁ - G.channelAct v₂‖ ≤ L_act * ‖v₁ - v₂‖ := by
    intro v₁ v₂; rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLact (norm_nonneg _))]
    intro i
    rw [Pi.sub_apply, DeepNeuralOperator.channelAct_apply, DeepNeuralOperator.channelAct_apply]
    exact (hact (v₁ i) (v₂ i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v₁ - v₂) i) hLact)
  have hstate : ∀ (k : ℕ) (hk : k ≤ L),
      ∃ C_k : ℝ, 0 ≤ C_k ∧
        ∀ f₁ f₂ : F, ‖G.hiddenState f₁ k hk - G.hiddenState f₂ k hk‖ ≤ C_k * ‖f₁ - f₂‖ := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨L_act * (‖G.firstLinear‖ + L_b0), by positivity, fun f₁ f₂ ↦ ?_⟩
      simp only [DeepNeuralOperator.hiddenState_zero]
      have hlin : ‖(G.firstLinear f₁ + G.firstBias f₁) - (G.firstLinear f₂ + G.firstBias f₂)‖ ≤
          (‖G.firstLinear‖ + L_b0) * ‖f₁ - f₂‖ := by
        rw [show (G.firstLinear f₁ + G.firstBias f₁) - (G.firstLinear f₂ + G.firstBias f₂) =
            G.firstLinear (f₁ - f₂) + (G.firstBias f₁ - G.firstBias f₂) by rw [map_sub]; abel]
        calc ‖G.firstLinear (f₁ - f₂) + (G.firstBias f₁ - G.firstBias f₂)‖
            ≤ ‖G.firstLinear (f₁ - f₂)‖ + ‖G.firstBias f₁ - G.firstBias f₂‖ := norm_add_le _ _
          _ ≤ ‖G.firstLinear‖ * ‖f₁ - f₂‖ + L_b0 * ‖f₁ - f₂‖ :=
              add_le_add (G.firstLinear.le_opNorm _) (hb0 f₁ f₂)
          _ = (‖G.firstLinear‖ + L_b0) * ‖f₁ - f₂‖ := by ring
      calc ‖G.channelAct (G.firstLinear f₁ + G.firstBias f₁) -
              G.channelAct (G.firstLinear f₂ + G.firstBias f₂)‖
          ≤ L_act * ‖(G.firstLinear f₁ + G.firstBias f₁) -
              (G.firstLinear f₂ + G.firstBias f₂)‖ := hchan _ _
        _ ≤ L_act * ((‖G.firstLinear‖ + L_b0) * ‖f₁ - f₂‖) := mul_le_mul_of_nonneg_left hlin hLact
        _ = L_act * (‖G.firstLinear‖ + L_b0) * ‖f₁ - f₂‖ := by ring
    | succ k ih =>
      intro hk; obtain ⟨C_k, hCk, hprev⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
      obtain ⟨L_bl, hLbl, hb_idx⟩ := hbl idx
      refine ⟨L_act * (‖G.hiddenLinear idx‖ + L_bl) * C_k, by positivity, fun f₁ f₂ ↦ ?_⟩
      simp only [DeepNeuralOperator.hiddenState_succ]
      set p₁ := G.hiddenState f₁ k (Nat.le_of_succ_le hk)
      set p₂ := G.hiddenState f₂ k (Nat.le_of_succ_le hk)
      have hlin : ‖(G.hiddenLinear idx p₁ + G.hiddenBias idx p₁) -
            (G.hiddenLinear idx p₂ + G.hiddenBias idx p₂)‖ ≤
          (‖G.hiddenLinear idx‖ + L_bl) * ‖p₁ - p₂‖ := by
        rw [show (G.hiddenLinear idx p₁ + G.hiddenBias idx p₁) -
              (G.hiddenLinear idx p₂ + G.hiddenBias idx p₂) =
            G.hiddenLinear idx (p₁ - p₂) + (G.hiddenBias idx p₁ - G.hiddenBias idx p₂) by
          rw [map_sub]; abel]
        calc ‖G.hiddenLinear idx (p₁ - p₂) + (G.hiddenBias idx p₁ - G.hiddenBias idx p₂)‖
            ≤ ‖G.hiddenLinear idx (p₁ - p₂)‖ + ‖G.hiddenBias idx p₁ - G.hiddenBias idx p₂‖ :=
              norm_add_le _ _
          _ ≤ ‖G.hiddenLinear idx‖ * ‖p₁ - p₂‖ + L_bl * ‖p₁ - p₂‖ :=
              add_le_add ((G.hiddenLinear idx).le_opNorm _) (hb_idx p₁ p₂)
          _ = (‖G.hiddenLinear idx‖ + L_bl) * ‖p₁ - p₂‖ := by ring
      calc ‖G.channelAct (G.hiddenLinear idx p₁ + G.hiddenBias idx p₁) -
              G.channelAct (G.hiddenLinear idx p₂ + G.hiddenBias idx p₂)‖
          ≤ L_act * ‖(G.hiddenLinear idx p₁ + G.hiddenBias idx p₁) -
              (G.hiddenLinear idx p₂ + G.hiddenBias idx p₂)‖ := hchan _ _
        _ ≤ L_act * ((‖G.hiddenLinear idx‖ + L_bl) * ‖p₁ - p₂‖) :=
            mul_le_mul_of_nonneg_left hlin hLact
        _ ≤ L_act * ((‖G.hiddenLinear idx‖ + L_bl) * (C_k * ‖f₁ - f₂‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hprev f₁ f₂) (by positivity)) hLact
        _ = L_act * (‖G.hiddenLinear idx‖ + L_bl) * C_k * ‖f₁ - f₂‖ := by ring
  obtain ⟨C_L, hCL, hL⟩ := hstate L le_rfl
  refine ⟨‖G.readout‖ * C_L, by positivity, fun f₁ f₂ ↦ ?_⟩
  simp only [DeepNeuralOperator.eval_def, ← map_sub]
  calc ‖G.readout (G.hiddenState f₁ L le_rfl - G.hiddenState f₂ L le_rfl)‖
      ≤ ‖G.readout‖ * ‖G.hiddenState f₁ L le_rfl - G.hiddenState f₂ L le_rfl‖ :=
        G.readout.le_opNorm _
    _ ≤ ‖G.readout‖ * (C_L * ‖f₁ - f₂‖) :=
        mul_le_mul_of_nonneg_left (hL f₁ f₂) (norm_nonneg G.readout)
    _ = ‖G.readout‖ * C_L * ‖f₁ - f₂‖ := by ring

/-- **Proposition 1 (Boundedness Corollary)**: any Lipschitz `DeepNeuralOperator` satisfies the
affine operator growth bound `‖G.eval f‖ ≤ C_G * ‖f‖ + ‖G.eval 0‖`. -/
theorem mgno_bounded {F U : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L n : ℕ} (G : DeepNeuralOperator F U L n)
    {L_act L_b0 : ℝ} (hLact : 0 ≤ L_act) (hLb0 : 0 ≤ L_b0)
    (hact : ∀ x y : U, ‖G.activation x - G.activation y‖ ≤ L_act * ‖x - y‖)
    (hb0 : ∀ f₁ f₂ : F, ‖G.firstBias f₁ - G.firstBias f₂‖ ≤ L_b0 * ‖f₁ - f₂‖)
    (hbl : ∀ l : Fin L, ∃ L_bl : ℝ, 0 ≤ L_bl ∧
      ∀ g₁ g₂ : Fin n → U, ‖G.hiddenBias l g₁ - G.hiddenBias l g₂‖ ≤ L_bl * ‖g₁ - g₂‖) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ f : F, ‖G.eval f‖ ≤ C_G * ‖f‖ + ‖G.eval 0‖ := by
  obtain ⟨C_G, hCG, hlip⟩ := deepNeuralOperator_lipschitz G hLact hLb0 hact hb0 hbl
  refine ⟨C_G, hCG, fun f ↦ ?_⟩
  have h1 : ‖G.eval f‖ ≤ ‖G.eval 0‖ + ‖G.eval f - G.eval 0‖ := norm_le_insert' _ _
  have h2 : ‖G.eval f - G.eval 0‖ ≤ C_G * ‖f‖ := by simpa using hlip f 0
  linarith

/-- Bundle a `J`-level multigrid V-cycle hierarchy `H : MultigridHierarchy V J` as a continuous
`ℝ`-linear operator `V →L[ℝ] V`. -/
noncomputable def MultigridHierarchy.toContinuousLinearMap {J : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (H : MultigridHierarchy V J) : V →L[ℝ] V :=
  let lin : V →ₗ[ℝ] V :=
    { toFun := H.vCycleEval
      map_add' := H.vCycleEval_add
      map_smul' := H.vCycleEval_smul }
  let C_V := Classical.choose (multigridHierarchy_vCycle_bounded H)
  lin.mkContinuous C_V (Classical.choose_spec (multigridHierarchy_vCycle_bounded H)).2.2

@[simp]
lemma MultigridHierarchy.toContinuousLinearMap_apply {J : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (H : MultigridHierarchy V J) (g : V) :
    H.toContinuousLinearMap g = H.vCycleEval g := by rfl

/-- Multi-channel multigrid V-cycle linear operator `(Fin n → V) →L[ℝ] (Fin n → V)` formed by
channelwise V-cycle hierarchies `H i j : MultigridHierarchy V J`. -/
noncomputable def channelVCycleCLM {J n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Fin n → Fin n → MultigridHierarchy V J) :
    (Fin n → V) →L[ℝ] (Fin n → V) :=
  let lin : (Fin n → V) →ₗ[ℝ] (Fin n → V) :=
    { toFun := fun g i ↦ ∑ j : Fin n, (H i j).toContinuousLinearMap (g j)
      map_add' := fun g₁ g₂ ↦ by
        ext i; simp [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        ext i; simp [Pi.smul_apply, map_smul, Finset.smul_sum] }
  let C_tot : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖
  lin.mkContinuous C_tot fun g ↦ by
    have hC0 : 0 ≤ C_tot :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg g))]
    intro i
    change ‖∑ j : Fin n, (H i j).toContinuousLinearMap (g j)‖ ≤ C_tot * ‖g‖
    have hrow : ∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖ ≤ C_tot :=
      Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, ‖(H r j).toContinuousLinearMap‖)
        (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    calc ‖∑ j : Fin n, (H i j).toContinuousLinearMap (g j)‖
        ≤ ∑ j : Fin n, ‖(H i j).toContinuousLinearMap (g j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖ * ‖g j‖ :=
          Finset.sum_le_sum fun j _ ↦ (H i j).toContinuousLinearMap.le_opNorm (g j)
      _ ≤ ∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖ * ‖g‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm g j) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖) * ‖g‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C_tot * ‖g‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg g)

@[simp]
lemma channelVCycleCLM_apply {J n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Fin n → Fin n → MultigridHierarchy V J) (g : Fin n → V) (i : Fin n) :
    channelVCycleCLM H g i = ∑ j : Fin n, (H i j).vCycleEval (g j) := by rfl

/-- Construct an `(L + 1)`-layer Multigrid Neural Operator (`DeepNeuralOperator V V L n`) from
first-layer and hidden-layer V-cycle hierarchies, affine bias parameters `(α, β)`, activation
`σ`, and readout `Q`. -/
@[expose]
noncomputable def mkMultigridNeuralOperator {J L n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (liftLinear : V →L[ℝ] (Fin n → V))
    (vcycles : Fin L → Fin n → Fin n → MultigridHierarchy V J)
    (firstBias : V → (Fin n → V))
    (alpha : Fin L → Matrix (Fin n) (Fin n) ℝ)
    (beta : Fin L → (Fin n → V))
    (act : V → V)
    (readout : (Fin n → V) →L[ℝ] V) : DeepNeuralOperator V V L n where
  firstLinear := liftLinear
  hiddenLinear l := channelVCycleCLM (vcycles l)
  firstBias := firstBias
  hiddenBias l := affineBias (alpha l) (beta l)
  activation := act
  readout := readout

/-- **Proposition 1 (Direct MgNO V-Cycle Specialization)**: a Multigrid Neural Operator assembled
from V-cycle hierarchies `vcycles`, `affineBias` layers, and a Lipschitz activation `act` is
globally Lipschitz and bounded (`‖G.eval f‖ ≤ C_G * ‖f‖ + ‖G.eval 0‖`). -/
theorem mgno_vCycle_bounded {J L n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (liftLinear : V →L[ℝ] (Fin n → V))
    (vcycles : Fin L → Fin n → Fin n → MultigridHierarchy V J)
    (firstBias : V → (Fin n → V))
    (alpha : Fin L → Matrix (Fin n) (Fin n) ℝ)
    (beta : Fin L → (Fin n → V))
    (act : V → V)
    (readout : (Fin n → V) →L[ℝ] V)
    {L_act L_b0 M_α : ℝ} (hLact : 0 ≤ L_act) (hLb0 : 0 ≤ L_b0) (hM0 : 0 ≤ M_α)
    (hact : ∀ x y : V, ‖act x - act y‖ ≤ L_act * ‖x - y‖)
    (hb0 : ∀ f₁ f₂ : V, ‖firstBias f₁ - firstBias f₂‖ ≤ L_b0 * ‖f₁ - f₂‖)
    (hα : ∀ l i j, |alpha l i j| ≤ M_α) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧
      ∀ f : V,
        ‖(mkMultigridNeuralOperator liftLinear vcycles firstBias alpha beta act readout).eval
            f‖ ≤
          C_G * ‖f‖ +
            ‖(mkMultigridNeuralOperator liftLinear vcycles firstBias alpha beta act readout).eval
              0‖ := by
  refine mgno_bounded
    (mkMultigridNeuralOperator liftLinear vcycles firstBias alpha beta act readout)
    hLact hLb0 hact hb0 fun l ↦ ?_
  refine ⟨(n : ℝ) * M_α, by positivity, fun g₁ g₂ ↦ ?_⟩
  exact norm_affineBias_sub_le (alpha l) (beta l) (hα l) g₁ g₂

/-- Concrete 2-level 2D periodic grid V-cycle hierarchy (`Fin 4 × Fin 4 → ℝ` refined to
`Fin 2 × Fin 2 → ℝ`) built from `conv2DGridCLM`, `stridedRestrict2DCLM`, and
`transposedProlong2DCLM`, witnessing non-vacuity of `MultigridHierarchy`. -/
noncomputable def concreteGridVcycleHierarchy
    (K_fine B_fine R_grid P_grid : Fin 4 × Fin 4 → ℝ)
    (K_coarse B_coarse : Fin 2 × Fin 2 → ℝ) :
    MultigridHierarchy (Fin 4 × Fin 4 → ℝ) 1 :=
  MultigridHierarchy.refine
    { preA := [conv2DGridCLM K_fine]
      preB := [conv2DGridCLM B_fine]
      postA := [conv2DGridCLM K_fine]
      postB := [conv2DGridCLM B_fine] }
    (conv2DGridCLM K_fine)
    (stridedRestrict2DCLM (h := 2) (w := 2) R_grid)
    (transposedProlong2DCLM (h := 2) (w := 2) P_grid)
    (MultigridHierarchy.coarsest
      { preA := [conv2DGridCLM K_coarse]
        preB := [conv2DGridCLM B_coarse]
        postA := []
        postB := [] })

/-- General 2-level 2D periodic grid V-cycle hierarchy on `Fin (2 * h) × Fin (2 * w) → ℝ`
refined to coarse grid `Fin h × Fin w → ℝ`, parameterized by fine-grid convolution kernels
`K_fine, B_fine`, strided restriction kernel `R_grid`, transposed prolongation kernel `P_grid`,
and coarse-grid convolution kernels `K_coarse, B_coarse`. -/
noncomputable def gridConvVCycle (h w : ℕ)
    (K_fine B_fine R_grid P_grid : Fin (2 * h) × Fin (2 * w) → ℝ)
    (K_coarse B_coarse : Fin h × Fin w → ℝ) :
    MultigridHierarchy (Fin (2 * h) × Fin (2 * w) → ℝ) 1 :=
  MultigridHierarchy.refine
    { preA := [conv2DGridCLM K_fine]
      preB := [conv2DGridCLM B_fine]
      postA := [conv2DGridCLM K_fine]
      postB := [conv2DGridCLM B_fine] }
    (conv2DGridCLM K_fine)
    (stridedRestrict2DCLM (h := h) (w := w) R_grid)
    (transposedProlong2DCLM (h := h) (w := w) P_grid)
    (MultigridHierarchy.coarsest
      { preA := [conv2DGridCLM K_coarse]
        preB := [conv2DGridCLM B_coarse]
        postA := []
        postB := [] })

/-- Definitional unfolding of `gridConvVCycle` across module boundaries. -/
lemma gridConvVCycle_def (h w : ℕ)
    (K_fine B_fine R_grid P_grid : Fin (2 * h) × Fin (2 * w) → ℝ)
    (K_coarse B_coarse : Fin h × Fin w → ℝ) :
    gridConvVCycle h w K_fine B_fine R_grid P_grid K_coarse B_coarse =
      MultigridHierarchy.refine
        { preA := [conv2DGridCLM K_fine]
          preB := [conv2DGridCLM B_fine]
          postA := [conv2DGridCLM K_fine]
          postB := [conv2DGridCLM B_fine] }
        (conv2DGridCLM K_fine)
        (stridedRestrict2DCLM (h := h) (w := w) R_grid)
        (transposedProlong2DCLM (h := h) (w := w) P_grid)
        (MultigridHierarchy.coarsest
          { preA := [conv2DGridCLM K_coarse]
            preB := [conv2DGridCLM B_coarse]
            postA := []
            postB := [] }) := by rfl

end MgNOBoundedness

/-! ### 2. Universal Approximation on Compact Sets of $H^s_{\mathrm{per}}([0, 1]^2)$ (Lemma 1) -/

section UniversalApproximation

lemma mem_symm2D_iff (S : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

private lemma euclid_norm_le_sum_abs {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    ‖y‖ ≤ ∑ q : ι, |y.ofLp q| := by
  have hsq : ‖y‖ ^ 2 ≤ (∑ q : ι, |y.ofLp q|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (fun q _ ↦ abs_nonneg (y.ofLp q))
  nlinarith [norm_nonneg y, Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ abs_nonneg (y.ofLp q)]

private lemma euclid_abs_ofLp_le_norm {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) (q : ι) :
    |y.ofLp q| ≤ ‖y‖ := by
  have hsq : |y.ofLp q| ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun p : ι ↦ ‖y.ofLp p‖ ^ 2)
      (fun p _ ↦ sq_nonneg _) (Finset.mem_univ q)
    simpa [Real.norm_eq_abs] using hle
  nlinarith [abs_nonneg (y.ofLp q), norm_nonneg y]

/-- Finite-band Fourier encoder mapping $u \in H^s_{\mathrm{per}}([0, 1]^2)$ to its real cosine
and sine Fourier coefficients on the symmetric wavevector closure $T = S \cup (-S)$. -/
noncomputable def periodicFourierEncode (s : ℕ) (S : Finset (Fin 2 → ℤ)) :
    PeriodicSobolev 2 1 s →L[ℝ]
      EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ S ∪ S.image Neg.neg} × Bool) :=
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let T := S ∪ S.image Neg.neg
  let lin : PeriodicSobolev 2 1 s →ₗ[ℝ]
      EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun q : {k : Fin 2 → ℤ // k ∈ T} × Bool ↦
        if q.2 then PeriodicSobolev.sinCoeffCLM q.1.1 u
        else PeriodicSobolev.cosCoeffCLM q.1.1 u
      map_add' := fun u v ↦ by
        ext q; simp only [WithLp.ofLp_add, Pi.add_apply]
        by_cases hq : q.2
        · simp only [hq, ↓reduceIte, map_add]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, map_add]
      map_smul' := fun c u ↦ by
        ext q; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases hq : q.2
        · simp only [hq, ↓reduceIte, map_smul]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, map_smul] }
  let C_enc : ℝ := ∑ q : {k : Fin 2 → ℤ // k ∈ T} × Bool,
    if q.2 then ‖(PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := s) q.1.1)‖
    else ‖(PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := s) q.1.1)‖
  lin.mkContinuous C_enc fun u ↦ by
    refine (euclid_norm_le_sum_abs (lin u)).trans ?_
    have hsum : ∑ q : {k : Fin 2 → ℤ // k ∈ T} × Bool, |(lin u).ofLp q| ≤
        ∑ q : {k : Fin 2 → ℤ // k ∈ T} × Bool,
          (if q.2 then ‖(PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := s) q.1.1)‖
           else ‖(PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := s) q.1.1)‖) * ‖u‖ := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hq : q.2
      · simpa [lin, hq, Real.norm_eq_abs] using
          (PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := s) q.1.1).le_opNorm u
      · simpa [lin, hq, Real.norm_eq_abs] using
          (PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := s) q.1.1).le_opNorm u
    simpa [C_enc, Finset.sum_mul] using hsum

/-- Finite-band Fourier decoder synthesizing a trigonometric polynomial in
$H^r_{\mathrm{per}}([0, 1]^2)$ from cosine/sine coefficients on $T = S \cup (-S)$ via even/odd
symmetrization. -/
noncomputable def periodicFourierDecode (r : ℕ) (S : Finset (Fin 2 → ℤ)) :
    EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ S ∪ S.image Neg.neg} × Bool) →L[ℝ]
      PeriodicSobolev 2 1 r :=
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let T := S ∪ S.image Neg.neg
  let cOf (y : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool)) (k : Fin 2 → ℤ) : ℝ :=
    if hk : k ∈ T then
      (y.ofLp (⟨k, hk⟩, false) + y.ofLp (⟨-k, (mem_symm2D_iff S k).2 hk⟩, false)) / 2
    else 0
  let sOf (y : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool)) (k : Fin 2 → ℤ) : ℝ :=
    if hk : k ∈ T then
      (y.ofLp (⟨k, hk⟩, true) - y.ofLp (⟨-k, (mem_symm2D_iff S k).2 hk⟩, true)) / 2
    else 0
  let toSob (y : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool)) : PeriodicSobolev 2 1 r :=
    PeriodicSobolev.ofRealFourierCoeffs (cOf y) (sOf y)
      (fun k ↦ by
        by_cases hk : k ∈ T
        · have hnk : -k ∈ T := (mem_symm2D_iff S k).2 hk
          simp only [cOf, hk, hnk, ↓reduceDIte, neg_neg]; ring
        · have hnk : -k ∉ T := mt (mem_symm2D_iff S k).1 hk
          simp [cOf, hk, hnk])
      (fun k ↦ by
        by_cases hk : k ∈ T
        · have hnk : -k ∈ T := (mem_symm2D_iff S k).2 hk
          simp only [sOf, hk, hnk, ↓reduceDIte, neg_neg]; ring
        · have hnk : -k ∉ T := mt (mem_symm2D_iff S k).1 hk
          simp [sOf, hk, hnk])
      (summable_of_ne_finset_zero (s := T) fun k hk ↦ by simp [cOf, sOf, hk])
  let lin : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool) →ₗ[ℝ] PeriodicSobolev 2 1 r :=
    { toFun := toSob
      map_add' := fun y₁ y₂ ↦ by
        refine PeriodicSobolev.ext
          (eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) fun k ↦ ?_)
        · rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic zero_lt_one]
          simp only [toSob, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, cOf]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceDIte, WithLp.ofLp_add, Pi.add_apply]; ring
          · simp [hk]
        · rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic zero_lt_one]
          simp only [toSob, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, sOf]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceDIte, WithLp.ofLp_add, Pi.add_apply]; ring
          · simp [hk]
      map_smul' := fun a y ↦ by
        refine PeriodicSobolev.ext
          (eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) fun k ↦ ?_)
        · rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic zero_lt_one, RingHom.id_apply]
          simp only [toSob, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, cOf]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
          · simp [hk]
        · rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic zero_lt_one, RingHom.id_apply]
          simp only [toSob, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, sOf]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
          · simp [hk] }
  let W_max : ℝ := ∑ k ∈ T, (1 + periodicFreqSq 1 k) ^ r
  lin.mkContinuous (Real.sqrt (2 * W_max)) fun y ↦ by
    have hsq : ‖toSob y‖ ^ 2 ≤ 2 * W_max * ‖y‖ ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum (d := 2) (L := 1) (m := r)]
      rw [tsum_eq_sum (s := T) fun k hk ↦ by
        simp [toSob, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, cOf, sOf, hk]]
      calc (1 : ℝ) ^ 2 * ∑ k ∈ T, (1 + periodicFreqSq 1 k) ^ r *
              (torusCosCoeff (toSob y).val k ^ 2 + torusSinCoeff (toSob y).val k ^ 2)
          ≤ (1 : ℝ) ^ 2 * ∑ k ∈ T, (1 + periodicFreqSq 1 k) ^ r * (2 * ‖y‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (sq_nonneg _)
            simp only [toSob, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
              PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, cOf, sOf, hk, ↓reduceDIte]
            set c₁ := y.ofLp (⟨k, hk⟩, false)
            set c₂ := y.ofLp (⟨-k, (mem_symm2D_iff S k).2 hk⟩, false)
            set s₁ := y.ofLp (⟨k, hk⟩, true)
            set s₂ := y.ofLp (⟨-k, (mem_symm2D_iff S k).2 hk⟩, true)
            have hc1 := euclid_abs_ofLp_le_norm y (⟨k, hk⟩, false)
            have hc2 := euclid_abs_ofLp_le_norm y (⟨-k, (mem_symm2D_iff S k).2 hk⟩, false)
            have hs1 := euclid_abs_ofLp_le_norm y (⟨k, hk⟩, true)
            have hs2 := euclid_abs_ofLp_le_norm y (⟨-k, (mem_symm2D_iff S k).2 hk⟩, true)
            have hc_sq : ((c₁ + c₂) / 2) ^ 2 ≤ ‖y‖ ^ 2 := by
              nlinarith [sq_abs c₁, sq_abs c₂, abs_nonneg c₁, abs_nonneg c₂,
                norm_nonneg y, sq_nonneg (c₁ - c₂)]
            have hs_sq : ((s₁ - s₂) / 2) ^ 2 ≤ ‖y‖ ^ 2 := by
              nlinarith [sq_abs s₁, sq_abs s₂, abs_nonneg s₁, abs_nonneg s₂,
                norm_nonneg y, sq_nonneg (s₁ + s₂)]
            have hw_nonneg : 0 ≤ (1 + periodicFreqSq 1 k) ^ r :=
              (one_add_periodicFreqSq_pow_pos 1 r k).le
            nlinarith
        _ = 2 * W_max * ‖y‖ ^ 2 := by rw [← Finset.sum_mul]; dsimp [W_max]; ring
    have hW0 : 0 ≤ 2 * W_max :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ (one_add_periodicFreqSq_pow_pos 1 r k).le)
    have hrhs_sq : (Real.sqrt (2 * W_max) * ‖y‖) ^ 2 = 2 * W_max * ‖y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hW0]
    change ‖toSob y‖ ≤ Real.sqrt (2 * W_max) * ‖y‖
    by_contra! hlt
    have hha := mul_nonneg (Real.sqrt_nonneg (2 * W_max)) (norm_nonneg y)
    have hsq_lt := pow_lt_pow_left₀ hlt hha two_ne_zero
    linarith

/-- Composition `periodicFourierDecode m S (periodicFourierEncode m S u)` equals `freqTrunc S u`. -/
theorem periodicFourierDecode_encode_eq_freqTrunc (m : ℕ) (S : Finset (Fin 2 → ℤ))
    (u : PeriodicSobolev 2 1 m) :
    periodicFourierDecode m S (periodicFourierEncode m S u) = PeriodicSobolev.freqTrunc S u := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [periodicFourierDecode, periodicFourierEncode, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ↓reduceIte,
      PeriodicSobolev.cosCoeffCLM_apply, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusCosCoeff_freqTrunc]
    by_cases hk : k ∈ S ∪ S.image Neg.neg
    · simp only [hk, ↓reduceDIte, ↓reduceIte, torusCosCoeff_neg]
      ring
    · simp [hk]
  · simp only [periodicFourierDecode, periodicFourierEncode, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
      PeriodicSobolev.sinCoeffCLM_apply, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_freqTrunc]
    by_cases hk : k ∈ S ∪ S.image Neg.neg
    · simp only [hk, ↓reduceDIte, ↓reduceIte, torusSinCoeff_neg]
      ring
    · simp [hk]

/-- Finite-band Fourier neural operator mapping $H^s_{\mathrm{per}}([0, 1]^2) \to
H^r_{\mathrm{per}}([0, 1]^2)$ via a finite-mode Fourier encoder, a sigmoid `NeuralNetwork.ANN`
on the spectral coefficients, and a finite-mode Fourier decoder. -/
structure PeriodicSobolevNeuralOperator (s r : ℕ) where
  /-- Input spectral wavevector set $S_{\mathrm{in}} \subset \mathbb{Z}^2$. -/
  inModes : Finset (Fin 2 → ℤ)
  /-- Output spectral wavevector set $S_{\mathrm{out}} \subset \mathbb{Z}^2$. -/
  outModes : Finset (Fin 2 → ℤ)
  /-- Finite-dimensional feedforward neural network acting on spectral coefficients. -/
  net : NeuralNetwork.ANN
  /-- Input dimension compatibility with encoded spectral coefficients. -/
  inDim_eq : net.inDim =
    Fintype.card ({k : Fin 2 → ℤ // k ∈ inModes ∪ inModes.image Neg.neg} × Bool)
  /-- Output dimension compatibility with decoded spectral coefficients. -/
  outDim_eq : net.outDim =
    Fintype.card ({k : Fin 2 → ℤ // k ∈ outModes ∪ outModes.image Neg.neg} × Bool)

namespace PeriodicSobolevNeuralOperator

/-- Forward evaluation of a `PeriodicSobolevNeuralOperator` from $H^s_{\mathrm{per}}([0, 1]^2)$
to $H^r_{\mathrm{per}}([0, 1]^2)$. -/
noncomputable def eval {s r : ℕ} (O : PeriodicSobolevNeuralOperator s r)
    (u : PeriodicSobolev 2 1 s) : PeriodicSobolev 2 1 r :=
  let eIn := Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ O.inModes ∪ O.inModes.image Neg.neg} × Bool)
  let eOut :=
    Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ O.outModes ∪ O.outModes.image Neg.neg} × Bool)
  let x : Fin O.net.inDim → ℝ := fun idx ↦
    (periodicFourierEncode s O.inModes u).ofLp (eIn.symm (idx.cast O.inDim_eq))
  let yVec : Fin O.net.outDim → ℝ := O.net.realizeAt Real.sigmoid rfl rfl x
  let y : EuclideanSpace ℝ
      ({k : Fin 2 → ℤ // k ∈ O.outModes ∪ O.outModes.image Neg.neg} × Bool) :=
    WithLp.toLp 2 fun q ↦ yVec ((eOut q).cast O.outDim_eq.symm)
  periodicFourierDecode r O.outModes y

/-- Definitional unfolding of `PeriodicSobolevNeuralOperator.eval` across module boundaries. -/
lemma eval_def {s r : ℕ} (O : PeriodicSobolevNeuralOperator s r)
    (u : PeriodicSobolev 2 1 s) :
    O.eval u =
      let eIn :=
        Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ O.inModes ∪ O.inModes.image Neg.neg} × Bool)
      let eOut :=
        Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ O.outModes ∪ O.outModes.image Neg.neg} × Bool)
      let x : Fin O.net.inDim → ℝ := fun idx ↦
        (periodicFourierEncode s O.inModes u).ofLp (eIn.symm (idx.cast O.inDim_eq))
      let yVec : Fin O.net.outDim → ℝ := O.net.realizeAt Real.sigmoid rfl rfl x
      let y : EuclideanSpace ℝ
          ({k : Fin 2 → ℤ // k ∈ O.outModes ∪ O.outModes.image Neg.neg} × Bool) :=
        WithLp.toLp 2 fun q ↦ yVec ((eOut q).cast O.outDim_eq.symm)
      periodicFourierDecode r O.outModes y := by rfl

/-- Every `PeriodicSobolevNeuralOperator.eval` is continuous from
$H^s_{\mathrm{per}}([0, 1]^2)$ to $H^r_{\mathrm{per}}([0, 1]^2)$. -/
theorem continuous_eval {s r : ℕ} (O : PeriodicSobolevNeuralOperator s r) :
    Continuous O.eval := by
  let eIn := Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ O.inModes ∪ O.inModes.image Neg.neg} × Bool)
  let eOut := Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ O.outModes ∪ O.outModes.image Neg.neg} × Bool)
  have hx : Continuous (fun u : PeriodicSobolev 2 1 s ↦ fun idx : Fin O.net.inDim ↦
      (periodicFourierEncode s O.inModes u).ofLp (eIn.symm (idx.cast O.inDim_eq))) :=
    continuous_pi fun idx ↦
      ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).comp
        (periodicFourierEncode s O.inModes).continuous
  have hyVec := (O.net.continuous_realizeAt (by fun_prop : Continuous Real.sigmoid) rfl rfl).comp hx
  have hy : Continuous (fun u : PeriodicSobolev 2 1 s ↦ (WithLp.toLp 2 fun q ↦
      O.net.realizeAt Real.sigmoid rfl rfl (fun idx : Fin O.net.inDim ↦
        (periodicFourierEncode s O.inModes u).ofLp (eIn.symm (idx.cast O.inDim_eq)))
        ((eOut q).cast O.outDim_eq.symm) :
      EuclideanSpace ℝ
        ({k : Fin 2 → ℤ // k ∈ O.outModes ∪ O.outModes.image Neg.neg} × Bool))) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun q ↦ (continuous_apply ((eOut q).cast O.outDim_eq.symm)).comp hyVec)
  exact (periodicFourierDecode r O.outModes).continuous.comp hy

end PeriodicSobolevNeuralOperator

private lemma norm_freqTrunc_sub_le (m : ℕ) (S : Finset (Fin 2 → ℤ))
    (v₁ v₂ : PeriodicSobolev 2 1 m) :
    ‖PeriodicSobolev.freqTrunc S v₁ - PeriodicSobolev.freqTrunc S v₂‖ ≤ ‖v₁ - v₂‖ := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hsq : ‖PeriodicSobolev.freqTrunc S v₁ - PeriodicSobolev.freqTrunc S v₂‖ ^ 2 ≤
      ‖v₁ - v₂‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq _)
      (PeriodicSobolev.hasSum_norm_sq _)
    rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic zero_lt_one,
      torusSinCoeff_sub_periodic zero_lt_one, PeriodicSobolev.torusCosCoeff_freqTrunc,
      PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc,
      PeriodicSobolev.torusSinCoeff_freqTrunc]
    rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic zero_lt_one,
      torusSinCoeff_sub_periodic zero_lt_one]
    by_cases hk : k ∈ S ∪ S.image Neg.neg
    · simp [hk]
    · simp only [hk, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (one_add_periodicFreqSq_pow_pos 1 m k).le)
        (by positivity)
  nlinarith [norm_nonneg (PeriodicSobolev.freqTrunc S v₁ - PeriodicSobolev.freqTrunc S v₂),
    norm_nonneg (v₁ - v₂)]

private lemma exists_uniform_freqTrunc_on_compact {m : ℕ}
    {K : Set (PeriodicSobolev 2 1 m)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Fin 2 → ℤ), ∀ v ∈ K, ‖PeriodicSobolev.freqTrunc S v - v‖ < δ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨∅, by simp⟩
  · obtain ⟨F_set, _, hF_fin, hsub⟩ := hK.elim_finite_subcover_image
      (fun v _ ↦ Metric.isOpen_ball)
      (fun v hv ↦ Set.mem_biUnion hv (Metric.mem_ball_self (by positivity : 0 < δ / 3)))
    let F : Finset (PeriodicSobolev 2 1 m) := hF_fin.toFinset
    have hS_each : ∀ v ∈ F, ∃ Sv : Finset (Fin 2 → ℤ),
        ∀ S, Sv ⊆ S → ‖PeriodicSobolev.freqTrunc S v - v‖ < δ / 3 := fun v _ ↦ by
      simpa [dist_eq_norm] using
        Metric.tendsto_atTop.1 (PeriodicSobolev.tendsto_freqTrunc v) (δ / 3) (by positivity)
    choose Sv hSv using hS_each
    let S_all : Finset (Fin 2 → ℤ) := F.biUnion fun v ↦ if hv : v ∈ F then Sv v hv else ∅
    refine ⟨S_all, fun v hv ↦ ?_⟩
    obtain ⟨w, hwF_set, hvw⟩ := Set.mem_iUnion₂.1 (hsub hv)
    have hwF : w ∈ F := hF_fin.mem_toFinset.2 hwF_set
    rw [Metric.mem_ball, dist_eq_norm] at hvw
    have hw_trunc := hSv w hwF S_all
      (fun k hk ↦ Finset.mem_biUnion.2 ⟨w, hwF, by simpa [hwF] using hk⟩)
    have hlip := norm_freqTrunc_sub_le m S_all v w
    have htri : ‖PeriodicSobolev.freqTrunc S_all v - v‖ ≤
        ‖PeriodicSobolev.freqTrunc S_all v - PeriodicSobolev.freqTrunc S_all w‖ +
          ‖PeriodicSobolev.freqTrunc S_all w - w‖ + ‖w - v‖ := by
      have heq : PeriodicSobolev.freqTrunc S_all v - v =
          (PeriodicSobolev.freqTrunc S_all v - PeriodicSobolev.freqTrunc S_all w) +
            (PeriodicSobolev.freqTrunc S_all w - w) + (w - v) := by abel
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev w v] at htri; linarith

private lemma exists_tube_radius_on_compact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {C : Set X} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ C, ∀ v : X, dist v u < δ → dist (f v) (f u) < ε := by
  classical
  have hpoint : ∀ u ∈ C, ∃ r > 0, ∀ w : X, dist w u < 2 * r → dist (f w) (f u) < ε / 2 :=
    fun u _ ↦ by
      obtain ⟨δu, _, hcont⟩ := Metric.continuous_iff.1 hf u (ε / 2) (by positivity)
      exact ⟨δu / 2, by positivity, fun w hw ↦ hcont w (by linarith)⟩
  choose r hr_pos hr_bound using hpoint
  have hcov : C ⊆ ⋃ u ∈ C, Metric.ball u (if hu : u ∈ C then r u hu else 1) := fun u hu ↦
    Set.mem_biUnion hu (by simp only [hu, ↓reduceDIte]; exact Metric.mem_ball_self (hr_pos u hu))
  obtain ⟨F_set, hF_sub, hF_fin, hsub⟩ :=
    hC.elim_finite_subcover_image (fun u _ ↦ Metric.isOpen_ball) hcov
  let F : Finset X := hF_fin.toFinset
  by_cases hF_empty : F = ∅
  · refine ⟨1, zero_lt_one, fun u hu _ _ ↦ ?_⟩
    obtain ⟨w, hw_set, _⟩ := Set.mem_iUnion₂.1 (hsub hu)
    have hwF : w ∈ F := hF_fin.mem_toFinset.2 hw_set
    simp [hF_empty] at hwF
  · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.2 hF_empty
    let δ : ℝ := F.inf' hF_ne fun u ↦
      if hu : u ∈ F then r u (hF_sub (hF_fin.mem_toFinset.1 hu)) else 1
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun u hu ↦ by
      simp only [hu, ↓reduceDIte]; exact hr_pos u (hF_sub (hF_fin.mem_toFinset.1 hu))
    refine ⟨δ, hδ, fun u hu v hvu ↦ ?_⟩
    obtain ⟨w, hw_set, huw⟩ := Set.mem_iUnion₂.1 (hsub hu)
    have hwF : w ∈ F := hF_fin.mem_toFinset.2 hw_set
    have hwC : w ∈ C := hF_sub (hF_fin.mem_toFinset.1 hwF)
    simp only [Metric.mem_ball, hwC, ↓reduceDIte] at huw
    have hδ_le : δ ≤ r w hwC := by
      simpa [hwF] using Finset.inf'_le (f := fun z ↦
        if hz : z ∈ F then r z (hF_sub (hF_fin.mem_toFinset.1 hz)) else 1) hwF
    have hvw : dist v w < 2 * r w hwC :=
      (dist_triangle v u w).trans_lt (by linarith)
    calc dist (f v) (f u) ≤ dist (f v) (f w) + dist (f w) (f u) := dist_triangle _ _ _
      _ = dist (f v) (f w) + dist (f u) (f w) := by rw [dist_comm (f w) (f u)]
      _ < ε / 2 + ε / 2 := add_lt_add (hr_bound w hwC v hvw) (hr_bound w hwC u (by linarith))
      _ = ε := add_halves ε

private lemma exists_multiOutput_sigmoid_ann {d_in d_out : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K)
    {g : EuclideanSpace ℝ (Fin d_in) → EuclideanSpace ℝ (Fin d_out)}
    (hg : ContinuousOn g K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (net : NeuralNetwork.ANN) (hin : net.inDim = d_in) (hout : net.outDim = d_out),
      ∀ x ∈ K, ‖WithLp.toLp 2 (net.realizeAt Real.sigmoid hin hout x.ofLp) - g x‖ ≤ δ := by
  let δ_coord : ℝ := δ / Real.sqrt ((d_out : ℝ) + 1)
  have hδ_coord : 0 < δ_coord := by positivity
  have heach : ∀ i : Fin d_out,
      ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d_in) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∀ x ∈ K,
          |(NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
            Real.sigmoid rfl rfl x - (g x).ofLp i| < δ_coord := fun i ↦
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hg) hδ_coord
  choose N W₁ b₁ w₂ b₂ happrox using heach
  let idxType := Σ i : Fin d_out, Fin (N i)
  let N_tot := Fintype.card idxType
  let e : idxType ≃ Fin N_tot := Fintype.equivFin idxType
  let L_in : NeuralNetwork.AffineLayer d_in N_tot :=
    { weight := Matrix.of fun k j ↦ W₁ (e.symm k).1 (e.symm k).2 j
      bias := fun k ↦ b₁ (e.symm k).1 (e.symm k).2 }
  let L_out : NeuralNetwork.AffineLayer N_tot d_out :=
    { weight := Matrix.of fun i k ↦
        if h : (e.symm k).1 = i then w₂ i (h ▸ (e.symm k).2) else 0
      bias := fun i ↦ b₂ i }
  let net : NeuralNetwork.ANN :=
    { inDim := d_in, outDim := d_out
      chain := NeuralNetwork.ANNChain.cons L_in (NeuralNetwork.ANNChain.single L_out) }
  refine ⟨net, rfl, rfl, fun x hx ↦ ?_⟩
  have hcoord : ∀ i : Fin d_out,
      net.realizeAt Real.sigmoid rfl rfl x.ofLp i =
        (NeuralNetwork.ANN.singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i)).realizeEuclidScalar
          Real.sigmoid rfl rfl x := by
    intro i
    simp only [net, NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.multidimAct_apply, L_in, L_out,
      Matrix.mulVec, dotProduct, Matrix.of_apply,
      NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
    congr 1; rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hp : e.symm (e ⟨i, r⟩) = ⟨i, r⟩ := e.symm_apply_apply ⟨i, r⟩
      generalize e.symm (e ⟨i, r⟩) = q at hp ⊢; subst hp; simp
    · intro i' _ hi'; exact Finset.sum_eq_zero fun r _ ↦ by simp [e.symm_apply_apply ⟨i', r⟩, hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsq : ‖WithLp.toLp 2 (net.realizeAt Real.sigmoid rfl rfl x.ofLp) - g x‖ ^ 2 ≤ δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d_out,
            ‖(WithLp.toLp 2 (net.realizeAt Real.sigmoid rfl rfl x.ofLp) - g x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d_out, δ_coord ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, hcoord i]
          exact pow_le_pow_left₀ (abs_nonneg _) (happrox i x hx).le 2
      _ = (d_out : ℝ) * δ_coord ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d_out : ℝ) + 1) * δ_coord ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = δ ^ 2 := by
          dsimp [δ_coord]; rw [div_pow, Real.sq_sqrt (by positivity)]
          field_simp [show (d_out : ℝ) + 1 ≠ 0 by positivity]
  nlinarith [norm_nonneg (WithLp.toLp 2 (net.realizeAt Real.sigmoid rfl rfl x.ofLp) - g x), hδ]

/-- **Lemma 1 (Universal Approximation Property on Compact Sets of
$H^s_{\mathrm{per}}([0, 1]^2)$)**:
for any Sobolev orders `s, r : ℕ`, any continuous operator
$\mathcal{O}^* : H^s_{\mathrm{per}}([0, 1]^2) \to H^r_{\mathrm{per}}([0, 1]^2)$, any compact set
$\mathcal{C} \subset H^s_{\mathrm{per}}([0, 1]^2)$, and any $\epsilon > 0$, there exists a
`PeriodicSobolevNeuralOperator` $\mathcal{O}$ such that
$\|\mathcal{O}(u) - \mathcal{O}^*(u)\|_{H^r} \le \epsilon$ for all $u \in \mathcal{C}$. -/
theorem exists_neuralOperator_approx_compact {s r : ℕ}
    (OStar : PeriodicSobolev 2 1 s → PeriodicSobolev 2 1 r)
    (hOCont : Continuous OStar)
    {C : Set (PeriodicSobolev 2 1 s)} (hC : IsCompact C)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ O : PeriodicSobolevNeuralOperator s r, ∀ u ∈ C, ‖O.eval u - OStar u‖ ≤ eps := by
  obtain ⟨S_out, hSout⟩ :=
    exists_uniform_freqTrunc_on_compact (hC.image hOCont) (by positivity : 0 < eps / 3)
  obtain ⟨δ_in, hδ_in, hδ_unif⟩ :=
    exists_tube_radius_on_compact hOCont hC (by positivity : 0 < eps / 3)
  obtain ⟨S_in, hSin⟩ := exists_uniform_freqTrunc_on_compact hC hδ_in
  let T_in := S_in ∪ S_in.image Neg.neg
  let T_out := S_out ∪ S_out.image Neg.neg
  let d_in := Fintype.card ({k : Fin 2 → ℤ // k ∈ T_in} × Bool)
  let d_out := Fintype.card ({k : Fin 2 → ℤ // k ∈ T_out} × Bool)
  let eIn := Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ T_in} × Bool)
  let eOut := Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ T_out} × Bool)
  let encCLM := periodicFourierEncode s S_in
  let decInCLM := periodicFourierDecode s S_in
  let encOutCLM := periodicFourierEncode r S_out
  let decOutCLM := periodicFourierDecode r S_out
  let toFinIn : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T_in} × Bool) →
      EuclideanSpace ℝ (Fin d_in) := fun v ↦ WithLp.toLp 2 fun idx ↦ v.ofLp (eIn.symm idx)
  let fromFinIn : EuclideanSpace ℝ (Fin d_in) →
      EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T_in} × Bool) :=
    fun x ↦ WithLp.toLp 2 fun q ↦ x.ofLp (eIn q)
  let toFinOut : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T_out} × Bool) →
      EuclideanSpace ℝ (Fin d_out) := fun w ↦ WithLp.toLp 2 fun idx ↦ w.ofLp (eOut.symm idx)
  let fromFinOut : EuclideanSpace ℝ (Fin d_out) →
      EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T_out} × Bool) :=
    fun y ↦ WithLp.toLp 2 fun q ↦ y.ofLp (eOut q)
  have htoFinIn_cont : Continuous toFinIn := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun idx ↦ (continuous_apply (eIn.symm idx)).comp (PiLp.continuous_ofLp 2 _))
  have hfromFinIn_cont : Continuous fromFinIn := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun q ↦ (continuous_apply (eIn q)).comp (PiLp.continuous_ofLp 2 _))
  have htoFinOut_cont : Continuous toFinOut := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun idx ↦ (continuous_apply (eOut.symm idx)).comp (PiLp.continuous_ofLp 2 _))
  let g : EuclideanSpace ℝ (Fin d_in) → EuclideanSpace ℝ (Fin d_out) :=
    fun x ↦ toFinOut (encOutCLM (OStar (decInCLM (fromFinIn x))))
  have hg_cont : Continuous g := htoFinOut_cont.comp
    (encOutCLM.continuous.comp (hOCont.comp (decInCLM.continuous.comp hfromFinIn_cont)))
  let K_fin : Set (EuclideanSpace ℝ (Fin d_in)) := (fun u ↦ toFinIn (encCLM u)) '' C
  let C_dec := ‖decOutCLM‖ + 1
  have hCdec_pos : 0 < C_dec := by positivity
  obtain ⟨net, hin, hout, hnet_approx⟩ := exists_multiOutput_sigmoid_ann
    (hC.image (htoFinIn_cont.comp encCLM.continuous)) hg_cont.continuousOn
    (by positivity : 0 < (eps / 3) / C_dec)
  refine ⟨⟨S_in, S_out, net, hin, hout⟩, fun u hu ↦ ?_⟩
  have h_eval_eq :
      (⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u -
        PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u)) =
      decOutCLM (fromFinOut
        (WithLp.toLp 2 (net.realizeAt Real.sigmoid hin hout (toFinIn (encCLM u)).ofLp) -
          g (toFinIn (encCLM u)))) := by
    have h1 : PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u)) =
        decOutCLM (fromFinOut (g (toFinIn (encCLM u)))) := by
      have hfrom_to_out : ∀ w, fromFinOut (toFinOut w) = w := fun w ↦ by
        ext q; simp [fromFinOut, toFinOut]
      have hfrom_to_in : fromFinIn (toFinIn (encCLM u)) = encCLM u := by
        ext q; simp [fromFinIn, toFinIn]
      rw [← periodicFourierDecode_encode_eq_freqTrunc r S_out]
      dsimp [g]; rw [hfrom_to_out, hfrom_to_in, periodicFourierDecode_encode_eq_freqTrunc s S_in u]
    rw [h1]
    have hmap_sub : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d_out),
        decOutCLM (fromFinOut y₁) - decOutCLM (fromFinOut y₂) =
          decOutCLM (fromFinOut (y₁ - y₂)) := fun y₁ y₂ ↦ by rw [← map_sub]; congr 1
    rw [← hmap_sub]; rfl
  have hfromOut_norm : ∀ z : EuclideanSpace ℝ (Fin d_out), ‖fromFinOut z‖ = ‖z‖ := fun z ↦ by
    have hsq : ‖fromFinOut z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact eOut.sum_comp fun q ↦ ‖z.ofLp q‖ ^ 2
    nlinarith [norm_nonneg (fromFinOut z), norm_nonneg z]
  have hstep3 :
      ‖(⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u -
        PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u))‖ ≤ eps / 3 := by
    rw [h_eval_eq]
    calc ‖decOutCLM (fromFinOut _)‖ ≤ ‖decOutCLM‖ * ‖fromFinOut _‖ := decOutCLM.le_opNorm _
      _ = ‖decOutCLM‖ *
            ‖WithLp.toLp 2 (net.realizeAt Real.sigmoid hin hout (toFinIn (encCLM u)).ofLp) -
              g (toFinIn (encCLM u))‖ := by rw [hfromOut_norm]
      _ ≤ C_dec * ((eps / 3) / C_dec) :=
          mul_le_mul (by linarith) (hnet_approx _ ⟨u, hu, rfl⟩) (norm_nonneg _) hCdec_pos.le
      _ = eps / 3 := mul_div_cancel₀ _ hCdec_pos.ne'
  have hO_diff : ‖OStar (PeriodicSobolev.freqTrunc S_in u) - OStar u‖ < eps / 3 := by
    simpa [dist_eq_norm] using
      hδ_unif u hu (PeriodicSobolev.freqTrunc S_in u) (by rw [dist_eq_norm]; exact hSin u hu)
  have hstep2 :
      ‖PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u)) -
        PeriodicSobolev.freqTrunc S_out (OStar u)‖ ≤ eps / 3 :=
    (norm_freqTrunc_sub_le r S_out _ _).trans hO_diff.le
  have hstep1 : ‖PeriodicSobolev.freqTrunc S_out (OStar u) - OStar u‖ ≤ eps / 3 :=
    (hSout (OStar u) ⟨u, hu, rfl⟩).le
  set t₁ := (⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u -
    PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u))
  set t₂ := PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u)) -
    PeriodicSobolev.freqTrunc S_out (OStar u)
  set t₃ := PeriodicSobolev.freqTrunc S_out (OStar u) - OStar u
  have htotal : (⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u -
      OStar u = (t₁ + t₂) + t₃ := by dsimp [t₁, t₂, t₃]; abel
  calc ‖(⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u - OStar u‖
      = ‖(t₁ + t₂) + t₃‖ := by rw [htotal]
    _ ≤ (‖t₁‖ + ‖t₂‖) + ‖t₃‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (eps / 3 + eps / 3) + eps / 3 := add_le_add (add_le_add hstep3 hstep2) hstep1
    _ = eps := by ring

private lemma abs_sub_zero_le_of_hasDerivAt {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont : Continuous f) (hderiv : ∀ x, HasDerivAt f (f' x) x) (t M : ℝ)
    (hbound : ∀ c, |c| ≤ |t| → |f' c| ≤ M) : |f t| ≤ M * |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨c, hc_mem, hc⟩ :=
      exists_hasDerivAt_eq_slope f f' ht hcont.continuousOn (fun x _ ↦ hderiv x)
    have hft : f t = f' c * t := by
      have hdiff : f 0 - f t = f' c * (0 - t) := by
        rw [hc, div_mul_cancel₀ _ (by linarith : (0 : ℝ) - t ≠ 0)]
      linarith [hf0]
    rw [hft, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hbound c (by rw [abs_of_neg hc_mem.2, abs_of_neg ht]; linarith [hc_mem.1])) (abs_nonneg t)
  · simp [hf0]
  · obtain ⟨c, hc_mem, hc⟩ :=
      exists_hasDerivAt_eq_slope f f' ht hcont.continuousOn (fun x _ ↦ hderiv x)
    have hft : f t = f' c * t := by
      have hdiff : f t - f 0 = f' c * (t - 0) := by
        rw [hc, div_mul_cancel₀ _ (by linarith : t - 0 ≠ 0)]
      linarith [hf0]
    rw [hft, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hbound c (by rw [abs_of_pos hc_mem.1, abs_of_pos ht]; linarith [hc_mem.2])) (abs_nonneg t)

private lemma abs_sigmoid_sub_half_le (t : ℝ) : |Real.sigmoid t - 1 / 2| ≤ |t| / 4 := by
  have hle := abs_sub_zero_le_of_hasDerivAt
    (f := fun s ↦ Real.sigmoid s - 1 / 2) (f' := fun s ↦ Real.sigmoid s * (1 - Real.sigmoid s))
    (by simp [Real.sigmoid_zero]) (by fun_prop)
    (fun x ↦ (Real.hasDerivAt_sigmoid x).sub_const _) t (1 / 4) fun c _ ↦ by
      have hpos : 0 ≤ Real.sigmoid c * (1 - Real.sigmoid c) :=
        mul_nonneg (Real.sigmoid_pos c).le (sub_nonneg.mpr (Real.sigmoid_lt_one c).le)
      rw [abs_of_nonneg hpos]
      nlinarith [sq_nonneg (Real.sigmoid c - 1 / 2)]
  linarith

private lemma abs_sigmoid_linearization_error (t : ℝ) :
    |Real.sigmoid t - 1 / 2 - t / 4| ≤ t ^ 2 / 8 := by
  have hle := abs_sub_zero_le_of_hasDerivAt
    (f := fun s ↦ Real.sigmoid s - 1 / 2 - s / 4)
    (f' := fun s ↦ Real.sigmoid s * (1 - Real.sigmoid s) - 1 / 4)
    (by norm_num [Real.sigmoid_zero]) (by fun_prop)
    (fun x ↦ ((Real.hasDerivAt_sigmoid x).sub_const _).sub ((hasDerivAt_id x).div_const 4))
    t (|t| / 8) fun c hc ↦ by
      have hfeq : Real.sigmoid c * (1 - Real.sigmoid c) - 1 / 4 =
          -((Real.sigmoid c - 1 / 2) ^ 2) := by ring
      rw [hfeq, abs_neg, abs_sq]
      have h1 : |Real.sigmoid c - 1 / 2| ≤ |c| / 4 := abs_sigmoid_sub_half_le c
      have h2 : |Real.sigmoid c - 1 / 2| ≤ 1 / 2 := abs_le.2
        ⟨by linarith [Real.sigmoid_pos c], by linarith [Real.sigmoid_lt_one c]⟩
      calc (Real.sigmoid c - 1 / 2) ^ 2
          = |Real.sigmoid c - 1 / 2| * |Real.sigmoid c - 1 / 2| := by rw [← sq_abs, sq]
        _ ≤ (|c| / 4) * (1 / 2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ |t| / 8 := by linarith
  calc |Real.sigmoid t - 1 / 2 - t / 4| ≤ (|t| / 8) * |t| := hle
    _ = t ^ 2 / 8 := by rw [← sq_abs, sq]; ring

private lemma abs_sigmoid_scaled_diff_le {η z : ℝ} (hη : 0 < η) :
    |(4 / η) * (Real.sigmoid (η * z) - 1 / 2) - z| ≤ η * z ^ 2 / 2 := by
  have heq : (4 / η) * (Real.sigmoid (η * z) - 1 / 2) - z =
      (4 / η) * (Real.sigmoid (η * z) - 1 / 2 - (η * z) / 4) := by field_simp [hη.ne']
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 4 / η)]
  calc (4 / η) * |Real.sigmoid (η * z) - 1 / 2 - (η * z) / 4|
      ≤ (4 / η) * ((η * z) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (abs_sigmoid_linearization_error (η * z)) (by positivity)
    _ = η * z ^ 2 / 2 := by field_simp [hη.ne']; ring

private def dirac2D (nr nc : ℕ) : Fin nr × Fin nc → ℝ :=
  fun q ↦ if q.1.val = 0 ∧ q.2.val = 0 then 1 else 0

private lemma conv2DGrid_dirac {nr nc : ℕ} (hnr : 0 < nr) (hnc : 0 < nc)
    (g : Fin nr × Fin nc → ℝ) :
    conv2DGrid (dirac2D nr nc) g = g := by
  ext p
  let z0 : Fin nr × Fin nc := (⟨0, hnr⟩, ⟨0, hnc⟩)
  rw [conv2DGrid_apply, Finset.sum_eq_single z0]
  · have hsub1 : p.1 - z0.1 = p.1 := Fin.ext (by simp [z0, Fin.sub_def, Nat.mod_eq_of_lt p.1.isLt])
    have hsub2 : p.2 - z0.2 = p.2 := Fin.ext (by simp [z0, Fin.sub_def, Nat.mod_eq_of_lt p.2.isLt])
    simp [dirac2D, z0, hsub1, hsub2]
  · intro q _ hq
    have hnot : ¬ (q.1.val = 0 ∧ q.2.val = 0) := by
      rintro ⟨h1, h2⟩; exact hq (Prod.ext (Fin.ext h1) (Fin.ext h2))
    simp [dirac2D, hnot]
  · intro hmem; exact absurd (Finset.mem_univ z0) hmem

private lemma gridConvVCycle_dirac_eval (h w : ℕ) (hh : 0 < h) (hw : 0 < w)
    (g : Fin (2 * h) × Fin (2 * w) → ℝ) :
    (gridConvVCycle h w (dirac2D (2 * h) (2 * w)) (dirac2D (2 * h) (2 * w)) 0 0 0 0).vCycleEval g =
      g := by
  have hconv : ∀ u, conv2DGrid (dirac2D (2 * h) (2 * w)) u = u :=
    fun u ↦ conv2DGrid_dirac (by omega) (by omega) u
  have hconv0 : ∀ (nr nc : ℕ) (u : Fin nr × Fin nc → ℝ), conv2DGrid 0 u = 0 := by
    intro nr nc u; ext p; simp [conv2DGrid_apply]
  simp [gridConvVCycle, MultigridHierarchy.vCycleEval_refine,
    MultigridHierarchy.vCycleEval_coarsest, hconv, hconv0]

private lemma gridConvVCycle_zero_eval (h w : ℕ) (g : Fin (2 * h) × Fin (2 * w) → ℝ) :
    (gridConvVCycle h w 0 0 0 0 0 0).vCycleEval g = 0 := by
  have hconv0 : ∀ (nr nc : ℕ) (u : Fin nr × Fin nc → ℝ),
      conv2DGridCLM (0 : Fin nr × Fin nc → ℝ) u = 0 := by
    intro nr nc u; ext p; simp [conv2DGridCLM_apply, conv2DGrid_apply]
  simp [gridConvVCycle, MultigridHierarchy.vCycleEval_refine,
    MultigridHierarchy.vCycleEval_coarsest, hconv0]

/-- **Lemma 1 (MgNO Grid Universal Approximation)**:
on any discretized 2D periodic grid $V = \mathrm{Fin}(2h) \times \mathrm{Fin}(2w) \to \mathbb{R}$
($0 < h, 0 < w$), every continuous operator $\mathcal{O}^* : V \to V$ can be uniformly
approximated within any $\epsilon > 0$ on any compact set $\mathcal{C} \subset V$ by a depth-1
Multigrid Neural Operator `mkMultigridNeuralOperator` using 2-level convolutional
`MultigridHierarchy` V-cycles `gridConvVCycle` (`conv2DGridCLM`, `stridedRestrict2DCLM`,
`transposedProlong2DCLM` on coarse grid $\mathrm{Fin}(h) \times \mathrm{Fin}(w) \to \mathbb{R}$),
constant first-layer bias `b0`, `affineBias`, and pointwise `Real.sigmoid` activation. -/
theorem exists_mgno_grid_approx_compact {h w : ℕ} (hh : 0 < h) (hw : 0 < w)
    (OStar : (Fin (2 * h) × Fin (2 * w) → ℝ) → (Fin (2 * h) × Fin (2 * w) → ℝ))
    (hOCont : Continuous OStar)
    {C : Set (Fin (2 * h) × Fin (2 * w) → ℝ)} (hC : IsCompact C)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ (n : ℕ)
      (liftLinear : (Fin (2 * h) × Fin (2 * w) → ℝ) →L[ℝ]
        (Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ)))
      (K_fine B_fine R_grid P_grid :
        Fin 1 → Fin n → Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ))
      (K_coarse B_coarse :
        Fin 1 → Fin n → Fin n → (Fin h × Fin w → ℝ))
      (b0 : Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ))
      (alpha : Fin 1 → Matrix (Fin n) (Fin n) ℝ)
      (beta : Fin 1 → (Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ)))
      (readout : (Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ)) →L[ℝ]
        (Fin (2 * h) × Fin (2 * w) → ℝ)),
      ∀ f ∈ C,
        ‖(mkMultigridNeuralOperator liftLinear
            (fun l i j ↦ gridConvVCycle h w (K_fine l i j) (B_fine l i j)
              (R_grid l i j) (P_grid l i j) (K_coarse l i j) (B_coarse l i j))
            (fun _ ↦ b0) alpha beta (fun v p ↦ Real.sigmoid (v p)) readout).eval f -
          OStar f‖ ≤ eps := by
  let d := Fintype.card (Fin (2 * h) × Fin (2 * w))
  let eGrid : Fin (2 * h) × Fin (2 * w) ≃ Fin d := Fintype.equivFin _
  let toEuclid : (Fin (2 * h) × Fin (2 * w) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v (eGrid.symm i)
        map_add' := fun u v ↦ by ext i; rfl
        map_smul' := fun c v ↦ by ext i; rfl }
  let fromEuclid : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin (2 * h) × Fin (2 * w) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x p ↦ x.ofLp (eGrid p)
        map_add' := fun x y ↦ by ext p; rfl
        map_smul' := fun c x ↦ by ext p; rfl }
  let K_euc : Set (EuclideanSpace ℝ (Fin d)) := toEuclid '' C
  have hK_euc : IsCompact K_euc := hC.image toEuclid.continuous
  let δ_coord : ℝ := (eps / 2) / Real.sqrt ((d : ℝ) + 1)
  have hδ_coord : 0 < δ_coord := by positivity
  have heach : ∀ i : Fin d,
      ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∀ x ∈ K_euc,
          |(NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
            Real.sigmoid rfl rfl x - (toEuclid (OStar (fromEuclid x))).ofLp i| < δ_coord := by
    intro i
    have hgi : ContinuousOn (fun x ↦ (toEuclid (OStar (fromEuclid x))).ofLp i) K_euc :=
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        (toEuclid.continuous.comp (hOCont.comp fromEuclid.continuous))).continuousOn
    exact NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK_euc hgi hδ_coord
  choose N W₁ b₁ w₂ b₂ happrox using heach
  let idxType := Σ i : Fin d, Fin (N i)
  let N_tot := Fintype.card idxType
  let e : idxType ≃ Fin N_tot := Fintype.equivFin idxType
  let W₁_flat : Matrix (Fin N_tot) (Fin d) ℝ :=
    Matrix.of fun k j ↦ W₁ (e.symm k).1 (e.symm k).2 j
  let b₁_flat : Fin N_tot → ℝ := fun k ↦ b₁ (e.symm k).1 (e.symm k).2
  let W₂_flat : Matrix (Fin d) (Fin N_tot) ℝ :=
    Matrix.of fun i k ↦ if h : (e.symm k).1 = i then w₂ i (h ▸ (e.symm k).2) else 0
  let y_ann : (Fin (2 * h) × Fin (2 * w) → ℝ) → Fin d → ℝ := fun f i ↦
    ∑ k : Fin N_tot,
      W₂_flat i k * Real.sigmoid ((W₁_flat.mulVec (toEuclid f).ofLp) k + b₁_flat k) + b₂ i
  have hy_ann_eq : ∀ (f : Fin (2 * h) × Fin (2 * w) → ℝ) (i : Fin d),
      y_ann f i =
        (NeuralNetwork.ANN.singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i)).realizeEuclidScalar
          Real.sigmoid rfl rfl (toEuclid f) := by
    intro f i
    simp only [y_ann, NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer,
      Matrix.mulVec, dotProduct, W₁_flat, b₁_flat, W₂_flat, Matrix.of_apply]
    congr 1
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hp : e.symm (e ⟨i, r⟩) = ⟨i, r⟩ := e.symm_apply_apply ⟨i, r⟩
      generalize e.symm (e ⟨i, r⟩) = q at hp ⊢
      subst hp; simp
    · intro i' _ hi'; exact Finset.sum_eq_zero fun r _ ↦ by simp [e.symm_apply_apply ⟨i', r⟩, hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let M : ℝ := ∑ i : Fin d, (∑ k : Fin N_tot, |W₂_flat i k| + |b₂ i|)
  have hM : ∀ f : Fin (2 * h) × Fin (2 * w) → ℝ, ∀ i : Fin d, |y_ann f i| ≤ M := fun f i ↦ by
    have hi : |y_ann f i| ≤ ∑ k : Fin N_tot, |W₂_flat i k| + |b₂ i| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.sigmoid_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.sigmoid_lt_one _).le
    exact hi.trans (Finset.single_le_sum
      (f := fun i' ↦ ∑ k : Fin N_tot, |W₂_flat i' k| + |b₂ i'|)
      (fun i' _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ i))
  let η : ℝ := eps / (M ^ 2 + 1)
  have hη : 0 < η := by positivity
  let n : ℕ := (N_tot + 1) + (d + 1)
  let hidIdx : Fin N_tot → Fin n := fun k ↦ Fin.castAdd (d + 1) (Fin.castAdd 1 k)
  let biasIdx : Fin n := Fin.castAdd (d + 1) (Fin.natAdd N_tot (0 : Fin 1))
  let outIdx : Fin d → Fin n := fun i ↦ Fin.natAdd (N_tot + 1) (Fin.castAdd 1 i)
  let refIdx : Fin n := Fin.natAdd (N_tot + 1) (Fin.natAdd d (0 : Fin 1))
  let liftLinear :
      (Fin (2 * h) × Fin (2 * w) → ℝ) →L[ℝ] (Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f ↦ Fin.addCases
          (Fin.addCases (fun k _ ↦ (W₁_flat.mulVec (toEuclid f).ofLp) k) (fun _ _ ↦ 0))
          (fun _ _ ↦ 0)
        map_add' := fun f₁ f₂ ↦ by
          ext c p
          induction c using Fin.addCases with
          | left a =>
            induction a using Fin.addCases with
            | left k => simp [Pi.add_apply, map_add, WithLp.ofLp_add, Matrix.mulVec_add]
            | right u => simp [Pi.add_apply]
          | right b => simp [Pi.add_apply]
        map_smul' := fun r f ↦ by
          ext c p
          induction c using Fin.addCases with
          | left a =>
            induction a using Fin.addCases with
            | left k => simp [Pi.smul_apply, map_smul, WithLp.ofLp_smul, Matrix.mulVec_smul]
            | right u => simp [Pi.smul_apply]
          | right b => simp [Pi.smul_apply] }
  let K_fine : Fin 1 → Fin n → Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ) :=
    fun _ i j ↦ if i = j then dirac2D (2 * h) (2 * w) else 0
  let B_fine : Fin 1 → Fin n → Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ) :=
    fun _ i j ↦ if i = j then dirac2D (2 * h) (2 * w) else 0
  let R_grid : Fin 1 → Fin n → Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ) := fun _ _ _ ↦ 0
  let P_grid : Fin 1 → Fin n → Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ) := fun _ _ _ ↦ 0
  let K_coarse : Fin 1 → Fin n → Fin n → (Fin h × Fin w → ℝ) := fun _ _ _ ↦ 0
  let B_coarse : Fin 1 → Fin n → Fin n → (Fin h × Fin w → ℝ) := fun _ _ _ ↦ 0
  let vcycles : Fin 1 → Fin n → Fin n → MultigridHierarchy (Fin (2 * h) × Fin (2 * w) → ℝ) 1 :=
    fun l i j ↦ gridConvVCycle h w (K_fine l i j) (B_fine l i j)
      (R_grid l i j) (P_grid l i j) (K_coarse l i j) (B_coarse l i j)
  let b0 : Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ) :=
    Fin.addCases
      (Fin.addCases (fun k _ ↦ b₁_flat k) (fun _ _ ↦ 0)) (fun _ _ ↦ 0)
  let outWeight : Fin n → Fin n → ℝ := fun a b ↦
    Fin.addCases (fun _ ↦ 0) (Fin.addCases
      (fun i ↦ Fin.addCases
        (Fin.addCases (fun k ↦ η * W₂_flat i k) (fun _ ↦ η * 2 * b₂ i))
        (fun _ ↦ 0) b)
      (fun _ ↦ 0)) a
  let alpha : Fin 1 → Matrix (Fin n) (Fin n) ℝ :=
    fun _ ↦ Matrix.of fun a b ↦ (if a = b then -1 else 0) + outWeight a b
  let beta : Fin 1 → (Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ)) := fun _ _ _ ↦ 0
  let act : (Fin (2 * h) × Fin (2 * w) → ℝ) → (Fin (2 * h) × Fin (2 * w) → ℝ) :=
    fun v p ↦ Real.sigmoid (v p)
  let readout :
      (Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ)) →L[ℝ] (Fin (2 * h) × Fin (2 * w) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g p ↦ (4 / η) * (g (outIdx (eGrid p)) p - g refIdx p)
        map_add' := fun g₁ g₂ ↦ by ext p; simp only [Pi.add_apply]; ring
        map_smul' := fun r g ↦ by ext p; simp only [Pi.smul_apply, RingHom.id_apply]; ring }
  refine ⟨n, liftLinear, K_fine, B_fine, R_grid, P_grid, K_coarse, B_coarse,
    b0, alpha, beta, readout, fun f hf ↦ ?_⟩
  let G := mkMultigridNeuralOperator liftLinear vcycles (fun _ ↦ b0) alpha beta act readout
  have hg1_hid : ∀ (k : Fin N_tot) (p : Fin (2 * h) × Fin (2 * w)),
      G.hiddenState f 0 (Nat.zero_le 1) (hidIdx k) p =
        Real.sigmoid ((W₁_flat.mulVec (toEuclid f).ofLp) k + b₁_flat k) := fun k p ↦ by
    rw [DeepNeuralOperator.hiddenState_zero, DeepNeuralOperator.channelAct_apply, Pi.add_apply]
    simp [G, mkMultigridNeuralOperator, act, liftLinear, b0, hidIdx]
  have hg1_bias : ∀ p : Fin (2 * h) × Fin (2 * w),
      G.hiddenState f 0 (Nat.zero_le 1) biasIdx p = 1 / 2 := fun p ↦ by
    rw [DeepNeuralOperator.hiddenState_zero, DeepNeuralOperator.channelAct_apply, Pi.add_apply]
    simp [G, mkMultigridNeuralOperator, act, liftLinear, b0, biasIdx, Real.sigmoid_zero]
  have hvcycle_id : ∀ (g : Fin n → (Fin (2 * h) × Fin (2 * w) → ℝ)) (a : Fin n),
      channelVCycleCLM (vcycles 0) g a = g a := fun g a ↦ by
    change ∑ b : Fin n, (vcycles 0 a b).toContinuousLinearMap (g b) = g a
    rw [Finset.sum_eq_single a]
    · simp only [vcycles, K_fine, B_fine, R_grid, P_grid, K_coarse, B_coarse, ↓reduceIte]
      exact gridConvVCycle_dirac_eval h w hh hw (g a)
    · intro b _ hba
      simp only [vcycles, K_fine, B_fine, R_grid, P_grid, K_coarse, B_coarse, hba.symm, ↓reduceIte]
      exact gridConvVCycle_zero_eval h w (g b)
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hlayer2_sum : ∀ (a : Fin n) (p : Fin (2 * h) × Fin (2 * w)),
      (G.hiddenLinear 0 (G.hiddenState f 0 (Nat.zero_le 1)) +
        G.hiddenBias 0 (G.hiddenState f 0 (Nat.zero_le 1))) a p =
      ∑ b : Fin n, outWeight a b * G.hiddenState f 0 (Nat.zero_le 1) b p := fun a p ↦ by
    let g1 := G.hiddenState f 0 (Nat.zero_le 1)
    change (channelVCycleCLM (vcycles 0) g1 a + affineBias (alpha 0) (beta 0) g1 a) p =
      ∑ b : Fin n, outWeight a b * g1 b p
    rw [Pi.add_apply, hvcycle_id g1 a, affineBias_apply, Pi.add_apply, Finset.sum_apply]
    simp only [beta, add_zero, Pi.smul_apply, smul_eq_mul, alpha, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib]
    have hdiag : ∑ b : Fin n, (if a = b then (-1 : ℝ) else 0) * g1 b p = -g1 a p := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hdiag]; ring
  have hg2_out : ∀ (i : Fin d) (p : Fin (2 * h) × Fin (2 * w)),
      G.hiddenState f 1 le_rfl (outIdx i) p = Real.sigmoid (η * y_ann f i) := fun i p ↦ by
    rw [DeepNeuralOperator.hiddenState_succ, DeepNeuralOperator.channelAct_apply]
    change Real.sigmoid ((G.hiddenLinear 0 (G.hiddenState f 0 (Nat.zero_le 1)) +
      G.hiddenBias 0 (G.hiddenState f 0 (Nat.zero_le 1))) (outIdx i) p) = _
    congr 1
    rw [hlayer2_sum (outIdx i) p, Fin.sum_univ_add, Fin.sum_univ_add]
    have hhid : ∑ k : Fin N_tot,
        outWeight (outIdx i) (Fin.castAdd (d + 1) (Fin.castAdd 1 k)) *
          G.hiddenState f 0 (Nat.zero_le 1) (Fin.castAdd (d + 1) (Fin.castAdd 1 k)) p =
        ∑ k : Fin N_tot,
          (η * W₂_flat i k) * Real.sigmoid ((W₁_flat.mulVec (toEuclid f).ofLp) k + b₁_flat k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw : outWeight (outIdx i) (hidIdx k) = η * W₂_flat i k := by
        simp [outWeight, outIdx, hidIdx]
      rw [show Fin.castAdd (d + 1) (Fin.castAdd 1 k) = hidIdx k from rfl, hw, hg1_hid k p]
    have hbias : ∑ _u : Fin 1,
        outWeight (outIdx i) (Fin.castAdd (d + 1) (Fin.natAdd N_tot _u)) *
          G.hiddenState f 0 (Nat.zero_le 1) (Fin.castAdd (d + 1) (Fin.natAdd N_tot _u)) p =
        η * b₂ i := by
      rw [Fin.sum_univ_one]
      have hw : outWeight (outIdx i) biasIdx = η * 2 * b₂ i := by
        simp [outWeight, outIdx, biasIdx]
      rw [show Fin.castAdd (d + 1) (Fin.natAdd N_tot 0) = biasIdx from rfl, hw, hg1_bias p]; ring
    have hrest : ∑ j : Fin (d + 1),
        outWeight (outIdx i) (Fin.natAdd (N_tot + 1) j) *
          G.hiddenState f 0 (Nat.zero_le 1) (Fin.natAdd (N_tot + 1) j) p = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [outWeight, outIdx]
    rw [hhid, hbias, hrest, add_zero]
    simp only [y_ann, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hg2_ref : ∀ p : Fin (2 * h) × Fin (2 * w),
      G.hiddenState f 1 le_rfl refIdx p = 1 / 2 := fun p ↦ by
    rw [DeepNeuralOperator.hiddenState_succ, DeepNeuralOperator.channelAct_apply]
    change Real.sigmoid ((G.hiddenLinear 0 (G.hiddenState f 0 (Nat.zero_le 1)) +
      G.hiddenBias 0 (G.hiddenState f 0 (Nat.zero_le 1))) refIdx p) = 1 / 2
    rw [hlayer2_sum refIdx p]
    have h0 : ∑ b : Fin n, outWeight refIdx b * G.hiddenState f 0 (Nat.zero_le 1) b p = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [outWeight, refIdx]
    rw [h0, Real.sigmoid_zero]; norm_num
  have hpart1 : ‖G.eval f - fromEuclid (WithLp.toLp 2 (y_ann f))‖ ≤ eps / 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro p
    have hev : G.eval f p = (4 / η) * (Real.sigmoid (η * y_ann f (eGrid p)) - 1 / 2) := by
      rw [DeepNeuralOperator.eval_def]
      change (4 / η) * (G.hiddenState f 1 le_rfl (outIdx (eGrid p)) p -
        G.hiddenState f 1 le_rfl refIdx p) = _
      rw [hg2_out (eGrid p) p, hg2_ref p]
    have hfrom : fromEuclid (WithLp.toLp 2 (y_ann f)) p = y_ann f (eGrid p) := by simp [fromEuclid]
    change |G.eval f p - fromEuclid (WithLp.toLp 2 (y_ann f)) p| ≤ eps / 2
    rw [hev, hfrom]
    have hM_sq : y_ann f (eGrid p) ^ 2 ≤ M ^ 2 := by
      have habs := hM f (eGrid p)
      nlinarith [abs_nonneg (y_ann f (eGrid p)), sq_abs (y_ann f (eGrid p))]
    have hM2_le : η * M ^ 2 ≤ eps := by
      dsimp [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < M ^ 2 + 1)]; nlinarith
    exact (abs_sigmoid_scaled_diff_le (z := y_ann f (eGrid p)) hη).trans (by nlinarith [hη])
  have hpart2 : ‖fromEuclid (WithLp.toLp 2 (y_ann f)) - OStar f‖ ≤ eps / 2 := by
    have hfrom_norm : ∀ z : EuclideanSpace ℝ (Fin d), ‖fromEuclid z‖ ≤ ‖z‖ := fun z ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun p ↦ euclid_abs_ofLp_le_norm z (eGrid p)
    have hfrom_to : fromEuclid (toEuclid (OStar f)) = OStar f := by
      ext p; simp [fromEuclid, toEuclid]
    have hsq : ‖WithLp.toLp 2 (y_ann f) - toEuclid (OStar f)‖ ^ 2 ≤ (eps / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖(WithLp.toLp 2 (y_ann f) - toEuclid (OStar f)).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, δ_coord ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, hy_ann_eq f i]
            have hto_from : fromEuclid (toEuclid f) = f := by ext p; simp [fromEuclid, toEuclid]
            have hap := happrox i (toEuclid f) ⟨f, hf, rfl⟩
            rw [hto_from] at hap
            exact pow_le_pow_left₀ (abs_nonneg _) hap.le 2
        _ = (d : ℝ) * δ_coord ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * δ_coord ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (eps / 2) ^ 2 := by
            dsimp [δ_coord]
            rw [div_pow, Real.sq_sqrt (by positivity)]
            field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
    have hnorm_euc : ‖WithLp.toLp 2 (y_ann f) - toEuclid (OStar f)‖ ≤ eps / 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (y_ann f) - toEuclid (OStar f)), heps]
    calc ‖fromEuclid (WithLp.toLp 2 (y_ann f)) - OStar f‖
        = ‖fromEuclid (WithLp.toLp 2 (y_ann f) - toEuclid (OStar f))‖ := by rw [map_sub, hfrom_to]
      _ ≤ ‖WithLp.toLp 2 (y_ann f) - toEuclid (OStar f)‖ := hfrom_norm _
      _ ≤ eps / 2 := hnorm_euc
  calc ‖G.eval f - OStar f‖
      = ‖(G.eval f - fromEuclid (WithLp.toLp 2 (y_ann f))) +
          (fromEuclid (WithLp.toLp 2 (y_ann f)) - OStar f)‖ := by abel_nf
    _ ≤ ‖G.eval f - fromEuclid (WithLp.toLp 2 (y_ann f))‖ +
          ‖fromEuclid (WithLp.toLp 2 (y_ann f)) - OStar f‖ := norm_add_le _ _
    _ ≤ eps / 2 + eps / 2 := add_le_add hpart1 hpart2
    _ = eps := add_halves eps

end UniversalApproximation

attribute [nolint defsWithUnderscore]
  MultigridHierarchy.toContinuousLinearMap channelVCycleCLM
  mkMultigridNeuralOperator concreteGridVcycleHierarchy gridConvVCycle
  periodicFourierEncode periodicFourierDecode
  PeriodicSobolevNeuralOperator.inModes PeriodicSobolevNeuralOperator.outModes
  PeriodicSobolevNeuralOperator.net PeriodicSobolevNeuralOperator.eval

end Papers.arxiv_2505_20721
