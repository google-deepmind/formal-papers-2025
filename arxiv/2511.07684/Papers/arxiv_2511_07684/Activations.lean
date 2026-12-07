module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingye Li, Alex Bespalov, Jinglai Li,
   "Nemytskii neural operator: a nonlinear model reduction method for parametrized partial
   differential equations", arXiv:2511.07684v2, https://arxiv.org/abs/2511.07684. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.CircularConvolution
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.SpecialFunctions.SigmoidRegularity
import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus
import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.ResidualStability
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Neural Network Activation Functions, Feedforward MLPs, and Parameter Counts

This module formalizes Remark 1 (`Chaptermodel.tex`, lines 429–435) and Appendix A
(`si.tex`, `sec:implementation`, lines 10–16) of Li, Bespalov, and Li (`arXiv:2511.07684v2`),
building directly on canonical `Mathlib` and `PaperLib` activation and feedforward network
definitions (`Real.relu`, `Real.leakyRelu`, `Real.sigmoid`, `Real.tanh`, `NeuralNetwork.swish`,
  `Real.softplus`, `EuclideanSpace.compMap`, `NeuralNetwork.ANNChain`, `NeuralNetwork.ANN`, and
  `NeuralNetwork.ANN.singleHiddenLayer`):

* global and local Lipschitz continuity of all six Remark 1 activations (`Real.relu`,
  unrestricted-slope `Real.leakyRelu α`, `Real.sigmoid`, `Real.tanh`, `NeuralNetwork.swish`, and
  `Real.softplus`),
* off-kink differentiability of `Real.relu` and `Real.leakyRelu α` away from `0`,
* `LocallyLipschitz` and `ContDiff` stability for `EuclideanSpace.compMap`, continuous affine
  layers, `NeuralNetwork.multidimAct`, `NeuralNetwork.ANNChain.realize`,
  `NeuralNetwork.ANN.realize`, `NeuralNetwork.ANN.realizeEuclidVec`, and
  `NeuralNetwork.ANN.realizeEuclidScalar`,
* Remark 1 regularity for single-hidden-layer MLPs `oneHiddenLayerMlp` in **both** the spatial
  input `z` (Proposition 1 / Proposition 2(1)) and the trainable weight/bias parameters
  `θ = (W₁, b₁, W₂, b₂)` (Proposition 2(2)) — covering `ContDiff` smoothness, joint
  `LocallyLipschitz` regularity in `(θ, z)`, parameter differentiability for smooth activations,
  and off-kink spatial and parameter differentiability for `Real.relu` and `Real.leakyRelu α` —
  together with an exact realization bridge to `NeuralNetwork.ANN.singleHiddenLayer`, and
* exact `NeuralNetwork.ANN.paramCount` dimensions `5 * r + 11` for the reconstruction MLP and
  `100 * d_μ + 505 * r + 31511` for the 4-hidden-layer hypernetwork (`si.tex`, lines 13–16).

## Main declarations

* `Papers.«arxiv-2511.07684».relu_locallyLipschitz`, `leakyRelu_lipschitzWith`,
  `leakyRelu_locallyLipschitz`, `sigmoid_lipschitzWith`, `sigmoid_locallyLipschitz`,
  `deriv_tanh`, `tanh_lipschitzWith`, `tanh_locallyLipschitz`, `swish_lipschitzWith`,
  `swish_locallyLipschitz`, `softplus_locallyLipschitz`: Remark 1 scalar activation bounds.
* `Papers.«arxiv-2511.07684».compMap_locallyLipschitz`, `compMap_contDiff`,
  `affineLayer_lipschitzWith`, `affineLayer_locallyLipschitz`, `annChain_locallyLipschitz`,
  `ann_locallyLipschitz`, `ann_realizeEuclidVec_locallyLipschitz`,
  `ann_realizeEuclidScalar_locallyLipschitz`: layerwise and multi-layer `NeuralNetwork.ANN`
  regularity.
* `Papers.«arxiv-2511.07684».oneHiddenLayerMlp`, `oneHiddenLayerMlp_eq_ann_realizeEuclidScalar`,
  `oneHiddenLayerMlp_locallyLipschitz`, `oneHiddenLayerMlp_contDiff`,
  `oneHiddenLayerMlp_contDiff_joint`, `oneHiddenLayerMlp_differentiable_param`,
  `oneHiddenLayerMlp_locallyLipschitz_joint`,
  `oneHiddenLayerMlp_differentiableAt_param_of_forall_differentiableAt`,
  `oneHiddenLayerMlp_relu_differentiableAt_param`,
  `oneHiddenLayerMlp_leakyRelu_differentiableAt_param`: Remark 1 spatial, parameter, and off-kink
  regularity for single-hidden-layer MLPs.
* `Papers.«arxiv-2511.07684».reconstructionMlpParamCount_eq`,
  `Papers.«arxiv-2511.07684».hypernet_paramCount_eq`: Appendix A `ANN.paramCount` theorems.
* `Papers.«arxiv-2511.07684».ann_nonvacuous`: joint non-vacuity witness for ReLU and Swish ANNs.

## Source correspondence

* `Chaptermodel.tex`, Section 3.1, Remark 1 (lines 429–435).
* `si.tex`, Appendix A (`sec:implementation`, lines 10–16).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_07684

open scoped NNReal Topology

section Activations

/-- ReLU (`Real.relu`) is locally Lipschitz on `ℝ`. -/
theorem relu_locallyLipschitz : LocallyLipschitz Real.relu :=
  Real.lipschitzWith_relu.locallyLipschitz

/-- ReLU (`Real.relu`) is differentiable at every nonzero real number. -/
theorem relu_differentiableAt_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ Real.relu x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : Real.relu =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℝ) := by
      refine Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun y hy => ?_
      exact Real.relu_of_nonpos (le_of_lt hy)
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
  · have hev : Real.relu =ᶠ[𝓝 x] id := by
      refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun y hy => ?_
      exact Real.relu_of_nonneg (le_of_lt hy)
    exact differentiableAt_id.congr_of_eventuallyEq hev

/-- Leaky ReLU (`Real.leakyRelu α`) with unrestricted slope `α : ℝ` is globally
`max |α| 1`-Lipschitz on `ℝ`. -/
theorem leakyRelu_lipschitzWith (α : ℝ) :
    LipschitzWith ⟨max |α| 1, le_trans zero_le_one (le_max_right _ _)⟩ (Real.leakyRelu α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.leakyRelu_def, Real.leakyRelu_def,
    max_comm x (α * x), max_comm y (α * y)]
  have h1 : |max (α * x) x - max (α * y) y| ≤ max |α * x - α * y| |x - y| := by
    rcases le_total (α * x) x with hx | hx <;> rcases le_total (α * y) y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
      exact le_max_right _ _
    · rw [max_eq_right hx, max_eq_left hy]
      rcases le_total 0 (x - α * y) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact le_trans (by linarith) ((le_abs_self (x - y)).trans (le_max_right _ _))
      · rw [abs_of_nonpos hneg]
        calc
          -(x - α * y) = α * y - x := by ring
          _ ≤ α * y - α * x := by linarith
          _ ≤ |α * x - α * y| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          _ ≤ max |α * x - α * y| |x - y| := le_max_left _ _
    · rw [max_eq_left hx, max_eq_right hy]
      rcases le_total 0 (α * x - y) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        calc
          α * x - y ≤ α * x - α * y := by linarith
          _ ≤ |α * x - α * y| := le_abs_self _
          _ ≤ max |α * x - α * y| |x - y| := le_max_left _ _
      · rw [abs_of_nonpos hneg]
        calc
          -(α * x - y) = y - α * x := by ring
          _ ≤ y - x := by linarith
          _ ≤ |x - y| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          _ ≤ max |α * x - α * y| |x - y| := le_max_right _ _
    · rw [max_eq_left hx, max_eq_left hy]
      exact le_max_left _ _
  refine h1.trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · calc
      |x - y| = 1 * |x - y| := (one_mul _).symm
      _ ≤ max |α| 1 * |x - y| :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Leaky ReLU (`Real.leakyRelu α`) is locally Lipschitz on `ℝ` for every `α : ℝ`. -/
theorem leakyRelu_locallyLipschitz (α : ℝ) : LocallyLipschitz (Real.leakyRelu α) :=
  (leakyRelu_lipschitzWith α).locallyLipschitz

/-- Leaky ReLU (`Real.leakyRelu α`) is differentiable at every nonzero point `x ≠ 0` for any
slope `α : ℝ`. -/
theorem leakyRelu_differentiableAt_of_ne_zero (α : ℝ) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (Real.leakyRelu α) x := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hev : Real.leakyRelu α =ᶠ[𝓝 x] fun t : ℝ => α * t := by
        refine Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun t ht => ?_
        have ht' : t < 0 := ht
        rw [Real.leakyRelu_def, max_eq_right]
        nlinarith
      exact (differentiableAt_const α |>.mul differentiableAt_id).congr_of_eventuallyEq hev
    · have hev : Real.leakyRelu α =ᶠ[𝓝 x] id := by
        refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun t ht => ?_
        have ht' : 0 < t := ht
        dsimp only [id]
        rw [Real.leakyRelu_def, max_eq_left]
        nlinarith
      exact differentiableAt_id.congr_of_eventuallyEq hev
  · have heq : Real.leakyRelu 1 = id := by
      ext t
      rw [Real.leakyRelu_def, one_mul, max_self]
      rfl
    rw [heq]
    exact differentiableAt_id
  · rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hev : Real.leakyRelu α =ᶠ[𝓝 x] id := by
        refine Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun t ht => ?_
        have ht' : t < 0 := ht
        dsimp only [id]
        rw [Real.leakyRelu_def, max_eq_left]
        nlinarith
      exact differentiableAt_id.congr_of_eventuallyEq hev
    · have hev : Real.leakyRelu α =ᶠ[𝓝 x] fun t : ℝ => α * t := by
        refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun t ht => ?_
        have ht' : 0 < t := ht
        rw [Real.leakyRelu_def, max_eq_right]
        nlinarith
      exact (differentiableAt_const α |>.mul differentiableAt_id).congr_of_eventuallyEq hev

/-- Logistic sigmoid (`Real.sigmoid`) is globally `(1/4)`-Lipschitz on `ℝ`. -/
theorem sigmoid_lipschitzWith : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid :=
  Real.lipschitzWith_sigmoid

/-- Logistic sigmoid (`Real.sigmoid`) is locally Lipschitz on `ℝ`. -/
theorem sigmoid_locallyLipschitz : LocallyLipschitz Real.sigmoid :=
  sigmoid_lipschitzWith.locallyLipschitz

/-- Derivative formula `deriv Real.tanh x = 1 - Real.tanh x ^ 2`. -/
theorem deriv_tanh (x : ℝ) : deriv Real.tanh x = 1 - Real.tanh x ^ 2 :=
  Real.deriv_tanh_eq_one_sub_sq x

/-- Hyperbolic tangent (`Real.tanh`) is globally `1`-Lipschitz on `ℝ`. -/
theorem tanh_lipschitzWith : LipschitzWith 1 Real.tanh :=
  Real.lipschitzWith_tanh

/-- Hyperbolic tangent (`Real.tanh`) is locally Lipschitz on `ℝ`. -/
theorem tanh_locallyLipschitz : LocallyLipschitz Real.tanh :=
  tanh_lipschitzWith.locallyLipschitz

/-- Swish / SiLU (`NeuralNetwork.swish`) is globally `(6 / 5)`-Lipschitz on `ℝ`. -/
theorem swish_lipschitzWith : LipschitzWith (6 / 5 : ℝ≥0) NeuralNetwork.swish :=
  PaperLib.NeuralNetwork.lipschitzWith_swish

/-- Swish / SiLU (`NeuralNetwork.swish`) is locally Lipschitz on `ℝ`. -/
theorem swish_locallyLipschitz : LocallyLipschitz NeuralNetwork.swish :=
  swish_lipschitzWith.locallyLipschitz

/-- Softplus (`Real.softplus`) is locally Lipschitz on `ℝ`. -/
theorem softplus_locallyLipschitz : LocallyLipschitz Real.softplus :=
  Real.lipschitzWith_softplus.locallyLipschitz

end Activations

section EuclideanLayers

private lemma locallyLipschitz_prodMk {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {f : α → β} {g : α → γ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz fun x => (f x, g x) := by
  intro x
  rcases hf x with ⟨Kf, sf, hsf, hlipf⟩
  rcases hg x with ⟨Kg, sg, hsg, hlipg⟩
  refine ⟨max Kf Kg, sf ∩ sg, Filter.inter_mem hsf hsg, ?_⟩
  intro y hy z hz
  rw [Prod.edist_eq, ENNReal.coe_max, max_mul]
  refine max_le_max ?_ ?_
  · refine (hlipf hy.1 hz.1).trans ?_
    gcongr
  · refine (hlipg hy.2 hz.2).trans ?_
    gcongr

private lemma locallyLipschitz_fst {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] : LocallyLipschitz (Prod.fst : α × β → α) :=
  LipschitzWith.locallyLipschitz (K := 1) fun x y => by
    rw [ENNReal.coe_one, one_mul, Prod.edist_eq]
    exact le_max_left (edist x.1 y.1) (edist x.2 y.2)

private lemma locallyLipschitz_snd {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] : LocallyLipschitz (Prod.snd : α × β → β) :=
  LipschitzWith.locallyLipschitz (K := 1) fun x y => by
    rw [ENNReal.coe_one, one_mul, Prod.edist_eq]
    exact le_max_right (edist x.1 y.1) (edist x.2 y.2)

private lemma locallyLipschitz_add_fn {α E : Type*} [PseudoEMetricSpace α]
    [SeminormedAddCommGroup E] {f g : α → E}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz fun x => f x + g x := by
  have hadd : LocallyLipschitz (fun p : E × E => p.1 + p.2) := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y => ?_).locallyLipschitz
    rw [dist_eq_norm, Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    have h1 : ‖x.1 - y.1‖ ≤ max (dist x.1 y.1) (dist x.2 y.2) := by
      rw [← dist_eq_norm]
      exact le_max_left _ _
    have h2 : ‖x.2 - y.2‖ ≤ max (dist x.1 y.1) (dist x.2 y.2) := by
      rw [← dist_eq_norm]
      exact le_max_right _ _
    calc
      ‖(x.1 + x.2) - (y.1 + y.2)‖ = ‖(x.1 - y.1) + (x.2 - y.2)‖ := by rw [add_sub_add_comm]
      _ ≤ ‖x.1 - y.1‖ + ‖x.2 - y.2‖ := norm_add_le _ _
      _ ≤ max (dist x.1 y.1) (dist x.2 y.2) + max (dist x.1 y.1) (dist x.2 y.2) :=
        add_le_add h1 h2
  exact hadd.comp (locallyLipschitz_prodMk hf hg)

private lemma locallyLipschitz_clm_apply {α E F : Type*} [PseudoEMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → E →L[ℝ] F} {g : α → E}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz fun x => f x (g x) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).contDiff
    (n := 1)).locallyLipschitz.comp (locallyLipschitz_prodMk hf hg)

/-- Componentwise application `EuclideanSpace.compMap act` of a locally Lipschitz scalar function
is locally Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
theorem compMap_locallyLipschitz {m : ℕ} {act : ℝ → ℝ} (hact : LocallyLipschitz act) :
    LocallyLipschitz (EuclideanSpace.compMap act :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (LipschitzWith.of_dist_le_mul (K := 0) fun x y => by
      have hxy : x = y := Subsingleton.elim x y
      simp [hxy]).locallyLipschitz
  · have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    intro z
    have hcoord_ex : ∀ i : Fin m, ∃ K : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
        LipschitzOnWith K act (Metric.ball (z i) δ) := by
      intro i
      rcases hact (z i) with ⟨K, s, hs, hlip⟩
      rcases Metric.mem_nhds_iff.mp hs with ⟨δ, hδ, hsub⟩
      exact ⟨K, δ, hδ, hlip.mono hsub⟩
    choose K_i δ_i hδ_pos hlip_i using hcoord_ex
    let K : ℝ≥0 := Finset.univ.sup K_i
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_i
    have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hδ_pos i
    refine ⟨K, Metric.ball z δ, Metric.ball_mem_nhds z hδ, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hball : ∀ i : Fin m, x i ∈ Metric.ball (z i) (δ_i i) ∧
        y i ∈ Metric.ball (z i) (δ_i i) := by
      intro i
      have hle : δ ≤ δ_i i := Finset.inf'_le _ (Finset.mem_univ i)
      have hx' : dist (x i) (z i) < δ_i i :=
        lt_of_lt_of_le (lt_of_le_of_lt (PiLp.norm_apply_le (x - z) i) (Metric.mem_ball.mp hx)) hle
      have hy' : dist (y i) (z i) < δ_i i :=
        lt_of_lt_of_le (lt_of_le_of_lt (PiLp.norm_apply_le (y - z) i) (Metric.mem_ball.mp hy)) hle
      exact ⟨Metric.mem_ball.mpr hx', Metric.mem_ball.mpr hy'⟩
    have hsq : ∑ i : Fin m, dist (act (x i)) (act (y i)) ^ 2 ≤
        ∑ i : Fin m, ((K : ℝ) * dist (x i) (y i)) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi1 : dist (act (x i)) (act (y i)) ≤ (K_i i : ℝ) * dist (x i) (y i) :=
        (hlip_i i).dist_le_mul (x i) (hball i).1 (y i) (hball i).2
      have hKi : (K_i i : ℝ) ≤ (K : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))
      have hi : dist (act (x i)) (act (y i)) ≤ (K : ℝ) * dist (x i) (y i) :=
        hi1.trans (mul_le_mul_of_nonneg_right hKi dist_nonneg)
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)]
        exact hi)
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp only [EuclideanSpace.compMap_apply]
    calc
      Real.sqrt (∑ i : Fin m, dist (act (x i)) (act (y i)) ^ 2)
        ≤ Real.sqrt (∑ i : Fin m, ((K : ℝ) * dist (x i) (y i)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((K : ℝ) ^ 2 * ∑ i : Fin m, dist (x i) (y i) ^ 2) := by
        congr 1
        simp only [mul_pow, Finset.mul_sum]
      _ = (K : ℝ) * Real.sqrt (∑ i : Fin m, dist (x i) (y i) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K.coe_nonneg]

/-- Componentwise application `EuclideanSpace.compMap act` of a `C^k` scalar activation is `C^k`
smooth on `EuclideanSpace ℝ (Fin m)`. -/
theorem compMap_contDiff {m : ℕ} {act : ℝ → ℝ} {k : WithTop ℕ∞} (hact : ContDiff ℝ k act) :
    ContDiff ℝ k (EuclideanSpace.compMap act :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  have heq : (EuclideanSpace.compMap act :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap ∘
        fun w => fun i => act (w i) := by
    ext w i
    rfl
  rw [heq]
  refine (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.contDiff.comp ?_
  refine contDiff_pi.mpr fun i => hact.comp ?_
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap).contDiff

/-- An affine layer `z ↦ W z + b` with continuous linear map `W` and bias `b` is globally
`‖W‖₊`-Lipschitz. -/
theorem affineLayer_lipschitzWith {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (W : E →L[ℝ] F) (b : F) :
    LipschitzWith ‖W‖₊ (fun z : E => W z + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
  exact W.le_opNorm (x - y)

/-- An affine layer `z ↦ W z + b` is locally Lipschitz. -/
theorem affineLayer_locallyLipschitz {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (W : E →L[ℝ] F) (b : F) :
    LocallyLipschitz (fun z : E => W z + b) :=
  (affineLayer_lipschitzWith W b).locallyLipschitz

/-- Coordinatewise `NeuralNetwork.multidimAct a` is locally Lipschitz whenever `a` is locally
Lipschitz. -/
theorem multidimAct_locallyLipschitz {d : ℕ} {a : ℝ → ℝ} (ha : LocallyLipschitz a) :
    LocallyLipschitz (NeuralNetwork.multidimAct a (d := d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (LipschitzWith.of_dist_le_mul (K := 0) fun x y => by
      have hxy : x = y := Subsingleton.elim x y
      simp [hxy]).locallyLipschitz
  · have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    intro z
    have hcoord_ex : ∀ i : Fin d, ∃ K : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
        LipschitzOnWith K a (Metric.ball (z i) δ) := by
      intro i
      rcases ha (z i) with ⟨K, s, hs, hlip⟩
      rcases Metric.mem_nhds_iff.mp hs with ⟨δ, hδ, hsub⟩
      exact ⟨K, δ, hδ, hlip.mono hsub⟩
    choose K_i δ_i hδ_pos hlip_i using hcoord_ex
    let K : ℝ≥0 := Finset.univ.sup K_i
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_i
    have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hδ_pos i
    refine ⟨K, Metric.ball z δ, Metric.ball_mem_nhds z hδ, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
    intro i
    have hle : δ ≤ δ_i i := Finset.inf'_le _ (Finset.mem_univ i)
    have hx' : x i ∈ Metric.ball (z i) (δ_i i) :=
      Metric.mem_ball.mpr ((dist_le_pi_dist x z i).trans_lt (Metric.mem_ball.mp hx) |>.trans_le hle)
    have hy' : y i ∈ Metric.ball (z i) (δ_i i) :=
      Metric.mem_ball.mpr ((dist_le_pi_dist y z i).trans_lt (Metric.mem_ball.mp hy) |>.trans_le hle)
    calc
      dist (a (x i)) (a (y i)) ≤ (K_i i : ℝ) * dist (x i) (y i) :=
        (hlip_i i).dist_le_mul (x i) hx' (y i) hy'
      _ ≤ (K : ℝ) * dist x y := by
        refine mul_le_mul (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i)))
          (dist_le_pi_dist x y i) dist_nonneg K.coe_nonneg

/-- **Remark 1 (`Chaptermodel.tex`, lines 429–435):** Any multi-layer `NeuralNetwork.ANNChain`
realization with a locally Lipschitz activation `a` (such as `Real.relu`, `Real.leakyRelu α`,
`Real.sigmoid`, `Real.tanh`, `NeuralNetwork.swish`, or `Real.softplus`) is locally Lipschitz. -/
theorem annChain_locallyLipschitz {m n : ℕ} (c : NeuralNetwork.ANNChain m n) {a : ℝ → ℝ}
    (ha : LocallyLipschitz a) : LocallyLipschitz (c.realize a) := by
  induction c with
  | single L =>
    exact (L.contDiff_eval (k := 1)).locallyLipschitz
  | cons head tail ih =>
    exact ih.comp ((multidimAct_locallyLipschitz ha).comp
      (head.contDiff_eval (k := 1)).locallyLipschitz)

/-- Any multi-layer `NeuralNetwork.ANN` coordinate realization with a locally Lipschitz activation
`a` is locally Lipschitz. -/
theorem ann_locallyLipschitz (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : LocallyLipschitz a) :
    LocallyLipschitz (Φ.realize a) :=
  annChain_locallyLipschitz Φ.chain ha

/-- Any multi-layer `NeuralNetwork.ANN` Euclidean vector realization with a locally Lipschitz
activation `a` is locally Lipschitz. -/
theorem ann_realizeEuclidVec_locallyLipschitz (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : LocallyLipschitz a) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    LocallyLipschitz (Φ.realizeEuclidVec a hin hout) := by
  have heq : Φ.realizeEuclidVec a hin hout =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap ∘
        (NeuralNetwork.castVec hout.symm) ∘ (Φ.realize a) ∘ (NeuralNetwork.castVec hin) ∘
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap := rfl
  rw [heq]
  have hto : LocallyLipschitz
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.contDiff
      (n := 1)).locallyLipschitz
  have hof : LocallyLipschitz (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap.contDiff (n := 1)).locallyLipschitz
  have hcastOut : LocallyLipschitz (NeuralNetwork.castVec hout.symm) :=
    (NeuralNetwork.contDiff_castVec hout.symm (k := 1)).locallyLipschitz
  have hcastIn : LocallyLipschitz (NeuralNetwork.castVec hin) :=
    (NeuralNetwork.contDiff_castVec hin (k := 1)).locallyLipschitz
  exact hto.comp (hcastOut.comp ((ann_locallyLipschitz Φ ha).comp (hcastIn.comp hof)))

/-- Any multi-layer `NeuralNetwork.ANN` Euclidean scalar realization with a locally Lipschitz
activation `a` is locally Lipschitz. -/
theorem ann_realizeEuclidScalar_locallyLipschitz (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : LocallyLipschitz a) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    LocallyLipschitz (Φ.realizeEuclidScalar a hin hout) := by
  have heq : Φ.realizeEuclidScalar a hin hout =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ∘
        (NeuralNetwork.castVec hout.symm) ∘ (Φ.realize a) ∘ (NeuralNetwork.castVec hin) ∘
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap := rfl
  rw [heq]
  have hproj : LocallyLipschitz
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff
      (n := 1)).locallyLipschitz
  have hof : LocallyLipschitz (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap.contDiff (n := 1)).locallyLipschitz
  have hcastOut : LocallyLipschitz (NeuralNetwork.castVec hout.symm) :=
    (NeuralNetwork.contDiff_castVec hout.symm (k := 1)).locallyLipschitz
  have hcastIn : LocallyLipschitz (NeuralNetwork.castVec hin) :=
    (NeuralNetwork.contDiff_castVec hin (k := 1)).locallyLipschitz
  exact hproj.comp (hcastOut.comp ((ann_locallyLipschitz Φ ha).comp (hcastIn.comp hof)))

end EuclideanLayers

section SingleHiddenLayerMLP

/-- Single-hidden-layer feedforward neural network
`h(z; W₁, b₁, W₂, b₂) = W₂(compMap act (W₁ z + b₁)) + b₂`
with `r` inputs, `m` hidden neurons, and `1` scalar output (`e:sol_rec`, `si.tex`). -/
noncomputable def oneHiddenLayerMlp {r m : ℕ} (act : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) : ℝ :=
  W₂ (EuclideanSpace.compMap act (W₁ z + b₁)) + b₂

theorem oneHiddenLayerMlp_def {r m : ℕ} (act : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) :
    oneHiddenLayerMlp act W₁ b₁ W₂ b₂ z =
      W₂ (EuclideanSpace.compMap act (W₁ z + b₁)) + b₂ := by
  unfold oneHiddenLayerMlp
  rfl

/-- Exact bridge equating `oneHiddenLayerMlp` to the canonical two-layer Euclidean scalar network
realization `NeuralNetwork.ANN.singleHiddenLayer`. -/
theorem oneHiddenLayerMlp_eq_ann_realizeEuclidScalar {r m : ℕ} (act : ℝ → ℝ)
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) :
    oneHiddenLayerMlp act W₁ b₁ W₂ b₂ z =
      (NeuralNetwork.ANN.singleHiddenLayer
        (Matrix.of fun i j => W₁ (EuclideanSpace.single j 1) i)
        b₁.ofLp (fun j => W₂ (EuclideanSpace.single j 1)) b₂).realizeEuclidScalar
        act rfl rfl z := by
  rw [oneHiddenLayerMlp_def, NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
  have hz : z = ∑ j : Fin r, z j • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro k _ hkj
      simp [EuclideanSpace.single, hkj.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hlin₁ : ∀ i : Fin m, (W₁ z + b₁) i =
      ((Matrix.of fun i j => W₁ (EuclideanSpace.single j 1) i).mulVec z.ofLp) i + b₁.ofLp i := by
    intro i
    calc
      (W₁ z + b₁) i = (W₁ (∑ j : Fin r, z j • EuclideanSpace.single j (1 : ℝ))) i + b₁.ofLp i := by
        conv_lhs => rw [hz]
        rfl
      _ = (∑ j : Fin r, z j • W₁ (EuclideanSpace.single j (1 : ℝ))) i + b₁.ofLp i := by
        rw [map_sum]
        congr 1
        refine congrFun (congrArg WithLp.ofLp ?_) i
        refine Finset.sum_congr rfl fun j _ => map_smul W₁ (z j) _
      _ = (∑ j : Fin r, W₁ (EuclideanSpace.single j (1 : ℝ)) i * z j) + b₁.ofLp i := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = ((Matrix.of fun i j => W₁ (EuclideanSpace.single j 1) i).mulVec z.ofLp) i +
            b₁.ofLp i := by
        simp [Matrix.mulVec, dotProduct]
  let y : EuclideanSpace ℝ (Fin m) := EuclideanSpace.compMap act (W₁ z + b₁)
  have hy : y = ∑ k : Fin m, y k • EuclideanSpace.single k (1 : ℝ) := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro j _ hjk
      simp [EuclideanSpace.single, hjk.symm]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  calc
    W₂ y + b₂ = W₂ (∑ k : Fin m, y k • EuclideanSpace.single k (1 : ℝ)) + b₂ := by
      conv_lhs => rw [hy]
    _ = (∑ k : Fin m, W₂ (EuclideanSpace.single k (1 : ℝ)) * y k) + b₂ := by
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = ∑ k : Fin m, W₂ (EuclideanSpace.single k (1 : ℝ)) *
          act (((Matrix.of fun i j => W₁ (EuclideanSpace.single j 1) i).mulVec z.ofLp) k +
            b₁.ofLp k) + b₂ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [y]
      rw [EuclideanSpace.compMap_apply, hlin₁ k]

/-- Any single-hidden-layer MLP with a locally Lipschitz activation (Proposition 1, Remark 1) is
locally Lipschitz in its spatial input `z ∈ ℝ^r`. -/
theorem oneHiddenLayerMlp_locallyLipschitz {r m : ℕ} {act : ℝ → ℝ}
    (hact : LocallyLipschitz act)
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ) :
    LocallyLipschitz (oneHiddenLayerMlp act W₁ b₁ W₂ b₂) := by
  have heq : oneHiddenLayerMlp act W₁ b₁ W₂ b₂ =
      (fun y => W₂ y + b₂) ∘ (EuclideanSpace.compMap act) ∘ (fun z => W₁ z + b₁) := by
    ext z
    exact oneHiddenLayerMlp_def act W₁ b₁ W₂ b₂ z
  rw [heq]
  exact (affineLayer_locallyLipschitz W₂ b₂).comp
    ((compMap_locallyLipschitz hact).comp (affineLayer_locallyLipschitz W₁ b₁))

/-- Any single-hidden-layer MLP with a `C^k` smooth activation (such as `Real.sigmoid`,
`Real.tanh`, `NeuralNetwork.swish`, or `Real.softplus`) is `C^k` smooth in its spatial input
`z ∈ ℝ^r`. -/
theorem oneHiddenLayerMlp_contDiff {r m : ℕ} {act : ℝ → ℝ} {k : WithTop ℕ∞}
    (hact : ContDiff ℝ k act)
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ) :
    ContDiff ℝ k (oneHiddenLayerMlp act W₁ b₁ W₂ b₂) := by
  have heq : oneHiddenLayerMlp act W₁ b₁ W₂ b₂ =
      (fun y => W₂ y + b₂) ∘ (EuclideanSpace.compMap act) ∘ (fun z => W₁ z + b₁) := by
    ext z
    exact oneHiddenLayerMlp_def act W₁ b₁ W₂ b₂ z
  rw [heq]
  exact (W₂.contDiff.add contDiff_const).comp
    ((compMap_contDiff hact).comp (W₁.contDiff.add contDiff_const))

/-- **Remark 1 (Joint Smoothness in Parameters and Spatial Input):** Any single-hidden-layer MLP
with a `C^k` smooth activation (`Real.sigmoid`, `Real.tanh`, `NeuralNetwork.swish`,
`Real.softplus`) is jointly `C^k` smooth in `((W₁, b₁, W₂, b₂), z)`. -/
theorem oneHiddenLayerMlp_contDiff_joint {r m : ℕ} {act : ℝ → ℝ} {k : WithTop ℕ∞}
    (hact : ContDiff ℝ k act) :
    ContDiff ℝ k
      (fun p : ((EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ) ×
          EuclideanSpace ℝ (Fin r) =>
        oneHiddenLayerMlp act p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  let P := (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
    EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ
  have h1 : ContDiff ℝ k fun p : P × EuclideanSpace ℝ (Fin r) => p.1.1 p.2 + p.1.2.1 :=
    ((contDiff_fst.comp contDiff_fst).clm_apply contDiff_snd).add
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have hhidden : ContDiff ℝ k
      fun p : P × EuclideanSpace ℝ (Fin r) => EuclideanSpace.compMap act (p.1.1 p.2 + p.1.2.1) :=
    (compMap_contDiff hact).comp h1
  have hW2 : ContDiff ℝ k
      fun p : P × EuclideanSpace ℝ (Fin r) => p.1.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hb2 : ContDiff ℝ k
      fun p : P × EuclideanSpace ℝ (Fin r) => p.1.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  exact (hW2.clm_apply hhidden).add hb2

/-- **Remark 1 (Parameter Differentiability):** For any globally differentiable activation `act`
(such as `Real.sigmoid`, `Real.tanh`, `NeuralNetwork.swish`, or `Real.softplus`) and any fixed
spatial input `z`, `oneHiddenLayerMlp act · · · · z` is differentiable everywhere with respect to
the parameters `(W₁, b₁, W₂, b₂)` (supporting Proposition 2(2)). -/
theorem oneHiddenLayerMlp_differentiable_param {r m : ℕ} {act : ℝ → ℝ}
    (hact : Differentiable ℝ act) (z : EuclideanSpace ℝ (Fin r)) :
    Differentiable ℝ
      (fun θ : (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ =>
        oneHiddenLayerMlp act θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 z) := by
  let P := (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
    EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ
  have h1 : Differentiable ℝ fun θ : P => θ.1 z + θ.2.1 :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) z).differentiable.comp
      differentiable_fst).add (differentiable_fst.comp differentiable_snd)
  have hcoords : Differentiable ℝ fun θ : P => fun i : Fin m => act ((θ.1 z + θ.2.1) i) := by
    refine differentiable_pi.mpr fun i => hact.comp ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap).differentiable.comp h1
  have hhidden : Differentiable ℝ fun θ : P => EuclideanSpace.compMap act (θ.1 z + θ.2.1) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.differentiable.comp hcoords
  have hW2 : Differentiable ℝ fun θ : P => θ.2.2.1 :=
    differentiable_fst.comp (differentiable_snd.comp differentiable_snd)
  have hb2 : Differentiable ℝ fun θ : P => θ.2.2.2 :=
    differentiable_snd.comp (differentiable_snd.comp differentiable_snd)
  exact (hW2.clm_apply hhidden).add hb2

/-- **Remark 1 (Joint Local Lipschitz Regularity):** Any single-hidden-layer MLP with a locally
Lipschitz activation (including `Real.relu` and `Real.leakyRelu α`) is jointly locally Lipschitz
in `((W₁, b₁, W₂, b₂), z)`. -/
theorem oneHiddenLayerMlp_locallyLipschitz_joint {r m : ℕ} {act : ℝ → ℝ}
    (hact : LocallyLipschitz act) :
    LocallyLipschitz
      (fun p : ((EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ) ×
          EuclideanSpace ℝ (Fin r) =>
        oneHiddenLayerMlp act p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  let P := (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
    EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ
  have heq : (fun p : P × EuclideanSpace ℝ (Fin r) =>
      oneHiddenLayerMlp act p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) =
      fun p => p.1.2.2.1 (EuclideanSpace.compMap act (p.1.1 p.2 + p.1.2.1)) + p.1.2.2.2 :=
    funext fun p => oneHiddenLayerMlp_def act p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
  rw [heq]
  have hW1 : LocallyLipschitz fun p : P × EuclideanSpace ℝ (Fin r) => p.1.1 :=
    locallyLipschitz_fst.comp locallyLipschitz_fst
  have hz : LocallyLipschitz fun p : P × EuclideanSpace ℝ (Fin r) => p.2 :=
    locallyLipschitz_snd
  have hW1_z : LocallyLipschitz fun p : P × EuclideanSpace ℝ (Fin r) => p.1.1 p.2 :=
    locallyLipschitz_clm_apply hW1 hz
  have hb1 : LocallyLipschitz fun p : P × EuclideanSpace ℝ (Fin r) => p.1.2.1 :=
    locallyLipschitz_fst.comp (locallyLipschitz_snd.comp locallyLipschitz_fst)
  have hhidden : LocallyLipschitz fun p : P × EuclideanSpace ℝ (Fin r) =>
      EuclideanSpace.compMap act (p.1.1 p.2 + p.1.2.1) :=
    (compMap_locallyLipschitz hact).comp (locallyLipschitz_add_fn hW1_z hb1)
  have hW2 : LocallyLipschitz fun p : P × EuclideanSpace ℝ (Fin r) => p.1.2.2.1 :=
    locallyLipschitz_fst.comp (locallyLipschitz_snd.comp
      (locallyLipschitz_snd.comp locallyLipschitz_fst))
  have hW2_h : LocallyLipschitz fun p : P × EuclideanSpace ℝ (Fin r) =>
      p.1.2.2.1 (EuclideanSpace.compMap act (p.1.1 p.2 + p.1.2.1)) :=
    locallyLipschitz_clm_apply hW2 hhidden
  have hb2 : LocallyLipschitz fun p : P × EuclideanSpace ℝ (Fin r) => p.1.2.2.2 :=
    locallyLipschitz_snd.comp (locallyLipschitz_snd.comp
      (locallyLipschitz_snd.comp locallyLipschitz_fst))
  exact locallyLipschitz_add_fn hW2_h hb2

/-- **Remark 1 (Off-Kink Parameter Differentiability):** Fix spatial input `z` and parameters
`(W₁, b₁, W₂, b₂)`. Whenever `act` is differentiable at every hidden pre-activation `(W₁ z + b₁) j`,
`oneHiddenLayerMlp act · · · · z` is differentiable in `(W₁, b₁, W₂, b₂)` at `(W₁, b₁, W₂, b₂)`. -/
theorem oneHiddenLayerMlp_differentiableAt_param_of_forall_differentiableAt
    {r m : ℕ} {act : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r))
    (hact : ∀ j : Fin m, DifferentiableAt ℝ act ((W₁ z + b₁) j)) :
    DifferentiableAt ℝ
      (fun θ : (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ =>
        oneHiddenLayerMlp act θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 z)
      (W₁, b₁, W₂, b₂) := by
  let P := (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
    EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ
  let θ₀ : P := (W₁, b₁, W₂, b₂)
  have h1 : DifferentiableAt ℝ (fun θ : P => θ.1 z + θ.2.1) θ₀ :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) z).differentiableAt.comp
      θ₀ differentiableAt_fst).add (differentiableAt_fst.comp θ₀ differentiableAt_snd)
  have hcoords : DifferentiableAt ℝ
      (fun θ : P => fun j : Fin m => act ((θ.1 z + θ.2.1) j)) θ₀ := by
    refine differentiableAt_pi.mpr fun j => (hact j).comp θ₀ ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap).differentiableAt.comp θ₀ h1
  have hhidden : DifferentiableAt ℝ
      (fun θ : P => EuclideanSpace.compMap act (θ.1 z + θ.2.1)) θ₀ :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
      θ₀ hcoords
  have hW2 : DifferentiableAt ℝ (fun θ : P => θ.2.2.1) θ₀ :=
    differentiableAt_fst.comp θ₀ (differentiableAt_snd.comp θ₀ differentiableAt_snd)
  have hb2 : DifferentiableAt ℝ (fun θ : P => θ.2.2.2) θ₀ :=
    differentiableAt_snd.comp θ₀ (differentiableAt_snd.comp θ₀ differentiableAt_snd)
  exact (hW2.clm_apply hhidden).add hb2

/-- **Remark 1 (Off-Kink Spatial Differentiability):** Whenever `act` is differentiable at every
hidden pre-activation `(W₁ z + b₁) j`, `z' ↦ oneHiddenLayerMlp act W₁ b₁ W₂ b₂ z'` is
differentiable at `z`. -/
theorem oneHiddenLayerMlp_differentiableAt_of_forall_differentiableAt
    {r m : ℕ} {act : ℝ → ℝ}
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r))
    (hact : ∀ j : Fin m, DifferentiableAt ℝ act ((W₁ z + b₁) j)) :
    DifferentiableAt ℝ (oneHiddenLayerMlp act W₁ b₁ W₂ b₂) z := by
  have h1 : DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin r) => W₁ z' + b₁) z :=
    W₁.differentiableAt.add (differentiableAt_const b₁)
  have hcoords : DifferentiableAt ℝ
      (fun z' : EuclideanSpace ℝ (Fin r) => fun j : Fin m => act ((W₁ z' + b₁) j)) z := by
    refine differentiableAt_pi.mpr fun j => (hact j).comp z ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap).differentiableAt.comp z h1
  have hhidden : DifferentiableAt ℝ
      (fun z' : EuclideanSpace ℝ (Fin r) => EuclideanSpace.compMap act (W₁ z' + b₁)) z :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
      z hcoords
  exact (W₂.differentiableAt.comp z hhidden).add (differentiableAt_const b₂)

/-- Off-kink parameter differentiability of a ReLU single-hidden-layer MLP whenever all hidden
pre-activations `(W₁ z + b₁) j` are nonzero. -/
theorem oneHiddenLayerMlp_relu_differentiableAt_param {r m : ℕ}
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r))
    (hoff : ∀ j : Fin m, (W₁ z + b₁) j ≠ 0) :
    DifferentiableAt ℝ
      (fun θ : (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ =>
        oneHiddenLayerMlp Real.relu θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 z)
      (W₁, b₁, W₂, b₂) :=
  oneHiddenLayerMlp_differentiableAt_param_of_forall_differentiableAt W₁ b₁ W₂ b₂ z fun j =>
    relu_differentiableAt_of_ne_zero (hoff j)

/-- Off-kink spatial differentiability of a ReLU single-hidden-layer MLP whenever all hidden
pre-activations `(W₁ z + b₁) j` are nonzero. -/
theorem oneHiddenLayerMlp_relu_differentiableAt {r m : ℕ}
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r))
    (hoff : ∀ j : Fin m, (W₁ z + b₁) j ≠ 0) :
    DifferentiableAt ℝ (oneHiddenLayerMlp Real.relu W₁ b₁ W₂ b₂) z :=
  oneHiddenLayerMlp_differentiableAt_of_forall_differentiableAt W₁ b₁ W₂ b₂ z fun j =>
    relu_differentiableAt_of_ne_zero (hoff j)

/-- Off-kink parameter differentiability of a leaky ReLU single-hidden-layer MLP for any slope `α`
whenever all hidden pre-activations `(W₁ z + b₁) j` are nonzero. -/
theorem oneHiddenLayerMlp_leakyRelu_differentiableAt_param {r m : ℕ} (α : ℝ)
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r))
    (hoff : ∀ j : Fin m, (W₁ z + b₁) j ≠ 0) :
    DifferentiableAt ℝ
      (fun θ : (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin m) × (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) × ℝ =>
        oneHiddenLayerMlp (Real.leakyRelu α) θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 z)
      (W₁, b₁, W₂, b₂) :=
  oneHiddenLayerMlp_differentiableAt_param_of_forall_differentiableAt W₁ b₁ W₂ b₂ z fun j =>
    leakyRelu_differentiableAt_of_ne_zero α (hoff j)

/-- Off-kink spatial differentiability of a leaky ReLU single-hidden-layer MLP for any slope `α`
whenever all hidden pre-activations `(W₁ z + b₁) j` are nonzero. -/
theorem oneHiddenLayerMlp_leakyRelu_differentiableAt {r m : ℕ} (α : ℝ)
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin r))
    (hoff : ∀ j : Fin m, (W₁ z + b₁) j ≠ 0) :
    DifferentiableAt ℝ (oneHiddenLayerMlp (Real.leakyRelu α) W₁ b₁ W₂ b₂) z :=
  oneHiddenLayerMlp_differentiableAt_of_forall_differentiableAt W₁ b₁ W₂ b₂ z fun j =>
    leakyRelu_differentiableAt_of_ne_zero α (hoff j)

end SingleHiddenLayerMLP

section ArchitectureParameterCounts

/-- Appendix A (`si.tex`, line 16): any single-hidden-layer reconstruction network `Φ` with
dimensions `[r, 5, 1]` has `Φ.paramCount = 5 * r + 11` trainable parameters. -/
theorem reconstructionMlpParamCount_eq (r : ℕ) (Φ : NeuralNetwork.ANN)
    (hdims : Φ.dims = [r, 5, 1]) : Φ.paramCount = 5 * r + 11 := by
  have hlen : Φ.length = 2 := by
    have h := Φ.length_dims
    rw [hdims] at h
    simpa using h
  rw [NeuralNetwork.ANN.paramCount_eq_sum_dimAt, hlen]
  simp [Finset.sum_range_succ, NeuralNetwork.ANN.dimAt_def, hdims]
  ring

/-- Appendix A (`si.tex`, lines 13–16): any 4-hidden-layer hypernetwork `Φ` with `100` neurons per
hidden layer (`dims = [d_μ, 100, 100, 100, 100, 5 * r + 11]`) has
`Φ.paramCount = 100 * d_μ + 505 * r + 31511` trainable parameters. -/
theorem hypernet_paramCount_eq (d_μ r : ℕ) (Φ : NeuralNetwork.ANN)
    (hdims : Φ.dims = [d_μ, 100, 100, 100, 100, 5 * r + 11]) :
    Φ.paramCount = 100 * d_μ + 505 * r + 31511 := by
  have hlen : Φ.length = 5 := by
    have h := Φ.length_dims
    rw [hdims] at h
    simpa using h
  rw [NeuralNetwork.ANN.paramCount_eq_sum_dimAt, hlen]
  simp [Finset.sum_range_succ, NeuralNetwork.ANN.dimAt_def, hdims]
  ring

/-- Existence witness for the 4-hidden-layer Swish hypernetwork architecture of Appendix A
(`si.tex`, lines 13–16) with exact parameter count `100 * d_μ + 505 * r + 31511`, local Lipschitz
continuity, and `C^∞` smoothness. -/
theorem hypernet_exists (d_μ r : ℕ) :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.dims = [d_μ, 100, 100, 100, 100, 5 * r + 11] ∧
      Φ.paramCount = 100 * d_μ + 505 * r + 31511 ∧
      LocallyLipschitz (Φ.realize NeuralNetwork.swish) ∧
      ContDiff ℝ ⊤ (Φ.realize NeuralNetwork.swish) := by
  let L₁ : NeuralNetwork.AffineLayer d_μ 100 := ⟨Matrix.of fun _ _ => 1, fun _ => 0⟩
  let L₂ : NeuralNetwork.AffineLayer 100 100 := ⟨Matrix.of fun _ _ => 1, fun _ => 0⟩
  let L₃ : NeuralNetwork.AffineLayer 100 100 := ⟨Matrix.of fun _ _ => 1, fun _ => 0⟩
  let L₄ : NeuralNetwork.AffineLayer 100 100 := ⟨Matrix.of fun _ _ => 1, fun _ => 0⟩
  let L₅ : NeuralNetwork.AffineLayer 100 (5 * r + 11) := ⟨Matrix.of fun _ _ => 1, fun _ => 0⟩
  let Φ : NeuralNetwork.ANN :=
    ⟨d_μ, 5 * r + 11, .cons L₁ (.cons L₂ (.cons L₃ (.cons L₄ (.single L₅))))⟩
  have hdims : Φ.dims = [d_μ, 100, 100, 100, 100, 5 * r + 11] := rfl
  exact ⟨Φ, hdims, hypernet_paramCount_eq d_μ r Φ hdims,
    ann_locallyLipschitz Φ swish_locallyLipschitz,
    Φ.contDiff_realize NeuralNetwork.contDiff_swish⟩

end ArchitectureParameterCounts

section NonVacuity

/-- Joint non-vacuity witness for Remark 1 and Appendix A covering both:
1. a depth-2 `Real.relu` ANN (`paramCount = 9`, `LocallyLipschitz`, off-kink spatial and parameter
   `DifferentiableAt` via `oneHiddenLayerMlp_eq_ann_realizeEuclidScalar`), and
2. a depth-2 `NeuralNetwork.swish` ANN (`paramCount = 9`, `ContDiff ℝ ⊤`, `LocallyLipschitz`, and
   smooth parameter `Differentiable`). -/
theorem ann_nonvacuous :
    let W₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let W₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 1])
    let b₂ : ℝ := 1
    let Φ : NeuralNetwork.ANN :=
      NeuralNetwork.ANN.singleHiddenLayer
        (Matrix.of fun i j => W₁ (EuclideanSpace.single j 1) i)
        b₁.ofLp (fun j => W₂ (EuclideanSpace.single j 1)) b₂
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.paramCount = 9 ∧
      LocallyLipschitz (Φ.realizeEuclidScalar Real.relu rfl rfl) ∧
      DifferentiableAt ℝ (oneHiddenLayerMlp Real.relu W₁ b₁ W₂ b₂) z₀ ∧
      DifferentiableAt ℝ
        (fun θ : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ×
            EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ =>
          oneHiddenLayerMlp Real.relu θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 z₀)
        (W₁, b₁, W₂, b₂) ∧
      ContDiff ℝ ⊤ (Φ.realizeEuclidScalar NeuralNetwork.swish rfl rfl) ∧
      LocallyLipschitz (Φ.realizeEuclidScalar NeuralNetwork.swish rfl rfl) ∧
      Differentiable ℝ
        (fun θ : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ×
            EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ =>
          oneHiddenLayerMlp NeuralNetwork.swish θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 z₀) := by
  intro W₁ b₁ W₂ b₂ Φ z₀
  have hoff : ∀ j : Fin 2, (W₁ z₀ + b₁) j ≠ 0 := by
    intro j
    fin_cases j
    · simp [W₁, z₀, b₁]
      norm_num
    · simp [W₁, z₀, b₁]
  refine ⟨rfl, rfl, by simp [Φ],
    ann_realizeEuclidScalar_locallyLipschitz Φ relu_locallyLipschitz rfl rfl,
    oneHiddenLayerMlp_relu_differentiableAt W₁ b₁ W₂ b₂ z₀ hoff,
    oneHiddenLayerMlp_relu_differentiableAt_param W₁ b₁ W₂ b₂ z₀ hoff,
    Φ.contDiff_realizeEuclidScalar NeuralNetwork.contDiff_swish rfl rfl,
    ann_realizeEuclidScalar_locallyLipschitz Φ swish_locallyLipschitz rfl rfl,
    oneHiddenLayerMlp_differentiable_param
      ((NeuralNetwork.contDiff_swish (k := 1)).differentiable (by simp)) z₀⟩

end NonVacuity

end Papers.arxiv_2511_07684
