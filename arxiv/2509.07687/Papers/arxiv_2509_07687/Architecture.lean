module

/- Source paper attribution (adapted work):
   Adapted from: Sebastian Schaffer and Lukas Exl, "Physics-informed low-rank neural
   operators with application to parametric elliptic PDEs", arXiv:2509.07687 (v1),
   https://arxiv.org/abs/2509.07687v1. Copyright (c) 2025 Sebastian Schaffer and Lukas Exl;
   "For the purpose of Open Access, the authors have applied a CC BY public copyright
   license to any Author Accepted Manuscript (AAM) version arising from this submission."
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Computability.Complexity.AsymptoticCostBound
public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Low-Rank Neural Operator Encoder–Decoder Architecture

Formalizes (in `namespace Papers.arxiv_2509_07687`) the continuous integral-operator formulation,
low-rank kernel factorization, affine layer normalization (`LayerNormAffine` / `unitLayerNorm`),
Monte Carlo point-cloud discretization, and Physics-Informed Low-Rank Neural Operator (PILNO)
encoder–decoder architecture from Sections 1, 2, 4.1, and 4.2 of Sebastian Schaffer and Lukas Exl,
*Physics-informed low-rank neural operators with application to parametric elliptic PDEs*
(`arXiv:2509.07687v1`).

## Main declarations

- **Integral & iterative operators**: `scalarKernelOp`, `scalarKernelOp_add`, `scalarKernelOp_smul`,
  `featureKernelOp`, `featureKernelOp_add`, `featureKernelOp_smul`, `neuralOpStep`, `neuralOpIter`,
  `neuralOpReadout`.
- **Low-rank kernels & separation**: `lowRankKernel`, `symmLowRankKernel`, `continuousLatentMatrix`,
  `featureKernelOp_lowRankKernel`, `featureKernelOp_lowRankKernel_vecMul`, `symmLowRankKernel_symm`,
  `isSymm_symmLowRankKernel_matrix`, `posSemidef_symmLowRankKernel_matrix`,
  `exists_nonsymm_lowRankKernel_finTwo`, `exists_lowRankKernel_ne_symmLowRankKernel`.
- **Layer normalization & LNO step**: `layerNormParamCount`, `unitLayerNorm`,
  `layerNormAffine_add_const`, `sum_layerNormAffine_unit_eq_zero`,
  `coordVar_layerNormAffine_zero_unit`, `continuousLNOStep`, `continuousLNOStep_lowRankKernel`.
- **Point-cloud Monte Carlo & unbiasedness**: `evalCloud`, `mcLowRank_sum_eq_mulVec`,
  `mcLowRank_sum_eq_vecMul`, `mcLatentUpdateMatrix`, `mcLatentUpdateMatrix_evalCloud_apply`,
  `uniformMeasureOn`, `isProbabilityMeasure_uniformMeasureOn`, `integrable_mcLowRankSample`,
  `integral_mcLowRankSample_apply`, `integral_mcLowRankSample`.
- **PILNO architecture, smoothness, complexity & parameter counts**: `PILNOArch`,
  `PILNOArch.ofSymmetric`, `PILNOArch.asymParamCount`, `PILNOArch.symmParamCount`,
  `PILNOArch.symmParamCountWithoutLN`, `encodeLatentUpTo`, `encodeLatentUpTo_zero_apply`,
  `encodeLatentUpTo_succ_apply`, `encodePILNO`, `encodePILNO_apply`, `psiFinalPILNO`,
  `decodePointPILNO`, `decodeCloudPILNO`, `evalPILNO`, `evalPILNOScalar`, `decodeCloudPILNO_apply`,
  `evalPILNO_eq_encode_decode`, `evalPILNO_eq_decoder_kernel_sum`, `contDiff_decodePointPILNO_tanh`,
  `contDiff_evalPILNO_tanh`, `contDiff_evalPILNOScalar_tanh`,
  `fderiv_evalPILNO_eq_fderiv_decodePoint`, `decodePointPILNO_congr_decoder`,
  `iteratedFDeriv_evalPILNO_eq_iteratedFDeriv_decodePoint`, `lowRankConvMulCount`,
  `denseConvMulCount`, `lowRankConvMulCount_lt_denseConvMulCount_iff`, `encoderKernelMulCount`,
  `decoderKernelMulCount`, `encoderKernelMulCount_le`, `mulGateCount`, `dotProdCircuit`,
  `matMulCircuit`, `lowRankConvCircuit`, `denseConvCircuit`, `encoderKernelCircuit`,
  `decoderKernelCircuit`, `costIsBigO_lowRankConvCircuit`, `costIsBigO_encoderKernelCircuit`,
  `costIsBigO_decoderKernelCircuit`, `funcFittingPILNOArch`,
  `funcFittingPILNO_symmParamCount_eq`, `poissonPILNOArch`, `poissonPILNO_symmParamCount_eq`,
  `poissonPILNO_symmParamCount_ne_printed`, `poissonPILNO_symmParamCount_withoutLN_eq`,
  `poissonPILNO_symmParamCount_withoutLN_ne_printed`, `poissonPILNO_symmParamCount_mod_ten`,
  `poissonPILNO_symmParamCount_add_scalarAffine`, `poissonPILNOArch_spec`.

## Source correspondence
From `main_arxiv.tex` (`arXiv:2509.07687v1`):
- Section 1 (`main_arxiv.tex:128–151`): `scalarKernelOp`–`neuralOpReadout`,
  `evalPILNO_eq_encode_decode`.
- Sections 1 & 2, low-rank kernels and `ψ_t = φ_t` (`main_arxiv.tex:140, 205–233`):
  `lowRankKernel`–`exists_lowRankKernel_ne_symmLowRankKernel`.
- Section 2, iterative scheme, Monte Carlo update, encoder/decoder (`main_arxiv.tex:202–235`):
  `layerNormParamCount`–`costIsBigO_decoderKernelCircuit`.
- Sections 4, 4.1, and 4.2 (`main_arxiv.tex:283–391`): `PILNOArch.asymParamCount`,
  `PILNOArch.symmParamCount`, `PILNOArch.symmParamCountWithoutLN`,
  `funcFittingPILNOArch`–`poissonPILNOArch_spec`.

## Formalization notes
- **Section 4.2 trainable parameter count (`arXiv:2509.07687v1`, `main_arxiv.tex:342`)**:
  For the 2D scalar-to-scalar symmetric-kernel PILNO model (`S = 50, R = 200, T = 7`) with `𝓝₀`
  `[50, 50, 50]` (`5200`), `𝓝_t` `[50, 50]` (`5100`) + `LN_t` (`100`) for `t = 1, ..., 6`, shared
  `φ_t` `[50, 50, 50, 200]` (`15450`) for `t = 1, ..., 7`, and `𝓝_7` `[50, 10, 1]` (`3071`), the
  exact total is `5200 + 6 * 5200 + 7 * 15450 + 3071 = 147621` with affine layer-norm parameters
  (`poissonPILNO_symmParamCount_eq`, `poissonPILNO_symmParamCount_ne_printed`) and `147021` without
  layer-norm parameters (`poissonPILNO_symmParamCount_withoutLN_eq`,
  `poissonPILNO_symmParamCount_withoutLN_ne_printed`), rather than the printed `147623`; adding one
  1D affine scaling layer (`AffineLayer 1 1`, `2` params, cf. Section 3.2) to `147621` gives
  `147623` (`poissonPILNO_symmParamCount_add_scalarAffine`).
-/

public section

namespace Papers.arxiv_2509_07687

open NeuralNetwork
open scoped Matrix

/-! ### Continuous Integral Operators and Iterative Neural Operators -/

section IntegralOperators

variable {d S d_out T : ℕ}

/-- Scalar convolution-like integral operator `(k * f)(x) = ∫ y in Ω, k x y * f y` on `Ω ⊆ ℝ^d`. -/
noncomputable def scalarKernelOp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ y in Ω, k x y * f y
lemma scalarKernelOp_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scalarKernelOp Ω k f x = ∫ y in Ω, k x y * f y  := by rfl
@[simp, grind =] lemma scalarKernelOp_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scalarKernelOp Ω k f x = ∫ y in Ω, k x y * f y  := by rfl

/-- Additivity of `scalarKernelOp` in the input function under `IntegrableOn` guards. -/
theorem scalarKernelOp_add (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : MeasureTheory.IntegrableOn (fun y ↦ k x y * f y) Ω MeasureTheory.volume)
    (hg : MeasureTheory.IntegrableOn (fun y ↦ k x y * g y) Ω MeasureTheory.volume) :
    scalarKernelOp Ω k (f + g) x = scalarKernelOp Ω k f x + scalarKernelOp Ω k g x := by
  simp only [scalarKernelOp_apply, Pi.add_apply, mul_add]; exact MeasureTheory.integral_add hf hg

/-- Homogeneous scaling of `scalarKernelOp` in the input function. -/
theorem scalarKernelOp_smul (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scalarKernelOp Ω k (c • f) x = c * scalarKernelOp Ω k f x := by
  simp only [scalarKernelOp_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun y ↦ k x y * (c * f y)) = fun y ↦ c * (k x y * f y) := funext fun _ ↦ by ring
  rw [hmul, MeasureTheory.integral_const_mul]

/-- Feature-vector integral operator `(K_Ω v)(x)_s = ∫ y in Ω, k x y * v y s` on `v : ℝ^d → ℝ^S`. -/
noncomputable def featureKernelOp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin S → ℝ :=
  fun s ↦ ∫ y in Ω, k x y * v y s
lemma featureKernelOp_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    featureKernelOp Ω k v x = fun s ↦ ∫ y in Ω, k x y * v y s  := by rfl
@[simp, grind =] lemma featureKernelOp_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : Fin S) :
    featureKernelOp Ω k v x s = ∫ y in Ω, k x y * v y s  := by rfl

/-- Each coordinate of `featureKernelOp` agrees with `scalarKernelOp` on that feature channel. -/
theorem featureKernelOp_eq_scalarKernelOp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : Fin S) :
    featureKernelOp Ω k v x s = scalarKernelOp Ω k (fun y ↦ v y s) x  := by rfl

/-- Additivity of `featureKernelOp` in the latent feature field under `IntegrableOn` guards. -/
theorem featureKernelOp_add (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {v w : EuclideanSpace ℝ (Fin d) → Fin S → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ s, MeasureTheory.IntegrableOn (fun y ↦ k x y * v y s) Ω MeasureTheory.volume)
    (hw : ∀ s, MeasureTheory.IntegrableOn (fun y ↦ k x y * w y s) Ω MeasureTheory.volume) :
    featureKernelOp Ω k (v + w) x = featureKernelOp Ω k v x + featureKernelOp Ω k w x := by
  ext s; exact scalarKernelOp_add Ω k (hv s) (hw s)

/-- Scalar homogeneity of `featureKernelOp` in the latent feature field. -/
theorem featureKernelOp_smul (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    featureKernelOp Ω k (c • v) x = c • featureKernelOp Ω k v x := by
  ext s; exact scalarKernelOp_smul Ω k c (fun y ↦ v y s) x

/-- Single iterative neural operator update `v_{t+1}(x) = σ(W v_t(x) + ∫_Ω k(x, y) v_t(y) dy)`. -/
noncomputable def neuralOpStep (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (W : Matrix (Fin S) (Fin S) ℝ) (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin S → ℝ :=
  multidimAct σ (W.mulVec (v x) + featureKernelOp Ω k v x)
lemma neuralOpStep_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (W : Matrix (Fin S) (Fin S) ℝ) (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    neuralOpStep Ω σ W k v x = multidimAct σ (W.mulVec (v x) + featureKernelOp Ω k v x)  := by rfl
@[simp, grind =] lemma neuralOpStep_apply (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (W : Matrix (Fin S) (Fin S) ℝ) (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : Fin S) :
    neuralOpStep Ω σ W k v x s = σ ((W.mulVec (v x)) s + ∫ y in Ω, k x y * v y s)  := by rfl

/-- `T`-layer iterative neural operator applying `neuralOpStep` across layers `0, ..., T - 1`. -/
noncomputable def neuralOpIter (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ) :
    {T' : ℕ} → (Fin T' → Matrix (Fin S) (Fin S) ℝ) →
      (Fin T' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → Fin S → ℝ) → EuclideanSpace ℝ (Fin d) → Fin S → ℝ
  | 0, _, _, v₀ => v₀
  | _ + 1, W, k, v₀ =>
      neuralOpStep Ω σ (W (Fin.last _)) (k (Fin.last _))
        (neuralOpIter Ω σ (fun t ↦ W t.castSucc) (fun t ↦ k t.castSucc) v₀)
@[simp, grind =] lemma neuralOpIter_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (W : Fin 0 → Matrix (Fin S) (Fin S) ℝ)
    (k : Fin 0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) : neuralOpIter Ω σ W k v₀ = v₀  := by rfl
@[simp, grind =] lemma neuralOpIter_succ (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (W : Fin (T + 1) → Matrix (Fin S) (Fin S) ℝ)
    (k : Fin (T + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) :
    neuralOpIter Ω σ W k v₀ =
      neuralOpStep Ω σ (W (Fin.last T)) (k (Fin.last T))
        (neuralOpIter Ω σ (fun t ↦ W t.castSucc) (fun t ↦ k t.castSucc) v₀)  := by rfl

/-- Projected neural operator `x ↦ 𝓝_d(v_T(x))` applying `readout` pointwise to `neuralOpIter`. -/
noncomputable def neuralOpReadout (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (W : Fin T → Matrix (Fin S) (Fin S) ℝ)
    (k : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (readout : ANNChain S d_out) (v₀ : EuclideanSpace ℝ (Fin d) → Fin S → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d_out → ℝ :=
  readout.realize σ (neuralOpIter Ω σ W k v₀ x)
lemma neuralOpReadout_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (W : Fin T → Matrix (Fin S) (Fin S) ℝ)
    (k : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (readout : ANNChain S d_out) (v₀ : EuclideanSpace ℝ (Fin d) → Fin S → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    neuralOpReadout Ω σ W k readout v₀ x = readout.realize σ (neuralOpIter Ω σ W k v₀ x)  := by rfl
@[simp, grind =] lemma neuralOpReadout_apply (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (W : Fin T → Matrix (Fin S) (Fin S) ℝ)
    (k : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (readout : ANNChain S d_out) (v₀ : EuclideanSpace ℝ (Fin d) → Fin S → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (o : Fin d_out) :
    neuralOpReadout Ω σ W k readout v₀ x o = readout.realize σ (neuralOpIter Ω σ W k v₀ x) o  := by
  rfl

end IntegralOperators

/-! ### Low-Rank Kernel Factorization, Symmetry, Positive Semidefiniteness, and Separation -/

section LowRankKernel

variable {d R S N : ℕ}

/-- Rank-`R` separable kernel `k(x, y) = ψ(x)ᵀ φ(y)` with factors `ψ, φ : ℝ^d → ℝ^R`. -/
def lowRankKernel (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := dotProduct (ψ x) (φ y)
lemma lowRankKernel_def (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : lowRankKernel ψ φ x y = dotProduct (ψ x) (φ y)  := by rfl
@[simp, grind =] lemma lowRankKernel_apply (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : lowRankKernel ψ φ x y = dotProduct (ψ x) (φ y)  := by rfl
/-- Explicit sum expansion `lowRankKernel ψ φ x y = ∑ r, ψ x r * φ y r`. -/
lemma lowRankKernel_eq_sum (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : lowRankKernel ψ φ x y = ∑ r : Fin R, ψ x r * φ y r  := by rfl

/-- Symmetric low-rank kernel `k(x, y) = φ(x)ᵀ φ(y)` obtained by setting `ψ = φ`. -/
def symmLowRankKernel (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := lowRankKernel φ φ x y
lemma symmLowRankKernel_def (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : symmLowRankKernel φ x y = lowRankKernel φ φ x y  := by rfl
@[simp, grind =] lemma symmLowRankKernel_apply (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : symmLowRankKernel φ x y = dotProduct (φ x) (φ y)  := by rfl

/-- Continuous `R × S` latent moment matrix `Z_{r, s} = ∫ y in Ω, φ y r * v y s`. -/
noncomputable def continuousLatentMatrix (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) :
    Matrix (Fin R) (Fin S) ℝ := Matrix.of fun r s ↦ ∫ y in Ω, φ y r * v y s
lemma continuousLatentMatrix_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) :
    continuousLatentMatrix Ω φ v = Matrix.of fun r s ↦ ∫ y in Ω, φ y r * v y s  := by rfl
@[simp, grind =] lemma continuousLatentMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ)
    (r : Fin R) (s : Fin S) :
    continuousLatentMatrix Ω φ v r s = ∫ y in Ω, φ y r * v y s  := by rfl

/-- Continuous low-rank integral factorization: when each product `y ↦ φ y r * v y s` is integrable
on `Ω`, `featureKernelOp Ω (lowRankKernel ψ φ) v x = (continuousLatentMatrix Ω φ v)ᵀ *ᵥ ψ x`. -/
theorem featureKernelOp_lowRankKernel (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) {v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ}
    (hint : ∀ r s, MeasureTheory.IntegrableOn (fun y ↦ φ y r * v y s) Ω MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    featureKernelOp Ω (lowRankKernel ψ φ) v x =
      (continuousLatentMatrix Ω φ v)ᵀ.mulVec (ψ x) := by
  ext s
  simp only [featureKernelOp_apply, lowRankKernel_eq_sum, Finset.sum_mul, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, continuousLatentMatrix_apply]
  have hsum : (fun y ↦ ∑ r : Fin R, ψ x r * φ y r * v y s) =
      fun y ↦ ∑ r : Fin R, ψ x r * (φ y r * v y s) :=
    funext fun y ↦ Finset.sum_congr rfl fun r _ ↦ mul_assoc (ψ x r) (φ y r) (v y s)
  rw [hsum, MeasureTheory.integral_finsetSum _ fun r _ ↦ (hint r s).const_mul (ψ x r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, mul_comm]

/-- Row-vector transpose form `ψ(x)ᵀ Z` of the continuous low-rank integral factorization. -/
theorem featureKernelOp_lowRankKernel_vecMul (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) {v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ}
    (hint : ∀ r s, MeasureTheory.IntegrableOn (fun y ↦ φ y r * v y s) Ω MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    featureKernelOp Ω (lowRankKernel ψ φ) v x =
      Matrix.vecMul (ψ x) (continuousLatentMatrix Ω φ v) := by
  rw [featureKernelOp_lowRankKernel Ω ψ φ hint x, Matrix.mulVec_transpose]

/-- Every `symmLowRankKernel φ` is symmetric in its spatial arguments. -/
theorem symmLowRankKernel_symm (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : symmLowRankKernel φ x y = symmLowRankKernel φ y x :=
  dotProduct_comm (φ x) (φ y)

/-- On any point cloud `X : Fin N → ℝ^d`, the `symmLowRankKernel φ` Gram matrix is symmetric. -/
theorem isSymm_symmLowRankKernel_matrix (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ symmLowRankKernel φ (X i) (X j)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, symmLowRankKernel_apply]
  exact dotProduct_comm _ _

/-- On any point cloud `X : Fin N → ℝ^d`, the `symmLowRankKernel φ` Gram matrix is positive
semidefinite (`A * Aᴴ` for `A_{i, r} = φ(X_i)_r`). -/
theorem posSemidef_symmLowRankKernel_matrix (φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ symmLowRankKernel φ (X i) (X j)).PosSemidef := by
  let A : Matrix (Fin N) (Fin R) ℝ := Matrix.of fun i r ↦ φ (X i) r
  have hA : (Matrix.of fun i j ↦ symmLowRankKernel φ (X i) (X j)) = A * Aᴴ := by
    ext i j; simp [A, Matrix.mul_apply, dotProduct]
  rw [hA]; exact Matrix.posSemidef_self_mul_conjTranspose A

/-- Explicit rank-1 factor pair on `ℝ²` whose `lowRankKernel` is strictly non-symmetric. -/
theorem exists_nonsymm_lowRankKernel_finTwo :
    ∃ ψ φ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ,
      ∃ x y : EuclideanSpace ℝ (Fin 2), lowRankKernel ψ φ x y ≠ lowRankKernel ψ φ y x := by
  refine ⟨fun x _ ↦ x 0, fun y _ ↦ y 1, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], ?_⟩
  simp [dotProduct]

/-- Strict expressivity separation: there exist rank-1 factors `ψ, φ : ℝ² → ℝ¹` whose
`lowRankKernel` differs from `symmLowRankKernel φ'` for all `R'` and `φ' : ℝ² → ℝ^{R'}`. -/
theorem exists_lowRankKernel_ne_symmLowRankKernel :
    ∃ ψ φ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ,
      (∃ x y : EuclideanSpace ℝ (Fin 2), lowRankKernel ψ φ x y ≠ lowRankKernel ψ φ y x) ∧
      ∀ (R' : ℕ) (φ' : EuclideanSpace ℝ (Fin 2) → Fin R' → ℝ),
        lowRankKernel ψ φ ≠ symmLowRankKernel φ' := by
  obtain ⟨ψ, φ, x, y, hne⟩ := exists_nonsymm_lowRankKernel_finTwo
  refine ⟨ψ, φ, ⟨x, y, hne⟩, fun R' φ' heq ↦ hne ?_⟩
  rw [congrFun (congrFun heq x) y, congrFun (congrFun heq y) x, symmLowRankKernel_symm]

end LowRankKernel

/-! ### Affine Layer Normalization and Continuous LNO Layer -/

section LayerNorm

variable {d R S : ℕ}

/-- Number of trainable scalar parameters `2 * S` stored in `LayerNormAffine S`. -/
def layerNormParamCount {S : ℕ} (_ln : LayerNormAffine S) : ℕ := 2 * S
@[simp, grind =] lemma layerNormParamCount_eq {S : ℕ} (ln : LayerNormAffine S) :
    layerNormParamCount ln = 2 * S  := by rfl

/-- Canonical unit layer-normalization parameters with unit gain `1` and zero bias `0`. -/
def unitLayerNorm (S : ℕ) : LayerNormAffine S := ⟨1, 0⟩
@[simp, grind =] lemma gain_unitLayerNorm (S : ℕ) : (unitLayerNorm S).gain = 1  := by rfl
@[simp, grind =] lemma bias_unitLayerNorm (S : ℕ) : (unitLayerNorm S).bias = 0  := by rfl

/-- Constant-shift invariance of `LayerNormAffine.eval` under adding a uniform scalar `c` across
channels (`0 < S`). -/
theorem layerNormAffine_add_const {S : ℕ} (hS : 0 < S) (ε : ℝ) (ln : LayerNormAffine S)
    (h : Fin S → ℝ) (c : ℝ) : ln.eval ε (fun s ↦ h s + c) = ln.eval ε h := by
  rw [LayerNormAffine.eval_def, LayerNormAffine.eval_def]
  exact NeuralNetwork.layerNorm_add_const hS ε ln.gain ln.bias h c

/-- Unit-parameter layer normalization `(unitLayerNorm S).eval ε h` sums to zero (`0 < S`). -/
theorem sum_layerNormAffine_unit_eq_zero {S : ℕ} (hS : 0 < S) (ε : ℝ) (h : Fin S → ℝ) :
    ∑ s : Fin S, (unitLayerNorm S).eval ε h s = 0 := by
  simp only [LayerNormAffine.eval_apply, gain_unitLayerNorm, bias_unitLayerNorm]
  exact NeuralNetwork.sum_layerNorm_unit_eq_zero hS ε h

/-- Exact standardization (`ε = 0`) with `unitLayerNorm S` whenever `0 < S` and `0 < coordVar h`. -/
theorem coordVar_layerNormAffine_zero_unit {S : ℕ} (hS : 0 < S) {h : Fin S → ℝ}
    (hvar : 0 < coordVar h) :
    coordMean ((unitLayerNorm S).eval 0 h) = 0 ∧ coordVar ((unitLayerNorm S).eval 0 h) = 1 := by
  have hmean : coordMean ((unitLayerNorm S).eval 0 h) = 0 := by
    rw [coordMean_def, sum_layerNormAffine_unit_eq_zero hS 0 h, zero_div]
  refine ⟨hmean, ?_⟩
  rw [coordVar_def, hmean]
  simp only [LayerNormAffine.eval_apply, layerNorm_apply, gain_unitLayerNorm, bias_unitLayerNorm,
    Pi.one_apply, one_mul, Pi.zero_apply, add_zero, sub_zero, div_pow, Real.sq_sqrt hvar.le,
    ← Finset.sum_div]
  rw [div_right_comm, ← coordVar_def, div_self hvar.ne']

/-- Continuous LNO latent update `v_t(x) = 𝓝_t(LN_t(v_{t-1}(x) + ∫_Ω k_t(x, y) v_{t-1}(y) dy))`. -/
noncomputable def continuousLNOStep (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ) (ε : ℝ)
    (ln : LayerNormAffine S) (net : ANNChain S S)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin S → ℝ :=
  multidimAct σ (net.realize σ (ln.eval ε (v x + featureKernelOp Ω k v x)))
lemma continuousLNOStep_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ) (ε : ℝ)
    (ln : LayerNormAffine S) (net : ANNChain S S)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    continuousLNOStep Ω σ ε ln net k v x =
      multidimAct σ (net.realize σ (ln.eval ε (v x + featureKernelOp Ω k v x)))  := by rfl
@[simp, grind =] lemma continuousLNOStep_apply (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (ε : ℝ) (ln : LayerNormAffine S) (net : ANNChain S S)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : Fin S) :
    continuousLNOStep Ω σ ε ln net k v x s =
      σ (net.realize σ (ln.eval ε (v x + featureKernelOp Ω k v x)) s)  := by rfl

/-- Factorization of `continuousLNOStep` for `lowRankKernel ψ φ` via `continuousLatentMatrix`. -/
theorem continuousLNOStep_lowRankKernel (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ) (ε : ℝ)
    (ln : LayerNormAffine S) (net : ANNChain S S)
    (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) {v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ}
    (hint : ∀ r s, MeasureTheory.IntegrableOn (fun y ↦ φ y r * v y s) Ω MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    continuousLNOStep Ω σ ε ln net (lowRankKernel ψ φ) v x =
      multidimAct σ (net.realize σ
        (ln.eval ε (v x + (continuousLatentMatrix Ω φ v)ᵀ.mulVec (ψ x)))) := by
  rw [continuousLNOStep_def, featureKernelOp_lowRankKernel Ω ψ φ hint x]

end LayerNorm

/-! ### Point-Cloud Evaluation, Monte Carlo Matrix Identities, and Unbiasedness -/

section PointCloudMonteCarlo

variable {d N R S d' : ℕ}

/-- Row-wise evaluation matrix `g(X) ∈ ℝ^{N × d'}` of `g : α → Fin d' → ℝ` on `X : Fin N → α`. -/
def evalCloud {α : Type*} (g : α → Fin d' → ℝ) (X : Fin N → α) : Matrix (Fin N) (Fin d') ℝ :=
  Matrix.of fun i j ↦ g (X i) j
lemma evalCloud_def {α : Type*} (g : α → Fin d' → ℝ) (X : Fin N → α) :
    evalCloud g X = Matrix.of fun i j ↦ g (X i) j  := by rfl
@[simp, grind =] lemma evalCloud_apply {α : Type*} (g : α → Fin d' → ℝ) (X : Fin N → α)
    (i : Fin N) (j : Fin d') : evalCloud g X i j = g (X i) j  := by rfl

/-- Pointwise-to-matrix Monte Carlo low-rank identity (`mulVec` form). -/
theorem mcLowRank_sum_eq_mulVec (volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (volΩ / (N : ℝ)) • ∑ i : Fin N, lowRankKernel ψ φ x (X i) • v (X i) =
      (volΩ / (N : ℝ)) • ((evalCloud φ X)ᵀ * evalCloud v X)ᵀ.mulVec (ψ x) := by
  congr 1; ext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lowRankKernel_eq_sum, Finset.sum_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, evalCloud_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise-to-matrix Monte Carlo low-rank identity (`vecMul` row-vector transpose form). -/
theorem mcLowRank_sum_eq_vecMul (volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (volΩ / (N : ℝ)) • ∑ i : Fin N, lowRankKernel ψ φ x (X i) • v (X i) =
      (volΩ / (N : ℝ)) • Matrix.vecMul (ψ x) ((evalCloud φ X)ᵀ * evalCloud v X) := by
  rw [mcLowRank_sum_eq_mulVec, Matrix.mulVec_transpose]

/-- Low-rank Monte Carlo latent residual update matrix `V + (|Ω| / N) • (Ψ * (Φᵀ * V))`. -/
noncomputable def mcLatentUpdateMatrix (volΩ : ℝ)
    (Ψ Φ : Matrix (Fin N) (Fin R) ℝ) (V : Matrix (Fin N) (Fin S) ℝ) : Matrix (Fin N) (Fin S) ℝ :=
  V + (volΩ / (N : ℝ)) • (Ψ * (Φᵀ * V))
lemma mcLatentUpdateMatrix_def (volΩ : ℝ)
    (Ψ Φ : Matrix (Fin N) (Fin R) ℝ) (V : Matrix (Fin N) (Fin S) ℝ) :
    mcLatentUpdateMatrix volΩ Ψ Φ V = V + (volΩ / (N : ℝ)) • (Ψ * (Φᵀ * V))  := by rfl
@[simp, grind =] lemma mcLatentUpdateMatrix_apply (volΩ : ℝ)
    (Ψ Φ : Matrix (Fin N) (Fin R) ℝ) (V : Matrix (Fin N) (Fin S) ℝ) (j : Fin N) (s : Fin S) :
    mcLatentUpdateMatrix volΩ Ψ Φ V j s = V j s + (volΩ / (N : ℝ)) * (Ψ * (Φᵀ * V)) j s  := by rfl

/-- Entrywise sensor-cloud update identity on `(ψ(X), φ(X), v(X))`. -/
theorem mcLatentUpdateMatrix_evalCloud_apply (volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ) (j : Fin N) (s : Fin S) :
    mcLatentUpdateMatrix volΩ (evalCloud ψ X) (evalCloud φ X) (evalCloud v X) j s =
      v (X j) s + (volΩ / (N : ℝ)) * ∑ i : Fin N, lowRankKernel ψ φ (X j) (X i) * v (X i) s := by
  rw [mcLatentUpdateMatrix_apply, ← Matrix.mul_assoc]; simp [Matrix.mul_apply, dotProduct]

/-- Normalized uniform measure `(volume Ω)⁻¹ • volume.restrict Ω` on `Ω ⊆ ℝ^d`. -/
noncomputable def uniformMeasureOn (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  (MeasureTheory.volume Ω)⁻¹ • MeasureTheory.volume.restrict Ω
lemma uniformMeasureOn_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    uniformMeasureOn Ω = (MeasureTheory.volume Ω)⁻¹ • MeasureTheory.volume.restrict Ω  := by rfl

/-- When `Ω` has positive finite Lebesgue volume, `uniformMeasureOn Ω` is a probability measure. -/
theorem isProbabilityMeasure_uniformMeasureOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < MeasureTheory.volume Ω) (hfin : MeasureTheory.volume Ω ≠ ⊤) :
    MeasureTheory.IsProbabilityMeasure (uniformMeasureOn Ω) := by
  refine ⟨?_⟩
  rw [uniformMeasureOn_def, smul_apply, MeasureTheory.Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin]

/-- Integrability of the single-sample low-rank Monte Carlo estimator under `uniformMeasureOn Ω`. -/
theorem integrable_mcLowRankSample {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < MeasureTheory.volume Ω) (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ)
    {v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ}
    (hint : ∀ r s, MeasureTheory.IntegrableOn (fun y ↦ φ y r * v y s) Ω MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable
      (fun y ↦ MeasureTheory.volume.real Ω • (lowRankKernel ψ φ x y • v y))
      (uniformMeasureOn Ω) := by
  rw [uniformMeasureOn_def]
  refine MeasureTheory.Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr hpos.ne')
  refine MeasureTheory.integrable_pi_iff.mpr fun s ↦ ?_
  have hfun : (fun y ↦ (MeasureTheory.volume.real Ω • (lowRankKernel ψ φ x y • v y)) s) =
      fun y ↦ MeasureTheory.volume.real Ω * ∑ r : Fin R, ψ x r * (φ y r * v y s) := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul, lowRankKernel_eq_sum, Finset.sum_mul, mul_assoc]
  rw [hfun]
  exact (MeasureTheory.integrable_finsetSum _ fun r _ ↦
    (hint r s).const_mul (ψ x r)).const_mul (MeasureTheory.volume.real Ω)

/-- Coordinatewise Monte Carlo unbiasedness on any `Ω ⊆ ℝ^d` with positive finite volume. -/
theorem integral_mcLowRankSample_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < MeasureTheory.volume Ω) (hfin : MeasureTheory.volume Ω ≠ ⊤)
    (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : Fin S) :
    ∫ y, (MeasureTheory.volume.real Ω • (lowRankKernel ψ φ x y • v y)) s ∂(uniformMeasureOn Ω) =
      featureKernelOp Ω (lowRankKernel ψ φ) v x s := by
  have hvne : (MeasureTheory.volume Ω).toReal ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin).ne'
  rw [uniformMeasureOn_def, MeasureTheory.integral_smul_measure, ENNReal.toReal_inv]
  simp only [Pi.smul_apply, smul_eq_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.measureReal_def, featureKernelOp_apply]
  rw [← mul_assoc, inv_mul_cancel₀ hvne, one_mul]

/-- Vector-valued Monte Carlo unbiasedness of the single-sample low-rank estimator on `Ω`. -/
theorem integral_mcLowRankSample {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < MeasureTheory.volume Ω) (hfin : MeasureTheory.volume Ω ≠ ⊤)
    (ψ φ : EuclideanSpace ℝ (Fin d) → Fin R → ℝ) {v : EuclideanSpace ℝ (Fin d) → Fin S → ℝ}
    (hint : ∀ r s, MeasureTheory.IntegrableOn (fun y ↦ φ y r * v y s) Ω MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, MeasureTheory.volume.real Ω • (lowRankKernel ψ φ x y • v y) ∂(uniformMeasureOn Ω) =
      featureKernelOp Ω (lowRankKernel ψ φ) v x := by
  have hint_mc := integrable_mcLowRankSample hpos ψ φ hint x
  ext s; rw [MeasureTheory.eval_integral (MeasureTheory.integrable_pi_iff.mp hint_mc),
    integral_mcLowRankSample_apply hpos hfin ψ φ v x s]

end PointCloudMonteCarlo

/-! ### Full PILNO Encoder–Decoder Architecture, Smoothness, Complexity, and Parameter Counts -/

section PILNOArchitecture

variable {d d_in d_out S R T N M : ℕ}

/-- Bundled Physics-Informed Low-Rank Neural Operator (PILNO) encoder–decoder architecture on `ℝ^d`
with input width `d_in`, output width `d_out`, latent width `S`, rank `R`, and depth `T`. -/
@[ext]
structure PILNOArch (d d_in d_out S R T : ℕ) where
  /-- Sensor-input embedding MLP `𝓝₀ : ℝ^{d_in} → ℝ^S` (output-activated). -/
  embedChain : ANNChain d_in S
  /-- Affine layer-normalization parameters `LN₁, ..., LN_{T-1}` on `ℝ^S`. -/
  latentLN : Fin (T - 1) → LayerNormAffine S
  /-- Latent feature-update MLPs `𝓝₁, ..., 𝓝_{T-1} : ℝ^S → ℝ^S` (output-activated). -/
  latentChain : Fin (T - 1) → ANNChain S S
  /-- Left low-rank kernel factor MLPs `ψ₁, ..., ψ_T : ℝ^d → ℝ^R` (linear output). -/
  psiChain : Fin T → ANNChain d R
  /-- Right low-rank kernel factor MLPs `φ₁, ..., φ_T : ℝ^d → ℝ^R` (linear output). -/
  phiChain : Fin T → ANNChain d R
  /-- Final target-point decoder MLP `𝓝_T : ℝ^S → ℝ^{d_out}` (linear output). -/
  decoderChain : ANNChain S d_out

namespace PILNOArch

/-- Construct a symmetric-kernel PILNO architecture (`ψ_t = φ_t` for all `t : Fin T`). -/
@[expose] def ofSymmetric (embedChain : ANNChain d_in S)
    (latentLN : Fin (T - 1) → LayerNormAffine S) (latentChain : Fin (T - 1) → ANNChain S S)
    (phiChain : Fin T → ANNChain d R) (decoderChain : ANNChain S d_out) :
    PILNOArch d d_in d_out S R T :=
  ⟨embedChain, latentLN, latentChain, phiChain, phiChain, decoderChain⟩
section OfSymmetric
variable (e : ANNChain d_in S) (ln : Fin (T - 1) → LayerNormAffine S)
  (lc : Fin (T - 1) → ANNChain S S) (pc : Fin T → ANNChain d R) (dc : ANNChain S d_out)
@[simp, grind =] lemma embedChain_ofSymmetric : (ofSymmetric e ln lc pc dc).embedChain = e  := by
  rfl
@[simp, grind =] lemma latentLN_ofSymmetric : (ofSymmetric e ln lc pc dc).latentLN = ln  := by rfl
@[simp, grind =] lemma latentChain_ofSymmetric : (ofSymmetric e ln lc pc dc).latentChain = lc  := by
  rfl
@[simp, grind =] lemma psiChain_ofSymmetric : (ofSymmetric e ln lc pc dc).psiChain = pc  := by rfl
@[simp, grind =] lemma phiChain_ofSymmetric : (ofSymmetric e ln lc pc dc).phiChain = pc  := by rfl
@[simp, grind =] lemma decoderChain_ofSymmetric :
    (ofSymmetric e ln lc pc dc).decoderChain = dc  := by rfl
end OfSymmetric

/-- Total trainable scalar parameter count of an asymmetric-kernel `PILNOArch`. -/
def asymParamCount (arch : PILNOArch d d_in d_out S R T) : ℕ :=
  arch.embedChain.paramCount +
    (∑ t : Fin (T - 1), (layerNormParamCount (arch.latentLN t) + (arch.latentChain t).paramCount)) +
    (∑ t : Fin T, ((arch.psiChain t).paramCount + (arch.phiChain t).paramCount)) +
    arch.decoderChain.paramCount
lemma asymParamCount_def (arch : PILNOArch d d_in d_out S R T) :
    arch.asymParamCount = arch.embedChain.paramCount +
      (∑ t : Fin (T - 1),
        (layerNormParamCount (arch.latentLN t) + (arch.latentChain t).paramCount)) +
      (∑ t : Fin T, ((arch.psiChain t).paramCount + (arch.phiChain t).paramCount)) +
      arch.decoderChain.paramCount  := by rfl

/-- Total trainable scalar parameter count of a symmetric-kernel `PILNOArch` sharing `ψ_t = φ_t`. -/
def symmParamCount (arch : PILNOArch d d_in d_out S R T) : ℕ :=
  arch.embedChain.paramCount +
    (∑ t : Fin (T - 1), (layerNormParamCount (arch.latentLN t) + (arch.latentChain t).paramCount)) +
    (∑ t : Fin T, (arch.phiChain t).paramCount) + arch.decoderChain.paramCount
lemma symmParamCount_def (arch : PILNOArch d d_in d_out S R T) :
    arch.symmParamCount = arch.embedChain.paramCount +
      (∑ t : Fin (T - 1),
        (layerNormParamCount (arch.latentLN t) + (arch.latentChain t).paramCount)) +
      (∑ t : Fin T, (arch.phiChain t).paramCount) + arch.decoderChain.paramCount  := by rfl

/-- Total trainable scalar parameter count of a symmetric-kernel `PILNOArch` sharing `ψ_t = φ_t`,
excluding affine layer-normalization parameters. -/
def symmParamCountWithoutLN (arch : PILNOArch d d_in d_out S R T) : ℕ :=
  arch.embedChain.paramCount + (∑ t : Fin (T - 1), (arch.latentChain t).paramCount) +
    (∑ t : Fin T, (arch.phiChain t).paramCount) + arch.decoderChain.paramCount
lemma symmParamCountWithoutLN_def (arch : PILNOArch d d_in d_out S R T) :
    arch.symmParamCountWithoutLN = arch.embedChain.paramCount +
      (∑ t : Fin (T - 1), (arch.latentChain t).paramCount) +
      (∑ t : Fin T, (arch.phiChain t).paramCount) + arch.decoderChain.paramCount  := by rfl

/-- The asymmetric parameter count equals `symmParamCount` plus the parameters of `psiChain`. -/
theorem asymParamCount_eq_symmParamCount_add (arch : PILNOArch d d_in d_out S R T) :
    arch.asymParamCount = arch.symmParamCount + ∑ t : Fin T, (arch.psiChain t).paramCount := by
  simp only [asymParamCount_def arch, symmParamCount_def arch, Finset.sum_add_distrib]; omega

/-- Parameter sharing in a symmetric kernel never exceeds the asymmetric parameter count. -/
theorem symmParamCount_le_asymParamCount (arch : PILNOArch d d_in d_out S R T) :
    arch.symmParamCount ≤ arch.asymParamCount := by
  rw [asymParamCount_eq_symmParamCount_add arch]; exact Nat.le_add_right _ _

end PILNOArch

/-- Encoder latent sensor-cloud states `v_k(X) ∈ ℝ^{N × S}` for `0 ≤ k ≤ T - 1`. -/
noncomputable def encodeLatentUpTo (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    (k : ℕ) → k ≤ T - 1 → Matrix (Fin N) (Fin S) ℝ
  | 0, _ => evalCloud (fun x ↦ multidimAct σ (arch.embedChain.realize σ (f x))) X
  | k + 1, hk =>
      let V := encodeLatentUpTo arch σ ε volΩ X f k (Nat.le_of_succ_le hk)
      let Ψ := evalCloud (fun x ↦ (arch.psiChain ⟨k, by omega⟩).realize σ x.ofLp) X
      let Φ := evalCloud (fun x ↦ (arch.phiChain ⟨k, by omega⟩).realize σ x.ofLp) X
      let H := mcLatentUpdateMatrix volΩ Ψ Φ V
      Matrix.of fun i s ↦
        multidimAct σ ((arch.latentChain ⟨k, hk⟩).realize σ
          ((arch.latentLN ⟨k, hk⟩).eval ε (fun s' ↦ H i s'))) s
@[simp, grind =] lemma encodeLatentUpTo_zero (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (h0 : 0 ≤ T - 1) :
    encodeLatentUpTo arch σ ε volΩ X f 0 h0 =
      evalCloud (fun x ↦ multidimAct σ (arch.embedChain.realize σ (f x))) X  := by rfl
@[simp, grind =] lemma encodeLatentUpTo_succ (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (k : ℕ) (hk : k + 1 ≤ T - 1) :
    encodeLatentUpTo arch σ ε volΩ X f (k + 1) hk =
      let V := encodeLatentUpTo arch σ ε volΩ X f k (Nat.le_of_succ_le hk)
      let Ψ := evalCloud (fun x ↦ (arch.psiChain ⟨k, by omega⟩).realize σ x.ofLp) X
      let Φ := evalCloud (fun x ↦ (arch.phiChain ⟨k, by omega⟩).realize σ x.ofLp) X
      let H := mcLatentUpdateMatrix volΩ Ψ Φ V
      Matrix.of fun i s ↦
        multidimAct σ ((arch.latentChain ⟨k, hk⟩).realize σ
          ((arch.latentLN ⟨k, hk⟩).eval ε (fun s' ↦ H i s'))) s  := by rfl

/-- Entry `(i, s)` of the initial latent state `v_0(X)` equals `σ (𝓝₀(f(X_i)))_s`. -/
theorem encodeLatentUpTo_zero_apply (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (h0 : 0 ≤ T - 1) (i : Fin N) (s : Fin S) :
    encodeLatentUpTo arch σ ε volΩ X f 0 h0 i s =
      σ (arch.embedChain.realize σ (f (X i)) s)  := by rfl

/-- Entry `(i, s)` of the latent encoder update `v_{k+1}(X)` coincides with the Monte Carlo
low-rank kernel sum followed by `LN` and `𝓝_{k+1}`. -/
theorem encodeLatentUpTo_succ_apply (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (k : ℕ) (hk : k + 1 ≤ T - 1)
    (i : Fin N) (s : Fin S) :
    let V := encodeLatentUpTo arch σ ε volΩ X f k (Nat.le_of_succ_le hk)
    encodeLatentUpTo arch σ ε volΩ X f (k + 1) hk i s =
      σ ((arch.latentChain ⟨k, hk⟩).realize σ
        ((arch.latentLN ⟨k, hk⟩).eval ε (fun s' ↦ V i s' +
          (volΩ / (N : ℝ)) * ∑ j : Fin N,
            lowRankKernel
              (fun x ↦ (arch.psiChain ⟨k, by omega⟩).realize σ x.ofLp)
              (fun x ↦ (arch.phiChain ⟨k, by omega⟩).realize σ x.ofLp) (X i) (X j) *
            V j s')) s) := by
  dsimp only; rw [encodeLatentUpTo_succ, Matrix.of_apply]
  congr 3; ext s'
  rw [mcLatentUpdateMatrix_apply, ← Matrix.mul_assoc]
  simp [Matrix.mul_apply, dotProduct]

/-- Full PILNO encoder `z_T(X) = φ_T(X)ᵀ * v_{T-1}(X) ∈ ℝ^{R × S}` (returning `0` when `T = 0`). -/
noncomputable def encodePILNO (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    Matrix (Fin R) (Fin S) ℝ :=
  if hT : 0 < T then
    (evalCloud (fun x ↦ (arch.phiChain ⟨T - 1, by omega⟩).realize σ x.ofLp) X)ᵀ *
      encodeLatentUpTo arch σ ε volΩ X f (T - 1) le_rfl
  else 0
lemma encodePILNO_def (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    encodePILNO arch σ ε volΩ X f =
      if hT : 0 < T then
        (evalCloud (fun x ↦ (arch.phiChain ⟨T - 1, by omega⟩).realize σ x.ofLp) X)ᵀ *
          encodeLatentUpTo arch σ ε volΩ X f (T - 1) le_rfl
      else 0  := by rfl
@[simp, grind =] lemma encodePILNO_zero (arch : PILNOArch d d_in d_out S R 0) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    encodePILNO arch σ ε volΩ X f = 0 := by simp [encodePILNO_def]

/-- For `0 < T`, entry `(r, s)` of `encodePILNO` equals `∑ i, φ_T(X_i)_r * v_{T-1}(X)_{i,s}`. -/
theorem encodePILNO_apply (arch : PILNOArch d d_in d_out S R T) (hT : 0 < T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (r : Fin R) (s : Fin S) :
    encodePILNO arch σ ε volΩ X f r s =
      ∑ i : Fin N, (arch.phiChain ⟨T - 1, by omega⟩).realize σ (X i).ofLp r *
        encodeLatentUpTo arch σ ε volΩ X f (T - 1) le_rfl i s := by
  simp [encodePILNO_def arch, hT, Matrix.mul_apply]

/-- Final left kernel factor `ψ_T(y) ∈ ℝ^R` evaluated at `y ∈ ℝ^d` (`0` when `T = 0`). -/
def psiFinalPILNO (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Fin R → ℝ :=
  if hT : 0 < T then (arch.psiChain ⟨T - 1, by omega⟩).realize σ y.ofLp else 0
lemma psiFinalPILNO_def (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    psiFinalPILNO arch σ y =
      if hT : 0 < T then (arch.psiChain ⟨T - 1, by omega⟩).realize σ y.ofLp else 0  := by rfl
@[simp, grind =] lemma psiFinalPILNO_of_pos (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (hT : 0 < T) (y : EuclideanSpace ℝ (Fin d)) :
    psiFinalPILNO arch σ y = (arch.psiChain ⟨T - 1, by omega⟩).realize σ y.ofLp := by
  simp only [psiFinalPILNO_def, hT, ↓reduceDIte]

/-- Pointwise PILNO decoder `D(Z, y) = 𝓝_T(Zᵀ *ᵥ ψ_T(y)) ∈ ℝ^{d_out}`. -/
def decodePointPILNO (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (Z : Matrix (Fin R) (Fin S) ℝ) (y : EuclideanSpace ℝ (Fin d)) : Fin d_out → ℝ :=
  arch.decoderChain.realize σ (Zᵀ.mulVec (psiFinalPILNO arch σ y))
lemma decodePointPILNO_def (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (Z : Matrix (Fin R) (Fin S) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    decodePointPILNO arch σ Z y =
      arch.decoderChain.realize σ (Zᵀ.mulVec (psiFinalPILNO arch σ y))  := by rfl

/-- Target-cloud PILNO decoder `u_LNO(Y) = 𝓝_T(ψ_T(Y) * Z) ∈ ℝ^{M × d_out}`. -/
def decodeCloudPILNO (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (Z : Matrix (Fin R) (Fin S) ℝ) (Y : Fin M → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin M) (Fin d_out) ℝ :=
  let V_T := evalCloud (psiFinalPILNO arch σ) Y * Z
  Matrix.of fun m o ↦ arch.decoderChain.realize σ (fun s ↦ V_T m s) o
lemma decodeCloudPILNO_def (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (Z : Matrix (Fin R) (Fin S) ℝ) (Y : Fin M → EuclideanSpace ℝ (Fin d)) :
    decodeCloudPILNO arch σ Z Y =
      let V_T := evalCloud (psiFinalPILNO arch σ) Y * Z
      Matrix.of fun m o ↦ arch.decoderChain.realize σ (fun s ↦ V_T m s) o  := by rfl
/-- Each row `m` of `decodeCloudPILNO arch σ Z Y` equals `decodePointPILNO arch σ Z (Y m)`. -/
@[simp, grind =] theorem decodeCloudPILNO_apply (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ)
    (Z : Matrix (Fin R) (Fin S) ℝ) (Y : Fin M → EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    decodeCloudPILNO arch σ Z Y m = decodePointPILNO arch σ Z (Y m) := by
  ext o; simp only [decodeCloudPILNO_def, decodePointPILNO_def, Matrix.of_apply]
  congr 2; ext s
  simp only [Matrix.mul_apply, evalCloud_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm (psiFinalPILNO arch σ (Y m) r) (Z r s)

/-- End-to-end PILNO prediction `u(y) = D(E(X, f), y)` at a query point `y ∈ ℝ^d`. -/
noncomputable def evalPILNO (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Fin d_out → ℝ :=
  decodePointPILNO arch σ (encodePILNO arch σ ε volΩ X f) y
lemma evalPILNO_def (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    evalPILNO arch σ ε volΩ X f y =
      decodePointPILNO arch σ (encodePILNO arch σ ε volΩ X f) y  := by rfl

/-- Scalar-output specialization `u(y) ∈ ℝ` of `evalPILNO` when `d_out = 1`. -/
noncomputable def evalPILNOScalar (arch : PILNOArch d d_in 1 S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := evalPILNO arch σ ε volΩ X f y 0
lemma evalPILNOScalar_def (arch : PILNOArch d d_in 1 S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    evalPILNOScalar arch σ ε volΩ X f y = evalPILNO arch σ ε volΩ X f y 0  := by rfl
@[simp, grind =] lemma evalPILNOScalar_apply (arch : PILNOArch d d_in 1 S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    evalPILNOScalar arch σ ε volΩ X f y =
      decodePointPILNO arch σ (encodePILNO arch σ ε volΩ X f) y 0  := by rfl

/-- Encoder–decoder factorization (`Z = E(X, f)`, `u(y) = D(Z, y)`). -/
theorem evalPILNO_eq_encode_decode (arch : PILNOArch d d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    let Z := encodePILNO arch σ ε volΩ X f
    ∀ y : EuclideanSpace ℝ (Fin d), evalPILNO arch σ ε volΩ X f y = decodePointPILNO arch σ Z y :=
  fun _ ↦ rfl

/-- Pointwise-to-matrix bridge for the PILNO decoder: for `0 < T`, `D(E(X, f), y)` equals `𝓝_T`
applied to the rank-`R` kernel sum `∑ i, k_T(y, X_i) v_{T-1}(X)_i` without storing `X`. -/
theorem evalPILNO_eq_decoder_kernel_sum (arch : PILNOArch d d_in d_out S R T) (hT : 0 < T)
    (σ : ℝ → ℝ) (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    evalPILNO arch σ ε volΩ X f y =
      arch.decoderChain.realize σ fun s ↦
        ∑ i : Fin N,
          lowRankKernel
            (fun x ↦ (arch.psiChain ⟨T - 1, by omega⟩).realize σ x.ofLp)
            (fun x ↦ (arch.phiChain ⟨T - 1, by omega⟩).realize σ x.ofLp) y (X i) *
          encodeLatentUpTo arch σ ε volΩ X f (T - 1) le_rfl i s := by
  rw [evalPILNO_def, decodePointPILNO_def]; congr 1; ext s
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    encodePILNO_apply arch hT, psiFinalPILNO_of_pos arch σ hT, lowRankKernel_eq_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-! #### Target-Point Smoothness and Decoder-Only Spatial Derivative Decoupling -/

/-- For any `ContDiff ℝ k` activation `σ`, `y ↦ decodePointPILNO arch σ Z y` is `ContDiff ℝ k`. -/
theorem contDiff_decodePointPILNO (arch : PILNOArch d d_in d_out S R T) {k : WithTop ℕ∞}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) (Z : Matrix (Fin R) (Fin S) ℝ) :
    ContDiff ℝ k (fun y ↦ decodePointPILNO arch σ Z y) := by
  have hpsi : ContDiff ℝ k (psiFinalPILNO arch σ) := by
    by_cases hT : 0 < T
    · have hfn : psiFinalPILNO arch σ =
          fun y : EuclideanSpace ℝ (Fin d) ↦ (arch.psiChain ⟨T - 1, by omega⟩).realize σ y.ofLp :=
        funext fun y ↦ psiFinalPILNO_of_pos arch σ hT y
      rw [hfn]
      exact ((arch.psiChain ⟨T - 1, by omega⟩).contDiff_realize hσ).comp
        (PiLp.contDiff_ofLp (p := 2))
    · have hfn : psiFinalPILNO arch σ = fun _ ↦ 0 :=
        funext fun y ↦ by simp only [psiFinalPILNO_def, hT, ↓reduceDIte]
      rw [hfn]; exact contDiff_const
  have hlin : ContDiff ℝ k (fun w : Fin R → ℝ ↦ Zᵀ.mulVec w) := by
    have heval : (fun w : Fin R → ℝ ↦ Zᵀ.mulVec w) = (AffineLayer.mk Zᵀ 0).eval :=
      funext fun w ↦ by simp [AffineLayer.eval_def]
    rw [heval]; exact (AffineLayer.mk Zᵀ 0).contDiff_eval
  exact (arch.decoderChain.contDiff_realize hσ).comp (hlin.comp hpsi)

/-- With `Real.tanh` activation, `y ↦ decodePointPILNO arch Real.tanh Z y` is smooth (`C^∞`). -/
theorem contDiff_decodePointPILNO_tanh (arch : PILNOArch d d_in d_out S R T)
    (Z : Matrix (Fin R) (Fin S) ℝ) : ContDiff ℝ ⊤ (fun y ↦ decodePointPILNO arch Real.tanh Z y) :=
  contDiff_decodePointPILNO arch contDiff_tanh Z
/-- With `Real.tanh` activation, `y ↦ evalPILNO arch Real.tanh ε volΩ X f y` is smooth (`C^∞`). -/
theorem contDiff_evalPILNO_tanh (arch : PILNOArch d d_in d_out S R T) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    ContDiff ℝ ⊤ (fun y ↦ evalPILNO arch Real.tanh ε volΩ X f y) :=
  contDiff_decodePointPILNO_tanh arch (encodePILNO arch Real.tanh ε volΩ X f)
/-- With `Real.tanh` activation, `y ↦ evalPILNOScalar arch Real.tanh ε volΩ X f y` is smooth. -/
theorem contDiff_evalPILNOScalar_tanh (arch : PILNOArch d d_in 1 S R T) (ε volΩ : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    ContDiff ℝ ⊤ (fun y ↦ evalPILNOScalar arch Real.tanh ε volΩ X f y) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (contDiff_evalPILNO_tanh arch ε volΩ X f)

/-- First-order spatial Fréchet derivatives of `evalPILNO` coincide with `decodePointPILNO`. -/
theorem fderiv_evalPILNO_eq_fderiv_decodePoint (arch : PILNOArch d d_in d_out S R T)
    (σ : ℝ → ℝ) (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (evalPILNO arch σ ε volΩ X f) y =
      fderiv ℝ (decodePointPILNO arch σ (encodePILNO arch σ ε volΩ X f)) y  := by rfl
/-- Higher-order spatial Fréchet derivatives of `evalPILNO` coincide with `decodePointPILNO`. -/
theorem iteratedFDeriv_evalPILNO_eq_iteratedFDeriv_decodePoint (arch : PILNOArch d d_in d_out S R T)
    (σ : ℝ → ℝ) (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (m : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (evalPILNO arch σ ε volΩ X f) y =
      iteratedFDeriv ℝ m (decodePointPILNO arch σ (encodePILNO arch σ ε volΩ X f)) y  := by rfl

/-- Decoder-parameter localization: for fixed `Z`, `decodePointPILNO` depends solely on
`decoderChain` and `psiChain` at layer `T - 1`, independent of all encoder parameters. -/
theorem decodePointPILNO_congr_decoder {arch₁ arch₂ : PILNOArch d d_in d_out S R T}
    (hdec : arch₁.decoderChain = arch₂.decoderChain)
    (hpsi : ∀ hT : 0 < T, arch₁.psiChain ⟨T - 1, by omega⟩ = arch₂.psiChain ⟨T - 1, by omega⟩)
    (σ : ℝ → ℝ) (Z : Matrix (Fin R) (Fin S) ℝ) :
    decodePointPILNO arch₁ σ Z = decodePointPILNO arch₂ σ Z := by
  ext y o; rw [decodePointPILNO_def, decodePointPILNO_def, hdec]
  have hpsi_eq : psiFinalPILNO arch₁ σ y = psiFinalPILNO arch₂ σ y := by
    by_cases hT : 0 < T
    · rw [psiFinalPILNO_of_pos arch₁ σ hT, psiFinalPILNO_of_pos arch₂ σ hT, hpsi hT]
    · simp only [psiFinalPILNO_def, hT, ↓reduceDIte]
  rw [hpsi_eq]

/-! #### Operation Complexity Counts -/

/-- Scalar multiplication count `2 * N * R * S` of a low-rank update `Ψ * (Φᵀ * V)`. -/
def lowRankConvMulCount (N R S : ℕ) : ℕ := 2 * N * R * S
lemma lowRankConvMulCount_def (N R S : ℕ) : lowRankConvMulCount N R S = 2 * N * R * S  := by rfl
/-- Scalar multiplication count `N * N * S` of a dense `N × N` kernel product `K * V`. -/
def denseConvMulCount (N S : ℕ) : ℕ := N * N * S
lemma denseConvMulCount_def (N S : ℕ) : denseConvMulCount N S = N * N * S  := by rfl

/-- For `0 < N` and `0 < S`, `lowRankConvMulCount N R S < denseConvMulCount N S ↔ 2 * R < N`. -/
theorem lowRankConvMulCount_lt_denseConvMulCount_iff (hN : 0 < N) (hS : 0 < S) :
    lowRankConvMulCount N R S < denseConvMulCount N S ↔ 2 * R < N := by
  have hlhs : lowRankConvMulCount N R S = (2 * R) * (N * S) := by rw [lowRankConvMulCount_def]; ring
  have hrhs : denseConvMulCount N S = N * (N * S) := by rw [denseConvMulCount_def]; ring
  rw [hlhs, hrhs, Nat.mul_lt_mul_right (Nat.mul_pos hN hS)]

/-- Total kernel multiplication count `(2 * (T - 1) + 1) * N * R * S` of a `T`-layer encoder. -/
def encoderKernelMulCount (N R S T : ℕ) : ℕ := (2 * (T - 1) + 1) * N * R * S
lemma encoderKernelMulCount_def (N R S T : ℕ) :
    encoderKernelMulCount N R S T = (2 * (T - 1) + 1) * N * R * S  := by rfl
/-- Total kernel multiplication count `M * R * S` of decoding `M` target points. -/
def decoderKernelMulCount (M R S : ℕ) : ℕ := M * R * S
lemma decoderKernelMulCount_def (M R S : ℕ) : decoderKernelMulCount M R S = M * R * S  := by rfl

/-- Exact linearity (additivity) of `encoderKernelMulCount` in the sensor-point count `N`. -/
theorem encoderKernelMulCount_add_points (N₁ N₂ R S T : ℕ) :
    encoderKernelMulCount (N₁ + N₂) R S T =
      encoderKernelMulCount N₁ R S T + encoderKernelMulCount N₂ R S T := by
  simp only [encoderKernelMulCount_def]; ring
/-- Exact linearity (additivity) of `decoderKernelMulCount` in the target-point count `M`. -/
theorem decoderKernelMulCount_add_points (M₁ M₂ R S : ℕ) :
    decoderKernelMulCount (M₁ + M₂) R S =
      decoderKernelMulCount M₁ R S + decoderKernelMulCount M₂ R S := by
  simp only [decoderKernelMulCount_def]; ring
/-- For `1 ≤ T`, `encoderKernelMulCount N R S T ≤ 2 * T * N * R * S` (`O(N R S T)`). -/
theorem encoderKernelMulCount_le (hT : 1 ≤ T) :
    encoderKernelMulCount N R S T ≤ 2 * T * N * R * S := by
  rw [encoderKernelMulCount_def]
  have hcoef : 2 * (T - 1) + 1 ≤ 2 * T := by omega
  simpa only [mul_assoc] using Nat.mul_le_mul_right (N * R * S) hcoef

/-! #### Certified Arithmetic-Circuit Execution Model and Asymptotic Scaling -/

/-- Exact multiplication-gate count of a straight-line arithmetic circuit `C`. -/
def mulGateCount {K α β : Type*} (C : NumericalAnalysis.ArithmeticCircuit K α β) : ℕ :=
  ∑ g : Fin C.size, if (C.gates g).op = .mul then 1 else 0

lemma mulGateCount_le_size {K α β : Type*} (C : NumericalAnalysis.ArithmeticCircuit K α β) :
    mulGateCount C ≤ C.size :=
  (Finset.sum_le_sum (s := Finset.univ)
    (f := fun g : Fin C.size ↦ if (C.gates g).op = .mul then 1 else 0)
    (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by simp)

@[simp] lemma mulGateCount_wireMap (K α β : Type*) (f : β → K ⊕ α) :
    mulGateCount (NumericalAnalysis.ArithmeticCircuit.wireMap K α β f) = 0 := by simp [mulGateCount]

@[simp] lemma mulGateCount_mapInput {K α β γ : Type*}
    (C : NumericalAnalysis.ArithmeticCircuit K α β) (f : α → γ) :
    mulGateCount (C.mapInput f) = mulGateCount C  := by rfl

@[simp] lemma mulGateCount_reindexOutput {K α β γ : Type*}
    (C : NumericalAnalysis.ArithmeticCircuit K α β) (g : γ → β) :
    mulGateCount (C.reindexOutput g) = mulGateCount C  := by rfl

lemma mulGateCount_comp {K α β γ : Type*} (C₂ : NumericalAnalysis.ArithmeticCircuit K β γ)
    (C₁ : NumericalAnalysis.ArithmeticCircuit K α β) :
    mulGateCount (C₂.comp C₁) = mulGateCount C₁ + mulGateCount C₂ := by
  unfold mulGateCount
  refine (Fin.sum_univ_add (a := C₁.size) (b := C₂.size) fun g ↦
    if ((C₂.comp C₁).gates g).op = .mul then 1 else 0).trans ?_
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · suffices h : ((C₂.comp C₁).gates (Fin.castAdd C₂.size i)).op = (C₁.gates i).op by rw [h]
    dsimp only [NumericalAnalysis.ArithmeticCircuit.comp]; split_ifs with hk
    · rfl
    · exfalso; simp [i.isLt] at hk
  · suffices h : ((C₂.comp C₁).gates (Fin.natAdd C₁.size i)).op = (C₂.gates i).op by rw [h]
    dsimp only [NumericalAnalysis.ArithmeticCircuit.comp]; split_ifs with hk
    · exfalso; simp at hk
    · simp only [NumericalAnalysis.ArithmeticGate.castLE_op,
        NumericalAnalysis.ArithmeticGate.substGate_op]
      exact congrArg (fun g ↦ (C₂.gates g).op) (Fin.ext (by simp) :
        (⟨(Fin.natAdd C₁.size i).val - C₁.size, _⟩ : Fin C₂.size) = i)

lemma mulGateCount_prod {K α β₁ β₂ : Type*} (C₁ : NumericalAnalysis.ArithmeticCircuit K α β₁)
    (C₂ : NumericalAnalysis.ArithmeticCircuit K α β₂) :
    mulGateCount (C₁.prod C₂) = mulGateCount C₁ + mulGateCount C₂ := by
  unfold mulGateCount
  refine (Fin.sum_univ_add (a := C₁.size) (b := C₂.size) fun g ↦
    if ((C₁.prod C₂).gates g).op = .mul then 1 else 0).trans ?_
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · suffices h : ((C₁.prod C₂).gates (Fin.castAdd C₂.size i)).op = (C₁.gates i).op by rw [h]
    dsimp only [NumericalAnalysis.ArithmeticCircuit.prod]; split_ifs with hk
    · rfl
    · exfalso; simp [i.isLt] at hk
  · suffices h : ((C₁.prod C₂).gates (Fin.natAdd C₁.size i)).op = (C₂.gates i).op by rw [h]
    dsimp only [NumericalAnalysis.ArithmeticCircuit.prod]; split_ifs with hk
    · exfalso; simp at hk
    · simp only [NumericalAnalysis.ArithmeticGate.castLE_op,
        NumericalAnalysis.ArithmeticGate.shiftGates_op]
      exact congrArg (fun g ↦ (C₂.gates g).op) (Fin.ext (by simp) :
        (⟨(Fin.natAdd C₁.size i).val - C₁.size, _⟩ : Fin C₂.size) = i)

lemma mulGateCount_finPi {K α β : Type*} (m : ℕ)
    (C : Fin m → NumericalAnalysis.ArithmeticCircuit K α β) :
    mulGateCount (NumericalAnalysis.ArithmeticCircuit.finPi m C) =
      ∑ i : Fin m, mulGateCount (C i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change mulGateCount ((NumericalAnalysis.ArithmeticCircuit.finPi m (fun i ↦ C i.castSucc)).prod
      (C (Fin.last m))) = _
    rw [mulGateCount_prod, ih, Fin.sum_univ_castSucc]

/-- Straight-line arithmetic circuit computing `∑ j, a_j * b_j` (`size = k + (k - 1)`). -/
noncomputable def dotProdCircuit (k : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ (Fin k ⊕ Fin k) Unit where
  size := k + (k - 1)
  gates g :=
    if hg : g.val < k then
      ⟨.mul, .input (.inl ⟨g.val, hg⟩), .input (.inr ⟨g.val, hg⟩)⟩
    else if _ht : g.val - k = 0 then ⟨.add, .gate ⟨0, by omega⟩, .gate ⟨1, by omega⟩⟩
    else ⟨.add, .gate ⟨k + (g.val - k - 1), by omega⟩, .gate ⟨g.val - k + 1, by omega⟩⟩
  outputs _ :=
    if _hk0 : k = 0 then .const 0
    else if _hk1 : k = 1 then .gate ⟨0, by omega⟩
    else .gate ⟨k + (k - 2), by omega⟩

lemma dotProdCircuit_size_le (k : ℕ) : (dotProdCircuit k).size ≤ 2 * k := by
  change k + (k - 1) ≤ 2 * k; omega

lemma mulGateCount_dotProdCircuit (k : ℕ) : mulGateCount (dotProdCircuit k) = k := by
  unfold mulGateCount
  refine (Fin.sum_univ_add (a := k) (b := k - 1) fun g : Fin (dotProdCircuit k).size ↦
    if ((dotProdCircuit k).gates g).op = .mul then 1 else 0).trans ?_
  have h1 : (∑ j : Fin k, if ((dotProdCircuit k).gates (Fin.castAdd (k - 1) j)).op = .mul
      then 1 else 0) = k := by
    calc ∑ j : Fin k, _ = ∑ _ : Fin k, 1 := Finset.sum_congr rfl fun j _ ↦ by
          suffices h : ((dotProdCircuit k).gates (Fin.castAdd (k - 1) j)).op = .mul by simp [h]
          dsimp only [dotProdCircuit]
          split_ifs with hg <;> first | rfl | (exfalso; simp [j.isLt] at hg)
      _ = k := by simp
  have h2 : (∑ t : Fin (k - 1), if ((dotProdCircuit k).gates (Fin.natAdd k t)).op = .mul
      then 1 else 0) = 0 := by
    calc ∑ t : Fin (k - 1), _ = ∑ _ : Fin (k - 1), 0 := Finset.sum_congr rfl fun t _ ↦ by
          suffices h : ((dotProdCircuit k).gates (Fin.natAdd k t)).op = .add by simp [h]
          dsimp only [dotProdCircuit]; split_ifs with hg <;> first | rfl | (exfalso; simp at hg)
      _ = 0 := by simp
  rw [h1, h2, add_zero]

private lemma dotProdCircuit_gateVal_mul {k : ℕ} (a b : Fin k → ℝ) (i : ℕ) (hi : i < k) :
    (dotProdCircuit k).gateVal (Sum.elim a b)
        ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩ = a ⟨i, hi⟩ * b ⟨i, hi⟩ := by
  rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq]
  have hgate : (dotProdCircuit k).gates ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩ =
      ⟨.mul, .input (.inl ⟨i, hi⟩), .input (.inr ⟨i, hi⟩)⟩ := by
    change (if hg : i < k then _ else _) = _; rw [dite_eq_left hi]
  rw [hgate, NumericalAnalysis.ArithmeticGate.evalVal_mk, NumericalAnalysis.ArithmeticOp.eval_mul]
  rfl

private lemma dotProdCircuit_gateVal_add {k : ℕ} (hk : 2 ≤ k) (a b : Fin k → ℝ) :
    ∀ t (ht : t < k - 1),
      (dotProdCircuit k).gateVal (Sum.elim a b) ⟨k + t, by change k + t < k + (k - 1); omega⟩ =
        ∑ j ∈ Finset.range (t + 2), if hj : j < k then a ⟨j, hj⟩ * b ⟨j, hj⟩ else 0
  | 0, ht => by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq]
    have hgate : (dotProdCircuit k).gates ⟨k + 0, by change k + 0 < k + (k - 1); omega⟩ =
        ⟨.add, .gate ⟨0, by dsimp; omega⟩, .gate ⟨1, by dsimp; omega⟩⟩ := by
      change (if hg : k + 0 < k then _ else if ht' : k + 0 - k = 0 then _ else _) = _
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    rw [hgate, NumericalAnalysis.ArithmeticGate.evalVal_mk, NumericalAnalysis.ArithmeticOp.eval_add]
    change (dotProdCircuit k).gateVal (Sum.elim a b) ⟨0, by change 0 < k + (k - 1); omega⟩ +
        (dotProdCircuit k).gateVal (Sum.elim a b) ⟨1, by change 1 < k + (k - 1); omega⟩ = _
    rw [dotProdCircuit_gateVal_mul a b 0 (by omega), dotProdCircuit_gateVal_mul a b 1 (by omega),
      Finset.sum_range_succ, Finset.sum_range_one, dite_eq_left (by omega), dite_eq_left (by omega)]
  | t + 1, ht => by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq]
    have hgate : (dotProdCircuit k).gates
          ⟨k + (t + 1), by change k + (t + 1) < k + (k - 1); omega⟩ =
        ⟨.add, .gate ⟨k + t, by dsimp; omega⟩, .gate ⟨t + 2, by dsimp; omega⟩⟩ := by
      change (if hg : k + (t + 1) < k then _ else if ht' : k + (t + 1) - k = 0 then _ else _) = _
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [show k + (t + 1) - k - 1 = t by omega, show k + (t + 1) - k + 1 = t + 2 by omega]
    rw [hgate, NumericalAnalysis.ArithmeticGate.evalVal_mk, NumericalAnalysis.ArithmeticOp.eval_add]
    have ih := dotProdCircuit_gateVal_add hk a b t (by omega)
    change (dotProdCircuit k).gateVal (Sum.elim a b)
          ⟨k + t, by change k + t < k + (k - 1); omega⟩ +
        (dotProdCircuit k).gateVal (Sum.elim a b)
          ⟨t + 2, by change t + 2 < k + (k - 1); omega⟩ = _
    rw [ih, dotProdCircuit_gateVal_mul a b (t + 2) (by omega)]
    conv_rhs => rw [Finset.sum_range_succ, dite_eq_left (by omega)]

/-- Semantic correctness of `dotProdCircuit k`: evaluates to `∑ j : Fin k, a j * b j`. -/
theorem dotProdCircuit_eval (k : ℕ) (a b : Fin k → ℝ) :
    (dotProdCircuit k).eval (Sum.elim a b) () = ∑ j : Fin k, a j * b j := by
  rw [NumericalAnalysis.ArithmeticCircuit.eval_def, NumericalAnalysis.ArithmeticCircuit.wireVal_def]
  change NumericalAnalysis.ArithmeticWire.evalVal (Sum.elim a b) _
      (if _hk0 : k = 0 then .const 0
       else if _hk1 : k = 1 then .gate ⟨0, by dsimp [dotProdCircuit]; omega⟩
       else .gate ⟨k + (k - 2), by dsimp [dotProdCircuit]; omega⟩) = _
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [dite_eq_right hk0]
    by_cases hk1 : k = 1
    · subst hk1
      rw [dite_eq_left rfl, NumericalAnalysis.ArithmeticWire.evalVal_gate,
        dotProdCircuit_gateVal_mul a b 0 (by omega), Fin.sum_univ_one]; rfl
    · rw [dite_eq_right hk1, NumericalAnalysis.ArithmeticWire.evalVal_gate]
      change (dotProdCircuit k).gateVal (Sum.elim a b)
          ⟨k + (k - 2), by change k + (k - 2) < k + (k - 1); omega⟩ = _
      rw [dotProdCircuit_gateVal_add (by omega) a b (k - 2) (by omega),
        show k - 2 + 2 = k by omega, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]

/-- Straight-line arithmetic circuit multiplying an `m × k` matrix by a `k × n` matrix. -/
noncomputable def matMulCircuit (m k n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ ((Fin m × Fin k) ⊕ (Fin k × Fin n)) (Fin m × Fin n) :=
  (NumericalAnalysis.ArithmeticCircuit.finPi m fun i ↦
    NumericalAnalysis.ArithmeticCircuit.finPi n fun j ↦
      (dotProdCircuit k).mapInput
        (Sum.elim (fun p ↦ .inl (i, p)) (fun p ↦ .inr (p, j)))).reindexOutput
    (fun ⟨i, j⟩ ↦ (i, j, ()))

theorem matMulCircuit_size_le (m k n : ℕ) : (matMulCircuit m k n).size ≤ 2 * m * k * n := by
  rw [show (matMulCircuit m k n).size = m * (n * (dotProdCircuit k).size) from by
    simp [matMulCircuit, NumericalAnalysis.ArithmeticCircuit.finPi_size]]
  calc m * (n * (dotProdCircuit k).size) ≤ m * (n * (2 * k)) :=
        Nat.mul_le_mul_left m (Nat.mul_le_mul_left n (dotProdCircuit_size_le k))
    _ = 2 * m * k * n := by ring

theorem mulGateCount_matMulCircuit (m k n : ℕ) :
    mulGateCount (matMulCircuit m k n) = m * k * n := by
  simp only [matMulCircuit, mulGateCount_reindexOutput, mulGateCount_finPi, mulGateCount_mapInput,
    mulGateCount_dotProdCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Semantic correctness of `matMulCircuit m k n`: computes `(A * B) i j` exactly. -/
theorem matMulCircuit_eval (m k n : ℕ) (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (matMulCircuit m k n).eval (Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)) (i, j) =
      (A * B) i j := by
  dsimp only [matMulCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
    NumericalAnalysis.ArithmeticCircuit.eval_finPi,
    NumericalAnalysis.ArithmeticCircuit.eval_finPi,
    NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
  have henv : (fun x : Fin k ⊕ Fin k ↦
        Sum.elim (fun p : Fin m × Fin k ↦ A p.1 p.2) (fun p : Fin k × Fin n ↦ B p.1 p.2)
          (Sum.elim (fun p ↦ .inl (i, p)) (fun p ↦ .inr (p, j)) x)) =
      Sum.elim (fun p ↦ A i p) (fun p ↦ B p j) := by ext x; cases x <;> rfl
  rw [henv, dotProdCircuit_eval, Matrix.mul_apply]

/-- Certified right-parenthesized low-rank kernel convolution circuit computing `Ψ * (Φᵀ * V)`. -/
noncomputable def lowRankConvCircuit (N R S : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Fin N × Fin R) ⊕ ((Fin N × Fin R) ⊕ (Fin N × Fin S))) (Fin N × Fin S) :=
  (matMulCircuit N R S).comp
    ((NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
        ((Fin N × Fin R) ⊕ ((Fin N × Fin R) ⊕ (Fin N × Fin S))) (Fin N × Fin R)
        (fun p ↦ .inr (.inl p))).prod
      ((matMulCircuit R N S).mapInput
        (Sum.elim (fun p ↦ .inr (.inl (p.2, p.1))) (fun p ↦ .inr (.inr p)))))

theorem lowRankConvCircuit_size_le (N R S : ℕ) :
    (lowRankConvCircuit N R S).size ≤ 4 * N * R * S := by
  change (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ _ _ _).size +
      (matMulCircuit R N S).size + (matMulCircuit N R S).size ≤ 4 * N * R * S
  rw [NumericalAnalysis.ArithmeticCircuit.wireMap_size, zero_add]
  have h1 := matMulCircuit_size_le R N S; have h2 := matMulCircuit_size_le N R S; linarith

theorem mulGateCount_lowRankConvCircuit (N R S : ℕ) :
    mulGateCount (lowRankConvCircuit N R S) = lowRankConvMulCount N R S := by
  dsimp only [lowRankConvCircuit]
  rw [mulGateCount_comp, mulGateCount_prod, mulGateCount_wireMap, zero_add, mulGateCount_mapInput,
    mulGateCount_matMulCircuit, mulGateCount_matMulCircuit, lowRankConvMulCount_def]; ring

/-- Semantic correctness of `lowRankConvCircuit`: evaluates to `(Ψ * (Φᵀ * V)) i s`. -/
theorem lowRankConvCircuit_eval (N R S : ℕ) (Ψ Φ : Matrix (Fin N) (Fin R) ℝ)
    (V : Matrix (Fin N) (Fin S) ℝ) (i : Fin N) (s : Fin S) :
    (lowRankConvCircuit N R S).eval
        (Sum.elim (fun p ↦ Ψ p.1 p.2)
          (Sum.elim (fun p ↦ Φ p.1 p.2) (fun p ↦ V p.1 p.2))) (i, s) =
      (Ψ * (Φᵀ * V)) i s := by
  dsimp only [lowRankConvCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.eval_comp]
  set env := Sum.elim (fun p : Fin N × Fin R ↦ Ψ p.1 p.2)
    (Sum.elim (fun p : Fin N × Fin R ↦ Φ p.1 p.2) (fun p : Fin N × Fin S ↦ V p.1 p.2))
  have hout : ∀ x : (Fin N × Fin R) ⊕ (Fin R × Fin S),
      ((NumericalAnalysis.ArithmeticCircuit.wireMap ℝ _ (Fin N × Fin R)
          (fun p ↦ .inr (.inl p))).prod
        ((matMulCircuit R N S).mapInput
          (Sum.elim (fun p ↦ .inr (.inl (p.2, p.1))) (fun p ↦ .inr (.inr p))))).eval env x =
      Sum.elim (fun p ↦ Ψ p.1 p.2) (fun p ↦ (Φᵀ * V) p.1 p.2) x := by
    rintro (p | p)
    · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]; rfl
    · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
        NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
      have henv2 : (fun y : (Fin R × Fin N) ⊕ (Fin N × Fin S) ↦
            env (Sum.elim (fun q : Fin R × Fin N ↦ .inr (.inl (q.2, q.1)))
              (fun q : Fin N × Fin S ↦ .inr (.inr q)) y)) =
          Sum.elim (fun q ↦ (Φᵀ) q.1 q.2) (fun q ↦ V q.1 q.2) := by ext y; cases y <;> rfl
      rw [henv2, matMulCircuit_eval]; rfl
  rw [NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ hout, matMulCircuit_eval]

/-- Certified `mcLatentUpdateMatrix` bridge via `lowRankConvCircuit`. -/
theorem mcLatentUpdateMatrix_eq_lowRankConvCircuit (volΩ : ℝ) (Ψ Φ : Matrix (Fin N) (Fin R) ℝ)
    (V : Matrix (Fin N) (Fin S) ℝ) (j : Fin N) (s : Fin S) :
    mcLatentUpdateMatrix volΩ Ψ Φ V j s =
      V j s + (volΩ / (N : ℝ)) *
        (lowRankConvCircuit N R S).eval
          (Sum.elim (fun p ↦ Ψ p.1 p.2)
            (Sum.elim (fun p ↦ Φ p.1 p.2) (fun p ↦ V p.1 p.2))) (j, s) := by
  rw [mcLatentUpdateMatrix_apply, lowRankConvCircuit_eval]

/-- Naive dense-kernel matrix circuit computing `(Ψ * Φᵀ) * V` by materializing `Ψ * Φᵀ`. -/
noncomputable def denseConvCircuit (N R S : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Fin N × Fin R) ⊕ ((Fin N × Fin R) ⊕ (Fin N × Fin S))) (Fin N × Fin S) :=
  (matMulCircuit N N S).comp
    (((matMulCircuit N R N).mapInput
        (Sum.elim (fun p ↦ .inl p) (fun p ↦ .inr (.inl (p.2, p.1))))).prod
      (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ _ (Fin N × Fin S)
        (fun p ↦ .inr (.inr (.inr p)))))

theorem mulGateCount_denseConvCircuit (N R S : ℕ) :
    mulGateCount (denseConvCircuit N R S) = N * N * R + N * N * S := by
  dsimp only [denseConvCircuit]
  rw [mulGateCount_comp, mulGateCount_prod, mulGateCount_mapInput, mulGateCount_matMulCircuit,
    mulGateCount_wireMap, add_zero, mulGateCount_matMulCircuit]
  ring

/-- Semantic equivalence between `denseConvCircuit` and `lowRankConvCircuit`. -/
theorem denseConvCircuit_eval_eq_lowRankConvCircuit_eval (N R S : ℕ)
    (Ψ Φ : Matrix (Fin N) (Fin R) ℝ) (V : Matrix (Fin N) (Fin S) ℝ) (i : Fin N) (s : Fin S) :
    (denseConvCircuit N R S).eval
        (Sum.elim (fun p ↦ Ψ p.1 p.2)
          (Sum.elim (fun p ↦ Φ p.1 p.2) (fun p ↦ V p.1 p.2))) (i, s) =
      (lowRankConvCircuit N R S).eval
        (Sum.elim (fun p ↦ Ψ p.1 p.2)
          (Sum.elim (fun p ↦ Φ p.1 p.2) (fun p ↦ V p.1 p.2))) (i, s) := by
  rw [lowRankConvCircuit_eval]; dsimp only [denseConvCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.eval_comp]
  set env := Sum.elim (fun p : Fin N × Fin R ↦ Ψ p.1 p.2)
    (Sum.elim (fun p : Fin N × Fin R ↦ Φ p.1 p.2) (fun p : Fin N × Fin S ↦ V p.1 p.2))
  have hout : ∀ x : (Fin N × Fin N) ⊕ (Fin N × Fin S),
      (((matMulCircuit N R N).mapInput
          (Sum.elim (fun p ↦ .inl p) (fun p ↦ .inr (.inl (p.2, p.1))))).prod
        (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ _ (Fin N × Fin S)
          (fun p ↦ .inr (.inr (.inr p))))).eval env x =
      Sum.elim (fun p ↦ (Ψ * Φᵀ) p.1 p.2) (fun p ↦ V p.1 p.2) x := by
    rintro (p | p)
    · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
      have henv2 : (fun y : (Fin N × Fin R) ⊕ (Fin R × Fin N) ↦
            env (Sum.elim (fun q : Fin N × Fin R ↦ .inl q)
              (fun q : Fin R × Fin N ↦ .inr (.inl (q.2, q.1))) y)) =
          Sum.elim (fun q ↦ Ψ q.1 q.2) (fun q ↦ (Φᵀ) q.1 q.2) := by ext y; cases y <;> rfl
      rw [henv2, matMulCircuit_eval]; rfl
    · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]; rfl
  rw [NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ hout, matMulCircuit_eval,
    Matrix.mul_assoc]

/-- Strict multiplication-gate advantage of `lowRankConvCircuit` over `denseConvCircuit`
whenever `0 < N`, `0 < S`, and `2 * R < N`. -/
theorem mulGateCount_lowRankConvCircuit_lt_denseConvCircuit (hN : 0 < N) (hS : 0 < S)
    (hR : 2 * R < N) :
    mulGateCount (lowRankConvCircuit N R S) < mulGateCount (denseConvCircuit N R S) := by
  rw [mulGateCount_lowRankConvCircuit, mulGateCount_denseConvCircuit, lowRankConvMulCount_def]
  have h1 : 2 * N * R * S < N * N * S := by
    calc 2 * N * R * S = (2 * R) * (N * S) := by ring
      _ < N * (N * S) := Nat.mul_lt_mul_of_pos_right hR (Nat.mul_pos hN hS)
      _ = N * N * S := by ring
  omega

/-- Certified `T`-layer PILNO encoder kernel-contraction circuit executing `T - 1` low-rank kernel
updates (`lowRankConvCircuit N R S`) and the final latent projection (`Φ_Tᵀ * V_{T-1}`). -/
noncomputable def encoderKernelCircuit (N R S T : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Fin (T - 1) × ((Fin N × Fin R) ⊕ ((Fin N × Fin R) ⊕ (Fin N × Fin S)))) ⊕
        ((Fin R × Fin N) ⊕ (Fin N × Fin S)))
      ((Fin (T - 1) × (Fin N × Fin S)) ⊕ (Fin R × Fin S)) :=
  if _hT : 0 < T then
    (NumericalAnalysis.ArithmeticCircuit.finPi (T - 1) fun t ↦
      (lowRankConvCircuit N R S).mapInput (fun p ↦ .inl (t, p))).prod
      ((matMulCircuit R N S).mapInput (fun p ↦ .inr p))
  else
    NumericalAnalysis.ArithmeticCircuit.wireMap ℝ _ _ (fun _ ↦ .inl (0 : ℝ))

theorem encoderKernelCircuit_size_le (N R S T : ℕ) :
    (encoderKernelCircuit N R S T).size ≤ 4 * T * N * R * S := by
  dsimp only [encoderKernelCircuit]
  by_cases hT : 0 < T
  · rw [dite_eq_left hT, NumericalAnalysis.ArithmeticCircuit.prod_size,
      NumericalAnalysis.ArithmeticCircuit.finPi_size,
      NumericalAnalysis.ArithmeticCircuit.mapInput_size]
    simp only [NumericalAnalysis.ArithmeticCircuit.mapInput_size, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 := lowRankConvCircuit_size_le N R S
    have h2 := matMulCircuit_size_le R N S
    calc (T - 1) * (lowRankConvCircuit N R S).size + (matMulCircuit R N S).size
        ≤ (T - 1) * (4 * N * R * S) + 4 * N * R * S :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (by linarith)
      _ = ((T - 1) + 1) * (4 * N * R * S) := by ring
      _ = 4 * T * N * R * S := by rw [Nat.sub_add_cancel hT]; ring
  · rw [dite_eq_right hT, NumericalAnalysis.ArithmeticCircuit.wireMap_size]; omega

/-- Exact multiplication-gate count of `encoderKernelCircuit` for `0 < T`. -/
theorem mulGateCount_encoderKernelCircuit (hT : 0 < T) (N R S : ℕ) :
    mulGateCount (encoderKernelCircuit N R S T) = encoderKernelMulCount N R S T := by
  dsimp only [encoderKernelCircuit]
  rw [dite_eq_left hT, mulGateCount_prod, mulGateCount_finPi, mulGateCount_mapInput,
    mulGateCount_matMulCircuit]
  simp only [mulGateCount_mapInput, mulGateCount_lowRankConvCircuit, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, lowRankConvMulCount_def,
    encoderKernelMulCount_def]; ring

/-- Semantic correctness of `encoderKernelCircuit` for `0 < T`. -/
theorem encoderKernelCircuit_eval (hT : 0 < T) (N R S : ℕ)
    (Ψ Φ : Fin (T - 1) → Matrix (Fin N) (Fin R) ℝ) (V : Fin (T - 1) → Matrix (Fin N) (Fin S) ℝ)
    (Φ_T : Matrix (Fin N) (Fin R) ℝ) (V_last : Matrix (Fin N) (Fin S) ℝ) :
    let env := Sum.elim
      (fun p : Fin (T - 1) × ((Fin N × Fin R) ⊕ ((Fin N × Fin R) ⊕ (Fin N × Fin S))) ↦
        Sum.elim (fun q ↦ Ψ p.1 q.1 q.2)
          (Sum.elim (fun q ↦ Φ p.1 q.1 q.2) (fun q ↦ V p.1 q.1 q.2)) p.2)
      (Sum.elim (fun q : Fin R × Fin N ↦ (Φ_Tᵀ) q.1 q.2) (fun q : Fin N × Fin S ↦ V_last q.1 q.2))
    (∀ t i s, (encoderKernelCircuit N R S T).eval env (.inl (t, (i, s))) =
        (Ψ t * ((Φ t)ᵀ * V t)) i s) ∧
      (∀ r s, (encoderKernelCircuit N R S T).eval env (.inr (r, s)) = (Φ_Tᵀ * V_last) r s) := by
  intro env; dsimp only [encoderKernelCircuit]; rw [dite_eq_left hT]
  refine ⟨fun t i s ↦ ?_, fun r s ↦ ?_⟩
  · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
      NumericalAnalysis.ArithmeticCircuit.eval_finPi,
      NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
    exact lowRankConvCircuit_eval N R S (Ψ t) (Φ t) (V t) i s
  · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
      NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
    exact matMulCircuit_eval R N S Φ_Tᵀ V_last r s

/-- Certified PILNO decoder kernel-contraction circuit computing `Ψ_T * Z` on `M` target points. -/
noncomputable def decoderKernelCircuit (M R S : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ ((Fin M × Fin R) ⊕ (Fin R × Fin S)) (Fin M × Fin S) :=
  matMulCircuit M R S

theorem decoderKernelCircuit_size_le (M R S : ℕ) :
    (decoderKernelCircuit M R S).size ≤ 2 * M * R * S := matMulCircuit_size_le M R S

theorem mulGateCount_decoderKernelCircuit (M R S : ℕ) :
    mulGateCount (decoderKernelCircuit M R S) = decoderKernelMulCount M R S :=
  mulGateCount_matMulCircuit M R S

theorem decoderKernelCircuit_eval (M R S : ℕ) (Ψ_T : Matrix (Fin M) (Fin R) ℝ)
    (Z : Matrix (Fin R) (Fin S) ℝ) (m : Fin M) (s : Fin S) :
    (decoderKernelCircuit M R S).eval
        (Sum.elim (fun p ↦ Ψ_T p.1 p.2) (fun p ↦ Z p.1 p.2)) (m, s) = (Ψ_T * Z) m s :=
  matMulCircuit_eval M R S Ψ_T Z m s

/-- Formal joint `O(N R S)` circuit-size complexity bound (`Cslib.CostIsBigO`). -/
theorem costIsBigO_lowRankConvCircuit :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * p.2.1 * p.2.2) id
      (fun p ↦ (lowRankConvCircuit p.1 p.2.1 p.2.2).size) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun p : ℕ × ℕ × ℕ ↦ 4 * p.1 * p.2.1 * p.2.2)
    (fun _ _ h ↦ Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h.1) h.2.1) h.2.2)
    ?_ (fun p ↦ lowRankConvCircuit_size_le p.1 p.2.1 p.2.2)
  rw [show (fun p : ℕ × ℕ × ℕ ↦ ((4 * p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) =
      fun p : ℕ × ℕ × ℕ ↦ (4 : ℝ) * ((p.1 : ℝ) * p.2.1 * p.2.2) from by ext p; push_cast; ring]
  exact Asymptotics.isBigO_const_mul_self (4 : ℝ) _ Filter.atTop

/-- Formal joint `O(N R S T)` circuit-size complexity bound (`Cslib.CostIsBigO`). -/
theorem costIsBigO_encoderKernelCircuit :
    Cslib.CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * p.2.1 * p.2.2.1 * p.2.2.2) id
      (fun p ↦ (encoderKernelCircuit p.1 p.2.1 p.2.2.1 p.2.2.2).size) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ × ℕ × ℕ ↦ 4 * p.2.2.2 * p.1 * p.2.1 * p.2.2.1)
    (fun _ _ h ↦ Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h.2.2.2) h.1)
      h.2.1) h.2.2.1) ?_ (fun p ↦ encoderKernelCircuit_size_le p.1 p.2.1 p.2.2.1 p.2.2.2)
  rw [show (fun p : ℕ × ℕ × ℕ × ℕ ↦ ((4 * p.2.2.2 * p.1 * p.2.1 * p.2.2.1 : ℕ) : ℝ)) =
      fun p ↦ (4 : ℝ) * ((p.1 : ℝ) * p.2.1 * p.2.2.1 * p.2.2.2) from by ext p; push_cast; ring]
  exact Asymptotics.isBigO_const_mul_self (4 : ℝ) _ Filter.atTop

/-- Formal joint `O(M R S)` circuit-size complexity bound (`Cslib.CostIsBigO`). -/
theorem costIsBigO_decoderKernelCircuit :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * p.2.1 * p.2.2) id
      (fun p ↦ (decoderKernelCircuit p.1 p.2.1 p.2.2).size) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun p : ℕ × ℕ × ℕ ↦ 2 * p.1 * p.2.1 * p.2.2)
    (fun _ _ h ↦ Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h.1) h.2.1) h.2.2)
    ?_ (fun p ↦ decoderKernelCircuit_size_le p.1 p.2.1 p.2.2)
  rw [show (fun p : ℕ × ℕ × ℕ ↦ ((2 * p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) =
      fun p : ℕ × ℕ × ℕ ↦ (2 : ℝ) * ((p.1 : ℝ) * p.2.1 * p.2.2) from by ext p; push_cast; ring]
  exact Asymptotics.isBigO_const_mul_self (2 : ℝ) _ Filter.atTop

/-- Linear `O(N)` scaling in sensor-point count `N` for fixed `(R, S, T)`. -/
theorem costIsBigO_encoderKernelCircuit_points (R S T : ℕ) :
    Cslib.CostIsBigO Filter.atTop (fun N : ℕ ↦ (N : ℝ)) id
      (fun N ↦ (encoderKernelCircuit N R S T).size) :=
  Cslib.CostIsBigO.of_le_add_mul 0 (4 * T * R * S) fun N ↦
    (encoderKernelCircuit_size_le N R S T).trans_eq (by dsimp; ring)

/-- Linear `O(M)` scaling in target-point count `M` for fixed `(R, S)`. -/
theorem costIsBigO_decoderKernelCircuit_points (R S : ℕ) :
    Cslib.CostIsBigO Filter.atTop (fun M : ℕ ↦ (M : ℝ)) id
      (fun M ↦ (decoderKernelCircuit M R S).size) :=
  Cslib.CostIsBigO.of_le_add_mul 0 (2 * R * S) fun M ↦
    (decoderKernelCircuit_size_le M R S).trans_eq (by dsimp; ring)


/-! #### Concrete Section 4.1 & 4.2 PILNO Architectures and Exact Parameter Counts -/

private lemma chain_paramCount_eq_of_dims_eq {m n : ℕ} {c₁ c₂ : ANNChain m n}
    (h : c₁.dims = c₂.dims) : c₁.paramCount = c₂.paramCount :=
  ANN.paramCount_eq_of_dims_eq (Φ₁ := ⟨m, n, c₁⟩) (Φ₂ := ⟨m, n, c₂⟩) h

/-- Concrete symmetric-kernel PILNO architecture for Section 4.1 (`S = 50, R = 100, T = 4`). -/
def funcFittingPILNOArch : PILNOArch 2 1 1 50 100 4 :=
  PILNOArch.ofSymmetric
    (ANNChain.cons ⟨0, 0⟩ (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩)))
    (fun _ ↦ unitLayerNorm 50)
    (fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩))
    (fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 2 50)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩)))
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 10) (ANNChain.single ⟨0, 0⟩)))

/-- Every `arch : PILNOArch 2 1 1 50 100 4` with the Section 4.1 subnetwork dimension tuples has
exact symmetric trainable parameter count `55071` (`5200 + 3 * 5200 + 4 * 7800 + 3071`). -/
theorem funcFittingPILNO_symmParamCount_eq (arch : PILNOArch 2 1 1 50 100 4)
    (hemb : arch.embedChain.dims = [1, 50, 50, 50])
    (hlat : ∀ t, (arch.latentChain t).dims = [50, 50, 50])
    (hphi : ∀ t, (arch.phiChain t).dims = [2, 50, 50, 100])
    (hdec : arch.decoderChain.dims = [50, 50, 10, 1]) : arch.symmParamCount = 55071 := by
  have hemb_c := chain_paramCount_eq_of_dims_eq (c₂ := funcFittingPILNOArch.embedChain) hemb
  have hlat_c := fun t ↦
    chain_paramCount_eq_of_dims_eq (c₂ := funcFittingPILNOArch.latentChain t) (hlat t)
  have hphi_c := fun t ↦
    chain_paramCount_eq_of_dims_eq (c₂ := funcFittingPILNOArch.phiChain t) (hphi t)
  have hdec_c := chain_paramCount_eq_of_dims_eq (c₂ := funcFittingPILNOArch.decoderChain) hdec
  simp only [PILNOArch.symmParamCount_def, hemb_c, hlat_c, hphi_c, hdec_c,
    layerNormParamCount_eq]; rfl

/-- `funcFittingPILNOArch` has `55071` symmetric trainable parameters. -/
theorem funcFittingPILNOArch_symmParamCount : funcFittingPILNOArch.symmParamCount = 55071 :=
  funcFittingPILNO_symmParamCount_eq funcFittingPILNOArch rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- Concrete symmetric-kernel PILNO architecture for Section 4.2 (`S = 50, R = 200, T = 7`). -/
def poissonPILNOArch : PILNOArch 2 1 1 50 200 7 :=
  PILNOArch.ofSymmetric
    (ANNChain.cons ⟨0, 0⟩ (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩)))
    (fun _ ↦ unitLayerNorm 50)
    (fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩))
    (fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 2 50)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50)
        (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩))))
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 10) (ANNChain.single ⟨0, 0⟩)))

section PoissonParamCount
variable (arch : PILNOArch 2 1 1 50 200 7) (hemb : arch.embedChain.dims = [1, 50, 50, 50])
  (hlat : ∀ t, (arch.latentChain t).dims = [50, 50, 50])
  (hphi : ∀ t, (arch.phiChain t).dims = [2, 50, 50, 50, 200])
  (hdec : arch.decoderChain.dims = [50, 50, 10, 1])

include hemb hlat hphi hdec in
/-- Every `arch : PILNOArch 2 1 1 50 200 7` matching the Section 4.2 subnetwork dimension tuples
has exact symmetric trainable parameter count `147621` (`5200 + 6 * 5200 + 7 * 15450 + 3071`). -/
theorem poissonPILNO_symmParamCount_eq : arch.symmParamCount = 147621 := by
  have hemb_c := chain_paramCount_eq_of_dims_eq (c₂ := poissonPILNOArch.embedChain) hemb
  have hlat_c := fun t ↦
    chain_paramCount_eq_of_dims_eq (c₂ := poissonPILNOArch.latentChain t) (hlat t)
  have hphi_c := fun t ↦
    chain_paramCount_eq_of_dims_eq (c₂ := poissonPILNOArch.phiChain t) (hphi t)
  have hdec_c := chain_paramCount_eq_of_dims_eq (c₂ := poissonPILNOArch.decoderChain) hdec
  simp only [PILNOArch.symmParamCount_def, hemb_c, hlat_c, hphi_c, hdec_c,
    layerNormParamCount_eq]; rfl

include hemb hlat hphi hdec in
/-- Discrepancy witness for Section 4.2: `arch.symmParamCount ≠ 147623`. -/
theorem poissonPILNO_symmParamCount_ne_printed : arch.symmParamCount ≠ 147623 := by
  rw [poissonPILNO_symmParamCount_eq arch hemb hlat hphi hdec]; omega

include hemb hlat hphi hdec in
/-- Without affine layer-normalization parameters, every Section 4.2 `PILNOArch 2 1 1 50 200 7`
has exact symmetric parameter count `147021` (`5200 + 6 * 5100 + 7 * 15450 + 3071`). -/
theorem poissonPILNO_symmParamCount_withoutLN_eq : arch.symmParamCountWithoutLN = 147021 := by
  have hemb_c := chain_paramCount_eq_of_dims_eq (c₂ := poissonPILNOArch.embedChain) hemb
  have hlat_c := fun t ↦
    chain_paramCount_eq_of_dims_eq (c₂ := poissonPILNOArch.latentChain t) (hlat t)
  have hphi_c := fun t ↦
    chain_paramCount_eq_of_dims_eq (c₂ := poissonPILNOArch.phiChain t) (hphi t)
  have hdec_c := chain_paramCount_eq_of_dims_eq (c₂ := poissonPILNOArch.decoderChain) hdec
  simp only [PILNOArch.symmParamCountWithoutLN_def, hemb_c, hlat_c, hphi_c, hdec_c]; rfl

include hemb hlat hphi hdec in
/-- Discrepancy witness for Section 4.2 without layer-norm parameters:
`arch.symmParamCountWithoutLN ≠ 147623`. -/
theorem poissonPILNO_symmParamCount_withoutLN_ne_printed :
    arch.symmParamCountWithoutLN ≠ 147623 := by
  rw [poissonPILNO_symmParamCount_withoutLN_eq arch hemb hlat hphi hdec]; omega

include hemb hlat hphi hdec in
/-- Units-digit parity check for Section 4.2: `arch.symmParamCount % 10 = 1`. -/
theorem poissonPILNO_symmParamCount_mod_ten : arch.symmParamCount % 10 = 1 := by
  rw [poissonPILNO_symmParamCount_eq arch hemb hlat hphi hdec]

include hemb hlat hphi hdec in
/-- Augmenting any Section 4.2 `PILNOArch 2 1 1 50 200 7` with `L_scale : AffineLayer 1 1` (`2`
parameters) yields `147623` total parameters. -/
theorem poissonPILNO_symmParamCount_add_scalarAffine (L_scale : AffineLayer 1 1) :
    arch.symmParamCount + L_scale.paramCount = 147623 := by
  rw [poissonPILNO_symmParamCount_eq arch hemb hlat hphi hdec, AffineLayer.paramCount_eq]
end PoissonParamCount

/-- Non-degenerate Section 4.2 instance check on `poissonPILNOArch`. -/
theorem poissonPILNOArch_spec :
    poissonPILNOArch.embedChain.HasPosDims ∧ (∀ t, (poissonPILNOArch.latentChain t).HasPosDims) ∧
      (∀ t, (poissonPILNOArch.phiChain t).HasPosDims) ∧ poissonPILNOArch.decoderChain.HasPosDims ∧
      poissonPILNOArch.psiChain = poissonPILNOArch.phiChain ∧
      poissonPILNOArch.symmParamCount = 147621 ∧ poissonPILNOArch.symmParamCount ≠ 147623 := by
  have hpos_of_dims {m n : ℕ} {c : ANNChain m n} {l : List ℕ}
      (hl : c.dims = l) (hp : ∀ d ∈ l, 0 < d) : c.HasPosDims := by
    rw [ANNChain.hasPosDims_def, hl]; exact hp
  refine ⟨hpos_of_dims (l := [1, 50, 50, 50]) rfl (by decide),
    fun _ ↦ hpos_of_dims (l := [50, 50, 50]) rfl (by decide),
    fun _ ↦ hpos_of_dims (l := [2, 50, 50, 50, 200]) rfl (by decide),
    hpos_of_dims (l := [50, 50, 10, 1]) rfl (by decide), rfl,
    poissonPILNO_symmParamCount_eq poissonPILNOArch rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl,
    poissonPILNO_symmParamCount_ne_printed poissonPILNOArch rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl⟩

end PILNOArchitecture

end Papers.arxiv_2509_07687
