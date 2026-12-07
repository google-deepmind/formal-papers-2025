module

/- Source paper attribution (adapted work):
   Title: Generative Models for Parameter Space Reduction applied to Reduced Order Modelling
   Creators: Guglielmo Padula, Gianluigi Rozza
   Source: arXiv:2506.09721 (v1, 2025-06-11), https://arxiv.org/abs/2506.09721
   Copyright: Copyright © 2025 Guglielmo Padula, Gianluigi Rozza
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied. -/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# ReLU Neural Networks, Pushforward Universal Approximation, and Generative Model Architectures

This module formalizes Sections 1.2 and 1.3 of Guglielmo Padula and Gianluigi Rozza,
*Generative Models for Parameter Space Reduction applied to Reduced Order Modelling*
(`arXiv:2506.09721v1`), under standard Lean axioms.

## Main declarations
- **ReLU networks and autoencoders**: `NeuralNetwork.ANN.realizeEuclid` (`_def`, `_apply`,
  `continuous_realizeEuclid`, `measurable_realizeEuclid`, `realizeEuclid_concRelu`),
  `NeuralNetwork.reluNetworkClass` (`_def`, `mem_reluNetworkClass_iff`,
  `continuous_of_mem_reluNetworkClass`, `measurable_of_mem_reluNetworkClass`,
  `reluNetworkClass_mono_width`, `reluNetworkClass_mono_depth`, `reluNetworkClass_mono`,
  `affine_mem_reluNetworkClass`, `affineMap_mem_reluNetworkClass`, `comp_mem_reluNetworkClass`,
  `autoencoder_mem_reluNetworkClass`).
- **Pushforward universal approximation in `W₁`**:
  `NeuralNetwork.exists_reluNetworkClass_pushforward_wasserstein_lt` (`P₁` approximated in `W₁` by
  `P₂.map f` for `P₂ ≪ volume`, `0 < k`, `0 < n`, `f ∈ reluNetworkClass k n W 1`), with
  sharpness at `k = 0` (`NeuralNetwork.wasserstein_pushforward_zero_dim_eq_dirac`,
  `NeuralNetwork.exists_not_pushforward_approx_zero_dim`).
- **Smoothed generative density**: `NeuralNetwork.smoothedGenerativeDensity` (`_def`, `_nonneg`,
  `integrable_smoothedGenerativeDensity`, `integral_smoothedGenerativeDensity_eq_one`).
- **Generative model architectures (§1.3.1–§1.3.6)**:
  - VAE: `vaeIsotropicGaussianKL_eq`, `klDiv_vaeIsotropicGaussian`, `vaeIsotropicGaussianKL_nonneg`.
  - AAE: `aaeObjective` (`_def`, `_eq`), `aaeAdversarialTerm_le_jensenShannonDiv`.
  - BEGAN: `beganLoss` (`_def`, `_nonneg`), `beganObjective` (`_def`),
    `abs_beganObjective_le_wasserstein_losses`, `beganObjective_of_equilibrium`.
  - Normalising Flows: `normalisingFlow_det_fderiv_symm_ne_zero`,
    `normalisingFlow_map_withDensity`, `normalisingFlow_log_density_eq` (`_of_contDiff`),
    `nfAutoencoderObjective` (`_def`, `_eq_neg_log_pushforward`),
    `exists_nfAutoencoderObjective_pos`.
  - EBM: `ebmBoltzmannDensity` (`_def`, `_pos`, `integral_exp_neg_pos`,
    `integral_ebmBoltzmannDensity_eq_one`, `log_ebmBoltzmannDensity_eq`,
    `ebmBoltzmannDensity_fokkerPlanck_stationary`,
    `ebmBoltzmannDensity_fokkerPlanck_stationary_diffusion`), `ebmAutoencoderObjective`
    (`_def`, `_eq`), `exists_ebmAutoencoderObjective_pos`.
  - DDPM: `ddpmEta` (`_def`), `ddpmAlphaBar` (`_def`), `ddpmKappa` (`_def`, `_pos`),
    `ddpmAutoencoderObjective` (`_def`, `_nonneg`), `ddpmAlphaBar_eta_mem_Ioo`.

## Source correspondence (`authorsample.tex`, `arXiv:2506.09721v1`, lines 152–266)
- ReLU (156–163): `ANN.realizeEuclid`, `reluNetworkClass`; Yang–Li–Wang (165):
  `exists_reluNetworkClass_pushforward_wasserstein_lt`, `wasserstein_pushforward_zero_dim_eq_dirac`.
- Eq. (12) (`authorsample.tex`, line 169): `smoothedGenerativeDensity`,
  `integral_smoothedGenerativeDensity_eq_one`; Autoencoder (185):
  `autoencoder_mem_reluNetworkClass`.
- §1.3.1–1.3.3 (187–230): `vaeIsotropicGaussianKL_eq`; `aaeObjective`, `aaeObjective_eq`,
  `aaeAdversarialTerm_le_jensenShannonDiv`; `beganLoss`, `beganObjective`,
  `abs_beganObjective_le_wasserstein_losses`, `beganObjective_of_equilibrium`.
- §1.3.4–1.3.6 (231–264): `normalisingFlow_map_withDensity`, `normalisingFlow_log_density_eq`,
  `nfAutoencoderObjective`; `ebmBoltzmannDensity`, `integral_ebmBoltzmannDensity_eq_one`,
  `ebmBoltzmannDensity_fokkerPlanck_stationary` (`_diffusion`), `ebmAutoencoderObjective`;
  `ddpmEta`, `ddpmAlphaBar`, `ddpmKappa`, `ddpmAutoencoderObjective`, `ddpmKappa_pos`.

## Formalization Notes
Minor typographical slips in `arXiv:2506.09721v1` (`authorsample.tex`, lines 152–266) are
normalized as follows (and documented in `README.md`):
- §1.3.2 (line 206): `f_α` printed `\mathbb{R}^n \to \mathbb{R}^k` instead of `ℝ^k → ℝ^n`.
- §1.3.3 (line 219): `L_{ω,ψ}(x)` swaps `μ` and `g`; formalized as `‖g_θ(μ_ω(x)) - x‖`.
- §1.3.4 (lines 234–235): `g_β^{-1}` evaluated at `a ∈ ℝ^n` rather than `μ_ω(a) ∈ ℝ^k` and
  printed with `+` log-likelihood signs; formalized at `μ_ω(a)` with NLL signs
  (`nfAutoencoderObjective`).
- §1.3.5 (line 245): EBM objective prints `+ log p_β(μ_ω(a))` vs. `- log p_β(μ_ω(a))`
  (`ebmAutoencoderObjective`); line 247 Langevin SDE prints `+ dW_t` without `√2` (addressed in
  `ebmBoltzmannDensity_fokkerPlanck_stationary` and `..._stationary_diffusion`).
- §1.3.6 (lines 253–257): `I_n` appears instead of `I_k`, `g_β` takes values in `ℝ^k` vs. `ℝ`,
  and `\bar{α}_t` / `\bar{η}_t` both denote `∏_{s ≤ t} (1 - ξ_s)`. -/

public section

open MeasureTheory NeuralNetwork ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace Papers.arxiv_2506_09721

/-! ### 1. ReLU Feedforward Neural Networks and Autoencoders -/

section ReluNetworks

/-- Realization of an `ANN` as a map `EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)`
along dimension equalities `hin : Φ.inDim = m` and `hout : Φ.outDim = n`. -/
def realizeEuclid {m n : ℕ} (Φ : ANN) (act : ℝ → ℝ) (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Φ.realizeAt act hin hout x.ofLp)

lemma realizeEuclid_def {m n : ℕ} (Φ : ANN) (act : ℝ → ℝ) (hin : Φ.inDim = m)
    (hout : Φ.outDim = n) (x : EuclideanSpace ℝ (Fin m)) :
    realizeEuclid Φ act hin hout x = WithLp.toLp 2 (Φ.realizeAt act hin hout x.ofLp) := by rfl

lemma ofLp_realizeEuclid {m n : ℕ} (Φ : ANN) (act : ℝ → ℝ) (hin : Φ.inDim = m)
    (hout : Φ.outDim = n) (x : EuclideanSpace ℝ (Fin m)) :
    (realizeEuclid Φ act hin hout x).ofLp = Φ.realizeAt act hin hout x.ofLp := by rfl

@[simp, grind =] lemma realizeEuclid_apply {m n : ℕ} (Φ : ANN) (act : ℝ → ℝ) (hin : Φ.inDim = m)
    (hout : Φ.outDim = n) (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    realizeEuclid Φ act hin hout x i = Φ.realizeAt act hin hout x.ofLp i := by rfl

/-- For every continuous scalar activation `act : ℝ → ℝ`, `realizeEuclid Φ act hin hout` is
continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_realizeEuclid {m n : ℕ} (Φ : ANN) {act : ℝ → ℝ} (ha : Continuous act)
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) : Continuous (realizeEuclid Φ act hin hout) :=
  (PiLp.continuous_toLp 2 _).comp ((Φ.continuous_realizeAt ha hin hout).comp
    (PiLp.continuous_ofLp 2 _))

/-- For every continuous scalar activation `act : ℝ → ℝ`, `realizeEuclid Φ act hin hout` is
Borel measurable. -/
theorem measurable_realizeEuclid {m n : ℕ} (Φ : ANN) {act : ℝ → ℝ} (ha : Continuous act)
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) : Measurable (realizeEuclid Φ act hin hout) :=
  (continuous_realizeEuclid Φ ha hin hout).measurable

/-- Euclidean realization of the ReLU-identity-mediated concatenation `ANN.concRelu Φ₁ Φ₂` equals
the composition of the Euclidean realizations of `Φ₁` and `Φ₂`. -/
@[simp, grind =] theorem realizeEuclid_concRelu {m d n : ℕ} (Φ₁ Φ₂ : ANN) (hin₁ : Φ₁.inDim = d)
    (hout₁ : Φ₁.outDim = n) (hin₂ : Φ₂.inDim = m) (hout₂ : Φ₂.outDim = d)
    (x : EuclideanSpace ℝ (Fin m)) :
    realizeEuclid (ANN.concRelu Φ₁ Φ₂ hin₁ hout₂) relu hin₂ hout₁ x =
      realizeEuclid Φ₁ relu hin₁ hout₁ (realizeEuclid Φ₂ relu hin₂ hout₂ x) :=
  congrArg (WithLp.toLp 2) (ANN.realizeAt_concRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂ x.ofLp)

/-- The class `𝒩𝒩(N₀, N_out, W, L)` of functions `EuclideanSpace ℝ (Fin N₀) →
EuclideanSpace ℝ (Fin N_out)` realizable by a ReLU feedforward neural network with at most `L`
hidden layers (`Φ.hiddenLength ≤ L`) and hidden width at most `W` (`Φ.maxHiddenWidth ≤ W`). -/
def reluNetworkClass (N₀ N_out W L : ℕ) :
    Set (EuclideanSpace ℝ (Fin N₀) → EuclideanSpace ℝ (Fin N_out)) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = N₀) (hout : Φ.outDim = N_out),
    Φ.hiddenLength ≤ L ∧ Φ.maxHiddenWidth ≤ W ∧ f = realizeEuclid Φ relu hin hout}

lemma reluNetworkClass_def (N₀ N_out W L : ℕ) : reluNetworkClass N₀ N_out W L =
    {f | ∃ (Φ : ANN) (hin : Φ.inDim = N₀) (hout : Φ.outDim = N_out),
      Φ.hiddenLength ≤ L ∧ Φ.maxHiddenWidth ≤ W ∧ f = realizeEuclid Φ relu hin hout} := by rfl

@[simp, grind =] lemma mem_reluNetworkClass_iff {N₀ N_out W L : ℕ}
    {f : EuclideanSpace ℝ (Fin N₀) → EuclideanSpace ℝ (Fin N_out)} :
    f ∈ reluNetworkClass N₀ N_out W L ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = N₀) (hout : Φ.outDim = N_out),
        Φ.hiddenLength ≤ L ∧ Φ.maxHiddenWidth ≤ W ∧ f = realizeEuclid Φ relu hin hout := by rfl

/-- Every function in `reluNetworkClass N₀ N_out W L` is continuous. -/
theorem continuous_of_mem_reluNetworkClass {N₀ N_out W L : ℕ}
    {f : EuclideanSpace ℝ (Fin N₀) → EuclideanSpace ℝ (Fin N_out)}
    (hf : f ∈ reluNetworkClass N₀ N_out W L) : Continuous f := by
  rcases hf with ⟨Φ, hin, hout, -, -, rfl⟩; exact continuous_realizeEuclid _ continuous_relu _ _
/-- Every function in `reluNetworkClass N₀ N_out W L` is Borel measurable. -/
theorem measurable_of_mem_reluNetworkClass {N₀ N_out W L : ℕ}
    {f : EuclideanSpace ℝ (Fin N₀) → EuclideanSpace ℝ (Fin N_out)}
    (hf : f ∈ reluNetworkClass N₀ N_out W L) : Measurable f :=
  (continuous_of_mem_reluNetworkClass hf).measurable
/-- Monotonicity of `reluNetworkClass` in the width bound `W`. -/
theorem reluNetworkClass_mono_width {N₀ N_out W₁ W₂ L : ℕ} (hW : W₁ ≤ W₂) :
    reluNetworkClass N₀ N_out W₁ L ⊆ reluNetworkClass N₀ N_out W₂ L := by
  rintro f ⟨Φ, hin, hout, hL, hΦW, rfl⟩; exact ⟨Φ, hin, hout, hL, hΦW.trans hW, rfl⟩
/-- Monotonicity of `reluNetworkClass` in the depth bound `L`. -/
theorem reluNetworkClass_mono_depth {N₀ N_out W L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    reluNetworkClass N₀ N_out W L₁ ⊆ reluNetworkClass N₀ N_out W L₂ := by
  rintro f ⟨Φ, hin, hout, hΦL, hW, rfl⟩; exact ⟨Φ, hin, hout, hΦL.trans hL, hW, rfl⟩
/-- Joint monotonicity of `reluNetworkClass` in width `W` and depth `L`. -/
theorem reluNetworkClass_mono {N₀ N_out W₁ W₂ L₁ L₂ : ℕ} (hW : W₁ ≤ W₂) (hL : L₁ ≤ L₂) :
    reluNetworkClass N₀ N_out W₁ L₁ ⊆ reluNetworkClass N₀ N_out W₂ L₂ :=
  (reluNetworkClass_mono_width hW).trans (reluNetworkClass_mono_depth hL)
/-- Every affine map `x ↦ WithLp.toLp 2 (M.mulVec x.ofLp + b)` lies in
`reluNetworkClass N₀ N_out 0 0` (zero hidden layers, zero hidden width). -/
theorem affine_mem_reluNetworkClass {N₀ N_out : ℕ} (M : Matrix (Fin N_out) (Fin N₀) ℝ)
    (b : Fin N_out → ℝ) :
    (fun x : EuclideanSpace ℝ (Fin N₀) ↦ WithLp.toLp 2 (M.mulVec x.ofLp + b)) ∈
      reluNetworkClass N₀ N_out 0 0 := by
  refine ⟨ANN.affineANN M b, rfl, rfl, by simp [ANN.hiddenLength_def], by simp, ?_⟩
  funext x; exact congrArg (WithLp.toLp 2) (ANN.realize_affineANN M b relu x.ofLp).symm
/-- Every Euclidean affine map `x ↦ M.toEuclideanLin x + b` lies in
`reluNetworkClass N₀ N_out 0 0`. -/
theorem affineMap_mem_reluNetworkClass {N₀ N_out : ℕ} (M : Matrix (Fin N_out) (Fin N₀) ℝ)
    (b : EuclideanSpace ℝ (Fin N_out)) :
    (fun x : EuclideanSpace ℝ (Fin N₀) ↦ M.toEuclideanLin x + b) ∈
      reluNetworkClass N₀ N_out 0 0 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin N₀) ↦ M.toEuclideanLin x + b) =
      fun x : EuclideanSpace ℝ (Fin N₀) ↦ WithLp.toLp 2 (M.mulVec x.ofLp + b.ofLp) := by
    ext x i; simp [Matrix.toLin'_apply]
  rw [heq]; exact affine_mem_reluNetworkClass M b.ofLp
/-- Serial composition of two ReLU networks `g : ℝ^{d₀} → ℝ^{d₁}` and `f : ℝ^{d₁} → ℝ^{d₂}`
is realized by `ANN.concRelu` in
`reluNetworkClass d₀ d₂ (max W₂ (max W₁ (2 * d₁))) (L₁ + L₂ + 1)`. -/
theorem comp_mem_reluNetworkClass {d₀ d₁ d₂ W₁ L₁ W₂ L₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₁)}
    {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    (hg : g ∈ reluNetworkClass d₀ d₁ W₁ L₁) (hf : f ∈ reluNetworkClass d₁ d₂ W₂ L₂) :
    f ∘ g ∈ reluNetworkClass d₀ d₂ (max W₂ (max W₁ (2 * d₁))) (L₁ + L₂ + 1) := by
  rcases hg with ⟨Φ₂, hin₂, hout₂, hL₂, hW₂, rfl⟩
  rcases hf with ⟨Φ₁, hin₁, hout₁, hL₁, hW₁, rfl⟩
  refine ⟨ANN.concRelu Φ₁ Φ₂ hin₁ hout₂, by simp [hin₂], by simp [hout₁], ?_, ?_, ?_⟩
  · have hlen := ANN.length_concRelu Φ₁ Φ₂ hin₁ hout₂
    have h1 := Φ₁.one_le_length; have h2 := Φ₂.one_le_length
    rw [ANN.hiddenLength_def] at hL₁ hL₂ ⊢; omega
  · exact (ANN.maxHiddenWidth_concRelu_le Φ₁ Φ₂ hin₁ hout₂).trans (max_le
      (le_trans hW₁ (le_max_left _ _)) (max_le
        (le_trans hW₂ (le_trans (le_max_left _ _) (le_max_right _ _)))
        (le_trans (le_max_right _ _) (le_max_right _ _))))
  · funext x; exact (realizeEuclid_concRelu Φ₁ Φ₂ hin₁ hout₁ hin₂ hout₂ x).symm
/-- **Autoencoder composition**: if an encoder `g ∈ reluNetworkClass n k W₁ L₁` and a decoder
`f ∈ reluNetworkClass k n W₂ L₂` are ReLU feedforward neural networks, then the autoencoder
`f ∘ g` belongs to `reluNetworkClass n n (max W₂ (max W₁ (2 * k))) (L₁ + L₂ + 1)`. -/
theorem autoencoder_mem_reluNetworkClass {n k W₁ L₁ W₂ L₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ reluNetworkClass n k W₁ L₁) (hf : f ∈ reluNetworkClass k n W₂ L₂) :
    f ∘ g ∈ reluNetworkClass n n (max W₂ (max W₁ (2 * k))) (L₁ + L₂ + 1) :=
  comp_mem_reluNetworkClass hg hf
end ReluNetworks

/-! ### 2. Yang–Li–Wang Pushforward Universal Approximation in `W₁` -/

section PushforwardUniversalApprox

private lemma isAddHaarMeasure_volume_euclideanSpace (k : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  rw [← (EuclideanSpace.basisFun (Fin k) ℝ).addHaar_eq_volume]; infer_instance

private lemma nullSingletonClass_map_proj_of_ac_volume {k : ℕ} (hk : 0 < k)
    {P₂ : Measure (EuclideanSpace ℝ (Fin k))} (hP₂ : P₂ ≪ volume) :
    NullSingletonClass (P₂.map (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp ⟨0, hk⟩)) := by
  let π₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ x.ofLp ⟨0, hk⟩
  have hπ₀_cont : Continuous π₀ := by fun_prop
  refine ⟨fun t ↦ ?_⟩; rw [Measure.map_apply hπ₀_cont.measurable (measurableSet_singleton t)]
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)) :=
    { carrier := π₀ ⁻¹' {t}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        change π₀ (c • (p₁ - p₂) + p₃) = t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, π₀] at hp₁ hp₂ hp₃ ⊢
        simp [hp₁, hp₂, hp₃] }
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    have hmem : π₀ (EuclideanSpace.single ⟨0, hk⟩ (t + 1)) = t := by
      change EuclideanSpace.single ⟨0, hk⟩ (t + 1) ∈ S; rw [htop]; trivial
    simp [π₀] at hmem
  have := isAddHaarMeasure_volume_euclideanSpace k
  exact hP₂ (Measure.addHaar_affineSubspace volume S hS_ne_top)

private lemma continuous_cdf_of_nullSingletonClass {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] : Continuous (ProbabilityTheory.cdf μ) := by
  rw [continuous_iff_continuousAt]; intro x
  refine continuousAt_iff_continuous_left'_right'.2
    ⟨?_, (ProbabilityTheory.cdf μ).right_continuous x |>.mono Set.Ioi_subset_Ici_self⟩
  have h_union : Set.Iio x = ⋃ k : ℕ, Set.Iic (x - (k + 1 : ℝ)⁻¹) := by
    ext y; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦ by linarith [show (0 : ℝ) < (k + 1 : ℝ)⁻¹ by positivity]⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
    exact ⟨k, by rw [one_div] at hk; linarith⟩
  have h_seq : Tendsto (fun k : ℕ ↦ μ (Set.Iic (x - (k + 1 : ℝ)⁻¹))) atTop (𝓝 (μ (Set.Iic x))) := by
    rw [show μ (Set.Iic x) = μ (Set.Iio x) by
      rw [← Set.Iio_union_right, measure_union (by simp) (measurableSet_singleton x),
        measure_singleton, add_zero], h_union]
    exact tendsto_measure_iUnion_atTop fun m n hmn y hy ↦ le_trans hy (sub_le_sub_left
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) x)
  have h_seq_real : Tendsto (fun k : ℕ ↦ ProbabilityTheory.cdf μ (x - (k + 1 : ℝ)⁻¹)) atTop
      (𝓝 (ProbabilityTheory.cdf μ x)) := by
    simpa only [Function.comp_def, ← ProbabilityTheory.cdf_eq_real, ← measureReal_def] using
      (ENNReal.continuousAt_toReal (measure_ne_top μ (Set.Iic x))).tendsto.comp h_seq
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h_seq_real ε hε
  refine ⟨(K + 1 : ℝ)⁻¹, by positivity, fun y hy_lt hy_dist ↦ ?_⟩
  have h_sub_le : x - (K + 1 : ℝ)⁻¹ ≤ y := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy_lt.le)] at hy_dist; linarith
  have hK_dist := hK K le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf μ
    (by linarith [show (0 : ℝ) < (K + 1 : ℝ)⁻¹ by positivity])))] at hK_dist
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf μ hy_lt.le))]
  linarith [ProbabilityTheory.monotone_cdf μ h_sub_le]

private lemma exists_strictMono_quantile_partition {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {M : ℕ} (hM : 0 < M) :
    ∃ t : Fin (M - 1) → ℝ, StrictMono t ∧
      (∀ m : Fin (M - 1), ProbabilityTheory.cdf μ (t m) = ((m.1 + 1 : ℕ) : ℝ) / (M : ℝ)) := by
  by_cases hM1 : M = 1
  · subst hM1; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  let F := ProbabilityTheory.cdf μ
  obtain ⟨a₀, ha₀⟩ := (ProbabilityTheory.tendsto_cdf_atBot μ).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / M)) |>.exists
  have hlt1 : ((M - 1 : ℕ) : ℝ) / (M : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : M - 1 < M)
  obtain ⟨b₀, hb₀⟩ :=
    (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (lt_mem_nhds hlt1) |>.exists
  let a := min a₀ b₀; let b := max a₀ b₀; have hF_mono := ProbabilityTheory.monotone_cdf μ
  have ha : F a < 1 / (M : ℝ) := (hF_mono (min_le_left _ _)).trans_lt ha₀
  have hb : ((M - 1 : ℕ) : ℝ) / (M : ℝ) < F b := hb₀.trans_le (hF_mono (le_max_right _ _))
  have h_exists : ∀ m : Fin (M - 1), ∃ x ∈ Set.Icc a b, F x = ((m.1 + 1 : ℕ) : ℝ) / (M : ℝ) :=
    fun m ↦ intermediate_value_Icc min_le_max continuous_cdf_of_nullSingletonClass.continuousOn
      ⟨ha.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos m.1)
        (by positivity)), (div_le_div_of_nonneg_right
          (by exact_mod_cast (by omega : m.1 + 1 ≤ M - 1)) (by positivity)).trans hb.le⟩
  choose t _ ht_eq using h_exists; refine ⟨t, fun m₁ m₂ hm ↦ ?_, ht_eq⟩; by_contra hnot
  have hFle := hF_mono (le_of_not_gt hnot)
  rw [ht_eq m₂, ht_eq m₁, div_le_div_iff_of_pos_right (by positivity)] at hFle
  have : m₂.1 + 1 ≤ m₁.1 + 1 := by exact_mod_cast hFle
  omega

private def quantileCell {M : ℕ} (t : Fin (M - 1) → ℝ) (j : Fin M) : Set ℝ :=
  (if hj0 : j.1 = 0 then Set.univ else Set.Ioi (t ⟨j.1 - 1, by omega⟩)) ∩
    (if hjM : j.1 + 1 = M then Set.univ else Set.Iic (t ⟨j.1, by omega⟩))

private lemma measurableSet_quantileCell {M : ℕ} (t : Fin (M - 1) → ℝ) (j : Fin M) :
    MeasurableSet (quantileCell t j) := by
  dsimp only [quantileCell]; split_ifs <;> simp [measurableSet_Ioi, measurableSet_Iic]

private lemma iUnion_quantileCell {M : ℕ} (hM : 0 < M) (t : Fin (M - 1) → ℝ) :
    (⋃ j : Fin M, quantileCell t j) = Set.univ := by
  ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hM1 : M = 1
  · subst hM1; exact ⟨⟨0, hM⟩, by simp [quantileCell]⟩
  by_cases h0 : u ≤ t ⟨0, by omega⟩
  · refine ⟨⟨0, hM⟩, ?_⟩
    have hM' : (⟨0, hM⟩ : Fin M).1 + 1 ≠ M := by dsimp; omega
    simp [quantileCell, hM', h0]
  push Not at h0
  by_cases hlast : t ⟨M - 2, by omega⟩ < u
  · refine ⟨⟨M - 1, by omega⟩, ?_⟩
    have h0' : (⟨M - 1, by omega⟩ : Fin M).1 ≠ 0 := by dsimp; omega
    have hM' : (⟨M - 1, by omega⟩ : Fin M).1 + 1 = M := by dsimp; omega
    simp only [quantileCell, h0', hM', ↓reduceDIte, Set.mem_inter_iff, Set.mem_univ, and_true,
      Set.mem_Ioi]; convert hlast using 2
  push Not at hlast; classical
  have hex : ∃ m : ℕ, ∃ _ : m < M - 1, u ≤ t ⟨m, by assumption⟩ := ⟨M - 2, by omega, hlast⟩
  let m₀ := Nat.find hex; obtain ⟨hm₀_lt, hm₀_le⟩ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0'; have hm0 : m₀ = 0 := by omega
    rw [show (⟨m₀, hm₀_lt⟩ : Fin (M - 1)) = ⟨0, by omega⟩ from Fin.ext hm0] at hm₀_le
    exact h0.not_ge hm₀_le
  have hprev : t ⟨m₀ - 1, by omega⟩ < u := by
    by_contra hle; exact absurd (Nat.find_min' hex ⟨by omega, le_of_not_gt hle⟩) (by omega)
  have h0' : (⟨m₀, by omega⟩ : Fin M).1 ≠ 0 := by dsimp; omega
  have hM' : (⟨m₀, by omega⟩ : Fin M).1 + 1 ≠ M := by dsimp; omega
  refine ⟨⟨m₀, by omega⟩, ?_⟩
  simp only [quantileCell, h0', hM', ↓reduceDIte, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
  exact ⟨hprev, hm₀_le⟩

private lemma pairwise_disjoint_quantileCell {M : ℕ} (t : Fin (M - 1) → ℝ) (ht : StrictMono t) :
    Pairwise (fun i j ↦ Disjoint (quantileCell t i) (quantileCell t j)) := by
  intro i j hij; wlog hlt : i < j
  · exact (this t ht hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  have hj_lt := j.isLt; have hi_M : i.1 + 1 ≠ M := by have : i.1 < j.1 := hlt; omega
  have hj_0 : j.1 ≠ 0 := by have : i.1 < j.1 := hlt; omega
  rw [Set.disjoint_left]; intro u hui huj
  simp only [quantileCell, hi_M, ↓reduceDIte, Set.mem_inter_iff, Set.mem_Iic] at hui
  simp only [quantileCell, hj_0, ↓reduceDIte, Set.mem_inter_iff, Set.mem_Ioi] at huj
  linarith [hui.2, huj.1, ht.monotone (show (⟨i.1, by omega⟩ : Fin (M - 1)) ≤ ⟨j.1 - 1, by omega⟩
    by simp [Fin.le_def]; omega)]

private lemma measure_quantileCell {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℕ}
    (hM : 0 < M) (t : Fin (M - 1) → ℝ) (ht : StrictMono t)
    (hcdf : ∀ m : Fin (M - 1), ProbabilityTheory.cdf μ (t m) = ((m.1 + 1 : ℕ) : ℝ) / (M : ℝ))
    (j : Fin M) : μ (quantileCell t j) = (M : ℝ≥0∞)⁻¹ := by
  have hreal : μ.real (quantileCell t j) = (M : ℝ)⁻¹ := by
    by_cases hj0 : j.1 = 0
    · by_cases hjM : j.1 + 1 = M
      · have hM1 : M = 1 := by omega
        subst hM1; simp [quantileCell]
      · have hcell : quantileCell t j = Set.Iic (t ⟨0, by omega⟩) := by
          simp only [quantileCell, hj0, ↓reduceDIte, Set.univ_inter]
          split_ifs with h
          · exact absurd h (by omega)
          · rfl
        rw [hcell, ← ProbabilityTheory.cdf_eq_real, hcdf ⟨0, by omega⟩]; simp [one_div]
    · by_cases hjM : j.1 + 1 = M
      · have hcell : quantileCell t j = (Set.Iic (t ⟨j.1 - 1, by omega⟩))ᶜ := by
          simp only [quantileCell, hj0, hjM, ↓reduceDIte, Set.inter_univ, Set.compl_Iic]
        rw [hcell, measureReal_compl measurableSet_Iic, probReal_univ,
          ← ProbabilityTheory.cdf_eq_real, hcdf ⟨j.1 - 1, by omega⟩]
        have h1 : (j.1 - 1 + 1 : ℕ) = j.1 := by omega
        have hM_eq : (M : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast hjM.symm
        rw [h1, hM_eq]; field_simp; ring
      · have hsub : Set.Iic (t ⟨j.1 - 1, by omega⟩) ⊆ Set.Iic (t ⟨j.1, by omega⟩) :=
          Set.Iic_subset_Iic.mpr (ht.monotone (by simp [Fin.le_def]))
        have hcell : quantileCell t j =
            Set.Iic (t ⟨j.1, by omega⟩) \ Set.Iic (t ⟨j.1 - 1, by omega⟩) := by
          simp only [quantileCell, hj0, hjM, ↓reduceDIte]; ext u
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic, Set.mem_sdiff, not_le, and_comm]
        rw [hcell, measureReal_sdiff hsub measurableSet_Iic, ← ProbabilityTheory.cdf_eq_real,
          ← ProbabilityTheory.cdf_eq_real, hcdf ⟨j.1, by omega⟩, hcdf ⟨j.1 - 1, by omega⟩]
        have h1 : (j.1 - 1 + 1 : ℕ) = j.1 := by omega
        rw [h1]; push_cast; field_simp; ring
  rw [← ofReal_measureReal, hreal, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hM),
    ENNReal.ofReal_natCast]

private noncomputable def stepQuantileMap {n M : ℕ} (hM : 0 < M) (t : Fin (M - 1) → ℝ)
    (y : Fin M → EuclideanSpace ℝ (Fin n)) (u : ℝ) : EuclideanSpace ℝ (Fin n) :=
  y ⟨0, hM⟩ + ∑ m : Fin (M - 1),
    (if t m < u then (1 : ℝ) else 0) • (y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩)

private lemma measurable_stepQuantileMap {n M : ℕ} (hM : 0 < M) (t : Fin (M - 1) → ℝ)
    (y : Fin M → EuclideanSpace ℝ (Fin n)) : Measurable (stepQuantileMap hM t y) :=
  measurable_const.add (Finset.measurable_sum Finset.univ fun m _ ↦
    (Measurable.ite (measurableSet_lt (measurable_const (a := t m)) measurable_id)
      (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))).smul
      measurable_const)

private lemma stepQuantileMap_eq_on_cell {n M : ℕ} (hM : 0 < M) (t : Fin (M - 1) → ℝ)
    (ht : StrictMono t) (y : Fin M → EuclideanSpace ℝ (Fin n)) {j : Fin M} {u : ℝ}
    (hu : u ∈ quantileCell t j) : stepQuantileMap hM t y u = y j := by
  have hj_lt := j.isLt
  have hlt_iff : ∀ m : Fin (M - 1), t m < u ↔ m.1 < j.1 := fun m ↦ by
    have hm_lt := m.isLt; refine ⟨fun htu ↦ ?_, fun hm ↦ ?_⟩
    · by_contra hnot; have hjM : j.1 + 1 ≠ M := by omega
      simp only [quantileCell, hjM, ↓reduceDIte, Set.mem_inter_iff, Set.mem_Iic] at hu
      linarith [hu.2, ht.monotone (show (⟨j.1, by omega⟩ : Fin (M - 1)) ≤ m
        by simp [Fin.le_def]; omega)]
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [quantileCell, hj0, ↓reduceDIte, Set.mem_inter_iff, Set.mem_Ioi] at hu
      linarith [hu.1, ht.monotone (show m ≤ ⟨j.1 - 1, by omega⟩ by simp [Fin.le_def]; omega)]
  let g : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ if hr : r < M then y ⟨r, hr⟩ else 0
  have hsum : (∑ m : Fin (M - 1),
      (if t m < u then (1 : ℝ) else 0) • (y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩)) =
      ∑ r ∈ Finset.range j.1, (g (r + 1) - g r) := by
    have hite : ∀ m : Fin (M - 1),
        (if t m < u then (1 : ℝ) else 0) • (y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩) =
          if m.1 < j.1 then y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩ else 0 := fun m ↦ by
      rw [if_congr (hlt_iff m) rfl rfl]; split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ m.1)
      (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ⟨⟨r, by
        have := Finset.mem_range.mp hr; omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      (fun m _ ↦ by have hm_lt := m.isLt; simp [g, show m.1 + 1 < M by omega,
        show m.1 < M by omega])
  rw [stepQuantileMap, hsum, Finset.sum_range_sub g j.1]
  simp only [g, dite_eq_left hj_lt, dite_eq_left hM]; abel

private lemma map_stepQuantileMap_eq {n M : ℕ} (hM : 0 < M) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (t : Fin (M - 1) → ℝ) (ht : StrictMono t)
    (hcdf : ∀ m : Fin (M - 1), ProbabilityTheory.cdf μ (t m) = ((m.1 + 1 : ℕ) : ℝ) / (M : ℝ))
    (y : Fin M → EuclideanSpace ℝ (Fin n)) :
    μ.map (stepQuantileMap hM t y) = (M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, Measure.dirac (y j) := by
  ext s hs; rw [Measure.map_apply (measurable_stepQuantileMap hM t y) hs]
  have huniv : stepQuantileMap hM t y ⁻¹' s =
      ⋃ j : Fin M, (stepQuantileMap hM t y ⁻¹' s) ∩ quantileCell t j := by
    rw [← Set.inter_iUnion, iUnion_quantileCell hM t, Set.inter_univ]
  rw [huniv, measure_iUnion (fun i j hij ↦ (pairwise_disjoint_quantileCell t ht hij).mono
      Set.inter_subset_right Set.inter_subset_right)
    (fun j ↦ (hs.preimage (measurable_stepQuantileMap hM t y)).inter
      (measurableSet_quantileCell t j)), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hmem : y j ∈ s
  · have hinter : stepQuantileMap hM t y ⁻¹' s ∩ quantileCell t j = quantileCell t j := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
      intro hu; rwa [stepQuantileMap_eq_on_cell hM t ht y hu]
    rw [hinter, measure_quantileCell hM t ht hcdf j, Measure.dirac_apply' _ hs,
      Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  · have hinter : stepQuantileMap hM t y ⁻¹' s ∩ quantileCell t j = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hu hc; rw [stepQuantileMap_eq_on_cell hM t ht y hc] at hu; exact hmem hu
    rw [hinter, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem, mul_zero]

private noncomputable def rampQuantileMap {n M : ℕ} (hM : 0 < M) (t : Fin (M - 1) → ℝ)
    (y : Fin M → EuclideanSpace ℝ (Fin n)) (δ u : ℝ) : EuclideanSpace ℝ (Fin n) :=
  y ⟨0, hM⟩ + ∑ m : Fin (M - 1),
    ((1 / (2 * δ)) * (relu (u - (t m - δ)) - relu (u - (t m + δ)))) •
      (y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩)

private lemma rampUnit_mem_Icc {c δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (1 / (2 * δ)) * (relu (u - (c - δ)) - relu (u - (c + δ))) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : relu (u - (c + δ)) ≤ relu (u - (c - δ)) := by
    rw [relu_def, relu_def]; exact max_le_max (by linarith) le_rfl
  have h2 : relu (u - (c - δ)) - relu (u - (c + δ)) ≤ 2 * δ := by
    have h_abs := abs_sub_le_iff.1 (lipschitzWith_relu.dist_le_mul (u - (c - δ)) (u - (c + δ)))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h_abs
    rw [show (u - (c - δ)) - (u - (c + δ)) = 2 * δ by ring, abs_of_pos (by linarith)] at h_abs
    exact h_abs.1
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h1),
    by rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_one (by linarith)]; exact h2⟩

private lemma rampUnit_eq_ite_of_notMem_Ioo {c δ : ℝ} (hδ : 0 < δ) {u : ℝ}
    (hu : u ∉ Set.Ioo (c - δ) (c + δ)) :
    (1 / (2 * δ)) * (relu (u - (c - δ)) - relu (u - (c + δ))) = if c < u then 1 else 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu; rcases hu with hle | hge
  · rw [ite_eq_right (by linarith), relu_eq_zero_of_nonpos (by linarith),
      relu_eq_zero_of_nonpos (by linarith)]; ring
  · rw [ite_eq_left (by linarith), relu_eq_self_of_nonneg (by linarith),
      relu_eq_self_of_nonneg (by linarith)]
    have h2δ : (2 * δ) ≠ 0 := by linarith
    field_simp [h2δ]; ring

private lemma rampQuantileMap_mem_reluNetworkClass {k n M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (t : Fin (M - 1) → ℝ) (y : Fin M → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin k) ↦ rampQuantileMap hM t y δ (x.ofLp ⟨0, hk⟩)) ∈
      reluNetworkClass k n (2 * (M - 1)) 1 := by
  let H := (M - 1) * 2
  let L₀ : AffineLayer k H :=
    { weight := Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0
      bias := fun idx ↦ let mb := finProdFinEquiv.symm idx
        if mb.2 = 0 then -(t mb.1 - δ) else -(t mb.1 + δ) }
  let L₁ : AffineLayer H n :=
    { weight := Matrix.of fun i idx ↦ let mb := finProdFinEquiv.symm idx
        let d := (y ⟨mb.1.1 + 1, by omega⟩ - y ⟨mb.1.1, by omega⟩).ofLp i
        if mb.2 = 0 then (1 / (2 * δ)) * d else -((1 / (2 * δ)) * d)
      bias := (y ⟨0, hM⟩).ofLp }
  let Φ : ANN := ANN.mk k n (ANNChain.cons L₀ (ANNChain.single L₁))
  refine ⟨Φ, rfl, rfl, by simp [Φ, ANN.hiddenLength_def], ?_, ?_⟩
  · have hlen : Φ.length = 2 := rfl
    rw [ANN.maxHiddenWidth_def, hlen, show Finset.Ico 1 2 = {1} by decide, Finset.sup_singleton]
    change H ≤ 2 * (M - 1); omega
  · ext x i; rw [ofLp_realizeEuclid, ANN.realizeAt_rfl]; dsimp only [Φ]
    rw [ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_def, AffineLayer.eval_def]
    have hL0 : ∀ idx : Fin H, multidimAct relu (L₀.weight.mulVec x.ofLp + L₀.bias) idx =
        let mb := finProdFinEquiv.symm idx
        if mb.2 = 0 then relu (x.ofLp ⟨0, hk⟩ - (t mb.1 - δ))
        else relu (x.ofLp ⟨0, hk⟩ - (t mb.1 + δ)) := fun idx ↦ by
      have hmul : (L₀.weight.mulVec x.ofLp) idx = x.ofLp ⟨0, hk⟩ := by
        simp only [L₀, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp
        · intro j _ hj; simp [Fin.ext_iff.not.mp hj]
        · simp
      rw [multidimAct_apply, Pi.add_apply, hmul]; dsimp only [L₀]
      split_ifs <;> simp [sub_eq_add_neg]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hL0, rampQuantileMap, PiLp.add_apply]
    rw [WithLp.ofLp_sum, Finset.sum_apply, add_comm ((y ⟨0, hM⟩).ofLp i)]; congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Fin.sum_univ_two]
    simp only [L₁, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; ring

private lemma rampQuantileMap_dist_le {n M : ℕ} (hM : 0 < M)
    (t : Fin (M - 1) → ℝ) (y : Fin M → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    dist (rampQuantileMap hM t y δ u) (stepQuantileMap hM t y u) ≤
      (⋃ m : Fin (M - 1), Set.Ioo (t m - δ) (t m + δ)).indicator
        (fun _ ↦ ∑ m : Fin (M - 1), ‖y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩‖) u := by
  by_cases hu : u ∈ ⋃ m : Fin (M - 1), Set.Ioo (t m - δ) (t m + δ)
  · rw [Set.indicator_of_mem hu, dist_eq_norm, rampQuantileMap, stepQuantileMap,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]; refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have hr := rampUnit_mem_Icc (c := t m) hδ u; rw [abs_le]
    split_ifs <;> constructor <;> linarith [hr.1, hr.2]
  · rw [Set.indicator_of_notMem hu, dist_eq_norm, rampQuantileMap, stepQuantileMap,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [Set.mem_iUnion, not_exists] at hu
    have hzero : ∀ m ∈ (Finset.univ : Finset (Fin (M - 1))),
        ((1 / (2 * δ)) * (relu (u - (t m - δ)) - relu (u - (t m + δ)))) •
            (y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩) -
          (if t m < u then (1 : ℝ) else 0) • (y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩) = 0 :=
      fun m _ ↦ by rw [rampUnit_eq_ite_of_notMem_Ioo hδ (hu m), sub_self]
    rw [Finset.sum_eq_zero hzero, norm_zero]

private lemma exists_equalWeight_atomic_wasserstein_le {n : ℕ}
    {P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ), 0 < M ∧ ∃ (y : Fin M → EuclideanSpace ℝ (Fin n)), TauCeti.wassersteinEDist 1 P₁
      ((M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, Measure.dirac (y j)) ≤ ENNReal.ofReal η := by
  have hη2_ne : ENNReal.ofReal (η / 2) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  obtain ⟨s, ν₀, _, hν₀_null, -, hle₁⟩ :=
    TauCeti.exists_ae_mem_finset_wassersteinEDist_le (p := 1) le_rfl ENNReal.one_ne_top hP₁ hη2_ne
  obtain ⟨m, hm_pos, hle₂⟩ := TauCeti.exists_nat_weights_wassersteinEDist_le (p := 1)
    measurable_edist one_ne_zero ENNReal.one_ne_top hν₀_null hη2_ne
  classical
  let M : ℕ := ∑ x ∈ s, m x; let Idx := Σ x : s, Fin (m x.1)
  have hcard : Fintype.card Idx = M := by
    rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact Finset.sum_coe_sort s m
  let e : Fin M ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let y : Fin M → EuclideanSpace ℝ (Fin n) := fun j ↦ (e j).1.1
  have hsum_dirac : (∑ j : Fin M, Measure.dirac (y j)) =
      ∑ x ∈ s, (m x : ℝ≥0∞) • Measure.dirac x := calc
    ∑ j : Fin M, Measure.dirac (y j) = ∑ p : Idx, Measure.dirac p.1.1 :=
      Fintype.sum_equiv e _ (fun p ↦ Measure.dirac p.1.1) fun _ ↦ rfl
    _ = ∑ x : s, ∑ _ : Fin (m x.1), Measure.dirac x.1 :=
      Fintype.sum_sigma (f := fun p : Idx ↦ Measure.dirac p.1.1)
    _ = ∑ x : s, (m x.1 : ℝ≥0∞) • Measure.dirac x.1 := Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    _ = ∑ x ∈ s, (m x : ℝ≥0∞) • Measure.dirac x :=
      Finset.sum_coe_sort s (fun x ↦ (m x : ℝ≥0∞) • Measure.dirac x)
  have hnat_sum : (∑ x ∈ s, (m x : ℝ≥0∞)) = (M : ℝ≥0∞) := by rw [← Nat.cast_sum]
  rw [hnat_sum, ← hsum_dirac] at hle₂; refine ⟨M, hm_pos, y, ?_⟩
  refine (TauCeti.wassersteinEDist_triangle measurable_edist (le_rfl : (1 : ℝ≥0∞) ≤ 1)
    P₁ ν₀ ((M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, Measure.dirac (y j))).trans
    ((add_le_add hle₁ hle₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- **Yang–Li–Wang Pushforward Universal Approximation in `W₁`**:
for positive dimensions `0 < k` and `0 < n` (including `k < n`), any Borel probability measure
`P₂` on `EuclideanSpace ℝ (Fin k)` absolutely continuous with respect to Lebesgue `volume`, any
Borel probability measure `P₁` on `EuclideanSpace ℝ (Fin n)` with finite first moment, and any
`ε > 0`, there exist a width `W : ℕ` and a single-hidden-layer ReLU feedforward neural network
`f ∈ reluNetworkClass k n W 1` pushing `P₂` forward to a finite-first-moment probability measure
within `ε` of `P₁` in `1`-Wasserstein distance. -/
theorem exists_reluNetworkClass_pushforward_wasserstein_lt
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {P₂ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P₂] (hP₂ : P₂ ≪ volume)
    {P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₁]
    (hP₁ : TauCeti.HasFiniteMoment 1 P₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ) (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
      f ∈ reluNetworkClass k n W 1 ∧ IsProbabilityMeasure (P₂.map f) ∧
      TauCeti.HasFiniteMoment 1 (P₂.map f) ∧
      (TauCeti.wassersteinEDist 1 P₁ (P₂.map f)).toReal < ε ∧
      TauCeti.wassersteinEDist 1 P₁ (P₂.map f) < ENNReal.ofReal ε := by
  have _hn : 0 < n := hn; let π₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ x.ofLp ⟨0, hk⟩
  have hπ₀_cont : Continuous π₀ := by fun_prop
  let μ₀ : Measure ℝ := P₂.map π₀; have hμ₀_prob : IsProbabilityMeasure μ₀ := inferInstance
  have hμ₀_null : NullSingletonClass μ₀ := nullSingletonClass_map_proj_of_ac_volume hk hP₂
  obtain ⟨M, hM, y, hP₁ν⟩ := exists_equalWeight_atomic_wasserstein_le hP₁ (by linarith : 0 < ε / 2)
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := (M : ℝ≥0∞)⁻¹ • ∑ j : Fin M, Measure.dirac (y j)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)]⟩
  obtain ⟨t, ht_mono, ht_cdf⟩ := exists_strictMono_quantile_partition (μ := μ₀) hM
  let hStep : ℝ → EuclideanSpace ℝ (Fin n) := stepQuantileMap hM t y
  have hP₂_step : P₂.map (hStep ∘ π₀) = ν := by
    rw [← Measure.map_map (measurable_stepQuantileMap hM t y) hπ₀_cont.measurable]
    exact map_stepQuantileMap_eq hM t ht_mono ht_cdf y
  let C : ℝ := ∑ m : Fin (M - 1), ‖y ⟨m.1 + 1, by omega⟩ - y ⟨m.1, by omega⟩‖
  let η : ℝ := (ε / 4) / ((M : ℝ) * (C + 1)); have hη_pos : 0 < η := by positivity
  have h_small_delta : ∀ m : Fin (M - 1), ∃ r : ℕ,
      μ₀.real (Set.Ioo (t m - (r + 1 : ℝ)⁻¹) (t m + (r + 1 : ℝ)⁻¹)) < η := fun m ↦ by
    have hinter : {t m} = ⋂ r : ℕ, Set.Ioo (t m - (r + 1 : ℝ)⁻¹) (t m + (r + 1 : ℝ)⁻¹) := by
      ext u; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_Ioo]
      refine ⟨by rintro rfl r; exact ⟨by linarith [show (0 : ℝ) < (r + 1 : ℝ)⁻¹ by positivity],
          by linarith [show (0 : ℝ) < (r + 1 : ℝ)⁻¹ by positivity]⟩, fun hu ↦ ?_⟩
      by_contra hne; obtain ⟨r, hr⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
      rw [one_div] at hr; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hr; linarith [(hu r).1]
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hr; linarith [(hu r).2]
    have htend : Tendsto (fun r : ℕ ↦ μ₀ (Set.Ioo (t m - (r + 1 : ℝ)⁻¹) (t m + (r + 1 : ℝ)⁻¹)))
        atTop (𝓝 0) := by
      rw [← measure_singleton (μ := μ₀) (t m), hinter]
      refine tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioo.nullMeasurableSet)
        (fun a b hab u hu ↦ ?_) ⟨0, measure_ne_top _ _⟩
      have hle : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (((ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend).eventually
      (gt_mem_nhds hη_pos)).exists
  choose r_fn hr_fn using h_small_delta
  let δ : ℝ := ((Finset.univ.sup r_fn : ℕ) + 1 : ℝ)⁻¹; have hδ : 0 < δ := by positivity
  have h_meas_m : ∀ m : Fin (M - 1), μ₀.real (Set.Ioo (t m - δ) (t m + δ)) < η := fun m ↦ by
    have hδ_le : δ ≤ ((r_fn m : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ m)) 1)
    have hsub : Set.Ioo (t m - δ) (t m + δ) ⊆
        Set.Ioo (t m - ((r_fn m : ℝ) + 1)⁻¹) (t m + ((r_fn m : ℝ) + 1)⁻¹) := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (measureReal_mono hsub).trans_lt (hr_fn m)
  let g_δ : ℝ → EuclideanSpace ℝ (Fin n) := rampQuantileMap hM t y δ
  let f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) := fun x ↦ g_δ (π₀ x)
  have hf_mem : f ∈ reluNetworkClass k n (2 * (M - 1)) 1 :=
    rampQuantileMap_mem_reluNetworkClass hk hM t y δ
  have hf_cont : Continuous f := continuous_of_mem_reluNetworkClass hf_mem
  have hf_prob : IsProbabilityMeasure (P₂.map f) := inferInstance
  have hg_bound : ∀ u, ‖g_δ u‖ ≤ ‖y ⟨0, hM⟩‖ + C := fun u ↦ by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun m _ ↦ ?_)))
    rw [norm_smul, Real.norm_eq_abs]; have hr := rampUnit_mem_Icc (c := t m) hδ u
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [abs_of_nonneg hr.1]; exact hr.2)
  have hf_mom : TauCeti.HasFiniteMoment 1 (P₂.map f) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hf_cont.aemeasurable 0]
    refine MemLp.of_eNorm_bound (C := ENNReal.ofReal (‖y ⟨0, hM⟩‖ + C))
      (measurable_edist_left.comp hf_cont.measurable).aestronglyMeasurable
      ENNReal.ofReal_ne_top (.of_forall fun x ↦ ?_)
    simpa [edist_dist, dist_comm (0 : EuclideanSpace ℝ (Fin n)), norm_eq_abs] using
      ENNReal.ofReal_le_ofReal (hg_bound (π₀ x))
  let diag : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) :=
    fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id; let π_diag := P₂.map diag
  have hπ_diag : TauCeti.IsCoupling π_diag P₂ P₂ :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩
  have hf_ν : TauCeti.wassersteinEDist 1 (P₂.map f) ν ≤ ENNReal.ofReal (ε / 4) := by
    rw [← hP₂_step]
    refine (TauCeti.wassersteinEDist_map_le_eLpNorm (p := 1) hπ_diag hf_cont.aestronglyMeasurable
      ((measurable_stepQuantileMap hM t y).comp hπ₀_cont.measurable).aestronglyMeasurable).trans ?_
    have hmeas_ed : Measurable fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        edist (f q.1) ((hStep ∘ π₀) q.2) := measurable_edist.comp
      ((hf_cont.measurable.comp measurable_fst).prodMk
        (((measurable_stepQuantileMap hM t y).comp hπ₀_cont.measurable).comp measurable_snd))
    have h_l1 : eLpNorm (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        edist (f q.1) ((hStep ∘ π₀) q.2)) 1 π_diag = ∫⁻ x, edist (f x) (hStep (π₀ x)) ∂P₂ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas_ed.aestronglyMeasurable]
      dsimp only [π_diag]; rw [lintegral_map hmeas_ed.eNorm hdiag]; simp [diag]
    let U : Set ℝ := ⋃ m : Fin (M - 1), Set.Ioo (t m - δ) (t m + δ)
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
    have h_lint_le : ∫⁻ x, edist (f x) (hStep (π₀ x)) ∂P₂ ≤ ENNReal.ofReal C * μ₀ U := by
      calc ∫⁻ x, edist (f x) (hStep (π₀ x)) ∂P₂
          ≤ ∫⁻ x, ENNReal.ofReal C * (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (π₀ x)) ∂P₂ :=
            lintegral_mono fun x ↦ by
              rw [edist_dist]; refine (ENNReal.ofReal_le_ofReal
                (rampQuantileMap_dist_le hM t y hδ (π₀ x))).trans_eq ?_
              by_cases hx : π₀ x ∈ U <;> simp [U, hx, C]
        _ = ENNReal.ofReal C * ∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (π₀ x) ∂P₂ :=
            lintegral_const_mul _ ((measurable_const.indicator hU_meas).comp hπ₀_cont.measurable)
        _ = ENNReal.ofReal C * μ₀ U := by
            congr 1; rw [← lintegral_map (measurable_const.indicator hU_meas) hπ₀_cont.measurable,
              lintegral_indicator hU_meas, setLIntegral_one]
    have hU_enn : μ₀ U ≤ ENNReal.ofReal ((M : ℝ) * η) := by
      refine (measure_iUnion_le _).trans ?_; rw [tsum_fintype]
      have hsum_eq : (∑ m : Fin (M - 1), μ₀ (Set.Ioo (t m - δ) (t m + δ))) =
          ENNReal.ofReal (∑ m : Fin (M - 1), μ₀.real (Set.Ioo (t m - δ) (t m + δ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
        exact Finset.sum_congr rfl fun m _ ↦ (ofReal_measureReal).symm
      rw [hsum_eq]; refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ m : Fin (M - 1), μ₀.real (Set.Ioo (t m - δ) (t m + δ))
          ≤ ∑ _m : Fin (M - 1), η := Finset.sum_le_sum fun m _ ↦ (h_meas_m m).le
        _ ≤ (M : ℝ) * η := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            gcongr; exact_mod_cast Nat.sub_le M 1
    rw [h_l1]; refine (h_lint_le.trans (mul_le_mul_right hU_enn _)).trans ?_
    rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_; have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hC1_pos : 0 < C + 1 := by
      have : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; linarith
    calc C * ((M : ℝ) * η) = (C / (C + 1)) * (ε / 4) := by
          dsimp [η]; field_simp [hM_ne, hC1_pos.ne']
      _ ≤ 1 * (ε / 4) := by gcongr; rw [div_le_one hC1_pos]; linarith
      _ = ε / 4 := one_mul _
  have hW_lt : TauCeti.wassersteinEDist 1 P₁ (P₂.map f) < ENNReal.ofReal ε := by
    have htri := TauCeti.wassersteinEDist_triangle measurable_edist (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      P₁ ν (P₂.map f)
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 ν (P₂.map f)] at htri
    calc TauCeti.wassersteinEDist 1 P₁ (P₂.map f)
        ≤ TauCeti.wassersteinEDist 1 P₁ ν + TauCeti.wassersteinEDist 1 (P₂.map f) ν := htri
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) := add_le_add hP₁ν hf_ν
      _ = ENNReal.ofReal (3 * ε / 4) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      _ < ENNReal.ofReal ε := by rw [ENNReal.ofReal_lt_ofReal_iff hε]; linarith
  exact ⟨2 * (M - 1), f, hf_mem, hf_prob, hf_mom, ENNReal.toReal_lt_of_lt_ofReal hW_lt, hW_lt⟩

/-- **Sharpness at `k = 0`**: when the latent dimension is zero, every map
`f : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin n)` pushes every probability measure `P₂`
forward to the single Dirac point mass `Measure.dirac (f 0)`. -/
theorem wasserstein_pushforward_zero_dim_eq_dirac {n : ℕ}
    {P₂ : Measure (EuclideanSpace ℝ (Fin 0))} [IsProbabilityMeasure P₂]
    (f : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin n)) :
    P₂.map f = Measure.dirac (f 0) := by
  have hP₂_eq : P₂ = Measure.dirac 0 := by
    ext s _; by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
    · rw [show s = Set.univ from Set.eq_univ_iff_forall.mpr fun x ↦
        Subsingleton.elim x 0 ▸ h0]; simp
    · rw [show s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        h0 (Subsingleton.elim x 0 ▸ hx)]; simp
  rw [hP₂_eq, Measure.map_dirac' (continuous_of_discreteTopology : Continuous f).measurable]
/-- **Sharpness witness at `k = 0`**: for `0 < n`, there exists a probability measure `P₁` on
`EuclideanSpace ℝ (Fin n)` with finite first moment that stays bounded away in `W₁` from every
pushforward `P₂.map f` of any probability measure `P₂` on `EuclideanSpace ℝ (Fin 0)`. -/
theorem exists_not_pushforward_approx_zero_dim {n : ℕ} (hn : 0 < n) :
    ∃ P₁ : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure P₁ ∧ TauCeti.HasFiniteMoment 1 P₁ ∧
      ∀ (P₂ : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure P₂]
        (f : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin n)),
        (2⁻¹ : ℝ≥0∞) ≤ TauCeti.wassersteinEDist 1 P₁ (P₂.map f) ∧
        (2⁻¹ : ℝ) ≤ (TauCeti.wassersteinEDist 1 P₁ (P₂.map f)).toReal := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let P₁ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac e
  have hP₁_prob : IsProbabilityMeasure P₁ := ⟨by
    simpa [P₁, smul_apply, smul_eq_mul] using show ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + (2⁻¹ : ℝ≥0) = 1 by
      rw [← ENNReal.coe_add]; norm_cast; norm_num⟩
  have hP₁_mom : TauCeti.HasFiniteMoment 1 P₁ :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset (s := {0, e}) 0 (ae_iff.mpr (by simp [P₁]))
  refine ⟨P₁, hP₁_prob, hP₁_mom, fun P₂ _ f ↦ ?_⟩
  have htri : edist (0 : EuclideanSpace ℝ (Fin n)) e ≤ edist 0 (f 0) + edist e (f 0) :=
    edist_comm e (f 0) ▸ edist_triangle 0 (f 0) e
  have he_dist : edist (0 : EuclideanSpace ℝ (Fin n)) e = 1 := by
    rw [edist_dist, dist_zero_left]; simp [e]
  have hge : (2⁻¹ : ℝ≥0∞) ≤ TauCeti.wassersteinEDist 1 P₁ (P₂.map f) := by
    rw [wasserstein_pushforward_zero_dim_eq_dirac f,
      TauCeti.wassersteinEDist_dirac_right measurable_edist 1 P₁ (f 0),
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_left.aestronglyMeasurable,
      show (∫⁻ x, ‖edist x (f 0)‖ₑ ∂P₁) = (2⁻¹ : ℝ≥0∞) * edist 0 (f 0) +
        (2⁻¹ : ℝ≥0∞) * edist e (f 0) by
        simp [P₁, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, ENNReal.smul_def],
      ← mul_add]
    calc (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * edist (0 : EuclideanSpace ℝ (Fin n)) e := by
          rw [he_dist, mul_one]
      _ ≤ (2⁻¹ : ℝ≥0∞) * (edist 0 (f 0) + edist e (f 0)) := by gcongr
  have hne_top : TauCeti.wassersteinEDist 1 P₁ (P₂.map f) ≠ ⊤ := by
    rwa [wasserstein_pushforward_zero_dim_eq_dirac f,
      TauCeti.wassersteinEDist_comm measurable_edist,
      ← TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist]
  refine ⟨hge, ?_⟩; rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  exact (ENNReal.toReal_le_toReal (by simp) hne_top).mpr (by simpa using hge)

end PushforwardUniversalApprox

/-! ### 3. Smoothed Generative Model Density (Eq. (12)) -/

section SmoothedDensity

/-- Smoothed generative model density
`p_{α,β,γ}(a) = ∫ s, p_γ(a - f_α(s)) * p_β(s) ds` (`authorsample.tex`, Eq. (12), line 169). -/
noncomputable def smoothedGenerativeDensity {k n : ℕ}
    (p_γ : EuclideanSpace ℝ (Fin n) → ℝ) (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (p_β : EuclideanSpace ℝ (Fin k) → ℝ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s, p_γ (a - f_α s) * p_β s

lemma smoothedGenerativeDensity_def {k n : ℕ}
    (p_γ : EuclideanSpace ℝ (Fin n) → ℝ) (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (p_β : EuclideanSpace ℝ (Fin k) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    smoothedGenerativeDensity p_γ f_α p_β a = ∫ s, p_γ (a - f_α s) * p_β s := by rfl

/-- When `p_γ` and `p_β` are pointwise nonnegative, `smoothedGenerativeDensity p_γ f_α p_β` is
pointwise nonnegative. -/
theorem smoothedGenerativeDensity_nonneg {k n : ℕ} {p_γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    {p_β : EuclideanSpace ℝ (Fin k) → ℝ} (hp_γ : ∀ y, 0 ≤ p_γ y) (hp_β : ∀ s, 0 ≤ p_β s)
    (a : EuclideanSpace ℝ (Fin n)) : 0 ≤ smoothedGenerativeDensity p_γ f_α p_β a :=
  integral_nonneg fun s ↦ mul_nonneg (hp_γ (a - f_α s)) (hp_β s)

private def shearSubEquiv {k n : ℕ}
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (hf_α : Measurable f_α) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ≃ᵐ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) where
  toFun p := (p.1 - f_α p.2, p.2)
  invFun q := (q.1 + f_α q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (measurable_fst.sub (hf_α.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add (hf_α.comp measurable_snd)).prodMk measurable_snd

private lemma measurePreserving_shearSubEquiv {k n : ℕ}
    {f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hf_α : Measurable f_α) :
    MeasurePreserving (shearSubEquiv f_α hf_α) (volume.prod volume) (volume.prod volume) := by
  let e := shearSubEquiv f_α hf_α; refine ⟨e.measurable, ?_⟩; ext A hA
  rw [Measure.map_apply e.measurable hA, Measure.prod_apply_symm hA,
    Measure.prod_apply_symm (hA.preimage e.measurable)]
  refine lintegral_congr fun s ↦ ?_; have := isAddHaarMeasure_volume_euclideanSpace n
  rw [show (fun x ↦ (x, s)) ⁻¹' (e ⁻¹' A) =
    (fun x ↦ x - f_α s) ⁻¹' ((fun x ↦ (x, s)) ⁻¹' A) from rfl]
  exact (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (f_α s)).measure_preimage (measurable_prodMk_right hA).nullMeasurableSet

/-- Marginal integrability of `smoothedGenerativeDensity p_γ f_α p_β` when `p_γ`, `p_β` are
Lebesgue-integrable and `f_α` is measurable. -/
theorem integrable_smoothedGenerativeDensity {k n : ℕ} {p_γ : EuclideanSpace ℝ (Fin n) → ℝ}
    {f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {p_β : EuclideanSpace ℝ (Fin k) → ℝ} (hf_α : Measurable f_α)
    (hp_γ_int : Integrable p_γ volume) (hp_β_int : Integrable p_β volume) :
    Integrable (smoothedGenerativeDensity p_γ f_α p_β) volume :=
  ((measurePreserving_shearSubEquiv hf_α).integrable_comp_of_integrable
    (hp_γ_int.mul_prod hp_β_int)).integral_prod_left

/-- **Unit-mass normalization of `smoothedGenerativeDensity`**: if `p_γ` on `ℝ^n` and `p_β` on
`ℝ^k` are integrable densities with total integral `1` and `f_α` is measurable, then
`∫ a, smoothedGenerativeDensity p_γ f_α p_β a = 1`. -/
theorem integral_smoothedGenerativeDensity_eq_one {k n : ℕ} {p_γ : EuclideanSpace ℝ (Fin n) → ℝ}
    {f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {p_β : EuclideanSpace ℝ (Fin k) → ℝ} (hf_α : Measurable f_α)
    (hp_γ_int : Integrable p_γ volume) (hp_γ_one : ∫ y, p_γ y = 1)
    (hp_β_int : Integrable p_β volume) (hp_β_one : ∫ s, p_β s = 1) :
    ∫ a, smoothedGenerativeDensity p_γ f_α p_β a = 1 := by
  have hmp := measurePreserving_shearSubEquiv hf_α
  calc ∫ a, smoothedGenerativeDensity p_γ f_α p_β a
      = ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k),
          p_γ (p.1 - f_α p.2) * p_β p.2 ∂(volume.prod volume) :=
        (integral_prod _ (hmp.integrable_comp_of_integrable (hp_γ_int.mul_prod hp_β_int))).symm
    _ = ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k),
          p_γ p.1 * p_β p.2 ∂(volume.prod volume) := hmp.integral_comp'
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦ p_γ p.1 * p_β p.2)
    _ = (∫ y, p_γ y) * (∫ s, p_β s) := integral_prod_mul p_γ p_β
    _ = 1 := by rw [hp_γ_one, hp_β_one, mul_one]

end SmoothedDensity

/-! ### 4. Generative Model Architectures (`§1.3.1`–`§1.3.6`) -/

section VariationalAutoencoder

/-- **VAE isotropic Gaussian encoder-to-prior KL closed form**: for an encoder mean
`μ : EuclideanSpace ℝ (Fin k)` and positive standard deviation `σ > 0`, the real-valued
Kullback–Leibler divergence from `𝒩(μ, σ² I_k)` to `𝒩(0, I_k)` equals
`2⁻¹ * (‖μ‖^2 + k * (σ^2 - 1 - log(σ^2)))`. -/
theorem vaeIsotropicGaussianKL_eq {k : ℕ} (μ : EuclideanSpace ℝ (Fin k)) {σ : ℝ} (hσ : 0 < σ) :
    (InformationTheory.klDiv (multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)))
        (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ))).toReal =
      2⁻¹ * (‖μ‖ ^ 2 + (k : ℝ) * (σ ^ 2 - 1 - Real.log (σ ^ 2))) := by
  rw [InformationTheory.toReal_klDiv_multivariateGaussian μ 0
    (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) Matrix.PosDef.one, Matrix.det_one,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, one_div, Real.log_inv,
    Real.log_pow, inv_one, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, zero_sub, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
    LinearMap.id_apply, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]; ring

/-- Extended-nonnegative closed form for the VAE isotropic Gaussian encoder-to-prior KL
divergence. -/
theorem klDiv_vaeIsotropicGaussian {k : ℕ} (μ : EuclideanSpace ℝ (Fin k)) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.klDiv (multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)))
        (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) =
      ENNReal.ofReal (2⁻¹ * (‖μ‖ ^ 2 + (k : ℝ) * (σ ^ 2 - 1 - Real.log (σ ^ 2)))) := by
  rw [← ENNReal.ofReal_toReal (InformationTheory.klDiv_multivariateGaussian_ne_top
    (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) Matrix.PosDef.one), vaeIsotropicGaussianKL_eq μ hσ]

/-- Nonnegativity of the VAE isotropic Gaussian encoder-to-prior KL formula for `σ > 0`. -/
theorem vaeIsotropicGaussianKL_nonneg {k : ℕ} (μ : EuclideanSpace ℝ (Fin k)) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ 2⁻¹ * (‖μ‖ ^ 2 + (k : ℝ) * (σ ^ 2 - 1 - Real.log (σ ^ 2))) :=
  vaeIsotropicGaussianKL_eq μ hσ ▸ ENNReal.toReal_nonneg

end VariationalAutoencoder

section AdversarialAutoencoder
/-- **Adversarial Autoencoder (AAE) objective** (`authorsample.tex`, Eqs. 211–213) for a
deterministic encoder kernel `P_ω(ds | a) = δ_{μ_ω(a)}(ds)`, prior `P_β`, data distribution `P_A`,
decoder `f_α`, and latent discriminator `g_θ`. -/
noncomputable def aaeObjective {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (P_β : Measure (EuclideanSpace ℝ (Fin k)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_θ : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∫ a, 2⁻¹ * ‖f_α (μ_ω a) - a‖ ^ 2 ∂P_A +
    ∫ a, ((∫ s, Real.logb 2 (g_θ s) ∂P_β) +
      ∫ s, Real.logb 2 (1 - g_θ s) ∂(Measure.dirac (μ_ω a))) ∂P_A
lemma aaeObjective_def {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (P_β : Measure (EuclideanSpace ℝ (Fin k)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_θ : EuclideanSpace ℝ (Fin k) → ℝ) :
    aaeObjective P_A P_β f_α μ_ω g_θ = ∫ a, 2⁻¹ * ‖f_α (μ_ω a) - a‖ ^ 2 ∂P_A +
      ∫ a, ((∫ s, Real.logb 2 (g_θ s) ∂P_β) +
        ∫ s, Real.logb 2 (1 - g_θ s) ∂(Measure.dirac (μ_ω a))) ∂P_A := by rfl
/-- Simplification of `aaeObjective` under Dirac encoder `δ_{μ_ω(a)}` into the reconstruction
term plus the discriminator log-loss against `P_β` and `P_A.map μ_ω`. -/
theorem aaeObjective_eq {k n : ℕ}
    {P_A : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_A]
    (P_β : Measure (EuclideanSpace ℝ (Fin k)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    {μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} (hμ_ω : Measurable μ_ω)
    {g_θ : EuclideanSpace ℝ (Fin k) → ℝ} (hg_θ : Measurable g_θ)
    (hint : Integrable (fun s ↦ Real.logb 2 (1 - g_θ s)) (P_A.map μ_ω)) :
    aaeObjective P_A P_β f_α μ_ω g_θ = 2⁻¹ * ∫ a, ‖f_α (μ_ω a) - a‖ ^ 2 ∂P_A +
      ∫ s, Real.logb 2 (g_θ s) ∂P_β + ∫ s, Real.logb 2 (1 - g_θ s) ∂(P_A.map μ_ω) := by
  rw [aaeObjective_def, integral_const_mul]
  simp_rw [integral_dirac]
  have hmeas_logb : Measurable (fun s ↦ Real.logb 2 (1 - g_θ s)) := by
    simp_rw [← Real.log_div_log]; exact ((measurable_const.sub hg_θ).log).div_const _
  have hint_comp : Integrable (fun a ↦ Real.logb 2 (1 - g_θ (μ_ω a))) P_A :=
    (integrable_map_measure hmeas_logb.aestronglyMeasurable hμ_ω.aemeasurable).mp hint
  rw [integral_add (integrable_const _) hint_comp, integral_const, probReal_univ, one_smul,
    ← integral_map hμ_ω.aemeasurable hmeas_logb.aestronglyMeasurable]; ring

private lemma aaeAdversarialTerm_le_jensenShannonDiv_aux {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {g : α → ℝ} (hg_range : ∀ s, g s ∈ Set.Icc (0 : ℝ) 1)
    (hg_pos : ∀ᵐ s ∂P₁, 0 < g s) (hg_lt : ∀ᵐ s ∂P₂, g s < 1)
    (hg_int₁ : Integrable (fun s ↦ Real.logb 2 (g s)) P₁)
    (hg_int₂ : Integrable (fun s ↦ Real.logb 2 (1 - g s)) P₂) :
    ∫ s, Real.logb 2 (g s) ∂P₁ + ∫ s, Real.logb 2 (1 - g s) ∂P₂ ≤
      2 * (InformationTheory.jensenShannonDiv P₁ P₂).toReal - 2 * Real.log 2 := by
  let m : Measure α := (2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂
  have hm_prob : IsProbabilityMeasure m := ⟨by
    have hh : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add]; norm_cast; norm_num
    simpa [m, smul_apply, smul_eq_mul] using hh⟩
  have h2inv_ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have hac₁ : P₁ ≪ m := (Measure.absolutelyContinuous_smul h2inv_ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by rw [add_apply]; exact le_self_add)
  have hac₂ : P₂ ≪ m := (Measure.absolutelyContinuous_smul h2inv_ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by rw [add_apply]; exact le_add_self)
  let r₁ : α → ℝ := fun s ↦ (P₁.rnDeriv m s).toReal
  let r₂ : α → ℝ := fun s ↦ (P₂.rnDeriv m s).toReal
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hint_log₁ : Integrable (fun s ↦ Real.log (g s)) P₁ := by
    simpa only [← Real.log_div_log, mul_div_cancel₀ _ hlog2_pos.ne'] using
      hg_int₁.const_mul (Real.log 2)
  have hint_log₂ : Integrable (fun s ↦ Real.log (1 - g s)) P₂ := by
    simpa only [← Real.log_div_log, mul_div_cancel₀ _ hlog2_pos.ne'] using
      hg_int₂.const_mul (Real.log 2)
  have hlogb_le₁ : ∫ s, Real.logb 2 (g s) ∂P₁ ≤ ∫ s, Real.log (g s) ∂P₁ :=
    integral_mono_ae hg_int₁ hint_log₁ (hg_pos.mono fun s hs ↦ by
      have hnonpos : Real.log (g s) ≤ 0 := Real.log_nonpos hs.le (hg_range s).2
      dsimp only; rw [← Real.log_div_log, div_eq_mul_inv]
      nlinarith [one_le_inv₀ hlog2_pos |>.mpr hlog2_le_one])
  have hlogb_le₂ : ∫ s, Real.logb 2 (1 - g s) ∂P₂ ≤ ∫ s, Real.log (1 - g s) ∂P₂ :=
    integral_mono_ae hg_int₂ hint_log₂ (hg_lt.mono fun s hs ↦ by
      have hnonpos : Real.log (1 - g s) ≤ 0 := Real.log_nonpos
        (by linarith [(hg_range s).1, (hg_range s).2]) (by linarith [(hg_range s).1])
      dsimp only; rw [← Real.log_div_log, div_eq_mul_inv]
      nlinarith [one_le_inv₀ hlog2_pos |>.mpr hlog2_le_one])
  have hsum_rn : ∀ᵐ s ∂m, (2⁻¹ : ℝ) * r₁ s + (2⁻¹ : ℝ) * r₂ s = 1 := by
    filter_upwards [Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • P₁) ((2⁻¹ : ℝ≥0) • P₂) m,
      Measure.rnDeriv_smul_left' P₁ m (2⁻¹ : ℝ≥0),
      Measure.rnDeriv_smul_left' P₂ m (2⁻¹ : ℝ≥0), m.rnDeriv_self,
      Measure.rnDeriv_lt_top P₁ m, Measure.rnDeriv_lt_top P₂ m] with
        s hadd h₁ h₂ hself ht₁ ht₂
    simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd h₁ h₂
    have h1 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * P₁.rnDeriv m s +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * P₂.rnDeriv m s = 1 := by
      rw [← h₁, ← h₂, ← hadd]; simpa only [Measure.coe_nnreal_smul] using hself
    have h1' := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ht₁.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ht₂.ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_one] at h1'; simpa [r₁, r₂] using h1'
  have hpos_m₁ : ∀ᵐ s ∂m, r₁ s = 0 ∨ 0 < g s := by
    filter_upwards [Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ae_iff.mp hg_pos)] with s hs
    exact (em (0 < g s)).symm.imp (fun h ↦ by simp [r₁, hs h]) id
  have hlt_m₂ : ∀ᵐ s ∂m, r₂ s = 0 ∨ g s < 1 := by
    filter_upwards [Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ae_iff.mp hg_lt)] with s hs
    exact (em (g s < 1)).symm.imp (fun h ↦ by simp [r₂, hs h]) id
  have h_pt_ineq : ∀ {r p : ℝ}, 0 ≤ r → 0 ≤ p → (r = 0 ∨ 0 < p) →
      r * Real.log p ≤ r * Real.log r - r * Real.log 2 + 2 * p - r := by
    intro r p hr hp hor; rcases hr.eq_or_lt with rfl | hr_pos
    · simp; linarith
    · rcases hor with rfl | hp_pos
      · exact absurd rfl hr_pos.ne'
      · have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * p / r)
        rw [Real.log_div (by positivity) hr_pos.ne', Real.log_mul two_ne_zero hp_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hr_pos.le
        rw [mul_sub r (2 * p / r) 1, mul_div_cancel₀ _ hr_pos.ne'] at hmul; linarith
  have hkl_fin : ∀ {P : Measure α}, ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * InformationTheory.klDiv P m ≤
      InformationTheory.jensenShannonDiv P₁ P₂ → InformationTheory.klDiv P m ≠ ∞ :=
    fun hle htop ↦ (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top).not_ge <| calc
      ∞ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * InformationTheory.klDiv _ m := by
          rw [htop, ENNReal.mul_top (by norm_num)]
      _ ≤ InformationTheory.jensenShannonDiv P₁ P₂ := hle
      _ ≤ ENNReal.ofReal (Real.log 2) := InformationTheory.jensenShannonDiv_le_ofReal_log_two
  have hkl_fin₁ := hkl_fin (by rw [InformationTheory.jensenShannonDiv_def]; exact le_self_add)
  have hkl_fin₂ := hkl_fin (by rw [InformationTheory.jensenShannonDiv_def]; exact le_add_self)
  have hkl_int₁ : Integrable (fun s ↦ InformationTheory.klFun (r₁ s)) m :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hac₁).2
      (InformationTheory.klDiv_ne_top_iff.1 hkl_fin₁).2
  have hkl_int₂ : Integrable (fun s ↦ InformationTheory.klFun (r₂ s)) m :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hac₂).2
      (InformationTheory.klDiv_ne_top_iff.1 hkl_fin₂).2
  have h_ae_bound : ∀ᵐ s ∂m, r₁ s * Real.log (g s) + r₂ s * Real.log (1 - g s) ≤
      InformationTheory.klFun (r₁ s) + InformationTheory.klFun (r₂ s) - 2 * Real.log 2 := by
    filter_upwards [hsum_rn, hpos_m₁, hlt_m₂] with s hsum h1 h2; dsimp only [r₁, r₂] at hsum ⊢
    have h1' := h_pt_ineq ENNReal.toReal_nonneg (hg_range s).1 h1
    have h2' := h_pt_ineq ENNReal.toReal_nonneg (sub_nonneg.mpr (hg_range s).2)
      (h2.imp id fun hh ↦ sub_pos.mpr hh)
    have hlog_sum : (P₁.rnDeriv m s).toReal * Real.log 2 +
        (P₂.rnDeriv m s).toReal * Real.log 2 = 2 * Real.log 2 := by
      rw [← add_mul, show (P₁.rnDeriv m s).toReal + (P₂.rnDeriv m s).toReal = 2 by linarith]
    rw [InformationTheory.klFun_apply, InformationTheory.klFun_apply]; linarith
  have hint_r₁ := (integrable_toReal_rnDeriv_mul_iff hac₁).mpr hint_log₁
  have hint_r₂ := (integrable_toReal_rnDeriv_mul_iff hac₂).mpr hint_log₂
  have hkl_int12 : Integrable (fun s ↦ InformationTheory.klFun (P₁.rnDeriv m s).toReal +
      InformationTheory.klFun (P₂.rnDeriv m s).toReal) m := hkl_int₁.add hkl_int₂
  have h_int_bound := integral_mono_ae (hint_r₁.add hint_r₂)
    (hkl_int12.sub (integrable_const _)) h_ae_bound
  dsimp only [r₁, r₂] at h_int_bound hkl_int₁ hkl_int₂
  simp only [Pi.add_apply, Pi.sub_apply] at h_int_bound
  rw [integral_add hint_r₁ hint_r₂, integral_toReal_rnDeriv_mul hac₁,
    integral_toReal_rnDeriv_mul hac₂, integral_sub hkl_int12 (integrable_const _),
    integral_add hkl_int₁ hkl_int₂, integral_const, probReal_univ, one_smul,
    ← InformationTheory.toReal_klDiv_eq_integral_klFun hac₁,
    ← InformationTheory.toReal_klDiv_eq_integral_klFun hac₂] at h_int_bound
  have hjs_eq : 2 * (InformationTheory.jensenShannonDiv P₁ P₂).toReal =
      (InformationTheory.klDiv P₁ m).toReal + (InformationTheory.klDiv P₂ m).toReal := by
    rw [InformationTheory.jensenShannonDiv_def, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_fin₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_fin₂),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]; norm_num; ring
  linarith

/-- **AAE discriminator bound via Jensen–Shannon divergence** (`authorsample.tex`, Prop. 3 and
Eqs. 211–213): when `g_θ` takes values in `[0, 1]`, `0 < g_θ` `P_β`-almost everywhere, `g_θ < 1`
`(P_A.map μ_ω)`-almost everywhere, and both log-losses are integrable, the adversarial objective is
bounded above by `4 * (jensenShannonDiv P_β (P_A.map μ_ω)).toReal - 2 * Real.log 2`. -/
theorem aaeAdversarialTerm_le_jensenShannonDiv {k n : ℕ}
    {P_A : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_A]
    {P_β : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P_β]
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) {g_θ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg_range : ∀ s, g_θ s ∈ Set.Icc (0 : ℝ) 1)
    (hg_pos : ∀ᵐ s ∂P_β, 0 < g_θ s) (hg_lt : ∀ᵐ s ∂(P_A.map μ_ω), g_θ s < 1)
    (hg_int₁ : Integrable (fun s ↦ Real.logb 2 (g_θ s)) P_β)
    (hg_int₂ : Integrable (fun s ↦ Real.logb 2 (1 - g_θ s)) (P_A.map μ_ω)) :
    ∫ s, Real.logb 2 (g_θ s) ∂P_β + ∫ s, Real.logb 2 (1 - g_θ s) ∂(P_A.map μ_ω) ≤
      4 * (InformationTheory.jensenShannonDiv P_β (P_A.map μ_ω)).toReal - 2 * Real.log 2 := by
  have : IsProbabilityMeasure (P_A.map μ_ω) := inferInstance
  have hle := aaeAdversarialTerm_le_jensenShannonDiv_aux hg_range hg_pos hg_lt hg_int₁ hg_int₂
  have hnonneg : 0 ≤ (InformationTheory.jensenShannonDiv P_β (P_A.map μ_ω)).toReal :=
    ENNReal.toReal_nonneg
  linarith

end AdversarialAutoencoder

section BEGAN
/-- **BEGAN Autoencoder Loss** (`authorsample.tex`, §1.3.3, line 219):
`L_{ω,θ}(x) = ‖g_θ(μ_ω(x)) - x‖`. -/
noncomputable def beganLoss {k n : ℕ} (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_θ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ := ‖g_θ (μ_ω x) - x‖
lemma beganLoss_def {k n : ℕ} (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_θ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    beganLoss μ_ω g_θ x = ‖g_θ (μ_ω x) - x‖ := by rfl
lemma beganLoss_nonneg {k n : ℕ} (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_θ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ beganLoss μ_ω g_θ x := norm_nonneg _
/-- **BEGAN objective** (`authorsample.tex`, Eq. 221):
`∫ L_{ω,θ}(a) P_A(da) - ∫ L_{ω,θ}(f_α(s)) P₁(ds)`. -/
noncomputable def beganObjective {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (P₁ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_θ f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ a, beganLoss μ_ω g_θ a ∂P_A - ∫ s, beganLoss μ_ω g_θ (f_α s) ∂P₁
lemma beganObjective_def {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (P₁ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_θ f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    beganObjective P_A P₁ μ_ω g_θ f_α =
      ∫ a, beganLoss μ_ω g_θ a ∂P_A - ∫ s, beganLoss μ_ω g_θ (f_α s) ∂P₁ := by rfl
/-- **BEGAN Wasserstein lower bound** (`authorsample.tex`, line 223): the absolute BEGAN objective
is bounded above by the `1`-Wasserstein distance between the pushforward loss distributions
`P_A.map (beganLoss μ_ω g_θ)` and `P₁.map (beganLoss μ_ω g_θ ∘ f_α)`. -/
theorem abs_beganObjective_le_wasserstein_losses {k n : ℕ}
    {P_A : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P_A]
    {P₁ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P₁]
    {μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {g_θ f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hIntA : Integrable (beganLoss μ_ω g_θ) P_A) (hInt₁ : Integrable (beganLoss μ_ω g_θ ∘ f_α) P₁) :
    |beganObjective P_A P₁ μ_ω g_θ f_α| ≤ (TauCeti.wassersteinEDist 1
      (P_A.map (beganLoss μ_ω g_θ)) (P₁.map (beganLoss μ_ω g_θ ∘ f_α))).toReal := by
  let μ := P_A.map (beganLoss μ_ω g_θ); let ν := P₁.map (beganLoss μ_ω g_θ ∘ f_α)
  have hμ_int : Integrable (id : ℝ → ℝ) μ :=
    (integrable_map_measure aestronglyMeasurable_id
      hIntA.aestronglyMeasurable.aemeasurable).mpr hIntA
  have hν_int : Integrable (id : ℝ → ℝ) ν :=
    (integrable_map_measure aestronglyMeasurable_id
      hInt₁.aestronglyMeasurable.aemeasurable).mpr hInt₁
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := (TauCeti.hasFiniteMoment_def).mpr ⟨0,
    (memLp_dist_iff_memLp_edist).mp (by simpa [memLp_one_iff_integrable] using hμ_int.abs)⟩
  have hν_mom : TauCeti.HasFiniteMoment 1 ν := (TauCeti.hasFiniteMoment_def).mpr ⟨0,
    (memLp_dist_iff_memLp_edist).mp (by simpa [memLp_one_iff_integrable] using hν_int.abs)⟩
  have hne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ := by
    have htri := TauCeti.wassersteinEDist_triangle measurable_edist (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      μ (Measure.dirac 0) ν
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 μ (Measure.dirac 0)] at htri
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨(TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist 0 μ).1 hμ_mom,
       (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top
          measurable_edist 0 ν).1 hν_mom⟩) htri
  have hobj_eq : beganObjective P_A P₁ μ_ω g_θ f_α = ∫ r, r ∂μ - ∫ r, r ∂ν := by
    have hA : ∫ r, r ∂μ = ∫ a, beganLoss μ_ω g_θ a ∂P_A :=
      integral_map hIntA.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id
    have h1 : ∫ r, r ∂ν = ∫ s, beganLoss μ_ω g_θ (f_α s) ∂P₁ :=
      integral_map hInt₁.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id
    rw [beganObjective_def, hA, h1]
  have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
    (μ := μ) (ν := ν) (f := id) LipschitzWith.id hμ_int hν_int
  have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
    (μ := μ) (ν := ν) (f := -id) LipschitzWith.id.neg hμ_int.neg hν_int.neg
  simp only [id_eq, Pi.neg_apply] at hpos hneg
  rw [show ∫ x, -x ∂μ - ∫ x, -x ∂ν = -(∫ r, r ∂μ - ∫ r, r ∂ν) by
    rw [integral_neg, integral_neg]; ring] at hneg
  rw [hobj_eq, abs_le]
  exact ⟨by linarith [(ENNReal.ofReal_le_iff_le_toReal hne_top).mp hneg],
    (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hpos⟩
/-- **BEGAN equilibrium identity** (`authorsample.tex`, Eq. 226): under the equilibrium constraint
`∫ L_{ω,θ}(a) P_A(da) = γ ∫ L_{ω,θ}(f_α(s)) P₁(ds)` with `1 < γ`, the BEGAN objective equals
`(γ - 1) * ∫ s, L_{ω,θ}(f_α(s)) ∂P₁` and is nonnegative. -/
theorem beganObjective_of_equilibrium {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (P₁ : Measure (EuclideanSpace ℝ (Fin k)))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_θ f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 1 < γ)
    (heq : ∫ a, beganLoss μ_ω g_θ a ∂P_A = γ * ∫ s, beganLoss μ_ω g_θ (f_α s) ∂P₁) :
    beganObjective P_A P₁ μ_ω g_θ f_α = (γ - 1) * ∫ s, beganLoss μ_ω g_θ (f_α s) ∂P₁ ∧
    0 ≤ beganObjective P_A P₁ μ_ω g_θ f_α := by
  have hobj : beganObjective P_A P₁ μ_ω g_θ f_α =
      (γ - 1) * ∫ s, beganLoss μ_ω g_θ (f_α s) ∂P₁ := by rw [beganObjective_def, heq]; ring
  exact ⟨hobj, hobj ▸ mul_nonneg (by linarith) (integral_nonneg fun s ↦ beganLoss_nonneg _ _ _)⟩
end BEGAN
private def e1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
private lemma e1Equiv_mp : MeasurePreserving e1Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
section NormalisingFlows
/-- For a `C²` diffeomorphism `g_β : EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin k)`, the
Jacobian determinant `(fderiv ℝ g_β.symm z).det` is nonzero everywhere. -/
theorem normalisingFlow_det_fderiv_symm_ne_zero {k : ℕ}
    (g_β : EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin k)) (hg : ContDiff ℝ 2 g_β)
    (hg_inv : ContDiff ℝ 2 g_β.symm) (z : EuclideanSpace ℝ (Fin k)) :
    (fderiv ℝ g_β.symm z).det ≠ 0 := by
  have hd_inv := (hg_inv.differentiable (by norm_num)).differentiableAt (x := z)
  have hd := (hg.differentiable (by norm_num)).differentiableAt (x := g_β.symm z)
  have hcomp : fderiv ℝ (g_β ∘ g_β.symm) z = fderiv ℝ id z := by congr 1; ext w; simp
  rw [fderiv_comp z hd hd_inv, fderiv_id] at hcomp
  have hdet := congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap hcomp)
  change LinearMap.det ((fderiv ℝ g_β (g_β.symm z)).toLinearMap.comp
    (fderiv ℝ g_β.symm z).toLinearMap) = LinearMap.det (LinearMap.id (R := ℝ)) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet; exact right_ne_zero_of_mul_eq_one hdet
/-- **Normalising flow change-of-variables** (`authorsample.tex`, §1.3.4): pushing a density
`p₁ ≥ 0` forward along a `C²` diffeomorphism `g_β : ℝ^k ≃ ℝ^k` produces the density
`|(fderiv ℝ g_β.symm s).det| * p₁ (g_β.symm s)` with respect to Lebesgue `volume`. -/
theorem normalisingFlow_map_withDensity {k : ℕ}
    (g_β : EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin k)) (hg : ContDiff ℝ 2 g_β)
    (hg_inv : ContDiff ℝ 2 g_β.symm) {p₁ : EuclideanSpace ℝ (Fin k) → ℝ} (hp₁ : ∀ z, 0 ≤ p₁ z) :
    (volume.withDensity (fun z ↦ ENNReal.ofReal (p₁ z))).map g_β =
      volume.withDensity
        (fun s ↦ ENNReal.ofReal (|(fderiv ℝ g_β.symm s).det| * p₁ (g_β.symm s))) := by
  have _hp₁ := hp₁; have hg_meas : Measurable g_β := hg.continuous.measurable
  have hd_inv : ∀ s, HasFDerivAt g_β.symm (fderiv ℝ g_β.symm s) s :=
    fun s ↦ (hg_inv.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  ext A hA
  rw [Measure.map_apply hg_meas hA, withDensity_apply _ (hg_meas hA), withDensity_apply _ hA]
  have hpre : g_β ⁻¹' A = g_β.symm '' A := by
    ext z; exact ⟨fun hz ↦ ⟨g_β z, hz, g_β.symm_apply_apply z⟩,
      fun ⟨w, hw, hweq⟩ ↦ by rw [← hweq, Set.mem_preimage, g_β.apply_symm_apply]; exact hw⟩
  rw [hpre, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
    (fun s _ ↦ (hd_inv s).hasFDerivWithinAt) g_β.symm.injective.injOn]
  exact lintegral_congr fun s ↦ (ENNReal.ofReal_mul (abs_nonneg _)).symm
/-- **Normalising flow log-density expansion** (`authorsample.tex`, Eqs. 234–235):
`log (|det(∇[g_β⁻¹](z))| * p₁(g_β⁻¹(z))) = log (p₁(g_β⁻¹(z))) + log |det(∇[g_β⁻¹](z))|`
whenever `0 < p₁ (g_β.symm z)` and `(fderiv ℝ g_β.symm z).det ≠ 0`. -/
theorem normalisingFlow_log_density_eq {k : ℕ}
    (g_β : EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin k))
    (p₁ : EuclideanSpace ℝ (Fin k) → ℝ) (z : EuclideanSpace ℝ (Fin k))
    (hp₁ : 0 < p₁ (g_β.symm z)) (hdet : (fderiv ℝ g_β.symm z).det ≠ 0) :
    Real.log (|(fderiv ℝ g_β.symm z).det| * p₁ (g_β.symm z)) =
      Real.log (p₁ (g_β.symm z)) + Real.log |(fderiv ℝ g_β.symm z).det| := by
  rw [Real.log_mul (abs_ne_zero.mpr hdet) hp₁.ne', add_comm]
/-- Normalising flow log-density expansion discharging `(fderiv ℝ g_β.symm z).det ≠ 0` from the
`C²` diffeomorphism hypotheses on `g_β` and `g_β.symm`. -/
theorem normalisingFlow_log_density_eq_of_contDiff {k : ℕ}
    (g_β : EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin k))
    (hg : ContDiff ℝ 2 g_β) (hg_inv : ContDiff ℝ 2 g_β.symm)
    (p₁ : EuclideanSpace ℝ (Fin k) → ℝ) (z : EuclideanSpace ℝ (Fin k)) (hp₁ : 0 < p₁ (g_β.symm z)) :
    Real.log (|(fderiv ℝ g_β.symm z).det| * p₁ (g_β.symm z)) =
      Real.log (p₁ (g_β.symm z)) + Real.log |(fderiv ℝ g_β.symm z).det| :=
  normalisingFlow_log_density_eq g_β p₁ z hp₁
    (normalisingFlow_det_fderiv_symm_ne_zero g_β hg hg_inv z)
/-- **Normalising Flow with Autoencoder objective** (`authorsample.tex`, Eqs. 234–235,
normalized to negative log-likelihood on `μ_ω(a)`):
`∫ (‖a - f_α(μ_ω(a))‖² - log p₁(g_β⁻¹(μ_ω(a))) - log |det(∇[g_β⁻¹](μ_ω(a)))|) P_A(da)`
(normalizing eqs. 234–235's `g_β⁻¹(a)` argument and `+` signs). -/
noncomputable def nfAutoencoderObjective {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_β : EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin k))
    (p₁ : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∫ a, (‖a - f_α (μ_ω a)‖ ^ 2 - Real.log (p₁ (g_β.symm (μ_ω a))) -
    Real.log |(fderiv ℝ g_β.symm (μ_ω a)).det|) ∂P_A
lemma nfAutoencoderObjective_def {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_β : EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin k))
    (p₁ : EuclideanSpace ℝ (Fin k) → ℝ) :
    nfAutoencoderObjective P_A f_α μ_ω g_β p₁ = ∫ a, (‖a - f_α (μ_ω a)‖ ^ 2 -
      Real.log (p₁ (g_β.symm (μ_ω a))) - Real.log |(fderiv ℝ g_β.symm (μ_ω a)).det|) ∂P_A := by rfl
/-- Equivalence of `nfAutoencoderObjective` with the reconstruction loss minus the pushforward
log-density `log p_β(μ_ω(a))` via the change-of-variables Jacobian expansion. -/
theorem nfAutoencoderObjective_eq_neg_log_pushforward {k n : ℕ}
    (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_β : EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin k)) (hg : ContDiff ℝ 2 g_β)
    (hg_inv : ContDiff ℝ 2 g_β.symm) (p₁ : EuclideanSpace ℝ (Fin k) → ℝ)
    (hp₁ : ∀ a, 0 < p₁ (g_β.symm (μ_ω a))) :
    nfAutoencoderObjective P_A f_α μ_ω g_β p₁ = ∫ a, (‖a - f_α (μ_ω a)‖ ^ 2 -
      Real.log (|(fderiv ℝ g_β.symm (μ_ω a)).det| * p₁ (g_β.symm (μ_ω a)))) ∂P_A := by
  rw [nfAutoencoderObjective_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only; rw [normalisingFlow_log_density_eq_of_contDiff g_β hg hg_inv p₁ (μ_ω a) (hp₁ a)]; ring
/-- Nonzero witness for `nfAutoencoderObjective` using a normalized Gaussian latent density `p₁`. -/
theorem exists_nfAutoencoderObjective_pos :
    ∃ (P_A : Measure (EuclideanSpace ℝ (Fin 1)))
      (f_α μ_ω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g_β : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1))
      (p₁ : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure P_A ∧ ContDiff ℝ 2 g_β ∧ ContDiff ℝ 2 g_β.symm ∧
      Integrable p₁ volume ∧ (∀ z, 0 < p₁ z) ∧ (∫ z, p₁ z = 1) ∧
      0 < nfAutoencoderObjective P_A f_α μ_ω g_β p₁ := by
  let g_β : EuclideanSpace ℝ (Fin 1) ≃ EuclideanSpace ℝ (Fin 1) :=
    ⟨fun s ↦ (2 : ℝ) • s, fun s ↦ (2⁻¹ : ℝ) • s, fun s ↦ by ext; simp, fun s ↦ by ext; simp⟩
  let p₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (√(2 * π))⁻¹ * Real.exp (-(2⁻¹ : ℝ) * (z 0) ^ 2)
  have hI : ∫ q : EuclideanSpace ℝ (Fin 1), Real.exp (-(2⁻¹ : ℝ) * (q 0) ^ 2) = √(2 * π) := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(2⁻¹ : ℝ) * (q 0) ^ 2)) =
      fun q ↦ Real.exp (-(2⁻¹ : ℝ) * (e1Equiv q) ^ 2) from rfl,
      e1Equiv_mp.integral_comp' (fun t : ℝ ↦ Real.exp (-(2⁻¹ : ℝ) * t ^ 2)), integral_gaussian 2⁻¹]
    congr 1; ring
  have hp₁_int : Integrable p₁ volume := (e1Equiv_mp.integrable_comp_of_integrable
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹))).const_mul _
  have hp₁_pos : ∀ z, 0 < p₁ z := fun _ ↦ by positivity
  have hp₁_one : ∫ z, p₁ z = 1 := by
    rw [show (∫ z, p₁ z) = (√(2 * π))⁻¹ *
        ∫ z : EuclideanSpace ℝ (Fin 1), Real.exp (-(2⁻¹ : ℝ) * (z 0) ^ 2) from
      integral_const_mul _ _, hI, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  refine ⟨Measure.dirac (EuclideanSpace.single 0 1), 0, id, g_β, p₁, inferInstance,
    contDiff_const_smul (2 : ℝ), contDiff_const_smul (2⁻¹ : ℝ), hp₁_int, hp₁_pos, hp₁_one, ?_⟩
  rw [nfAutoencoderObjective_def, integral_dirac]; dsimp only [id_eq, Pi.zero_apply]
  have hfderiv : fderiv ℝ g_β.symm (EuclideanSpace.single 0 1) =
      (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.const_smul 2⁻¹).fderiv
  have hdet : ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).det = 2⁻¹ := by
    change ((2⁻¹ : ℝ) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin 1))).det = 2⁻¹
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]; norm_num
  have hlt1 : p₁ (g_β.symm (EuclideanSpace.single 0 1)) < 1 := by
    have hsq : 1 < √(2 * π) := by rw [Real.lt_sqrt (by norm_num)]; linarith [Real.two_le_pi]
    have hexp : Real.exp (-(2⁻¹ : ℝ) * (g_β.symm (EuclideanSpace.single 0 1) 0) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (g_β.symm (EuclideanSpace.single 0 1) 0)])
    exact (mul_le_of_le_one_right (by positivity) hexp).trans_lt (inv_lt_one_of_one_lt₀ hsq)
  have hlogp : Real.log (p₁ (g_β.symm (EuclideanSpace.single 0 1))) < 0 :=
    Real.log_neg (hp₁_pos _) hlt1
  rw [hfderiv, hdet, sub_zero, show ‖(EuclideanSpace.single 0 (1 : ℝ) :
    EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 by simp, abs_of_pos (by norm_num), Real.log_inv]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
end NormalisingFlows

section EnergyBasedModels

/-- **EBM Boltzmann density** (`authorsample.tex`, §1.3.5, line 241):
`p_β(s) = exp(-g_β(s)) / ∫ q, exp(-g_β(q)) dq`. -/
noncomputable def ebmBoltzmannDensity {k : ℕ} (g_β : EuclideanSpace ℝ (Fin k) → ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : ℝ := Real.exp (-g_β s) / ∫ q, Real.exp (-g_β q)
lemma ebmBoltzmannDensity_def {k : ℕ} (g_β : EuclideanSpace ℝ (Fin k) → ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    ebmBoltzmannDensity g_β s = Real.exp (-g_β s) / ∫ q, Real.exp (-g_β q) := by rfl
/-- The partition function `∫ q, exp (-g_β q)` on `EuclideanSpace ℝ (Fin k)` is strictly positive
whenever `q ↦ exp (-g_β q)` is Lebesgue integrable. -/
theorem integral_exp_neg_pos {k : ℕ} {g_β : EuclideanSpace ℝ (Fin k) → ℝ}
    (h_int : Integrable (fun q ↦ Real.exp (-g_β q)) volume) : 0 < ∫ q, Real.exp (-g_β q) := by
  have := isAddHaarMeasure_volume_euclideanSpace k; exact integral_exp_pos h_int
/-- The EBM Boltzmann density is strictly positive everywhere when the partition function is
integrable. -/
theorem ebmBoltzmannDensity_pos {k : ℕ} {g_β : EuclideanSpace ℝ (Fin k) → ℝ}
    (h_int : Integrable (fun q ↦ Real.exp (-g_β q)) volume) (s : EuclideanSpace ℝ (Fin k)) :
    0 < ebmBoltzmannDensity g_β s := div_pos (Real.exp_pos _) (integral_exp_neg_pos h_int)
/-- **Unit-mass normalization** of the EBM Boltzmann density. -/
theorem integral_ebmBoltzmannDensity_eq_one {k : ℕ} {g_β : EuclideanSpace ℝ (Fin k) → ℝ}
    (h_int : Integrable (fun q ↦ Real.exp (-g_β q)) volume) :
    ∫ s, ebmBoltzmannDensity g_β s = 1 := by
  simp_rw [ebmBoltzmannDensity_def, integral_div]; exact div_self (integral_exp_neg_pos h_int).ne'
/-- Log-density formula for `ebmBoltzmannDensity` (`authorsample.tex`, Eq. 245). -/
theorem log_ebmBoltzmannDensity_eq {k : ℕ} {g_β : EuclideanSpace ℝ (Fin k) → ℝ}
    (h_int : Integrable (fun q ↦ Real.exp (-g_β q)) volume) (s : EuclideanSpace ℝ (Fin k)) :
    Real.log (ebmBoltzmannDensity g_β s) = -g_β s - Real.log (∫ q, Real.exp (-g_β q)) := by
  rw [ebmBoltzmannDensity_def, Real.log_div (Real.exp_pos _).ne' (integral_exp_neg_pos h_int).ne',
    Real.log_exp]
/-- **Stationary Fokker–Planck current identity** (`authorsample.tex`, §1.3.5, line 247): for any
differentiable energy `g_β` with Fréchet derivative `Dg_s` at `s`, the Boltzmann density
`p_β(s) ∝ exp(-g_β(s))` satisfies the stationary zero-flux identity
`∇ p_β(s) + p_β(s) ∇ g_β(s) = 0` associated with the overdamped Langevin SDE
`ds_t = -∇ g_β(s_t) dt + √2 dW_t` (normalizing the missing `√2` diffusion factor in
`authorsample.tex` line 247, which prints `+ dW_t`). -/
theorem ebmBoltzmannDensity_fokkerPlanck_stationary {k : ℕ}
    {g_β : EuclideanSpace ℝ (Fin k) → ℝ} {s : EuclideanSpace ℝ (Fin k)}
    {Dg_s : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} (hg : HasFDerivAt g_β Dg_s s) :
    fderiv ℝ (ebmBoltzmannDensity g_β) s + ebmBoltzmannDensity g_β s • Dg_s = 0 := by
  set Z : ℝ := ∫ q, Real.exp (-g_β q)
  have hderiv : HasFDerivAt (ebmBoltzmannDensity g_β) ((Z⁻¹ * Real.exp (-g_β s)) • (-Dg_s)) s := by
    have h1 : HasFDerivAt (fun x ↦ Z⁻¹ * Real.exp (-g_β x))
        (Z⁻¹ • (Real.exp (-g_β s) • (-Dg_s))) s := hg.neg.exp.const_mul Z⁻¹
    convert h1 using 1
    · ext x; rw [ebmBoltzmannDensity_def, div_eq_mul_inv, mul_comm]
    · rw [smul_smul]
  rw [hderiv.fderiv]; ext v; simp [ebmBoltzmannDensity_def, Z, div_eq_mul_inv]; ring
/-- **General-diffusion stationary Fokker–Planck current identity**: for `σ ≠ 0`, the Boltzmann
density `p(s) ∝ exp(-(2 / σ²) g_β(s))` satisfies the stationary zero-flux condition
`(σ² / 2) ∇ p(s) + p(s) ∇ g_β(s) = 0` for `ds_t = -∇ g_β(s_t) dt + σ dW_t` (`σ = 1` in
`authorsample.tex` line 247 yields stationary density proportional to `exp(-2 g_β)`). -/
theorem ebmBoltzmannDensity_fokkerPlanck_stationary_diffusion {k : ℕ}
    {g_β : EuclideanSpace ℝ (Fin k) → ℝ} {s : EuclideanSpace ℝ (Fin k)}
    {Dg_s : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} (hg : HasFDerivAt g_β Dg_s s) {σ : ℝ} (hσ : σ ≠ 0) :
    (σ ^ 2 / 2) • fderiv ℝ (ebmBoltzmannDensity (fun x ↦ (2 / σ ^ 2) * g_β x)) s +
      ebmBoltzmannDensity (fun x ↦ (2 / σ ^ 2) * g_β x) s • Dg_s = 0 := by
  have hmul := congrArg (fun L ↦ (σ ^ 2 / 2) • L)
    (ebmBoltzmannDensity_fokkerPlanck_stationary (hg.const_mul (2 / σ ^ 2)))
  simp only [smul_add, smul_zero, smul_smul] at hmul
  rwa [show σ ^ 2 / 2 * (ebmBoltzmannDensity (fun x ↦ 2 / σ ^ 2 * g_β x) s * (2 / σ ^ 2)) =
    ebmBoltzmannDensity (fun x ↦ 2 / σ ^ 2 * g_β x) s by field_simp [hσ]] at hmul
/-- **EBM with Autoencoder objective** (`authorsample.tex`, Eq. 245, normalized to negative
log-likelihood): `∫ (‖a - f_α(μ_ω(a))‖² - log p_β(μ_ω(a))) P_A(da)` (Eq. 245 prints `+ log`). -/
noncomputable def ebmAutoencoderObjective {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_β : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∫ a, (‖a - f_α (μ_ω a)‖ ^ 2 - Real.log (ebmBoltzmannDensity g_β (μ_ω a))) ∂P_A
lemma ebmAutoencoderObjective_def {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_β : EuclideanSpace ℝ (Fin k) → ℝ) : ebmAutoencoderObjective P_A f_α μ_ω g_β =
      ∫ a, (‖a - f_α (μ_ω a)‖ ^ 2 - Real.log (ebmBoltzmannDensity g_β (μ_ω a))) ∂P_A := by rfl
/-- Expansion of `ebmAutoencoderObjective` in terms of the energy `g_β` and log-partition
function `log ∫ exp(-g_β)`. -/
theorem ebmAutoencoderObjective_eq {k n : ℕ} (P_A : Measure (EuclideanSpace ℝ (Fin n)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    {g_β : EuclideanSpace ℝ (Fin k) → ℝ} (h_int : Integrable (fun q ↦ Real.exp (-g_β q)) volume) :
    ebmAutoencoderObjective P_A f_α μ_ω g_β =
      ∫ a, (‖a - f_α (μ_ω a)‖ ^ 2 + g_β (μ_ω a) + Real.log (∫ q, Real.exp (-g_β q))) ∂P_A :=
  ebmAutoencoderObjective_def _ _ _ _ ▸ integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by
    dsimp only; rw [log_ebmBoltzmannDensity_eq h_int (μ_ω a)]; ring)
/-- Nonzero witness for `ebmBoltzmannDensity` and `ebmAutoencoderObjective` (`1 < √π`). -/
theorem exists_ebmAutoencoderObjective_pos :
    ∃ (P_A : Measure (EuclideanSpace ℝ (Fin 1)))
      (f_α μ_ω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g_β : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure P_A ∧ Integrable (fun q ↦ Real.exp (-g_β q)) volume ∧
      0 < ebmBoltzmannDensity g_β 0 ∧ (∫ s, ebmBoltzmannDensity g_β s = 1) ∧
      0 < ebmAutoencoderObjective P_A f_α μ_ω g_β := by
  have hg_int : Integrable (fun q : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(q 0) ^ 2)) volume := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(q 0) ^ 2)) =
      (fun t : ℝ ↦ Real.exp (-t ^ 2)) ∘ e1Equiv from rfl]
    exact e1Equiv_mp.integrable_comp_of_integrable
      (by simpa [one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
  have hZ : ∫ q : EuclideanSpace ℝ (Fin 1), Real.exp (-(q 0) ^ 2) = √π := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(q 0) ^ 2)) =
      fun q ↦ Real.exp (-(e1Equiv q) ^ 2) from rfl,
      e1Equiv_mp.integral_comp' (fun t : ℝ ↦ Real.exp (-t ^ 2))]
    simpa [one_mul] using integral_gaussian 1
  refine ⟨Measure.dirac (EuclideanSpace.single 0 1), 0, id, fun s ↦ (s 0) ^ 2, inferInstance,
    hg_int, ebmBoltzmannDensity_pos hg_int 0, integral_ebmBoltzmannDensity_eq_one hg_int, ?_⟩
  rw [ebmAutoencoderObjective_eq _ 0 id hg_int, integral_dirac, hZ]
  have hlog : 0 < Real.log √π :=
    Real.log_pos (by rw [Real.lt_sqrt (by norm_num)]; linarith [Real.two_le_pi])
  positivity
end EnergyBasedModels

section DDPM
/-- Complementary variance schedule parameter `η_t = 1 - ξ_t` (`authorsample.tex`, line 254). -/
def ddpmEta (ξ : ℝ) : ℝ := 1 - ξ
lemma ddpmEta_def (ξ : ℝ) : ddpmEta ξ = 1 - ξ := by rfl
/-- Cumulative product `ᾱ_t = ∏_{s ≤ t} α_s` (`authorsample.tex`, line 254). -/
def ddpmAlphaBar {T : ℕ} (α : Fin T → ℝ) (t : Fin T) : ℝ := ∏ s ∈ Finset.Iic t, α s
lemma ddpmAlphaBar_def {T : ℕ} (α : Fin T → ℝ) (t : Fin T) :
    ddpmAlphaBar α t = ∏ s ∈ Finset.Iic t, α s := by rfl
/-- DDPM loss weight `κ_t = ξ_t / (2 (1 - ξ_t) (1 - ∏_{s ≤ t} (1 - ξ_s)))`
(`authorsample.tex`, line 254). -/
noncomputable def ddpmKappa {T : ℕ} (ξ : Fin T → ℝ) (t : Fin T) : ℝ :=
  ξ t / (2 * (1 - ξ t) * (1 - ∏ s ∈ Finset.Iic t, (1 - ξ s)))
lemma ddpmKappa_def {T : ℕ} (ξ : Fin T → ℝ) (t : Fin T) :
    ddpmKappa ξ t = ξ t / (2 * (1 - ξ t) * (1 - ∏ s ∈ Finset.Iic t, (1 - ξ s))) := by rfl
/-- **DDPM with Autoencoder objective** (`authorsample.tex`, Eqs. 260–262). -/
noncomputable def ddpmAutoencoderObjective {k n T : ℕ}
    (P_A : Measure (EuclideanSpace ℝ (Fin n))) (P_β : Measure (EuclideanSpace ℝ (Fin k)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_β : EuclideanSpace ℝ (Fin k) → ℝ → EuclideanSpace ℝ (Fin k)) (ξ : Fin T → ℝ) : ℝ :=
  ∫ a, ‖a - f_α (μ_ω a)‖ ^ 2 ∂P_A + ∫ a, ∫ s_T, ∑ t : Fin T, (T : ℝ)⁻¹ * ddpmKappa ξ t *
    ‖s_T - g_β (Real.sqrt (ddpmAlphaBar (fun s ↦ ddpmEta (ξ s)) t) • μ_ω a +
      Real.sqrt (1 - ddpmAlphaBar (fun s ↦ ddpmEta (ξ s)) t) • s_T) ((t.1 + 1 : ℕ) : ℝ)‖ ^ 2
    ∂P_β ∂P_A
lemma ddpmAutoencoderObjective_def {k n T : ℕ}
    (P_A : Measure (EuclideanSpace ℝ (Fin n))) (P_β : Measure (EuclideanSpace ℝ (Fin k)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_β : EuclideanSpace ℝ (Fin k) → ℝ → EuclideanSpace ℝ (Fin k)) (ξ : Fin T → ℝ) :
    ddpmAutoencoderObjective P_A P_β f_α μ_ω g_β ξ = ∫ a, ‖a - f_α (μ_ω a)‖ ^ 2 ∂P_A +
      ∫ a, ∫ s_T, ∑ t : Fin T, (T : ℝ)⁻¹ * ddpmKappa ξ t *
        ‖s_T - g_β (Real.sqrt (ddpmAlphaBar (fun s ↦ ddpmEta (ξ s)) t) • μ_ω a +
          Real.sqrt (1 - ddpmAlphaBar (fun s ↦ ddpmEta (ξ s)) t) • s_T) ((t.1 + 1 : ℕ) : ℝ)‖ ^ 2
        ∂P_β ∂P_A := by rfl
/-- When `ξ s ∈ (0, 1)` for all `s`, the cumulative product `∏ s ≤ t, (1 - ξ s)` lies strictly
inside `(0, 1)`. -/
theorem ddpmAlphaBar_eta_mem_Ioo {T : ℕ} {ξ : Fin T → ℝ} (hξ : ∀ s, ξ s ∈ Set.Ioo (0 : ℝ) 1)
    (t : Fin T) : ddpmAlphaBar (fun s ↦ ddpmEta (ξ s)) t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ddpmAlphaBar_def]
  have hη_pos : ∀ s, 0 < ddpmEta (ξ s) := fun s ↦ sub_pos.mpr (hξ s).2
  have hη_lt1 : ∀ s, ddpmEta (ξ s) < 1 := fun s ↦ sub_lt_self 1 (hξ s).1
  refine ⟨Finset.prod_pos fun s _ ↦ hη_pos s, ?_⟩
  rw [← Finset.mul_prod_erase (Finset.Iic t) (fun s ↦ ddpmEta (ξ s)) (Finset.mem_Iic.mpr le_rfl)]
  exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun s _ ↦ (hη_pos s).le)
    fun s _ ↦ (hη_lt1 s).le) (hη_pos t).le).trans_lt (by simpa using hη_lt1 t)
/-- When `ξ s ∈ (0, 1)` for all `s`, every DDPM loss weight `ddpmKappa ξ t` is strictly
positive. -/
theorem ddpmKappa_pos {T : ℕ} {ξ : Fin T → ℝ} (hξ : ∀ s, ξ s ∈ Set.Ioo (0 : ℝ) 1) (t : Fin T) :
    0 < ddpmKappa ξ t := by
  have hbar := ddpmAlphaBar_eta_mem_Ioo hξ t; rw [ddpmKappa_def]
  exact div_pos (hξ t).1 (mul_pos (mul_pos zero_lt_two (sub_pos.mpr (hξ t).2)) (sub_pos.mpr hbar.2))
/-- When `ξ s ∈ (0, 1)` for all `s`, the DDPM autoencoder objective is nonnegative. -/
theorem ddpmAutoencoderObjective_nonneg {k n T : ℕ}
    (P_A : Measure (EuclideanSpace ℝ (Fin n))) (P_β : Measure (EuclideanSpace ℝ (Fin k)))
    (f_α : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (μ_ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (g_β : EuclideanSpace ℝ (Fin k) → ℝ → EuclideanSpace ℝ (Fin k))
    {ξ : Fin T → ℝ} (hξ : ∀ s, ξ s ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ddpmAutoencoderObjective P_A P_β f_α μ_ω g_β ξ :=
  ddpmAutoencoderObjective_def _ _ _ _ _ _ ▸ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (ddpmKappa_pos hξ t).le)
        (sq_nonneg _))
end DDPM
end Papers.arxiv_2506_09721
