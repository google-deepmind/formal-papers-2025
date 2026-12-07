module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysis Kalogerias, "Data-Driven Two-Stage IRS-Aided Sumrate Maximization with Inexact
   Precoding", arXiv:2509.16776 (v1), https://arxiv.org/abs/2509.16776v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Core Definitions for Two-Stage IRS-Aided Sumrate Maximization (iZoSGA)

Core system model, weighted sumrate utility, two-stage stochastic program, Gaussian-smoothed
zeroth-order gradient approximations, inexact precoding oracles, Łojasiewicz suboptimality
conditions, regularity assumptions, and the iZoSGA iteration for
`arXiv:2509.16776v1`.

## Main declarations

- `PrecoderSpace`, `receiverVec`, `feasiblePrecoders`: MISO downlink precoder/channel Euclidean
  space $\mathbb{C}^{K \times M}$ and Frobenius-norm power-constrained precoder set $\mathcal{W}$.
- `sinr`, `weightedSumrate`: per-receiver signal-to-interference-plus-noise ratio and weighted
  sumrate utility $F(\mathbf{W}, \mathbf{H})$.
- `secondStageVal`, `secondStageArgmax`, `firstStageObj`, `compositeObj`, `moreauObj`: second-stage
  value function, optimal precoder set, expected first-stage objective $f$, composite objective
  $\phi = -f + \delta_\Theta$, and Moreau envelope $\phi^{1/\lambda}$.
- `channelTwoPointDiff`, `zoSampleGrad`, `zoCompoundGrad`: two-point Gaussian-smoothed sample and
  expected zeroth-order compositional gradients.
- `IsInexactOracle`, `HasSuboptimalityBound`, `HasLojasiewiczProperty`, `HasLojasiewiczPropertyOn`:
  inexact precoding oracle criterion, objective suboptimality condition, and global/on-`Theta`
  Łojasiewicz error bounds.
- `HasChannelRegularity`, `SatisfiesAssumptionA`: $C^2$/Lipschitz channel regularity and full
  Assumption A coupling `HasLojasiewiczPropertyOn` with uniform bounds on $(C_H, B_H, L_H,
  L_{\nabla H})$.
- `izosgaStep`, `izosgaIterate`: projected zeroth-order stochastic quasi-gradient ascent step and
  trajectory.

## Source correspondence

- `izosga_icassp.tex` (`sec:prob_formulation`, `eq:2`, `eqn: two-stage problem`,
  `eqn: second-stage problem`, `eqn: ZO gradient of the compositional function`): problem
  formulation and zeroth-order gradients.
- `izosga_icassp.tex` (`definition: oracle assumption`, `eqn: solution distance error`):
  `IsInexactOracle`.
- `izosga_icassp.tex` (`Algorithm: iZoSGA-WMMSE`,
  `eqn: ZO gradient sample of the compositional function`): `zoSampleGrad`, `izosgaStep`,
  `izosgaIterate`.
- `izosga_icassp.tex` (`eqn: Lojasiewicz`, `eqn: natural error criterion`,
  `assumption: two-stage problem`): `HasLojasiewiczProperty`, `HasSuboptimalityBound`,
  `HasChannelRegularity`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_16776

/-! ### MISO Downlink System Model and Weighted Sumrate Utility -/

/-- Complex Euclidean space $\mathbb{C}^{K \times M}$ carrying stacked multi-user MISO precoders
$\mathbf{W} = \mathrm{vec}([\mathbf{w}_1 \dots \mathbf{w}_K])$ and stacked effective channels
$\mathbf{H} = \mathrm{vec}([\mathbf{h}_1 \dots \mathbf{h}_K])$ equipped with the Frobenius
inner product. -/
abbrev PrecoderSpace (M K : ℕ) : Type :=
  EuclideanSpace ℂ (Fin K × Fin M)

/-- Extract the $k$-th receiver's vector $\mathbf{v}_k \in \mathbb{C}^M$ from a stacked vector
$\mathbf{V} \in \mathbb{C}^{K \times M}$. -/
@[expose]
noncomputable def receiverVec {M K : ℕ} (V : PrecoderSpace M K) (k : Fin K) :
    EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (fun m : Fin M ↦ V (k, m))

/-- Defining coordinate formula for `receiverVec`. -/
@[simp, grind =]
theorem receiverVec_apply {M K : ℕ} (V : PrecoderSpace M K) (k : Fin K) (m : Fin M) :
    receiverVec V k m = V (k, m) := rfl

/-- Power-constrained feasible precoder set
$\mathcal{W} = \{\mathbf{W} \in \mathbb{C}^{K \times M} : \|\mathbf{W}\|_F^2 \le P\}$. -/
@[expose]
def feasiblePrecoders (M K : ℕ) (P : ℝ) : Set (PrecoderSpace M K) :=
  {W | ‖W‖ ^ 2 ≤ P}

/-- Membership characterization of `feasiblePrecoders`. -/
@[simp, grind =]
theorem mem_feasiblePrecoders_iff {M K : ℕ} {P : ℝ} {W : PrecoderSpace M K} :
    W ∈ feasiblePrecoders M K P ↔ ‖W‖ ^ 2 ≤ P := Iff.rfl

/-- Signal-to-interference-plus-noise ratio $\mathrm{SINR}_k(\mathbf{W}, \mathbf{H})$ for receiver
$k$ with noise variance $\sigma_k^2$. -/
@[expose]
noncomputable def sinr {M K : ℕ} (sigmaSq : Fin K → ℝ) (k : Fin K)
    (W H : PrecoderSpace M K) : ℝ :=
  ‖inner ℂ (receiverVec H k) (receiverVec W k)‖ ^ 2 /
    ((∑ j ∈ Finset.univ.erase k, ‖inner ℂ (receiverVec H k) (receiverVec W j)‖ ^ 2) + sigmaSq k)

/-- Defining formula for `sinr`. -/
theorem sinr_def {M K : ℕ} (sigmaSq : Fin K → ℝ) (k : Fin K)
    (W H : PrecoderSpace M K) :
    sinr sigmaSq k W H =
      ‖inner ℂ (receiverVec H k) (receiverVec W k)‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k, ‖inner ℂ (receiverVec H k) (receiverVec W j)‖ ^ 2) +
          sigmaSq k) :=
  rfl

/-- Weighted sumrate utility
$F(\mathbf{W}, \mathbf{H}) =
\sum_{k=1}^K \alpha_k \log_2(1 + \mathrm{SINR}_k(\mathbf{W}, \mathbf{H}))$. -/
@[expose]
noncomputable def weightedSumrate {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (W H : PrecoderSpace M K) : ℝ :=
  ∑ k : Fin K, alpha k * (Real.log (1 + sinr sigmaSq k W H) / Real.log 2)

/-- Defining formula for `weightedSumrate`. -/
theorem weightedSumrate_def {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (W H : PrecoderSpace M K) :
    weightedSumrate alpha sigmaSq W H =
      ∑ k : Fin K, alpha k * (Real.log (1 + sinr sigmaSq k W H) / Real.log 2) :=
  rfl

/-! ### Two-Stage Stochastic Objective and Moreau Envelope -/

/-- Optimal value $\max_{\mathbf{W} \in \mathcal{W}} F(\mathbf{W}, \mathbf{H})$ of the
deterministic second-stage precoding problem. -/
@[expose]
noncomputable def secondStageVal {M K : ℕ} (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : PrecoderSpace M K) : ℝ :=
  sSup ((fun W ↦ weightedSumrate alpha sigmaSq W H) '' feasiblePrecoders M K P)

/-- Defining formula for `secondStageVal`. -/
theorem secondStageVal_def {M K : ℕ} (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : PrecoderSpace M K) :
    secondStageVal alpha sigmaSq P H =
      sSup ((fun W ↦ weightedSumrate alpha sigmaSq W H) '' feasiblePrecoders M K P) :=
  rfl

/-- Optimal precoder set $\arg\max_{\mathbf{W} \in \mathcal{W}} F(\mathbf{W}, \mathbf{H})$ for the
second-stage precoding problem. -/
@[expose]
def secondStageArgmax {M K : ℕ} (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : PrecoderSpace M K) : Set (PrecoderSpace M K) :=
  {W ∈ feasiblePrecoders M K P | IsMaxOn (fun W' ↦ weightedSumrate alpha sigmaSq W' H)
    (feasiblePrecoders M K P) W}

/-- Membership characterization of `secondStageArgmax`. -/
@[simp, grind =]
theorem mem_secondStageArgmax_iff {M K : ℕ} {alpha sigmaSq : Fin K → ℝ} {P : ℝ}
    {H W : PrecoderSpace M K} :
    W ∈ secondStageArgmax alpha sigmaSq P H ↔
      W ∈ feasiblePrecoders M K P ∧
        IsMaxOn (fun W' ↦ weightedSumrate alpha sigmaSq W' H) (feasiblePrecoders M K P) W :=
  Iff.rfl

/-- Expected first-stage objective
$f(\boldsymbol{\theta}) = \mathbb{E}[\max_{\mathbf{W} \in \mathcal{W}}
F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega))]$. -/
@[expose]
noncomputable def firstStageObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta : EuclideanSpace ℝ (Fin S)) : ℝ :=
  ∫ ω, secondStageVal alpha sigmaSq P (H theta ω)

/-- Defining formula for `firstStageObj`. -/
theorem firstStageObj_def {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta : EuclideanSpace ℝ (Fin S)) :
    firstStageObj alpha sigmaSq P H theta =
      ∫ ω, secondStageVal alpha sigmaSq P (H theta ω) :=
  rfl

/-- Composite nonsmooth minimization objective
$\phi(\boldsymbol{\theta}) = -f(\boldsymbol{\theta}) + \delta_\Theta(\boldsymbol{\theta})$
in extended reals. -/
@[expose]
noncomputable def compositeObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (theta : EuclideanSpace ℝ (Fin S)) : EReal :=
  ((-firstStageObj alpha sigmaSq P H theta : ℝ) : EReal) +
    VariationalAnalysis.charIndicator Theta theta

/-- Defining formula for `compositeObj`. -/
theorem compositeObj_def {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (theta : EuclideanSpace ℝ (Fin S)) :
    compositeObj alpha sigmaSq P H Theta theta =
      ((-firstStageObj alpha sigmaSq P H theta : ℝ) : EReal) +
        VariationalAnalysis.charIndicator Theta theta :=
  rfl

/-- Moreau envelope
$\phi^{1/\lambda}(\mathbf{u}) = \inf_{\boldsymbol{\theta}}
\{\phi(\boldsymbol{\theta}) + \frac{\lambda}{2}\|\mathbf{u} - \boldsymbol{\theta}\|^2\}$
of `compositeObj` with penalty $\lambda > 0$. -/
@[expose]
noncomputable def moreauObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin S)) : ℝ :=
  TauCeti.moreauEnvelope (compositeObj alpha sigmaSq P H Theta) (Real.toNNReal (1 / lam)) u

/-- Defining formula for `moreauObj`. -/
theorem moreauObj_def {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin S)) :
    moreauObj alpha sigmaSq P H Theta lam u =
      TauCeti.moreauEnvelope (compositeObj alpha sigmaSq P H Theta)
        (Real.toNNReal (1 / lam)) u :=
  rfl

/-! ### Gaussian-Smoothed Zeroth-Order Compositional Gradients -/

/-- Two-point finite-difference channel directional perturbation
$\delta \mathbf{H}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}) =
\frac{\mathbf{H}(\boldsymbol{\theta} + \mu \mathbf{U}, \omega) -
\mathbf{H}(\boldsymbol{\theta} - \mu \mathbf{U}, \omega)}{2\mu}$. -/
@[expose]
noncomputable def channelTwoPointDiff {M K S : ℕ} {Ω : Type*}
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (mu : ℝ) (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (U : EuclideanSpace ℝ (Fin S)) : PrecoderSpace M K :=
  (1 / (2 * mu)) • (H (theta + mu • U) omega - H (theta - mu • U) omega)

/-- Defining formula for `channelTwoPointDiff`. -/
theorem channelTwoPointDiff_def {M K S : ℕ} {Ω : Type*}
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (mu : ℝ) (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (U : EuclideanSpace ℝ (Fin S)) :
    channelTwoPointDiff H mu theta omega U =
      (1 / (2 * mu)) • (H (theta + mu • U) omega - H (theta - mu • U) omega) :=
  rfl

/-- Sample zeroth-order compositional gradient
$\mathbf{D}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}; \mathbf{W}) =
\big(D_{\mathbf{z}} F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega))
(\delta \mathbf{H}_\mu)\big) \mathbf{U}$,
representing the Wirtinger co-gradient sample estimator in real inner-product form. -/
@[expose]
noncomputable def zoSampleGrad {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (mu : ℝ) (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (U : EuclideanSpace ℝ (Fin S)) (W : PrecoderSpace M K) :
    EuclideanSpace ℝ (Fin S) :=
  (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
    (channelTwoPointDiff H mu theta omega U)) • U

/-- Defining formula for `zoSampleGrad`. -/
theorem zoSampleGrad_def {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (mu : ℝ) (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (U : EuclideanSpace ℝ (Fin S)) (W : PrecoderSpace M K) :
    zoSampleGrad alpha sigmaSq H mu theta omega U W =
      (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
        (channelTwoPointDiff H mu theta omega U)) • U :=
  rfl

/-- Expected compound channel zeroth-order gradient approximation
$\nabla_{\boldsymbol{\theta}}^\mu F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega)) =
\mathbb{E}_{\mathbf{U} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_S)}
[\mathbf{D}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}; \mathbf{W})]$. -/
@[expose]
noncomputable def zoCompoundGrad {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (mu : ℝ) (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (W : PrecoderSpace M K) : EuclideanSpace ℝ (Fin S) :=
  ∫ U, zoSampleGrad alpha sigmaSq H mu theta omega U W
    ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))

/-- Defining formula for `zoCompoundGrad`. -/
theorem zoCompoundGrad_def {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (mu : ℝ) (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (W : PrecoderSpace M K) :
    zoCompoundGrad alpha sigmaSq H mu theta omega W =
      ∫ U, zoSampleGrad alpha sigmaSq H mu theta omega U W
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) :=
  rfl

/-! ### Inexact Precoding Oracles, Łojasiewicz Bound, and Regularity Assumptions -/

/-- An *inexact precoding oracle* (Definition 1) returns a feasible precoder
$\widetilde{\mathbf{W}}(\boldsymbol{\theta}, \omega) \in \mathcal{W}$ whose distance to
$\arg\max_{\mathbf{W} \in \mathcal{W}} F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega))$
is bounded a.e. by a measurable error function $\varepsilon(\boldsymbol{\theta}, \omega)$. -/
@[expose]
def IsInexactOracle {M K S : ℕ} {Ω : Type*} [MeasurableSpace Ω] (volume : Measure Ω)
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (eps : EuclideanSpace ℝ (Fin S) → Ω → ℝ) : Prop :=
  Measurable (Function.uncurry eps) ∧
  (∀ theta ∈ Theta, ∀ᵐ omega ∂volume,
    Wtilde theta omega ∈ feasiblePrecoders M K P ∧
      0 ≤ eps theta omega ∧
      Metric.infDist (Wtilde theta omega)
        (secondStageArgmax alpha sigmaSq P (H theta omega)) ≤ eps theta omega)

/-- Natural objective suboptimality criterion
$\max_{\mathbf{W} \in \mathcal{W}} F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega)) -
F(\widetilde{\mathbf{W}}(\boldsymbol{\theta}, \omega), \mathbf{H}(\boldsymbol{\theta}, \omega))
\le \widetilde{\varepsilon}(\boldsymbol{\theta}, \omega)$. -/
@[expose]
def HasSuboptimalityBound {M K S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (volume : Measure Ω)
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (epsTilde : EuclideanSpace ℝ (Fin S) → Ω → ℝ) : Prop :=
  ∀ theta ∈ Theta, ∀ᵐ omega ∂volume,
    Wtilde theta omega ∈ feasiblePrecoders M K P ∧
      0 ≤ epsTilde theta omega ∧
      secondStageVal alpha sigmaSq P (H theta omega) -
        weightedSumrate alpha sigmaSq (Wtilde theta omega) (H theta omega) ≤
          epsTilde theta omega

/-- Łojasiewicz error inequality for the second-stage weighted sumrate problem over all channels
with uniform exponent $\xi > 0$ and channel-dependent factor $C(\mathbf{H})$. -/
@[expose]
def HasLojasiewiczProperty {M K : ℕ} (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (C : PrecoderSpace M K → ℝ) (xi : ℝ) : Prop :=
  0 < xi ∧
  ∀ (H W : PrecoderSpace M K), W ∈ feasiblePrecoders M K P →
    0 ≤ C H ∧
    Metric.infDist W (secondStageArgmax alpha sigmaSq P H) ≤
      C H * (secondStageVal alpha sigmaSq P H - weightedSumrate alpha sigmaSq W H) ^ xi

/-- Łojasiewicz error inequality (eq. (4) of `arXiv:2509.16776v1`) restricted to realized channels
$\mathbf{H}(\boldsymbol{\theta}, \omega)$ for $\boldsymbol{\theta} \in \Theta$ and a.e.
$\omega \in \Omega$, with uniform exponent $\xi > 0$ and factor $C(\mathbf{H})$. -/
@[expose]
def HasLojasiewiczPropertyOn {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (C : PrecoderSpace M K → ℝ) (xi : ℝ) : Prop :=
  0 < xi ∧
  ∀ theta ∈ Theta, ∀ᵐ omega,
    0 ≤ C (H theta omega) ∧
    ∀ W ∈ feasiblePrecoders M K P,
      Metric.infDist W (secondStageArgmax alpha sigmaSq P (H theta omega)) ≤
        C (H theta omega) *
          (secondStageVal alpha sigmaSq P (H theta omega) -
            weightedSumrate alpha sigmaSq W (H theta omega)) ^ xi

/-- Channel regularity assumptions (second bullet of Assumption A plus uniform bound on $C$) on
$\mathbf{H}(\cdot, \omega)$ with uniform constants $(C_H, B_H, L_H, L_{\nabla H})$. -/
@[expose]
def HasChannelRegularity {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (C : PrecoderSpace M K → ℝ)
    (CH BH LH LgradH : ℝ) : Prop :=
  0 < CH ∧ 0 < BH ∧ 0 < LH ∧ 0 < LgradH ∧
  (∀ theta ∈ Theta, ∀ᵐ omega, C (H theta omega) ≤ CH) ∧
  (∀ theta, Measurable (H theta)) ∧
  (∀ᵐ omega,
    ContDiff ℝ 2 (fun theta ↦ H theta omega) ∧
    (∀ theta, ‖H theta omega‖ ≤ BH) ∧
    LipschitzWith (Real.toNNReal LH) (fun theta ↦ H theta omega) ∧
    (∀ theta₁ theta₂,
      ‖fderiv ℝ (fun theta ↦ H theta omega) theta₁ -
        fderiv ℝ (fun theta ↦ H theta omega) theta₂‖ ≤ LgradH * ‖theta₁ - theta₂‖))

/-- Full **Assumption A** (`assumption: two-stage problem`): couples the Łojasiewicz inequality
(eq. (4), `HasLojasiewiczPropertyOn`) with the uniform bound $C(\mathbf{H}(\boldsymbol{\theta},
\omega)) \le C_H$ and the $C^2$/uniformly bounded/Lipschitz/Lipschitz-smooth channel regularity
conditions (`HasChannelRegularity`). -/
@[expose]
def SatisfiesAssumptionA {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (C : PrecoderSpace M K → ℝ)
    (xi CH BH LH LgradH : ℝ) : Prop :=
  HasLojasiewiczPropertyOn alpha sigmaSq P H Theta C xi ∧
  HasChannelRegularity H Theta C CH BH LH LgradH

/-- Global Łojasiewicz property implies `HasLojasiewiczPropertyOn` for every channel family. -/
theorem HasLojasiewiczProperty.on {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P : ℝ} {C : PrecoderSpace M K → ℝ} {xi : ℝ}
    (hloj : HasLojasiewiczProperty alpha sigmaSq P C xi)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S))) (hP : 0 ≤ P) :
    HasLojasiewiczPropertyOn alpha sigmaSq P H Theta C xi := by
  refine ⟨hloj.1, fun theta _ ↦ Filter.Eventually.of_forall fun omega ↦ ?_⟩
  refine ⟨(hloj.2 (H theta omega) 0 (by simp [hP])).1, fun W hW ↦ (hloj.2 (H theta omega) W hW).2⟩

/-! ### Algorithm 1: iZoSGA Iteration -/

/-- Single projected zeroth-order stochastic quasi-gradient ascent step
$\boldsymbol{\theta}_{t+1} = \mathrm{proj}_\Theta(\boldsymbol{\theta}_t +
\eta \mathbf{D}_\mu(\boldsymbol{\theta}_t, \omega_t, \mathbf{U}_t;
\widetilde{\mathbf{W}}_t(\boldsymbol{\theta}_t, \omega_t)))$. -/
@[expose]
noncomputable def izosgaStep {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (U : EuclideanSpace ℝ (Fin S)) : EuclideanSpace ℝ (Fin S) :=
  Optimization.metricProj Theta
    (theta + eta • zoSampleGrad alpha sigmaSq H mu theta omega U (Wtilde theta omega))

/-- Defining formula for `izosgaStep`. -/
theorem izosgaStep_def {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (U : EuclideanSpace ℝ (Fin S)) :
    izosgaStep alpha sigmaSq H Theta eta mu Wtilde theta omega U =
      Optimization.metricProj Theta
        (theta + eta • zoSampleGrad alpha sigmaSq H mu theta omega U (Wtilde theta omega)) :=
  rfl

/-- Sequence of iterates $\{\boldsymbol{\theta}_t\}_{t \ge 0}$ generated by Algorithm 1
(`iZoSGA-WMMSE`) from initial point $\boldsymbol{\theta}_0$, sample sequence
$(\omega_t, \mathbf{U}_t)_{t \ge 0}$, and time-indexed inexact precoding oracles
$\{\widetilde{\mathbf{W}}_t\}_{t \ge 0}$. -/
@[expose]
noncomputable def izosgaIterate {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta0 : EuclideanSpace ℝ (Fin S))
    (omegaSeq : ℕ → Ω) (uSeq : ℕ → EuclideanSpace ℝ (Fin S)) :
    ℕ → EuclideanSpace ℝ (Fin S)
  | 0 => theta0
  | t + 1 =>
    izosgaStep alpha sigmaSq H Theta eta mu (Wtilde t)
      (izosgaIterate alpha sigmaSq H Theta eta mu Wtilde theta0 omegaSeq uSeq t)
      (omegaSeq t) (uSeq t)

/-- Base case $\boldsymbol{\theta}_0$ of `izosgaIterate`. -/
@[simp, grind =]
theorem izosgaIterate_zero {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta0 : EuclideanSpace ℝ (Fin S))
    (omegaSeq : ℕ → Ω) (uSeq : ℕ → EuclideanSpace ℝ (Fin S)) :
    izosgaIterate alpha sigmaSq H Theta eta mu Wtilde theta0 omegaSeq uSeq 0 = theta0 :=
  rfl

/-- Recursive step $\boldsymbol{\theta}_{t+1}$ of `izosgaIterate`. -/
@[simp, grind =]
theorem izosgaIterate_succ {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta0 : EuclideanSpace ℝ (Fin S))
    (omegaSeq : ℕ → Ω) (uSeq : ℕ → EuclideanSpace ℝ (Fin S)) (t : ℕ) :
    izosgaIterate alpha sigmaSq H Theta eta mu Wtilde theta0 omegaSeq uSeq (t + 1) =
      izosgaStep alpha sigmaSq H Theta eta mu (Wtilde t)
        (izosgaIterate alpha sigmaSq H Theta eta mu Wtilde theta0 omegaSeq uSeq t)
        (omegaSeq t) (uSeq t) :=
  rfl

end Papers.arxiv_2509_16776
