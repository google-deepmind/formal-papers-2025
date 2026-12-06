module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.arxiv_2510_03360.ChannelFlow
public import Papers.arxiv_2510_03360.NeuralOperators
public import Papers.arxiv_2510_03360.PolicyOperatorRegularity
public import Papers.arxiv_2510_03360.PolicyGradientTheorem

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PINO-PC Training Loop, Observer Losses, and Full-Channel Policy Gradient Instantiation

This module formalizes the wall-torus Haar measure and Fourier basis, Algorithm 1 of
Physics-informed Neural-operator Predictive Control (PINO-PC), the
combined observer objective $L_{\mathrm{data}} + L_{\mathrm{pde}}$, the frozen-observer policy
update invariant, and the end-to-end instantiation (together with a non-degenerate full-channel
joint witness) of the function-space Deterministic Policy Gradient Theorem from Z. Zhao et al.,
*Physics-informed Neural-operator Predictive Control for Drag Reduction in Turbulent Flows*,
`arXiv:2510.03360v1`, under standard Lean axioms.

## Main Declarations

* `Papers.arxiv_2510_03360.wallHaarMeasure`, `Papers.arxiv_2510_03360.wallFourierModes`,
  `Papers.arxiv_2510_03360.paramSinPolicyOperator_zero`, and
  `Papers.arxiv_2510_03360.paramSinPolicyFixedEncOperator_zero`.
* `Papers.arxiv_2510_03360.ReplayObservation`, `Papers.arxiv_2510_03360.ObserverWeights`,
  `Papers.arxiv_2510_03360.evalObserver`, `Papers.arxiv_2510_03360.PinoPcIterate`, and
  `Papers.arxiv_2510_03360.initPinoPcIterate`.
* `Papers.arxiv_2510_03360.rolloutStep`, `Papers.arxiv_2510_03360.rolloutEpisode`,
  `Papers.arxiv_2510_03360.observerCombinedLoss`,
  `Papers.arxiv_2510_03360.episodeStepPolicyLoss_const_in_time`,
  `Papers.arxiv_2510_03360.observerUpdateStep`, `Papers.arxiv_2510_03360.policyUpdateStep`,
  `Papers.arxiv_2510_03360.epochUpdate`, and `Papers.arxiv_2510_03360.runEpisode`.
* `Papers.arxiv_2510_03360.pinoPc_policyOperator_deterministic_policy_gradient`,
  `Papers.arxiv_2510_03360.pinoPc_fixedEncoder_deterministic_policy_gradient`, and
  `Papers.arxiv_2510_03360.exists_pinoPc_deterministic_policy_gradient_fullChannel_witness`.

## Source Correspondence

* Specification file: `texts/3_method.tex` (`arXiv:2510.03360v1`).
* Training algorithm (Algorithm 1, `texts/3_method.tex:101–119`): `ReplayObservation`,
  `ObserverWeights`,
  `PinoPcIterate`, `initPinoPcIterate`, `rolloutStep`, `rolloutEpisode`, `observerCombinedLoss`,
  `observerUpdateStep`, `policyUpdateStep`, `epochUpdate`, `runEpisode`.
* End-to-end DPG theorem on `paramSinPolicyOperator`:
  `pinoPc_policyOperator_deterministic_policy_gradient`,
  `pinoPc_fixedEncoder_deterministic_policy_gradient`, and
  `exists_pinoPc_deterministic_policy_gradient_fullChannel_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03360

open MeasureTheory Filter
open scoped Topology ENNReal Gradient

/-! ### 1. Wall Torus Haar Measure, Fourier Basis, and Zero-Weight Policy Vanishing -/

/-- Normalized product Haar probability measure on the 2D wall torus `WallTorus Lx Lz`. -/
def wallHaarMeasure (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)] :
    Measure (WallTorus Lx Lz) :=
  (AddCircle.haarAddCircle : Measure (AddCircle Lx)).prod
    (AddCircle.haarAddCircle : Measure (AddCircle Lz))

theorem wallHaarMeasure_def (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)] :
    wallHaarMeasure Lx Lz =
      (AddCircle.haarAddCircle : Measure (AddCircle Lx)).prod
        (AddCircle.haarAddCircle : Measure (AddCircle Lz)) := by rfl

@[simp, grind =]
theorem wallHaarMeasure_apply (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)]
    (s : Set (WallTorus Lx Lz)) :
    wallHaarMeasure Lx Lz s =
      ((AddCircle.haarAddCircle : Measure (AddCircle Lx)).prod
        (AddCircle.haarAddCircle : Measure (AddCircle Lz))) s := by rfl

instance isProbabilityMeasure_wallHaarMeasure (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)] :
    IsProbabilityMeasure (wallHaarMeasure Lx Lz) := by
  rw [wallHaarMeasure_def]
  infer_instance

/-- The total measure of `WallTorus Lx Lz` under `wallHaarMeasure` is nonzero. -/
theorem wallHaarMeasure_univ_ne_zero (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)] :
    wallHaarMeasure Lx Lz Set.univ ≠ 0 := by
  simp [IsProbabilityMeasure.measure_univ]

/-- Canonical 4-mode real Fourier basis on `WallTorus Lx Lz` using `wallFourierCos` and
`wallFourierSin` at wavevectors `(0, 0)`, `(1, 0)`, and `(0, 1)`. -/
def wallFourierModes (Lx Lz : ℝ) : Fin 4 → C(WallTorus Lx Lz, ℝ) :=
  ![wallFourierCos Lx Lz 0 0, wallFourierCos Lx Lz 1 0,
    wallFourierSin Lx Lz 1 0, wallFourierCos Lx Lz 0 1]

theorem wallFourierModes_def :
    wallFourierModes = fun Lx Lz ↦
      ![wallFourierCos Lx Lz 0 0, wallFourierCos Lx Lz 1 0,
        wallFourierSin Lx Lz 1 0, wallFourierCos Lx Lz 0 1] := by rfl

@[simp, grind =]
theorem wallFourierModes_apply (Lx Lz : ℝ) (i : Fin 4) :
    wallFourierModes Lx Lz i =
      ![wallFourierCos Lx Lz 0 0, wallFourierCos Lx Lz 1 0,
        wallFourierSin Lx Lz 1 0, wallFourierCos Lx Lz 0 1] i := by rfl

/-- At zero trainable policy weights `θ = 0`, `paramSinPolicyOperator` vanishes identically for
every boundary pressure field `pw`. -/
theorem paramSinPolicyOperator_zero {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M L d d_m : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (Re : ℝ) (pw : C(Γ, ℝ)) :
    paramSinPolicyOperator (L := L) (d := d) (d_m := d_m) μΓ modes Re 0 pw = 0 := by
  let θ₀ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m) := 0
  have hdec : ∀ hid : C(Γ, Fin d_m → ℝ), fnoLayer μΓ modes id continuous_id
      (policyDecoderLayer θ₀).localWeight (policyDecoderLayer θ₀).spectralWeight
      (policyDecoderLayer θ₀).bias hid = 0 := by
    intro hid; ext x i
    rw [fnoLayer_apply, fnoPreActivation_apply]
    simp [θ₀, policyDecoderLayer_apply, Matrix.mulVec, dotProduct]
  change paramSinPolicyOperator μΓ modes Re θ₀ pw = 0
  ext s
  rw [paramSinPolicyOperator_apply, policyOperator_apply, zeroMeanSub_apply,
    projScalarChannel_apply, hdec]
  simp [wallMean_apply]

/-- At zero tail weights `η = 0`, `paramSinPolicyFixedEncOperator` vanishes identically for every
encoder `enc` and boundary pressure field `pw`. -/
theorem paramSinPolicyFixedEncOperator_zero {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M L d d_m : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (pw : C(Γ, ℝ)) :
    paramSinPolicyFixedEncOperator (L := L) (d := d) (d_m := d_m) μΓ modes enc Re 0 pw = 0 := by
  let η₀ : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m) := 0
  have hdec : ∀ hid : C(Γ, Fin d_m → ℝ), fnoLayer μΓ modes id continuous_id
      (Matrix.of fun (_ : Fin 1) j ↦ η₀ (Sum.inr (Sum.inr (Sum.inl j))))
      (fun m n ↦ Matrix.of fun (_ : Fin 1) j ↦
        η₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))))
      (fun (_ : Fin 1) ↦ η₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) hid = 0 := by
    intro hid; ext x i; rw [fnoLayer_apply, fnoPreActivation_apply]
    simp [η₀, Matrix.mulVec, dotProduct]
  change paramSinPolicyFixedEncOperator μΓ modes enc Re η₀ pw = 0
  rw [paramSinPolicyFixedEncOperator_apply]
  change policyOperator μΓ modes Real.sin Real.continuous_sin enc
      (List.ofFn (policyMfnStepOfTail η₀))
      (Matrix.of fun i j ↦ η₀ (Sum.inr (Sum.inl (Sum.inl (i, j)))))
      (fun i ↦ η₀ (Sum.inr (Sum.inl (Sum.inr i)))) id continuous_id
      ⟨Matrix.of fun _ j ↦ η₀ (Sum.inr (Sum.inr (Sum.inl j))),
        fun m n ↦ Matrix.of fun _ j ↦
          η₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))),
        fun _ ↦ η₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))⟩ Re pw = 0
  ext s
  rw [policyOperator_apply, zeroMeanSub_apply, projScalarChannel_apply, hdec]
  simp [wallMean_apply]

/-! ### 2. PINO-PC Training Loop (Algorithm 1), Replay Memory, and Loss Invariants -/

/-- Replay-buffer transition tuple `(p_w, u, -dP/dx_1)` collected during simulation rollout
(Algorithm 1, Line 4 & Line 9). -/
@[ext]
structure ReplayObservation (Lx δ Lz : ℝ) where
  /-- Boundary wall pressure $p_w$ on `WallTorus Lx Lz`. -/
  wallPressure : C(WallTorus Lx Lz, ℝ)
  /-- Full-domain interior velocity field $\boldsymbol{u}$ on `ChannelDomain Lx δ Lz`. -/
  velocity : C(ChannelDomain Lx δ Lz, Vec3)
  /-- Mean driving pressure drop $-\mathrm{d}P/\mathrm{d}x_1$. -/
  meanPressureDrop : ℝ

/-- Trainable parameters of the 3D FNO observer model $M_O$. -/
@[ext]
structure ObserverWeights (M2 M3 d0 d1 np : ℕ) where
  /-- 2D boundary FNO encoder layer mapping scalar wall actuation to `d0` channels. -/
  enc2D : FourierLayer M2 1 d0
  /-- Hidden multiplicative-filter layers conditioning on the Reynolds number. -/
  steps : List (MfnStep d0)
  /-- Output MFN linear projection $W^{(L)} \in \mathbb{R}^{d_1 \times d_0}$. -/
  mfnWeight : Matrix (Fin d1) (Fin d0) ℝ
  /-- Output MFN bias $b^{(L)} \in \mathbb{R}^{d_1}$. -/
  mfnBias : Fin d1 → ℝ
  /-- Three 3D FNO decoder heads predicting $(u, v, w)$ from the inflated feature field. -/
  heads3D : Fin 3 → FourierLayer M3 (d1 + np) 1

instance (M2 M3 d0 d1 np : ℕ) : Zero (ObserverWeights M2 M3 d0 d1 np) where
  zero :=
    { enc2D := ⟨0, 0, 0⟩, steps := [], mfnWeight := 0, mfnBias := 0,
      heads3D := fun _ ↦ ⟨0, 0, 0⟩ }

/-- Evaluation of the observer $M_O$ at bundled parameter struct `w : ObserverWeights`. -/
def evalObserver {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (w : ObserverWeights M2 M3 d0 d1 np) (Re : ℝ) (φ : C(WallTorus Lx Lz, ℝ)) :
    C(ChannelDomain Lx δ Lz, Vec3) :=
  observerOperator μΓ modes2D μΩ modes3D σ_enc hσ_enc w.enc2D w.steps w.mfnWeight w.mfnBias
    σ_dec hσ_dec w.heads3D Re φ

theorem evalObserver_def {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ} :
    evalObserver (Lx := Lx) (δ := δ) (Lz := Lz) (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1)
      (np := np) = fun μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ ↦
        observerOperator μΓ modes2D μΩ modes3D σ_enc hσ_enc w.enc2D w.steps w.mfnWeight
          w.mfnBias σ_dec hσ_dec w.heads3D Re φ := by rfl

@[simp, grind =]
theorem evalObserver_apply {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (w : ObserverWeights M2 M3 d0 d1 np) (Re : ℝ) (φ : C(WallTorus Lx Lz, ℝ)) :
    evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ =
      observerOperator μΓ modes2D μΩ modes3D σ_enc hσ_enc w.enc2D w.steps w.mfnWeight
        w.mfnBias σ_dec hσ_dec w.heads3D Re φ := by rfl

/-- Mutable training iterate of Algorithm 1 holding all policy weights (FNO encoder, `L`-step MFN,
and FNO decoder), observer weights, and the replay memory buffer. -/
@[ext]
structure PinoPcIterate (Lx δ Lz : ℝ) (M L d d_m M2 M3 d0 d1 np : ℕ) where
  /-- Policy parameters $\theta \in \mathbb{R}^{|\mathrm{PolicyWeightIndex}|}$. -/
  policyWeights : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)
  /-- Observer parameters $w$. -/
  observerWeights : ObserverWeights M2 M3 d0 d1 np
  /-- Replay memory buffer of `(p_w, u, -dP/dx_1)` tuples. -/
  replayBuffer : List (ReplayObservation Lx δ Lz)

/-- Initialization step (Algorithm 1, Line 1): zero policy weights, zero observer weights, and
empty replay memory. -/
def initPinoPcIterate (Lx δ Lz : ℝ) (M L d d_m M2 M3 d0 d1 np : ℕ) :
    PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np where
  policyWeights := 0
  observerWeights := 0
  replayBuffer := []

theorem initPinoPcIterate_def (Lx δ Lz : ℝ) (M L d d_m M2 M3 d0 d1 np : ℕ) :
    initPinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np = ⟨0, 0, []⟩ := by rfl

@[simp, grind =]
theorem initPinoPcIterate_apply (Lx δ Lz : ℝ) (M L d d_m M2 M3 d0 d1 np : ℕ) :
    initPinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np = ⟨0, 0, []⟩ := by rfl

/-- Single rollout timestep (Algorithm 1, Lines 4–6): records `(p_w, u, -dP/dx_1)` into the
replay buffer, computes the zero-mean control $\phi = M_p(p_w)$, and advances the solver. -/
def rolloutStep {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np × S × C(WallTorus Lx Lz, ℝ) :=
  let entry := obs s
  let φ := paramSinPolicyOperator μΓ modes Re st.policyWeights entry.wallPressure
  ({ st with replayBuffer := st.replayBuffer ++ [entry] }, envStep s φ, φ)

theorem rolloutStep_def {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*} :
    rolloutStep (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (L := L) (d := d) (d_m := d_m)
      (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1) (np := np) (S := S) =
      fun μΓ modes Re obs envStep st s ↦
        let entry := obs s
        let φ := paramSinPolicyOperator μΓ modes Re st.policyWeights entry.wallPressure
        ({ st with replayBuffer := st.replayBuffer ++ [entry] }, envStep s φ, φ) := by rfl

@[simp, grind =]
theorem rolloutStep_apply {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    rolloutStep μΓ modes Re obs envStep st s =
      ({ st with replayBuffer := st.replayBuffer ++ [obs s] },
        envStep s (paramSinPolicyOperator μΓ modes Re st.policyWeights (obs s).wallPressure),
        paramSinPolicyOperator μΓ modes Re st.policyWeights (obs s).wallPressure) := by rfl

/-- Multi-step episode rollout (Algorithm 1, Lines 3–7), returning the updated training iterate,
terminal solver state, and list of applied wall actuations. -/
def rolloutEpisode {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S) :
    ℕ → PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np → S →
      PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np × S × List (C(WallTorus Lx Lz, ℝ))
  | 0, st, s => (st, s, [])
  | n + 1, st, s =>
      let r1 := rolloutStep μΓ modes Re obs envStep st s
      let r2 := rolloutEpisode μΓ modes Re obs envStep n r1.1 r1.2.1
      (r2.1, r2.2.1, r1.2.2 :: r2.2.2)

theorem rolloutEpisode_def {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    rolloutEpisode μΓ modes Re obs envStep n st s =
      match n with
      | 0 => (st, s, [])
      | n + 1 =>
          let r1 := rolloutStep μΓ modes Re obs envStep st s
          let r2 := rolloutEpisode μΓ modes Re obs envStep n r1.1 r1.2.1
          (r2.1, r2.2.1, r1.2.2 :: r2.2.2) := by cases n <;> rfl

@[simp, grind =]
theorem rolloutEpisode_zero {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    rolloutEpisode μΓ modes Re obs envStep 0 st s = (st, s, []) := by rfl

@[simp, grind =]
theorem rolloutEpisode_succ {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    rolloutEpisode μΓ modes Re obs envStep (n + 1) st s =
      let r1 := rolloutStep μΓ modes Re obs envStep st s
      let r2 := rolloutEpisode μΓ modes Re obs envStep n r1.1 r1.2.1
      (r2.1, r2.2.1, r1.2.2 :: r2.2.2) := by rfl

/-- Appending `n` rollout observations increases the replay buffer length by `n`. -/
theorem rolloutEpisode_replayBuffer_length {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    {S : Type*} (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    (rolloutEpisode μΓ modes Re obs envStep n st s).1.replayBuffer.length =
      st.replayBuffer.length + n := by
  induction n generalizing st s with
  | zero => simp
  | succ n ih =>
    simp only [rolloutEpisode_succ, ih, rolloutStep_apply, List.length_append,
      List.length_singleton]
    ring

/-- The prior replay buffer is preserved as a prefix after any episode rollout. -/
theorem rolloutEpisode_replayBuffer_prefix {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    {S : Type*} (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    st.replayBuffer <+: (rolloutEpisode μΓ modes Re obs envStep n st s).1.replayBuffer := by
  induction n generalizing st s with
  | zero => simp
  | succ n ih =>
    simp only [rolloutEpisode_succ]
    have hih := ih (rolloutStep μΓ modes Re obs envStep st s).1
      (rolloutStep μΓ modes Re obs envStep st s).2.1
    rw [rolloutStep_apply] at hih
    exact List.IsPrefix.trans (List.prefix_append st.replayBuffer [obs s]) hih

/-- Policy weights remain unchanged throughout the data-collection rollout. -/
theorem rolloutEpisode_policyWeights_eq {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    (rolloutEpisode μΓ modes Re obs envStep n st s).1.policyWeights = st.policyWeights := by
  induction n generalizing st s with
  | zero => rfl
  | succ n ih => simp only [rolloutEpisode_succ, ih, rolloutStep_apply]

/-- Observer weights remain unchanged throughout the data-collection rollout. -/
theorem rolloutEpisode_observerWeights_eq {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    {S : Type*} (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    (rolloutEpisode μΓ modes Re obs envStep n st s).1.observerWeights =
      st.observerWeights := by
  induction n generalizing st s with
  | zero => rfl
  | succ n ih => simp only [rolloutEpisode_succ, ih, rolloutStep_apply]

/-- Every wall actuation predicted during `rolloutEpisode` satisfies zero net mass flux. -/
theorem rolloutEpisode_actuation_zeroMean {Lx δ Lz : ℝ} [Fact (0 < Lx)] [Fact (0 < Lz)]
    {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) [IsFiniteMeasure μΓ] (hμ : μΓ Set.univ ≠ 0)
    (modes : Fin M → C(WallTorus Lx Lz, ℝ)) (Re : ℝ)
    (obs : S → ReplayObservation Lx δ Lz) (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    ∀ φ ∈ (rolloutEpisode μΓ modes Re obs envStep n st s).2.2, ∫ p, φ p ∂μΓ = 0 := by
  induction n generalizing st s with
  | zero => simp
  | succ n ih =>
    intro φ hφ
    simp only [rolloutEpisode_succ, rolloutStep_apply, List.mem_cons] at hφ
    rcases hφ with rfl | hmem
    · exact integral_paramSinPolicyOperator_eq_zero hμ modes Re st.policyWeights _
    · exact ih _ _ φ hmem

/-- Starting from `initPinoPcIterate`, every wall actuation during the first rollout vanishes
identically (zero blowing/suction). -/
theorem initPinoPcIterate_rollout_actuation_eq_zero {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    {S : Type*} (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S) (n : ℕ) (s : S) :
    ∀ φ ∈ (rolloutEpisode μΓ modes Re obs envStep n
      (initPinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) s).2.2, φ = 0 := by
  have hgen : ∀ (m : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s₀ : S),
      st.policyWeights = 0 →
      ∀ φ ∈ (rolloutEpisode μΓ modes Re obs envStep m st s₀).2.2, φ = 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ φ hφ; simp at hφ
    | succ m ih =>
      intro st s₀ h0 φ hφ
      simp only [rolloutEpisode_succ, rolloutStep_apply, List.mem_cons] at hφ
      rcases hφ with rfl | hmem
      · rw [h0]; exact paramSinPolicyOperator_zero μΓ modes Re _
      · exact ih { st with replayBuffer := st.replayBuffer ++ [obs s₀] } _ h0 φ hmem
  exact hgen n _ s rfl

/-- Combined observer training objective $L_{\mathrm{data}} + L_{\mathrm{pde}}$ (Algorithm 1,
Line 10), summing componentwise RMS-normalized $L^2$ data losses over `Fin 3` and the integrated
Navier–Stokes PDE residual loss. -/
def observerCombinedLoss (μ : Measure Vec3) (dPdx1 Re_tau : ℝ)
    (u_gt u_pred u_rms du_dt : Vec3 → Vec3) (p : Vec3 → ℝ) : ℝ :=
  (∑ i : Fin 3, dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i)) +
    integratedPdeLoss μ dPdx1 Re_tau du_dt u_pred p

theorem observerCombinedLoss_def :
    observerCombinedLoss = fun μ dPdx1 Re_tau u_gt u_pred u_rms du_dt p ↦
      (∑ i : Fin 3, dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i)) +
        integratedPdeLoss μ dPdx1 Re_tau du_dt u_pred p := by rfl

@[simp, grind =]
theorem observerCombinedLoss_apply (μ : Measure Vec3) (dPdx1 Re_tau : ℝ)
    (u_gt u_pred u_rms du_dt : Vec3 → Vec3) (p : Vec3 → ℝ) :
    observerCombinedLoss μ dPdx1 Re_tau u_gt u_pred u_rms du_dt p =
      (∑ i : Fin 3, dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i)) +
        integratedPdeLoss μ dPdx1 Re_tau du_dt u_pred p := by rfl

/-- Nonnegativity of `observerCombinedLoss`. -/
theorem observerCombinedLoss_nonneg (μ : Measure Vec3) (dPdx1 Re_tau : ℝ)
    (u_gt u_pred u_rms du_dt : Vec3 → Vec3) (p : Vec3 → ℝ) :
    0 ≤ observerCombinedLoss μ dPdx1 Re_tau u_gt u_pred u_rms du_dt p :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ dataLoss_nonneg _ _ _ _)
    (integratedPdeLoss_nonneg _ _ _ _ _ _)

/-- Under integrability and $\mu$-a.e. positive normalization `u_rms`, `observerCombinedLoss`
vanishes iff `u_pred =ᵐ[μ] u_gt` and the Navier–Stokes residual vanishes $\mu$-a.e. -/
theorem observerCombinedLoss_eq_zero_iff {μ : Measure Vec3} {dPdx1 Re_tau : ℝ}
    {u_gt u_pred u_rms du_dt : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hdata_int : ∀ i : Fin 3, Integrable (fun x ↦ ((u_gt x i - u_pred x i) / u_rms x i) ^ 2) μ)
    (hrms : ∀ᵐ x ∂μ, ∀ i : Fin 3, 0 < u_rms x i)
    (hpde_int : Integrable (pointwisePdeLoss dPdx1 Re_tau du_dt u_pred p) μ) :
    observerCombinedLoss μ dPdx1 Re_tau u_gt u_pred u_rms du_dt p = 0 ↔
      u_pred =ᵐ[μ] u_gt ∧ ∀ᵐ x ∂μ, du_dt x = pdeResidualR dPdx1 Re_tau u_pred p x := by
  rw [observerCombinedLoss_apply,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dataLoss_nonneg _ _ _ _)
      (integratedPdeLoss_nonneg _ _ _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dataLoss_nonneg _ _ _ _]
  have h1 : (∀ i ∈ (Finset.univ : Finset (Fin 3)),
      dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i) = 0) ↔
      u_pred =ᵐ[μ] u_gt := by
    have hcomp : ∀ i : Fin 3,
        dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i) = 0 ↔
          (fun x ↦ u_pred x i) =ᵐ[μ] (fun x ↦ u_gt x i) := fun i ↦
      dataLoss_eq_zero_iff_ae_eq (hdata_int i) (by filter_upwards [hrms] with x hx using hx i)
    simp only [Finset.mem_univ, forall_true_left, hcomp]
    refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
    · filter_upwards [ae_all_iff.2 h] with x hx; ext i; exact hx i
    · filter_upwards [h] with x hx; exact congrArg (fun v : Vec3 ↦ v i) hx
  have h2 : integratedPdeLoss μ dPdx1 Re_tau du_dt u_pred p = 0 ↔
      ∀ᵐ x ∂μ, du_dt x = pdeResidualR dPdx1 Re_tau u_pred p x := by
    rw [integratedPdeLoss_apply, integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (pointwisePdeLoss_nonneg dPdx1 Re_tau du_dt u_pred p)) hpde_int]
    exact ⟨fun h ↦ h.mono fun _ hx ↦ pointwisePdeLoss_eq_zero_iff.mp hx,
      fun h ↦ h.mono fun _ hx ↦ pointwisePdeLoss_eq_zero_iff.mpr hx⟩
  exact and_congr h1 h2

/-- Any exact solution of `IsDrivenChannelNavierStokesOn 1 Re_tau⁻¹ dPdx1 I Ω u p` achieves
zero combined observer loss when `u_pred = u (t, ·)` and `u_gt = u (t, ·)`. -/
theorem observerCombinedLoss_eq_zero_of_navierStokes {dPdx1 Re_tau : ℝ}
    {I : Set ℝ} {Ω : Set Vec3} {u : ℝ × Vec3 → Vec3} {p : ℝ × Vec3 → ℝ}
    (μ : Measure Vec3) (hΩ : ∀ᵐ x ∂μ, x ∈ Ω)
    (hns : IsDrivenChannelNavierStokesOn 1 Re_tau⁻¹ dPdx1 I Ω u p)
    {t : ℝ} (ht : t ∈ I) (u_rms : Vec3 → Vec3) :
    observerCombinedLoss μ dPdx1 Re_tau (fun x ↦ u (t, x)) (fun x ↦ u (t, x)) u_rms
      (fun x ↦ deriv (fun s ↦ u (s, x)) t) (fun x ↦ p (t, x)) = 0 := by
  rw [observerCombinedLoss_apply,
    Finset.sum_eq_zero (fun i _ ↦ dataLoss_self μ (fun x ↦ u (t, x) i) (fun x ↦ u_rms x i)),
    zero_add, integratedPdeLoss_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hΩ] with x hx
  exact isDrivenChannelNavierStokesOn_imp_pointwisePdeLoss_eq_zero hns ht hx

/-- Simplification of `episodeStepPolicyLoss` for a time-constant wall actuation `φ` over the
window `[t, t + Δt]` (`0 < Δt`). -/
theorem episodeStepPolicyLoss_const_in_time {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) (t : ℝ)
    (u_pred : ℝ → Ω → Vec3) (φ : Γ → ℝ) :
    episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred (fun _ s ↦ φ s) =
      (∫ x, ‖u_pred (t + Δt) x‖ ^ 2 ∂μΩ) + lam * ∫ s, (φ s) ^ 2 ∂μΓ := by
  rw [episodeStepPolicyLoss_apply]
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    integral_const_mul]
  have hne : Δt ≠ 0 := hΔt.ne'
  field_simp [hne]

/-- Projection of a `ChannelDomain Lx δ Lz`-valued velocity field (`0 ≤ δ`) onto `Vec3` via
periodic wrapping in $(x, z)$ and wall-normal clamping onto $[0, 2\delta]$. -/
def channelVec3Field {Lx δ Lz : ℝ} (hδ : 0 ≤ δ) (u : C(ChannelDomain Lx δ Lz, Vec3))
    (x : Vec3) : Vec3 :=
  u ((x 0 : AddCircle Lx), Set.projIcc 0 (2 * δ) (by linarith) (x 1), (x 2 : AddCircle Lz))

theorem channelVec3Field_def {Lx δ Lz : ℝ} (hδ : 0 ≤ δ) :
    channelVec3Field (Lx := Lx) (Lz := Lz) hδ = fun u x ↦
      u ((x 0 : AddCircle Lx), Set.projIcc 0 (2 * δ) (by linarith) (x 1),
        (x 2 : AddCircle Lz)) := by rfl

@[simp, grind =]
theorem channelVec3Field_apply {Lx δ Lz : ℝ} (hδ : 0 ≤ δ) (u : C(ChannelDomain Lx δ Lz, Vec3))
    (x : Vec3) :
    channelVec3Field hδ u x =
      u ((x 0 : AddCircle Lx), Set.projIcc 0 (2 * δ) (by linarith) (x 1),
        (x 2 : AddCircle Lz)) := by rfl

/-- Observer model update step (Algorithm 1, Line 10): applies `obsOpt` to the combined observer
objective `L_data + L_pde` while leaving `policyWeights` and `replayBuffer` unchanged. -/
def observerUpdateStep {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (φ : C(WallTorus Lx Lz, ℝ)) (entry : ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np :=
  let loss : ObserverWeights M2 M3 d0 d1 np → ℝ := fun w ↦
    observerCombinedLoss μVec (-entry.meanPressureDrop) Re_tau (channelVec3Field hδ entry.velocity)
      (channelVec3Field hδ (evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ))
      u_rms (du_dt w) p_fluc
  { st with observerWeights := obsOpt loss st.observerWeights }

theorem observerUpdateStep_def {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} :
    observerUpdateStep (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (L := L) (d := d) (d_m := d_m)
      (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1) (np := np) =
      fun μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau u_rms du_dt p_fluc
          φ entry obsOpt st ↦
        { st with
          observerWeights := obsOpt (fun w ↦
            observerCombinedLoss μVec (-entry.meanPressureDrop) Re_tau
              (channelVec3Field hδ entry.velocity) (channelVec3Field hδ (evalObserver μΓ modes2D μΩ
                modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ)) u_rms (du_dt w) p_fluc)
            st.observerWeights } := by rfl

@[simp, grind =]
theorem observerUpdateStep_apply {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (φ : C(WallTorus Lx Lz, ℝ)) (entry : ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau u_rms
      du_dt p_fluc φ entry obsOpt st =
      { st with
        observerWeights := obsOpt (fun w ↦
          observerCombinedLoss μVec (-entry.meanPressureDrop) Re_tau
            (channelVec3Field hδ entry.velocity) (channelVec3Field hδ (evalObserver μΓ modes2D μΩ
              modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ)) u_rms (du_dt w) p_fluc)
          st.observerWeights } := by rfl

/-- `observerUpdateStep` preserves the replay buffer. -/
theorem observerUpdateStep_replayBuffer_eq {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (φ : C(WallTorus Lx Lz, ℝ)) (entry : ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    (observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau u_rms
      du_dt p_fluc φ entry obsOpt st).replayBuffer = st.replayBuffer := by rfl

/-- Policy model update step (Algorithm 1, Line 11): holds the observer fixed at
`st.observerWeights` and updates all `policyWeights` (`enc`, `L`-step MFN, `dec`) by gradient
descent on `episodeStepPolicyLoss`. -/
def policyUpdateStep {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np :=
  let obj : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m) → ℝ := fun θ ↦
    let φ := paramSinPolicyOperator μΓ modes Re θ entry.wallPressure
    let u_pred := evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
      st.observerWeights Re φ
    episodeStepPolicyLoss μΩ μΓ lam Δt t (fun _ ↦ u_pred) (fun _ ↦ φ)
  { st with policyWeights := st.policyWeights - lr • ∇ obj st.policyWeights }

theorem policyUpdateStep_def {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} :
    policyUpdateStep (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (L := L) (d := d) (d_m := d_m)
      (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1) (np := np) =
      fun μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr entry st ↦
        let obj : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m) → ℝ := fun θ ↦
          let φ := paramSinPolicyOperator μΓ modes Re θ entry.wallPressure
          let u_pred := evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
            st.observerWeights Re φ
          episodeStepPolicyLoss μΩ μΓ lam Δt t (fun _ ↦ u_pred) (fun _ ↦ φ)
        { st with policyWeights := st.policyWeights - lr • ∇ obj st.policyWeights } := by rfl

@[simp, grind =]
theorem policyUpdateStep_apply {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    policyUpdateStep μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
      entry st =
      { st with policyWeights := st.policyWeights - lr • (gradient (fun θ ↦
          episodeStepPolicyLoss μΩ μΓ lam Δt t
            (fun _ ↦ evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
              st.observerWeights Re (paramSinPolicyOperator μΓ modes Re θ entry.wallPressure))
            (fun _ ↦ paramSinPolicyOperator μΓ modes Re θ entry.wallPressure))
          st.policyWeights) } := by rfl

/-- **Frozen-observer invariant (Algorithm 1, Line 11):** `policyUpdateStep` leaves
`observerWeights` strictly unchanged. -/
theorem policyUpdateStep_observerWeights_eq {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    (policyUpdateStep μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
      entry st).observerWeights = st.observerWeights := by rfl

/-- Because `policyUpdateStep` freezes `observerWeights`, the evaluated observer prediction
operator is invariant across policy updates. -/
theorem policyUpdateStep_evalObserver_eq {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (φ : C(WallTorus Lx Lz, ℝ)) :
    evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
      (policyUpdateStep μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t
        lr entry st).observerWeights Re φ =
      evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec st.observerWeights Re φ := by rfl

/-- `policyUpdateStep` preserves the replay buffer. -/
theorem policyUpdateStep_replayBuffer_eq {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    (policyUpdateStep μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
      entry st).replayBuffer = st.replayBuffer := by rfl

/-- Single training epoch (Algorithm 1, Lines 9–11): samples a tuple from replay memory, updates
the observer weights on $L_{\mathrm{data}} + L_{\mathrm{pde}}$, and updates the policy weights
against the frozen observer. -/
def epochUpdate {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (sample : List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np :=
  let entry := sample st.replayBuffer
  let φ := paramSinPolicyOperator μΓ modes Re st.policyWeights entry.wallPressure
  let st₁ := observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re
    Re_tau u_rms du_dt p_fluc φ entry obsOpt st
  policyUpdateStep μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
    entry st₁

theorem epochUpdate_def {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} :
    epochUpdate (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (L := L) (d := d) (d_m := d_m)
      (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1) (np := np) =
      fun μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam Δt t
          lr u_rms du_dt p_fluc sample obsOpt st ↦
        let entry := sample st.replayBuffer
        let φ := paramSinPolicyOperator μΓ modes Re st.policyWeights entry.wallPressure
        let st₁ := observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re
          Re_tau u_rms du_dt p_fluc φ entry obsOpt st
        policyUpdateStep μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t
          lr entry st₁ := by rfl

@[simp, grind =]
theorem epochUpdate_apply {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (sample : List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    epochUpdate μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam
      Δt t lr u_rms du_dt p_fluc sample obsOpt st =
      policyUpdateStep μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
        (sample st.replayBuffer)
        (observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau
          u_rms du_dt p_fluc (paramSinPolicyOperator μΓ modes Re st.policyWeights
            (sample st.replayBuffer).wallPressure) (sample st.replayBuffer) obsOpt st) := by rfl

/-- `epochUpdate` preserves the replay buffer. -/
theorem epochUpdate_replayBuffer_eq {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (sample : List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) :
    (epochUpdate μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam
      Δt t lr u_rms du_dt p_fluc sample obsOpt st).replayBuffer = st.replayBuffer := by rfl

/-- Full PINO-PC episode (Algorithm 1, Lines 3–12): rolls out `numSteps` simulation steps and
then runs `numEpochs` observer-then-policy optimization epochs on the updated replay buffer. -/
def runEpisode {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (obs : S → ReplayObservation Lx δ Lz) (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (sample : ℕ → List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (numSteps numEpochs : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np × S × List (C(WallTorus Lx Lz, ℝ)) :=
  let rollout := rolloutEpisode μΓ modes Re obs envStep numSteps st s
  let stFinal := (List.range numEpochs).foldl
    (fun cur k ↦ epochUpdate μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ
      Re Re_tau lam Δt t lr u_rms du_dt p_fluc (sample k) obsOpt cur)
    rollout.1
  (stFinal, rollout.2.1, rollout.2.2)

theorem runEpisode_def {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*} :
    runEpisode (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (L := L) (d := d) (d_m := d_m)
      (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1) (np := np) (S := S) =
      fun μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam Δt t
          lr u_rms du_dt p_fluc obs envStep sample obsOpt numSteps numEpochs st s ↦
        let rollout := rolloutEpisode μΓ modes Re obs envStep numSteps st s
        let stFinal := (List.range numEpochs).foldl
          (fun cur k ↦ epochUpdate μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
            μVec hδ Re Re_tau lam Δt t lr u_rms du_dt p_fluc (sample k) obsOpt cur)
          rollout.1
        (stFinal, rollout.2.1, rollout.2.2) := by rfl

@[simp, grind =]
theorem runEpisode_apply {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (obs : S → ReplayObservation Lx δ Lz) (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (sample : ℕ → List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (numSteps numEpochs : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    runEpisode μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam
      Δt t lr u_rms du_dt p_fluc obs envStep sample obsOpt numSteps numEpochs st s =
      ((List.range numEpochs).foldl
        (fun cur k ↦ epochUpdate μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec
          hδ Re Re_tau lam Δt t lr u_rms du_dt p_fluc (sample k) obsOpt cur)
        (rolloutEpisode μΓ modes Re obs envStep numSteps st s).1,
        (rolloutEpisode μΓ modes Re obs envStep numSteps st s).2.1,
        (rolloutEpisode μΓ modes Re obs envStep numSteps st s).2.2) := by rfl

/-- Across an entire `runEpisode`, the initial replay buffer is preserved as a prefix. -/
theorem runEpisode_replayBuffer_prefix {Lx δ Lz : ℝ} {M L d d_m M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (obs : S → ReplayObservation Lx δ Lz) (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (sample : ℕ → List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (numSteps numEpochs : ℕ) (st : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np) (s : S) :
    st.replayBuffer <+:
      (runEpisode μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau
        lam Δt t lr u_rms du_dt p_fluc obs envStep sample obsOpt numSteps numEpochs st
        s).1.replayBuffer := by
  rw [runEpisode_apply]
  have hfold : ∀ (ks : List ℕ) (cur : PinoPcIterate Lx δ Lz M L d d_m M2 M3 d0 d1 np),
      (ks.foldl (fun acc k ↦ epochUpdate μΓ modes modes2D μΩ modes3D σ_enc hσ_enc σ_dec
        hσ_dec μVec hδ Re Re_tau lam Δt t lr u_rms du_dt p_fluc (sample k) obsOpt acc)
        cur).replayBuffer = cur.replayBuffer := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons k ks ih => intro cur; simp only [List.foldl_cons, ih, epochUpdate_replayBuffer_eq]
  rw [hfold]
  exact rolloutEpisode_replayBuffer_prefix μΓ modes Re obs envStep numSteps st s

/-! ### 3. End-to-End Deterministic Policy Gradient & Full-Channel Joint Witness -/

/-- **End-to-end Deterministic Policy Gradient Theorem for the PINO-PC Policy Operator.**
Instantiates the Banach-space and Hilbert-space Deterministic Policy Gradient Theorems on any
bounded wall-pressure ball `Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p`, action Banach
space `C(WallTorus Lx Lz, ℝ)`, and full parameter Hilbert space
`EuclideanSpace ℝ (PolicyWeightIndex M L_mfn d d_m)` (including trainable FNO encoder, `L_mfn`-step
Reynolds-conditioned MFN, and FNO decoder) for `μ θ pw = paramSinPolicyOperator μΓ modes Re θ pw.1`,
plus the zero-net-mass-flux guarantee for every parameter vector and boundary pressure. -/
theorem pinoPc_policyOperator_deterministic_policy_gradient {Lx Lz : ℝ}
    [Fact (0 < Lx)] [Fact (0 < Lz)] {M L_mfn d d_m : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) [IsFiniteMeasure μΓ] (hμΓ : μΓ Set.univ ≠ 0)
    (modes : Fin M → C(WallTorus Lx Lz, ℝ)) (Re R_p : ℝ)
    (ν : Measure (Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p)) [IsFiniteMeasure ν]
    {p₁ : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p → ℝ}
    {p : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p →
      Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p → C(WallTorus Lx Lz, ℝ) → ℝ}
    {r : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p → C(WallTorus Lx Lz, ℝ) → ℝ}
    {γ b L : ℝ} {θ₀ : EuclideanSpace ℝ (PolicyWeightIndex M L_mfn d d_m)}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_cont : Continuous (fun q : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p ×
      Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p × C(WallTorus Lx Lz, ℝ) ↦
        p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r))
    (hr_fderiv_cont : Continuous (fun q : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p ×
      C(WallTorus Lx Lz, ℝ) ↦ fderiv ℝ (r q.1) q.2))
    (hp₁_cont : Continuous p₁) (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p ×
      Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p × C(WallTorus Lx Lz, ℝ) ↦
        fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hp₁_bdd : ∀ x, p₁ x < b) (hp_bdd : ∀ x' x a, p x' x a < b) (hr_bdd : ∀ x a, ‖r x a‖ < b)
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L)
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ < L) :
    let μ : EuclideanSpace ℝ (PolicyWeightIndex M L_mfn d d_m) →
        Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p → C(WallTorus Lx Lz, ℝ) :=
      fun θ pw ↦ paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re θ pw.1
    (∀ pw, DifferentiableAt ℝ (fun θ ↦ μ θ pw) θ₀) ∧
      (∀ pw a, DifferentiableAt ℝ (actionValue ν p r γ (μ θ₀) pw) a) ∧
      HasFDerivAt (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ))
        (∫ pw, discountedOccupancyDensity ν p₁ p γ (μ θ₀) pw •
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
            (fderiv ℝ (fun θ ↦ μ θ pw) θ₀)) ∂ν) θ₀ ∧
      fderiv ℝ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ pw, (fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
          (fderiv ℝ (fun θ ↦ μ θ pw) θ₀) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) ∧
      ∇ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ pw, (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (PolicyWeightIndex M L_mfn d d_m))).symm
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
            (fderiv ℝ (fun θ ↦ μ θ pw) θ₀)) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) ∧
      (∀ (θ : EuclideanSpace ℝ (PolicyWeightIndex M L_mfn d d_m)) (pw : C(WallTorus Lx Lz, ℝ)),
        ∫ s, paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re θ pw s
          ∂μΓ = 0) := by
  obtain ⟨M_ub, _, hM_ub⟩ := exists_norm_fderiv_paramSinPolicyOperator_le_on_ball
    (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re R_p θ₀ 1
  have hμ_cont : Continuous (Function.uncurry (fun θ
      (pw : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p) ↦
        paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re θ pw.1)) :=
    (continuous_paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hμ_diff : ∀ pw : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p,
      Differentiable ℝ (fun θ ↦
        paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re θ pw.1) :=
    fun pw ↦ differentiable_paramSinPolicyOperator μΓ modes Re pw.1
  have hμ_fd_cont : Continuous (fun q : EuclideanSpace ℝ (PolicyWeightIndex M L_mfn d d_m) ×
      Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p ↦
        fderiv ℝ (fun θ ↦ paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m)
          μΓ modes Re θ q.2.1) q.1) :=
    (continuous_fderiv_paramSinPolicyOperator
      (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hμ_fd_bd : ∀ θ ∈ Metric.ball θ₀ 1,
      ∀ pw : Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p,
        ‖fderiv ℝ (fun θ' ↦ paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m)
          μΓ modes Re θ' pw.1) θ‖ ≤ M_ub :=
    fun θ hθ pw ↦ hM_ub θ hθ pw.1 (mem_closedBall_zero_iff.mp pw.2)
  have h_dpg := deterministic_policy_gradient_neural_operator ν hγ₀ hγ₁ hp₁_nonneg hp₁_mass
    hp_nonneg hp_mass hp_cont hμ_cont hr_cont hr_fderiv_cont hp₁_cont hp_diff hp_fderiv_cont
    hr_diff hμ_diff hμ_fd_cont hp₁_bdd hp_bdd hr_bdd hp_fderiv_bdd hr_fderiv_bdd zero_lt_one
    hμ_fd_bd
  have h_grad := gradient_performanceObjective_eq ν hγ₀ hγ₁ hp₁_nonneg hp₁_mass hp_nonneg hp_mass
    hp_cont hμ_cont hr_cont hr_fderiv_cont hp₁_cont hp_diff hp_fderiv_cont hr_diff hμ_diff
    hμ_fd_cont hp₁_bdd hp_bdd hr_bdd hp_fderiv_bdd hr_fderiv_bdd zero_lt_one hμ_fd_bd
  exact ⟨h_dpg.1, h_dpg.2.1, h_dpg.2.2.1, h_dpg.2.2.2, h_grad,
    fun θ pw ↦ integral_paramSinPolicyOperator_eq_zero hμΓ modes Re θ pw⟩

/-- **Global-state Deterministic Policy Gradient Theorem for the Fixed-Encoder Policy Slice.**
When the `Real.sin` FNO encoder `enc` is held fixed and
`η : EuclideanSpace ℝ (PolicyMfnDecIndex M L_mfn d d_m)` varies over all MFN and FNO decoder
weights, the DPG formulas hold over the entire unbounded Banach state space `C(WallTorus Lx Lz, ℝ)`.
-/
theorem pinoPc_fixedEncoder_deterministic_policy_gradient {Lx Lz : ℝ}
    [Fact (0 < Lx)] [Fact (0 < Lz)] {M L_mfn d d_m : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) [IsFiniteMeasure μΓ] (hμΓ : μΓ Set.univ ≠ 0)
    (modes : Fin M → C(WallTorus Lx Lz, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ)
    (ν : Measure (C(WallTorus Lx Lz, ℝ))) [IsFiniteMeasure ν]
    {p₁ : C(WallTorus Lx Lz, ℝ) → ℝ}
    {p : C(WallTorus Lx Lz, ℝ) → C(WallTorus Lx Lz, ℝ) → C(WallTorus Lx Lz, ℝ) → ℝ}
    {r : C(WallTorus Lx Lz, ℝ) → C(WallTorus Lx Lz, ℝ) → ℝ}
    {γ b L : ℝ} {η₀ : EuclideanSpace ℝ (PolicyMfnDecIndex M L_mfn d d_m)}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_cont : Continuous (fun q : C(WallTorus Lx Lz, ℝ) × C(WallTorus Lx Lz, ℝ) ×
      C(WallTorus Lx Lz, ℝ) ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r))
    (hr_fderiv_cont : Continuous (fun q : C(WallTorus Lx Lz, ℝ) × C(WallTorus Lx Lz, ℝ) ↦
      fderiv ℝ (r q.1) q.2))
    (hp₁_cont : Continuous p₁) (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : C(WallTorus Lx Lz, ℝ) × C(WallTorus Lx Lz, ℝ) ×
      C(WallTorus Lx Lz, ℝ) ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hp₁_bdd : ∀ x, p₁ x < b) (hp_bdd : ∀ x' x a, p x' x a < b) (hr_bdd : ∀ x a, ‖r x a‖ < b)
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L)
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ < L) :
    let μ := paramSinPolicyFixedEncOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes enc Re
    (∀ pw, DifferentiableAt ℝ (fun η ↦ μ η pw) η₀) ∧
      (∀ pw a, DifferentiableAt ℝ (actionValue ν p r γ (μ η₀) pw) a) ∧
      HasFDerivAt (fun η ↦ performanceObjective ν p₁ p r γ (μ η))
        (∫ pw, discountedOccupancyDensity ν p₁ p γ (μ η₀) pw •
          ((fderiv ℝ (actionValue ν p r γ (μ η₀) pw) (μ η₀ pw)).comp
            (fderiv ℝ (fun η ↦ μ η pw) η₀)) ∂ν) η₀ ∧
      fderiv ℝ (fun η ↦ performanceObjective ν p₁ p r γ (μ η)) η₀ =
        ∫ pw, (fderiv ℝ (actionValue ν p r γ (μ η₀) pw) (μ η₀ pw)).comp
          (fderiv ℝ (fun η ↦ μ η pw) η₀) ∂(occupancyMeasure ν p₁ p γ (μ η₀)) ∧
      ∇ (fun η ↦ performanceObjective ν p₁ p r γ (μ η)) η₀ =
        ∫ pw, (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (PolicyMfnDecIndex M L_mfn d d_m))).symm
          ((fderiv ℝ (actionValue ν p r γ (μ η₀) pw) (μ η₀ pw)).comp
            (fderiv ℝ (fun η ↦ μ η pw) η₀)) ∂(occupancyMeasure ν p₁ p γ (μ η₀)) ∧
      (∀ η pw, ∫ s, μ η pw s ∂μΓ = 0) := by
  obtain ⟨M_ub, _, hM_ub⟩ := exists_norm_fderiv_paramSinPolicyFixedEncOperator_le_on_ball
    (L := L_mfn) (d := d) (d_m := d_m) μΓ modes enc Re η₀ 1
  have h_dpg := deterministic_policy_gradient_neural_operator ν hγ₀ hγ₁ hp₁_nonneg hp₁_mass
    hp_nonneg hp_mass hp_cont
    (continuous_paramSinPolicyFixedEncOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes enc Re)
    hr_cont hr_fderiv_cont hp₁_cont hp_diff hp_fderiv_cont hr_diff
    (differentiable_paramSinPolicyFixedEncOperator μΓ modes enc Re)
    (continuous_fderiv_paramSinPolicyFixedEncOperator μΓ modes enc Re)
    hp₁_bdd hp_bdd hr_bdd hp_fderiv_bdd hr_fderiv_bdd zero_lt_one hM_ub
  have h_grad := gradient_performanceObjective_eq ν hγ₀ hγ₁ hp₁_nonneg hp₁_mass
    hp_nonneg hp_mass hp_cont
    (continuous_paramSinPolicyFixedEncOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes enc Re)
    hr_cont hr_fderiv_cont hp₁_cont hp_diff hp_fderiv_cont hr_diff
    (differentiable_paramSinPolicyFixedEncOperator μΓ modes enc Re)
    (continuous_fderiv_paramSinPolicyFixedEncOperator μΓ modes enc Re)
    hp₁_bdd hp_bdd hr_bdd hp_fderiv_bdd hr_fderiv_bdd zero_lt_one hM_ub
  exact ⟨h_dpg.1, h_dpg.2.1, h_dpg.2.2.1, h_dpg.2.2.2, h_grad,
    fun η pw ↦ integral_paramSinPolicyFixedEncOperator_eq_zero hμΓ modes enc Re η pw⟩

private def evalWallCLM {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] (pt : Γ) :
    C(Γ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f pt, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using f.norm_coe_le_norm pt)

/-- **Non-degenerate full-channel joint witness for PINO-PC Deterministic Policy Gradient.**
Constructs nontrivial multi-step policy weights `θ₀` (including off-diagonal FNO encoder spectral
coupling, 2-step width-2 MFN, and decoder readout), nonzero observer weights `wObs`, a non-atomic
probability measure `ν` on `Metric.closedBall (0 : C(WallTorus (2 * Real.pi) Real.pi, ℝ)) 1`,
an action-dependent smooth transition density `p`, and an observer-coupled smooth bounded reward
`r`, proving every hypothesis and conclusion of
`pinoPc_policyOperator_deterministic_policy_gradient`. -/
theorem exists_pinoPc_deterministic_policy_gradient_fullChannel_witness :
    ∃ (L_mfn d d_m M2 M3 d0 d1 np : ℕ)
      (_hLx : Fact (0 < 2 * Real.pi)) (_hLz : Fact (0 < Real.pi))
      (wObs : ObserverWeights M2 M3 d0 d1 np)
      (μΩ : Measure (ChannelDomain (2 * Real.pi) 1 Real.pi))
      (modes2D : Fin M2 → C(WallTorus (2 * Real.pi) Real.pi, ℝ))
      (modes3D : Fin M3 → C(ChannelDomain (2 * Real.pi) 1 Real.pi, ℝ))
      (pt : ChannelDomain (2 * Real.pi) 1 Real.pi) (Re R_p γ b L : ℝ)
      (θ₀ : EuclideanSpace ℝ (PolicyWeightIndex 4 L_mfn d d_m))
      (ν : Measure (Metric.closedBall (0 : C(WallTorus (2 * Real.pi) Real.pi, ℝ)) R_p))
      (p₁ : Metric.closedBall (0 : C(WallTorus (2 * Real.pi) Real.pi, ℝ)) R_p → ℝ)
      (p : Metric.closedBall (0 : C(WallTorus (2 * Real.pi) Real.pi, ℝ)) R_p →
        Metric.closedBall (0 : C(WallTorus (2 * Real.pi) Real.pi, ℝ)) R_p →
        C(WallTorus (2 * Real.pi) Real.pi, ℝ) → ℝ)
      (r : Metric.closedBall (0 : C(WallTorus (2 * Real.pi) Real.pi, ℝ)) R_p →
        C(WallTorus (2 * Real.pi) Real.pi, ℝ) → ℝ),
      let μΓ := wallHaarMeasure (2 * Real.pi) Real.pi
      let modes := wallFourierModes (2 * Real.pi) Real.pi
      let μ : EuclideanSpace ℝ (PolicyWeightIndex 4 L_mfn d d_m) →
          Metric.closedBall (0 : C(WallTorus (2 * Real.pi) Real.pi, ℝ)) R_p →
          C(WallTorus (2 * Real.pi) Real.pi, ℝ) :=
        fun θ pw ↦ paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re θ pw.1
      (1 ≤ L_mfn ∧ 1 ≤ d ∧ 1 ≤ d_m ∧ 0 < R_p ∧ θ₀ ≠ 0 ∧ wObs ≠ 0) ∧
      (IsProbabilityMeasure ν ∧ NullSingletonClass ν) ∧
      (IsFiniteMeasure μΩ ∧ μΩ Set.univ ≠ 0) ∧
      (∃ x' x a₁ a₂, p x' x a₁ ≠ p x' x a₂) ∧
      (∀ pw φ, r pw φ = Real.sin ((evalObserver μΓ modes2D μΩ modes3D Real.sin
        Real.continuous_sin id continuous_id wObs Re φ pt) 0)) ∧
      (∃ pw φ₁ φ₂, r pw φ₁ ≠ r pw φ₂) ∧
      (0 ≤ γ ∧ γ < 1 ∧ (∀ x, 0 ≤ p₁ x) ∧ (∫ x, p₁ x ∂ν = 1) ∧
        (∀ x' x a, 0 ≤ p x' x a) ∧ (∀ x a, ∫ x', p x' x a ∂ν = 1) ∧
        (∀ x, p₁ x < b) ∧ (∀ x' x a, p x' x a < b) ∧ (∀ x a, ‖r x a‖ < b) ∧
        (∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L) ∧ (∀ x a, ‖fderiv ℝ (r x) a‖ < L)) ∧
      (∀ pw, DifferentiableAt ℝ (fun θ ↦ μ θ pw) θ₀) ∧
      (∀ pw a, DifferentiableAt ℝ (actionValue ν p r γ (μ θ₀) pw) a) ∧
      HasFDerivAt (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ))
        (∫ pw, discountedOccupancyDensity ν p₁ p γ (μ θ₀) pw •
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
            (fderiv ℝ (fun θ ↦ μ θ pw) θ₀)) ∂ν) θ₀ ∧
      fderiv ℝ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ pw, (fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
          (fderiv ℝ (fun θ ↦ μ θ pw) θ₀) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) ∧
      ∇ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ pw, (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (PolicyWeightIndex 4 L_mfn d d_m))).symm
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
            (fderiv ℝ (fun θ ↦ μ θ pw) θ₀)) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) ∧
      (∀ (θ : EuclideanSpace ℝ (PolicyWeightIndex 4 L_mfn d d_m))
        (pw : C(WallTorus (2 * Real.pi) Real.pi, ℝ)),
        ∫ s, paramSinPolicyOperator (L := L_mfn) (d := d) (d_m := d_m) μΓ modes Re θ pw s
          ∂μΓ = 0) := by
  have hLx : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hLz : Fact (0 < Real.pi) := ⟨by positivity⟩
  let Γ := WallTorus (2 * Real.pi) Real.pi
  let Ω := ChannelDomain (2 * Real.pi) 1 Real.pi
  let μΓ := wallHaarMeasure (2 * Real.pi) Real.pi
  let modes := wallFourierModes (2 * Real.pi) Real.pi
  let wObs : ObserverWeights 4 1 1 1 2 :=
    { enc2D := ⟨1, 0, 0⟩, steps := [⟨1, 0, 0, fun _ ↦ Real.pi / 2⟩], mfnWeight := 1,
      mfnBias := 0, heads3D := fun _ ↦ ⟨Matrix.of ![![1, 0, 0]], 0, 0⟩ }
  let μy : Measure (Set.Icc (0 : ℝ) (2 * 1)) :=
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * 1))).map
      (Set.projIcc 0 (2 * 1) (by norm_num))
  have hμy_fin : IsFiniteMeasure μy := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * 1))) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
          exact ENNReal.ofReal_lt_top⟩
    exact Measure.isFiniteMeasure_map _ _
  let μΩ : Measure Ω :=
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).prod
      (μy.prod (AddCircle.haarAddCircle : Measure (AddCircle Real.pi)))
  have hμΩ_fin : IsFiniteMeasure μΩ := inferInstance
  have hμΩ_univ : μΩ Set.univ ≠ 0 := by
    rw [show (Set.univ : Set Ω) = Set.univ ×ˢ (Set.univ ×ˢ Set.univ) by ext; simp,
      Measure.prod_prod, Measure.prod_prod]
    have h1 : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) Set.univ = 1 :=
      IsProbabilityMeasure.measure_univ
    have h2 : (AddCircle.haarAddCircle : Measure (AddCircle Real.pi)) Set.univ = 1 :=
      IsProbabilityMeasure.measure_univ
    have h3 : μy Set.univ ≠ 0 := by
      rw [Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num
    simp [h1, h2, h3]
  let modes2D : Fin 4 → C(Γ, ℝ) := modes
  let modes3D : Fin 1 → C(Ω, ℝ) := fun _ ↦ 1
  let pt : Ω := ((0 : AddCircle (2 * Real.pi)), ⟨1, by norm_num⟩, (0 : AddCircle Real.pi))
  let pt0 : Γ := ((0 : AddCircle (2 * Real.pi)), (0 : AddCircle Real.pi))
  let θ₀ : EuclideanSpace ℝ (PolicyWeightIndex 4 2 2 2) := WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl (Sum.inr (Sum.inl (0, 1, 0, 0))) => (1 : ℝ)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => (1 : ℝ)
    | _ => 0
  let constWall : ℝ → C(Γ, ℝ) := fun t ↦ ContinuousMap.const Γ t
  let constBall : ℝ → Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) := fun t ↦
    ⟨constWall (Set.projIcc (0 : ℝ) 1 zero_le_one t), by
      rw [mem_closedBall_zero_iff]
      refine ((constWall _).norm_le zero_le_one).mpr fun _ ↦ ?_
      have hmem := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
      simpa [constWall, Real.norm_eq_abs, abs_of_nonneg hmem.1] using hmem.2⟩
  have hconst_cont : Continuous constBall :=
    (ContinuousMap.continuous_const'.comp
      (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  let νBase : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hνBase_prob : IsProbabilityMeasure νBase := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num⟩
  let ν : Measure (Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ)) := νBase.map constBall
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hconst_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      IsProbabilityMeasure.measure_univ]⟩
  have hν_null : NullSingletonClass ν := ⟨fun f ↦ by
    rw [Measure.map_apply hconst_cont.measurable (measurableSet_singleton f),
      Measure.restrict_apply (hconst_cont.measurable (measurableSet_singleton f))]
    have hsub : constBall ⁻¹' {f} ∩ Set.Icc (0 : ℝ) 1 ⊆ {f.1 pt0} := fun t ht ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at ht ⊢
      have hpt := congrArg (fun g : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) ↦ g.1 pt0) ht.1
      simpa [constBall, constWall, Set.projIcc_of_mem zero_le_one ht.2] using hpt
    exact measure_mono_null hsub (measure_singleton _)⟩
  let p₁ : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) → ℝ := fun _ ↦ 1
  let p : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) →
      Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) → C(Γ, ℝ) → ℝ :=
    fun x' _ a ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x'.1 pt0) * Real.sin (a pt0)
  let r : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) → C(Γ, ℝ) → ℝ := fun _ φ ↦
    Real.sin ((evalObserver μΓ modes2D μΩ modes3D Real.sin Real.continuous_sin
      id continuous_id wObs 3000 φ pt) 0)
  obtain ⟨hr_cont0, hr_diff0, hr_fd_cont0, B_r, _, hB_r⟩ :=
    observerOperator_sin_id_smooth_bounded μΓ modes2D μΩ modes3D wObs.enc2D wObs.steps
      wObs.mfnWeight wObs.mfnBias wObs.heads3D 3000 pt
  let L : ℝ := max 1 (B_r + 1)
  refine ⟨2, 2, 2, 4, 1, 1, 1, 2, hLx, hLz, wObs, μΩ, modes2D, modes3D, pt, 3000, 1, 1 / 2, 2, L,
    θ₀, ν, p₁, p, r, ?_⟩
  have h_θ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (PolicyWeightIndex 4 2 2 2) ↦
      v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) h
    norm_num [θ₀] at this
  have h_wObs_ne : wObs ≠ 0 := fun h ↦ by
    have := congrArg (fun w : ObserverWeights 4 1 1 1 2 ↦ w.steps) h; simp [wObs] at this
  have hp_act : ∃ x' x a₁ a₂, p x' x a₁ ≠ p x' x a₂ := by
    refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩, 0, constWall (Real.pi / 2), ?_⟩
    simp [p, constWall]
  have hr_eval : ∀ pw φ, r pw φ = Real.sin ((evalObserver μΓ modes2D μΩ modes3D Real.sin
      Real.continuous_sin id continuous_id wObs 3000 φ pt) 0) := fun _ _ ↦ rfl
  have hr_nontriv : ∃ pw φ₁ φ₂, r pw φ₁ ≠ r pw φ₂ := by
    refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, 0, constWall 1, ?_⟩
    have hmfn : ∀ (hc : C(Γ, Fin 1 → ℝ)) (s : Γ),
        mfnEval wObs.steps wObs.mfnWeight wObs.mfnBias 3000 hc s 0 = hc s 0 := fun hc s ↦ by
      simp [wObs, mfnEval_apply, mfnHiddenRecursion_cons, mfnHiddenRecursion_nil,
        mfnStepEval_apply, sinusoidalReynoldsFilter_apply, Real.sin_pi_div_two]
    have hdot : ∀ (v : Fin 1 → ℝ) (y : Fin 2 → ℝ),
        (Matrix.of ![![(1 : ℝ), 0, 0]]).mulVec (Fin.append v y) 0 = v 0 := fun v y ↦ by
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_mulVec,
        Matrix.cons_dotProduct, one_mul, zero_mul, Matrix.dotProduct_of_isEmpty, add_zero,
        Matrix.empty_mulVec, Matrix.cons_val_fin_one]
      exact Fin.append_left v y 0
    have hr_const : ∀ c : ℝ,
        r ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (constWall c) = Real.sin (Real.sin c) :=
      fun c ↦ by
        simp only [r, evalObserver_apply, observerOperator_apply, fnoLayer_apply, id_eq,
          fnoPreActivation_apply, inflateFeature_apply]
        rw [show (wObs.heads3D 0).localWeight = Matrix.of ![![(1 : ℝ), 0, 0]] from rfl, hdot,
          hmfn _ (pt.1, pt.2.2)]
        simp [wObs, liftScalarChannel_apply, constWall]
    rw [show r ⟨0, Metric.mem_closedBall_self zero_le_one⟩ 0 = 0 by
        simpa [constWall] using hr_const 0, hr_const 1]
    have hs1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    exact ne_of_lt (Real.sin_pos_of_pos_of_lt_pi hs1
      ((Real.sin_le_one 1).trans_lt (by linarith [Real.two_le_pi])))
  have hp₁_nn : ∀ x, 0 ≤ p₁ x := fun _ ↦ zero_le_one
  have hp₁_mass : ∫ x, p₁ x ∂ν = 1 := by simp [p₁]
  have hp₁_bdd : ∀ x, p₁ x < 2 := fun _ ↦ by norm_num [p₁]
  have hp_cos_sin_bd : ∀ (x' : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ)) (a : C(Γ, ℝ)),
      |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * x'.1 pt0) * Real.sin (a pt0)| ≤ 1 / 2 :=
    fun x' a ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * |Real.cos (2 * Real.pi * x'.1 pt0)| * |Real.sin (a pt0)|
          ≤ (1 / 2 : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (by norm_num)) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by ring
  have hp_nn : ∀ x' x a, 0 ≤ p x' x a := fun x' x a ↦ by
    change 0 ≤ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x'.1 pt0) * Real.sin (a pt0)
    linarith [neg_le_of_abs_le (hp_cos_sin_bd x' a)]
  have hp_bdd : ∀ x' x a, p x' x a < 2 := fun x' x a ↦ by
    change 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x'.1 pt0) * Real.sin (a pt0) < 2
    linarith [le_trans (le_abs_self _) (hp_cos_sin_bd x' a)]
  have hp_cont : Continuous (fun q : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) ×
      Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) × C(Γ, ℝ) ↦ p q.1 q.2.1 q.2.2) :=
    (continuous_const (y := (1 : ℝ))).add
      (((continuous_const (y := (1 / 2 : ℝ))).mul (Real.continuous_cos.comp
        ((continuous_const (y := (2 * Real.pi : ℝ))).mul
          ((evalWallCLM pt0).continuous.comp (continuous_subtype_val.comp continuous_fst))))).mul
        (Real.continuous_sin.comp
          ((evalWallCLM pt0).continuous.comp (continuous_snd.comp continuous_snd))))
  have hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1 := fun x a ↦ by
    have hsm : StronglyMeasurable
        (fun x' : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) ↦ p x' x a) :=
      (hp_cont.comp (continuous_id.prodMk ((continuous_const (y := x)).prodMk
        (continuous_const (y := a))))).stronglyMeasurable
    rw [integral_map hconst_cont.aemeasurable hsm.aestronglyMeasurable]
    have h_eqOn : Set.EqOn (fun t ↦ p (constBall t) x a)
        (fun t ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t) * Real.sin (a pt0))
        (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
      simp [p, constBall, constWall, Set.projIcc_of_mem zero_le_one ht]
    rw [setIntegral_congr_fun measurableSet_Icc h_eqOn,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s + (1 / 2 : ℝ) *
        ((2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s)) * Real.sin (a pt0))
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t) * Real.sin (a pt0)) t := fun t _ ↦ by
      have hs : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * t)) t := by
        have h : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
            (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
            ((hasDerivAt_id t).const_mul (2 * Real.pi))
        refine (h.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        field_simp [hpi]
      simpa only [Pi.add_def, id_eq] using
        (hasDerivAt_id t).add ((hs.const_mul (1 / 2 : ℝ)).mul_const (Real.sin (a pt0)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuous_const.add
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        continuous_const)).intervalIntegrable 0 1)]
    simp [Real.sin_two_pi]
  have hp_hfd : ∀ x' x a, HasFDerivAt (p x' x)
      (((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x'.1 pt0) * Real.cos (a pt0)) •
        evalWallCLM pt0) a := fun x' x a ↦ by
    have h1 : HasFDerivAt (fun a' : C(Γ, ℝ) ↦ Real.sin (evalWallCLM pt0 a'))
        (Real.cos (a pt0) • evalWallCLM pt0) a := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (a pt0)).comp_hasFDerivAt a (evalWallCLM pt0).hasFDerivAt
    have h2 := h1.const_mul ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x'.1 pt0))
    simpa [p, evalWallCLM, mul_assoc, smul_smul] using h2.const_add (1 : ℝ)
  have hp_diff : ∀ x' x, Differentiable ℝ (p x' x) :=
    fun x' x a ↦ (hp_hfd x' x a).differentiableAt
  have hp_fd_cont : Continuous (fun q : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) ×
      Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) × C(Γ, ℝ) ↦ fderiv ℝ (p q.1 q.2.1) q.2.2) := by
    rw [show (fun q : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) ×
          Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) × C(Γ, ℝ) ↦ fderiv ℝ (p q.1 q.2.1) q.2.2) =
        fun q ↦ ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * q.1.1 pt0) * Real.cos (q.2.2 pt0)) •
          evalWallCLM pt0 from funext fun q ↦ (hp_hfd q.1 q.2.1 q.2.2).fderiv]
    exact (((continuous_const (y := (1 / 2 : ℝ))).mul (Real.continuous_cos.comp
      ((continuous_const (y := (2 * Real.pi : ℝ))).mul
        ((evalWallCLM pt0).continuous.comp (continuous_subtype_val.comp continuous_fst))))).mul
      (Real.continuous_cos.comp
        ((evalWallCLM pt0).continuous.comp (continuous_snd.comp continuous_snd)))).smul
      continuous_const
  have hp_fd_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L := fun x' x a ↦ by
    rw [(hp_hfd x' x a).fderiv, norm_smul, Real.norm_eq_abs]
    have hnorm : ‖evalWallCLM pt0‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hcs : |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * x'.1 pt0) * Real.cos (a pt0)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * |Real.cos (2 * Real.pi * x'.1 pt0)| * |Real.cos (a pt0)|
          ≤ (1 / 2 : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by ring
    have hlt1 : |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * x'.1 pt0) * Real.cos (a pt0)| *
        ‖evalWallCLM pt0‖ < 1 := by
      have := mul_le_mul hcs hnorm (norm_nonneg _) (by norm_num); linarith
    exact hlt1.trans_le (le_max_left 1 (B_r + 1))
  have hr_cont : Continuous (Function.uncurry r) := hr_cont0.comp continuous_snd
  have hr_diff : ∀ x, Differentiable ℝ (r x) := fun _ ↦ hr_diff0
  have hr_fd_cont : Continuous (fun q : Metric.closedBall (0 : C(Γ, ℝ)) (1 : ℝ) × C(Γ, ℝ) ↦
      fderiv ℝ (r q.1) q.2) := hr_fd_cont0.comp continuous_snd
  have hr_bdd : ∀ x a, ‖r x a‖ < 2 := fun x a ↦ by
    rw [Real.norm_eq_abs]; exact (Real.abs_sin_le_one _).trans_lt (by norm_num)
  have hr_fd_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ < L := fun x a ↦
    ((hB_r a).trans_lt (lt_add_one B_r)).trans_le (le_max_right 1 (B_r + 1))
  have h_dpg := pinoPc_policyOperator_deterministic_policy_gradient (L_mfn := 2) (d := 2)
    (d_m := 2) μΓ (wallHaarMeasure_univ_ne_zero (2 * Real.pi) Real.pi) modes 3000 1 ν
    (γ := (1 / 2 : ℝ)) (b := (2 : ℝ)) (L := L) (θ₀ := θ₀) (by norm_num) (by norm_num) hp₁_nn
    hp₁_mass hp_nn hp_mass hp_cont hr_cont hr_fd_cont continuous_const hp_diff hp_fd_cont hr_diff
    hp₁_bdd hp_bdd hr_bdd hp_fd_bdd hr_fd_bdd
  exact ⟨⟨by decide, by decide, by decide, zero_lt_one, h_θ₀_ne, h_wObs_ne⟩,
    ⟨hν_prob, hν_null⟩, ⟨hμΩ_fin, hμΩ_univ⟩, hp_act, hr_eval, hr_nontriv,
    ⟨by norm_num, by norm_num, hp₁_nn, hp₁_mass, hp_nn, hp_mass, hp₁_bdd, hp_bdd, hr_bdd,
      hp_fd_bdd, hr_fd_bdd⟩,
    h_dpg.1, h_dpg.2.1, h_dpg.2.2.1, h_dpg.2.2.2.1, h_dpg.2.2.2.2.1, h_dpg.2.2.2.2.2⟩

end Papers.arxiv_2510_03360

end
