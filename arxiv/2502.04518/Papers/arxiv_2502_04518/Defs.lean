module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avneet Kaur, Kirsten Morris, "State
   estimator design using Jordan based long short-term memory networks", arXiv:2502.04518,
   https://arxiv.org/abs/2502.04518. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.KyFanMetric
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent
public import PaperLib.NumericalAnalysis.NeuralNetwork.SquashingUniversal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for State Estimation Using Jordan-Based Recurrent and LSTM Networks

This module formalizes all definitions and network architectures from Avneet Kaur and Kirsten
Morris, *State estimator design using Jordan based long short-term memory networks*
(`arXiv:2502.04518`), strictly inside `namespace Papers.arxiv_2502_04518`:

- **Section 2 (`main.tex:71–225`)**:
  - Noisy and deterministic discrete-time state-space systems (Eqs. (1) and (6)):
    `DiscreteStateSpaceSystem`, `DiscreteStateSpaceSystem.noisyStateSeq`,
    `DiscreteStateSpaceSystem.noisyMeasSeq`, `DiscreteStateSpaceSystem.detStateSeq`,
    `DiscreteStateSpaceSystem.detMeasSeq`.
  - Activation functions (Definition 2.1): `IsActivationFunction`, `IsUnitActivationFunction`.
  - Elman and Jordan recurrent networks (Eqs. (2) and (3)): `ElmanRN`, `JordanRN`.
  - Affine functions, single-hidden-layer classes, continuous/measurable classes (Definitions
    2.2–2.3 and Corollary 2.9): `AffineFunClass`, `SingleHiddenClass`, `SingleHiddenVecClass`,
    `ContinuousFunClass`, `MeasurableFunClass`, `ContinuousVecFunClass`, `MeasurableVecFunClass`.
  - Metric density, compact uniform density, `μ`-equivalence, and Ky Fan metric `ρ_μ` / `ρ_μ^n`
    (Definitions 2.4–2.7 and Corollary 2.9): `IsRhoDense`, `compactSupDist`,
    `IsUniformlyDenseOnCompacts`, `compactSupDistVec`, `IsUniformlyDenseOnCompactsVec`,
    `IsMuEquiv`, `rhoMu`, `rhoMuVec`, `IsRhoMuDense`, `IsRhoMuVecDense`.
  - Jordan recurrent neural network estimator class `JRN^{m, n}(σ)` (Definition 2.10) and general
    recursive state estimator rollout (`main.tex:191`): `JordanRNParam`, `JRNClass`,
    `estimatorRollout`.
- **Section 3 (`main.tex:226–276`)**:
  - Elman LSTM (Eq. (8)) built on `NeuralNetwork.LstmCell` and `NeuralNetwork.AffineLayer`:
    `ElmanLSTM`.
  - Jordan LSTM (Eq. (9)) with output-to-hidden recurrent connections: `JordanLSTM`.
- **Section 4 (`main.tex:277–312`)**:
  - Evaluation metrics (Eqs. (10)–(12)): `mseLoss`, `avgErrorAt`, `nmse`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2502_04518

/-! ### Section 2: State-Space Systems and Activation Functions -/

section StateSpaceAndActivation

/-- Discrete-time state-space system with state dynamics `f : ℝ^n → ℝ^n` and measurement map
`h : ℝ^n → ℝ^m` (Section 2, Eq. (1) and Eq. (6)). -/
@[ext]
structure DiscreteStateSpaceSystem (n m : ℕ) where
  /-- State transition map `f : ℝ^n → ℝ^n`. -/
  f : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Measurement map `h : ℝ^n → ℝ^m`. -/
  h : (Fin n → ℝ) → (Fin m → ℝ)


namespace DiscreteStateSpaceSystem

/-- Noisy state trajectory `x^{(0)} = x₀ + x̄₀`, `x^{(t+1)} = f(x^{(t)}) + ω^{(t+1)}`
(Eq. (1), `main.tex:76, 78`). -/
def noisyStateSeq {n m : ℕ} (sys : DiscreteStateSpaceSystem n m)
    (x₀ xbar₀ : Fin n → ℝ) (ω : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀ + xbar₀
  | t + 1 => sys.f (sys.noisyStateSeq x₀ xbar₀ ω t) + ω (t + 1)

@[simp]
lemma noisyStateSeq_zero {n m : ℕ} (sys : DiscreteStateSpaceSystem n m)
    (x₀ xbar₀ : Fin n → ℝ) (ω : ℕ → Fin n → ℝ) :
    sys.noisyStateSeq x₀ xbar₀ ω 0 = x₀ + xbar₀ := by rfl

@[simp]
lemma noisyStateSeq_succ {n m : ℕ} (sys : DiscreteStateSpaceSystem n m)
    (x₀ xbar₀ : Fin n → ℝ) (ω : ℕ → Fin n → ℝ) (t : ℕ) :
    sys.noisyStateSeq x₀ xbar₀ ω (t + 1) =
      sys.f (sys.noisyStateSeq x₀ xbar₀ ω t) + ω (t + 1) := by rfl

/-- Noisy measurement trajectory `y^{(t)} = h(x^{(t)}) + ν^{(t)}`
(Eq. (1), `main.tex:77`). -/
def noisyMeasSeq {n m : ℕ} (sys : DiscreteStateSpaceSystem n m)
    (x₀ xbar₀ : Fin n → ℝ) (ω : ℕ → Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) : Fin m → ℝ :=
  sys.h (sys.noisyStateSeq x₀ xbar₀ ω t) + ν t

@[simp]
lemma noisyMeasSeq_apply {n m : ℕ} (sys : DiscreteStateSpaceSystem n m)
    (x₀ xbar₀ : Fin n → ℝ) (ω : ℕ → Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) :
    sys.noisyMeasSeq x₀ xbar₀ ω ν t = sys.h (sys.noisyStateSeq x₀ xbar₀ ω t) + ν t := by rfl

/-- Deterministic state trajectory `x^{(0)} = x₀`, `x^{(t+1)} = f(x^{(t)})`
(Eq. (6), `main.tex:195`). -/
def detStateSeq {n m : ℕ} (sys : DiscreteStateSpaceSystem n m)
    (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => sys.f (sys.detStateSeq x₀ t)

@[simp]
lemma detStateSeq_zero {n m : ℕ} (sys : DiscreteStateSpaceSystem n m) (x₀ : Fin n → ℝ) :
    sys.detStateSeq x₀ 0 = x₀ := by rfl

@[simp]
lemma detStateSeq_succ {n m : ℕ} (sys : DiscreteStateSpaceSystem n m) (x₀ : Fin n → ℝ) (t : ℕ) :
    sys.detStateSeq x₀ (t + 1) = sys.f (sys.detStateSeq x₀ t) := by rfl

/-- Deterministic measurement trajectory `y^{(t)} = h(x^{(t)})`
(Eq. (6), `main.tex:196`). -/
def detMeasSeq {n m : ℕ} (sys : DiscreteStateSpaceSystem n m)
    (x₀ : Fin n → ℝ) (t : ℕ) : Fin m → ℝ :=
  sys.h (sys.detStateSeq x₀ t)

@[simp]
lemma detMeasSeq_apply {n m : ℕ} (sys : DiscreteStateSpaceSystem n m) (x₀ : Fin n → ℝ) (t : ℕ) :
    sys.detMeasSeq x₀ t = sys.h (sys.detStateSeq x₀ t) := by rfl

/-- Deterministic trajectories coincide with noisy trajectories at zero noise. -/
theorem noisyStateSeq_zero_noise {n m : ℕ} (sys : DiscreteStateSpaceSystem n m)
    (x₀ : Fin n → ℝ) (t : ℕ) :
    sys.noisyStateSeq x₀ 0 (fun _ ↦ 0) t = sys.detStateSeq x₀ t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

end DiscreteStateSpaceSystem

/-- **Definition 2.1 (Activation function, `main.tex:84–86`)**: a function `σ : ℝ → [a, b]` that is
monotonically increasing with `lim_{z → -∞} σ(z) = a` and `lim_{z → ∞} σ(z) = b`. -/
def IsActivationFunction (a b : ℝ) (σ : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, σ z ∈ Icc a b) ∧ Monotone σ ∧ Tendsto σ atBot (𝓝 a) ∧ Tendsto σ atTop (𝓝 b)

lemma isActivationFunction_def (a b : ℝ) (σ : ℝ → ℝ) :
    IsActivationFunction a b σ ↔
      (∀ z : ℝ, σ z ∈ Icc a b) ∧ Monotone σ ∧ Tendsto σ atBot (𝓝 a) ∧ Tendsto σ atTop (𝓝 b) :=
  by rfl

/-- `[0, 1]`-valued activation function appearing in Theorem 2.8 (`main.tex:171`). -/
def IsUnitActivationFunction (σ : ℝ → ℝ) : Prop :=
  IsActivationFunction 0 1 σ

lemma isUnitActivationFunction_def (σ : ℝ → ℝ) :
    IsUnitActivationFunction σ ↔ IsActivationFunction 0 1 σ := by rfl

/-- When `a < b`, `IsActivationFunction a b σ` is equivalent to `NeuralNetwork.IsSquashingOn a b σ`.
-/
theorem isActivationFunction_iff_isSquashingOn {a b : ℝ} (hab : a < b) (σ : ℝ → ℝ) :
    IsActivationFunction a b σ ↔ NeuralNetwork.IsSquashingOn a b σ := by
  rw [isActivationFunction_def, NeuralNetwork.isSquashingOn_def]
  constructor
  · rintro ⟨_, hmono, hbot, htop⟩
    exact ⟨hab, hmono, hbot, htop⟩
  · intro hσ
    have hsq : NeuralNetwork.IsSquashingOn a b σ := (NeuralNetwork.isSquashingOn_def a b σ).mpr hσ
    exact ⟨hsq.mem_Icc, hσ.2.1, hσ.2.2.1, hσ.2.2.2⟩

/-- `IsUnitActivationFunction σ` is equivalent to `NeuralNetwork.IsSquashing σ`. -/
theorem isUnitActivationFunction_iff_isSquashing (σ : ℝ → ℝ) :
    IsUnitActivationFunction σ ↔ NeuralNetwork.IsSquashing σ := by
  rw [isUnitActivationFunction_def, isActivationFunction_iff_isSquashingOn zero_lt_one,
    NeuralNetwork.isSquashingOn_def, NeuralNetwork.isSquashing_def]

end StateSpaceAndActivation

/-! ### Section 2: Elman and Jordan Recurrent Neural Networks -/

section RecurrentArchitectures

/-- **Elman recurrent network (ERN)** for state estimation (Eq. (2), `main.tex:95–102`):
`a^{(t)} = σ(W_{ay} y^{(t)} + W_{aa} a^{(t-1)} + b_a)`, `x̂^{(t)} = W_{xa} a^{(t)} + b_x`. -/
@[ext]
structure ElmanRN (m hDim n : ℕ) where
  /-- Measurement-to-hidden weight matrix `W_{ay} ∈ ℝ^{hDim × m}`. -/
  W_ay : Matrix (Fin hDim) (Fin m) ℝ
  /-- Hidden-to-hidden recurrent weight matrix `W_{aa} ∈ ℝ^{hDim × hDim}`. -/
  W_aa : Matrix (Fin hDim) (Fin hDim) ℝ
  /-- Hidden-to-state readout matrix `W_{xa} ∈ ℝ^{n × hDim}`. -/
  W_xa : Matrix (Fin n) (Fin hDim) ℝ
  /-- Hidden bias `b_a ∈ ℝ^{hDim}`. -/
  b_a : Fin hDim → ℝ
  /-- Output bias `b_x ∈ ℝ^n`. -/
  b_x : Fin n → ℝ


namespace ElmanRN

/-- Single hidden-layer update `a^{(t)} = σ(W_{ay} y^{(t)} + W_{aa} a^{(t-1)} + b_a)`. -/
def stepHidden {m hDim n : ℕ} (net : ElmanRN m hDim n) (σ : ℝ → ℝ)
    (a_prev : Fin hDim → ℝ) (y : Fin m → ℝ) : Fin hDim → ℝ :=
  NeuralNetwork.multidimAct σ (net.W_ay.mulVec y + net.W_aa.mulVec a_prev + net.b_a)

/-- Output readout `x̂^{(t)} = W_{xa} a^{(t)} + b_x`. -/
def readout {m hDim n : ℕ} (net : ElmanRN m hDim n) (a : Fin hDim → ℝ) : Fin n → ℝ :=
  net.W_xa.mulVec a + net.b_x

@[simp]
lemma stepHidden_apply {m hDim n : ℕ} (net : ElmanRN m hDim n) (σ : ℝ → ℝ)
    (a_prev : Fin hDim → ℝ) (y : Fin m → ℝ) (i : Fin hDim) :
    net.stepHidden σ a_prev y i =
      σ ((net.W_ay.mulVec y) i + (net.W_aa.mulVec a_prev) i + net.b_a i) := by rfl

@[simp]
lemma readout_apply {m hDim n : ℕ} (net : ElmanRN m hDim n) (a : Fin hDim → ℝ) (j : Fin n) :
    net.readout a j = (net.W_xa.mulVec a) j + net.b_x j := by rfl

/-- Hidden-state trajectory of an ERN given initial hidden vector `a₀` and measurement sequence `y`.
-/
def rolloutHidden {m hDim n : ℕ} (net : ElmanRN m hDim n) (σ : ℝ → ℝ)
    (a₀ : Fin hDim → ℝ) (y : ℕ → Fin m → ℝ) : ℕ → Fin hDim → ℝ
  | 0 => a₀
  | t + 1 => net.stepHidden σ (net.rolloutHidden σ a₀ y t) (y (t + 1))

/-- Estimated state trajectory of an ERN (Eq. (2), `main.tex:98`). -/
def rollout {m hDim n : ℕ} (net : ElmanRN m hDim n) (σ : ℝ → ℝ)
    (a₀ : Fin hDim → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) : Fin n → ℝ :=
  net.readout (net.rolloutHidden σ a₀ y t)

end ElmanRN

/-- **Jordan recurrent network (JRN)** for state estimation (Eq. (3), `main.tex:107–114`):
`a^{(t)} = σ(W_{ay} y^{(t)} + W_{ax} x̂^{(t-1)} + b_a)`, `x̂^{(t)} = W_{xa} a^{(t)} + b_x`. -/
@[ext]
structure JordanRN (m hDim n : ℕ) where
  /-- Measurement-to-hidden weight matrix `W_{ay} ∈ ℝ^{hDim × m}`. -/
  W_ay : Matrix (Fin hDim) (Fin m) ℝ
  /-- Previous-estimate-to-hidden weight matrix `W_{ax} ∈ ℝ^{hDim × n}`. -/
  W_ax : Matrix (Fin hDim) (Fin n) ℝ
  /-- Hidden-to-state readout matrix `W_{xa} ∈ ℝ^{n × hDim}`. -/
  W_xa : Matrix (Fin n) (Fin hDim) ℝ
  /-- Hidden bias `b_a ∈ ℝ^{hDim}`. -/
  b_a : Fin hDim → ℝ
  /-- Output bias `b_x ∈ ℝ^n`. -/
  b_x : Fin n → ℝ


namespace JordanRN

/-- Single hidden-layer update `a^{(t)} = σ(W_{ay} y + W_{ax} x̂ + b_a)`. -/
def stepHidden {m hDim n : ℕ} (net : JordanRN m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) : Fin hDim → ℝ :=
  NeuralNetwork.multidimAct σ (net.W_ay.mulVec y + net.W_ax.mulVec x_prev + net.b_a)

/-- Single state-estimate update `x̂^{(t)} = W_{xa} σ(W_{ay} y + W_{ax} x̂ + b_a) + b_x`. -/
def step {m hDim n : ℕ} (net : JordanRN m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  net.W_xa.mulVec (net.stepHidden σ x_prev y) + net.b_x

lemma step_def {m hDim n : ℕ} (net : JordanRN m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) :
    net.step σ x_prev y =
      net.W_xa.mulVec
        (NeuralNetwork.multidimAct σ (net.W_ay.mulVec y + net.W_ax.mulVec x_prev + net.b_a)) +
      net.b_x := by rfl

/-- Recursive state-estimate rollout of a JRN from initial estimate `x̂₀` and measurement sequence
`y`, feeding `y (t + 1)` at step `t + 1` (Eq. (3), `main.tex:109–110`). -/
def rollout {m hDim n : ℕ} (net : JordanRN m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => net.step σ (net.rollout σ x₀ y t) (y (t + 1))

@[simp]
lemma rollout_zero {m hDim n : ℕ} (net : JordanRN m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) :
    net.rollout σ x₀ y 0 = x₀ := by rfl

@[simp]
lemma rollout_succ {m hDim n : ℕ} (net : JordanRN m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    net.rollout σ x₀ y (t + 1) = net.step σ (net.rollout σ x₀ y t) (y (t + 1)) := by rfl

end JordanRN

end RecurrentArchitectures

/-! ### Section 2: Function Classes, Density, and Ky Fan Metric -/

section FunctionClassesAndMetrics

/-- **Definition 2.2 (`main.tex:126–128`)**: `A^n`, the set of affine functions `ℝ^n → ℝ` of the
form `z ↦ w · z - b` for `w ∈ ℝ^n` and `b ∈ ℝ`. -/
def AffineFunClass (n : ℕ) : Set ((Fin n → ℝ) → ℝ) :=
  {A | ∃ (w : Fin n → ℝ) (b : ℝ), ∀ z : Fin n → ℝ, A z = dotProduct w z - b}

lemma mem_affineFunClass_iff {n : ℕ} {A : (Fin n → ℝ) → ℝ} :
    A ∈ AffineFunClass n ↔
      ∃ (w : Fin n → ℝ) (b : ℝ), ∀ z : Fin n → ℝ, A z = dotProduct w z - b := by rfl

/-- **Definition 2.3 (`main.tex:130–136`)**: `Σ^n(σ)`, the class of scalar single-hidden-layer
feedforward networks `z ↦ ∑_{j=1}^J θ_j σ(A_j(z))` with `A_j ∈ A^n`. -/
def SingleHiddenClass (n : ℕ) (σ : ℝ → ℝ) : Set ((Fin n → ℝ) → ℝ) :=
  {u | ∃ (J : ℕ) (θ : Fin J → ℝ) (A : Fin J → (Fin n → ℝ) → ℝ),
    (∀ j, A j ∈ AffineFunClass n) ∧ ∀ z : Fin n → ℝ, u z = ∑ j : Fin J, θ j * σ (A j z)}

lemma mem_singleHiddenClass_iff {n : ℕ} {σ : ℝ → ℝ} {u : (Fin n → ℝ) → ℝ} :
    u ∈ SingleHiddenClass n σ ↔
      ∃ (J : ℕ) (θ : Fin J → ℝ) (A : Fin J → (Fin n → ℝ) → ℝ),
        (∀ j, A j ∈ AffineFunClass n) ∧ ∀ z : Fin n → ℝ, u z = ∑ j : Fin J, θ j * σ (A j z) :=
  by rfl

/-- **Corollary 2.9 (`main.tex:174–177`)**: `Σ^{m, n}(σ)`, the vector-valued class of functions
`ℝ^m → ℝ^n` whose coordinate components lie in `Σ^m(σ)`. -/
def SingleHiddenVecClass (m n : ℕ) (σ : ℝ → ℝ) : Set ((Fin m → ℝ) → (Fin n → ℝ)) :=
  {u | ∀ l : Fin n, (fun z ↦ u z l) ∈ SingleHiddenClass m σ}

lemma mem_singleHiddenVecClass_iff {m n : ℕ} {σ : ℝ → ℝ} {u : (Fin m → ℝ) → (Fin n → ℝ)} :
    u ∈ SingleHiddenVecClass m n σ ↔ ∀ l : Fin n, (fun z ↦ u z l) ∈ SingleHiddenClass m σ :=
  by rfl

/-- `C^n`, the set of continuous functions `ℝ^n → ℝ` (`main.tex:141`). -/
def ContinuousFunClass (n : ℕ) : Set ((Fin n → ℝ) → ℝ) :=
  {g | Continuous g}

/-- `M^n`, the set of Borel-measurable functions `ℝ^n → ℝ` (`main.tex:141`). -/
def MeasurableFunClass (n : ℕ) : Set ((Fin n → ℝ) → ℝ) :=
  {g | Measurable g}

/-- `C^{m, n}`, the set of continuous functions `ℝ^m → ℝ^n` (`main.tex:176`). -/
def ContinuousVecFunClass (m n : ℕ) : Set ((Fin m → ℝ) → (Fin n → ℝ)) :=
  {g | Continuous g}

/-- `M^{m, n}`, the set of Borel-measurable functions `ℝ^m → ℝ^n` (`main.tex:176`). -/
def MeasurableVecFunClass (m n : ℕ) : Set ((Fin m → ℝ) → (Fin n → ℝ)) :=
  {g | Measurable g}

@[simp] lemma mem_continuousFunClass_iff {n : ℕ} {g : (Fin n → ℝ) → ℝ} :
    g ∈ ContinuousFunClass n ↔ Continuous g := by rfl

@[simp] lemma mem_measurableFunClass_iff {n : ℕ} {g : (Fin n → ℝ) → ℝ} :
    g ∈ MeasurableFunClass n ↔ Measurable g := by rfl

@[simp] lemma mem_continuousVecFunClass_iff {m n : ℕ} {g : (Fin m → ℝ) → (Fin n → ℝ)} :
    g ∈ ContinuousVecFunClass m n ↔ Continuous g := by rfl

@[simp] lemma mem_measurableVecFunClass_iff {m n : ℕ} {g : (Fin m → ℝ) → (Fin n → ℝ)} :
    g ∈ MeasurableVecFunClass m n ↔ Measurable g := by rfl

/-- **Definition 2.4 (`main.tex:145–147`)**: in a metric space `(X, ρ)`, a subset `U` is `ρ`-dense
in `T` if `∀ ε > 0, ∀ t ∈ T, ∃ u ∈ U, dist u t < ε`. -/
def IsRhoDense {X : Type*} [PseudoMetricSpace X] (U T : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ t ∈ T, ∃ u ∈ U, dist u t < ε

lemma isRhoDense_def {X : Type*} [PseudoMetricSpace X] (U T : Set X) :
    IsRhoDense U T ↔ ∀ ε : ℝ, 0 < ε → ∀ t ∈ T, ∃ u ∈ U, dist u t < ε := by rfl

/-- Compact-set uniform distance `ρ_K(g₁, g₂) = sup_{x ∈ K} |g₁(x) - g₂(x)|`
(Definition 2.5, `main.tex:152`). -/
def compactSupDist {n : ℕ} (K : Set (Fin n → ℝ)) (g₁ g₂ : (Fin n → ℝ) → ℝ) : ℝ :=
  sSup ((fun x ↦ |g₁ x - g₂ x|) '' K)

lemma compactSupDist_def {n : ℕ} (K : Set (Fin n → ℝ)) (g₁ g₂ : (Fin n → ℝ) → ℝ) :
    compactSupDist K g₁ g₂ = sSup ((fun x ↦ |g₁ x - g₂ x|) '' K) := by rfl

/-- **Definition 2.5 (`main.tex:149–154`)**: `U` is uniformly dense on compact domains in `C^n` if
for every compact `K ⊆ ℝ^n`, every `g ∈ C^n`, and every `ε > 0`, there exists `u ∈ U` with
`ρ_K(u, g) < ε` (and `∀ x ∈ K, |u x - g x| < ε`). -/
def IsUniformlyDenseOnCompacts {n : ℕ} (U : Set ((Fin n → ℝ) → ℝ)) : Prop :=
  ∀ K : Set (Fin n → ℝ), IsCompact K →
    ∀ ε : ℝ, 0 < ε → ∀ g ∈ ContinuousFunClass n,
      ∃ u ∈ U, compactSupDist K u g < ε ∧ ∀ x ∈ K, |u x - g x| < ε

lemma isUniformlyDenseOnCompacts_def {n : ℕ} (U : Set ((Fin n → ℝ) → ℝ)) :
    IsUniformlyDenseOnCompacts U ↔
      ∀ K : Set (Fin n → ℝ), IsCompact K →
        ∀ ε : ℝ, 0 < ε → ∀ g ∈ ContinuousFunClass n,
          ∃ u ∈ U, compactSupDist K u g < ε ∧ ∀ x ∈ K, |u x - g x| < ε := by rfl

/-- Vector-valued compact-set uniform distance `ρ_K(g₁, g₂) = sup_{x ∈ K} ‖g₁(x) - g₂(x)‖_∞`
(Corollary 2.9, `main.tex:176`). On `Fin n → ℝ`, `dist` is the `ℓ^∞` distance. -/
def compactSupDistVec {m n : ℕ} (K : Set (Fin m → ℝ))
    (g₁ g₂ : (Fin m → ℝ) → (Fin n → ℝ)) : ℝ :=
  sSup ((fun x ↦ dist (g₁ x) (g₂ x)) '' K)

lemma compactSupDistVec_def {m n : ℕ} (K : Set (Fin m → ℝ))
    (g₁ g₂ : (Fin m → ℝ) → (Fin n → ℝ)) :
    compactSupDistVec K g₁ g₂ = sSup ((fun x ↦ dist (g₁ x) (g₂ x)) '' K) := by rfl

/-- Vector-valued uniform density on compact domains in `C^{m, n}` (Corollary 2.9). -/
def IsUniformlyDenseOnCompactsVec {m n : ℕ} (U : Set ((Fin m → ℝ) → (Fin n → ℝ))) : Prop :=
  ∀ K : Set (Fin m → ℝ), IsCompact K →
    ∀ ε : ℝ, 0 < ε → ∀ g ∈ ContinuousVecFunClass m n,
      ∃ u ∈ U, compactSupDistVec K u g < ε ∧ ∀ x ∈ K, dist (u x) (g x) < ε

lemma isUniformlyDenseOnCompactsVec_def {m n : ℕ} (U : Set ((Fin m → ℝ) → (Fin n → ℝ))) :
    IsUniformlyDenseOnCompactsVec U ↔
      ∀ K : Set (Fin m → ℝ), IsCompact K →
        ∀ ε : ℝ, 0 < ε → ∀ g ∈ ContinuousVecFunClass m n,
          ∃ u ∈ U, compactSupDistVec K u g < ε ∧ ∀ x ∈ K, dist (u x) (g x) < ε := by rfl

/-- **Definition 2.6 (`main.tex:156–158`)**: `g₁, g₂` are `μ`-equivalent for a probability measure
`μ` on `(ℝ^n, B^n)` if `μ {x ∈ ℝ^n | g₁(x) = g₂(x)} = 1`. -/
def IsMuEquiv {n : ℕ} (μ : Measure (Fin n → ℝ)) (g₁ g₂ : (Fin n → ℝ) → ℝ) : Prop :=
  μ {x : Fin n → ℝ | g₁ x = g₂ x} = 1

lemma isMuEquiv_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (g₁ g₂ : (Fin n → ℝ) → ℝ) :
    IsMuEquiv μ g₁ g₂ ↔ μ {x : Fin n → ℝ | g₁ x = g₂ x} = 1 := by rfl

/-- **Definition 2.7 (`main.tex:160–166`)**: Ky Fan metric in measure
`ρ_μ(g₁, g₂) = inf {ε > 0 : μ {x ∈ ℝ^n : |g₁(x) - g₂(x)| > ε} < ε}`. -/
def rhoMu {n : ℕ} (μ : Measure (Fin n → ℝ)) (g₁ g₂ : (Fin n → ℝ) → ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ μ {x : Fin n → ℝ | ε < |g₁ x - g₂ x|} < ENNReal.ofReal ε}

lemma rhoMu_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (g₁ g₂ : (Fin n → ℝ) → ℝ) :
    rhoMu μ g₁ g₂ =
      sInf {ε : ℝ | 0 < ε ∧ μ {x : Fin n → ℝ | ε < |g₁ x - g₂ x|} < ENNReal.ofReal ε} := by rfl

/-- **Corollary 2.9 (`main.tex:176`)**: coordinate-sum measure metric
`ρ_μ^n(f, g) = ∑_{l=1}^n ρ_μ(f_l, g_l)`. -/
def rhoMuVec {m n : ℕ} (μ : Measure (Fin m → ℝ))
    (f g : (Fin m → ℝ) → (Fin n → ℝ)) : ℝ :=
  ∑ l : Fin n, rhoMu μ (fun x ↦ f x l) (fun x ↦ g x l)

lemma rhoMuVec_def {m n : ℕ} (μ : Measure (Fin m → ℝ)) (f g : (Fin m → ℝ) → (Fin n → ℝ)) :
    rhoMuVec μ f g = ∑ l : Fin n, rhoMu μ (fun x ↦ f x l) (fun x ↦ g x l) := by rfl

/-- `ρ_μ`-density of `U` in `M^n` (Theorem 2.8, `main.tex:171`). -/
def IsRhoMuDense {n : ℕ} (μ : Measure (Fin n → ℝ)) (U : Set ((Fin n → ℝ) → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ g ∈ MeasurableFunClass n, ∃ u ∈ U, rhoMu μ u g < ε

lemma isRhoMuDense_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (U : Set ((Fin n → ℝ) → ℝ)) :
    IsRhoMuDense μ U ↔ ∀ ε : ℝ, 0 < ε → ∀ g ∈ MeasurableFunClass n, ∃ u ∈ U, rhoMu μ u g < ε :=
  by rfl

/-- `ρ_μ^n`-density of `U` in `M^{m, n}` (Corollary 2.9, `main.tex:176`). -/
def IsRhoMuVecDense {m n : ℕ} (μ : Measure (Fin m → ℝ))
    (U : Set ((Fin m → ℝ) → (Fin n → ℝ))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ g ∈ MeasurableVecFunClass m n, ∃ u ∈ U, rhoMuVec μ u g < ε

lemma isRhoMuVecDense_def {m n : ℕ} (μ : Measure (Fin m → ℝ))
    (U : Set ((Fin m → ℝ) → (Fin n → ℝ))) :
    IsRhoMuVecDense μ U ↔
      ∀ ε : ℝ, 0 < ε → ∀ g ∈ MeasurableVecFunClass m n, ∃ u ∈ U, rhoMuVec μ u g < ε := by rfl

end FunctionClassesAndMetrics

/-! ### Section 2: `JRN^{m, n}(σ)` Class and General State Estimators -/

section JRNClassDefs

/-- **Definition 2.10 (`main.tex:183–187`)**: parameter tuple of a zero-outer-bias Jordan recurrent
neural network in `JRN^{m, n}(σ)` with state dimension `n`, measurement dimension `m`, and hidden
dimension `hDim`:
`x^{(t+1)} = W_{xa} σ(W_{ay} y^{(t)} + W_{ax} x^{(t)} - b)`. -/
@[ext]
structure JordanRNParam (m hDim n : ℕ) where
  /-- State-to-hidden weight matrix `W_{ax} ∈ ℝ^{hDim × n}`. -/
  W_ax : Matrix (Fin hDim) (Fin n) ℝ
  /-- Measurement-to-hidden weight matrix `W_{ay} ∈ ℝ^{hDim × m}`. -/
  W_ay : Matrix (Fin hDim) (Fin m) ℝ
  /-- Hidden-to-state readout weight matrix `W_{xa} ∈ ℝ^{n × hDim}`. -/
  W_xa : Matrix (Fin n) (Fin hDim) ℝ
  /-- Hidden-layer bias `b ∈ ℝ^{hDim}` (subtracted inside `σ`). -/
  b : Fin hDim → ℝ


namespace JordanRNParam

/-- Single-step map `(x, y) ↦ W_{xa} σ(W_{ay} y + W_{ax} x - b)` of a `JordanRNParam`
(Definition 2.10, `main.tex:185`). -/
def step {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  net.W_xa.mulVec (NeuralNetwork.multidimAct σ (net.W_ay.mulVec y + net.W_ax.mulVec x - net.b))

lemma step_def {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    net.step σ x y =
      net.W_xa.mulVec
        (NeuralNetwork.multidimAct σ (net.W_ay.mulVec y + net.W_ax.mulVec x - net.b)) := by rfl

/-- Recursive state-estimate rollout `x̂^{(0)} = x̂₀`,
`x̂^{(t+1)} = W_{xa} σ(W_{ay} y^{(t)} + W_{ax} x̂^{(t)} - b)` (`main.tex:206, 221`). -/
def rollout {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => net.step σ (net.rollout σ x₀ y t) (y t)

@[simp]
lemma rollout_zero {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) :
    net.rollout σ x₀ y 0 = x₀ := by rfl

@[simp]
lemma rollout_succ {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    net.rollout σ x₀ y (t + 1) = net.step σ (net.rollout σ x₀ y t) (y t) := by rfl

/-- Canonical realization of `JordanRNParam` as a `NeuralNetwork.ANN.singleHiddenLayerMulti`
acting on concatenated inputs `Fin.append x y : Fin (n + m) → ℝ`. -/
@[expose]
def toANN {m hDim n : ℕ} (net : JordanRNParam m hDim n) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayerMulti
    (Matrix.of fun k i ↦ Fin.addCases (fun a ↦ net.W_ax k a) (fun b ↦ net.W_ay k b) i)
    (-net.b)
    net.W_xa

/-- Realization of `net.toANN` on `Fin.append x y` equals `net.step σ x y`. -/
theorem realize_toANN {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    net.toANN.realize σ (Fin.append x y) = net.step σ x y := by
  dsimp only [toANN]
  rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti, step_def]
  ext j
  simp only [Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply, Pi.sub_apply,
    Pi.add_apply, Pi.neg_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [Fin.sum_univ_add]
  have h1 :
      ∑ i : Fin n,
          (Matrix.of fun k' i' ↦ Fin.addCases (net.W_ax k') (net.W_ay k') i') k (Fin.castAdd m i) *
            Fin.append x y (Fin.castAdd m i) =
        ∑ i : Fin n, net.W_ax k i * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.addCases_left, Fin.append_left]
  have h2 :
      ∑ i : Fin m,
          (Matrix.of fun k' i' ↦ Fin.addCases (net.W_ax k') (net.W_ay k') i') k (Fin.natAdd n i) *
            Fin.append x y (Fin.natAdd n i) =
        ∑ i : Fin m, net.W_ay k i * y i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.addCases_right, Fin.append_right]
  rw [h1, h2]
  ring

/-- Embed `JordanRNParam` into `JordanRN` with `b_a = -b` and `b_x = 0`. -/
def toJordanRN {m hDim n : ℕ} (net : JordanRNParam m hDim n) : JordanRN m hDim n where
  W_ay := net.W_ay
  W_ax := net.W_ax
  W_xa := net.W_xa
  b_a := -net.b
  b_x := 0

theorem toJordanRN_step {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    net.toJordanRN.step σ x y = net.step σ x y := by
  ext j
  simp [toJordanRN, JordanRN.step_def, step_def, sub_eq_add_neg]

theorem toJordanRN_rollout {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    net.toJordanRN.rollout σ x₀ y t = net.rollout σ x₀ (fun s ↦ y (s + 1)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [JordanRN.rollout_succ, rollout_succ, ih, toJordanRN_step]

theorem toJordanRN_rollout_shift {m hDim n : ℕ} (net : JordanRNParam m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    net.toJordanRN.rollout σ x₀ (fun s ↦ y (s - 1)) t = net.rollout σ x₀ y t := by
  rw [toJordanRN_rollout]
  rfl

end JordanRNParam

/-- **Definition 2.10 (`main.tex:183–187`)**: `JRN^{m, n}(σ)`, the class of state-update maps
`ℝ^n × ℝ^m → ℝ^n` realized by zero-outer-bias Jordan recurrent neural networks. -/
def JRNClass (m n : ℕ) (σ : ℝ → ℝ) : Set ((Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) :=
  {G | ∃ (hDim : ℕ) (net : JordanRNParam m hDim n), ∀ p, G p = net.step σ p.1 p.2}

lemma mem_jrnClass_iff {m n : ℕ} {σ : ℝ → ℝ} {G : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} :
    G ∈ JRNClass m n σ ↔
      ∃ (hDim : ℕ) (net : JordanRNParam m hDim n), ∀ p, G p = net.step σ p.1 p.2 := by rfl

/-- Recursive state estimator rollout `x̄^{(0)} = x̄₀`, `x̄^{(t+1)} = F(x̄^{(t)}, y^{(t)})`
(Theorem 2.11, `main.tex:191`). -/
def estimatorRollout {n m : ℕ} (F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (xbar₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => xbar₀
  | t + 1 => F (estimatorRollout F xbar₀ y t, y t)

@[simp]
lemma estimatorRollout_zero {n m : ℕ} (F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (xbar₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) :
    estimatorRollout F xbar₀ y 0 = xbar₀ := by rfl

@[simp]
lemma estimatorRollout_succ {n m : ℕ} (F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (xbar₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    estimatorRollout F xbar₀ y (t + 1) = F (estimatorRollout F xbar₀ y t, y t) := by rfl

end JRNClassDefs

/-! ### Section 3: Elman LSTM (ELSTM) and Jordan LSTM (JLSTM) -/

section LSTMArchitectures

/-- **Elman LSTM (ELSTM)** for state estimation (Section 3, Eq. (8), `main.tex:239–251`):
built directly on the canonical `NeuralNetwork.LstmCell m hDim` (for the four gates and cell/hidden
updates) composed with an affine readout `NeuralNetwork.AffineLayer hDim n`. -/
@[ext]
structure ElmanLSTM (m hDim n : ℕ) where
  /-- Core LSTM cell mapping `(y^{(t)}, a^{(t-1)}, c^{(t-1)})` to `(a^{(t)}, c^{(t)})`. -/
  cell : NeuralNetwork.LstmCell m hDim
  /-- Affine readout `x̂^{(t)} = W_{xa} a^{(t)} + b_x`. -/
  readout : NeuralNetwork.AffineLayer hDim n


namespace ElmanLSTM

/-- Single ELSTM step with recurrent activation `σ` (Eq. (8), `main.tex:241–247`), returning
`(a^{(t)}, c^{(t)}, x̂^{(t)})`. When `σ = Real.sigmoid` (§4, `main.tex:285`), the `(a, c)` update
matches `NeuralNetwork.LstmCell.step`. -/
def step {m hDim n : ℕ} (net : ElmanLSTM m hDim n) (σ : ℝ → ℝ)
    (a_prev c_prev : Fin hDim → ℝ) (y : Fin m → ℝ) :
    (Fin hDim → ℝ) × (Fin hDim → ℝ) × (Fin n → ℝ) :=
  let f_g := net.cell.forgetGate.eval σ y a_prev
  let i_g := net.cell.inputGate.eval σ y a_prev
  let o_g := net.cell.outputGate.eval σ y a_prev
  let c_tilde := net.cell.cellGate.eval Real.tanh y a_prev
  let c_next : Fin hDim → ℝ := fun k ↦ f_g k * c_prev k + i_g k * c_tilde k
  let a_next : Fin hDim → ℝ := fun k ↦ o_g k * Real.tanh (c_next k)
  (a_next, c_next, net.readout.eval a_next)

/-- When `σ = Real.sigmoid`, the `(a, c)` update of `ElmanLSTM.step` coincides identically with
`NeuralNetwork.LstmCell.step`. -/
theorem step_sigmoid_eq_lstmCell {m hDim n : ℕ} (net : ElmanLSTM m hDim n)
    (a_prev c_prev : Fin hDim → ℝ) (y : Fin m → ℝ) :
    let res := net.step Real.sigmoid a_prev c_prev y
    (res.1, res.2.1) = net.cell.step y (a_prev, c_prev) := by
  ext k <;> rfl

end ElmanLSTM

/-- **Jordan LSTM (JLSTM)** for state estimation (Section 3, Eq. (9), `main.tex:254–266`):
output-to-hidden recurrent connections feed the previous state estimate `x̂^{(t-1)} ∈ ℝ^n` into the
forget, input, output, and candidate-cell gates. -/
@[ext]
structure JordanLSTM (m hDim n : ℕ) where
  /-- Forget gate weights and bias `(W_{fy}, W_{fx}, b_f)`. -/
  W_fy : Matrix (Fin hDim) (Fin m) ℝ
  /-- Forget gate previous-estimate weight matrix `W_{fx} ∈ ℝ^{hDim × n}`. -/
  W_fx : Matrix (Fin hDim) (Fin n) ℝ
  /-- Forget gate bias `b_f ∈ ℝ^{hDim}`. -/
  b_f : Fin hDim → ℝ
  /-- Input gate measurement weight matrix `W_{iy} ∈ ℝ^{hDim × m}`. -/
  W_iy : Matrix (Fin hDim) (Fin m) ℝ
  /-- Input gate previous-estimate weight matrix `W_{ix} ∈ ℝ^{hDim × n}`. -/
  W_ix : Matrix (Fin hDim) (Fin n) ℝ
  /-- Input gate bias `b_i ∈ ℝ^{hDim}`. -/
  b_i : Fin hDim → ℝ
  /-- Output gate measurement weight matrix `W_{oy} ∈ ℝ^{hDim × m}`. -/
  W_oy : Matrix (Fin hDim) (Fin m) ℝ
  /-- Output gate previous-estimate weight matrix `W_{ox} ∈ ℝ^{hDim × n}`. -/
  W_ox : Matrix (Fin hDim) (Fin n) ℝ
  /-- Output gate bias `b_o ∈ ℝ^{hDim}`. -/
  b_o : Fin hDim → ℝ
  /-- Candidate-cell measurement weight matrix `W_{\tilde{c}y} ∈ ℝ^{hDim × m}`. -/
  W_cy : Matrix (Fin hDim) (Fin m) ℝ
  /-- Candidate-cell previous-estimate weight matrix `W_{\tilde{c}x} ∈ ℝ^{hDim × n}`. -/
  W_cx : Matrix (Fin hDim) (Fin n) ℝ
  /-- Candidate-cell bias `b_{\tilde{c}} ∈ ℝ^{hDim}`. -/
  b_c : Fin hDim → ℝ
  /-- Hidden-to-state readout weight matrix `W_{xa} ∈ ℝ^{n × hDim}`. -/
  W_xa : Matrix (Fin n) (Fin hDim) ℝ
  /-- Hidden-to-state readout bias `b_x ∈ ℝ^n`. -/
  b_x : Fin n → ℝ


namespace JordanLSTM

/-- Forget gate vector `f^{(t)} = σ(W_{fy} y + W_{fx} x̂ + b_f)` (Eq. (9), `main.tex:256`). -/
def forgetGate {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) : Fin hDim → ℝ :=
  NeuralNetwork.multidimAct σ (net.W_fy.mulVec y + net.W_fx.mulVec x_prev + net.b_f)

/-- Input gate vector `i^{(t)} = σ(W_{iy} y + W_{ix} x̂ + b_i)` (Eq. (9), `main.tex:257`). -/
def inputGate {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) : Fin hDim → ℝ :=
  NeuralNetwork.multidimAct σ (net.W_iy.mulVec y + net.W_ix.mulVec x_prev + net.b_i)

/-- Output gate vector `o^{(t)} = σ(W_{oy} y + W_{ox} x̂ + b_o)` (Eq. (9), `main.tex:258`). -/
def outputGate {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) : Fin hDim → ℝ :=
  NeuralNetwork.multidimAct σ (net.W_oy.mulVec y + net.W_ox.mulVec x_prev + net.b_o)

/-- Candidate cell vector `c̃^{(t)} = tanh(W_{cy} y + W_{cx} x̂ + b_c)` (Eq. (9), `main.tex:259`).
-/
def candCell {m hDim n : ℕ} (net : JordanLSTM m hDim n)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) : Fin hDim → ℝ :=
  NeuralNetwork.multidimAct Real.tanh (net.W_cy.mulVec y + net.W_cx.mulVec x_prev + net.b_c)

@[simp]
lemma forgetGate_apply {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) (k : Fin hDim) :
    net.forgetGate σ x_prev y k =
      σ ((net.W_fy.mulVec y) k + (net.W_fx.mulVec x_prev) k + net.b_f k) := by rfl

@[simp]
lemma inputGate_apply {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) (k : Fin hDim) :
    net.inputGate σ x_prev y k =
      σ ((net.W_iy.mulVec y) k + (net.W_ix.mulVec x_prev) k + net.b_i k) := by rfl

@[simp]
lemma outputGate_apply {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) (k : Fin hDim) :
    net.outputGate σ x_prev y k =
      σ ((net.W_oy.mulVec y) k + (net.W_ox.mulVec x_prev) k + net.b_o k) := by rfl

@[simp]
lemma candCell_apply {m hDim n : ℕ} (net : JordanLSTM m hDim n)
    (x_prev : Fin n → ℝ) (y : Fin m → ℝ) (k : Fin hDim) :
    net.candCell x_prev y k =
      Real.tanh ((net.W_cy.mulVec y) k + (net.W_cx.mulVec x_prev) k + net.b_c k) := by rfl

/-- Updated cell state `c^{(t)} = f^{(t)} ⊙ c^{(t-1)} + i^{(t)} ⊙ c̃^{(t)}`
(Eq. (9), `main.tex:260`). -/
def stepCell {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (c_prev : Fin hDim → ℝ) (y : Fin m → ℝ) : Fin hDim → ℝ :=
  fun k ↦ net.forgetGate σ x_prev y k * c_prev k +
    net.inputGate σ x_prev y k * net.candCell x_prev y k

/-- Updated hidden state `a^{(t)} = o^{(t)} ⊙ tanh(c^{(t)})` (Eq. (9), `main.tex:261`). -/
def stepHidden {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (c_prev : Fin hDim → ℝ) (y : Fin m → ℝ) : Fin hDim → ℝ :=
  fun k ↦ net.outputGate σ x_prev y k * Real.tanh (net.stepCell σ x_prev c_prev y k)

/-- Updated state estimate `x̂^{(t)} = W_{xa} a^{(t)} + b_x` (Eq. (9), `main.tex:262`). -/
def stepOut {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (c_prev : Fin hDim → ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  net.W_xa.mulVec (net.stepHidden σ x_prev c_prev y) + net.b_x

@[simp]
lemma stepCell_apply {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (c_prev : Fin hDim → ℝ) (y : Fin m → ℝ) (k : Fin hDim) :
    net.stepCell σ x_prev c_prev y k =
      net.forgetGate σ x_prev y k * c_prev k +
        net.inputGate σ x_prev y k * net.candCell x_prev y k := by rfl

@[simp]
lemma stepHidden_apply {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (c_prev : Fin hDim → ℝ) (y : Fin m → ℝ) (k : Fin hDim) :
    net.stepHidden σ x_prev c_prev y k =
      net.outputGate σ x_prev y k * Real.tanh (net.stepCell σ x_prev c_prev y k) := by rfl

lemma stepOut_def {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x_prev : Fin n → ℝ) (c_prev : Fin hDim → ℝ) (y : Fin m → ℝ) :
    net.stepOut σ x_prev c_prev y =
      net.W_xa.mulVec (net.stepHidden σ x_prev c_prev y) + net.b_x := by rfl

/-- Joint `(x̂^{(t)}, c^{(t)})` rollout of a JLSTM from initial estimate `x̂₀` and initial cell
state `c₀` along measurement sequence `y`, feeding `y (t + 1)` at step `t + 1`
(Eq. (9), `main.tex:256–262`). -/
def rolloutPair {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (c₀ : Fin hDim → ℝ) (y : ℕ → Fin m → ℝ) :
    ℕ → (Fin n → ℝ) × (Fin hDim → ℝ)
  | 0 => (x₀, c₀)
  | t + 1 =>
    let prev := net.rolloutPair σ x₀ c₀ y t
    (net.stepOut σ prev.1 prev.2 (y (t + 1)), net.stepCell σ prev.1 prev.2 (y (t + 1)))

@[simp]
lemma rolloutPair_zero {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (c₀ : Fin hDim → ℝ) (y : ℕ → Fin m → ℝ) :
    net.rolloutPair σ x₀ c₀ y 0 = (x₀, c₀) := by rfl

@[simp]
lemma rolloutPair_succ {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (c₀ : Fin hDim → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    net.rolloutPair σ x₀ c₀ y (t + 1) =
      (net.stepOut σ (net.rolloutPair σ x₀ c₀ y t).1
         (net.rolloutPair σ x₀ c₀ y t).2 (y (t + 1)),
       net.stepCell σ (net.rolloutPair σ x₀ c₀ y t).1
         (net.rolloutPair σ x₀ c₀ y t).2 (y (t + 1))) :=
  by rfl

/-- State-estimate rollout `x̂^{(t)}` of a JLSTM. -/
def rollout {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (c₀ : Fin hDim → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) : Fin n → ℝ :=
  (net.rolloutPair σ x₀ c₀ y t).1

@[simp]
lemma rollout_zero {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (c₀ : Fin hDim → ℝ) (y : ℕ → Fin m → ℝ) :
    net.rollout σ x₀ c₀ y 0 = x₀ := by rfl

lemma rollout_def {m hDim n : ℕ} (net : JordanLSTM m hDim n) (σ : ℝ → ℝ)
    (x₀ : Fin n → ℝ) (c₀ : Fin hDim → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    net.rollout σ x₀ c₀ y t = (net.rolloutPair σ x₀ c₀ y t).1 := by rfl

end JordanLSTM

end LSTMArchitectures

/-! ### Section 4: Minimum-Variance Loss and Normalized Mean Square Error -/

section EvaluationMetrics

/-- Per-step minimum variance loss `J^{(t)} = (1 / n) ∑_{i=1}^n (x_i - x̂_i)^2`
(Section 4, Eq. (10), `main.tex:289`). -/
def mseLoss {n : ℕ} (x xhat : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (x i - xhat i) ^ 2

/-- Average test error at time `t` over `m_test` test sequences and `n` state coordinates
(Section 4, Eq. (11), `main.tex:302`). -/
def avgErrorAt {m_test n : ℕ} (x xhat : Fin m_test → Fin n → ℝ) : ℝ :=
  (1 / ((m_test : ℝ) * (n : ℝ))) * ∑ k : Fin m_test, ∑ i : Fin n, (x k i - xhat k i) ^ 2

/-- Normalized mean square error (NMSE) over `m_test` test sequences, `T` time-steps, and `n`
state coordinates (Section 4, Eq. (12), `main.tex:307`). -/
def nmse {m_test T n : ℕ} (x xhat : Fin m_test → Fin T → Fin n → ℝ) : ℝ :=
  (1 / ((m_test : ℝ) * (n : ℝ) * (T : ℝ))) *
    ∑ k : Fin m_test, ∑ j : Fin T, ∑ i : Fin n, (x k j i - xhat k j i) ^ 2

theorem mseLoss_nonneg {n : ℕ} (x xhat : Fin n → ℝ) : 0 ≤ mseLoss x xhat := by
  dsimp [mseLoss]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem avgErrorAt_nonneg {m_test n : ℕ} (x xhat : Fin m_test → Fin n → ℝ) :
    0 ≤ avgErrorAt x xhat := by
  dsimp [avgErrorAt]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem nmse_nonneg {m_test T n : ℕ} (x xhat : Fin m_test → Fin T → Fin n → ℝ) :
    0 ≤ nmse x xhat := by
  dsimp [nmse]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `nmse` equals the time average of `avgErrorAt` across the `T` time steps. -/
theorem nmse_eq_avg_avgErrorAt {m_test T n : ℕ} (x xhat : Fin m_test → Fin T → Fin n → ℝ) :
    nmse x xhat = (1 / (T : ℝ)) * ∑ j : Fin T, avgErrorAt (fun k ↦ x k j) (fun k ↦ xhat k j) := by
  dsimp [nmse, avgErrorAt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  ring

end EvaluationMetrics

attribute [nolint defsWithUnderscore]
  DiscreteStateSpaceSystem.f DiscreteStateSpaceSystem.h
  DiscreteStateSpaceSystem.noisyStateSeq DiscreteStateSpaceSystem.noisyMeasSeq
  DiscreteStateSpaceSystem.detStateSeq DiscreteStateSpaceSystem.detMeasSeq
  IsActivationFunction IsUnitActivationFunction
  ElmanRN.W_ay ElmanRN.W_aa ElmanRN.W_xa ElmanRN.b_a ElmanRN.b_x
  ElmanRN.stepHidden ElmanRN.readout ElmanRN.rolloutHidden ElmanRN.rollout
  JordanRN.W_ay JordanRN.W_ax JordanRN.W_xa JordanRN.b_a JordanRN.b_x
  JordanRN.stepHidden JordanRN.step JordanRN.rollout
  AffineFunClass SingleHiddenClass SingleHiddenVecClass
  ContinuousFunClass MeasurableFunClass ContinuousVecFunClass MeasurableVecFunClass
  IsRhoDense compactSupDist IsUniformlyDenseOnCompacts
  compactSupDistVec IsUniformlyDenseOnCompactsVec
  IsMuEquiv rhoMu rhoMuVec IsRhoMuDense IsRhoMuVecDense
  JordanRNParam.W_ax JordanRNParam.W_ay JordanRNParam.W_xa JordanRNParam.b
  JordanRNParam.step JordanRNParam.rollout JordanRNParam.toANN JordanRNParam.toJordanRN
  JRNClass estimatorRollout
  ElmanLSTM.cell ElmanLSTM.readout ElmanLSTM.step
  JordanLSTM.W_fy JordanLSTM.W_fx JordanLSTM.b_f
  JordanLSTM.W_iy JordanLSTM.W_ix JordanLSTM.b_i
  JordanLSTM.W_oy JordanLSTM.W_ox JordanLSTM.b_o
  JordanLSTM.W_cy JordanLSTM.W_cx JordanLSTM.b_c
  JordanLSTM.W_xa JordanLSTM.b_x
  JordanLSTM.forgetGate JordanLSTM.inputGate JordanLSTM.outputGate JordanLSTM.candCell
  JordanLSTM.stepCell JordanLSTM.stepHidden JordanLSTM.stepOut
  JordanLSTM.rolloutPair JordanLSTM.rollout
  mseLoss avgErrorAt nmse

end Papers.arxiv_2502_04518
