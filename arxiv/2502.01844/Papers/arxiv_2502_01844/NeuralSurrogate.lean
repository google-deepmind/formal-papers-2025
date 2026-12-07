module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Garcia, Nicole LoGiudice, Robert
   Parker, Russell Bent, "Transient Stability-Constrained OPF: Neural Network Surrogate Models
   and Pricing Stability", arXiv:2502.01844 (v1), https://arxiv.org/abs/2502.01844v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2502_01844.ProblemFormulation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Neural Network Surrogate Representation (`arXiv:2502.01844`, Section II-B & Section V-D)

Formalizes the explicit neural network representation and binary classifier architecture of Garcia,
LoGiudice, Parker, and Bent (`arXiv:2502.01844`, Section II-B and Section V-D):

1. **Explicit algebraic NN constraints (Section II-B Eqs. (4a)–(5))**:
   `ExplicitMlpNetwork` with `hiddenCount` hidden layers (`hiddenCount + 1` affine layers),
   direct bridge to `TauCeti.Neuromanifold.MLPSpec`, intermediate-variable existential
   feasibility `ExplicitMlpNetwork.IsExplicitNnFeasible`, exact equivalence
   `isExplicitNnFeasible_iff_le_realize`, and TSC-OPF feasibility equivalence
   `isExplicitTscOpfFeasible_iff_isTscOpfFeasible`.
2. **Smoothness of MLP realizations and activation functions**:
   `contDiff_mlpSpec_realize`, `differentiable_mlpSpec_realize`, `contDiff_tanh`, and
   `contDiff_softplus`.
3. **Section V-D 2-hidden-layer `tanh`–`softplus`–`sigmoid` binary classifier**:
   `SectionVClassifier` (`128` hidden neurons in `parameterCount_128`), `[0, 1]` range bounds
   `eval_pos` and `eval_lt_one`, `ContDiff ℝ ⊤` regularity, parameter count formula
   `parameterCount`, and logit threshold equivalence `le_eval_iff_logit`.

## Main declarations

- `Papers.arxiv_2502_01844.ExplicitMlpNetwork`,
  `Papers.arxiv_2502_01844.ExplicitMlpNetwork.toMlpSpec`,
  `Papers.arxiv_2502_01844.ExplicitMlpNetwork.toMlpParameters`,
  `Papers.arxiv_2502_01844.ExplicitMlpNetwork.realize`,
  `Papers.arxiv_2502_01844.ExplicitMlpNetwork.IsExplicitNnFeasible`,
  `Papers.arxiv_2502_01844.isExplicitNnFeasible_iff_le_realize`,
  `Papers.arxiv_2502_01844.IsExplicitTscOpfFeasible`,
  `Papers.arxiv_2502_01844.isExplicitTscOpfFeasible_iff_isTscOpfFeasible`.
- `Papers.arxiv_2502_01844.contDiff_mlpSpec_realize`,
  `Papers.arxiv_2502_01844.differentiable_mlpSpec_realize`,
  `Papers.arxiv_2502_01844.contDiff_tanh`,
  `Papers.arxiv_2502_01844.contDiff_softplus`.
- `Papers.arxiv_2502_01844.SectionVClassifier`,
  `Papers.arxiv_2502_01844.SectionVClassifier.eval`,
  `Papers.arxiv_2502_01844.SectionVClassifier.eval_pos`,
  `Papers.arxiv_2502_01844.SectionVClassifier.eval_lt_one`,
  `Papers.arxiv_2502_01844.SectionVClassifier.contDiff`,
  `Papers.arxiv_2502_01844.SectionVClassifier.le_eval_iff_logit`,
  `Papers.arxiv_2502_01844.SectionVClassifier.parameterCount`.

## Source correspondence

- `Main.tex` (`arXiv:2502.01844`):
  - Section II-B: explicit
    layer-by-layer affine and element-wise activation representation of the NN surrogate in
    TSC-OPF.
  - Section V-D: 2-hidden-layer architecture with `128` hidden neurons,
    `Real.tanh` hidden layer 1, `Real.softplus` hidden layer 2, scalar `Real.sigmoid` output
    layer, and parameter count.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2502_01844

/-! ### 1. Explicit Algebraic NN Representation and `MLPSpec` Bridge -/

/-- Explicit neural network specification with `hiddenCount` hidden layers (`κ = hiddenCount + 1`
affine transformations), layer widths `width`, hidden activations `activation`, weights `weights`,
and biases `biases`. -/
@[ext]
structure ExplicitMlpNetwork (hiddenCount : ℕ) where
  /-- Layer widths `β_0, ..., β_{κ}` for `κ = hiddenCount + 1`. -/
  width : Fin (hiddenCount + 2) → ℕ
  /-- Element-wise scalar activation `σ_k` for hidden layer `k + 1` (`0 ≤ k < hiddenCount`). -/
  activation : Fin hiddenCount → ℝ → ℝ
  /-- Weight matrix `W^{(k+1)} ∈ ℝ^{β_{k+1} × β_k}` for affine layer `k`. -/
  weights : (k : Fin (hiddenCount + 1)) →
    Matrix (Fin (width k.succ)) (Fin (width k.castSucc)) ℝ
  /-- Bias vector `b^{(k+1)} ∈ ℝ^{β_{k+1}}` for affine layer `k`. -/
  biases : (k : Fin (hiddenCount + 1)) → Fin (width k.succ) → ℝ

namespace ExplicitMlpNetwork

variable {hiddenCount : ℕ}

/-- Canonical conversion of `ExplicitMlpNetwork` to `TauCeti.Neuromanifold.MLPSpec`. -/
@[expose] def toMlpSpec (net : ExplicitMlpNetwork hiddenCount) :
    TauCeti.Neuromanifold.MLPSpec ℝ (hiddenCount + 1) where
  width := net.width
  activation := net.activation

/-- Definitional unfolding of `ExplicitMlpNetwork.toMlpSpec`. -/
theorem toMlpSpec_def (net : ExplicitMlpNetwork hiddenCount) :
    net.toMlpSpec = { width := net.width, activation := net.activation }  := by rfl

@[simp, grind =]
theorem toMlpSpec_width (net : ExplicitMlpNetwork hiddenCount) :
    net.toMlpSpec.width = net.width  := by rfl

@[simp, grind =]
theorem toMlpSpec_activation (net : ExplicitMlpNetwork hiddenCount) :
    net.toMlpSpec.activation = net.activation  := by rfl

/-- Canonical parameter tuple in `net.toMlpSpec.Parameters`. -/
def toMlpParameters (net : ExplicitMlpNetwork hiddenCount) :
    net.toMlpSpec.Parameters :=
  fun k ↦ (net.weights k, net.biases k)

/-- Definitional unfolding of `ExplicitMlpNetwork.toMlpParameters`. -/
theorem toMlpParameters_def (net : ExplicitMlpNetwork hiddenCount) :
    net.toMlpParameters = fun k ↦ (net.weights k, net.biases k)  := by rfl

@[simp, grind =]
theorem toMlpParameters_apply (net : ExplicitMlpNetwork hiddenCount)
    (k : Fin (hiddenCount + 1)) :
    net.toMlpParameters k = (net.weights k, net.biases k)  := by rfl

/-- Realized pre-activation output vector `y^{(κ)} ∈ ℝ^{β_κ}` of `net` on input `x₀`. -/
def realize (net : ExplicitMlpNetwork hiddenCount) (x₀ : Fin (net.width 0) → ℝ) :
    Fin (net.width (Fin.last (hiddenCount + 1))) → ℝ :=
  net.toMlpSpec.realize net.toMlpParameters x₀

/-- Definitional unfolding of `ExplicitMlpNetwork.realize`. -/
theorem realize_def (net : ExplicitMlpNetwork hiddenCount) (x₀ : Fin (net.width 0) → ℝ) :
    net.realize x₀ = net.toMlpSpec.realize net.toMlpParameters x₀  := by rfl

/-- Explicit algebraic NN constraint feasibility (Section II-B Eqs. (4a)–(5)):
existence of intermediate post-activation vectors `x^{(k)}` and pre-activation vectors `y^{(k+1)}`
satisfying the layerwise affine and activation equations together with `y^{(κ)} ≥ c`. -/
def IsExplicitNnFeasible (net : ExplicitMlpNetwork hiddenCount)
    (x₀ : Fin (net.width 0) → ℝ)
    (c : Fin (net.width (Fin.last (hiddenCount + 1))) → ℝ) : Prop :=
  ∃ (x : (k : Fin (hiddenCount + 1)) → Fin (net.width k.castSucc) → ℝ)
    (y : (k : Fin (hiddenCount + 1)) → Fin (net.width k.succ) → ℝ),
    x 0 = x₀ ∧
    (∀ k : Fin (hiddenCount + 1), y k = net.weights k *ᵥ x k + net.biases k) ∧
    (∀ k : Fin hiddenCount,
      x k.succ = fun row ↦ net.activation k (y k.castSucc row)) ∧
    (∀ rIdx, c rIdx ≤ y (Fin.last hiddenCount) rIdx)

/-- Definitional unfolding of `ExplicitMlpNetwork.IsExplicitNnFeasible`. -/
theorem isExplicitNnFeasible_def (net : ExplicitMlpNetwork hiddenCount)
    (x₀ : Fin (net.width 0) → ℝ)
    (c : Fin (net.width (Fin.last (hiddenCount + 1))) → ℝ) :
    net.IsExplicitNnFeasible x₀ c =
      (∃ (x : (k : Fin (hiddenCount + 1)) → Fin (net.width k.castSucc) → ℝ)
         (y : (k : Fin (hiddenCount + 1)) → Fin (net.width k.succ) → ℝ),
        x 0 = x₀ ∧
        (∀ k : Fin (hiddenCount + 1), y k = net.weights k *ᵥ x k + net.biases k) ∧
        (∀ k : Fin hiddenCount,
          x k.succ = fun row ↦ net.activation k (y k.castSucc row)) ∧
        (∀ rIdx, c rIdx ≤ y (Fin.last hiddenCount) rIdx))  := by rfl

end ExplicitMlpNetwork

/-- Exact equivalence between the explicit algebraic NN constraint system
Eqs. (4a)–(5) and the inequality `c ≤ net.realize x₀` on the realized
MLP output vector. -/
theorem isExplicitNnFeasible_iff_le_realize {hiddenCount : ℕ}
    (net : ExplicitMlpNetwork hiddenCount) (x₀ : Fin (net.width 0) → ℝ)
    (c : Fin (net.width (Fin.last (hiddenCount + 1))) → ℝ) :
    net.IsExplicitNnFeasible x₀ c ↔ ∀ rIdx, c rIdx ≤ net.realize x₀ rIdx := by
  rw [ExplicitMlpNetwork.isExplicitNnFeasible_def, ExplicitMlpNetwork.realize_def]
  constructor
  · rintro ⟨x, y, hx0, hy, hxsucc, hc⟩
    have hprefix : ∀ k : Fin (hiddenCount + 1),
        x k = net.toMlpSpec.evalPrefix net.toMlpParameters x₀ k.castSucc := by
      intro k
      induction k using Fin.induction with
      | zero =>
        change x 0 = net.toMlpSpec.evalPrefix net.toMlpParameters x₀ 0
        rw [hx0]
        exact (TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero
          net.toMlpSpec net.toMlpParameters x₀).symm
      | succ k ih =>
        rw [hxsucc k, hy k.castSucc, ih]
        ext row
        have hsucc := TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
          net.toMlpSpec net.toMlpParameters x₀ k.castSucc
        change net.activation k
          ((net.weights k.castSucc *ᵥ
            net.toMlpSpec.evalPrefix net.toMlpParameters x₀ k.castSucc.castSucc +
            net.biases k.castSucc) row) =
          net.toMlpSpec.evalPrefix net.toMlpParameters x₀ k.castSucc.succ row
        rw [hsucc]
        simp
        rfl
    have hlast : y (Fin.last hiddenCount) =
        net.toMlpSpec.realize net.toMlpParameters x₀ := by
      have hreal := TauCeti.Neuromanifold.MLPSpec.realize_succ
        net.toMlpSpec net.toMlpParameters x₀
      have hpref := hprefix (Fin.last hiddenCount)
      rw [hy (Fin.last hiddenCount)]
      exact Eq.trans (by rw [hpref]; rfl) hreal.symm
    simpa [hlast] using hc
  · intro hc
    let x : (k : Fin (hiddenCount + 1)) → Fin (net.width k.castSucc) → ℝ :=
      fun k ↦ net.toMlpSpec.evalPrefix net.toMlpParameters x₀ k.castSucc
    let y : (k : Fin (hiddenCount + 1)) → Fin (net.width k.succ) → ℝ :=
      fun k ↦ net.weights k *ᵥ x k + net.biases k
    refine ⟨x, y, TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero _ _ _, fun _ ↦ rfl, ?_, ?_⟩
    · intro k
      ext row
      have hsucc := TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
        net.toMlpSpec net.toMlpParameters x₀ k.castSucc
      change net.toMlpSpec.evalPrefix net.toMlpParameters x₀ k.castSucc.succ row =
        net.activation k ((net.weights k.castSucc *ᵥ x k.castSucc + net.biases k.castSucc) row)
      rw [hsucc]
      simp [x]
      rfl
    · have hlast : y (Fin.last hiddenCount) =
          net.toMlpSpec.realize net.toMlpParameters x₀ :=
        (TauCeti.Neuromanifold.MLPSpec.realize_succ
          net.toMlpSpec net.toMlpParameters x₀).symm
      simpa [hlast] using hc

/-- TSC-OPF feasibility with explicit algebraic NN constraints
Eqs. (4a)–(5) replacing Eq. (1c) via `packInputs`.
-/
def IsExplicitTscOpfFeasible {n m z ρ hiddenCount : ℕ}
    (prob : TscOpfProblem n m z ρ) (net : ExplicitMlpNetwork hiddenCount)
    (hOut : net.width (Fin.last (hiddenCount + 1)) = ρ)
    (packInputs :
      (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
        Fin (net.width 0) → ℝ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) : Prop :=
  prob.IsAcOpfFeasible g r h p q ∧
  net.IsExplicitNnFeasible
    (packInputs g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p)
    (fun rIdx ↦ prob.threshold (Fin.cast hOut rIdx))

/-- Definitional unfolding of `IsExplicitTscOpfFeasible`. -/
theorem isExplicitTscOpfFeasible_def {n m z ρ hiddenCount : ℕ}
    (prob : TscOpfProblem n m z ρ) (net : ExplicitMlpNetwork hiddenCount)
    (hOut : net.width (Fin.last (hiddenCount + 1)) = ρ)
    (packInputs :
      (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
        Fin (net.width 0) → ℝ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    IsExplicitTscOpfFeasible prob net hOut packInputs g r h p q =
      (prob.IsAcOpfFeasible g r h p q ∧
       net.IsExplicitNnFeasible
         (packInputs g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p)
         (fun rIdx ↦ prob.threshold (Fin.cast hOut rIdx)))  := by rfl

/-- Replacing `prob.stabilityMap` by the explicit algebraic NN constraint system
Eqs. (4a)–(5) yields the exact same TSC-OPF feasible set. -/
theorem isExplicitTscOpfFeasible_iff_isTscOpfFeasible {n m z ρ hiddenCount : ℕ}
    (prob : TscOpfProblem n m z ρ) (net : ExplicitMlpNetwork hiddenCount)
    (hOut : net.width (Fin.last (hiddenCount + 1)) = ρ)
    (packInputs :
      (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
        Fin (net.width 0) → ℝ)
    (hmap : prob.stabilityMap = fun g d r l zh p rIdx ↦
      net.realize (packInputs g d r l zh p) (Fin.cast hOut.symm rIdx))
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    IsExplicitTscOpfFeasible prob net hOut packInputs g r h p q ↔
      prob.IsTscOpfFeasible g r h p q := by
  rw [isExplicitTscOpfFeasible_def, TscOpfProblem.isTscOpfFeasible_iff,
    isExplicitNnFeasible_iff_le_realize, hmap]
  refine and_congr_right fun _ ↦ ⟨fun hle rIdx ↦ ?_, fun hle rIdx ↦ ?_⟩
  · simpa using hle (Fin.cast hOut.symm rIdx)
  · simpa using hle (Fin.cast hOut rIdx)

/-! ### 2. Smoothness of MLP Realizations and Activation Functions -/

/-- `C^m` smoothness of every prefix evaluation of `TauCeti.Neuromanifold.MLPSpec` whenever every
hidden activation is `C^m`. -/
theorem contDiff_mlpSpec_evalPrefix {L : ℕ} {m : WithTop ℕ∞}
    (spec : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : spec.Parameters)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ m (spec.activation j)) (i : Fin (L + 1)) :
    ContDiff ℝ m (fun x : Fin (spec.width 0) → ℝ ↦ spec.evalPrefix θ x i) := by
  have hlayer : ∀ k : Fin L, ContDiff ℝ m (spec.layerActivation k) := by
    intro k
    by_cases hk : k.val + 1 < L
    · rw [spec.layerActivation_of_lt k hk]
      exact hact ⟨k.val, by omega⟩
    · rw [spec.layerActivation_of_val_add_one_eq k (by omega)]
      exact contDiff_id
  induction i using Fin.induction with
  | zero =>
    rw [contDiff_pi]
    intro row
    simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
    exact contDiff_pi.1 contDiff_id row
  | succ k ih =>
    rw [contDiff_pi]
    intro row
    simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, Matrix.mulVec, dotProduct]
    refine (hlayer k).comp ((ContDiff.sum fun col _ ↦
      contDiff_const.mul (contDiff_pi.1 ih col)).add contDiff_const)

/-- `C^m` smoothness of `TauCeti.Neuromanifold.MLPSpec.realize` whenever every hidden activation is
`C^m`. -/
theorem contDiff_mlpSpec_realize {L : ℕ} {m : WithTop ℕ∞}
    (spec : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : spec.Parameters)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ m (spec.activation j)) :
    ContDiff ℝ m (spec.realize θ) := by
  rw [show spec.realize θ = fun x ↦ spec.evalPrefix θ x (Fin.last L) from
    funext (spec.realize_def θ)]
  exact contDiff_mlpSpec_evalPrefix spec θ hact (Fin.last L)

/-- Global differentiability of `TauCeti.Neuromanifold.MLPSpec.realize` whenever every hidden
activation is differentiable. -/
theorem differentiable_mlpSpec_realize {L : ℕ}
    (spec : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : spec.Parameters)
    (hact : ∀ j : Fin (L - 1), Differentiable ℝ (spec.activation j)) :
    Differentiable ℝ (spec.realize θ) := by
  have hlayer : ∀ k : Fin L, Differentiable ℝ (spec.layerActivation k) := by
    intro k
    by_cases hk : k.val + 1 < L
    · rw [spec.layerActivation_of_lt k hk]
      exact hact ⟨k.val, by omega⟩
    · rw [spec.layerActivation_of_val_add_one_eq k (by omega)]
      exact differentiable_id
  have heval : ∀ i : Fin (L + 1),
      Differentiable ℝ (fun x : Fin (spec.width 0) → ℝ ↦ spec.evalPrefix θ x i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [differentiable_pi]
      intro row
      simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
      exact differentiable_pi.1 differentiable_id row
    | succ k ih =>
      rw [differentiable_pi]
      intro row
      simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, Matrix.mulVec, dotProduct]
      exact (hlayer k).comp ((Differentiable.fun_sum fun col _ ↦
        (differentiable_pi.1 ih col).const_mul _).add_const _)
  rw [show spec.realize θ = fun x ↦ spec.evalPrefix θ x (Fin.last L) from
    funext (spec.realize_def θ)]
  exact heval (Fin.last L)

/-- Smoothness (`C^∞`) of `Real.tanh`. -/
theorem contDiff_tanh {m : WithTop ℕ∞} : ContDiff ℝ m Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Smoothness (`C^∞`) of `Real.softplus`. -/
theorem contDiff_softplus {m : WithTop ℕ∞} : ContDiff ℝ m Real.softplus := by
  rw [show Real.softplus = fun x ↦ Real.log (1 + Real.exp x) from funext Real.softplus_def]
  exact (contDiff_const.add Real.contDiff_exp).log fun x ↦ by positivity

/-! ### 3. Section V-D 2-Hidden-Layer `tanh`–`softplus`–`sigmoid` Classifier -/

/-- Two-hidden-layer neural network classifier architecture from Section V-D (`tanh` hidden layer 1,
`softplus` hidden layer 2, scalar `sigmoid` output layer). -/
@[ext]
structure SectionVClassifier (inputDim hidden₁ hidden₂ : ℕ) where
  /-- Weight matrix `W^{(1)} ∈ ℝ^{hidden₁ × inputDim}`. -/
  w1 : Matrix (Fin hidden₁) (Fin inputDim) ℝ
  /-- Bias vector `b^{(1)} ∈ ℝ^{hidden₁}`. -/
  b1 : Fin hidden₁ → ℝ
  /-- Weight matrix `W^{(2)} ∈ ℝ^{hidden₂ × hidden₁}`. -/
  w2 : Matrix (Fin hidden₂) (Fin hidden₁) ℝ
  /-- Bias vector `b^{(2)} ∈ ℝ^{hidden₂}`. -/
  b2 : Fin hidden₂ → ℝ
  /-- Output layer weight matrix `W^{(3)} ∈ ℝ^{1 × hidden₂}`. -/
  w3 : Matrix (Fin 1) (Fin hidden₂) ℝ
  /-- Output layer bias vector `b^{(3)} ∈ ℝ^1`. -/
  b3 : Fin 1 → ℝ

namespace SectionVClassifier

variable {inputDim hidden₁ hidden₂ : ℕ}

/-- Layer width function `![inputDim, hidden₁, hidden₂, 1]` for `SectionVClassifier`. -/
@[expose] def layerWidth (inputDim hidden₁ hidden₂ : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => inputDim
  | ⟨1, _⟩ => hidden₁
  | ⟨2, _⟩ => hidden₂
  | ⟨3, _⟩ => 1

/-- Hidden activation assignment (`Real.tanh` for layer 1, `Real.softplus` for layer 2). -/
@[expose] noncomputable def hiddenActivation : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩ => Real.tanh
  | ⟨1, _⟩ => Real.softplus

/-- Underlying 2-hidden-layer `ExplicitMlpNetwork` computing the pre-sigmoid output `y^{(3)}`. -/
@[expose] noncomputable def toExplicitNetwork
    (cls : SectionVClassifier inputDim hidden₁ hidden₂) :
    ExplicitMlpNetwork 2 where
  width := layerWidth inputDim hidden₁ hidden₂
  activation := hiddenActivation
  weights k := match k with
    | ⟨0, _⟩ => cls.w1
    | ⟨1, _⟩ => cls.w2
    | ⟨2, _⟩ => cls.w3
  biases k := match k with
    | ⟨0, _⟩ => cls.b1
    | ⟨1, _⟩ => cls.b2
    | ⟨2, _⟩ => cls.b3

/-- Output layer width of `SectionVClassifier.toExplicitNetwork` is strictly positive (`1`). -/
theorem zero_lt_outWidth (cls : SectionVClassifier inputDim hidden₁ hidden₂) :
    0 < cls.toExplicitNetwork.width (Fin.last (2 + 1)) := by
  show 0 < cls.toExplicitNetwork.width (Fin.last (2 + 1))
  simp [toExplicitNetwork, layerWidth]

/-- Scalar pre-sigmoid output `y^{(3)}_0(x)` of `cls`. -/
noncomputable def preOutput (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) : ℝ :=
  cls.toExplicitNetwork.realize x ⟨0, cls.zero_lt_outWidth⟩

/-- Definitional unfolding of `SectionVClassifier.preOutput`. -/
theorem preOutput_def (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) :
    cls.preOutput x = cls.toExplicitNetwork.realize x ⟨0, cls.zero_lt_outWidth⟩  := by rfl

/-- Scalar sigmoid classifier evaluation `f(x) = sigmoid(y^{(3)}_0(x))` of `cls`. -/
noncomputable def eval (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) : ℝ :=
  Real.sigmoid (cls.preOutput x)

/-- Definitional unfolding of `SectionVClassifier.eval`. -/
theorem eval_def (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) :
    cls.eval x = Real.sigmoid (cls.preOutput x)  := by rfl

/-- Strict positivity `0 < cls.eval x` of the sigmoid classifier output. -/
theorem eval_pos (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) :
    0 < cls.eval x :=
  Real.sigmoid_pos (cls.preOutput x)

/-- Strict upper bound `cls.eval x < 1` of the sigmoid classifier output. -/
theorem eval_lt_one (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) :
    cls.eval x < 1 :=
  Real.sigmoid_lt_one (cls.preOutput x)

/-- The classifier output `cls.eval x` lies in `[0, 1]` for every input `x`. -/
theorem eval_mem_Icc (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) :
    cls.eval x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(cls.eval_pos x).le, (cls.eval_lt_one x).le⟩

/-- Smoothness (`C^∞`) of the pre-sigmoid output `cls.preOutput`. -/
theorem contDiff_preOutput {m : WithTop ℕ∞}
    (cls : SectionVClassifier inputDim hidden₁ hidden₂) :
    ContDiff ℝ m cls.preOutput := by
  have hreal : ContDiff ℝ m cls.toExplicitNetwork.realize := by
    refine contDiff_mlpSpec_realize cls.toExplicitNetwork.toMlpSpec
      cls.toExplicitNetwork.toMlpParameters fun j ↦ ?_
    fin_cases j
    · exact contDiff_tanh
    · exact contDiff_softplus
  exact contDiff_pi.1 hreal ⟨0, cls.zero_lt_outWidth⟩

/-- Smoothness (`C^∞`) of the scalar sigmoid classifier `cls.eval`. -/
theorem contDiff {m : WithTop ℕ∞}
    (cls : SectionVClassifier inputDim hidden₁ hidden₂) :
    ContDiff ℝ m cls.eval :=
  (_root_.contDiff_sigmoid.of_le le_top).comp cls.contDiff_preOutput

/-- Global differentiability of the scalar sigmoid classifier `cls.eval`. -/
theorem differentiable (cls : SectionVClassifier inputDim hidden₁ hidden₂) :
    Differentiable ℝ cls.eval :=
  (cls.contDiff (m := 1)).differentiable one_ne_zero

/-- Logit threshold equivalence for `c ∈ (0, 1)`: enforcing `c ≤ cls.eval x` is equivalent to
the linear pre-output inequality `log(c / (1 - c)) ≤ cls.preOutput x` (Section II-B Eq. (5)). -/
theorem le_eval_iff_logit (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    c ≤ cls.eval x ↔ Real.log (c / (1 - c)) ≤ cls.preOutput x := by
  have hsub : 0 < 1 - c := sub_pos.mpr hc1
  have hdiv : 0 < c / (1 - c) := div_pos hc0 hsub
  have hsig : Real.sigmoid (Real.log (c / (1 - c))) = c := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log hdiv]
    field_simp
    ring
  rw [eval_def cls, ← hsig, Real.sigmoid_le_iff]
  simp only [hsig]

/-- Derivative of `Real.tanh`: `d/dx tanh(x) = 1 / cosh(x)^2`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  have hid := Real.cosh_sq_sub_sinh_sq x
  have hpos : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp
  linarith

/-- Closed-form two-hidden-layer expression for `SectionVClassifier.preOutput`. -/
theorem preOutput_eq (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) :
    cls.preOutput x =
      (cls.w3 *ᵥ (fun i₂ ↦ Real.softplus
        ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) + cls.b2) i₂)) +
        cls.b3) 0 := by
  have h0 : cls.toExplicitNetwork.toMlpSpec.evalPrefix
      cls.toExplicitNetwork.toMlpParameters x 0 = x :=
    TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero
      cls.toExplicitNetwork.toMlpSpec cls.toExplicitNetwork.toMlpParameters x
  have h1 := TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
    cls.toExplicitNetwork.toMlpSpec cls.toExplicitNetwork.toMlpParameters x ⟨0, by decide⟩
  have h2 := TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
    cls.toExplicitNetwork.toMlpSpec cls.toExplicitNetwork.toMlpParameters x ⟨1, by decide⟩
  have h3 := TauCeti.Neuromanifold.MLPSpec.realize_succ
    cls.toExplicitNetwork.toMlpSpec cls.toExplicitNetwork.toMlpParameters x
  have hact0 := TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt
    cls.toExplicitNetwork.toMlpSpec ⟨0, by decide⟩ (by decide)
  have hact1 := TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt
    cls.toExplicitNetwork.toMlpSpec ⟨1, by decide⟩ (by decide)
  have hstep1 : cls.toExplicitNetwork.toMlpSpec.evalPrefix
      cls.toExplicitNetwork.toMlpParameters x ⟨1, by decide⟩ =
      fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁) := by
    ext i₁
    have h1' := congrFun h1 i₁
    rw [hact0] at h1'
    change cls.toExplicitNetwork.toMlpSpec.evalPrefix
        cls.toExplicitNetwork.toMlpParameters x ⟨1, by decide⟩ i₁ =
      Real.tanh ((cls.w1 *ᵥ cls.toExplicitNetwork.toMlpSpec.evalPrefix
        cls.toExplicitNetwork.toMlpParameters x 0 + cls.b1) i₁) at h1'
    rw [h0] at h1'
    exact h1'
  have hstep2 : cls.toExplicitNetwork.toMlpSpec.evalPrefix
      cls.toExplicitNetwork.toMlpParameters x ⟨2, by decide⟩ =
      fun i₂ ↦ Real.softplus
        ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) + cls.b2) i₂) := by
    ext i₂
    have h2' := congrFun h2 i₂
    rw [hact1] at h2'
    change cls.toExplicitNetwork.toMlpSpec.evalPrefix
        cls.toExplicitNetwork.toMlpParameters x ⟨2, by decide⟩ i₂ =
      Real.softplus ((cls.w2 *ᵥ cls.toExplicitNetwork.toMlpSpec.evalPrefix
        cls.toExplicitNetwork.toMlpParameters x ⟨1, by decide⟩ + cls.b2) i₂) at h2'
    rw [h2', hstep1]
  have hstep3 : cls.preOutput x =
      ((cls.w3 *ᵥ cls.toExplicitNetwork.toMlpSpec.evalPrefix
        cls.toExplicitNetwork.toMlpParameters x ⟨2, by decide⟩ + cls.b3))
        ⟨0, cls.zero_lt_outWidth⟩ :=
    congrFun h3 ⟨0, cls.zero_lt_outWidth⟩
  rw [hstep3, hstep2]
  rfl

/-- Closed-form two-hidden-layer expression for `SectionVClassifier.eval`. -/
theorem eval_eq (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) :
    cls.eval x = Real.sigmoid
      ((cls.w3 *ᵥ (fun i₂ ↦ Real.softplus
        ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) + cls.b2) i₂)) +
        cls.b3) 0) := by
  rw [eval_def cls, preOutput_eq cls]

/-- Exact Fréchet derivative of `SectionVClassifier.eval` at any input vector `x`. -/
theorem hasFDerivAt_eval (cls : SectionVClassifier inputDim hidden₁ hidden₂)
    (x : Fin inputDim → ℝ) :
    HasFDerivAt cls.eval
      ((cls.eval x * (1 - cls.eval x)) •
        ∑ i₂ : Fin hidden₂, cls.w3 0 i₂ •
          ((Real.exp ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) + cls.b2) i₂) /
            (1 + Real.exp ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) +
              cls.b2) i₂))) •
            ∑ i₁ : Fin hidden₁, cls.w2 i₂ i₁ •
              ((1 / Real.cosh ((cls.w1 *ᵥ x + cls.b1) i₁) ^ 2) •
                ∑ col : Fin inputDim, cls.w1 i₁ col •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin inputDim ↦ ℝ) col))) x := by
  rw [show cls.eval = fun y ↦ Real.sigmoid
      ((cls.w3 *ᵥ (fun i₂ ↦ Real.softplus
        ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ y + cls.b1) i₁)) + cls.b2) i₂)) +
        cls.b3) 0) from funext cls.eval_eq]
  have hz1 : ∀ i₁ : Fin hidden₁,
      HasFDerivAt (fun y : Fin inputDim → ℝ ↦ (cls.w1 *ᵥ y + cls.b1) i₁)
        (∑ col : Fin inputDim, cls.w1 i₁ col •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin inputDim ↦ ℝ) col) x := by
    intro i₁
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (HasFDerivAt.fun_sum fun col _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin inputDim ↦ ℝ)
        col).hasFDerivAt.const_mul (cls.w1 i₁ col)).add_const (cls.b1 i₁)
  have ha1 : ∀ i₁ : Fin hidden₁,
      HasFDerivAt (fun y : Fin inputDim → ℝ ↦ Real.tanh ((cls.w1 *ᵥ y + cls.b1) i₁))
        ((1 / Real.cosh ((cls.w1 *ᵥ x + cls.b1) i₁) ^ 2) •
          ∑ col : Fin inputDim, cls.w1 i₁ col •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin inputDim ↦ ℝ) col) x :=
    fun i₁ ↦ by
      simpa only [Function.comp_def] using
        (hasDerivAt_tanh ((cls.w1 *ᵥ x + cls.b1) i₁)).comp_hasFDerivAt x (hz1 i₁)
  have hz2 : ∀ i₂ : Fin hidden₂,
      HasFDerivAt (fun y : Fin inputDim → ℝ ↦
        (cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ y + cls.b1) i₁)) + cls.b2) i₂)
        (∑ i₁ : Fin hidden₁, cls.w2 i₂ i₁ •
          ((1 / Real.cosh ((cls.w1 *ᵥ x + cls.b1) i₁) ^ 2) •
            ∑ col : Fin inputDim, cls.w1 i₁ col •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin inputDim ↦ ℝ) col)) x := by
    intro i₂
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (HasFDerivAt.fun_sum fun i₁ _ ↦
      (ha1 i₁).const_mul (cls.w2 i₂ i₁)).add_const (cls.b2 i₂)
  have ha2 : ∀ i₂ : Fin hidden₂,
      HasFDerivAt (fun y : Fin inputDim → ℝ ↦ Real.softplus
        ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ y + cls.b1) i₁)) + cls.b2) i₂))
        ((Real.exp ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) + cls.b2) i₂) /
          (1 + Real.exp ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) +
            cls.b2) i₂))) •
          ∑ i₁ : Fin hidden₁, cls.w2 i₂ i₁ •
            ((1 / Real.cosh ((cls.w1 *ᵥ x + cls.b1) i₁) ^ 2) •
              ∑ col : Fin inputDim, cls.w1 i₁ col •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin inputDim ↦ ℝ) col)) x :=
    fun i₂ ↦ by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_softplus _).comp_hasFDerivAt x (hz2 i₂)
  have hz3 : HasFDerivAt (fun y : Fin inputDim → ℝ ↦
      (cls.w3 *ᵥ (fun i₂ ↦ Real.softplus
        ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ y + cls.b1) i₁)) + cls.b2) i₂)) +
        cls.b3) 0)
      (∑ i₂ : Fin hidden₂, cls.w3 0 i₂ •
        ((Real.exp ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) + cls.b2) i₂) /
          (1 + Real.exp ((cls.w2 *ᵥ (fun i₁ ↦ Real.tanh ((cls.w1 *ᵥ x + cls.b1) i₁)) +
            cls.b2) i₂))) •
          ∑ i₁ : Fin hidden₁, cls.w2 i₂ i₁ •
            ((1 / Real.cosh ((cls.w1 *ᵥ x + cls.b1) i₁) ^ 2) •
              ∑ col : Fin inputDim, cls.w1 i₁ col •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin inputDim ↦ ℝ) col))) x := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (HasFDerivAt.fun_sum fun i₂ _ ↦
      (ha2 i₂).const_mul (cls.w3 0 i₂)).add_const (cls.b3 0)
  simpa only [Function.comp_def, ← cls.eval_eq] using
    (Real.hasDerivAt_sigmoid _).comp_hasFDerivAt x hz3

/-- Total number of scalar trainable weights and biases in `SectionVClassifier`. -/
def parameterCount (inputDim hidden₁ hidden₂ : ℕ) : ℕ :=
  (inputDim * hidden₁ + hidden₁) + (hidden₁ * hidden₂ + hidden₂) + (hidden₂ * 1 + 1)

/-- Definitional unfolding of `SectionVClassifier.parameterCount`. -/
theorem parameterCount_def (inputDim hidden₁ hidden₂ : ℕ) :
    parameterCount inputDim hidden₁ hidden₂ =
      (inputDim * hidden₁ + hidden₁) + (hidden₁ * hidden₂ + hidden₂) + (hidden₂ * 1 + 1)  := by rfl

/-- Closed-form affine parameter count `128 * inputDim + 16769` for the Section V-D 2-hidden-layer
architecture with `128` neurons per hidden layer. -/
theorem parameterCount_128 (inputDim : ℕ) :
    parameterCount inputDim 128 128 = 128 * inputDim + 16769 := by
  rw [parameterCount_def]
  ring

end SectionVClassifier

end Papers.arxiv_2502_01844
