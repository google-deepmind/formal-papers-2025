module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic

/-!
# Risk Functionals, Loss Functions, Gradient Descent, and Minibatch SGD

Formalization of Section 3.1 and Section 3.2 (risk functionals, loss functions, full-batch
gradient descent, and minibatch stochastic gradient descent) of De Deyn, Herty, and Samaey,
*Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization*
(`arXiv:2511.21466v3`). All results are proved under standard Lean axioms.

## Main declarations

* **Risk functionals & loss functions**: `empiricalRisk`, `populationRisk_uniformProbMeasure`,
  `sqLoss`, `mseEmpiricalRisk`, `crossEntropyLoss`, `crossEntropyLoss_softmax_nonneg`,
  `crossEntropyLoss_ge_entropy`, `crossEntropyEmpiricalRisk` (stated directly over upstream
  `ProbabilityTheory.populationRisk`, `MeasureTheory.uniformProbMeasure`, and `Finset.softmax`).
* **Gradient descent & minibatch SGD**: `fullGradient`, `fullGradient_eq_gradient_empiricalRisk`,
  `gdStep`, `gdIterates`, `minibatchEmpiricalRisk`, `minibatchGradient`,
  `sampleMinibatchEmpiricalRisk`, `sampleMinibatchGradient`,
  `unifSubsetAvg_minibatchGradient`, `unifSampleAvg_sampleMinibatchGradient`,
  `expected_sampleMinibatchGradient_uniform`.

## Source correspondence

* Population risk (display between (131) and (135)) & empirical risk `\eqref{intro:emp_risk}` /
  `\eqref{eq:empirical_risk}`: `ProbabilityTheory.populationRisk`, `empiricalRisk`,
  `MeasureTheory.uniformProbMeasure`, `populationRisk_uniformProbMeasure`.
* Squared error loss & MSE risk `\eqref{eq:MSE}`: `sqLoss`, `mseEmpiricalRisk`.
* Softmax & cross-entropy loss `\eqref{eq:cross-entropy}`: `Finset.softmax`, `crossEntropyLoss`,
  `crossEntropyLoss_softmax_nonneg`, `crossEntropyEmpiricalRisk`.
* Gradient descent `\eqref{eq:gradient_descent}`–`\eqref{eq:optimization_method}` & minibatch SGD
  `\eqref{eq:stochastic_gradient}` / (174): `fullGradient`, `gdStep`, `gdIterates`,
  `minibatchGradient`, `sampleMinibatchGradient`, `unifSubsetAvg_minibatchGradient`,
  `unifSampleAvg_sampleMinibatchGradient`, `expected_sampleMinibatchGradient_uniform`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### 1. General Training Problem, Risk Functionals, and Loss Functions -/

section RiskAndLosses

/-- Nonnegativity of `ProbabilityTheory.populationRisk` for a nonnegative loss `loss`. -/
theorem populationRisk_nonneg {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) {loss : Y → Y → ℝ} (hloss : ∀ y yHat, 0 ≤ loss y yHat)
    (model : X → Θ → Y) (θ : Θ) :
    0 ≤ ProbabilityTheory.populationRisk P (fun θ' (z : X × Y) ↦ loss z.2 (model z.1 θ')) θ := by
  rw [ProbabilityTheory.populationRisk_apply]
  exact integral_nonneg fun z ↦ hloss z.2 (model z.1 θ)

/-- `ProbabilityTheory.populationRisk` at a single Dirac point `(x₀, y₀)` evaluates to the
pointwise loss `loss y₀ (model x₀ θ)` when strongly measurable. -/
private lemma populationRisk_dirac {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (x₀ : X) (y₀ : Y) (loss : Y → Y → ℝ) (model : X → Θ → Y) (θ : Θ)
    (hsm : StronglyMeasurable fun z : X × Y ↦ loss z.2 (model z.1 θ)) :
    ProbabilityTheory.populationRisk (Measure.dirac (x₀, y₀))
      (fun θ' (z : X × Y) ↦ loss z.2 (model z.1 θ')) θ = loss y₀ (model x₀ θ) := by
  rw [ProbabilityTheory.populationRisk_apply, integral_dirac' _ (x₀, y₀) hsm]

/-- Empirical risk `R̂(θ) = S⁻¹ ∑_{s} L(y_s, g(x_s; θ))` on a finite dataset of size `S`.
At `S = 0`, Lean's totalized division yields `0`; positive sample theorems guard with `0 < S`. -/
noncomputable def empiricalRisk {X Y Θ : Type*} {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → Θ → Y) (θ : Θ) : ℝ :=
  (S : ℝ)⁻¹ * ∑ s : Fin S, loss (y s) (model (x s) θ)

lemma empiricalRisk_def {X Y Θ : Type*} {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → Θ → Y) (θ : Θ) :
    empiricalRisk x y loss model θ = (S : ℝ)⁻¹ * ∑ s : Fin S, loss (y s) (model (x s) θ) := rfl

theorem empiricalRisk_nonneg {X Y Θ : Type*} {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    {loss : Y → Y → ℝ} {model : X → Θ → Y} {θ : Θ}
    (hloss : ∀ s : Fin S, 0 ≤ loss (y s) (model (x s) θ)) :
    0 ≤ empiricalRisk x y loss model θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S)) (Finset.sum_nonneg fun s _ ↦ hloss s)

theorem empiricalRisk_eq_zero_iff {X Y Θ : Type*} {S : ℕ} (hS : 0 < S)
    (x : Fin S → X) (y : Fin S → Y) {loss : Y → Y → ℝ} {model : X → Θ → Y} {θ : Θ}
    (hloss : ∀ s : Fin S, 0 ≤ loss (y s) (model (x s) θ)) :
    empiricalRisk x y loss model θ = 0 ↔ ∀ s : Fin S, loss (y s) (model (x s) θ) = 0 := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  rw [empiricalRisk_def, mul_eq_zero, inv_eq_zero, or_iff_right hS_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hloss s]
  simp

/-- `ProbabilityTheory.populationRisk` with respect to the empirical measure
`MeasureTheory.uniformProbMeasure (fun s : Fin S ↦ (x s, y s))` equals `empiricalRisk x y` when
the sample loss function is strongly measurable. -/
theorem populationRisk_uniformProbMeasure {X Y Θ : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → Θ → Y) (θ : Θ)
    (hsm : StronglyMeasurable fun z : X × Y ↦ loss z.2 (model z.1 θ)) :
    ProbabilityTheory.populationRisk
      (MeasureTheory.uniformProbMeasure fun s : Fin S ↦ (x s, y s))
      (fun θ' (z : X × Y) ↦ loss z.2 (model z.1 θ')) θ = empiricalRisk x y loss model θ := by
  have hfin : ∀ s ∈ (Finset.univ : Finset (Fin S)),
      Integrable (fun z : X × Y ↦ loss z.2 (model z.1 θ)) (Measure.dirac (x s, y s)) :=
    fun s _ ↦ integrable_dirac' hsm (by simp)
  rw [ProbabilityTheory.populationRisk_apply, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_def]
  simp_rw [Fintype.card_fin]
  rw [integral_finsetSum_measure (fun s _ ↦ (hfin s (Finset.mem_univ s)).smul_measure
      ENNReal.ofReal_ne_top), empiricalRisk_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ (x s, y s) hsm,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg S)), smul_eq_mul]

/-- Squared error loss `L(y, ŷ) = (y - ŷ) ^ 2` for scalar regression (`Y = ℝ`). -/
def sqLoss (y yHat : ℝ) : ℝ := (y - yHat) ^ 2

lemma sqLoss_def (y yHat : ℝ) : sqLoss y yHat = (y - yHat) ^ 2 := rfl
@[simp] theorem sqLoss_nonneg (y yHat : ℝ) : 0 ≤ sqLoss y yHat := sq_nonneg (y - yHat)
@[simp, grind =] theorem sqLoss_eq_zero_iff (y yHat : ℝ) : sqLoss y yHat = 0 ↔ y = yHat := by
  rw [sqLoss_def, sq_eq_zero_iff, sub_eq_zero]
theorem sqLoss_symm (y yHat : ℝ) : sqLoss y yHat = sqLoss yHat y := by
  rw [sqLoss_def, sqLoss_def]; ring

theorem hasDerivAt_sqLoss (y yHat : ℝ) :
    HasDerivAt (fun u ↦ sqLoss y u) (2 * (yHat - y)) yHat := by
  have h1 : HasDerivAt ((fun _ : ℝ ↦ y) - id) (0 - 1) yHat :=
    (hasDerivAt_const yHat y).sub (hasDerivAt_id yHat)
  have h2 : HasDerivAt (fun u ↦ sqLoss y u) (↑2 * (y - yHat) ^ (2 - 1) * (0 - 1)) yHat :=
    h1.pow 2
  convert h2 using 1
  ring

/-- Mean Squared Error (MSE) empirical risk `S⁻¹ ∑_{s} (y_s - g(x_s; θ)) ^ 2`. -/
noncomputable def mseEmpiricalRisk {X Θ : Type*} {S : ℕ} (x : Fin S → X) (y : Fin S → ℝ)
    (model : X → Θ → ℝ) (θ : Θ) : ℝ := empiricalRisk x y sqLoss model θ

lemma mseEmpiricalRisk_def {X Θ : Type*} {S : ℕ} (x : Fin S → X) (y : Fin S → ℝ)
    (model : X → Θ → ℝ) (θ : Θ) :
    mseEmpiricalRisk x y model θ = (S : ℝ)⁻¹ * ∑ s : Fin S, (y s - model (x s) θ) ^ 2 := rfl

theorem mseEmpiricalRisk_nonneg {X Θ : Type*} {S : ℕ} (x : Fin S → X) (y : Fin S → ℝ)
    (model : X → Θ → ℝ) (θ : Θ) : 0 ≤ mseEmpiricalRisk x y model θ :=
  empiricalRisk_nonneg x y fun s ↦ sqLoss_nonneg (y s) (model (x s) θ)

theorem mseEmpiricalRisk_eq_zero_iff {X Θ : Type*} {S : ℕ} (hS : 0 < S)
    (x : Fin S → X) (y : Fin S → ℝ) (model : X → Θ → ℝ) (θ : Θ) :
    mseEmpiricalRisk x y model θ = 0 ↔ ∀ s : Fin S, model (x s) θ = y s := by
  rw [mseEmpiricalRisk, empiricalRisk_eq_zero_iff hS x y fun s ↦ sqLoss_nonneg _ _]
  exact forall_congr' fun s ↦ by rw [sqLoss_eq_zero_iff, eq_comm]

/-- Multi-class cross-entropy loss `L(y, ŷ) = - ∑_{c} y_c log(ŷ_c)` for `C` classes. -/
noncomputable def crossEntropyLoss {C : ℕ} (y yHat : Fin C → ℝ) : ℝ :=
  - ∑ c : Fin C, y c * Real.log (yHat c)

lemma crossEntropyLoss_def {C : ℕ} (y yHat : Fin C → ℝ) :
    crossEntropyLoss y yHat = - ∑ c : Fin C, y c * Real.log (yHat c) := rfl

theorem crossEntropyLoss_oneHot {C : ℕ} (c₀ : Fin C) (yHat : Fin C → ℝ) :
    crossEntropyLoss (Pi.single c₀ 1) yHat = - Real.log (yHat c₀) := by
  rw [crossEntropyLoss_def]
  refine congrArg Neg.neg ?_
  rw [Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ c₀) h

theorem crossEntropyLoss_oneHot_softmax {C : ℕ} (hC : 0 < C)
    (c₀ : Fin C) (z : Fin C → ℝ) :
    crossEntropyLoss (Pi.single c₀ 1) (Finset.univ.softmax z) =
      Real.log (∑ j : Fin C, Real.exp (z j)) - z c₀ := by
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  rw [crossEntropyLoss_oneHot, Finset.log_softmax hne z c₀, Finset.logSumExp_def]
  ring

theorem crossEntropyLoss_softmax_nonneg {C : ℕ} (hC : 0 < C) {y : Fin C → ℝ}
    (hy_nonneg : ∀ c : Fin C, 0 ≤ y c) (z : Fin C → ℝ) :
    0 ≤ crossEntropyLoss y (Finset.univ.softmax z) := by
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  rw [crossEntropyLoss_def, neg_nonneg]
  exact Finset.sum_nonpos fun c _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy_nonneg c)
    (Real.log_nonpos (Finset.softmax_pos hne z c).le
      (Finset.softmax_le_one z (Finset.mem_univ c)))

theorem crossEntropyLoss_oneHot_softmax_nonneg {C : ℕ} (hC : 0 < C)
    (c₀ : Fin C) (z : Fin C → ℝ) :
    0 ≤ crossEntropyLoss (Pi.single c₀ 1) (Finset.univ.softmax z) :=
  crossEntropyLoss_softmax_nonneg hC (fun c ↦ by by_cases hc : c = c₀ <;> simp [hc]) z

/-- Gibbs inequality for cross-entropy: when `y` has nonnegative entries, `yHat` has strictly
positive entries, and `∑ c, yHat c ≤ ∑ c, y c`, cross-entropy dominates Shannon entropy
`- ∑ c, y c * Real.log (y c)`. -/
theorem crossEntropyLoss_ge_entropy {C : ℕ} {y yHat : Fin C → ℝ}
    (hy_nonneg : ∀ c : Fin C, 0 ≤ y c) (hyHat_pos : ∀ c : Fin C, 0 < yHat c)
    (hsum : ∑ c : Fin C, yHat c ≤ ∑ c : Fin C, y c) :
    - ∑ c : Fin C, y c * Real.log (y c) ≤ crossEntropyLoss y yHat := by
  rw [crossEntropyLoss_def]
  have hterm : ∀ c : Fin C,
      y c - yHat c ≤ y c * Real.log (y c) - y c * Real.log (yHat c) := by
    intro c
    rcases eq_or_lt_of_le (hy_nonneg c) with hy0 | hy_pos
    · rw [← hy0]; simp [(hyHat_pos c).le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hyHat_pos c) hy_pos)
      rw [Real.log_div (hyHat_pos c).ne' hy_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hy_pos.le
      have hcancel : y c * (yHat c / y c - 1) = yHat c - y c := by field_simp [hy_pos.ne']
      linarith
  have hsum_terms : ∑ c : Fin C, (y c - yHat c) ≤
      ∑ c : Fin C, (y c * Real.log (y c) - y c * Real.log (yHat c)) :=
    Finset.sum_le_sum fun c _ ↦ hterm c
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_terms
  linarith

/-- Cross-entropy empirical risk `S⁻¹ ∑_{s} crossEntropyLoss (y_s) (model x_s θ)` for `C`-class
classification. -/
noncomputable def crossEntropyEmpiricalRisk {X Θ : Type*} {S C : ℕ} (x : Fin S → X)
    (y : Fin S → Fin C → ℝ) (model : X → Θ → Fin C → ℝ) (θ : Θ) : ℝ :=
  empiricalRisk x y crossEntropyLoss model θ

lemma crossEntropyEmpiricalRisk_def {X Θ : Type*} {S C : ℕ} (x : Fin S → X)
    (y : Fin S → Fin C → ℝ) (model : X → Θ → Fin C → ℝ) (θ : Θ) :
    crossEntropyEmpiricalRisk x y model θ =
      (S : ℝ)⁻¹ * ∑ s : Fin S, crossEntropyLoss (y s) (model (x s) θ) := rfl

theorem crossEntropyEmpiricalRisk_softmax_nonneg {X Θ : Type*} {S C : ℕ} (hC : 0 < C)
    (x : Fin S → X) (y : Fin S → Fin C → ℝ) (logits : X → Θ → Fin C → ℝ)
    (hy_nonneg : ∀ (s : Fin S) (c : Fin C), 0 ≤ y s c) (θ : Θ) :
    0 ≤ crossEntropyEmpiricalRisk x y (fun x₀ θ₀ ↦ Finset.univ.softmax (logits x₀ θ₀)) θ :=
  empiricalRisk_nonneg x y fun s ↦ crossEntropyLoss_softmax_nonneg hC (hy_nonneg s) _

end RiskAndLosses

/-! ### 2. Gradient Descent and Minibatch Stochastic Gradient Descent -/

section GradientMethods

/-- Full-batch gradient direction `d = S⁻¹ ∑_{s} ∇_θ L(y_s, g(x_s; θ))` in a real Hilbert
space `H`. -/
noncomputable def fullGradient {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) (θ : H) : H :=
  (S : ℝ)⁻¹ • ∑ s : Fin S, gradient (fun θ' ↦ loss (y s) (model (x s) θ')) θ

lemma fullGradient_def {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) (θ : H) :
    fullGradient x y loss model θ =
      (S : ℝ)⁻¹ • ∑ s : Fin S, gradient (fun θ' ↦ loss (y s) (model (x s) θ')) θ := rfl

theorem hasGradientAt_empiricalRisk {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) {θ : H} {g : Fin S → H}
    (hg : ∀ s : Fin S, HasGradientAt (fun θ' ↦ loss (y s) (model (x s) θ')) (g s) θ) :
    HasGradientAt (empiricalRisk x y loss model) ((S : ℝ)⁻¹ • ∑ s : Fin S, g s) θ := by
  have hsum : HasFDerivAt (fun θ' ↦ ∑ s : Fin S, loss (y s) (model (x s) θ'))
      (∑ s : Fin S, toDual ℝ H (g s)) θ := by
    convert HasFDerivAt.sum (u := Finset.univ) (fun s _ ↦ (hg s).hasFDerivAt) using 1
    ext θ'; simp [Finset.sum_apply]
  have hmul : HasFDerivAt (empiricalRisk x y loss model)
      ((S : ℝ)⁻¹ • ∑ s : Fin S, toDual ℝ H (g s)) θ := hsum.const_smul (S : ℝ)⁻¹
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hmul using 1
  simp only [map_smul, map_sum]

/-- By linearity of `gradient`, `fullGradient` equals the gradient of `empiricalRisk` whenever
every sample loss is differentiable at `θ`. -/
theorem fullGradient_eq_gradient_empiricalRisk {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) {θ : H}
    (hdiff : ∀ s : Fin S, DifferentiableAt ℝ (fun θ' ↦ loss (y s) (model (x s) θ')) θ) :
    fullGradient x y loss model θ = gradient (empiricalRisk x y loss model) θ :=
  (hasGradientAt_empiricalRisk x y loss model fun s ↦
    (hdiff s).hasFDerivAt.hasGradientAt).gradient.symm

/-- Single gradient-based parameter update `θ^{k+1} = θ^k - Δt • d^k`. -/
def gdStep {H : Type*} [Sub H] [SMul ℝ H] (dt : ℝ) (θ d : H) : H := θ - dt • d

lemma gdStep_def {H : Type*} [Sub H] [SMul ℝ H] (dt : ℝ) (θ d : H) :
    gdStep dt θ d = θ - dt • d := rfl
@[simp] theorem gdStep_zero_dir {H : Type*} [AddCommGroup H] [Module ℝ H] (dt : ℝ) (θ : H) :
    gdStep dt θ 0 = θ := by simp [gdStep_def]
@[simp] theorem gdStep_zero_dt {H : Type*} [AddCommGroup H] [Module ℝ H] (θ d : H) :
    gdStep 0 θ d = θ := by simp [gdStep_def]

theorem inner_fullGradient_gdStep_sub {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) (dt : ℝ) (θ : H) :
    ⟪fullGradient x y loss model θ,
      gdStep dt θ (fullGradient x y loss model θ) - θ⟫ =
      - dt * ‖fullGradient x y loss model θ‖ ^ 2 := by
  rw [gdStep_def, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq]; ring

/-- Multi-step iterative trajectory `k ↦ θ^k` for step rule `θ ↦ gdStep dt θ (dir θ)`. -/
def gdIterates {H : Type*} [Sub H] [SMul ℝ H] (dt : ℝ) (dir : H → H) (θ₀ : H) : ℕ → H
  | 0 => θ₀
  | k + 1 => gdStep dt (gdIterates dt dir θ₀ k) (dir (gdIterates dt dir θ₀ k))

@[simp] lemma gdIterates_zero {H : Type*} [Sub H] [SMul ℝ H] (dt : ℝ) (dir : H → H) (θ₀ : H) :
    gdIterates dt dir θ₀ 0 = θ₀ := rfl
@[simp] lemma gdIterates_succ {H : Type*} [Sub H] [SMul ℝ H] (dt : ℝ) (dir : H → H) (θ₀ : H)
    (k : ℕ) :
    gdIterates dt dir θ₀ (k + 1) =
      gdStep dt (gdIterates dt dir θ₀ k) (dir (gdIterates dt dir θ₀ k)) := rfl

theorem gdIterates_fixed_of_dir_zero {H : Type*} [AddCommGroup H] [Module ℝ H] (dt : ℝ)
    {dir : H → H} {θ₀ : H} (h0 : dir θ₀ = 0) (k : ℕ) :
    gdIterates dt dir θ₀ k = θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, h0]

/-- Subset-based minibatch empirical risk `(B.card)⁻¹ ∑_{s ∈ B} L(y_s, g(x_s; θ))` for a subset
`B : Finset (Fin S)`. -/
noncomputable def minibatchEmpiricalRisk {X Y Θ : Type*} {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → Θ → Y) (B : Finset (Fin S)) (θ : Θ) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ s ∈ B, loss (y s) (model (x s) θ)

lemma minibatchEmpiricalRisk_def {X Y Θ : Type*} {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → Θ → Y) (B : Finset (Fin S)) (θ : Θ) :
    minibatchEmpiricalRisk x y loss model B θ =
      (B.card : ℝ)⁻¹ * ∑ s ∈ B, loss (y s) (model (x s) θ) := rfl

@[simp] theorem minibatchEmpiricalRisk_univ {X Y Θ : Type*} {S : ℕ} (x : Fin S → X)
    (y : Fin S → Y) (loss : Y → Y → ℝ) (model : X → Θ → Y) (θ : Θ) :
    minibatchEmpiricalRisk x y loss model Finset.univ θ = empiricalRisk x y loss model θ := by
  simp [minibatchEmpiricalRisk_def, empiricalRisk_def]

/-- Subset-based minibatch stochastic gradient `(B.card)⁻¹ • ∑_{s ∈ B} ∇_θ L(y_s, g(x_s; θ))`. -/
noncomputable def minibatchGradient {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) (B : Finset (Fin S)) (θ : H) : H :=
  (B.card : ℝ)⁻¹ • ∑ s ∈ B, gradient (fun θ' ↦ loss (y s) (model (x s) θ')) θ

lemma minibatchGradient_def {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) (B : Finset (Fin S)) (θ : H) :
    minibatchGradient x y loss model B θ =
      (B.card : ℝ)⁻¹ • ∑ s ∈ B, gradient (fun θ' ↦ loss (y s) (model (x s) θ')) θ := rfl

@[simp] theorem minibatchGradient_univ {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) (θ : H) :
    minibatchGradient x y loss model Finset.univ θ = fullGradient x y loss model θ := by
  simp [minibatchGradient_def, fullGradient_def]

/-- Sample-tuple minibatch empirical risk `(S')⁻¹ ∑_{j : Fin S'} L(y_{idx j}, g(x_{idx j}; θ))`
for an index tuple `idx : Fin S' → Fin S`. -/
noncomputable def sampleMinibatchEmpiricalRisk {X Y Θ : Type*} {S S' : ℕ} (x : Fin S → X)
    (y : Fin S → Y) (loss : Y → Y → ℝ) (model : X → Θ → Y) (idx : Fin S' → Fin S) (θ : Θ) : ℝ :=
  (S' : ℝ)⁻¹ * ∑ j : Fin S', loss (y (idx j)) (model (x (idx j)) θ)

lemma sampleMinibatchEmpiricalRisk_def {X Y Θ : Type*} {S S' : ℕ} (x : Fin S → X)
    (y : Fin S → Y) (loss : Y → Y → ℝ) (model : X → Θ → Y) (idx : Fin S' → Fin S) (θ : Θ) :
    sampleMinibatchEmpiricalRisk x y loss model idx θ =
      (S' : ℝ)⁻¹ * ∑ j : Fin S', loss (y (idx j)) (model (x (idx j)) θ) := rfl

/-- Sample-tuple minibatch stochastic gradient
`d = (S')⁻¹ • ∑_{j : Fin S'} ∇_θ L(y_{idx j}, g(x_{idx j}; θ))`. -/
noncomputable def sampleMinibatchGradient {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S S' : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) (idx : Fin S' → Fin S) (θ : H) : H :=
  (S' : ℝ)⁻¹ • ∑ j : Fin S', gradient (fun θ' ↦ loss (y (idx j)) (model (x (idx j)) θ')) θ

lemma sampleMinibatchGradient_def {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S S' : ℕ} (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → H → Y) (idx : Fin S' → Fin S) (θ : H) :
    sampleMinibatchGradient x y loss model idx θ =
      (S' : ℝ)⁻¹ • ∑ j : Fin S', gradient (fun θ' ↦ loss (y (idx j)) (model (x (idx j)) θ')) θ :=
  rfl

private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α] (U : Finset α)
    {k : ℕ} (hk : 0 < k) {a : α} (ha : a ∈ U) :
    ((Finset.powersetCard k U).filter (fun B ↦ a ∈ B)).card =
      Nat.choose (U.card - 1) (k - 1) := by
  have hbij : ((Finset.powersetCard k U).filter (fun B ↦ a ∈ B)).card =
      (Finset.powersetCard (k - 1) (U.erase a)).card := by
    refine Finset.card_bij (fun B _ ↦ B.erase a) ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
      exact ⟨Finset.erase_subset_erase a hB.1.1, by rw [Finset.card_erase_of_mem hB.2, hB.1.2]⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      simp only [Finset.mem_filter] at hB₁ hB₂
      rw [← Finset.insert_erase hB₁.2, ← Finset.insert_erase hB₂.2, heq]
    · intro B' hB'
      simp only [Finset.mem_powersetCard] at hB'
      refine ⟨insert a B', ?_, Finset.erase_insert fun h ↦ (Finset.notMem_erase a U) (hB'.1 h)⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert_self, and_true]
      exact ⟨Finset.insert_subset ha (hB'.1.trans (Finset.erase_subset a U)),
        by rw [Finset.card_insert_of_notMem fun h ↦ (Finset.notMem_erase a U) (hB'.1 h),
          hB'.2, Nat.sub_add_cancel hk]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ha]

private lemma unif_powersetCard_avg_vec {H : Type*} [AddCommGroup H] [Module ℝ H] {S S' : ℕ}
    (hS' : 0 < S') (hS'S : S' ≤ S) (v : Fin S → H) :
    (((Finset.powersetCard S' (Finset.univ : Finset (Fin S))).card : ℝ))⁻¹ •
      ∑ B ∈ Finset.powersetCard S' (Finset.univ : Finset (Fin S)), (B.card : ℝ)⁻¹ • ∑ s ∈ B, v s =
      (S : ℝ)⁻¹ • ∑ s : Fin S, v s := by
  classical
  have hS : 0 < S := lt_of_lt_of_le hS' hS'S
  have hcard_all :
      (Finset.powersetCard S' (Finset.univ : Finset (Fin S))).card = Nat.choose S S' := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose_ne : (Nat.choose S S' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hS'S).ne'
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hS'_ne : (S' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS'.ne'
  have hinner :
      ∑ B ∈ Finset.powersetCard S' (Finset.univ : Finset (Fin S)), (B.card : ℝ)⁻¹ • ∑ s ∈ B, v s =
        (S' : ℝ)⁻¹ •
          ∑ B ∈ Finset.powersetCard S' (Finset.univ : Finset (Fin S)), ∑ s ∈ B, v s := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2]
  have hswap :
      ∑ B ∈ Finset.powersetCard S' (Finset.univ : Finset (Fin S)), ∑ s ∈ B, v s =
        ∑ s : Fin S, ((Finset.powersetCard S' (Finset.univ : Finset (Fin S))).filter
          (fun B ↦ s ∈ B)).card • v s := by
    have h1 : ∀ B ∈ Finset.powersetCard S' (Finset.univ : Finset (Fin S)),
        ∑ s ∈ B, v s = ∑ s : Fin S, if s ∈ B then v s else 0 := fun B _ ↦ by
      rw [← Finset.sum_filter]; congr 1; ext s; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_filter, Finset.sum_const]
  have hcomb : S' * Nat.choose S S' = S * Nat.choose (S - 1) (S' - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS'.ne'
    simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq n k).symm
  have hcomb_real :
      (S' : ℝ) * (Nat.choose S S' : ℝ) = (S : ℝ) * (Nat.choose (S - 1) (S' - 1) : ℝ) := by
    exact_mod_cast hcomb
  rw [hcard_all, hinner, hswap, smul_smul]
  have hcounts :
      ∑ s : Fin S, ((Finset.powersetCard S' (Finset.univ : Finset (Fin S))).filter
        (fun B ↦ s ∈ B)).card • v s = (Nat.choose (S - 1) (S' - 1) : ℝ) • ∑ s : Fin S, v s := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [card_powersetCard_filter_mem Finset.univ hS' (Finset.mem_univ s), Finset.card_univ,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hcounts, smul_smul]
  refine congrArg (· • ∑ s : Fin S, v s) ?_
  field_simp [hchoose_ne, hS'_ne, hS_ne]
  linarith [hcomb_real]

/-- **Subset minibatch unbiasedness (empirical risk)**: the uniform average of
`minibatchEmpiricalRisk` over all subsets `B ⊆ Finset.univ` of fixed cardinality `S'`
(`0 < S' ≤ S`) equals `empiricalRisk`. -/
theorem unifSubsetAvg_minibatchEmpiricalRisk {X Y Θ : Type*} {S S' : ℕ}
    (hS' : 0 < S') (hS'S : S' ≤ S) (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → Θ → Y) (θ : Θ) :
    (((Finset.powersetCard S' (Finset.univ : Finset (Fin S))).card : ℝ))⁻¹ *
      ∑ B ∈ Finset.powersetCard S' (Finset.univ : Finset (Fin S)),
        minibatchEmpiricalRisk x y loss model B θ =
      empiricalRisk x y loss model θ := by
  simpa only [minibatchEmpiricalRisk_def, empiricalRisk_def, smul_eq_mul] using
    unif_powersetCard_avg_vec hS' hS'S (fun s : Fin S ↦ loss (y s) (model (x s) θ))

/-- **Subset minibatch unbiasedness (stochastic gradient)**: the uniform average of
`minibatchGradient` over all subsets `B ⊆ Finset.univ` of fixed cardinality `S'` (`0 < S' ≤ S`)
equals `fullGradient`. -/
theorem unifSubsetAvg_minibatchGradient {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S S' : ℕ} (hS' : 0 < S') (hS'S : S' ≤ S)
    (x : Fin S → X) (y : Fin S → Y) (loss : Y → Y → ℝ) (model : X → H → Y) (θ : H) :
    (((Finset.powersetCard S' (Finset.univ : Finset (Fin S))).card : ℝ))⁻¹ •
      ∑ B ∈ Finset.powersetCard S' (Finset.univ : Finset (Fin S)),
        minibatchGradient x y loss model B θ =
      fullGradient x y loss model θ :=
  unif_powersetCard_avg_vec hS' hS'S
    (fun s : Fin S ↦ gradient (fun θ' ↦ loss (y s) (model (x s) θ')) θ)

private lemma card_filter_tuple_apply_eq {S S' : ℕ} (j : Fin S') (s : Fin S) :
    ((Finset.univ : Finset (Fin S' → Fin S)).filter (fun idx ↦ idx j = s)).card =
      S ^ (S' - 1) := by
  classical
  have hbij :
      ((Finset.univ : Finset (Fin S' → Fin S)).filter (fun idx ↦ idx j = s)).card =
        (Finset.univ : Finset ({i : Fin S' // i ≠ j} → Fin S)).card := by
    refine Finset.card_bij (fun idx _ i ↦ idx i.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro idx₁ h₁ idx₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      refine funext fun i ↦ ?_
      by_cases hi : i = j
      · rw [hi, h₁, h₂]
      · exact congrFun heq ⟨i, hi⟩
    · intro g _
      exact ⟨fun i ↦ if hi : i = j then s else g ⟨i, hi⟩, by simp,
        funext fun ⟨i, hi⟩ ↦ by simp [hi]⟩
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype (fun i : Fin S' ↦ i ≠ j), Finset.card_filter]
  have h1 : ∀ a : Fin S', (if a ≠ j then 1 else 0) + (if a = j then 1 else 0) = 1 :=
    fun a ↦ by by_cases ha : a = j <;> simp [ha]
  have hsum :
      (∑ a : Fin S', if a ≠ j then 1 else 0) + (∑ a : Fin S', if a = j then 1 else 0) = S' := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦ h1 a]
    simp
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  congr 1; omega

private lemma unif_tuple_avg_vec {H : Type*} [AddCommGroup H] [Module ℝ H] {S S' : ℕ}
    (hS : 0 < S) (hS' : 0 < S') (v : Fin S → H) :
    ((Fintype.card (Fin S' → Fin S) : ℝ))⁻¹ •
      ∑ idx : Fin S' → Fin S, (S' : ℝ)⁻¹ • ∑ j : Fin S', v (idx j) =
      (S : ℝ)⁻¹ • ∑ s : Fin S, v s := by
  classical
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hS'_ne : (S' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS'.ne'
  have hcard : Fintype.card (Fin S' → Fin S) = S ^ S' := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hpow : (S : ℝ) ^ S' = (S : ℝ) * (S : ℝ) ^ (S' - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS'.ne'; simp [pow_succ']
  have hswap :
      ∑ idx : Fin S' → Fin S, ∑ j : Fin S', v (idx j) =
        ∑ j : Fin S', ∑ s : Fin S,
          (((Finset.univ : Finset (Fin S' → Fin S)).filter
            (fun idx ↦ idx j = s)).card) • v s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun idx : Fin S' → Fin S ↦ idx j) (fun _ _ ↦ Finset.mem_univ _)
      (fun idx ↦ v (idx j))).symm.trans ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hc : ∑ idx ∈ Finset.univ.filter (fun idx : Fin S' → Fin S ↦ idx j = s), v (idx j) =
        ∑ _idx ∈ Finset.univ.filter (fun idx : Fin S' → Fin S ↦ idx j = s), v s :=
      Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]
    rw [hc, Finset.sum_const]
  rw [hcard, ← Finset.smul_sum, hswap, smul_smul]
  have hinner :
      ∑ j : Fin S', ∑ s : Fin S,
        (((Finset.univ : Finset (Fin S' → Fin S)).filter (fun idx ↦ idx j = s)).card) • v s =
        ((S' : ℝ) * (S : ℝ) ^ (S' - 1)) • ∑ s : Fin S, v s := by
    have h1 : ∀ j : Fin S',
        ∑ s : Fin S, (((Finset.univ : Finset (Fin S' → Fin S)).filter
          (fun idx ↦ idx j = s)).card) • v s = ((S : ℝ) ^ (S' - 1)) • ∑ s : Fin S, v s := by
      intro j; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [card_filter_tuple_apply_eq j s, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
  rw [hinner, smul_smul]
  refine congrArg (· • ∑ s : Fin S, v s) ?_
  push_cast; rw [hpow]
  have hpow_ne : (S : ℝ) ^ (S' - 1) ≠ 0 := pow_ne_zero _ hS_ne
  field_simp [hS_ne, hS'_ne, hpow_ne]

/-- **Tuple minibatch unbiasedness (empirical risk)**: the uniform average of
`sampleMinibatchEmpiricalRisk` over all `S'`-tuples `idx : Fin S' → Fin S` (`0 < S`, `0 < S'`)
equals `empiricalRisk`. -/
theorem unifSampleAvg_sampleMinibatchEmpiricalRisk {X Y Θ : Type*} {S S' : ℕ}
    (hS : 0 < S) (hS' : 0 < S') (x : Fin S → X) (y : Fin S → Y)
    (loss : Y → Y → ℝ) (model : X → Θ → Y) (θ : Θ) :
    ((Fintype.card (Fin S' → Fin S) : ℝ))⁻¹ *
      ∑ idx : Fin S' → Fin S, sampleMinibatchEmpiricalRisk x y loss model idx θ =
      empiricalRisk x y loss model θ := by
  simpa only [sampleMinibatchEmpiricalRisk_def, empiricalRisk_def, smul_eq_mul] using
    unif_tuple_avg_vec hS hS' (fun s : Fin S ↦ loss (y s) (model (x s) θ))

/-- **Tuple minibatch unbiasedness (stochastic gradient)**: the uniform average of
`sampleMinibatchGradient` over all `S'`-tuples `idx : Fin S' → Fin S` (`0 < S`, `0 < S'`)
equals `fullGradient`. -/
theorem unifSampleAvg_sampleMinibatchGradient {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S S' : ℕ} (hS : 0 < S) (hS' : 0 < S')
    (x : Fin S → X) (y : Fin S → Y) (loss : Y → Y → ℝ) (model : X → H → Y) (θ : H) :
    ((Fintype.card (Fin S' → Fin S) : ℝ))⁻¹ •
      ∑ idx : Fin S' → Fin S, sampleMinibatchGradient x y loss model idx θ =
      fullGradient x y loss model θ :=
  unif_tuple_avg_vec hS hS'
    (fun s : Fin S ↦ gradient (fun θ' ↦ loss (y s) (model (x s) θ')) θ)

/-- Uniform probability mass function on `S'`-tuples `Fin S' → Fin S` (`0 < S`). -/
noncomputable def uniformTuplePMF (S S' : ℕ) (hS : 0 < S) : PMF (Fin S' → Fin S) := by
  let _ : Nonempty (Fin S' → Fin S) := ⟨fun _ ↦ ⟨0, hS⟩⟩
  refine PMF.ofFintype (fun _ ↦ ((Fintype.card (Fin S' → Fin S) : ℝ≥0∞))⁻¹) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

lemma uniformTuplePMF_def (S S' : ℕ) (hS : 0 < S) :
    (uniformTuplePMF S S' hS : (Fin S' → Fin S) → ℝ≥0∞) =
      fun _ ↦ ((Fintype.card (Fin S' → Fin S) : ℝ≥0∞))⁻¹ := rfl

/-- **Measure-theoretic unbiasedness of minibatch SGD**: under the uniform probability measure
`(uniformTuplePMF S S' hS).toMeasure` on `Fin S' → Fin S`, the Bochner expectation of
`sampleMinibatchGradient` equals `fullGradient`. -/
theorem expected_sampleMinibatchGradient_uniform {X Y H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S S' : ℕ} (hS : 0 < S) (hS' : 0 < S')
    (x : Fin S → X) (y : Fin S → Y) (loss : Y → Y → ℝ) (model : X → H → Y) (θ : H) :
    ∫ idx : Fin S' → Fin S, sampleMinibatchGradient x y loss model idx θ
      ∂(uniformTuplePMF S S' hS).toMeasure =
      fullGradient x y loss model θ := by
  rw [PMF.integral_eq_sum]
  have hterm : ∀ idx : Fin S' → Fin S,
      (uniformTuplePMF S S' hS idx).toReal • sampleMinibatchGradient x y loss model idx θ =
        ((Fintype.card (Fin S' → Fin S) : ℝ))⁻¹ •
          sampleMinibatchGradient x y loss model idx θ := fun idx ↦ by
    rw [uniformTuplePMF_def, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm, ← Finset.smul_sum]
  exact unifSampleAvg_sampleMinibatchGradient hS hS' x y loss model θ

end GradientMethods

end Papers.arxiv_2511_21466
