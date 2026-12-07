module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07652.ConcentrationTools
public import PaperLib.Analysis.Matrix.LowRankTangent
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Input Hypercontractivity and Moment Benchmarks

Formalizes Section 4.1 (`def:hypercont`, `ass:input distribution`, Gaussian and
uniform scaled sphere benchmarks) and Appendix B.1 (Lemma 3, `lemma:hyper_to_moment`) of
`arXiv:2501.07652v2` under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2501_07652.IsIsotropicVec`, `HasZeroThirdMomentMarginals`,
  `IsHypercontractive`: second-moment isotropy, vanishing third moments, and
  `(4, 2, γ)`-hypercontractivity.
* `Papers.arxiv_2501_07652.HasInputDistProps`, `HasInputDistPropsNonneg`: Assumption 2
  (`ass:input distribution`) for `u : ℕ → Ω → EuclideanSpace ℝ (Fin p)`.
* Polarization identities `IsIsotropicVec.integral_inner_mul_inner` and
  `HasZeroThirdMomentMarginals.integral_inner_mul_inner_sq`.
* Gaussian (`integral_eq_zero_of_hasLaw_stdGaussian`,
  `hasInputDistProps_three_of_hasLaw_stdGaussian`) and uniform scaled sphere
  (`hasInputDistProps_of_hasLaw_uniformScaledSphere`,
  `hasInputDistProps_three_of_hasLaw_uniformScaledSphere`) benchmarks.
* `Papers.arxiv_2501_07652.integral_sum_inner_sq_mul_sum_inner_sq_le` and
  `Papers.arxiv_2501_07652.integral_quadForm_mul_le_of_isHypercontractive`: Lemma 3
  (`lemma:hyper_to_moment`).
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open MeasureTheory ProbabilityTheory Metric
open scoped InnerProductSpace RealInnerProductSpace Matrix ENNReal NNReal BigOperators

/-! ### 1. Distributional definitions (`\label{def:hypercont}`) -/

section Defs

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- `u : Ω → EuclideanSpace ℝ (Fin p)` is isotropic under `μ` if `𝔼[⟪u, x⟫²] = ‖x‖²`. -/
def IsIsotropicVec (u : Ω → EuclideanSpace ℝ (Fin p)) (μ : Measure Ω) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin p), ∫ ω, ⟪u ω, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2

/-- Definitional unfolding of `IsIsotropicVec`. -/
theorem isIsotropicVec_def (u : Ω → EuclideanSpace ℝ (Fin p)) (μ : Measure Ω) :
    IsIsotropicVec u μ =
      (∀ x : EuclideanSpace ℝ (Fin p), ∫ ω, ⟪u ω, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2) := by rfl

/-- Characterization of `IsIsotropicVec`. -/
@[simp] theorem isIsotropicVec_iff {u : Ω → EuclideanSpace ℝ (Fin p)} {μ : Measure Ω} :
    IsIsotropicVec u μ ↔ ∀ x : EuclideanSpace ℝ (Fin p), ∫ ω, ⟪u ω, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2 :=
  Iff.rfl

/-- Applying `IsIsotropicVec` to a vector `x`. -/
theorem IsIsotropicVec.integral_inner_sq {u : Ω → EuclideanSpace ℝ (Fin p)} {μ : Measure Ω}
    (hu : IsIsotropicVec u μ) (x : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪u ω, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2 := hu x

/-- `u : Ω → EuclideanSpace ℝ (Fin p)` has zero third moment marginals if `𝔼[⟪u, x⟫³] = 0`. -/
def HasZeroThirdMomentMarginals (u : Ω → EuclideanSpace ℝ (Fin p)) (μ : Measure Ω) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin p), ∫ ω, ⟪u ω, x⟫_ℝ ^ 3 ∂μ = 0

/-- Definitional unfolding of `HasZeroThirdMomentMarginals`. -/
theorem hasZeroThirdMomentMarginals_def (u : Ω → EuclideanSpace ℝ (Fin p)) (μ : Measure Ω) :
    HasZeroThirdMomentMarginals u μ =
      (∀ x : EuclideanSpace ℝ (Fin p), ∫ ω, ⟪u ω, x⟫_ℝ ^ 3 ∂μ = 0) := by rfl

/-- Characterization of `HasZeroThirdMomentMarginals`. -/
@[simp] theorem hasZeroThirdMomentMarginals_iff {u : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : Measure Ω} : HasZeroThirdMomentMarginals u μ ↔
      ∀ x : EuclideanSpace ℝ (Fin p), ∫ ω, ⟪u ω, x⟫_ℝ ^ 3 ∂μ = 0 := Iff.rfl

/-- Applying `HasZeroThirdMomentMarginals` to a vector `x`. -/
theorem HasZeroThirdMomentMarginals.integral_inner_cube {u : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : Measure Ω} (hu : HasZeroThirdMomentMarginals u μ) (x : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪u ω, x⟫_ℝ ^ 3 ∂μ = 0 := hu x

/-- `u` is `(4, 2, γ)`-hypercontractive (`\label{def:hypercont}`) if
`𝔼[⟪u, x⟫⁴] ≤ γ 𝔼[⟪u, x⟫²]²`. -/
def IsHypercontractive (u : Ω → EuclideanSpace ℝ (Fin p)) (γ : ℝ) (μ : Measure Ω) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin p), ∫ ω, ⟪u ω, x⟫_ℝ ^ 4 ∂μ ≤ γ * (∫ ω, ⟪u ω, x⟫_ℝ ^ 2 ∂μ) ^ 2

/-- Definitional unfolding of `IsHypercontractive`. -/
theorem isHypercontractive_def (u : Ω → EuclideanSpace ℝ (Fin p)) (γ : ℝ) (μ : Measure Ω) :
    IsHypercontractive u γ μ = (∀ x : EuclideanSpace ℝ (Fin p),
      ∫ ω, ⟪u ω, x⟫_ℝ ^ 4 ∂μ ≤ γ * (∫ ω, ⟪u ω, x⟫_ℝ ^ 2 ∂μ) ^ 2) := by rfl

/-- Characterization of `IsHypercontractive`. -/
@[simp] theorem isHypercontractive_iff {u : Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} : IsHypercontractive u γ μ ↔ ∀ x : EuclideanSpace ℝ (Fin p),
      ∫ ω, ⟪u ω, x⟫_ℝ ^ 4 ∂μ ≤ γ * (∫ ω, ⟪u ω, x⟫_ℝ ^ 2 ∂μ) ^ 2 := Iff.rfl

/-- Applying `IsHypercontractive` to a vector `x`. -/
theorem IsHypercontractive.integral_inner_pow_four_le {u : Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : IsHypercontractive u γ μ) (x : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪u ω, x⟫_ℝ ^ 4 ∂μ ≤ γ * (∫ ω, ⟪u ω, x⟫_ℝ ^ 2 ∂μ) ^ 2 := hu x

/-- Monotonicity of `IsHypercontractive` in the constant `γ`. -/
theorem IsHypercontractive.mono {u : Ω → EuclideanSpace ℝ (Fin p)} {γ₁ γ₂ : ℝ} {μ : Measure Ω}
    (hu : IsHypercontractive u γ₁ μ) (hγ : γ₁ ≤ γ₂) : IsHypercontractive u γ₂ μ :=
  fun x ↦ (hu x).trans (mul_le_mul_of_nonneg_right hγ (sq_nonneg _))

/-- Relaxed input distributional properties (`1 ≤ γ`), including `1`-dimensional
spherical inputs. -/
def HasInputDistPropsNonneg (u : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (γ : ℝ) (μ : Measure Ω) :
    Prop :=
  1 ≤ γ ∧ iIndepFun u μ ∧ (∀ t, Measurable (u t)) ∧ (∀ t, MemLp (u t) 4 μ) ∧
    (∀ t, ∫ ω, u t ω ∂μ = 0) ∧ (∀ t, IsIsotropicVec (u t) μ) ∧
    (∀ t, HasZeroThirdMomentMarginals (u t) μ) ∧ (∀ t, IsHypercontractive (u t) γ μ)

/-- Definitional unfolding of `HasInputDistPropsNonneg`. -/
theorem hasInputDistPropsNonneg_def (u : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (μ : Measure Ω) :
    HasInputDistPropsNonneg u γ μ = (1 ≤ γ ∧ iIndepFun u μ ∧ (∀ t, Measurable (u t)) ∧
      (∀ t, MemLp (u t) 4 μ) ∧ (∀ t, ∫ ω, u t ω ∂μ = 0) ∧ (∀ t, IsIsotropicVec (u t) μ) ∧
      (∀ t, HasZeroThirdMomentMarginals (u t) μ) ∧ (∀ t, IsHypercontractive (u t) γ μ)) := by rfl

/-- Characterization of `HasInputDistPropsNonneg`. -/
theorem hasInputDistPropsNonneg_iff {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} :
    HasInputDistPropsNonneg u γ μ ↔ 1 ≤ γ ∧ iIndepFun u μ ∧ (∀ t, Measurable (u t)) ∧
      (∀ t, MemLp (u t) 4 μ) ∧ (∀ t, ∫ ω, u t ω ∂μ = 0) ∧ (∀ t, IsIsotropicVec (u t) μ) ∧
      (∀ t, HasZeroThirdMomentMarginals (u t) μ) ∧ (∀ t, IsHypercontractive (u t) γ μ) := Iff.rfl

/-- Monotonicity of `HasInputDistPropsNonneg` in `γ`. -/
theorem HasInputDistPropsNonneg.mono {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ₁ γ₂ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ₁ μ) (hγ : γ₁ ≤ γ₂) :
    HasInputDistPropsNonneg u γ₂ μ := ⟨hu.1.trans hγ, hu.2.1, hu.2.2.1, hu.2.2.2.1,
  hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, fun t ↦ (hu.2.2.2.2.2.2.2 t).mono hγ⟩

/-- Input distribution assumption (`\label{ass:input distribution}`): independent zero-mean,
isotropic, zero-third-moment-marginal, `(4, 2, γ)`-hypercontractive inputs with `1 < γ`. -/
def HasInputDistProps (u : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (γ : ℝ) (μ : Measure Ω) : Prop :=
  1 < γ ∧ iIndepFun u μ ∧ (∀ t, Measurable (u t)) ∧ (∀ t, MemLp (u t) 4 μ) ∧
    (∀ t, ∫ ω, u t ω ∂μ = 0) ∧ (∀ t, IsIsotropicVec (u t) μ) ∧
    (∀ t, HasZeroThirdMomentMarginals (u t) μ) ∧ (∀ t, IsHypercontractive (u t) γ μ)

/-- Definitional unfolding of `HasInputDistProps`. -/
theorem hasInputDistProps_def (u : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (γ : ℝ) (μ : Measure Ω) :
    HasInputDistProps u γ μ = (1 < γ ∧ iIndepFun u μ ∧ (∀ t, Measurable (u t)) ∧
      (∀ t, MemLp (u t) 4 μ) ∧ (∀ t, ∫ ω, u t ω ∂μ = 0) ∧ (∀ t, IsIsotropicVec (u t) μ) ∧
      (∀ t, HasZeroThirdMomentMarginals (u t) μ) ∧ (∀ t, IsHypercontractive (u t) γ μ)) := by rfl

/-- Characterization of `HasInputDistProps`. -/
theorem hasInputDistProps_iff {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} {μ : Measure Ω} :
    HasInputDistProps u γ μ ↔ 1 < γ ∧ iIndepFun u μ ∧ (∀ t, Measurable (u t)) ∧
      (∀ t, MemLp (u t) 4 μ) ∧ (∀ t, ∫ ω, u t ω ∂μ = 0) ∧ (∀ t, IsIsotropicVec (u t) μ) ∧
      (∀ t, HasZeroThirdMomentMarginals (u t) μ) ∧ (∀ t, IsHypercontractive (u t) γ μ) := Iff.rfl

/-- Weakening `HasInputDistProps` (`1 < γ`) to `HasInputDistPropsNonneg` (`1 ≤ γ`). -/
theorem HasInputDistProps.toNonneg {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistProps u γ μ) : HasInputDistPropsNonneg u γ μ :=
  ⟨hu.1.le, hu.2⟩

/-- Monotonicity of `HasInputDistProps` in `γ`. -/
theorem HasInputDistProps.mono {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ₁ γ₂ : ℝ} {μ : Measure Ω}
    (hu : HasInputDistProps u γ₁ μ) (hγ : γ₁ ≤ γ₂) : HasInputDistProps u γ₂ μ :=
  ⟨hu.1.trans_le hγ, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1,
    hu.2.2.2.2.2.2.1, fun t ↦ (hu.2.2.2.2.2.2.2 t).mono hγ⟩

/-- Strengthening `HasInputDistPropsNonneg` when `1 < γ`. -/
theorem HasInputDistPropsNonneg.to_hasInputDistProps {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {γ : ℝ} {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ μ) (hγ : 1 < γ) :
    HasInputDistProps u γ μ := ⟨hγ, hu.2⟩

/-- Lower bound `1 ≤ γ` from `HasInputDistPropsNonneg`. -/
theorem HasInputDistPropsNonneg.one_le {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ μ) : 1 ≤ γ := hu.1

/-- Independence of the input sequence from `HasInputDistPropsNonneg`. -/
theorem HasInputDistPropsNonneg.iIndepFun {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ μ) : iIndepFun u μ := hu.2.1

/-- Measurability of each input vector from `HasInputDistPropsNonneg`. -/
theorem HasInputDistPropsNonneg.measurable {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ μ) (t : ℕ) : Measurable (u t) := hu.2.2.1 t

/-- `L⁴(μ)` integrability of each input vector from `HasInputDistPropsNonneg`. -/
theorem HasInputDistPropsNonneg.memLp_four {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ μ) (t : ℕ) : MemLp (u t) 4 μ :=
  hu.2.2.2.1 t

/-- Zero mean of each input vector from `HasInputDistPropsNonneg`. -/
theorem HasInputDistPropsNonneg.integral_eq_zero {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ μ) (t : ℕ) : ∫ ω, u t ω ∂μ = 0 :=
  hu.2.2.2.2.1 t

/-- Isotropy of each input vector from `HasInputDistPropsNonneg`. -/
theorem HasInputDistPropsNonneg.isIsotropicVec {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ μ) (t : ℕ) : IsIsotropicVec (u t) μ :=
  hu.2.2.2.2.2.1 t

/-- Vanishing third-moment marginals from `HasInputDistPropsNonneg`. -/
theorem HasInputDistPropsNonneg.hasZeroThirdMomentMarginals
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} {μ : Measure Ω}
    (hu : HasInputDistPropsNonneg u γ μ) (t : ℕ) : HasZeroThirdMomentMarginals (u t) μ :=
  hu.2.2.2.2.2.2.1 t

/-- `(4, 2, γ)`-hypercontractivity from `HasInputDistPropsNonneg`. -/
theorem HasInputDistPropsNonneg.isHypercontractive {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistPropsNonneg u γ μ) (t : ℕ) :
    IsHypercontractive (u t) γ μ := hu.2.2.2.2.2.2.2 t

/-- Strict lower bound `1 < γ` from `HasInputDistProps`. -/
theorem HasInputDistProps.one_lt {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} {μ : Measure Ω}
    (hu : HasInputDistProps u γ μ) : 1 < γ := hu.1

/-- Independence of the input sequence from `HasInputDistProps`. -/
theorem HasInputDistProps.iIndepFun {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} {μ : Measure Ω}
    (hu : HasInputDistProps u γ μ) : iIndepFun u μ := hu.2.1

/-- Measurability of each input vector from `HasInputDistProps`. -/
theorem HasInputDistProps.measurable {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistProps u γ μ) (t : ℕ) : Measurable (u t) := hu.2.2.1 t

/-- `L⁴(μ)` integrability of each input vector from `HasInputDistProps`. -/
theorem HasInputDistProps.memLp_four {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistProps u γ μ) (t : ℕ) : MemLp (u t) 4 μ := hu.2.2.2.1 t

/-- Zero mean of each input vector from `HasInputDistProps`. -/
theorem HasInputDistProps.integral_eq_zero {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistProps u γ μ) (t : ℕ) : ∫ ω, u t ω ∂μ = 0 :=
  hu.2.2.2.2.1 t

/-- Isotropy of each input vector from `HasInputDistProps`. -/
theorem HasInputDistProps.isIsotropicVec {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistProps u γ μ) (t : ℕ) : IsIsotropicVec (u t) μ :=
  hu.2.2.2.2.2.1 t

/-- Vanishing third-moment marginals from `HasInputDistProps`. -/
theorem HasInputDistProps.hasZeroThirdMomentMarginals {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {γ : ℝ} {μ : Measure Ω} (hu : HasInputDistProps u γ μ) (t : ℕ) :
    HasZeroThirdMomentMarginals (u t) μ := hu.2.2.2.2.2.2.1 t

/-- `(4, 2, γ)`-hypercontractivity from `HasInputDistProps`. -/
theorem HasInputDistProps.isHypercontractive {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {μ : Measure Ω} (hu : HasInputDistProps u γ μ) (t : ℕ) : IsHypercontractive (u t) γ μ :=
  hu.2.2.2.2.2.2.2 t

end Defs

/-! ### 2. `MemLp` moment helpers and polarization -/

section MomentHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

private theorem memLp_inner_of_memLp {u : Ω → EuclideanSpace ℝ (Fin p)} {q : ℝ≥0∞}
    (hu : MemLp u q μ) (x : EuclideanSpace ℝ (Fin p)) : MemLp (fun ω ↦ ⟪u ω, x⟫_ℝ) q μ :=
  ((innerSL ℝ x).comp_memLp' hu).ae_eq (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)

private theorem memLp_mul_four_four {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ :=
  let _ := ENNReal.HolderTriple.of_toReal (p := 4) (q := 4) (r := 2) (by constructor <;> norm_num)
  hf.mul hg

private theorem memLp_sq_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun ω ↦ f ω ^ 2) 2 μ :=
  (memLp_mul_four_four hf hf).ae_eq (Filter.Eventually.of_forall fun ω ↦ (sq (f ω)).symm)

private theorem integrable_sq_of_memLp_two {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ f ω ^ 2) μ :=
  (hf.integrable_mul hf).congr (Filter.Eventually.of_forall fun ω ↦ (sq (f ω)).symm)

/-- Polarization identity for an isotropic `L²` random vector:
`∫ ω, ⟪u ω, x⟫ * ⟪u ω, y⟫ ∂μ = ⟪x, y⟫`. -/
theorem IsIsotropicVec.integral_inner_mul_inner {u : Ω → EuclideanSpace ℝ (Fin p)} {μ : Measure Ω}
    (hu_iso : IsIsotropicVec u μ) (hu_lp : MemLp u 2 μ) (x y : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪u ω, x⟫_ℝ * ⟪u ω, y⟫_ℝ ∂μ = ⟪x, y⟫_ℝ := by
  have hi (z) := integrable_sq_of_memLp_two (memLp_inner_of_memLp hu_lp z)
  have hpol : 2 * ∫ ω, ⟪u ω, x⟫_ℝ * ⟪u ω, y⟫_ℝ ∂μ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    have hisub : Integrable (fun ω ↦ ⟪u ω, x + y⟫_ℝ ^ 2 - ⟪u ω, x⟫_ℝ ^ 2) μ :=
      (hi (x + y)).sub (hi x)
    rw [← integral_const_mul, show (fun ω ↦ 2 * (⟪u ω, x⟫_ℝ * ⟪u ω, y⟫_ℝ)) =
        fun ω ↦ (⟪u ω, x + y⟫_ℝ ^ 2 - ⟪u ω, x⟫_ℝ ^ 2) - ⟪u ω, y⟫_ℝ ^ 2 from
      funext fun ω ↦ by rw [inner_add_right]; ring,
      integral_sub hisub (hi y), integral_sub (hi (x + y)) (hi x),
      hu_iso (x + y), hu_iso x, hu_iso y]
  linarith [show ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 = 2 * ⟪x, y⟫_ℝ by rw [norm_add_sq_real]; ring]

/-- Polarization for zero-third-moment-marginal `L⁴` random vectors:
`∫ ω, ⟪u ω, x⟫ * ⟪u ω, y⟫ ^ 2 ∂μ = 0`. -/
theorem HasZeroThirdMomentMarginals.integral_inner_mul_inner_sq {u : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hu3 : HasZeroThirdMomentMarginals u μ)
    (hu_lp : MemLp u 4 μ) (x y : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪u ω, x⟫_ℝ * ⟪u ω, y⟫_ℝ ^ 2 ∂μ = 0 := by
  have h3 (z) : Integrable (fun ω ↦ ⟪u ω, z⟫_ℝ ^ 3) μ :=
    ((memLp_sq_of_memLp_four (memLp_inner_of_memLp hu_lp z)).integrable_mul
      ((memLp_inner_of_memLp hu_lp z).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have h0 : 6 * ∫ ω, ⟪u ω, x⟫_ℝ * ⟪u ω, y⟫_ℝ ^ 2 ∂μ = 0 := by
    have h3sub : Integrable (fun ω ↦ ⟪u ω, x + y⟫_ℝ ^ 3 - ⟪u ω, y - x⟫_ℝ ^ 3) μ :=
      (h3 (x + y)).sub (h3 (y - x))
    rw [← integral_const_mul, show (fun ω ↦ 6 * (⟪u ω, x⟫_ℝ * ⟪u ω, y⟫_ℝ ^ 2)) =
        fun ω ↦ (⟪u ω, x + y⟫_ℝ ^ 3 - ⟪u ω, y - x⟫_ℝ ^ 3) - 2 * ⟪u ω, x⟫_ℝ ^ 3 from
      funext fun ω ↦ by rw [inner_add_right, inner_sub_right]; ring,
      integral_sub h3sub ((h3 x).const_mul 2), integral_sub (h3 (x + y)) (h3 (y - x)),
      integral_const_mul, hu3 (x + y), hu3 (y - x), hu3 x]; ring
  linarith

end MomentHelpers

/-! ### 3. Gaussian and Uniform Scaled Sphere Benchmarks (`main.tex:1497, 1501, 1717-1718`) -/

section Benchmarks

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

private theorem hasLaw_inner_stdGaussian {u : Ω → EuclideanSpace ℝ (Fin p)}
    (hu : HasLaw u (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) (x : EuclideanSpace ℝ (Fin p)) :
    HasLaw (fun ω ↦ ⟪u ω, x⟫_ℝ) (gaussianReal 0 ⟨‖x‖ ^ 2, sq_nonneg _⟩) μ := by
  have _ : IsGaussian (stdGaussian (EuclideanSpace ℝ (Fin p))) := isGaussian_stdGaussian
  have _ := hu.hasGaussianLaw.isProbabilityMeasure
  let v : ℝ≥0 := ⟨‖x‖ ^ 2, sq_nonneg _⟩
  have _ : IsProbabilityMeasure (gaussianReal 0 v) :=
    (isGaussian_gaussianReal 0 v).toIsProbabilityMeasure
  refine ⟨((innerSL ℝ x).continuous.measurable.comp_aemeasurable hu.aemeasurable).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [real_inner_comm]), Measure.ext_of_charFun ?_⟩
  ext t; have hLm : Measurable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, x⟫_ℝ) := by fun_prop
  have hmap : μ.map (fun ω ↦ ⟪u ω, x⟫_ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun z ↦ ⟪z, x⟫_ℝ) := by
    rw [← hu.map_eq, AEMeasurable.map_map_of_aemeasurable hLm.aemeasurable hu.aemeasurable]; rfl
  rw [charFun_gaussianReal (μ := 0) (v := v) t, hmap, charFun_apply_real,
    integral_map hLm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    show (∫ z : EuclideanSpace ℝ (Fin p), Complex.exp (↑t * ↑⟪z, x⟫_ℝ * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ∫ z : EuclideanSpace ℝ (Fin p), Complex.exp (↑⟪z, t • x⟫_ℝ * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin p)) from integral_congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [real_inner_smul_right, Complex.ofReal_mul, mul_comm (t : ℂ) _]),
    ← charFun_apply (t • x), charFun_stdGaussian (t • x), norm_smul, Real.norm_eq_abs]
  congr 1; rw [show (v : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) from rfl,
    show ((|t| * ‖x‖ : ℝ) : ℂ) ^ 2 = ((t ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) by
      rw [← Complex.ofReal_pow, mul_pow, sq_abs]]
  simp [mul_comm, ← neg_div]

/-- A random vector with law `stdGaussian (EuclideanSpace ℝ (Fin p))` has `MemLp u 4 μ`. -/
theorem memLp_four_of_hasLaw_stdGaussian {u : Ω → EuclideanSpace ℝ (Fin p)}
    (hu : HasLaw u (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) : MemLp u 4 μ :=
  have _ : IsGaussian (stdGaussian (EuclideanSpace ℝ (Fin p))) := isGaussian_stdGaussian
  hu.hasGaussianLaw.memLp (by norm_num)

/-- A random vector with law `stdGaussian (EuclideanSpace ℝ (Fin p))` has zero mean. -/
theorem integral_eq_zero_of_hasLaw_stdGaussian {u : Ω → EuclideanSpace ℝ (Fin p)}
    (hu : HasLaw u (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) : ∫ ω, u ω ∂μ = 0 := by
  rw [hu.integral_eq, integral_id_stdGaussian]

/-- A random vector with law `stdGaussian (EuclideanSpace ℝ (Fin p))` is isotropic. -/
theorem isIsotropicVec_of_hasLaw_stdGaussian {u : Ω → EuclideanSpace ℝ (Fin p)}
    (hu : HasLaw u (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) : IsIsotropicVec u μ := fun x ↦ by
  rw [show (fun ω ↦ ⟪u ω, x⟫_ℝ ^ 2) = (· ^ 2) ∘ fun ω ↦ ⟪u ω, x⟫_ℝ from rfl,
    (hasLaw_inner_stdGaussian hu x).integral_comp (Continuous.aestronglyMeasurable
      (continuous_pow 2)), TauCeti.Probability.integral_sq_gaussianReal 0 ⟨‖x‖ ^ 2, sq_nonneg _⟩]
  simp; rfl

/-- A `stdGaussian` random vector has zero third moment marginals. -/
theorem hasZeroThirdMomentMarginals_of_hasLaw_stdGaussian {u : Ω → EuclideanSpace ℝ (Fin p)}
    (hu : HasLaw u (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) :
    HasZeroThirdMomentMarginals u μ := fun x ↦ by
  let v : ℝ≥0 := ⟨‖x‖ ^ 2, sq_nonneg _⟩
  have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, show 2 * 1 + 1 = 3 by norm_num,
    integral_id_gaussianReal, sub_zero] at hcm
  exact ((hasLaw_inner_stdGaussian hu x).integral_comp
    (Continuous.aestronglyMeasurable (continuous_pow 3))).trans hcm

/-- A `stdGaussian` random vector is `(4, 2, 3)`-hypercontractive. -/
theorem isHypercontractive_three_of_hasLaw_stdGaussian {u : Ω → EuclideanSpace ℝ (Fin p)}
    (hu : HasLaw u (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) : IsHypercontractive u 3 μ :=
  fun x ↦ by
    let v : ℝ≥0 := ⟨‖x‖ ^ 2, sq_nonneg _⟩
    rw [show (fun ω ↦ ⟪u ω, x⟫_ℝ ^ 4) = (· ^ 4) ∘ fun ω ↦ ⟪u ω, x⟫_ℝ from rfl,
      (hasLaw_inner_stdGaussian hu x).integral_comp (Continuous.aestronglyMeasurable
        (continuous_pow 4)), show ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 by
        simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v,
      isIsotropicVec_of_hasLaw_stdGaussian hu x]
    exact le_rfl

/-- An independent sequence of `stdGaussian` vectors satisfies `HasInputDistProps u 3 μ`. -/
theorem hasInputDistProps_three_of_hasLaw_stdGaussian {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hind : iIndepFun u μ) (hmeas : ∀ t, Measurable (u t))
    (hu : ∀ t, HasLaw (u t) (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) :
    HasInputDistProps u 3 μ :=
  ⟨by norm_num, hind, hmeas, fun _ ↦ memLp_four_of_hasLaw_stdGaussian (hu _),
    fun _ ↦ integral_eq_zero_of_hasLaw_stdGaussian (hu _),
    fun _ ↦ isIsotropicVec_of_hasLaw_stdGaussian (hu _),
    fun _ ↦ hasZeroThirdMomentMarginals_of_hasLaw_stdGaussian (hu _),
    fun _ ↦ isHypercontractive_three_of_hasLaw_stdGaussian (hu _)⟩

/-- A random vector with law `uniformScaledSphereMeasure p` has `MemLp u 4 μ`. -/
theorem memLp_four_of_hasLaw_uniformScaledSphere {u : Ω → EuclideanSpace ℝ (Fin p)}
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) [IsFiniteMeasure μ] : MemLp u 4 μ := by
  refine MemLp.of_le (memLp_const (Real.sqrt p)) hu.aemeasurable.aestronglyMeasurable ?_
  filter_upwards [ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere hu] with _ hω
  rw [hω, Real.norm_of_nonneg (Real.sqrt_nonneg p)]

/-- A random vector with law `uniformScaledSphereMeasure p` is isotropic. -/
theorem isIsotropicVec_of_hasLaw_uniformScaledSphere {u : Ω → EuclideanSpace ℝ (Fin p)}
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) : IsIsotropicVec u μ := fun x ↦ by
  simpa only [real_inner_comm x] using integral_inner_sq_of_hasLaw_uniformScaledSphere hu x

private theorem map_neg_uniformScaledSphereMeasure (p : ℕ) :
    (uniformScaledSphereMeasure p).map (fun z : EuclideanSpace ℝ (Fin p) ↦ -z) =
      uniformScaledSphereMeasure p := by
  rw [uniformScaledSphereMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  let f : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 → EuclideanSpace ℝ (Fin p) :=
    fun x ↦ Real.sqrt p • (x : EuclideanSpace ℝ (Fin p))
  have hcomp : ((fun z : EuclideanSpace ℝ (Fin p) ↦ -z) ∘ g) =
      g ∘ Subtype.map f (fun _ hx ↦ by simpa using hx) := by
    ext _ i; change -(Real.sqrt p * (_ : EuclideanSpace ℝ (Fin p)) i) =
      Real.sqrt p * (-(_ : EuclideanSpace ℝ (Fin p)) i); ring
  change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map
      ((fun z : EuclideanSpace ℝ (Fin p) ↦ -z) ∘ g) =
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map g
  rw [hcomp, ← Measure.map_map (by fun_prop) (f.continuous.measurable.subtype_map _),
    f.map_uniformSphereMeasure]

/-- A random vector with law `uniformScaledSphereMeasure p` has zero third moment marginals. -/
theorem hasZeroThirdMomentMarginals_of_hasLaw_uniformScaledSphere
    {u : Ω → EuclideanSpace ℝ (Fin p)} (hu : HasLaw u (uniformScaledSphereMeasure p) μ) :
    HasZeroThirdMomentMarginals u μ := fun x ↦ by
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, x⟫_ℝ ^ 3) := by fun_prop
  have hn : (∫ z : EuclideanSpace ℝ (Fin p), ⟪z, x⟫_ℝ ^ 3 ∂uniformScaledSphereMeasure p) =
      -(∫ z : EuclideanSpace ℝ (Fin p), ⟪z, x⟫_ℝ ^ 3 ∂uniformScaledSphereMeasure p) := by
    conv_lhs => rw [← map_neg_uniformScaledSphereMeasure p]
    rw [integral_map (by fun_prop) hc.aestronglyMeasurable, ← integral_neg]
    congr with z; rw [inner_neg_left]; ring
  rw [show (fun ω ↦ ⟪u ω, x⟫_ℝ ^ 3) = (fun z ↦ ⟪z, x⟫_ℝ ^ 3) ∘ u from rfl,
    hu.integral_comp hc.aestronglyMeasurable]; linarith

private theorem isHypercontractive_spherical_two_le (hp : 2 ≤ p)
    {u : Ω → EuclideanSpace ℝ (Fin p)} (hu : HasLaw u (uniformScaledSphereMeasure p) μ) :
    IsHypercontractive u (3 / (1 + 2 / (p : ℝ))) μ := fun x ↦ by
  have hd2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by
    rw [finrank_euclideanSpace_fin]; exact hp
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hmap_sq := TauCeti.Probability.map_sq_inner_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin p)) hd2 x
  rw [finrank_euclideanSpace_fin] at hmap_sq
  have hc4 : Continuous (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, x⟫_ℝ ^ 4) := by fun_prop
  rw [show (fun ω ↦ ⟪u ω, x⟫_ℝ ^ 4) = (fun z ↦ ⟪z, x⟫_ℝ ^ 4) ∘ u from rfl,
    hu.integral_comp hc4.aestronglyMeasurable, uniformScaledSphereMeasure_def,
    integral_map (by fun_prop) hc4.aestronglyMeasurable,
    show (fun z : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
        ⟪Real.sqrt p • (z : EuclideanSpace ℝ (Fin p)), x⟫_ℝ ^ 4) =
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
        (p : ℝ) ^ 2 * (⟪x, (z : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2) ^ 2) from funext fun z ↦ by
      simp only [inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm (z : EuclideanSpace ℝ (Fin p)) x, mul_pow,
        show (Real.sqrt p) ^ 4 = ((Real.sqrt p) ^ 2) ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg p)]
      ring, integral_const_mul, ← integral_map
        (φ := fun z : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
          ⟪x, (z : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2)
        (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)
        (Continuous.aestronglyMeasurable (continuous_pow 2)), hmap_sq,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (continuous_pow 2)),
    show (fun y : ℝ ↦ (‖x‖ ^ 2 * y) ^ 2) = fun y ↦ ‖x‖ ^ 4 * y ^ 2 from funext fun _ ↦ by ring,
    integral_const_mul, TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num)
      (by linarith [show (1 : ℝ) < p by exact_mod_cast (by omega : 1 < p)]) 2,
    isIsotropicVec_of_hasLaw_uniformScaledSphere hu x]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
    Nat.cast_one]
  rw [show 1 / 2 + ((p : ℝ) - 1) / 2 = (p : ℝ) / 2 by ring,
    show (p : ℝ) / 2 + 1 = ((p : ℝ) + 2) / 2 by ring]
  exact (show (p : ℝ) ^ 2 * (‖x‖ ^ 4 * (1 / 2 / ((p : ℝ) / 2) *
      ((1 / 2 + 1) / (((p : ℝ) + 2) / 2)))) = 3 / (1 + 2 / (p : ℝ)) * (‖x‖ ^ 2) ^ 2 by
    field_simp [hp_pos.ne', (by positivity : (p : ℝ) + 2 ≠ 0)]; ring).le

/-- A random vector with law `uniformScaledSphereMeasure p` (`1 ≤ p`) is
`(4, 2, 3 / (1 + 2 / p))`-hypercontractive. -/
theorem isHypercontractive_of_hasLaw_uniformScaledSphere (hp : 1 ≤ p)
    {u : Ω → EuclideanSpace ℝ (Fin p)} [IsProbabilityMeasure μ]
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) :
    IsHypercontractive u (3 / (1 + 2 / (p : ℝ))) μ := by
  by_cases hp1 : p = 1
  · subst hp1; intro x
    have hae : ∀ᵐ ω ∂μ, ⟪u ω, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
      filter_upwards [ae_norm_sq_eq_of_hasLaw_uniformScaledSphere hu] with ω hω
      have h0 : u ω 0 ^ 2 = 1 := by simpa [EuclideanSpace.real_norm_sq_eq] using hω
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.real_norm_sq_eq,
        mul_pow, h0]
    have hae4 : ∀ᵐ ω ∂μ, ⟪u ω, x⟫_ℝ ^ 4 = ‖x‖ ^ 4 := hae.mono fun _ hω ↦ by
      rw [show ⟪u _, x⟫_ℝ ^ 4 = (⟪u _, x⟫_ℝ ^ 2) ^ 2 by ring, hω]; ring
    rw [integral_congr_ae hae, integral_congr_ae hae4, integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
    norm_num; exact (show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring).le
  · exact isHypercontractive_spherical_two_le (by omega) hu

private theorem hasInputDistPropsNonneg_spherical (hp : 1 ≤ p)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} [IsProbabilityMeasure μ]
    (hind : iIndepFun u μ) (hmeas : ∀ t, Measurable (u t))
    (hu : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ) :
    HasInputDistPropsNonneg u (3 / (1 + 2 / (p : ℝ))) μ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h2p : 2 / (p : ℝ) ≤ 2 :=
    (div_le_iff₀ hp_pos).mpr (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp])
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith), hind, hmeas,
    fun _ ↦ memLp_four_of_hasLaw_uniformScaledSphere (hu _),
    fun _ ↦ integral_eq_zero_of_hasLaw_uniformScaledSphere (hu _),
    fun _ ↦ isIsotropicVec_of_hasLaw_uniformScaledSphere (hu _),
    fun _ ↦ hasZeroThirdMomentMarginals_of_hasLaw_uniformScaledSphere (hu _),
    fun _ ↦ isHypercontractive_of_hasLaw_uniformScaledSphere hp (hu _)⟩

/-- For `2 ≤ p`, an independent `uniformScaledSphereMeasure p` sequence satisfies
`HasInputDistProps u (3 / (1 + 2 / p)) μ`. -/
theorem hasInputDistProps_of_hasLaw_uniformScaledSphere (hp : 2 ≤ p)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} [IsProbabilityMeasure μ]
    (hind : iIndepFun u μ) (hmeas : ∀ t, Measurable (u t))
    (hu : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ) :
    HasInputDistProps u (3 / (1 + 2 / (p : ℝ))) μ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h2p : 2 / (p : ℝ) < 2 :=
    (div_lt_iff₀ hp_pos).mpr (by linarith [show (1 : ℝ) < p by exact_mod_cast (by omega : 1 < p)])
  exact (hasInputDistPropsNonneg_spherical (by omega) hind hmeas hu).to_hasInputDistProps
    ((lt_div_iff₀ (by positivity)).mpr (by linarith))

/-- For `1 ≤ p`, an independent `uniformScaledSphereMeasure p` sequence satisfies
`HasInputDistProps u 3 μ`. -/
theorem hasInputDistProps_three_of_hasLaw_uniformScaledSphere (hp : 1 ≤ p)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} [IsProbabilityMeasure μ]
    (hind : iIndepFun u μ) (hmeas : ∀ t, Measurable (u t))
    (hu : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ) :
    HasInputDistProps u 3 μ :=
  ((hasInputDistPropsNonneg_spherical hp hind hmeas hu).mono
    (div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity)))).to_hasInputDistProps
    (by norm_num)

end Benchmarks

/-! ### 4. Lemma B.1 (`\label{lemma:hyper_to_moment}`, `main.tex:1721-1739`) -/

section HyperToMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Vector-sum bilinear quadratic form bound (`\label{lemma:hyper_to_moment}`,
`main.tex:1721-1725`): if `u` is isotropic, `(4, 2, γ)`-hypercontractive (`0 ≤ γ`), and in
`L⁴(μ)`, then for any finite families `q r : ι → EuclideanSpace ℝ (Fin p)`,
`∫ ω, (∑ i, ⟪u ω, q i⟫ ^ 2) * (∑ j, ⟪u ω, r j⟫ ^ 2) ∂μ ≤`
`γ * (∑ i, ‖q i‖ ^ 2) * (∑ j, ‖r j‖ ^ 2)`. -/
theorem integral_sum_inner_sq_mul_sum_inner_sq_le {p : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hγ : 0 ≤ γ) (hu_lp : MemLp u 4 μ)
    (hu_iso : IsIsotropicVec u μ) (hu_hc : IsHypercontractive u γ μ)
    (q : ι → EuclideanSpace ℝ (Fin p)) (r : κ → EuclideanSpace ℝ (Fin p)) :
    ∫ ω, (∑ i : ι, ⟪u ω, q i⟫_ℝ ^ 2) * (∑ j : κ, ⟪u ω, r j⟫_ℝ ^ 2) ∂μ ≤
      γ * (∑ i : ι, ‖q i‖ ^ 2) * (∑ j : κ, ‖r j‖ ^ 2) := by
  have h2 (v) := memLp_sq_of_memLp_four (memLp_inner_of_memLp hu_lp v)
  have hint (i : ι) (j : κ) : Integrable (fun ω ↦ ⟪u ω, q i⟫_ℝ ^ 2 * ⟪u ω, r j⟫_ℝ ^ 2) μ :=
    (h2 (q i)).integrable_mul (h2 (r j))
  have h4 (v : EuclideanSpace ℝ (Fin p)) : ∫ ω, (⟪u ω, v⟫_ℝ ^ 2) ^ 2 ∂μ ≤ γ * (‖v‖ ^ 2) ^ 2 := by
    simpa only [hu_iso v, show ∀ z : ℝ, (z ^ 2) ^ 2 = z ^ 4 by intro _; ring] using hu_hc v
  have hterm (i : ι) (j : κ) :
      ∫ ω, ⟪u ω, q i⟫_ℝ ^ 2 * ⟪u ω, r j⟫_ℝ ^ 2 ∂μ ≤ γ * ‖q i‖ ^ 2 * ‖r j‖ ^ 2 :=
    le_of_sq_le_sq ((TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (h2 (q i)) (h2 (r j))).trans <| (mul_le_mul (h4 (q i)) (h4 (r j))
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans_eq (by ring)) (by positivity)
  rw [show (fun ω ↦ (∑ i : ι, ⟪u ω, q i⟫_ℝ ^ 2) * (∑ j : κ, ⟪u ω, r j⟫_ℝ ^ 2)) =
      fun ω ↦ ∑ i : ι, ∑ j : κ, ⟪u ω, q i⟫_ℝ ^ 2 * ⟪u ω, r j⟫_ℝ ^ 2 from funext fun _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  calc ∑ i : ι, ∫ ω, ∑ j : κ, ⟪u ω, q i⟫_ℝ ^ 2 * ⟪u ω, r j⟫_ℝ ^ 2 ∂μ
      = ∑ i : ι, ∑ j : κ, ∫ ω, ⟪u ω, q i⟫_ℝ ^ 2 * ⟪u ω, r j⟫_ℝ ^ 2 ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
    _ ≤ ∑ i : ι, ∑ j : κ, γ * ‖q i‖ ^ 2 * ‖r j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = γ * (∑ i : ι, ‖q i‖ ^ 2) * (∑ j : κ, ‖r j‖ ^ 2) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Matrix quadratic-form moment bound (`\label{lemma:hyper_to_moment}`, `main.tex:1721-1725`):
`∫ ω, ((u ω).ofLp ⬝ᵥ (Q * Qᵀ) *ᵥ (u ω).ofLp) * ((u ω).ofLp ⬝ᵥ (R * Rᵀ) *ᵥ (u ω).ofLp) ∂μ ≤
γ * Matrix.matrixFrobNorm Q ^ 2 * Matrix.matrixFrobNorm R ^ 2`. -/
theorem integral_quadForm_mul_le_of_isHypercontractive {p d : ℕ}
    {u : Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hγ : 0 < γ) (hu_lp : MemLp u 4 μ)
    (hu_iso : IsIsotropicVec u μ) (hu_hc : IsHypercontractive u γ μ)
    (Q R : Matrix (Fin p) (Fin d) ℝ) :
    ∫ ω, ((u ω).ofLp ⬝ᵥ (Q * Qᵀ) *ᵥ (u ω).ofLp) *
        ((u ω).ofLp ⬝ᵥ (R * Rᵀ) *ᵥ (u ω).ofLp) ∂μ ≤
      γ * Matrix.matrixFrobNorm Q ^ 2 * Matrix.matrixFrobNorm R ^ 2 := by
  have hquad (M : Matrix (Fin p) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
      v.ofLp ⬝ᵥ (M * Mᵀ) *ᵥ v.ofLp = ∑ j : Fin d, ⟪v, WithLp.toLp 2 (M.col j)⟫_ℝ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.col_apply, sq,
      Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfrob (M : Matrix (Fin p) (Fin d) ℝ) :
      Matrix.matrixFrobNorm M ^ 2 = ∑ j : Fin d, ‖WithLp.toLp 2 (M.col j)‖ ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [EuclideanSpace.real_norm_sq_eq, Matrix.col_apply, Real.norm_eq_abs]
  simp_rw [hquad Q, hquad R, hfrob Q, hfrob R]
  exact integral_sum_inner_sq_mul_sum_inner_sq_le hγ.le hu_lp hu_iso hu_hc
    (fun j ↦ WithLp.toLp 2 (Q.col j)) (fun j ↦ WithLp.toLp 2 (R.col j))

end HyperToMoment

end Papers.arxiv_2501_07652
