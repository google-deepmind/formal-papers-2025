module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton Barnes, Alex Dytso, "Functional
   uniqueness and stability of Gaussian priors in optimal L1 estimation", arXiv:2511.16864 (v1),
   https://arxiv.org/abs/2511.16864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Quantile
public import PaperLib.Probability.Moments.ConditionalCovariance
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
public import TauCeti.MeasureTheory.Function.Sign
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions for Optimal $L^1$ and $L^2$ Estimation Under Gaussian Noise

Core definitions for Barnes and Dytso (`arXiv:2511.16864v1`), under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2511_16864

/-- Unnormalized Gaussian channel kernel `exp (-(x - y)^2 / 2)`. -/
noncomputable def gaussianChannelKernel (x y : ℝ) : ℝ := Real.exp (-(x - y) ^ 2 / 2)
/-- Function-level unfolding of `gaussianChannelKernel`. -/
theorem gaussianChannelKernel_def :
    gaussianChannelKernel = fun x y ↦ Real.exp (-(x - y) ^ 2 / 2) := by rfl
/-- Pointwise evaluation of `gaussianChannelKernel`. -/
@[simp, grind =] theorem gaussianChannelKernel_apply (x y : ℝ) :
    gaussianChannelKernel x y = Real.exp (-(x - y) ^ 2 / 2) := by rfl

/-- Unnormalized marginal observation integral for prior density `f` at `y`. -/
noncomputable def posteriorNorm (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, f x * gaussianChannelKernel x y
/-- Function-level unfolding of `posteriorNorm`. -/
theorem posteriorNorm_def (f : ℝ → ℝ) :
    posteriorNorm f = fun y ↦ ∫ x : ℝ, f x * gaussianChannelKernel x y := by rfl
/-- Pointwise evaluation of `posteriorNorm`. -/
@[simp, grind =] theorem posteriorNorm_apply (f : ℝ → ℝ) (y : ℝ) :
    posteriorNorm f y = ∫ x : ℝ, f x * gaussianChannelKernel x y := by rfl

/-- Posterior density `f_{X|Y}(x | y)` of `X` given `Y = y`. -/
noncomputable def posteriorDensity (f : ℝ → ℝ) (y x : ℝ) : ℝ :=
  f x * gaussianChannelKernel x y / posteriorNorm f y
/-- Function-level unfolding of `posteriorDensity`. -/
theorem posteriorDensity_def (f : ℝ → ℝ) (y : ℝ) :
    posteriorDensity f y = fun x ↦ f x * gaussianChannelKernel x y / posteriorNorm f y := by rfl
/-- Pointwise evaluation of `posteriorDensity`. -/
@[simp, grind =] theorem posteriorDensity_apply (f : ℝ → ℝ) (y x : ℝ) :
    posteriorDensity f y x = f x * gaussianChannelKernel x y / posteriorNorm f y := by rfl

/-- Conditional cumulative distribution function `F_{X|Y}(x | y)` of `X` given `Y = y`. -/
noncomputable def condCdf (f : ℝ → ℝ) (y x : ℝ) : ℝ := ∫ u in Set.Iic x, posteriorDensity f y u
/-- Function-level unfolding of `condCdf`. -/
theorem condCdf_def (f : ℝ → ℝ) (y : ℝ) :
    condCdf f y = fun x ↦ ∫ u in Set.Iic x, posteriorDensity f y u := by rfl
/-- Pointwise evaluation of `condCdf`. -/
@[simp, grind =] theorem condCdf_apply (f : ℝ → ℝ) (y x : ℝ) :
    condCdf f y x = ∫ u in Set.Iic x, posteriorDensity f y u := by rfl

/-- Conditional quantile function `F_{X|Y}^{-1}(p | y) = inf {x : ℝ | p ≤ condCdf f y x}`. -/
noncomputable def condQuantile (f : ℝ → ℝ) (p y : ℝ) : ℝ :=
  sInf {x : ℝ | p ≤ condCdf f y x}
/-- Function-level unfolding of `condQuantile`. -/
theorem condQuantile_def (f : ℝ → ℝ) (p : ℝ) :
    condQuantile f p = fun y ↦ sInf {x : ℝ | p ≤ condCdf f y x} := by rfl
/-- Pointwise evaluation of `condQuantile`. -/
@[simp, grind =] theorem condQuantile_apply (f : ℝ → ℝ) (p y : ℝ) :
    condQuantile f p y = sInf {x : ℝ | p ≤ condCdf f y x} := by rfl

/-- Conditional median estimator `med(X | Y = y) = F_{X|Y}^{-1}(1/2 | y)`. -/
noncomputable def condMedian (f : ℝ → ℝ) (y : ℝ) : ℝ := condQuantile f (1 / 2) y
/-- Function-level unfolding of `condMedian`. -/
theorem condMedian_def (f : ℝ → ℝ) :
    condMedian f = fun y ↦ condQuantile f (1 / 2) y := by rfl
/-- Pointwise evaluation of `condMedian`. -/
@[simp, grind =] theorem condMedian_apply (f : ℝ → ℝ) (y : ℝ) :
    condMedian f y = condQuantile f (1 / 2) y := by rfl

/-- Generalized inverse `ψ^{-1}(x) = sup {y : condMedian f y ≤ x}` of `condMedian f`. -/
noncomputable def condMedianInv (f : ℝ → ℝ) (x : ℝ) : ℝ := sSup {y : ℝ | condMedian f y ≤ x}
/-- Function-level unfolding of `condMedianInv`. -/
theorem condMedianInv_def (f : ℝ → ℝ) :
    condMedianInv f = fun x ↦ sSup {y : ℝ | condMedian f y ≤ x} := by rfl
/-- Pointwise evaluation of `condMedianInv`. -/
@[simp, grind =] theorem condMedianInv_apply (f : ℝ → ℝ) (x : ℝ) :
    condMedianInv f x = sSup {y : ℝ | condMedian f y ≤ x} := by rfl

/-- Conditional mean `E[X | Y = y] = ∫ u, u * f_{X|Y}(u | y)` under the posterior density. -/
noncomputable def posteriorMean (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, u * posteriorDensity f y u
/-- Function-level unfolding of `posteriorMean`. -/
theorem posteriorMean_def (f : ℝ → ℝ) :
    posteriorMean f = fun y ↦ ∫ u : ℝ, u * posteriorDensity f y u := by rfl
/-- Pointwise evaluation of `posteriorMean`. -/
@[simp, grind =] theorem posteriorMean_apply (f : ℝ → ℝ) (y : ℝ) :
    posteriorMean f y = ∫ u : ℝ, u * posteriorDensity f y u := by rfl

/-- Posterior indicator covariance `Cov(1_{X ≤ x}, X | Y = y)`. -/
noncomputable def posteriorCovIndicatorIic (f : ℝ → ℝ) (y x : ℝ) : ℝ :=
  (∫ u in Set.Iic x, u * posteriorDensity f y u) - condCdf f y x * posteriorMean f y
/-- Function-level unfolding of `posteriorCovIndicatorIic`. -/
theorem posteriorCovIndicatorIic_def (f : ℝ → ℝ) (y : ℝ) :
    posteriorCovIndicatorIic f y = fun x ↦
      (∫ u in Set.Iic x, u * posteriorDensity f y u) - condCdf f y x * posteriorMean f y := by rfl
/-- Pointwise evaluation of `posteriorCovIndicatorIic`. -/
@[simp, grind =] theorem posteriorCovIndicatorIic_apply (f : ℝ → ℝ) (y x : ℝ) :
    posteriorCovIndicatorIic f y x =
      (∫ u in Set.Iic x, u * posteriorDensity f y u) - condCdf f y x * posteriorMean f y := by rfl

/-- Predicate class asserting that `f : ℝ → ℝ` is a probability density function on `ℝ`. -/
class IsPriorDensity (f : ℝ → ℝ) : Prop where
  /-- A prior probability density is Borel-measurable. -/
  measurable : Measurable f
  /-- A prior probability density is pointwise nonnegative. -/
  nonneg : ∀ x : ℝ, 0 ≤ f x
  /-- A prior probability density is Lebesgue-integrable. -/
  integrable : Integrable f volume
  /-- A prior probability density integrates to `1` over `ℝ`. -/
  integral_eq_one : ∫ x : ℝ, f x = 1

/-- Equivalence characterization of `IsPriorDensity`. -/
@[simp, grind =] theorem isPriorDensity_iff {f : ℝ → ℝ} : IsPriorDensity f ↔
    Measurable f ∧ (∀ x : ℝ, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x : ℝ, f x = 1 :=
  ⟨fun h ↦ ⟨h.measurable, h.nonneg, h.integrable, h.integral_eq_one⟩,
    fun ⟨hm, hn, hi, h1⟩ ↦ ⟨hm, hn, hi, h1⟩⟩

/-- Integral operator `T_a[f](y) = ∫ x, f(x) sign(x - a y) exp(-(x - y)^2 / 2)`. -/
noncomputable def opT (a : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2)
/-- Function-level unfolding of `opT`. -/
theorem opT_def (a : ℝ) (f : ℝ → ℝ) : opT a f =
    fun y ↦ ∫ x : ℝ, f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) := by rfl
/-- Pointwise evaluation of `opT`. -/
@[simp, grind =] theorem opT_apply (a : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    opT a f y = ∫ x : ℝ, f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) := by rfl

/-- Variance parameter `σ² = a / (1 - a)` associated with linear slope `a ∈ (0, 1)`. -/
noncomputable def hermiteVar (a : ℝ) : ℝ := a / (1 - a)
/-- Function-level unfolding of `hermiteVar`. -/
theorem hermiteVar_def : hermiteVar = fun a ↦ a / (1 - a) := by rfl
/-- Pointwise evaluation of `hermiteVar`. -/
@[simp, grind =] theorem hermiteVar_apply (a : ℝ) : hermiteVar a = a / (1 - a) := by rfl

/-- Scale parameter `σ = √(a / (1 - a))` associated with linear slope `a ∈ (0, 1)`. -/
noncomputable def hermiteStd (a : ℝ) : ℝ := Real.sqrt (hermiteVar a)
/-- Function-level unfolding of `hermiteStd`. -/
theorem hermiteStd_def : hermiteStd = fun a ↦ Real.sqrt (hermiteVar a) := by rfl
/-- Pointwise evaluation of `hermiteStd`. -/
@[simp, grind =] theorem hermiteStd_apply (a : ℝ) :
    hermiteStd a = Real.sqrt (hermiteVar a) := by rfl

/-- Normalization factor `K_n = π^{1/4} 2^{n/2} √(n!) / σ^{n - 1/2}` for `H_n`. -/
noncomputable def hermiteNormConst (a : ℝ) (n : ℕ) : ℝ :=
  (Real.pi ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ)) /
    (hermiteStd a) ^ ((n : ℝ) - 1 / 2)
/-- Function-level unfolding of `hermiteNormConst`. -/
theorem hermiteNormConst_def (a : ℝ) : hermiteNormConst a = fun n : ℕ ↦
    (Real.pi ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ)) /
      (hermiteStd a) ^ ((n : ℝ) - 1 / 2) := by rfl
/-- Pointwise evaluation of `hermiteNormConst`. -/
@[simp, grind =] theorem hermiteNormConst_apply (a : ℝ) (n : ℕ) : hermiteNormConst a n =
    (Real.pi ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ)) /
      (hermiteStd a) ^ ((n : ℝ) - 1 / 2) := by rfl

/-- Scaled Hermite function `H_n(x) = (1 / K_n) exp(x² / (2 σ²)) (d^n / dx^n) exp(-x² / σ²)`. -/
noncomputable def scaledHermite (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 / hermiteNormConst a n) * Real.exp (x ^ 2 / (2 * hermiteVar a)) *
    iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / hermiteVar a))) x
/-- Function-level unfolding of `scaledHermite`. -/
theorem scaledHermite_def (a : ℝ) (n : ℕ) : scaledHermite a n = fun x ↦
    (1 / hermiteNormConst a n) * Real.exp (x ^ 2 / (2 * hermiteVar a)) *
      iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / hermiteVar a))) x := by rfl
/-- Pointwise evaluation of `scaledHermite`. -/
@[simp, grind =] theorem scaledHermite_apply (a : ℝ) (n : ℕ) (x : ℝ) : scaledHermite a n x =
    (1 / hermiteNormConst a n) * Real.exp (x ^ 2 / (2 * hermiteVar a)) *
      iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(u ^ 2 / hermiteVar a))) x := by rfl

/-- Kernel `k_a(x, y) = sign(x - a y) exp(-(y - x)^2 / 2)` of the adjoint operator `T_a^*`. -/
noncomputable def adjointKernel (a x y : ℝ) : ℝ :=
  Real.sign (x - a * y) * Real.exp (-(y - x) ^ 2 / 2)
/-- Function-level unfolding of `adjointKernel`. -/
theorem adjointKernel_def (a : ℝ) : adjointKernel a =
    fun x y ↦ Real.sign (x - a * y) * Real.exp (-(y - x) ^ 2 / 2) := by rfl
/-- Pointwise evaluation of `adjointKernel`. -/
@[simp, grind =] theorem adjointKernel_apply (a x y : ℝ) :
    adjointKernel a x y = Real.sign (x - a * y) * Real.exp (-(y - x) ^ 2 / 2) := by rfl

/-- Adjoint operator `T_a^*[f](x) = ∫ y, sign(x - a y) exp(-(y - x)^2 / 2) f(y)`. -/
noncomputable def opTStar (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, Real.sign (x - a * y) * Real.exp (-(y - x) ^ 2 / 2) * f y
/-- Function-level unfolding of `opTStar`. -/
theorem opTStar_def (a : ℝ) (f : ℝ → ℝ) : opTStar a f =
    fun x ↦ ∫ y : ℝ, Real.sign (x - a * y) * Real.exp (-(y - x) ^ 2 / 2) * f y := by rfl
/-- Pointwise evaluation of `opTStar`. -/
@[simp, grind =] theorem opTStar_apply (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    opTStar a f x = ∫ y : ℝ, Real.sign (x - a * y) * Real.exp (-(y - x) ^ 2 / 2) * f y := by rfl
/-- Expressing `opTStar` in terms of `adjointKernel`. -/
theorem opTStar_eq_integral_adjointKernel (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    opTStar a f x = ∫ y : ℝ, adjointKernel a x y * f y := by rfl

/-- Gaussian-tilted prior density `exp(x^2 (1 - a) / (2 a)) f(x)`. -/
noncomputable def tiltedDensity (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (x ^ 2 * (1 - a) / (2 * a)) * f x
/-- Function-level unfolding of `tiltedDensity`. -/
theorem tiltedDensity_def (a : ℝ) (f : ℝ → ℝ) :
    tiltedDensity a f = fun x ↦ Real.exp (x ^ 2 * (1 - a) / (2 * a)) * f x := by rfl
/-- Pointwise evaluation of `tiltedDensity`. -/
@[simp, grind =] theorem tiltedDensity_apply (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    tiltedDensity a f x = Real.exp (x ^ 2 * (1 - a) / (2 * a)) * f x := by rfl

/-- Minimum squared distance over `[a y - √(2 a ε), a y + √(2 a ε)]`. -/
noncomputable def minSqDist (a ε y : ℝ) : ℝ := sInf ((fun x : ℝ ↦ (x - y) ^ 2 / 2) ''
  Set.Icc (a * y - Real.sqrt (2 * a * ε)) (a * y + Real.sqrt (2 * a * ε)))
/-- Function-level unfolding of `minSqDist`. -/
theorem minSqDist_def (a ε : ℝ) : minSqDist a ε = fun y ↦
    sInf ((fun x : ℝ ↦ (x - y) ^ 2 / 2) ''
      Set.Icc (a * y - Real.sqrt (2 * a * ε)) (a * y + Real.sqrt (2 * a * ε))) := by rfl
/-- Pointwise evaluation of `minSqDist`. -/
@[simp, grind =] theorem minSqDist_apply (a ε y : ℝ) : minSqDist a ε y =
    sInf ((fun x : ℝ ↦ (x - y) ^ 2 / 2) ''
      Set.Icc (a * y - Real.sqrt (2 * a * ε)) (a * y + Real.sqrt (2 * a * ε))) := by rfl

/-- Weighted exponential tail integral controlling the growth of the tilted prior density. -/
noncomputable def decayIntegral (a ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ y : ℝ, Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|
/-- Function-level unfolding of `decayIntegral`. -/
theorem decayIntegral_def (a ε : ℝ) : decayIntegral a ε = fun f ↦
    ∫ y : ℝ, Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y| :=
  by rfl
/-- Pointwise evaluation of `decayIntegral`. -/
@[simp, grind =] theorem decayIntegral_apply (a ε : ℝ) (f : ℝ → ℝ) : decayIntegral a ε f =
    ∫ y : ℝ, Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y| :=
  by rfl

end Papers.arxiv_2511_16864
