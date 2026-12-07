module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Lafargue, Adriana Laurindo
   Monteiro, Emmanuelle Claeys, Laurent Risser, Jean-Michel Loubes, "Exposing the Illusion of
   Fairness: Auditing Vulnerabilities to Distributional Manipulation Attacks", arXiv:2507.20708
   (v3), https://arxiv.org/abs/2507.20708. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20708.Defs
public import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Entropic Projection and KL Fairwashing

Formalization of Section 5.1, Theorem 1, and Proposition 1 of Lafargue, Monteiro, Claeys,
Risser, and Loubes (`arXiv:2507.20708v3`).

## Main declarations

* `Papers.arxiv_2507_20708.empiricalPhiMean`, `Papers.arxiv_2507_20708.empiricalPhiCov`,
  `Papers.arxiv_2507_20708.entropicPartition`, `Papers.arxiv_2507_20708.entropicDualObj`,
  `Papers.arxiv_2507_20708.entropicWeight`,
  `Papers.arxiv_2507_20708.entropicTiltMeasure`: empirical moments, covariance, partition
  function, dual objective, and Gibbs-tilted projection measure.
* `Papers.arxiv_2507_20708.entropicDualObj_strictConvexOn`,
  `Papers.arxiv_2507_20708.entropicDualObj_existsUnique_isMinOn`,
  `Papers.arxiv_2507_20708.entropicProjection_tilt_existsUnique`,
  `Papers.arxiv_2507_20708.entropicProjection_existsUnique`: Theorem 1 existence, uniqueness,
  strict convexity, and exponential-tilting representation.
* `Papers.arxiv_2507_20708.targetFourUnnorm_momentConstraintSet_empty`,
  `Papers.arxiv_2507_20708.empiricalPhiCov_phiFour_det_zero`: Erratum 1 disproofs for
  `\eqref{KLconstraint}`.
* `Papers.arxiv_2507_20708.phiThree`, `Papers.arxiv_2507_20708.targetThree`,
  `Papers.arxiv_2507_20708.fairwashing_balanced_existsUnique`,
  `Papers.arxiv_2507_20708.fairwashing_proportional_existsUnique`,
  `Papers.arxiv_2507_20708.balanced_vs_proportional_klDiv_ne`: repaired 3-component
  normalized Proposition 1 and witness showing balanced vs proportional yield
  distinct KL divergences.

## Source correspondence

* Section 5.1 (`\label{sec:KL}`, `main_all.tex:201-237`): `entropicDualObj_strictConvexOn`,
  `entropicDualObj_existsUnique_isMinOn`, `entropicProjection_tilt_existsUnique`,
  `entropicProjection_existsUnique`.
* Section 5.1 (`\eqref{KLconstraint}`, `main_all.tex:243-256`) and Appendix H.1
  (`main_all.tex:1012-1021`): `fairwashing_balanced_existsUnique`,
  `fairwashing_proportional_existsUnique`.

## Formalization Notes

* `\eqref{KLconstraint}` (`main_all.tex:243-245`): unnormalized counts `(λ₀+δ₀, λ₁-δ₁, n₁, n₀)`
  render `momentConstraintSet` empty whenever `n₁ + n₀ ≠ 1`, and the fourth coordinate `1 - s`
  makes `empiricalPhiCov phiFour Z` singular (`det = 0`), repaired via `phiThree`/`targetThree`.
* Proposition 1 (`\label{th:FWKL}`, `main_all.tex:249-256`): balanced and proportional choices
  generally have distinct KL divergences (`balanced_vs_proportional_klDiv_ne`), so optimality holds
  relative to the prescribed `targetThree` moment constraints rather than globally over all `DI`
  targets.
-/

public section
noncomputable section

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2507_20708

section EntropicFoundations
variable {E : Type*} {n k : ℕ} (Φ : E → Fin k → ℝ) (Z : Fin n → E)

/-- Empirical mean of coordinate `j` of `Φ` over `Z : Fin n → E`. -/
def empiricalPhiMean (j : Fin k) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (Z i) j

/-- Definitional equation for `empiricalPhiMean`. -/
theorem empiricalPhiMean_def :
    empiricalPhiMean Φ Z = fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (Z i) j := by rfl

/-- Pointwise evaluation of `empiricalPhiMean`. -/
@[simp] theorem empiricalPhiMean_apply (j : Fin k) :
    empiricalPhiMean Φ Z j = (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (Z i) j := by rfl

/-- Empirical covariance matrix of `Φ` over `Z : Fin n → E`. -/
def empiricalPhiCov : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun j l ↦ (n : ℝ)⁻¹ *
  ∑ i : Fin n, (Φ (Z i) j - empiricalPhiMean Φ Z j) * (Φ (Z i) l - empiricalPhiMean Φ Z l)

/-- Definitional equation for `empiricalPhiCov`. -/
theorem empiricalPhiCov_def : empiricalPhiCov Φ Z = Matrix.of fun j l ↦ (n : ℝ)⁻¹ * ∑ i,
    (Φ (Z i) j - empiricalPhiMean Φ Z j) * (Φ (Z i) l - empiricalPhiMean Φ Z l) := by rfl

/-- Entrywise evaluation of `empiricalPhiCov`. -/
@[simp] theorem empiricalPhiCov_apply (j l : Fin k) : empiricalPhiCov Φ Z j l = (n : ℝ)⁻¹ *
    ∑ i, (Φ (Z i) j - empiricalPhiMean Φ Z j) * (Φ (Z i) l - empiricalPhiMean Φ Z l) := by rfl

/-- Entropic partition function $Z(\xi) = \frac{1}{n}\sum_i \exp\langle\Phi(Z_i),\xi\rangle$. -/
def entropicPartition (ξ : Fin k → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (∑ j : Fin k, Φ (Z i) j * ξ j)

/-- Definitional equation for `entropicPartition`. -/
theorem entropicPartition_def : entropicPartition Φ Z =
    fun ξ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (∑ j : Fin k, Φ (Z i) j * ξ j) := by rfl

/-- Pointwise evaluation of `entropicPartition`. -/
@[simp] theorem entropicPartition_apply (ξ : Fin k → ℝ) :
    entropicPartition Φ Z ξ = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (∑ j, Φ (Z i) j * ξ j) := by rfl

/-- Dual objective $H(\xi) = \log Z(\xi) - \langle \xi, t \rangle$. -/
def entropicDualObj (t ξ : Fin k → ℝ) : ℝ := Real.log (entropicPartition Φ Z ξ) - ∑ j, ξ j * t j

/-- Definitional equation for `entropicDualObj`. -/
theorem entropicDualObj_def (t : Fin k → ℝ) : entropicDualObj Φ Z t =
    fun ξ ↦ Real.log (entropicPartition Φ Z ξ) - ∑ j, ξ j * t j := by rfl

/-- Pointwise evaluation of `entropicDualObj`. -/
@[simp] theorem entropicDualObj_apply (t ξ : Fin k → ℝ) :
    entropicDualObj Φ Z t ξ = Real.log (entropicPartition Φ Z ξ) - ∑ j, ξ j * t j := by rfl

/-- Tilt weight $\lambda_i(\xi) = \exp(\langle\xi,\Phi(Z_i)\rangle - \log Z(\xi))$. -/
def entropicWeight (ξ : Fin k → ℝ) (i : Fin n) : ℝ :=
  Real.exp ((∑ j : Fin k, ξ j * Φ (Z i) j) - Real.log (entropicPartition Φ Z ξ))

/-- Definitional equation for `entropicWeight`. -/
theorem entropicWeight_def (ξ : Fin k → ℝ) : entropicWeight Φ Z ξ =
    fun i ↦ Real.exp ((∑ j, ξ j * Φ (Z i) j) - Real.log (entropicPartition Φ Z ξ)) := by rfl

/-- Pointwise evaluation of `entropicWeight`. -/
@[simp] theorem entropicWeight_apply (ξ : Fin k → ℝ) (i : Fin n) : entropicWeight Φ Z ξ i =
    Real.exp ((∑ j : Fin k, ξ j * Φ (Z i) j) - Real.log (entropicPartition Φ Z ξ)) := by rfl

/-- Exponentially tilted measure $\frac{1}{n} \sum_i \lambda_i(\xi) \delta_{Z_i}$. -/
def entropicTiltMeasure [MeasurableSpace E] (ξ : Fin k → ℝ) : Measure E :=
  finiteProbMeasure Z (fun i ↦ (n : ℝ)⁻¹ * entropicWeight Φ Z ξ i)

/-- Definitional equation for `entropicTiltMeasure`. -/
theorem entropicTiltMeasure_def [MeasurableSpace E] (ξ : Fin k → ℝ) : entropicTiltMeasure Φ Z ξ =
    finiteProbMeasure Z (fun i ↦ (n : ℝ)⁻¹ * entropicWeight Φ Z ξ i) := by rfl

/-- Evaluation of `entropicTiltMeasure` on a measurable set. -/
theorem entropicTiltMeasure_apply [MeasurableSpace E] (ξ : Fin k → ℝ) {s : Set E}
    (hs : MeasurableSet s) : entropicTiltMeasure Φ Z ξ s = ∑ i : Fin n,
      ENNReal.ofReal ((n : ℝ)⁻¹ * entropicWeight Φ Z ξ i) * s.indicator 1 (Z i) := by
  rw [entropicTiltMeasure_def, finiteProbMeasure_apply Z _ hs]

/-- Strict positivity of `entropicPartition` when `n ≠ 0`. -/
theorem entropicPartition_pos (ξ : Fin k → ℝ) (hn : n ≠ 0) : 0 < entropicPartition Φ Z ξ :=
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  mul_pos (by positivity) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Strict positivity of `entropicWeight`. -/
theorem entropicWeight_pos (ξ : Fin k → ℝ) (i : Fin n) : 0 < entropicWeight Φ Z ξ i :=
  Real.exp_pos _

/-- Ratio form `exp ⟨ξ, Φ (Z i)⟩ / entropicPartition Φ Z ξ` for `entropicWeight`. -/
theorem entropicWeight_eq_div (ξ : Fin k → ℝ) (i : Fin n) (hn : n ≠ 0) :
    entropicWeight Φ Z ξ i = Real.exp (∑ j, ξ j * Φ (Z i) j) / entropicPartition Φ Z ξ := by
  rw [entropicWeight_apply, Real.exp_sub, Real.exp_log (entropicPartition_pos Φ Z ξ hn)]

/-- Normalized tilt weights `(n : ℝ)⁻¹ * entropicWeight Φ Z ξ i` form a weight vector. -/
theorem isWeightVec_entropicWeight (ξ : Fin k → ℝ) (hn : n ≠ 0) :
    IsWeightVec (fun i ↦ (n : ℝ)⁻¹ * entropicWeight Φ Z ξ i) := by
  refine ⟨fun i ↦ mul_nonneg (by positivity) (entropicWeight_pos Φ Z ξ i).le, ?_⟩
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ entropicWeight_eq_div Φ Z ξ i hn,
    ← Finset.sum_div, ← mul_div_assoc]; simp_rw [mul_comm (ξ _)]
  rw [← entropicPartition_apply, div_self (entropicPartition_pos Φ Z ξ hn).ne']

/-- `entropicTiltMeasure Φ Z ξ` is a probability measure whenever `n ≠ 0`. -/
theorem isProbabilityMeasure_entropicTiltMeasure [MeasurableSpace E] (ξ : Fin k → ℝ)
    (hn : n ≠ 0) : IsProbabilityMeasure (entropicTiltMeasure Φ Z ξ) :=
  isProbabilityMeasure_finiteProbMeasure Z (isWeightVec_entropicWeight Φ Z ξ hn)
end EntropicFoundations

private lemma sum_mul_add_smul {k : ℕ} (c x y : Fin k → ℝ) (a b : ℝ) : ∑ j : Fin k, c j *
    (a * x j + b * y j) = a * (∑ j, c j * x j) + b * (∑ j, c j * y j) := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma nonempty_fin_of_pos_weights {n : ℕ} {w : Fin n → ℝ} (hw : ∑ i, w i = 1) :
    n ≠ 0 := fun h ↦ by subst h; simp at hw
private lemma continuous_finset_sup' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  revert hs; refine Finset.induction_on s (fun hs ↦ (Finset.not_nonempty_empty hs).elim) ?_
  intro a s _ ih _; rcases s.eq_empty_or_nonempty with rfl | hs'
  · simpa using hf a
  · simpa only [Finset.sup'_insert hs'] using (hf a).sup (ih hs')

section CovarianceAndDual
variable {E : Type*} {n k : ℕ} (Φ : E → Fin k → ℝ) (Z : Fin n → E)
/-- Quadratic form identity for `empiricalPhiCov`. -/
theorem dotProduct_empiricalPhiCov_mulVec (η : Fin k → ℝ) : η ⬝ᵥ (empiricalPhiCov Φ Z *ᵥ η) =
    (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ j : Fin k, η j * (Φ (Z i) j - empiricalPhiMean Φ Z j)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, empiricalPhiCov_apply, sq, Finset.mul_sum, Finset.sum_mul]
  rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Kernel characterization of `empiricalPhiCov Φ Z` when `n ≠ 0`. -/
theorem empiricalPhiCov_mulVec_eq_zero_iff (hn : n ≠ 0) (η : Fin k → ℝ) :
    empiricalPhiCov Φ Z *ᵥ η = 0 ↔
      ∀ i : Fin n, ∑ j : Fin k, η j * (Φ (Z i) j - empiricalPhiMean Φ Z j) = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hq : (n : ℝ)⁻¹ *
        ∑ i, (∑ j, η j * (Φ (Z i) j - empiricalPhiMean Φ Z j)) ^ 2 = 0 := by
      simpa [dotProduct_empiricalPhiCov_mulVec] using congrArg (η ⬝ᵥ ·) h
    have hs := (mul_eq_zero.mp hq).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn))
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hs i (Finset.mem_univ i))
  · ext j; simp only [Matrix.mulVec, dotProduct, empiricalPhiCov_apply, Pi.zero_apply,
      Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← mul_zero ((n : ℝ)⁻¹ * (Φ (Z i) j - empiricalPhiMean Φ Z j)), ← h i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Invertibility of `empiricalPhiCov Φ Z` kills constant linear combinations. -/
theorem eq_zero_of_const_sum_mul_of_isUnit_det (hn : n ≠ 0)
    (hcov : IsUnit (empiricalPhiCov Φ Z).det) {η : Fin k → ℝ}
    (hc : ∃ c : ℝ, ∀ i : Fin n, ∑ j : Fin k, η j * Φ (Z i) j = c) : η = 0 := by
  obtain ⟨c, hc⟩ := hc; have hmean : ∑ j, η j * empiricalPhiMean Φ Z j = c := by
    simp only [empiricalPhiMean_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [mul_left_comm (η _) (n : ℝ)⁻¹, ← Finset.mul_sum, hc, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]
  by_contra hne; exact hcov.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨η, hne,
    (empiricalPhiCov_mulVec_eq_zero_iff Φ Z hn η).mpr fun i ↦ by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hc i, hmean, sub_self]⟩)
/-- Invertibility of `empiricalPhiCov Φ Z` kills `η` orthogonal to all `Φ (Z i) - t`. -/
theorem eq_zero_of_sum_mul_sub_eq_zero (t : Fin k → ℝ) (hn : n ≠ 0)
    (hcov : IsUnit (empiricalPhiCov Φ Z).det) {η : Fin k → ℝ}
    (h0 : ∀ i : Fin n, ∑ j : Fin k, η j * (Φ (Z i) j - t j) = 0) : η = 0 :=
  eq_zero_of_const_sum_mul_of_isUnit_det Φ Z hn hcov ⟨∑ j : Fin k, η j * t j, fun i ↦ by
    simpa [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using h0 i⟩
/-- Strict convexity of `entropicDualObj Φ Z t` when `n ≠ 0` and covariance is invertible. -/
theorem entropicDualObj_strictConvexOn (t : Fin k → ℝ) (hn : n ≠ 0)
    (hcov : IsUnit (empiricalPhiCov Φ Z).det) :
    StrictConvexOn ℝ Set.univ (entropicDualObj Φ Z t) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let S (ξ : Fin k → ℝ) := ∑ i : Fin n, Real.exp (∑ j : Fin k, Φ (Z i) j * ξ j)
  have hS (ξ) : 0 < S ξ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let u (ξ : Fin k → ℝ) (i : Fin n) := (∑ j : Fin k, Φ (Z i) j * ξ j) - Real.log (S ξ)
  have hu_sum (ξ) : ∑ i, Real.exp (u ξ i) = 1 := by
    simp_rw [u, Real.exp_sub, Real.exp_log (hS ξ), ← Finset.sum_div]; exact div_self (hS ξ).ne'
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, u ξ₁ i ≠ u ξ₂ i := by
    by_contra hall; push Not at hall; refine hne (sub_eq_zero.mp
      (eq_zero_of_const_sum_mul_of_isUnit_det Φ Z hn hcov ⟨Real.log (S ξ₁) - Real.log (S ξ₂),
        fun i ↦ by have hi := hall i; dsimp only [u] at hi; simp_rw [Pi.sub_apply, sub_mul,
          Finset.sum_sub_distrib, mul_comm _ (Φ (Z i) _)]; linarith⟩))
  have hlt_sum : ∑ i, Real.exp (a * u ξ₁ i + b * u ξ₂ i) <
      ∑ i, (a * Real.exp (u ξ₁ i) + b * Real.exp (u ξ₂ i)) := by
    refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ _, ?_⟩
    · intro i _
      simpa only [smul_eq_mul] using
        strictConvexOn_exp.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
    · simpa only [smul_eq_mul] using
        strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hi₀ ha hb hab
  have hdiv : S (a • ξ₁ + b • ξ₂) / Real.exp (a * Real.log (S ξ₁) + b * Real.log (S ξ₂)) < 1 := by
    rw [Finset.sum_div]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_lt (hlt_sum.trans_eq ?_)
    · rw [← Real.exp_sub]; congr 1; simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sum_mul_add_smul]; ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu_sum, hu_sum]; linarith
  have hS_lt := (Real.log_lt_log (hS _) ((div_lt_one (Real.exp_pos _)).mp hdiv)).trans_eq
    (Real.log_exp _)
  simp only [entropicDualObj_apply, entropicPartition_apply, inv_mul_eq_div, smul_eq_mul]
  rw [Real.log_div (hS _).ne' hn_pos.ne', Real.log_div (hS _).ne' hn_pos.ne',
    Real.log_div (hS _).ne' hn_pos.ne']
  have hlt := sum_mul_add_smul t ξ₁ ξ₂ a b; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_comm _ (t _)]; linarith [hlt, show a * Real.log n + b * Real.log n = Real.log n by
    linear_combination Real.log n * hab]
/-- Coercivity of `entropicDualObj Φ Z t` under positive convex hull representation. -/
theorem entropicDualObj_coercive (t : Fin k → ℝ) {w : Fin n → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i : Fin n, w i = 1) (ht : ∀ j, t j = ∑ i : Fin n, w i * Φ (Z i) j)
    (hcov : IsUnit (empiricalPhiCov Φ Z).det) :
    ∃ c₀ > 0, ∀ ξ : Fin k → ℝ, c₀ * ‖ξ‖ - Real.log n ≤ entropicDualObj Φ Z t ξ := by
  have hn := nonempty_fin_of_pos_weights hw_sum; have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  by_cases hk : k = 0
  · subst hk; refine ⟨1, one_pos, fun (ξ : Fin 0 → ℝ) ↦ ?_⟩; rw [Subsingleton.elim ξ 0, norm_zero]
    simp [entropicDualObj_apply, entropicPartition_apply, hn_ne, hlog_nn]
  let ψ : (Fin k → ℝ) → ℝ := fun η ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
    ∑ j : Fin k, η j * (Φ (Z i) j - t j)
  have hψ_pos : ∀ η : Fin k → ℝ, η ≠ 0 → 0 < ψ η := fun η hη ↦ by
    rw [Finset.lt_sup'_iff]; by_contra hall; push Not at hall
    have hsum0 : ∑ i : Fin n, w i * ∑ j : Fin k, η j * (Φ (Z i) j - t j) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp_rw [← mul_assoc, mul_comm (w _) (η j), mul_assoc, ← Finset.mul_sum, mul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← ht, hw_sum, one_mul, sub_self, mul_zero]
    exact hη (eq_zero_of_sum_mul_sub_eq_zero Φ Z t hn hcov fun i ↦ (mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonpos fun i' hi' ↦ mul_nonpos_of_nonneg_of_nonpos (hw_pos i').le
        (hall i' hi')).mp hsum0 i (Finset.mem_univ i))).resolve_left (hw_pos i).ne')
  obtain ⟨η₀, hη₀_mem, hη₀_min⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_isMinOn
    ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1, by simp [Pi.norm_single]⟩ (continuous_finset_sup'
    Finset.univ Finset.univ_nonempty (f := fun i (η : Fin k → ℝ) ↦ ∑ j, η j * (Φ (Z i) j - t j))
    fun _ ↦ by fun_prop).continuousOn
  refine ⟨ψ η₀, hψ_pos η₀ fun h0 ↦ (by norm_num : (1 : ℝ) ≠ 0) (by
    simpa [h0] using hη₀_mem.symm), fun ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp [entropicDualObj_apply, entropicPartition_apply, hn_ne, hlog_nn]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ; let η : Fin k → ℝ := (‖ξ‖)⁻¹ • ξ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ ∑ j : Fin k, η j * (Φ (Z i) j - t j))
  have hc_pt : ψ η₀ * ‖ξ‖ ≤ ∑ j : Fin k, ξ j * (Φ (Z i₀) j - t j) := by
    refine (mul_le_mul_of_nonneg_right ((hη₀_min ?_).trans_eq hi₀) hξ_pos.le).trans_eq ?_
    · simp [η, norm_smul, inv_mul_cancel₀ hξ_pos.ne']
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [η, Pi.smul_apply,
        smul_eq_mul]; field_simp [hξ_pos.ne']
  have hsum_eq : ∑ i : Fin n, Real.exp (∑ j : Fin k, ξ j * (Φ (Z i) j - t j)) =
      (n : ℝ) * entropicPartition Φ Z ξ * Real.exp (-∑ j : Fin k, ξ j * t j) := by
    rw [entropicPartition_apply, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Real.exp_add]; congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (Φ (Z i) _)]; ring
  have hsingle : Real.exp (∑ j : Fin k, ξ j * (Φ (Z i₀) j - t j)) ≤
      ∑ i : Fin n, Real.exp (∑ j : Fin k, ξ j * (Φ (Z i) j - t j)) :=
    Finset.single_le_sum (f := fun i ↦ Real.exp (∑ j : Fin k, ξ j * (Φ (Z i) j - t j)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hlog := Real.log_le_log (Real.exp_pos _) ((Real.exp_le_exp.mpr hc_pt).trans
    (hsingle.trans_eq hsum_eq))
  rw [Real.log_exp, Real.log_mul (mul_pos hn_pos (entropicPartition_pos Φ Z ξ hn)).ne'
    (Real.exp_pos _).ne', Real.log_mul hn_ne (entropicPartition_pos Φ Z ξ hn).ne',
    Real.log_exp] at hlog; rw [entropicDualObj_apply]; linarith
/-- Existence and uniqueness of the global minimizer of `entropicDualObj Φ Z t`. -/
theorem entropicDualObj_existsUnique_isMinOn (t : Fin k → ℝ) {w : Fin n → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (ht : ∀ j, t j = ∑ i : Fin n, w i * Φ (Z i) j) (hcov : IsUnit (empiricalPhiCov Φ Z).det) :
    ∃! ξt : Fin k → ℝ, IsMinOn (entropicDualObj Φ Z t) Set.univ ξt := by
  have hn := nonempty_fin_of_pos_weights hw_sum; have hn_ne : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨c₀, hc₀_pos, hcoer⟩ := entropicDualObj_coercive Φ Z t hw_pos hw_sum ht hcov
  have hcont : Continuous (entropicDualObj Φ Z t) := by
    rw [entropicDualObj_def]; exact ((by rw [entropicPartition_def]; fun_prop : Continuous
      (entropicPartition Φ Z)).log fun ξ ↦ (entropicPartition_pos Φ Z ξ hn).ne').sub (by fun_prop)
  let R : ℝ := (Real.log n + 1) / c₀
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have h0mem : (0 : Fin k → ℝ) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self (by positivity)
  obtain ⟨ξt, _, hξt_min⟩ := (isCompact_closedBall (0 : Fin k → ℝ) R).exists_isMinOn
    ⟨0, h0mem⟩ hcont.continuousOn
  have hξt_global : IsMinOn (entropicDualObj Φ Z t) Set.univ ξt := fun ξ _ ↦ by
    by_cases hmem : ξ ∈ Metric.closedBall (0 : Fin k → ℝ) R; · exact hξt_min hmem
    have h0_le : entropicDualObj Φ Z t ξt ≤ 0 := (by simp [entropicDualObj_apply,
      entropicPartition_apply, hn_ne] : entropicDualObj Φ Z t 0 = 0) ▸ hξt_min h0mem
    exact h0_le.trans (by nlinarith [hcoer ξ, mul_div_cancel₀ (Real.log n + 1) hc₀_pos.ne',
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem : R < ‖ξ‖)])
  refine ⟨ξt, hξt_global, fun ξ' hξ'_global ↦ ?_⟩; by_contra hne
  have hmid := (entropicDualObj_strictConvexOn Φ Z t hn hcov).2 (Set.mem_univ ξ')
    (Set.mem_univ ξt) hne (half_pos one_pos) (half_pos one_pos) (by norm_num)
  have hmin_mid : entropicDualObj Φ Z t ξt ≤ entropicDualObj Φ Z t ((1 / 2 : ℝ) • ξ' +
      (1 / 2 : ℝ) • ξt) := hξt_global (Set.mem_univ _)
  rw [smul_eq_mul, smul_eq_mul, le_antisymm (hξ'_global (Set.mem_univ _))
    (hξt_global (Set.mem_univ _))] at hmid; linarith
/-- First-order optimality at any global minimizer `ξt` of `entropicDualObj Φ Z t`. -/
theorem sum_entropicWeight_mul_eq_of_isMinOn (t ξt : Fin k → ℝ) (hn : n ≠ 0)
    (hmin : IsMinOn (entropicDualObj Φ Z t) Set.univ ξt) (j : Fin k) :
    ∑ i : Fin n, ((n : ℝ)⁻¹ * entropicWeight Φ Z ξt i) * Φ (Z i) j = t j := by
  let γ : ℝ → Fin k → ℝ := fun s ↦ ξt + s • Pi.single j 1
  have hlin (v : Fin k → ℝ) (s : ℝ) : ∑ l, γ s l * v l = (∑ l, ξt l * v l) + s * v j := by
    simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_eq_single j] <;> simp +contextual
  have hpart_deriv : HasDerivAt (fun s ↦ entropicPartition Φ Z (γ s)) ((n : ℝ)⁻¹ * ∑ i : Fin n,
      Real.exp (∑ l : Fin k, Φ (Z i) l * ξt l) * Φ (Z i) j) 0 := by simpa [entropicPartition_apply]
    using ((HasDerivAt.sum fun i _ ↦ by simp_rw [mul_comm (Φ (Z i) _), hlin (Φ (Z i))]; simpa
      using ((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const _)).exp).const_mul (n : ℝ)⁻¹)
  have hlin_deriv : HasDerivAt (fun s : ℝ ↦ ∑ l : Fin k, γ s l * t l) (t j) 0 := by
    simp_rw [hlin t]; exact ((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const
      _)).congr_deriv (by ring)
  have hderiv0 := (IsMinOn.isLocalMin (s := Set.univ) (fun s _ ↦ by
    simpa [γ] using hmin (Set.mem_univ (γ s))) Filter.univ_mem).hasDerivAt_eq_zero
    ((hpart_deriv.log (by simpa [γ] using (entropicPartition_pos Φ Z ξt hn).ne')).sub hlin_deriv)
  have hquot : ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (∑ l : Fin k, Φ (Z i) l * ξt l) * Φ (Z i) j) /
      entropicPartition Φ Z (γ 0) =
      ∑ i : Fin n, ((n : ℝ)⁻¹ * entropicWeight Φ Z ξt i) * Φ (Z i) j := by
    rw [show γ 0 = ξt by simp [γ], Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [entropicWeight_eq_div Φ Z ξt i hn]
    simp_rw [mul_comm (ξt _) (Φ _ _)]
    ring
  linarith [hderiv0, hquot]
end CovarianceAndDual

private lemma integral_finiteProbMeasure_of_measurable {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (x : ι → α) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f : α → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂finiteProbMeasure x w = ∑ i, w i * f (x i) := by
  rw [finiteProbMeasure_def, integral_finsetSum_measure fun _ _ ↦ (integrable_dirac'
    hf.stronglyMeasurable eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_measure, integral_dirac' f (x i)
    hf.stronglyMeasurable, smul_eq_mul, ENNReal.toReal_ofReal (hw i)]
section EntropicProjectionTheorem
variable {E : Type*} [MeasurableSpace E] {n k : ℕ} (Φ : E → Fin k → ℝ) (Z : Fin n → E)
/-- Feasibility of `entropicTiltMeasure Φ Z ξt` at any minimizer `ξt`. -/
theorem entropicTiltMeasure_mem_momentConstraintSet_of_isMinOn (t ξt : Fin k → ℝ)
    (hΦ : Measurable Φ) (hn : n ≠ 0) (hmin : IsMinOn (entropicDualObj Φ Z t) Set.univ ξt) :
    entropicTiltMeasure Φ Z ξt ∈ momentConstraintSet Φ t := by
  rw [mem_momentConstraintSet_iff, entropicTiltMeasure_def]
  refine ⟨isProbabilityMeasure_entropicTiltMeasure Φ Z ξt hn, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [finiteProbMeasure_def, integrable_finsetSum_measure]; exact fun _ _ ↦ (integrable_dirac'
      ((measurable_pi_apply j).comp hΦ).stronglyMeasurable eNorm_lt_top).smul_measure
      ENNReal.ofReal_ne_top
  · rw [integral_finiteProbMeasure_of_measurable (f := fun x ↦ Φ x j) Z (fun _ ↦ mul_nonneg
      (by positivity) (entropicWeight_pos _ _ _ _).le) ((measurable_pi_apply j).comp hΦ)]
    exact sum_entropicWeight_mul_eq_of_isMinOn Φ Z t ξt hn hmin j
/-- Identification between `entropicTiltMeasure` and `ProbabilityTheory.gibbsPosterior`. -/
theorem entropicTiltMeasure_eq_gibbsPosterior (ξ : Fin k → ℝ) (hΦ : Measurable Φ) (hn : n ≠ 0) :
    entropicTiltMeasure Φ Z ξ = ProbabilityTheory.gibbsPosterior (uniformProbMeasure Z)
      (fun x ↦ -∑ j : Fin k, ξ j * Φ x j) := by
  let Q₀ := uniformProbMeasure Z; let c : E → ℝ := fun x ↦ -∑ j : Fin k, ξ j * Φ x j
  have hc_m : Measurable c := (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hΦ)).neg
  have hQ₀ : Q₀ = finiteProbMeasure Z (fun _ ↦ (n : ℝ)⁻¹) := by simp [Q₀, uniformProbMeasure_def]
  have hpart : ProbabilityTheory.gibbsPartition Q₀ c = entropicPartition Φ Z ξ := by
    rw [gibbsPartition_eq_integral, hQ₀, integral_finiteProbMeasure_of_measurable (f := fun x ↦
      Real.exp (-c x)) Z (fun _ ↦ by positivity) (Real.continuous_exp.measurable.comp hc_m.neg),
      entropicPartition_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c, mul_comm (ξ _) (Φ (Z i) _)]
  ext s hs
  have hrhs : ∫⁻ x, s.indicator (fun x ↦ ENNReal.ofReal (gibbsDensity Q₀ c x)) x ∂Q₀ =
      ∑ i, ENNReal.ofReal (n : ℝ)⁻¹ *
        s.indicator (fun x ↦ ENNReal.ofReal (gibbsDensity Q₀ c x)) (Z i) := by
    conv_lhs => arg 1; rw [hQ₀]
    exact lintegral_finiteProbMeasure_of_measurable Z _
      ((ENNReal.measurable_ofReal.comp (measurable_gibbsDensity Q₀ hc_m)).indicator hs)
  rw [gibbsPosterior_apply Q₀ c hs, ← lintegral_indicator hs, hrhs, entropicTiltMeasure_apply _ _ _
    hs]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : Z i ∈ s
  · simp only [Set.indicator_of_mem hi, Pi.one_apply, mul_one, gibbsDensity_apply, hpart, c,
      neg_neg, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹),
      entropicWeight_eq_div _ _ _ _ hn, div_eq_inv_mul]
  · simp [Set.indicator_of_notMem hi]
/-- Minimality and uniqueness of `entropicTiltMeasure Φ Z ξt` at any minimizer `ξt`. -/
theorem entropicProjection_eq_entropicTiltMeasure (t ξt : Fin k → ℝ) (hΦ : Measurable Φ)
    (hn : n ≠ 0) (hmin : IsMinOn (entropicDualObj Φ Z t) Set.univ ξt) :
    let Qt := entropicTiltMeasure Φ Z ξt
    Qt ∈ momentConstraintSet Φ t ∧ (∀ P ∈ momentConstraintSet Φ t,
      klDiv Qt (uniformProbMeasure Z) ≤ klDiv P (uniformProbMeasure Z)) ∧
      (∀ P ∈ momentConstraintSet Φ t, (∀ R ∈ momentConstraintSet Φ t,
        klDiv P (uniformProbMeasure Z) ≤ klDiv R (uniformProbMeasure Z)) → P = Qt) := by
  intro Qt; have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have := isProbabilityMeasure_uniformProbMeasure Z
  have hQt_mem := entropicTiltMeasure_mem_momentConstraintSet_of_isMinOn Φ Z t ξt hΦ hn hmin
  let Q₀ := uniformProbMeasure Z; let c : E → ℝ := fun x ↦ -∑ j : Fin k, ξt j * Φ x j
  have hc_m : AEMeasurable c Q₀ := ((Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hΦ)).neg).aemeasurable
  have hbdd : ∃ M : ℝ, ∀ᵐ x ∂Q₀, M ≤ c x := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun i ↦ c (Z i)), ae_iff.mpr ?_⟩
    let S : Set (Fin k → ℝ) := (Finset.univ.image (Φ ∘ Z) : Finset (Fin k → ℝ))
    refine measure_mono_null (t := (Φ ⁻¹' S)ᶜ) (fun x hx hmem ↦ ?_) (by
      rw [show Q₀ = uniformProbMeasure Z from rfl, uniformProbMeasure_def, finiteProbMeasure_apply
        Z _ (hΦ S.toFinite.measurableSet).compl]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [S])
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (Set.mem_preimage.mp hmem)) with ⟨i, _, hi⟩
    exact hx ((Finset.inf'_le (fun i' ↦ c (Z i')) (Finset.mem_univ i)).trans_eq
      (by dsimp [c]; rw [show Φ (Z i) = Φ x from hi]))
  have hQt_g : Qt = gibbsPosterior Q₀ c := entropicTiltMeasure_eq_gibbsPosterior Φ Z ξt hΦ hn
  have hc_int (P : Measure E) (hP : P ∈ momentConstraintSet Φ t) : Integrable c P ∧
      ∫ x, c x ∂P = -∑ j : Fin k, ξt j * t j := by
    obtain ⟨_, hg, he⟩ := mem_momentConstraintSet_iff.mp hP
    have hi : ∀ j ∈ Finset.univ, Integrable (fun x ↦ ξt j * Φ x j) P :=
      fun j _ ↦ (hg j).const_mul _
    refine ⟨(integrable_finsetSum Finset.univ hi).neg, ?_⟩
    simp_rw [c, integral_neg, integral_finsetSum Finset.univ hi, integral_const_mul, he]
  have hQt_ne : klDiv Qt Q₀ ≠ ⊤ := hQt_g ▸ klDiv_gibbsPosterior_self_ne_top hc_m hbdd
  have hQt_att : (klDiv Qt Q₀).toReal + (-∑ j : Fin k, ξt j * t j) = -Real.log
      (gibbsPartition Q₀ c) := by rw [← (hc_int Qt hQt_mem).2, hQt_g]; exact
    toReal_klDiv_gibbsPosterior_add_integral hc_m hbdd
  have hmin_kl : ∀ P ∈ momentConstraintSet Φ t, klDiv Qt Q₀ ≤ klDiv P Q₀ := fun P hP ↦ by
    by_cases hP_top : klDiv P Q₀ = ⊤; · simp [hP_top]
    have := (mem_momentConstraintSet_iff.mp hP).1; obtain ⟨hi, heq⟩ := hc_int P hP
    have hlb := neg_log_gibbsPartition_le_toReal_klDiv_add_integral (μ := P) hc_m hbdd hi hP_top
    rw [heq, ← hQt_att] at hlb; exact (ENNReal.toReal_le_toReal hQt_ne hP_top).mp (by linarith)
  refine ⟨hQt_mem, hmin_kl, fun P hP hP_min ↦ ?_⟩
  have hP_le := hP_min Qt hQt_mem; have hP_ne := ne_top_of_le_ne_top hQt_ne hP_le
  have := (mem_momentConstraintSet_iff.mp hP).1; obtain ⟨hi, heq⟩ := hc_int P hP; rw [hQt_g]
  exact (toReal_klDiv_add_integral_eq_neg_log_gibbsPartition_iff hc_m hbdd hi hP_ne).mp
    (by rw [le_antisymm hP_le (hmin_kl P hP), heq, hQt_att])
/-- Dual-multiplier characterization of the unique KL-projection onto `momentConstraintSet`. -/
theorem entropicProjection_tilt_existsUnique (t : Fin k → ℝ) (hΦ : Measurable Φ) {w : Fin n → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (ht : ∀ j, t j = ∑ i : Fin n, w i * Φ (Z i) j) (hcov : IsUnit (empiricalPhiCov Φ Z).det) :
    ∃! ξt : Fin k → ℝ, IsMinOn (entropicDualObj Φ Z t) Set.univ ξt ∧
      let Qt := entropicTiltMeasure Φ Z ξt
      Qt ∈ momentConstraintSet Φ t ∧ (∀ P ∈ momentConstraintSet Φ t,
        klDiv Qt (uniformProbMeasure Z) ≤ klDiv P (uniformProbMeasure Z)) ∧
      (∀ P ∈ momentConstraintSet Φ t, (∀ R ∈ momentConstraintSet Φ t,
        klDiv P (uniformProbMeasure Z) ≤ klDiv R (uniformProbMeasure Z)) → P = Qt) := by
  obtain ⟨ξt, hξt, huniq⟩ := entropicDualObj_existsUnique_isMinOn Φ Z t hw_pos hw_sum ht hcov
  exact ⟨ξt, ⟨hξt, entropicProjection_eq_entropicTiltMeasure Φ Z t ξt hΦ
    (nonempty_fin_of_pos_weights hw_sum) hξt⟩, fun ξ' ⟨hξ', _⟩ ↦ huniq ξ' hξ'⟩
/-- Existence and uniqueness of the KL-projection `Qt` onto `momentConstraintSet Φ t`. -/
theorem entropicProjection_existsUnique (t : Fin k → ℝ) (hΦ : Measurable Φ) {w : Fin n → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (ht : ∀ j, t j = ∑ i : Fin n, w i * Φ (Z i) j) (hcov : IsUnit (empiricalPhiCov Φ Z).det) :
    ∃! Qt : Measure E, Qt ∈ momentConstraintSet Φ t ∧ ∀ P ∈ momentConstraintSet Φ t,
        klDiv Qt (uniformProbMeasure Z) ≤ klDiv P (uniformProbMeasure Z) := by
  obtain ⟨ξt, ⟨_, hmem, hmin, huniq⟩, _⟩ :=
    entropicProjection_tilt_existsUnique Φ Z t hΦ hw_pos hw_sum ht hcov
  exact ⟨entropicTiltMeasure Φ Z ξt, ⟨hmem, hmin⟩, fun P ⟨hPm, hPmin⟩ ↦ huniq P hPm hPmin⟩
end EntropicProjectionTheorem

section LiteralFourComponentErrata
/-- Literal 4-component feature map `((1 - s) * ŷ, s * ŷ, s, 1 - s)` on `Bool × Bool`. -/
def phiFour (p : Bool × Bool) : Fin 4 → ℝ :=
  ![(1 - if p.1 then (1 : ℝ) else 0) * (if p.2 then 1 else 0), (if p.1 then (1 : ℝ) else 0) *
    (if p.2 then 1 else 0), if p.1 then 1 else 0, 1 - if p.1 then (1 : ℝ) else 0]
/-- Definitional equation for `phiFour`. -/
theorem phiFour_def : phiFour = fun p : Bool × Bool ↦ ![(1 - if p.1 then (1 : ℝ) else 0) *
    (if p.2 then 1 else 0), (if p.1 then (1 : ℝ) else 0) * (if p.2 then 1 else 0),
    if p.1 then 1 else 0, 1 - if p.1 then (1 : ℝ) else 0] := by rfl
@[simp] theorem phiFour_apply (p : Bool × Bool) : phiFour p = ![(1 - if p.1 then (1 : ℝ) else 0) *
    (if p.2 then 1 else 0), (if p.1 then (1 : ℝ) else 0) * (if p.2 then 1 else 0),
    if p.1 then 1 else 0, 1 - if p.1 then (1 : ℝ) else 0] := by rfl
/-- Unnormalized 4-component target `(lam₀ + δ₀, lam₁ - δ₁, n₁, n₀)`. -/
def targetFourUnnorm (lam₀ lam₁ n₁ n₀ δ₀ δ₁ : ℝ) : Fin 4 → ℝ := ![lam₀ + δ₀, lam₁ - δ₁, n₁, n₀]
/-- Definitional equation for `targetFourUnnorm`. -/
theorem targetFourUnnorm_def (lam₀ lam₁ n₁ n₀ δ₀ δ₁ : ℝ) :
    targetFourUnnorm lam₀ lam₁ n₁ n₀ δ₀ δ₁ = ![lam₀ + δ₀, lam₁ - δ₁, n₁, n₀] := by rfl
@[simp] theorem targetFourUnnorm_apply (lam₀ lam₁ n₁ n₀ δ₀ δ₁ : ℝ) (j : Fin 4) :
    targetFourUnnorm lam₀ lam₁ n₁ n₀ δ₀ δ₁ j = (![lam₀ + δ₀, lam₁ - δ₁, n₁, n₀] : Fin 4 → ℝ) j :=
  by rfl
private lemma phiFour_two_add_three (p : Bool × Bool) : phiFour p 2 + phiFour p 3 = 1 := by
  cases p.1 <;> simp
/-- Unnormalized 4-component target yields an empty constraint set whenever `n₁ + n₀ ≠ 1`. -/
theorem targetFourUnnorm_momentConstraintSet_empty (lam₀ lam₁ n₁ n₀ δ₀ δ₁ : ℝ)
    (hne : n₁ + n₀ ≠ 1) :
    momentConstraintSet phiFour (targetFourUnnorm lam₀ lam₁ n₁ n₀ δ₀ δ₁) = ∅ := by
  ext P; simp only [Set.mem_empty_iff_false, iff_false, mem_momentConstraintSet_iff]
  rintro ⟨_, hint, heq⟩
  have h1 : ∫ p, (phiFour p 2 + phiFour p 3) ∂P = 1 := by
    simp_rw [phiFour_two_add_three, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [integral_add (hint 2) (hint 3), heq 2, heq 3] at h1
  exact hne (by simpa using h1)
/-- Unnormalized 4-component target constraint set is empty for any natural dataset size `n ≠ 1`. -/
theorem targetFourUnnorm_momentConstraintSet_empty_of_nat_ne_one {n : ℕ} (hn : n ≠ 1)
    (lam₀ lam₁ n₁ n₀ δ₀ δ₁ : ℝ) (hsum : n₁ + n₀ = (n : ℝ)) :
    momentConstraintSet phiFour (targetFourUnnorm lam₀ lam₁ n₁ n₀ δ₀ δ₁) = ∅ :=
  targetFourUnnorm_momentConstraintSet_empty lam₀ lam₁ n₁ n₀ δ₀ δ₁ (hsum ▸ by exact_mod_cast hn)
/-- Singular empirical covariance of `phiFour`: `(empiricalPhiCov phiFour Z).det = 0`. -/
theorem empiricalPhiCov_phiFour_det_zero {n : ℕ} (Z : Fin n → Bool × Bool) :
    (empiricalPhiCov phiFour Z).det = 0 := by
  by_cases hn : n = 0
  · subst hn; rw [show empiricalPhiCov phiFour Z = 0 by ext j l; simp, Matrix.det_zero]
  let η : Fin 4 → ℝ := ![0, 0, 1, 1]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨η, fun h ↦ by simpa [η] using congrFun h 2,
    (empiricalPhiCov_mulVec_eq_zero_iff phiFour Z hn η).mpr fun i ↦ ?_⟩
  have hmean : empiricalPhiMean phiFour Z 2 + empiricalPhiMean phiFour Z 3 = 1 := by
    simp only [empiricalPhiMean_apply, ← mul_add, ← Finset.sum_add_distrib, phiFour_two_add_three]
    simp [Nat.cast_ne_zero.mpr hn]
  simp only [Fin.sum_univ_four, η, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith [phiFour_two_add_three (Z i), hmean]
/-- Non-invertibility of the empirical covariance matrix of `phiFour` for every sample `Z`. -/
theorem not_isUnit_det_empiricalPhiCov_phiFour {n : ℕ} (Z : Fin n → Bool × Bool) :
    ¬ IsUnit (empiricalPhiCov phiFour Z).det :=
  empiricalPhiCov_phiFour_det_zero Z ▸ not_isUnit_zero
end LiteralFourComponentErrata

section RepairedThreeComponentFairwashing
/-- Repaired 3-component normalized feature map `((1 - s) * ŷ, s * ŷ, s)` on `Bool × Bool`. -/
def phiThree (p : Bool × Bool) : Fin 3 → ℝ :=
  ![(1 - if p.1 then (1 : ℝ) else 0) * (if p.2 then 1 else 0),
    (if p.1 then (1 : ℝ) else 0) * (if p.2 then 1 else 0), if p.1 then 1 else 0]
/-- Definitional equation for `phiThree`. -/
theorem phiThree_def : phiThree = fun p : Bool × Bool ↦ ![(1 - if p.1 then (1 : ℝ) else 0) *
    (if p.2 then 1 else 0), (if p.1 then (1 : ℝ) else 0) * (if p.2 then 1 else 0),
    if p.1 then 1 else 0] := by rfl
@[simp] theorem phiThree_apply (p : Bool × Bool) : phiThree p =
    ![(1 - if p.1 then (1 : ℝ) else 0) * (if p.2 then 1 else 0),
      (if p.1 then (1 : ℝ) else 0) * (if p.2 then 1 else 0), if p.1 then 1 else 0] := by rfl
/-- Normalized 3-component target vector `((lam₀ + δ₀) / n, (lam₁ - δ₁) / n, n₁ / n)`. -/
def targetThree (n : ℕ) (lam₀ lam₁ n₁ δ₀ δ₁ : ℝ) : Fin 3 → ℝ :=
  ![(lam₀ + δ₀) / n, (lam₁ - δ₁) / n, n₁ / n]
/-- Definitional equation for `targetThree`. -/
theorem targetThree_def (n : ℕ) (lam₀ lam₁ n₁ δ₀ δ₁ : ℝ) :
    targetThree n lam₀ lam₁ n₁ δ₀ δ₁ = ![(lam₀ + δ₀) / n, (lam₁ - δ₁) / n, n₁ / n] := by rfl
@[simp] theorem targetThree_apply (n : ℕ) (lam₀ lam₁ n₁ δ₀ δ₁ : ℝ) (j : Fin 3) : targetThree n
    lam₀ lam₁ n₁ δ₀ δ₁ j = (![(lam₀ + δ₀) / n, (lam₁ - δ₁) / n, n₁ / n] : Fin 3 → ℝ) j := by rfl
/-- Balanced perturbation parameter $\delta$ in KL-fairwashing. -/
def balancedDelta (n₀ n₁ lam₀ lam₁ Δ : ℝ) : ℝ := lam₁ / (1 + (n₁ / (n₀ * Δ)) * (1 + lam₀ / lam₁))
/-- Definitional equation for `balancedDelta`. -/
theorem balancedDelta_def (n₀ n₁ lam₀ lam₁ Δ : ℝ) : balancedDelta n₀ n₁ lam₀ lam₁ Δ =
    lam₁ / (1 + (n₁ / (n₀ * Δ)) * (1 + lam₀ / lam₁)) := by rfl
/-- Proportional perturbation parameters `(δ₀, δ₁)` in KL-fairwashing. -/
def proportionalDelta (n₀ n₁ lam₀ lam₁ Δ : ℝ) : ℝ × ℝ :=
  let δ₁ := lam₁ / (1 + (1 / Δ) * (1 + (n₁ * lam₀) / (n₀ * lam₁))); ((n₀ / n₁) * δ₁, δ₁)
/-- Definitional equation for `proportionalDelta`. -/
theorem proportionalDelta_def (n₀ n₁ lam₀ lam₁ Δ : ℝ) : proportionalDelta n₀ n₁ lam₀ lam₁ Δ =
    let δ₁ := lam₁ / (1 + (1 / Δ) * (1 + (n₁ * lam₀) / (n₀ * lam₁))); ((n₀ / n₁) * δ₁, δ₁) := by
  rfl
/-- Concrete unnormalized-target emptiness witness on a 4-point dataset. -/
theorem targetFourUnnorm_momentConstraintSet_empty_fourPoint :
    let δ := balancedDelta 3 1 1 1 (2 / 3)
    momentConstraintSet phiFour (targetFourUnnorm 1 1 1 3 δ δ) = ∅ :=
  targetFourUnnorm_momentConstraintSet_empty_of_nat_ne_one (n := 4) (by decide) 1 1 1 3 _ _
    (by norm_num)
private lemma measureReal_cells_of_mem_phiThree {n : ℕ} (hn : n ≠ 0) {n₀ n₁ lam₀ lam₁ δ₀ δ₁ : ℝ}
    (hsum : n₀ + n₁ = (n : ℝ)) {P : Measure (Bool × Bool)}
    (hP : P ∈ momentConstraintSet phiThree (targetThree n lam₀ lam₁ n₁ δ₀ δ₁)) :
    P.real {(false, true)} = (lam₀ + δ₀) / n ∧ P.real {(true, true)} = (lam₁ - δ₁) / n ∧
    P.real {(true, false)} = (n₁ - (lam₁ - δ₁)) / n ∧
    P.real {(false, false)} = (n₀ - (lam₀ + δ₀)) / n ∧
    P.real {p : Bool × Bool | p.1 = true} = n₁ / n ∧
    P.real {p : Bool × Bool | p.1 = false} = n₀ / n := by
  obtain ⟨_, _, heq⟩ := mem_momentConstraintSet_iff.mp hP
  have hc (j : Fin 3) {s : Set (Bool × Bool)} (hs : (fun p ↦ phiThree p j) = s.indicator 1) :
      P.real s = targetThree n lam₀ lam₁ n₁ δ₀ δ₁ j := by
    have := heq j; rwa [hs, integral_indicator_one .of_discrete] at this
  have hm01 := hc 0 (s := {(false, true)}) (by ext ⟨_ | _, _ | _⟩ <;> simp)
  have hm11 := hc 1 (s := {(true, true)}) (by ext ⟨_ | _, _ | _⟩ <;> simp)
  have hm1 := hc 2 (s := {p | p.1 = true}) (by ext ⟨_ | _, _ | _⟩ <;> simp)
  simp only [targetThree_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hm01 hm11 hm1
  have hm0 : P.real {p : Bool × Bool | p.1 = false} = n₀ / n := by
    rw [show {p : Bool × Bool | p.1 = false} = {p | p.1 = true}ᶜ by ext p; simp,
      measureReal_compl .of_discrete, probReal_univ, hm1]
    field_simp [Nat.cast_ne_zero.mpr hn]; linarith
  have hsp (b : Bool) : P.real {p : Bool × Bool | p.1 = b} = P.real {(b, false)} + P.real
      {(b, true)} := by rw [show {p : Bool × Bool | p.1 = b} = {(b, false)} ∪ {(b, true)} by
    ext ⟨_ | _, _ | _⟩ <;> cases b <;> simp, measureReal_union (by simp) .of_discrete]
  exact ⟨hm01, hm11, by have := hsp true; rw [sub_div]; linarith,
    by have := hsp false; rw [sub_div]; linarith, hm1, hm0⟩
/-- Exact fairness evaluation on `momentConstraintSet phiThree (targetThree ...)`. -/
theorem fairness_of_mem_momentConstraintSet_phiThree {n : ℕ} {n₀ n₁ lam₀ lam₁ δ₀ δ₁ : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hsum : n₀ + n₁ = (n : ℝ)) (hpos₁ : 0 < lam₁ - δ₁)
    (hle : ((lam₀ + δ₀) * n₁) / ((lam₁ - δ₁) * n₀) ≤ 1) {P : Measure (Bool × Bool)}
    (hP : P ∈ momentConstraintSet phiThree (targetThree n lam₀ lam₁ n₁ δ₀ δ₁)) :
    posRate P Prod.fst Prod.snd false = (lam₀ + δ₀) / n₀ ∧
    posRate P Prod.fst Prod.snd true = (lam₁ - δ₁) / n₁ ∧
    unboundedDisparateImpact P Prod.fst Prod.snd = ((lam₀ + δ₀) * n₁) / ((lam₁ - δ₁) * n₀) ∧
    disparateImpact P Prod.fst Prod.snd = ((lam₀ + δ₀) * n₁) / ((lam₁ - δ₁) * n₀) := by
  have hn : n ≠ 0 := fun h0 ↦ by subst h0; simp at hsum; linarith
  obtain ⟨hm01, hm11, _, _, hm1, hm0⟩ := measureReal_cells_of_mem_phiThree hn hsum hP
  have hpr (b : Bool) (num den : ℝ) (h1 : P.real {(b, true)} = num / n)
      (h2 : P.real {p : Bool × Bool | p.1 = b} = den / n) : posRate P Prod.fst Prod.snd b =
        num / den := by
    rw [posRate_eq_div _ _ _ b .of_discrete, show {p : Bool × Bool | p.1 = b ∧ p.2 = true} =
      {(b, true)} by ext ⟨_ | _, _ | _⟩ <;> cases b <;> simp, h1, h2,
      div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn)]
  have hp0 := hpr false (lam₀ + δ₀) n₀ hm01 hm0; have hp1 := hpr true (lam₁ - δ₁) n₁ hm11 hm1
  have hDI2 : unboundedDisparateImpact P Prod.fst Prod.snd = ((lam₀ + δ₀) * n₁) /
      ((lam₁ - δ₁) * n₀) := by rw [unboundedDisparateImpact_def, hp0, hp1, div_div_div_eq,
    mul_comm (lam₁ - δ₁) n₀]
  have hle' : posRate P Prod.fst Prod.snd false ≤ posRate P Prod.fst Prod.snd true := by
    rw [hp0, hp1, div_le_div_iff₀ hn₀ hn₁]; exact (div_le_one (mul_pos hpos₁ hn₀)).mp hle
  exact ⟨hp0, hp1, hDI2, by rw [disparateImpact_eq_unbounded hle', hDI2]⟩
private lemma delta_bound_lt {n₀ n₁ lam₀ lam₁ δ₀ δ₁ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < lam₁) (hble₁ : lam₁ ≤ n₁)
    (hle : ((lam₀ + δ₀) * n₁) / ((lam₁ - δ₁) * n₀) ≤ 1) : lam₀ + δ₀ < n₀ :=
  (div_lt_one hn₀).mp (((div_le_div_iff₀ hn₀ hn₁).mpr ((div_le_one
    (mul_pos (sub_pos.mpr hδ₁_lt) hn₀)).mp hle)).trans_lt ((div_lt_one hn₁).mpr (by linarith)))
/-- Algebraic fairness improvement identities for the balanced KL-fairwashing choice. -/
theorem balancedDelta_fairness_identities {n₀ n₁ lam₀ lam₁ Δ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hble₁ : lam₁ ≤ n₁) (hΔ : 0 < Δ)
    (htarget : (lam₀ * n₁) / (lam₁ * n₀) + Δ ≤ 1) :
    let δ := balancedDelta n₀ n₁ lam₀ lam₁ Δ
    0 < δ ∧ δ < lam₁ ∧ lam₀ + δ < n₀ ∧ lam₀ + δ ≤ n₀ ∧
      ((lam₀ + δ) * n₁) / ((lam₁ - δ) * n₀) = (lam₀ * n₁) / (lam₁ * n₀) + Δ := by
  intro δ; have hδ_pos : 0 < δ := by dsimp [δ, balancedDelta]; positivity
  have hδ_lt : δ < lam₁ := (div_lt_iff₀ (by positivity)).mpr
    (lt_mul_of_one_lt_right hlam₁ (lt_add_of_pos_right 1 (by positivity)))
  have hDI_eq : ((lam₀ + δ) * n₁) / ((lam₁ - δ) * n₀) = (lam₀ * n₁) / (lam₁ * n₀) + Δ := by
    have hsub : lam₁ - δ ≠ 0 := sub_ne_zero.mpr hδ_lt.ne'; dsimp [δ, balancedDelta] at hsub ⊢
    have h1 : 1 + (n₁ / (n₀ * Δ)) * (1 + lam₀ / lam₁) ≠ 0 := by positivity
    field_simp [h1, hsub, hn₀.ne', hn₁.ne', hlam₁.ne', hΔ.ne']; ring
  have hb₀ := delta_bound_lt hn₀ hn₁ hδ_pos hδ_lt hble₁ (hDI_eq.symm ▸ htarget)
  exact ⟨hδ_pos, hδ_lt, hb₀, hb₀.le, hDI_eq⟩
/-- Algebraic fairness improvement identities for the proportional KL-fairwashing choice. -/
theorem proportionalDelta_fairness_identities {n₀ n₁ lam₀ lam₁ Δ : ℝ} (hn₀ : 0 < n₀)
    (hn₁ : 0 < n₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hble₁ : lam₁ ≤ n₁) (hΔ : 0 < Δ)
    (htarget : (lam₀ * n₁) / (lam₁ * n₀) + Δ ≤ 1) :
    let δ := proportionalDelta n₀ n₁ lam₀ lam₁ Δ
    δ.1 / n₀ = δ.2 / n₁ ∧ 0 < δ.1 ∧ 0 < δ.2 ∧ δ.2 < lam₁ ∧ lam₀ + δ.1 < n₀ ∧ lam₀ + δ.1 ≤ n₀ ∧
      ((lam₀ + δ.1) * n₁) / ((lam₁ - δ.2) * n₀) = (lam₀ * n₁) / (lam₁ * n₀) + Δ := by
  intro δ; have hδ₂_pos : 0 < δ.2 := by dsimp [δ, proportionalDelta]; positivity
  have hδ₁_pos : 0 < δ.1 := mul_pos (div_pos hn₀ hn₁) hδ₂_pos
  have hδ₂_lt : δ.2 < lam₁ := (div_lt_iff₀ (by positivity)).mpr
    (lt_mul_of_one_lt_right hlam₁ (lt_add_of_pos_right 1 (by positivity)))
  have hprop : δ.1 / n₀ = δ.2 / n₁ := by
    dsimp [δ, proportionalDelta]; field_simp [hn₀.ne', hn₁.ne']
  have hDI_eq : ((lam₀ + δ.1) * n₁) / ((lam₁ - δ.2) * n₀) = (lam₀ * n₁) / (lam₁ * n₀) + Δ := by
    have hsub : lam₁ - δ.2 ≠ 0 := sub_ne_zero.mpr hδ₂_lt.ne'
    dsimp [δ, proportionalDelta] at hsub ⊢
    have hD' : 1 + (1 / Δ) * (1 + (n₁ * lam₀) / (n₀ * lam₁)) =
        (n₀ * lam₁ * Δ + lam₀ * n₁ + n₀ * lam₁) / (n₀ * lam₁ * Δ) := by
      field_simp [hn₀.ne', hlam₁.ne', hΔ.ne']; ring
    have hD : n₀ * lam₁ * Δ + lam₀ * n₁ + n₀ * lam₁ ≠ 0 := by positivity
    have hD_div : (n₀ * lam₁ * Δ + lam₀ * n₁ + n₀ * lam₁) / (n₀ * lam₁ * Δ) ≠ 0 := by positivity
    rw [hD'] at hsub ⊢; rw [div_eq_iff (mul_ne_zero hsub hn₀.ne')]
    field_simp [hD, hD_div, hn₀.ne', hn₁.ne', hlam₁.ne', hΔ.ne']; ring
  have hb₀ := delta_bound_lt hn₀ hn₁ hδ₂_pos hδ₂_lt hble₁ (hDI_eq.symm ▸ htarget)
  exact ⟨hprop, hδ₁_pos, hδ₂_pos, hδ₂_lt, hb₀, hb₀.le, hDI_eq⟩
/-- Invertibility of `empiricalPhiCov phiThree Z` whenever all four `(S, Ŷ)` cells appear. -/
theorem isUnit_det_empiricalPhiCov_phiThree {n : ℕ} (Z : Fin n → Bool × Bool)
    (h00 : ∃ i, Z i = (false, false)) (h01 : ∃ i, Z i = (false, true))
    (h10 : ∃ i, Z i = (true, false)) (h11 : ∃ i, Z i = (true, true)) :
    IsUnit (empiricalPhiCov phiThree Z).det := by
  rcases h00, h01, h10, h11 with ⟨⟨i₀₀, hi₀₀⟩, ⟨i₀₁, hi₀₁⟩, ⟨i₁₀, hi₁₀⟩, ⟨i₁₁, hi₁₁⟩⟩
  have hn : n ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨i₀₀⟩).ne'; rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨η, hη, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [empiricalPhiCov_mulVec_eq_zero_iff phiThree Z hn] at hker
  have hc (p i) (hi : Z i = p) : ∑ j : Fin 3, η j * phiThree p j = ∑ j, η j *
      empiricalPhiMean phiThree Z j := by have h := hker i; simp_rw [mul_sub,
    Finset.sum_sub_distrib, sub_eq_zero, hi] at h; exact h
  have hc00 := hc _ i₀₀ hi₀₀; have hc01 := hc _ i₀₁ hi₀₁; have hc10 := hc _ i₁₀ hi₁₀
  have hc11 := hc _ i₁₁ hi₁₁; simp only [Fin.sum_univ_three, phiThree_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc00 hc01 hc10 hc11
  norm_num at hc00 hc01 hc10 hc11; exact hη (by ext j; fin_cases j <;> simp <;> linarith)
/-- Strict positive-weight convex hull feasibility for `targetThree` over `phiThree ∘ Z`. -/
theorem targetThree_mem_pos_convex_hull_phiThree {n : ℕ} (Z : Fin n → Bool × Bool)
    (h00 : ∃ i, Z i = (false, false)) (h01 : ∃ i, Z i = (false, true))
    (h10 : ∃ i, Z i = (true, false)) (h11 : ∃ i, Z i = (true, true))
    {n₀ n₁ lam₀ lam₁ δ₀ δ₁ : ℝ} (hsum : n₀ + n₁ = (n : ℝ)) (hlow₀ : 0 < lam₀ + δ₀)
    (hhigh₀ : lam₀ + δ₀ < n₀) (hlow₁ : 0 < lam₁ - δ₁) (hhigh₁ : lam₁ - δ₁ < n₁) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∑ i : Fin n, w i = 1 ∧
      ∀ j : Fin 3, targetThree n lam₀ lam₁ n₁ δ₀ δ₁ j = ∑ i : Fin n, w i * phiThree (Z i) j := by
  let cell (b : Bool × Bool) : Finset (Fin n) := Finset.univ.filter (fun i ↦ Z i = b)
  have hcell (b : Bool × Bool) : (∃ i, Z i = b) → (0 : ℝ) < (cell b).card := fun ⟨i, hi⟩ ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hc₀₀ := hcell _ h00; have hc₀₁ := hcell _ h01; have hc₁₀ := hcell _ h10
  have hc₁₁ := hcell _ h11; have hn_pos : (0 : ℝ) < n := by linarith
  let wCell : Bool × Bool → ℝ
    | (false, false) => ((n₀ - (lam₀ + δ₀)) / n) / (cell (false, false)).card
    | (false, true) => ((lam₀ + δ₀) / n) / (cell (false, true)).card
    | (true, false) => ((n₁ - (lam₁ - δ₁)) / n) / (cell (true, false)).card
    | (true, true) => ((lam₁ - δ₁) / n) / (cell (true, true)).card
  have hsum_cells (g : Bool × Bool → ℝ) :
      ∑ i : Fin n, g (Z i) = ∑ b, ((cell b).card : ℝ) * g b := by
    simp_rw [fun b ↦ show ((cell b).card : ℝ) * g b =
        ∑ i : Fin n, if Z i = b then g b else 0 by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rcases Z i with ⟨_ | _, _ | _⟩ <;> simp
  have := sub_pos.mpr hhigh₀; have := sub_pos.mpr hhigh₁
  refine ⟨fun i ↦ wCell (Z i), fun i ↦ ?_, ?_, fun j ↦ ?_⟩
  · rcases hZi : Z i with ⟨_ | _, _ | _⟩ <;> simp only [hZi, wCell] <;> positivity
  · rw [hsum_cells wCell]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, wCell]
    field_simp [hc₀₀.ne', hc₀₁.ne', hc₁₀.ne', hc₁₁.ne', hn_pos.ne']; linarith
  · rw [hsum_cells (fun p ↦ wCell p * phiThree p j)]; fin_cases j <;> simp only
      [targetThree_apply, phiThree_apply, wCell, Fintype.sum_prod_type, Fintype.sum_bool] <;>
      norm_num <;> field_simp [hc₀₁.ne', hc₁₀.ne', hc₁₁.ne', hn_pos.ne']; ring
private lemma counts_pos_of_all_cells {n : ℕ} (Z : Fin n → Bool × Bool)
    (h00 : ∃ i, Z i = (false, false)) (h01 : ∃ i, Z i = (false, true))
    (h10 : ∃ i, Z i = (true, false)) (h11 : ∃ i, Z i = (true, true)) :
    let n₀ : ℝ := groupCount (Prod.fst ∘ Z) false; let n₁ : ℝ := groupCount (Prod.fst ∘ Z) true
    let lam₀ : ℝ := posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) false
    let lam₁ : ℝ := posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) true
    0 < n₀ ∧ 0 < n₁ ∧ 0 < lam₀ ∧ 0 < lam₁ ∧ lam₀ ≤ n₀ ∧ lam₁ ≤ n₁ ∧ n₀ + n₁ = (n : ℝ) := by
  rcases h00, h01, h10, h11 with ⟨⟨i₀₀, hi₀₀⟩, ⟨i₀₁, hi₀₁⟩, ⟨i₁₀, hi₁₀⟩, ⟨i₁₁, hi₁₁⟩⟩
  have hp {P : Fin n → Prop} [DecidablePred P] (i : Fin n) (hi : P i) :
      (0 : ℝ) < (Finset.univ.filter P).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  exact ⟨groupCount_def _ _ ▸ hp i₀₀ (by simp [hi₀₀]), groupCount_def _ _ ▸ hp i₁₀
    (by simp [hi₁₀]), posGroupCount_def _ _ _ ▸ hp i₀₁ (by simp [hi₀₁]), posGroupCount_def _ _ _
    ▸ hp i₁₁ (by simp [hi₁₁]), Nat.cast_le.mpr (posGroupCount_le_groupCount _ _ false),
    Nat.cast_le.mpr (posGroupCount_le_groupCount _ _ true),
    by exact_mod_cast groupCount_false_add_true _⟩
private lemma unbounded_target_le_one {n : ℕ} (Z : Fin n → Bool × Bool)
    (horder : posRate (uniformProbMeasure Z) Prod.fst Prod.snd false ≤
      posRate (uniformProbMeasure Z) Prod.fst Prod.snd true) {Δ : ℝ}
    (htarget : disparateImpact (uniformProbMeasure Z) Prod.fst Prod.snd + Δ ≤ 1) :
    (posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) false : ℝ) * (groupCount (Prod.fst ∘ Z) true : ℝ)
      / ((posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) true : ℝ) *
        (groupCount (Prod.fst ∘ Z) false : ℝ)) + Δ ≤ 1 := by
  rwa [← unboundedDisparateImpact_uniformProbMeasure Z (measurable_of_finite _),
    ← disparateImpact_eq_unbounded horder]
private lemma fairwashing_of_delta {n : ℕ} (Z : Fin n → Bool × Bool)
    (h00 : ∃ i, Z i = (false, false)) (h01 : ∃ i, Z i = (false, true))
    (h10 : ∃ i, Z i = (true, false)) (h11 : ∃ i, Z i = (true, true))
    (horder : posRate (uniformProbMeasure Z) Prod.fst Prod.snd false ≤
      posRate (uniformProbMeasure Z) Prod.fst Prod.snd true) {Δ δ₀ δ₁ n₀ n₁ lam₀ lam₁ : ℝ}
    (heq : n₀ = groupCount (Prod.fst ∘ Z) false ∧ n₁ = groupCount (Prod.fst ∘ Z) true ∧
      lam₀ = posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) false ∧
      lam₁ = posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) true)
    (htarget : disparateImpact (uniformProbMeasure Z) Prod.fst Prod.snd + Δ ≤ 1)
    (hδ₀ : 0 < δ₀) (hlt₁ : δ₁ < lam₁) (hbound₀ : lam₀ + δ₀ < n₀) (hhigh₁ : lam₁ - δ₁ < n₁)
    (hDI_eq : ((lam₀ + δ₀) * n₁) / ((lam₁ - δ₁) * n₀) = (lam₀ * n₁) / (lam₁ * n₀) + Δ) :
    let t := targetThree n lam₀ lam₁ n₁ δ₀ δ₁
    ∃! Qt : Measure (Bool × Bool), Qt ∈ momentConstraintSet phiThree t ∧
      (∀ P ∈ momentConstraintSet phiThree t, klDiv Qt (uniformProbMeasure Z) ≤
        klDiv P (uniformProbMeasure Z)) ∧ disparateImpact Qt Prod.fst Prod.snd =
        disparateImpact (uniformProbMeasure Z) Prod.fst Prod.snd + Δ := by
  rcases heq with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hn₀, hn₁, hlam₀, _, _, _, hsum⟩ := counts_pos_of_all_cells Z h00 h01 h10 h11
  obtain ⟨w, hw_pos, hw_sum, htw⟩ := targetThree_mem_pos_convex_hull_phiThree Z h00 h01 h10 h11
    hsum (add_pos hlam₀ hδ₀) hbound₀ (sub_pos.mpr hlt₁) hhigh₁
  obtain ⟨Qt, ⟨hQt_m, hQt_min⟩, hQt_u⟩ := entropicProjection_existsUnique phiThree Z _
    (measurable_of_finite _) hw_pos hw_sum htw (isUnit_det_empiricalPhiCov_phiThree Z h00 h01
    h10 h11)
  have hfair := fairness_of_mem_momentConstraintSet_phiThree hn₀ hn₁ hsum (sub_pos.mpr hlt₁)
    (hDI_eq.symm ▸ unbounded_target_le_one Z horder htarget) hQt_m
  refine ⟨Qt, ⟨hQt_m, hQt_min, ?_⟩, fun P ⟨hPm, hPmin, _⟩ ↦ hQt_u P ⟨hPm, hPmin⟩⟩
  rw [hfair.2.2.2, hDI_eq, disparateImpact_eq_unbounded horder,
    unboundedDisparateImpact_uniformProbMeasure Z (measurable_of_finite _)]
/-- **KL-fairwashing (balanced case)**: unique KL-projection achieving `DI(Qt) = DI(Q_n) + Δ`
via `balancedDelta`. -/
theorem fairwashing_balanced_existsUnique {n : ℕ} (Z : Fin n → Bool × Bool)
    (h00 : ∃ i, Z i = (false, false)) (h01 : ∃ i, Z i = (false, true)) (h10 : ∃ i,
    Z i = (true, false)) (h11 : ∃ i, Z i = (true, true)) (horder : posRate
    (uniformProbMeasure Z) Prod.fst Prod.snd false ≤ posRate (uniformProbMeasure Z) Prod.fst
    Prod.snd true) {Δ : ℝ} (hΔ : 0 < Δ)
    (htarget : disparateImpact (uniformProbMeasure Z) Prod.fst Prod.snd + Δ ≤ 1) :
    let n₀ := (groupCount (Prod.fst ∘ Z) false : ℝ)
    let n₁ := (groupCount (Prod.fst ∘ Z) true : ℝ)
    let lam₀ := (posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) false : ℝ)
    let lam₁ := (posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) true : ℝ)
    let δ := balancedDelta n₀ n₁ lam₀ lam₁ Δ; let t := targetThree n lam₀ lam₁ n₁ δ δ
    ∃! Qt : Measure (Bool × Bool), Qt ∈ momentConstraintSet phiThree t ∧
      (∀ P ∈ momentConstraintSet phiThree t, klDiv Qt (uniformProbMeasure Z) ≤
        klDiv P (uniformProbMeasure Z)) ∧ disparateImpact Qt Prod.fst Prod.snd =
        disparateImpact (uniformProbMeasure Z) Prod.fst Prod.snd + Δ := by
  obtain ⟨hn₀, hn₁, hlam₀, hlam₁, _, hble₁, _⟩ := counts_pos_of_all_cells Z h00 h01 h10 h11
  obtain ⟨hδ_pos, hδ_lt, hbound₀, _, hDI_eq⟩ := balancedDelta_fairness_identities hn₀ hn₁ hlam₀
    hlam₁ hble₁ hΔ (unbounded_target_le_one Z horder htarget)
  exact fairwashing_of_delta Z h00 h01 h10 h11 horder ⟨rfl, rfl, rfl, rfl⟩ htarget hδ_pos hδ_lt
    hbound₀ (by linarith) hDI_eq
/-- **KL-fairwashing (proportional case)**: unique KL-projection achieving `DI(Qt) = DI(Q_n) + Δ`
via `proportionalDelta`. -/
theorem fairwashing_proportional_existsUnique {n : ℕ} (Z : Fin n → Bool × Bool)
    (h00 : ∃ i, Z i = (false, false)) (h01 : ∃ i, Z i = (false, true))
    (h10 : ∃ i, Z i = (true, false)) (h11 : ∃ i, Z i = (true, true))
    (horder : posRate (uniformProbMeasure Z) Prod.fst Prod.snd false ≤
      posRate (uniformProbMeasure Z) Prod.fst Prod.snd true) {Δ : ℝ} (hΔ : 0 < Δ)
    (htarget : disparateImpact (uniformProbMeasure Z) Prod.fst Prod.snd + Δ ≤ 1) :
    let n₀ : ℝ := groupCount (Prod.fst ∘ Z) false; let n₁ : ℝ := groupCount (Prod.fst ∘ Z) true
    let lam₀ : ℝ := posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) false
    let lam₁ : ℝ := posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) true
    let δ := proportionalDelta n₀ n₁ lam₀ lam₁ Δ; let t := targetThree n lam₀ lam₁ n₁ δ.1 δ.2
    ∃! Qt : Measure (Bool × Bool), Qt ∈ momentConstraintSet phiThree t ∧
      (∀ P ∈ momentConstraintSet phiThree t,
        klDiv Qt (uniformProbMeasure Z) ≤ klDiv P (uniformProbMeasure Z)) ∧
      disparateImpact Qt Prod.fst Prod.snd =
        disparateImpact (uniformProbMeasure Z) Prod.fst Prod.snd + Δ := by
  obtain ⟨hn₀, hn₁, hlam₀, hlam₁, _, hble₁, _⟩ := counts_pos_of_all_cells Z h00 h01 h10 h11
  obtain ⟨_, hδ₁_pos, hδ₂_pos, hδ₂_lt, hbound₀, _, hDI_eq⟩ :=
    proportionalDelta_fairness_identities hn₀ hn₁ hlam₀ hlam₁ hble₁ hΔ
      (unbounded_target_le_one Z horder htarget)
  exact fairwashing_of_delta Z h00 h01 h10 h11 horder ⟨rfl, rfl, rfl, rfl⟩ htarget hδ₁_pos hδ₂_lt
    hbound₀ (by linarith) hDI_eq
private lemma klDiv_boolProd_rat {P Q : Measure (Bool × Bool)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQ : ∀ x, Q {x} ≠ 0) {m c₀ c₁ c₂ c₃ : ℕ} (hm : (0 : ℝ) < m)
    (hc : 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃) {q₀ q₁ q₂ q₃ : ℝ}
    (hqp : 0 < q₀ ∧ 0 < q₁ ∧ 0 < q₂ ∧ 0 < q₃)
    (hP : P.real {(false, false)} = (c₀ : ℝ) / m ∧ P.real {(false, true)} = (c₁ : ℝ) / m ∧
      P.real {(true, false)} = (c₂ : ℝ) / m ∧ P.real {(true, true)} = (c₃ : ℝ) / m)
    (hQc : Q.real {(false, false)} = q₀ ∧ Q.real {(false, true)} = q₁ ∧
      Q.real {(true, false)} = q₂ ∧ Q.real {(true, true)} = q₃) : klDiv P Q = ENNReal.ofReal
      ((m : ℝ)⁻¹ * Real.log ((((c₀ : ℝ) / m) / q₀) ^ c₀ * (((c₁ : ℝ) / m) / q₁) ^ c₁ *
        (((c₂ : ℝ) / m) / q₂) ^ c₂ * (((c₃ : ℝ) / m) / q₃) ^ c₃)) := by
  rcases hc with ⟨_, _, _, _⟩; rcases hqp with ⟨_, _, _, _⟩
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ, probReal_univ, probReal_univ,
    add_sub_cancel_right, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hQc.1, hQc.2.1, hQc.2.2.1,
    hQc.2.2.2]; congr 1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow]; ring
/-- Non-equivalence witness: on an asymmetric 6-point dataset, balanced and proportional
projections achieve the same target `DI = 1`, yet `klDiv Qt_bal Q < klDiv Qt_prop Q`. -/
theorem balanced_vs_proportional_klDiv_ne :
    let Z : Fin 6 → Bool × Bool := ![(false, false), (false, false),
      (false, false), (false, true), (true, false), (true, true)]
    let Q := uniformProbMeasure Z; let t_bal := targetThree 6 1 1 2 (1 / 3) (1 / 3)
    let t_prop := targetThree 6 1 1 2 (1 / 2) (1 / 4)
    ∃ Qt_bal Qt_prop : Measure (Bool × Bool), Qt_bal ∈ momentConstraintSet phiThree t_bal ∧
      (∀ P ∈ momentConstraintSet phiThree t_bal, klDiv Qt_bal Q ≤ klDiv P Q) ∧
      disparateImpact Qt_bal Prod.fst Prod.snd = 1 ∧
      Qt_prop ∈ momentConstraintSet phiThree t_prop ∧
      (∀ P ∈ momentConstraintSet phiThree t_prop, klDiv Qt_prop Q ≤ klDiv P Q) ∧
      disparateImpact Qt_prop Prod.fst Prod.snd = 1 ∧
      klDiv Qt_bal Q < klDiv Qt_prop Q ∧ klDiv Qt_bal Q ≠ klDiv Qt_prop Q := by
  intro Z Q t_bal t_prop
  have hcnt : groupCount (Prod.fst ∘ Z) false = 4 ∧ groupCount (Prod.fst ∘ Z) true = 2 ∧
      posGroupCount (Prod.fst ∘ Z) (Prod.snd ∘ Z) false = 1 ∧ posGroupCount (Prod.fst ∘ Z)
      (Prod.snd ∘ Z) true = 1 := by simp only [groupCount_def, posGroupCount_def]; decide
  have horder : posRate Q Prod.fst Prod.snd false ≤ posRate Q Prod.fst Prod.snd true := by
    rw [posRate_uniformProbMeasure Z (measurable_of_finite _) false, posRate_uniformProbMeasure Z
      (measurable_of_finite _) true, hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2]; norm_num
  have hDI_Q : disparateImpact Q Prod.fst Prod.snd = 1 / 2 := by
    rw [disparateImpact_eq_unbounded horder, unboundedDisparateImpact_uniformProbMeasure Z
      (measurable_of_finite _), hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2]; norm_num
  obtain ⟨Qt_bal, ⟨hbal_m, hbal_min, hbal_DI⟩, _⟩ := fairwashing_balanced_existsUnique Z
    ⟨0, rfl⟩ ⟨3, rfl⟩ ⟨4, rfl⟩ ⟨5, rfl⟩ horder (Δ := 1 / 2) (by norm_num) (by rw [hDI_Q]; norm_num)
  obtain ⟨Qt_prop, ⟨hprop_m, hprop_min, hprop_DI⟩, _⟩ := fairwashing_proportional_existsUnique Z
    ⟨0, rfl⟩ ⟨3, rfl⟩ ⟨4, rfl⟩ ⟨5, rfl⟩ horder (Δ := 1 / 2) (by norm_num) (by rw [hDI_Q]; norm_num)
  have hbeq : balancedDelta 4 2 1 1 (1 / 2) = 1 / 3 := by rw [balancedDelta_def]; norm_num
  have hpeq : proportionalDelta 4 2 1 1 (1 / 2) = (1 / 2, 1 / 4) := by
    rw [proportionalDelta_def]; norm_num
  simp only [hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2] at hbal_m hbal_min hprop_m hprop_min
  norm_num [hbeq, hpeq] at hbal_m hbal_min hprop_m hprop_min; rw [hDI_Q] at hbal_DI hprop_DI
  norm_num at hbal_DI hprop_DI
  have hQp : ∀ x : Bool × Bool, Q {x} ≠ 0 := fun x ↦ by rcases x with ⟨_ | _, _ | _⟩ <;>
    simp [Q, uniformProbMeasure_def, finiteProbMeasure_apply, Z, Fin.sum_univ_six]
  have hQc : Q.real {(false, false)} = 1 / 2 ∧ Q.real {(false, true)} = 1 / 6 ∧
      Q.real {(true, false)} = 1 / 6 ∧ Q.real {(true, true)} = 1 / 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Q, Measure.real_def, uniformProbMeasure_def,
      finiteProbMeasure_apply, Z, Fin.sum_univ_six, ENNReal.toReal_add,
      (by simp : (6 : ℝ≥0∞)⁻¹ ≠ ⊤), (by simp : (6 : ℝ≥0∞)⁻¹ + 6⁻¹ ≠ ⊤)]; norm_num
  have hbc := measureReal_cells_of_mem_phiThree (n₀ := 4) (by decide) (by norm_num) hbal_m
  have hpc := measureReal_cells_of_mem_phiThree (n₀ := 4) (by decide) (by norm_num) hprop_m
  norm_num at hbc hpc; have := isProbabilityMeasure_uniformProbMeasure Z
  have := (mem_momentConstraintSet_iff.mp hbal_m).1
  have := (mem_momentConstraintSet_iff.mp hprop_m).1
  have hkl_lt : klDiv Qt_bal Q < klDiv Qt_prop Q := by
    rw [klDiv_boolProd_rat hQp (m := 9) (c₀ := 4) (c₁ := 2) (c₂ := 2) (c₃ := 1) (by norm_num)
      (by decide) (by norm_num) (by simp [hbc]) hQc, klDiv_boolProd_rat hQp (m := 24) (c₀ := 10)
      (c₁ := 6) (c₂ := 5) (c₃ := 3) (by norm_num) (by decide) (by norm_num)
      (by simp [hpc]; norm_num) hQc]
    norm_num; rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
    have h72 : ((8 : ℕ) : ℝ) * Real.log (2 ^ 21 / 3 ^ 13) <
        ((3 : ℕ) : ℝ) * Real.log (5 ^ 15 / (2 ^ 32 * 3)) := by
      rw [← Real.log_pow, ← Real.log_pow]; exact Real.log_lt_log (by positivity) (by norm_num)
    norm_num at h72; linarith
  exact ⟨Qt_bal, Qt_prop, hbal_m, hbal_min, hbal_DI,
    hprop_m, hprop_min, hprop_DI, hkl_lt, hkl_lt.ne⟩
end RepairedThreeComponentFairwashing
end Papers.arxiv_2507_20708
