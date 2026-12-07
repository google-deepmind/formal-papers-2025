module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barron Han, Danil Akhtiamov, Reza Ghane,
   Babak Hassibi, "Robust Mean Estimation With Auxiliary Samples", arXiv:2501.18095 (v2),
   https://arxiv.org/abs/2501.18095v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import TauCeti.Probability.Moments.SampleMean

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Problem Formulation and Gaussian Reduction for Robust Mean Estimation With Auxiliary Samples

This module formalizes the problem setup and the Gaussian and moment-tuple reductions in Lean with
standard axioms for Barron Han, Danil Akhtiamov, Reza Ghane, and Babak Hassibi, *Robust Mean
Estimation With Auxiliary Samples* (`arXiv:2501.18095v2`), covering Section II and the opening of
Section III through the Gelbrich Gaussian reduction lemma.

Given `n` independent target samples `X₁, …, Xₙ ∼ P` on `ℝᵈ` with mean `μ_X` and covariance `S_X`,
and `N` independent auxiliary samples `Z₁, …, Z_N ∼ Q` on `ℝᵈ` within quadratic Wasserstein
distance `W₂(P, Q) ≤ ε`, the paper studies minimax linear mean estimators `f(X, Z) = A X̄ + B Z̄`
normalized by `‖S_X‖_F`, `Tr(S_X)`, or `‖S_X‖_op` under a lower threshold `δ²`, together with the
homoscedastic (`S_Z = S_X`) regime of Section IV.

## Main declarations

- **Wasserstein-`p` and Wasserstein-`2` coupling formulations**:
  `wassersteinDistLp`, `wassersteinDistLp_rpow_eq_iInf_isCoupling`,
  `wassersteinTwo_sq_eq_iInf_isCoupling`.
- **Matrix norms on `Matrix (Fin d) (Fin d) ℝ`**:
  `frobeniusNorm`, `frobeniusNorm_sq_eq_trace`, `frobeniusNorm_eq_sqrt_trace`, `spectralNorm`,
  `spectralNorm_eq_opNorm_toEuclideanLin`, `spectralNorm_le_frobeniusNorm`,
  `frobeniusNorm_le_trace_of_posSemidef`.
- **Joint sample model, empirical averages, and linear estimators**:
  `jointSampleLaw`, `instIsProbabilityMeasureJointSampleLaw`, `sampleAverage`, `estimatorMSE`,
  `estimatorEMSE`, `linearEstimator`, `measurable_uncurry_linearEstimator`, `momentMSE`,
  `estimatorMSE_linearEstimator_eq_momentMSE`, `estimatorMSE_targetSampleMean`.
- **Feasibility predicates and minimax risk objectives**:
  `IsFeasiblePair`, `IsFeasibleFrobenius`, `IsFeasibleTrace`, `IsFeasibleOp`,
  `IsHomoscedasticFeasible*`, `normalizedMSE*`, `generalMinimaxRiskFrobenius`, `worstCaseRisk*`,
  `homoscedasticWorstCaseRisk*`, `minimaxRisk*`, `homoscedasticMinimaxRisk*`.
- **Reduction to Gaussians and moment tuples via Gelbrich's bound**:
  `IsMomentFeasible`, `wassersteinTwo_multivariateGaussian_toReal_sq`,
  `isFeasiblePair_multivariateGaussian_iff`,
  `isFeasiblePair_multivariateGaussian_of_isFeasiblePair`,
  `worstCaseRisk*_eq_iSup_gaussian`, `minimaxRisk*_eq_iInf_iSup_gaussian`,
  `homoscedasticWorstCaseRisk*_eq_iSup_gaussian`, `homoscedasticMinimaxRisk*_eq_iInf_iSup_gaussian`,
  `worstCaseRisk*_eq_iSup_moment`, `homoscedasticWorstCaseRisk*_eq_iSup_moment`.

## Source correspondence

- `template_isit25.tex`, Section II (`\label{sec:form}`,
  lines 153–176): Definition 1, minimax objective, baseline
  sample-mean MSE (line 170), and Assumption 1.
- `template_isit25.tex`, Section III (`\label{sec:main}`,
  lines 193–233) and Section IV (`\label{eq: before_holder}`, lines 356–361): linearized objectives,
  Lemma 1, MSE expansion, and Bures–Wasserstein identity.

## Formalization Notes

None in the scope of this module (general, worst-case, and minimax risks are valued in `ℝ≥0∞` so
non-square-integrable or unbounded estimators take value `∞` without real Bochner/`sSup`
truncation).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_18095

/-! ### 1. Wasserstein-`p` and Wasserstein-`2` Coupling Formulations -/

/-- The `p`-Wasserstein extended distance on `(ℝᵈ, ‖·‖_p)` (`PiLp p`). -/
def wassersteinDistLp {d : ℕ} (p : ℝ≥0∞) (P₁ P₂ : Measure (PiLp p (fun _ : Fin d ↦ ℝ))) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist p P₁ P₂

/-- Definitional expansion of `wassersteinDistLp`. -/
theorem wassersteinDistLp_def {d : ℕ} (p : ℝ≥0∞) (P₁ P₂ : Measure (PiLp p (fun _ : Fin d ↦ ℝ))) :
    wassersteinDistLp p P₁ P₂ = TauCeti.wassersteinEDist p P₁ P₂ := rfl

/-- For `1 ≤ p`, `W_p(P₁, P₂)^p` on `(ℝᵈ, ‖·‖_p)` equals the infimum of `∫⁻ z, ∑ᵢ |z₁ᵢ - z₂ᵢ|^p dγ`
over all couplings `γ` of `P₁` and `P₂`. -/
theorem wassersteinDistLp_rpow_eq_iInf_isCoupling {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (P₁ P₂ : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ))) :
    wassersteinDistLp (ENNReal.ofReal p) P₁ P₂ ^ p =
      ⨅ (γ : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) ×
          PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)))
        (_ : TauCeti.IsCoupling γ P₁ P₂),
        ∫⁻ z, ENNReal.ofReal (∑ i : Fin d, |z.1 i - z.2 i| ^ p) ∂γ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hbr := TauCeti.wassersteinEDist_rpow_eq_transportCost
    (X := PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) measurable_edist hp0 ENNReal.ofReal_ne_top
    P₁ P₂
  rw [htoReal, TauCeti.transportCost_def] at hbr
  rw [wassersteinDistLp_def, hbr]
  refine iInf_congr fun γ ↦ iInf_congr fun _ ↦ lintegral_congr fun z ↦ ?_
  rw [PiLp.edist_eq_sum (by rw [htoReal]; exact hp_pos), htoReal, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]

/-- On `EuclideanSpace ℝ (Fin d)`, `W₂(P₁, P₂)²` equals the infimum of
`∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ` over all couplings `γ` of `P₁` and `P₂`. -/
theorem wassersteinTwo_sq_eq_iInf_isCoupling {d : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    TauCeti.wassersteinEDist 2 P₁ P₂ ^ (2 : ℝ) =
      ⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : TauCeti.IsCoupling γ P₁ P₂),
        ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ := by
  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
    TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top, TauCeti.transportCost_def]
  refine iInf_congr fun γ ↦ iInf_congr fun _ ↦ lintegral_congr fun z ↦ ?_
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, edist_dist, dist_eq_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-! ### 2. Matrix Norms on `Matrix (Fin d) (Fin d) ℝ` -/

/-- Frobenius norm `‖S‖_F = √(Tr(Sᵀ S))` on `d × d` real matrices. -/
def frobeniusNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm S

/-- Definitional expansion of `frobeniusNorm`. -/
theorem frobeniusNorm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm S =
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm S := rfl

/-- The Frobenius norm of any matrix is nonnegative. -/
theorem frobeniusNorm_nonneg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobeniusNorm S := by
  open scoped Matrix.Norms.Frobenius in exact norm_nonneg S

/-- The squared Frobenius norm equals `Tr(Sᵀ S)`. -/
theorem frobeniusNorm_sq_eq_trace {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm S ^ 2 = (Sᵀ * S).trace := by
  open scoped Matrix.Norms.Frobenius in exact Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self S

/-- The Frobenius norm equals `√(Tr(Sᵀ S))`. -/
theorem frobeniusNorm_eq_sqrt_trace {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm S = Real.sqrt (Sᵀ * S).trace := by
  rw [← frobeniusNorm_sq_eq_trace, Real.sqrt_sq (frobeniusNorm_nonneg S)]

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp]
theorem frobeniusNorm_zero {d : ℕ} : frobeniusNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  open scoped Matrix.Norms.Frobenius in exact norm_zero

/-- The Frobenius norm vanishes if and only if the matrix is zero. -/
@[simp, grind =]
theorem frobeniusNorm_eq_zero_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    frobeniusNorm S = 0 ↔ S = 0 := by
  open scoped Matrix.Norms.Frobenius in exact norm_eq_zero

/-- Euclidean `ℓ²` operator (spectral) norm `‖S‖_op` on `d × d` real matrices. -/
def spectralNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S

/-- Definitional expansion of `spectralNorm`. -/
theorem spectralNorm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm S =
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S := rfl

/-- The spectral norm of any matrix is nonnegative. -/
theorem spectralNorm_nonneg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ spectralNorm S := by
  open scoped Matrix.Norms.L2Operator in exact norm_nonneg S

/-- The spectral norm of `S` equals `‖S.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem spectralNorm_eq_opNorm_toEuclideanLin {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm S = ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_def S

/-- The spectral norm of the zero matrix is zero. -/
@[simp]
theorem spectralNorm_zero {d : ℕ} : spectralNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in exact norm_zero

/-- The spectral norm vanishes if and only if the matrix is zero. -/
@[simp, grind =]
theorem spectralNorm_eq_zero_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    spectralNorm S = 0 ↔ S = 0 := by
  open scoped Matrix.Norms.L2Operator in exact norm_eq_zero

/-- The spectral norm is bounded above by the Frobenius norm. -/
theorem spectralNorm_le_frobeniusNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm S ≤ frobeniusNorm S :=
  Matrix.l2_opNorm_le_frobeniusNorm S

/-- For positive semidefinite `S`, `frobeniusNorm S ≤ S.trace`. -/
theorem frobeniusNorm_le_trace_of_posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : frobeniusNorm S ≤ S.trace := by
  have h1 := Matrix.frobeniusNorm_sq_le_l2_opNorm_mul_nuclearNorm S
  rw [Matrix.nuclearNorm_of_posSemidef hS] at h1
  have hsq : frobeniusNorm S * frobeniusNorm S ≤ frobeniusNorm S * S.trace :=
    (sq (frobeniusNorm S)).symm.trans_le <|
      h1.trans (mul_le_mul_of_nonneg_right (spectralNorm_le_frobeniusNorm S) hS.trace_nonneg)
  rcases eq_or_lt_of_le (frobeniusNorm_nonneg S) with h0 | hpos
  · rw [← h0]; exact hS.trace_nonneg
  · exact le_of_mul_le_mul_left hsq hpos

/-! ### 3. Joint Sample Model, Sample Averages, and Linear Estimators -/

/-- Joint product law `P^⊗n × Q^⊗N` of `n` i.i.d. target samples and `N` independent i.i.d.
auxiliary samples in `EuclideanSpace ℝ (Fin d)`. -/
def jointSampleLaw {d : ℕ} (n N : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin N ↦ Q)

/-- Definitional expansion of `jointSampleLaw`. -/
theorem jointSampleLaw_def {d : ℕ} (n N : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    jointSampleLaw n N P Q =
      (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin N ↦ Q) := rfl

/-- Product law `jointSampleLaw n N P Q` of probability measures is a probability measure. -/
instance instIsProbabilityMeasureJointSampleLaw {d n N : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (jointSampleLaw n N P Q) := by
  rw [jointSampleLaw_def]; infer_instance

/-- Empirical sample average `m⁻¹ • ∑ i, X i` of `m` vectors in `EuclideanSpace ℝ (Fin d)`. -/
def sampleAverage {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ i, X i

/-- Definitional expansion of `sampleAverage`. -/
theorem sampleAverage_def {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleAverage X = (m : ℝ)⁻¹ • ∑ i, X i := rfl

/-- `sampleAverage` agrees with `TauCeti.finiteMean ℝ`. -/
theorem sampleAverage_eq_finiteMean {d m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleAverage X = TauCeti.finiteMean ℝ X := by
  rw [sampleAverage_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]

/-- Mean-square estimation error `E_{P, Q}[‖f(X, Z) - μ_X‖²]` under `jointSampleLaw n N P Q`. -/
def estimatorMSE {d : ℕ} (n N : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s, ‖f s.1 s.2 - ∫ x, x ∂P‖ ^ 2 ∂jointSampleLaw n N P Q

/-- Definitional expansion of `estimatorMSE`. -/
theorem estimatorMSE_def {d : ℕ} (n N : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) :
    estimatorMSE n N P Q f = ∫ s, ‖f s.1 s.2 - ∫ x, x ∂P‖ ^ 2 ∂jointSampleLaw n N P Q := rfl

/-- The mean-square error of any estimator is nonnegative. -/
theorem estimatorMSE_nonneg {d : ℕ} (n N : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) :
    0 ≤ estimatorMSE n N P Q f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Extended-real mean-square estimation error `E_{P, Q}[‖f(X, Z) - μ_X‖²]` in `ℝ≥0∞`,
taking value `⊤` (rather than Bochner `0`) when `f` is not square-integrable. -/
def estimatorEMSE {d : ℕ} (n N : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (‖f s.1 s.2 - ∫ x, x ∂P‖ ^ 2) ∂jointSampleLaw n N P Q

/-- Definitional expansion of `estimatorEMSE`. -/
theorem estimatorEMSE_def {d : ℕ} (n N : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) :
    estimatorEMSE n N P Q f =
      ∫⁻ s, ENNReal.ofReal (‖f s.1 s.2 - ∫ x, x ∂P‖ ^ 2) ∂jointSampleLaw n N P Q := rfl

/-- When `‖f(X, Z) - μ_X‖²` is integrable under `jointSampleLaw n N P Q`, `estimatorEMSE` equals
`ENNReal.ofReal (estimatorMSE n N P Q f)`. -/
theorem estimatorEMSE_eq_ofReal_estimatorMSE {d : ℕ} {n N : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {f : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (hf : Integrable (fun s ↦ ‖f s.1 s.2 - ∫ x, x ∂P‖ ^ 2) (jointSampleLaw n N P Q)) :
    estimatorEMSE n N P Q f = ENNReal.ofReal (estimatorMSE n N P Q f) :=
  (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

/-- Linear mean estimator `f_{A, B}(X, Z) = A X̄ + B Z̄`. -/
def linearEstimator {d n N : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  A.toEuclideanLin (sampleAverage X) + B.toEuclideanLin (sampleAverage Z)

/-- Definitional expansion of `linearEstimator`. -/
theorem linearEstimator_def {d n N : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    linearEstimator (n := n) (N := N) A B = fun X Z ↦
      A.toEuclideanLin (sampleAverage X) + B.toEuclideanLin (sampleAverage Z) := rfl

/-- Evaluation of `linearEstimator A B` on sample tuples `X` and `Z`. -/
@[simp, grind =]
theorem linearEstimator_apply {d n N : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    linearEstimator A B X Z =
      A.toEuclideanLin (sampleAverage X) + B.toEuclideanLin (sampleAverage Z) := rfl

/-- Every linear mean estimator `linearEstimator A B` is jointly measurable on the product sample
space `(Fin n → ℝᵈ) × (Fin N → ℝᵈ)`. -/
theorem measurable_uncurry_linearEstimator {d n N : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (Function.uncurry (linearEstimator (n := n) (N := N) A B)) := by
  have hcont : Continuous (fun s : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      A.toEuclideanLin.toContinuousLinearMap ((n : ℝ)⁻¹ • ∑ i, s.1 i) +
        B.toEuclideanLin.toContinuousLinearMap ((N : ℝ)⁻¹ • ∑ j, s.2 j)) := by fun_prop
  exact hcont.measurable

private lemma memLp_eval_pi {d m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (i : Fin m) :
    MemLp (fun X : Fin m → EuclideanSpace ℝ (Fin d) ↦ X i) 2 (Measure.pi fun _ : Fin m ↦ μ) :=
  hμ.comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) i)

/-- For finite-second-moment probability laws `P` and `Q` and all sample sizes `n, N : ℕ`,
`linearEstimator A B` is square-integrable and `estimatorEMSE` equals
`ENNReal.ofReal (estimatorMSE n N P Q (linearEstimator A B))`. -/
theorem estimatorEMSE_linearEstimator_eq_ofReal_estimatorMSE {d n N : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    estimatorEMSE n N P Q (linearEstimator A B) =
      ENNReal.ofReal (estimatorMSE n N P Q (linearEstimator A B)) := by
  have hX : MemLp sampleAverage 2 (Measure.pi fun _ : Fin n ↦ P) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ memLp_eval_pi hP i).const_smul (n : ℝ)⁻¹
  have hZ : MemLp sampleAverage 2 (Measure.pi fun _ : Fin N ↦ Q) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ memLp_eval_pi hQ i).const_smul (N : ℝ)⁻¹
  have hA := (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX).comp_measurePreserving
    (MeasureTheory.measurePreserving_fst (ν := Measure.pi fun _ : Fin N ↦ Q))
  have hB := (B.toEuclideanLin.toContinuousLinearMap.comp_memLp' hZ).comp_measurePreserving
    (MeasureTheory.measurePreserving_snd (μ := Measure.pi fun _ : Fin n ↦ P))
  exact estimatorEMSE_eq_ofReal_estimatorMSE
    ((hA.add hB).sub (memLp_const (∫ x, x ∂P))).norm.integrable_sq

/-! ### 4. Moment MSE Expression and Exact Variance–Bias Expansion -/

/-- Closed-form moment MSE `n⁻¹ Tr(Aᵀ A S_X) + N⁻¹ Tr(Bᵀ B S_Z) + ‖A μ_X + B μ_Z - μ_X‖²`. -/
def momentMSE {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (μX μZ : EuclideanSpace ℝ (Fin d)) (SX SZ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (Aᵀ * A * SX).trace + (N : ℝ)⁻¹ * (Bᵀ * B * SZ).trace +
    ‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2

/-- Definitional expansion of `momentMSE`. -/
theorem momentMSE_def {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (μX μZ : EuclideanSpace ℝ (Fin d)) (SX SZ : Matrix (Fin d) (Fin d) ℝ) :
    momentMSE n N A B μX μZ SX SZ =
      (n : ℝ)⁻¹ * (Aᵀ * A * SX).trace + (N : ℝ)⁻¹ * (Bᵀ * B * SZ).trace +
        ‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 := rfl

private lemma trace_transpose_mul_self_mul_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) : 0 ≤ (Mᵀ * M * S).trace := by
  have hpsd : (M * S * Mᴴ).PosSemidef := hS.mul_mul_conjTranspose_same M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Mᵀ]; exact hpsd.trace_nonneg

/-- When `SX` and `SZ` are positive semidefinite, `momentMSE` is nonnegative. -/
theorem momentMSE_nonneg {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (μX μZ : EuclideanSpace ℝ (Fin d)) {SX SZ : Matrix (Fin d) (Fin d) ℝ}
    (hSX : SX.PosSemidef) (hSZ : SZ.PosSemidef) :
    0 ≤ momentMSE n N A B μX μZ SX SZ := by
  rw [momentMSE_def]
  linarith [mul_nonneg (inv_nonneg.mpr n.cast_nonneg) (trace_transpose_mul_self_mul_nonneg A hSX),
    mul_nonneg (inv_nonneg.mpr N.cast_nonneg) (trace_transpose_mul_self_mul_nonneg B hSZ),
    sq_nonneg ‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖]

private lemma integral_comp_measurePreserving {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {ν : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {g : Ω' → E} (hg : AEStronglyMeasurable g ν) :
    ∫ ω, g (f ω) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢; exact (integral_map hf.measurable.aemeasurable hg).symm

private lemma memLp_sampleAverage_sub {d m : ℕ} (hm : 0 < m)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    MemLp (fun X : Fin m → EuclideanSpace ℝ (Fin d) ↦ sampleAverage X - ∫ x, x ∂μ) 2
      (Measure.pi fun _ : Fin m ↦ μ) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have heq : (fun X : Fin m → EuclideanSpace ℝ (Fin d) ↦ sampleAverage X - ∫ x, x ∂μ) =
      fun X ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, (X i - ∫ x, x ∂μ) := by
    funext X; rw [sampleAverage_eq_finiteMean, ← TauCeti.finiteMean_sub_const (R := ℝ),
      TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  rw [heq]
  exact (memLp_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦
    (memLp_eval_pi hμ i).sub (memLp_const _)).const_smul ((m : ℝ)⁻¹)

private lemma integral_sampleAverage_sub_eq_zero {d m : ℕ} (hm : 0 < m)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    ∫ X, (sampleAverage X - ∫ x, x ∂μ) ∂(Measure.pi fun _ : Fin m ↦ μ) = 0 := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcoord (i : Fin m) :
      Integrable (fun X : Fin m → EuclideanSpace ℝ (Fin d) ↦ X i - ∫ x, x ∂μ)
        (Measure.pi fun _ : Fin m ↦ μ) :=
    ((memLp_eval_pi hμ i).sub (memLp_const _)).integrable one_le_two
  have hmean (i : Fin m) :
      ∫ X : Fin m → EuclideanSpace ℝ (Fin d), (X i - ∫ x, x ∂μ)
        ∂(Measure.pi fun _ : Fin m ↦ μ) = 0 := by
    have heval : ∫ X : Fin m → EuclideanSpace ℝ (Fin d), X i ∂(Measure.pi fun _ : Fin m ↦ μ) =
        ∫ x, x ∂μ :=
      integral_comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) i)
        aestronglyMeasurable_id
    rw [integral_sub ((memLp_eval_pi hμ i).integrable one_le_two) (integrable_const _),
      heval, integral_const, probReal_univ, one_smul, sub_self]
  have heq : (fun X : Fin m → EuclideanSpace ℝ (Fin d) ↦ sampleAverage X - ∫ x, x ∂μ) =
      fun X ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, (X i - ∫ x, x ∂μ) := by
    funext X; rw [sampleAverage_eq_finiteMean, ← TauCeti.finiteMean_sub_const (R := ℝ),
      TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  rw [heq, integral_smul, integral_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦ hcoord i]
  simp [hmean]

private lemma integral_norm_mulVec_sampleAverage_sub_sq {d m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin d) (Fin d) ℝ) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    ∫ X, ‖M.toEuclideanLin (sampleAverage X - ∫ x, x ∂μ)‖ ^ 2 ∂(Measure.pi fun _ : Fin m ↦ μ) =
      (m : ℝ)⁻¹ * (Mᵀ * M * TauCeti.covMatrix μ).trace := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set ν := Measure.pi fun _ : Fin m ↦ μ; set m₀ := ∫ x, x ∂μ
  set Y : Fin m → (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun i X ↦ M.toEuclideanLin (X i - m₀)
  have hlin_avg (X : Fin m → EuclideanSpace ℝ (Fin d)) :
      M.toEuclideanLin (sampleAverage X - m₀) = TauCeti.finiteMean ℝ (Y · X) := by
    rw [sampleAverage_eq_finiteMean, ← TauCeti.finiteMean_sub_const (R := ℝ),
      TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, map_smul, map_sum]
  have hY_mem (i : Fin m) : MemLp (Y i) 2 ν :=
    M.toEuclideanLin.toContinuousLinearMap.comp_memLp' ((memLp_eval_pi hμ i).sub (memLp_const m₀))
  have hY_mean (i : Fin m) : ν[Y i] = 0 := by
    have hi_int : Integrable (fun X : Fin m → EuclideanSpace ℝ (Fin d) ↦ X i - m₀) ν :=
      ((memLp_eval_pi hμ i).sub (memLp_const m₀)).integrable one_le_two
    have hi_zero : ∫ X, (X i - m₀) ∂ν = 0 := by
      have heval : ∫ X : Fin m → EuclideanSpace ℝ (Fin d), X i ∂ν = m₀ :=
        integral_comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) i) aestronglyMeasurable_id
      rw [integral_sub ((memLp_eval_pi hμ i).integrable one_le_two) (integrable_const m₀),
        heval, integral_const, probReal_univ, one_smul, sub_self]
    simpa only [Y, LinearMap.coe_toContinuousLinearMap', hi_zero, map_zero] using
      M.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hi_int
  have hindep_base : iIndepFun (fun (i : Fin m) (X : Fin m → EuclideanSpace ℝ (Fin d)) ↦ X i) ν :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hindep_Y : Pairwise fun i j ↦ Y i ⟂ᵢ[ν] Y j := fun _ _ hij ↦
    (hindep_base.indepFun hij).comp
      (M.toEuclideanLin.toContinuousLinearMap.measurable.comp (measurable_sub_const m₀))
      (M.toEuclideanLin.toContinuousLinearMap.measurable.comp (measurable_sub_const m₀))
  have hsingle (i : Fin m) : ∫ X, ‖Y i X - 0‖ ^ 2 ∂ν = (Mᵀ * M * TauCeti.covMatrix μ).trace := by
    simp only [sub_zero, Y]
    have hsub_mem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x - m₀) 2 μ :=
      hμ.sub (memLp_const m₀)
    have hcomp : ∫ X, ‖M.toEuclideanLin (X i - m₀)‖ ^ 2 ∂ν =
        ∫ x, ‖M.toEuclideanLin (x - m₀)‖ ^ 2 ∂μ :=
      integral_comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) i)
        (g := fun x ↦ ‖M.toEuclideanLin (x - m₀)‖ ^ 2)
        ((M.toEuclideanLin.toContinuousLinearMap.comp_memLp'
          hsub_mem).norm.integrable_sq.aestronglyMeasurable)
    rw [hcomp, ProbabilityTheory.integral_norm_mulVec_sq hsub_mem M]
    have hcov : secondMomentMatrix μ (fun x ↦ x - m₀) = TauCeti.covMatrix μ := by
      ext r c
      have hmk (k : Fin d) : m₀ k = ∫ x, x k ∂μ := by
        simpa only [id_eq, EuclideanSpace.coe_proj] using
          ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hμ.integrable one_le_two)).symm
      rw [secondMomentMatrix_apply, TauCeti.covMatrix_apply, covariance]
      simp only [PiLp.sub_apply, hmk]
    rw [hcov]
  have hres := TauCeti.integral_norm_finiteMean_sub_sq_of_forall_eq hY_mem hY_mean hindep_Y hsingle
  simp only [sub_zero, Fintype.card_fin] at hres
  simp_rw [hlin_avg]; rw [hres, div_eq_inv_mul]

/-- **Variance–bias decomposition of linear estimators**: for `0 < n`, `0 < N`, and finite
second-moment probability laws `P` and `Q`, the MSE of `linearEstimator A B` depends on `(P, Q)`
only through their means and covariance matrices and equals `momentMSE`. -/
theorem estimatorMSE_linearEstimator_eq_momentMSE {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (A B : Matrix (Fin d) (Fin d) ℝ) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    estimatorMSE n N P Q (linearEstimator A B) =
      momentMSE n N A B (∫ x, x ∂P) (∫ z, z ∂Q) (TauCeti.covMatrix P) (TauCeti.covMatrix Q) := by
  set μP := Measure.pi fun _ : Fin n ↦ P; set μQ := Measure.pi fun _ : Fin N ↦ Q
  set ν := jointSampleLaw n N P Q; set mX := ∫ x, x ∂P; set mZ := ∫ z, z ∂Q
  set U₁ := fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin (sampleAverage X - mX)
  set V₁ := fun Z : Fin N → EuclideanSpace ℝ (Fin d) ↦ B.toEuclideanLin (sampleAverage Z - mZ)
  set U := fun s : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦ U₁ s.1
  set V := fun s : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦ V₁ s.2
  set c : EuclideanSpace ℝ (Fin d) := A.toEuclideanLin mX + B.toEuclideanLin mZ - mX
  have hU₁_mem : MemLp U₁ 2 μP :=
    A.toEuclideanLin.toContinuousLinearMap.comp_memLp' (memLp_sampleAverage_sub hn hP)
  have hV₁_mem : MemLp V₁ 2 μQ :=
    B.toEuclideanLin.toContinuousLinearMap.comp_memLp' (memLp_sampleAverage_sub hN hQ)
  have hU_mem : MemLp U 2 ν := hU₁_mem.comp_measurePreserving MeasureTheory.measurePreserving_fst
  have hV_mem : MemLp V 2 ν := hV₁_mem.comp_measurePreserving MeasureTheory.measurePreserving_snd
  have hU₁_mean : ∫ X, U₁ X ∂μP = 0 := by
    simpa only [U₁, LinearMap.coe_toContinuousLinearMap',
      integral_sampleAverage_sub_eq_zero hn hP, map_zero] using
      A.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
        ((memLp_sampleAverage_sub hn hP).integrable one_le_two)
  have hV₁_mean : ∫ Z, V₁ Z ∂μQ = 0 := by
    simpa only [V₁, LinearMap.coe_toContinuousLinearMap',
      integral_sampleAverage_sub_eq_zero hN hQ, map_zero] using
      B.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
        ((memLp_sampleAverage_sub hN hQ).integrable one_le_two)
  have hU_mean : ∫ s, U s ∂ν = 0 :=
    (integral_comp_measurePreserving MeasureTheory.measurePreserving_fst
      hU₁_mem.aestronglyMeasurable).trans hU₁_mean
  have hV_mean : ∫ s, V s ∂ν = 0 :=
    (integral_comp_measurePreserving MeasureTheory.measurePreserving_snd
      hV₁_mem.aestronglyMeasurable).trans hV₁_mean
  have hUV_indep : U ⟂ᵢ[ν] V :=
    indepFun_prod₀ hU₁_mem.aestronglyMeasurable.aemeasurable
      hV₁_mem.aestronglyMeasurable.aemeasurable
  have hdecomp (s : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
      linearEstimator A B s.1 s.2 - mX = (U s + V s) - (-c) := by
    simp only [linearEstimator_apply, U, V, U₁, V₁, c, map_sub, neg_sub]; abel
  rw [estimatorMSE_def, integral_congr_ae (.of_forall fun s ↦ by rw [hdecomp s])]
  have hcent := ProbabilityTheory.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered
    (μ := ν) (hU_mem.add hV_mem) (memLp_const (-c))
  have hUV_mean : ∫ s, (U + V) s ∂ν = 0 := by
    simp only [Pi.add_apply]
    rw [integral_add (hU_mem.integrable one_le_two) (hV_mem.integrable one_le_two),
      hU_mean, hV_mean, add_zero]
  have hc_mean : ∫ _, -c ∂ν = -c := by rw [integral_const, probReal_univ, one_smul]
  rw [hUV_mean, hc_mean] at hcent
  simp only [Pi.add_apply, zero_sub, sub_zero, sub_self, neg_neg] at hcent
  let W : Fin 2 → ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d) := ![U, V]
  have hW_mem : ∀ k ∈ (Finset.univ : Finset (Fin 2)), MemLp (W k) 2 ν := fun k _ ↦ by
    fin_cases k <;> assumption
  have hW_mean : ∀ k ∈ (Finset.univ : Finset (Fin 2)), ν[W k] = 0 := fun k _ ↦ by
    fin_cases k <;> assumption
  have hW_indep : Set.Pairwise (↑(Finset.univ : Finset (Fin 2))) fun i j ↦ W i ⟂ᵢ[ν] W j := by
    intro i _ j _ hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hUV_indep | exact hUV_indep.symm
  have hbienayme := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hW_mem hW_mean hW_indep
  simp only [Fin.sum_univ_two, W, Matrix.cons_val_zero, Matrix.cons_val_one] at hbienayme
  have hU_sq : ∫ s, ‖U s‖ ^ 2 ∂ν = (n : ℝ)⁻¹ * (Aᵀ * A * TauCeti.covMatrix P).trace :=
    (integral_comp_measurePreserving MeasureTheory.measurePreserving_fst
      (g := fun X ↦ ‖U₁ X‖ ^ 2) hU₁_mem.norm.integrable_sq.aestronglyMeasurable).trans
      (integral_norm_mulVec_sampleAverage_sub_sq hn A hP)
  have hV_sq : ∫ s, ‖V s‖ ^ 2 ∂ν = (N : ℝ)⁻¹ * (Bᵀ * B * TauCeti.covMatrix Q).trace :=
    (integral_comp_measurePreserving MeasureTheory.measurePreserving_snd
      (g := fun Z ↦ ‖V₁ Z‖ ^ 2) hV₁_mem.norm.integrable_sq.aestronglyMeasurable).trans
      (integral_norm_mulVec_sampleAverage_sub_sq hN B hQ)
  change ∫ s, ‖U s + V s - -c‖ ^ 2 ∂ν = _
  rw [hcent, hbienayme, hU_sq, hV_sq, momentMSE_def]; ring

/-- **Baseline MSE of the target sample mean**: ignoring auxiliary samples (`A = 1`, `B = 0`)
achieves MSE `n⁻¹ Tr(S_X)` for every `N` (without requiring a finite second moment on `Q`). -/
theorem estimatorMSE_targetSampleMean {d n N : ℕ} (hn : 0 < n)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp id 2 P) :
    estimatorMSE n N P Q (linearEstimator 1 0) = (n : ℝ)⁻¹ * (TauCeti.covMatrix P).trace := by
  set mX := ∫ x, x ∂P
  have hsimp (s : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
      ‖linearEstimator (1 : Matrix (Fin d) (Fin d) ℝ) 0 s.1 s.2 - mX‖ ^ 2 =
        ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (sampleAverage s.1 - mX)‖ ^ 2 := by
    simp [linearEstimator_apply, Matrix.toLpLin_one]
  rw [estimatorMSE_def, integral_congr_ae (.of_forall hsimp), jointSampleLaw_def]
  have hmem := ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap.comp_memLp'
    (memLp_sampleAverage_sub hn hP)).norm.integrable_sq.aestronglyMeasurable
  have hcomp : ∫ s : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)),
      ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (sampleAverage s.1 - mX)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin N ↦ Q) =
      ∫ X : Fin n → EuclideanSpace ℝ (Fin d),
        ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (sampleAverage X - mX)‖ ^ 2
          ∂Measure.pi fun _ : Fin n ↦ P :=
    integral_comp_measurePreserving MeasureTheory.measurePreserving_fst
      (g := fun X ↦ ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (sampleAverage X - mX)‖ ^ 2)
      hmem
  rw [hcomp, integral_norm_mulVec_sampleAverage_sub_sq hn 1 hP]
  simp

/-! ### 5. Feasibility Predicates and Minimax Risk Objectives -/

/-- Joint distributional feasibility `W₂(P, Q) ≤ ε` over finite-second-moment probability laws. -/
def IsFeasiblePair {d : ℕ} (ε : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ MemLp id 2 P ∧ MemLp id 2 Q ∧
    TauCeti.wassersteinEDist 2 P Q ≤ ENNReal.ofReal ε

/-- Definitional expansion of `IsFeasiblePair`. -/
theorem isFeasiblePair_def {d : ℕ} (ε : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFeasiblePair ε P Q =
      (IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ MemLp id 2 P ∧ MemLp id 2 Q ∧
        TauCeti.wassersteinEDist 2 P Q ≤ ENNReal.ofReal ε) := rfl

/-- Logical characterization of `IsFeasiblePair`. -/
@[simp, grind =]
theorem isFeasiblePair_iff {d : ℕ} {ε : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsFeasiblePair ε P Q ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ MemLp id 2 P ∧ MemLp id 2 Q ∧
        TauCeti.wassersteinEDist 2 P Q ≤ ENNReal.ofReal ε := Iff.rfl

/-- Feasibility for the Frobenius-normalized objective (`δ² ≤ ‖S_X‖_F`). -/
def IsFeasibleFrobenius {d : ℕ} (ε δ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ frobeniusNorm (TauCeti.covMatrix P)

/-- Definitional expansion of `IsFeasibleFrobenius`. -/
theorem isFeasibleFrobenius_def {d : ℕ} (ε δ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFeasibleFrobenius ε δ P Q =
      (IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ frobeniusNorm (TauCeti.covMatrix P)) := rfl

/-- Logical characterization of `IsFeasibleFrobenius`. -/
@[simp, grind =]
theorem isFeasibleFrobenius_iff {d : ℕ} {ε δ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsFeasibleFrobenius ε δ P Q ↔
      IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ frobeniusNorm (TauCeti.covMatrix P) := Iff.rfl

/-- Feasibility for the trace-normalized objective (`δ² ≤ Tr(S_X)`). -/
def IsFeasibleTrace {d : ℕ} (ε δ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ (TauCeti.covMatrix P).trace

/-- Definitional expansion of `IsFeasibleTrace`. -/
theorem isFeasibleTrace_def {d : ℕ} (ε δ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFeasibleTrace ε δ P Q = (IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ (TauCeti.covMatrix P).trace) := rfl

/-- Logical characterization of `IsFeasibleTrace`. -/
@[simp, grind =]
theorem isFeasibleTrace_iff {d : ℕ} {ε δ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsFeasibleTrace ε δ P Q ↔
      IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ (TauCeti.covMatrix P).trace := Iff.rfl

/-- Feasibility for the spectral-norm-normalized objective (`δ² ≤ ‖S_X‖_op`). -/
def IsFeasibleOp {d : ℕ} (ε δ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ spectralNorm (TauCeti.covMatrix P)

/-- Definitional expansion of `IsFeasibleOp`. -/
theorem isFeasibleOp_def {d : ℕ} (ε δ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFeasibleOp ε δ P Q =
      (IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ spectralNorm (TauCeti.covMatrix P)) := rfl

/-- Logical characterization of `IsFeasibleOp`. -/
@[simp, grind =]
theorem isFeasibleOp_iff {d : ℕ} {ε δ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsFeasibleOp ε δ P Q ↔
      IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ spectralNorm (TauCeti.covMatrix P) := Iff.rfl

/-- Homoscedastic (`S_Z = S_X`) feasibility for the Frobenius-normalized objective. -/
def IsHomoscedasticFeasibleFrobenius {d : ℕ} (ε δ : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFeasibleFrobenius ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P

/-- Definitional expansion of `IsHomoscedasticFeasibleFrobenius`. -/
theorem isHomoscedasticFeasibleFrobenius_def {d : ℕ} (ε δ : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    IsHomoscedasticFeasibleFrobenius ε δ P Q =
      (IsFeasibleFrobenius ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P) := rfl

/-- Logical characterization of `IsHomoscedasticFeasibleFrobenius`. -/
@[simp, grind =]
theorem isHomoscedasticFeasibleFrobenius_iff {d : ℕ} {ε δ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsHomoscedasticFeasibleFrobenius ε δ P Q ↔
      IsFeasibleFrobenius ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P := Iff.rfl

/-- Homoscedastic (`S_Z = S_X`) feasibility for the trace-normalized objective. -/
def IsHomoscedasticFeasibleTrace {d : ℕ} (ε δ : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFeasibleTrace ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P

/-- Definitional expansion of `IsHomoscedasticFeasibleTrace`. -/
theorem isHomoscedasticFeasibleTrace_def {d : ℕ} (ε δ : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    IsHomoscedasticFeasibleTrace ε δ P Q =
      (IsFeasibleTrace ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P) := rfl

/-- Logical characterization of `IsHomoscedasticFeasibleTrace`. -/
@[simp, grind =]
theorem isHomoscedasticFeasibleTrace_iff {d : ℕ} {ε δ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsHomoscedasticFeasibleTrace ε δ P Q ↔
      IsFeasibleTrace ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P := Iff.rfl

/-- Homoscedastic (`S_Z = S_X`) feasibility for the spectral-norm-normalized objective. -/
def IsHomoscedasticFeasibleOp {d : ℕ} (ε δ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFeasibleOp ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P

/-- Definitional expansion of `IsHomoscedasticFeasibleOp`. -/
theorem isHomoscedasticFeasibleOp_def {d : ℕ} (ε δ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    IsHomoscedasticFeasibleOp ε δ P Q =
      (IsFeasibleOp ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P) := rfl

/-- Logical characterization of `IsHomoscedasticFeasibleOp`. -/
@[simp, grind =]
theorem isHomoscedasticFeasibleOp_iff {d : ℕ} {ε δ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsHomoscedasticFeasibleOp ε δ P Q ↔
      IsFeasibleOp ε δ P Q ∧ TauCeti.covMatrix Q = TauCeti.covMatrix P := Iff.rfl

/-- Frobenius-normalized MSE ratio `E_{P, Q}[‖A X̄ + B Z̄ - μ_X‖²] / ‖S_X‖_F`. -/
def normalizedMSEFrobenius {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  estimatorMSE n N P Q (linearEstimator A B) / frobeniusNorm (TauCeti.covMatrix P)

/-- Definitional expansion of `normalizedMSEFrobenius`. -/
theorem normalizedMSEFrobenius_def {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    normalizedMSEFrobenius n N A B P Q =
      estimatorMSE n N P Q (linearEstimator A B) / frobeniusNorm (TauCeti.covMatrix P) := rfl

/-- Trace-normalized MSE ratio `E_{P, Q}[‖A X̄ + B Z̄ - μ_X‖²] / Tr(S_X)`. -/
def normalizedMSETrace {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  estimatorMSE n N P Q (linearEstimator A B) / (TauCeti.covMatrix P).trace

/-- Definitional expansion of `normalizedMSETrace`. -/
theorem normalizedMSETrace_def {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    normalizedMSETrace n N A B P Q =
      estimatorMSE n N P Q (linearEstimator A B) / (TauCeti.covMatrix P).trace := rfl

/-- Spectral-norm-normalized MSE ratio `E_{P, Q}[‖A X̄ + B Z̄ - μ_X‖²] / ‖S_X‖_op`. -/
def normalizedMSEOp {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  estimatorMSE n N P Q (linearEstimator A B) / spectralNorm (TauCeti.covMatrix P)

/-- Definitional expansion of `normalizedMSEOp`. -/
theorem normalizedMSEOp_def {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    normalizedMSEOp n N A B P Q =
      estimatorMSE n N P Q (linearEstimator A B) / spectralNorm (TauCeti.covMatrix P) := rfl

/-- Unrestricted minimax risk `R*` over measurable estimators `f` normalized by `‖S_X‖_F`. -/
def generalMinimaxRiskFrobenius (d n N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (_ : Measurable (Function.uncurry f)),
    ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
      (_ : IsFeasibleFrobenius ε δ P Q),
      estimatorEMSE n N P Q f / ENNReal.ofReal (frobeniusNorm (TauCeti.covMatrix P))

/-- Definitional expansion of `generalMinimaxRiskFrobenius`. -/
theorem generalMinimaxRiskFrobenius_def (d n N : ℕ) (ε δ : ℝ) :
    generalMinimaxRiskFrobenius d n N ε δ =
      ⨅ (f : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
          EuclideanSpace ℝ (Fin d))
        (_ : Measurable (Function.uncurry f)),
        ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
          (_ : IsFeasibleFrobenius ε δ P Q),
          estimatorEMSE n N P Q f / ENNReal.ofReal (frobeniusNorm (TauCeti.covMatrix P)) := rfl

/-- Worst-case Frobenius-normalized risk of `linearEstimator A B` over `IsFeasibleFrobenius`. -/
def worstCaseRiskFrobenius {d : ℕ} (n N : ℕ) (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (_ : IsFeasibleFrobenius ε δ P Q), ENNReal.ofReal (normalizedMSEFrobenius n N A B P Q)

/-- Definitional expansion of `worstCaseRiskFrobenius`. -/
theorem worstCaseRiskFrobenius_def {d : ℕ} (n N : ℕ) (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskFrobenius n N ε δ A B =
      ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsFeasibleFrobenius ε δ P Q),
        ENNReal.ofReal (normalizedMSEFrobenius n N A B P Q) := rfl

/-- Worst-case trace-normalized risk of `linearEstimator A B` over `IsFeasibleTrace`. -/
def worstCaseRiskTrace {d : ℕ} (n N : ℕ) (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (_ : IsFeasibleTrace ε δ P Q), ENNReal.ofReal (normalizedMSETrace n N A B P Q)

/-- Definitional expansion of `worstCaseRiskTrace`. -/
theorem worstCaseRiskTrace_def {d : ℕ} (n N : ℕ) (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskTrace n N ε δ A B =
      ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsFeasibleTrace ε δ P Q), ENNReal.ofReal (normalizedMSETrace n N A B P Q) := rfl

/-- Worst-case spectral-norm-normalized risk of `linearEstimator A B` over `IsFeasibleOp`. -/
def worstCaseRiskOp {d : ℕ} (n N : ℕ) (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (_ : IsFeasibleOp ε δ P Q), ENNReal.ofReal (normalizedMSEOp n N A B P Q)

/-- Definitional expansion of `worstCaseRiskOp`. -/
theorem worstCaseRiskOp_def {d : ℕ} (n N : ℕ) (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskOp n N ε δ A B =
      ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsFeasibleOp ε δ P Q), ENNReal.ofReal (normalizedMSEOp n N A B P Q) := rfl

/-- Homoscedastic (`S_Z = S_X`) worst-case Frobenius-normalized risk of `linearEstimator A B`. -/
def homoscedasticWorstCaseRiskFrobenius {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (_ : IsHomoscedasticFeasibleFrobenius ε δ P Q),
    ENNReal.ofReal (normalizedMSEFrobenius n N A B P Q)

/-- Definitional expansion of `homoscedasticWorstCaseRiskFrobenius`. -/
theorem homoscedasticWorstCaseRiskFrobenius_def {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskFrobenius n N ε δ A B =
      ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsHomoscedasticFeasibleFrobenius ε δ P Q),
        ENNReal.ofReal (normalizedMSEFrobenius n N A B P Q) := rfl

/-- Homoscedastic (`S_Z = S_X`) worst-case trace-normalized risk of `linearEstimator A B`. -/
def homoscedasticWorstCaseRiskTrace {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (_ : IsHomoscedasticFeasibleTrace ε δ P Q),
    ENNReal.ofReal (normalizedMSETrace n N A B P Q)

/-- Definitional expansion of `homoscedasticWorstCaseRiskTrace`. -/
theorem homoscedasticWorstCaseRiskTrace_def {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskTrace n N ε δ A B =
      ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsHomoscedasticFeasibleTrace ε δ P Q),
        ENNReal.ofReal (normalizedMSETrace n N A B P Q) := rfl

/-- Homoscedastic (`S_Z = S_X`) worst-case spectral-norm risk of `linearEstimator A B`. -/
def homoscedasticWorstCaseRiskOp {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (_ : IsHomoscedasticFeasibleOp ε δ P Q),
    ENNReal.ofReal (normalizedMSEOp n N A B P Q)

/-- Definitional expansion of `homoscedasticWorstCaseRiskOp`. -/
theorem homoscedasticWorstCaseRiskOp_def {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskOp n N ε δ A B =
      ⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsHomoscedasticFeasibleOp ε δ P Q),
        ENNReal.ofReal (normalizedMSEOp n N A B P Q) := rfl

/-- Linear minimax Frobenius-normalized risk `R_F*`. -/
def minimaxRiskFrobenius (d n N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
    worstCaseRiskFrobenius n N ε δ A B

/-- Definitional expansion of `minimaxRiskFrobenius`. -/
theorem minimaxRiskFrobenius_def (d n N : ℕ) (ε δ : ℝ) :
    minimaxRiskFrobenius d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        worstCaseRiskFrobenius n N ε δ A B := rfl

/-- Linear minimax trace-normalized risk `R_Tr*`. -/
def minimaxRiskTrace (d n N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
    worstCaseRiskTrace n N ε δ A B

/-- Definitional expansion of `minimaxRiskTrace`. -/
theorem minimaxRiskTrace_def (d n N : ℕ) (ε δ : ℝ) :
    minimaxRiskTrace d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        worstCaseRiskTrace n N ε δ A B := rfl

/-- Linear minimax spectral-norm-normalized risk `R_op*`. -/
def minimaxRiskOp (d n N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
    worstCaseRiskOp n N ε δ A B

/-- Definitional expansion of `minimaxRiskOp`. -/
theorem minimaxRiskOp_def (d n N : ℕ) (ε δ : ℝ) :
    minimaxRiskOp d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        worstCaseRiskOp n N ε δ A B := rfl

/-- Homoscedastic (`S_Z = S_X`) linear minimax Frobenius-normalized risk. -/
def homoscedasticMinimaxRiskFrobenius (d n N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
    homoscedasticWorstCaseRiskFrobenius n N ε δ A B

/-- Definitional expansion of `homoscedasticMinimaxRiskFrobenius`. -/
theorem homoscedasticMinimaxRiskFrobenius_def (d n N : ℕ) (ε δ : ℝ) :
    homoscedasticMinimaxRiskFrobenius d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        homoscedasticWorstCaseRiskFrobenius n N ε δ A B := rfl

/-- Homoscedastic (`S_Z = S_X`) linear minimax trace-normalized risk. -/
def homoscedasticMinimaxRiskTrace (d n N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
    homoscedasticWorstCaseRiskTrace n N ε δ A B

/-- Definitional expansion of `homoscedasticMinimaxRiskTrace`. -/
theorem homoscedasticMinimaxRiskTrace_def (d n N : ℕ) (ε δ : ℝ) :
    homoscedasticMinimaxRiskTrace d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        homoscedasticWorstCaseRiskTrace n N ε δ A B := rfl

/-- Homoscedastic (`S_Z = S_X`) linear minimax spectral-norm-normalized risk. -/
def homoscedasticMinimaxRiskOp (d n N : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
    homoscedasticWorstCaseRiskOp n N ε δ A B

/-- Definitional expansion of `homoscedasticMinimaxRiskOp`. -/
theorem homoscedasticMinimaxRiskOp_def (d n N : ℕ) (ε δ : ℝ) :
    homoscedasticMinimaxRiskOp d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        homoscedasticWorstCaseRiskOp n N ε δ A B := rfl

/-- For `0 < δ`, restricting from measurable estimators `f` to `linearEstimator A B` gives
`R* ≤ R_F*`. -/
theorem generalMinimaxRiskFrobenius_le_minimaxRiskFrobenius {d n N : ℕ} {ε δ : ℝ} (hδ : 0 < δ) :
    generalMinimaxRiskFrobenius d n N ε δ ≤ minimaxRiskFrobenius d n N ε δ := by
  refine le_iInf₂ fun A B ↦
    iInf₂_le_of_le (linearEstimator A B) (measurable_uncurry_linearEstimator A B)
      (iSup₂_mono fun P Q ↦ iSup_mono fun hPQ ↦ le_of_eq ?_)
  let _ := hPQ.1.1; let _ := hPQ.1.2.1
  rw [normalizedMSEFrobenius_def, ENNReal.ofReal_div_of_pos ((sq_pos_of_pos hδ).trans_le hPQ.2),
    estimatorEMSE_linearEstimator_eq_ofReal_estimatorMSE A B hPQ.1.2.2.1 hPQ.1.2.2.2.1]

/-- Restricting to homoscedastic pairs `S_Z = S_X` bounds the worst-case Frobenius risk below. -/
theorem homoscedasticWorstCaseRiskFrobenius_le_worstCaseRiskFrobenius {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskFrobenius n N ε δ A B ≤ worstCaseRiskFrobenius n N ε δ A B :=
  iSup₂_mono fun _ _ ↦ iSup_le fun h ↦ le_iSup_of_le h.1 le_rfl

/-- Restricting to homoscedastic pairs `S_Z = S_X` bounds the worst-case trace risk below. -/
theorem homoscedasticWorstCaseRiskTrace_le_worstCaseRiskTrace {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskTrace n N ε δ A B ≤ worstCaseRiskTrace n N ε δ A B :=
  iSup₂_mono fun _ _ ↦ iSup_le fun h ↦ le_iSup_of_le h.1 le_rfl

/-- Restricting to homoscedastic pairs `S_Z = S_X` bounds the worst-case spectral risk below. -/
theorem homoscedasticWorstCaseRiskOp_le_worstCaseRiskOp {d : ℕ} (n N : ℕ) (ε δ : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskOp n N ε δ A B ≤ worstCaseRiskOp n N ε δ A B :=
  iSup₂_mono fun _ _ ↦ iSup_le fun h ↦ le_iSup_of_le h.1 le_rfl

/-- Restricting to homoscedastic pairs `S_Z = S_X` bounds the minimax Frobenius risk below. -/
theorem homoscedasticMinimaxRiskFrobenius_le_minimaxRiskFrobenius (d n N : ℕ) (ε δ : ℝ) :
    homoscedasticMinimaxRiskFrobenius d n N ε δ ≤ minimaxRiskFrobenius d n N ε δ :=
  iInf₂_mono fun A B ↦ homoscedasticWorstCaseRiskFrobenius_le_worstCaseRiskFrobenius n N ε δ A B

/-- Restricting to homoscedastic pairs `S_Z = S_X` bounds the minimax trace risk below. -/
theorem homoscedasticMinimaxRiskTrace_le_minimaxRiskTrace (d n N : ℕ) (ε δ : ℝ) :
    homoscedasticMinimaxRiskTrace d n N ε δ ≤ minimaxRiskTrace d n N ε δ :=
  iInf₂_mono fun A B ↦ homoscedasticWorstCaseRiskTrace_le_worstCaseRiskTrace n N ε δ A B

/-- Restricting to homoscedastic pairs `S_Z = S_X` bounds the minimax spectral-norm risk below. -/
theorem homoscedasticMinimaxRiskOp_le_minimaxRiskOp (d n N : ℕ) (ε δ : ℝ) :
    homoscedasticMinimaxRiskOp d n N ε δ ≤ minimaxRiskOp d n N ε δ :=
  iInf₂_mono fun A B ↦ homoscedasticWorstCaseRiskOp_le_worstCaseRiskOp n N ε δ A B

/-! ### 6. Reduction to Gaussians and Moment Tuples via Gelbrich's Bound -/

/-- Bures–Wasserstein moment feasibility predicate for parameter tuples `(μX, μZ, SX, SZ)`. -/
def IsMomentFeasible {d : ℕ} (ε : ℝ) (μX μZ : EuclideanSpace ℝ (Fin d))
    (SX SZ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  SX.PosSemidef ∧ SZ.PosSemidef ∧ TauCeti.gaussianWassersteinSq μX μZ SX SZ ≤ ε ^ 2

/-- Definitional expansion of `IsMomentFeasible`. -/
theorem isMomentFeasible_def {d : ℕ} (ε : ℝ) (μX μZ : EuclideanSpace ℝ (Fin d))
    (SX SZ : Matrix (Fin d) (Fin d) ℝ) :
    IsMomentFeasible ε μX μZ SX SZ =
      (SX.PosSemidef ∧ SZ.PosSemidef ∧ TauCeti.gaussianWassersteinSq μX μZ SX SZ ≤ ε ^ 2) := rfl

/-- Logical characterization of `IsMomentFeasible`. -/
@[simp, grind =]
theorem isMomentFeasible_iff {d : ℕ} {ε : ℝ} {μX μZ : EuclideanSpace ℝ (Fin d)}
    {SX SZ : Matrix (Fin d) (Fin d) ℝ} :
    IsMomentFeasible ε μX μZ SX SZ ↔
      SX.PosSemidef ∧ SZ.PosSemidef ∧ TauCeti.gaussianWassersteinSq μX μZ SX SZ ≤ ε ^ 2 := Iff.rfl

/-- Closed-form Bures–Wasserstein identity for positive semidefinite Gaussian laws on `ℝᵈ`:
`W₂(N(μX, SX), N(μZ, SZ))² = ‖μX - μZ‖² + Tr(SX + SZ - 2 (SX^{1/2} SZ SX^{1/2})^{1/2})`. -/
theorem wassersteinTwo_multivariateGaussian_toReal_sq {d : ℕ} (μX μZ : EuclideanSpace ℝ (Fin d))
    {SX SZ : Matrix (Fin d) (Fin d) ℝ} (hSX : SX.PosSemidef) (hSZ : SZ.PosSemidef) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian μX SX)
        (multivariateGaussian μZ SZ)).toReal ^ 2 = TauCeti.gaussianWassersteinSq μX μZ SX SZ :=
  MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hSX hSZ μX μZ

/-- For `0 ≤ ε` and positive semidefinite `SX, SZ`, `(N(μX, SX), N(μZ, SZ))` satisfies
`IsFeasiblePair ε` iff `gaussianWassersteinSq μX μZ SX SZ ≤ ε²`. -/
theorem isFeasiblePair_multivariateGaussian_iff {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {μX μZ : EuclideanSpace ℝ (Fin d)} {SX SZ : Matrix (Fin d) (Fin d) ℝ}
    (hSX : SX.PosSemidef) (hSZ : SZ.PosSemidef) :
    IsFeasiblePair ε (multivariateGaussian μX SX) (multivariateGaussian μZ SZ) ↔
      TauCeti.gaussianWassersteinSq μX μZ SX SZ ≤ ε ^ 2 := by
  rw [isFeasiblePair_iff,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hSX hSZ μX μZ,
    ENNReal.ofReal_le_ofReal_iff hε, Real.sqrt_le_iff]
  exact ⟨fun h ↦ h.2.2.2.2.2, fun h ↦
    ⟨inferInstance, inferInstance, IsGaussian.memLp_two_id, IsGaussian.memLp_two_id, hε, h⟩⟩

/-- When two positive semidefinite Gaussians share covariance `SX`, their Bures–Wasserstein squared
distance equals `‖μX - μZ‖²`. -/
theorem gaussianWassersteinSq_same_cov {d : ℕ} (μX μZ : EuclideanSpace ℝ (Fin d))
    {SX : Matrix (Fin d) (Fin d) ℝ} (hSX : SX.PosSemidef) :
    TauCeti.gaussianWassersteinSq μX μZ SX SX = ‖μX - μZ‖ ^ 2 := by
  have hdiag := MeasureTheory.gaussianWassersteinSq_self hSX μX
  rw [TauCeti.gaussianWassersteinSq_def] at hdiag ⊢
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at hdiag; linarith

/-- **Gelbrich Gaussian replacement**: if `IsFeasiblePair ε P Q`, then the moment-matched Gaussians
`P̄ = N(μ_X, S_X)` and `Q̄ = N(μ_Z, S_Z)` also satisfy `IsFeasiblePair ε`. -/
theorem isFeasiblePair_multivariateGaussian_of_isFeasiblePair {d : ℕ} {ε : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hPQ : IsFeasiblePair ε P Q) :
    IsFeasiblePair ε (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) := by
  obtain ⟨hprobP, hprobQ, hmemP, hmemQ, hW⟩ := hPQ
  refine ⟨inferInstance, inferInstance, IsGaussian.memLp_two_id, IsGaussian.memLp_two_id, ?_⟩
  rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef
    (TauCeti.posSemidef_covMatrix P hmemP) (TauCeti.posSemidef_covMatrix Q hmemQ)]
  exact (MeasureTheory.gelbrich_sqrt_le_wassersteinEDist hmemP hmemQ).trans hW

private lemma isFeasible_gaussian_of {d : ℕ} {ε δ : ℝ}
    (Φ : Matrix (Fin d) (Fin d) ℝ → ℝ) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ Φ (TauCeti.covMatrix P)) :
    IsFeasiblePair ε (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) ∧
      δ ^ 2 ≤ Φ (TauCeti.covMatrix (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))) := by
  let _ := h.1.1; refine ⟨isFeasiblePair_multivariateGaussian_of_isFeasiblePair h.1, ?_⟩
  rw [TauCeti.Probability.covMatrix_multivariateGaussian _
    (TauCeti.posSemidef_covMatrix P h.1.2.2.1)]; exact h.2

private lemma isHomoscedastic_gaussian_of {d : ℕ} {ε δ : ℝ}
    (Φ : Matrix (Fin d) (Fin d) ℝ → ℝ) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (h : (IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ Φ (TauCeti.covMatrix P)) ∧
      TauCeti.covMatrix Q = TauCeti.covMatrix P) :
    (IsFeasiblePair ε (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) ∧
      δ ^ 2 ≤ Φ (TauCeti.covMatrix (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)))) ∧
      TauCeti.covMatrix (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) =
        TauCeti.covMatrix (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)) := by
  let _ := h.1.1.1; let _ := h.1.1.2.1
  refine ⟨isFeasible_gaussian_of Φ h.1, ?_⟩
  rw [TauCeti.Probability.covMatrix_multivariateGaussian _
      (TauCeti.posSemidef_covMatrix Q h.1.1.2.2.2.1),
    TauCeti.Probability.covMatrix_multivariateGaussian _
      (TauCeti.posSemidef_covMatrix P h.1.1.2.2.1), h.2]

/-- Moment-matched Gaussian replacement preserves `IsFeasibleFrobenius`. -/
theorem isFeasibleFrobenius_multivariateGaussian_of_isFeasibleFrobenius {d : ℕ} {ε δ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hPQ : IsFeasibleFrobenius ε δ P Q) :
    IsFeasibleFrobenius ε δ (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) :=
  isFeasible_gaussian_of frobeniusNorm hPQ

/-- Moment-matched Gaussian replacement preserves `IsFeasibleTrace`. -/
theorem isFeasibleTrace_multivariateGaussian_of_isFeasibleTrace {d : ℕ} {ε δ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hPQ : IsFeasibleTrace ε δ P Q) :
    IsFeasibleTrace ε δ (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) :=
  isFeasible_gaussian_of Matrix.trace hPQ

/-- Moment-matched Gaussian replacement preserves `IsFeasibleOp`. -/
theorem isFeasibleOp_multivariateGaussian_of_isFeasibleOp {d : ℕ} {ε δ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hPQ : IsFeasibleOp ε δ P Q) :
    IsFeasibleOp ε δ (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) :=
  isFeasible_gaussian_of spectralNorm hPQ

/-- Moment-matched Gaussian replacement preserves `IsHomoscedasticFeasibleFrobenius`. -/
theorem isHomoscedasticFeasibleFrobenius_multivariateGaussian_of {d : ℕ} {ε δ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hPQ : IsHomoscedasticFeasibleFrobenius ε δ P Q) :
    IsHomoscedasticFeasibleFrobenius ε δ (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) :=
  isHomoscedastic_gaussian_of frobeniusNorm hPQ

/-- Moment-matched Gaussian replacement preserves `IsHomoscedasticFeasibleTrace`. -/
theorem isHomoscedasticFeasibleTrace_multivariateGaussian_of {d : ℕ} {ε δ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hPQ : IsHomoscedasticFeasibleTrace ε δ P Q) :
    IsHomoscedasticFeasibleTrace ε δ (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) :=
  isHomoscedastic_gaussian_of Matrix.trace hPQ

/-- Moment-matched Gaussian replacement preserves `IsHomoscedasticFeasibleOp`. -/
theorem isHomoscedasticFeasibleOp_multivariateGaussian_of {d : ℕ} {ε δ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hPQ : IsHomoscedasticFeasibleOp ε δ P Q) :
    IsHomoscedasticFeasibleOp ε δ (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) :=
  isHomoscedastic_gaussian_of spectralNorm hPQ

/-- Moment-matched Gaussian replacement preserves `estimatorMSE` of every linear estimator. -/
theorem estimatorMSE_linearEstimator_multivariateGaussian_eq {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (A B : Matrix (Fin d) (Fin d) ℝ) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    estimatorMSE n N (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) (linearEstimator A B) =
      estimatorMSE n N P Q (linearEstimator A B) := by
  rw [estimatorMSE_linearEstimator_eq_momentMSE hn hN A B IsGaussian.memLp_two_id
      IsGaussian.memLp_two_id, estimatorMSE_linearEstimator_eq_momentMSE hn hN A B hP hQ,
    integral_id_multivariateGaussian, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (TauCeti.posSemidef_covMatrix P hP),
    TauCeti.Probability.covMatrix_multivariateGaussian _ (TauCeti.posSemidef_covMatrix Q hQ)]

/-- Moment-matched Gaussian replacement preserves `normalizedMSEFrobenius`. -/
theorem normalizedMSEFrobenius_multivariateGaussian_eq {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (A B : Matrix (Fin d) (Fin d) ℝ) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    normalizedMSEFrobenius n N A B (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) =
      normalizedMSEFrobenius n N A B P Q := by
  rw [normalizedMSEFrobenius_def, normalizedMSEFrobenius_def,
    estimatorMSE_linearEstimator_multivariateGaussian_eq hn hN A B hP hQ,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (TauCeti.posSemidef_covMatrix P hP)]

/-- Moment-matched Gaussian replacement preserves `normalizedMSETrace`. -/
theorem normalizedMSETrace_multivariateGaussian_eq {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (A B : Matrix (Fin d) (Fin d) ℝ) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    normalizedMSETrace n N A B (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) =
      normalizedMSETrace n N A B P Q := by
  rw [normalizedMSETrace_def, normalizedMSETrace_def,
    estimatorMSE_linearEstimator_multivariateGaussian_eq hn hN A B hP hQ,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (TauCeti.posSemidef_covMatrix P hP)]

/-- Moment-matched Gaussian replacement preserves `normalizedMSEOp`. -/
theorem normalizedMSEOp_multivariateGaussian_eq {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (A B : Matrix (Fin d) (Fin d) ℝ) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : MemLp id 2 P) (hQ : MemLp id 2 Q) :
    normalizedMSEOp n N A B (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) =
      normalizedMSEOp n N A B P Q := by
  rw [normalizedMSEOp_def, normalizedMSEOp_def,
    estimatorMSE_linearEstimator_multivariateGaussian_eq hn hN A B hP hQ,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (TauCeti.posSemidef_covMatrix P hP)]

/-! #### 6a. Gaussian and Moment-Tuple Reductions -/

private lemma iSup_risk_eq_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) (Φ : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    (⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
      (_ : IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ Φ (TauCeti.covMatrix P)),
      ENNReal.ofReal (estimatorMSE n N P Q (linearEstimator A B) / Φ (TauCeti.covMatrix P))) =
    ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
      (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
      (_ : SX.PosSemidef) (_ : SZ.PosSemidef)
      (_ : IsFeasiblePair ε (multivariateGaussian μX SX) (multivariateGaussian μZ SZ) ∧
        δ ^ 2 ≤ Φ (TauCeti.covMatrix (multivariateGaussian μX SX))),
      ENNReal.ofReal (estimatorMSE n N (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)
        (linearEstimator A B) / Φ (TauCeti.covMatrix (multivariateGaussian μX SX))) := by
  refine le_antisymm (iSup₂_le fun P Q ↦ iSup_le fun h ↦ ?_)
    (iSup₂_le fun μX μZ ↦ iSup₂_le fun SX SZ ↦ iSup₂_le fun _ _ ↦ iSup_le fun hG ↦
      le_iSup_of_le (multivariateGaussian μX SX) <|
        le_iSup_of_le (multivariateGaussian μZ SZ) <| le_iSup_of_le hG le_rfl)
  let _ := h.1.1; let _ := h.1.2.1
  have hP := h.1.2.2.1; have hQ := h.1.2.2.2.1; have hSP := TauCeti.posSemidef_covMatrix P hP
  have hval : estimatorMSE n N P Q (linearEstimator A B) / Φ (TauCeti.covMatrix P) =
      estimatorMSE n N (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix Q)) (linearEstimator A B) /
        Φ (TauCeti.covMatrix (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))) := by
    rw [estimatorMSE_linearEstimator_multivariateGaussian_eq hn hN A B hP hQ,
      TauCeti.Probability.covMatrix_multivariateGaussian (∫ x, x ∂P) hSP]
  rw [hval]
  exact le_iSup_of_le (∫ x, x ∂P) <| le_iSup_of_le (∫ z, z ∂Q) <|
    le_iSup_of_le (TauCeti.covMatrix P) <| le_iSup_of_le (TauCeti.covMatrix Q) <|
      le_iSup_of_le hSP <| le_iSup_of_le (TauCeti.posSemidef_covMatrix Q hQ) <|
        le_iSup_of_le (isFeasible_gaussian_of Φ h) le_rfl

private lemma iSup_homoscedastic_risk_eq_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) (Φ : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    (⨆ (P : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure (EuclideanSpace ℝ (Fin d)))
      (_ : (IsFeasiblePair ε P Q ∧ δ ^ 2 ≤ Φ (TauCeti.covMatrix P)) ∧
        TauCeti.covMatrix Q = TauCeti.covMatrix P),
      ENNReal.ofReal (estimatorMSE n N P Q (linearEstimator A B) / Φ (TauCeti.covMatrix P))) =
    ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
      (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
      (_ : (IsFeasiblePair ε (multivariateGaussian μX SX) (multivariateGaussian μZ SX) ∧
        δ ^ 2 ≤ Φ (TauCeti.covMatrix (multivariateGaussian μX SX))) ∧
        TauCeti.covMatrix (multivariateGaussian μZ SX) =
          TauCeti.covMatrix (multivariateGaussian μX SX)),
      ENNReal.ofReal (estimatorMSE n N (multivariateGaussian μX SX) (multivariateGaussian μZ SX)
        (linearEstimator A B) / Φ (TauCeti.covMatrix (multivariateGaussian μX SX))) := by
  refine le_antisymm (iSup₂_le fun P Q ↦ iSup_le fun h ↦ ?_)
    (iSup₂_le fun μX μZ ↦ iSup_le fun SX ↦ iSup_le fun _ ↦ iSup_le fun hG ↦
      le_iSup_of_le (multivariateGaussian μX SX) <|
        le_iSup_of_le (multivariateGaussian μZ SX) <| le_iSup_of_le hG le_rfl)
  let _ := h.1.1.1; let _ := h.1.1.2.1
  have hP := h.1.1.2.2.1; have hQ := h.1.1.2.2.2.1; have hSP := TauCeti.posSemidef_covMatrix P hP
  have hG := isHomoscedastic_gaussian_of Φ h
  have heq := estimatorMSE_linearEstimator_multivariateGaussian_eq hn hN A B hP hQ
  rw [h.2] at hG heq
  have hval : estimatorMSE n N P Q (linearEstimator A B) / Φ (TauCeti.covMatrix P) =
      estimatorMSE n N (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian (∫ z, z ∂Q) (TauCeti.covMatrix P)) (linearEstimator A B) /
        Φ (TauCeti.covMatrix (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P))) := by
    rw [heq, TauCeti.Probability.covMatrix_multivariateGaussian (∫ x, x ∂P) hSP]
  rw [hval]
  exact le_iSup_of_le (∫ x, x ∂P) <| le_iSup_of_le (∫ z, z ∂Q) <|
    le_iSup_of_le (TauCeti.covMatrix P) <| le_iSup_of_le hSP <| le_iSup_of_le hG le_rfl

private lemma iSup_gaussian_eq_moment {d n N : ℕ} (hn : 0 < n) (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) (Φ : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    (⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
      (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
      (_ : SX.PosSemidef) (_ : SZ.PosSemidef)
      (_ : IsFeasiblePair ε (multivariateGaussian μX SX) (multivariateGaussian μZ SZ) ∧
        δ ^ 2 ≤ Φ (TauCeti.covMatrix (multivariateGaussian μX SX))),
      ENNReal.ofReal (estimatorMSE n N (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)
        (linearEstimator A B) / Φ (TauCeti.covMatrix (multivariateGaussian μX SX)))) =
    ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
      (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
      (_ : IsMomentFeasible ε μX μZ SX SZ) (_ : δ ^ 2 ≤ Φ SX),
      ENNReal.ofReal (momentMSE n N A B μX μZ SX SZ / Φ SX) := by
  refine le_antisymm
    (iSup₂_le fun μX μZ ↦ iSup₂_le fun SX SZ ↦ iSup₂_le fun hSX hSZ ↦ iSup_le fun ⟨hpair, hδ⟩ ↦ ?_)
    (iSup₂_le fun μX μZ ↦ iSup₂_le fun SX SZ ↦ iSup_le fun ⟨hSX, hSZ, hbw⟩ ↦ iSup_le fun hδ ↦ ?_)
  · rw [isFeasiblePair_multivariateGaussian_iff hε hSX hSZ] at hpair
    rw [TauCeti.Probability.covMatrix_multivariateGaussian _ hSX] at hδ ⊢
    rw [estimatorMSE_linearEstimator_eq_momentMSE hn hN A B IsGaussian.memLp_two_id
        IsGaussian.memLp_two_id, integral_id_multivariateGaussian, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hSX,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hSZ]
    exact le_iSup_of_le μX <| le_iSup_of_le μZ <| le_iSup_of_le SX <| le_iSup_of_le SZ <|
      le_iSup_of_le ⟨hSX, hSZ, hpair⟩ <| le_iSup_of_le hδ le_rfl
  · have hG : IsFeasiblePair ε (multivariateGaussian μX SX) (multivariateGaussian μZ SZ) ∧
        δ ^ 2 ≤ Φ (TauCeti.covMatrix (multivariateGaussian μX SX)) :=
      ⟨(isFeasiblePair_multivariateGaussian_iff hε hSX hSZ).mpr hbw, by
        rwa [TauCeti.Probability.covMatrix_multivariateGaussian _ hSX]⟩
    have hval : estimatorMSE n N (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)
        (linearEstimator A B) / Φ (TauCeti.covMatrix (multivariateGaussian μX SX)) =
        momentMSE n N A B μX μZ SX SZ / Φ SX := by
      rw [estimatorMSE_linearEstimator_eq_momentMSE hn hN A B IsGaussian.memLp_two_id
          IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
        integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian _ hSX,
        TauCeti.Probability.covMatrix_multivariateGaussian _ hSZ]
    rw [← hval]
    exact le_iSup_of_le μX <| le_iSup_of_le μZ <| le_iSup_of_le SX <| le_iSup_of_le SZ <|
      le_iSup_of_le hSX <| le_iSup_of_le hSZ <| le_iSup_of_le hG le_rfl

private lemma iSup_homoscedastic_gaussian_eq_moment {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (Φ : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    (⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
      (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
      (_ : (IsFeasiblePair ε (multivariateGaussian μX SX) (multivariateGaussian μZ SX) ∧
        δ ^ 2 ≤ Φ (TauCeti.covMatrix (multivariateGaussian μX SX))) ∧
        TauCeti.covMatrix (multivariateGaussian μZ SX) =
          TauCeti.covMatrix (multivariateGaussian μX SX)),
      ENNReal.ofReal (estimatorMSE n N (multivariateGaussian μX SX) (multivariateGaussian μZ SX)
        (linearEstimator A B) / Φ (TauCeti.covMatrix (multivariateGaussian μX SX)))) =
    ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
      (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
      (_ : ‖μX - μZ‖ ^ 2 ≤ ε ^ 2) (_ : δ ^ 2 ≤ Φ SX),
      ENNReal.ofReal (momentMSE n N A B μX μZ SX SX / Φ SX) := by
  refine le_antisymm
    (iSup₂_le fun μX μZ ↦ iSup_le fun SX ↦ iSup_le fun hSX ↦ iSup_le fun ⟨⟨hpair, hδ⟩, _⟩ ↦ ?_)
    (iSup₂_le fun μX μZ ↦ iSup_le fun SX ↦ iSup_le fun hSX ↦ iSup_le fun hμ ↦ iSup_le fun hδ ↦ ?_)
  · rw [isFeasiblePair_multivariateGaussian_iff hε hSX hSX,
      gaussianWassersteinSq_same_cov μX μZ hSX] at hpair
    rw [TauCeti.Probability.covMatrix_multivariateGaussian _ hSX] at hδ ⊢
    rw [estimatorMSE_linearEstimator_eq_momentMSE hn hN A B IsGaussian.memLp_two_id
        IsGaussian.memLp_two_id, integral_id_multivariateGaussian, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hSX,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hSX]
    exact le_iSup_of_le μX <| le_iSup_of_le μZ <| le_iSup_of_le SX <| le_iSup_of_le hSX <|
      le_iSup_of_le hpair <| le_iSup_of_le hδ le_rfl
  · have hG : (IsFeasiblePair ε (multivariateGaussian μX SX) (multivariateGaussian μZ SX) ∧
        δ ^ 2 ≤ Φ (TauCeti.covMatrix (multivariateGaussian μX SX))) ∧
        TauCeti.covMatrix (multivariateGaussian μZ SX) =
          TauCeti.covMatrix (multivariateGaussian μX SX) := by
      refine ⟨⟨(isFeasiblePair_multivariateGaussian_iff hε hSX hSX).mpr ?_, ?_⟩, ?_⟩
      · rwa [gaussianWassersteinSq_same_cov μX μZ hSX]
      · rwa [TauCeti.Probability.covMatrix_multivariateGaussian _ hSX]
      · simp [TauCeti.Probability.covMatrix_multivariateGaussian _ hSX]
    have hval : estimatorMSE n N (multivariateGaussian μX SX) (multivariateGaussian μZ SX)
        (linearEstimator A B) / Φ (TauCeti.covMatrix (multivariateGaussian μX SX)) =
        momentMSE n N A B μX μZ SX SX / Φ SX := by
      rw [estimatorMSE_linearEstimator_eq_momentMSE hn hN A B IsGaussian.memLp_two_id
          IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
        integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian _ hSX,
        TauCeti.Probability.covMatrix_multivariateGaussian _ hSX]
    rw [← hval]
    exact le_iSup_of_le μX <| le_iSup_of_le μZ <| le_iSup_of_le SX <| le_iSup_of_le hSX <|
      le_iSup_of_le hG le_rfl

/-- **Gaussian reduction for `worstCaseRiskFrobenius`**. -/
theorem worstCaseRiskFrobenius_eq_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskFrobenius n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
        (_ : SX.PosSemidef) (_ : SZ.PosSemidef)
        (_ : IsFeasibleFrobenius ε δ (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)),
        ENNReal.ofReal (normalizedMSEFrobenius n N A B
          (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)) :=
  iSup_risk_eq_gaussian hn hN ε δ A B frobeniusNorm

/-- **Gaussian reduction for `worstCaseRiskTrace`**. -/
theorem worstCaseRiskTrace_eq_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskTrace n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
        (_ : SX.PosSemidef) (_ : SZ.PosSemidef)
        (_ : IsFeasibleTrace ε δ (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)),
        ENNReal.ofReal (normalizedMSETrace n N A B
          (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)) :=
  iSup_risk_eq_gaussian hn hN ε δ A B Matrix.trace

/-- **Gaussian reduction for `worstCaseRiskOp`**. -/
theorem worstCaseRiskOp_eq_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskOp n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
        (_ : SX.PosSemidef) (_ : SZ.PosSemidef)
        (_ : IsFeasibleOp ε δ (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)),
        ENNReal.ofReal (normalizedMSEOp n N A B
          (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)) :=
  iSup_risk_eq_gaussian hn hN ε δ A B spectralNorm

/-- **Gaussian reduction for `homoscedasticWorstCaseRiskFrobenius`**. -/
theorem homoscedasticWorstCaseRiskFrobenius_eq_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskFrobenius n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
        (_ : IsHomoscedasticFeasibleFrobenius ε δ
          (multivariateGaussian μX SX) (multivariateGaussian μZ SX)),
        ENNReal.ofReal (normalizedMSEFrobenius n N A B
          (multivariateGaussian μX SX) (multivariateGaussian μZ SX)) :=
  iSup_homoscedastic_risk_eq_gaussian hn hN ε δ A B frobeniusNorm

/-- **Gaussian reduction for `homoscedasticWorstCaseRiskTrace`**. -/
theorem homoscedasticWorstCaseRiskTrace_eq_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskTrace n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
        (_ : IsHomoscedasticFeasibleTrace ε δ
          (multivariateGaussian μX SX) (multivariateGaussian μZ SX)),
        ENNReal.ofReal (normalizedMSETrace n N A B
          (multivariateGaussian μX SX) (multivariateGaussian μZ SX)) :=
  iSup_homoscedastic_risk_eq_gaussian hn hN ε δ A B Matrix.trace

/-- **Gaussian reduction for `homoscedasticWorstCaseRiskOp`**. -/
theorem homoscedasticWorstCaseRiskOp_eq_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskOp n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
        (_ : IsHomoscedasticFeasibleOp ε δ
          (multivariateGaussian μX SX) (multivariateGaussian μZ SX)),
        ENNReal.ofReal (normalizedMSEOp n N A B
          (multivariateGaussian μX SX) (multivariateGaussian μZ SX)) :=
  iSup_homoscedastic_risk_eq_gaussian hn hN ε δ A B spectralNorm

/-- **Gaussian reduction for `minimaxRiskFrobenius`**. -/
theorem minimaxRiskFrobenius_eq_iInf_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N) (ε δ : ℝ) :
    minimaxRiskFrobenius d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
          (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
          (_ : SX.PosSemidef) (_ : SZ.PosSemidef)
          (_ : IsFeasibleFrobenius ε δ (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)),
          ENNReal.ofReal (normalizedMSEFrobenius n N A B
            (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)) :=
  iInf_congr fun A ↦ iInf_congr fun B ↦ worstCaseRiskFrobenius_eq_iSup_gaussian hn hN ε δ A B

/-- **Gaussian reduction for `minimaxRiskTrace`**. -/
theorem minimaxRiskTrace_eq_iInf_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N) (ε δ : ℝ) :
    minimaxRiskTrace d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
          (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
          (_ : SX.PosSemidef) (_ : SZ.PosSemidef)
          (_ : IsFeasibleTrace ε δ (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)),
          ENNReal.ofReal (normalizedMSETrace n N A B
            (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)) :=
  iInf_congr fun A ↦ iInf_congr fun B ↦ worstCaseRiskTrace_eq_iSup_gaussian hn hN ε δ A B

/-- **Gaussian reduction for `minimaxRiskOp`**. -/
theorem minimaxRiskOp_eq_iInf_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N) (ε δ : ℝ) :
    minimaxRiskOp d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
          (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
          (_ : SX.PosSemidef) (_ : SZ.PosSemidef)
          (_ : IsFeasibleOp ε δ (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)),
          ENNReal.ofReal (normalizedMSEOp n N A B
            (multivariateGaussian μX SX) (multivariateGaussian μZ SZ)) :=
  iInf_congr fun A ↦ iInf_congr fun B ↦ worstCaseRiskOp_eq_iSup_gaussian hn hN ε δ A B

/-- **Gaussian reduction for `homoscedasticMinimaxRiskFrobenius`**. -/
theorem homoscedasticMinimaxRiskFrobenius_eq_iInf_iSup_gaussian {d n N : ℕ} (hn : 0 < n)
    (hN : 0 < N) (ε δ : ℝ) :
    homoscedasticMinimaxRiskFrobenius d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
          (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
          (_ : IsHomoscedasticFeasibleFrobenius ε δ
            (multivariateGaussian μX SX) (multivariateGaussian μZ SX)),
          ENNReal.ofReal (normalizedMSEFrobenius n N A B
            (multivariateGaussian μX SX) (multivariateGaussian μZ SX)) :=
  iInf_congr fun A ↦ iInf_congr fun B ↦
    homoscedasticWorstCaseRiskFrobenius_eq_iSup_gaussian hn hN ε δ A B

/-- **Gaussian reduction for `homoscedasticMinimaxRiskTrace`**. -/
theorem homoscedasticMinimaxRiskTrace_eq_iInf_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) :
    homoscedasticMinimaxRiskTrace d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
          (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
          (_ : IsHomoscedasticFeasibleTrace ε δ
            (multivariateGaussian μX SX) (multivariateGaussian μZ SX)),
          ENNReal.ofReal (normalizedMSETrace n N A B
            (multivariateGaussian μX SX) (multivariateGaussian μZ SX)) :=
  iInf_congr fun A ↦ iInf_congr fun B ↦
    homoscedasticWorstCaseRiskTrace_eq_iSup_gaussian hn hN ε δ A B

/-- **Gaussian reduction for `homoscedasticMinimaxRiskOp`**. -/
theorem homoscedasticMinimaxRiskOp_eq_iInf_iSup_gaussian {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ε δ : ℝ) :
    homoscedasticMinimaxRiskOp d n N ε δ =
      ⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
        ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
          (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
          (_ : IsHomoscedasticFeasibleOp ε δ
            (multivariateGaussian μX SX) (multivariateGaussian μZ SX)),
          ENNReal.ofReal (normalizedMSEOp n N A B
            (multivariateGaussian μX SX) (multivariateGaussian μZ SX)) :=
  iInf_congr fun A ↦ iInf_congr fun B ↦
    homoscedasticWorstCaseRiskOp_eq_iSup_gaussian hn hN ε δ A B

/-- **Moment-tuple reduction for `worstCaseRiskFrobenius`**. -/
theorem worstCaseRiskFrobenius_eq_iSup_moment {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskFrobenius n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
        (_ : IsMomentFeasible ε μX μZ SX SZ) (_ : δ ^ 2 ≤ frobeniusNorm SX),
        ENNReal.ofReal (momentMSE n N A B μX μZ SX SZ / frobeniusNorm SX) :=
  (worstCaseRiskFrobenius_eq_iSup_gaussian hn hN ε δ A B).trans
    (iSup_gaussian_eq_moment hn hN hε δ A B frobeniusNorm)

/-- **Moment-tuple reduction for `worstCaseRiskTrace`**. -/
theorem worstCaseRiskTrace_eq_iSup_moment {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskTrace n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
        (_ : IsMomentFeasible ε μX μZ SX SZ) (_ : δ ^ 2 ≤ SX.trace),
        ENNReal.ofReal (momentMSE n N A B μX μZ SX SZ / SX.trace) :=
  (worstCaseRiskTrace_eq_iSup_gaussian hn hN ε δ A B).trans
    (iSup_gaussian_eq_moment hn hN hε δ A B Matrix.trace)

/-- **Moment-tuple reduction for `worstCaseRiskOp`**. -/
theorem worstCaseRiskOp_eq_iSup_moment {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    worstCaseRiskOp n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
        (_ : IsMomentFeasible ε μX μZ SX SZ) (_ : δ ^ 2 ≤ spectralNorm SX),
        ENNReal.ofReal (momentMSE n N A B μX μZ SX SZ / spectralNorm SX) :=
  (worstCaseRiskOp_eq_iSup_gaussian hn hN ε δ A B).trans
    (iSup_gaussian_eq_moment hn hN hε δ A B spectralNorm)

/-- **Moment-tuple reduction for `homoscedasticWorstCaseRiskFrobenius`** (`S_Z = S_X`). -/
theorem homoscedasticWorstCaseRiskFrobenius_eq_iSup_moment {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskFrobenius n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
        (_ : ‖μX - μZ‖ ^ 2 ≤ ε ^ 2) (_ : δ ^ 2 ≤ frobeniusNorm SX),
        ENNReal.ofReal (momentMSE n N A B μX μZ SX SX / frobeniusNorm SX) :=
  (homoscedasticWorstCaseRiskFrobenius_eq_iSup_gaussian hn hN ε δ A B).trans
    (iSup_homoscedastic_gaussian_eq_moment hn hN hε δ A B frobeniusNorm)

/-- **Moment-tuple reduction for `homoscedasticWorstCaseRiskTrace`**. -/
theorem homoscedasticWorstCaseRiskTrace_eq_iSup_moment {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskTrace n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
        (_ : ‖μX - μZ‖ ^ 2 ≤ ε ^ 2) (_ : δ ^ 2 ≤ SX.trace),
        ENNReal.ofReal (momentMSE n N A B μX μZ SX SX / SX.trace) :=
  (homoscedasticWorstCaseRiskTrace_eq_iSup_gaussian hn hN ε δ A B).trans
    (iSup_homoscedastic_gaussian_eq_moment hn hN hε δ A B Matrix.trace)

/-- **Moment-tuple reduction for `homoscedasticWorstCaseRiskOp`**. -/
theorem homoscedasticWorstCaseRiskOp_eq_iSup_moment {d n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    homoscedasticWorstCaseRiskOp n N ε δ A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (_ : SX.PosSemidef)
        (_ : ‖μX - μZ‖ ^ 2 ≤ ε ^ 2) (_ : δ ^ 2 ≤ spectralNorm SX),
        ENNReal.ofReal (momentMSE n N A B μX μZ SX SX / spectralNorm SX) :=
  (homoscedasticWorstCaseRiskOp_eq_iSup_gaussian hn hN ε δ A B).trans
    (iSup_homoscedastic_gaussian_eq_moment hn hN hε δ A B spectralNorm)

end Papers.arxiv_2501_18095

end

end
