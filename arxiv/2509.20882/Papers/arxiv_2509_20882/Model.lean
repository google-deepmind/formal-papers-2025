module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaze Tang, Tianren Peng, Shao-lun Huang,
   "On Theoretical Interpretations of Concept-Based In-Context Learning", arXiv:2509.20882 (v2),
   https://arxiv.org/abs/2509.20882v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.Optimization.Control.DiscreteH2.PinvSpectral
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CB-ICL Model Formulation

This module formalizes Section 3 and the core matrix and vector constructions
of Section 4 of *On Theoretical Interpretations of Concept-Based In-Context
Learning* (`arXiv:2509.20882v2`) by Huaze Tang, Tianren Peng, and Shao-lun Huang:

1. **Probabilistic prompt model**:
   the canonical query input marginal `ProbabilityTheory.IsProbDist`, label conditional
   distribution `IsCondProbDist` backed by `ProbabilityTheory.IsStochasticMatrix`, conditionally
   independent demonstration label law `demoLabelProb` backed by `ProbabilityTheory.prodTypeDist`,
   full conditional joint distribution `promptJointProb`, and conditional expectations
   `condExpectScalar`, `condExpectVec`, and `condExpectMat`.
2. **Semantic embeddings and ground-truth concept projection**:
   coordinate normalization `IsNormalizedCoord`, bias-coordinate padding `HasBiasPadding`,
   ground-truth concept decomposition `HasConceptDecomposition`,
   residual orthogonality `IsOrthogonalResidual`, and completeness `IsCompleteModel`.
3. **Prompt concept extractor, label predictor, and mean-squared excessive risk**:
   embedding matrices `embMat`, `gramF`, `demoEmbMat`, `empGramF`, empirical mean embedding
   `empMeanF`, Moore–Penrose concept estimator `hatAlpha`,
   demonstration sufficiency `IsSufficientDemos`, estimated label distribution `hatPY`,
   mean-squared risk `mseRisk`, conditional excessive risk `excessiveRisk`, and query-averaged
   excessive risk `expectedExcessiveRisk`.
4. **Covariance, null-space projection, and residual operators**:
   single-input and block-diagonal label covariance matrices `covA` and `blockCovA`, empirical
   second-moment matrix `secondMomentF`, padded probability
   vectors `paddedProbVec`, decomposed second-moment matrix `tildeBlockA`, null-space projector
   `nullProjF` backed by `Matrix.pinvNullProj`, residual vectors `resVec` and `demoResVec`, and
   expected query Gram matrix `expectedGramF`.

## Main declarations

* `Papers.arxiv_2509_20882.IsCondProbDist`, `Papers.arxiv_2509_20882.isCondProbDist_iff`,
  `Papers.arxiv_2509_20882.IsCondProbDist.nonneg`,
  `Papers.arxiv_2509_20882.IsCondProbDist.sum_eq_one`,
  `Papers.arxiv_2509_20882.IsCondProbDist.isProbDist`,
  `Papers.arxiv_2509_20882.demoLabelProb`,
  `Papers.arxiv_2509_20882.demoLabelProb_eq_prodTypeDist`,
  `Papers.arxiv_2509_20882.IsCondProbDist.isProbDist_demoLabelProb`,
  `Papers.arxiv_2509_20882.promptJointProb`,
  `Papers.arxiv_2509_20882.condExpectScalar`, `Papers.arxiv_2509_20882.condExpectVec`,
  `Papers.arxiv_2509_20882.condExpectMat`.
* `Papers.arxiv_2509_20882.IsNormalizedCoord`, `Papers.arxiv_2509_20882.HasBiasPadding`,
  `Papers.arxiv_2509_20882.HasConceptDecomposition`,
  `Papers.arxiv_2509_20882.IsOrthogonalResidual`, `Papers.arxiv_2509_20882.IsCompleteModel`.
* `Papers.arxiv_2509_20882.embMat`, `Papers.arxiv_2509_20882.gramF`,
  `Papers.arxiv_2509_20882.demoEmbMat`, `Papers.arxiv_2509_20882.empGramF`,
  `Papers.arxiv_2509_20882.empMeanF`, `Papers.arxiv_2509_20882.hatAlpha`,
  `Papers.arxiv_2509_20882.IsSufficientDemos`, `Papers.arxiv_2509_20882.hatPY`,
  `Papers.arxiv_2509_20882.mseRisk`, `Papers.arxiv_2509_20882.excessiveRisk`,
  `Papers.arxiv_2509_20882.expectedExcessiveRisk`.
* `Papers.arxiv_2509_20882.covA`, `Papers.arxiv_2509_20882.blockCovA`,
  `Papers.arxiv_2509_20882.nullProjF`, `Papers.arxiv_2509_20882.nullProjF_eq_pinvNullProj`,
  `Papers.arxiv_2509_20882.resVec`, `Papers.arxiv_2509_20882.demoResVec`,
  `Papers.arxiv_2509_20882.expectedGramF`, `Papers.arxiv_2509_20882.posSemidef_expectedGramF`,
  `Papers.arxiv_2509_20882.isHermitian_expectedGramF`,
  `Papers.arxiv_2509_20882.secondMomentF`, `Papers.arxiv_2509_20882.paddedProbVec`,
  `Papers.arxiv_2509_20882.tildeBlockA`.

## Source correspondence

* Section 3 (`\label{CB-ICL}`, `main.tex`, lines 103–158):
  - Conditional independence model (lines 108–111): `ProbabilityTheory.IsProbDist`,
    `IsCondProbDist`, `demoLabelProb`, `promptJointProb`, `sum_demoLabelProb_eq_one`,
    `sum_promptJointProb_eq_one`.
  - Semantic embedding normalization and Equation (1) (`\label{equ:model}`, lines 113–125):
    `IsNormalizedCoord`, `HasBiasPadding`, `HasConceptDecomposition`, `IsOrthogonalResidual`,
    `IsCompleteModel`.
  - Prompt concept extractor Equation (2) (`\label{equ:def_alpha}`, lines 127–143):
    `embMat`, `gramF`, `demoEmbMat`, `empGramF`, `empMeanF`, `hatAlpha`, `IsSufficientDemos`,
    `hatPY`.
  - Mean-squared excessive risk Equation (3) (`\label{equ:excessive_risk}`, lines 145–156):
    `mseRisk`, `excessiveRisk`, `expectedExcessiveRisk`.
* Section 4 (`\label{thoery}`, lines 164–191, 240, 252–271) and Appendix A.2 (lines 596, 614–624):
  `covA`, `blockCovA`, `nullProjF`, `resVec`, `demoResVec`,
  `expectedGramF`, `secondMomentF`, `paddedProbVec`, `tildeBlockA`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Probabilistic prompt model and conditional expectations -/

section ProbabilityModel

variable {X : Type*} {M K n : ℕ}

/-- A kernel `P_Y : X → Fin M → ℝ` is a conditional probability distribution of labels given
inputs when `(P_Y : Matrix X (Fin M) ℝ)` is row-stochastic (`IsStochasticMatrix`), i.e.,
`0 ≤ P_Y x y` for all `x, y` and `∑ y, P_Y x y = 1` for every `x`. -/
def IsCondProbDist (P_Y : X → Fin M → ℝ) : Prop :=
  ProbabilityTheory.IsStochasticMatrix (P_Y : Matrix X (Fin M) ℝ)

/-- Definitional unfolding of `IsCondProbDist` as row-stochasticity. -/
theorem isCondProbDist_def (P_Y : X → Fin M → ℝ) :
    IsCondProbDist P_Y ↔
      ProbabilityTheory.IsStochasticMatrix (P_Y : Matrix X (Fin M) ℝ) := Iff.rfl

/-- Characterization of `IsCondProbDist` by pointwise non-negativity and unit row sums. -/
theorem isCondProbDist_iff (P_Y : X → Fin M → ℝ) :
    IsCondProbDist P_Y ↔ (∀ x y, 0 ≤ P_Y x y) ∧ ∀ x, ∑ y : Fin M, P_Y x y = 1 :=
  ProbabilityTheory.isStochasticMatrix_iff (P_Y : Matrix X (Fin M) ℝ)

/-- Each conditional probability `P_Y x y` is non-negative under `IsCondProbDist P_Y`. -/
theorem IsCondProbDist.nonneg {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (x : X) (y : Fin M) :
    0 ≤ P_Y x y :=
  ProbabilityTheory.IsStochasticMatrix.nonneg hP x y

/-- The conditional probabilities over `Fin M` sum to `1` for every `x`. -/
theorem IsCondProbDist.sum_eq_one {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y) (x : X) :
    ∑ y : Fin M, P_Y x y = 1 :=
  ProbabilityTheory.IsStochasticMatrix.row_sum hP x

/-- Each slice `P_Y x` of a conditional probability distribution satisfies `IsProbDist`. -/
theorem IsCondProbDist.isProbDist {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y) (x : X) :
    IsProbDist (P_Y x) :=
  ⟨hP.nonneg x, hP.sum_eq_one x⟩

/-- Each conditional probability `P_Y x y` is at most `1` under `IsCondProbDist P_Y`. -/
theorem IsCondProbDist.le_one {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (x : X) (y : Fin M) :
    P_Y x y ≤ 1 :=
  (hP.isProbDist x).le_one y

/-- Conditional probability `P_{Y^n|X^n}(y^n \mid x^n) = \prod_{i=1}^n P_{Y|X}(y_i \mid x_i)` of a
demonstration label tuple `ySeq` given demonstration inputs `xSeq`, defined via
`ProbabilityTheory.prodTypeDist`. -/
def demoLabelProb (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M) : ℝ :=
  ProbabilityTheory.prodTypeDist (fun i ↦ P_Y (xSeq i)) ySeq

/-- Definitional unfolding of `demoLabelProb`. -/
theorem demoLabelProb_def (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M) :
    demoLabelProb P_Y xSeq ySeq = ∏ i : Fin n, P_Y (xSeq i) (ySeq i) := rfl

/-- Identification of `demoLabelProb P_Y xSeq` with `ProbabilityTheory.prodTypeDist`. -/
theorem demoLabelProb_eq_prodTypeDist (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) :
    demoLabelProb P_Y xSeq = ProbabilityTheory.prodTypeDist (fun i ↦ P_Y (xSeq i)) := rfl

/-- Full conditional joint probability
`P(x_Q, y_Q, y^n \mid x^n) = P_X(x_Q) P_{Y|X}(y_Q \mid x_Q) \prod_{i=1}^n P_{Y|X}(y_i \mid x_i)`. -/
def promptJointProb (P_X : X → ℝ) (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (x_Q : X) (y_Q : Fin M) (ySeq : Fin n → Fin M) : ℝ :=
  P_X x_Q * P_Y x_Q y_Q * demoLabelProb P_Y xSeq ySeq

/-- Definitional unfolding of `promptJointProb`. -/
theorem promptJointProb_def (P_X : X → ℝ) (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (x_Q : X) (y_Q : Fin M) (ySeq : Fin n → Fin M) :
    promptJointProb P_X P_Y xSeq x_Q y_Q ySeq =
      P_X x_Q * P_Y x_Q y_Q * demoLabelProb P_Y xSeq ySeq := rfl

/-- Under `IsCondProbDist P_Y`, every demonstration label probability `demoLabelProb P_Y xSeq ySeq`
is non-negative. -/
theorem IsCondProbDist.demoLabelProb_nonneg {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (xSeq : Fin n → X) (ySeq : Fin n → Fin M) :
    0 ≤ demoLabelProb P_Y xSeq ySeq :=
  ProbabilityTheory.prodTypeDist_nonneg (fun i ↦ hP.nonneg (xSeq i)) ySeq

/-- The conditional distribution `demoLabelProb P_Y xSeq` sums to `1` over all `ySeq`. -/
@[simp]
theorem IsCondProbDist.sum_demoLabelProb_eq_one {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (xSeq : Fin n → X) :
    ∑ ySeq : Fin n → Fin M, demoLabelProb P_Y xSeq ySeq = 1 :=
  ProbabilityTheory.sum_prodTypeDist (fun i ↦ hP.isProbDist (xSeq i))

/-- Under `IsCondProbDist P_Y`, `demoLabelProb P_Y xSeq` is a valid probability distribution on
`Fin n → Fin M`. -/
theorem IsCondProbDist.isProbDist_demoLabelProb {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (xSeq : Fin n → X) :
    IsProbDist (demoLabelProb P_Y xSeq) :=
  ProbabilityTheory.isProbDist_prodTypeDist (fun i ↦ hP.isProbDist (xSeq i))

/-- The full joint conditional law `promptJointProb P_X P_Y xSeq` sums to `1` over all
`(x_Q, y_Q, ySeq)`. -/
theorem sum_promptJointProb_eq_one [Fintype X] {P_X : X → ℝ} {P_Y : X → Fin M → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsCondProbDist P_Y) (xSeq : Fin n → X) :
    ∑ x_Q : X, ∑ y_Q : Fin M, ∑ ySeq : Fin n → Fin M,
      promptJointProb P_X P_Y xSeq x_Q y_Q ySeq = 1 := by
  simp_rw [promptJointProb_def, ← Finset.mul_sum, hPY.sum_demoLabelProb_eq_one, mul_one,
    ← Finset.mul_sum, hPY.sum_eq_one, mul_one, hPX.sum_eq_one]

/-- Conditional expectation `\mathbb{E}_{P_{Y^n|X^n}}[g(Y^n) \mid X^n = x^n]` of a real-valued
observable `g`. -/
def condExpectScalar (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (g : (Fin n → Fin M) → ℝ) : ℝ :=
  ∑ ySeq : Fin n → Fin M, demoLabelProb P_Y xSeq ySeq * g ySeq

/-- Definitional unfolding of `condExpectScalar`. -/
theorem condExpectScalar_def (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (g : (Fin n → Fin M) → ℝ) :
    condExpectScalar P_Y xSeq g =
      ∑ ySeq : Fin n → Fin M, demoLabelProb P_Y xSeq ySeq * g ySeq := rfl

/-- Conditional expectation `\mathbb{E}_{P_{Y^n|X^n}}[g(Y^n) \mid X^n = x^n]` of a vector-valued
observable `g : (Fin n → Fin M) → Fin K → ℝ`. -/
def condExpectVec (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (g : (Fin n → Fin M) → Fin K → ℝ) : Fin K → ℝ :=
  ∑ ySeq : Fin n → Fin M, demoLabelProb P_Y xSeq ySeq • g ySeq

/-- Definitional unfolding of `condExpectVec`. -/
theorem condExpectVec_def (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (g : (Fin n → Fin M) → Fin K → ℝ) :
    condExpectVec P_Y xSeq g =
      ∑ ySeq : Fin n → Fin M, demoLabelProb P_Y xSeq ySeq • g ySeq := rfl

/-- Coordinate evaluation of `condExpectVec`. -/
@[simp]
theorem condExpectVec_apply (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (g : (Fin n → Fin M) → Fin K → ℝ) (k : Fin K) :
    condExpectVec P_Y xSeq g k = condExpectScalar P_Y xSeq (fun ySeq ↦ g ySeq k) := by
  simp [condExpectVec_def, condExpectScalar_def]

/-- Conditional expectation `\mathbb{E}_{P_{Y^n|X^n}}[G(Y^n) \mid X^n = x^n]` of a matrix-valued
observable `G : (Fin n → Fin M) → Matrix (Fin K) (Fin K) ℝ`. -/
def condExpectMat (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (G : (Fin n → Fin M) → Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  ∑ ySeq : Fin n → Fin M, demoLabelProb P_Y xSeq ySeq • G ySeq

/-- Definitional unfolding of `condExpectMat`. -/
theorem condExpectMat_def (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (G : (Fin n → Fin M) → Matrix (Fin K) (Fin K) ℝ) :
    condExpectMat P_Y xSeq G =
      ∑ ySeq : Fin n → Fin M, demoLabelProb P_Y xSeq ySeq • G ySeq := rfl

/-- Left multiplication by a deterministic matrix commutes with `condExpectVec`. -/
theorem mulVec_condExpectVec (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (B : Matrix (Fin K) (Fin K) ℝ) (g : (Fin n → Fin M) → Fin K → ℝ) :
    B *ᵥ condExpectVec P_Y xSeq g = condExpectVec P_Y xSeq (fun ySeq ↦ B *ᵥ g ySeq) := by
  ext k
  simp only [mulVec, dotProduct, condExpectVec_apply, condExpectScalar_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ySeq _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Single-index marginalization under `demoLabelProb`: for any index `i : Fin n` and function
`h : Fin M → ℝ`, `\mathbb{E}[h(Y_i) \mid X^n = x^n] = \sum_y P_{Y|X}(y \mid x_i) h(y)`. -/
theorem IsCondProbDist.condExpectScalar_coord {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (xSeq : Fin n → X) (i : Fin n) (h : Fin M → ℝ) :
    condExpectScalar P_Y xSeq (fun ySeq ↦ h (ySeq i)) =
      ∑ y : Fin M, P_Y (xSeq i) y * h y := by
  rw [condExpectScalar_def, demoLabelProb_eq_prodTypeDist,
    ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := fun _ : Fin n ↦ Fin M) i]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [ProbabilityTheory.extendProfile_self,
    ProbabilityTheory.prodTypeDist_extendProfile, mul_assoc, ← Finset.mul_sum,
    ← Finset.sum_mul, ProbabilityTheory.sum_otherTypeDist (fun j ↦ hP.isProbDist (xSeq j)) i,
    one_mul]

/-- Two-index marginalization under `demoLabelProb` for distinct indices `i ≠ j`. -/
theorem IsCondProbDist.condExpectScalar_pair_ne {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (xSeq : Fin n → X) {i j : Fin n} (hij : i ≠ j) (h₁ h₂ : Fin M → ℝ) :
    condExpectScalar P_Y xSeq (fun ySeq ↦ h₁ (ySeq i) * h₂ (ySeq j)) =
      (∑ y : Fin M, P_Y (xSeq i) y * h₁ y) * (∑ y : Fin M, P_Y (xSeq j) y * h₂ y) := by
  classical
  let φ : Fin n → Fin M → ℝ := fun r y ↦
    if r = i then P_Y (xSeq i) y * h₁ y
    else if r = j then P_Y (xSeq j) y * h₂ y
    else P_Y (xSeq r) y
  have hprod : ∀ ySeq : Fin n → Fin M,
      demoLabelProb P_Y xSeq ySeq * (h₁ (ySeq i) * h₂ (ySeq j)) =
        ∏ r : Fin n, φ r (ySeq r) := by
    intro ySeq
    rw [demoLabelProb_def]
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.prod_erase_mul _ _ hi, ← Finset.prod_erase_mul _ _ hj,
      ← Finset.prod_erase_mul (a := i) _ _ hi, ← Finset.prod_erase_mul (a := j) _ _ hj]
    have heq : ∏ r ∈ (Finset.univ.erase i).erase j, P_Y (xSeq r) (ySeq r) =
        ∏ r ∈ (Finset.univ.erase i).erase j, φ r (ySeq r) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [φ, hri, hrj]
    rw [heq]
    simp only [φ, ↓reduceIte, hij.symm]
    ring
  rw [condExpectScalar_def]
  simp_rw [hprod, ← Fintype.prod_sum]
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.prod_erase_mul _ _ hi, ← Finset.prod_erase_mul _ _ hj]
  have herase : ∏ r ∈ (Finset.univ.erase i).erase j, ∑ y : Fin M, φ r y = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [φ, hri, hrj, hP.sum_eq_one (xSeq r)]
  rw [herase, one_mul]
  simp only [φ, ↓reduceIte, hij.symm]
  ring

end ProbabilityModel

/-! ### 2. Semantic embeddings and ground-truth concept decomposition -/

section SemanticEmbeddings

variable {X : Type*} {M K : ℕ}

/-- Coordinate normalization condition:
`\sum_y f_k(x, y) = 0` and `\sum_y f_k(x, y)^2 = 1` for every `x`
(used on the `K - 1` non-bias coordinates `0 ≤ k < K - 1` in 0-based indexing). -/
def IsNormalizedCoord (f : X → Fin M → Fin K → ℝ) (k : Fin K) : Prop :=
  (∀ x, ∑ y : Fin M, f x y k = 0) ∧ ∀ x, ∑ y : Fin M, (f x y k) ^ 2 = 1

/-- Definitional unfolding of `IsNormalizedCoord`. -/
theorem isNormalizedCoord_def (f : X → Fin M → Fin K → ℝ) (k : Fin K) :
    IsNormalizedCoord f k ↔
      (∀ x, ∑ y : Fin M, f x y k = 0) ∧ ∀ x, ∑ y : Fin M, (f x y k) ^ 2 = 1 := Iff.rfl

/-- Bias-padding condition: `f_k₀(x, y) = 1 / \sqrt{M}` for every `x, y`. -/
def HasBiasPadding (f : X → Fin M → Fin K → ℝ) (k₀ : Fin K) : Prop :=
  ∀ x y, f x y k₀ = 1 / Real.sqrt (M : ℝ)

/-- Definitional unfolding of `HasBiasPadding`. -/
theorem hasBiasPadding_def (f : X → Fin M → Fin K → ℝ) (k₀ : Fin K) :
    HasBiasPadding f k₀ ↔ ∀ x y, f x y k₀ = 1 / Real.sqrt (M : ℝ) := Iff.rfl

/-- Ground-truth concept projection model:
`P_{Y|X}(y \mid x) = \underline{\alpha}^\top f(x, y) + R(x, y)` for all `x, y`. -/
def HasConceptDecomposition (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (alpha : Fin K → ℝ) (R : X → Fin M → ℝ) : Prop :=
  ∀ x y, P_Y x y = alpha ⬝ᵥ f x y + R x y

/-- Definitional unfolding of `HasConceptDecomposition`. -/
theorem hasConceptDecomposition_def (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (alpha : Fin K → ℝ) (R : X → Fin M → ℝ) :
    HasConceptDecomposition P_Y f alpha R ↔ ∀ x y, P_Y x y = alpha ⬝ᵥ f x y + R x y := Iff.rfl

/-- Residual orthogonality condition:
`\sum_{x, y} P_X(x) f_k(x, y) R(x, y) = 0` for all `k`. -/
def IsOrthogonalResidual [Fintype X] (P_X : X → ℝ) (f : X → Fin M → Fin K → ℝ)
    (R : X → Fin M → ℝ) : Prop :=
  ∀ k : Fin K, ∑ x : X, ∑ y : Fin M, P_X x * f x y k * R x y = 0

/-- Definitional unfolding of `IsOrthogonalResidual`. -/
theorem isOrthogonalResidual_def [Fintype X] (P_X : X → ℝ) (f : X → Fin M → Fin K → ℝ)
    (R : X → Fin M → ℝ) :
    IsOrthogonalResidual P_X f R ↔
      ∀ k : Fin K, ∑ x : X, ∑ y : Fin M, P_X x * f x y k * R x y = 0 := Iff.rfl

/-- Completeness of the concept embedding model:
`R(x, y) = 0` for all `x, y`, so `P_{Y|X}(y \mid x) = \underline{\alpha}^\top f(x, y)`. -/
def IsCompleteModel (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (alpha : Fin K → ℝ) : Prop :=
  ∀ x y, P_Y x y = alpha ⬝ᵥ f x y

/-- Definitional unfolding of `IsCompleteModel`. -/
theorem isCompleteModel_def (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (alpha : Fin K → ℝ) :
    IsCompleteModel P_Y f alpha ↔ ∀ x y, P_Y x y = alpha ⬝ᵥ f x y := Iff.rfl

/-- A complete model satisfies `HasConceptDecomposition` with zero residual `R = 0`. -/
theorem IsCompleteModel.hasConceptDecomposition_zero {P_Y : X → Fin M → ℝ}
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} (h : IsCompleteModel P_Y f alpha) :
    HasConceptDecomposition P_Y f alpha (fun _ _ ↦ 0) := by
  intro x y
  simp [h x y]

end SemanticEmbeddings

/-! ### 3. Embedding matrices, prompt concept extractor, and excessive risk -/

section ExtractorAndRisk

variable {X : Type*} {M K n : ℕ}

/-- Single-input embedding matrix `f(x) = [f(x, 1), \dots, f(x, M)] \in \mathbb{R}^{K \times M}`. -/
def embMat (f : X → Fin M → Fin K → ℝ) (x : X) : Matrix (Fin K) (Fin M) ℝ :=
  Matrix.of fun k y ↦ f x y k

/-- Definitional unfolding of `embMat`. -/
theorem embMat_def (f : X → Fin M → Fin K → ℝ) (x : X) :
    embMat f x = Matrix.of fun k y ↦ f x y k := rfl

/-- Entry evaluation of `embMat`. -/
@[simp]
theorem embMat_apply (f : X → Fin M → Fin K → ℝ) (x : X) (k : Fin K) (y : Fin M) :
    embMat f x k y = f x y k := rfl

/-- Single-input Gram matrix `\mathbf{F}(x) = f(x) f(x)^\top \in \mathbb{R}^{K \times K}`. -/
def gramF (f : X → Fin M → Fin K → ℝ) (x : X) : Matrix (Fin K) (Fin K) ℝ :=
  embMat f x * (embMat f x)ᵀ

/-- Definitional unfolding of `gramF`. -/
theorem gramF_def (f : X → Fin M → Fin K → ℝ) (x : X) :
    gramF f x = embMat f x * (embMat f x)ᵀ := rfl

/-- Sum-of-outer-products representation of `gramF f x`. -/
theorem gramF_eq_sum_vecMulVec (f : X → Fin M → Fin K → ℝ) (x : X) :
    gramF f x = ∑ y : Fin M, Matrix.vecMulVec (f x y) (f x y) := by
  ext k₁ k₂
  simp [gramF_def, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `gramF f x` is positive semidefinite for every `x`. -/
theorem posSemidef_gramF (f : X → Fin M → Fin K → ℝ) (x : X) :
    (gramF f x).PosSemidef := by
  rw [gramF_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (embMat f x)

/-- `gramF f x` is Hermitian (symmetric) for every `x`. -/
theorem isHermitian_gramF (f : X → Fin M → Fin K → ℝ) (x : X) :
    (gramF f x).IsHermitian :=
  (posSemidef_gramF f x).isHermitian

/-- Concatenated demonstration embedding matrix
`f(x^n) = [f(x_1), \dots, f(x_n)] \in \mathbb{R}^{K \times nM}`. -/
def demoEmbMat (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    Matrix (Fin K) (Fin n × Fin M) ℝ :=
  Matrix.of fun k p ↦ f (xSeq p.1) p.2 k

/-- Definitional unfolding of `demoEmbMat`. -/
theorem demoEmbMat_def (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    demoEmbMat f xSeq = Matrix.of fun k p ↦ f (xSeq p.1) p.2 k := rfl

/-- Entry evaluation of `demoEmbMat`. -/
@[simp]
theorem demoEmbMat_apply (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (k : Fin K) (p : Fin n × Fin M) :
    demoEmbMat f xSeq k p = f (xSeq p.1) p.2 k := rfl

/-- Product `demoEmbMat f xSeq * (demoEmbMat f xSeq)ᵀ` equals the sum of `gramF f (xSeq i)`. -/
theorem demoEmbMat_mul_transpose (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    demoEmbMat f xSeq * (demoEmbMat f xSeq)ᵀ = ∑ i : Fin n, gramF f (xSeq i) := by
  ext k₁ k₂
  simp [Matrix.mul_apply, Matrix.sum_apply, gramF_def, Fintype.sum_prod_type]

/-- Empirical demonstration Gram matrix
`\mathbf{F}_n(x^n) = \frac{1}{n} f(x^n) f^\top(x^n)`. -/
noncomputable def empGramF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    Matrix (Fin K) (Fin K) ℝ :=
  ((n : ℝ)⁻¹) • (demoEmbMat f xSeq * (demoEmbMat f xSeq)ᵀ)

/-- Definitional unfolding of `empGramF`. -/
theorem empGramF_def (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    empGramF f xSeq = ((n : ℝ)⁻¹) • (demoEmbMat f xSeq * (demoEmbMat f xSeq)ᵀ) := rfl

/-- `empGramF f xSeq` as the empirical average of `gramF f (xSeq i)`. -/
theorem empGramF_eq_sum_gramF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    empGramF f xSeq = ((n : ℝ)⁻¹) • ∑ i : Fin n, gramF f (xSeq i) := by
  rw [empGramF_def, demoEmbMat_mul_transpose]

/-- `empGramF f xSeq` is positive semidefinite for every `xSeq`. -/
theorem posSemidef_empGramF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    (empGramF f xSeq).PosSemidef := by
  rw [empGramF_def]
  have hpsd : (demoEmbMat f xSeq * (demoEmbMat f xSeq)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (demoEmbMat f xSeq)
  exact hpsd.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- `empGramF f xSeq` is Hermitian (symmetric) for every `xSeq`. -/
theorem isHermitian_empGramF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    (empGramF f xSeq).IsHermitian :=
  (posSemidef_empGramF f xSeq).isHermitian

/-- The Moore–Penrose pseudoinverse `(empGramF f xSeq).pinv` is positive semidefinite. -/
theorem posSemidef_pinv_empGramF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    ((empGramF f xSeq).pinv).PosSemidef := by
  rw [← (isHermitian_empGramF f xSeq).drazinInverse_eq_pinv]
  exact (posSemidef_empGramF f xSeq).posSemidef_drazinInverse

/-- The Moore–Penrose pseudoinverse `(empGramF f xSeq).pinv` is Hermitian (symmetric). -/
theorem isHermitian_pinv_empGramF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    ((empGramF f xSeq).pinv).IsHermitian :=
  (posSemidef_pinv_empGramF f xSeq).isHermitian

/-- Empirical mean embedding `\bar{f}_n(x^n, y^n) = \frac{1}{n} \sum_{i=1}^n f(x_i, y_i)`. -/
noncomputable def empMeanF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) : Fin K → ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, f (xSeq i) (ySeq i)

/-- Definitional unfolding of `empMeanF`. -/
theorem empMeanF_def (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) :
    empMeanF f xSeq ySeq = ((n : ℝ)⁻¹) • ∑ i : Fin n, f (xSeq i) (ySeq i) := rfl

/-- Prompt concept extractor
`\underline{\hat{\alpha}}(x^n, y^n) = \mathbf{F}_n^\dagger(x^n) \bar{f}_n(x^n, y^n)`. -/
noncomputable def hatAlpha (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) : Fin K → ℝ :=
  (empGramF f xSeq).pinv *ᵥ empMeanF f xSeq ySeq

/-- Definitional unfolding of `hatAlpha`. -/
theorem hatAlpha_def (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) :
    hatAlpha f xSeq ySeq = (empGramF f xSeq).pinv *ᵥ empMeanF f xSeq ySeq := rfl

/-- Prompt demonstrations `xSeq` are sufficient if `\mathbf{F}_n(x^n)` is invertible. -/
def IsSufficientDemos (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) : Prop :=
  IsUnit (empGramF f xSeq)

/-- Definitional unfolding of `IsSufficientDemos`. -/
theorem isSufficientDemos_def (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    IsSufficientDemos f xSeq ↔ IsUnit (empGramF f xSeq) := Iff.rfl

/-- For sufficient demonstrations, `(empGramF f xSeq).pinv = (empGramF f xSeq)⁻¹`. -/
theorem IsSufficientDemos.pinv_empGramF_eq_inv {f : X → Fin M → Fin K → ℝ} {xSeq : Fin n → X}
    (hSuf : IsSufficientDemos f xSeq) :
    (empGramF f xSeq).pinv = (empGramF f xSeq)⁻¹ :=
  IsUnit.pinv_eq_inv hSuf

/-- Estimated posterior label distribution
`\hat{P}_{Y|X}(y \mid x_Q) = \underline{\hat{\alpha}}^\top(x^n, y^n) f(x_Q, y)`. -/
noncomputable def hatPY (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) (x_Q : X) (y : Fin M) : ℝ :=
  hatAlpha f xSeq ySeq ⬝ᵥ f x_Q y

/-- Definitional unfolding of `hatPY`. -/
theorem hatPY_def (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) (x_Q : X) (y : Fin M) :
    hatPY f xSeq ySeq x_Q y = hatAlpha f xSeq ySeq ⬝ᵥ f x_Q y := rfl

/-- Mean-squared risk
`\ell(x^n, y^n; x_Q) = \sum_y (\hat{P}_{Y|X}(y \mid x_Q) - P_{Y|X}(y \mid x_Q))^2`. -/
noncomputable def mseRisk (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X) : ℝ :=
  ∑ y : Fin M, (hatPY f xSeq ySeq x_Q y - P_Y x_Q y) ^ 2

/-- Definitional unfolding of `mseRisk`. -/
theorem mseRisk_def (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X) :
    mseRisk P_Y f xSeq ySeq x_Q =
      ∑ y : Fin M, (hatPY f xSeq ySeq x_Q y - P_Y x_Q y) ^ 2 := rfl

/-- Conditional mean-squared excessive risk
`\mathbb{E}_{P_{Y^n|X^n}}[\ell(x^n, Y^n; x_Q) \mid X^n = x^n]`. -/
noncomputable def excessiveRisk (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) (x_Q : X) : ℝ :=
  condExpectScalar P_Y xSeq (fun ySeq ↦ mseRisk P_Y f xSeq ySeq x_Q)

/-- Definitional unfolding of `excessiveRisk`. -/
theorem excessiveRisk_def (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) (x_Q : X) :
    excessiveRisk P_Y f xSeq x_Q =
      condExpectScalar P_Y xSeq (fun ySeq ↦ mseRisk P_Y f xSeq ySeq x_Q) := rfl

/-- Query-averaged excessive risk
`\mathbb{E}_{P_X P_{Y^n|X^n}}[\ell(x^n, Y^n; X_Q) \mid X^n = x^n]`. -/
noncomputable def expectedExcessiveRisk [Fintype X] (P_X : X → ℝ) (P_Y : X → Fin M → ℝ)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) : ℝ :=
  ∑ x_Q : X, P_X x_Q * excessiveRisk P_Y f xSeq x_Q

/-- Definitional unfolding of `expectedExcessiveRisk`. -/
theorem expectedExcessiveRisk_def [Fintype X] (P_X : X → ℝ) (P_Y : X → Fin M → ℝ)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    expectedExcessiveRisk P_X P_Y f xSeq =
      ∑ x_Q : X, P_X x_Q * excessiveRisk P_Y f xSeq x_Q := rfl

end ExtractorAndRisk

/-! ### 4. Covariance matrices, null-space projector, and residual vectors -/

section MatricesAndResiduals

variable {X : Type*} {M K n : ℕ}

/-- Categorical label covariance matrix
`\mathbf{A}(x_i) = \mathrm{diag}\{P_{Y|X}(\cdot \mid x_i)\} - \phi_i \phi_i^\top`. -/
def covA (P_Y : X → Fin M → ℝ) (x : X) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (P_Y x) - Matrix.vecMulVec (P_Y x) (P_Y x)

/-- Definitional unfolding of `covA`. -/
theorem covA_def (P_Y : X → Fin M → ℝ) (x : X) :
    covA P_Y x = Matrix.diagonal (P_Y x) - Matrix.vecMulVec (P_Y x) (P_Y x) := rfl

/-- `covA P_Y x` is symmetric (`IsHermitian`). -/
theorem isHermitian_covA (P_Y : X → Fin M → ℝ) (x : X) :
    (covA P_Y x).IsHermitian := by
  ext y₁ y₂
  by_cases h : y₁ = y₂
  · subst h; simp [covA_def]
  · have h' : y₂ ≠ y₁ := Ne.symm h
    simp [covA_def, Matrix.vecMulVec_apply, h, h', mul_comm]

/-- Block-diagonal covariance matrix
`\mathbf{A}(x^n) = \mathrm{diag}\{\mathbf{A}(x_1), \dots, \mathbf{A}(x_n)\}`. -/
def blockCovA (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) :
    Matrix (Fin n × Fin M) (Fin n × Fin M) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then covA P_Y (xSeq p.1) p.2 q.2 else 0

/-- Definitional unfolding of `blockCovA`. -/
theorem blockCovA_def (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) :
    blockCovA P_Y xSeq =
      Matrix.of fun p q ↦ if p.1 = q.1 then covA P_Y (xSeq p.1) p.2 q.2 else 0 := rfl

/-- `blockCovA P_Y xSeq` is symmetric (`IsHermitian`). -/
theorem isHermitian_blockCovA (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) :
    (blockCovA P_Y xSeq).IsHermitian := by
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  simp only [conjTranspose_apply, star_trivial, blockCovA_def, of_apply]
  by_cases h : i₂ = i₁
  · subst h
    have hsym := congrFun (congrFun (isHermitian_covA P_Y (xSeq i₂)).eq y₁) y₂
    simpa only [conjTranspose_apply, star_trivial, ↓reduceIte] using hsym
  · have h' : i₁ ≠ i₂ := Ne.symm h
    simp [h, h']

/-- Null-space projection matrix
`\mathbf{F}_n^\perp(x^n) = \mathbf{I}_K - \mathbf{F}_n^\dagger(x^n) \mathbf{F}_n(x^n)`,
defined via `Matrix.pinvNullProj`. -/
noncomputable def nullProjF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    Matrix (Fin K) (Fin K) ℝ :=
  PaperLib.Matrix.pinvNullProj (empGramF f xSeq)

/-- Definitional unfolding of `nullProjF`. -/
theorem nullProjF_def (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    nullProjF f xSeq = 1 - (empGramF f xSeq).pinv * empGramF f xSeq :=
  PaperLib.Matrix.pinvNullProj_def (empGramF f xSeq)

/-- Identification of `nullProjF f xSeq` with `PaperLib.Matrix.pinvNullProj (empGramF f xSeq)`. -/
theorem nullProjF_eq_pinvNullProj (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    nullProjF f xSeq = PaperLib.Matrix.pinvNullProj (empGramF f xSeq) := rfl

/-- `nullProjF f xSeq` is symmetric (`IsHermitian`). -/
theorem isHermitian_nullProjF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    (nullProjF f xSeq).IsHermitian :=
  PaperLib.Matrix.isHermitian_pinvNullProj (empGramF f xSeq)

/-- `nullProjF f xSeq` is idempotent (`nullProjF f xSeq * nullProjF f xSeq = nullProjF f xSeq`). -/
theorem nullProjF_mul_self (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    nullProjF f xSeq * nullProjF f xSeq = nullProjF f xSeq :=
  PaperLib.Matrix.pinvNullProj_mul_self (empGramF f xSeq)

/-- Single-input residual vector `\mathsf{R}(x_Q) = [R(x_Q, 1), \dots, R(x_Q, M)]^\top`. -/
def resVec (R : X → Fin M → ℝ) (x : X) : Fin M → ℝ :=
  fun y ↦ R x y

/-- Definitional unfolding of `resVec`. -/
theorem resVec_def (R : X → Fin M → ℝ) (x : X) :
    resVec R x = fun y ↦ R x y := rfl

/-- Demonstration residual vector
`\mathsf{R}(x^n) = [\mathsf{R}(x_1), \dots, \mathsf{R}(x_n)]^\top`. -/
def demoResVec (R : X → Fin M → ℝ) (xSeq : Fin n → X) : Fin n × Fin M → ℝ :=
  fun p ↦ R (xSeq p.1) p.2

/-- Definitional unfolding of `demoResVec`. -/
theorem demoResVec_def (R : X → Fin M → ℝ) (xSeq : Fin n → X) :
    demoResVec R xSeq = fun p ↦ R (xSeq p.1) p.2 := rfl

/-- Expected query Gram matrix `\mathbf{F}_Q = \mathbb{E}_{P_X}[\mathbf{F}(X_Q)]`. -/
def expectedGramF [Fintype X] (P_X : X → ℝ) (f : X → Fin M → Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  ∑ x_Q : X, P_X x_Q • gramF f x_Q

/-- Definitional unfolding of `expectedGramF`. -/
theorem expectedGramF_def [Fintype X] (P_X : X → ℝ) (f : X → Fin M → Fin K → ℝ) :
    expectedGramF P_X f = ∑ x_Q : X, P_X x_Q • gramF f x_Q := rfl

/-- Under `IsProbDist P_X`, `expectedGramF P_X f` is positive semidefinite. -/
theorem posSemidef_expectedGramF [Fintype X] {P_X : X → ℝ} (hPX : IsProbDist P_X)
    (f : X → Fin M → Fin K → ℝ) :
    (expectedGramF P_X f).PosSemidef := by
  rw [expectedGramF_def]
  exact posSemidef_sum _ fun x_Q _ ↦ (posSemidef_gramF f x_Q).smul (hPX.nonneg x_Q)

/-- Under `IsProbDist P_X`, `expectedGramF P_X f` is Hermitian (symmetric). -/
theorem isHermitian_expectedGramF [Fintype X] {P_X : X → ℝ} (hPX : IsProbDist P_X)
    (f : X → Fin M → Fin K → ℝ) :
    (expectedGramF P_X f).IsHermitian :=
  (posSemidef_expectedGramF hPX f).isHermitian

/-- Empirical mean second-moment matrix
`\mathsf{F}(x^n) = \mathbb{E}_{P_{Y^n|X^n}}[\bar{f}_n(x^n, Y^n) \bar{f}_n^\top(x^n, Y^n)]`. -/
noncomputable def secondMomentF (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) : Matrix (Fin K) (Fin K) ℝ :=
  condExpectMat P_Y xSeq
    (fun ySeq ↦ Matrix.vecMulVec (empMeanF f xSeq ySeq) (empMeanF f xSeq ySeq))

/-- Definitional unfolding of `secondMomentF`. -/
theorem secondMomentF_def (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) :
    secondMomentF P_Y f xSeq =
      condExpectMat P_Y xSeq
        (fun ySeq ↦ Matrix.vecMulVec (empMeanF f xSeq ySeq) (empMeanF f xSeq ySeq)) := rfl

/-- Block-padded conditional probability vector
`v_i = [0, \dots, 0, P_{Y|X}(1 \mid x_i), \dots, P_{Y|X}(M \mid x_i), 0, \dots, 0]^\top`. -/
def paddedProbVec (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) (i : Fin n) :
    Fin n × Fin M → ℝ :=
  fun p ↦ if p.1 = i then P_Y (xSeq i) p.2 else 0

/-- Definitional unfolding of `paddedProbVec`. -/
theorem paddedProbVec_def (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) (i : Fin n) :
    paddedProbVec P_Y xSeq i = fun p ↦ if p.1 = i then P_Y (xSeq i) p.2 else 0 := rfl

/-- Action of `demoEmbMat f xSeq` on `paddedProbVec P_Y xSeq i` gives
`\sum_y P_{Y|X}(y \mid x_i) f(x_i, y)`. -/
theorem demoEmbMat_mulVec_paddedProbVec (P_Y : X → Fin M → ℝ)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (i : Fin n) :
    demoEmbMat f xSeq *ᵥ paddedProbVec P_Y xSeq i =
      ∑ y : Fin M, P_Y (xSeq i) y • f (xSeq i) y := by
  ext k
  simp [mulVec, dotProduct, paddedProbVec_def, Fintype.sum_prod_type, mul_comm]

/-- Auxiliary second-moment block matrix
`\tilde{\mathbf{A}}(x^n) = \mathbf{A}(x^n) + \sum_{i,j} v_i v_j^\top`. -/
def tildeBlockA (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) :
    Matrix (Fin n × Fin M) (Fin n × Fin M) ℝ :=
  Matrix.diagonal (fun p ↦ P_Y (xSeq p.1) p.2) +
    (∑ i : Fin n, ∑ j : Fin n,
      Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) -
    ∑ i : Fin n, Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq i)

/-- Definitional unfolding of `tildeBlockA`. -/
theorem tildeBlockA_def (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) :
    tildeBlockA P_Y xSeq =
      Matrix.diagonal (fun p ↦ P_Y (xSeq p.1) p.2) +
        (∑ i : Fin n, ∑ j : Fin n,
          Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) -
        ∑ i : Fin n, Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq i) := rfl

/-- Decomposition `\tilde{\mathbf{A}}(x^n) = \mathbf{A}(x^n) + \sum_{i, j} v_i v_j^\top`. -/
theorem tildeBlockA_eq_blockCovA_add_sum (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) :
    tildeBlockA P_Y xSeq =
      blockCovA P_Y xSeq +
        ∑ i : Fin n, ∑ j : Fin n,
          Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j) := by
  have hdiag :
      Matrix.diagonal (fun p : Fin n × Fin M ↦ P_Y (xSeq p.1) p.2) -
        (∑ i : Fin n, Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq i)) =
      blockCovA P_Y xSeq := by
    ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Prod.mk.injEq, Matrix.sum_apply,
      Matrix.vecMulVec_apply, paddedProbVec_def, blockCovA_def, of_apply, covA_def]
    by_cases h : i₁ = i₂
    · subst h
      simp
    · simp [h]
  rw [tildeBlockA_def, add_sub_right_comm, hdiag]

end MatricesAndResiduals

end Papers.arxiv_2509_20882
