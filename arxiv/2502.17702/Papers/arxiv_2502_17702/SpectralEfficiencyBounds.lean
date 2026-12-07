module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlos Kazakopoulos, Aris L. Moustakas,
   "Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit
   Using Scattering Data", arXiv:2502.17702 (v1), https://arxiv.org/abs/2502.17702, DOI:
   https://doi.org/10.1103/f58x-rkmh. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_17702.ChannelModel
public import Papers.arxiv_2502_17702.CovarianceStructure
public import Papers.arxiv_2502_17702.PermutationChannel

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Realify
import TauCeti.LinearAlgebra.Matrix.Realify

/-!
# Spectral Efficiency Upper/Lower Bounds and Asymptotic Analysis for the NLSE Channel

Formalization of Sections 4.1, 4.2, 5, and 6 of Kazakopoulos and Moustakas
(`arXiv:2502.17702v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
complex Hermitian Minkowski determinant inequalities via realification, multivariate Gaussian
maximum-entropy optimality under a second-moment constraint, the Shannon spectral-efficiency upper
bound, the matrix-Jensen Gaussian-input lower bound, single-amplifier invariance, non-Gordon–Haus
unbounded power growth, and the high-power Gordon–Haus decline `SE + log₂ P → const` and
`SE → -∞`.

## Main declarations

* `re_det_rpow_realify_eq`, `complex_posSemidef_re_det_rpow_add_le`,
  `complex_posSemidef_sum_re_det_rpow_le`, `concaveOn_complex_re_det_rpow`,
  `complex_posSemidef_re_det_le_trace_div_card_pow`,
  `complex_posSemidef_re_det_rpow_le_trace_div_card`: complex Hermitian Minkowski, concavity, and
  trace-determinant inequalities transported through `Matrix.realify`.
* `scatPairEquiv`, `scatFinEquiv`, `minkowski_totalCov_bound`, `minkowski_totalCov_erratum_ne`,
  `gaussianNoiseEntropyBits_totalCov_ge`: scattering index pair equivalences and multi-amplifier
  Minkowski noise-entropy bounds.
* `multivariateDiffEntropy_isotropicGaussian`, `gaussianMaxEntropy_of_secondMoment_le`,
  `gaussianMaxEntropy_of_secondMoment_le_eq_iff`, `gaussianMaxEntropy_bits_of_secondMoment_le`,
  `gaussianMaxEntropy_bits_toReal_le`, `gaussianMaxEntropy_bits_le_of_eq`: Gaussian
  maximum-entropy inequality under a second-moment trace bound (without assuming
  `(covMatrix μ).PosDef`) and exact attainment characterization.
* `shannon_spectralEfficiency_upper_bound`, `shannon_spectralEfficiency_upper_bound_unit`:
  Section 4.1 Shannon spectral-efficiency upper bound.
* `integrable_re_det_rpow_of_integrable`, `integral_complex_re_det_rpow_le`,
  `integral_logb_re_det_le`, `integral_gaussianNoiseEntropyBits_le`,
  `gaussianLowerBound_se_le`, `gaussianLowerBound_erratum_ne`: matrix Jensen inequality under the
  Frobenius norm and Section 4.2 Gaussian-input lower bound.
* `solSpectralEfficiency`, `solSpectralEfficiency_eq`, `solSpectralEfficiency_eq_of_equiv`,
  `solSpectralEfficiency_noPropTotalCov_eq_reduced`,
  `solSpectralEfficiency_noPropTotalCov_one`, `solSpectralEfficiency_noPropTotalCov_one_of_det_one`,
  `solSpectralEfficiency_noGHMeanCov_eq`, `tendsto_solSpectralEfficiency_noGHMeanCov_atTop`,
  `tendsto_solSpectralEfficiency_noGHMeanCov_atTop_of_sublinear_log_det`,
  `tendsto_solSpectralEfficiency_noGHMeanCov_atTop_of_det_le`,
  `tendsto_solSpectralEfficiency_noPropTotalCov_Ls_zero`, `det_gordonHausD1_mul_conjTranspose`,
  `tendsto_solSpectralEfficiency_noPropTotalCov_add_logb_atTop`,
  `tendsto_solSpectralEfficiency_noPropTotalCov_atBot`: Sections 5–6 single-amplifier invariance,
  no-Gordon–Haus linear scaling, small-`L_s` limit, and high-power Gordon–Haus asymptotics.

## Source correspondence

Formalized from `nlse_cap_sub_18_02_25.tex` (`arXiv:2502.17702v1`, lines 509–685):
Eq. (45), Eq. (46), Eq. (47), Eq. (49), Eq. (53), Eq. (54), and lines 656–685.
-/

public section

namespace Papers.arxiv_2502_17702

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder Matrix MatrixOrder RealInnerProductSpace Topology

/-! ### 1. Complex Hermitian Minkowski, Concavity, and Trace-Determinant Inequalities -/

section ComplexHermitianMinkowski

private lemma trace_realify {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    A.realify.trace = 2 * A.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, RCLike.re_to_complex,
    Complex.re_sum, two_mul]

private lemma posDef_re_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < A.det.re := by
  have h1 : 0 < A.realify.det := (Matrix.posDef_realify_iff.mpr hA).det_pos
  have hre_sq : A.realify.det = A.det.re ^ 2 := by
    rw [Matrix.det_realify, ← hA.isHermitian.ofReal_re_det]
    simp [RCLike.normSq_apply, sq]
  rw [hre_sq] at h1
  have hnn : 0 ≤ A.det.re := hA.posSemidef.re_det_nonneg
  exact lt_of_le_of_ne hnn fun h0 ↦ by rw [← h0] at h1; norm_num at h1

/-- Realification determinant identity `det(A.realify)^(1/(2n)) = Re(det A)^(1/n)` for positive
semidefinite complex Hermitian matrices. -/
theorem re_det_rpow_realify_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (A.realify.det) ^ (Fintype.card (ι ⊕ ι) : ℝ)⁻¹ =
      (A.det.re) ^ (Fintype.card ι : ℝ)⁻¹ := by
  rcases isEmpty_or_nonempty ι with hEmp | hNE
  · simp
  have hre_nn : 0 ≤ A.det.re := hA.re_det_nonneg
  have hdet : A.realify.det = A.det.re ^ 2 := by
    rw [Matrix.det_realify, ← hA.isHermitian.ofReal_re_det]
    simp [RCLike.normSq_apply, sq]
  rw [hdet, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_inv,
    ← Real.rpow_natCast A.det.re 2, ← Real.rpow_mul hre_nn]
  congr 1
  push_cast
  rw [mul_left_comm]
  simp

/-- Complex Hermitian Minkowski determinant inequality for two positive semidefinite matrices. -/
theorem complex_posSemidef_re_det_rpow_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.det.re) ^ (Fintype.card ι : ℝ)⁻¹ + (B.det.re) ^ (Fintype.card ι : ℝ)⁻¹ ≤
      ((A + B).det.re) ^ (Fintype.card ι : ℝ)⁻¹ := by
  have h := (Matrix.posSemidef_realify_iff.mpr hA).det_rpow_add_det_rpow_le
    (Matrix.posSemidef_realify_iff.mpr hB)
  rw [← Matrix.realify_add] at h
  simpa only [re_det_rpow_realify_eq hA, re_det_rpow_realify_eq hB,
    re_det_rpow_realify_eq (hA.add hB)] using h

/-- Complex Hermitian Minkowski determinant inequality for arbitrary finite sums. -/
theorem complex_posSemidef_sum_re_det_rpow_le {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (s : Finset κ) {A : κ → Matrix ι ι ℂ} (hA : ∀ k ∈ s, (A k).PosSemidef) :
    ∑ k ∈ s, ((A k).det.re) ^ (Fintype.card ι : ℝ)⁻¹ ≤
      ((∑ k ∈ s, A k).det.re) ^ (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have hsum_psd : ∀ t : Finset κ, (∀ k ∈ t, (A k).PosSemidef) →
      (∑ k ∈ t, A k).PosSemidef := fun t ht ↦ by
    induction t using Finset.induction with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Real.rpow_nonneg
      (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef).re_det_nonneg _
  | insert a s ha ih =>
    have ha_psd := hA a (Finset.mem_insert_self a s)
    have hs_psd : ∀ k ∈ s, (A k).PosSemidef := fun k hk ↦ hA k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add_right (ih hs_psd) _).trans
      (complex_posSemidef_re_det_rpow_add_le ha_psd (hsum_psd s hs_psd))

/-- Concavity of `A ↦ (A.det.re) ^ (Fintype.card ι : ℝ)⁻¹` on the positive semidefinite cone. -/
theorem concaveOn_complex_re_det_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ConcaveOn ℝ {A : Matrix ι ι ℂ | A.PosSemidef}
      fun A ↦ (A.det.re) ^ (Fintype.card ι : ℝ)⁻¹ := by
  have hconv : Convex ℝ {A : Matrix ι ι ℂ | A.PosSemidef} := by
    intro A hA B hB a b ha hb _
    rw [Set.mem_ofPred_eq, ← Matrix.posSemidef_realify_iff, Matrix.realify_add,
      Matrix.realify_smul, Matrix.realify_smul]
    exact ((Matrix.posSemidef_realify_iff.mpr hA).smul ha).add
      ((Matrix.posSemidef_realify_iff.mpr hB).smul hb)
  refine ⟨hconv, fun A hA B hB a b ha hb hab ↦ ?_⟩
  have hAB : (a • A + b • B).PosSemidef := hconv hA hB ha hb hab
  have hreal := Matrix.concaveOn_det_rpow.2 (Matrix.posSemidef_realify_iff.mpr hA)
    (Matrix.posSemidef_realify_iff.mpr hB) ha hb hab
  simpa only [← Matrix.realify_smul, ← Matrix.realify_add, smul_eq_mul,
    re_det_rpow_realify_eq hA, re_det_rpow_realify_eq hB, re_det_rpow_realify_eq hAB] using hreal

/-- Complex Hermitian trace-determinant AM-GM inequality `Re(det A) ≤ (Re(tr A) / n)^n`. -/
theorem complex_posSemidef_re_det_le_trace_div_card_pow {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.det.re ≤ (A.trace.re / Fintype.card ι) ^ Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with hEmp | hNE
  · simp
  have hreal := (Matrix.posSemidef_realify_iff.mpr hA).det_le_trace_div_card_pow
  have hdet : A.realify.det = A.det.re ^ 2 := by
    rw [Matrix.det_realify, ← hA.isHermitian.ofReal_re_det]
    simp [RCLike.normSq_apply, sq]
  have htr : A.realify.trace / Fintype.card (ι ⊕ ι) = A.trace.re / Fintype.card ι := by
    rw [trace_realify, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have htr_nn : 0 ≤ A.trace.re / Fintype.card ι := by
    have hdiag : ∀ i : ι, 0 ≤ (A i i).re := fun i ↦
      (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
    have hsum : 0 ≤ A.trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ hdiag i
    exact div_nonneg hsum (Nat.cast_nonneg _)
  rw [hdet, htr, Fintype.card_sum, ← two_mul, mul_comm 2 (Fintype.card ι), pow_mul] at hreal
  exact le_of_sq_le_sq hreal (pow_nonneg htr_nn _)

/-- Root form of the complex Hermitian trace-determinant inequality
`Re(det A)^(1/n) ≤ Re(tr A) / n`. -/
theorem complex_posSemidef_re_det_rpow_le_trace_div_card {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (A.det.re) ^ (Fintype.card ι : ℝ)⁻¹ ≤ A.trace.re / Fintype.card ι := by
  have htr_nn : 0 ≤ A.trace.re / Fintype.card ι := by
    have hsum : 0 ≤ A.trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
    exact div_nonneg hsum (Nat.cast_nonneg _)
  have hpow := Real.rpow_le_rpow hA.re_det_nonneg
    (complex_posSemidef_re_det_le_trace_div_card_pow hA)
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))
  rwa [Real.pow_rpow_inv_natCast htr_nn Fintype.card_ne_zero] at hpow

end ComplexHermitianMinkowski

/-! ### 2. Section 4.1: Shannon Upper Bound -/

section ShannonUpperBound

private lemma gaussianNoiseEntropyBits_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    gaussianNoiseEntropyBits S =
      2⁻¹ * Real.logb 2 (S.det).re +
        (Fintype.card ι : ℝ) * Real.logb 2 (Real.pi * Real.exp 1) :=
  gaussianNoiseEntropyBits_def S

/-- Explicit equivalence splitting `ιScat N Nc` into conjugate pairs
`(Fin N ⊕ (Fin N ⊕ Fin Nc)) ⊕ (Fin N ⊕ (Fin N ⊕ Fin Nc))`. -/
def scatPairEquiv (N Nc : ℕ) :
    ιScat N Nc ≃ (Fin N ⊕ (Fin N ⊕ Fin Nc)) ⊕ (Fin N ⊕ (Fin N ⊕ Fin Nc)) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl a)
    | Sum.inr (Sum.inl (Sum.inl b)) => Sum.inl (Sum.inr (Sum.inl b))
    | Sum.inr (Sum.inl (Sum.inr b)) => Sum.inr (Sum.inr (Sum.inl b))
    | Sum.inr (Sum.inr (Sum.inl c)) => Sum.inl (Sum.inr (Sum.inr c))
    | Sum.inr (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inr (Sum.inr c))
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inr (Sum.inl a) => Sum.inl (Sum.inr a)
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inl (Sum.inl b))
    | Sum.inr (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inl (Sum.inr b))
    | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inr (Sum.inl c))
    | Sum.inr (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inr (Sum.inr c))
  left_inv x := by rcases x with (a | a) | ((b | b) | (c | c)) <;> rfl
  right_inv y := by rcases y with (a | (b | c)) | (a | (b | c)) <;> rfl

/-- Explicit equivalence `ιScat N Nc ≃ Fin M ⊕ Fin M` under `2 * M = 4 * N + 2 * Nc`. -/
def scatFinEquiv {M N Nc : ℕ} (hdof : 2 * M = 4 * N + 2 * Nc) :
    ιScat N Nc ≃ Fin M ⊕ Fin M :=
  let eM : Fin N ⊕ (Fin N ⊕ Fin Nc) ≃ Fin M :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by omega))
  (scatPairEquiv N Nc).trans (Equiv.sumCongr eM eM)

private lemma posSemidef_ampCov_term {N Nc : ℕ} {εSq : ℝ} (hε : 0 ≤ εSq)
    {M0 J : Matrix (ιScat N Nc) (ιScat N Nc) ℂ} (hJ : M0 = J * Jᴴ)
    (D : Matrix (ιMu N) (ιLam N) ℂ) :
    ((εSq : ℂ) • ampCov M0 D).PosSemidef := by
  have hM0 : M0.PosSemidef := by rw [hJ]; exact Matrix.posSemidef_self_mul_conjTranspose J
  exact ((posSemidef_ampCov M0 D).mpr hM0).smul (Complex.zero_le_real.mpr hε)

private lemma re_det_smul_ampCov {M N Nc : ℕ} (hdof : 2 * M = 4 * N + 2 * Nc) {εSq : ℝ}
    {M0 J : Matrix (ιScat N Nc) (ιScat N Nc) ℂ} (hJ : M0 = J * Jᴴ) (hdet : ‖J.det‖ = 1)
    (D : Matrix (ιMu N) (ιLam N) ℂ) :
    (((εSq : ℂ) • ampCov M0 D).det.re) = εSq ^ (2 * M) := by
  have h := (det_ampCov_of_jacobian D hJ hdet εSq).2
  rw [card_ιScat, ← hdof] at h
  rw [h, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Multi-amplifier Minkowski determinant bound (Eq. (45), line 515, repaired from
exponent `1 / M` to `1 / (2 M)`): `K * ε² ≤ (Re(det S))^(1 / (2 M))`. -/
theorem minkowski_totalCov_bound {K M N Nc : ℕ} (hM : 0 < M)
    (hdof : 2 * M = 4 * N + 2 * Nc) {εSq : ℝ} (hε : 0 ≤ εSq)
    {M0 J : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (hJ : ∀ k, M0 k = J k * (J k)ᴴ) (hdet : ∀ k, ‖(J k).det‖ = 1)
    (α : Fin K → ℝ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    (K : ℝ) * εSq ≤
      ((totalCov εSq M0 α D1 D0).det.re) ^ ((2 * M : ℕ) : ℝ)⁻¹ := by
  have hcard : Fintype.card (ιScat N Nc) = 2 * M := by rw [card_ιScat, hdof]
  have hNE : Nonempty (ιScat N Nc) := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  let T : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ :=
    fun k ↦ (εSq : ℂ) • ampCov (M0 k) ((α k : ℂ) • D1 + D0)
  have hT_psd : ∀ k ∈ (Finset.univ : Finset (Fin K)), (T k).PosSemidef := fun k _ ↦
    posSemidef_ampCov_term hε (hJ k) _
  have hmink := complex_posSemidef_sum_re_det_rpow_le (Finset.univ : Finset (Fin K)) hT_psd
  have hsum_eq : ∑ k : Fin K, T k = totalCov εSq M0 α D1 D0 := by
    rw [totalCov_def, Finset.smul_sum]
  have hlhs : ∑ k : Fin K, ((T k).det.re) ^ (Fintype.card (ιScat N Nc) : ℝ)⁻¹ =
      (K : ℝ) * εSq := by
    have hpt (k : Fin K) :
        ((T k).det.re) ^ (Fintype.card (ιScat N Nc) : ℝ)⁻¹ = εSq := by
      dsimp only [T]
      rw [re_det_smul_ampCov hdof (hJ k) (hdet k), hcard,
        Real.pow_rpow_inv_natCast hε (by omega : 2 * M ≠ 0)]
    simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum_eq, hlhs, hcard] at hmink
  exact hmink

/-- Erratum witness for Eq. (45) (line 515, Section 4.1, `arXiv:2502.17702v1`):
using exponent `1 / M` instead of `1 / (2 M)` yields `K * ε⁴ ≠ K * ε²`. -/
theorem minkowski_totalCov_erratum_ne {K M N Nc : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hdof : 2 * M = 4 * N + 2 * Nc) {εSq : ℝ} (hε0 : 0 < εSq) (hε1 : εSq ≠ 1)
    {M0 J : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (hJ : ∀ k, M0 k = J k * (J k)ᴴ) (hdet : ∀ k, ‖(J k).det‖ = 1)
    (α : Fin K → ℝ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    ∑ k : Fin K, (((εSq : ℂ) • ampCov (M0 k) ((α k : ℂ) • D1 + D0)).det.re) ^ (M : ℝ)⁻¹ ≠
      (K : ℝ) * εSq := by
  have hpt (k : Fin K) :
      (((εSq : ℂ) • ampCov (M0 k) ((α k : ℂ) • D1 + D0)).det.re) ^ (M : ℝ)⁻¹ = εSq ^ 2 := by
    rw [re_det_smul_ampCov hdof (hJ k) (hdet k), pow_mul]
    rw [← Real.rpow_natCast (εSq ^ 2) M, ← Real.rpow_mul (sq_nonneg εSq),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), Real.rpow_one]
  simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  intro heq
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsq : εSq * εSq = εSq * 1 := by
    have h1 := mul_left_cancel₀ hKpos.ne' heq
    nlinarith
  exact hε1 (mul_left_cancel₀ hε0.ne' hsq)

/-- Gaussian noise entropy lower bound for `totalCov`:
`M log₂(K ε² π e) ≤ gaussianNoiseEntropyBits (reindex e e (totalCov ...))`. -/
theorem gaussianNoiseEntropyBits_totalCov_ge {K M N Nc : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : ιScat N Nc ≃ ι ⊕ ι) (hK : 0 < K) (hM : 0 < M)
    (hdof : 2 * M = 4 * N + 2 * Nc) {εSq : ℝ} (hε : 0 < εSq)
    {M0 J : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (hJ : ∀ k, M0 k = J k * (J k)ᴴ) (hdet : ∀ k, ‖(J k).det‖ = 1)
    (α : Fin K → ℝ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    (M : ℝ) * Real.logb 2 ((K : ℝ) * εSq * Real.pi * Real.exp 1) ≤
      gaussianNoiseEntropyBits (Matrix.reindex e e (totalCov εSq M0 α D1 D0)) := by
  have hcard_ι : Fintype.card ι = M := by
    have h1 : Fintype.card (ιScat N Nc) = 2 * M := by rw [card_ιScat, hdof]
    have h2 : Fintype.card (ιScat N Nc) = 2 * Fintype.card ι := by
      rw [Fintype.card_congr e, Fintype.card_sum, two_mul]
    omega
  have hmink := minkowski_totalCov_bound hM hdof hε.le hJ hdet α D1 D0
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKe_pos : 0 < (K : ℝ) * εSq := mul_pos hKpos hε
  have hdet_pos : 0 < (totalCov εSq M0 α D1 D0).det.re := by
    have hrpow_pos : 0 < ((totalCov εSq M0 α D1 D0).det.re) ^ ((2 * M : ℕ) : ℝ)⁻¹ :=
      lt_of_lt_of_le hKe_pos hmink
    by_contra hle
    have hpsd : (totalCov εSq M0 α D1 D0).PosSemidef := by
      rw [totalCov_def, Finset.smul_sum]
      clear hrpow_pos hmink hle
      have hsum : ∀ t : Finset (Fin K),
          (∑ k ∈ t, (εSq : ℂ) • ampCov (M0 k) ((α k : ℂ) • D1 + D0)).PosSemidef := by
        intro t
        induction t using Finset.induction with
        | empty =>
          simpa using (Matrix.PosSemidef.zero :
            (0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ).PosSemidef)
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact (posSemidef_ampCov_term hε.le (hJ a) _).add ih
      exact hsum Finset.univ
    have h0 : (totalCov εSq M0 α D1 D0).det.re = 0 :=
      le_antisymm (not_lt.mp hle) hpsd.re_det_nonneg
    rw [h0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))] at hrpow_pos
    exact lt_irrefl 0 hrpow_pos
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hKe_pos hmink
  rw [Real.logb_rpow_eq_mul_logb_of_pos hdet_pos, Nat.cast_mul, Nat.cast_ofNat] at hlog_le
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmul : (M : ℝ) * Real.logb 2 ((K : ℝ) * εSq) ≤
      2⁻¹ * Real.logb 2 ((totalCov εSq M0 α D1 D0).det.re) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le hMpos.le
    refine h1.trans_eq ?_
    field_simp [hMpos.ne']
  rw [gaussianNoiseEntropyBits_eq, Matrix.det_reindex_self, hcard_ι]
  have hlog_split : Real.logb 2 ((K : ℝ) * εSq * Real.pi * Real.exp 1) =
      Real.logb 2 ((K : ℝ) * εSq) + Real.logb 2 (Real.pi * Real.exp 1) := by
    rw [mul_assoc ((K : ℝ) * εSq), Real.logb_mul hKe_pos.ne' (by positivity)]
  rw [hlog_split, mul_add]
  linarith

private lemma isotropic_S0_posDef {ι : Type*} [Finite ι] [DecidableEq ι]
    {D : ℝ} (hD : 0 < D) :
    ((D / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).PosDef := by
  let _ := Fintype.ofFinite ι
  exact Matrix.PosDef.one.smul (half_pos hD)

/-- Closed-form differential entropy of the isotropic multivariate Gaussian
`N(0, (D / 2) • I)` on `EuclideanSpace ℝ (ι ⊕ ι)`. -/
theorem multivariateDiffEntropy_isotropicGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ} (hD : 0 < D) :
    multivariateDiffEntropy
        (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) ((D / 2 : ℝ) • 1)) =
      (((Fintype.card ι : ℝ) * Real.log (D * Real.pi * Real.exp 1) : ℝ) : EReal) := by
  have hS₀ := isotropic_S0_posDef (ι := ι) hD
  rw [multivariateDiffEntropy_multivariateGaussian 0 hS₀, EReal.coe_eq_coe_iff]
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum, ← two_mul,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hlog : Real.log (2 * Real.pi * Real.exp 1) + Real.log (D / 2) =
      Real.log (D * Real.pi * Real.exp 1) := by
    rw [← Real.log_mul (by positivity) (half_pos hD).ne']
    congr 1; ring
  calc (2 * (Fintype.card ι : ℝ)) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * (2 * (Fintype.card ι : ℝ) * Real.log (D / 2))
      = (Fintype.card ι : ℝ) * (Real.log (2 * Real.pi * Real.exp 1) + Real.log (D / 2)) := by
          ring
    _ = (Fintype.card ι : ℝ) * Real.log (D * Real.pi * Real.exp 1) := by rw [hlog]

private lemma gaussian_kl_rhs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ (ι ⊕ ι))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {D : ℝ} (hD : 0 < D) (hbound : ∫ x, ‖x‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * D) :
    let S₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := (D / 2 : ℝ) • 1
    let Bμ : ℝ := 2⁻¹ * ((S₀⁻¹ * TauCeti.covMatrix μ).trace +
        ⟪(∫ y, y ∂μ) - 0, S₀⁻¹.toEuclideanLin ((∫ y, y ∂μ) - 0)⟫) +
      (Fintype.card (ι ⊕ ι) : ℝ) / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log S₀.det
    Bμ = D⁻¹ * (∫ x, ‖x‖ ^ 2 ∂μ) + (Fintype.card ι : ℝ) * Real.log (D * Real.pi) ∧
      Bμ ≤ (Fintype.card ι : ℝ) * Real.log (D * Real.pi * Real.exp 1) := by
  intro S₀ Bμ
  have hS₀_inv : S₀⁻¹ = (2 / D : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      show (D / 2) * (2 / D) = 1 by field_simp [hD.ne'], one_smul]
  have hS₀_lin (v : EuclideanSpace ℝ (ι ⊕ ι)) : S₀⁻¹.toEuclideanLin v = (2 / D : ℝ) • v := by
    ext i
    simp [hS₀_inv]
  have hnorm_eq :
      2⁻¹ * ((S₀⁻¹ * TauCeti.covMatrix μ).trace +
          ⟪(∫ y, y ∂μ) - 0, S₀⁻¹.toEuclideanLin ((∫ y, y ∂μ) - 0)⟫) =
        D⁻¹ * ∫ x, ‖x‖ ^ 2 ∂μ := by
    rw [hS₀_inv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      ← hS₀_inv, hS₀_lin, inner_smul_right, real_inner_self_eq_norm_sq, sub_zero]
    have hmom := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix μ hμ 0
    simp only [sub_zero] at hmom
    rw [show (2⁻¹ : ℝ) * ((2 / D) * (TauCeti.covMatrix μ).trace +
        (2 / D) * ‖∫ y, y ∂μ‖ ^ 2) = D⁻¹ * (‖∫ y, y ∂μ‖ ^ 2 + (TauCeti.covMatrix μ).trace) by
      field_simp [hD.ne']; ring, ← hmom]
  have hdet_eq : (Fintype.card (ι ⊕ ι) : ℝ) / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log S₀.det =
      (Fintype.card ι : ℝ) * Real.log (D * Real.pi) := by
    dsimp only [S₀]
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum, ← two_mul,
      Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hlog : Real.log (2 * Real.pi) + Real.log (D / 2) = Real.log (D * Real.pi) := by
      rw [← Real.log_mul (by positivity) (half_pos hD).ne']
      congr 1; ring
    calc (2 * (Fintype.card ι : ℝ)) / 2 * Real.log (2 * Real.pi) +
          2⁻¹ * (2 * (Fintype.card ι : ℝ) * Real.log (D / 2))
        = (Fintype.card ι : ℝ) * (Real.log (2 * Real.pi) + Real.log (D / 2)) := by ring
      _ = (Fintype.card ι : ℝ) * Real.log (D * Real.pi) := by rw [hlog]
  have hBμ_eq : Bμ = D⁻¹ * ∫ x, ‖x‖ ^ 2 ∂μ + (Fintype.card ι : ℝ) * Real.log (D * Real.pi) := by
    dsimp only [Bμ]; rw [hnorm_eq, add_assoc, hdet_eq]
  refine ⟨hBμ_eq, ?_⟩
  have h1 : D⁻¹ * ∫ x, ‖x‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) := by
    calc D⁻¹ * ∫ x, ‖x‖ ^ 2 ∂μ ≤ D⁻¹ * ((Fintype.card ι : ℝ) * D) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hD.le)
      _ = (Fintype.card ι : ℝ) := by field_simp [hD.ne']
  have hlog_e : (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * Real.log (D * Real.pi) =
      (Fintype.card ι : ℝ) * Real.log (D * Real.pi * Real.exp 1) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring
  linarith

/-- **Multivariate Gaussian maximum-entropy inequality under a second-moment bound**:
for any square-integrable probability measure `μ` on `EuclideanSpace ℝ (ι ⊕ ι)` satisfying
`∫ ‖x‖² dμ ≤ |ι| * D`, `multivariateDiffEntropy μ ≤ |ι| * log (D π e)` (without assuming
`(TauCeti.covMatrix μ).PosDef`). -/
theorem gaussianMaxEntropy_of_secondMoment_le {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ (ι ⊕ ι))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {D : ℝ} (hD : 0 < D) (hbound : ∫ x, ‖x‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * D) :
    multivariateDiffEntropy μ ≤
      (((Fintype.card ι : ℝ) * Real.log (D * Real.pi * Real.exp 1) : ℝ) : EReal) := by
  classical
  have hS₀ := isotropic_S0_posDef (ι := ι) hD
  have hbridge := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add hμ 0 hS₀
  have hnn : (0 : EReal) ≤ (klDiv μ (multivariateGaussian 0 ((D / 2 : ℝ) • 1)) : EReal) :=
    EReal.coe_ennreal_nonneg _
  rw [hbridge] at hnn
  have hBle := (gaussian_kl_rhs_le μ hμ hD hbound).2
  have hne_top := multivariateDiffEntropy_ne_top_of_memLp_two hμ
  cases hx : multivariateDiffEntropy μ with
  | bot => exact bot_le
  | top => exact absurd hx hne_top
  | coe r =>
    rw [hx] at hnn
    norm_cast at hnn
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Exact equality characterization of `gaussianMaxEntropy_of_secondMoment_le`: equality holds iff
`μ = multivariateGaussian 0 ((D / 2 : ℝ) • 1)`. -/
theorem gaussianMaxEntropy_of_secondMoment_le_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ (ι ⊕ ι))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {D : ℝ} (hD : 0 < D) (hbound : ∫ x, ‖x‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * D) :
    multivariateDiffEntropy μ =
        (((Fintype.card ι : ℝ) * Real.log (D * Real.pi * Real.exp 1) : ℝ) : EReal) ↔
      μ = multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) ((D / 2 : ℝ) • 1) := by
  constructor
  · intro heq
    have hS₀ := isotropic_S0_posDef (ι := ι) hD
    have hbridge := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add hμ 0 hS₀
    have hBle := (gaussian_kl_rhs_le μ hμ hD hbound).2
    set C : ℝ := (Fintype.card ι : ℝ) * Real.log (D * Real.pi * Real.exp 1)
    set Bμ : ℝ := 2⁻¹ * ((((D / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹ *
        TauCeti.covMatrix μ).trace + ⟪(∫ y, y ∂μ) - 0,
          ((D / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹.toEuclideanLin
            ((∫ y, y ∂μ) - 0)⟫) +
      (Fintype.card (ι ⊕ ι) : ℝ) / 2 * Real.log (2 * Real.pi) +
      2⁻¹ * Real.log ((D / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det
    have hkl_eq : (klDiv μ (multivariateGaussian 0 ((D / 2 : ℝ) • 1)) : EReal) =
        ((Bμ - C : ℝ) : EReal) := by
      rw [hbridge, heq, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
    have hkl_ne_top : klDiv μ (multivariateGaussian 0 ((D / 2 : ℝ) • 1)) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top] at hkl_eq
      exact EReal.coe_ne_top _ hkl_eq.symm
    have hkl_toReal : (klDiv μ (multivariateGaussian 0 ((D / 2 : ℝ) • 1))).toReal = Bμ - C := by
      rw [← EReal.coe_eq_coe_iff, EReal.coe_ennreal_toReal hkl_ne_top, hkl_eq]
    have hkl_zero : klDiv μ (multivariateGaussian 0 ((D / 2 : ℝ) • 1)) = 0 := by
      rw [← ENNReal.ofReal_toReal hkl_ne_top, hkl_toReal]
      exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hBle)
    exact klDiv_eq_zero_iff.mp hkl_zero
  · intro hEq
    rw [hEq]
    exact multivariateDiffEntropy_isotropicGaussian hD

/-- Unconditional base-2 `EReal` form of `gaussianMaxEntropy_of_secondMoment_le`. -/
theorem gaussianMaxEntropy_bits_of_secondMoment_le {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ (ι ⊕ ι))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {D : ℝ} (hD : 0 < D) (hbound : ∫ x, ‖x‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * D) :
    multivariateDiffEntropy μ ≤
      ((((Fintype.card ι : ℝ) * Real.logb 2 (D * Real.pi * Real.exp 1)) * Real.log 2 :
        ℝ) : EReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h := gaussianMaxEntropy_of_secondMoment_le μ hμ hD hbound
  refine h.trans_eq ?_
  rw [EReal.coe_eq_coe_iff]
  simp only [Real.logb]
  field_simp [hlog2]

/-- Base-2 `.toReal / log 2` maximum-entropy inequality guarded against
`multivariateDiffEntropy μ = ⊥`. -/
theorem gaussianMaxEntropy_bits_toReal_le {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ (ι ⊕ ι))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hbot : multivariateDiffEntropy μ ≠ ⊥) {D : ℝ} (hD : 0 < D)
    (hbound : ∫ x, ‖x‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * D) :
    (multivariateDiffEntropy μ).toReal / Real.log 2 ≤
      (Fintype.card ι : ℝ) * Real.logb 2 (D * Real.pi * Real.exp 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := gaussianMaxEntropy_bits_of_secondMoment_le μ hμ hD hbound
  have htoReal : (multivariateDiffEntropy μ).toReal ≤
      ((Fintype.card ι : ℝ) * Real.logb 2 (D * Real.pi * Real.exp 1)) * Real.log 2 := by
    cases hx : multivariateDiffEntropy μ with
    | bot => exact absurd hx hbot
    | top => exact absurd hx (multivariateDiffEntropy_ne_top_of_memLp_two hμ)
    | coe r =>
      rw [hx] at h
      simpa using EReal.coe_le_coe_iff.mp h
  exact (div_le_iff₀ hlog2).mpr htoReal

/-- Base-2 maximum-entropy inequality when `multivariateDiffEntropy μ = ((hU * log 2 : ℝ) : EReal)`.
-/
theorem gaussianMaxEntropy_bits_le_of_eq {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ (ι ⊕ ι))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {hU : ℝ} (hhU : multivariateDiffEntropy μ = ((hU * Real.log 2 : ℝ) : EReal))
    {D : ℝ} (hD : 0 < D) (hbound : ∫ x, ‖x‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * D) :
    hU ≤ (Fintype.card ι : ℝ) * Real.logb 2 (D * Real.pi * Real.exp 1) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h := gaussianMaxEntropy_bits_toReal_le μ hμ
    (by rw [hhU]; exact EReal.coe_ne_bot _) hD hbound
  rwa [hhU, EReal.toReal_coe, mul_div_cancel_right₀ _ hlog2] at h

/-- **Section 4.1 Shannon upper bound (general diffusivity `D > 0`)** (Eq. (47), lines 528–532):
`(hU - E[h_G(S)]) / M ≤ log₂(D / (K ε²))`. -/
theorem shannon_spectralEfficiency_upper_bound {K M N Nc : ℕ} {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P_U : Measure Ω} [IsProbabilityMeasure P_U]
    (e : ιScat N Nc ≃ ι ⊕ ι) (hK : 0 < K) (hM : 0 < M) (hdof : 2 * M = 4 * N + 2 * Nc)
    {μU : Measure (EuclideanSpace ℝ (ι ⊕ ι))} [IsProbabilityMeasure μU] (hμU : MemLp id 2 μU)
    {hU : ℝ} (hhU : multivariateDiffEntropy μU = ((hU * Real.log 2 : ℝ) : EReal))
    {D εSq : ℝ} (hD : 0 < D) (hε : 0 < εSq)
    (hbound : ∫ x, ‖x‖ ^ 2 ∂μU ≤ (M : ℝ) * D)
    {M0 J : Ω → Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (hJ : ∀ ω k, M0 ω k = J ω k * (J ω k)ᴴ) (hdet : ∀ ω k, ‖(J ω k).det‖ = 1)
    (α : Ω → Fin K → ℝ) (D1 D0 : Ω → Matrix (ιMu N) (ιLam N) ℂ)
    (hG_int : Integrable (fun ω ↦ gaussianNoiseEntropyBits
      (Matrix.reindex e e (totalCov εSq (M0 ω) (α ω) (D1 ω) (D0 ω)))) P_U) :
    (hU - ∫ ω, gaussianNoiseEntropyBits
        (Matrix.reindex e e (totalCov εSq (M0 ω) (α ω) (D1 ω) (D0 ω))) ∂P_U) / M ≤
      Real.logb 2 (D / (K * εSq)) := by
  have hcard_ι : Fintype.card ι = M := by
    have h1 : Fintype.card (ιScat N Nc) = 2 * M := by rw [card_ιScat, hdof]
    have h2 : Fintype.card (ιScat N Nc) = 2 * Fintype.card ι := by
      rw [Fintype.card_congr e, Fintype.card_sum, two_mul]
    omega
  have hU_le : hU ≤ (M : ℝ) * Real.logb 2 (D * Real.pi * Real.exp 1) := by
    have h := gaussianMaxEntropy_bits_le_of_eq μU hμU hhU hD (hcard_ι ▸ hbound)
    rwa [hcard_ι] at h
  have hG_pt : ∀ ω, (M : ℝ) * Real.logb 2 ((K : ℝ) * εSq * Real.pi * Real.exp 1) ≤
      gaussianNoiseEntropyBits (Matrix.reindex e e (totalCov εSq (M0 ω) (α ω) (D1 ω) (D0 ω))) :=
    fun ω ↦ gaussianNoiseEntropyBits_totalCov_ge e hK hM hdof hε (hJ ω) (hdet ω) (α ω) (D1 ω)
      (D0 ω)
  have hG_le : (M : ℝ) * Real.logb 2 ((K : ℝ) * εSq * Real.pi * Real.exp 1) ≤
      ∫ ω, gaussianNoiseEntropyBits
        (Matrix.reindex e e (totalCov εSq (M0 ω) (α ω) (D1 ω) (D0 ω))) ∂P_U := by
    have h := integral_mono (integrable_const _) hG_int hG_pt
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsub : (hU - ∫ ω, gaussianNoiseEntropyBits
        (Matrix.reindex e e (totalCov εSq (M0 ω) (α ω) (D1 ω) (D0 ω))) ∂P_U) / M ≤
      Real.logb 2 (D * Real.pi * Real.exp 1) -
        Real.logb 2 ((K : ℝ) * εSq * Real.pi * Real.exp 1) := by
    rw [div_le_iff₀ hMpos]
    linarith [show (Real.logb 2 (D * Real.pi * Real.exp 1) -
        Real.logb 2 ((K : ℝ) * εSq * Real.pi * Real.exp 1)) * M =
      (M : ℝ) * Real.logb 2 (D * Real.pi * Real.exp 1) -
        (M : ℝ) * Real.logb 2 ((K : ℝ) * εSq * Real.pi * Real.exp 1) by ring]
  refine hsub.trans_eq ?_
  rw [← Real.logb_div (by positivity) (by positivity)]
  congr 1
  field_simp [hKpos.ne', hε.ne']

/-- **Section 4.1 Shannon upper bound (unit diffusivity `D = 1` physical specialization)**
(Eq. (47), lines 528–532): under `signalDiffusivity P R B ts = 1`,
`(hU - E[h_G(S)]) / M ≤ log₂(P / (K σ² B))`. -/
theorem shannon_spectralEfficiency_upper_bound_unit {K M N Nc : ℕ} {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P_U : Measure Ω} [IsProbabilityMeasure P_U]
    (e : ιScat N Nc ≃ ι ⊕ ι) (hK : 0 < K) (hM : 0 < M) (hdof : 2 * M = 4 * N + 2 * Nc)
    {μU : Measure (EuclideanSpace ℝ (ι ⊕ ι))} [IsProbabilityMeasure μU] (hμU : MemLp id 2 μU)
    {hU : ℝ} (hhU : multivariateDiffEntropy μU = ((hU * Real.log 2 : ℝ) : EReal))
    {P B σSq R ts : ℝ} (hP : 0 < P) (hB : 0 < B) (hσ : 0 < σSq) (hR : 0 < R) (hts : 0 < ts)
    (hdiff : signalDiffusivity P R B ts = 1)
    (hbound : ∫ x, ‖x‖ ^ 2 ∂μU ≤ (M : ℝ))
    {M0 J : Ω → Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (hJ : ∀ ω k, M0 ω k = J ω k * (J ω k)ᴴ) (hdet : ∀ ω k, ‖(J ω k).det‖ = 1)
    (α : Ω → Fin K → ℝ) (D1 D0 : Ω → Matrix (ιMu N) (ιLam N) ℂ)
    (hG_int : Integrable (fun ω ↦ gaussianNoiseEntropyBits (Matrix.reindex e e
      (totalCov (rescaledNoiseVar σSq R ts) (M0 ω) (α ω) (D1 ω) (D0 ω)))) P_U) :
    (hU - ∫ ω, gaussianNoiseEntropyBits (Matrix.reindex e e
        (totalCov (rescaledNoiseVar σSq R ts) (M0 ω) (α ω) (D1 ω) (D0 ω))) ∂P_U) / M ≤
      Real.logb 2 (P / (K * σSq * B)) := by
  have hε_eq := rescaledNoiseVar_eq_of_signalDiffusivity_eq_one (σSq := σSq) hB hR hts hdiff
  have hε_pos : 0 < rescaledNoiseVar σSq R ts := by rw [hε_eq]; positivity
  have h := shannon_spectralEfficiency_upper_bound e hK hM hdof hμU hhU one_pos hε_pos
    (by simpa using hbound) hJ hdet α D1 D0 hG_int
  refine h.trans_eq ?_
  rw [hε_eq]
  congr 1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  field_simp [hP.ne', hKpos.ne', hσ.ne', hB.ne']

end ShannonUpperBound

/-! ### 3. Section 4.2: Matrix Jensen and Gaussian-Input Lower Bound -/

section GaussianLowerBound

open scoped Matrix.Norms.Frobenius

private lemma continuous_re_det_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun A : Matrix ι ι ℂ ↦ (A.det.re) ^ (Fintype.card ι : ℝ)⁻¹) := by
  have hdet : Continuous (fun A : Matrix ι ι ℂ ↦ A.det) := Continuous.matrix_det continuous_id
  have hre : Continuous (fun A : Matrix ι ι ℂ ↦ A.det.re) := Complex.continuous_re.comp hdet
  exact hre.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Integrability of `ω ↦ Re(det(S ω))^(1/n)` from Frobenius integrability of `S` when `S ≥ 0`
almost everywhere. -/
theorem integrable_re_det_rpow_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Ω → Matrix ι ι ℂ}
    (hS : Integrable S μ) (hpsd : ∀ᵐ ω ∂μ, (S ω).PosSemidef) :
    Integrable (fun ω ↦ ((S ω).det.re) ^ (Fintype.card ι : ℝ)⁻¹) μ := by
  have hae : AEStronglyMeasurable (fun ω ↦ ((S ω).det.re) ^ (Fintype.card ι : ℝ)⁻¹) μ :=
    continuous_re_det_rpow.comp_aestronglyMeasurable hS.aestronglyMeasurable
  refine hS.norm.mono' hae ?_
  filter_upwards [hpsd] with ω hω
  have hnn : 0 ≤ ((S ω).det.re) ^ (Fintype.card ι : ℝ)⁻¹ :=
    Real.rpow_nonneg hω.re_det_nonneg _
  rw [Real.norm_of_nonneg hnn]
  refine (complex_posSemidef_re_det_rpow_le_trace_div_card hω).trans ?_
  have htr : (S ω).trace.re ≤ (Fintype.card ι : ℝ) * ‖S ω‖ := by
    rw [Matrix.trace, Complex.re_sum]
    calc ∑ i : ι, (S ω i i).re
        ≤ ∑ i : ι, ‖S ω i i‖ := Finset.sum_le_sum fun i _ ↦ Complex.re_le_norm _
      _ ≤ ∑ _i : ι, ‖S ω‖ :=
          Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_frobenius_norm (S ω) i i
      _ = (Fintype.card ι : ℝ) * ‖S ω‖ := by simp
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_le_iff₀ hcard).mpr (by linarith)

/-- **Matrix Jensen inequality** under the Frobenius norm:
`E[Re(det(S))^(1/n)] ≤ Re(det(E[S]))^(1/n)` for a.e. positive semidefinite integrable `S`. -/
theorem integral_complex_re_det_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Ω → Matrix ι ι ℂ} (hS : Integrable S μ) (hpsd : ∀ᵐ ω ∂μ, (S ω).PosSemidef) :
    ∫ ω, ((S ω).det.re) ^ (Fintype.card ι : ℝ)⁻¹ ∂μ ≤
      (((∫ ω, S ω ∂μ).det.re) ^ (Fintype.card ι : ℝ)⁻¹) := by
  have _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℝ _
  exact (concaveOn_complex_re_det_rpow (ι := ι)).le_map_integral
    continuous_re_det_rpow.continuousOn isClosed_setOfPred_posSemidef hpsd hS
    (integrable_re_det_rpow_of_integrable hS hpsd)

/-- Combined log-determinant Jensen + Minkowski inequality (`nlse_cap_sub_18_02_25.tex`, lines
540–548): `E[log₂ Re(det S)] ≤ log₂ Re(det E[S])`. -/
theorem integral_logb_re_det_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Ω → Matrix ι ι ℂ} (hS : Integrable S μ) (hpos : ∀ᵐ ω ∂μ, (S ω).PosDef)
    (hlog : Integrable (fun ω ↦ Real.logb 2 ((S ω).det.re)) μ) :
    ∫ ω, Real.logb 2 ((S ω).det.re) ∂μ ≤ Real.logb 2 ((∫ ω, S ω ∂μ).det.re) := by
  have hpsd : ∀ᵐ ω ∂μ, (S ω).PosSemidef := hpos.mono fun _ h ↦ h.posSemidef
  have hrpow_int := integrable_re_det_rpow_of_integrable hS hpsd
  let f : Ω → ℝ := fun ω ↦ ((S ω).det.re) ^ (Fintype.card ι : ℝ)⁻¹
  have hf_pos : ∀ᵐ ω ∂μ, f ω ∈ Set.Ioi (0 : ℝ) :=
    hpos.mono fun ω hω ↦ Real.rpow_pos_of_pos (posDef_re_det_pos hω) _
  have hf_log_eq : (fun ω ↦ Real.logb 2 (f ω)) =ᵐ[μ]
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * Real.logb 2 ((S ω).det.re) :=
    hpos.mono fun ω hω ↦ Real.logb_rpow_eq_mul_logb_of_pos (posDef_re_det_pos hω)
  have hf_log_int : Integrable (fun ω ↦ Real.logb 2 (f ω)) μ :=
    (hlog.const_mul (Fintype.card ι : ℝ)⁻¹).congr hf_log_eq.symm
  have hjensen2 := integral_complex_re_det_rpow_le hS hpsd
  have hint_pos : 0 < ∫ ω, f ω ∂μ := by
    by_contra hle
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ f ω := hf_pos.mono fun _ h ↦ h.le
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hrpow_int).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg_of_ae hnn))
    obtain ⟨ω, hpos_ω, h0_ω⟩ := (hf_pos.and hae0).exists
    exact hpos_ω.ne' h0_ω
  set c : ℝ := ∫ ω, f ω ∂μ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle_ae : (fun ω ↦ Real.logb 2 (f ω)) ≤ᵐ[μ]
      fun ω ↦ (f ω / c - 1) / Real.log 2 + Real.logb 2 c :=
    hf_pos.mono fun ω hω ↦ by
      have h1 : Real.log (f ω / c) ≤ f ω / c - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hω hint_pos)
      rw [Real.log_div hω.ne' hint_pos.ne'] at h1
      have h2 := div_le_div_of_nonneg_right h1 hlog2_pos.le
      simp only [Real.logb, sub_div] at h2 ⊢
      linarith
  have hint_rhs : Integrable (fun ω ↦ (f ω / c - 1) / Real.log 2 + Real.logb 2 c) μ :=
    (((hrpow_int.div_const c).sub (integrable_const 1)).div_const (Real.log 2)).add
      (integrable_const (Real.logb 2 c))
  have hjensen1 : ∫ ω, Real.logb 2 (f ω) ∂μ ≤ Real.logb 2 (∫ ω, f ω ∂μ) := by
    have h := integral_mono_ae hf_log_int hint_rhs hle_ae
    have h_add : ∫ ω, ((f ω / c - 1) / Real.log 2 + Real.logb 2 c) ∂μ =
        ∫ ω, (f ω / c - 1) / Real.log 2 ∂μ + ∫ ω, Real.logb 2 c ∂μ :=
      integral_add (((hrpow_int.div_const c).sub (integrable_const 1)).div_const (Real.log 2))
        (integrable_const _)
    have h_div : ∫ ω, (f ω / c - 1) / Real.log 2 ∂μ =
        (∫ ω, (f ω / c - 1) ∂μ) / Real.log 2 :=
      integral_div _ _
    have h_sub : ∫ ω, (f ω / c - 1) ∂μ = (∫ ω, f ω / c ∂μ) - ∫ ω, (1 : ℝ) ∂μ :=
      integral_sub (hrpow_int.div_const c) (integrable_const 1)
    have h_div_c : ∫ ω, f ω / c ∂μ = (∫ ω, f ω ∂μ) / c :=
      integral_div _ _
    rw [h_add, h_div, h_sub, h_div_c, integral_const, integral_const, probReal_univ, one_smul,
      one_smul] at h
    have hc_ne : c ≠ 0 := hint_pos.ne'
    change ∫ ω, Real.logb 2 (f ω) ∂μ ≤ (c / c - 1) / Real.log 2 + Real.logb 2 c at h
    rw [div_self hc_ne, sub_self, zero_div, zero_add] at h
    exact h
  have hjensen2_log := Real.logb_le_logb_of_le one_lt_two hint_pos hjensen2
  have _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℝ _
  have hmean_psd : (∫ ω, S ω ∂μ).PosSemidef := by
    have hconv : Convex ℝ {A : Matrix ι ι ℂ | A.PosSemidef} := concaveOn_complex_re_det_rpow.1
    exact hconv.integral_mem isClosed_setOfPred_posSemidef hpsd hS
  have hmean_det_pos : 0 < (∫ ω, S ω ∂μ).det.re := by
    have hr_pos : 0 < ((∫ ω, S ω ∂μ).det.re) ^ (Fintype.card ι : ℝ)⁻¹ :=
      lt_of_lt_of_le hint_pos hjensen2
    by_contra hle
    have h0 : (∫ ω, S ω ∂μ).det.re = 0 := le_antisymm (not_lt.mp hle) hmean_psd.re_det_nonneg
    rw [h0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))] at hr_pos
    exact lt_irrefl 0 hr_pos
  rw [Real.logb_rpow_eq_mul_logb_of_pos hmean_det_pos] at hjensen2_log
  rw [integral_congr_ae hf_log_eq, integral_const_mul] at hjensen1
  have hinv_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact le_of_mul_le_mul_left (hjensen1.trans hjensen2_log) hinv_pos

/-- Expected Gaussian noise entropy upper bound `E[h_G(S)] ≤ h_G(E[S])`. -/
theorem integral_gaussianNoiseEntropyBits_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Ω → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hS : Integrable S μ) (hpos : ∀ᵐ ω ∂μ, (S ω).PosDef)
    (hlog : Integrable (fun ω ↦ Real.logb 2 ((S ω).det.re)) μ) :
    ∫ ω, gaussianNoiseEntropyBits (S ω) ∂μ ≤
      gaussianNoiseEntropyBits (∫ ω, S ω ∂μ) := by
  simp_rw [gaussianNoiseEntropyBits_eq]
  rw [integral_add (hlog.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  linarith [integral_logb_re_det_le hS hpos hlog]

/-- **Section 4.2 Gaussian-input lower bound** (repaired Eq. (49), lines 550–554,
without the spurious `1 / 2` factor on `log₂(P / (K B σ²))`):
`log₂(P / (K B σ²)) - (1 / (2 M)) log₂ Re(det((1 / K) ∑ E[M_k])) ≤ (hU_gauss - E[h_G(S)]) / M`.
When `Nc = 0` (`2 M = 4 N`), the penalty coefficient `(2 M)⁻¹` equals `(4 N)⁻¹`. -/
theorem gaussianLowerBound_se_le {K M N Nc : ℕ} {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P_U : Measure Ω} [IsProbabilityMeasure P_U]
    (e : ιScat N Nc ≃ ι ⊕ ι) (hK : 0 < K) (hM : 0 < M) (hdof : 2 * M = 4 * N + 2 * Nc)
    {P B σSq R ts : ℝ} (hP : 0 < P) (hB : 0 < B) (hσ : 0 < σSq) (hR : 0 < R) (hts : 0 < ts)
    (hdiff : signalDiffusivity P R B ts = 1)
    (M0 : Ω → Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (α : Ω → Fin K → ℝ) (D1 D0 : Ω → Matrix (ιMu N) (ιLam N) ℂ)
    (hM0 : ∀ᵐ ω ∂P_U, ∀ k, (M0 ω k).PosDef)
    (hMk : ∀ k, Integrable (fun ω ↦ ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω)) P_U)
    (hlog : Integrable (fun ω ↦ Real.logb 2 ((totalCov (rescaledNoiseVar σSq R ts)
      (M0 ω) (α ω) (D1 ω) (D0 ω)).det.re)) P_U) :
    let εSq := rescaledNoiseVar σSq R ts
    let M_avg : Matrix (ιScat N Nc) (ιScat N Nc) ℂ :=
      (K : ℝ)⁻¹ • ∑ k : Fin K, ∫ ω, ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω) ∂P_U
    let hU_gauss : ℝ := (M : ℝ) * Real.logb 2 (Real.pi * Real.exp 1)
    Real.logb 2 (P / (K * B * σSq)) - (2 * M : ℝ)⁻¹ * Real.logb 2 (M_avg.det.re) ≤
      (hU_gauss - ∫ ω, gaussianNoiseEntropyBits (Matrix.reindex e e
        (totalCov εSq (M0 ω) (α ω) (D1 ω) (D0 ω))) ∂P_U) / M := by
  intro εSq M_avg hU_gauss
  have hcard_scat : Fintype.card (ιScat N Nc) = 2 * M := by rw [card_ιScat, hdof]
  have hcard_ι : Fintype.card ι = M := by
    have h2 : Fintype.card (ιScat N Nc) = 2 * Fintype.card ι := by
      rw [Fintype.card_congr e, Fintype.card_sum, two_mul]
    omega
  have hNE_scat : Nonempty (ιScat N Nc) := Fintype.card_pos_iff.mp (by rw [hcard_scat]; omega)
  have hε_eq : εSq = σSq * B / P :=
    rescaledNoiseVar_eq_of_signalDiffusivity_eq_one hB hR hts hdiff
  have hε_pos : 0 < εSq := by rw [hε_eq]; positivity
  let S_of : Ω → Matrix (ιScat N Nc) (ιScat N Nc) ℂ :=
    fun ω ↦ totalCov εSq (M0 ω) (α ω) (D1 ω) (D0 ω)
  have hsum_int : Integrable (fun ω ↦ ∑ k : Fin K,
      ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω)) P_U :=
    (integrable_finsetSum Finset.univ fun k _ ↦ (hMk k).norm).mono'
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hMk k).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ norm_sum_le _ _)
  have hS_int : Integrable S_of P_U := by
    have hsmul : Integrable (fun ω ↦ εSq • ∑ k : Fin K,
        ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω)) P_U :=
      (hsum_int.norm.const_mul ‖εSq‖).mono'
        ((continuous_const_smul εSq).comp_aestronglyMeasurable hsum_int.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ (norm_smul εSq _).le)
    refine hsmul.congr (Eventually.of_forall fun ω ↦ ?_)
    ext i j; simp [S_of, totalCov_def, Complex.real_smul]
  have hS_pos : ∀ᵐ ω ∂P_U, (S_of ω).PosDef := hM0.mono fun ω hω ↦
    posDef_totalCov hK hε_pos hω (α ω) (D1 ω) (D0 ω)
  have hlog_le := integral_logb_re_det_le hS_int hS_pos hlog
  have hS_mean : ∫ ω, S_of ω ∂P_U = ((K : ℝ) * εSq : ℂ) • M_avg := by
    have h1 : ∀ ω, S_of ω =
        εSq • ∑ k : Fin K, ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω) := by
      intro ω; ext i j; simp [S_of, totalCov_def, Complex.real_smul]
    simp_rw [h1, integral_smul, integral_finsetSum _ fun k _ ↦ hMk k]
    dsimp only [M_avg]
    have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; field_simp [hKpos]
  have hM_avg_pos : M_avg.PosDef := by
    have hsum_pos : ∀ᵐ ω ∂P_U,
        (∑ k : Fin K, ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω)).PosDef :=
      hM0.mono fun ω hω ↦ Matrix.posDef_sum ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        fun k _ ↦ (posDef_ampCov (M0 ω k) _).mpr (hω k)
    have hmean_pos : (∫ ω, ∑ k : Fin K,
        ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω) ∂P_U).PosDef := by
      have _ : CompleteSpace (Matrix (ιScat N Nc) (ιScat N Nc) ℂ) := FiniteDimensional.completeSpace
        ℝ _
      have hconv := (concaveOn_complex_re_det_rpow (ι := ιScat N Nc)).1
      have hpsd : (∫ ω, ∑ k : Fin K,
          ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω) ∂P_U).PosSemidef :=
        hconv.integral_mem isClosed_setOfPred_posSemidef
          (hsum_pos.mono fun _ h ↦ h.posSemidef) hsum_int
      have hS_mean_pos : (∫ ω, S_of ω ∂P_U).PosDef := by
        have hr_pos : 0 < ∫ ω, ((S_of ω).det.re) ^ (Fintype.card (ιScat N Nc) : ℝ)⁻¹ ∂P_U := by
          have hr_int := integrable_re_det_rpow_of_integrable hS_int
            (hS_pos.mono fun _ h ↦ h.posSemidef)
          have hae_pos : ∀ᵐ ω ∂P_U,
              0 < ((S_of ω).det.re) ^ (Fintype.card (ιScat N Nc) : ℝ)⁻¹ :=
            hS_pos.mono fun _ h ↦ Real.rpow_pos_of_pos (posDef_re_det_pos h) _
          by_contra hle
          have hnn : ∀ᵐ ω ∂P_U,
              0 ≤ ((S_of ω).det.re) ^ (Fintype.card (ιScat N Nc) : ℝ)⁻¹ :=
            hae_pos.mono fun _ h ↦ h.le
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hr_int).mp
            (le_antisymm (not_lt.mp hle) (integral_nonneg_of_ae hnn))
          obtain ⟨ω, hpos_ω, h0_ω⟩ := (hae_pos.and hae0).exists
          exact hpos_ω.ne' h0_ω
        have hmean_psd := hconv.integral_mem isClosed_setOfPred_posSemidef
          (hS_pos.mono fun _ h ↦ h.posSemidef) hS_int
        have hr_le := lt_of_lt_of_le hr_pos
          (integral_complex_re_det_rpow_le hS_int (hS_pos.mono fun _ h ↦ h.posSemidef))
        have hne0 : (∫ ω, S_of ω ∂P_U).det ≠ 0 := by
          intro h0
          rw [h0, Complex.zero_re, Real.zero_rpow (inv_ne_zero
            (Nat.cast_ne_zero.mpr (by rw [hcard_scat]; omega)))] at hr_le
          exact lt_irrefl 0 hr_le
        exact hmean_psd.posDef_iff_det_ne_zero.mpr hne0
      have hsum_eq : ∫ ω, ∑ k : Fin K, ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω) ∂P_U =
          εSq⁻¹ • ∫ ω, S_of ω ∂P_U := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        ext i j
        simp [S_of, totalCov_def, Complex.real_smul, hε_pos.ne']
      rw [hsum_eq, show εSq⁻¹ • ∫ ω, S_of ω ∂P_U = ((εSq⁻¹ : ℝ) : ℂ) • ∫ ω, S_of ω ∂P_U from by
        ext i j; simp [Complex.real_smul]]
      exact hS_mean_pos.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hε_pos))
    dsimp only [M_avg]
    rw [integral_finsetSum _ fun k _ ↦ hMk k] at hmean_pos
    rw [show (K : ℝ)⁻¹ • ∑ k : Fin K, ∫ ω, ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω) ∂P_U =
        (((K : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ k : Fin K, ∫ ω, ampCov (M0 ω k) ((α ω k : ℂ) • D1 ω + D0 ω) ∂P_U from
      by ext i j; simp [Complex.real_smul]]
    exact hmean_pos.smul (Complex.zero_lt_real.mpr (inv_pos.mpr (Nat.cast_pos.mpr hK)))
  have hdet_mean : (∫ ω, S_of ω ∂P_U).det.re = ((K : ℝ) * εSq) ^ (2 * M) * M_avg.det.re := by
    rw [hS_mean, Matrix.det_smul, hcard_scat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hM_avg_det_pos : 0 < M_avg.det.re := posDef_re_det_pos hM_avg_pos
  have hlog_mean : Real.logb 2 ((∫ ω, S_of ω ∂P_U).det.re) =
      (2 * M : ℝ) * Real.logb 2 ((K : ℝ) * εSq) + Real.logb 2 (M_avg.det.re) := by
    rw [hdet_mean, Real.logb_mul (pow_ne_zero _ (mul_pos hKpos hε_pos).ne') hM_avg_det_pos.ne',
      Real.logb_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hG_int_eq : ∫ ω, gaussianNoiseEntropyBits (Matrix.reindex e e (S_of ω)) ∂P_U =
      2⁻¹ * ∫ ω, Real.logb 2 ((S_of ω).det.re) ∂P_U +
        (M : ℝ) * Real.logb 2 (Real.pi * Real.exp 1) := by
    simp_rw [gaussianNoiseEntropyBits_eq, Matrix.det_reindex_self, hcard_ι]
    rw [integral_add (hlog.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hG_int_eq]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : Real.logb 2 (P / (K * B * σSq)) = -Real.logb 2 ((K : ℝ) * εSq) := by
    rw [hε_eq, ← Real.logb_inv]
    congr 1
    field_simp [hKpos.ne', hσ.ne', hB.ne', hP.ne']
  rw [h1]
  have h2 : (hU_gauss - (2⁻¹ * ∫ ω, Real.logb 2 ((S_of ω).det.re) ∂P_U +
        (M : ℝ) * Real.logb 2 (Real.pi * Real.exp 1))) / M =
      -(2 * M : ℝ)⁻¹ * ∫ ω, Real.logb 2 ((S_of ω).det.re) ∂P_U := by
    dsimp only [hU_gauss]
    field_simp [hMpos.ne']
    ring
  rw [h2]
  have h3 : -(2 * M : ℝ)⁻¹ * Real.logb 2 ((∫ ω, S_of ω ∂P_U).det.re) ≤
      -(2 * M : ℝ)⁻¹ * ∫ ω, Real.logb 2 ((S_of ω).det.re) ∂P_U := by
    have hle := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * M))
    linarith
  refine le_trans ?_ h3
  rw [hlog_mean]
  field_simp [hMpos.ne']
  ring_nf; exact le_rfl

/-- Erratum witness for Eq. (49) (line 553, Section 4.2, `arXiv:2502.17702v1`):
the paper's `1 / 2 * log₂(P / (K B σ²))` disagrees with `log₂(P / (K B σ²))` whenever
`P ≠ K B σ²`. -/
theorem gaussianLowerBound_erratum_ne {P K B σSq : ℝ}
    (hP : 0 < P) (hK : 0 < K) (hB : 0 < B) (hσ : 0 < σSq) (hne : P ≠ K * B * σSq) :
    2⁻¹ * Real.logb 2 (P / (K * B * σSq)) ≠ Real.logb 2 (P / (K * B * σSq)) := by
  have hdiv_ne : P / (K * B * σSq) ≠ 1 := by
    intro h1
    exact hne ((div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hK.ne' hB.ne') hσ.ne')).mp h1)
  have hlog_ne : Real.logb 2 (P / (K * B * σSq)) ≠ 0 := by
    intro h0
    have hlog0 : Real.log (P / (K * B * σSq)) = 0 := by
      rw [Real.logb, div_eq_zero_iff] at h0
      exact h0.resolve_right (Real.log_pos one_lt_two).ne'
    have hpos : 0 < P / (K * B * σSq) := by positivity
    exact hdiv_ne ((Real.log_eq_zero.mp hlog0).resolve_left hpos.ne' |>.resolve_right
      (by linarith))
  intro heq
  apply hlog_ne
  linarith

end GaussianLowerBound

/-! ### 4. Sections 5 and 6: Spectral Efficiency, Single-Amplifier Invariance, and Asymptotics -/

section AsymptoticAnalysis

private lemma gordonHausD1_eq {N : ℕ} (Δlam : Matrix (Fin N) (Fin N) ℂ) :
    gordonHausD1 Δlam = Matrix.fromBlocks (I • Δlam) 0 0 ((-I) • Δlam.map star) :=
  gordonHausD1_def Δlam

private lemma noPropReducedCov_eq {N : ℕ} (K : ℕ) (εSq : ℝ) (M0 : Matrix (ιSol N) (ιSol N) ℂ)
    (D1 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) :
    noPropReducedCov K εSq M0 D1 Ls = ((K : ℝ) * εSq : ℂ) •
      Matrix.fromBlocks M0.toBlocks₁₁ M0.toBlocks₁₂ M0.toBlocks₂₁
        (M0.toBlocks₂₂ + (gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)) :=
  noPropReducedCov_def K εSq M0 D1 Ls

/-- Spectral efficiency (in bits per complex degree of freedom) associated with a `2M × 2M`
noise covariance matrix `S : Matrix κ κ ℂ` under unit signal diffusivity `D = 1`:
`(M log₂(π e) - h_G(S)) / M`. -/
noncomputable def solSpectralEfficiency {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℂ) : ℝ :=
  let M : ℝ := (Fintype.card κ : ℝ) / 2
  (M * Real.logb 2 (Real.pi * Real.exp 1) -
    (2⁻¹ * Real.logb 2 (S.det).re + M * Real.logb 2 (Real.pi * Real.exp 1))) / M

/-- Simplified formula `solSpectralEfficiency S = -(Fintype.card κ : ℝ)⁻¹ * log₂(Re(det S))`. -/
theorem solSpectralEfficiency_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℂ) :
    solSpectralEfficiency S = -(Fintype.card κ : ℝ)⁻¹ * Real.logb 2 (S.det).re := by
  dsimp only [solSpectralEfficiency]
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · simp [h0]
  · have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp [hne]; ring

/-- Connection between `solSpectralEfficiency` and `gaussianNoiseEntropyBits` under any
splitting `e : κ ≃ ι ⊕ ι`. -/
theorem solSpectralEfficiency_eq_of_equiv {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (e : κ ≃ ι ⊕ ι) (S : Matrix κ κ ℂ) :
    solSpectralEfficiency S = ((Fintype.card ι : ℝ) * Real.logb 2 (Real.pi * Real.exp 1) -
      gaussianNoiseEntropyBits (Matrix.reindex e e S)) / (Fintype.card ι : ℝ) := by
  have hcard : Fintype.card κ = 2 * Fintype.card ι := by
    rw [Fintype.card_congr e, Fintype.card_sum, two_mul]
  rw [solSpectralEfficiency_eq, gaussianNoiseEntropyBits_eq, Matrix.det_reindex_self, hcard]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    push_cast; field_simp [hne]; ring

/-- Exact spectral-efficiency invariance under the Section 6 mean-shear reduction
(Eq. (54), lines 663–676): `solSpectralEfficiency (noPropTotalCov ...) =
solSpectralEfficiency (noPropReducedCov ...)` for `0 < K`. -/
theorem solSpectralEfficiency_noPropTotalCov_eq_reduced {K N : ℕ} (hK : 0 < K) (εSq : ℝ)
    (M0 : Matrix (ιSol N) (ιSol N) ℂ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) :
    solSpectralEfficiency (noPropTotalCov K εSq M0 D1 D0 Ls) =
      solSpectralEfficiency (noPropReducedCov K εSq M0 D1 Ls) := by
  rw [solSpectralEfficiency_eq, solSpectralEfficiency_eq, det_noPropTotalCov_eq_reduced hK]

/-- Single-amplifier invariance (`K = 1`): `solSpectralEfficiency (noPropTotalCov 1 εSq ...)`
equals `solSpectralEfficiency (εSq • M0)`, independent of `D1`, `D0`, and `Ls`. -/
theorem solSpectralEfficiency_noPropTotalCov_one {N : ℕ} (εSq : ℝ)
    (M0 : Matrix (ιSol N) (ιSol N) ℂ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) :
    solSpectralEfficiency (noPropTotalCov 1 εSq M0 D1 D0 Ls) =
      solSpectralEfficiency ((εSq : ℂ) • M0) := by
  rw [solSpectralEfficiency_noPropTotalCov_eq_reduced Nat.one_pos]
  have hvar : gordonHausVariance 1 Ls = 0 := by rw [gordonHausVariance_def]; norm_num
  have hred : noPropReducedCov 1 εSq M0 D1 Ls = (εSq : ℂ) • M0 := by
    rw [noPropReducedCov_eq, hvar, Complex.ofReal_zero, zero_smul, add_zero,
      Matrix.fromBlocks_toBlocks, Nat.cast_one, Complex.ofReal_one, one_mul]
  rw [hred]

/-- Single-amplifier unit-determinant specialization (`K = 1`, `0 < N`, `0 < ε^2`, `M0.PosDef`,
`det M0 = 1`): `solSpectralEfficiency` equals `log₂(ε⁻²)`. -/
theorem solSpectralEfficiency_noPropTotalCov_one_of_det_one {N : ℕ} (hN : 0 < N)
    {εSq : ℝ} (hε : 0 < εSq) {M0 : Matrix (ιSol N) (ιSol N) ℂ} (hM0 : M0.PosDef)
    (hdet : M0.det = 1) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) :
    solSpectralEfficiency (noPropTotalCov 1 εSq M0 D1 D0 Ls) = Real.logb 2 εSq⁻¹ := by
  have hM0_re_pos : 0 < M0.det.re := posDef_re_det_pos hM0
  rw [solSpectralEfficiency_noPropTotalCov_one, solSpectralEfficiency_eq, card_ιSol,
    Matrix.det_smul, card_ιSol, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Real.logb_mul (pow_ne_zero _ hε.ne') hM0_re_pos.ne', hdet, Complex.one_re,
    Real.logb_one, add_zero, Real.logb_pow, Real.logb_inv]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast; field_simp [hNne]

/-- Exact spectral-efficiency identity for Eq. (53) (lines 657–660, omitting Gordon–Haus terms). -/
theorem solSpectralEfficiency_noGHMeanCov_eq {K N Nc : ℕ} (hK : 0 < K) (hpos : 0 < 2 * N + Nc)
    {εSq : ℝ} (hε : 0 < εSq) {M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (hM0 : ∀ k, (M0 k).PosDef) :
    solSpectralEfficiency (noGHMeanCov εSq M0) = Real.logb 2 εSq⁻¹ -
      (4 * N + 2 * Nc : ℝ)⁻¹ * Real.logb 2 ((∑ k : Fin K, M0 k).det.re) := by
  have hsum_pos : (∑ k : Fin K, M0 k).PosDef :=
    Matrix.posDef_sum ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ hM0 k
  have hdet_pos : 0 < (∑ k : Fin K, M0 k).det.re := posDef_re_det_pos hsum_pos
  have hcard : Fintype.card (ιScat N Nc) = 4 * N + 2 * Nc := card_ιScat N Nc
  rw [solSpectralEfficiency_eq, noGHMeanCov_def, Matrix.det_smul, hcard,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Real.logb_mul (pow_ne_zero _ hε.ne') hdet_pos.ne', Real.logb_pow, Real.logb_inv]
  have hne : (4 * (N : ℝ) + 2 * (Nc : ℝ)) ≠ 0 := by
    have : 0 < 2 * N + Nc := hpos
    exact_mod_cast (by omega : 4 * N + 2 * Nc ≠ 0)
  push_cast; field_simp [hne]; ring

/-- Without the Gordon–Haus effect (Eq. (53), lines 657–660), even when `M0 P k` varies with input
power `P`, the spectral efficiency grows to `+∞` as `P → +∞` whenever the normalized
log-determinant `(4 N + 2 N_c)⁻¹ log₂ Re(det ∑_k M0(P)_k)` grows strictly sublinearly in
`log₂ P` (`≤ θ log₂ P + C` with `θ < 1`). -/
theorem tendsto_solSpectralEfficiency_noGHMeanCov_atTop_of_sublinear_log_det {K N Nc : ℕ}
    (hK : 0 < K) (hpos : 0 < 2 * N + Nc) {β₂ γ B σSq : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ)
    (hB : 0 < B) (hσ : 0 < σSq)
    {M0 : ℝ → Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (hM0 : ∀ᶠ P in atTop, ∀ k, (M0 P k).PosDef)
    {θ C : ℝ} (hθ : θ < 1)
    (hdet : ∀ᶠ P in atTop,
      (4 * N + 2 * Nc : ℝ)⁻¹ * Real.logb 2 ((∑ k : Fin K, M0 P k).det.re) ≤
        θ * Real.logb 2 P + C) :
    Tendsto (fun P : ℝ ↦ solSpectralEfficiency (noGHMeanCov
        (rescaledNoiseVar σSq (canonicalAmpScale β₂ γ P B) (canonicalTimeScale β₂ γ P B))
        (M0 P)))
      atTop atTop := by
  have hlog_top : Tendsto (fun P : ℝ ↦ Real.logb 2 P) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (Real.log_pos one_lt_two)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hlin_top : Tendsto (fun P : ℝ ↦
      (1 - θ) * Real.logb 2 P + (-Real.logb 2 (σSq * B) - C)) atTop atTop :=
    (hlog_top.const_mul_atTop h1θ).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin_top
  filter_upwards [eventually_gt_atTop (0 : ℝ), hM0, hdet] with P hP hM0_P hdet_P
  obtain ⟨hts, hR, _, _, _, hdiff⟩ := canonical_scaling_satisfies hβ₂ hγ hP hB
  have hε_eq := rescaledNoiseVar_eq_of_signalDiffusivity_eq_one (σSq := σSq) hB hR hts hdiff
  have hε_pos : 0 < rescaledNoiseVar σSq (canonicalAmpScale β₂ γ P B)
      (canonicalTimeScale β₂ γ P B) := by rw [hε_eq]; positivity
  rw [solSpectralEfficiency_noGHMeanCov_eq hK hpos hε_pos hM0_P, hε_eq, inv_div,
    Real.logb_div hP.ne' (mul_pos hσ hB).ne']
  linarith

/-- Specialization of `tendsto_solSpectralEfficiency_noGHMeanCov_atTop_of_sublinear_log_det`
when `Re(det ∑_k M0(P)_k)` is uniformly bounded above by a constant `C` for large `P`. -/
theorem tendsto_solSpectralEfficiency_noGHMeanCov_atTop_of_det_le {K N Nc : ℕ}
    (hK : 0 < K) (hpos : 0 < 2 * N + Nc) {β₂ γ B σSq : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ)
    (hB : 0 < B) (hσ : 0 < σSq)
    {M0 : ℝ → Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (hM0 : ∀ᶠ P in atTop, ∀ k, (M0 P k).PosDef)
    {C : ℝ} (hdet : ∀ᶠ P in atTop, (∑ k : Fin K, M0 P k).det.re ≤ C) :
    Tendsto (fun P : ℝ ↦ solSpectralEfficiency (noGHMeanCov
        (rescaledNoiseVar σSq (canonicalAmpScale β₂ γ P B) (canonicalTimeScale β₂ γ P B))
        (M0 P)))
      atTop atTop := by
  refine tendsto_solSpectralEfficiency_noGHMeanCov_atTop_of_sublinear_log_det
    hK hpos hβ₂ hγ hB hσ hM0 (θ := 0) (C := (4 * N + 2 * Nc : ℝ)⁻¹ * Real.logb 2 C)
    zero_lt_one ?_
  filter_upwards [hM0, hdet] with P hM0_P hdet_P
  have hsum_pos : (∑ k : Fin K, M0 P k).PosDef :=
    Matrix.posDef_sum ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ hM0_P k
  have hdet_pos : 0 < (∑ k : Fin K, M0 P k).det.re := posDef_re_det_pos hsum_pos
  have hlog_le : Real.logb 2 ((∑ k : Fin K, M0 P k).det.re) ≤ Real.logb 2 C :=
    Real.logb_le_logb_of_le one_lt_two hdet_pos hdet_P
  have hinv_nn : (0 : ℝ) ≤ (4 * N + 2 * Nc : ℝ)⁻¹ := by positivity
  simpa using mul_le_mul_of_nonneg_left hlog_le hinv_nn

/-- Without the Gordon–Haus effect (Eq. (53), lines 657–660), the spectral efficiency grows to `+∞`
as input power `P → +∞`. -/
theorem tendsto_solSpectralEfficiency_noGHMeanCov_atTop {K N Nc : ℕ} (hK : 0 < K)
    (hpos : 0 < 2 * N + Nc) {β₂ γ B σSq : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hB : 0 < B)
    (hσ : 0 < σSq) {M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ} (hM0 : ∀ k, (M0 k).PosDef) :
    Tendsto (fun P : ℝ ↦ solSpectralEfficiency (noGHMeanCov
        (rescaledNoiseVar σSq (canonicalAmpScale β₂ γ P B) (canonicalTimeScale β₂ γ P B)) M0))
      atTop atTop :=
  tendsto_solSpectralEfficiency_noGHMeanCov_atTop_of_det_le hK hpos hβ₂ hγ hB hσ
    (Eventually.of_forall fun _ ↦ hM0)
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- Small-distance (`L_s → 0`) limit of `solSpectralEfficiency (noPropTotalCov ...)`, recovering
the linear channel scaling `log₂((K ε²)⁻¹)` plus the initial Jacobian term. -/
theorem tendsto_solSpectralEfficiency_noPropTotalCov_Ls_zero {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    {εSq : ℝ} (hε : 0 < εSq) {M0 : Matrix (ιSol N) (ιSol N) ℂ} (hM0 : M0.PosDef)
    (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    Tendsto (fun Ls : ℝ ↦ solSpectralEfficiency (noPropTotalCov K εSq M0 D1 D0 Ls)) (𝓝 0)
      (𝓝 (Real.logb 2 ((K * εSq)⁻¹) - (4 * N : ℝ)⁻¹ * Real.logb 2 (M0.det.re))) := by
  have hA : M0.toBlocks₁₁.PosDef := hM0.submatrix Sum.inl_injective
  let A := M0.toBlocks₁₁
  let B₂₁ := M0.toBlocks₂₁
  let B₂₂ := M0.toBlocks₂₂
  let S_schur : Matrix (ιMu N) (ιMu N) ℂ := B₂₂ - B₂₁ * A⁻¹ * B₂₁ᴴ
  let G : Matrix (ιMu N) (ιMu N) ℂ := D1 * A * D1ᴴ
  have hdet_eq (Ls : ℝ) : (noPropTotalCov K εSq M0 D1 D0 Ls).det.re =
      ((K : ℝ) * εSq) ^ (4 * N) *
        (A.det * (S_schur + (gordonHausVariance K Ls : ℂ) • G).det).re := by
    rw [det_noPropTotalCov_eq_reduced hK,
      det_noPropReducedCov_schur M0 εSq D1 Ls hM0.isHermitian hA]
    dsimp only [A, B₂₁, B₂₂, S_schur, G]
    rw [mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hf_cont : Continuous (fun Ls : ℝ ↦ (noPropTotalCov K εSq M0 D1 D0 Ls).det.re) := by
    have hpoly : Continuous (fun Ls : ℝ ↦
        (S_schur + (gordonHausVariance K Ls : ℂ) • G).det) := by
      refine Continuous.matrix_det (continuous_const.add ?_)
      have hvr : Continuous (fun Ls : ℝ ↦ gordonHausVariance K Ls) := by
        simp_rw [gordonHausVariance_def]
        exact continuous_const.mul (continuous_pow 2)
      have hvar_cont : Continuous (fun Ls : ℝ ↦ (gordonHausVariance K Ls : ℂ)) :=
        Complex.continuous_ofReal.comp hvr
      exact hvar_cont.smul continuous_const
    have hfull : Continuous (fun Ls : ℝ ↦ ((K : ℝ) * εSq) ^ (4 * N) *
        (A.det * (S_schur + (gordonHausVariance K Ls : ℂ) • G).det).re) :=
      continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hpoly))
    exact hfull.congr fun Ls ↦ (hdet_eq Ls).symm
  have h0_eq : (noPropTotalCov K εSq M0 D1 D0 0).det.re =
      ((K : ℝ) * εSq) ^ (4 * N) * M0.det.re := by
    rw [det_noPropTotalCov_eq_reduced hK]
    have hred0 : noPropReducedCov K εSq M0 D1 0 = ((K : ℝ) * εSq : ℂ) • M0 := by
      rw [noPropReducedCov_eq]
      have hvar0 : gordonHausVariance K 0 = 0 := by rw [gordonHausVariance_def]; simp
      rw [hvar0, Complex.ofReal_zero, zero_smul, add_zero, Matrix.fromBlocks_toBlocks]
    rw [hred0, Matrix.det_smul, card_ιSol, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
  have h0_pos : 0 < (noPropTotalCov K εSq M0 D1 D0 0).det.re := by
    rw [h0_eq]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    exact mul_pos (pow_pos (mul_pos hKpos hε) _) (posDef_re_det_pos hM0)
  have hSE_cont : ContinuousAt
      (fun Ls : ℝ ↦ solSpectralEfficiency (noPropTotalCov K εSq M0 D1 D0 Ls)) 0 := by
    have hcon : (fun Ls : ℝ ↦ solSpectralEfficiency (noPropTotalCov K εSq M0 D1 D0 Ls)) =
        fun Ls ↦ -(4 * N : ℝ)⁻¹ * (Real.log ((noPropTotalCov K εSq M0 D1 D0 Ls).det.re) /
          Real.log 2) := by
      ext Ls; rw [solSpectralEfficiency_eq, card_ιSol]; simp [Real.logb]
    rw [hcon]
    have hlog_at : ContinuousAt
        (fun Ls : ℝ ↦ Real.log ((noPropTotalCov K εSq M0 D1 D0 Ls).det.re)) 0 :=
      (Real.continuousAt_log h0_pos.ne').tendsto.comp hf_cont.continuousAt.tendsto
    exact continuousAt_const.mul (hlog_at.div_const _)
  have hval : solSpectralEfficiency (noPropTotalCov K εSq M0 D1 D0 0) =
      Real.logb 2 ((K * εSq)⁻¹) - (4 * N : ℝ)⁻¹ * Real.logb 2 (M0.det.re) := by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [solSpectralEfficiency_eq, card_ιSol, h0_eq,
      Real.logb_mul (pow_ne_zero _ (mul_pos hKpos hε).ne') (posDef_re_det_pos hM0).ne',
      Real.logb_pow, Real.logb_inv]
    push_cast; field_simp [hNne]; ring
  simpa [hval] using hSE_cont.tendsto

/-- Gordon–Haus block determinant identity:
`Re(det (D₁ A D₁ᴴ)) = ‖det Δ_λ‖^4 * Re(det A)` for `D₁ = gordonHausD1 Δlam`. -/
theorem det_gordonHausD1_mul_conjTranspose {N : ℕ} (Δlam : Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (ιLam N) (ιLam N) ℂ) :
    (gordonHausD1 Δlam * A * (gordonHausD1 Δlam)ᴴ).det.re = ‖Δlam.det‖ ^ 4 * A.det.re := by
  have hd : (gordonHausD1 Δlam).det = ((‖Δlam.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [gordonHausD1_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul,
      Fintype.card_fin]
    have hstar : (Δlam.map (star : ℂ → ℂ)).det = star Δlam.det := by
      change (Complex.conjAe.toRingHom.mapMatrix Δlam).det = star Δlam.det
      rw [← RingHom.map_det]; rfl
    rw [hstar, show (I ^ N * Δlam.det) * ((-I) ^ N * star Δlam.det) =
        (I * (-I)) ^ N * (Δlam.det * star Δlam.det) by ring,
      show I * (-I) = (1 : ℂ) by rw [mul_neg, Complex.I_mul_I, neg_neg],
      one_pow, one_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hd, Complex.star_def,
    Complex.conj_ofReal, show (((‖Δlam.det‖ ^ 2 : ℝ) : ℂ) * A.det * ((‖Δlam.det‖ ^ 2 : ℝ) : ℂ)) =
      ((‖Δlam.det‖ ^ 4 : ℝ) : ℂ) * A.det by push_cast; ring,
    Complex.re_ofReal_mul]

private lemma posDef_schur_complement {α β : Type*} [Fintype α] [DecidableEq α] [Finite β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hM : M.PosDef) :
    (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).PosDef := by
  let _ := Fintype.ofFinite β
  classical
  have hA : M.toBlocks₁₁.PosDef := hM.submatrix Sum.inl_injective
  have hHerm : M.IsHermitian := hM.isHermitian
  have h12 : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
    ext i j
    simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply] using
      (congr_fun (congr_fun hHerm.eq (Sum.inr i)) (Sum.inl j)).symm
  have hM_eq : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ := by
    rw [← h12]; exact (Matrix.fromBlocks_toBlocks M).symm
  have hpsd : (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).PosSemidef := by
    rw [h12]
    have hM' := hM.posSemidef
    rw [hM_eq] at hM'
    exact hM'.schur_complement₁₁ hA.inv.isHermitian (by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
        Matrix.one_mul])
  let _ : Invertible M.toBlocks₁₁ := hA.isUnit.invertible
  have hdet_eq : M.det = M.toBlocks₁₁.det *
      (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have hdet_ne : (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_eq
    exact hM.det_pos.ne' hdet_eq
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet_ne

/-- **Section 6 high-power Gordon–Haus asymptotic limit**: for `K ≥ 2`, `0 < N`, invertible `Δlam`,
and `M0.PosDef`, `SE(P) + log₂ P` converges to a finite constant as `P → +∞` (incorporating the
exact `2` factor in `L_s = L (γ P)² / (2 β₂ B²)` omitted in line 678 of `arXiv:2502.17702v1`). -/
theorem tendsto_solSpectralEfficiency_noPropTotalCov_add_logb_atTop {K N : ℕ} (hK : 2 ≤ K)
    (hN : 0 < N) {L β₂ γ B σSq : ℝ} (hL : 0 < L) (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hB : 0 < B)
    (hσ : 0 < σSq) {Δlam : Matrix (Fin N) (Fin N) ℂ} (hΔ : IsUnit Δlam)
    {M0 : Matrix (ιSol N) (ιSol N) ℂ} (hM0 : M0.PosDef) (D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    Tendsto
      (fun P : ℝ ↦ solSpectralEfficiency (noPropTotalCov K
        (rescaledNoiseVar σSq (canonicalAmpScale β₂ γ P B) (canonicalTimeScale β₂ γ P B))
        M0 (gordonHausD1 Δlam) D0 (canonicalRescaledAmpDist L β₂ γ P B)) + Real.logb 2 P)
      atTop
      (𝓝 (Real.logb 2 ((2 * β₂ * B ^ 2) / ((K : ℝ) * σSq * B * L * γ ^ 2)) -
        2⁻¹ * Real.logb 2 ((16 / 3 : ℝ) * ((K : ℝ) ^ 2 - 1)) -
        (2 * N : ℝ)⁻¹ * Real.logb 2 (M0.toBlocks₁₁.det.re) -
        (N : ℝ)⁻¹ * Real.logb 2 ‖Δlam.det‖)) := by
  have hK1 : 0 < K := by omega
  have hA : M0.toBlocks₁₁.PosDef := hM0.submatrix Sum.inl_injective
  have hA_det_pos : 0 < M0.toBlocks₁₁.det.re := posDef_re_det_pos hA
  have hΔ_det_ne : Δlam.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Δlam).mp hΔ).ne_zero
  have hΔ_norm_pos : 0 < ‖Δlam.det‖ := norm_pos_iff.mpr hΔ_det_ne
  let A := M0.toBlocks₁₁
  let B₂₁ := M0.toBlocks₂₁
  let B₂₂ := M0.toBlocks₂₂
  let S_schur : Matrix (ιMu N) (ιMu N) ℂ := B₂₂ - B₂₁ * A⁻¹ * B₂₁ᴴ
  let D1 := gordonHausD1 Δlam
  let G : Matrix (ιMu N) (ιMu N) ℂ := D1 * A * D1ᴴ
  have hS_pos : S_schur.PosDef := by
    have h12 : M0.toBlocks₁₂ = B₂₁ᴴ := by
      ext i j
      simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply, B₂₁] using
        (congr_fun (congr_fun hM0.isHermitian.eq (Sum.inl i)) (Sum.inr j)).symm
    have h := posDef_schur_complement hM0
    simpa only [S_schur, A, B₂₁, B₂₂, h12] using h
  have hG_det_eq : G.det.re = ‖Δlam.det‖ ^ 4 * A.det.re :=
    det_gordonHausD1_mul_conjTranspose Δlam A
  have hG_det_pos : 0 < G.det.re := by
    rw [hG_det_eq]; exact mul_pos (pow_pos hΔ_norm_pos 4) hA_det_pos
  have hG_psd : G.PosSemidef := hA.posSemidef.mul_mul_conjTranspose_same D1
  let c_K : ℝ := (16 / 3 : ℝ) * ((K : ℝ) ^ 2 - 1)
  have hcK_pos : 0 < c_K := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp only [c_K]; nlinarith
  let c_L : ℝ := L * γ ^ 2 / (2 * β₂ * B ^ 2)
  have hcL_pos : 0 < c_L := by dsimp only [c_L]; positivity
  let c_zeta : ℝ := c_K * c_L ^ 2
  have hcz_pos : 0 < c_zeta := mul_pos hcK_pos (sq_pos_of_pos hcL_pos)
  have hLs_eq (P : ℝ) : canonicalRescaledAmpDist L β₂ γ P B = c_L * P ^ 2 := by
    rw [canonicalRescaledAmpDist_def, canonicalLengthScaleInv_def]
    dsimp only [c_L]; ring
  have hzeta_eq (P : ℝ) : gordonHausVariance K (canonicalRescaledAmpDist L β₂ γ P B) =
      c_zeta * P ^ 4 := by
    rw [gordonHausVariance_def, hLs_eq]
    dsimp only [c_zeta, c_K]; ring
  have hzeta_top : Tendsto (fun P : ℝ ↦ (gordonHausVariance K
      (canonicalRescaledAmpDist L β₂ γ P B))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun P : ℝ ↦ c_zeta * P ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).const_mul_atTop hcz_pos
    exact (tendsto_inv_atTop_zero.comp h1).congr fun P ↦ by simp [hzeta_eq]
  have hmat_lim : Tendsto (fun P : ℝ ↦ ((gordonHausVariance K
      (canonicalRescaledAmpDist L β₂ γ P B))⁻¹ : ℂ) • S_schur + G) atTop (𝓝 G) := by
    simpa using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hzeta_top).smul_const S_schur).add
        (tendsto_const_nhds (x := G))
  have hdet_lim : Tendsto (fun P : ℝ ↦ (((gordonHausVariance K
      (canonicalRescaledAmpDist L β₂ γ P B))⁻¹ : ℂ) • S_schur + G).det.re) atTop
      (𝓝 G.det.re) :=
    (Complex.continuous_re.comp (Continuous.matrix_det continuous_id)).continuousAt.tendsto.comp
      hmat_lim
  have hlogG_lim : Tendsto (fun P : ℝ ↦ Real.logb 2 ((((gordonHausVariance K
      (canonicalRescaledAmpDist L β₂ γ P B))⁻¹ : ℂ) • S_schur + G).det.re)) atTop
      (𝓝 (Real.logb 2 (G.det.re))) := by
    have hcont_log : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) G.det.re :=
      (Real.continuousAt_log hG_det_pos.ne').div_const (Real.log 2)
    exact hcont_log.tendsto.comp hdet_lim
  have hev : (fun P : ℝ ↦ solSpectralEfficiency (noPropTotalCov K
        (rescaledNoiseVar σSq (canonicalAmpScale β₂ γ P B) (canonicalTimeScale β₂ γ P B))
        M0 D1 D0 (canonicalRescaledAmpDist L β₂ γ P B)) + Real.logb 2 P) =ᶠ[atTop]
      fun P : ℝ ↦ Real.logb 2 ((2 * β₂ * B ^ 2) / ((K : ℝ) * σSq * B * L * γ ^ 2)) -
        2⁻¹ * Real.logb 2 c_K - (4 * N : ℝ)⁻¹ * Real.logb 2 (A.det.re) -
        (4 * N : ℝ)⁻¹ * Real.logb 2 ((((gordonHausVariance K
          (canonicalRescaledAmpDist L β₂ γ P B))⁻¹ : ℂ) • S_schur + G).det.re) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    obtain ⟨hts, hR, _, _, _, hdiff⟩ := canonical_scaling_satisfies hβ₂ hγ hP hB
    let εSq := rescaledNoiseVar σSq (canonicalAmpScale β₂ γ P B) (canonicalTimeScale β₂ γ P B)
    have hε_eq : εSq = σSq * B / P :=
      rescaledNoiseVar_eq_of_signalDiffusivity_eq_one (σSq := σSq) hB hR hts hdiff
    have hε_pos : 0 < εSq := by rw [hε_eq]; positivity
    let ζ := gordonHausVariance K (canonicalRescaledAmpDist L β₂ γ P B)
    have hζ_pos : 0 < ζ := by dsimp only [ζ]; rw [hzeta_eq]; positivity
    have hS_inv_pos : (((ζ⁻¹ : ℂ) • S_schur + G)).PosDef := by
      simpa only [Complex.ofReal_inv] using
        (hS_pos.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hζ_pos))).add_posSemidef hG_psd
    have hM_re_pos : 0 < ((ζ⁻¹ : ℂ) • S_schur + G).det.re := posDef_re_det_pos hS_inv_pos
    have hsplit_mat : S_schur + (ζ : ℂ) • G = (ζ : ℂ) • ((ζ⁻¹ : ℂ) • S_schur + G) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hζ_pos.ne'), one_smul]
    have hcard_mu : Fintype.card (ιMu N) = 2 * N := by simp [two_mul]
    have hdet_full : (noPropTotalCov K εSq M0 D1 D0
          (canonicalRescaledAmpDist L β₂ γ P B)).det.re =
        ((K : ℝ) * εSq) ^ (4 * N) * A.det.re *
          (ζ ^ (2 * N) * ((ζ⁻¹ : ℂ) • S_schur + G).det.re) := by
      rw [det_noPropTotalCov_eq_reduced hK1,
        det_noPropReducedCov_schur M0 εSq D1 _ hM0.isHermitian hA]
      change (((K : ℝ) * εSq : ℂ) ^ (4 * N) * A.det * (S_schur + (ζ : ℂ) • G).det).re = _
      rw [hsplit_mat, Matrix.det_smul, hcard_mu, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
        ← Complex.ofReal_pow]
      have hA_real : ((A.det.re : ℝ) : ℂ) = A.det := hA.isHermitian.ofReal_re_det
      rw [← hA_real]
      simp only [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
    have hKe_pos : 0 < (K : ℝ) * εSq := mul_pos hKpos hε_pos
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hlog_full : Real.logb 2 ((noPropTotalCov K εSq M0 D1 D0
          (canonicalRescaledAmpDist L β₂ γ P B)).det.re) =
        (4 * N : ℝ) * Real.logb 2 ((K : ℝ) * εSq) + Real.logb 2 A.det.re +
          (2 * N : ℝ) * Real.logb 2 ζ + Real.logb 2 (((ζ⁻¹ : ℂ) • S_schur + G).det.re) := by
      rw [hdet_full,
        Real.logb_mul (mul_pos (pow_pos hKe_pos _) hA_det_pos).ne'
          (mul_pos (pow_pos hζ_pos _) hM_re_pos).ne',
        Real.logb_mul (pow_pos hKe_pos _).ne' hA_det_pos.ne',
        Real.logb_mul (pow_pos hζ_pos _).ne' hM_re_pos.ne',
        Real.logb_pow, Real.logb_pow]
      push_cast; ring
    have hlog_Ke : Real.logb 2 ((K : ℝ) * εSq) = Real.logb 2 ((K : ℝ) * σSq * B) -
        Real.logb 2 P := by
      rw [hε_eq, show (K : ℝ) * (σSq * B / P) = ((K : ℝ) * σSq * B) / P by ring,
        Real.logb_div (by positivity) hP.ne']
    have hlog_ζ : Real.logb 2 ζ = Real.logb 2 c_K + 2 * Real.logb 2 c_L + 4 * Real.logb 2 P := by
      dsimp only [ζ]
      rw [hzeta_eq, Real.logb_mul hcz_pos.ne' (pow_pos hP 4).ne',
        Real.logb_mul hcK_pos.ne' (pow_pos hcL_pos 2).ne', Real.logb_pow, Real.logb_pow]
      push_cast; ring
    have hlog_ratio : -Real.logb 2 ((K : ℝ) * σSq * B) - Real.logb 2 c_L =
        Real.logb 2 ((2 * β₂ * B ^ 2) / ((K : ℝ) * σSq * B * L * γ ^ 2)) := by
      rw [← neg_add', ← Real.logb_mul (by positivity) hcL_pos.ne', ← Real.logb_inv]
      congr 1; dsimp only [c_L]; field_simp [hKpos.ne', hσ.ne', hB.ne', hL.ne', hγ.ne', hβ₂.ne']
    rw [solSpectralEfficiency_eq, card_ιSol, hlog_full, hlog_Ke, hlog_ζ]
    push_cast
    have hcancel : -(4 * (N : ℝ))⁻¹ * ((4 * (N : ℝ)) * (Real.logb 2 ((K : ℝ) * σSq * B) -
          Real.logb 2 P) + Real.logb 2 A.det.re + (2 * (N : ℝ)) * (Real.logb 2 c_K +
          2 * Real.logb 2 c_L + 4 * Real.logb 2 P) +
          Real.logb 2 (((ζ⁻¹ : ℂ) • S_schur + G).det.re)) + Real.logb 2 P =
        (-Real.logb 2 ((K : ℝ) * σSq * B) - Real.logb 2 c_L) - 2⁻¹ * Real.logb 2 c_K -
          (4 * (N : ℝ))⁻¹ * Real.logb 2 A.det.re -
          (4 * (N : ℝ))⁻¹ * Real.logb 2 (((ζ⁻¹ : ℂ) • S_schur + G).det.re) := by
      field_simp [hNne]; ring
    rw [hcancel, hlog_ratio]
  rw [tendsto_congr' hev]
  have hlim_eq : Real.logb 2 ((2 * β₂ * B ^ 2) / ((K : ℝ) * σSq * B * L * γ ^ 2)) -
        2⁻¹ * Real.logb 2 c_K - (4 * N : ℝ)⁻¹ * Real.logb 2 (A.det.re) -
        (4 * N : ℝ)⁻¹ * Real.logb 2 (G.det.re) =
      Real.logb 2 ((2 * β₂ * B ^ 2) / ((K : ℝ) * σSq * B * L * γ ^ 2)) -
        2⁻¹ * Real.logb 2 ((16 / 3 : ℝ) * ((K : ℝ) ^ 2 - 1)) -
        (2 * N : ℝ)⁻¹ * Real.logb 2 (M0.toBlocks₁₁.det.re) -
        (N : ℝ)⁻¹ * Real.logb 2 ‖Δlam.det‖ := by
    rw [hG_det_eq, Real.logb_mul (pow_ne_zero 4 hΔ_norm_pos.ne') hA_det_pos.ne', Real.logb_pow]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [c_K, A]; push_cast; field_simp [hNne]; ring
  rw [← hlim_eq]
  exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hlogG_lim)).congr
    fun _ ↦ by ring)

/-- **Section 6 high-power collapse**: under the hypotheses of
`tendsto_solSpectralEfficiency_noPropTotalCov_add_logb_atTop`, the spectral efficiency tends to
`-∞` as `P → +∞`. -/
theorem tendsto_solSpectralEfficiency_noPropTotalCov_atBot {K N : ℕ} (hK : 2 ≤ K) (hN : 0 < N)
    {L β₂ γ B σSq : ℝ} (hL : 0 < L) (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hB : 0 < B) (hσ : 0 < σSq)
    {Δlam : Matrix (Fin N) (Fin N) ℂ} (hΔ : IsUnit Δlam)
    {M0 : Matrix (ιSol N) (ιSol N) ℂ} (hM0 : M0.PosDef) (D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    Tendsto (fun P : ℝ ↦ solSpectralEfficiency (noPropTotalCov K
        (rescaledNoiseVar σSq (canonicalAmpScale β₂ γ P B) (canonicalTimeScale β₂ γ P B))
        M0 (gordonHausD1 Δlam) D0 (canonicalRescaledAmpDist L β₂ γ P B)))
      atTop atBot := by
  have hadd := tendsto_solSpectralEfficiency_noPropTotalCov_add_logb_atTop hK hN hL hβ₂ hγ hB hσ
    hΔ hM0 D0
  have hneg_log : Tendsto (fun P : ℝ ↦ -Real.logb 2 P) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos one_lt_two))
  exact (hadd.add_atBot hneg_log).congr fun _ ↦ by ring

end AsymptoticAnalysis

end Papers.arxiv_2502_17702
