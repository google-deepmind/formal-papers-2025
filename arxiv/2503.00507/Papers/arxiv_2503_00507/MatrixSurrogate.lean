module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Ouyang, Kaiwen Hu, Qi Zhang, Yifei
   Wang, Yisen Wang, "Projection Head is Secretly an Information Bottleneck", arXiv:2503.00507
   (v2), https://arxiv.org/abs/2503.00507v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.NhdsWithin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix-Based Rényi Entropy, Hadamard Mutual Information, and Bottleneck Regularization

This module formalizes the matrix-based $\alpha$-order Rényi entropy $H_\alpha(A)$, the
Hadamard-product matrix mutual information $I_\alpha(A; B)$, row-normalized feature Gram matrices
$\hat{Z}\hat{Z}^\top$, and the training bottleneck regularizer
$\mathcal{L}_{\mathrm{reg}} = I_\alpha(\hat{Z}_1 \hat{Z}_1^\top; \hat{Z}_2 \hat{Z}_2^\top)$ from
`arXiv:2503.00507v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_00507.matrixRenyiEntropy`, `Papers.arxiv_2503_00507.matrixMutualInfo`:
  matrix-based $\alpha$-order Rényi entropy and Hadamard mutual information.
- `Papers.arxiv_2503_00507.featureGram`, `Papers.arxiv_2503_00507.HasUnitRows`,
  `Papers.arxiv_2503_00507.posSemidef_inv_card_smul`,
  `Papers.arxiv_2503_00507.bottleneckRegularizer`: sample Gram matrix $Z Z^\top$, unit-row
  predicate, density-matrix and Schur/Hadamard closure, and training regularizer.
- `Papers.arxiv_2503_00507.matrixRenyiEntropy_eq_log_sum_eigenvalues_rpow`,
  `Papers.arxiv_2503_00507.matrixRenyiEntropy_nonneg`,
  `Papers.arxiv_2503_00507.matrixRenyiEntropy_le_log_card`: spectral formula, sharp
  $[0, \log n]$ bounds, and identity / all-ones boundary evaluations.
- `Papers.arxiv_2503_00507.cfc_rpow_two_inv_card_smul`,
  `Papers.arxiv_2503_00507.matrixRenyiEntropy_two_eq_neg_log_trace_sq`,
  `Papers.arxiv_2503_00507.matrixRenyiEntropy_two_eq_neg_log_sum_sq`: closed SVD-free formulas
  at the default order $\alpha = 2$.
- `Papers.arxiv_2503_00507.continuousAt_matrixRenyiEntropy_one`,
  `Papers.arxiv_2503_00507.tendsto_matrixRenyiEntropy_nhds_one`,
  `Papers.arxiv_2503_00507.continuousAt_matrixMutualInfo_one`: continuity at $\alpha = 1$.
- `Papers.arxiv_2503_00507.exists_fin_two_unitRows_bottleneckRegularizer_pos`: row-normalized
  $2 \times 2$ witness with interior entropy and positive regularizer at $\alpha = 2$.

## Source correspondence

`camera_ready.tex` (`arXiv:2503.00507v2`):
- Definition 3.3 (`\label{matrix entropy}`, lines 219–226) and Appendix B.6 (`H_1(A)`,
  lines 815–818, 831): `matrixRenyiEntropy`, `matrixRenyiEntropy_one`,
  `matrixRenyiEntropy_one_eq_neg_trace_mul_cfc_log`, `matrixRenyiEntropy_of_ne_one`,
  `continuousAt_matrixRenyiEntropy_one`, `tendsto_matrixRenyiEntropy_nhds_one`.
- Definition 3.4 (`\label{matrix mutual information}`, lines 228–236): `matrixMutualInfo`,
  `matrixMutualInfo_comm`, `continuousAt_matrixMutualInfo_one`.
- Section 3.3 (line 239), Section 4.1 (`\mathcal{L}_{reg}`, lines 308–311), and Appendix B.2
  (line 720): `featureGram`, `HasUnitRows`, `posSemidef_featureGram`, `featureGram_diag_eq_one`,
  `isDensityMatrix_inv_card_smul_of_unitDiag`, `posSemidef_hadamard_unitDiag`,
  `isDensityMatrix_inv_card_smul_hadamard`, `bottleneckRegularizer`.
- Section 3.3 (line 224) and Appendix B.6 (`\alpha = 2` SVD-free calculation, lines 815–832):
  `cfc_rpow_two_inv_card_smul`, `matrixRenyiEntropy_two_eq_neg_log_trace_sq`,
  `matrixRenyiEntropy_two_eq_neg_log_sum_sq`, `matrixRenyiEntropy_two_featureGram`,
  `inv_card_sq_mul_sum_sq_pos_of_unitDiag`.

## Formalization Notes

- Definition 3.3 writes $H_\alpha(A) = \frac{1}{1-\alpha}\log\mathrm{tr}((A/n)^\alpha)$ for
  $\alpha > 0$, leaving $\alpha = 1$ indeterminate until Appendix B.6 specifies
  $H_1(A) = -\mathrm{tr}((A/n)\log(A/n))$; `matrixRenyiEntropy` unifies both branches and
  `continuousAt_matrixRenyiEntropy_one` proves continuity at $\alpha = 1$.
- Definitions 3.3 and 3.4 state only $A(i,i) = B(i,i) = 1$ in prose, while all uses apply them
  to positive semidefinite Gram matrices $\hat{Z}\hat{Z}^\top$ and their Hadamard products;
  spectral bounds and $\alpha \to 1$ continuity carry explicit `PosSemidef` and unit-diagonal
  hypotheses, discharged via `posSemidef_featureGram` and `posSemidef_hadamard_unitDiag`.
-/

public section
namespace Papers.arxiv_2503_00507
open Filter Matrix Topology
open scoped Matrix

private lemma isHermitian_smul_real {ι : Type*} {c : ℝ} {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

section Definitions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-based $\alpha$-order Rényi entropy of `A : Matrix ι ι ℝ`: von Neumann entropy of
$n^{-1} A$ at $\alpha = 1$, and $(1 - \alpha)^{-1} \log \mathrm{tr}((n^{-1} A)^\alpha)$ for
$\alpha \neq 1$. -/
noncomputable def matrixRenyiEntropy (α : ℝ) (A : Matrix ι ι ℝ) : ℝ :=
  if α = 1 then Matrix.vonNeumannEntropy ((Fintype.card ι : ℝ)⁻¹ • A)
  else (1 - α)⁻¹ * Real.log (cfc (fun x : ℝ ↦ x ^ α) ((Fintype.card ι : ℝ)⁻¹ • A)).trace
theorem matrixRenyiEntropy_def (α : ℝ) (A : Matrix ι ι ℝ) :
    matrixRenyiEntropy α A =
      if α = 1 then Matrix.vonNeumannEntropy ((Fintype.card ι : ℝ)⁻¹ • A)
      else (1 - α)⁻¹ * Real.log (cfc (fun x : ℝ ↦ x ^ α) ((Fintype.card ι : ℝ)⁻¹ • A)).trace := by
  rfl
@[simp] theorem matrixRenyiEntropy_one (A : Matrix ι ι ℝ) :
    matrixRenyiEntropy 1 A = Matrix.vonNeumannEntropy ((Fintype.card ι : ℝ)⁻¹ • A) := by
  simp [matrixRenyiEntropy]

/-- For a symmetric real matrix `A`, $H_1(A) = -\mathrm{tr}((n^{-1} A) \log(n^{-1} A))$. -/
theorem matrixRenyiEntropy_one_eq_neg_trace_mul_cfc_log {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    matrixRenyiEntropy 1 A =
      -(((Fintype.card ι : ℝ)⁻¹ • A) * cfc Real.log ((Fintype.card ι : ℝ)⁻¹ • A)).trace := by
  rw [matrixRenyiEntropy_one,
    (isHermitian_smul_real hA).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, RCLike.re_to_real]

/-- For $\alpha \neq 1$, $H_\alpha(A) = (1 - \alpha)^{-1} \log \mathrm{tr}((n^{-1} A)^\alpha)$. -/
theorem matrixRenyiEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (A : Matrix ι ι ℝ) :
    matrixRenyiEntropy α A =
      (1 - α)⁻¹ * Real.log (cfc (fun x : ℝ ↦ x ^ α) ((Fintype.card ι : ℝ)⁻¹ • A)).trace := by
  rw [matrixRenyiEntropy_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Matrix-based $\alpha$-order mutual information
$H_\alpha(A) + H_\alpha(B) - H_\alpha(A \odot B)$ via the Hadamard product `A ⊙ B`. -/
noncomputable def matrixMutualInfo (α : ℝ) (A B : Matrix ι ι ℝ) : ℝ :=
  matrixRenyiEntropy α A + matrixRenyiEntropy α B - matrixRenyiEntropy α (A ⊙ B)
theorem matrixMutualInfo_def (α : ℝ) (A B : Matrix ι ι ℝ) :
    matrixMutualInfo α A B =
      matrixRenyiEntropy α A + matrixRenyiEntropy α B - matrixRenyiEntropy α (A ⊙ B) := by rfl

/-- Matrix-based Rényi mutual information is symmetric in its two matrix arguments. -/
theorem matrixMutualInfo_comm (α : ℝ) (A B : Matrix ι ι ℝ) :
    matrixMutualInfo α A B = matrixMutualInfo α B A := by
  rw [matrixMutualInfo_def, matrixMutualInfo_def, hadamard_comm,
    add_comm (matrixRenyiEntropy α A)]
end Definitions

section FeatureGram
/-- Sample Gram matrix $Z Z^\top$ of a feature matrix `Z : Matrix ι κ ℝ`. -/
def featureGram {ι κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) : Matrix ι ι ℝ := Z * Zᵀ
theorem featureGram_def {ι κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) :
    featureGram Z = Z * Zᵀ := by rfl
@[simp] theorem featureGram_apply {ι κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) (i j : ι) :
    featureGram Z i j = ∑ k : κ, Z i k * Z j k := by simp [featureGram, Matrix.mul_apply]

/-- Predicate that every row of `Z : Matrix ι κ ℝ` has unit Euclidean $\ell_2$ norm. -/
def HasUnitRows {ι κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) : Prop :=
  ∀ i : ι, ∑ j : κ, (Z i j) ^ 2 = 1
theorem hasUnitRows_def {ι κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) :
    HasUnitRows Z = ∀ i : ι, ∑ j : κ, (Z i j) ^ 2 = 1 := by rfl
@[simp] theorem hasUnitRows_iff {ι κ : Type*} [Fintype κ] {Z : Matrix ι κ ℝ} :
    HasUnitRows Z ↔ ∀ i : ι, ∑ j : κ, (Z i j) ^ 2 = 1 := by rfl

/-- Every feature Gram matrix $Z Z^\top$ is positive semidefinite. -/
theorem posSemidef_featureGram {ι κ : Type*} [Finite ι] [Fintype κ] (Z : Matrix ι κ ℝ) :
    (featureGram Z).PosSemidef := by
  simpa only [featureGram, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose Z

/-- If `Z` has unit-norm rows, then every diagonal entry of `featureGram Z` equals $1$. -/
theorem featureGram_diag_eq_one {ι κ : Type*} [Fintype κ] {Z : Matrix ι κ ℝ} (hZ : HasUnitRows Z)
    (i : ι) : featureGram Z i i = 1 := by simpa only [featureGram_apply, sq] using hZ i

/-- Rescaling a positive semidefinite real matrix by `(card ι)⁻¹` preserves `PosSemidef`. -/
theorem posSemidef_inv_card_smul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ((Fintype.card ι : ℝ)⁻¹ • A).PosSemidef :=
  hA.smul (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))

/-- On nonempty finite `ι`, rescaling a positive semidefinite unit-diagonal matrix `A` by
`(card ι)⁻¹` yields a density matrix. -/
theorem isDensityMatrix_inv_card_smul_of_unitDiag {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i : ι, A i i = 1) :
    ((Fintype.card ι : ℝ)⁻¹ • A).IsDensityMatrix := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine isDensityMatrix_iff.mpr ⟨posSemidef_inv_card_smul hA, ?_⟩
  simp [trace, diag_apply, hdiag, hcard]

/-- On nonempty `ι`, `(card ι)⁻¹ • featureGram Z` is a density matrix when `HasUnitRows Z`. -/
theorem isDensityMatrix_inv_card_smul_featureGram {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {Z : Matrix ι κ ℝ} (hZ : HasUnitRows Z) :
    ((Fintype.card ι : ℝ)⁻¹ • featureGram Z).IsDensityMatrix :=
  isDensityMatrix_inv_card_smul_of_unitDiag (posSemidef_featureGram Z)
    (featureGram_diag_eq_one hZ)

private lemma hadamard_diag_eq_one {ι : Type*} {A B : Matrix ι ι ℝ} (hdA : ∀ i : ι, A i i = 1)
    (hdB : ∀ i : ι, B i i = 1) (i : ι) : (A ⊙ B) i i = 1 := by
  rw [hadamard_apply, hdA i, hdB i, mul_one]

/-- Positive semidefinite real matrices with unit diagonal are closed under Hadamard product. -/
theorem posSemidef_hadamard_unitDiag {ι : Type*} {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hdA : ∀ i : ι, A i i = 1) (hdB : ∀ i : ι, B i i = 1) :
    (A ⊙ B).PosSemidef ∧ ∀ i : ι, (A ⊙ B) i i = 1 :=
  ⟨hA.hadamard hB, hadamard_diag_eq_one hdA hdB⟩

/-- On nonempty finite `ι`, `(card ι)⁻¹ • (A ⊙ B)` is a density matrix whenever `A` and `B` are
positive semidefinite with unit diagonal. -/
theorem isDensityMatrix_inv_card_smul_hadamard {ι : Type*} [Fintype ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hdA : ∀ i : ι, A i i = 1)
    (hdB : ∀ i : ι, B i i = 1) :
    ((Fintype.card ι : ℝ)⁻¹ • (A ⊙ B)).IsDensityMatrix :=
  isDensityMatrix_inv_card_smul_of_unitDiag (hA.hadamard hB) (hadamard_diag_eq_one hdA hdB)

/-- Matrix mutual-information bottleneck regularizer
$\mathcal{L}_{\mathrm{reg}} = I_\alpha(Z_1 Z_1^\top; Z_2 Z_2^\top)$. -/
noncomputable def bottleneckRegularizer {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [Fintype κ₂] (α : ℝ) (Z₁ : Matrix ι κ₁ ℝ) (Z₂ : Matrix ι κ₂ ℝ) : ℝ :=
  matrixMutualInfo α (featureGram Z₁) (featureGram Z₂)
theorem bottleneckRegularizer_def {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [Fintype κ₂] (α : ℝ) (Z₁ : Matrix ι κ₁ ℝ) (Z₂ : Matrix ι κ₂ ℝ) :
    bottleneckRegularizer α Z₁ Z₂ = matrixMutualInfo α (featureGram Z₁) (featureGram Z₂) := by rfl

/-- The bottleneck regularizer is symmetric between `Z₁` and `Z₂`. -/
theorem bottleneckRegularizer_comm {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [Fintype κ₂] (α : ℝ) (Z₁ : Matrix ι κ₁ ℝ) (Z₂ : Matrix ι κ₂ ℝ) :
    bottleneckRegularizer α Z₁ Z₂ = bottleneckRegularizer α Z₂ Z₁ :=
  matrixMutualInfo_comm α (featureGram Z₁) (featureGram Z₂)
end FeatureGram

section SpectralAndBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral formula for `matrixRenyiEntropy α A` ($\alpha \neq 1$) in terms of the eigenvalues of
`(card ι)⁻¹ • A`. -/
theorem matrixRenyiEntropy_eq_log_sum_eigenvalues_rpow {α : ℝ} (hα : α ≠ 1) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) :
    matrixRenyiEntropy α A = (1 - α)⁻¹ *
      Real.log (∑ i : ι, (posSemidef_inv_card_smul hA).isHermitian.eigenvalues i ^ α) := by
  rw [matrixRenyiEntropy_of_ne_one hα,
    (posSemidef_inv_card_smul hA).isHermitian.trace_cfc (fun x : ℝ ↦ x ^ α)]
  simp

private lemma rpow_le_of_prob {t α : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hα : 1 ≤ α) :
    t ^ α ≤ t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [Real.zero_rpow (zero_lt_one.trans_le hα).ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos ht1 hα
private lemma le_rpow_of_prob {t α : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hα0 : 0 < α)
    (hα1 : α ≤ 1) : t ≤ t ^ α := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [Real.zero_rpow hα0.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos ht1 hα1
private lemma card_rpow_one_sub_eq {n : ℝ} (hn : 0 < n) (α : ℝ) :
    n * (n⁻¹) ^ α = n ^ (1 - α) := by
  rw [Real.inv_rpow hn.le, ← Real.rpow_neg hn.le, sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]

/-- On nonempty `ι`, if `A` is positive semidefinite with unit diagonal, then
$\mathrm{tr}(((n^{-1} A))^\alpha) > 0$ for every real $\alpha$. -/
theorem trace_cfc_rpow_pos_of_unitDiag [Nonempty ι] (α : ℝ) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i : ι, A i i = 1) :
    0 < (cfc (fun x : ℝ ↦ x ^ α) ((Fintype.card ι : ℝ)⁻¹ • A)).trace := by
  have hdens := isDensityMatrix_inv_card_smul_of_unitDiag hA hdiag
  let hρ := hdens.isHermitian
  have hsum : ∑ i : ι, hρ.eigenvalues i = 1 := hρ.trace_eq_sum_eigenvalues.symm.trans hdens.trace
  have hnn : ∀ i : ι, 0 ≤ hρ.eigenvalues i := hdens.posSemidef.eigenvalues_nonneg
  obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ Finset.univ, 0 < hρ.eigenvalues i := by
    by_contra! hall
    have h0 : ∑ i : ι, hρ.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hall i (Finset.mem_univ i)
    linarith
  rw [hρ.trace_cfc]; simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (hnn i) α)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos hi₀ α⟩

/-- For any positive semidefinite unit-diagonal `A` on nonempty finite `ι` and $\alpha > 0$,
$0 \le H_\alpha(A)$. -/
theorem matrixRenyiEntropy_nonneg [Nonempty ι] {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i : ι, A i i = 1) : 0 ≤ matrixRenyiEntropy α A := by
  have hdens := isDensityMatrix_inv_card_smul_of_unitDiag hA hdiag
  rcases eq_or_ne α 1 with rfl | hne
  · exact (matrixRenyiEntropy_one A).symm ▸ hdens.vonNeumannEntropy_nonneg
  · rw [matrixRenyiEntropy_eq_log_sum_eigenvalues_rpow hne hA]
    set p : ι → ℝ := (posSemidef_inv_card_smul hA).isHermitian.eigenvalues
    have hp0 : ∀ i : ι, 0 ≤ p i := hdens.posSemidef.eigenvalues_nonneg
    have hpsum : ∑ i : ι, p i = 1 :=
      (posSemidef_inv_card_smul hA).isHermitian.trace_eq_sum_eigenvalues.symm.trans hdens.trace
    have hp1 : ∀ i : ι, p i ≤ 1 := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)).trans hpsum.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge1 : 1 ≤ ∑ i : ι, p i ^ α := by
        rw [← hpsum]; exact Finset.sum_le_sum fun i _ ↦ le_rpow_of_prob (hp0 i) (hp1 i) hα hlt.le
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hge1)
    · have hpos : 0 < ∑ i : ι, p i ^ α := by
        have htr := trace_cfc_rpow_pos_of_unitDiag α hA hdiag
        rwa [(posSemidef_inv_card_smul hA).isHermitian.trace_cfc] at htr
      have hle1 : ∑ i : ι, p i ^ α ≤ 1 := by
        rw [← hpsum]; exact Finset.sum_le_sum fun i _ ↦ rpow_le_of_prob (hp0 i) (hp1 i) hgt.le
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (by linarith))
        (Real.log_nonpos hpos.le hle1)

/-- For any positive semidefinite unit-diagonal `A` on nonempty finite `ι` and $\alpha > 0$,
$H_\alpha(A) \le \log |\iota|$. -/
theorem matrixRenyiEntropy_le_log_card [Nonempty ι] {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i : ι, A i i = 1) :
    matrixRenyiEntropy α A ≤ Real.log (Fintype.card ι) := by
  have hdens := isDensityMatrix_inv_card_smul_of_unitDiag hA hdiag
  rcases eq_or_ne α 1 with rfl | hne
  · exact (matrixRenyiEntropy_one A).symm ▸ hdens.vonNeumannEntropy_le_log_card
  · rw [matrixRenyiEntropy_eq_log_sum_eigenvalues_rpow hne hA]
    set p : ι → ℝ := (posSemidef_inv_card_smul hA).isHermitian.eigenvalues
    set n : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hp0 : ∀ i : ι, 0 ≤ p i := hdens.posSemidef.eigenvalues_nonneg
    have hpsum : ∑ i : ι, p i = 1 :=
      (posSemidef_inv_card_smul hA).isHermitian.trace_eq_sum_eigenvalues.symm.trans hdens.trace
    have hw0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ n⁻¹ := fun _ _ ↦ inv_nonneg.mpr hn_pos.le
    have hwsum : ∑ _i ∈ (Finset.univ : Finset ι), n⁻¹ = 1 := by simp [n, hn_pos.ne']
    have havg : ∑ i ∈ (Finset.univ : Finset ι), n⁻¹ • p i = n⁻¹ := by
      rw [← Finset.smul_sum, hpsum, smul_eq_mul, mul_one]
    have hpos : 0 < ∑ i : ι, p i ^ α := by
      have htr := trace_cfc_rpow_pos_of_unitDiag α hA hdiag
      rwa [(posSemidef_inv_card_smul hA).isHermitian.trace_cfc] at htr
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hjensen := (Real.concaveOn_rpow hα.le hlt.le).le_map_sum hw0 hwsum
        (fun i _ ↦ Set.mem_Ici.mpr (hp0 i))
      rw [havg] at hjensen; simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
      have hsum_le : ∑ i : ι, p i ^ α ≤ n ^ (1 - α) := by
        have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, card_rpow_one_sub_eq hn_pos α]
          at hmul
      have hlog : Real.log (∑ i : ι, p i ^ α) ≤ (1 - α) * Real.log n :=
        (Real.log_le_log hpos hsum_le).trans (Real.log_rpow hn_pos (1 - α)).le
      have h1α : 0 < 1 - α := by linarith
      exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)).trans_eq
        (inv_mul_cancel_left₀ h1α.ne' (Real.log n))
    · have hjensen := (convexOn_rpow hgt.le).map_sum_le hw0 hwsum
        (fun i _ ↦ Set.mem_Ici.mpr (hp0 i))
      rw [havg] at hjensen; simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
      have hsum_ge : n ^ (1 - α) ≤ ∑ i : ι, p i ^ α := by
        have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, card_rpow_one_sub_eq hn_pos α]
          at hmul
      have hlog : (1 - α) * Real.log n ≤ Real.log (∑ i : ι, p i ^ α) :=
        (Real.log_rpow hn_pos (1 - α)).symm.le.trans
          (Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hsum_ge)
      have h1α : 1 - α < 0 := by linarith
      exact (mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr h1α.le)).trans_eq
        (inv_mul_cancel_left₀ h1α.ne (Real.log n))

/-- On nonempty finite `ι` and for $\alpha > 0$, $H_\alpha(I) = \log |\iota|$. -/
theorem matrixRenyiEntropy_one_matrix [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    matrixRenyiEntropy α (1 : Matrix ι ι ℝ) = Real.log (Fintype.card ι) := by
  rcases eq_or_ne α 1 with rfl | hne
  · simp [matrixRenyiEntropy_one]
  · set n : ℝ := (Fintype.card ι : ℝ)
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hne.symm
    have hprod : n⁻¹ ^ α * n = n ^ (1 - α) := (mul_comm _ _).trans (card_rpow_one_sub_eq hn α)
    rw [matrixRenyiEntropy_of_ne_one hne, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
      Algebra.algebraMap_eq_smul_one, trace_smul, trace_one, smul_eq_mul, hprod,
      Real.log_rpow hn, inv_mul_cancel_left₀ h1α]

private lemma eigenvalues_eq_zero_or_one_of_idempotent {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (hidem : P * P = P) (i : ι) : hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
  have hs : IsSelfAdjoint P := isHermitian_iff_isSelfAdjoint.mp hP
  have hcfc : cfc (fun x : ℝ ↦ (x ^ 2 - x) ^ 2) P = 0 := by
    rw [cfc_pow (fun x : ℝ ↦ x ^ 2 - x) 2 P (P.finite_real_spectrum.continuousOn _) hs,
      cfc_sub (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x) P (P.finite_real_spectrum.continuousOn _)
        (P.finite_real_spectrum.continuousOn _),
      cfc_pow_id P 2 hs, cfc_id' ℝ P hs, sq P, hidem, sub_self, sq, mul_zero]
  have htr : ∑ j : ι, (hP.eigenvalues j ^ 2 - hP.eigenvalues j) ^ 2 = 0 := by
    simpa [hP.trace_cfc] using congr_arg Matrix.trace hcfc
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp htr i (Finset.mem_univ i)
  have hsub : hP.eigenvalues i ^ 2 - hP.eigenvalues i = 0 := sq_eq_zero_iff.mp hi
  have hmul : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp

/-- On nonempty finite `ι` and for $\alpha > 0$, the all-ones matrix satisfies
$H_\alpha(\mathbf{1}) = 0$. -/
theorem matrixRenyiEntropy_allOnes [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    matrixRenyiEntropy α (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) = 0 := by
  set J : Matrix ι ι ℝ := Matrix.of fun _ _ : ι ↦ (1 : ℝ)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set P : Matrix ι ι ℝ := n⁻¹ • J
  have hP_herm : P.IsHermitian := by ext i j; simp [P, J]
  have hP_idem : P * P = P := by ext i j; simp [P, J, Matrix.mul_apply, n, hn]
  have hP_tr : P.trace = 1 := by simp [P, J, Matrix.trace, n, hn]
  rcases eq_or_ne α 1 with rfl | hne
  · rw [matrixRenyiEntropy_one, hP_herm.vonNeumannEntropy_eq_sum_negMulLog]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eigenvalues_eq_zero_or_one_of_idempotent hP_herm hP_idem i with h0 | h1
    · simp [h0]
    · simp [h1]
  · rw [matrixRenyiEntropy_of_ne_one hne, hP_herm.trace_cfc]
    simp only [RCLike.ofReal_real_eq_id, id]
    have hsum : ∑ i : ι, hP_herm.eigenvalues i ^ α = 1 := by
      have hcongr : ∑ i : ι, hP_herm.eigenvalues i ^ α = ∑ i : ι, hP_herm.eigenvalues i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rcases eigenvalues_eq_zero_or_one_of_idempotent hP_herm hP_idem i with h0 | h1
          · rw [h0, Real.zero_rpow hα.ne']
          · rw [h1, Real.one_rpow]
      exact hcongr.trans (hP_herm.trace_eq_sum_eigenvalues.symm.trans hP_tr)
    rw [hsum, Real.log_one, mul_zero]

/-- For unit-diagonal `B`, `1 ⊙ B = 1` gives $I_\alpha(I; B) = H_\alpha(B)$. -/
theorem matrixMutualInfo_one_left {α : ℝ} {B : Matrix ι ι ℝ} (hdiag : ∀ i : ι, B i i = 1) :
    matrixMutualInfo α 1 B = matrixRenyiEntropy α B := by
  rw [matrixMutualInfo_def, one_hadamard_eq_one_iff.mpr (funext hdiag)]; ring

/-- For unit-diagonal `B`, `B ⊙ 1 = 1` gives $I_\alpha(B; I) = H_\alpha(B)$. -/
theorem matrixMutualInfo_one_right {α : ℝ} {B : Matrix ι ι ℝ} (hdiag : ∀ i : ι, B i i = 1) :
    matrixMutualInfo α B 1 = matrixRenyiEntropy α B :=
  (matrixMutualInfo_comm α B 1).trans (matrixMutualInfo_one_left hdiag)

/-- For $\alpha > 0$ on nonempty `ι`, matrix mutual information with the all-ones matrix on the
left vanishes. -/
theorem matrixMutualInfo_allOnes_left [Nonempty ι] {α : ℝ} (hα : 0 < α) (B : Matrix ι ι ℝ) :
    matrixMutualInfo α (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) B = 0 := by
  have hhad : (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) ⊙ B = B := by ext i j; simp
  rw [matrixMutualInfo_def, hhad, matrixRenyiEntropy_allOnes hα]; ring

/-- Matrix mutual information with the all-ones matrix on the right vanishes for $\alpha > 0$. -/
theorem matrixMutualInfo_allOnes_right [Nonempty ι] {α : ℝ} (hα : 0 < α) (A : Matrix ι ι ℝ) :
    matrixMutualInfo α A (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) = 0 :=
  (matrixMutualInfo_comm α A _).trans (matrixMutualInfo_allOnes_left hα A)
end SpectralAndBounds

section OrderTwo
/-- On nonempty finite `ι`, any unit-diagonal matrix `A` satisfies
$0 < n^{-2} \sum_{i,j} A_{ij}^2$, guarding the logarithm at $\alpha = 2$. -/
theorem inv_card_sq_mul_sum_sq_pos_of_unitDiag {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i : ι, A i i = 1) :
    0 < ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hn : 0 < (Fintype.card ι : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  refine mul_pos (inv_pos.mpr hn) (Finset.sum_pos'
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)) ⟨i₀, Finset.mem_univ i₀, ?_⟩)
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (A i₀ j))
    ⟨i₀, Finset.mem_univ i₀, by rw [hdiag i₀]; norm_num⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For symmetric real `A`, `cfc (x ↦ x ^ 2) ((card ι)⁻¹ • A) = ((card ι) ^ 2)⁻¹ • (A ^ 2)`. -/
theorem cfc_rpow_two_inv_card_smul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    cfc (fun x : ℝ ↦ x ^ (2 : ℝ)) ((Fintype.card ι : ℝ)⁻¹ • A) =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ • (A ^ 2) := by
  have hfun : (fun x : ℝ ↦ x ^ (2 : ℝ)) = (fun x : ℝ ↦ x ^ (2 : ℕ)) := funext Real.rpow_two
  have hself : IsSelfAdjoint ((Fintype.card ι : ℝ)⁻¹ • A) :=
    isHermitian_iff_isSelfAdjoint.mp (isHermitian_smul_real hA)
  rw [hfun, cfc_pow_id _ 2 hself, smul_pow, inv_pow]

/-- Closed SVD-free quadratic trace formula $H_2(A) = -\log(n^{-2} \mathrm{tr}(A^2))$ for
symmetric real `A`. -/
theorem matrixRenyiEntropy_two_eq_neg_log_trace_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    matrixRenyiEntropy 2 A = -Real.log (((Fintype.card ι : ℝ) ^ 2)⁻¹ * (A ^ 2).trace) := by
  rw [matrixRenyiEntropy_of_ne_one (by norm_num : (2 : ℝ) ≠ 1), cfc_rpow_two_inv_card_smul hA,
    trace_smul, smul_eq_mul]; ring

/-- Entrywise SVD-free formula $H_2(A) = -\log(n^{-2} \sum_{i,j} A_{ij}^2)$ for symmetric real
`A`. -/
theorem matrixRenyiEntropy_two_eq_neg_log_sum_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    matrixRenyiEntropy 2 A =
      -Real.log (((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, (A i j) ^ 2) := by
  have htr : (A ^ 2).trace = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
    simp only [sq, trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := by
      simpa only [conjTranspose_apply, star_trivial] using congr_fun (congr_fun hA.eq i) j
    rw [hij]
  rw [matrixRenyiEntropy_two_eq_neg_log_trace_sq hA, htr]

/-- Entrywise SVD-free $\alpha = 2$ entropy formula for any feature Gram matrix
`featureGram Z`. -/
theorem matrixRenyiEntropy_two_featureGram {κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) :
    matrixRenyiEntropy 2 (featureGram Z) =
      -Real.log (((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, (featureGram Z i j) ^ 2) :=
  matrixRenyiEntropy_two_eq_neg_log_sum_sq (posSemidef_featureGram Z).isHermitian
end OrderTwo

section ContinuityAtOne
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On nonempty finite `ι`, if `A` is positive semidefinite with unit diagonal, then
$\alpha \mapsto H_\alpha(A)$ is continuous at $\alpha = 1$. -/
theorem continuousAt_matrixRenyiEntropy_one [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hdiag : ∀ i : ι, A i i = 1) :
    ContinuousAt (fun α : ℝ ↦ matrixRenyiEntropy α A) 1 := by
  have hdens := isDensityMatrix_inv_card_smul_of_unitDiag hA hdiag
  let hρ := (posSemidef_inv_card_smul hA).isHermitian
  set p : ι → ℝ := hρ.eigenvalues
  have hp0 : ∀ i : ι, 0 ≤ p i := hdens.posSemidef.eigenvalues_nonneg
  have hpsum : ∑ i : ι, p i = 1 := hρ.trace_eq_sum_eigenvalues.symm.trans hdens.trace
  set s : Finset ι := Finset.univ.filter fun i : ι ↦ 0 < p i
  set F : ℝ → ℝ := fun α ↦ ∑ i ∈ s, p i ^ α
  have hzero_out : ∀ i : ι, i ∉ s → p i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)) (hp0 i)
  have hF1 : F 1 = 1 := by
    calc F 1 = ∑ i ∈ s, p i := Finset.sum_congr rfl fun i _ ↦ Real.rpow_one (p i)
      _ = ∑ i : ι, p i := Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hzero_out i hi
      _ = 1 := hpsum
  have hF_deriv : HasDerivAt F (-matrixRenyiEntropy 1 A) 1 := by
    have hterm : ∀ i ∈ s, HasDerivAt (fun α : ℝ ↦ p i ^ α) (-Real.negMulLog (p i)) 1 := by
      intro i hi
      have hd := (hasDerivAt_id' (1 : ℝ)).const_rpow (Finset.mem_filter.mp hi).2
      have heq : Real.log (p i) * 1 * p i ^ (1 : ℝ) = -Real.negMulLog (p i) := by
        rw [Real.negMulLog_def, Real.rpow_one]; ring
      exact heq ▸ hd
    have hsum_d : HasDerivAt F (∑ i ∈ s, -Real.negMulLog (p i)) 1 := HasDerivAt.fun_sum hterm
    have hd_eq : (∑ i ∈ s, -Real.negMulLog (p i)) = -matrixRenyiEntropy 1 A := by
      rw [matrixRenyiEntropy_one, hρ.vonNeumannEntropy_eq_sum_negMulLog, ← Finset.sum_neg_distrib]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simp [hzero_out i hi]
    exact hd_eq ▸ hsum_d
  set g : ℝ → ℝ := fun α ↦ Real.log (F α)
  have hg1 : g 1 = 0 := by simp [g, hF1]
  have hg_deriv : HasDerivAt g (-matrixRenyiEntropy 1 A) 1 := by
    simpa only [hF1, div_one] using hF_deriv.log (by linarith : F 1 ≠ 0)
  have hslope : Tendsto (fun α : ℝ ↦ -slope g 1 α) (𝓝[≠] 1) (𝓝 (matrixRenyiEntropy 1 A)) := by
    simpa only [neg_neg] using (hasDerivAt_iff_tendsto_slope.mp hg_deriv).neg
  rw [continuousAt_iff_punctured_nhds]
  refine hslope.congr' ?_
  have hev : ∀ᶠ α : ℝ in 𝓝[≠] (1 : ℝ), 0 < α ∧ α ≠ 1 := by
    refine Filter.eventually_inf_principal.mpr ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with α hα hne
    exact ⟨hα, Set.mem_compl_singleton_iff.mp hne⟩
  filter_upwards [hev] with α ⟨hα0, hα1⟩
  have hF_eq : F α = ∑ i : ι, p i ^ α := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    rw [hzero_out i hi, Real.zero_rpow hα0.ne']
  rw [slope_def_field, hg1, sub_zero, matrixRenyiEntropy_eq_log_sum_eigenvalues_rpow hα1 hA,
    ← hF_eq]
  simp only [g, div_eq_inv_mul]
  rw [show (α - 1)⁻¹ = -(1 - α)⁻¹ by rw [← neg_sub, inv_neg], neg_mul, neg_neg]

/-- Filter-limit formulation `matrixRenyiEntropy α A → matrixRenyiEntropy 1 A` as `α → 1`. -/
theorem tendsto_matrixRenyiEntropy_nhds_one [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hdiag : ∀ i : ι, A i i = 1) :
    Tendsto (fun α : ℝ ↦ matrixRenyiEntropy α A) (𝓝 1) (𝓝 (matrixRenyiEntropy 1 A)) :=
  continuousAt_matrixRenyiEntropy_one hA hdiag

/-- Punctured-neighborhood limit at $\alpha = 1$:
$\lim_{\alpha \to 1, \alpha \neq 1} H_\alpha(A) = H_1(A)$. -/
theorem tendsto_matrixRenyiEntropy_nhdsWithin_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i : ι, A i i = 1) :
    Tendsto (fun α : ℝ ↦ matrixRenyiEntropy α A) (𝓝[≠] 1) (𝓝 (matrixRenyiEntropy 1 A)) :=
  continuousAt_iff_punctured_nhds.mp (continuousAt_matrixRenyiEntropy_one hA hdiag)

/-- On nonempty finite `ι`, if `A` and `B` are positive semidefinite with unit diagonal, then
$\alpha \mapsto I_\alpha(A; B)$ is continuous at $\alpha = 1$. -/
theorem continuousAt_matrixMutualInfo_one [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hdA : ∀ i : ι, A i i = 1) (hdB : ∀ i : ι, B i i = 1) :
    ContinuousAt (fun α : ℝ ↦ matrixMutualInfo α A B) 1 := by
  obtain ⟨hAB, hdAB⟩ := posSemidef_hadamard_unitDiag hA hB hdA hdB
  exact ((continuousAt_matrixRenyiEntropy_one hA hdA).add
    (continuousAt_matrixRenyiEntropy_one hB hdB)).sub
    (continuousAt_matrixRenyiEntropy_one hAB hdAB)

/-- On nonempty `ι`, $\alpha \mapsto \mathcal{L}_{\mathrm{reg}}(\alpha)$ is continuous at
$\alpha = 1$ for row-normalized feature matrices `Z₁` and `Z₂`. -/
theorem continuousAt_bottleneckRegularizer_one [Nonempty ι] {κ₁ κ₂ : Type*} [Fintype κ₁]
    [Fintype κ₂] {Z₁ : Matrix ι κ₁ ℝ} {Z₂ : Matrix ι κ₂ ℝ} (hZ₁ : HasUnitRows Z₁)
    (hZ₂ : HasUnitRows Z₂) :
    ContinuousAt (fun α : ℝ ↦ bottleneckRegularizer α Z₁ Z₂) 1 :=
  continuousAt_matrixMutualInfo_one (posSemidef_featureGram Z₁) (posSemidef_featureGram Z₂)
    (featureGram_diag_eq_one hZ₁) (featureGram_diag_eq_one hZ₂)
end ContinuityAtOne

section Witness
/-- Concrete row-normalized $2 \times 2$ encoder feature matrix with rows $(1, 0)$ and
$(3/5, 4/5)$. -/
noncomputable def witnessEncoderFeatures : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ))

/-- Concrete row-normalized $2 \times 2$ projector feature matrix with rows $(1, 0)$ and
$(4/5, 3/5)$. -/
noncomputable def witnessProjectorFeatures : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then (4 / 5 : ℝ) else (3 / 5 : ℝ))

/-- Concrete row-normalized $2 \times 2$ encoder and projector feature matrices with distinct Gram
matrices satisfying $0 < H_2(Z_1 Z_1^\top) < \log 2$ and $0 < \mathcal{L}_{\mathrm{reg}}(2)$. -/
theorem exists_fin_two_unitRows_bottleneckRegularizer_pos :
    HasUnitRows witnessEncoderFeatures ∧
      HasUnitRows witnessProjectorFeatures ∧
      featureGram witnessEncoderFeatures ≠ featureGram witnessProjectorFeatures ∧
      0 < matrixRenyiEntropy 2 (featureGram witnessEncoderFeatures) ∧
      matrixRenyiEntropy 2 (featureGram witnessEncoderFeatures) < Real.log 2 ∧
      0 < bottleneckRegularizer 2 witnessEncoderFeatures witnessProjectorFeatures := by
  have hZ₁ : HasUnitRows witnessEncoderFeatures := by
    intro i; fin_cases i <;> simp [witnessEncoderFeatures, Fin.sum_univ_two]; norm_num
  have hZ₂ : HasUnitRows witnessProjectorFeatures := by
    intro i; fin_cases i <;> simp [witnessProjectorFeatures, Fin.sum_univ_two]; norm_num
  have hne : featureGram witnessEncoderFeatures ≠ featureGram witnessProjectorFeatures := by
    intro heq; have h01 := congr_fun (congr_fun heq 0) 1
    simp only [featureGram_apply, witnessEncoderFeatures, witnessProjectorFeatures,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply] at h01; norm_num at h01
  have hH₁ : matrixRenyiEntropy 2 (featureGram witnessEncoderFeatures) = -Real.log (17 / 25) := by
    rw [matrixRenyiEntropy_two_featureGram]; congr 2
    simp only [Fintype.card_fin, featureGram_apply, witnessEncoderFeatures, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply]; norm_num
  have hH₂ :
      matrixRenyiEntropy 2 (featureGram witnessProjectorFeatures) = -Real.log (41 / 50) := by
    rw [matrixRenyiEntropy_two_featureGram]; congr 2
    simp only [Fintype.card_fin, featureGram_apply, witnessProjectorFeatures, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply]; norm_num
  have hHAB : matrixRenyiEntropy 2
      (featureGram witnessEncoderFeatures ⊙ featureGram witnessProjectorFeatures) =
      -Real.log (769 / 1250) := by
    have hpsd := (posSemidef_featureGram witnessEncoderFeatures).hadamard
      (posSemidef_featureGram witnessProjectorFeatures)
    rw [matrixRenyiEntropy_two_eq_neg_log_sum_sq hpsd.isHermitian]; congr 2
    simp only [Fintype.card_fin, hadamard_apply, featureGram_apply, witnessEncoderFeatures,
      witnessProjectorFeatures, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]; norm_num
  have hH₁_pos : 0 < matrixRenyiEntropy 2 (featureGram witnessEncoderFeatures) := by
    rw [hH₁, neg_pos]; exact Real.log_neg (by positivity) (by norm_num)
  have hH₁_lt : matrixRenyiEntropy 2 (featureGram witnessEncoderFeatures) < Real.log 2 := by
    rw [hH₁, ← Real.log_inv]; exact Real.log_lt_log (by positivity) (by norm_num)
  have hreg_pos :
      0 < bottleneckRegularizer 2 witnessEncoderFeatures witnessProjectorFeatures := by
    rw [bottleneckRegularizer_def, matrixMutualInfo_def, hH₁, hH₂, hHAB]
    have hadd : -Real.log (17 / 25) + -Real.log (41 / 50) = -Real.log (697 / 1250) := by
      rw [← neg_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hadd]
    have hlt : Real.log (697 / 1250) < Real.log (769 / 1250) :=
      Real.log_lt_log (by positivity) (by norm_num)
    linarith
  exact ⟨hZ₁, hZ₂, hne, hH₁_pos, hH₁_lt, hreg_pos⟩
end Witness

end Papers.arxiv_2503_00507
end
