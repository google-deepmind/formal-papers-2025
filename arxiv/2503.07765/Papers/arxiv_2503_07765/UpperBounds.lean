module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nelson, Behrouz Farhang-Boroujeny,
   "Theoretical Analysis of Multi-coding with Arbitrary Correlations Among the Codes",
   arXiv:2503.07765 (v3), https://arxiv.org/abs/2503.07765. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07765.Basic
public import Papers.arxiv_2503_07765.QuasiBiorthogonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Upper Bounds on Symbol Error Probability and $M = 2$ Orthogonal-Boundary Analysis

This module formalizes Section V (`sec:UpperBound`) and Figures 1–2 (`biortho_vectors.pgf`,
`biortho_constellation.pgf`), covering equations (57)–(72) of `arXiv:2503.07765v3`.

## Main declarations

- `Papers.arxiv_2503_07765.biorthoBoundaryVec0`,
  `Papers.arxiv_2503_07765.biorthoBoundaryVec1`, and
  `Papers.arxiv_2503_07765.biorthoBoundary_orthonormal`: orthonormal decision-boundary axes
  $\mathbf{d}_0 = \frac{\mathbf{s}_0 - \mathbf{s}_1}{\|\mathbf{s}_0 - \mathbf{s}_1\|}$ and
  $\mathbf{d}_1 = \frac{\mathbf{s}_0 + \mathbf{s}_1}{\|\mathbf{s}_0 + \mathbf{s}_1\|}$ for $M = 2$
  (equations (57)–(58) and Figure 1).
- `Papers.arxiv_2503_07765.biorthoTwoCorrectProb_eq_prod` and
  `Papers.arxiv_2503_07765.biorthoTwoErrorProb_eq`: exact $Q$-function product formulas
  $P_c = \prod_{k=0}^1 [1 - Q(\sqrt{2\mathcal{E}\rho_k^2/N_0})]$ and $P_e = 1 - P_c$ for
  $M = 2$ quasi-biorthogonal signaling in arbitrary ambient dimension $L \ge 2$
  (equations (59)–(65)).
- `Papers.arxiv_2503_07765.biorthoConstellationAngle` and
  `Papers.arxiv_2503_07765.biorthoConstellationAngle_eq`: rotation angle
  $\theta = \arccos(\frac{1}{\sqrt{2}}(\mathbf{d}_0 + \mathbf{d}_1)^{\mathsf{T}}\mathbf{s}_0)$
  of the rotated QPSK constellation (equation (66) and Figure 2).
- `Papers.arxiv_2503_07765.quasiBiorthoPairRho0`,
  `Papers.arxiv_2503_07765.quasiBiorthoPairRho1`,
  `Papers.arxiv_2503_07765.quasiBiorthoCondErrorProb_le`, and
  `Papers.arxiv_2503_07765.quasiBiorthoErrorProb_le`: exact union upper bounds on
  $P_{e|+\mathbf{s}_i}$ and $P_e$ for $M$-ary quasi-biorthogonal signaling (equations (67)–(70)).
- `Papers.arxiv_2503_07765.quasiOrthoTwoErrorProb_eq` and
  `Papers.arxiv_2503_07765.quasiOrthoErrorProb_le`: $M = 2$ error probability and pairwise
  $Q$-function union upper bound for $M$-ary quasi-orthogonal signaling (equations (71)–(72)).

## Source correspondence

Formalizes Section V (`sec:UpperBound`, `sec:M4_special_case`, `sec:biortho_upper_bound`,
`sec:ortho_upper_bound`), Figures 1–2 (`biortho_vectors.pgf`, `biortho_constellation.pgf`), and
equations (57)–(72) in `non_ortho.tex` (`arXiv:2503.07765v3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07765

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace NNReal

/-! ### Orthogonal decision-boundary basis for $M = 2$ (eqs. 57–58, Fig. 1) -/

/-- First orthogonal decision-boundary unit vector
$\mathbf{d}_0 = \frac{\mathbf{s}_0 - \mathbf{s}_1}{\|\mathbf{s}_0 - \mathbf{s}_1\|}$ from
equation (57). -/
noncomputable def biorthoBoundaryVec0 {L : ℕ} (s₀ s₁ : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin L) :=
  (‖s₀ - s₁‖)⁻¹ • (s₀ - s₁)

/-- Second orthogonal decision-boundary unit vector
$\mathbf{d}_1 = \frac{\mathbf{s}_0 + \mathbf{s}_1}{\|\mathbf{s}_0 + \mathbf{s}_1\|}$ from
equation (58). -/
noncomputable def biorthoBoundaryVec1 {L : ℕ} (s₀ s₁ : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin L) :=
  (‖s₀ + s₁‖)⁻¹ • (s₀ + s₁)

/-- Combined `Fin 2`-indexed decision-boundary basis $\mathbf{D} = [\mathbf{d}_0\;\mathbf{d}_1]$.
-/
noncomputable def biorthoBoundaryBasis {L : ℕ} (s₀ s₁ : EuclideanSpace ℝ (Fin L)) :
    Fin 2 → EuclideanSpace ℝ (Fin L)
  | 0 => biorthoBoundaryVec0 s₀ s₁
  | 1 => biorthoBoundaryVec1 s₀ s₁

lemma biorthoBoundaryVec0_norm {L : ℕ} {s₀ s₁ : EuclideanSpace ℝ (Fin L)} (hne : s₀ ≠ s₁) :
    ‖biorthoBoundaryVec0 s₀ s₁‖ = 1 := by
  have hpos : 0 < ‖s₀ - s₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [biorthoBoundaryVec0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

lemma biorthoBoundaryVec1_norm {L : ℕ} {s₀ s₁ : EuclideanSpace ℝ (Fin L)} (hne : s₀ ≠ -s₁) :
    ‖biorthoBoundaryVec1 s₀ s₁‖ = 1 := by
  have hpos : 0 < ‖s₀ + s₁‖ := norm_pos_iff.mpr (fun h ↦ hne (eq_neg_of_add_eq_zero_left h))
  rw [biorthoBoundaryVec1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- For distinct, non-antipodal unit vectors $\mathbf{s}_0, \mathbf{s}_1$, the decision-boundary
vectors satisfy $\mathbf{d}_0^{\mathsf{T}}\mathbf{d}_1 = 0$ and form an orthonormal basis for the
2D subspace $\mathrm{span}\{\mathbf{s}_0, \mathbf{s}_1\}$ (Figure 1). -/
lemma biorthoBoundary_orthonormal {L : ℕ} {s₀ s₁ : EuclideanSpace ℝ (Fin L)}
    (hs₀ : ‖s₀‖ = 1) (hs₁ : ‖s₁‖ = 1) (hne : s₀ ≠ s₁) (hneg : s₀ ≠ -s₁) :
    Orthonormal ℝ (biorthoBoundaryBasis s₀ s₁) := by
  have h_orth : ⟪biorthoBoundaryVec0 s₀ s₁, biorthoBoundaryVec1 s₀ s₁⟫_ℝ = 0 := by
    simp only [biorthoBoundaryVec0, biorthoBoundaryVec1, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_add_right]
    have h00 : ⟪s₀, s₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs₀, one_pow]
    have h11 : ⟪s₁, s₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs₁, one_pow]
    have h01 : ⟪s₁, s₀⟫_ℝ = ⟪s₀, s₁⟫_ℝ := real_inner_comm s₀ s₁
    rw [h00, h11, h01]
    ring
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [biorthoBoundaryBasis]
  · rw [real_inner_self_eq_norm_sq, biorthoBoundaryVec0_norm hne, one_pow]; rfl
  · simp [h_orth]
  · simp [real_inner_comm, h_orth]
  · rw [real_inner_self_eq_norm_sq, biorthoBoundaryVec1_norm hneg, one_pow]; rfl

/-- On unit vectors, $\langle \mathbf{d}_0, \mathbf{s}_0 \rangle > 0$ and
$\langle \mathbf{d}_1, \mathbf{s}_0 \rangle > 0$. -/
lemma biorthoBoundary_inner_pos {L : ℕ} {s₀ s₁ : EuclideanSpace ℝ (Fin L)}
    (hs₀ : ‖s₀‖ = 1) (hs₁ : ‖s₁‖ = 1) (hne : s₀ ≠ s₁) (hneg : s₀ ≠ -s₁) :
    0 < ⟪biorthoBoundaryVec0 s₀ s₁, s₀⟫_ℝ ∧ 0 < ⟪biorthoBoundaryVec1 s₀ s₁, s₀⟫_ℝ := by
  have h_cs : |⟪s₀, s₁⟫_ℝ| ≤ 1 := by
    simpa [hs₀, hs₁, Real.norm_eq_abs] using abs_real_inner_le_norm s₀ s₁
  have h_lt1 : ⟪s₀, s₁⟫_ℝ < 1 := by
    refine lt_of_le_of_ne (le_trans (le_abs_self _) h_cs) fun heq ↦ hne ?_
    have hsq : ‖s₀ - s₁‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hs₀, hs₁, heq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have h_gt_neg1 : -1 < ⟪s₀, s₁⟫_ℝ := by
    refine lt_of_le_of_ne (by linarith [neg_le_abs ⟪s₀, s₁⟫_ℝ]) fun heq ↦ hneg ?_
    have hsq : ‖s₀ + s₁‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hs₀, hs₁, ← heq]; ring
    exact add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have h0_pos : 0 < ‖s₀ - s₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1_pos : 0 < ‖s₀ + s₁‖ := norm_pos_iff.mpr (fun h ↦ hneg (eq_neg_of_add_eq_zero_left h))
  have h_inn0 : ⟪biorthoBoundaryVec0 s₀ s₁, s₀⟫_ℝ = (‖s₀ - s₁‖)⁻¹ * (1 - ⟪s₀, s₁⟫_ℝ) := by
    rw [biorthoBoundaryVec0, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      hs₀, one_pow, real_inner_comm s₀ s₁]
  have h_inn1 : ⟪biorthoBoundaryVec1 s₀ s₁, s₀⟫_ℝ = (‖s₀ + s₁‖)⁻¹ * (1 + ⟪s₀, s₁⟫_ℝ) := by
    rw [biorthoBoundaryVec1, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
      hs₀, one_pow, real_inner_comm s₀ s₁]
  rw [h_inn0, h_inn1]
  exact ⟨mul_pos (inv_pos.mpr h0_pos) (by linarith), mul_pos (inv_pos.mpr h1_pos) (by linarith)⟩

/-- Pairwise projection coefficients $\rho_{i,j,0}$ and $\rho_{i,j,1}$ from equation (69a)-(69b):
$\rho_{i,j,0} =
\frac{(\mathbf{s}_i - \mathbf{s}_j)^{\mathsf{T}}\mathbf{s}_j}{\|\mathbf{s}_i - \mathbf{s}_j\|}$
and $\rho_{i,j,1} =
\frac{(\mathbf{s}_i + \mathbf{s}_j)^{\mathsf{T}}\mathbf{s}_j}{\|\mathbf{s}_i + \mathbf{s}_j\|}$. -/
noncomputable def quasiBiorthoPairRho0 {L : ℕ} (s_i s_j : EuclideanSpace ℝ (Fin L)) : ℝ :=
  ⟪s_i - s_j, s_j⟫_ℝ / ‖s_i - s_j‖

/-- Second pairwise projection coefficient $\rho_{i,j,1}$ from equation (69). -/
noncomputable def quasiBiorthoPairRho1 {L : ℕ} (s_i s_j : EuclideanSpace ℝ (Fin L)) : ℝ :=
  ⟪s_i + s_j, s_j⟫_ℝ / ‖s_i + s_j‖

lemma quasiBiorthoPairRho0_sq_eq {L : ℕ} (s₀ s₁ : EuclideanSpace ℝ (Fin L)) :
    quasiBiorthoPairRho0 s₁ s₀ ^ 2 = ⟪biorthoBoundaryVec0 s₀ s₁, s₀⟫_ℝ ^ 2 := by
  simp only [quasiBiorthoPairRho0, biorthoBoundaryVec0, real_inner_smul_left]
  rw [norm_sub_rev s₁ s₀, inner_sub_left, inner_sub_left, real_inner_comm s₀ s₁]
  ring_nf

lemma quasiBiorthoPairRho1_sq_eq {L : ℕ} (s₀ s₁ : EuclideanSpace ℝ (Fin L)) :
    quasiBiorthoPairRho1 s₁ s₀ ^ 2 = ⟪biorthoBoundaryVec1 s₀ s₁, s₀⟫_ℝ ^ 2 := by
  simp only [quasiBiorthoPairRho1, biorthoBoundaryVec1, real_inner_smul_left]
  rw [add_comm s₁ s₀]
  ring

/-- On unit vectors, $\langle \mathbf{d}_0, \mathbf{s}_0 \rangle^2 +
\langle \mathbf{d}_1, \mathbf{s}_0 \rangle^2 = 1$, i.e. $\rho_0^2 + \rho_1^2 = 1$. -/
lemma biorthoBoundary_rho_sq_sum {L : ℕ} {s₀ s₁ : EuclideanSpace ℝ (Fin L)}
    (hs₀ : ‖s₀‖ = 1) (hs₁ : ‖s₁‖ = 1) (hne : s₀ ≠ s₁) (hneg : s₀ ≠ -s₁) :
    ⟪biorthoBoundaryVec0 s₀ s₁, s₀⟫_ℝ ^ 2 + ⟪biorthoBoundaryVec1 s₀ s₁, s₀⟫_ℝ ^ 2 = 1 := by
  have hκ : ⟪s₀, s₁⟫_ℝ = ⟪s₁, s₀⟫_ℝ := real_inner_comm s₁ s₀
  have h00 : ⟪s₀, s₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs₀, one_pow]
  have hn0 : ‖s₀ - s₁‖ ^ 2 = 2 * (1 - ⟪s₀, s₁⟫_ℝ) := by
    rw [norm_sub_sq_real, hs₀, hs₁]; ring
  have hn1 : ‖s₀ + s₁‖ ^ 2 = 2 * (1 + ⟪s₀, s₁⟫_ℝ) := by
    rw [norm_add_sq_real, hs₀, hs₁]; ring
  have h0_pos : 0 < ‖s₀ - s₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have h1_pos : 0 < ‖s₀ + s₁‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (fun h ↦ hneg (eq_neg_of_add_eq_zero_left h)))
  have hd0 : ⟪biorthoBoundaryVec0 s₀ s₁, s₀⟫_ℝ ^ 2 = (1 - ⟪s₀, s₁⟫_ℝ) ^ 2 / ‖s₀ - s₁‖ ^ 2 := by
    simp only [biorthoBoundaryVec0, real_inner_smul_left, inner_sub_left, h00, hκ]
    field_simp
  have hd1 : ⟪biorthoBoundaryVec1 s₀ s₁, s₀⟫_ℝ ^ 2 = (1 + ⟪s₀, s₁⟫_ℝ) ^ 2 / ‖s₀ + s₁‖ ^ 2 := by
    simp only [biorthoBoundaryVec1, real_inner_smul_left, inner_add_left, h00, hκ]
    field_simp
  rw [hd0, hd1, hn0, hn1]
  have h1m : 1 - ⟪s₀, s₁⟫_ℝ ≠ 0 := by linarith
  have h1p : 1 + ⟪s₀, s₁⟫_ℝ ≠ 0 := by linarith
  field_simp [h1m, h1p]
  ring

/-! ### Exact $M = 2$ quasi-biorthogonal probabilities via $\mathbf{D}$ (eqs. 59–65) -/

/-- For two distinct, non-antipodal vectors $\mathbf{s}_0, \mathbf{s}_1$, the decision region
$D_0^+$ for $+\mathbf{s}_0$ in the $M = 2$ quasi-biorthogonal code
$\{\pm\mathbf{s}_0, \pm\mathbf{s}_1\}$
coincides with the first quadrant $\{ \mathbf{x} : \mathbf{d}_0^{\mathsf{T}}\mathbf{x} > 0 \wedge
\mathbf{d}_1^{\mathsf{T}}\mathbf{x} > 0 \}$ (Figure 1). -/
lemma mem_quasiBiorthoDecisionRegionPlus_two_iff {L : ℕ} {s₀ s₁ : EuclideanSpace ℝ (Fin L)}
    (hne : s₀ ≠ s₁) (hneg : s₀ ≠ -s₁)
    (x : EuclideanSpace ℝ (Fin L)) :
    x ∈ quasiBiorthoDecisionRegionPlus ![s₀, s₁] 0 ↔
      0 < ⟪biorthoBoundaryVec0 s₀ s₁, x⟫_ℝ ∧ 0 < ⟪biorthoBoundaryVec1 s₀ s₁, x⟫_ℝ := by
  have h0_pos : 0 < ‖s₀ - s₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1_pos : 0 < ‖s₀ + s₁‖ := norm_pos_iff.mpr (fun h ↦ hneg (eq_neg_of_add_eq_zero_left h))
  have hd0 : ⟪biorthoBoundaryVec0 s₀ s₁, x⟫_ℝ = (‖s₀ - s₁‖)⁻¹ * (⟪s₀, x⟫_ℝ - ⟪s₁, x⟫_ℝ) := by
    simp [biorthoBoundaryVec0, real_inner_smul_left, inner_sub_left]
  have hd1 : ⟪biorthoBoundaryVec1 s₀ s₁, x⟫_ℝ = (‖s₀ + s₁‖)⁻¹ * (⟪s₀, x⟫_ℝ + ⟪s₁, x⟫_ℝ) := by
    simp [biorthoBoundaryVec1, real_inner_smul_left, inner_add_left]
    ring
  rw [hd0, hd1, mul_pos_iff_of_pos_left (inv_pos.mpr h0_pos),
    mul_pos_iff_of_pos_left (inv_pos.mpr h1_pos)]
  simp only [quasiBiorthoDecisionRegionPlus_def, Set.mem_ofPred_eq, Matrix.cons_val_zero]
  constructor
  · rintro ⟨h_pos, h_all⟩
    have h1 := h_all 1 (by decide)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_lt] at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · rintro ⟨hsub, hadd⟩
    refine ⟨by linarith, fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · change |⟪s₁, x⟫_ℝ| < ⟪s₀, x⟫_ℝ
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩

/-- Equations (64)–(65) for $M = 2$ quasi-biorthogonal signaling:
$P_{c|\pm\mathbf{s}_0} = \prod_{k=0}^{1} \left[1 -
Q\!\left(\sqrt{\frac{2\mathcal{E}\rho_k^2}{N_0}}\right)\right]$, where
$\rho_k = \mathbf{d}_k^{\mathsf{T}}\mathbf{s}_0$. -/
theorem biorthoTwoCorrectProb_eq_prod {L : ℕ} {s : Fin 2 → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD)
    (i : Fin 2) :
    quasiBiorthoCorrectProbPlus energy noisePSD s i =
      (1 - gaussianQ (√(2 * energy * ⟪biorthoBoundaryVec0 (s i) (s (1 - i)), s i⟫_ℝ ^ 2 /
          noisePSD))) *
      (1 - gaussianQ (√(2 * energy * ⟪biorthoBoundaryVec1 (s i) (s (1 - i)), s i⟫_ℝ ^ 2 /
          noisePSD))) := by
  set j : Fin 2 := 1 - i
  have hij : i ≠ j := by fin_cases i <;> decide
  have hne : s i ≠ s j := fun heq ↦ hij (hs.2.injective heq)
  have hneg : s i ≠ -s j := by
    intro heq
    have hlin : (1 : ℝ) • s i + (1 : ℝ) • s j = 0 := by simp [heq]
    have hcoeff := linearIndependent_iff'.mp hs.2 {i, j} (fun _ ↦ 1) (by
      rw [Finset.sum_pair hij]
      exact hlin) i (Finset.mem_insert_self i _)
    norm_num at hcoeff
  let d := biorthoBoundaryBasis (s i) (s j)
  have hd : Orthonormal ℝ d := biorthoBoundary_orthonormal (hs.1 i) (hs.1 j) hne hneg
  have h_pre : quasiBiorthoDecisionRegionPlus s i =
      (orthoProjCLM d) ⁻¹'
        {y : EuclideanSpace ℝ (Fin 2) | 0 < y.ofLp 0 ∧ 0 < y.ofLp 1} := by
    ext x
    have h_two : x ∈ quasiBiorthoDecisionRegionPlus s i ↔
        x ∈ quasiBiorthoDecisionRegionPlus ![s i, s j] 0 := by
      simp only [quasiBiorthoDecisionRegionPlus_def, Set.mem_ofPred_eq, Matrix.cons_val_zero]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, fun k hk ↦ ?_⟩
        fin_cases k
        · exact absurd rfl hk
        · simpa using h1 j hij.symm
      · rintro ⟨h0, h1⟩
        refine ⟨h0, fun k hk ↦ ?_⟩
        have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp [j] at hk ⊢
        subst hkj
        simpa using h1 1 (by decide)
    rw [h_two, mem_quasiBiorthoDecisionRegionPlus_two_iff hne hneg]
    rfl
  set var : ℝ≥0 := ⟨noisePSD / 2, by linarith⟩
  set σ : ℝ := √(noisePSD / 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  let Q₂ : Set (Fin 2 → ℝ) := {y | 0 < y 0 ∧ 0 < y 1}
  have h_Q₂_pre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      {y : EuclideanSpace ℝ (Fin 2) | 0 < y.ofLp 0 ∧ 0 < y.ofLp 1} = Q₂ := rfl
  have h_eucl_meas : MeasurableSet
      {y : EuclideanSpace ℝ (Fin 2) | 0 < y.ofLp 0 ∧ 0 < y.ofLp 1} :=
    (measurableSet_lt measurable_const
      ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _))).inter
    (measurableSet_lt measurable_const
      ((measurable_pi_apply 1).comp (WithLp.measurable_ofLp 2 _)))
  rw [quasiBiorthoCorrectProbPlus_def, awgnReceivedMeasure_def, h_pre]
  have hvar_eq : (noisePSD / 2) • (1 : Matrix (Fin L) (Fin L) ℝ) =
      (var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ) := rfl
  rw [hvar_eq, Measure.real,
    ← Measure.map_apply (orthoProjCLM d).measurable h_eucl_meas,
    orthoProjCLM_map_multivariateGaussian_eq_pi hd (√energy • s i) var,
    Measure.map_apply (WithLp.measurable_toLp 2 (Fin 2 → ℝ)) h_eucl_meas, h_Q₂_pre]
  have hQ₂_prod : Q₂ = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)) := by
    ext y
    simp only [Q₂, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioi,
      Fin.forall_fin_two]
  rw [hQ₂_prod, Measure.pi_pi]
  simp only [Fin.prod_univ_two, ENNReal.toReal_mul]
  have h_mean_k : ∀ k : Fin 2,
      (orthoProjCLM d (√energy • s i)).ofLp k =
        √energy * ⟪d k, s i⟫_ℝ := by
    intro k
    rw [orthoProjCLM_apply, real_inner_smul_right]
  have h_eval : ∀ k : Fin 2,
      (gaussianReal ((orthoProjCLM d (√energy • s i)).ofLp k) var (Set.Ioi 0)).toReal =
        1 - gaussianQ (√(2 * energy * ⟪d k, s i⟫_ℝ ^ 2 / noisePSD)) := by
    intro k
    have h_pos_rho : 0 < ⟪d k, s i⟫_ℝ := by
      have hp := biorthoBoundary_inner_pos (hs.1 i) (hs.1 j) hne hneg
      fin_cases k
      · exact hp.1
      · exact hp.2
    have h_std :
        ((gaussianReal ((orthoProjCLM d (√energy • s i)).ofLp k) var) (Set.Ioi 0)).toReal =
          1 - gaussianQ (((orthoProjCLM d (√energy • s i)).ofLp k) / σ) := by
      let m := (orthoProjCLM d (√energy • s i)).ofLp k
      have h_scale : (gaussianReal 0 1).map (fun t : ℝ ↦ m + σ * t) = gaussianReal m var := by
        have h1 := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 m σ
        have hσ2 : σ ^ 2 = noisePSD / 2 := Real.sq_sqrt (by linarith)
        have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = var := by
          ext; change σ ^ 2 * 1 = noisePSD / 2; rw [hσ2, mul_one]
        simp only [mul_zero, add_zero, hv] at h1
        exact h1
      have h_pre_Ioi : (fun t : ℝ ↦ m + σ * t) ⁻¹' Set.Ioi 0 = Set.Ioi (-(m / σ)) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Ioi]
        constructor <;> intro ht
        · have h1 : 0 < (m + σ * t) / σ := div_pos ht hσ_pos
          rw [add_div, mul_div_cancel_left₀ _ hσ_pos.ne'] at h1
          linarith
        · have h1 : 0 < m / σ + t := by linarith
          rw [← mul_div_cancel_left₀ t hσ_pos.ne', ← add_div] at h1
          exact (div_pos_iff_of_pos_right hσ_pos).mp h1
      change (gaussianReal m var).real (Set.Ioi 0) = 1 - gaussianQ (m / σ)
      rw [← h_scale, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi, h_pre_Ioi]
      change (gaussianReal 0 1).real (Set.Ioi (-(m / σ))) = _
      rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_neg]
    have h_arg : (orthoProjCLM d (√energy • s i)).ofLp k / σ =
        √(2 * energy * ⟪d k, s i⟫_ℝ ^ 2 / noisePSD) := by
      rw [h_mean_k k]
      have h_nonneg : 0 ≤ √energy * ⟪d k, s i⟫_ℝ / σ := by positivity
      refine (sq_eq_sq₀ h_nonneg (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp [hN.ne']
    rw [h_std, h_arg]
  rw [h_eval 0, h_eval 1]
  rfl

/-- Equation (65) for $M = 2$ quasi-biorthogonal signaling:
$P_e = 1 - \prod_{k=0}^{1} \left[1 -
Q\!\left(\sqrt{\frac{2\mathcal{E}\rho_k^2}{N_0}}\right)\right]$ when
$s = (\mathbf{s}_0, \mathbf{s}_1)$ is unit-norm and linearly independent. -/
theorem biorthoTwoErrorProb_eq {L : ℕ} {s : Fin 2 → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) :
    quasiBiorthoErrorProb energy noisePSD s =
      1 - (1 - gaussianQ (√(2 * energy * ⟪biorthoBoundaryVec0 (s 0) (s 1), s 0⟫_ℝ ^ 2 /
          noisePSD))) *
        (1 - gaussianQ (√(2 * energy * ⟪biorthoBoundaryVec1 (s 0) (s 1), s 0⟫_ℝ ^ 2 /
          noisePSD))) := by
  have h_symm_rho0 : ⟪biorthoBoundaryVec0 (s 1) (s 0), s 1⟫_ℝ ^ 2 =
      ⟪biorthoBoundaryVec0 (s 0) (s 1), s 0⟫_ℝ ^ 2 := by
    have h_eq0 := quasiBiorthoPairRho0_sq_eq (s 0) (s 1)
    have h_eq1 := quasiBiorthoPairRho0_sq_eq (s 1) (s 0)
    have h_swap : quasiBiorthoPairRho0 (s 0) (s 1) ^ 2 = quasiBiorthoPairRho0 (s 1) (s 0) ^ 2 := by
      simp only [quasiBiorthoPairRho0, inner_sub_left, real_inner_self_eq_norm_sq, hs.1 0, hs.1 1,
        one_pow, real_inner_comm, norm_sub_rev]
    rw [← h_eq1, h_swap, h_eq0]
  have h_symm_rho1 : ⟪biorthoBoundaryVec1 (s 1) (s 0), s 1⟫_ℝ ^ 2 =
      ⟪biorthoBoundaryVec1 (s 0) (s 1), s 0⟫_ℝ ^ 2 := by
    have h_eq0 := quasiBiorthoPairRho1_sq_eq (s 0) (s 1)
    have h_eq1 := quasiBiorthoPairRho1_sq_eq (s 1) (s 0)
    have h_swap : quasiBiorthoPairRho1 (s 0) (s 1) ^ 2 = quasiBiorthoPairRho1 (s 1) (s 0) ^ 2 := by
      simp only [quasiBiorthoPairRho1, inner_add_left, real_inner_self_eq_norm_sq, hs.1 0, hs.1 1,
        one_pow, real_inner_comm, add_comm (s 0) (s 1)]
      ring_nf
    rw [← h_eq1, h_swap, h_eq0]
  have hP0 := biorthoTwoCorrectProb_eq_prod hs hE hN 0
  have hP1 := biorthoTwoCorrectProb_eq_prod hs hE hN 1
  simp only [show (1 : Fin 2) - 0 = 1 by decide, show (1 : Fin 2) - 1 = 0 by decide] at hP0 hP1
  rw [h_symm_rho0, h_symm_rho1] at hP1
  rw [quasiBiorthoErrorProb_eq_one_sub_avg, Fin.sum_univ_two, hP0, hP1]
  norm_num
  ring

/-! ### QPSK constellation rotation angle $\theta$ (eq. 66, Fig. 2) -/

/-- Rotation angle $\theta = \arccos\!\left(\frac{1}{\sqrt{2}}
(\mathbf{d}_0 + \mathbf{d}_1)^{\mathsf{T}}\mathbf{s}_0\right)$ of the quasi-biorthogonal
constellation relative to orthogonal QPSK (equation (66), Figure 2). -/
noncomputable def biorthoConstellationAngle {L : ℕ} (s₀ s₁ : EuclideanSpace ℝ (Fin L)) : ℝ :=
  Real.arccos ((1 / √2) * ⟪biorthoBoundaryVec0 s₀ s₁ + biorthoBoundaryVec1 s₀ s₁, s₀⟫_ℝ)

/-- Explicit formula $\theta =
\arccos\!\left(\frac{\sqrt{1 - \kappa} + \sqrt{1 + \kappa}}{2}\right)$
in terms of the cross-correlation $\kappa = \langle \mathbf{s}_0, \mathbf{s}_1 \rangle$, showing
in particular the $|\theta|$ drop when $\kappa = 0.25$ ($\theta \approx 7.2^\circ$, Figure 2)
and $\theta = 0$ when $\mathbf{s}_0 \perp \mathbf{s}_1$. -/
theorem biorthoConstellationAngle_eq {L : ℕ} {s₀ s₁ : EuclideanSpace ℝ (Fin L)}
    (hs₀ : ‖s₀‖ = 1) (hs₁ : ‖s₁‖ = 1) (hne : s₀ ≠ s₁) (hneg : s₀ ≠ -s₁) :
    biorthoConstellationAngle s₀ s₁ =
      Real.arccos ((√(1 - ⟪s₀, s₁⟫_ℝ) + √(1 + ⟪s₀, s₁⟫_ℝ)) / 2) := by
  set κ := ⟪s₀, s₁⟫_ℝ
  have h_cs : |κ| ≤ 1 := by simpa [hs₀, hs₁, Real.norm_eq_abs] using abs_real_inner_le_norm s₀ s₁
  have h_lt1 : κ < 1 := by
    refine lt_of_le_of_ne (le_trans (le_abs_self _) h_cs) fun heq ↦ hne ?_
    have hsq : ‖s₀ - s₁‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hs₀, hs₁]
      change 1 ^ 2 - 2 * κ + 1 ^ 2 = 0
      rw [heq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have h_gt_neg1 : -1 < κ := by
    refine lt_of_le_of_ne (by linarith [neg_le_abs κ]) fun heq ↦ hneg ?_
    have hsq : ‖s₀ + s₁‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hs₀, hs₁]
      change 1 ^ 2 + 2 * κ + 1 ^ 2 = 0
      rw [← heq]; ring
    exact add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have h_norm0 : ‖s₀ - s₁‖ = √2 * √(1 - κ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [norm_sub_sq_real, hs₀, hs₁, Real.sq_sqrt (by linarith)]
    ring
  have h_norm1 : ‖s₀ + s₁‖ = √2 * √(1 + κ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [norm_add_sq_real, hs₀, hs₁, Real.sq_sqrt (by linarith)]
    ring
  have h00 : ⟪s₀, s₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs₀, one_pow]
  have h1m : 0 < √(1 - κ) := Real.sqrt_pos.mpr (by linarith)
  have h1p : 0 < √(1 + κ) := Real.sqrt_pos.mpr (by linarith)
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq_1m : √(1 - κ) ^ 2 = 1 - κ := Real.sq_sqrt (by linarith)
  have hsq_1p : √(1 + κ) ^ 2 = 1 + κ := Real.sq_sqrt (by linarith)
  have h_inn0 : ⟪biorthoBoundaryVec0 s₀ s₁, s₀⟫_ℝ = √((1 - κ) / 2) := by
    rw [biorthoBoundaryVec0, real_inner_smul_left, inner_sub_left, h00,
      show ⟪s₁, s₀⟫_ℝ = κ from real_inner_comm s₀ s₁, h_norm0, Real.sqrt_div (by linarith)]
    field_simp [h1m.ne', h2]
    exact hsq_1m.symm
  have h_inn1 : ⟪biorthoBoundaryVec1 s₀ s₁, s₀⟫_ℝ = √((1 + κ) / 2) := by
    rw [biorthoBoundaryVec1, real_inner_smul_left, inner_add_left, h00,
      show ⟪s₁, s₀⟫_ℝ = κ from real_inner_comm s₀ s₁, h_norm1, Real.sqrt_div (by linarith)]
    field_simp [h1p.ne', h2]
    exact hsq_1p.symm
  rw [biorthoConstellationAngle, inner_add_left, h_inn0, h_inn1]
  congr 1
  rw [Real.sqrt_div (by linarith), Real.sqrt_div (by linarith)]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [h2]
  rw [hsq2]

@[simp]
lemma biorthoConstellationAngle_orthogonal {L : ℕ} {s₀ s₁ : EuclideanSpace ℝ (Fin L)}
    (hs₀ : ‖s₀‖ = 1) (hs₁ : ‖s₁‖ = 1) (horth : ⟪s₀, s₁⟫_ℝ = 0) :
    biorthoConstellationAngle s₀ s₁ = 0 := by
  have hne : s₀ ≠ s₁ := by
    intro h
    rw [h, real_inner_self_eq_norm_sq, hs₁] at horth
    norm_num at horth
  have hneg : s₀ ≠ -s₁ := by
    intro h
    rw [h, inner_neg_left, real_inner_self_eq_norm_sq, hs₁] at horth
    norm_num at horth
  rw [biorthoConstellationAngle_eq hs₀ hs₁ hne hneg, horth]
  norm_num

/-! ### Pairwise union upper bounds for quasi-biorthogonal signaling (eqs. 67–70) -/

/-- The conditional symbol error probability $P_{e|+\mathbf{s}_i} = 1 - P_{c|+\mathbf{s}_i}$
is the AWGN probability of the error union
$\bigcup_{j \ne i} (A_{j+} \cup A_{j-} \cup A_{i-})$ (equation (67)) and is upper-bounded by
$\sum_{j \ne i} \left(1 - \prod_{k=0}^1 \left[1 -
Q\!\left(\sqrt{\frac{2\mathcal{E}\rho_{i,j,k}^2}{N_0}}\right)\right]\right)$ (equation (69)),
provided $M \ge 2$. -/
theorem quasiBiorthoCondErrorProb_le {L M : ℕ} (hM : 2 ≤ M)
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : IsUnitLinearIndepCode s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) (i : Fin M) :
    1 - quasiBiorthoCorrectProbPlus energy noisePSD s i ≤
      ∑ j ∈ Finset.univ.erase i,
        (1 -
          (1 - gaussianQ (√(2 * energy * quasiBiorthoPairRho0 (s j) (s i) ^ 2 / noisePSD))) *
          (1 - gaussianQ (√(2 * energy * quasiBiorthoPairRho1 (s j) (s i) ^ 2 / noisePSD)))) := by
  set μ := awgnReceivedMeasure energy noisePSD (s i)
  have h_prob : IsProbabilityMeasure μ := by
    rw [show μ = multivariateGaussian (√energy • s i)
      ((noisePSD / 2) • (1 : Matrix (Fin L) (Fin L) ℝ)) from rfl]
    infer_instance
  let E_j : Fin M → Set (EuclideanSpace ℝ (Fin L)) := fun j ↦
    (quasiBiorthoDecisionRegionPlus ![s i, s j] 0)ᶜ
  have h_compl_sub : (quasiBiorthoDecisionRegionPlus s i)ᶜ ⊆
      ⋃ j ∈ Finset.univ.erase i, E_j j := by
    intro x hx
    simp only [Set.mem_compl_iff, quasiBiorthoDecisionRegionPlus_def, Set.mem_ofPred_eq, not_and,
      not_forall, not_lt] at hx
    by_cases hx0 : 0 < ⟪s i, x⟫_ℝ
    · obtain ⟨j, hji, hj_ge⟩ := hx hx0
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩⟩
      simp only [E_j, Set.mem_compl_iff, quasiBiorthoDecisionRegionPlus_def, Set.mem_ofPred_eq,
        Matrix.cons_val_zero, not_and, not_forall, not_lt]
      intro _
      exact ⟨1, by decide, by simpa using hj_ge⟩
    · have hcard : 1 < (Finset.univ : Finset (Fin M)).card := by
        simpa [Finset.card_univ] using Nat.lt_of_lt_of_le (by decide : 1 < 2) hM
      obtain ⟨j, hj⟩ := Finset.exists_mem_ne hcard i
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hj.2, Finset.mem_univ _⟩, ?_⟩⟩
      simp only [E_j, Set.mem_compl_iff, quasiBiorthoDecisionRegionPlus_def, Set.mem_ofPred_eq,
        Matrix.cons_val_zero, not_and, not_forall, not_lt]
      intro h_pos
      exact False.elim (hx0 h_pos)
  have h_union_le : μ.real (quasiBiorthoDecisionRegionPlus s i)ᶜ ≤
      ∑ j ∈ Finset.univ.erase i, μ.real (E_j j) := by
    calc μ.real (quasiBiorthoDecisionRegionPlus s i)ᶜ
        ≤ μ.real (⋃ j ∈ Finset.univ.erase i, E_j j) :=
          measureReal_mono h_compl_sub (measure_ne_top μ _)
      _ ≤ ∑ j ∈ Finset.univ.erase i, μ.real (E_j j) :=
        measureReal_biUnion_finset_le _ _
  have h_lhs : μ.real (quasiBiorthoDecisionRegionPlus s i)ᶜ =
      1 - quasiBiorthoCorrectProbPlus energy noisePSD s i := by
    rw [measureReal_compl (measurableSet_quasiBiorthoDecisionRegionPlus s i)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    rfl
  rw [← h_lhs]
  refine h_union_le.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  let sPair : Fin 2 → EuclideanSpace ℝ (Fin L) := ![s i, s j]
  have hsPair : IsUnitLinearIndepCode sPair := by
    refine ⟨fun k ↦ by fin_cases k <;> exact hs.1 _, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc' : c 0 • s i + c 1 • s j = 0 := by simpa [sPair, Fin.sum_univ_two] using hc
    have hc_ext := linearIndependent_iff'.mp hs.2 {i, j}
      (fun m ↦ if m = i then c 0 else c 1)
      (by rw [Finset.sum_pair hji.symm]; simp [hji, hc'])
    fin_cases k
    · simpa [hji.symm] using hc_ext i (Finset.mem_insert_self i _)
    · simpa [hji] using hc_ext j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  have h_pair_prob := biorthoTwoCorrectProb_eq_prod hsPair hE hN 0
  have h_sPair0 : sPair 0 = s i := rfl
  have h_sPair1 : sPair (1 - 0) = s j := by simp [sPair]
  have h_ej_eq : E_j j = (quasiBiorthoDecisionRegionPlus sPair 0)ᶜ := rfl
  have h_prob_ej : μ.real (E_j j) =
      1 - quasiBiorthoCorrectProbPlus energy noisePSD sPair 0 := by
    rw [h_ej_eq, measureReal_compl (measurableSet_quasiBiorthoDecisionRegionPlus sPair 0)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    rfl
  rw [h_prob_ej, h_pair_prob, h_sPair0, h_sPair1,
    ← quasiBiorthoPairRho0_sq_eq, ← quasiBiorthoPairRho1_sq_eq]

/-- Equation (70): average symbol error probability union upper bound for $M \ge 2$
quasi-biorthogonal signaling:
$P_e \le \frac{1}{M}\sum_{i=0}^{M-1}\sum_{j \ne i}\left(1 - \prod_{k=0}^{1}
\left[1 - Q\!\left(\sqrt{\frac{2\mathcal{E}\rho_{i,j,k}^2}{N_0}}\right)\right]\right)$. -/
theorem quasiBiorthoErrorProb_le {L M : ℕ} (hM : 2 ≤ M)
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : IsUnitLinearIndepCode s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) :
    quasiBiorthoErrorProb energy noisePSD s ≤
      (1 / (M : ℝ)) * ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        (1 -
          (1 - gaussianQ (√(2 * energy * quasiBiorthoPairRho0 (s j) (s i) ^ 2 / noisePSD))) *
          (1 - gaussianQ (√(2 * energy * quasiBiorthoPairRho1 (s j) (s i) ^ 2 / noisePSD)))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_avg : quasiBiorthoErrorProb energy noisePSD s =
      (1 / (M : ℝ)) * ∑ i : Fin M, (1 - quasiBiorthoCorrectProbPlus energy noisePSD s i) := by
    rw [quasiBiorthoErrorProb_eq_one_sub_avg, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub]
    field_simp [hM_pos.ne']
  rw [h_avg]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact quasiBiorthoCondErrorProb_le hM hs hE hN i

/-! ### Pairwise $Q$-function error formula and union upper bound for quasi-orthogonal signaling
(eqs. 71–72) -/

private lemma quasiOrthoTwoCorrectProb_eq {L : ℕ} {s : Fin 2 → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD)
    (i j : Fin 2) (hij : i ≠ j) :
    quasiOrthoCorrectProb energy noisePSD s i =
      1 - gaussianQ (√(2 * energy * quasiBiorthoPairRho0 (s j) (s i) ^ 2 / noisePSD)) := by
  have hs_eq_ne : s i ≠ s j := fun heq ↦ hij (hs.2.injective heq)
  have hnorm_pos : 0 < ‖s i - s j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs_eq_ne)
  let d₀ := biorthoBoundaryVec0 (s i) (s j)
  let d_fn : Fin 1 → EuclideanSpace ℝ (Fin L) := fun _ ↦ d₀
  have hd_orth : Orthonormal ℝ d_fn := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a; fin_cases b
    dsimp only [d_fn, d₀]
    rw [real_inner_self_eq_norm_sq, biorthoBoundaryVec0_norm hs_eq_ne]
    simp
  have h_pre : quasiOrthoDecisionRegion s i =
      (orthoProjCLM d_fn) ⁻¹' {y : EuclideanSpace ℝ (Fin 1) | 0 < y.ofLp 0} := by
    ext x
    simp only [quasiOrthoDecisionRegion_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      orthoProjCLM_apply, d_fn, d₀, biorthoBoundaryVec0, real_inner_smul_left, inner_sub_left,
      mul_pos_iff_of_pos_left (inv_pos.mpr hnorm_pos)]
    constructor
    · intro h
      linarith [h j hij.symm]
    · intro h k hki
      have hkj : k = j := by fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all
      subst hkj
      linarith
  set var : ℝ≥0 := ⟨noisePSD / 2, by linarith⟩
  set σ : ℝ := √(noisePSD / 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have h_eucl_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | 0 < y.ofLp 0} :=
    measurableSet_lt measurable_const
      ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _))
  rw [quasiOrthoCorrectProb_def, awgnReceivedMeasure_def, h_pre]
  have hvar_eq : (noisePSD / 2) • (1 : Matrix (Fin L) (Fin L) ℝ) =
      (var : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ) := rfl
  rw [hvar_eq, Measure.real,
    ← Measure.map_apply (orthoProjCLM d_fn).measurable h_eucl_meas,
    orthoProjCLM_map_multivariateGaussian_eq_pi hd_orth (√energy • s i) var,
    Measure.map_apply (WithLp.measurable_toLp 2 (Fin 1 → ℝ)) h_eucl_meas]
  have h_pre_toLp : (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ⁻¹'
      {y : EuclideanSpace ℝ (Fin 1) | 0 < y.ofLp 0} =
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ)) := by
    ext y
    simp [Set.mem_Ioi, Fin.forall_fin_one]
  rw [h_pre_toLp, Measure.pi_pi, Fin.prod_univ_one]
  have h_mean : (orthoProjCLM d_fn (√energy • s i)).ofLp 0 = √energy * ⟪d₀, s i⟫_ℝ := by
    rw [orthoProjCLM_apply, real_inner_smul_right]
  have h_std :
      ((gaussianReal ((orthoProjCLM d_fn (√energy • s i)).ofLp 0) var) (Set.Ioi 0)).toReal =
        1 - gaussianQ (((orthoProjCLM d_fn (√energy • s i)).ofLp 0) / σ) := by
    let m := (orthoProjCLM d_fn (√energy • s i)).ofLp 0
    have h_scale : (gaussianReal 0 1).map (fun t : ℝ ↦ m + σ * t) = gaussianReal m var := by
      have h1 := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 m σ
      have hσ2 : σ ^ 2 = noisePSD / 2 := Real.sq_sqrt (by linarith)
      have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = var := by
        ext; change σ ^ 2 * 1 = noisePSD / 2; rw [hσ2, mul_one]
      simp only [mul_zero, add_zero, hv] at h1
      exact h1
    have h_pre_Ioi : (fun t : ℝ ↦ m + σ * t) ⁻¹' Set.Ioi 0 = Set.Ioi (-(m / σ)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi]
      constructor <;> intro ht
      · have h1 : 0 < (m + σ * t) / σ := div_pos ht hσ_pos
        rw [add_div, mul_div_cancel_left₀ _ hσ_pos.ne'] at h1
        linarith
      · have h1 : 0 < m / σ + t := by linarith
        rw [← mul_div_cancel_left₀ t hσ_pos.ne', ← add_div] at h1
        exact (div_pos_iff_of_pos_right hσ_pos).mp h1
    change (gaussianReal m var).real (Set.Ioi 0) = 1 - gaussianQ (m / σ)
    rw [← h_scale, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi, h_pre_Ioi]
    change (gaussianReal 0 1).real (Set.Ioi (-(m / σ))) = _
    rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_neg]
  have h_pos_d0 : 0 < ⟪d₀, s i⟫_ℝ := by
    have h_cs : |⟪s i, s j⟫_ℝ| ≤ 1 := by
      simpa [hs.1 i, hs.1 j, Real.norm_eq_abs] using abs_real_inner_le_norm (s i) (s j)
    have h_lt1 : ⟪s i, s j⟫_ℝ < 1 := by
      refine lt_of_le_of_ne (le_trans (le_abs_self _) h_cs) fun heq ↦ hs_eq_ne ?_
      have hsq : ‖s i - s j‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hs.1 i, hs.1 j, heq]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [show d₀ = biorthoBoundaryVec0 (s i) (s j) from rfl, biorthoBoundaryVec0,
      real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hs.1 i, one_pow,
      real_inner_comm (s i) (s j)]
    exact mul_pos (inv_pos.mpr hnorm_pos) (by linarith)
  have h_arg : (orthoProjCLM d_fn (√energy • s i)).ofLp 0 / σ =
      √(2 * energy * quasiBiorthoPairRho0 (s j) (s i) ^ 2 / noisePSD) := by
    rw [h_mean]
    have h_nonneg : 0 ≤ √energy * ⟪d₀, s i⟫_ℝ / σ := by positivity
    refine (sq_eq_sq₀ h_nonneg (Real.sqrt_nonneg _)).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), quasiBiorthoPairRho0_sq_eq]
    change energy * ⟪d₀, s i⟫_ℝ ^ 2 / (noisePSD / 2) =
      2 * energy * ⟪d₀, s i⟫_ℝ ^ 2 / noisePSD
    ring
  rw [h_std, h_arg]

/-- Equation (71) for $M = 2$ quasi-orthogonal signaling:
$P_e = Q\!\left(\sqrt{\frac{2\mathcal{E}\rho_0^2}{N_0}}\right)$ where
$\rho_0 = \mathbf{d}_0^{\mathsf{T}}\mathbf{s}_0 =
\sqrt{\frac{1 - \langle \mathbf{s}_0, \mathbf{s}_1 \rangle}{2}}$. -/
theorem quasiOrthoTwoErrorProb_eq {L : ℕ} {s : Fin 2 → EuclideanSpace ℝ (Fin L)}
    (hs : IsUnitLinearIndepCode s) {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) :
    quasiOrthoErrorProb energy noisePSD s =
      gaussianQ (√(2 * energy * quasiBiorthoPairRho0 (s 1) (s 0) ^ 2 / noisePSD)) := by
  have hP0 := quasiOrthoTwoCorrectProb_eq hs hE hN 0 1 (by decide)
  have hP1 := quasiOrthoTwoCorrectProb_eq hs hE hN 1 0 (by decide)
  have h_rho_sq : quasiBiorthoPairRho0 (s 0) (s 1) ^ 2 = quasiBiorthoPairRho0 (s 1) (s 0) ^ 2 := by
    simp only [quasiBiorthoPairRho0, inner_sub_left, real_inner_self_eq_norm_sq, hs.1 0, hs.1 1,
      one_pow, real_inner_comm, norm_sub_rev]
  rw [h_rho_sq] at hP1
  simp only [quasiOrthoErrorProb_def, Fin.sum_univ_two, hP0, hP1]
  norm_num
  ring

/-- Equation (72): union upper bound for $M \ge 2$ quasi-orthogonal signaling:
$P_e \le \frac{1}{M}\sum_{i=0}^{M-1}\sum_{j \ne i}
Q\!\left(\sqrt{\frac{2\mathcal{E}\rho_{i,j,0}^2}{N_0}}\right)$. -/
theorem quasiOrthoErrorProb_le {L M : ℕ} (hM : 2 ≤ M)
    {s : Fin M → EuclideanSpace ℝ (Fin L)} (hs : IsUnitLinearIndepCode s)
    {energy noisePSD : ℝ} (hE : 0 < energy) (hN : 0 < noisePSD) :
    quasiOrthoErrorProb energy noisePSD s ≤
      (1 / (M : ℝ)) * ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        gaussianQ (√(2 * energy * quasiBiorthoPairRho0 (s j) (s i) ^ 2 / noisePSD)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_cond : ∀ i : Fin M,
      1 - quasiOrthoCorrectProb energy noisePSD s i ≤
        ∑ j ∈ Finset.univ.erase i,
          gaussianQ (√(2 * energy * quasiBiorthoPairRho0 (s j) (s i) ^ 2 / noisePSD)) := by
    intro i
    set μ := awgnReceivedMeasure energy noisePSD (s i)
    have h_prob : IsProbabilityMeasure μ := by
      rw [show μ = multivariateGaussian (√energy • s i)
        ((noisePSD / 2) • (1 : Matrix (Fin L) (Fin L) ℝ)) from rfl]
      infer_instance
    let E_j : Fin M → Set (EuclideanSpace ℝ (Fin L)) := fun j ↦ {x | ⟪s i, x⟫_ℝ ≤ ⟪s j, x⟫_ℝ}
    have h_compl_sub : (quasiOrthoDecisionRegion s i)ᶜ ⊆
        ⋃ j ∈ Finset.univ.erase i, E_j j := by
      intro x hx
      simp only [Set.mem_compl_iff, quasiOrthoDecisionRegion_iff, not_forall, not_lt] at hx
      obtain ⟨j, hj, hle⟩ := hx
      exact Set.mem_iUnion.mpr
        ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hle⟩⟩
    have h_union_le : μ.real (quasiOrthoDecisionRegion s i)ᶜ ≤
        ∑ j ∈ Finset.univ.erase i, μ.real (E_j j) := by
      calc μ.real (quasiOrthoDecisionRegion s i)ᶜ
          ≤ μ.real (⋃ j ∈ Finset.univ.erase i, E_j j) :=
            measureReal_mono h_compl_sub (measure_ne_top μ _)
        _ ≤ ∑ j ∈ Finset.univ.erase i, μ.real (E_j j) :=
          measureReal_biUnion_finset_le _ _
    have h_lhs : μ.real (quasiOrthoDecisionRegion s i)ᶜ =
        1 - quasiOrthoCorrectProb energy noisePSD s i := by
      rw [measureReal_compl (measurableSet_quasiOrthoDecisionRegion s i)]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one]
      rfl
    rw [← h_lhs]
    refine h_union_le.trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    let sPair : Fin 2 → EuclideanSpace ℝ (Fin L) := ![s i, s j]
    have hsPair : IsUnitLinearIndepCode sPair := by
      refine ⟨fun k ↦ by fin_cases k <;> exact hs.1 _, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hc' : c 0 • s i + c 1 • s j = 0 := by simpa [sPair, Fin.sum_univ_two] using hc
      have hc_ext := linearIndependent_iff'.mp hs.2 {i, j}
        (fun m ↦ if m = i then c 0 else c 1)
        (by rw [Finset.sum_pair hji.symm]; simp [hji, hc'])
      fin_cases k
      · simpa [hji.symm] using hc_ext i (Finset.mem_insert_self i _)
      · simpa [hji] using hc_ext j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have h_ej_eq : E_j j = (quasiOrthoDecisionRegion sPair 0)ᶜ := by
      ext x
      simp only [E_j, Set.mem_compl_iff, quasiOrthoDecisionRegion_iff, Set.mem_ofPred_eq,
        not_forall, not_lt]
      constructor
      · intro h
        exact ⟨1, by decide, by simpa [sPair] using h⟩
      · rintro ⟨k, hk, hle⟩
        fin_cases k
        · exact absurd rfl hk
        · simpa [sPair] using hle
    have h_half : μ.real (E_j j) =
        gaussianQ (√(2 * energy * quasiBiorthoPairRho0 (s j) (s i) ^ 2 / noisePSD)) := by
      have h0 := quasiOrthoTwoCorrectProb_eq hsPair hE hN 0 1 (by decide)
      have hs0 : sPair 0 = s i := rfl
      have hs1 : sPair 1 = s j := rfl
      rw [hs0, hs1] at h0
      rw [h_ej_eq, measureReal_compl (measurableSet_quasiOrthoDecisionRegion sPair 0)]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one]
      change 1 - quasiOrthoCorrectProb energy noisePSD sPair 0 = _
      rw [h0]
      ring
    exact le_of_eq h_half
  have h_avg : quasiOrthoErrorProb energy noisePSD s =
      (1 / (M : ℝ)) * ∑ i : Fin M, (1 - quasiOrthoCorrectProb energy noisePSD s i) := by
    rw [quasiOrthoErrorProb_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub]
    field_simp [hM_pos.ne']
  rw [h_avg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_cond i) (by positivity)

end Papers.arxiv_2503_07765
