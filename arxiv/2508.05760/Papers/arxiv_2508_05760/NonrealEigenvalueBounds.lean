module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susie Lu, John Urschel, "On the Maximum
   Spread of Non-Negative Matrices", arXiv:2508.05760 (v2), https://arxiv.org/abs/2508.05760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/

public import PaperLib.Analysis.Matrix.SpectralSpread

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Non-Real Eigenvalue Modulus, Real-Part, and Perron-Distance Bounds for Nonnegative Matrices

For a finite entrywise nonnegative real square matrix `A : Matrix n n ℝ` with elementwise maximum
norm `‖A‖ ≤ 1`, this module establishes the symmetrized minimum matrix `minTranspose`, the
nonnegative Frobenius–Perron slack functional `spreadSlackGamma`, sharp Perron-root quadratic
upper bounds on `‖μ‖ ^ 2` and `μ.re ^ 2` for every non-real complex eigenvalue `μ` of `A`,
uniform dimension-linear corollaries `‖μ‖ ≤ card n / 2` and
`|μ.re| ≤ (3 + √57) / 24 * card n`, `2 × 2` real-spectrum rigidity, the quadratic bound on
`‖(perronRoot A : ℂ) - μ‖ ^ 2`, and 1-to-1 recalls of Bendixson's inequality and Constantine's
real-part lower bound. All declarations live in `namespace Papers.arxiv_2508_05760` under
standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2508.05760v2`)

- Lemma 3 (`\label{lm:bounds}`, lines 208–265):
  `Papers.arxiv_2508_05760.minTranspose`, `Papers.arxiv_2508_05760.spreadSlackGamma`,
  `Papers.arxiv_2508_05760.spreadSlackGamma_nonneg`,
  `Papers.arxiv_2508_05760.sum_norm_sq_remRoots_le_of_mem_spectrum_of_im_ne_zero`,
  `Papers.arxiv_2508_05760.norm_sq_le_min_of_mem_spectrum_of_im_ne_zero`,
  `Papers.arxiv_2508_05760.re_sq_le_min_of_mem_spectrum_of_im_ne_zero`, and
  `Papers.arxiv_2508_05760.nonreal_eigenvalue_norm_sq_and_re_sq_bounds`.
- Corollary 4 (`\label{co:bounds}`, lines 269–282):
  `Papers.arxiv_2508_05760.norm_le_card_div_two_of_mem_spectrum_of_im_ne_zero`,
  `Papers.arxiv_2508_05760.abs_re_le_of_mem_spectrum_of_im_ne_zero`, and
  `Papers.arxiv_2508_05760.nonreal_eigenvalue_norm_and_abs_re_bounds`.
- Lemma 5 (`\label{lm:symmetric-part-bound}`, lines 286–289):
  `Papers.arxiv_2508_05760.bendixson_re_mem_Icc` and
  `Papers.arxiv_2508_05760.abs_re_sub_re_le_realSpectralSpread_symmPart` (line 314).
- Lemma 6 (`\label{lm:real-part}`, lines 292–297):
  `Papers.arxiv_2508_05760.neg_card_div_two_le_re_of_mem_spectrum_of_norm_le_one`.
- Proof of Theorem 2 (`\label{thm:main}`, lines 320–332):
  `Papers.arxiv_2508_05760.norm_perronRoot_sub_sq_le_of_im_ne_zero` (lines 320–325) and
  `Papers.arxiv_2508_05760.im_eq_zero_of_mem_spectrum_of_card_eq_two` (line 332).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05760

open Matrix Polynomial

/-! ### Private Schur–Frobenius and Trace Bridges -/

section SchurBridges

open scoped Matrix.Norms.Frobenius in
private lemma sum_norm_sq_roots_charpoly_map_ofReal_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    ((A.map Complex.ofReal).charpoly.roots.map fun z : ℂ ↦ ‖z‖ ^ 2).sum ≤
      ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
  have hschur := sum_norm_sq_roots_charpoly_le_frobenius_norm_sq (A.map Complex.ofReal)
  rw [frobenius_norm_sq_eq_sum_normSq] at hschur
  refine hschur.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, Complex.normSq_ofReal, sq]

private lemma trace_sq_eq_sum_sq_roots_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    (M ^ 2).trace = (M.charpoly.roots.map fun z : ℂ ↦ z ^ 2).sum := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let M' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e M
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular M'
  have htr : (M ^ 2).trace = (M' ^ 2).trace := by
    have hpow : M' ^ 2 = reindex e e (M ^ 2) := (map_pow (reindexRingEquiv ℂ e) M 2).symm
    rw [hpow, trace, trace]
    simp only [diag_apply, reindex_apply, submatrix_apply]
    exact (e.symm.sum_comp fun i : n ↦ (M ^ 2) i i).symm
  rw [htr, trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT 2,
    ← charpoly_reindex e M, roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    Multiset.map_map]
  rfl

private lemma re_multiset_sum (s : Multiset ℂ) :
    s.sum.re = (s.map Complex.re).sum :=
  AddMonoidHom.map_multiset_sum Complex.reAddGroupHom s

private lemma multiset_sum_map_le {α : Type*} (s : Multiset α) {f g : α → ℝ}
    (hfg : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (hfg a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx))

end SchurBridges

open scoped ENNReal Matrix.Norms.Elementwise

/-! ### 1. Symmetrized Minimum Matrix `\hat{A}` and Slack Functional `\gamma(A)` -/

section MinTransposeAndSlack

/-- The symmetrized entrywise minimum matrix `\hat{A}` of a real square matrix `A`, with `(i, j)`
entry `min (A i j) (A j i)`. -/
def minTranspose {n : Type*} (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ min (A i j) (A j i)

/-- Definitional expansion of `minTranspose`. -/
theorem minTranspose_def {n : Type*} (A : Matrix n n ℝ) :
    minTranspose A = Matrix.of fun i j ↦ min (A i j) (A j i) := by
  rfl

@[simp, grind =]
theorem minTranspose_apply {n : Type*} (A : Matrix n n ℝ) (i j : n) :
    minTranspose A i j = min (A i j) (A j i) := by
  rfl

/-- For every real square matrix `A`, `minTranspose A` is symmetric. -/
theorem isSymm_minTranspose {n : Type*} (A : Matrix n n ℝ) : (minTranspose A).IsSymm :=
  IsSymm.ext fun i j ↦ by simp [min_comm]

/-- Transposing `A` leaves `minTranspose A` invariant. -/
@[simp]
theorem minTranspose_transpose {n : Type*} (A : Matrix n n ℝ) :
    minTranspose Aᵀ = minTranspose A := by
  ext i j
  simp [min_comm]

/-- A real square matrix `A` equals `minTranspose A` whenever `A` is symmetric. -/
theorem minTranspose_eq_self_of_isSymm {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    minTranspose A = A := by
  ext i j
  rw [minTranspose_apply, hA.apply i j, min_self]

/-- If `A` is entrywise nonnegative, then `minTranspose A` is entrywise nonnegative. -/
theorem minTranspose_nonneg {n : Type*} {A : Matrix n n ℝ} (hnn : ∀ i j, 0 ≤ A i j) (i j : n) :
    0 ≤ minTranspose A i j := by
  rw [minTranspose_apply]
  exact le_min (hnn i j) (hnn j i)

/-- Every entry of `minTranspose A` is bounded above by the corresponding entry of `A`. -/
theorem minTranspose_le_self {n : Type*} (A : Matrix n n ℝ) (i j : n) :
    minTranspose A i j ≤ A i j :=
  min_le_left (A i j) (A j i)

/-- The Frobenius–Perron slack functional
`γ(A) = n λ_max(A) - ∑_{i, j} min(A_{ij}, A_{ji}) +`
`∑_{i, j} (1 + min(A_{ij}, A_{ji}) - A_{ij}^2 - A_{ji}^2)`
associated with a finite real square matrix `A`. -/
def spreadSlackGamma {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  (Fintype.card n : ℝ) * perronRoot A - (∑ i : n, ∑ j : n, min (A i j) (A j i)) +
    ∑ i : n, ∑ j : n, (1 + min (A i j) (A j i) - (A i j) ^ 2 - (A j i) ^ 2)

/-- Definitional expansion of `spreadSlackGamma`. -/
theorem spreadSlackGamma_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    spreadSlackGamma A =
      (Fintype.card n : ℝ) * perronRoot A - (∑ i : n, ∑ j : n, min (A i j) (A j i)) +
        ∑ i : n, ∑ j : n, (1 + min (A i j) (A j i) - (A i j) ^ 2 - (A j i) ^ 2) := by
  rfl

/-- Exact squared-Frobenius identity in terms of `Fintype.card n`, `perronRoot A`, and
`spreadSlackGamma A`:
`∑ i, ∑ j, (A i j) ^ 2 = ((card n) ^ 2 + card n * perronRoot A - spreadSlackGamma A) / 2`. -/
theorem sum_sq_entries_eq_of_spreadSlackGamma {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (∑ i : n, ∑ j : n, (A i j) ^ 2) =
      ((Fintype.card n : ℝ) ^ 2 + (Fintype.card n : ℝ) * perronRoot A -
        spreadSlackGamma A) / 2 := by
  have hones : (∑ _i : n, ∑ _j : n, (1 : ℝ)) = (Fintype.card n : ℝ) ^ 2 := by
    simp [sq]
  have hsymm_sq : (∑ i : n, ∑ j : n, (A j i) ^ 2) = ∑ i : n, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_comm
  have hexp :
      (∑ i : n, ∑ j : n, (1 + min (A i j) (A j i) - (A i j) ^ 2 - (A j i) ^ 2)) =
        (Fintype.card n : ℝ) ^ 2 + (∑ i : n, ∑ j : n, min (A i j) (A j i)) -
          2 * ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hones, hsymm_sq]
    ring
  rw [spreadSlackGamma_def, hexp]
  ring

/-- For an entrywise nonnegative real square matrix `A`, the Perron root of `minTranspose A` is at
most `perronRoot A`. -/
theorem perronRoot_minTranspose_le {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) :
    perronRoot (minTranspose A) ≤ perronRoot A :=
  perronRoot_mono_of_nonneg (minTranspose_nonneg hnn) (minTranspose_le_self A)

/-- For an entrywise nonnegative real square matrix `A`, the sum of entries of `minTranspose A` is
at most `card n * perronRoot (minTranspose A)`, and
`perronRoot (minTranspose A) ≤ perronRoot A`. -/
theorem sum_minTranspose_le_card_mul_perronRoot {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) :
    (∑ i : n, ∑ j : n, minTranspose A i j) ≤
        (Fintype.card n : ℝ) * perronRoot (minTranspose A) ∧
      perronRoot (minTranspose A) ≤ perronRoot A :=
  ⟨sum_entries_le_card_mul_perronRoot_of_isSymm_nonneg (isSymm_minTranspose A)
      (minTranspose_nonneg hnn),
    perronRoot_minTranspose_le hnn⟩

/-- For an entrywise nonnegative real square matrix `A`,
`∑ i, ∑ j, min (A i j) (A j i) ≤ card n * perronRoot A`. -/
theorem sum_min_entries_le_card_mul_perronRoot {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) :
    (∑ i : n, ∑ j : n, min (A i j) (A j i)) ≤ (Fintype.card n : ℝ) * perronRoot A := by
  obtain ⟨hsum, hmono⟩ := sum_minTranspose_le_card_mul_perronRoot hnn
  have heq :
      (∑ i : n, ∑ j : n, min (A i j) (A j i)) = ∑ i : n, ∑ j : n, minTranspose A i j := by
    rfl
  rw [heq]
  exact hsum.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _))

/-- Entrywise quadratic inequality on `[0, 1]`: for `a, b ∈ [0, 1]`,
`0 ≤ 1 + min a b - a ^ 2 - b ^ 2`. -/
theorem one_add_min_sub_sq_sub_sq_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    0 ≤ 1 + min a b - a ^ 2 - b ^ 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    nlinarith
  · rw [min_eq_right hba]
    nlinarith

private lemma entry_le_one_of_norm_le_one {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hnorm : ‖A‖ ≤ 1) (i j : n) :
    A i j ≤ 1 :=
  (le_abs_self (A i j)).trans <| by
    simpa only [Real.norm_eq_abs] using
      (Matrix.norm_apply_le_norm A (i := i) (j := j)).trans hnorm

/-- Nonnegativity of `spreadSlackGamma`: if `A : Matrix n n ℝ` is entrywise nonnegative and
satisfies `‖A‖ ≤ 1` in the elementwise maximum norm, then `0 ≤ spreadSlackGamma A`. -/
theorem spreadSlackGamma_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) :
    0 ≤ spreadSlackGamma A := by
  have hfirst : 0 ≤ (Fintype.card n : ℝ) * perronRoot A - ∑ i : n, ∑ j : n, min (A i j) (A j i) :=
    sub_nonneg.mpr (sum_min_entries_le_card_mul_perronRoot hnn)
  have hsecond :
      0 ≤ ∑ i : n, ∑ j : n, (1 + min (A i j) (A j i) - (A i j) ^ 2 - (A j i) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      one_add_min_sub_sq_sub_sq_nonneg (hnn i j) (entry_le_one_of_norm_le_one hnorm i j)
        (hnn j i) (entry_le_one_of_norm_le_one hnorm j i)
  rw [spreadSlackGamma_def]
  exact add_nonneg hfirst hsecond

end MinTransposeAndSlack

/-! ### 2. Perron Root Properties and Non-Real Eigenvalue Quadratic Bounds -/

section PerronRootNormBounds

variable {n : Type*} [Fintype n]

private lemma nonempty_of_mem_spectrum_map_ofReal [DecidableEq n] {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    Nonempty n := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  exact Set.notMem_empty μ (spectrum.of_subsingleton (R := ℂ) (a := A.map Complex.ofReal) ▸ hμ)

private lemma norm_le_card_mul_norm_of_mem_spectrum [DecidableEq n] {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  have hne : Nonempty n := nonempty_of_mem_spectrum_map_ofReal hμ
  obtain ⟨v, hv_ne, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : n ↦ ‖v i‖)
    Finset.univ_nonempty
  have hvi₀_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    push Not at hle
    apply hv_ne
    ext j
    exact norm_le_zero_iff.mp ((hi₀_max j (Finset.mem_univ j)).trans hle)
  have hmul : ‖μ‖ * ‖v i₀‖ ≤ ((Fintype.card n : ℝ) * ‖A‖) * ‖v i₀‖ := by
    calc
      ‖μ‖ * ‖v i₀‖ = ‖(μ • v) i₀‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      _ = ‖((A.map Complex.ofReal) *ᵥ v) i₀‖ := by rw [hAv]
      _ = ‖∑ j : n, (A i₀ j : ℂ) * v j‖ := by rfl
      _ ≤ ∑ j : n, ‖(A i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : n, ‖A‖ * ‖v i₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (Matrix.norm_apply_le_norm A) (hi₀_max j (Finset.mem_univ j))
            (norm_nonneg _) (norm_nonneg A)
      _ = ((Fintype.card n : ℝ) * ‖A‖) * ‖v i₀‖ := by
          simp [mul_assoc]
  exact le_of_mul_le_mul_right hmul hvi₀_pos

/-- The Perron root of any finite real square matrix `A` satisfies
`perronRoot A ≤ card n * ‖A‖` in the elementwise maximum norm. -/
theorem perronRoot_le_card_mul_norm (A : Matrix n n ℝ) :
    perronRoot A ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  classical
  rcases isEmpty_or_nonempty n with hE | hN
  · rw [perronRoot_def]
    simp
  · have hle_enn :
        spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal ((Fintype.card n : ℝ) * ‖A‖) := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun μ hμ ↦ ?_
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (norm_le_card_mul_norm_of_mem_spectrum hμ)
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg A))).mp hle_enn

/-- If `A : Matrix n n ℝ` has elementwise maximum norm `‖A‖ ≤ 1`, then
`perronRoot A ≤ Fintype.card n`. -/
theorem perronRoot_le_card_of_norm_le_one {A : Matrix n n ℝ} (hnorm : ‖A‖ ≤ 1) :
    perronRoot A ≤ Fintype.card n :=
  (perronRoot_le_card_mul_norm A).trans <| by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)

end PerronRootNormBounds

section NonrealEigenvalueQuadraticBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex eigenvalue `μ` of a finite real square matrix `A` has modulus bounded above by
`perronRoot A`. -/
theorem norm_le_perronRoot_of_mem_spectrum {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ perronRoot A := by
  have hne : Nonempty n := nonempty_of_mem_spectrum_map_ofReal hμ
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ENNReal.coe_nnreal_eq,
    coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp hle

/-- Perron–Frobenius spectral membership: on a nonempty finite index type `n`, for every entrywise
nonnegative matrix `A : Matrix n n ℝ`, `(perronRoot A : ℂ)` belongs to
`spectrum ℂ (A.map Complex.ofReal)`. -/
theorem ofReal_perronRoot_mem_spectrum [Nonempty n] {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) :
    (perronRoot A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨r, hr, hρ, v, _, hv_ne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hnn
  have hr_eq : perronRoot A = r := by
    have h1 := spectralRadius_map_ofReal_eq_ofReal_perronRoot A
    rw [hρ] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (perronRoot_nonneg A), ENNReal.toReal_ofReal hr] at h2
  rw [hr_eq]
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ (v i : ℂ), ?_, ?_⟩
  · intro h0
    exact hv_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
  · ext i
    have hi := congrFun hAv i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact_mod_cast hi

/-- Complex-conjugate symmetry of the spectrum of a real square matrix: if
`μ ∈ spectrum ℂ (A.map Complex.ofReal)`, then `star μ ∈ spectrum ℂ (A.map Complex.ofReal)`. -/
theorem star_mem_spectrum_map_ofReal {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    star μ ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨v, hv_ne, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ star (v i), ?_, ?_⟩
  · intro h0
    exact hv_ne (funext fun i ↦ star_eq_zero.mp (congrFun h0 i))
  · ext i
    have hi := congrArg star (congrFun hAv i)
    simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, star_sum,
      star_mul', Complex.star_def, Complex.conj_ofReal] using hi

/-- If an entrywise nonnegative matrix `A : Matrix n n ℝ` has a complex eigenvalue `μ` with
`μ.im ≠ 0`, then `(perronRoot A : ℂ)`, `μ`, and `star μ` are three pairwise distinct roots of
`(A.map Complex.ofReal).charpoly`, so `{(perronRoot A : ℂ), μ, star μ}` is a submultiset of
`(A.map Complex.ofReal).charpoly.roots`. -/
theorem triple_roots_le_charpoly_roots_of_im_ne_zero {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal))
    (him : μ.im ≠ 0) :
    ({(perronRoot A : ℂ), μ, star μ} : Multiset ℂ) ≤ (A.map Complex.ofReal).charpoly.roots := by
  have hne : Nonempty n := nonempty_of_mem_spectrum_map_ofReal hμ
  let M : Matrix n n ℂ := A.map Complex.ofReal
  have hmonic : M.charpoly ≠ 0 := (charpoly_monic M).ne_zero
  have hr_mem : (perronRoot A : ℂ) ∈ M.charpoly.roots :=
    (mem_roots hmonic).mpr
      (mem_spectrum_iff_isRoot_charpoly.mp (ofReal_perronRoot_mem_spectrum hnn))
  have hμ_mem : μ ∈ M.charpoly.roots :=
    (mem_roots hmonic).mpr (mem_spectrum_iff_isRoot_charpoly.mp hμ)
  have hs_mem : star μ ∈ M.charpoly.roots :=
    (mem_roots hmonic).mpr (mem_spectrum_iff_isRoot_charpoly.mp (star_mem_spectrum_map_ofReal hμ))
  have hr_ne_μ : (perronRoot A : ℂ) ≠ μ := fun heq ↦ him (by
    have h := congrArg Complex.im heq
    simpa using h.symm)
  have hr_ne_s : (perronRoot A : ℂ) ≠ star μ := fun heq ↦ him (by
    have h := congrArg Complex.im heq
    simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im, zero_eq_neg] at h
    exact h)
  have hμ_ne_s : μ ≠ star μ := fun heq ↦ him (by
    have h := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith)
  rw [Multiset.le_iff_count]
  intro x
  change Multiset.count x ((perronRoot A : ℂ) ::ₘ μ ::ₘ {star μ}) ≤
    Multiset.count x M.charpoly.roots
  by_cases hx1 : x = (perronRoot A : ℂ)
  · subst hx1
    simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne hr_ne_μ,
      Multiset.count_eq_zero.mpr (Multiset.mem_singleton.not.mpr hr_ne_s), zero_add]
    exact Multiset.count_pos.mpr hr_mem
  · by_cases hx2 : x = μ
    · subst hx2
      simp only [Multiset.count_cons_of_ne hx1, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (Multiset.mem_singleton.not.mpr hμ_ne_s), zero_add]
      exact Multiset.count_pos.mpr hμ_mem
    · by_cases hx3 : x = star μ
      · subst hx3
        simp only [Multiset.count_cons_of_ne hx1, Multiset.count_cons_of_ne hx2,
          Multiset.count_singleton_self]
        exact Multiset.count_pos.mpr hs_mem
      · rw [Multiset.count_cons_of_ne hx1, Multiset.count_cons_of_ne hx2,
          Multiset.count_eq_zero.mpr (Multiset.mem_singleton.not.mpr hx3)]
        exact Nat.zero_le _

/-- Upper bound on the sum of squared moduli of the remaining characteristic roots
`(A.map Complex.ofReal).charpoly.roots - {(perronRoot A : ℂ), μ, star μ}` after removing one copy
each of `perronRoot A`, `μ`, and `star μ` when `μ.im ≠ 0`. -/
theorem sum_norm_sq_remRoots_le_of_mem_spectrum_of_im_ne_zero {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal))
    (him : μ.im ≠ 0) :
    (((A.map Complex.ofReal).charpoly.roots - {(perronRoot A : ℂ), μ, star μ}).map
        fun z : ℂ ↦ ‖z‖ ^ 2).sum ≤
      ((Fintype.card n : ℝ) ^ 2 + (Fintype.card n : ℝ) * perronRoot A - 2 * perronRoot A ^ 2 -
          spreadSlackGamma A) / 2 - 2 * ‖μ‖ ^ 2 := by
  have hsub := triple_roots_le_charpoly_roots_of_im_ne_zero hnn hμ him
  set remRoots := (A.map Complex.ofReal).charpoly.roots - {(perronRoot A : ℂ), μ, star μ}
  have hdecomp :
      (A.map Complex.ofReal).charpoly.roots = remRoots + {(perronRoot A : ℂ), μ, star μ} :=
    (Multiset.sub_add_cancel hsub).symm
  have hschur := sum_norm_sq_roots_charpoly_map_ofReal_le A
  rw [sum_sq_entries_eq_of_spreadSlackGamma A, hdecomp, Multiset.map_add,
    Multiset.sum_add] at hschur
  have htriple :
      (({(perronRoot A : ℂ), μ, star μ} : Multiset ℂ).map fun z : ℂ ↦ ‖z‖ ^ 2).sum =
        perronRoot A ^ 2 + 2 * ‖μ‖ ^ 2 := by
    change (((perronRoot A : ℂ) ::ₘ μ ::ₘ {star μ}).map fun z : ℂ ↦ ‖z‖ ^ 2).sum =
      perronRoot A ^ 2 + 2 * ‖μ‖ ^ 2
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_star]
    ring
  rw [htriple] at hschur
  linarith

/-- Non-real eigenvalue squared-modulus bound: for any entrywise nonnegative matrix
`A : Matrix n n ℝ` and any complex eigenvalue `μ` of `A` with `μ.im ≠ 0`, `‖μ‖ ^ 2` is bounded
above by both
`((card n) ^ 2 + card n * perronRoot A - 2 * perronRoot A ^ 2 - spreadSlackGamma A) / 4`
and `perronRoot A ^ 2`. -/
theorem norm_sq_le_min_of_mem_spectrum_of_im_ne_zero {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal))
    (him : μ.im ≠ 0) :
    ‖μ‖ ^ 2 ≤
      min
        (((Fintype.card n : ℝ) ^ 2 + (Fintype.card n : ℝ) * perronRoot A -
            2 * perronRoot A ^ 2 - spreadSlackGamma A) / 4)
        (perronRoot A ^ 2) := by
  refine le_min ?_ ?_
  · have hrem := sum_norm_sq_remRoots_le_of_mem_spectrum_of_im_ne_zero hnn hμ him
    have hrem_nn :
        0 ≤ (((A.map Complex.ofReal).charpoly.roots - {(perronRoot A : ℂ), μ, star μ}).map
          fun z : ℂ ↦ ‖z‖ ^ 2).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
        exact sq_nonneg ‖z‖
    linarith
  · exact pow_le_pow_left₀ (norm_nonneg μ) (norm_le_perronRoot_of_mem_spectrum hμ) 2

/-- For an entrywise nonnegative matrix `A : Matrix n n ℝ` with `‖A‖ ≤ 1`,
`(A ^ 2).trace ≤ card n * perronRoot A`. -/
theorem trace_sq_le_card_mul_perronRoot {A : Matrix n n ℝ} (hnn : ∀ i j, 0 ≤ A i j)
    (hnorm : ‖A‖ ≤ 1) :
    (A ^ 2).trace ≤ (Fintype.card n : ℝ) * perronRoot A := by
  have htr : (A ^ 2).trace = ∑ i : n, ∑ j : n, A i j * A j i := by
    simp [sq, trace, Matrix.mul_apply]
  rw [htr]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans
    (sum_min_entries_le_card_mul_perronRoot hnn)
  refine le_min ?_ ?_
  · calc
      A i j * A j i ≤ A i j * 1 :=
        mul_le_mul_of_nonneg_left (entry_le_one_of_norm_le_one hnorm j i) (hnn i j)
      _ = A i j := mul_one _
  · calc
      A i j * A j i ≤ 1 * A j i :=
        mul_le_mul_of_nonneg_right (entry_le_one_of_norm_le_one hnorm i j) (hnn j i)
      _ = A j i := one_mul _

/-- Non-real eigenvalue squared-real-part bound: for any entrywise nonnegative matrix
`A : Matrix n n ℝ` with `‖A‖ ≤ 1` and any complex eigenvalue `μ` of `A` with `μ.im ≠ 0`,
`μ.re ^ 2` is bounded above by both
`((card n) ^ 2 + 3 * card n * perronRoot A - 4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8`
and `perronRoot A ^ 2`. -/
theorem re_sq_le_min_of_mem_spectrum_of_im_ne_zero {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    μ.re ^ 2 ≤
      min
        (((Fintype.card n : ℝ) ^ 2 + 3 * (Fintype.card n : ℝ) * perronRoot A -
            4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8)
        (perronRoot A ^ 2) := by
  refine le_min ?_ ?_
  · let M : Matrix n n ℂ := A.map Complex.ofReal
    have htr_re : (A ^ 2).trace = (M ^ 2).trace.re := by
      have hM2 : M ^ 2 = (A ^ 2).map Complex.ofReal := by
        ext i k
        simp [M, sq, Matrix.mul_apply]
      rw [hM2, trace, trace, Complex.re_sum]
      rfl
    have hsub := triple_roots_le_charpoly_roots_of_im_ne_zero hnn hμ him
    set remRoots := M.charpoly.roots - {(perronRoot A : ℂ), μ, star μ}
    have hdecomp : M.charpoly.roots = remRoots + {(perronRoot A : ℂ), μ, star μ} :=
      (Multiset.sub_add_cancel hsub).symm
    have htr_roots :
        (A ^ 2).trace =
          (remRoots.map fun z : ℂ ↦ (z ^ 2).re).sum +
            (perronRoot A ^ 2 + (4 * μ.re ^ 2 - 2 * ‖μ‖ ^ 2)) := by
      rw [htr_re, trace_sq_eq_sum_sq_roots_charpoly M, re_multiset_sum, Multiset.map_map,
        hdecomp, Multiset.map_add, Multiset.sum_add]
      congr 1
      change (((perronRoot A : ℂ) ::ₘ μ ::ₘ {star μ}).map fun z : ℂ ↦ (z ^ 2).re).sum =
        perronRoot A ^ 2 + (4 * μ.re ^ 2 - 2 * ‖μ‖ ^ 2)
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton]
      have hr2 : (((perronRoot A : ℂ) ^ 2)).re = perronRoot A ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hμ2 : (μ ^ 2).re = μ.re ^ 2 - μ.im ^ 2 := by
        simp [sq, Complex.mul_re]
      have hs2 : ((star μ ^ 2)).re = μ.re ^ 2 - μ.im ^ 2 := by
        simp [sq, Complex.mul_re]
      have hnsq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hr2, hμ2, hs2, hnsq]
      ring
    have hrem_re :
        -(remRoots.map fun z : ℂ ↦ ‖z‖ ^ 2).sum ≤
          (remRoots.map fun z : ℂ ↦ (z ^ 2).re).sum := by
      rw [← Multiset.sum_map_neg]
      refine multiset_sum_map_le remRoots fun z _ ↦ ?_
      have hz2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq, Complex.mul_re]
      have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      linarith [sq_nonneg z.re]
    have hrem_norm := sum_norm_sq_remRoots_le_of_mem_spectrum_of_im_ne_zero hnn hμ him
    have htr_upper := trace_sq_le_card_mul_perronRoot hnn hnorm
    linarith
  · have habs : |μ.re| ≤ perronRoot A :=
      (Complex.abs_re_le_norm μ).trans (norm_le_perronRoot_of_mem_spectrum hμ)
    calc
      μ.re ^ 2 = |μ.re| ^ 2 := (sq_abs _).symm
      _ ≤ perronRoot A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Joint non-real eigenvalue bounds for unit-bounded nonnegative matrices: if
`A : Matrix n n ℝ` is entrywise nonnegative with `‖A‖ ≤ 1` and `μ` is a complex eigenvalue of `A`
with `μ.im ≠ 0`, then `0 ≤ spreadSlackGamma A`, together with the sharp Perron-root quadratic
upper bounds on `‖μ‖ ^ 2` and `μ.re ^ 2`. -/
theorem nonreal_eigenvalue_norm_sq_and_re_sq_bounds {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    0 ≤ spreadSlackGamma A ∧
      ‖μ‖ ^ 2 ≤
        min
          (((Fintype.card n : ℝ) ^ 2 + (Fintype.card n : ℝ) * perronRoot A -
              2 * perronRoot A ^ 2 - spreadSlackGamma A) / 4)
          (perronRoot A ^ 2) ∧
      μ.re ^ 2 ≤
        min
          (((Fintype.card n : ℝ) ^ 2 + 3 * (Fintype.card n : ℝ) * perronRoot A -
              4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8)
          (perronRoot A ^ 2) :=
  ⟨spreadSlackGamma_nonneg hnn hnorm,
    norm_sq_le_min_of_mem_spectrum_of_im_ne_zero hnn hμ him,
    re_sq_le_min_of_mem_spectrum_of_im_ne_zero hnn hnorm hμ him⟩

/-! ### 3. Uniform Dimension-Linear Non-Real Eigenvalue Bounds -/

/-- Every non-real complex eigenvalue `μ` (`μ.im ≠ 0`) of an entrywise nonnegative matrix
`A : Matrix n n ℝ` with `‖A‖ ≤ 1` has modulus at most `(Fintype.card n : ℝ) / 2`. -/
theorem norm_le_card_div_two_of_mem_spectrum_of_im_ne_zero {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    ‖μ‖ ≤ (Fintype.card n : ℝ) / 2 := by
  have hγ := spreadSlackGamma_nonneg hnn hnorm
  have hmin := norm_sq_le_min_of_mem_spectrum_of_im_ne_zero hnn hμ him
  have h1 : ‖μ‖ ^ 2 ≤
      ((Fintype.card n : ℝ) ^ 2 + (Fintype.card n : ℝ) * perronRoot A -
        2 * perronRoot A ^ 2) / 4 := by
    linarith [le_trans hmin (min_le_left _ _)]
  have h2 : ‖μ‖ ^ 2 ≤ perronRoot A ^ 2 := le_trans hmin (min_le_right _ _)
  have hsq : ‖μ‖ ^ 2 ≤ ((Fintype.card n : ℝ) / 2) ^ 2 := by
    nlinarith [sq_nonneg (perronRoot A - (Fintype.card n : ℝ) / 2)]
  have hhalf_nn : 0 ≤ (Fintype.card n : ℝ) / 2 := by positivity
  exact (abs_le_of_sq_le_sq' hsq hhalf_nn).2

/-- Every non-real complex eigenvalue `μ` (`μ.im ≠ 0`) of an entrywise nonnegative matrix
`A : Matrix n n ℝ` with `‖A‖ ≤ 1` satisfies
`|μ.re| ≤ (3 + Real.sqrt 57) / 24 * (Fintype.card n : ℝ)`. -/
theorem abs_re_le_of_mem_spectrum_of_im_ne_zero {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    |μ.re| ≤ (3 + Real.sqrt 57) / 24 * (Fintype.card n : ℝ) := by
  have hγ := spreadSlackGamma_nonneg hnn hnorm
  have hmin := re_sq_le_min_of_mem_spectrum_of_im_ne_zero hnn hnorm hμ him
  set N : ℝ := (Fintype.card n : ℝ)
  set r : ℝ := perronRoot A
  set c : ℝ := (3 + Real.sqrt 57) / 24
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hr_nn : 0 ≤ r := perronRoot_nonneg A
  have hs57_sq : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  have hs57_ge : 6 ≤ Real.sqrt 57 := Real.le_sqrt_of_sq_le (by norm_num)
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    linarith
  have hc_quad : 12 * c ^ 2 = 3 * c + 1 := by
    dsimp only [c]
    nlinarith [hs57_sq]
  have hc_lin : 0 ≤ 8 * c - 3 := by
    dsimp only [c]
    linarith
  have hsq : μ.re ^ 2 ≤ (c * N) ^ 2 := by
    rcases le_total r (c * N) with hle | hge
    · have h2 : μ.re ^ 2 ≤ r ^ 2 := le_trans hmin (min_le_right _ _)
      have hr2 : r ^ 2 ≤ (c * N) ^ 2 := pow_le_pow_left₀ hr_nn hle 2
      exact h2.trans hr2
    · have h1 : μ.re ^ 2 ≤ (N ^ 2 + 3 * N * r - 4 * r ^ 2) / 8 := by
        linarith [le_trans hmin (min_le_left _ _)]
      have hdiff :
          8 * (c * N) ^ 2 - (N ^ 2 + 3 * N * r - 4 * r ^ 2) =
            4 * (r - c * N) ^ 2 + (8 * c - 3) * N * (r - c * N) := by
        have hN2 : 12 * c ^ 2 * N ^ 2 = (3 * c + 1) * N ^ 2 := by
          rw [hc_quad]
        linarith
      have hprod_nn : 0 ≤ (8 * c - 3) * N * (r - c * N) :=
        mul_nonneg (mul_nonneg hc_lin hN_nn) (sub_nonneg.mpr hge)
      nlinarith [sq_nonneg (r - c * N)]
  exact abs_le.mpr
    (abs_le_of_sq_le_sq' (by simpa only [sq_abs] using hsq) (mul_nonneg hc_nn hN_nn))

/-- Bundled dimension-linear modulus and real-part bounds for non-real eigenvalues of a
unit-bounded entrywise nonnegative matrix `A : Matrix n n ℝ`. -/
theorem nonreal_eigenvalue_norm_and_abs_re_bounds {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    ‖μ‖ ≤ (Fintype.card n : ℝ) / 2 ∧
      |μ.re| ≤ (3 + Real.sqrt 57) / 24 * (Fintype.card n : ℝ) :=
  ⟨norm_le_card_div_two_of_mem_spectrum_of_im_ne_zero hnn hnorm hμ him,
    abs_re_le_of_mem_spectrum_of_im_ne_zero hnn hnorm hμ him⟩

/-! ### 4. Two-Dimensional Real-Spectrum Rigidity and Perron-Distance Quadratic Bound -/

/-- Every complex eigenvalue of a `2 × 2` entrywise nonnegative real matrix is real (`μ.im = 0`). -/
theorem im_eq_zero_of_mem_spectrum_of_card_eq_two {A : Matrix n n ℝ}
    (hcard : Fintype.card n = 2) (hnn : ∀ i j, 0 ≤ A i j) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    μ.im = 0 := by
  by_contra him
  have hsub := triple_roots_le_charpoly_roots_of_im_ne_zero hnn hμ him
  have h3 : 3 ≤ (A.map Complex.ofReal).charpoly.roots.card := by
    simpa only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] using
      Multiset.card_le_card hsub
  have hdeg : (A.map Complex.ofReal).charpoly.roots.card ≤ 2 := by
    calc
      (A.map Complex.ofReal).charpoly.roots.card ≤ (A.map Complex.ofReal).charpoly.natDegree :=
        Polynomial.card_roots' _
      _ = Fintype.card n := charpoly_natDegree_eq_dim _
      _ = 2 := hcard
  omega

/-- Squared distance bound from the Perron eigenvalue `perronRoot A` to any non-real complex
eigenvalue `μ` (`μ.im ≠ 0`) of a unit-bounded entrywise nonnegative matrix `A : Matrix n n ℝ`,
together with explicit nonnegativity of the radicand under `Real.sqrt`. -/
theorem norm_perronRoot_sub_sq_le_of_im_ne_zero {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    0 ≤ ((Fintype.card n : ℝ) ^ 2 + 3 * (Fintype.card n : ℝ) * perronRoot A -
          4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8 ∧
      ‖(perronRoot A : ℂ) - μ‖ ^ 2 ≤
        perronRoot A ^ 2 +
          2 * perronRoot A *
            Real.sqrt (((Fintype.card n : ℝ) ^ 2 + 3 * (Fintype.card n : ℝ) * perronRoot A -
                4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8) +
          ((Fintype.card n : ℝ) ^ 2 + (Fintype.card n : ℝ) * perronRoot A -
              2 * perronRoot A ^ 2 - spreadSlackGamma A) / 4 := by
  have hre_sq :
      μ.re ^ 2 ≤
        ((Fintype.card n : ℝ) ^ 2 + 3 * (Fintype.card n : ℝ) * perronRoot A -
          4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8 :=
    (re_sq_le_min_of_mem_spectrum_of_im_ne_zero hnn hnorm hμ him).trans (min_le_left _ _)
  have hmod_sq :
      ‖μ‖ ^ 2 ≤
        ((Fintype.card n : ℝ) ^ 2 + (Fintype.card n : ℝ) * perronRoot A -
          2 * perronRoot A ^ 2 - spreadSlackGamma A) / 4 :=
    (norm_sq_le_min_of_mem_spectrum_of_im_ne_zero hnn hμ him).trans (min_le_left _ _)
  have hrad_nn :
      0 ≤ ((Fintype.card n : ℝ) ^ 2 + 3 * (Fintype.card n : ℝ) * perronRoot A -
            4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8 :=
    (sq_nonneg μ.re).trans hre_sq
  refine ⟨hrad_nn, ?_⟩
  have hexpand :
      ‖(perronRoot A : ℂ) - μ‖ ^ 2 =
        perronRoot A ^ 2 - 2 * perronRoot A * μ.re + ‖μ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    ring
  have hneg_re :
      -μ.re ≤
        Real.sqrt (((Fintype.card n : ℝ) ^ 2 + 3 * (Fintype.card n : ℝ) * perronRoot A -
          4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8) := by
    calc
      -μ.re ≤ |μ.re| := neg_le_abs μ.re
      _ = Real.sqrt (μ.re ^ 2) := (Real.sqrt_sq_eq_abs μ.re).symm
      _ ≤ _ := Real.sqrt_le_sqrt hre_sq
  have hcross :
      -(2 * perronRoot A * μ.re) ≤
        2 * perronRoot A *
          Real.sqrt (((Fintype.card n : ℝ) ^ 2 + 3 * (Fintype.card n : ℝ) * perronRoot A -
            4 * perronRoot A ^ 2 - spreadSlackGamma A) / 8) := by
    have hr2 : 0 ≤ 2 * perronRoot A := mul_nonneg zero_le_two (perronRoot_nonneg A)
    calc
      -(2 * perronRoot A * μ.re) = (2 * perronRoot A) * (-μ.re) := by ring
      _ ≤ (2 * perronRoot A) * _ := mul_le_mul_of_nonneg_left hneg_re hr2
  rw [hexpand]
  linarith

/-! ### 5. Bendixson Real-Part Enclosure and Constantine Real-Part Lower Bound Recalls -/

/-- Bendixson's real-part enclosure: for every real square matrix `A : Matrix n n ℝ` and every
complex eigenvalue `lam ∈ spectrum ℂ (A.map Complex.ofReal)`, `lam.re` lies between the smallest
and largest eigenvalues of `symmPart A`. -/
theorem bendixson_re_mem_Icc {A : Matrix n n ℝ} {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (A.map Complex.ofReal)) :
    lam.re ∈ Set.Icc (isSymm_symmPart A).minEigenvalue (isSymm_symmPart A).maxEigenvalue :=
  Matrix.re_mem_Icc_minEigenvalue_maxEigenvalue_symmPart hlam

/-- Real-part spread bound via `Matrix.symmPart`: for any two complex eigenvalues `lam` and `lam'`
of `A : Matrix n n ℝ`, `|lam.re - lam'.re| ≤ (symmPart A).realSpectralSpread`. -/
theorem abs_re_sub_re_le_realSpectralSpread_symmPart {A : Matrix n n ℝ} {lam lam' : ℂ}
    (h : lam ∈ spectrum ℂ (A.map Complex.ofReal))
    (h' : lam' ∈ spectrum ℂ (A.map Complex.ofReal)) :
    |lam.re - lam'.re| ≤ (symmPart A).realSpectralSpread :=
  Matrix.abs_re_sub_re_le_realSpectralSpread_symmPart h h'

/-- Unit entrywise-norm real-part lower bound: if `A : Matrix n n ℝ` is entrywise nonnegative and
satisfies `‖A‖ ≤ 1` in the elementwise maximum norm, then every complex eigenvalue `lam` of `A`
satisfies `-(Fintype.card n : ℝ) / 2 ≤ lam.re`. -/
theorem neg_card_div_two_le_re_of_mem_spectrum_of_norm_le_one {A : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (A.map Complex.ofReal)) :
    -(Fintype.card n : ℝ) / 2 ≤ lam.re :=
  Matrix.neg_card_div_two_le_re_of_mem_spectrum_of_norm_le_one hnn hnorm hlam

end NonrealEigenvalueQuadraticBounds

end Papers.arxiv_2508_05760
