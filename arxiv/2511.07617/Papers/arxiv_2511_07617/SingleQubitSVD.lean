module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.Defs

import Mathlib.Analysis.Matrix.PosDef

/-!
# Single-Qubit Complex SVD and Simultaneous Two-Outcome SVD

Establishes the constructive $2 \times 2$ complex singular value decomposition and the simultaneous
right-unitary singular value decomposition for two-outcome single-qubit Kraus families, including
degenerate and vanishing singular values, together with a general Kraus right-factorization lemma
used in the $m$-outcome two-outcome reduction.

## Main declarations

- `Papers.arxiv_2511_07617.perp₂`, `Papers.arxiv_2511_07617.perp₂_def`:
  orthogonal partner vector in $\mathbb{C}^2$.
- `Papers.arxiv_2511_07617.exists_kraus_right_factor`: Kraus right factorization of a sum
  $\sum_\mu B_\mu^\dagger B_\mu = D$ into $\sum_\mu W_\mu^\dagger W_\mu = \mathbb{I}$ with
  $W_\mu \sqrt{D} = B_\mu$.
- `Papers.arxiv_2511_07617.exists_unitary_svd_of_diag`,
  `Papers.arxiv_2511_07617.exists_svd_fin_two`: constructive $2 \times 2$ complex SVD.
- `Papers.arxiv_2511_07617.exists_simultaneous_svd_two_outcome`: simultaneous two-outcome
  single-qubit Kraus SVD (including degenerate singular values).

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`):
- Appendix A.1 (`\label{sec:Proofs.i}`, lines 946--968): simultaneous Kraus SVD `\eqref{eq:ab}`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_07617

/-- Orthogonal complement vector `![-star (v 1), star (v 0)]` to `v : Fin 2 → ℂ`, having the same
Euclidean norm as `v`. -/
def perp₂ (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-star (v 1), star (v 0)]

lemma perp₂_def (v : Fin 2 → ℂ) : perp₂ v = ![-star (v 1), star (v 0)] := by rfl

@[simp, grind =]
lemma perp₂_apply_zero (v : Fin 2 → ℂ) : perp₂ v 0 = -star (v 1) := by rfl

@[simp, grind =]
lemma perp₂_apply_one (v : Fin 2 → ℂ) : perp₂ v 1 = star (v 0) := by rfl

private def cols₂ (u v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then u i else v i

private lemma cols₂_apply (u v : Fin 2 → ℂ) (i j : Fin 2) :
    cols₂ u v i j = if j = 0 then u i else v i := rfl

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  simpa [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' z

private lemma star_mul_self_complex_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [star_mul_self_complex, Complex.ofReal_re]

private lemma inv_sqrt_mul_sqrt {r : ℝ} (hr : 0 < r) :
    ((Real.sqrt r : ℂ)⁻¹) * (Real.sqrt r : ℂ) = 1 :=
  inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr))

private lemma inv_sqrt_sq_mul {r : ℝ} (hr : 0 < r) :
    ((Real.sqrt r : ℂ)⁻¹) * ((Real.sqrt r : ℂ)⁻¹) * (r : ℂ) = 1 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]

private lemma sum_conjTranspose_mul_cols₂_perp₂ {m : ℕ} (u : Fin m → Fin 2 → ℂ)
    (hu : ∑ μ : Fin m, (star (u μ 0) * u μ 0 + star (u μ 1) * u μ 1) = 1) :
    ∑ μ : Fin m, (cols₂ (u μ) (perp₂ (u μ)))ᴴ * cols₂ (u μ) (perp₂ (u μ)) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    cols₂_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.one_apply_eq]
    exact hu
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, RCLike.star_def, Fin.mk_one, one_ne_zero,
      perp₂_apply_zero, mul_neg, perp₂_apply_one, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne]
    exact Finset.sum_eq_zero fun μ _ ↦ by ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, perp₂_apply_zero,
      perp₂_apply_one, RCLike.star_def, star_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
      neg_mul, Matrix.one_apply_ne, ne_eq, not_false_eq_true]
    exact Finset.sum_eq_zero fun μ _ ↦ by ring
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, perp₂_apply_zero,
      perp₂_apply_one, RCLike.star_def, star_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
      mul_neg, neg_mul, neg_neg, Matrix.one_apply_eq]
    calc
      ∑ μ : Fin m, (u μ 1 * (starRingEnd ℂ) (u μ 1) + u μ 0 * (starRingEnd ℂ) (u μ 0))
          = ∑ μ : Fin m, (star (u μ 0) * u μ 0 + star (u μ 1) * u μ 1) :=
        Finset.sum_congr rfl fun μ _ ↦ by simp only [RCLike.star_def]; ring
      _ = 1 := hu

private lemma sum_conjTranspose_mul_perp₂_cols₂ {m : ℕ} (u : Fin m → Fin 2 → ℂ)
    (hu : ∑ μ : Fin m, (star (u μ 0) * u μ 0 + star (u μ 1) * u μ 1) = 1) :
    ∑ μ : Fin m, (cols₂ (perp₂ (u μ)) (u μ))ᴴ * cols₂ (perp₂ (u μ)) (u μ) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    cols₂_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, perp₂_apply_zero, perp₂_apply_one,
      RCLike.star_def, star_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_neg, neg_mul,
      neg_neg, Matrix.one_apply_eq]
    calc
      ∑ μ : Fin m, (u μ 1 * (starRingEnd ℂ) (u μ 1) + u μ 0 * (starRingEnd ℂ) (u μ 0))
          = ∑ μ : Fin m, (star (u μ 0) * u μ 0 + star (u μ 1) * u μ 1) :=
        Finset.sum_congr rfl fun μ _ ↦ by simp only [RCLike.star_def]; ring
      _ = 1 := hu
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, perp₂_apply_zero, RCLike.star_def, star_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Fin.mk_one, one_ne_zero, neg_mul,
      perp₂_apply_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne]
    exact Finset.sum_eq_zero fun μ _ ↦ by ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, perp₂_apply_zero,
      perp₂_apply_one, RCLike.star_def, Matrix.one_apply_ne, ne_eq, not_false_eq_true]
    exact Finset.sum_eq_zero fun μ _ ↦ by ring
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_eq]
    exact hu

private lemma col_norm_sq_sum_eq_of_sum_conjTranspose_mul_eq_diag {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) ℂ) {d : Fin 2 → ℝ}
    (hB : ∑ μ : Fin m, (B μ)ᴴ * B μ = Matrix.diagonal (fun i ↦ (d i : ℂ))) (j : Fin 2) :
    ∑ μ : Fin m, (‖B μ 0 j‖ ^ 2 + ‖B μ 1 j‖ ^ 2) = d j := by
  have hent := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M j j).re) hB
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply_eq, Complex.ofReal_re, Complex.re_sum] at hent
  simpa only [Complex.add_re, star_mul_self_complex_re] using hent

private lemma col_nonneg_of_sum_conjTranspose_mul_eq_diag {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) ℂ) {d : Fin 2 → ℝ}
    (hB : ∑ μ : Fin m, (B μ)ᴴ * B μ = Matrix.diagonal (fun i ↦ (d i : ℂ))) (j : Fin 2) :
    0 ≤ d j := by
  rw [← col_norm_sq_sum_eq_of_sum_conjTranspose_mul_eq_diag B hB j]
  exact Finset.sum_nonneg fun μ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma col_eq_zero_of_sum_conjTranspose_mul_eq_diag {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) ℂ) {d : Fin 2 → ℝ}
    (hB : ∑ μ : Fin m, (B μ)ᴴ * B μ = Matrix.diagonal (fun i ↦ (d i : ℂ)))
    {j : Fin 2} (hdj : d j = 0) (μ : Fin m) (i : Fin 2) : B μ i j = 0 := by
  have hsum : ∑ ν : Fin m, (‖B ν 0 j‖ ^ 2 + ‖B ν 1 j‖ ^ 2) = 0 := by
    rw [col_norm_sq_sum_eq_of_sum_conjTranspose_mul_eq_diag B hB j, hdj]
  have hterm : ‖B μ 0 j‖ ^ 2 + ‖B μ 1 j‖ ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun ν _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) |>.mp
      hsum μ (Finset.mem_univ μ)
  have h0 : ‖B μ 0 j‖ ^ 2 = 0 := by linarith [sq_nonneg ‖B μ 0 j‖, sq_nonneg ‖B μ 1 j‖]
  have h1 : ‖B μ 1 j‖ ^ 2 = 0 := by linarith [sq_nonneg ‖B μ 0 j‖, sq_nonneg ‖B μ 1 j‖]
  fin_cases i
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)

private lemma unitary_conj_of_diag {A : Matrix (Fin 2) (Fin 2) ℂ}
    {V : Matrix.unitaryGroup (Fin 2) ℂ} {d : Fin 2 → ℝ}
    (hdiag : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (Aᴴ * A) *
        (V : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i ↦ (d i : ℂ))) :
    (A * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (A * (V : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hdiag

private lemma unitary_right_mul_cancel {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (V : Matrix.unitaryGroup (Fin 2) ℂ)
    (h : B = A * (V : Matrix (Fin 2) (Fin 2) ℂ)) :
    A = B * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hVV : (V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  calc
    A = A * 1 := (Matrix.mul_one A).symm
    _ = A * ((V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by rw [hVV]
    _ = (A * (V : Matrix (Fin 2) (Fin 2) ℂ)) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
      (Matrix.mul_assoc _ _ _).symm
    _ = B * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [h]

private lemma cols_unit_sum {m : ℕ} {c : Fin m → Fin 2 → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ∑ μ : Fin m, (‖c μ 0‖ ^ 2 + ‖c μ 1‖ ^ 2) = r) :
    ∑ μ : Fin m,
      (star (((Real.sqrt r : ℂ)⁻¹) * c μ 0) * (((Real.sqrt r : ℂ)⁻¹) * c μ 0) +
       star (((Real.sqrt r : ℂ)⁻¹) * c μ 1) * (((Real.sqrt r : ℂ)⁻¹) * c μ 1)) = 1 := by
  have hsq : ((Real.sqrt r : ℂ)⁻¹) * ((Real.sqrt r : ℂ)⁻¹) = ((r⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le, Complex.ofReal_inv]
  have hstar : star ((Real.sqrt r : ℂ)⁻¹) = ((Real.sqrt r : ℂ)⁻¹) := by
    simp [← Complex.ofReal_inv]
  have hterm (μ : Fin m) :
      star (((Real.sqrt r : ℂ)⁻¹) * c μ 0) * (((Real.sqrt r : ℂ)⁻¹) * c μ 0) +
          star (((Real.sqrt r : ℂ)⁻¹) * c μ 1) * (((Real.sqrt r : ℂ)⁻¹) * c μ 1) =
        ((r⁻¹ : ℝ) : ℂ) * ((‖c μ 0‖ ^ 2 + ‖c μ 1‖ ^ 2 : ℝ) : ℂ) := by
    calc
      star (((Real.sqrt r : ℂ)⁻¹) * c μ 0) * (((Real.sqrt r : ℂ)⁻¹) * c μ 0) +
          star (((Real.sqrt r : ℂ)⁻¹) * c μ 1) * (((Real.sqrt r : ℂ)⁻¹) * c μ 1)
          = (((Real.sqrt r : ℂ)⁻¹) * ((Real.sqrt r : ℂ)⁻¹)) *
              (star (c μ 0) * c μ 0 + star (c μ 1) * c μ 1) := by
        simp only [star_mul, hstar]; ring
      _ = ((r⁻¹ : ℝ) : ℂ) * ((‖c μ 0‖ ^ 2 + ‖c μ 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [hsq, star_mul_self_complex (c μ 0), star_mul_self_complex (c μ 1), Complex.ofReal_add]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, hc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hr.ne', Complex.ofReal_one]

/-- Given `m > 0` and a family `B : Fin m → Matrix (Fin 2) (Fin 2) ℂ` satisfying
`∑ μ, (B μ)ᴴ * B μ = diagonal d` with `d ≥ 0`, constructs a Kraus family `W` with
`∑ μ, (W μ)ᴴ * W μ = 1` and `W μ * diagonal (√d) = B μ` for every `μ`, handling rank-deficient
and zero `d` cases. -/
theorem exists_kraus_right_factor {m : ℕ} (hm : 0 < m)
    (B : Fin m → Matrix (Fin 2) (Fin 2) ℂ) {d : Fin 2 → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hB : ∑ μ : Fin m, (B μ)ᴴ * B μ = Matrix.diagonal (fun i ↦ (d i : ℂ))) :
    ∃ W : Fin m → Matrix (Fin 2) (Fin 2) ℂ,
      (∑ μ : Fin m, (W μ)ᴴ * W μ = 1) ∧
      ∀ μ : Fin m, W μ * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) = B μ := by
  have hcol (j : Fin 2) : ∑ μ : Fin m, (‖B μ 0 j‖ ^ 2 + ‖B μ 1 j‖ ^ 2) = d j :=
    col_norm_sq_sum_eq_of_sum_conjTranspose_mul_eq_diag B hB j
  let Dsqrt : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))
  by_cases h0 : 0 < d 0 <;> by_cases h1 : 0 < d 1
  · let Dpinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)⁻¹)
    let W : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun μ ↦ B μ * Dpinv
    have hDpinv_herm : Dpinvᴴ = Dpinv := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dpinv]
    have hDD : Dpinv * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Dpinv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Matrix.diagonal_mul_diagonal, Fin.zero_eta, Fin.isValue, Matrix.mul_diagonal,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Dpinv]
        rw [mul_right_comm]; exact inv_sqrt_sq_mul h0
      · simp [Dpinv]
      · simp [Dpinv]
      · simp only [Matrix.diagonal_mul_diagonal, Fin.mk_one, Fin.isValue, Matrix.mul_diagonal,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Dpinv]
        rw [mul_right_comm]; exact inv_sqrt_sq_mul h1
    have hDps : Dpinv * Dsqrt = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Dpinv, Dsqrt, inv_sqrt_mul_sqrt h0, inv_sqrt_mul_sqrt h1]
    refine ⟨W, ?_, fun μ ↦ ?_⟩
    · calc
        ∑ μ : Fin m, (W μ)ᴴ * W μ = Dpinv * (∑ μ : Fin m, (B μ)ᴴ * B μ) * Dpinv := by
          simp only [W, Matrix.conjTranspose_mul, hDpinv_herm, Matrix.mul_assoc, Finset.mul_sum,
            Finset.sum_mul]
        _ = 1 := by rw [hB, hDD]
    · dsimp only [W]
      change B μ * Dpinv * Dsqrt = B μ
      rw [Matrix.mul_assoc, hDps, Matrix.mul_one]
  · have hd1 : d 1 = 0 := le_antisymm (not_lt.mp h1) (hd 1)
    have hB1 (μ : Fin m) (i : Fin 2) : B μ i 1 = 0 :=
      col_eq_zero_of_sum_conjTranspose_mul_eq_diag B hB hd1 μ i
    let u : Fin m → Fin 2 → ℂ := fun μ i ↦ ((Real.sqrt (d 0) : ℂ)⁻¹) * B μ i 0
    have hu := cols_unit_sum (c := fun μ i ↦ B μ i 0) h0 (hcol 0)
    refine ⟨fun μ ↦ cols₂ (u μ) (perp₂ (u μ)), sum_conjTranspose_mul_cols₂_perp₂ u hu, fun μ ↦ ?_⟩
    ext i j; fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.mul_diagonal, cols₂_apply, ↓reduceIte, u]
      rw [mul_right_comm, inv_sqrt_mul_sqrt h0, one_mul]
    · simp [cols₂_apply, hd1, hB1 μ i]
  · have hd0 : d 0 = 0 := le_antisymm (not_lt.mp h0) (hd 0)
    have hB0 (μ : Fin m) (i : Fin 2) : B μ i 0 = 0 :=
      col_eq_zero_of_sum_conjTranspose_mul_eq_diag B hB hd0 μ i
    let u : Fin m → Fin 2 → ℂ := fun μ i ↦ ((Real.sqrt (d 1) : ℂ)⁻¹) * B μ i 1
    have hu := cols_unit_sum (c := fun μ i ↦ B μ i 1) h1 (hcol 1)
    refine ⟨fun μ ↦ cols₂ (perp₂ (u μ)) (u μ), sum_conjTranspose_mul_perp₂_cols₂ u hu, fun μ ↦ ?_⟩
    ext i j; fin_cases j
    · simp [cols₂_apply, hd0, hB0 μ i]
    · simp only [Fin.isValue, Fin.mk_one, Matrix.mul_diagonal, cols₂_apply, one_ne_zero, ↓reduceIte,
        u]
      rw [mul_right_comm, inv_sqrt_mul_sqrt h1, one_mul]
  · have hd0 : d 0 = 0 := le_antisymm (not_lt.mp h0) (hd 0)
    have hd1 : d 1 = 0 := le_antisymm (not_lt.mp h1) (hd 1)
    have hD0 : Dsqrt = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dsqrt, hd0, hd1]
    have hB0 (μ : Fin m) : B μ = 0 := by
      ext i j; fin_cases j
      · exact col_eq_zero_of_sum_conjTranspose_mul_eq_diag B hB hd0 μ i
      · exact col_eq_zero_of_sum_conjTranspose_mul_eq_diag B hB hd1 μ i
    let μ₀ : Fin m := ⟨0, hm⟩
    refine ⟨fun μ ↦ if μ = μ₀ then 1 else 0, ?_, fun μ ↦ ?_⟩
    · have hterm (μ : Fin m) :
          (if μ = μ₀ then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0)ᴴ *
              (if μ = μ₀ then 1 else 0) =
            if μ = μ₀ then 1 else 0 := by
        split_ifs <;> simp
      simp [hterm]
    · change (if μ = μ₀ then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) * Dsqrt = B μ
      rw [hD0, Matrix.mul_zero, hB0 μ]

/-- Given a unitary matrix `V` diagonalizing `Aᴴ * A` with nonnegative eigenvalues `d`,
constructs a unitary matrix `U` giving the singular value decomposition
`A = U * diagonal (√d) * Vᴴ`. Works even when `d 0 = d 1` or some `d i = 0`. -/
theorem exists_unitary_svd_of_diag {A : Matrix (Fin 2) (Fin 2) ℂ}
    {V : Matrix.unitaryGroup (Fin 2) ℂ} {d : Fin 2 → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hdiag : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (Aᴴ * A) *
        (V : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i ↦ (d i : ℂ))) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      A = (U : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) *
        (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hB : ∑ _ : Fin 1, (A * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      (A * (V : Matrix (Fin 2) (Fin 2) ℂ)) = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    rw [Finset.sum_const, Finset.card_fin, one_smul]
    exact unitary_conj_of_diag hdiag
  obtain ⟨W, hWsum, hWmul⟩ := exists_kraus_right_factor one_pos
    (fun _ : Fin 1 ↦ A * (V : Matrix (Fin 2) (Fin 2) ℂ)) hd hB
  have hWmem : W 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simpa using hWsum
  refine ⟨⟨W 0, hWmem⟩, unitary_right_mul_cancel V (by simpa using hWmul 0)⟩

private lemma spectral_diag_conjTranspose_mul_self (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * H *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
  let V := hH.eigenvectorUnitary
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hV1 : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hV2 : star (V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.coe_star_mul_self V
  calc
    (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * H * (V : Matrix (Fin 2) (Fin 2) ℂ)
        = ((V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            (star (V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)) := by
      conv_lhs => rw [hspec]
      simp only [V, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
      rw [hV1, hV2, Matrix.one_mul, Matrix.mul_one]
      rfl

/-- Singular value decomposition for an arbitrary $2 \times 2$ complex matrix. -/
theorem exists_svd_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U V : Matrix.unitaryGroup (Fin 2) ℂ, ∃ σ : Fin 2 → ℝ,
      (∀ i, 0 ≤ σ i) ∧
      A = (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hpsd : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  obtain ⟨U, hU⟩ := exists_unitary_svd_of_diag hpsd.eigenvalues_nonneg
    (spectral_diag_conjTranspose_mul_self (Aᴴ * A) hH)
  exact ⟨U, hH.eigenvectorUnitary, fun i ↦ Real.sqrt (hH.eigenvalues i),
    fun i ↦ Real.sqrt_nonneg _, hU⟩

/-- Simultaneous singular value decomposition for any two-outcome single-qubit Kraus family
`M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ`, with a common right unitary `V` even in the degenerate
case `a = b`. -/
theorem exists_simultaneous_svd_two_outcome {M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSinglePartyKraus M) :
    ∃ U : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ, ∃ V : Matrix.unitaryGroup (Fin 2) ℂ,
      ∃ a b : Fin 2 → ℝ, (∀ μ, 0 ≤ a μ ∧ 0 ≤ b μ) ∧ a 0 + a 1 = 1 ∧ b 0 + b 1 = 1 ∧
        ∀ μ : Fin 2, M μ = (U μ : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal ![((Real.sqrt (a μ) : ℂ)), ((Real.sqrt (b μ) : ℂ))] *
          (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  rw [isSinglePartyKraus_iff, Fin.sum_univ_two] at hM
  have hH : ((M 0)ᴴ * M 0).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self (M 0)
  have hpsd : ((M 0)ᴴ * M 0).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (M 0)
  let V := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  have hd : ∀ i, 0 ≤ d i := hpsd.eigenvalues_nonneg
  have hdiag0 := spectral_diag_conjTranspose_mul_self ((M 0)ᴴ * M 0) hH
  have hV1 : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hdiag1 : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * ((M 1)ᴴ * M 1) *
      (V : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun i ↦ ((1 - d i : ℝ) : ℂ)) := by
    rw [eq_sub_of_add_eq' hM, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hV1]
    dsimp only [V, d]
    rw [hdiag0]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB1 : ∑ _ : Fin 1, (M 1 * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      (M 1 * (V : Matrix (Fin 2) (Fin 2) ℂ)) =
        Matrix.diagonal (fun i ↦ ((1 - d i : ℝ) : ℂ)) := by
    rw [Finset.sum_const, Finset.card_fin, one_smul]
    exact unitary_conj_of_diag hdiag1
  have hd1 : ∀ i, 0 ≤ 1 - d i := fun i ↦
    col_nonneg_of_sum_conjTranspose_mul_eq_diag
      (fun _ : Fin 1 ↦ M 1 * (V : Matrix (Fin 2) (Fin 2) ℂ)) hB1 i
  obtain ⟨U₀, hU₀⟩ := exists_unitary_svd_of_diag hd hdiag0
  obtain ⟨U₁, hU₁⟩ := exists_unitary_svd_of_diag hd1 hdiag1
  refine ⟨![U₀, U₁], V, ![d 0, 1 - d 0], ![d 1, 1 - d 1], ?_, by simp, by simp, ?_⟩
  · intro μ; fin_cases μ <;> simp [hd, hd1]
  · intro μ
    fin_cases μ
    · change M 0 = (U₀ : Matrix (Fin 2) (Fin 2) ℂ) * _ * _
      rw [hU₀]; congr 2; ext i; fin_cases i <;> rfl
    · change M 1 = (U₁ : Matrix (Fin 2) (Fin 2) ℂ) * _ * _
      rw [hU₁]; congr 2; ext i; fin_cases i <;> rfl

end Papers.arxiv_2511_07617
