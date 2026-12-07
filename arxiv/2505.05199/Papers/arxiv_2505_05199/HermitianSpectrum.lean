module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Finset.Sort

/-!
# Hermitian Spectral Resolution and Exponential Trace Identities

Develops the spectral trace formula for matrix exponentials of arbitrary finite-dimensional
Hermitian Hamiltonians and constructs the canonical ascending block spectral resolution
`H = ∑ j, E_j • Π_j` with strictly increasing distinct eigenenergies `E_0 < ⋯ < E_{N_B - 1}` and
mutually orthogonal Hermitian eigenprojectors `Π_j`, bridging any Hermitian matrix Hamiltonian to
the spectral amplitude `sffAmplitude` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_05199.trace_exp_of_isHermitian`: for any Hermitian matrix `H` on a finite
  index type and any `z : ℂ`, `tr(exp(-z • H)) = ∑ i, exp(-z * E_i)`.
- `Papers.arxiv_2505_05199.hermitianSpectrumList`,
  `Papers.arxiv_2505_05199.hermitianBlockCount`,
  `Papers.arxiv_2505_05199.hermitianAscendingEigenvalues`: canonical strictly ascending list
  and indexing of distinct eigenvalues of a Hermitian matrix.
- `Papers.arxiv_2505_05199.hermitianBlockDegeneracy`,
  `Papers.arxiv_2505_05199.hermitianBlockProjector`: eigenspace degeneracies and orthogonal
  Hermitian spectral block projectors.
- `Papers.arxiv_2505_05199.eq_sum_hermitianBlockProjector`: canonical block spectral resolution
  `H = ∑ j, E_j • Π_j`.
- `Papers.arxiv_2505_05199.trace_mul_exp_of_isHermitian`,
  `Papers.arxiv_2505_05199.trace_exp_of_isHermitian_eq_sffAmplitude`: identification of
  `tr(ρ exp(-i t H))` and `tr(exp(-i t H))` with `sffAmplitude`.

## Source correspondence

- `SFF_v5.tex` §II (L370–386, `eq:chit`: spectral resolution `H = ∑_{j=1}^{N_B} E_j Π_j` with
  ascending eigenvalues `E_1 < E_2 < ⋯ < E_{N_B}` and weights `d_j = tr(ρ Π_j)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators

/-! ### Exponential trace formula for Hermitian matrices -/

private lemma isHermitian_eq_unitary_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i : ι ↦ (hH.eigenvalues i : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    using hH.spectral_theorem

private lemma unitary_mul_star_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_mul_star_self U

private lemma star_mul_unitary_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_star_mul_self U

/-- Trace of the matrix exponential `exp(-z • H)` for any finite-dimensional Hermitian matrix `H`
and complex parameter `z`. -/
theorem trace_exp_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    (NormedSpace.exp (-z • H)).trace = ∑ i : ι, Complex.exp (-z * (hH.eigenvalues i : ℂ)) := by
  let u : (Matrix ι ι ℂ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i : ι ↦ (hH.eigenvalues i : ℂ))
  have hH_eq : -z • H =
      (u : Matrix ι ι ℂ) * (-z • D) * ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    rw [isHermitian_eq_unitary_mul_diagonal hH]
    have hu_val : (u : Matrix ι ι ℂ) = (hH.eigenvectorUnitary : Matrix ι ι ℂ) := rfl
    have hu_inv : ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := rfl
    rw [hu_val, hu_inv, Matrix.mul_smul, Matrix.smul_mul]
  have hsmul : -z • D = Matrix.diagonal (fun i : ι ↦ -z * (hH.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [D, Matrix.diagonal, hij]
  rw [hH_eq, Matrix.exp_units_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) * (u : Matrix ι ι ℂ) = 1 from u.inv_mul,
    Matrix.one_mul, hsmul, Matrix.exp_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-! ### Canonical ascending block spectral resolution -/

/-- Sorted list of distinct real eigenvalues of a Hermitian matrix `H` in strictly ascending
order. -/
noncomputable def hermitianSpectrumList {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) : List ℝ :=
  have := Classical.decEq ℝ
  have := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
  (Finset.univ.image hH.eigenvalues).sort (· ≤ ·)

lemma hermitianSpectrumList_def {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    hermitianSpectrumList hH =
      @Finset.sort ℝ (@Finset.image (Fin D) ℝ (Classical.decEq ℝ) hH.eigenvalues Finset.univ)
        (· ≤ ·) (Classical.decRel _) _ _ _ := by
  rfl

/-- Number of distinct eigenspace blocks `N_B` of a Hermitian matrix `H`. -/
noncomputable def hermitianBlockCount {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) : ℕ :=
  (hermitianSpectrumList hH).length

lemma hermitianBlockCount_def {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    hermitianBlockCount hH = (hermitianSpectrumList hH).length := by
  rfl

/-- Distinct eigenvalues of `H` indexed in strictly ascending order `E_0 < ⋯ < E_{N_B - 1}`. -/
noncomputable def hermitianAscendingEigenvalues {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) : Fin (hermitianBlockCount hH) → ℝ :=
  (hermitianSpectrumList hH).get

lemma hermitianAscendingEigenvalues_apply {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) :
    hermitianAscendingEigenvalues hH j =
      (hermitianSpectrumList hH).get (Fin.cast (hermitianBlockCount_def hH) j) := by
  rfl

/-- The canonical block eigenvalues `hermitianAscendingEigenvalues hH` are strictly increasing. -/
theorem strictMono_hermitianAscendingEigenvalues {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) :
    StrictMono (hermitianAscendingEigenvalues hH) := by
  classical
  have hle : List.Pairwise (· ≤ ·) (hermitianSpectrumList hH) := by
    rw [hermitianSpectrumList_def]
    exact Finset.pairwise_sort _ _
  have hnodup : (hermitianSpectrumList hH).Nodup := by
    rw [hermitianSpectrumList_def]
    exact Finset.sort_nodup _ _
  have hlt : List.Pairwise (· < ·) (hermitianSpectrumList hH) :=
    (hle.and hnodup).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  intro j k hjk
  rw [hermitianAscendingEigenvalues_apply, hermitianAscendingEigenvalues_apply]
  exact List.pairwise_iff_get.mp hlt (Fin.cast (hermitianBlockCount_def hH) j)
    (Fin.cast (hermitianBlockCount_def hH) k) hjk

/-- Every eigenvalue of `H` occurs in `hermitianAscendingEigenvalues hH`. -/
lemma exists_hermitianAscendingEigenvalues_eq {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (i : Fin D) :
    ∃ j : Fin (hermitianBlockCount hH), hermitianAscendingEigenvalues hH j = hH.eigenvalues i := by
  classical
  have hmem : hH.eigenvalues i ∈ hermitianSpectrumList hH := by
    rw [hermitianSpectrumList_def, Finset.mem_sort]
    exact Finset.mem_image_of_mem hH.eigenvalues (Finset.mem_univ i)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
  exact ⟨Fin.cast (hermitianBlockCount_def hH).symm j, by
    rw [hermitianAscendingEigenvalues_apply, Fin.cast_cast, Fin.cast_eq_self, hj]⟩

/-- Degeneracy (multiplicity) of the `j`-th distinct eigenspace block of `H`. -/
noncomputable def hermitianBlockDegeneracy {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) : ℕ :=
  have := Classical.decEq ℝ
  (Finset.univ.filter fun i : Fin D ↦ hH.eigenvalues i = hermitianAscendingEigenvalues hH j).card

lemma hermitianBlockDegeneracy_def {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) :
    hermitianBlockDegeneracy hH j =
      (@Finset.filter (Fin D)
        (fun i : Fin D ↦ hH.eigenvalues i = hermitianAscendingEigenvalues hH j)
        (fun _ ↦ Classical.decEq ℝ _ _) Finset.univ).card := by
  rfl

/-- Every eigenspace block of `H` has strictly positive degeneracy. -/
theorem hermitianBlockDegeneracy_pos {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) :
    0 < hermitianBlockDegeneracy hH j := by
  classical
  have hmem : hermitianAscendingEigenvalues hH j ∈ hermitianSpectrumList hH := by
    rw [hermitianAscendingEigenvalues_apply]
    exact List.get_mem _ _
  rw [hermitianSpectrumList_def, Finset.mem_sort, Finset.mem_image] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  rw [hermitianBlockDegeneracy_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Orthogonal spectral projector onto the `j`-th distinct eigenspace block of `H`. -/
noncomputable def hermitianBlockProjector {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) : Matrix (Fin D) (Fin D) ℂ :=
  have := Classical.decEq ℝ
  (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
    Matrix.diagonal (fun i : Fin D ↦
      if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then (1 : ℂ) else 0) *
    star (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)

lemma hermitianBlockProjector_def {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) :
    hermitianBlockProjector hH j =
      (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
        Matrix.diagonal (fun i : Fin D ↦
          @ite ℂ (hH.eigenvalues i = hermitianAscendingEigenvalues hH j)
            (Classical.decEq ℝ _ _) (1 : ℂ) 0) *
        star (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) := by
  rfl

/-- Each spectral block projector is idempotent (`Π_j * Π_j = Π_j`). -/
theorem hermitianBlockProjector_mul_self {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) :
    hermitianBlockProjector hH j * hermitianBlockProjector hH j =
      hermitianBlockProjector hH j := by
  classical
  let U : Matrix (Fin D) (Fin D) ℂ := hH.eigenvectorUnitary
  let d : Fin D → ℂ := fun i ↦
    if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then 1 else 0
  have hU : star U * U = 1 := star_mul_unitary_self hH.eigenvectorUnitary
  have hd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; dsimp only [d]; split_ifs <;> simp
  rw [hermitianBlockProjector_def]
  calc
    U * Matrix.diagonal d * star U * (U * Matrix.diagonal d * star U)
        = U * (Matrix.diagonal d * ((star U * U) * Matrix.diagonal d)) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
          rw [hU, Matrix.one_mul]
    _ = U * Matrix.diagonal d * star U := by rw [hd]

/-- Distinct spectral block projectors are mutually orthogonal (`Π_j * Π_k = 0` for `j ≠ k`). -/
theorem hermitianBlockProjector_mul_of_ne {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) {j k : Fin (hermitianBlockCount hH)} (hjk : j ≠ k) :
    hermitianBlockProjector hH j * hermitianBlockProjector hH k = 0 := by
  classical
  let U : Matrix (Fin D) (Fin D) ℂ := hH.eigenvectorUnitary
  let dj : Fin D → ℂ := fun i ↦
    if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then 1 else 0
  let dk : Fin D → ℂ := fun i ↦
    if hH.eigenvalues i = hermitianAscendingEigenvalues hH k then 1 else 0
  have hU : star U * U = 1 := star_mul_unitary_self hH.eigenvectorUnitary
  have hne : hermitianAscendingEigenvalues hH j ≠ hermitianAscendingEigenvalues hH k :=
    (strictMono_hermitianAscendingEigenvalues hH).injective.ne hjk
  have hd : Matrix.diagonal dj * Matrix.diagonal dk = 0 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_zero (n := Fin D) (α := ℂ) using 1
    congr 1; funext i; dsimp only [dj, dk]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp
    · simp
  rw [hermitianBlockProjector_def, hermitianBlockProjector_def]
  calc
    U * Matrix.diagonal dj * star U * (U * Matrix.diagonal dk * star U)
        = U * (Matrix.diagonal dj * ((star U * U) * Matrix.diagonal dk)) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal dj * Matrix.diagonal dk) * star U := by
          rw [hU, Matrix.one_mul]
    _ = 0 := by rw [hd, Matrix.mul_zero, Matrix.zero_mul]

/-- Completeness of the spectral block projectors (`∑ j, Π_j = 1`). -/
theorem sum_hermitianBlockProjector {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) :
    ∑ j : Fin (hermitianBlockCount hH), hermitianBlockProjector hH j = 1 := by
  classical
  let U : Matrix (Fin D) (Fin D) ℂ := hH.eigenvectorUnitary
  have hsum_diag :
      ∑ j : Fin (hermitianBlockCount hH),
        Matrix.diagonal (fun i : Fin D ↦
          if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then (1 : ℂ) else 0) = 1 := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      obtain ⟨j₀, hj₀⟩ := exists_hermitianAscendingEigenvalues_eq hH a
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj
        have hne : hH.eigenvalues a ≠ hermitianAscendingEigenvalues hH j := by
          rw [← hj₀]
          exact (strictMono_hermitianAscendingEigenvalues hH).injective.ne hj.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  calc
    ∑ j : Fin (hermitianBlockCount hH), hermitianBlockProjector hH j
        = ∑ j : Fin (hermitianBlockCount hH),
            U * Matrix.diagonal (fun i : Fin D ↦
              if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then (1 : ℂ) else 0) *
            star U :=
          Finset.sum_congr rfl fun j _ ↦ hermitianBlockProjector_def hH j
    _ = U * (∑ j : Fin (hermitianBlockCount hH),
          Matrix.diagonal (fun i : Fin D ↦
            if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then (1 : ℂ) else 0)) *
          star U := by
          rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = 1 := by rw [hsum_diag, Matrix.mul_one, unitary_mul_star_self hH.eigenvectorUnitary]

/-- Each spectral block projector is Hermitian. -/
theorem isHermitian_hermitianBlockProjector {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) :
    (hermitianBlockProjector hH j).IsHermitian := by
  classical
  let d : Fin D → ℂ := fun i ↦
    if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then 1 else 0
  have hd : star (Matrix.diagonal d) = Matrix.diagonal d := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; funext i; dsimp only [d]; split_ifs <;> simp [*]
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, hermitianBlockProjector_def]
  change star ((hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal d *
      star (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)) =
    (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) * Matrix.diagonal d *
      star (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [hd]

/-- The trace of the `j`-th spectral block projector equals its degeneracy. -/
theorem trace_hermitianBlockProjector {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (j : Fin (hermitianBlockCount hH)) :
    (hermitianBlockProjector hH j).trace = (hermitianBlockDegeneracy hH j : ℂ) := by
  classical
  rw [hermitianBlockProjector_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    star_mul_unitary_self hH.eigenvectorUnitary, Matrix.one_mul, Matrix.trace_diagonal,
    hermitianBlockDegeneracy_def]
  simp [Finset.sum_boole]

/-- Canonical block spectral resolution `H = ∑ j, E_j • Π_j` of a Hermitian matrix `H`. -/
theorem eq_sum_hermitianBlockProjector {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) :
    H = ∑ j : Fin (hermitianBlockCount hH),
      (hermitianAscendingEigenvalues hH j : ℂ) • hermitianBlockProjector hH j := by
  classical
  let U : Matrix (Fin D) (Fin D) ℂ := hH.eigenvectorUnitary
  have hsum_diag :
      ∑ j : Fin (hermitianBlockCount hH),
        (hermitianAscendingEigenvalues hH j : ℂ) •
          Matrix.diagonal (fun i : Fin D ↦
            if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i : Fin D ↦ (hH.eigenvalues i : ℂ)) := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      obtain ⟨j₀, hj₀⟩ := exists_hermitianAscendingEigenvalues_eq hH a
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj
        have hne : hH.eigenvalues a ≠ hermitianAscendingEigenvalues hH j := by
          rw [← hj₀]
          exact (strictMono_hermitianAscendingEigenvalues hH).injective.ne hj.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hab]
  calc
    H = U * Matrix.diagonal (fun i : Fin D ↦ (hH.eigenvalues i : ℂ)) * star U :=
        isHermitian_eq_unitary_mul_diagonal hH
    _ = U * (∑ j : Fin (hermitianBlockCount hH),
          (hermitianAscendingEigenvalues hH j : ℂ) •
            Matrix.diagonal (fun i : Fin D ↦
              if hH.eigenvalues i = hermitianAscendingEigenvalues hH j then (1 : ℂ) else 0)) *
          star U := by rw [hsum_diag]
    _ = ∑ j : Fin (hermitianBlockCount hH),
          (hermitianAscendingEigenvalues hH j : ℂ) • hermitianBlockProjector hH j := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hermitianBlockProjector_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Spectral amplitude identity `tr(ρ exp(-i t H)) = sffAmplitude d E t` for any Hermitian
matrix `H` and weight operator `ρ` with block traces `tr(ρ Π_j) = d_j`. -/
theorem trace_mul_exp_of_isHermitian {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (ρ : Matrix (Fin D) (Fin D) ℂ)
    (d : Fin (hermitianBlockCount hH) → ℝ)
    (hd : ∀ j, (ρ * hermitianBlockProjector hH j).trace = (d j : ℂ)) (t : ℝ) :
    (ρ * NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)).trace =
      sffAmplitude d (hermitianAscendingEigenvalues hH) t := by
  conv_lhs => rw [eq_sum_hermitianBlockProjector hH]
  exact trace_mul_exp_spectralResolution ρ (hermitianAscendingEigenvalues hH) d
    (hermitianBlockProjector hH)
    (hermitianBlockProjector_mul_self hH)
    (fun _ _ hjk ↦ hermitianBlockProjector_mul_of_ne hH hjk)
    (sum_hermitianBlockProjector hH) hd t

/-- Infinite-temperature spectral amplitude identity `tr(exp(-i t H)) = sffAmplitude g E t`
for any Hermitian matrix `H`, with block weights equal to the eigenspace degeneracies. -/
theorem trace_exp_of_isHermitian_eq_sffAmplitude {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)).trace =
      sffAmplitude (fun j ↦ (hermitianBlockDegeneracy hH j : ℝ))
        (hermitianAscendingEigenvalues hH) t := by
  simpa only [Matrix.one_mul] using
    trace_mul_exp_of_isHermitian hH 1 (fun j ↦ (hermitianBlockDegeneracy hH j : ℝ))
      (fun j ↦ by
        rw [Matrix.one_mul, trace_hermitianBlockProjector hH j, Complex.ofReal_natCast]) t

end Papers.arxiv_2505_05199
