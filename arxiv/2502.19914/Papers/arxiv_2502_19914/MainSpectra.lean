module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basit Auyoob Mir, Fouzul Atik, Priti
   Prasanna Mondal, "On the Spectral Analysis of Power Graph of Dihedral Groups",
   arXiv:2502.19914 (v2), https://arxiv.org/abs/2502.19914v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19914.DihedralPQPartition

/-!
# Adjacency, Laplacian, and Signless Laplacian Spectra of $\mathcal{G}_{D_{2pq}}$

This module formalizes the main spectral results in Section 4 of
`main.tex` (`arXiv:2502.19914v2`):

1. **Section 4 — Adjacency spectrum of $\mathcal{G}_{D_{2pq}}$
   (`charpoly_dihedralPowerAdjMatrix_pq`, `roots_charpoly_dihedralPowerAdjMatrix_pq`)**:
   Determines the exact adjacency characteristic polynomial and eigenvalue multiset of
   `dihedralPowerGraph (p * q)` for distinct primes `p` and `q`:
   $$P_A(\lambda) = \lambda^{pq-1}(\lambda+1)^{pq-4}\bigl(\lambda^5 + (4 - pq)\lambda^4 +
     (7 - 3pq - p - q)\lambda^3 + M\lambda^2 + N\lambda + K\bigr).$$
2. **Section 4 — Laplacian spectrum of $\mathcal{G}_{D_{2pq}}$
   (`charpoly_dihedralPowerLapMatrix_pq`, `roots_charpoly_dihedralPowerLapMatrix_pq`)**:
   Determines the exact Laplacian characteristic polynomial and eigenvalue multiset
   $\{0, 1^{(pq)}, (pq)^{(p-1)(q-1)}, (pq-p+1)^{(q-2)}, (pq-q+1)^{(p-2)}, pq-p-q+2, 2pq\}$.
3. **Section 4 — Signless Laplacian spectrum of $\mathcal{G}_{D_{2pq}}$
   (`charpoly_dihedralPowerSignlessLapMatrix_pq`,
   `roots_charpoly_dihedralPowerSignlessLapMatrix_pq`)**:
   Determines the exact signless Laplacian characteristic polynomial and eigenvalue multiset
   $$P_{\mathcal{SL}}(\lambda) = (\lambda-1)^{pq-1}(\lambda-(pq-2))^{(p-1)(q-1)}
     (\lambda-(pq-p-1))^{q-2}(\lambda-(pq-q-1))^{p-2}
     \bigl(\lambda^4 - (5pq-p-q-3)\lambda^3 - X\lambda^2 - Y\lambda - Z\bigr).$$

## Main declarations

- `Papers.arxiv_2502_19914.dihedralPQAdjCoeffM`,
  `Papers.arxiv_2502_19914.dihedralPQAdjCoeffN`,
  `Papers.arxiv_2502_19914.dihedralPQAdjCoeffK`,
  `Papers.arxiv_2502_19914.dihedralPQAdjQuintic`: quintic factor coefficients and polynomial for
  $A(\mathcal{G}_{D_{2pq}})$.
- `Papers.arxiv_2502_19914.charpoly_dihedralPowerAdjMatrix_pq`,
  `Papers.arxiv_2502_19914.roots_charpoly_dihedralPowerAdjMatrix_pq`: adjacency characteristic
  polynomial and real eigenvalue multiset of $\mathcal{G}_{D_{2pq}}$.
- `Papers.arxiv_2502_19914.charpoly_dihedralPowerLapMatrix_pq`,
  `Papers.arxiv_2502_19914.roots_charpoly_dihedralPowerLapMatrix_pq`: Laplacian characteristic
  polynomial and real eigenvalue multiset of $\mathcal{G}_{D_{2pq}}$.
- `Papers.arxiv_2502_19914.dihedralPQSignlessCoeffX`,
  `Papers.arxiv_2502_19914.dihedralPQSignlessCoeffY`,
  `Papers.arxiv_2502_19914.dihedralPQSignlessCoeffZ`,
  `Papers.arxiv_2502_19914.dihedralPQSignlessQuartic`: quartic factor coefficients and polynomial
  for $\mathcal{SL}(\mathcal{G}_{D_{2pq}})$.
- `Papers.arxiv_2502_19914.charpoly_dihedralPowerSignlessLapMatrix_pq`,
  `Papers.arxiv_2502_19914.roots_charpoly_dihedralPowerSignlessLapMatrix_pq`: signless Laplacian
  characteristic polynomial and real eigenvalue multiset of $\mathcal{G}_{D_{2pq}}$.

## Source correspondence

Formalizes Section 4 (Theorems 4.1–4.3) of
`main.tex` (`arXiv:2502.19914v2`).

## Formalization Notes

Two polynomial coefficient discrepancies in `main.tex`
(`arXiv:2502.19914v2`) are repaired (with counterexamples on `DihedralGroup (2 * 3)` in
`Papers/arxiv_2502_19914/DihedralExamples.lean`):
1. In Theorem 4.1 (`\label{Adj_D2pq}`, lines 234, 374, 384), the $\lambda^3$ coefficient is printed
   as `7 - pq - p - q` instead of `7 - 3pq - p - q` (consistent with Example 3.1, where
   `7 - 3·2·3 - 2 - 3 = -16`).
2. In Theorem 4.3 (lines 484, 535, 539), the constant term `Z` omits `+ 2 p^2 q^3` (symmetric to
   `+ 2 p^3 q^2`), which is needed to match Example 3.3 (`-Z(2, 3) = 72`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2502_19914

/-! ### 1. Polynomial Coefficients for $A(\mathcal{G}_{D_{2pq}})$ and
$\mathcal{SL}(\mathcal{G}_{D_{2pq}})$ -/

section PolynomialCoeffs

/-- Coefficient `M` of `λ^2` in the quintic factor of `charpoly(A(G_{D_{2pq}}))`. -/
def dihedralPQAdjCoeffM (p q : ℝ) : ℝ :=
  2 * p ^ 2 * q ^ 2 - 2 * p ^ 2 * q - 2 * p * q ^ 2 + p ^ 2 + q ^ 2 - 5 * p - 5 * q + 8

/-- Definitional expansion of `dihedralPQAdjCoeffM`. -/
theorem dihedralPQAdjCoeffM_def (p q : ℝ) :
    dihedralPQAdjCoeffM p q =
      2 * p ^ 2 * q ^ 2 - 2 * p ^ 2 * q - 2 * p * q ^ 2 + p ^ 2 + q ^ 2 - 5 * p - 5 * q + 8 := by
  unfold dihedralPQAdjCoeffM; rfl

/-- Coefficient `N` of `λ` in the quintic factor of `charpoly(A(G_{D_{2pq}}))`. -/
def dihedralPQAdjCoeffN (p q : ℝ) : ℝ :=
  2 * p ^ 2 * q ^ 2 - p ^ 2 * q + p ^ 2 - p * q ^ 2 - p * q - 4 * p + q ^ 2 - 4 * q + 4

/-- Definitional expansion of `dihedralPQAdjCoeffN`. -/
theorem dihedralPQAdjCoeffN_def (p q : ℝ) :
    dihedralPQAdjCoeffN p q =
      2 * p ^ 2 * q ^ 2 - p ^ 2 * q + p ^ 2 - p * q ^ 2 - p * q - 4 * p + q ^ 2 - 4 * q + 4 := by
  unfold dihedralPQAdjCoeffN; rfl

/-- Constant term `K` in the quintic factor of `charpoly(A(G_{D_{2pq}}))`. -/
def dihedralPQAdjCoeffK (p q : ℝ) : ℝ :=
  2 * p ^ 3 * q ^ 2 - p ^ 3 * q ^ 3 - p ^ 3 * q + 2 * p ^ 2 * q ^ 3 - 4 * p ^ 2 * q ^ 2 +
    3 * p ^ 2 * q - p * q ^ 3 + 3 * p * q ^ 2 - 4 * p * q

/-- Definitional expansion of `dihedralPQAdjCoeffK`. -/
theorem dihedralPQAdjCoeffK_def (p q : ℝ) :
    dihedralPQAdjCoeffK p q =
      2 * p ^ 3 * q ^ 2 - p ^ 3 * q ^ 3 - p ^ 3 * q + 2 * p ^ 2 * q ^ 3 - 4 * p ^ 2 * q ^ 2 +
        3 * p ^ 2 * q - p * q ^ 3 + 3 * p * q ^ 2 - 4 * p * q := by
  unfold dihedralPQAdjCoeffK; rfl

/-- The monic quintic polynomial factor in `charpoly(A(G_{D_{2pq}}))` (with the corrected cubic
coefficient `7 - 3pq - p - q`). -/
noncomputable def dihedralPQAdjQuintic (p q : ℝ) : ℝ[X] :=
  Polynomial.X ^ 5 + Polynomial.C (4 - p * q) * Polynomial.X ^ 4 +
    Polynomial.C (7 - 3 * p * q - p - q) * Polynomial.X ^ 3 +
    Polynomial.C (dihedralPQAdjCoeffM p q) * Polynomial.X ^ 2 +
    Polynomial.C (dihedralPQAdjCoeffN p q) * Polynomial.X +
    Polynomial.C (dihedralPQAdjCoeffK p q)

/-- Definitional expansion of `dihedralPQAdjQuintic`. -/
theorem dihedralPQAdjQuintic_def (p q : ℝ) :
    dihedralPQAdjQuintic p q =
      Polynomial.X ^ 5 + Polynomial.C (4 - p * q) * Polynomial.X ^ 4 +
        Polynomial.C (7 - 3 * p * q - p - q) * Polynomial.X ^ 3 +
        Polynomial.C (dihedralPQAdjCoeffM p q) * Polynomial.X ^ 2 +
        Polynomial.C (dihedralPQAdjCoeffN p q) * Polynomial.X +
        Polynomial.C (dihedralPQAdjCoeffK p q) := by
  unfold dihedralPQAdjQuintic; rfl

/-- Coefficient `X` of `λ^2` in the quartic factor of `charpoly(SL(G_{D_{2pq}}))`. -/
def dihedralPQSignlessCoeffX (p q : ℝ) : ℝ :=
  -8 * p ^ 2 * q ^ 2 + 4 * p ^ 2 * q + 4 * p * q ^ 2 + 5 * p * q + p + q - 4

/-- Definitional expansion of `dihedralPQSignlessCoeffX`. -/
theorem dihedralPQSignlessCoeffX_def (p q : ℝ) :
    dihedralPQSignlessCoeffX p q =
      -8 * p ^ 2 * q ^ 2 + 4 * p ^ 2 * q + 4 * p * q ^ 2 + 5 * p * q + p + q - 4 := by
  unfold dihedralPQSignlessCoeffX; rfl

/-- Coefficient `Y` of `λ` in the quartic factor of `charpoly(SL(G_{D_{2pq}}))`. -/
def dihedralPQSignlessCoeffY (p q : ℝ) : ℝ :=
  4 * p ^ 3 * q ^ 3 - 4 * p ^ 3 * q ^ 2 - 4 * p ^ 2 * q ^ 3 + 4 * p ^ 2 * q ^ 2 -
    2 * p ^ 2 * q - 2 * p * q ^ 2 - 2 * p * q + 4 * p + 4 * q

/-- Definitional expansion of `dihedralPQSignlessCoeffY`. -/
theorem dihedralPQSignlessCoeffY_def (p q : ℝ) :
    dihedralPQSignlessCoeffY p q =
      4 * p ^ 3 * q ^ 3 - 4 * p ^ 3 * q ^ 2 - 4 * p ^ 2 * q ^ 3 + 4 * p ^ 2 * q ^ 2 -
        2 * p ^ 2 * q - 2 * p * q ^ 2 - 2 * p * q + 4 * p + 4 * q := by
  unfold dihedralPQSignlessCoeffY; rfl

/-- Constant term `Z` in the quartic factor of `charpoly(SL(G_{D_{2pq}}))` (with the symmetric
`+ 2 p^2 q^3` term). -/
def dihedralPQSignlessCoeffZ (p q : ℝ) : ℝ :=
  -2 * p ^ 3 * q ^ 3 + 2 * p ^ 3 * q ^ 2 + 2 * p ^ 2 * q ^ 3 + 2 * p ^ 2 * q ^ 2 -
    2 * p ^ 2 * q - 2 * p * q ^ 2 - 4 * p - 4 * q + 8

/-- Definitional expansion of `dihedralPQSignlessCoeffZ`. -/
theorem dihedralPQSignlessCoeffZ_def (p q : ℝ) :
    dihedralPQSignlessCoeffZ p q =
      -2 * p ^ 3 * q ^ 3 + 2 * p ^ 3 * q ^ 2 + 2 * p ^ 2 * q ^ 3 + 2 * p ^ 2 * q ^ 2 -
        2 * p ^ 2 * q - 2 * p * q ^ 2 - 4 * p - 4 * q + 8 := by
  unfold dihedralPQSignlessCoeffZ; rfl

/-- The monic quartic polynomial factor in `charpoly(SL(G_{D_{2pq}}))`. -/
noncomputable def dihedralPQSignlessQuartic (p q : ℝ) : ℝ[X] :=
  Polynomial.X ^ 4 - Polynomial.C (5 * p * q - p - q - 3) * Polynomial.X ^ 3 -
    Polynomial.C (dihedralPQSignlessCoeffX p q) * Polynomial.X ^ 2 -
    Polynomial.C (dihedralPQSignlessCoeffY p q) * Polynomial.X -
    Polynomial.C (dihedralPQSignlessCoeffZ p q)

/-- Definitional expansion of `dihedralPQSignlessQuartic`. -/
theorem dihedralPQSignlessQuartic_def (p q : ℝ) :
    dihedralPQSignlessQuartic p q =
      Polynomial.X ^ 4 - Polynomial.C (5 * p * q - p - q - 3) * Polynomial.X ^ 3 -
        Polynomial.C (dihedralPQSignlessCoeffX p q) * Polynomial.X ^ 2 -
        Polynomial.C (dihedralPQSignlessCoeffY p q) * Polynomial.X -
        Polynomial.C (dihedralPQSignlessCoeffZ p q) := by
  unfold dihedralPQSignlessQuartic; rfl

end PolynomialCoeffs

/-! ### 2. Quotient Characteristic Polynomial Computations -/

section QuotientCharpolys

private lemma charmatrix_fin5_entry (M : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    Matrix.charmatrix M i j =
      if i = j then Polynomial.X - Polynomial.C (M i j) else -Polynomial.C (M i j) := by
  by_cases h : i = j
  · subst h
    simp
  · simp [Matrix.charmatrix_apply_ne, h]

private lemma det_fin4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, Even.neg_pow (by decide : Even 2), one_mul]
  have h3 : ((-1 : R) ^ ((3 : Fin 4) : ℕ)) = -1 := by norm_num
  rw [h3]
  ring

private lemma det_fin5 {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det +
      A 0 4 * (A.submatrix Fin.succ (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, Even.neg_pow (by decide : Even 2), one_mul]
  have h3 : ((-1 : R) ^ ((3 : Fin 5) : ℕ)) = -1 := by norm_num
  have h4 : ((-1 : R) ^ ((4 : Fin 5) : ℕ)) = 1 := by norm_num
  rw [h3, h4]
  ring

private lemma fin4_succAbove_eq (p : Fin 4) (i : Fin 3) :
    Fin.succAbove p i =
      match p, i with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
      | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
      | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 := by
  fin_cases p <;> fin_cases i <;> rfl

private lemma fin5_succAbove_eq (p : Fin 5) (i : Fin 4) :
    Fin.succAbove p i =
      match p, i with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4
      | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 4
      | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4
      | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 := by
  fin_cases p <;> fin_cases i <;> rfl

private lemma fin4_succ_eq (i : Fin 3) :
    Fin.succ i = match i with | 0 => 1 | 1 => 2 | 2 => 3 := by
  fin_cases i <;> rfl

private lemma fin5_succ_eq (i : Fin 4) :
    Fin.succ i = match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 := by
  fin_cases i <;> rfl

private theorem charpoly_fin5 (M : Matrix (Fin 5) (Fin 5) ℝ) :
    M.charpoly =
      Polynomial.X ^ 5 +
        Polynomial.C (-M 0 0 - M 1 1 - M 2 2 - M 3 3 - M 4 4) * Polynomial.X ^ 4 +
        Polynomial.C
          (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 0 0 * M 3 3 + M 0 0 * M 4 4 + M 1 1 * M 2 2
            + M 1 1 * M 3 3 + M 1 1 * M 4 4 + M 2 2 * M 3 3 + M 2 2 * M 4 4 + M 3 3 * M 4 4
            - M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 0 3 * M 3 0 - M 0 4 * M 4 0 - M 1 2 * M 2 1
            - M 1 3 * M 3 1 - M 1 4 * M 4 1 - M 2 3 * M 3 2 - M 2 4 * M 4 2 - M 3 4 * M 4 3) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (M 0 0 * M 1 2 * M 2 1 + M 0 0 * M 1 3 * M 3 1 + M 0 0 * M 1 4 * M 4 1
            + M 0 0 * M 2 3 * M 3 2 + M 0 0 * M 2 4 * M 4 2 + M 0 0 * M 3 4 * M 4 3
            + M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 0 * M 3 3 + M 0 1 * M 1 0 * M 4 4
            + M 0 2 * M 1 1 * M 2 0 + M 0 2 * M 2 0 * M 3 3 + M 0 2 * M 2 0 * M 4 4
            + M 0 3 * M 1 1 * M 3 0 + M 0 3 * M 2 2 * M 3 0 + M 0 3 * M 3 0 * M 4 4
            + M 0 4 * M 1 1 * M 4 0 + M 0 4 * M 2 2 * M 4 0 + M 0 4 * M 3 3 * M 4 0
            + M 1 1 * M 2 3 * M 3 2 + M 1 1 * M 2 4 * M 4 2 + M 1 1 * M 3 4 * M 4 3
            + M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 1 * M 4 4 + M 1 3 * M 2 2 * M 3 1
            + M 1 3 * M 3 1 * M 4 4 + M 1 4 * M 2 2 * M 4 1 + M 1 4 * M 3 3 * M 4 1
            + M 2 2 * M 3 4 * M 4 3 + M 2 3 * M 3 2 * M 4 4 + M 2 4 * M 3 3 * M 4 2
            - M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 1 * M 3 3 - M 0 0 * M 1 1 * M 4 4
            - M 0 0 * M 2 2 * M 3 3 - M 0 0 * M 2 2 * M 4 4 - M 0 0 * M 3 3 * M 4 4
            - M 0 1 * M 1 2 * M 2 0 - M 0 1 * M 1 3 * M 3 0 - M 0 1 * M 1 4 * M 4 0
            - M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 2 3 * M 3 0 - M 0 2 * M 2 4 * M 4 0
            - M 0 3 * M 1 0 * M 3 1 - M 0 3 * M 2 0 * M 3 2 - M 0 3 * M 3 4 * M 4 0
            - M 0 4 * M 1 0 * M 4 1 - M 0 4 * M 2 0 * M 4 2 - M 0 4 * M 3 0 * M 4 3
            - M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 2 * M 4 4 - M 1 1 * M 3 3 * M 4 4
            - M 1 2 * M 2 3 * M 3 1 - M 1 2 * M 2 4 * M 4 1 - M 1 3 * M 2 1 * M 3 2
            - M 1 3 * M 3 4 * M 4 1 - M 1 4 * M 2 1 * M 4 2 - M 1 4 * M 3 1 * M 4 3
            - M 2 2 * M 3 3 * M 4 4 - M 2 3 * M 3 4 * M 4 2 - M 2 4 * M 3 2 * M 4 3) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (M 0 0 * M 1 1 * M 2 2 * M 3 3 + M 0 0 * M 1 1 * M 2 2 * M 4 4
            + M 0 0 * M 1 1 * M 3 3 * M 4 4 + M 0 0 * M 1 2 * M 2 3 * M 3 1
            + M 0 0 * M 1 2 * M 2 4 * M 4 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2
            + M 0 0 * M 1 3 * M 3 4 * M 4 1 + M 0 0 * M 1 4 * M 2 1 * M 4 2
            + M 0 0 * M 1 4 * M 3 1 * M 4 3 + M 0 0 * M 2 2 * M 3 3 * M 4 4
            + M 0 0 * M 2 3 * M 3 4 * M 4 2 + M 0 0 * M 2 4 * M 3 2 * M 4 3
            + M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 1 * M 1 0 * M 2 4 * M 4 2
            + M 0 1 * M 1 0 * M 3 4 * M 4 3 + M 0 1 * M 1 2 * M 2 0 * M 3 3
            + M 0 1 * M 1 2 * M 2 0 * M 4 4 + M 0 1 * M 1 3 * M 2 2 * M 3 0
            + M 0 1 * M 1 3 * M 3 0 * M 4 4 + M 0 1 * M 1 4 * M 2 2 * M 4 0
            + M 0 1 * M 1 4 * M 3 3 * M 4 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3
            + M 0 2 * M 1 0 * M 2 1 * M 4 4 + M 0 2 * M 1 1 * M 2 3 * M 3 0
            + M 0 2 * M 1 1 * M 2 4 * M 4 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1
            + M 0 2 * M 1 4 * M 2 0 * M 4 1 + M 0 2 * M 2 0 * M 3 4 * M 4 3
            + M 0 2 * M 2 3 * M 3 0 * M 4 4 + M 0 2 * M 2 4 * M 3 3 * M 4 0
            + M 0 3 * M 1 0 * M 2 2 * M 3 1 + M 0 3 * M 1 0 * M 3 1 * M 4 4
            + M 0 3 * M 1 1 * M 2 0 * M 3 2 + M 0 3 * M 1 1 * M 3 4 * M 4 0
            + M 0 3 * M 1 2 * M 2 1 * M 3 0 + M 0 3 * M 1 4 * M 3 0 * M 4 1
            + M 0 3 * M 2 0 * M 3 2 * M 4 4 + M 0 3 * M 2 2 * M 3 4 * M 4 0
            + M 0 3 * M 2 4 * M 3 0 * M 4 2 + M 0 4 * M 1 0 * M 2 2 * M 4 1
            + M 0 4 * M 1 0 * M 3 3 * M 4 1 + M 0 4 * M 1 1 * M 2 0 * M 4 2
            + M 0 4 * M 1 1 * M 3 0 * M 4 3 + M 0 4 * M 1 2 * M 2 1 * M 4 0
            + M 0 4 * M 1 3 * M 3 1 * M 4 0 + M 0 4 * M 2 0 * M 3 3 * M 4 2
            + M 0 4 * M 2 2 * M 3 0 * M 4 3 + M 0 4 * M 2 3 * M 3 2 * M 4 0
            + M 1 1 * M 2 2 * M 3 3 * M 4 4 + M 1 1 * M 2 3 * M 3 4 * M 4 2
            + M 1 1 * M 2 4 * M 3 2 * M 4 3 + M 1 2 * M 2 1 * M 3 4 * M 4 3
            + M 1 2 * M 2 3 * M 3 1 * M 4 4 + M 1 2 * M 2 4 * M 3 3 * M 4 1
            + M 1 3 * M 2 1 * M 3 2 * M 4 4 + M 1 3 * M 2 2 * M 3 4 * M 4 1
            + M 1 3 * M 2 4 * M 3 1 * M 4 2 + M 1 4 * M 2 1 * M 3 3 * M 4 2
            + M 1 4 * M 2 2 * M 3 1 * M 4 3 + M 1 4 * M 2 3 * M 3 2 * M 4 1
            - M 0 0 * M 1 1 * M 2 3 * M 3 2 - M 0 0 * M 1 1 * M 2 4 * M 4 2
            - M 0 0 * M 1 1 * M 3 4 * M 4 3 - M 0 0 * M 1 2 * M 2 1 * M 3 3
            - M 0 0 * M 1 2 * M 2 1 * M 4 4 - M 0 0 * M 1 3 * M 2 2 * M 3 1
            - M 0 0 * M 1 3 * M 3 1 * M 4 4 - M 0 0 * M 1 4 * M 2 2 * M 4 1
            - M 0 0 * M 1 4 * M 3 3 * M 4 1 - M 0 0 * M 2 2 * M 3 4 * M 4 3
            - M 0 0 * M 2 3 * M 3 2 * M 4 4 - M 0 0 * M 2 4 * M 3 3 * M 4 2
            - M 0 1 * M 1 0 * M 2 2 * M 3 3 - M 0 1 * M 1 0 * M 2 2 * M 4 4
            - M 0 1 * M 1 0 * M 3 3 * M 4 4 - M 0 1 * M 1 2 * M 2 3 * M 3 0
            - M 0 1 * M 1 2 * M 2 4 * M 4 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2
            - M 0 1 * M 1 3 * M 3 4 * M 4 0 - M 0 1 * M 1 4 * M 2 0 * M 4 2
            - M 0 1 * M 1 4 * M 3 0 * M 4 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1
            - M 0 2 * M 1 0 * M 2 4 * M 4 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3
            - M 0 2 * M 1 1 * M 2 0 * M 4 4 - M 0 2 * M 1 3 * M 2 1 * M 3 0
            - M 0 2 * M 1 4 * M 2 1 * M 4 0 - M 0 2 * M 2 0 * M 3 3 * M 4 4
            - M 0 2 * M 2 3 * M 3 4 * M 4 0 - M 0 2 * M 2 4 * M 3 0 * M 4 3
            - M 0 3 * M 1 0 * M 2 1 * M 3 2 - M 0 3 * M 1 0 * M 3 4 * M 4 1
            - M 0 3 * M 1 1 * M 2 2 * M 3 0 - M 0 3 * M 1 1 * M 3 0 * M 4 4
            - M 0 3 * M 1 2 * M 2 0 * M 3 1 - M 0 3 * M 1 4 * M 3 1 * M 4 0
            - M 0 3 * M 2 0 * M 3 4 * M 4 2 - M 0 3 * M 2 2 * M 3 0 * M 4 4
            - M 0 3 * M 2 4 * M 3 2 * M 4 0 - M 0 4 * M 1 0 * M 2 1 * M 4 2
            - M 0 4 * M 1 0 * M 3 1 * M 4 3 - M 0 4 * M 1 1 * M 2 2 * M 4 0
            - M 0 4 * M 1 1 * M 3 3 * M 4 0 - M 0 4 * M 1 2 * M 2 0 * M 4 1
            - M 0 4 * M 1 3 * M 3 0 * M 4 1 - M 0 4 * M 2 0 * M 3 2 * M 4 3
            - M 0 4 * M 2 2 * M 3 3 * M 4 0 - M 0 4 * M 2 3 * M 3 0 * M 4 2
            - M 1 1 * M 2 2 * M 3 4 * M 4 3 - M 1 1 * M 2 3 * M 3 2 * M 4 4
            - M 1 1 * M 2 4 * M 3 3 * M 4 2 - M 1 2 * M 2 1 * M 3 3 * M 4 4
            - M 1 2 * M 2 3 * M 3 4 * M 4 1 - M 1 2 * M 2 4 * M 3 1 * M 4 3
            - M 1 3 * M 2 1 * M 3 4 * M 4 2 - M 1 3 * M 2 2 * M 3 1 * M 4 4
            - M 1 3 * M 2 4 * M 3 2 * M 4 1 - M 1 4 * M 2 1 * M 3 2 * M 4 3
            - M 1 4 * M 2 2 * M 3 3 * M 4 1 - M 1 4 * M 2 3 * M 3 1 * M 4 2) *
          Polynomial.X +
        Polynomial.C
          (M 0 0 * M 1 1 * M 2 2 * M 3 4 * M 4 3 + M 0 0 * M 1 1 * M 2 3 * M 3 2 * M 4 4
            + M 0 0 * M 1 1 * M 2 4 * M 3 3 * M 4 2 + M 0 0 * M 1 2 * M 2 1 * M 3 3 * M 4 4
            + M 0 0 * M 1 2 * M 2 3 * M 3 4 * M 4 1 + M 0 0 * M 1 2 * M 2 4 * M 3 1 * M 4 3
            + M 0 0 * M 1 3 * M 2 1 * M 3 4 * M 4 2 + M 0 0 * M 1 3 * M 2 2 * M 3 1 * M 4 4
            + M 0 0 * M 1 3 * M 2 4 * M 3 2 * M 4 1 + M 0 0 * M 1 4 * M 2 1 * M 3 2 * M 4 3
            + M 0 0 * M 1 4 * M 2 2 * M 3 3 * M 4 1 + M 0 0 * M 1 4 * M 2 3 * M 3 1 * M 4 2
            + M 0 1 * M 1 0 * M 2 2 * M 3 3 * M 4 4 + M 0 1 * M 1 0 * M 2 3 * M 3 4 * M 4 2
            + M 0 1 * M 1 0 * M 2 4 * M 3 2 * M 4 3 + M 0 1 * M 1 2 * M 2 0 * M 3 4 * M 4 3
            + M 0 1 * M 1 2 * M 2 3 * M 3 0 * M 4 4 + M 0 1 * M 1 2 * M 2 4 * M 3 3 * M 4 0
            + M 0 1 * M 1 3 * M 2 0 * M 3 2 * M 4 4 + M 0 1 * M 1 3 * M 2 2 * M 3 4 * M 4 0
            + M 0 1 * M 1 3 * M 2 4 * M 3 0 * M 4 2 + M 0 1 * M 1 4 * M 2 0 * M 3 3 * M 4 2
            + M 0 1 * M 1 4 * M 2 2 * M 3 0 * M 4 3 + M 0 1 * M 1 4 * M 2 3 * M 3 2 * M 4 0
            + M 0 2 * M 1 0 * M 2 1 * M 3 4 * M 4 3 + M 0 2 * M 1 0 * M 2 3 * M 3 1 * M 4 4
            + M 0 2 * M 1 0 * M 2 4 * M 3 3 * M 4 1 + M 0 2 * M 1 1 * M 2 0 * M 3 3 * M 4 4
            + M 0 2 * M 1 1 * M 2 3 * M 3 4 * M 4 0 + M 0 2 * M 1 1 * M 2 4 * M 3 0 * M 4 3
            + M 0 2 * M 1 3 * M 2 0 * M 3 4 * M 4 1 + M 0 2 * M 1 3 * M 2 1 * M 3 0 * M 4 4
            + M 0 2 * M 1 3 * M 2 4 * M 3 1 * M 4 0 + M 0 2 * M 1 4 * M 2 0 * M 3 1 * M 4 3
            + M 0 2 * M 1 4 * M 2 1 * M 3 3 * M 4 0 + M 0 2 * M 1 4 * M 2 3 * M 3 0 * M 4 1
            + M 0 3 * M 1 0 * M 2 1 * M 3 2 * M 4 4 + M 0 3 * M 1 0 * M 2 2 * M 3 4 * M 4 1
            + M 0 3 * M 1 0 * M 2 4 * M 3 1 * M 4 2 + M 0 3 * M 1 1 * M 2 0 * M 3 4 * M 4 2
            + M 0 3 * M 1 1 * M 2 2 * M 3 0 * M 4 4 + M 0 3 * M 1 1 * M 2 4 * M 3 2 * M 4 0
            + M 0 3 * M 1 2 * M 2 0 * M 3 1 * M 4 4 + M 0 3 * M 1 2 * M 2 1 * M 3 4 * M 4 0
            + M 0 3 * M 1 2 * M 2 4 * M 3 0 * M 4 1 + M 0 3 * M 1 4 * M 2 0 * M 3 2 * M 4 1
            + M 0 3 * M 1 4 * M 2 1 * M 3 0 * M 4 2 + M 0 3 * M 1 4 * M 2 2 * M 3 1 * M 4 0
            + M 0 4 * M 1 0 * M 2 1 * M 3 3 * M 4 2 + M 0 4 * M 1 0 * M 2 2 * M 3 1 * M 4 3
            + M 0 4 * M 1 0 * M 2 3 * M 3 2 * M 4 1 + M 0 4 * M 1 1 * M 2 0 * M 3 2 * M 4 3
            + M 0 4 * M 1 1 * M 2 2 * M 3 3 * M 4 0 + M 0 4 * M 1 1 * M 2 3 * M 3 0 * M 4 2
            + M 0 4 * M 1 2 * M 2 0 * M 3 3 * M 4 1 + M 0 4 * M 1 2 * M 2 1 * M 3 0 * M 4 3
            + M 0 4 * M 1 2 * M 2 3 * M 3 1 * M 4 0 + M 0 4 * M 1 3 * M 2 0 * M 3 1 * M 4 2
            + M 0 4 * M 1 3 * M 2 1 * M 3 2 * M 4 0 + M 0 4 * M 1 3 * M 2 2 * M 3 0 * M 4 1
            - M 0 0 * M 1 1 * M 2 2 * M 3 3 * M 4 4 - M 0 0 * M 1 1 * M 2 3 * M 3 4 * M 4 2
            - M 0 0 * M 1 1 * M 2 4 * M 3 2 * M 4 3 - M 0 0 * M 1 2 * M 2 1 * M 3 4 * M 4 3
            - M 0 0 * M 1 2 * M 2 3 * M 3 1 * M 4 4 - M 0 0 * M 1 2 * M 2 4 * M 3 3 * M 4 1
            - M 0 0 * M 1 3 * M 2 1 * M 3 2 * M 4 4 - M 0 0 * M 1 3 * M 2 2 * M 3 4 * M 4 1
            - M 0 0 * M 1 3 * M 2 4 * M 3 1 * M 4 2 - M 0 0 * M 1 4 * M 2 1 * M 3 3 * M 4 2
            - M 0 0 * M 1 4 * M 2 2 * M 3 1 * M 4 3 - M 0 0 * M 1 4 * M 2 3 * M 3 2 * M 4 1
            - M 0 1 * M 1 0 * M 2 2 * M 3 4 * M 4 3 - M 0 1 * M 1 0 * M 2 3 * M 3 2 * M 4 4
            - M 0 1 * M 1 0 * M 2 4 * M 3 3 * M 4 2 - M 0 1 * M 1 2 * M 2 0 * M 3 3 * M 4 4
            - M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 0 - M 0 1 * M 1 2 * M 2 4 * M 3 0 * M 4 3
            - M 0 1 * M 1 3 * M 2 0 * M 3 4 * M 4 2 - M 0 1 * M 1 3 * M 2 2 * M 3 0 * M 4 4
            - M 0 1 * M 1 3 * M 2 4 * M 3 2 * M 4 0 - M 0 1 * M 1 4 * M 2 0 * M 3 2 * M 4 3
            - M 0 1 * M 1 4 * M 2 2 * M 3 3 * M 4 0 - M 0 1 * M 1 4 * M 2 3 * M 3 0 * M 4 2
            - M 0 2 * M 1 0 * M 2 1 * M 3 3 * M 4 4 - M 0 2 * M 1 0 * M 2 3 * M 3 4 * M 4 1
            - M 0 2 * M 1 0 * M 2 4 * M 3 1 * M 4 3 - M 0 2 * M 1 1 * M 2 0 * M 3 4 * M 4 3
            - M 0 2 * M 1 1 * M 2 3 * M 3 0 * M 4 4 - M 0 2 * M 1 1 * M 2 4 * M 3 3 * M 4 0
            - M 0 2 * M 1 3 * M 2 0 * M 3 1 * M 4 4 - M 0 2 * M 1 3 * M 2 1 * M 3 4 * M 4 0
            - M 0 2 * M 1 3 * M 2 4 * M 3 0 * M 4 1 - M 0 2 * M 1 4 * M 2 0 * M 3 3 * M 4 1
            - M 0 2 * M 1 4 * M 2 1 * M 3 0 * M 4 3 - M 0 2 * M 1 4 * M 2 3 * M 3 1 * M 4 0
            - M 0 3 * M 1 0 * M 2 1 * M 3 4 * M 4 2 - M 0 3 * M 1 0 * M 2 2 * M 3 1 * M 4 4
            - M 0 3 * M 1 0 * M 2 4 * M 3 2 * M 4 1 - M 0 3 * M 1 1 * M 2 0 * M 3 2 * M 4 4
            - M 0 3 * M 1 1 * M 2 2 * M 3 4 * M 4 0 - M 0 3 * M 1 1 * M 2 4 * M 3 0 * M 4 2
            - M 0 3 * M 1 2 * M 2 0 * M 3 4 * M 4 1 - M 0 3 * M 1 2 * M 2 1 * M 3 0 * M 4 4
            - M 0 3 * M 1 2 * M 2 4 * M 3 1 * M 4 0 - M 0 3 * M 1 4 * M 2 0 * M 3 1 * M 4 2
            - M 0 3 * M 1 4 * M 2 1 * M 3 2 * M 4 0 - M 0 3 * M 1 4 * M 2 2 * M 3 0 * M 4 1
            - M 0 4 * M 1 0 * M 2 1 * M 3 2 * M 4 3 - M 0 4 * M 1 0 * M 2 2 * M 3 3 * M 4 1
            - M 0 4 * M 1 0 * M 2 3 * M 3 1 * M 4 2 - M 0 4 * M 1 1 * M 2 0 * M 3 3 * M 4 2
            - M 0 4 * M 1 1 * M 2 2 * M 3 0 * M 4 3 - M 0 4 * M 1 1 * M 2 3 * M 3 2 * M 4 0
            - M 0 4 * M 1 2 * M 2 0 * M 3 1 * M 4 3 - M 0 4 * M 1 2 * M 2 1 * M 3 3 * M 4 0
            - M 0 4 * M 1 2 * M 2 3 * M 3 0 * M 4 1 - M 0 4 * M 1 3 * M 2 0 * M 3 2 * M 4 1
            - M 0 4 * M 1 3 * M 2 1 * M 3 0 * M 4 2 - M 0 4 * M 1 3 * M 2 2 * M 3 1 * M 4 0) := by
  rw [Matrix.charpoly, det_fin5]
  simp only [det_fin4, Matrix.det_fin_three, Matrix.submatrix_apply,
    fin5_succAbove_eq, fin4_succAbove_eq, fin5_succ_eq, fin4_succ_eq,
    charmatrix_fin5_entry, ↓reduceIte,
    show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide,
    show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
    show (1 : Fin 5) ≠ 0 by decide, show (1 : Fin 5) ≠ 2 by decide,
    show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide,
    show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide,
    show (2 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 4 by decide,
    show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
    show (3 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 4 by decide,
    show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
    show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide,
    map_add, map_sub, map_mul, map_neg]
  ring

private lemma charpoly_fin5_eq_of_entries (M : Matrix (Fin 5) (Fin 5) ℝ)
    (a00 a01 a02 a03 a04 a10 a11 a12 a13 a14 a20 a21 a22 a23 a24
     a30 a31 a32 a33 a34 a40 a41 a42 a43 a44 : ℝ) (P : ℝ[X])
    (h00 : M 0 0 = a00) (h01 : M 0 1 = a01) (h02 : M 0 2 = a02)
    (h03 : M 0 3 = a03) (h04 : M 0 4 = a04)
    (h10 : M 1 0 = a10) (h11 : M 1 1 = a11) (h12 : M 1 2 = a12)
    (h13 : M 1 3 = a13) (h14 : M 1 4 = a14)
    (h20 : M 2 0 = a20) (h21 : M 2 1 = a21) (h22 : M 2 2 = a22)
    (h23 : M 2 3 = a23) (h24 : M 2 4 = a24)
    (h30 : M 3 0 = a30) (h31 : M 3 1 = a31) (h32 : M 3 2 = a32)
    (h33 : M 3 3 = a33) (h34 : M 3 4 = a34)
    (h40 : M 4 0 = a40) (h41 : M 4 1 = a41) (h42 : M 4 2 = a42)
    (h43 : M 4 3 = a43) (h44 : M 4 4 = a44)
    (h :
      Polynomial.X ^ 5 +
        Polynomial.C (-a00 - a11 - a22 - a33 - a44) * Polynomial.X ^ 4 +
        Polynomial.C
          (a00 * a11 + a00 * a22 + a00 * a33 + a00 * a44 + a11 * a22
            + a11 * a33 + a11 * a44 + a22 * a33 + a22 * a44 + a33 * a44
            - a01 * a10 - a02 * a20 - a03 * a30 - a04 * a40 - a12 * a21
            - a13 * a31 - a14 * a41 - a23 * a32 - a24 * a42 - a34 * a43) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (a00 * a12 * a21 + a00 * a13 * a31 + a00 * a14 * a41
            + a00 * a23 * a32 + a00 * a24 * a42 + a00 * a34 * a43
            + a01 * a10 * a22 + a01 * a10 * a33 + a01 * a10 * a44
            + a02 * a11 * a20 + a02 * a20 * a33 + a02 * a20 * a44
            + a03 * a11 * a30 + a03 * a22 * a30 + a03 * a30 * a44
            + a04 * a11 * a40 + a04 * a22 * a40 + a04 * a33 * a40
            + a11 * a23 * a32 + a11 * a24 * a42 + a11 * a34 * a43
            + a12 * a21 * a33 + a12 * a21 * a44 + a13 * a22 * a31
            + a13 * a31 * a44 + a14 * a22 * a41 + a14 * a33 * a41
            + a22 * a34 * a43 + a23 * a32 * a44 + a24 * a33 * a42
            - a00 * a11 * a22 - a00 * a11 * a33 - a00 * a11 * a44
            - a00 * a22 * a33 - a00 * a22 * a44 - a00 * a33 * a44
            - a01 * a12 * a20 - a01 * a13 * a30 - a01 * a14 * a40
            - a02 * a10 * a21 - a02 * a23 * a30 - a02 * a24 * a40
            - a03 * a10 * a31 - a03 * a20 * a32 - a03 * a34 * a40
            - a04 * a10 * a41 - a04 * a20 * a42 - a04 * a30 * a43
            - a11 * a22 * a33 - a11 * a22 * a44 - a11 * a33 * a44
            - a12 * a23 * a31 - a12 * a24 * a41 - a13 * a21 * a32
            - a13 * a34 * a41 - a14 * a21 * a42 - a14 * a31 * a43
            - a22 * a33 * a44 - a23 * a34 * a42 - a24 * a32 * a43) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (a00 * a11 * a22 * a33 + a00 * a11 * a22 * a44
            + a00 * a11 * a33 * a44 + a00 * a12 * a23 * a31
            + a00 * a12 * a24 * a41 + a00 * a13 * a21 * a32
            + a00 * a13 * a34 * a41 + a00 * a14 * a21 * a42
            + a00 * a14 * a31 * a43 + a00 * a22 * a33 * a44
            + a00 * a23 * a34 * a42 + a00 * a24 * a32 * a43
            + a01 * a10 * a23 * a32 + a01 * a10 * a24 * a42
            + a01 * a10 * a34 * a43 + a01 * a12 * a20 * a33
            + a01 * a12 * a20 * a44 + a01 * a13 * a22 * a30
            + a01 * a13 * a30 * a44 + a01 * a14 * a22 * a40
            + a01 * a14 * a33 * a40 + a02 * a10 * a21 * a33
            + a02 * a10 * a21 * a44 + a02 * a11 * a23 * a30
            + a02 * a11 * a24 * a40 + a02 * a13 * a20 * a31
            + a02 * a14 * a20 * a41 + a02 * a20 * a34 * a43
            + a02 * a23 * a30 * a44 + a02 * a24 * a33 * a40
            + a03 * a10 * a22 * a31 + a03 * a10 * a31 * a44
            + a03 * a11 * a20 * a32 + a03 * a11 * a34 * a40
            + a03 * a12 * a21 * a30 + a03 * a14 * a30 * a41
            + a03 * a20 * a32 * a44 + a03 * a22 * a34 * a40
            + a03 * a24 * a30 * a42 + a04 * a10 * a22 * a41
            + a04 * a10 * a33 * a41 + a04 * a11 * a20 * a42
            + a04 * a11 * a30 * a43 + a04 * a12 * a21 * a40
            + a04 * a13 * a31 * a40 + a04 * a20 * a33 * a42
            + a04 * a22 * a30 * a43 + a04 * a23 * a32 * a40
            + a11 * a22 * a33 * a44 + a11 * a23 * a34 * a42
            + a11 * a24 * a32 * a43 + a12 * a21 * a34 * a43
            + a12 * a23 * a31 * a44 + a12 * a24 * a33 * a41
            + a13 * a21 * a32 * a44 + a13 * a22 * a34 * a41
            + a13 * a24 * a31 * a42 + a14 * a21 * a33 * a42
            + a14 * a22 * a31 * a43 + a14 * a23 * a32 * a41
            - a00 * a11 * a23 * a32 - a00 * a11 * a24 * a42
            - a00 * a11 * a34 * a43 - a00 * a12 * a21 * a33
            - a00 * a12 * a21 * a44 - a00 * a13 * a22 * a31
            - a00 * a13 * a31 * a44 - a00 * a14 * a22 * a41
            - a00 * a14 * a33 * a41 - a00 * a22 * a34 * a43
            - a00 * a23 * a32 * a44 - a00 * a24 * a33 * a42
            - a01 * a10 * a22 * a33 - a01 * a10 * a22 * a44
            - a01 * a10 * a33 * a44 - a01 * a12 * a23 * a30
            - a01 * a12 * a24 * a40 - a01 * a13 * a20 * a32
            - a01 * a13 * a34 * a40 - a01 * a14 * a20 * a42
            - a01 * a14 * a30 * a43 - a02 * a10 * a23 * a31
            - a02 * a10 * a24 * a41 - a02 * a11 * a20 * a33
            - a02 * a11 * a20 * a44 - a02 * a13 * a21 * a30
            - a02 * a14 * a21 * a40 - a02 * a20 * a33 * a44
            - a02 * a23 * a34 * a40 - a02 * a24 * a30 * a43
            - a03 * a10 * a21 * a32 - a03 * a10 * a34 * a41
            - a03 * a11 * a22 * a30 - a03 * a11 * a30 * a44
            - a03 * a12 * a20 * a31 - a03 * a14 * a31 * a40
            - a03 * a20 * a34 * a42 - a03 * a22 * a30 * a44
            - a03 * a24 * a32 * a40 - a04 * a10 * a21 * a42
            - a04 * a10 * a31 * a43 - a04 * a11 * a22 * a40
            - a04 * a11 * a33 * a40 - a04 * a12 * a20 * a41
            - a04 * a13 * a30 * a41 - a04 * a20 * a32 * a43
            - a04 * a22 * a33 * a40 - a04 * a23 * a30 * a42
            - a11 * a22 * a34 * a43 - a11 * a23 * a32 * a44
            - a11 * a24 * a33 * a42 - a12 * a21 * a33 * a44
            - a12 * a23 * a34 * a41 - a12 * a24 * a31 * a43
            - a13 * a21 * a34 * a42 - a13 * a22 * a31 * a44
            - a13 * a24 * a32 * a41 - a14 * a21 * a32 * a43
            - a14 * a22 * a33 * a41 - a14 * a23 * a31 * a42) *
          Polynomial.X +
        Polynomial.C
          (a00 * a11 * a22 * a34 * a43 + a00 * a11 * a23 * a32 * a44
            + a00 * a11 * a24 * a33 * a42 + a00 * a12 * a21 * a33 * a44
            + a00 * a12 * a23 * a34 * a41 + a00 * a12 * a24 * a31 * a43
            + a00 * a13 * a21 * a34 * a42 + a00 * a13 * a22 * a31 * a44
            + a00 * a13 * a24 * a32 * a41 + a00 * a14 * a21 * a32 * a43
            + a00 * a14 * a22 * a33 * a41 + a00 * a14 * a23 * a31 * a42
            + a01 * a10 * a22 * a33 * a44 + a01 * a10 * a23 * a34 * a42
            + a01 * a10 * a24 * a32 * a43 + a01 * a12 * a20 * a34 * a43
            + a01 * a12 * a23 * a30 * a44 + a01 * a12 * a24 * a33 * a40
            + a01 * a13 * a20 * a32 * a44 + a01 * a13 * a22 * a34 * a40
            + a01 * a13 * a24 * a30 * a42 + a01 * a14 * a20 * a33 * a42
            + a01 * a14 * a22 * a30 * a43 + a01 * a14 * a23 * a32 * a40
            + a02 * a10 * a21 * a34 * a43 + a02 * a10 * a23 * a31 * a44
            + a02 * a10 * a24 * a33 * a41 + a02 * a11 * a20 * a33 * a44
            + a02 * a11 * a23 * a34 * a40 + a02 * a11 * a24 * a30 * a43
            + a02 * a13 * a20 * a34 * a41 + a02 * a13 * a21 * a30 * a44
            + a02 * a13 * a24 * a31 * a40 + a02 * a14 * a20 * a31 * a43
            + a02 * a14 * a21 * a33 * a40 + a02 * a14 * a23 * a30 * a41
            + a03 * a10 * a21 * a32 * a44 + a03 * a10 * a22 * a34 * a41
            + a03 * a10 * a24 * a31 * a42 + a03 * a11 * a20 * a34 * a42
            + a03 * a11 * a22 * a30 * a44 + a03 * a11 * a24 * a32 * a40
            + a03 * a12 * a20 * a31 * a44 + a03 * a12 * a21 * a34 * a40
            + a03 * a12 * a24 * a30 * a41 + a03 * a14 * a20 * a32 * a41
            + a03 * a14 * a21 * a30 * a42 + a03 * a14 * a22 * a31 * a40
            + a04 * a10 * a21 * a33 * a42 + a04 * a10 * a22 * a31 * a43
            + a04 * a10 * a23 * a32 * a41 + a04 * a11 * a20 * a32 * a43
            + a04 * a11 * a22 * a33 * a40 + a04 * a11 * a23 * a30 * a42
            + a04 * a12 * a20 * a33 * a41 + a04 * a12 * a21 * a30 * a43
            + a04 * a12 * a23 * a31 * a40 + a04 * a13 * a20 * a31 * a42
            + a04 * a13 * a21 * a32 * a40 + a04 * a13 * a22 * a30 * a41
            - a00 * a11 * a22 * a33 * a44 - a00 * a11 * a23 * a34 * a42
            - a00 * a11 * a24 * a32 * a43 - a00 * a12 * a21 * a34 * a43
            - a00 * a12 * a23 * a31 * a44 - a00 * a12 * a24 * a33 * a41
            - a00 * a13 * a21 * a32 * a44 - a00 * a13 * a22 * a34 * a41
            - a00 * a13 * a24 * a31 * a42 - a00 * a14 * a21 * a33 * a42
            - a00 * a14 * a22 * a31 * a43 - a00 * a14 * a23 * a32 * a41
            - a01 * a10 * a22 * a34 * a43 - a01 * a10 * a23 * a32 * a44
            - a01 * a10 * a24 * a33 * a42 - a01 * a12 * a20 * a33 * a44
            - a01 * a12 * a23 * a34 * a40 - a01 * a12 * a24 * a30 * a43
            - a01 * a13 * a20 * a34 * a42 - a01 * a13 * a22 * a30 * a44
            - a01 * a13 * a24 * a32 * a40 - a01 * a14 * a20 * a32 * a43
            - a01 * a14 * a22 * a33 * a40 - a01 * a14 * a23 * a30 * a42
            - a02 * a10 * a21 * a33 * a44 - a02 * a10 * a23 * a34 * a41
            - a02 * a10 * a24 * a31 * a43 - a02 * a11 * a20 * a34 * a43
            - a02 * a11 * a23 * a30 * a44 - a02 * a11 * a24 * a33 * a40
            - a02 * a13 * a20 * a31 * a44 - a02 * a13 * a21 * a34 * a40
            - a02 * a13 * a24 * a30 * a41 - a02 * a14 * a20 * a33 * a41
            - a02 * a14 * a21 * a30 * a43 - a02 * a14 * a23 * a31 * a40
            - a03 * a10 * a21 * a34 * a42 - a03 * a10 * a22 * a31 * a44
            - a03 * a10 * a24 * a32 * a41 - a03 * a11 * a20 * a32 * a44
            - a03 * a11 * a22 * a34 * a40 - a03 * a11 * a24 * a30 * a42
            - a03 * a12 * a20 * a34 * a41 - a03 * a12 * a21 * a30 * a44
            - a03 * a12 * a24 * a31 * a40 - a03 * a14 * a20 * a31 * a42
            - a03 * a14 * a21 * a32 * a40 - a03 * a14 * a22 * a30 * a41
            - a04 * a10 * a21 * a32 * a43 - a04 * a10 * a22 * a33 * a41
            - a04 * a10 * a23 * a31 * a42 - a04 * a11 * a20 * a33 * a42
            - a04 * a11 * a22 * a30 * a43 - a04 * a11 * a23 * a32 * a40
            - a04 * a12 * a20 * a31 * a43 - a04 * a12 * a21 * a33 * a40
            - a04 * a12 * a23 * a30 * a41 - a04 * a13 * a20 * a32 * a41
            - a04 * a13 * a21 * a30 * a42 - a04 * a13 * a22 * a31 * a40) = P) :
    M.charpoly = P := by
  rw [charpoly_fin5 M, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14,
    h20, h21, h22, h23, h24, h30, h31, h32, h33, h34, h40, h41, h42, h43, h44]
  exact h

private lemma dihedralPQBlockSizes_0 (p q : ℕ) : dihedralPQBlockSizes p q 0 = 1 := by
  rw [dihedralPQBlockSizes_apply]; rfl

private lemma dihedralPQBlockSizes_1 (p q : ℕ) :
    dihedralPQBlockSizes p q 1 = (p - 1) * (q - 1) := by
  rw [dihedralPQBlockSizes_apply]; rfl

private lemma dihedralPQBlockSizes_2 (p q : ℕ) : dihedralPQBlockSizes p q 2 = q - 1 := by
  rw [dihedralPQBlockSizes_apply]; rfl

private lemma dihedralPQBlockSizes_3 (p q : ℕ) : dihedralPQBlockSizes p q 3 = p - 1 := by
  rw [dihedralPQBlockSizes_apply]; rfl

private lemma dihedralPQBlockSizes_4 (p q : ℕ) : dihedralPQBlockSizes p q 4 = p * q := by
  rw [dihedralPQBlockSizes_apply]; rfl

private lemma dihedralPQAdjIntra_0 : dihedralPQAdjIntra 0 = 0 := by
  rw [dihedralPQAdjIntra_apply]; rfl

private lemma dihedralPQAdjIntra_1 : dihedralPQAdjIntra 1 = 1 := by
  rw [dihedralPQAdjIntra_apply]; rfl

private lemma dihedralPQAdjIntra_2 : dihedralPQAdjIntra 2 = 1 := by
  rw [dihedralPQAdjIntra_apply]; rfl

private lemma dihedralPQAdjIntra_3 : dihedralPQAdjIntra 3 = 1 := by
  rw [dihedralPQAdjIntra_apply]; rfl

private lemma dihedralPQAdjIntra_4 : dihedralPQAdjIntra 4 = 0 := by
  rw [dihedralPQAdjIntra_apply]; rfl

private lemma dihedralPQLapDiag_0 (p q : ℕ) :
    dihedralPQLapDiag p q 0 = 2 * ((p : ℝ) * q) - 1 := by
  rw [dihedralPQLapDiag_apply]; rfl

private lemma dihedralPQLapDiag_1 (p q : ℕ) :
    dihedralPQLapDiag p q 1 = (p : ℝ) * q - 1 := by
  rw [dihedralPQLapDiag_apply]; rfl

private lemma dihedralPQLapDiag_2 (p q : ℕ) :
    dihedralPQLapDiag p q 2 = (p : ℝ) * q - p := by
  rw [dihedralPQLapDiag_apply]; rfl

private lemma dihedralPQLapDiag_3 (p q : ℕ) :
    dihedralPQLapDiag p q 3 = (p : ℝ) * q - q := by
  rw [dihedralPQLapDiag_apply]; rfl

private lemma dihedralPQLapDiag_4 (p q : ℕ) :
    dihedralPQLapDiag p q 4 = 1 := by
  rw [dihedralPQLapDiag_apply]; rfl

private lemma dihedralPQLapIntra_0 : dihedralPQLapIntra 0 = 0 := by
  rw [dihedralPQLapIntra_apply]; rfl

private lemma dihedralPQLapIntra_1 : dihedralPQLapIntra 1 = -1 := by
  rw [dihedralPQLapIntra_apply]; rfl

private lemma dihedralPQLapIntra_2 : dihedralPQLapIntra 2 = -1 := by
  rw [dihedralPQLapIntra_apply]; rfl

private lemma dihedralPQLapIntra_3 : dihedralPQLapIntra 3 = -1 := by
  rw [dihedralPQLapIntra_apply]; rfl

private lemma dihedralPQLapIntra_4 : dihedralPQLapIntra 4 = 0 := by
  rw [dihedralPQLapIntra_apply]; rfl

private lemma dihedralPQAdjInter_01 : dihedralPQAdjInter 0 1 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_02 : dihedralPQAdjInter 0 2 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_03 : dihedralPQAdjInter 0 3 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_04 : dihedralPQAdjInter 0 4 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_10 : dihedralPQAdjInter 1 0 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_12 : dihedralPQAdjInter 1 2 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_13 : dihedralPQAdjInter 1 3 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_14 : dihedralPQAdjInter 1 4 = 0 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_20 : dihedralPQAdjInter 2 0 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_21 : dihedralPQAdjInter 2 1 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_23 : dihedralPQAdjInter 2 3 = 0 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_24 : dihedralPQAdjInter 2 4 = 0 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_30 : dihedralPQAdjInter 3 0 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_31 : dihedralPQAdjInter 3 1 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_32 : dihedralPQAdjInter 3 2 = 0 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_34 : dihedralPQAdjInter 3 4 = 0 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_40 : dihedralPQAdjInter 4 0 = 1 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_41 : dihedralPQAdjInter 4 1 = 0 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_42 : dihedralPQAdjInter 4 2 = 0 := by
  rw [dihedralPQAdjInter_apply]; rfl
private lemma dihedralPQAdjInter_43 : dihedralPQAdjInter 4 3 = 0 := by
  rw [dihedralPQAdjInter_apply]; rfl

private lemma dihedralPQLapInter_01 : dihedralPQLapInter 0 1 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_02 : dihedralPQLapInter 0 2 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_03 : dihedralPQLapInter 0 3 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_04 : dihedralPQLapInter 0 4 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_10 : dihedralPQLapInter 1 0 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_12 : dihedralPQLapInter 1 2 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_13 : dihedralPQLapInter 1 3 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_14 : dihedralPQLapInter 1 4 = 0 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_20 : dihedralPQLapInter 2 0 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_21 : dihedralPQLapInter 2 1 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_23 : dihedralPQLapInter 2 3 = 0 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_24 : dihedralPQLapInter 2 4 = 0 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_30 : dihedralPQLapInter 3 0 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_31 : dihedralPQLapInter 3 1 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_32 : dihedralPQLapInter 3 2 = 0 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_34 : dihedralPQLapInter 3 4 = 0 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_40 : dihedralPQLapInter 4 0 = -1 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_41 : dihedralPQLapInter 4 1 = 0 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_42 : dihedralPQLapInter 4 2 = 0 := by
  rw [dihedralPQLapInter_apply]; rfl
private lemma dihedralPQLapInter_43 : dihedralPQLapInter 4 3 = 0 := by
  rw [dihedralPQLapInter_apply]; rfl

private lemma eval_quotient_fin5_diag {p q : ℕ}
    (d c : Fin 5 → ℝ) (b : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) (val : ℝ)
    (h : d i + ((dihedralPQBlockSizes p q i - 1 : ℕ) : ℝ) * c i = val) :
    Matrix.shiftedBlockEquitableQuotient (dihedralPQBlockSizes p q) d c b i i = val := by
  rw [Matrix.shiftedBlockEquitableQuotient_apply]
  split_ifs with heq
  · exact h
  · exact absurd rfl heq

private lemma eval_quotient_fin5_offdiag {p q : ℕ}
    (d c : Fin 5 → ℝ) (b : Matrix (Fin 5) (Fin 5) ℝ) {i j : Fin 5}
    (hij : i ≠ j) (val : ℝ)
    (h : ((dihedralPQBlockSizes p q j : ℕ) : ℝ) * b i j = val) :
    Matrix.shiftedBlockEquitableQuotient (dihedralPQBlockSizes p q) d c b i j = val := by
  rw [Matrix.shiftedBlockEquitableQuotient_apply]
  split_ifs with heq
  · exact absurd heq hij
  · exact h

private lemma prime_pair_ineqs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (1 ≤ p) ∧ (1 ≤ q) ∧ (1 ≤ q - 1) ∧ (1 ≤ p - 1) ∧ (1 ≤ (p - 1) * (q - 1)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hq_sub1 : 1 ≤ q - 1 := by omega
  have hp_sub1 : 1 ≤ p - 1 := by omega
  exact ⟨hp1, hq1, hq_sub1, hp_sub1, Nat.mul_pos hp_sub1 hq_sub1⟩

private lemma charpoly_quotient_adj_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (Matrix.shiftedBlockEquitableQuotient (dihedralPQBlockSizes p q) 0
      dihedralPQAdjIntra dihedralPQAdjInter).charpoly =
      dihedralPQAdjQuintic p q := by
  obtain ⟨hp1, hq1, hq_sub1, hp_sub1, hphi1⟩ := prime_pair_ineqs hp hq
  apply charpoly_fin5_eq_of_entries _
    0 ((p - 1 : ℝ) * (q - 1)) ((q : ℝ) - 1) ((p : ℝ) - 1) ((p : ℝ) * q)
    1 ((p - 1 : ℝ) * (q - 1) - 1) ((q : ℝ) - 1) ((p : ℝ) - 1) 0
    1 ((p - 1 : ℝ) * (q - 1)) ((q : ℝ) - 2) 0 0
    1 ((p - 1 : ℝ) * (q - 1)) 0 ((p : ℝ) - 2) 0
    1 0 0 0 0
  case h =>
    simp only [dihedralPQAdjQuintic, dihedralPQAdjCoeffM, dihedralPQAdjCoeffN,
      dihedralPQAdjCoeffK]
    norm_num
    simp only [map_ofNat]
    ring
  case h00 =>
    apply eval_quotient_fin5_diag
    rw [Pi.zero_apply, dihedralPQBlockSizes_0, dihedralPQAdjIntra_0]
    norm_num
  case h01 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQAdjInter_01]
    push_cast [hp1, hq1]
    ring
  case h02 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQAdjInter_02]
    push_cast [hq1]
    ring
  case h03 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQAdjInter_03]
    push_cast [hp1]
    ring
  case h04 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQAdjInter_04]
    push_cast
    ring
  case h10 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQAdjInter_10]
    norm_num
  case h11 =>
    apply eval_quotient_fin5_diag
    rw [Pi.zero_apply, dihedralPQBlockSizes_1, dihedralPQAdjIntra_1]
    push_cast [hphi1, hp1, hq1]
    ring
  case h12 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQAdjInter_12]
    push_cast [hq1]
    ring
  case h13 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQAdjInter_13]
    push_cast [hp1]
    ring
  case h14 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQAdjInter_14]
    norm_num
  case h20 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQAdjInter_20]
    norm_num
  case h21 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQAdjInter_21]
    push_cast [hp1, hq1]
    ring
  case h22 =>
    apply eval_quotient_fin5_diag
    rw [Pi.zero_apply, dihedralPQBlockSizes_2, dihedralPQAdjIntra_2]
    push_cast [hq_sub1, hq1]
    ring
  case h23 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQAdjInter_23]
    norm_num
  case h24 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQAdjInter_24]
    norm_num
  case h30 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQAdjInter_30]
    norm_num
  case h31 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQAdjInter_31]
    push_cast [hp1, hq1]
    ring
  case h32 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQAdjInter_32]
    norm_num
  case h33 =>
    apply eval_quotient_fin5_diag
    rw [Pi.zero_apply, dihedralPQBlockSizes_3, dihedralPQAdjIntra_3]
    push_cast [hp_sub1, hp1]
    ring
  case h34 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQAdjInter_34]
    norm_num
  case h40 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQAdjInter_40]
    norm_num
  case h41 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQAdjInter_41]
    norm_num
  case h42 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQAdjInter_42]
    norm_num
  case h43 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQAdjInter_43]
    norm_num
  case h44 =>
    apply eval_quotient_fin5_diag
    rw [Pi.zero_apply, dihedralPQBlockSizes_4, dihedralPQAdjIntra_4]
    norm_num

private lemma charpoly_quotient_lap_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (Matrix.shiftedBlockEquitableQuotient (dihedralPQBlockSizes p q)
      (dihedralPQLapDiag p q) dihedralPQLapIntra dihedralPQLapInter).charpoly =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C ((p : ℝ) * q)) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - q + 2)) *
        (Polynomial.X - Polynomial.C (2 * ((p : ℝ) * q))) := by
  obtain ⟨hp1, hq1, hq_sub1, hp_sub1, hphi1⟩ := prime_pair_ineqs hp hq
  apply charpoly_fin5_eq_of_entries _
    (2 * ((p : ℝ) * q) - 1) (-((p - 1 : ℝ) * (q - 1))) (1 - (q : ℝ)) (1 - (p : ℝ)) (-((p : ℝ) * q))
    (-1) ((p : ℝ) + q - 1) (1 - (q : ℝ)) (1 - (p : ℝ)) 0
    (-1) (-((p - 1 : ℝ) * (q - 1))) ((p : ℝ) * q - p - q + 2) 0 0
    (-1) (-((p - 1 : ℝ) * (q - 1))) 0 ((p : ℝ) * q - p - q + 2) 0
    (-1) 0 0 0 1
  case h =>
    norm_num
    simp only [map_ofNat]
    ring
  case h00 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_0, dihedralPQLapDiag_0, dihedralPQLapIntra_0]
    norm_num
  case h01 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQLapInter_01]
    push_cast [hp1, hq1]
    ring
  case h02 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQLapInter_02]
    push_cast [hq1]
    ring
  case h03 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQLapInter_03]
    push_cast [hp1]
    ring
  case h04 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQLapInter_04]
    push_cast
    ring
  case h10 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQLapInter_10]
    norm_num
  case h11 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_1, dihedralPQLapDiag_1, dihedralPQLapIntra_1]
    push_cast [hphi1, hp1, hq1]
    ring
  case h12 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQLapInter_12]
    push_cast [hq1]
    ring
  case h13 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQLapInter_13]
    push_cast [hp1]
    ring
  case h14 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQLapInter_14]
    norm_num
  case h20 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQLapInter_20]
    norm_num
  case h21 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQLapInter_21]
    push_cast [hp1, hq1]
    ring
  case h22 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_2, dihedralPQLapDiag_2, dihedralPQLapIntra_2]
    push_cast [hq_sub1, hq1]
    ring
  case h23 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQLapInter_23]
    norm_num
  case h24 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQLapInter_24]
    norm_num
  case h30 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQLapInter_30]
    norm_num
  case h31 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQLapInter_31]
    push_cast [hp1, hq1]
    ring
  case h32 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQLapInter_32]
    norm_num
  case h33 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_3, dihedralPQLapDiag_3, dihedralPQLapIntra_3]
    push_cast [hp_sub1, hp1]
    ring
  case h34 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQLapInter_34]
    norm_num
  case h40 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQLapInter_40]
    norm_num
  case h41 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQLapInter_41]
    norm_num
  case h42 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQLapInter_42]
    norm_num
  case h43 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQLapInter_43]
    norm_num
  case h44 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_4, dihedralPQLapDiag_4, dihedralPQLapIntra_4]
    norm_num

private lemma charpoly_quotient_signlessLap_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (Matrix.shiftedBlockEquitableQuotient (dihedralPQBlockSizes p q)
      (dihedralPQLapDiag p q) dihedralPQAdjIntra dihedralPQAdjInter).charpoly =
      (Polynomial.X - Polynomial.C ((p : ℝ) * q - 2)) * dihedralPQSignlessQuartic p q := by
  obtain ⟨hp1, hq1, hq_sub1, hp_sub1, hphi1⟩ := prime_pair_ineqs hp hq
  apply charpoly_fin5_eq_of_entries _
    (2 * ((p : ℝ) * q) - 1) ((p - 1 : ℝ) * (q - 1)) ((q : ℝ) - 1) ((p : ℝ) - 1) ((p : ℝ) * q)
    1 (2 * ((p : ℝ) * q) - p - q - 1) ((q : ℝ) - 1) ((p : ℝ) - 1) 0
    1 ((p - 1 : ℝ) * (q - 1)) ((p : ℝ) * q - p + q - 2) 0 0
    1 ((p - 1 : ℝ) * (q - 1)) 0 ((p : ℝ) * q - q + p - 2) 0
    1 0 0 0 1
  case h =>
    simp only [dihedralPQSignlessQuartic, dihedralPQSignlessCoeffX, dihedralPQSignlessCoeffY,
      dihedralPQSignlessCoeffZ]
    norm_num
    simp only [map_ofNat]
    ring
  case h00 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_0, dihedralPQLapDiag_0, dihedralPQAdjIntra_0]
    norm_num
  case h01 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQAdjInter_01]
    push_cast [hp1, hq1]
    ring
  case h02 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQAdjInter_02]
    push_cast [hq1]
    ring
  case h03 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQAdjInter_03]
    push_cast [hp1]
    ring
  case h04 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQAdjInter_04]
    push_cast
    ring
  case h10 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQAdjInter_10]
    norm_num
  case h11 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_1, dihedralPQLapDiag_1, dihedralPQAdjIntra_1]
    push_cast [hphi1, hp1, hq1]
    ring
  case h12 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQAdjInter_12]
    push_cast [hq1]
    ring
  case h13 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQAdjInter_13]
    push_cast [hp1]
    ring
  case h14 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQAdjInter_14]
    norm_num
  case h20 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQAdjInter_20]
    norm_num
  case h21 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQAdjInter_21]
    push_cast [hp1, hq1]
    ring
  case h22 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_2, dihedralPQLapDiag_2, dihedralPQAdjIntra_2]
    push_cast [hq_sub1, hq1]
    ring
  case h23 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQAdjInter_23]
    norm_num
  case h24 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQAdjInter_24]
    norm_num
  case h30 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQAdjInter_30]
    norm_num
  case h31 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQAdjInter_31]
    push_cast [hp1, hq1]
    ring
  case h32 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQAdjInter_32]
    norm_num
  case h33 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_3, dihedralPQLapDiag_3, dihedralPQAdjIntra_3]
    push_cast [hp_sub1, hp1]
    ring
  case h34 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_4, dihedralPQAdjInter_34]
    norm_num
  case h40 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_0, dihedralPQAdjInter_40]
    norm_num
  case h41 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_1, dihedralPQAdjInter_41]
    norm_num
  case h42 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_2, dihedralPQAdjInter_42]
    norm_num
  case h43 =>
    apply eval_quotient_fin5_offdiag (hij := by decide)
    rw [dihedralPQBlockSizes_3, dihedralPQAdjInter_43]
    norm_num
  case h44 =>
    apply eval_quotient_fin5_diag
    rw [dihedralPQBlockSizes_4, dihedralPQLapDiag_4, dihedralPQAdjIntra_4]
    norm_num

end QuotientCharpolys

/-! ### 3. Section 4 Main Spectral Theorems for $\mathcal{G}_{D_{2pq}}$ -/

section MainTheorems

/-- **Adjacency characteristic polynomial of $\mathcal{G}_{D_{2pq}}$**: for distinct primes `p` and
`q`, the characteristic polynomial of `dihedralPowerAdjMatrix (p * q) ℝ` factors as
`X ^ (p * q - 1) * (X + 1) ^ (p * q - 4) * dihedralPQAdjQuintic p q`. -/
theorem charpoly_dihedralPowerAdjMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (dihedralPowerAdjMatrix (p * q) ℝ).charpoly =
      Polynomial.X ^ (p * q - 1) * (Polynomial.X + 1) ^ (p * q - 4) *
        dihedralPQAdjQuintic p q := by
  intro hn0
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  let e := dihedralPQPartitionEquiv hp hq hpq
  rw [← Matrix.charpoly_reindex e.symm (dihedralPowerAdjMatrix (p * q) ℝ),
    reindex_dihedralPowerAdjMatrix_pq hp hq hpq,
    Matrix.charpoly_shiftedBlockEquitableMatrix _ (one_le_dihedralPQBlockSizes hp hq),
    charpoly_quotient_adj_pq hp hq, Fin.prod_univ_five]
  simp only [dihedralPQBlockSizes_0, dihedralPQBlockSizes_1, dihedralPQBlockSizes_2,
    dihedralPQBlockSizes_3, dihedralPQBlockSizes_4, dihedralPQAdjIntra_0, dihedralPQAdjIntra_1,
    dihedralPQAdjIntra_2, dihedralPQAdjIntra_3, dihedralPQAdjIntra_4, Pi.zero_apply,
    Nat.sub_self, pow_zero, one_mul, sub_zero, zero_sub, map_zero,
    map_one, map_neg, sub_neg_eq_add]
  have hexp :
      ((p - 1) * (q - 1) - 1) + (q - 1 - 1) + (p - 1 - 1) = p * q - 4 := by
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hp_sub1 : 1 ≤ p - 1 := by omega
    have hq_sub1 : 1 ≤ q - 1 := by omega
    zify [hp1, hq1, hp_sub1, hq_sub1,
      show 1 ≤ (p - 1) * (q - 1) from Nat.mul_pos hp_sub1 hq_sub1,
      show 4 ≤ p * q by nlinarith]
    ring
  calc
    dihedralPQAdjQuintic p q *
        ((Polynomial.X + 1) ^ ((p - 1) * (q - 1) - 1) *
          (Polynomial.X + 1) ^ (q - 1 - 1) *
          (Polynomial.X + 1) ^ (p - 1 - 1) *
          Polynomial.X ^ (p * q - 1))
      = Polynomial.X ^ (p * q - 1) *
          ((Polynomial.X + 1) ^ ((p - 1) * (q - 1) - 1) *
            (Polynomial.X + 1) ^ (q - 1 - 1) *
            (Polynomial.X + 1) ^ (p - 1 - 1)) *
          dihedralPQAdjQuintic p q := by ring
    _ = Polynomial.X ^ (p * q - 1) *
          (Polynomial.X + 1) ^ (((p - 1) * (q - 1) - 1) + (q - 1 - 1) + (p - 1 - 1)) *
          dihedralPQAdjQuintic p q := by rw [← pow_add, ← pow_add]
    _ = Polynomial.X ^ (p * q - 1) * (Polynomial.X + 1) ^ (p * q - 4) *
          dihedralPQAdjQuintic p q := by rw [hexp]

/-- **Adjacency spectrum of $\mathcal{G}_{D_{2pq}}$**: for distinct primes `p` and `q`, the real
eigenvalues of `dihedralPowerAdjMatrix (p * q) ℝ` consist of `0` with multiplicity `p * q - 1`,
`-1` with multiplicity `p * q - 4`, and the real roots of `dihedralPQAdjQuintic p q`. -/
theorem roots_charpoly_dihedralPowerAdjMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (dihedralPowerAdjMatrix (p * q) ℝ).charpoly.roots =
      Multiset.replicate (p * q - 1) 0 + Multiset.replicate (p * q - 4) (-1) +
        (dihedralPQAdjQuintic p q).roots := by
  intro hn0
  have hcp := charpoly_dihedralPowerAdjMatrix_pq hp hq hpq
  have hne : (dihedralPowerAdjMatrix (p * q) ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [hcp] at hne ⊢
  have hne12 : Polynomial.X ^ (p * q - 1) * (Polynomial.X + 1) ^ (p * q - 4) ≠ 0 :=
    left_ne_zero_of_mul hne
  have hxp1 : Polynomial.X + (1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
    simp [sub_neg_eq_add]
  rw [Polynomial.roots_mul hne, Polynomial.roots_mul hne12, Polynomial.roots_pow,
    Polynomial.roots_X, hxp1, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp only [Multiset.nsmul_singleton]

/-- **Laplacian characteristic polynomial of $\mathcal{G}_{D_{2pq}}$**: for distinct primes `p`
and `q`, the characteristic polynomial of `dihedralPowerLapMatrix (p * q) ℝ` factors completely
into linear factors as
`X * (X - 1) ^ (p * q) * (X - p * q) ^ ((p - 1) * (q - 1)) * (X - (p * q - p + 1)) ^ (q - 2) *
 (X - (p * q - q + 1)) ^ (p - 2) * (X - (p * q - p - q + 2)) * (X - 2 * p * q)`. -/
theorem charpoly_dihedralPowerLapMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (dihedralPowerLapMatrix (p * q) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (p * q) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q)) ^ ((p - 1) * (q - 1)) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - p + 1)) ^ (q - 2) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - q + 1)) ^ (p - 2) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - q + 2)) *
        (Polynomial.X - Polynomial.C (2 * ((p : ℝ) * q))) := by
  intro hn0
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  let e := dihedralPQPartitionEquiv hp hq hpq
  rw [← Matrix.charpoly_reindex e.symm (dihedralPowerLapMatrix (p * q) ℝ),
    reindex_dihedralPowerLapMatrix_pq hp hq hpq,
    Matrix.charpoly_shiftedBlockEquitableMatrix _ (one_le_dihedralPQBlockSizes hp hq),
    charpoly_quotient_lap_pq hp hq, Fin.prod_univ_five]
  simp only [dihedralPQBlockSizes_0, dihedralPQBlockSizes_1, dihedralPQBlockSizes_2,
    dihedralPQBlockSizes_3, dihedralPQBlockSizes_4, dihedralPQLapDiag_0, dihedralPQLapDiag_1,
    dihedralPQLapDiag_2, dihedralPQLapDiag_3, dihedralPQLapDiag_4, dihedralPQLapIntra_0,
    dihedralPQLapIntra_1, dihedralPQLapIntra_2, dihedralPQLapIntra_3, dihedralPQLapIntra_4,
    Nat.sub_self, pow_zero, one_mul, sub_zero, sub_neg_eq_add, Polynomial.C_1]
  have hd1 : ((p : ℝ) * q - 1 + 1) = (p : ℝ) * q := by ring
  have hd2 : ((p : ℝ) * q - p + 1) = (p : ℝ) * q - p + 1 := rfl
  have hd3 : ((p : ℝ) * q - q + 1) = (p : ℝ) * q - q + 1 := rfl
  rw [hd1]
  have hp1 : 1 ≤ p - 1 := by omega
  have hq1 : 1 ≤ q - 1 := by omega
  have hphi_sub : ((p - 1) * (q - 1) - 1) + 1 = (p - 1) * (q - 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hp1 hq1)
  have hpq_sub : (p * q - 1) + 1 = p * q :=
    Nat.sub_add_cancel (by nlinarith)
  have hq_sub : q - 1 - 1 = q - 2 := by omega
  have hp_sub : p - 1 - 1 = p - 2 := by omega
  rw [hq_sub, hp_sub]
  calc
    Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C ((p : ℝ) * q)) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - q + 2)) *
        (Polynomial.X - Polynomial.C (2 * ((p : ℝ) * q))) *
        ((Polynomial.X - Polynomial.C ((p : ℝ) * q)) ^ ((p - 1) * (q - 1) - 1) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - p + 1)) ^ (q - 2) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - q + 1)) ^ (p - 2) *
          (Polynomial.X - 1) ^ (p * q - 1))
      = Polynomial.X *
          ((Polynomial.X - 1) ^ (p * q - 1) * (Polynomial.X - 1)) *
          ((Polynomial.X - Polynomial.C ((p : ℝ) * q)) ^ ((p - 1) * (q - 1) - 1) *
            (Polynomial.X - Polynomial.C ((p : ℝ) * q))) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - p + 1)) ^ (q - 2) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - q + 1)) ^ (p - 2) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - q + 2)) *
          (Polynomial.X - Polynomial.C (2 * ((p : ℝ) * q))) := by ring
    _ = Polynomial.X * (Polynomial.X - 1) ^ (p * q) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q)) ^ ((p - 1) * (q - 1)) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - p + 1)) ^ (q - 2) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - q + 1)) ^ (p - 2) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - q + 2)) *
          (Polynomial.X - Polynomial.C (2 * ((p : ℝ) * q))) := by
        rw [← pow_succ, hpq_sub, ← pow_succ, hphi_sub]

/-- **Laplacian spectrum of $\mathcal{G}_{D_{2pq}}$**: for distinct primes `p` and `q`, the
eigenvalue multiset of `dihedralPowerLapMatrix (p * q) ℝ` is
`{0, 1^{(pq)}, (pq)^{(p-1)(q-1)}, (pq - p + 1)^{(q-2)}, (pq - q + 1)^{(p-2)}, pq - p - q + 2, 2pq}`.
-/
theorem roots_charpoly_dihedralPowerLapMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (dihedralPowerLapMatrix (p * q) ℝ).charpoly.roots =
      {0} + Multiset.replicate (p * q) 1 +
        Multiset.replicate ((p - 1) * (q - 1)) ((p : ℝ) * q) +
        Multiset.replicate (q - 2) ((p : ℝ) * q - p + 1) +
        Multiset.replicate (p - 2) ((p : ℝ) * q - q + 1) +
        {(p : ℝ) * q - p - q + 2, 2 * ((p : ℝ) * q)} := by
  intro hn0
  have hcp := charpoly_dihedralPowerLapMatrix_pq hp hq hpq
  have hne : (dihedralPowerLapMatrix (p * q) ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [hcp] at hne ⊢
  have hne1 := left_ne_zero_of_mul hne
  have hne2 := left_ne_zero_of_mul hne1
  have hne3 := left_ne_zero_of_mul hne2
  have hne4 := left_ne_zero_of_mul hne3
  have hne5 := left_ne_zero_of_mul hne4
  rw [Polynomial.roots_mul hne, Polynomial.roots_mul hne1, Polynomial.roots_mul hne2,
    Polynomial.roots_mul hne3, Polynomial.roots_mul hne4, Polynomial.roots_mul hne5,
    Polynomial.roots_X, Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.nsmul_singleton, add_assoc]
  rfl

/-- **Signless Laplacian characteristic polynomial of $\mathcal{G}_{D_{2pq}}$**: for distinct
primes `p` and `q`, the characteristic polynomial of `dihedralPowerSignlessLapMatrix (p * q) ℝ`
factors as
`(X - 1) ^ (p * q - 1) * (X - (p * q - 2)) ^ ((p - 1) * (q - 1)) *
 (X - (p * q - p - 1)) ^ (q - 2) * (X - (p * q - q - 1)) ^ (p - 2) *
 dihedralPQSignlessQuartic p q`. -/
theorem charpoly_dihedralPowerSignlessLapMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (dihedralPowerSignlessLapMatrix (p * q) ℝ).charpoly =
      (Polynomial.X - 1) ^ (p * q - 1) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - 2)) ^ ((p - 1) * (q - 1)) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - 1)) ^ (q - 2) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - q - 1)) ^ (p - 2) *
        dihedralPQSignlessQuartic p q := by
  intro hn0
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  let e := dihedralPQPartitionEquiv hp hq hpq
  rw [← Matrix.charpoly_reindex e.symm (dihedralPowerSignlessLapMatrix (p * q) ℝ),
    reindex_dihedralPowerSignlessLapMatrix_pq hp hq hpq,
    Matrix.charpoly_shiftedBlockEquitableMatrix _ (one_le_dihedralPQBlockSizes hp hq),
    charpoly_quotient_signlessLap_pq hp hq, Fin.prod_univ_five]
  simp only [dihedralPQBlockSizes_0, dihedralPQBlockSizes_1, dihedralPQBlockSizes_2,
    dihedralPQBlockSizes_3, dihedralPQBlockSizes_4, dihedralPQLapDiag_0, dihedralPQLapDiag_1,
    dihedralPQLapDiag_2, dihedralPQLapDiag_3, dihedralPQLapDiag_4, dihedralPQAdjIntra_0,
    dihedralPQAdjIntra_1, dihedralPQAdjIntra_2, dihedralPQAdjIntra_3, dihedralPQAdjIntra_4,
    Nat.sub_self, pow_zero, one_mul, sub_zero, Polynomial.C_1]
  have hd1 : ((p : ℝ) * q - 1 - 1) = (p : ℝ) * q - 2 := by ring
  have hd2 : ((p : ℝ) * q - p - 1) = (p : ℝ) * q - p - 1 := rfl
  have hd3 : ((p : ℝ) * q - q - 1) = (p : ℝ) * q - q - 1 := rfl
  rw [hd1]
  have hp1 : 1 ≤ p - 1 := by omega
  have hq1 : 1 ≤ q - 1 := by omega
  have hphi_sub : ((p - 1) * (q - 1) - 1) + 1 = (p - 1) * (q - 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hp1 hq1)
  have hq_sub : q - 1 - 1 = q - 2 := by omega
  have hp_sub : p - 1 - 1 = p - 2 := by omega
  rw [hq_sub, hp_sub]
  calc
    (Polynomial.X - Polynomial.C ((p : ℝ) * q - 2)) * dihedralPQSignlessQuartic p q *
        ((Polynomial.X - Polynomial.C ((p : ℝ) * q - 2)) ^ ((p - 1) * (q - 1) - 1) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - 1)) ^ (q - 2) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - q - 1)) ^ (p - 2) *
          (Polynomial.X - 1) ^ (p * q - 1))
      = (Polynomial.X - 1) ^ (p * q - 1) *
          ((Polynomial.X - Polynomial.C ((p : ℝ) * q - 2)) ^ ((p - 1) * (q - 1) - 1) *
            (Polynomial.X - Polynomial.C ((p : ℝ) * q - 2))) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - 1)) ^ (q - 2) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - q - 1)) ^ (p - 2) *
          dihedralPQSignlessQuartic p q := by ring
    _ = (Polynomial.X - 1) ^ (p * q - 1) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - 2)) ^ ((p - 1) * (q - 1)) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - 1)) ^ (q - 2) *
          (Polynomial.X - Polynomial.C ((p : ℝ) * q - q - 1)) ^ (p - 2) *
          dihedralPQSignlessQuartic p q := by
        rw [← pow_succ, hphi_sub]

/-- **Signless Laplacian spectrum of $\mathcal{G}_{D_{2pq}}$**: for distinct primes `p` and `q`,
the real eigenvalues of `dihedralPowerSignlessLapMatrix (p * q) ℝ` consist of `1` with
multiplicity `p * q - 1`, `p * q - 2` with multiplicity `(p - 1) * (q - 1)`, `p * q - p - 1`
with multiplicity `q - 2`, `p * q - q - 1` with multiplicity `p - 2`, and the real roots of
`dihedralPQSignlessQuartic p q`. -/
theorem roots_charpoly_dihedralPowerSignlessLapMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (dihedralPowerSignlessLapMatrix (p * q) ℝ).charpoly.roots =
      Multiset.replicate (p * q - 1) 1 +
        Multiset.replicate ((p - 1) * (q - 1)) ((p : ℝ) * q - 2) +
        Multiset.replicate (q - 2) ((p : ℝ) * q - p - 1) +
        Multiset.replicate (p - 2) ((p : ℝ) * q - q - 1) +
        (dihedralPQSignlessQuartic p q).roots := by
  intro hn0
  have hcp := charpoly_dihedralPowerSignlessLapMatrix_pq hp hq hpq
  have hne : (dihedralPowerSignlessLapMatrix (p * q) ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [hcp] at hne ⊢
  have hne1 := left_ne_zero_of_mul hne
  have hne2 := left_ne_zero_of_mul hne1
  have hne3 := left_ne_zero_of_mul hne2
  rw [Polynomial.roots_mul hne, Polynomial.roots_mul hne1, Polynomial.roots_mul hne2,
    Polynomial.roots_mul hne3, Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp only [Multiset.nsmul_singleton]

end MainTheorems


end Papers.arxiv_2502_19914
