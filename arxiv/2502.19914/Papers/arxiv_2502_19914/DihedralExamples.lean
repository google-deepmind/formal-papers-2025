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

public import Papers.arxiv_2502_19914.MainSpectra

/-!
# Section 3 $D_{12}$ Spectral Counterexamples and Source Discrepancy Disproofs

This module formalizes the explicit $D_{12}$ (`DihedralGroup 6`, $p = 2, q = 3$) spectral
computations in Section 3 (Examples 3.1–3.3) of `main.tex`
(`arXiv:2502.19914v2`), disproving the generic dihedral power graph formulas claimed by
Romdhini et al. [2024], and provides compiling counterexamples for the two printed polynomial
coefficient typos in Section 4 (Theorems 4.1 and 4.3).

## Source correspondence

Formalizes Section 3, Examples 3.1–3.3 of
`main.tex` (`arXiv:2502.19914v2`).

## Formalization Notes

Includes `erratum_theorem4_1_counterexample` and `erratum_theorem4_3_counterexample` on
`DihedralGroup (2 * 3)` (see `README.md#formalization-notes`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2502_19914

section ExamplesAndErrata

private lemma prime_two : Nat.Prime 2 := by decide
private lemma prime_three : Nat.Prime 3 := by decide
private lemma two_ne_three : (2 : ℕ) ≠ 3 := by decide

/-- **Section 3, Example 3.1**: the adjacency characteristic polynomial of $\mathcal{G}_{D_{12}}$
(`DihedralGroup 6`) is
`X ^ 5 * (X + 1) ^ 2 * (X ^ 5 - 2 * X ^ 4 - 16 * X ^ 3 + 8 * X ^ 2 + 33 * X - 12)`. -/
theorem charpoly_dihedralPowerAdjMatrix_6 :
    (dihedralPowerAdjMatrix 6 ℝ).charpoly =
      Polynomial.X ^ 5 * (Polynomial.X + 1) ^ 2 *
        (Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 - 16 * Polynomial.X ^ 3 +
          8 * Polynomial.X ^ 2 + 33 * Polynomial.X - 12) := by
  have h := charpoly_dihedralPowerAdjMatrix_pq prime_two prime_three two_ne_three
  dsimp only at h
  norm_num only at h
  rw [h]
  congr 1
  rw [dihedralPQAdjQuintic_def, dihedralPQAdjCoeffM_def, dihedralPQAdjCoeffN_def,
    dihedralPQAdjCoeffK_def]
  norm_num
  simp only [map_ofNat]
  ring

/-- **Section 3, Example 3.1 (comparison with Romdhini et al. [2024])**: the adjacency
characteristic polynomial of $\mathcal{G}_{D_{12}}$ differs from Romdhini et al.'s claimed
polynomial `X ^ 5 * (X + 1) ^ 4 * (X ^ 3 - 4 * X ^ 2 - 11 * X + 24)`. -/
theorem charpoly_dihedralPowerAdjMatrix_6_ne_romdhini :
    (dihedralPowerAdjMatrix 6 ℝ).charpoly ≠
      Polynomial.X ^ 5 * (Polynomial.X + 1) ^ 4 *
        (Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 - 11 * Polynomial.X + 24) := by
  intro heq
  rw [charpoly_dihedralPowerAdjMatrix_6] at heq
  have heval := congrArg (Polynomial.eval (1 : ℝ)) heq
  simp at heval
  norm_num at heval

/-- **Section 3, Example 3.2**: the Laplacian characteristic polynomial of $\mathcal{G}_{D_{12}}$
(`DihedralGroup 6`) is `X * (X - 1) ^ 6 * (X - 6) ^ 2 * (X - 5) * (X - 3) * (X - 12)`. -/
theorem charpoly_dihedralPowerLapMatrix_6 :
    (dihedralPowerLapMatrix 6 ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ 6 * (Polynomial.X - 6) ^ 2 *
        (Polynomial.X - 5) * (Polynomial.X - 3) * (Polynomial.X - 12) := by
  have h := charpoly_dihedralPowerLapMatrix_pq prime_two prime_three two_ne_three
  dsimp only at h
  norm_num only at h
  rw [h]
  simp only [Polynomial.C_ofNat, pow_one, pow_zero, mul_one]

/-- **Section 3, Example 3.2 (Laplacian spectrum of $\mathcal{G}_{D_{12}}$)**: the Laplacian
eigenvalues of $\mathcal{G}_{D_{12}}$ are `{0, 1^{(6)}, 6^{(2)}, 5, 3, 12}`. -/
theorem roots_charpoly_dihedralPowerLapMatrix_6 :
    (dihedralPowerLapMatrix 6 ℝ).charpoly.roots =
      {0, 1, 1, 1, 1, 1, 1, 6, 6, 5, 3, 12} := by
  have h := roots_charpoly_dihedralPowerLapMatrix_pq prime_two prime_three two_ne_three
  dsimp only at h
  norm_num only at h
  rw [h]
  simp only [Multiset.replicate_succ, Multiset.replicate_zero,
    Multiset.singleton_add, Multiset.cons_add, Multiset.zero_add, add_zero]
  rfl

/-- **Section 3, Example 3.2 (comparison with Romdhini et al. [2024])**: the Laplacian
characteristic polynomial of $\mathcal{G}_{D_{12}}$ differs from Romdhini et al.'s claimed
polynomial `X * (X - 12) * (X - 6) ^ 4 * (X - 1) ^ 6`. -/
theorem charpoly_dihedralPowerLapMatrix_6_ne_romdhini :
    (dihedralPowerLapMatrix 6 ℝ).charpoly ≠
      Polynomial.X * (Polynomial.X - 12) * (Polynomial.X - 6) ^ 4 * (Polynomial.X - 1) ^ 6 := by
  intro heq
  rw [charpoly_dihedralPowerLapMatrix_6] at heq
  have heval := congrArg (Polynomial.eval (2 : ℝ)) heq
  simp at heval
  norm_num at heval

/-- **Section 3, Example 3.3**: the signless Laplacian characteristic polynomial of
$\mathcal{G}_{D_{12}}$ (`DihedralGroup 6`) is
`(X - 1) ^ 5 * (X - 4) ^ 2 * (X - 3) * (X ^ 4 - 22 * X ^ 3 + 137 * X ^ 2 - 236 * X + 72)`. -/
theorem charpoly_dihedralPowerSignlessLapMatrix_6 :
    (dihedralPowerSignlessLapMatrix 6 ℝ).charpoly =
      (Polynomial.X - 1) ^ 5 * (Polynomial.X - 4) ^ 2 * (Polynomial.X - 3) *
        (Polynomial.X ^ 4 - 22 * Polynomial.X ^ 3 + 137 * Polynomial.X ^ 2 -
          236 * Polynomial.X + 72) := by
  have h := charpoly_dihedralPowerSignlessLapMatrix_pq prime_two prime_three two_ne_three
  dsimp only at h
  norm_num only at h
  rw [h]
  rw [dihedralPQSignlessQuartic_def, dihedralPQSignlessCoeffX_def,
    dihedralPQSignlessCoeffY_def, dihedralPQSignlessCoeffZ_def]
  simp only [map_ofNat, pow_one, pow_zero, mul_one]
  congr 1
  norm_num
  simp only [map_ofNat]

/-- **Section 3, Example 3.3 (comparison with Romdhini et al. [2024])**: the signless Laplacian
characteristic polynomial of $\mathcal{G}_{D_{12}}$ differs from Romdhini et al.'s claimed
polynomial `(X - 1) ^ 5 * (X - 4) ^ 4 * (X - 3) * (X ^ 3 - 21 * X ^ 2 + 108 * X - 40)`. -/
theorem charpoly_dihedralPowerSignlessLapMatrix_6_ne_romdhini :
    (dihedralPowerSignlessLapMatrix 6 ℝ).charpoly ≠
      (Polynomial.X - 1) ^ 5 * (Polynomial.X - 4) ^ 4 * (Polynomial.X - 3) *
        (Polynomial.X ^ 3 - 21 * Polynomial.X ^ 2 + 108 * Polynomial.X - 40) := by
  intro heq
  rw [charpoly_dihedralPowerSignlessLapMatrix_6] at heq
  have heval := congrArg (Polynomial.eval (0 : ℝ)) heq
  simp at heval
  norm_num at heval

/-- **Counterexample to unadjusted Theorem 4.1 (`arXiv:2502.19914v2`)**: for the distinct primes
`p = 2` and `q = 3`, using the printed cubic coefficient `7 - p * q - p - q` instead of
`7 - 3 * p * q - p - q` disagrees with `(dihedralPowerAdjMatrix (2 * 3) ℝ).charpoly`. -/
theorem erratum_theorem4_1_counterexample :
    let p : ℕ := 2
    let q : ℕ := 3
    let : NeZero (p * q) := ⟨by decide⟩
    (dihedralPowerAdjMatrix (p * q) ℝ).charpoly ≠
      Polynomial.X ^ (p * q - 1) * (Polynomial.X + 1) ^ (p * q - 4) *
        (Polynomial.X ^ 5 + Polynomial.C (4 - (p : ℝ) * q) * Polynomial.X ^ 4 +
          Polynomial.C (7 - (p : ℝ) * q - p - q) * Polynomial.X ^ 3 +
          Polynomial.C (dihedralPQAdjCoeffM p q) * Polynomial.X ^ 2 +
          Polynomial.C (dihedralPQAdjCoeffN p q) * Polynomial.X +
          Polynomial.C (dihedralPQAdjCoeffK p q)) := by
  intro p q hn0 heq
  have htrue : (dihedralPowerAdjMatrix (2 * 3) ℝ).charpoly =
      (dihedralPowerAdjMatrix 6 ℝ).charpoly := rfl
  rw [htrue, charpoly_dihedralPowerAdjMatrix_6] at heq
  rw [dihedralPQAdjCoeffM_def, dihedralPQAdjCoeffN_def, dihedralPQAdjCoeffK_def] at heq
  have heval := congrArg (Polynomial.eval (1 : ℝ)) heq
  simp only [p, q, Nat.cast_ofNat, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_ofNat] at heval
  norm_num at heval

/-- **Counterexample to unadjusted Theorem 4.3 (`arXiv:2502.19914v2`)**: for the distinct primes
`p = 2` and `q = 3`, omitting `+ 2 * p ^ 2 * q ^ 3` from the constant term `Z` disagrees with
`(dihedralPowerSignlessLapMatrix (2 * 3) ℝ).charpoly`. -/
theorem erratum_theorem4_3_counterexample :
    let p : ℕ := 2
    let q : ℕ := 3
    let : NeZero (p * q) := ⟨by decide⟩
    let Z_printed : ℝ :=
      -2 * (p : ℝ) ^ 3 * q ^ 3 + 2 * (p : ℝ) ^ 3 * q ^ 2 + 2 * (p : ℝ) ^ 2 * q ^ 2 -
        2 * (p : ℝ) ^ 2 * q - 2 * (p : ℝ) * q ^ 2 - 4 * p - 4 * q + 8
    (dihedralPowerSignlessLapMatrix (p * q) ℝ).charpoly ≠
      (Polynomial.X - 1) ^ (p * q - 1) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - 2)) ^ ((p - 1) * (q - 1)) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - p - 1)) ^ (q - 2) *
        (Polynomial.X - Polynomial.C ((p : ℝ) * q - q - 1)) ^ (p - 2) *
        (Polynomial.X ^ 4 - Polynomial.C (5 * (p : ℝ) * q - p - q - 3) * Polynomial.X ^ 3 -
          Polynomial.C (dihedralPQSignlessCoeffX p q) * Polynomial.X ^ 2 -
          Polynomial.C (dihedralPQSignlessCoeffY p q) * Polynomial.X -
          Polynomial.C Z_printed) := by
  intro p q hn0 Z_printed heq
  have htrue : (dihedralPowerSignlessLapMatrix (2 * 3) ℝ).charpoly =
      (dihedralPowerSignlessLapMatrix 6 ℝ).charpoly := rfl
  rw [htrue, charpoly_dihedralPowerSignlessLapMatrix_6] at heq
  rw [dihedralPQSignlessCoeffX_def, dihedralPQSignlessCoeffY_def] at heq
  have heval := congrArg (Polynomial.eval (0 : ℝ)) heq
  simp only [p, q, Z_printed, Nat.cast_ofNat, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_ofNat] at heval
  norm_num at heval

end ExamplesAndErrata

end Papers.arxiv_2502_19914
