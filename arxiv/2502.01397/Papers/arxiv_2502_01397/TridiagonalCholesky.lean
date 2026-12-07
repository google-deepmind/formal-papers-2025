module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Trifonov, Ekaterina Muravleva,
   Ivan Oseledets, "Message-Passing GNNs Fail to Approximate Sparse Triangular Factorizations",
   arXiv:2502.01397 (v1), https://arxiv.org/abs/2502.01397. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Topology.Order.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Non-Locality of Bidiagonal Cholesky Factorization for Tridiagonal SPD Matrices

Formalizes Section 2.1 of Trifonov, Muravleva, and Oseledets (`arXiv:2502.01397v3`):
1. Every tridiagonal symmetric positive definite `n × n` real matrix admits a lower bidiagonal
   Cholesky factorization `A = L * Lᵀ`, instantiated in particular on the 1D discrete Dirichlet
   Laplacian `Matrix.poissonTridiag n` (`gnn_benchmark.tex:153–163`).
2. Perturbing a single corner entry `A' = A + e₁ e₁ᵀ` on the explicit family with `L_{ii} = 1 / i`
   and `L_{i+1, i} = 1` yields a perturbed bidiagonal Cholesky factor `L'` whose diagonal squares
   satisfy `d₁ = 2`, `dᵢ = 1 + 1 / i² - 1 / (d_{i-1} (i - 1)²) → 1`, so `L' - L` has nonzero
   entries throughout the entire bidiagonal support (`2n - 1` entries) and `L'_{ii} - L_{ii} → 1`.
3. Compiling counterexamples on `Fin 3` / `Fin 2` verifying the exact corrections to the two
   intermediate Cholesky update formulas at `gnn_benchmark.tex:192, 194`.

## Main declarations

* `Papers.arxiv_2502_01397.cholesky_isLowerBidiagonal_of_isTridiagonal`: any tridiagonal
  positive-definite symmetric matrix has a lower bidiagonal Cholesky factor.
* `Papers.arxiv_2502_01397.poissonTridiagPosDef`,
  `Papers.arxiv_2502_01397.cholesky_poissonTridiag_isLowerBidiagonal`: 1D discrete Dirichlet
  Laplacian matrix (`gnn_benchmark.tex:153–163`) as a `TauCeti.PosDefMatrix` with lower
  bidiagonal Cholesky factor.
* `Papers.arxiv_2502_01397.unpertBidiagFactor`, `Papers.arxiv_2502_01397.unpertTridiagMatrix`:
  the explicit unperturbed bidiagonal Cholesky factor and tridiagonal positive-definite matrix.
* `Papers.arxiv_2502_01397.pertTridiagMatrix`: the single-entry perturbation `A + e₁ e₁ᵀ`.
* `Papers.arxiv_2502_01397.pertDiagSqSeq`, `Papers.arxiv_2502_01397.tendsto_pertDiagSqSeq`:
  the diagonal-square recurrence `dₖ → 1` of the perturbed Cholesky factor.
* `Papers.arxiv_2502_01397.pertBidiagFactor`,
  `Papers.arxiv_2502_01397.cholesky_pertTridiagMatrix`: exact closed-form Cholesky factor of
  `pertTridiagMatrix`.
* `Papers.arxiv_2502_01397.nonlocal_bidiagonal_cholesky_perturbation`: main non-locality theorem
  for bidiagonal Cholesky factorization of tridiagonal symmetric positive definite matrices.
* `Papers.arxiv_2502_01397.errata_subdiag_update_counterexample`,
  `Papers.arxiv_2502_01397.errata_diag_update_counterexample`: compiling counterexamples to the
  typos in `gnn_benchmark.tex:192, 194`.

## Source correspondence

Corresponds to `gnn_benchmark.tex`, Section 2.1 (`Limitations of
GNN-based preconditioners`, lines 136–198), Equation `\eqref{gnn:tridiag}`, the 1D Poisson
Dirichlet matrix (lines 152–163), and the Theorem and Proof at lines 173–197.

## Formalization Notes

In `gnn_benchmark.tex:192` and `194`, two intermediate display equations contain minor notational
typos (`L_{i,i-1}` in place of `A_{i,i-1} = 1/(i-1)` on line 192, and `(L_{i,i-1})^2` in place of
`(L'_{i,i-1})^2` on line 194), as well as `L_{i,i-1} = 1, i = 2` (for `i = 2, ..., n`) on line
185; the resulting recurrence on line 195 and Theorem statement on lines 173–181 are exact and
proved here alongside explicit `Fin 3` / `Fin 2` counterexample lemmas to the printed display
formulas.
-/

public section

open scoped Matrix
open Filter Topology

namespace Papers.arxiv_2502_01397

/-! ### 1. Bidiagonal Cholesky factor of tridiagonal SPD matrices and 1D Dirichlet Laplacian -/

private lemma sum_univ_eq_add_of_ne {n : ℕ} (f : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b)
    (hf : ∀ x : Fin n, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : Fin n, f x = f a + f b := by
  rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hab]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hf x hx.1 hx.2

/-- The Cholesky factor `TauCeti.cholesky A` of any tridiagonal symmetric positive definite
real matrix `A` is lower bidiagonal. -/
theorem cholesky_isLowerBidiagonal_of_isTridiagonal {n : ℕ} (A : TauCeti.PosDefMatrix n)
    (hA : ((A.1 : Matrix (Fin n) (Fin n) ℝ)).IsTridiagonal) :
    (TauCeti.cholesky A).1.IsLowerBidiagonal := by
  let L := TauCeti.cholesky A
  have hL_tri : L.1.IsLowerTriangular := L.2.1
  have hL_pos : ∀ i : Fin n, 0 < L.1 i i := L.2.2
  have hLL : L.1 * L.1ᵀ = (A.1 : Matrix (Fin n) (Fin n) ℝ) := TauCeti.cholesky_mul_transpose A
  suffices hsub : ∀ (m : ℕ) (j : Fin n), (j : ℕ) = m →
      ∀ (i : Fin n), (j : ℕ) + 1 < (i : ℕ) → L.1 i j = 0 by
    rw [Matrix.isLowerBidiagonal_iff]
    intro i j hij
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · exact hL_tri (Fin.mk_lt_mk.mp hlt)
    · exact False.elim (hij.1 heq)
    · exact hsub (j : ℕ) j rfl i (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hj i hij
    have hAij : (A.1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 :=
      Matrix.isTridiagonal_iff.mp hA i j (Or.inr hij)
    have hprod : (L.1 * L.1ᵀ) i j = 0 := by rw [hLL, hAij]
    rw [Matrix.mul_apply] at hprod
    have hsum : ∑ k : Fin n, L.1 i k * L.1 j k = L.1 i j * L.1 j j := by
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        rcases lt_trichotomy (k : ℕ) (j : ℕ) with hkj_lt | hkj_eq | hkj_gt
        · have hik : L.1 i k = 0 :=
            ih (k : ℕ) (hj ▸ hkj_lt) k rfl i (by omega)
          rw [hik, zero_mul]
        · exact False.elim (hkj (Fin.ext hkj_eq))
        · have hjk : L.1 j k = 0 := hL_tri (Fin.mk_lt_mk.mp hkj_gt)
          rw [hjk, mul_zero]
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_univ j))
    simp only [Matrix.transpose_apply] at hprod
    rw [hsum] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right (hL_pos j).ne'

/-- The 1D discrete Dirichlet Laplacian `Matrix.poissonTridiag n` (`gnn_benchmark.tex:153–160`)
coincides with `Matrix.tridiag n (fun _ ↦ 2) (fun _ ↦ -1) (fun _ ↦ -1)`. -/
theorem poissonTridiag_eq_tridiag (n : ℕ) :
    Matrix.poissonTridiag n = Matrix.tridiag n (fun _ ↦ 2) (fun _ ↦ -1) (fun _ ↦ -1) := by
  ext i j
  rw [Matrix.poissonTridiag_apply, Matrix.tridiag_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · simp [hij, hval, h1]
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · simp [hij, hval, h1, h2]
      · simp [hij, hval, h1, h2]

/-- The 1D discrete Dirichlet Laplacian matrix `Matrix.poissonTridiag n` packaged as a
`TauCeti.PosDefMatrix n`. -/
noncomputable def poissonTridiagPosDef (n : ℕ) : TauCeti.PosDefMatrix n :=
  ⟨⟨Matrix.poissonTridiag n,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.posDef_poissonTridiag n).isHermitian⟩,
    Matrix.posDef_poissonTridiag n⟩

/-- The Cholesky factor of the 1D discrete Dirichlet Laplacian `poissonTridiagPosDef n` is lower
bidiagonal (`gnn_benchmark.tex:163`). -/
theorem cholesky_poissonTridiag_isLowerBidiagonal (n : ℕ) :
    (TauCeti.cholesky (poissonTridiagPosDef n)).1.IsLowerBidiagonal := by
  apply cholesky_isLowerBidiagonal_of_isTridiagonal (poissonTridiagPosDef n)
  change (Matrix.poissonTridiag n).IsTridiagonal
  rw [poissonTridiag_eq_tridiag]
  exact Matrix.isTridiagonal_tridiag _ _ _

/-! ### 2. Unperturbed bidiagonal factor and tridiagonal SPD matrix -/

private noncomputable def unpertRaw (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = (j : ℕ) then 1 / ((i : ℝ) + 1)
    else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

private lemma unpertRaw_isLowerTriangular (n : ℕ) : (unpertRaw n).IsLowerTriangular := by
  intro i j hij
  have hlt : (i : ℕ) < (j : ℕ) := hij
  simp [unpertRaw, show (i : ℕ) ≠ (j : ℕ) by omega, show (i : ℕ) ≠ (j : ℕ) + 1 by omega]

private lemma unpertRaw_diag_pos (n : ℕ) (i : Fin n) : 0 < unpertRaw n i i := by
  simp only [unpertRaw, Matrix.of_apply, ↓reduceIte]
  positivity

/-- The explicit unperturbed lower bidiagonal Cholesky factor `L` of dimension `n × n` with
`L_{ii} = 1 / (i + 1)` (0-indexed) and `L_{i+1, i} = 1`. -/
noncomputable def unpertBidiagFactor (n : ℕ) : TauCeti.PosDiagLowerTriangular n :=
  ⟨unpertRaw n, unpertRaw_isLowerTriangular n, unpertRaw_diag_pos n⟩

@[simp]
theorem unpertBidiagFactor_apply_self {n : ℕ} (i : Fin n) :
    (unpertBidiagFactor n).1 i i = 1 / ((i : ℝ) + 1) := by
  simp [unpertBidiagFactor, unpertRaw]

@[simp]
theorem unpertBidiagFactor_apply_subdiag {n : ℕ} (k : Fin n) :
    (unpertBidiagFactor (n + 1)).1 k.succ k.castSucc = 1 := by
  simp [unpertBidiagFactor, unpertRaw]

theorem unpertBidiagFactor_apply_of_ne {n : ℕ} {i j : Fin n}
    (hij : (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1) :
    (unpertBidiagFactor n).1 i j = 0 := by
  simp [unpertBidiagFactor, unpertRaw, hij.1, hij.2]

/-- The unperturbed factor `unpertBidiagFactor n` is lower bidiagonal. -/
theorem unpertBidiagFactor_isLowerBidiagonal (n : ℕ) :
    (unpertBidiagFactor n).1.IsLowerBidiagonal :=
  fun _ _ hij ↦ unpertBidiagFactor_apply_of_ne hij

/-- The unperturbed tridiagonal symmetric positive definite matrix `A = L * Lᵀ`. -/
noncomputable def unpertTridiagMatrix (n : ℕ) : TauCeti.PosDefMatrix n :=
  TauCeti.choleskyReconstruction (unpertBidiagFactor n)

/-- The Cholesky factor of `unpertTridiagMatrix n` is `unpertBidiagFactor n`. -/
@[simp]
theorem cholesky_unpertTridiagMatrix (n : ℕ) :
    TauCeti.cholesky (unpertTridiagMatrix n) = unpertBidiagFactor n :=
  TauCeti.cholesky_choleskyReconstruction (unpertBidiagFactor n)

private lemma unpertTridiagMatrix_apply_eq_sum {n : ℕ} (i j : Fin n) :
    ((unpertTridiagMatrix n).1 : Matrix (Fin n) (Fin n) ℝ) i j =
      ∑ k : Fin n, (unpertBidiagFactor n).1 i k * (unpertBidiagFactor n).1 j k := by
  rw [unpertTridiagMatrix, TauCeti.choleskyReconstruction_coe, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

theorem unpertTridiagMatrix_apply_zero_zero (n : ℕ) :
    ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
  rw [unpertTridiagMatrix_apply_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    have h0k : (unpertBidiagFactor (n + 1)).1 0 k = 0 :=
      unpertBidiagFactor_apply_of_ne ⟨fun h ↦ hk0 (Fin.ext h.symm), by simp⟩
    rw [h0k, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ 0))

theorem unpertTridiagMatrix_apply_succ_diag {n : ℕ} (k : Fin n) :
    ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k.succ k.succ =
      1 + 1 / ((k : ℝ) + 2) ^ 2 := by
  rw [unpertTridiagMatrix_apply_eq_sum]
  have hab : k.castSucc ≠ k.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [sum_univ_eq_add_of_ne _ hab]
  · simp only [unpertBidiagFactor_apply_subdiag, unpertBidiagFactor_apply_self, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, one_mul, one_div_mul_one_div]
    congr 1
    ring
  · intro x hx1 hx2
    have hx1' : (x : ℕ) ≠ (k : ℕ) := fun h ↦ hx1 (Fin.ext h)
    have hx2' : (x : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hx2 (Fin.ext h)
    rw [unpertBidiagFactor_apply_of_ne ⟨by simp; omega, by simp; omega⟩, zero_mul]

theorem unpertTridiagMatrix_apply_subdiag {n : ℕ} (k : Fin n) :
    ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k.succ k.castSucc =
      1 / ((k : ℝ) + 1) := by
  rw [unpertTridiagMatrix_apply_eq_sum, Finset.sum_eq_single k.castSucc]
  · simp
  · intro j _ hj
    rcases eq_or_ne j k.succ with rfl | hj2
    · have h0 : (unpertBidiagFactor (n + 1)).1 k.castSucc k.succ = 0 :=
        unpertBidiagFactor_apply_of_ne
          ⟨by simp only [Fin.val_castSucc, Fin.val_succ]; omega,
           by simp only [Fin.val_castSucc, Fin.val_succ]; omega⟩
      rw [h0, mul_zero]
    · have hj' : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj (Fin.ext h)
      have hj2' : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hj2 (Fin.ext h)
      rw [unpertBidiagFactor_apply_of_ne ⟨by simp; omega, by simp; omega⟩, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ k.castSucc))

theorem unpertTridiagMatrix_apply_superdiag {n : ℕ} (k : Fin n) :
    ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k.castSucc k.succ =
      1 / ((k : ℝ) + 1) := by
  rw [unpertTridiagMatrix_apply_eq_sum, ← unpertTridiagMatrix_apply_subdiag,
    unpertTridiagMatrix_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem unpertTridiagMatrix_apply_of_not_tridiag {n : ℕ} {i j : Fin n}
    (hij : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) :
    ((unpertTridiagMatrix n).1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
  rw [unpertTridiagMatrix_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : (i : ℕ) = (k : ℕ) ∨ (i : ℕ) = (k : ℕ) + 1
  · have hjk : (j : ℕ) ≠ (k : ℕ) ∧ (j : ℕ) ≠ (k : ℕ) + 1 := by omega
    rw [unpertBidiagFactor_apply_of_ne hjk, mul_zero]
  · push Not at hik
    rw [unpertBidiagFactor_apply_of_ne hik, zero_mul]

/-- `unpertTridiagMatrix n` is tridiagonal. -/
theorem unpertTridiagMatrix_isTridiagonal (n : ℕ) :
    ((unpertTridiagMatrix n).1 : Matrix (Fin n) (Fin n) ℝ).IsTridiagonal :=
  Matrix.isTridiagonal_iff.mpr fun _ _ hij ↦ unpertTridiagMatrix_apply_of_not_tridiag hij

/-- Representation of `unpertTridiagMatrix (n + 1)` as a canonical `Matrix.tridiag`. -/
theorem unpertTridiagMatrix_eq_tridiag (n : ℕ) :
    ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      Matrix.tridiag (n + 1)
        (fun i : Fin (n + 1) ↦ if (i : ℕ) = 0 then 1 else 1 + 1 / ((i : ℝ) + 1) ^ 2)
        (fun k : Fin n ↦ 1 / ((k : ℝ) + 1))
        (fun k : Fin n ↦ 1 / ((k : ℝ) + 1)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.tridiag_apply_self]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp [unpertTridiagMatrix_apply_zero_zero]
    · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.cast_add, Nat.cast_one]
      rw [unpertTridiagMatrix_apply_succ_diag]
      ring
  · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · have hk_lt : (i : ℕ) < n := by omega
      let k : Fin n := ⟨(i : ℕ), hk_lt⟩
      have hi_eq : i = k.castSucc := rfl
      have hj_eq : j = k.succ := Fin.ext h1.symm
      rw [hi_eq, hj_eq, unpertTridiagMatrix_apply_superdiag]
      exact (Matrix.tridiag_superdiag
        (fun i : Fin (n + 1) ↦ if (i : ℕ) = 0 then (1 : ℝ) else 1 + 1 / ((i : ℝ) + 1) ^ 2)
        (fun k : Fin n ↦ 1 / ((k : ℝ) + 1)) (fun k : Fin n ↦ 1 / ((k : ℝ) + 1))
        ⟨(k : ℕ), by omega⟩).symm
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · have hk_lt : (j : ℕ) < n := by omega
        let k : Fin n := ⟨(j : ℕ), hk_lt⟩
        have hj_eq : j = k.castSucc := rfl
        have hi_eq : i = k.succ := Fin.ext h2.symm
        rw [hi_eq, hj_eq, unpertTridiagMatrix_apply_subdiag]
        exact (Matrix.tridiag_subdiag
          (fun i : Fin (n + 1) ↦ if (i : ℕ) = 0 then (1 : ℝ) else 1 + 1 / ((i : ℝ) + 1) ^ 2)
          (fun k : Fin n ↦ 1 / ((k : ℝ) + 1)) (fun k : Fin n ↦ 1 / ((k : ℝ) + 1))
          ⟨(k : ℕ), by omega⟩).symm
      · rw [Matrix.tridiag_apply_of_not_adj _ _ _ hij h1 h2]
        exact unpertTridiagMatrix_apply_of_not_tridiag (by omega)

/-! ### 3. Single-entry perturbation `A' = A + e₁ e₁ᵀ` and diagonal recurrence -/

private lemma matrix_single_zero_zero_posSemidef (n : ℕ) :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.single, and_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single 0]
    · simp only [true_and]
      rw [Finset.sum_eq_single 0]
      · simp [mul_self_nonneg]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact False.elim (h (Finset.mem_univ 0))
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact False.elim (h (Finset.mem_univ 0))

/-- The perturbed tridiagonal symmetric positive definite matrix `A' = A + e₁ e₁ᵀ` obtained by
adding `1` to the `(0, 0)` entry of `unpertTridiagMatrix (n + 1)`. -/
noncomputable def pertTridiagMatrix (n : ℕ) : TauCeti.PosDefMatrix (n + 1) :=
  ⟨(unpertTridiagMatrix (n + 1)).1 +
    ⟨Matrix.single 0 0 1, by
      ext i j
      simp [Matrix.single, and_comm]⟩,
    (unpertTridiagMatrix (n + 1)).2.add_posSemidef (matrix_single_zero_zero_posSemidef n)⟩

theorem pertTridiagMatrix_sub_unpert (n : ℕ) :
    ((pertTridiagMatrix n).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
      ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      Matrix.single 0 0 1 := by
  change (((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) +
      Matrix.single 0 0 1) -
      ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = _
  exact add_sub_cancel_left _ _

theorem pertTridiagMatrix_isTridiagonal (n : ℕ) :
    ((pertTridiagMatrix n).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  have h1 := unpertTridiagMatrix_apply_of_not_tridiag hij
  have h2 : Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℝ) i j = 0 := by
    have hne : ¬ ((0 : Fin (n + 1)) = i ∧ (0 : Fin (n + 1)) = j) := by
      rintro ⟨rfl, rfl⟩; simp at hij
    simp [Matrix.single, hne]
  change ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j +
      Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℝ) i j = 0
  rw [h1, h2, add_zero]

/-- The diagonal-square recurrence `d₀ = 2`,
`d_{k+1} = 1 + 1 / (k + 2)² - 1 / (dₖ (k + 1)²)` for the Cholesky factor of `A + e₁ e₁ᵀ`. -/
noncomputable def pertDiagSqSeq : ℕ → ℝ
  | 0 => 2
  | k + 1 =>
    1 + 1 / ((k : ℝ) + 2) ^ 2 - 1 / (pertDiagSqSeq k * ((k : ℝ) + 1) ^ 2)

@[simp]
theorem pertDiagSqSeq_zero : pertDiagSqSeq 0 = 2 := by simp [pertDiagSqSeq]

theorem pertDiagSqSeq_succ (k : ℕ) :
    pertDiagSqSeq (k + 1) =
      1 + 1 / ((k : ℝ) + 2) ^ 2 - 1 / (pertDiagSqSeq k * ((k : ℝ) + 1) ^ 2) := by
  simp [pertDiagSqSeq]

@[simp]
theorem pertDiagSqSeq_one : pertDiagSqSeq 1 = 3 / 4 := by
  rw [pertDiagSqSeq_succ 0]
  norm_num

/-- Sharp two-sided bounds `1 - 1 / (k + 1) ≤ dₖ ≤ 1 + 1 / (k + 1)²` for all `k ≥ 1`. -/
theorem pertDiagSqSeq_bounds : ∀ k : ℕ, 1 ≤ k →
    1 - 1 / ((k : ℝ) + 1) ≤ pertDiagSqSeq k ∧
      pertDiagSqSeq k ≤ 1 + 1 / ((k : ℝ) + 1) ^ 2
  | 0, hk => by omega
  | 1, _ => by
    rw [pertDiagSqSeq_one]
    norm_num
  | k + 2, _ => by
    have ih := pertDiagSqSeq_bounds (k + 1) (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk3_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hlow_prev : (k : ℝ) + 1 ≤ ((k : ℝ) + 2) * pertDiagSqSeq (k + 1) := by
      have h1 : 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ pertDiagSqSeq (k + 1) := ih.1
      push_cast at h1
      have h2 : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ pertDiagSqSeq (k + 1) := by
        convert h1 using 1; field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left h2 hk_pos.le
      rwa [mul_div_cancel₀ _ hk_pos.ne'] at h3
    have hd_prev_pos : 0 < pertDiagSqSeq (k + 1) := by
      have : 0 < ((k : ℝ) + 2) * pertDiagSqSeq (k + 1) := lt_of_lt_of_le hk1_pos hlow_prev
      exact pos_of_mul_pos_right this hk_pos.le
    have hdenom : (k : ℝ) + 3 ≤ pertDiagSqSeq (k + 1) * ((k : ℝ) + 2) ^ 2 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_nat
      · simp only [Nat.cast_zero, zero_add, pertDiagSqSeq_one]
        norm_num
      · have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nat
        have hsq : pertDiagSqSeq (k + 1) * ((k : ℝ) + 2) ^ 2 =
            (((k : ℝ) + 2) * pertDiagSqSeq (k + 1)) * ((k : ℝ) + 2) := by ring
        rw [hsq]
        nlinarith
    have hrec : pertDiagSqSeq (k + 2) =
        1 + 1 / ((k : ℝ) + 3) ^ 2 - 1 / (pertDiagSqSeq (k + 1) * ((k : ℝ) + 2) ^ 2) := by
      rw [pertDiagSqSeq_succ (k + 1)]
      push_cast
      ring
    rw [hrec]
    push_cast
    have hinv : 1 / (pertDiagSqSeq (k + 1) * ((k : ℝ) + 2) ^ 2) ≤ 1 / ((k : ℝ) + 3) :=
      one_div_le_one_div_of_le hk3_pos hdenom
    have hsq_nonneg : 0 ≤ 1 / ((k : ℝ) + 3) ^ 2 := by positivity
    have hinv_pos : 0 < 1 / (pertDiagSqSeq (k + 1) * ((k : ℝ) + 2) ^ 2) := by positivity
    have h21 : (k : ℝ) + 2 + 1 = (k : ℝ) + 3 := by ring
    rw [h21]
    exact ⟨by linarith, by linarith⟩

/-- Every term of `pertDiagSqSeq` is strictly positive. -/
theorem pertDiagSqSeq_pos (k : ℕ) : 0 < pertDiagSqSeq k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hb := (pertDiagSqSeq_bounds k hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1 : 1 / ((k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith

/-- The diagonal squares `dₖ` of the perturbed Cholesky factor converge to `1` as `k → ∞`. -/
theorem tendsto_pertDiagSqSeq : Tendsto pertDiagSqSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
    have hsq : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa [one_div_pow] using tendsto_const_nhds.add hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (pertDiagSqSeq_bounds k hk).1
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (pertDiagSqSeq_bounds k hk).2

/-! ### 4. Closed-form perturbed Cholesky factor and non-locality theorem -/

private noncomputable def pertRaw (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if (i : ℕ) = (j : ℕ) then Real.sqrt (pertDiagSqSeq (i : ℕ))
    else if (i : ℕ) = (j : ℕ) + 1 then
      1 / (((j : ℝ) + 1) * Real.sqrt (pertDiagSqSeq (j : ℕ)))
    else 0

private lemma pertRaw_isLowerTriangular (n : ℕ) : (pertRaw n).IsLowerTriangular := by
  intro i j hij
  have hlt : (i : ℕ) < (j : ℕ) := hij
  simp [pertRaw, show (i : ℕ) ≠ (j : ℕ) by omega, show (i : ℕ) ≠ (j : ℕ) + 1 by omega]

private lemma pertRaw_diag_pos (n : ℕ) (i : Fin (n + 1)) : 0 < pertRaw n i i := by
  simp only [pertRaw, Matrix.of_apply, ↓reduceIte]
  exact Real.sqrt_pos.mpr (pertDiagSqSeq_pos (i : ℕ))

/-- The explicit closed-form lower bidiagonal Cholesky factor `L'` of `pertTridiagMatrix n`. -/
noncomputable def pertBidiagFactor (n : ℕ) : TauCeti.PosDiagLowerTriangular (n + 1) :=
  ⟨pertRaw n, pertRaw_isLowerTriangular n, pertRaw_diag_pos n⟩

@[simp]
theorem pertBidiagFactor_apply_self {n : ℕ} (i : Fin (n + 1)) :
    (pertBidiagFactor n).1 i i = Real.sqrt (pertDiagSqSeq (i : ℕ)) := by
  simp [pertBidiagFactor, pertRaw]

@[simp]
theorem pertBidiagFactor_apply_subdiag {n : ℕ} (k : Fin n) :
    (pertBidiagFactor n).1 k.succ k.castSucc =
      1 / (((k : ℝ) + 1) * Real.sqrt (pertDiagSqSeq (k : ℕ))) := by
  simp [pertBidiagFactor, pertRaw]

theorem pertBidiagFactor_apply_of_ne {n : ℕ} {i j : Fin (n + 1)}
    (hij : (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1) :
    (pertBidiagFactor n).1 i j = 0 := by
  simp [pertBidiagFactor, pertRaw, hij.1, hij.2]

/-- `pertBidiagFactor n` is lower bidiagonal. -/
theorem pertBidiagFactor_isLowerBidiagonal (n : ℕ) :
    (pertBidiagFactor n).1.IsLowerBidiagonal :=
  fun _ _ hij ↦ pertBidiagFactor_apply_of_ne hij

private lemma pertBidiagFactor_mul_transpose_apply_eq_sum {n : ℕ} (i j : Fin (n + 1)) :
    ((pertBidiagFactor n).1 * (pertBidiagFactor n).1ᵀ) i j =
      ∑ k : Fin (n + 1), (pertBidiagFactor n).1 i k * (pertBidiagFactor n).1 j k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

private lemma matrix_single_zero_zero_apply_of_ne_zero {n : ℕ} {a b : Fin (n + 1)} (ha : a ≠ 0) :
    Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℝ) a b = 0 := by
  simp [Matrix.single, Ne.symm ha]

theorem pertBidiagFactor_mul_transpose (n : ℕ) :
    (pertBidiagFactor n).1 * (pertBidiagFactor n).1ᵀ =
      ((pertTridiagMatrix n).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  ext i j
  wlog hij : (j : ℕ) ≤ (i : ℕ) generalizing i j
  · rw [pertBidiagFactor_mul_transpose_apply_eq_sum]
    have hsymA : ((pertTridiagMatrix n).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).IsSymm :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (pertTridiagMatrix n).1.2
    have h1 : ((pertTridiagMatrix n).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j =
        ((pertTridiagMatrix n).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j i :=
      (hsymA.apply i j).symm
    have h2 : ∑ k : Fin (n + 1), (pertBidiagFactor n).1 i k * (pertBidiagFactor n).1 j k =
        ((pertBidiagFactor n).1 * (pertBidiagFactor n).1ᵀ) j i := by
      rw [pertBidiagFactor_mul_transpose_apply_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [h2, h1]
    exact this j i (by omega)
  rcases eq_or_lt_of_le hij with heq | hlt
  · have hij_eq : j = i := Fin.ext heq
    subst hij_eq
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · rw [pertBidiagFactor_mul_transpose_apply_eq_sum, Finset.sum_eq_single 0]
      · simp only [pertBidiagFactor_apply_self, Fin.val_zero, pertDiagSqSeq_zero]
        rw [Real.mul_self_sqrt (by norm_num)]
        change _ = ((unpertTridiagMatrix (n + 1)).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 +
          Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℝ) 0 0
        rw [unpertTridiagMatrix_apply_zero_zero]
        simp [Matrix.single]
        norm_num
      · intro k _ hk0
        have h0k : (pertBidiagFactor n).1 0 k = 0 :=
          pertBidiagFactor_apply_of_ne ⟨fun h ↦ hk0 (Fin.ext h.symm), by simp⟩
        rw [h0k, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ 0))
    · rw [pertBidiagFactor_mul_transpose_apply_eq_sum]
      have hab : k.castSucc ≠ k.succ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      rw [sum_univ_eq_add_of_ne _ hab]
      · simp only [pertBidiagFactor_apply_subdiag, pertBidiagFactor_apply_self]
        have hd_pos := pertDiagSqSeq_pos (k : ℕ)
        have hsq1 : Real.sqrt (pertDiagSqSeq (k : ℕ)) * Real.sqrt (pertDiagSqSeq (k : ℕ)) =
            pertDiagSqSeq (k : ℕ) := Real.mul_self_sqrt hd_pos.le
        have hsq2 : Real.sqrt (pertDiagSqSeq (k.succ : ℕ)) *
            Real.sqrt (pertDiagSqSeq (k.succ : ℕ)) =
            pertDiagSqSeq (k.succ : ℕ) := Real.mul_self_sqrt (pertDiagSqSeq_pos _).le
        have hprod1 : (1 / (((k : ℝ) + 1) * Real.sqrt (pertDiagSqSeq (k : ℕ)))) *
            (1 / (((k : ℝ) + 1) * Real.sqrt (pertDiagSqSeq (k : ℕ)))) =
            1 / (pertDiagSqSeq (k : ℕ) * ((k : ℝ) + 1) ^ 2) := by
          rw [one_div_mul_one_div]
          congr 1
          calc (((k : ℝ) + 1) * Real.sqrt (pertDiagSqSeq (k : ℕ))) *
                (((k : ℝ) + 1) * Real.sqrt (pertDiagSqSeq (k : ℕ)))
              = (Real.sqrt (pertDiagSqSeq (k : ℕ)) * Real.sqrt (pertDiagSqSeq (k : ℕ))) *
                  ((k : ℝ) + 1) ^ 2 := by ring
            _ = pertDiagSqSeq (k : ℕ) * ((k : ℝ) + 1) ^ 2 := by rw [hsq1]
        rw [hprod1, hsq2]
        simp only [Fin.val_succ, pertDiagSqSeq_succ]
        change _ = ((unpertTridiagMatrix (n + 1)).1 :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k.succ k.succ +
          Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℝ) k.succ k.succ
        rw [unpertTridiagMatrix_apply_succ_diag,
          matrix_single_zero_zero_apply_of_ne_zero (Fin.succ_ne_zero k), add_zero]
        ring
      · intro x hx1 hx2
        have hx1' : (x : ℕ) ≠ (k : ℕ) := fun h ↦ hx1 (Fin.ext h)
        have hx2' : (x : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hx2 (Fin.ext h)
        rw [pertBidiagFactor_apply_of_ne ⟨by simp; omega, by simp; omega⟩, zero_mul]
  · by_cases hi1 : (i : ℕ) = (j : ℕ) + 1
    · have hj_lt : (j : ℕ) < n := by omega
      let k : Fin n := ⟨(j : ℕ), hj_lt⟩
      have hi_eq : i = k.succ := Fin.ext hi1
      have hj_eq : j = k.castSucc := rfl
      rw [hi_eq, hj_eq, pertBidiagFactor_mul_transpose_apply_eq_sum,
        Finset.sum_eq_single k.castSucc]
      · simp only [pertBidiagFactor_apply_subdiag, pertBidiagFactor_apply_self, Fin.val_castSucc]
        have hsqrt_ne : Real.sqrt (pertDiagSqSeq (k : ℕ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (pertDiagSqSeq_pos (k : ℕ))).ne'
        have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
        change _ = ((unpertTridiagMatrix (n + 1)).1 :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k.succ k.castSucc +
          Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℝ) k.succ k.castSucc
        rw [unpertTridiagMatrix_apply_subdiag,
          matrix_single_zero_zero_apply_of_ne_zero (Fin.succ_ne_zero k), add_zero]
        field_simp
      · intro x _ hx
        rcases eq_or_ne x k.succ with rfl | hx2
        · have h0 : (pertBidiagFactor n).1 k.castSucc k.succ = 0 :=
            pertBidiagFactor_apply_of_ne
              ⟨by simp only [Fin.val_castSucc, Fin.val_succ]; omega,
               by simp only [Fin.val_castSucc, Fin.val_succ]; omega⟩
          rw [h0, mul_zero]
        · have hx' : (x : ℕ) ≠ (k : ℕ) := fun h ↦ hx (Fin.ext h)
          have hx2' : (x : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hx2 (Fin.ext h)
          rw [pertBidiagFactor_apply_of_ne ⟨by simp; omega, by simp; omega⟩, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ k.castSucc))
    · have hnot : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := Or.inr (by omega)
      have hA0 : ((pertTridiagMatrix n).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j = 0 :=
        Matrix.isTridiagonal_iff.mp (pertTridiagMatrix_isTridiagonal n) i j hnot
      rw [hA0, pertBidiagFactor_mul_transpose_apply_eq_sum]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : (i : ℕ) = (k : ℕ) ∨ (i : ℕ) = (k : ℕ) + 1
      · have hjk : (j : ℕ) ≠ (k : ℕ) ∧ (j : ℕ) ≠ (k : ℕ) + 1 := by omega
        rw [pertBidiagFactor_apply_of_ne hjk, mul_zero]
      · push Not at hik
        rw [pertBidiagFactor_apply_of_ne hik, zero_mul]

/-- The unique Cholesky factor of `pertTridiagMatrix n` is `pertBidiagFactor n`. -/
@[simp]
theorem cholesky_pertTridiagMatrix (n : ℕ) :
    TauCeti.cholesky (pertTridiagMatrix n) = pertBidiagFactor n :=
  (TauCeti.eq_cholesky_of_mul_transpose_self_eq (pertTridiagMatrix n) (pertBidiagFactor n)
    (pertBidiagFactor_mul_transpose n)).symm

/-- **Main Non-Locality Theorem (Section 2.1, `gnn_benchmark.tex:173–197`)**:
1. Every tridiagonal symmetric positive definite matrix has a lower bidiagonal Cholesky factor.
2. For every dimension `n + 1`, the unperturbed tridiagonal matrix `A = unpertTridiagMatrix (n + 1)`
   and single-entry perturbation `A' = pertTridiagMatrix n = A + e₁ e₁ᵀ` satisfy:
   - `A' - A = Matrix.single 0 0 1` has only a single nonzero entry;
   - the Cholesky difference `L' - L` is strictly nonzero at all `n + 1` diagonal entries
     and all `n` subdiagonal entries (all `2n + 1` entries of the bidiagonal support);
   - every diagonal difference `(L' - L)_{k, k}` for `k ≥ 3` exceeds `1 / 2`, and as `k → ∞`
     the diagonal difference converges to `1`. -/
theorem nonlocal_bidiagonal_cholesky_perturbation (n : ℕ) :
    (∀ (m : ℕ) (M : TauCeti.PosDefMatrix m),
      ((M.1 : Matrix (Fin m) (Fin m) ℝ)).IsTridiagonal →
      (TauCeti.cholesky M).1.IsLowerBidiagonal) ∧
    (let A := unpertTridiagMatrix (n + 1)
     let A' := pertTridiagMatrix n
     let L := TauCeti.cholesky A
     let L' := TauCeti.cholesky A'
     ((A'.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
       (A.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = Matrix.single 0 0 1) ∧
     (∀ k : Fin (n + 1), 0 < (L'.1 - L.1) k k) ∧
     (∀ k : Fin n, (L'.1 - L.1) k.succ k.castSucc < 0) ∧
     (∀ k : Fin (n + 1), 3 ≤ (k : ℕ) → (1 : ℝ) / 2 < (L'.1 - L.1) k k) ∧
     Tendsto (fun k : ℕ ↦ Real.sqrt (pertDiagSqSeq k) - 1 / ((k : ℝ) + 1)) atTop (𝓝 1)) := by
  refine ⟨fun _ M hM ↦ cholesky_isLowerBidiagonal_of_isTridiagonal M hM, ?_⟩
  dsimp only
  rw [cholesky_unpertTridiagMatrix, cholesky_pertTridiagMatrix]
  refine ⟨pertTridiagMatrix_sub_unpert n, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [Matrix.sub_apply, pertBidiagFactor_apply_self, unpertBidiagFactor_apply_self,
      sub_pos]
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
    · simp only [hk0, pertDiagSqSeq_zero, Nat.cast_zero, zero_add, div_one]
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with hk1 | hk2
      · rw [← hk1, pertDiagSqSeq_one]
        have hlt : (1 / 2 : ℝ) < Real.sqrt (3 / 4) :=
          (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        push_cast
        linarith
      · have hb : 1 - 1 / ((k : ℝ) + 1) ≤ pertDiagSqSeq (k : ℕ) :=
          (pertDiagSqSeq_bounds (k : ℕ) hkpos).1
        have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have h1 : (2 : ℝ) / 3 ≤ 1 - 1 / ((k : ℝ) + 1) := by
          have : 1 / ((k : ℝ) + 1) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hsq : (1 / 3 : ℝ) < Real.sqrt (2 / 3) :=
          (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        have hsqrt_le : Real.sqrt (2 / 3) ≤ Real.sqrt (pertDiagSqSeq (k : ℕ)) :=
          Real.sqrt_le_sqrt (le_trans h1 hb)
        linarith
  · intro k
    simp only [Matrix.sub_apply, pertBidiagFactor_apply_subdiag, unpertBidiagFactor_apply_subdiag,
      sub_neg]
    have hprod_gt : 1 < ((k : ℝ) + 1) * Real.sqrt (pertDiagSqSeq (k : ℕ)) := by
      rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
      · simp only [hk0, pertDiagSqSeq_zero, Nat.cast_zero, zero_add, one_mul]
        exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      · have hb : 1 - 1 / ((k : ℝ) + 1) ≤ pertDiagSqSeq (k : ℕ) :=
          (pertDiagSqSeq_bounds (k : ℕ) hkpos).1
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
        have h1 : (1 / 2 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 1) := by
          have : 1 / ((k : ℝ) + 1) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hsqrt : Real.sqrt (1 / 2) ≤ Real.sqrt (pertDiagSqSeq (k : ℕ)) :=
          Real.sqrt_le_sqrt (le_trans h1 hb)
        have h2 : (1 : ℝ) < 2 * Real.sqrt (1 / 2) := by
          have hlt : (1 / 2 : ℝ) < Real.sqrt (1 / 2) :=
            (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
          linarith
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        nlinarith [Real.sqrt_nonneg (1 / 2)]
    exact (div_lt_one (by positivity)).mpr hprod_gt
  · intro k hk3
    simp only [Matrix.sub_apply, pertBidiagFactor_apply_self, unpertBidiagFactor_apply_self]
    have hb : 1 - 1 / ((k : ℝ) + 1) ≤ pertDiagSqSeq (k : ℕ) :=
      (pertDiagSqSeq_bounds (k : ℕ) (by omega)).1
    have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have h1 : (3 / 4 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 1) := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hsq : (3 / 4 : ℝ) < Real.sqrt (3 / 4) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hsqrt_le : Real.sqrt (3 / 4) ≤ Real.sqrt (pertDiagSqSeq (k : ℕ)) :=
      Real.sqrt_le_sqrt (le_trans h1 hb)
    linarith
  · have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (pertDiagSqSeq k)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp tendsto_pertDiagSqSeq
    simpa [sub_zero] using hsqrt.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-! ### 5. Compiling Counterexamples for Source Discrepancies (`gnn_benchmark.tex:192, 194`) -/

/-- Counterexample (`n = 3`, 0-indexed `k = 1`, i.e., `(3, 2)` entry) showing that the printed
middle formula `L_{i, i-1} / L'_{i-1, i-1}` at `gnn_benchmark.tex:192` differs from the exact
Cholesky subdiagonal entry `L'_{3, 2} = (1 / 2) / L'_{2, 2} = 1 / √3`. -/
theorem errata_subdiag_update_counterexample :
    let L := (TauCeti.cholesky (unpertTridiagMatrix 3)).1
    let L' := (TauCeti.cholesky (pertTridiagMatrix 2)).1
    L' 2 1 ≠ L 2 1 / L' 1 1 ∧ L' 2 1 = (1 / 2) / L' 1 1 := by
  rw [cholesky_unpertTridiagMatrix, cholesky_pertTridiagMatrix]
  have hL : (unpertBidiagFactor 3).1 2 1 = 1 :=
    unpertBidiagFactor_apply_subdiag (n := 2) 1
  have hL'_11 : (pertBidiagFactor 2).1 1 1 = Real.sqrt (3 / 4) := by
    rw [pertBidiagFactor_apply_self]
    simp
  have hL'_21 : (pertBidiagFactor 2).1 2 1 = 1 / (2 * Real.sqrt (3 / 4)) := by
    have h := pertBidiagFactor_apply_subdiag (n := 2) 1
    rw [Fin.val_one, Nat.cast_one, pertDiagSqSeq_one] at h
    have heq : (pertBidiagFactor 2).1 2 1 =
        (pertBidiagFactor 2).1 (1 : Fin 2).succ (1 : Fin 2).castSucc := rfl
    rw [heq, h]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hL, hL'_21, hL'_11]
    intro h
    have heq : 1 / (2 * Real.sqrt (3 / 4)) = 2 * (1 / (2 * Real.sqrt (3 / 4))) := by
      calc 1 / (2 * Real.sqrt (3 / 4)) = 1 / Real.sqrt (3 / 4) := h
        _ = 2 * (1 / (2 * Real.sqrt (3 / 4))) := by field_simp
    have hpos : 0 < 1 / (2 * Real.sqrt (3 / 4)) := by positivity
    linarith
  · rw [hL'_21, hL'_11]
    field_simp

/-- Counterexample (`n = 2`, 0-indexed `i = 1`, i.e., `(2, 2)` entry) showing that the printed
diagonal formula `√(A'_{2, 2} - L_{2, 1}²)` with unprimed `L_{2, 1}` at `gnn_benchmark.tex:194`
gives `1 / 2`, whereas the actual perturbed Cholesky entry is `L'_{2, 2} = √(3 / 4)`. -/
theorem errata_diag_update_counterexample :
    let A' := ((pertTridiagMatrix 1).1 : Matrix (Fin 2) (Fin 2) ℝ)
    let L := (TauCeti.cholesky (unpertTridiagMatrix 2)).1
    let L' := (TauCeti.cholesky (pertTridiagMatrix 1)).1
    L' 1 1 ≠ Real.sqrt (A' 1 1 - L 1 0 ^ 2) ∧
      L' 1 1 = Real.sqrt (A' 1 1 - L' 1 0 ^ 2) := by
  rw [cholesky_unpertTridiagMatrix, cholesky_pertTridiagMatrix]
  have hA' : ((pertTridiagMatrix 1).1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 5 / 4 := by
    change ((unpertTridiagMatrix 2).1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 +
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) 1 1 = 5 / 4
    have hu : ((unpertTridiagMatrix 2).1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 + 1 / 4 := by
      have h := unpertTridiagMatrix_apply_succ_diag (n := 1) 0
      simpa using h.trans (by norm_num)
    have hs : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) 1 1 = 0 :=
      matrix_single_zero_zero_apply_of_ne_zero (Fin.succ_ne_zero (0 : Fin 1))
    rw [hu, hs]
    norm_num
  have hL : (unpertBidiagFactor 2).1 1 0 = 1 :=
    unpertBidiagFactor_apply_subdiag (n := 1) 0
  have hL'_11 : (pertBidiagFactor 1).1 1 1 = Real.sqrt (3 / 4) := by
    rw [pertBidiagFactor_apply_self]
    simp
  have hL'_10 : (pertBidiagFactor 1).1 1 0 = 1 / Real.sqrt 2 := by
    have := pertBidiagFactor_apply_subdiag (n := 1) 0
    simpa [pertDiagSqSeq_zero] using this
  have hsq1 : Real.sqrt (5 / 4 - 1 ^ 2) = 1 / 2 := by
    have : (5 / 4 - 1 ^ 2 : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hsq2 : (5 / 4 - (1 / Real.sqrt 2) ^ 2 : ℝ) = 3 / 4 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hA', hL, hL'_11, hsq1]
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [hA', hL'_11, hL'_10, hsq2]

end Papers.arxiv_2502_01397
