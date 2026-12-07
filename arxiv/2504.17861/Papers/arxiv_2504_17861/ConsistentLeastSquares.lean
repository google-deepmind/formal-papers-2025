module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Hamidreza Afshin, "Efficient iterative techniques for solving tensor problems
   with the T-product", arXiv:2504.17861v1, https://arxiv.org/abs/2504.17861. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_17861.TensorStructures
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Iterative Algorithms for Consistent and Least-Squares Tensor Equations

Sections 4, 5, and 6 of *Efficient iterative techniques for solving tensor problems with the
T-product* (`arXiv:2504.17861v1`), formalizing under standard Lean axioms:
- Normal-equation equivalence and the iterative solver for consistent general tensor equations
  `C ⋆ X = D`, together with residual recurrence, error-direction trace identity, orthogonality of
  residuals and search directions, finite-step exact convergence in at most `n₁ * l * n₃` steps,
  inconsistency detection via `R_k ≠ 0 ∧ Q_k = 0`, and minimal Frobenius norm characterization.
- Tensor least-squares minimization `min_X ‖C ⋆ X - D‖`, equivalence with the consistent normal
  equation `(Cᵀ ⋆ C) ⋆ X = Cᵀ ⋆ D`, the normal-equation iterative solver, finite-step convergence
  in at most `n₂ * l * n₃` steps, and minimal Frobenius norm least-squares solutions.
- Error and image-quality metrics (`residualNorm`, `relativeError`, `tensorMSE`, `tensorPSNR`) and
  multi-slice (`n₃ = 3`) benchmarks for consistent minimal-norm and inconsistent least-squares
  tensor problems.

## Main declarations

- **Section 4 (consistent systems)**: `consistent_tProd_iff_normal_eq`, `Algo2State`, `algo2Init`,
  `algo2Step`, `algo2Iter`, `algo2Iter_inner_R_succ`, `algo2Iter_firstSliceTrace_sub_Q`,
  `algo2Iter_orthog_of_R_ne_zero_and_Q_ne_zero`, `algo2Iter_orthog_of_consistent`,
  `algo2Iter_converges_consistent`, `inconsistent_iff_exists_R_ne_zero_and_Q_eq_zero`,
  `tProd_eq_iff_kronecker_bdiag_vec`, `algo2Iter_X_in_range_tTranspose`,
  `algo2Iter_minimal_frobenius_norm`, `algo2Iter_minimal_frobenius_norm_zero`.
- **Section 5 (inconsistent least-squares systems)**: `IsTLeastSquaresSol`,
  `normal_eq_of_isMin_residual_sq`, `isTLeastSquaresSol_iff_normal_eq`,
  `exists_isTLeastSquaresSol`, `algo3Init`, `algo3Step`, `algo3Iter`,
  `algo3Iter_eq_algo2Iter_normal`, `algo3Iter_solves_consistent`,
  `algo3Iter_converges_leastSquares`, `algo3Iter_minimal_frobenius_leastSquares`,
  `algo3Iter_minimal_frobenius_leastSquares_zero`.
- **Section 6 (metrics and multi-slice benchmarks)**: `residualNorm`, `relativeError`,
  `tensorMSE`, `tensorPSNR`, `benchmark_consistent_minNorm_2x3x3`,
  `benchmark_inconsistent_leastSquares_3x2x3`.

## Source correspondence

- `Revised-Final.tex`:
  - Section 4, normal equation & Algorithm 3 (lines 517–544):
    `consistent_tProd_iff_normal_eq`, `Algo2State`, `algo2Init`, `algo2Step`, `algo2Iter`.
  - Section 4, Lemma 4.1 (lines 545–561): `algo2Iter_inner_R_succ`.
  - Section 4, Lemma 4.2 (Eq. (4.1), lines 563–597):
    `algo2Iter_firstSliceTrace_sub_Q`, `algo2Iter_firstSliceTrace_sub_succ_Q_eq_zero`,
    `algo2Iter_R_eq_zero_of_Q_eq_zero`.
  - Section 4, Lemma 4.3 (Eq. (4.3), lines 600–643):
    `algo2Iter_orthog_of_R_ne_zero_and_Q_ne_zero`, `algo2Iter_orthog_of_consistent`.
  - Section 4, Theorem 4.4 (lines 645–651): `algo2Iter_converges_consistent`,
    `algo2Iter_converges_consistent_succ`.
  - Section 4, Corollary 4.5 (lines 652–657): `inconsistent_iff_exists_R_ne_zero_and_Q_eq_zero`.
  - Section 4, Theorem 4.6 (Eq. (4.5), lines 663–691):
    `tProd_eq_iff_kronecker_bdiag_vec`,
    `eq_tTranspose_tProd_iff_kronecker_bdiag_vec`, `algo2Iter_X_in_range_tTranspose`,
    `algo2Iter_minimal_frobenius_norm`, `algo2Iter_minimal_frobenius_norm_zero`.
  - Section 5, Lemma 5.1 (Eqs. (5.1)–(5.2), lines 695–729):
    `IsTLeastSquaresSol`, `normal_eq_of_isMin_residual_sq`, `IsTLeastSquaresSol.normal_eq`.
  - Section 5, Remark 5.2 (lines 730–732): `isTLeastSquaresSol_iff_normal_eq`,
    `exists_normal_eq_sol`, `exists_isTLeastSquaresSol`.
  - Section 5, Algorithm 4 (lines 735–758): `algo3Init`, `algo3Step`,
    `algo3Iter`, `algo3Iter_eq_algo2Iter_normal`.
  - Section 5, Remark 5.3 (lines 759–761): `isTLeastSquaresSol_of_tProd_eq`,
    `algo3Iter_solves_consistent`.
  - Section 5, Theorem 5.4 (lines 762–767): `algo3Iter_converges_leastSquares`,
    `algo3Iter_minimal_frobenius_leastSquares`, `algo3Iter_minimal_frobenius_leastSquares_zero`.
  - Section 6, error metrics & numerical benchmarks (lines 794–1003): `residualNorm`,
    `relativeError`, `tensorMSE`, `tensorPSNR`, `benchmark_consistent_minNorm_2x3x3`,
    `benchmark_inconsistent_leastSquares_3x2x3`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2504_17861

/-! ### Section 4: Consistent tensor equations and Algorithm 3 -/

/-- Under consistency (`∃ X₀, C ⋆ X₀ = D`), the tensor equation `C ⋆ X = D` is equivalent to the
normal equation `(Cᵀ ⋆ C) ⋆ X = Cᵀ ⋆ D`. -/
theorem consistent_tProd_iff_normal_eq {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃}
    (hcons : ∃ X₀ : Tensor3 ℝ n₂ l n₃, tProd C X₀ = D) (X : Tensor3 ℝ n₂ l n₃) :
    tProd C X = D ↔ tProd (tProd (tTranspose C) C) X = tProd (tTranspose C) D := by
  constructor
  · intro hX
    rw [← tProd_assoc, hX]
  · intro hnorm
    rcases hcons with ⟨X₀, rfl⟩
    have hdiff : tProd (tTranspose C) (tProd C (X - X₀)) = 0 := by
      rw [tProd_sub, tProd_sub, tProd_assoc, hnorm, sub_self]
    have hsq : ‖tProd C (X - X₀)‖ ^ 2 = 0 := by
      rw [tNorm_sq_eq_inner, inner_tProd_left, hdiff, inner_zero_right]
    have hzero : tProd C (X - X₀) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rwa [tProd_sub, sub_eq_zero] at hzero

/-- Iteration state `(X_k, R_k, P_k, Q_k)` for the consistent tensor equation solver. -/
@[ext]
structure Algo2State (n₁ n₂ l n₃ : ℕ) where
  /-- Current iterate `X_k ∈ ℝ^{n₂ × l × n₃}`. -/
  X : Tensor3 ℝ n₂ l n₃
  /-- Current residual `R_k ∈ ℝ^{n₁ × l × n₃}`. -/
  R : Tensor3 ℝ n₁ l n₃
  /-- Transpose-projected residual `P_k ∈ ℝ^{n₂ × l × n₃}`. -/
  P : Tensor3 ℝ n₂ l n₃
  /-- Orthogonalized search direction `Q_k ∈ ℝ^{n₂ × l × n₃}`. -/
  Q : Tensor3 ℝ n₂ l n₃

/-- Initial state `(X₁, R₁, P₁, Q₁)` with `R₁ = D - C ⋆ X₁` and `Q₁ = P₁ = Cᵀ ⋆ R₁`. -/
noncomputable def algo2Init {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) : Algo2State n₁ n₂ l n₃ :=
  let R₁ := D - tProd C X₁
  let P₁ := tProd (tTranspose C) R₁
  ⟨X₁, R₁, P₁, P₁⟩

/-- Unfolding equation for `algo2Init`. -/
theorem algo2Init_def {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    algo2Init C D X₁ =
      ⟨X₁, D - tProd C X₁, tProd (tTranspose C) (D - tProd C X₁),
        tProd (tTranspose C) (D - tProd C X₁)⟩ := by rfl

/-- Initial iterate field `X` of `algo2Init`. -/
@[simp, grind =] theorem algo2Init_X {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo2Init C D X₁).X = X₁ := by rfl

/-- Initial residual field `R` of `algo2Init`. -/
@[simp, grind =] theorem algo2Init_R {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo2Init C D X₁).R = D - tProd C X₁ := by rfl

/-- Initial projected residual field `P` of `algo2Init`. -/
@[simp, grind =] theorem algo2Init_P {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo2Init C D X₁).P = tProd (tTranspose C) (D - tProd C X₁) := by rfl

/-- Initial search direction field `Q` of `algo2Init`. -/
@[simp, grind =] theorem algo2Init_Q {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo2Init C D X₁).Q = tProd (tTranspose C) (D - tProd C X₁) := by rfl

/-- Single exact-arithmetic step of the consistent tensor equation solver, halting when
`R_k = 0 ∨ Q_k = 0`. -/
noncomputable def algo2Step {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (st : Algo2State n₁ n₂ l n₃) : Algo2State n₁ n₂ l n₃ := by
  classical
  exact if st.R = 0 ∨ st.Q = 0 then st else
    let X' := st.X + (‖st.R‖ ^ 2 / ‖st.Q‖ ^ 2) • st.Q
    let R' := D - tProd C X'
    let P' := tProd (tTranspose C) R'
    let Q' := P' - (firstSliceTrace (tProd (tTranspose P') st.Q) / ‖st.Q‖ ^ 2) • st.Q
    ⟨X', R', P', Q'⟩

/-- Unfolding equation for `algo2Step`. -/
theorem algo2Step_def {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (st : Algo2State n₁ n₂ l n₃) :
    algo2Step C D st =
      @ite _ (st.R = 0 ∨ st.Q = 0) (Classical.propDecidable _) st
        (let X' := st.X + (‖st.R‖ ^ 2 / ‖st.Q‖ ^ 2) • st.Q
         let R' := D - tProd C X'
         let P' := tProd (tTranspose C) R'
         let Q' := P' - (firstSliceTrace (tProd (tTranspose P') st.Q) / ‖st.Q‖ ^ 2) • st.Q
         ⟨X', R', P', Q'⟩) := by
  classical
  simp only [algo2Step]

/-- `algo2Step` is stationary once `st.R = 0 ∨ st.Q = 0`. -/
theorem algo2Step_of_stop {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) {st : Algo2State n₁ n₂ l n₃} (hstop : st.R = 0 ∨ st.Q = 0) :
    algo2Step C D st = st := by
  rw [algo2Step_def]
  split_ifs
  rfl

/-- Active update of `algo2Step` when `st.R ≠ 0` and `st.Q ≠ 0`. -/
theorem algo2Step_of_ne_zero {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) {st : Algo2State n₁ n₂ l n₃} (hR : st.R ≠ 0) (hQ : st.Q ≠ 0) :
    algo2Step C D st =
      let X' := st.X + (‖st.R‖ ^ 2 / ‖st.Q‖ ^ 2) • st.Q
      let R' := D - tProd C X'
      let P' := tProd (tTranspose C) R'
      let Q' := P' - (firstSliceTrace (tProd (tTranspose P') st.Q) / ‖st.Q‖ ^ 2) • st.Q
      ⟨X', R', P', Q'⟩ := by
  have hnot : ¬ (st.R = 0 ∨ st.Q = 0) := by rintro (h | h) <;> [exact hR h; exact hQ h]
  rw [algo2Step_def]
  split_ifs
  rfl

/-- Unconditional iterate update `(algo2Step C D st).X = st.X + (‖st.R‖² / ‖st.Q‖²) • st.Q`,
holding both before and after termination. -/
theorem algo2Step_X {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (st : Algo2State n₁ n₂ l n₃) :
    (algo2Step C D st).X = st.X + (‖st.R‖ ^ 2 / ‖st.Q‖ ^ 2) • st.Q := by
  rw [algo2Step_def]
  split_ifs with hstop
  · rcases hstop with hR | hQ
    · simp [hR]
    · simp [hQ]
  · rfl

/-- Iteration sequence `k ↦ (X_{k+1}, R_{k+1}, P_{k+1}, Q_{k+1})` (0-based index `k` corresponds
to 1-based step `k + 1`) generated from initial tensor `X₁`. -/
noncomputable def algo2Iter {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) : ℕ → Algo2State n₁ n₂ l n₃
  | 0 => algo2Init C D X₁
  | k + 1 => algo2Step C D (algo2Iter C D X₁ k)

/-- Evaluation of `algo2Iter` at `0`. -/
@[simp, grind =] theorem algo2Iter_zero {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    algo2Iter C D X₁ 0 = algo2Init C D X₁ := by rfl

/-- Step recurrence of `algo2Iter` at `k + 1`. -/
@[simp, grind =] theorem algo2Iter_succ {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    algo2Iter C D X₁ (k + 1) = algo2Step C D (algo2Iter C D X₁ k) := by rfl

/-- Unconditional recurrence for the primal tensor iterate `(algo2Iter C D X₁ (k + 1)).X`. -/
theorem algo2Iter_succ_X {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    (algo2Iter C D X₁ (k + 1)).X =
      (algo2Iter C D X₁ k).X +
        (‖(algo2Iter C D X₁ k).R‖ ^ 2 / ‖(algo2Iter C D X₁ k).Q‖ ^ 2) •
          (algo2Iter C D X₁ k).Q :=
  algo2Step_X C D (algo2Iter C D X₁ k)

/-- Exact residual invariant `R_k = D - C ⋆ X_k` for every iterate of `algo2Iter`. -/
theorem algo2Iter_R_eq {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    (algo2Iter C D X₁ k).R = D - tProd C (algo2Iter C D X₁ k).X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [algo2Iter_succ, algo2Step_def]
    split_ifs with hstop
    · exact ih
    · rfl

/-- Exact projected-residual invariant `P_k = Cᵀ ⋆ R_k` for every iterate of `algo2Iter`. -/
theorem algo2Iter_P_eq {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    (algo2Iter C D X₁ k).P = tProd (tTranspose C) (algo2Iter C D X₁ k).R := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [algo2Iter_succ, algo2Step_def]
    split_ifs with hstop
    · exact ih
    · rfl

/-- Unconditional residual step recurrence `R_{k+1} = R_k - (‖R_k‖² / ‖Q_k‖²) • (C ⋆ Q_k)`. -/
theorem algo2Iter_succ_R {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    (algo2Iter C D X₁ (k + 1)).R =
      (algo2Iter C D X₁ k).R -
        (‖(algo2Iter C D X₁ k).R‖ ^ 2 / ‖(algo2Iter C D X₁ k).Q‖ ^ 2) •
          tProd C (algo2Iter C D X₁ k).Q := by
  rw [algo2Iter_R_eq C D X₁ (k + 1), algo2Iter_succ_X, tProd_add, tProd_smul,
    sub_add_eq_sub_sub, ← algo2Iter_R_eq C D X₁ k]

/-- Stationarity of `algo2Iter` at all subsequent indices `m ≥ k` once `R_k = 0 ∨ Q_k = 0`. -/
theorem algo2Iter_eq_of_stop {n₁ n₂ l n₃ : ℕ} {C : Tensor3 ℝ n₁ n₂ n₃}
    {D : Tensor3 ℝ n₁ l n₃} {X₁ : Tensor3 ℝ n₂ l n₃} {k m : ℕ}
    (hstop : (algo2Iter C D X₁ k).R = 0 ∨ (algo2Iter C D X₁ k).Q = 0) (hkm : k ≤ m) :
    algo2Iter C D X₁ m = algo2Iter C D X₁ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, algo2Iter_succ, ih, algo2Step_of_stop C D hstop]

private lemma algo2Iter_succ_Q_of_ne_zero {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) {k : ℕ}
    (hR : (algo2Iter C D X₁ k).R ≠ 0) (hQ : (algo2Iter C D X₁ k).Q ≠ 0) :
    (algo2Iter C D X₁ (k + 1)).Q =
      (algo2Iter C D X₁ (k + 1)).P -
        (⟪(algo2Iter C D X₁ (k + 1)).P, (algo2Iter C D X₁ k).Q⟫_ℝ /
            ‖(algo2Iter C D X₁ k).Q‖ ^ 2) •
          (algo2Iter C D X₁ k).Q := by
  have hstep := algo2Step_of_ne_zero C D hR hQ
  have hQ' :
      (algo2Iter C D X₁ (k + 1)).Q =
        (algo2Iter C D X₁ (k + 1)).P -
          (firstSliceTrace
              (tProd (tTranspose (algo2Iter C D X₁ (k + 1)).P) (algo2Iter C D X₁ k).Q) /
            ‖(algo2Iter C D X₁ k).Q‖ ^ 2) • (algo2Iter C D X₁ k).Q := by
    rw [algo2Iter_succ, hstep]
  rw [hQ', ← inner_eq_firstSliceTrace, real_inner_comm]

/-! ### Section 4 (cont.): Lemmas 4.1–4.3, Theorems 4.4 & 4.6, and Corollary 4.5 -/

/-- Recurrence for the scalar inner product of residuals:
`⟪R_j, R_{i+1}⟫ = ⟪R_j, R_i⟫ - (‖R_i‖² / ‖Q_i‖²) * ⟪P_j, Q_i⟫` for any initial tensor `X₁`. -/
theorem algo2Iter_inner_R_succ {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) (i j : ℕ) :
    ⟪(algo2Iter C D X₁ j).R, (algo2Iter C D X₁ (i + 1)).R⟫_ℝ =
      ⟪(algo2Iter C D X₁ j).R, (algo2Iter C D X₁ i).R⟫_ℝ -
        (‖(algo2Iter C D X₁ i).R‖ ^ 2 / ‖(algo2Iter C D X₁ i).Q‖ ^ 2) *
          ⟪(algo2Iter C D X₁ j).P, (algo2Iter C D X₁ i).Q⟫_ℝ := by
  rw [algo2Iter_succ_R, inner_sub_right, real_inner_smul_right, inner_tProd_right,
    ← algo2Iter_P_eq]

private lemma inner_sub_sol_P_eq_norm_R_sq {n₁ n₂ l n₃ : ℕ} {C : Tensor3 ℝ n₁ n₂ n₃}
    {D : Tensor3 ℝ n₁ l n₃} {X_star : Tensor3 ℝ n₂ l n₃} (hX : tProd C X_star = D)
    (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    ⟪X_star - (algo2Iter C D X₁ k).X, (algo2Iter C D X₁ k).P⟫_ℝ =
      ‖(algo2Iter C D X₁ k).R‖ ^ 2 := by
  rw [algo2Iter_P_eq, ← inner_tProd_left, tProd_sub, hX, ← algo2Iter_R_eq, ← tNorm_sq_eq_inner]

/-- Inner-product form of the error-direction identity: if `C ⋆ X_star = D`, then
`⟪X_star - X_k, Q_k⟫ = ‖R_k‖²` for all `k`. -/
theorem algo2Iter_inner_sub_Q {n₁ n₂ l n₃ : ℕ} {C : Tensor3 ℝ n₁ n₂ n₃}
    {D : Tensor3 ℝ n₁ l n₃} {X_star : Tensor3 ℝ n₂ l n₃} (hX : tProd C X_star = D)
    (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    ⟪X_star - (algo2Iter C D X₁ k).X, (algo2Iter C D X₁ k).Q⟫_ℝ =
      ‖(algo2Iter C D X₁ k).R‖ ^ 2 := by
  induction k with
  | zero => exact inner_sub_sol_P_eq_norm_R_sq hX X₁ 0
  | succ n ih =>
    by_cases hstop : (algo2Iter C D X₁ n).R = 0 ∨ (algo2Iter C D X₁ n).Q = 0
    · rw [algo2Iter_succ, algo2Step_of_stop C D hstop]
      exact ih
    · push Not at hstop
      rcases hstop with ⟨hRn, hQn⟩
      have hQn_sq_ne : ‖(algo2Iter C D X₁ n).Q‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hQn)
      have hm13 : ⟪X_star - (algo2Iter C D X₁ (n + 1)).X, (algo2Iter C D X₁ n).Q⟫_ℝ = 0 := by
        rw [algo2Iter_succ_X, sub_add_eq_sub_sub, inner_sub_left, real_inner_smul_left, ih,
          ← tNorm_sq_eq_inner, div_mul_cancel₀ _ hQn_sq_ne, sub_self]
      rw [algo2Iter_succ_Q_of_ne_zero C D X₁ hRn hQn, inner_sub_right, real_inner_smul_right,
        hm13, mul_zero, sub_zero]
      exact inner_sub_sol_P_eq_norm_R_sq hX X₁ (n + 1)

/-- First-slice trace identity `Tr(((X_star - X_k) ⋆ Q_kᵀ)^{(1)}) = ‖R_k‖²` for any exact
solution `C ⋆ X_star = D` and any initial tensor `X₁`. -/
theorem algo2Iter_firstSliceTrace_sub_Q {n₁ n₂ l n₃ : ℕ} {C : Tensor3 ℝ n₁ n₂ n₃}
    {D : Tensor3 ℝ n₁ l n₃} {X_star : Tensor3 ℝ n₂ l n₃} (hX : tProd C X_star = D)
    (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    firstSliceTrace (tProd (X_star - (algo2Iter C D X₁ k).X)
        (tTranspose (algo2Iter C D X₁ k).Q)) =
      ‖(algo2Iter C D X₁ k).R‖ ^ 2 := by
  rw [firstSliceTrace_tProd_comm, ← inner_eq_firstSliceTrace]
  exact algo2Iter_inner_sub_Q hX X₁ k

/-- Frontal-slice-`0` trace form `((X_star - X_k) ⋆ Q_kᵀ)^{(1)}.trace = ‖R_k‖²` for `n₃ ≠ 0`
when `C ⋆ X_star = D`. -/
theorem algo2Iter_frontalSlice_zero_trace_sub_Q {n₁ n₂ l n₃ : ℕ} [NeZero n₃]
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X_star : Tensor3 ℝ n₂ l n₃}
    (hX : tProd C X_star = D) (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    (frontalSlice (tProd (X_star - (algo2Iter C D X₁ k).X)
        (tTranspose (algo2Iter C D X₁ k).Q)) 0).trace =
      ‖(algo2Iter C D X₁ k).R‖ ^ 2 := by
  rw [← firstSliceTrace_eq_trace_zero]
  exact algo2Iter_firstSliceTrace_sub_Q hX X₁ k

/-- Step orthogonality relation `Tr(((X_star - X_{n+1}) ⋆ Q_nᵀ)^{(1)}) = 0` when `C ⋆ X_star = D`
and `Q_n ≠ 0`. -/
theorem algo2Iter_firstSliceTrace_sub_succ_Q_eq_zero {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X_star : Tensor3 ℝ n₂ l n₃}
    (hX : tProd C X_star = D) (X₁ : Tensor3 ℝ n₂ l n₃) {n : ℕ}
    (hQn : (algo2Iter C D X₁ n).Q ≠ 0) :
    firstSliceTrace (tProd (X_star - (algo2Iter C D X₁ (n + 1)).X)
        (tTranspose (algo2Iter C D X₁ n).Q)) = 0 := by
  have hQn_sq_ne : ‖(algo2Iter C D X₁ n).Q‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hQn)
  rw [firstSliceTrace_tProd_comm, ← inner_eq_firstSliceTrace, algo2Iter_succ_X,
    sub_add_eq_sub_sub, inner_sub_left, real_inner_smul_left, algo2Iter_inner_sub_Q hX X₁ n,
    ← tNorm_sq_eq_inner, div_mul_cancel₀ _ hQn_sq_ne, sub_self]

/-- For a consistent system (`C ⋆ X_star = D`), vanishing of `Q_k` implies vanishing of `R_k`. -/
theorem algo2Iter_R_eq_zero_of_Q_eq_zero {n₁ n₂ l n₃ : ℕ} {C : Tensor3 ℝ n₁ n₂ n₃}
    {D : Tensor3 ℝ n₁ l n₃} {X_star : Tensor3 ℝ n₂ l n₃} (hX : tProd C X_star = D)
    {X₁ : Tensor3 ℝ n₂ l n₃} {k : ℕ} (hQ : (algo2Iter C D X₁ k).Q = 0) :
    (algo2Iter C D X₁ k).R = 0 := by
  have h := algo2Iter_inner_sub_Q hX X₁ k
  rw [hQ, inner_zero_right] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)

/-- Mutual orthogonality of `{R_0, ..., R_{k-1}}` and `{Q_0, ..., Q_{k-1}}` along any active
prefix before termination (`R_m ≠ 0 ∧ Q_m ≠ 0` for all `m` with `m + 1 < k`), without assuming
consistency of `C ⋆ X = D`. -/
theorem algo2Iter_orthog_of_R_ne_zero_and_Q_ne_zero {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X₁ : Tensor3 ℝ n₂ l n₃} {k : ℕ}
    (hRQ : ∀ m, m + 1 < k → (algo2Iter C D X₁ m).R ≠ 0 ∧ (algo2Iter C D X₁ m).Q ≠ 0) :
    ∀ i < k, ∀ j < k, i ≠ j →
      ⟪(algo2Iter C D X₁ j).R, (algo2Iter C D X₁ i).R⟫_ℝ = 0 ∧
        ⟪(algo2Iter C D X₁ j).Q, (algo2Iter C D X₁ i).Q⟫_ℝ = 0 := by
  induction k with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    have hprev : ∀ i < n, ∀ j < n, i ≠ j →
        ⟪(algo2Iter C D X₁ j).R, (algo2Iter C D X₁ i).R⟫_ℝ = 0 ∧
          ⟪(algo2Iter C D X₁ j).Q, (algo2Iter C D X₁ i).Q⟫_ℝ = 0 :=
      ih fun m hm ↦ hRQ m (Nat.lt_succ_of_lt hm)
    rcases n with _ | p
    · intro i hi j hj hij
      omega
    · have hp : (algo2Iter C D X₁ p).R ≠ 0 ∧ (algo2Iter C D X₁ p).Q ≠ 0 :=
        hRQ p (Nat.lt_succ_self (p + 1))
      have hQp_sq_ne : ‖(algo2Iter C D X₁ p).Q‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hp.2)
      have hR_step : ∀ j ≤ p,
          ⟪(algo2Iter C D X₁ j).R, (algo2Iter C D X₁ (p + 1)).R⟫_ℝ = 0 := by
        intro j hjp
        rw [algo2Iter_inner_R_succ]
        have hPj_Qp :
            ⟪(algo2Iter C D X₁ j).P, (algo2Iter C D X₁ p).Q⟫_ℝ =
              ⟪(algo2Iter C D X₁ j).Q, (algo2Iter C D X₁ p).Q⟫_ℝ := by
          rcases j with _ | m
          · rfl
          · have hm : (algo2Iter C D X₁ m).R ≠ 0 ∧ (algo2Iter C D X₁ m).Q ≠ 0 :=
              hRQ m (by omega)
            have hQm1 := algo2Iter_succ_Q_of_ne_zero C D X₁ hm.1 hm.2
            have hPm1 : (algo2Iter C D X₁ (m + 1)).P =
                (algo2Iter C D X₁ (m + 1)).Q +
                  (⟪(algo2Iter C D X₁ (m + 1)).P, (algo2Iter C D X₁ m).Q⟫_ℝ /
                      ‖(algo2Iter C D X₁ m).Q‖ ^ 2) •
                    (algo2Iter C D X₁ m).Q := by
              rw [hQm1, sub_add_cancel]
            have hQm_Qp : ⟪(algo2Iter C D X₁ m).Q, (algo2Iter C D X₁ p).Q⟫_ℝ = 0 :=
              (hprev p (Nat.lt_succ_self p) m (by omega) (by omega)).2
            rw [hPm1, inner_add_left, real_inner_smul_left, hQm_Qp, mul_zero, add_zero]
        rw [hPj_Qp]
        rcases Nat.eq_or_lt_of_le hjp with rfl | hjlt
        · rw [← tNorm_sq_eq_inner, ← tNorm_sq_eq_inner, div_mul_cancel₀ _ hQp_sq_ne, sub_self]
        · rw [(hprev p (Nat.lt_succ_self p) j (by omega) (by omega)).1,
            (hprev p (Nat.lt_succ_self p) j (by omega) (by omega)).2, mul_zero, sub_zero]
      have hQ_step : ∀ j ≤ p,
          ⟪(algo2Iter C D X₁ j).Q, (algo2Iter C D X₁ (p + 1)).Q⟫_ℝ = 0 := by
        intro j hjp
        rw [algo2Iter_succ_Q_of_ne_zero C D X₁ hp.1 hp.2, inner_sub_right, real_inner_smul_right]
        rcases Nat.eq_or_lt_of_le hjp with rfl | hjlt
        · rw [← tNorm_sq_eq_inner, div_mul_cancel₀ _ hQp_sq_ne, real_inner_comm, sub_self]
        · rw [(hprev p (Nat.lt_succ_self p) j (by omega) (by omega)).2, mul_zero, sub_zero,
            real_inner_comm]
          have hrec := algo2Iter_inner_R_succ C D X₁ j (p + 1)
          have hRj_R : ⟪(algo2Iter C D X₁ (p + 1)).R, (algo2Iter C D X₁ j).R⟫_ℝ = 0 := by
            rw [real_inner_comm]; exact hR_step j hjp
          have hRj1_R : ⟪(algo2Iter C D X₁ (p + 1)).R, (algo2Iter C D X₁ (j + 1)).R⟫_ℝ = 0 := by
            rw [real_inner_comm]; exact hR_step (j + 1) hjlt
          rw [hRj1_R, hRj_R, zero_sub] at hrec
          have hmul0 :
              ‖(algo2Iter C D X₁ j).R‖ ^ 2 / ‖(algo2Iter C D X₁ j).Q‖ ^ 2 *
                  ⟪(algo2Iter C D X₁ (p + 1)).P, (algo2Iter C D X₁ j).Q⟫_ℝ = 0 :=
            neg_eq_zero.mp hrec.symm
          have hj_ne : (algo2Iter C D X₁ j).R ≠ 0 ∧ (algo2Iter C D X₁ j).Q ≠ 0 :=
            hRQ j (by omega)
          have hcoef_ne :
              ‖(algo2Iter C D X₁ j).R‖ ^ 2 / ‖(algo2Iter C D X₁ j).Q‖ ^ 2 ≠ 0 :=
            div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj_ne.1))
              (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj_ne.2))
          exact (mul_eq_zero.mp hmul0).resolve_left hcoef_ne
      intro i hi j hj hij
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hilt
      · have hjle : j ≤ p := by omega
        exact ⟨hR_step j hjle, hQ_step j hjle⟩
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hjlt
        · have hile : i ≤ p := by omega
          exact ⟨by rw [real_inner_comm]; exact hR_step i hile,
            by rw [real_inner_comm]; exact hQ_step i hile⟩
        · exact hprev i hilt j hjlt hij

/-- Mutual orthogonality of `{R_0, ..., R_{k-1}}` and `{Q_0, ..., Q_{k-1}}` when `R_i ≠ 0` and
`Q_i ≠ 0` for all `i < k`. -/
theorem algo2Iter_orthog_of_R_ne_zero_and_Q_ne_zero' {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X₁ : Tensor3 ℝ n₂ l n₃} {k : ℕ}
    (hRQ : ∀ i < k, (algo2Iter C D X₁ i).R ≠ 0 ∧ (algo2Iter C D X₁ i).Q ≠ 0) :
    ∀ i < k, ∀ j < k, i ≠ j →
      ⟪(algo2Iter C D X₁ j).R, (algo2Iter C D X₁ i).R⟫_ℝ = 0 ∧
        ⟪(algo2Iter C D X₁ j).Q, (algo2Iter C D X₁ i).Q⟫_ℝ = 0 :=
  algo2Iter_orthog_of_R_ne_zero_and_Q_ne_zero fun m hm ↦ hRQ m (Nat.lt_of_succ_lt hm)

/-- Under consistency (`∃ X, C ⋆ X = D`), `R_i ≠ 0` for `i < k` suffices for pairwise
orthogonality of `{R_0, ..., R_{k-1}}` and `{Q_0, ..., Q_{k-1}}`. -/
theorem algo2Iter_orthog_of_consistent {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X₁ : Tensor3 ℝ n₂ l n₃} {k : ℕ}
    (hcons : ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D)
    (hR : ∀ i < k, (algo2Iter C D X₁ i).R ≠ 0) :
    ∀ i < k, ∀ j < k, i ≠ j →
      ⟪(algo2Iter C D X₁ j).R, (algo2Iter C D X₁ i).R⟫_ℝ = 0 ∧
        ⟪(algo2Iter C D X₁ j).Q, (algo2Iter C D X₁ i).Q⟫_ℝ = 0 := by
  rcases hcons with ⟨X_star, hX⟩
  refine algo2Iter_orthog_of_R_ne_zero_and_Q_ne_zero fun m hm ↦ ?_
  have hRm : (algo2Iter C D X₁ m).R ≠ 0 := hR m (Nat.lt_of_succ_lt hm)
  exact ⟨hRm, fun hQm ↦ hRm (algo2Iter_R_eq_zero_of_Q_eq_zero hX hQm)⟩

/-- For any consistent tensor equation `C ⋆ X = D` and initial guess `X₁`, the residual at index
`n₁ * l * n₃` (at most `n₁ * l * n₃` iteration updates) vanishes. -/
theorem algo2Iter_R_eq_zero_consistent {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃}
    (hcons : ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo2Iter C D X₁ (n₁ * l * n₃)).R = 0 := by
  let N := n₁ * l * n₃
  by_contra hRN
  have hR_all : ∀ i < N + 1, (algo2Iter C D X₁ i).R ≠ 0 := by
    intro i hi hRi
    have hstat := algo2Iter_eq_of_stop (Or.inl hRi) (Nat.le_of_lt_succ hi)
    exact hRN (by rw [hstat, hRi])
  have horth := algo2Iter_orthog_of_consistent hcons hR_all
  have hfin : IsFiniteOrthogonalTensorSeq (fun i : Fin (N + 1) ↦ (algo2Iter C D X₁ i).R) :=
    isFiniteOrthogonalTensorSeq_iff.mpr
      ⟨fun i ↦ hR_all i i.isLt,
        fun j i hji ↦ (horth i i.isLt j j.isLt (Fin.val_ne_of_ne hji).symm).1⟩
  have hle := card_le_of_isFiniteOrthogonalTensorSeq _ hfin
  omega

/-- Exact convergence in at most `n₁ * l * n₃` iteration updates (0-based iterate `n₁ * l * n₃`,
corresponding to 1-based `X_{n₁ l n₃ + 1}`) for any consistent system `C ⋆ X = D` and any initial
tensor `X₁`. -/
theorem algo2Iter_converges_consistent {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃}
    (hcons : ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D) (X₁ : Tensor3 ℝ n₂ l n₃) :
    tProd C (algo2Iter C D X₁ (n₁ * l * n₃)).X = D := by
  have hR := algo2Iter_R_eq_zero_consistent hcons X₁
  rw [algo2Iter_R_eq] at hR
  exact (sub_eq_zero.mp hR).symm

/-- Exact solution property at every index `k ≥ n₁ * l * n₃` (including `n₁ * l * n₃ + 1`) for any
consistent system `C ⋆ X = D`. -/
theorem algo2Iter_converges_consistent_of_le {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃}
    (hcons : ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D) (X₁ : Tensor3 ℝ n₂ l n₃)
    {k : ℕ} (hk : n₁ * l * n₃ ≤ k) :
    tProd C (algo2Iter C D X₁ k).X = D := by
  have hstop : (algo2Iter C D X₁ (n₁ * l * n₃)).R = 0 :=
    algo2Iter_R_eq_zero_consistent hcons X₁
  rw [algo2Iter_eq_of_stop (Or.inl hstop) hk]
  exact algo2Iter_converges_consistent hcons X₁

/-- Exact solution property after `n₁ * l * n₃ + 1` updates for any consistent system
`C ⋆ X = D`. -/
theorem algo2Iter_converges_consistent_succ {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃}
    (hcons : ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D) (X₁ : Tensor3 ℝ n₂ l n₃) :
    tProd C (algo2Iter C D X₁ (n₁ * l * n₃ + 1)).X = D :=
  algo2Iter_converges_consistent_of_le hcons X₁ (Nat.le_succ _)

/-- Necessary and sufficient condition for inconsistency: `C ⋆ X = D` has no solution if and only
if there exists an iteration index `k` with `R_k ≠ 0` and `Q_k = 0`. -/
theorem inconsistent_iff_exists_R_ne_zero_and_Q_eq_zero {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (¬ ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D) ↔
      ∃ k : ℕ, (algo2Iter C D X₁ k).R ≠ 0 ∧ (algo2Iter C D X₁ k).Q = 0 := by
  constructor
  · intro hinc
    have hR_ne : ∀ k : ℕ, (algo2Iter C D X₁ k).R ≠ 0 := by
      intro k hRk
      rw [algo2Iter_R_eq, sub_eq_zero] at hRk
      exact hinc ⟨(algo2Iter C D X₁ k).X, hRk.symm⟩
    by_contra hnone
    push Not at hnone
    have hQ_ne : ∀ k : ℕ, (algo2Iter C D X₁ k).Q ≠ 0 := fun k ↦ hnone k (hR_ne k)
    have horth : IsOrthogonalTensorSeq (fun k : ℕ ↦ (algo2Iter C D X₁ k).R) :=
      isOrthogonalTensorSeq_iff.mpr ⟨hR_ne, fun j k hjk ↦ by
        have hsub := algo2Iter_orthog_of_R_ne_zero_and_Q_ne_zero' (k := max j k + 1)
          (fun i _ ↦ ⟨hR_ne i, hQ_ne i⟩)
        exact (hsub k (by omega) j (by omega) hjk.symm).1⟩
    exact not_isOrthogonalTensorSeq _ horth
  · rintro ⟨k, hRk, hQk⟩ ⟨X_star, hX⟩
    exact hRk (algo2Iter_R_eq_zero_of_Q_eq_zero hX hQk)

private lemma matrix_vec_injective {R m n : Type*} :
    Function.Injective (@Matrix.vec m n R) := by
  intro A B h
  ext i j
  exact congrFun h (j, i)

/-- Kronecker-vectorization characterization of `C ⋆ X = D` in the Fourier block-diagonal domain:
`(I_{n₃ × l} ⊗ₖ bdiag(Ĉ)) *ᵥ vec(bdiag(X̂)) = vec(bdiag(D̂))`. -/
theorem tProd_eq_iff_kronecker_bdiag_vec {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (X : Tensor3 ℝ n₂ l n₃) (D : Tensor3 ℝ n₁ l n₃) :
    tProd C X = D ↔
      ((1 : Matrix (Fin n₃ × Fin l) (Fin n₃ × Fin l) ℂ) ⊗ₖ bdiag (fft3Real C)) *ᵥ
          Matrix.vec (bdiag (fft3Real X)) =
        Matrix.vec (bdiag (fft3Real D)) := by
  have hvec := vec_mul_mul_eq_kronecker_mulVec (bdiag (fft3Real C)) (bdiag (fft3Real X))
    (1 : Matrix (Fin n₃ × Fin l) (Fin n₃ × Fin l) ℂ)
  rw [Matrix.mul_one, Matrix.transpose_one] at hvec
  rw [eq_comm, eq_tProd_iff_bdiag_fft3Real, eq_comm, ← matrix_vec_injective.eq_iff, hvec]

/-- Kronecker-vectorization characterization of `X_tilde = Cᵀ ⋆ Y` in the Fourier block-diagonal
domain: `vec(bdiag(X̃̂)) = (I_{n₃ × l} ⊗ₖ bdiag(Cᵀ̂)) *ᵥ vec(bdiag(Ŷ))`. -/
theorem eq_tTranspose_tProd_iff_kronecker_bdiag_vec {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (X_tilde : Tensor3 ℝ n₂ l n₃) (Y : Tensor3 ℝ n₁ l n₃) :
    X_tilde = tProd (tTranspose C) Y ↔
      Matrix.vec (bdiag (fft3Real X_tilde)) =
        ((1 : Matrix (Fin n₃ × Fin l) (Fin n₃ × Fin l) ℂ) ⊗ₖ
            bdiag (fft3Real (tTranspose C))) *ᵥ
          Matrix.vec (bdiag (fft3Real Y)) := by
  rw [eq_comm, tProd_eq_iff_kronecker_bdiag_vec, eq_comm]

private lemma algo2Iter_X_and_Q_in_range_tTranspose {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D H : Tensor3 ℝ n₁ l n₃) (k : ℕ) :
    (∃ Y : Tensor3 ℝ n₁ l n₃,
        (algo2Iter C D (tProd (tTranspose C) H) k).X = tProd (tTranspose C) Y) ∧
      (∃ Z : Tensor3 ℝ n₁ l n₃,
        (algo2Iter C D (tProd (tTranspose C) H) k).Q = tProd (tTranspose C) Z) := by
  induction k with
  | zero => exact ⟨⟨H, rfl⟩, ⟨_, rfl⟩⟩
  | succ k ih =>
    rcases ih with ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩
    constructor
    · refine ⟨Y + (‖(algo2Iter C D (tProd (tTranspose C) H) k).R‖ ^ 2 /
          ‖(algo2Iter C D (tProd (tTranspose C) H) k).Q‖ ^ 2) • Z, ?_⟩
      rw [algo2Iter_succ_X, hY, hZ, tProd_add, tProd_smul]
    · by_cases hstop :
        (algo2Iter C D (tProd (tTranspose C) H) k).R = 0 ∨
          (algo2Iter C D (tProd (tTranspose C) H) k).Q = 0
      · rw [algo2Iter_succ, algo2Step_of_stop C D hstop]
        exact ⟨Z, hZ⟩
      · push Not at hstop
        rcases hstop with ⟨hRk, hQk⟩
        rw [algo2Iter_succ_Q_of_ne_zero C D _ hRk hQk, algo2Iter_P_eq, hZ, ← tProd_smul,
          ← tProd_sub]
        exact ⟨_, rfl⟩

/-- Range invariance: starting from `X₁ = Cᵀ ⋆ H`, every iterate `X_k` of `algo2Iter` has the form
`Cᵀ ⋆ Y` for some `Y ∈ ℝ^{n₁ × l × n₃}`. -/
theorem algo2Iter_X_in_range_tTranspose {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D H : Tensor3 ℝ n₁ l n₃) (k : ℕ) :
    ∃ Y : Tensor3 ℝ n₁ l n₃,
      (algo2Iter C D (tProd (tTranspose C) H) k).X = tProd (tTranspose C) Y :=
  (algo2Iter_X_and_Q_in_range_tTranspose C D H k).1

/-- Any solution `X_star = Cᵀ ⋆ Y` of `C ⋆ X = D` uniquely minimizes the Frobenius norm over the
affine solution set `{X | C ⋆ X = D}`. -/
theorem minimal_frobenius_norm_of_eq_tTranspose_tProd {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X_star : Tensor3 ℝ n₂ l n₃}
    (hsol : tProd C X_star = D)
    (hrange : ∃ Y : Tensor3 ℝ n₁ l n₃, X_star = tProd (tTranspose C) Y) :
    (∀ X : Tensor3 ℝ n₂ l n₃, tProd C X = D → ‖X_star‖ ≤ ‖X‖) ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, tProd C X = D → (‖X_star‖ = ‖X‖ ↔ X = X_star)) := by
  rcases hrange with ⟨Y, hY⟩
  have hpyth : ∀ X : Tensor3 ℝ n₂ l n₃, tProd C X = D →
      ‖X‖ ^ 2 = ‖X - X_star‖ ^ 2 + ‖X_star‖ ^ 2 := by
    intro X hX
    have horth : ⟪X - X_star, X_star⟫_ℝ = 0 := by
      rw [hY, ← inner_tProd_left, ← hY, tProd_sub, hX, hsol, sub_self, inner_zero_left]
    have hsplit : X = (X - X_star) + X_star := (sub_add_cancel X X_star).symm
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · have hle : ‖X_star‖ ^ 2 ≤ ‖X‖ ^ 2 := by
      rw [hpyth X hX]
      linarith [sq_nonneg ‖X - X_star‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  · constructor
    · intro heq
      have h0 : ‖X - X_star‖ ^ 2 = 0 := by
        have hp := hpyth X hX
        rw [heq] at hp
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · rintro rfl; rfl

/-- Minimal Frobenius norm theorem for consistent tensor equations: for `X₁ = Cᵀ ⋆ H` with
arbitrary `H ∈ ℝ^{n₁ × l × n₃}`, `algo2Iter` produces the unique minimal-norm solution of
`C ⋆ X = D` in at most `n₁ * l * n₃` updates. -/
theorem algo2Iter_minimal_frobenius_norm {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃}
    (hcons : ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D) (H : Tensor3 ℝ n₁ l n₃) :
    let X_tilde := (algo2Iter C D (tProd (tTranspose C) H) (n₁ * l * n₃)).X
    tProd C X_tilde = D ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, tProd C X = D → ‖X_tilde‖ ≤ ‖X‖) ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, tProd C X = D → (‖X_tilde‖ = ‖X‖ ↔ X = X_tilde)) := by
  have hsol := algo2Iter_converges_consistent hcons (tProd (tTranspose C) H)
  have hmin := minimal_frobenius_norm_of_eq_tTranspose_tProd hsol
    (algo2Iter_X_in_range_tTranspose C D H (n₁ * l * n₃))
  exact ⟨hsol, hmin.1, hmin.2⟩

/-- Starting from `X₁ = 0`, `algo2Iter` produces the unique minimal Frobenius norm solution of a
consistent tensor equation `C ⋆ X = D` in at most `n₁ * l * n₃` updates. -/
theorem algo2Iter_minimal_frobenius_norm_zero {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃}
    (hcons : ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D) :
    let X_tilde := (algo2Iter C D 0 (n₁ * l * n₃)).X
    tProd C X_tilde = D ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, tProd C X = D → ‖X_tilde‖ ≤ ‖X‖) ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, tProd C X = D → (‖X_tilde‖ = ‖X‖ ↔ X = X_tilde)) := by
  simpa using algo2Iter_minimal_frobenius_norm hcons 0

/-! ### Section 5: Inconsistent tensor equations and Algorithm 4 -/

/-- A tensor `X_tilde ∈ ℝ^{n₂ × l × n₃}` is a least-squares solution of `C ⋆ X = D` if it
minimizes the Frobenius residual norm `‖C ⋆ X - D‖` over all `X`. -/
def IsTLeastSquaresSol {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X_tilde : Tensor3 ℝ n₂ l n₃) : Prop :=
  ∀ X : Tensor3 ℝ n₂ l n₃, ‖tProd C X_tilde - D‖ ≤ ‖tProd C X - D‖

/-- Unfolding characterization of `IsTLeastSquaresSol`. -/
theorem isTLeastSquaresSol_def {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X_tilde : Tensor3 ℝ n₂ l n₃) :
    IsTLeastSquaresSol C D X_tilde ↔
      ∀ X : Tensor3 ℝ n₂ l n₃, ‖tProd C X_tilde - D‖ ≤ ‖tProd C X - D‖ := Iff.rfl

/-- Characterization of `IsTLeastSquaresSol`. -/
@[grind =] theorem isTLeastSquaresSol_iff {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X_tilde : Tensor3 ℝ n₂ l n₃} :
    IsTLeastSquaresSol C D X_tilde ↔
      ∀ X : Tensor3 ℝ n₂ l n₃, ‖tProd C X_tilde - D‖ ≤ ‖tProd C X - D‖ := Iff.rfl

/-- `IsTLeastSquaresSol C D X_tilde` is equivalent to minimizing `φ(X) = ‖C ⋆ X - D‖²`. -/
theorem isTLeastSquaresSol_iff_sq {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) (X_tilde : Tensor3 ℝ n₂ l n₃) :
    IsTLeastSquaresSol C D X_tilde ↔
      ∀ X : Tensor3 ℝ n₂ l n₃, ‖tProd C X_tilde - D‖ ^ 2 ≤ ‖tProd C X - D‖ ^ 2 :=
  forall_congr' fun _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- Every minimizer `X_tilde` of `φ(X) = ‖C ⋆ X - D‖²` satisfies the normal equation
`(Cᵀ ⋆ C) ⋆ X_tilde = Cᵀ ⋆ D`. -/
theorem normal_eq_of_isMin_residual_sq {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X_tilde : Tensor3 ℝ n₂ l n₃}
    (hmin : ∀ X : Tensor3 ℝ n₂ l n₃, ‖tProd C X_tilde - D‖ ^ 2 ≤ ‖tProd C X - D‖ ^ 2) :
    tProd (tProd (tTranspose C) C) X_tilde = tProd (tTranspose C) D := by
  suffices hzero : tProd (tProd (tTranspose C) C) X_tilde - tProd (tTranspose C) D = 0 from
    sub_eq_zero.mp hzero
  refine eq_zero_of_forall_inner_basisTensor3 fun i₁ i₂ i₃ ↦ ?_
  let G := tProd (tProd (tTranspose C) C) X_tilde - tProd (tTranspose C) D
  let E : Tensor3 ℝ n₂ l n₃ := basisTensor3 i₁ i₂ i₃
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ⟪G, E⟫_ℝ + t ^ 2 * ‖tProd C E‖ ^ 2 := by
    intro t
    have hle := hmin (X_tilde + t • E)
    have hexp : tProd C (X_tilde + t • E) - D = (tProd C X_tilde - D) + t • tProd C E := by
      rw [tProd_add, tProd_smul, sub_add_eq_add_sub]
    rw [hexp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, inner_tProd_right, tProd_sub, tProd_assoc] at hle
    linarith
  by_contra hne
  let c := ⟪G, E⟫_ℝ
  let b := ‖tProd C E‖ ^ 2
  have hb_pos : 0 < b + 1 := by positivity
  have hc_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hne
  have ht := hquad (-c / (b + 1))
  have hneg : 2 * (-c / (b + 1)) * c + (-c / (b + 1)) ^ 2 * b < 0 := by
    have hrew : 2 * (-c / (b + 1)) * c + (-c / (b + 1)) ^ 2 * b =
        -(c ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      field_simp [hb_pos.ne']
      ring
    rw [hrew, neg_div]
    exact neg_lt_zero.mpr (div_pos (mul_pos hc_pos (by positivity)) (pow_pos hb_pos 2))
  linarith

/-- Every tensor least-squares solution satisfies the normal equation `(Cᵀ ⋆ C) ⋆ X = Cᵀ ⋆ D`. -/
theorem IsTLeastSquaresSol.normal_eq {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X_tilde : Tensor3 ℝ n₂ l n₃}
    (h : IsTLeastSquaresSol C D X_tilde) :
    tProd (tProd (tTranspose C) C) X_tilde = tProd (tTranspose C) D :=
  normal_eq_of_isMin_residual_sq ((isTLeastSquaresSol_iff_sq C D X_tilde).mp h)

/-- Least-squares characterization: `X_tilde` solves `min_X ‖C ⋆ X - D‖` if and only if it solves
the normal equation `(Cᵀ ⋆ C) ⋆ X_tilde = Cᵀ ⋆ D`. -/
theorem isTLeastSquaresSol_iff_normal_eq {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) (X_tilde : Tensor3 ℝ n₂ l n₃) :
    IsTLeastSquaresSol C D X_tilde ↔
      tProd (tProd (tTranspose C) C) X_tilde = tProd (tTranspose C) D := by
  constructor
  · exact IsTLeastSquaresSol.normal_eq
  · intro hnorm
    rw [isTLeastSquaresSol_iff_sq]
    intro X
    have horth : ⟪tProd C (X - X_tilde), tProd C X_tilde - D⟫_ℝ = 0 := by
      rw [inner_tProd_left, tProd_sub, tProd_assoc, hnorm, sub_self, inner_zero_right]
    have hsplit : tProd C X - D = tProd C (X - X_tilde) + (tProd C X_tilde - D) := by
      rw [tProd_sub]; abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖tProd C (X - X_tilde)‖]

/-- For every `C` and `D`, the normal equation `(Cᵀ ⋆ C) ⋆ X = Cᵀ ⋆ D` is consistent. -/
theorem exists_normal_eq_sol {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) :
    ∃ X : Tensor3 ℝ n₂ l n₃, tProd (tProd (tTranspose C) C) X = tProd (tTranspose C) D := by
  let L : Tensor3 ℝ n₂ l n₃ →ₗ[ℝ] Tensor3 ℝ n₁ l n₃ :=
    { toFun := tProd C
      map_add' := tProd_add C
      map_smul' := fun r X ↦ tProd_smul r C X }
  let K : Submodule ℝ (Tensor3 ℝ n₁ l n₃) := LinearMap.range L
  obtain ⟨X, hX⟩ : K.starProjection D ∈ K := K.starProjection_apply_mem D
  change tProd C X = K.starProjection D at hX
  refine ⟨X, ?_⟩
  suffices hzero : tProd (tTranspose C) (D - tProd C X) = 0 by
    rw [tProd_sub, tProd_assoc, sub_eq_zero] at hzero
    exact hzero.symm
  let Z := tProd (tTranspose C) (D - tProd C X)
  have hinner : ⟪Z, Z⟫_ℝ = 0 := by
    rw [← inner_tProd_right, hX]
    exact K.starProjection_inner_eq_zero D (L Z) ⟨Z, rfl⟩
  exact inner_self_eq_zero.mp hinner

/-- Every tensor least-squares problem `min_X ‖C ⋆ X - D‖` admits at least one minimizer. -/
theorem exists_isTLeastSquaresSol {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) :
    ∃ X : Tensor3 ℝ n₂ l n₃, IsTLeastSquaresSol C D X := by
  obtain ⟨X, hX⟩ := exists_normal_eq_sol C D
  exact ⟨X, (isTLeastSquaresSol_iff_normal_eq C D X).mpr hX⟩

/-- Initial state `(X₁, R₁, P₁, Q₁)` of the least-squares iterative solver, with
`R₁ = Cᵀ ⋆ D - (Cᵀ ⋆ C) ⋆ X₁` and `Q₁ = P₁ = (Cᵀ ⋆ C) ⋆ R₁`. -/
noncomputable def algo3Init {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) : Algo2State n₂ n₂ l n₃ :=
  let R₁ := tProd (tTranspose C) D - tProd (tProd (tTranspose C) C) X₁
  let P₁ := tProd (tProd (tTranspose C) C) R₁
  ⟨X₁, R₁, P₁, P₁⟩

/-- Unfolding equation for `algo3Init`. -/
theorem algo3Init_def {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    algo3Init C D X₁ =
      let R₁ := tProd (tTranspose C) D - tProd (tProd (tTranspose C) C) X₁
      let P₁ := tProd (tProd (tTranspose C) C) R₁
      ⟨X₁, R₁, P₁, P₁⟩ := by rfl

/-- Initial iterate field `X` of `algo3Init`. -/
@[simp, grind =] theorem algo3Init_X {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo3Init C D X₁).X = X₁ := by rfl

/-- Initial residual field `R` of `algo3Init`. -/
@[simp, grind =] theorem algo3Init_R {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo3Init C D X₁).R = tProd (tTranspose C) D - tProd (tProd (tTranspose C) C) X₁ := by rfl

/-- Initial projected residual field `P` of `algo3Init`. -/
@[simp, grind =] theorem algo3Init_P {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo3Init C D X₁).P =
      tProd (tProd (tTranspose C) C)
        (tProd (tTranspose C) D - tProd (tProd (tTranspose C) C) X₁) := by rfl

/-- Initial search direction field `Q` of `algo3Init`. -/
@[simp, grind =] theorem algo3Init_Q {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    (algo3Init C D X₁).Q =
      tProd (tProd (tTranspose C) C)
        (tProd (tTranspose C) D - tProd (tProd (tTranspose C) C) X₁) := by rfl

/-- Single exact-arithmetic step of the least-squares solver, halting when `R_k = 0`. -/
noncomputable def algo3Step {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (st : Algo2State n₂ n₂ l n₃) : Algo2State n₂ n₂ l n₃ := by
  classical
  exact if st.R = 0 then st else
    let X' := st.X + (‖st.R‖ ^ 2 / ‖st.Q‖ ^ 2) • st.Q
    let R' := tProd (tTranspose C) D - tProd (tProd (tTranspose C) C) X'
    let P' := tProd (tProd (tTranspose C) C) R'
    let Q' := P' - (firstSliceTrace (tProd (tTranspose P') st.Q) / ‖st.Q‖ ^ 2) • st.Q
    ⟨X', R', P', Q'⟩

/-- Unfolding equation for `algo3Step`. -/
theorem algo3Step_def {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (st : Algo2State n₂ n₂ l n₃) :
    algo3Step C D st =
      @ite _ (st.R = 0) (Classical.propDecidable _) st
        (let X' := st.X + (‖st.R‖ ^ 2 / ‖st.Q‖ ^ 2) • st.Q
         let R' := tProd (tTranspose C) D - tProd (tProd (tTranspose C) C) X'
         let P' := tProd (tProd (tTranspose C) C) R'
         let Q' := P' - (firstSliceTrace (tProd (tTranspose P') st.Q) / ‖st.Q‖ ^ 2) • st.Q
         ⟨X', R', P', Q'⟩) := by
  classical
  simp only [algo3Step]

/-- `algo3Step` is stationary once `st.R = 0`. -/
theorem algo3Step_of_stop {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) {st : Algo2State n₂ n₂ l n₃} (hR : st.R = 0) :
    algo3Step C D st = st := by
  rw [algo3Step_def]
  split_ifs
  rfl

/-- Active update of `algo3Step` when `st.R ≠ 0`. -/
theorem algo3Step_of_ne_zero {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) {st : Algo2State n₂ n₂ l n₃} (hR : st.R ≠ 0) :
    algo3Step C D st =
      let X' := st.X + (‖st.R‖ ^ 2 / ‖st.Q‖ ^ 2) • st.Q
      let R' := tProd (tTranspose C) D - tProd (tProd (tTranspose C) C) X'
      let P' := tProd (tProd (tTranspose C) C) R'
      let Q' := P' - (firstSliceTrace (tProd (tTranspose P') st.Q) / ‖st.Q‖ ^ 2) • st.Q
      ⟨X', R', P', Q'⟩ := by
  rw [algo3Step_def]
  split_ifs with h
  · exact absurd h hR
  · rfl

/-- Iteration sequence of the least-squares tensor solver starting from `X₁`. -/
noncomputable def algo3Iter {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) : ℕ → Algo2State n₂ n₂ l n₃
  | 0 => algo3Init C D X₁
  | k + 1 => algo3Step C D (algo3Iter C D X₁ k)

/-- Evaluation of `algo3Iter` at `0`. -/
@[simp, grind =] theorem algo3Iter_zero {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    algo3Iter C D X₁ 0 = algo3Init C D X₁ := by rfl

/-- Step recurrence of `algo3Iter` at `k + 1`. -/
@[simp, grind =] theorem algo3Iter_succ {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    algo3Iter C D X₁ (k + 1) = algo3Step C D (algo3Iter C D X₁ k) := by rfl

/-- Exact equivalence of `algo3Iter C D X₁` with `algo2Iter` applied to the consistent normal
system `(Cᵀ ⋆ C) ⋆ X = Cᵀ ⋆ D`. -/
theorem algo3Iter_eq_algo2Iter_normal {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) (k : ℕ) :
    algo3Iter C D X₁ k =
      algo2Iter (tProd (tTranspose C) C) (tProd (tTranspose C) D) X₁ k := by
  have hsymm : tTranspose (tProd (tTranspose C) C) = tProd (tTranspose C) C := by simp
  obtain ⟨X_star, hX_star⟩ := exists_normal_eq_sol C D
  induction k with
  | zero =>
    ext <;> simp [algo3Init_def, algo2Init_def, hsymm]
  | succ k ih =>
    rw [algo3Iter_succ, algo2Iter_succ, ih]
    by_cases hR : (algo2Iter (tProd (tTranspose C) C) (tProd (tTranspose C) D) X₁ k).R = 0
    · rw [algo3Step_of_stop C D hR,
        algo2Step_of_stop (tProd (tTranspose C) C) (tProd (tTranspose C) D) (Or.inl hR)]
    · have hQ : (algo2Iter (tProd (tTranspose C) C) (tProd (tTranspose C) D) X₁ k).Q ≠ 0 :=
        fun hQ0 ↦ hR (algo2Iter_R_eq_zero_of_Q_eq_zero hX_star hQ0)
      rw [algo3Step_of_ne_zero C D hR,
        algo2Step_of_ne_zero (tProd (tTranspose C) C) (tProd (tTranspose C) D) hR hQ, hsymm]

/-- Every exact solution of `C ⋆ X = D` is a least-squares solution. -/
theorem isTLeastSquaresSol_of_tProd_eq {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X_star : Tensor3 ℝ n₂ l n₃}
    (hX : tProd C X_star = D) : IsTLeastSquaresSol C D X_star := by
  intro X
  rw [hX, sub_self, norm_zero]
  exact norm_nonneg _

/-- Convergence of the least-squares solver: for any `C`, `D`, and initial tensor `X₁`,
`algo3Iter` converges to a least-squares solution of `min_X ‖C ⋆ X - D‖` in at most
`n₂ * l * n₃` iteration steps. -/
theorem algo3Iter_converges_leastSquares {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) (X₁ : Tensor3 ℝ n₂ l n₃) :
    IsTLeastSquaresSol C D (algo3Iter C D X₁ (n₂ * l * n₃)).X := by
  rw [isTLeastSquaresSol_iff_normal_eq, algo3Iter_eq_algo2Iter_normal]
  exact algo2Iter_converges_consistent (exists_normal_eq_sol C D) X₁

/-- When `C ⋆ X = D` is consistent, `algo3Iter` produces an exact solution of `C ⋆ X = D` in at
most `n₂ * l * n₃` iteration steps for any initial tensor `X₁`. -/
theorem algo3Iter_solves_consistent {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃}
    (hcons : ∃ X : Tensor3 ℝ n₂ l n₃, tProd C X = D) (X₁ : Tensor3 ℝ n₂ l n₃) :
    tProd C (algo3Iter C D X₁ (n₂ * l * n₃)).X = D :=
  (consistent_tProd_iff_normal_eq hcons _).mpr
    (algo3Iter_converges_leastSquares C D X₁).normal_eq

/-- Minimal Frobenius norm least-squares theorem: for `X₁ = (Cᵀ ⋆ C) ⋆ H` with arbitrary
`H ∈ ℝ^{n₂ × l × n₃}`, `algo3Iter` converges in at most `n₂ * l * n₃` steps to the unique
minimal Frobenius norm solution of `min_X ‖C ⋆ X - D‖`. -/
theorem algo3Iter_minimal_frobenius_leastSquares {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) (H : Tensor3 ℝ n₂ l n₃) :
    let X₁ := tProd (tProd (tTranspose C) C) H
    let X_tilde := (algo3Iter C D X₁ (n₂ * l * n₃)).X
    IsTLeastSquaresSol C D X_tilde ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, IsTLeastSquaresSol C D X → ‖X_tilde‖ ≤ ‖X‖) ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, IsTLeastSquaresSol C D X → (‖X_tilde‖ = ‖X‖ ↔ X = X_tilde)) := by
  have hsymm : tTranspose (tProd (tTranspose C) C) = tProd (tTranspose C) C := by simp
  have hmain := algo2Iter_minimal_frobenius_norm (exists_normal_eq_sol C D) H
  dsimp only at hmain ⊢
  rw [hsymm, ← algo3Iter_eq_algo2Iter_normal] at hmain
  exact ⟨(isTLeastSquaresSol_iff_normal_eq C D _).mpr hmain.1,
    fun X hX ↦ hmain.2.1 X hX.normal_eq, fun X hX ↦ hmain.2.2 X hX.normal_eq⟩

/-- Starting from `X₁ = 0`, `algo3Iter` converges in at most `n₂ * l * n₃` steps to the unique
minimal Frobenius norm solution of `min_X ‖C ⋆ X - D‖`. -/
theorem algo3Iter_minimal_frobenius_leastSquares_zero {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₁ l n₃) :
    let X_tilde := (algo3Iter C D 0 (n₂ * l * n₃)).X
    IsTLeastSquaresSol C D X_tilde ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, IsTLeastSquaresSol C D X → ‖X_tilde‖ ≤ ‖X‖) ∧
      (∀ X : Tensor3 ℝ n₂ l n₃, IsTLeastSquaresSol C D X → (‖X_tilde‖ = ‖X‖ ↔ X = X_tilde)) := by
  simpa using algo3Iter_minimal_frobenius_leastSquares C D 0

/-! ### Section 6: Error metrics, PSNR, and multi-slice intended-domain benchmarks -/

/-- Frobenius residual norm `‖C ⋆ X - D‖` of an approximate solution `X` to `C ⋆ X = D`. -/
noncomputable def residualNorm {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X : Tensor3 ℝ n₂ l n₃) : ℝ :=
  ‖tProd C X - D‖

/-- Unfolding equation for `residualNorm`. -/
theorem residualNorm_def {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X : Tensor3 ℝ n₂ l n₃) :
    residualNorm C D X = ‖tProd C X - D‖ := by rfl

/-- Nonnegativity of `residualNorm`. -/
theorem residualNorm_nonneg {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X : Tensor3 ℝ n₂ l n₃) :
    0 ≤ residualNorm C D X :=
  norm_nonneg _

/-- `residualNorm C D X = 0` if and only if `C ⋆ X = D`. -/
@[simp, grind =] theorem residualNorm_eq_zero_iff {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} {X : Tensor3 ℝ n₂ l n₃} :
    residualNorm C D X = 0 ↔ tProd C X = D := by
  rw [residualNorm_def, norm_eq_zero, sub_eq_zero]

/-- Relative residual error `‖C ⋆ X - D‖ / ‖D‖`. -/
noncomputable def relativeError {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X : Tensor3 ℝ n₂ l n₃) : ℝ :=
  ‖tProd C X - D‖ / ‖D‖

/-- Unfolding equation for `relativeError`. -/
theorem relativeError_def {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X : Tensor3 ℝ n₂ l n₃) :
    relativeError C D X = ‖tProd C X - D‖ / ‖D‖ := by rfl

/-- Nonnegativity of `relativeError`. -/
theorem relativeError_nonneg {n₁ n₂ l n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (D : Tensor3 ℝ n₁ l n₃) (X : Tensor3 ℝ n₂ l n₃) :
    0 ≤ relativeError C D X :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For nonzero right-hand side `D ≠ 0`, `relativeError C D X = 0 ↔ C ⋆ X = D`. -/
theorem relativeError_eq_zero_iff {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₁ l n₃} (hD : D ≠ 0) (X : Tensor3 ℝ n₂ l n₃) :
    relativeError C D X = 0 ↔ tProd C X = D := by
  rw [relativeError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hD, Or.inl⟩

/-- Mean squared error `‖X - Y‖² / (n₁ * n₂ * n₃)` between two third-order tensors `X` and `Y`. -/
noncomputable def tensorMSE {n₁ n₂ n₃ : ℕ} (X Y : Tensor3 ℝ n₁ n₂ n₃) : ℝ :=
  ‖X - Y‖ ^ 2 / ((n₁ * n₂ * n₃ : ℕ) : ℝ)

/-- Unfolding equation for `tensorMSE`. -/
theorem tensorMSE_def {n₁ n₂ n₃ : ℕ} (X Y : Tensor3 ℝ n₁ n₂ n₃) :
    tensorMSE X Y = ‖X - Y‖ ^ 2 / ((n₁ * n₂ * n₃ : ℕ) : ℝ) := by rfl

/-- Nonnegativity of `tensorMSE`. -/
theorem tensorMSE_nonneg {n₁ n₂ n₃ : ℕ} (X Y : Tensor3 ℝ n₁ n₂ n₃) :
    0 ≤ tensorMSE X Y :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Symmetry of `tensorMSE`. -/
theorem tensorMSE_symm {n₁ n₂ n₃ : ℕ} (X Y : Tensor3 ℝ n₁ n₂ n₃) :
    tensorMSE X Y = tensorMSE Y X := by
  rw [tensorMSE_def, tensorMSE_def, norm_sub_rev]

/-- Self mean squared error vanishes: `tensorMSE X X = 0`. -/
@[simp] theorem tensorMSE_self {n₁ n₂ n₃ : ℕ} (X : Tensor3 ℝ n₁ n₂ n₃) :
    tensorMSE X X = 0 := by
  simp [tensorMSE_def]

/-- Strict positivity of `tensorMSE X Y` whenever `X ≠ Y`. -/
theorem tensorMSE_pos_of_ne {n₁ n₂ n₃ : ℕ} {X Y : Tensor3 ℝ n₁ n₂ n₃} (hXY : X ≠ Y) :
    0 < tensorMSE X Y := by
  have hnum : 0 < ‖X - Y‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY))
  have hcard_pos : 0 < n₁ * n₂ * n₃ := by
    by_contra h0
    simp only [not_lt, Nat.le_zero, mul_eq_zero] at h0
    apply hXY
    rcases h0 with (rfl | rfl) | rfl
    · ext i; exact i.elim0
    · ext _ j; exact j.elim0
    · ext _ _ k; exact k.elim0
  exact div_pos hnum (Nat.cast_pos.mpr hcard_pos)

/-- Peak signal-to-noise ratio `10 * log₁₀(255² / tensorMSE X Y)` (in dB) of two tensors. -/
noncomputable def tensorPSNR {n₁ n₂ n₃ : ℕ} (X Y : Tensor3 ℝ n₁ n₂ n₃) : ℝ :=
  10 * Real.logb 10 (255 ^ 2 / tensorMSE X Y)

/-- Unfolding equation for `tensorPSNR`. -/
theorem tensorPSNR_def {n₁ n₂ n₃ : ℕ} (X Y : Tensor3 ℝ n₁ n₂ n₃) :
    tensorPSNR X Y = 10 * Real.logb 10 (255 ^ 2 / tensorMSE X Y) := by rfl

/-- Symmetry of `tensorPSNR`. -/
theorem tensorPSNR_symm {n₁ n₂ n₃ : ℕ} (X Y : Tensor3 ℝ n₁ n₂ n₃) :
    tensorPSNR X Y = tensorPSNR Y X := by
  rw [tensorPSNR_def, tensorPSNR_def, tensorMSE_symm]

/-- Antitonicity of `tensorPSNR` in `tensorMSE` on distinct tensor pairs: smaller positive MSE
yields higher or equal PSNR. -/
theorem tensorPSNR_le_of_tensorMSE_le {n₁ n₂ n₃ : ℕ} {X Y Z : Tensor3 ℝ n₁ n₂ n₃}
    (hXY : X ≠ Y) (hMSE : tensorMSE X Y ≤ tensorMSE X Z) :
    tensorPSNR X Z ≤ tensorPSNR X Y := by
  have hposY : 0 < tensorMSE X Y := tensorMSE_pos_of_ne hXY
  have hposZ : 0 < tensorMSE X Z := lt_of_lt_of_le hposY hMSE
  have hdiv : 255 ^ 2 / tensorMSE X Z ≤ 255 ^ 2 / tensorMSE X Y :=
    div_le_div_of_nonneg_left (by positivity) hposY hMSE
  rw [tensorPSNR_def, tensorPSNR_def]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (div_pos (by positivity) hposZ) hdiv) (by positivity)

/-- Non-degenerate 3-slice (`n₃ = 3`) benchmark for consistent minimal-norm recovery: a
rank-deficient `2 × 3 × 3` tensor `C` and `2 × 2 × 3` right-hand side `D` (with all three frontal
slices of `C` and `D` nonzero) admitting multiple solutions, where `algo2Iter C D 0 12` recovers a
nonzero exact solution of strictly smaller Frobenius norm than an alternate exact solution. -/
theorem benchmark_consistent_minNorm_2x3x3 :
    ∃ (C : Tensor3 ℝ 2 3 3) (D : Tensor3 ℝ 2 2 3),
      (∀ k : Fin 3, frontalSlice C k ≠ 0 ∧ frontalSlice D k ≠ 0) ∧
      (algo2Iter C D 0 12).X ≠ 0 ∧
      tProd C (algo2Iter C D 0 12).X = D ∧
      residualNorm C D (algo2Iter C D 0 12).X = 0 ∧
      ∃ X_alt : Tensor3 ℝ 3 2 3,
        tProd C X_alt = D ∧
        ‖(algo2Iter C D 0 12).X‖ < ‖X_alt‖ := by
  let C : Tensor3 ℝ 2 3 3 :=
    tensor3OfFn fun i s k ↦ if (i : ℕ) = (s : ℕ) then ((k : ℕ) + 1 : ℝ) else 0
  let X_true : Tensor3 ℝ 3 2 3 := basisTensor3 0 0 0
  let D : Tensor3 ℝ 2 2 3 := tProd C X_true
  let X_alt : Tensor3 ℝ 3 2 3 := X_true + basisTensor3 2 0 0
  have hslices : ∀ k : Fin 3, frontalSlice C k ≠ 0 ∧ frontalSlice D k ≠ 0 := by
    intro k
    have hk_ne : ((k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    refine ⟨fun hC ↦ hk_ne (by simpa [C] using congrFun (congrFun hC 0) 0), fun hD ↦ ?_⟩
    have hD_val : D (0, 0, k) = ((k : ℕ) + 1 : ℝ) := by
      rw [show D = tProd C X_true from rfl, tProd_apply, Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [C, X_true]
        · intro s _ hs; simp [X_true, hs]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · intro m _ hm; simp [X_true, hm]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    have hD0 : D (0, 0, k) = 0 := by simpa using congrFun (congrFun hD 0) 0
    exact hk_ne (hD_val ▸ hD0)
  have hker : tProd C (basisTensor3 2 0 0 : Tensor3 ℝ 3 2 3) = 0 := by
    ext i j k
    rw [tProd_apply, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s = 2
    · subst hs
      have hi : (i : ℕ) ≠ 2 := by omega
      simp [C, hi]
    · simp [hs]
  have hX_alt : tProd C X_alt = D := by
    rw [show X_alt = X_true + basisTensor3 2 0 0 from rfl, tProd_add, hker, add_zero]
  have hmin := algo2Iter_minimal_frobenius_norm_zero (⟨X_true, rfl⟩ : ∃ X, tProd C X = D)
  change tProd C (algo2Iter C D 0 12).X = D ∧ _ ∧ _ at hmin
  have hX_ne_zero : (algo2Iter C D 0 12).X ≠ 0 := by
    intro h0
    have hD_eq : D = 0 := by rw [← hmin.1, h0, tProd_zero]
    exact (hslices 0).2 (by simp [hD_eq])
  obtain ⟨Y, hY⟩ := algo2Iter_X_in_range_tTranspose C D 0 12
  rw [tProd_zero] at hY
  have hrow2 : (algo2Iter C D 0 12).X (2, 0, 0) = 0 := by
    rw [hY, tProd_apply]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (i : ℕ) ≠ 2 := by omega
    simp [C, hi]
  have halt_ne : X_alt ≠ (algo2Iter C D 0 12).X := by
    intro heq
    have hval := congrArg (fun T : Tensor3 ℝ 3 2 3 ↦ T (2, 0, 0)) heq
    rw [hrow2] at hval
    simp [X_alt, X_true] at hval
  have hstrict : ‖(algo2Iter C D 0 12).X‖ < ‖X_alt‖ :=
    lt_of_le_of_ne (hmin.2.1 X_alt hX_alt) fun heq ↦ halt_ne ((hmin.2.2 X_alt hX_alt).mp heq)
  exact ⟨C, D, hslices, hX_ne_zero, hmin.1, residualNorm_eq_zero_iff.mpr hmin.1,
    X_alt, hX_alt, hstrict⟩

/-- Non-degenerate 3-slice (`n₃ = 3`) benchmark for inconsistent overdetermined least squares: a
`3 × 2 × 3` tensor `C` and `3 × 2 × 3` right-hand side `D` (with all three frontal slices of `C`
and `D` nonzero) such that `C ⋆ X = D` is inconsistent, `algo2Iter C D 0` detects inconsistency via
`R_k ≠ 0 ∧ Q_k = 0`, and `algo3Iter C D 0 12` computes the nonzero minimal-norm least-squares
solution. -/
theorem benchmark_inconsistent_leastSquares_3x2x3 :
    ∃ (C : Tensor3 ℝ 3 2 3) (D : Tensor3 ℝ 3 2 3),
      (∀ k : Fin 3, frontalSlice C k ≠ 0 ∧ frontalSlice D k ≠ 0) ∧
      (¬ ∃ X : Tensor3 ℝ 2 2 3, tProd C X = D) ∧
      (∃ k : ℕ, (algo2Iter C D 0 k).R ≠ 0 ∧ (algo2Iter C D 0 k).Q = 0) ∧
      (algo3Iter C D 0 12).X ≠ 0 ∧
      IsTLeastSquaresSol C D (algo3Iter C D 0 12).X := by
  let C : Tensor3 ℝ 3 2 3 :=
    tensor3OfFn fun i s k ↦ if (i : ℕ) = (s : ℕ) then ((k : ℕ) + 1 : ℝ) else 0
  let E : Tensor3 ℝ 3 2 3 :=
    tensor3OfFn fun i j k ↦ if i = 2 ∧ j = 0 then ((k : ℕ) + 1 : ℝ) else 0
  let D : Tensor3 ℝ 3 2 3 := tProd C (basisTensor3 0 0 0) + E
  have hC_row2 : ∀ (s : Fin 2) (k : Fin 3), C (2, s, k) = 0 := by
    intro s k
    have hs : (2 : ℕ) ≠ (s : ℕ) := by omega
    simp [C, hs]
  have hprod_row2 : ∀ (X : Tensor3 ℝ 2 2 3) (j : Fin 2) (k : Fin 3),
      tProd C X (2, j, k) = 0 := by
    intro X j k
    rw [tProd_apply]
    exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hC_row2]
  have hslices : ∀ k : Fin 3, frontalSlice C k ≠ 0 ∧ frontalSlice D k ≠ 0 := by
    intro k
    have hk_ne : ((k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    refine ⟨fun hC ↦ hk_ne (by simpa [C] using congrFun (congrFun hC 0) 0), fun hD ↦ ?_⟩
    have hD2 : D (2, 0, k) = ((k : ℕ) + 1 : ℝ) := by
      simp [D, hprod_row2, E]
    have hD0 : D (2, 0, k) = 0 := by simpa using congrFun (congrFun hD 2) 0
    exact hk_ne (hD2 ▸ hD0)
  have hinc : ¬ ∃ X : Tensor3 ℝ 2 2 3, tProd C X = D := by
    rintro ⟨X, hX⟩
    have hval := congrArg (fun T : Tensor3 ℝ 3 2 3 ↦ T (2, 0, 0)) hX
    rw [hprod_row2] at hval
    simp [D, hprod_row2, E] at hval
  have hstop := (inconsistent_iff_exists_R_ne_zero_and_Q_eq_zero C D 0).mp hinc
  have hls : IsTLeastSquaresSol C D (algo3Iter C D 0 12).X :=
    algo3Iter_converges_leastSquares C D 0
  have hX_ne : (algo3Iter C D 0 12).X ≠ 0 := by
    intro h0
    have hnorm := hls.normal_eq
    rw [h0, tProd_zero] at hnorm
    have hCE : tProd (tTranspose C) E = 0 := by
      ext s j k
      rw [tProd_apply, PiLp.zero_apply]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = 2
      · subst hi; simp [hC_row2]
      · simp [E, hi]
    have hCD : tProd (tTranspose C) D =
        tProd (tTranspose C) (tProd C (basisTensor3 0 0 0)) := by
      rw [show D = tProd C (basisTensor3 0 0 0) + E from rfl, tProd_add, hCE, add_zero]
    rw [hCD] at hnorm
    have hsq : ‖tProd C (basisTensor3 0 0 0 : Tensor3 ℝ 2 2 3)‖ ^ 2 = 0 := by
      rw [tNorm_sq_eq_inner, inner_tProd_left, ← hnorm, inner_zero_right]
    have hCB0 : tProd C (basisTensor3 0 0 0 : Tensor3 ℝ 2 2 3) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hval := congrArg (fun T : Tensor3 ℝ 3 2 3 ↦ T (0, 0, 0)) hCB0
    rw [tProd_apply, Finset.sum_eq_single 0] at hval
    · rw [Finset.sum_eq_single 0] at hval
      · simp [C] at hval
      · intro s _ hs; simp [hs]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · intro m _ hm; simp [hm]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  exact ⟨C, D, hslices, hinc, hstop, hX_ne, hls⟩

end Papers.arxiv_2504_17861
