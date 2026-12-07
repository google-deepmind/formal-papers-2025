module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Besson, "Covariance matrix
   estimation in the singular case using regularized Cholesky factor", arXiv:2505.16302,
   https://arxiv.org/abs/2505.16302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
public import Papers.arxiv_2505_16302.SteinLoss

/-!
# Practical Regularized Cholesky Covariance Estimator in the Singular Regime

This module formalizes the practical covariance matrix estimation scheme from Section 2.4
(equations (17)–(18)) of Olivier Besson, *"Covariance matrix estimation in the singular case using
regularized Cholesky factor"* (`arXiv:2505.16302v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.16302».exists_sorted_cpqr_factorization`: existence of a column-pivoted QR
  factorization `A = Q * R * (π.permMatrix ℝ)ᴴ` for full-row-rank `n × p` (`n ≤ p`) real matrices
  whose leading `n` diagonal entries `R j j` are strictly positive and monotonically decreasing.
* `Papers.«arxiv-2505.16302».exists_pivoted_partialCholeskyFactor`: existence of a row-pivoted
  partial Cholesky factorization `Xᵀ * Π = Q * Hᵀ` and `(Πᵀ * X) * (Xᵀ * Π) = H * Hᵀ` where
  `H = [H₁₁; H₂₁]` has positive decreasing diagonal entries.
* `Papers.«arxiv-2505.16302».practicalAlpha`, `Papers.«arxiv-2505.16302».practicalBeta`,
  `Papers.«arxiv-2505.16302».practicalDiag₁`, `Papers.«arxiv-2505.16302».practicalDiag`:
  automatic regularization parameters `α = H₁₁(n, n)`, `β = (p - n + 1)⁻¹`, and diagonal weight
  vector `d = (d₁, ..., d_n, β, ..., β)`.
* `Papers.«arxiv-2505.16302».practicalAugmentedFactor`,
  `Papers.«arxiv-2505.16302».practicalCovEstimator`,
  `Papers.«arxiv-2505.16302».practicalCovEstimator_posDef`,
  `Papers.«arxiv-2505.16302».det_practicalCovEstimator`,
  `Papers.«arxiv-2505.16302».steinLoss_practicalCovEstimator`: augmented Cholesky factor `H̃`
  (equation (17)), practical covariance estimator `Σ̂ = Π H̃ D H̃ᵀ Πᵀ` (equation (18)),
  positive definiteness, closed-form determinant, and Stein-loss congruence invariance.
* `Papers.«arxiv-2505.16302».practicalCovEstimator_witness_three_two`,
  `Papers.«arxiv-2505.16302».literal_eq18_not_isSymm_three_two`: intended-domain `3 × 2` (`n = 2`,
  `p = 3`) positive-definiteness witness and explicit counterexample showing that omitting the
  transpose on `H₁₁` in the rightmost block matrix of equation (18) violates symmetry.

## Source correspondence

Corresponds to `reg_chol_singular_arxiv.tex` (`arXiv:2505.16302v2`),
Section 2.4 (`\subsection{Practical scheme}`), equations (17)–(18).

In equation (18), the rightmost block matrix is printed in the source as
`[[H₁₁, H₂₁ᵀ], [0, α I_{p-n}]]` without the transpose on `H₁₁` (inconsistent with `H̃ D H̃ᵀ` in the
preceding sentence, where `H₁₁` is lower triangular). As shown in
`literal_eq18_not_isSymm_three_two`, omitting the transpose on `H₁₁` yields a non-symmetric
matrix whenever `H₁₁` does not commute with `H₁₁ D₁`; using `H̃ᵀ` restores symmetry and positive
definiteness (`practicalCovEstimator_posDef`).
-/

public section

noncomputable section

open TauCeti
open scoped Matrix

namespace Papers.arxiv_2505_16302

/-! ### 1. Sorted-Diagonal CPQR and Pivoted Partial Cholesky Factorization -/

section SortedCPQR

private def liftUnitaryOne {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp]
private lemma liftUnitaryOne_zero_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    liftUnitaryOne U 0 0 = 1 := rfl

@[simp]
private lemma liftUnitaryOne_zero_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    liftUnitaryOne U 0 j.succ = 0 := rfl

@[simp]
private lemma liftUnitaryOne_succ_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    liftUnitaryOne U i.succ 0 = 0 := rfl

@[simp]
private lemma liftUnitaryOne_succ_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    liftUnitaryOne U i.succ j.succ = U i j := rfl

private lemma liftUnitaryOne_conjTranspose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    (liftUnitaryOne U)ᴴ = liftUnitaryOne Uᴴ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftUnitaryOne_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    liftUnitaryOne U * liftUnitaryOne V = liftUnitaryOne (U * V) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftUnitaryOne_one {m : ℕ} :
    liftUnitaryOne (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftUnitaryOne_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    liftUnitaryOne U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, liftUnitaryOne_conjTranspose,
    liftUnitaryOne_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU,
    liftUnitaryOne_one]

private def liftPermSucc {q : ℕ} (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private def liftPermHead {p : ℕ} (hp : 0 < p) (σ : Equiv.Perm (Fin (p - 1))) :
    Equiv.Perm (Fin p) :=
  (finCongr (Nat.sub_add_cancel hp)).permCongr (liftPermSucc σ)

private lemma liftPermHead_zero {p : ℕ} (hp : 0 < p) (σ : Equiv.Perm (Fin (p - 1))) :
    liftPermHead hp σ ⟨0, hp⟩ = ⟨0, hp⟩ :=
  Fin.ext rfl

private lemma liftPermHead_symm_zero {p : ℕ} (hp : 0 < p) (σ : Equiv.Perm (Fin (p - 1))) :
    (liftPermHead hp σ).symm ⟨0, hp⟩ = ⟨0, hp⟩ :=
  (Equiv.symm_apply_eq _).mpr (liftPermHead_zero hp σ).symm

private lemma liftPermHead_succ {p : ℕ} (hp : 0 < p) (σ : Equiv.Perm (Fin (p - 1)))
    (j : Fin (p - 1)) :
    liftPermHead hp σ ⟨j.1 + 1, by omega⟩ = ⟨(σ j).1 + 1, by omega⟩ :=
  Fin.ext (by simp [liftPermHead, Equiv.permCongr_apply, liftPermSucc])

private lemma liftPermHead_symm_succ {p : ℕ} (hp : 0 < p) (σ : Equiv.Perm (Fin (p - 1)))
    (j : Fin (p - 1)) :
    (liftPermHead hp σ).symm ⟨j.1 + 1, by omega⟩ = ⟨(σ.symm j).1 + 1, by omega⟩ :=
  (Equiv.symm_apply_eq _).mpr (by simpa using (liftPermHead_succ hp σ (σ.symm j)).symm)

private lemma exists_orth_conjTranspose_mulVec_eq_norm {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ,
      Uᴴ *ᵥ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m + 1)))‖ • Pi.single 0 1 := by
  let xL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  let H := Matrix.householder (Matrix.householderElimVec 0 xL)
  let s₀ : ℝ := if x 0 < 0 then 1 else -1
  have hs₀_sq : s₀ * s₀ = 1 := by
    dsimp only [s₀]
    split_ifs <;> norm_num
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal (Fin.cases s₀ (fun _ ↦ 1))
  have hD_mem : D ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin (m + 1)) (α := ℝ) with i
    cases i using Fin.cases <;> simp [hs₀_sq]
  refine ⟨H * D, Submonoid.mul_mem _ (Matrix.householder_mem_unitaryGroup _) hD_mem, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_householder, ← Matrix.mulVec_mulVec]
  have hHx : H *ᵥ x = Matrix.householderTarget 0 xL • Pi.single 0 1 := by
    simpa [H, xL, Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (Matrix.householder_householderElimVec_toEuclideanLin 0 xL)
  have hs_target : s₀ * Matrix.householderTarget 0 xL = ‖xL‖ := by
    rw [Matrix.householderTarget_def, Matrix.householderPhase_def]
    change s₀ * (-(if x 0 = 0 then (1 : ℝ) else x 0 / ‖x 0‖) * ‖xL‖) = ‖xL‖
    dsimp only [s₀]
    split_ifs with hlt heq heq2
    · exact absurd heq hlt.ne
    · rw [Real.norm_eq_abs, abs_of_neg hlt, div_neg_self heq]
      ring
    · ring
    · have hpos : 0 < x 0 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq2)
      rw [Real.norm_eq_abs, abs_of_pos hpos, div_self heq2]
      ring
  rw [hHx]
  ext i
  cases i using Fin.cases
  · simp [D, Matrix.mulVec_diagonal, hs_target, xL]
  · simp [D, Matrix.mulVec_diagonal]

private lemma norm_orth_mulVec {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (U *ᵥ v) : EuclideanSpace ℝ (Fin m))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖(WithLp.toLp 2 (U *ᵥ v) : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hdot : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
      calc (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = ((U *ᵥ v) ᵥ* U) ⬝ᵥ v :=
            Matrix.dotProduct_mulVec (U *ᵥ v) U v
        _ = (Uᵀ *ᵥ (U *ᵥ v)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
        _ = ((Uᵀ * U) *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = ((Uᴴ * U) *ᵥ v) ⬝ᵥ v := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = v ⬝ᵥ v := by rw [hUU, Matrix.one_mulVec]
    simpa only [dotProduct, sq] using hdot
  nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ v) : EuclideanSpace ℝ (Fin m)),
    norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))]

/-- **Sorted-diagonal column-pivoted QR factorization**: every full-row-rank real matrix
`A : Matrix (Fin n) (Fin p) ℝ` (`A.rank = n`, `n ≤ p`) admits an orthogonal matrix
`Q ∈ Matrix.unitaryGroup (Fin n) ℝ`, an upper-trapezoidal matrix `R : Matrix (Fin n) (Fin p) ℝ`,
and a column permutation `π : Equiv.Perm (Fin p)` such that `A = Q * R * (π.permMatrix ℝ)ᴴ` and
the diagonal entries `R j j` are strictly positive and monotonically decreasing (`Antitone`). -/
theorem exists_sorted_cpqr_factorization {n p : ℕ} (hnp : n ≤ p)
    (A : Matrix (Fin n) (Fin p) ℝ) (hrank : A.rank = n) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin n) ℝ,
      ∃ R : Matrix (Fin n) (Fin p) ℝ, ∃ π : Equiv.Perm (Fin p),
        R.IsUpperTrapezoidal ∧
        (∀ j : Fin n, 0 < R j (Fin.castLE hnp j)) ∧
        Antitone (fun j : Fin n ↦ R j (Fin.castLE hnp j)) ∧
        A = (Q : Matrix (Fin n) (Fin n) ℝ) * R * (π.permMatrix ℝ)ᴴ := by
  induction n generalizing p with
  | zero =>
    refine ⟨1, Submonoid.one_mem _, A, 1, ?_, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, by simp⟩
    rw [Matrix.isUpperTrapezoidal_iff]
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    have hp : 0 < p := by omega
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    let i0 : Fin (m + 1) := 0
    let c0 : Fin p := ⟨0, hp⟩
    let colNorm : Fin p → ℝ := fun j ↦
      ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ A i j) : EuclideanSpace ℝ (Fin (m + 1)))‖
    obtain ⟨j₀, -, hj₀_max⟩ :=
      Finset.exists_max_image Finset.univ colNorm Finset.univ_nonempty
    have hA_ne : A ≠ 0 := by
      intro h0
      rw [h0, Matrix.rank_zero] at hrank
      omega
    have hr₀_pos : 0 < colNorm j₀ := by
      obtain ⟨i₁, c₁, hic₁⟩ : ∃ i₁ c₁, A i₁ c₁ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hA_ne (Matrix.ext hall)
      have hc₁_pos : 0 < colNorm c₁ := by
        rw [norm_pos_iff]
        intro hvec
        exact hic₁ (congrFun (congrArg WithLp.ofLp hvec) i₁)
      exact lt_of_lt_of_le hc₁_pos (hj₀_max c₁ (Finset.mem_univ c₁))
    let r₀ : ℝ := colNorm j₀
    let σ₀ : Equiv.Perm (Fin p) := Equiv.swap c0 j₀
    let A₁ : Matrix (Fin (m + 1)) (Fin p) ℝ := A * σ₀.permMatrix ℝ
    have hA₁_col : ∀ j : Fin p, (fun i : Fin (m + 1) ↦ A₁ i j) = fun i ↦ A i (σ₀⁻¹ j) := by
      intro j
      ext i
      simp [A₁, Matrix.mul_permMatrix]
    have hA₁_col0 : (fun i : Fin (m + 1) ↦ A₁ i c0) = fun i ↦ A i j₀ := by
      rw [hA₁_col]
      ext i
      simp [σ₀]
    obtain ⟨U₀, hU₀, hU₀_col0⟩ := exists_orth_conjTranspose_mulVec_eq_norm (fun i ↦ A₁ i c0)
    have hU₀_inv : U₀ᴴ ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp hU₀
    let M : Matrix (Fin (m + 1)) (Fin p) ℝ := U₀ᴴ * A₁
    have hM_col0_vec : M *ᵥ Pi.single c0 1 = r₀ • Pi.single i0 1 := by
      have hcol : M *ᵥ Pi.single c0 1 = U₀ᴴ *ᵥ (fun i ↦ A₁ i c0) := by
        rw [show M = U₀ᴴ * A₁ from rfl, ← Matrix.mulVec_mulVec]
        congr 1
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, hU₀_col0]
      congr 1
      dsimp only [r₀, colNorm]
      rw [hA₁_col0]
    have hM_00 : M i0 c0 = r₀ := by
      have h0 := congrFun hM_col0_vec i0
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h0
    have hM_succ_0 : ∀ i : Fin m, M i.succ c0 = 0 := by
      intro i
      have hi := congrFun hM_col0_vec i.succ
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, i0] using hi
    have hU₀_det : IsUnit U₀ᴴ.det := by
      have hmul : U₀ᴴ.det * U₀.det = 1 := by
        rw [← Matrix.det_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU₀,
          Matrix.det_one]
      exact ⟨⟨U₀ᴴ.det, U₀.det, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
    have hσ₀_det : IsUnit (σ₀.permMatrix ℝ).det :=
      (Matrix.isUnit_permMatrix (R := ℝ) σ₀).map Matrix.detMonoidHom
    have hM_rank : M.rank = m + 1 := by
      change (U₀ᴴ * (A * σ₀.permMatrix ℝ)).rank = m + 1
      rw [Matrix.rank_mul_eq_right_of_isUnit_det U₀ᴴ (A * σ₀.permMatrix ℝ) hU₀_det,
        Matrix.rank_mul_eq_left_of_isUnit_det (σ₀.permMatrix ℝ) A hσ₀_det, hrank]
    let B : Matrix (Fin m) (Fin (p - 1)) ℝ :=
      Matrix.of fun i j ↦ M i.succ ⟨j.1 + 1, by omega⟩
    have hB_rank : B.rank = m := by
      have hM_surj : M.mulVec.Surjective :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr
          (hM_rank.trans (Fintype.card_fin (m + 1)).symm)
      refine (Matrix.mulVec_surjective_iff_rank_eq_card (M := B).mp (fun y ↦ ?_)).trans
        (Fintype.card_fin m)
      obtain ⟨x, hx⟩ := hM_surj (Fin.cases 0 y)
      refine ⟨fun j : Fin (p - 1) ↦ x ⟨j.1 + 1, by omega⟩, ?_⟩
      ext i
      have hxi : (M *ᵥ x) i.succ = y i := by rw [hx]; rfl
      rw [Matrix.mulVec, dotProduct, ← (finCongr (Nat.sub_add_cancel hp)).sum_comp,
        Fin.sum_univ_succ] at hxi
      have hfirst : M i.succ (finCongr (Nat.sub_add_cancel hp) 0) *
          x (finCongr (Nat.sub_add_cancel hp) 0) = 0 := by
        have h0 : finCongr (Nat.sub_add_cancel hp) 0 = c0 := Fin.ext rfl
        rw [h0, hM_succ_0 i, zero_mul]
      rw [hfirst, zero_add] at hxi
      have hsum : (∑ j : Fin (p - 1), M i.succ (finCongr (Nat.sub_add_cancel hp) j.succ) *
          x (finCongr (Nat.sub_add_cancel hp) j.succ)) =
          ∑ j : Fin (p - 1), B i j * x ⟨j.1 + 1, by omega⟩ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : finCongr (Nat.sub_add_cancel hp) j.succ = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
        rw [hidx]
        rfl
      rw [hsum] at hxi
      exact hxi
    have hB_col_le : ∀ j : Fin (p - 1),
        ‖(WithLp.toLp 2 (fun i : Fin m ↦ B i j) : EuclideanSpace ℝ (Fin m))‖ ≤ r₀ := by
      intro j
      let j' : Fin p := ⟨j.1 + 1, by omega⟩
      have hM_norm :
          ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ M i j') : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
            r₀ := by
        have hvec : (fun i : Fin (m + 1) ↦ M i j') = U₀ᴴ *ᵥ (fun i ↦ A₁ i j') := by
          ext i
          simp [M, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rw [hvec, norm_orth_mulVec hU₀_inv, hA₁_col]
        exact hj₀_max (σ₀⁻¹ j') (Finset.mem_univ _)
      have hB_sq :
          ‖(WithLp.toLp 2 (fun i : Fin m ↦ B i j) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
            ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ M i j') :
              EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [Real.norm_eq_abs, sq_abs]
        have hnonneg : 0 ≤ (M 0 j') ^ 2 := sq_nonneg _
        have htail : (∑ i : Fin m, B i j ^ 2) = ∑ i : Fin m, M i.succ j' ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rfl
        rw [htail]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m ↦ B i j) : EuclideanSpace ℝ (Fin m)),
        norm_nonneg (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ M i j') : EuclideanSpace ℝ (Fin (m + 1)))]
    have hmp1 : m ≤ p - 1 := by omega
    obtain ⟨Q₁, hQ₁, R₁, π₁, hR₁_trap, hR₁_pos, hR₁_anti, hB_eq⟩ := ih hmp1 B hB_rank
    let τ : Equiv.Perm (Fin p) := liftPermHead hp π₁
    let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U₀ * liftUnitaryOne Q₁
    let π : Equiv.Perm (Fin p) := τ * σ₀
    let R : Matrix (Fin (m + 1)) (Fin p) ℝ := (liftUnitaryOne Q₁)ᴴ * M * τ.permMatrix ℝ
    have hQ : Q ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ :=
      Submonoid.mul_mem _ hU₀ (liftUnitaryOne_mem_unitaryGroup hQ₁)
    have hR_col0 : ∀ i : Fin (m + 1), R i c0 = (r₀ • Pi.single i0 1) i := by
      intro i
      have hperm : τ.permMatrix ℝ *ᵥ Pi.single c0 1 = Pi.single c0 1 := by
        ext k
        have hmul : (τ.permMatrix ℝ *ᵥ Pi.single c0 1) k =
            (Pi.single (M := fun _ ↦ ℝ) c0 1) (τ k) := by
          simp [Matrix.mulVec, dotProduct]
        rw [hmul]
        by_cases hk : k = c0
        · subst hk
          have hτc0 : τ c0 = c0 := liftPermHead_zero hp π₁
          simp [hτc0]
        · have hτk : τ k ≠ c0 := fun h ↦ hk (τ.injective (h.trans (liftPermHead_zero hp π₁).symm))
          simp [hk, hτk]
      have hmul : R *ᵥ Pi.single c0 1 = (liftUnitaryOne Q₁)ᴴ *ᵥ (r₀ • Pi.single i0 1) := by
        dsimp only [R]
        rw [← Matrix.mulVec_mulVec, hperm, ← Matrix.mulVec_mulVec, hM_col0_vec]
      have hfix : (liftUnitaryOne Q₁)ᴴ *ᵥ (r₀ • Pi.single i0 1) = r₀ • Pi.single i0 1 := by
        rw [liftUnitaryOne_conjTranspose]
        ext k
        cases k using Fin.cases <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, i0]
      have hres := congrFun (hmul.trans hfix) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hres
    have hR_succ_succ : ∀ (i : Fin m) (j : Fin (p - 1)),
        R i.succ ⟨j.1 + 1, by omega⟩ = R₁ i j := by
      intro i j
      have hQ₁R₁ : Q₁ᴴ * B * π₁.permMatrix ℝ = R₁ := by
        calc Q₁ᴴ * B * π₁.permMatrix ℝ
            = Q₁ᴴ * (Q₁ * R₁ * (π₁.permMatrix ℝ)ᴴ) * π₁.permMatrix ℝ := by rw [hB_eq]
          _ = (Q₁ᴴ * Q₁) * R₁ * ((π₁.permMatrix ℝ)ᴴ * π₁.permMatrix ℝ) := by
              simp only [Matrix.mul_assoc]
          _ = (1 : Matrix (Fin m) (Fin m) ℝ) * R₁ *
                (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ) := by
              rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hQ₁,
                Matrix.conjTranspose_permMatrix_mul]
          _ = R₁ := by simp
      have hτ_inv : τ⁻¹ ⟨j.1 + 1, by omega⟩ = ⟨(π₁.symm j).1 + 1, by omega⟩ :=
        liftPermHead_symm_succ hp π₁ j
      dsimp only [R]
      rw [← hQ₁R₁, Matrix.mul_permMatrix, Matrix.mul_permMatrix]
      simp only [liftUnitaryOne_conjTranspose, Matrix.submatrix_apply, id_eq, hτ_inv,
        Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
        liftUnitaryOne_succ_zero, zero_mul, zero_add, liftUnitaryOne_succ_succ]
      rfl
    have hR_trap : R.IsUpperTrapezoidal := by
      rw [Matrix.isUpperTrapezoidal_iff]
      intro i j hji
      cases i using Fin.cases with
      | zero => simp at hji
      | succ i' =>
        by_cases hj0 : j.1 = 0
        · have hj_eq : j = c0 := Fin.ext hj0
          rw [hj_eq, hR_col0]
          simp [i0]
        · let j' : Fin (p - 1) := ⟨j.1 - 1, by omega⟩
          have hj_eq : j = ⟨j'.1 + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
          rw [hj_eq, hR_succ_succ]
          refine Matrix.isUpperTrapezoidal_iff.mp hR₁_trap i' j' ?_
          simp only [Fin.val_succ] at hji
          dsimp [j']
          omega
    have hR_diag0 : R (0 : Fin (m + 1)) (Fin.castLE hnp (0 : Fin (m + 1))) = r₀ := by
      have hc : Fin.castLE hnp (0 : Fin (m + 1)) = c0 := Fin.ext rfl
      rw [hc, hR_col0]
      simp [i0]
    have hR_diag_succ : ∀ i : Fin m,
        R i.succ (Fin.castLE hnp i.succ) = R₁ i (Fin.castLE hmp1 i) := by
      intro i
      have hc : Fin.castLE hnp i.succ = ⟨(Fin.castLE hmp1 i).1 + 1, by omega⟩ := Fin.ext rfl
      rw [hc, hR_succ_succ]
    have hR_pos : ∀ j : Fin (m + 1), 0 < R j (Fin.castLE hnp j) := by
      intro j
      cases j using Fin.cases with
      | zero => rw [hR_diag0]; exact hr₀_pos
      | succ i => rw [hR_diag_succ]; exact hR₁_pos i
    have hR_anti : Antitone (fun j : Fin (m + 1) ↦ R j (Fin.castLE hnp j)) := by
      intro j₁ j₂ hle
      cases j₁ using Fin.cases with
      | zero =>
        cases j₂ using Fin.cases with
        | zero => exact le_rfl
        | succ i₂ =>
          dsimp only
          rw [hR_diag0, hR_diag_succ]
          have hm : 0 < m := Nat.zero_lt_of_lt i₂.2
          let z : Fin m := ⟨0, hm⟩
          have hstep1 : R₁ i₂ (Fin.castLE hmp1 i₂) ≤ R₁ z (Fin.castLE hmp1 z) :=
            hR₁_anti (Nat.zero_le _)
          have hstep2 : R₁ z (Fin.castLE hmp1 z) ≤ r₀ := by
            let c₁ : Fin (p - 1) := Fin.castLE hmp1 z
            have hR₁_col0 : ‖(WithLp.toLp 2 (fun i : Fin m ↦ R₁ i c₁) :
                EuclideanSpace ℝ (Fin m))‖ = R₁ z c₁ := by
              have hsq : ‖(WithLp.toLp 2 (fun i : Fin m ↦ R₁ i c₁) :
                  EuclideanSpace ℝ (Fin m))‖ ^ 2 = R₁ z c₁ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                simp only [Real.norm_eq_abs, sq_abs]
                rw [Finset.sum_eq_single z]
                · intro i _ hiz
                  have hlt : c₁.1 < i.1 := by
                    have hne : i.1 ≠ 0 := fun h0 ↦ hiz (Fin.ext h0)
                    dsimp [c₁, z]
                    omega
                  rw [Matrix.isUpperTrapezoidal_iff.mp hR₁_trap i c₁ hlt, sq, zero_mul]
                · exact fun h ↦ absurd (Finset.mem_univ z) h
              nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m ↦ R₁ i c₁) :
                EuclideanSpace ℝ (Fin m)), hR₁_pos z]
            have hQR₁_col : (fun i : Fin m ↦ (Q₁ * R₁) i c₁) =
                fun i ↦ B i (π₁⁻¹ c₁) := by
              have hQR₁ : Q₁ * R₁ = B * π₁.permMatrix ℝ := by
                rw [hB_eq, Matrix.mul_assoc, Matrix.conjTranspose_permMatrix_mul, Matrix.mul_one]
              ext i
              rw [hQR₁, Matrix.mul_permMatrix, Matrix.submatrix_apply, id_eq]
            have hnorm_eq : ‖(WithLp.toLp 2 (fun i : Fin m ↦ R₁ i c₁) :
                EuclideanSpace ℝ (Fin m))‖ =
                ‖(WithLp.toLp 2 (fun i : Fin m ↦ B i (π₁⁻¹ c₁)) :
                EuclideanSpace ℝ (Fin m))‖ := by
              rw [← hQR₁_col]
              have hmulv : (fun i : Fin m ↦ (Q₁ * R₁) i c₁) = Q₁ *ᵥ (fun i ↦ R₁ i c₁) := by
                ext i
                simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
              rw [hmulv, norm_orth_mulVec hQ₁]
            rw [← hR₁_col0, hnorm_eq]
            exact hB_col_le (π₁⁻¹ c₁)
          exact hstep1.trans hstep2
      | succ i₁ =>
        cases j₂ using Fin.cases with
        | zero => exact absurd hle (Nat.not_succ_le_zero _)
        | succ i₂ =>
          dsimp only
          rw [hR_diag_succ, hR_diag_succ]
          exact hR₁_anti (Nat.succ_le_succ_iff.mp hle)
    have hA_eq : A = Q * R * (π.permMatrix ℝ)ᴴ := by
      have hQR : Q * R = A * π.permMatrix ℝ := by
        calc Q * R
            = (U₀ * liftUnitaryOne Q₁) * ((liftUnitaryOne Q₁)ᴴ * M * τ.permMatrix ℝ) := rfl
          _ = U₀ * ((liftUnitaryOne Q₁ * (liftUnitaryOne Q₁)ᴴ) * M) * τ.permMatrix ℝ := by
              simp only [Matrix.mul_assoc]
          _ = (U₀ * M) * τ.permMatrix ℝ := by
              rw [← Matrix.star_eq_conjTranspose,
                Matrix.mem_unitaryGroup_iff.mp (liftUnitaryOne_mem_unitaryGroup hQ₁),
                Matrix.one_mul]
          _ = ((U₀ * U₀ᴴ) * A₁) * τ.permMatrix ℝ := by simp only [M, Matrix.mul_assoc]
          _ = A * (σ₀.permMatrix ℝ * τ.permMatrix ℝ) := by
              rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU₀,
                Matrix.one_mul]
              dsimp only [A₁]
              rw [Matrix.mul_assoc]
          _ = A * π.permMatrix ℝ := by rw [← Matrix.permMatrix_mul]
      calc A = A * (π.permMatrix ℝ * (π.permMatrix ℝ)ᴴ) := by
            rw [Matrix.permMatrix_mul_conjTranspose, Matrix.mul_one]
        _ = (A * π.permMatrix ℝ) * (π.permMatrix ℝ)ᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = Q * R * (π.permMatrix ℝ)ᴴ := by rw [← hQR]
    exact ⟨Q, hQ, R, π, hR_trap, hR_pos, hR_anti, hA_eq⟩

private lemma partialCholeskyFactor_eq {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    partialCholeskyFactor hnp G₁₁ G₂₁ =
      (Matrix.fromRows G₁₁.1 G₂₁).submatrix (splitEquiv hnp).symm id := by
  let L₁ : PosDiagLowerTriangular p :=
    ⟨1, fun _ _ hij ↦ Matrix.one_apply_ne (Fin.ne_of_lt (OrderDual.toDual_lt_toDual.1 hij)),
      fun _ ↦ by simp⟩
  have hG := inv_cholesky_mul_partialCholeskyFactor hnp G₁₁ G₂₁ L₁
  dsimp only at hG
  have hL₁_blocks :
      assembleBlocks hnp (lowerBlock₁₁ hnp L₁).1 0 (lowerBlock₂₁ hnp L₁)
        (lowerBlock₂₂ hnp L₁).1 =
      assembleBlocks hnp (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 1 := by
    rw [← eq_assembleBlocks_lowerBlocks hnp L₁, assembleBlocks_one]
  have hL₁_inv : L₁.1⁻¹ = 1 := inv_one
  have hL₁₁ : (lowerBlock₁₁ hnp L₁).1 = 1 := by
    have h := congrArg (block₁₁ hnp) hL₁_blocks
    simpa using h
  have hL₂₁ : lowerBlock₂₁ hnp L₁ = 0 := by
    have h := congrArg (block₂₁ hnp) hL₁_blocks
    simpa using h
  have hL₂₂ : (lowerBlock₂₂ hnp L₁).1 = 1 := by
    have h := congrArg (block₂₂ hnp) hL₁_blocks
    simpa using h
  simp only [hL₁_inv, hL₁₁, hL₂₁, hL₂₂, inv_one, Matrix.one_mul, Matrix.zero_mul, sub_zero] at hG
  exact hG

/-- **Pivoted partial Cholesky factorization of `Xᵀ`** (Section 2.4): for any `p × n` real data
matrix `X` (`n ≤ p`) of full column rank `X.rank = n`, there exist a `p × p` permutation `π`, an
`n × n` orthogonal matrix `Q ∈ Matrix.unitaryGroup (Fin n) ℝ`, and a partial Cholesky factor
`H = [H₁₁; H₂₁]` with positive decreasing diagonal entries `H₁₁(1,1) ≥ ⋯ ≥ H₁₁(n,n) > 0` such
that `Xᵀ Π = Q Hᵀ` and `(Πᵀ X)(Xᵀ Π) = H Hᵀ`. -/
theorem exists_pivoted_partialCholeskyFactor {n p : ℕ} (hnp : n ≤ p)
    (X : Matrix (Fin p) (Fin n) ℝ) (hrank : X.rank = n) :
    ∃ (π : Equiv.Perm (Fin p)) (Q : Matrix (Fin n) (Fin n) ℝ)
      (H₁₁ : PosDiagLowerTriangular n) (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ),
      Q ∈ Matrix.unitaryGroup (Fin n) ℝ ∧
      Antitone (fun j : Fin n ↦ H₁₁.1 j j) ∧
      Xᵀ * π.permMatrix ℝ = Q * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ ∧
      (π.permMatrix ℝ)ᵀ * (X * Xᵀ) * π.permMatrix ℝ =
        partialCholeskyFactor hnp H₁₁ H₂₁ * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by
  have hXT_rank : Xᵀ.rank = n := (Matrix.rank_transpose X).trans hrank
  obtain ⟨Q, hQ, R, π, hR_trap, hR_pos, hR_anti, hXT_eq⟩ :=
    exists_sorted_cpqr_factorization hnp Xᵀ hXT_rank
  let H₁₁ : PosDiagLowerTriangular n :=
    ⟨(R.submatrix id (Fin.castLE hnp))ᵀ,
      fun i j hij ↦ by
        have hij_lt : i.1 < j.1 := OrderDual.toDual_lt_toDual.1 hij
        exact Matrix.isUpperTrapezoidal_iff.mp hR_trap j (Fin.castLE hnp i) hij_lt,
      fun j ↦ hR_pos j⟩
  let H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ :=
    (R.submatrix id (fun k : Fin (p - n) ↦ ⟨n + k.1, by omega⟩))ᵀ
  have hH_transpose : (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ = R := by
    ext j c
    rw [Matrix.transpose_apply, partialCholeskyFactor_eq]
    simp only [Matrix.submatrix_apply, id_eq]
    rcases hc : (splitEquiv hnp).symm c with i | k
    · have hc_eq : c = Fin.castLE hnp i := by
        have h1 := (Equiv.symm_apply_eq (splitEquiv hnp)).mp hc
        rwa [splitEquiv_apply_inl] at h1
      subst hc_eq
      rfl
    · have hc_eq : c = ⟨n + k.1, by omega⟩ := by
        have h1 := (Equiv.symm_apply_eq (splitEquiv hnp)).mp hc
        rwa [splitEquiv_apply_inr] at h1
      subst hc_eq
      rfl
  have hXTP : Xᵀ * π.permMatrix ℝ = Q * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by
    calc Xᵀ * π.permMatrix ℝ
        = (Q * R * (π.permMatrix ℝ)ᴴ) * π.permMatrix ℝ := by rw [hXT_eq]
      _ = Q * R * ((π.permMatrix ℝ)ᴴ * π.permMatrix ℝ) := Matrix.mul_assoc _ _ _
      _ = Q * R := by rw [Matrix.conjTranspose_permMatrix_mul, Matrix.mul_one]
      _ = Q * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by rw [hH_transpose]
  have hPTX : (π.permMatrix ℝ)ᵀ * X = partialCholeskyFactor hnp H₁₁ H₂₁ * Qᵀ := by
    have htr := congrArg Matrix.transpose hXTP
    simpa [Matrix.transpose_mul] using htr
  have hQQ : Qᴴ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hYYT : (π.permMatrix ℝ)ᵀ * (X * Xᵀ) * π.permMatrix ℝ =
      partialCholeskyFactor hnp H₁₁ H₂₁ * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by
    calc (π.permMatrix ℝ)ᵀ * (X * Xᵀ) * π.permMatrix ℝ
        = ((π.permMatrix ℝ)ᵀ * X) * (Xᵀ * π.permMatrix ℝ) := by simp only [Matrix.mul_assoc]
      _ = (partialCholeskyFactor hnp H₁₁ H₂₁ * Qᵀ) *
            (Q * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ) := by rw [hPTX, hXTP]
      _ = partialCholeskyFactor hnp H₁₁ H₂₁ * (Qᵀ * Q) *
            (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by simp only [Matrix.mul_assoc]
      _ = partialCholeskyFactor hnp H₁₁ H₂₁ * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hQQ, Matrix.mul_one]
  exact ⟨π, Q, H₁₁, H₂₁, hQ, hR_anti, hXTP, hYYT⟩

end SortedCPQR

/-! ### 2. Automatic Regularization Parameters and Practical Estimator (Equations (17)–(18)) -/

section PracticalScheme

/-- Automatic lower-right Cholesky diagonal parameter `α = H₁₁(n, n)` (equation (17)). -/
def practicalAlpha {n : ℕ} (hn : 0 < n) (H₁₁ : PosDiagLowerTriangular n) : ℝ :=
  H₁₁.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Definitional unfolding of `practicalAlpha`. -/
theorem practicalAlpha_def {n : ℕ} (hn : 0 < n) (H₁₁ : PosDiagLowerTriangular n) :
    practicalAlpha hn H₁₁ =
      H₁₁.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [practicalAlpha]

/-- Positivity of `α = H₁₁(n, n)` (equation (17)). -/
theorem practicalAlpha_pos {n : ℕ} (hn : 0 < n) (H₁₁ : PosDiagLowerTriangular n) :
    0 < practicalAlpha hn H₁₁ :=
  H₁₁.2.2 _

/-- When the diagonal of `H₁₁` is monotonically decreasing (`Antitone`), `α = H₁₁(n, n)` is bounded
above by every leading diagonal entry `H₁₁(j, j)` (equation (17)). -/
theorem practicalAlpha_le_diag {n : ℕ} (hn : 0 < n) (H₁₁ : PosDiagLowerTriangular n)
    (hanti : Antitone (fun j : Fin n ↦ H₁₁.1 j j)) (j : Fin n) :
    practicalAlpha hn H₁₁ ≤ H₁₁.1 j j :=
  hanti (Nat.le_sub_one_of_lt j.2)

/-- Automatic lower-right diagonal weight `β = (p - n + 1)⁻¹` (equation (18)). -/
def practicalBeta (n p : ℕ) : ℝ :=
  ((p - n + 1 : ℕ) : ℝ)⁻¹

/-- Definitional unfolding of `practicalBeta`. -/
theorem practicalBeta_def (n p : ℕ) :
    practicalBeta n p = ((p - n + 1 : ℕ) : ℝ)⁻¹ := by
  rw [practicalBeta]

/-- Positivity of `β = (p - n + 1)⁻¹` (equation (18)). -/
theorem practicalBeta_pos (n p : ℕ) : 0 < practicalBeta n p := by
  rw [practicalBeta_def, inv_pos]
  exact Nat.cast_pos.mpr (Nat.succ_pos _)

/-- Leading `n` diagonal weights `d_j = (p + n - 2j - 1)⁻¹` for `j : Fin n` (0-indexed form of
`d_j = (p + n - 2j + 1)⁻¹` in Section 2.4). -/
def practicalDiag₁ (n p : ℕ) (j : Fin n) : ℝ :=
  ((p + n - 2 * j.1 - 1 : ℕ) : ℝ)⁻¹

/-- Definitional unfolding of `practicalDiag₁`. -/
theorem practicalDiag₁_def (n p : ℕ) (j : Fin n) :
    practicalDiag₁ n p j = ((p + n - 2 * j.1 - 1 : ℕ) : ℝ)⁻¹ := by
  rw [practicalDiag₁]

/-- Positivity of the leading diagonal weights `practicalDiag₁ n p j` whenever `n ≤ p`. -/
theorem practicalDiag₁_pos {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    0 < practicalDiag₁ n p j := by
  rw [practicalDiag₁_def, inv_pos]
  exact Nat.cast_pos.mpr (by have := j.2; omega)

/-- The lower-right weight `β = (p - n + 1)⁻¹` equals the `n`-th leading weight `d_n`
(Section 2.4). -/
theorem practicalBeta_eq_last_weight {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    practicalBeta n p = practicalDiag₁ n p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [practicalBeta_def, practicalDiag₁_def]
  dsimp only
  congr 2
  omega

/-- Full `p`-dimensional diagonal weight vector `d = (d₁, ..., d_n, β, ..., β)` of the practical
covariance estimator (equation (18)). -/
def practicalDiag (n p : ℕ) : Fin p → ℝ :=
  fun i ↦ if hi : i.1 < n then practicalDiag₁ n p ⟨i.1, hi⟩ else practicalBeta n p

/-- Definitional unfolding of `practicalDiag`. -/
theorem practicalDiag_def (n p : ℕ) :
    practicalDiag n p =
      fun i ↦ if hi : i.1 < n then practicalDiag₁ n p ⟨i.1, hi⟩ else practicalBeta n p :=
  funext fun i ↦ by rw [practicalDiag]

@[simp]
theorem practicalDiag_apply_castLE {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    practicalDiag n p (Fin.castLE hnp j) = practicalDiag₁ n p j := by
  simp [practicalDiag_def, j.2]

@[simp]
theorem practicalDiag_apply_add {n p : ℕ} (k : Fin (p - n)) (hk : n + k.1 < p) :
    practicalDiag n p ⟨n + k.1, hk⟩ = practicalBeta n p := by
  simp [practicalDiag_def]

/-- Positivity of every entry of `practicalDiag n p` when `n ≤ p`. -/
theorem practicalDiag_pos {n p : ℕ} (hnp : n ≤ p) (i : Fin p) :
    0 < practicalDiag n p i := by
  rw [practicalDiag_def]
  by_cases hi : i.1 < n
  · simpa [hi] using practicalDiag₁_pos hnp ⟨i.1, hi⟩
  · simpa [hi] using practicalBeta_pos n p

/-- Lower-right `(p - n) × (p - n)` scalar fill block `α I_{p-n}` with `α = H₁₁(n, n) > 0`
(equation (17)). -/
def practicalLowerTail {n p : ℕ} (hn : 0 < n) (H₁₁ : PosDiagLowerTriangular n) :
    PosDiagLowerTriangular (p - n) :=
  ⟨practicalAlpha hn H₁₁ • (1 : Matrix (Fin (p - n)) (Fin (p - n)) ℝ),
    fun i j hij ↦ by
      have hne : i ≠ j := ne_of_lt (OrderDual.toDual_lt_toDual.1 hij)
      simp [hne],
    fun _ ↦ by simpa using practicalAlpha_pos hn H₁₁⟩

@[simp]
theorem practicalLowerTail_coe {n p : ℕ} (hn : 0 < n) (H₁₁ : PosDiagLowerTriangular n) :
    (practicalLowerTail (p := p) hn H₁₁).1 =
      practicalAlpha hn H₁₁ • (1 : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) := by
  rw [practicalLowerTail]

/-- Augmented `p × p` lower-triangular Cholesky factor `H̃ = [H₁₁ 0; H₂₁ α I_{p-n}]`
(equation (17)). -/
def practicalAugmentedFactor {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    PosDiagLowerTriangular p :=
  augmentedCholeskyFactor hnp H₁₁ H₂₁ (practicalLowerTail hn H₁₁)

@[simp]
theorem practicalAugmentedFactor_coe {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    (practicalAugmentedFactor hn hnp H₁₁ H₂₁).1 =
      assembleBlocks hnp H₁₁.1 0 H₂₁
        (practicalAlpha hn H₁₁ • (1 : Matrix (Fin (p - n)) (Fin (p - n)) ℝ)) :=
  augmentedCholeskyFactor_coe hnp H₁₁ H₂₁ (practicalLowerTail hn H₁₁)

private lemma assembleBlocks_apply_inl_inl {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ) (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ)
    (i j : Fin n) :
    assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂ (splitEquiv hnp (Sum.inl i))
      (splitEquiv hnp (Sum.inl j)) = A₁₁ i j := by
  have h := congrFun (congrFun (assembleBlocks_submatrix hnp A₁₁ A₁₂ A₂₁ A₂₂)
    (Sum.inl i)) (Sum.inl j)
  simpa using h

private lemma assembleBlocks_apply_inl_inr {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ) (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ)
    (i : Fin n) (k : Fin (p - n)) :
    assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂ (splitEquiv hnp (Sum.inl i))
      (splitEquiv hnp (Sum.inr k)) = A₁₂ i k := by
  have h := congrFun (congrFun (assembleBlocks_submatrix hnp A₁₁ A₁₂ A₂₁ A₂₂)
    (Sum.inl i)) (Sum.inr k)
  simpa using h

private lemma assembleBlocks_apply_inr_inl {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ) (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ)
    (k : Fin (p - n)) (j : Fin n) :
    assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂ (splitEquiv hnp (Sum.inr k))
      (splitEquiv hnp (Sum.inl j)) = A₂₁ k j := by
  have h := congrFun (congrFun (assembleBlocks_submatrix hnp A₁₁ A₁₂ A₂₁ A₂₂)
    (Sum.inr k)) (Sum.inl j)
  simpa using h

private lemma assembleBlocks_apply_inr_inr {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ) (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ)
    (k₁ k₂ : Fin (p - n)) :
    assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂ (splitEquiv hnp (Sum.inr k₁))
      (splitEquiv hnp (Sum.inr k₂)) = A₂₂ k₁ k₂ := by
  have h := congrFun (congrFun (assembleBlocks_submatrix hnp A₁₁ A₁₂ A₂₁ A₂₂)
    (Sum.inr k₁)) (Sum.inr k₂)
  simpa using h

/-- When the diagonal of `H₁₁` is monotonically decreasing (`Antitone`), all `p` diagonal entries
of the augmented factor `H̃ = [H₁₁ 0; H₂₁ α I_{p-n}]` are monotonically decreasing
(equation (17)). -/
theorem practicalAugmentedFactor_diag_antitone {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (hanti : Antitone (fun j : Fin n ↦ H₁₁.1 j j)) :
    Antitone (fun i : Fin p ↦ (practicalAugmentedFactor hn hnp H₁₁ H₂₁).1 i i) := by
  have hdiag_lt : ∀ (i : Fin p) (hi : i.1 < n),
      (practicalAugmentedFactor hn hnp H₁₁ H₂₁).1 i i =
        H₁₁.1 ⟨i.1, hi⟩ ⟨i.1, hi⟩ := by
    intro i hi
    have hi_eq : i = splitEquiv hnp (Sum.inl ⟨i.1, hi⟩) :=
      Fin.ext (by simp [splitEquiv_apply_inl])
    conv_lhs => rw [hi_eq]
    rw [practicalAugmentedFactor_coe, assembleBlocks_apply_inl_inl]
  have hdiag_ge : ∀ (i : Fin p) (hi : ¬ i.1 < n),
      (practicalAugmentedFactor hn hnp H₁₁ H₂₁).1 i i = practicalAlpha hn H₁₁ := by
    intro i hi
    have hi_eq : i = splitEquiv hnp (Sum.inr ⟨i.1 - n, by omega⟩) :=
      Fin.ext (by simp [splitEquiv_apply_inr]; omega)
    conv_lhs => rw [hi_eq]
    rw [practicalAugmentedFactor_coe, assembleBlocks_apply_inr_inr]
    simp
  intro i₁ i₂ hle
  dsimp only
  by_cases h₁ : i₁.1 < n
  · by_cases h₂ : i₂.1 < n
    · rw [hdiag_lt i₁ h₁, hdiag_lt i₂ h₂]
      exact hanti hle
    · rw [hdiag_lt i₁ h₁, hdiag_ge i₂ h₂]
      exact practicalAlpha_le_diag hn H₁₁ hanti ⟨i₁.1, h₁⟩
  · have h₂ : ¬ i₂.1 < n := by omega
    rw [hdiag_ge i₁ h₁, hdiag_ge i₂ h₂]

/-- Practical regularized Cholesky covariance estimator `Σ̂ = Π H̃ D H̃ᵀ Πᵀ` with
`H̃ = [H₁₁ 0; H₂₁ α I_{p-n}]` and `D = diag(d₁, ..., d_n, β, ..., β)` (equation (18), using the
transposed right Cholesky factor `H̃ᵀ` to restore symmetry). -/
def practicalCovEstimator {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (π : Equiv.Perm (Fin p))
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  π.permMatrix ℝ *
    augmentedCholeskyEstimator hnp H₁₁ H₂₁ (practicalLowerTail hn H₁₁) (practicalDiag n p) *
    (π.permMatrix ℝ)ᵀ

/-- Definitional unfolding of `practicalCovEstimator`. -/
theorem practicalCovEstimator_def {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (π : Equiv.Perm (Fin p))
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    practicalCovEstimator hn hnp π H₁₁ H₂₁ =
      π.permMatrix ℝ *
        augmentedCholeskyEstimator hnp H₁₁ H₂₁ (practicalLowerTail hn H₁₁) (practicalDiag n p) *
        (π.permMatrix ℝ)ᵀ := by
  rw [practicalCovEstimator]

/-- Symmetric positive definiteness of the practical covariance estimator `Σ̂` for all `0 < n ≤ p`
(equation (18)). -/
theorem practicalCovEstimator_posDef {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (π : Equiv.Perm (Fin p))
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    (practicalCovEstimator hn hnp π H₁₁ H₂₁).PosDef := by
  have hY : (augmentedCholeskyEstimator hnp H₁₁ H₂₁
      (practicalLowerTail hn H₁₁) (practicalDiag n p)).PosDef :=
    augmentedCholeskyEstimator_posDef hnp H₁₁ H₂₁
      (practicalLowerTail hn H₁₁) (practicalDiag_pos hnp)
  simpa only [practicalCovEstimator_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hY.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit (Matrix.isUnit_permMatrix π))

/-- Symmetry of the practical covariance estimator `Σ̂` (equation (18)). -/
theorem practicalCovEstimator_symm {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (π : Equiv.Perm (Fin p))
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    (practicalCovEstimator hn hnp π H₁₁ H₂₁).IsSymm :=
  (practicalCovEstimator_posDef hn hnp π H₁₁ H₂₁).1

/-- Closed-form determinant of the practical covariance estimator `Σ̂` (equation (18)). -/
theorem det_practicalCovEstimator {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (π : Equiv.Perm (Fin p))
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    (practicalCovEstimator hn hnp π H₁₁ H₂₁).det =
      (∏ j : Fin n, H₁₁.1 j j ^ 2) * (practicalAlpha hn H₁₁ ^ 2) ^ (p - n) *
        ((∏ j : Fin n, practicalDiag₁ n p j) * practicalBeta n p ^ (p - n)) := by
  have hP_det : (π.permMatrix ℝ).det * (π.permMatrix ℝ)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.permMatrix_mul_conjTranspose, Matrix.det_one]
  have htail_prod :
      (∏ k : Fin (p - n), (practicalLowerTail hn H₁₁).1 k k ^ 2) =
        (practicalAlpha hn H₁₁ ^ 2) ^ (p - n) := by
    simp [Finset.prod_const, Finset.card_univ]
  have hdiag_prod :
      (∏ i : Fin p, practicalDiag n p i) =
        (∏ j : Fin n, practicalDiag₁ n p j) * practicalBeta n p ^ (p - n) := by
    rw [← Equiv.prod_comp (splitEquiv hnp), Fintype.prod_sum_type]
    simp [Finset.prod_const, Finset.card_univ]
  rw [practicalCovEstimator_def, Matrix.det_mul, Matrix.det_mul,
    mul_comm (π.permMatrix ℝ).det, mul_assoc, hP_det, mul_one,
    det_augmentedCholeskyEstimator, htail_prod, hdiag_prod]

/-- Stein-loss congruence invariance of the practical covariance estimator under the data row
permutation `Π`: `L(Π Σ̂_Y Πᵀ, Σ) = L(Σ̂_Y, Πᵀ Σ Π)`. -/
theorem steinLoss_practicalCovEstimator {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (π : Equiv.Perm (Fin p))
    (H₁₁ : PosDiagLowerTriangular n)
    (H₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Cov : Matrix (Fin p) (Fin p) ℝ) :
    steinLoss (practicalCovEstimator hn hnp π H₁₁ H₂₁) Cov =
      steinLoss (augmentedCholeskyEstimator hnp H₁₁ H₂₁
        (practicalLowerTail hn H₁₁) (practicalDiag n p))
        ((π.permMatrix ℝ)ᵀ * Cov * π.permMatrix ℝ) := by
  let P := π.permMatrix ℝ
  have hPPT : P * Pᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.permMatrix_mul_conjTranspose π
  have hP_unit : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp (Matrix.isUnit_permMatrix π)
  have hCov : Cov = P * (Pᵀ * Cov * P) * Pᵀ := by
    calc Cov = (P * Pᵀ) * Cov * (P * Pᵀ) := by rw [hPPT, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Pᵀ * Cov * P) * Pᵀ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [practicalCovEstimator_def, hCov]
  exact steinLoss_congruence hP_unit _ _

end PracticalScheme

/-! ### 3. Intended-Domain `3 × 2` Witness and Equation (18) Symmetry Counterexample -/

section WitnessAndErratum

private lemma permMatrix_conj_apply {p : ℕ} (π : Equiv.Perm (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    (π.permMatrix ℝ * A * (π.permMatrix ℝ)ᵀ) i j = A (π i) (π j) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.permMatrix_mul_eq_submatrix,
    Matrix.mul_conjTranspose_permMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply,
    id_eq, id_eq]

/-- Intended-domain `3 × 2` (`n = 2`, `p = 3`) witness for the pivoted partial Cholesky
factorization and practical regularized Cholesky covariance estimator (equations (17)–(18)):
for the full-column-rank data matrix `X = [[0, 1], [3, 0], [4, 3]]` and nontrivial row pivot
`π = Equiv.swap 0 2`, the pivoted partial Cholesky factor `H = [H₁₁; H₂₁]` has strictly decreasing
positive diagonal `5 > 9 / 5 > 0`, `α = 9 / 5`, `β = 1 / 2`, explicit rational entries for
`practicalCovEstimator`, and is symmetric positive definite with determinant `6561 / 400`. -/
theorem practicalCovEstimator_witness_three_two :
    let hn : 0 < (2 : ℕ) := by decide
    let hnp : (2 : ℕ) ≤ 3 := by decide
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 1], ![3, 0], ![4, 3]]
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4 / 5, 3 / 5], ![3 / 5, -(4 / 5)]]
    let H₁₁ : PosDiagLowerTriangular 2 :=
      ⟨Matrix.of ![![5, 0], ![12 / 5, 9 / 5]],
        by
          intro i j hij
          have hij' : i.1 < j.1 := OrderDual.toDual_lt_toDual.1 hij
          fin_cases i <;> fin_cases j <;> simp_all,
        by
          intro j
          fin_cases j <;> norm_num⟩
    let H₂₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3 / 5, -(4 / 5)]]
    X.rank = 2 ∧
      π ≠ 1 ∧
      Q ∈ Matrix.unitaryGroup (Fin 2) ℝ ∧
      H₁₁.1 0 0 > H₁₁.1 1 1 ∧
      Xᵀ * π.permMatrix ℝ = Q * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ ∧
      (π.permMatrix ℝ)ᵀ * (X * Xᵀ) * π.permMatrix ℝ =
        partialCholeskyFactor hnp H₁₁ H₂₁ * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ ∧
      practicalAlpha hn H₁₁ = 9 / 5 ∧
      practicalBeta 2 3 = 1 / 2 ∧
      practicalCovEstimator hn hnp π H₁₁ H₂₁ =
        Matrix.of ![![203 / 100, -(9 / 25), 3 / 4],
                    ![-(9 / 25), 153 / 50, 3],
                    ![3 / 4, 3, 25 / 4]] ∧
      (practicalCovEstimator hn hnp π H₁₁ H₂₁).PosDef ∧
      (practicalCovEstimator hn hnp π H₁₁ H₂₁).det = 6561 / 400 := by
  intro hn hnp X π Q H₁₁ H₂₁
  have hX_rank : X.rank = 2 := by
    have hinj : Function.Injective X.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hπ : π ≠ 1 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp [π] at h0
  have hQ : Q ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply] <;> norm_num
  have hdiag : H₁₁.1 0 0 > H₁₁.1 1 1 := by
    simp only [H₁₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h0 : (0 : Fin 3) = splitEquiv hnp (Sum.inl 0) := by
    rw [splitEquiv_apply_inl]; rfl
  have h1 : (1 : Fin 3) = splitEquiv hnp (Sum.inl 1) := by
    rw [splitEquiv_apply_inl]; rfl
  have h2 : (2 : Fin 3) = splitEquiv hnp (Sum.inr 0) := by
    rw [splitEquiv_apply_inr]; rfl
  have hπ0 : π 0 = 2 := by decide
  have hπ1 : π 1 = 1 := by decide
  have hπ2 : π 2 = 0 := by decide
  have hH_entries :
      partialCholeskyFactor hnp H₁₁ H₂₁ 0 0 = 5 ∧
      partialCholeskyFactor hnp H₁₁ H₂₁ 0 1 = 0 ∧
      partialCholeskyFactor hnp H₁₁ H₂₁ 1 0 = 12 / 5 ∧
      partialCholeskyFactor hnp H₁₁ H₂₁ 1 1 = 9 / 5 ∧
      partialCholeskyFactor hnp H₁₁ H₂₁ 2 0 = 3 / 5 ∧
      partialCholeskyFactor hnp H₁₁ H₂₁ 2 1 = -(4 / 5) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, partialCholeskyFactor_eq]; simp [H₁₁]
    · rw [h0, partialCholeskyFactor_eq]; simp [H₁₁]
    · rw [h1, partialCholeskyFactor_eq]; simp [H₁₁]
    · rw [h1, partialCholeskyFactor_eq]; simp [H₁₁]
    · rw [h2, partialCholeskyFactor_eq]; simp [H₂₁]
    · rw [h2, partialCholeskyFactor_eq]; simp [H₂₁]
  have hXTP : Xᵀ * π.permMatrix ℝ = Q * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by
    rw [Matrix.mul_permMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, π, Q, Matrix.mul_apply, hH_entries, Equiv.swap_apply_def] <;>
      norm_num
  have hYYT : (π.permMatrix ℝ)ᵀ * (X * Xᵀ) * π.permMatrix ℝ =
      partialCholeskyFactor hnp H₁₁ H₂₁ * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by
    have hPTX : (π.permMatrix ℝ)ᵀ * X = partialCholeskyFactor hnp H₁₁ H₂₁ * Qᵀ := by
      have htr := congrArg Matrix.transpose hXTP
      simpa [Matrix.transpose_mul] using htr
    have hQQ : Qᴴ * Q = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
    calc (π.permMatrix ℝ)ᵀ * (X * Xᵀ) * π.permMatrix ℝ
        = ((π.permMatrix ℝ)ᵀ * X) * (Xᵀ * π.permMatrix ℝ) := by simp only [Matrix.mul_assoc]
      _ = (partialCholeskyFactor hnp H₁₁ H₂₁ * Qᵀ) *
            (Q * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ) := by rw [hPTX, hXTP]
      _ = partialCholeskyFactor hnp H₁₁ H₂₁ * (Qᵀ * Q) *
            (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by simp only [Matrix.mul_assoc]
      _ = partialCholeskyFactor hnp H₁₁ H₂₁ * (partialCholeskyFactor hnp H₁₁ H₂₁)ᵀ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hQQ, Matrix.mul_one]
  have hα : practicalAlpha hn H₁₁ = 9 / 5 := by
    simp [practicalAlpha, H₁₁]
  have hβ : practicalBeta 2 3 = 1 / 2 := by
    norm_num [practicalBeta]
  have hShat : practicalCovEstimator hn hnp π H₁₁ H₂₁ =
      Matrix.of ![![203 / 100, -(9 / 25), 3 / 4],
                  ![-(9 / 25), 153 / 50, 3],
                  ![3 / 4, 3, 25 / 4]] := by
    rw [practicalCovEstimator_def, augmentedCholeskyEstimator_blocks]
    ext i j
    rw [permMatrix_conj_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hπ0, hπ1, hπ2] <;>
      simp only [h0, h1, h2, assembleBlocks_apply_inl_inl, assembleBlocks_apply_inl_inr,
        assembleBlocks_apply_inr_inl, assembleBlocks_apply_inr_inr] <;>
      simp only [← h0, ← h1, ← h2] <;>
      simp [practicalLowerTail, practicalDiag, practicalDiag₁, hα, hβ, H₁₁, H₂₁,
        Matrix.mul_apply, Matrix.vecMul, Matrix.diagonal_apply, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hdet : (practicalCovEstimator hn hnp π H₁₁ H₂₁).det = 6561 / 400 := by
    rw [det_practicalCovEstimator]
    simp only [Fin.prod_univ_two, hα, hβ, H₁₁, practicalDiag₁,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hX_rank, hπ, hQ, hdiag, hXTP, hYYT, hα, hβ, hShat,
    practicalCovEstimator_posDef hn hnp π H₁₁ H₂₁, hdet⟩

/-- **Erratum counterexample for equation (18)**: on the same `3 × 2` (`n = 2`, `p = 3`) instance
as `practicalCovEstimator_witness_three_two`, forming the literal block product of equation (18)
with `H₁₁` in place of `H₁₁ᵀ` in the rightmost factor yields a matrix `M` whose `(1, 2)` entry is
`129 / 25` while its `(2, 1)` entry is `0`, so `M` is neither symmetric (`¬ M.IsSymm`) nor
positive definite (`¬ M.PosDef`). -/
theorem literal_eq18_not_isSymm_three_two :
    let hn : 0 < (2 : ℕ) := by decide
    let hnp : (2 : ℕ) ≤ 3 := by decide
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let H₁₁ : PosDiagLowerTriangular 2 :=
      ⟨Matrix.of ![![5, 0], ![12 / 5, 9 / 5]],
        by
          intro i j hij
          have hij' : i.1 < j.1 := OrderDual.toDual_lt_toDual.1 hij
          fin_cases i <;> fin_cases j <;> simp_all,
        by
          intro j
          fin_cases j <;> norm_num⟩
    let H₂₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3 / 5, -(4 / 5)]]
    let rightLiteral : Matrix (Fin 3) (Fin 3) ℝ :=
      assembleBlocks hnp H₁₁.1 H₂₁ᵀ 0
        (practicalAlpha hn H₁₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      π.permMatrix ℝ *
        (practicalAugmentedFactor hn hnp H₁₁ H₂₁).1 *
        Matrix.diagonal (practicalDiag 2 3) *
        rightLiteral *
        (π.permMatrix ℝ)ᵀ
    M 1 2 = 129 / 25 ∧ M 2 1 = 0 ∧ ¬ M.IsSymm ∧ ¬ M.PosDef := by
  intro hn hnp π H₁₁ H₂₁ rightLiteral M
  have h0 : (0 : Fin 3) = splitEquiv hnp (Sum.inl 0) := by
    rw [splitEquiv_apply_inl]; rfl
  have h1 : (1 : Fin 3) = splitEquiv hnp (Sum.inl 1) := by
    rw [splitEquiv_apply_inl]; rfl
  have hα : practicalAlpha hn H₁₁ = 9 / 5 := by simp [practicalAlpha, H₁₁]
  have hinner :
      (practicalAugmentedFactor hn hnp H₁₁ H₂₁).1 *
        Matrix.diagonal (practicalDiag 2 3) * rightLiteral =
      assembleBlocks hnp
        (H₁₁.1 * Matrix.diagonal (fun j : Fin 2 ↦ practicalDiag 2 3 (Fin.castLE hnp j)) * H₁₁.1)
        (H₁₁.1 * Matrix.diagonal (fun j : Fin 2 ↦ practicalDiag 2 3 (Fin.castLE hnp j)) * H₂₁ᵀ)
        (H₂₁ * Matrix.diagonal (fun j : Fin 2 ↦ practicalDiag 2 3 (Fin.castLE hnp j)) * H₁₁.1)
        (H₂₁ * Matrix.diagonal (fun j : Fin 2 ↦ practicalDiag 2 3 (Fin.castLE hnp j)) * H₂₁ᵀ +
          (practicalAlpha hn H₁₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            Matrix.diagonal (fun k : Fin 1 ↦ practicalDiag 2 3 ⟨2 + k.1, by omega⟩) *
            (practicalAlpha hn H₁₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
    dsimp only [rightLiteral]
    rw [practicalAugmentedFactor_coe, diagonal_eq_assembleBlocks hnp (practicalDiag 2 3),
      assembleBlocks_mul, assembleBlocks_mul]
    simp [Matrix.mul_assoc]
  have hM_eq : M =
      π.permMatrix ℝ *
        ((practicalAugmentedFactor hn hnp H₁₁ H₂₁).1 *
          Matrix.diagonal (practicalDiag 2 3) * rightLiteral) *
        (π.permMatrix ℝ)ᵀ := by
    simp only [M, Matrix.mul_assoc]
  have hπ1 : π 1 = 1 := by decide
  have hπ2 : π 2 = 0 := by decide
  have h12 : M 1 2 = 129 / 25 := by
    rw [hM_eq, permMatrix_conj_apply, hπ1, hπ2, hinner, h1, h0, assembleBlocks_apply_inl_inl]
    simp [practicalDiag, practicalDiag₁, H₁₁, Matrix.mul_apply, Matrix.vecMul,
      Matrix.diagonal_apply, dotProduct, Fin.sum_univ_two]
    norm_num
  have h21 : M 2 1 = 0 := by
    rw [hM_eq, permMatrix_conj_apply, hπ2, hπ1, hinner, h0, h1, assembleBlocks_apply_inl_inl]
    simp [practicalDiag, practicalDiag₁, H₁₁, Matrix.mul_apply, Matrix.vecMul,
      Matrix.diagonal_apply, dotProduct, Fin.sum_univ_two]
  have hnsymm : ¬ M.IsSymm := by
    intro hsymm
    have heq := congrFun (congrFun hsymm 2) 1
    rw [Matrix.transpose_apply, h12, h21] at heq
    norm_num at heq
  exact ⟨h12, h21, hnsymm, fun hpd ↦ hnsymm hpd.1⟩

end WitnessAndErratum

end Papers.arxiv_2505_16302
