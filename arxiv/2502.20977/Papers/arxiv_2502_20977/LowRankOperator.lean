module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, "MultiResolution Low-Rank
   Regularization of Dynamic Imaging Problems", arXiv:2502.20977 (v1),
   https://arxiv.org/abs/2502.20977, DOI: https://doi.org/10.1007/978-3-031-92366-1_6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20977.Basic

/-!
# Low-Rank Operator `\mathcal{L}`, Adjoint `\mathcal{L}^*`, Co-Isometry, and GLR Equivalence

This module formalizes the low-rank operator `\mathcal{L}`, its Hilbert-space adjoint
`\mathcal{L}^*`, Proposition 1, the alternative `\ell^1` GLR
formulation, and the Remark comparing `\mathrm{diag}` with `\Sigma\mathbf{1}`
from Section 2 of Tommi Heikkilä, *MultiResolution Low-Rank Regularization of Dynamic Imaging
Problems* (`arXiv:2502.20977v1`).

## Main declarations

* `Papers.arxiv_2502_20977.lowRankOp`, `Papers.arxiv_2502_20977.lowRankAdj`: the linear
  operator `\mathcal{L}(\bm{x}) = \mathrm{diag}(U^T \mathcal{M}(\bm{x}) V)` and its adjoint
  `\mathcal{L}^*(y) = \mathcal{M}^{-1}(U \mathrm{diag}^*(y) V^T)`.
* `Papers.arxiv_2502_20977.lowRankOp_adjoint_inner`,
  `Papers.arxiv_2502_20977.adjoint_lowRankOp_eq`: exact adjoint formula (`main.tex:177–179`).
* `Papers.arxiv_2502_20977.lowRankOp_lowRankAdj`, `Papers.arxiv_2502_20977.lowRankAdj_norm_eq`:
  co-isometry (`\mathcal{L}\mathcal{L}^* = \mathrm{id}`) and isometric embedding of `\mathcal{L}^*`
  whenever `U` and `V` have orthonormal columns.
* `Papers.arxiv_2502_20977.lowRankAdj_lowRankOp_eq_rankOneSum`,
  `Papers.arxiv_2502_20977.not_lowRankAdj_lowRankOp_eq_self_fin_two`: exact orthogonal projection
  formula for `\mathcal{L}^*\mathcal{L}` and counterexample showing `\mathcal{L}^*\mathcal{L} \neq
  \mathrm{id}` in general when `N T > r`.
* `Papers.arxiv_2502_20977.lowRankOp_svd_eq`,
  `Papers.arxiv_2502_20977.glrFunctional_eq_lowRankOp_l1`: exact recovery of singular values
  and equivalence of nuclear-norm GLR (`main.tex:162–164`) and `\ell^1` operator GLR
  (`main.tex:205–207`).
* `Papers.arxiv_2502_20977.onesOp`, `Papers.arxiv_2502_20977.onesAdj`,
  `Papers.arxiv_2502_20977.onesOp_onesAdj`,
  `Papers.arxiv_2502_20977.not_diagonal_mulVec_ones_outer_eq_self_fin_two`: formalization of
  the Remark showing that replacing `\mathrm{diag}` by multiplication with `\mathbf{1}` yields an
  `r`-times redundant frame (`\widetilde{\mathcal{L}}\widetilde{\mathcal{L}}^* = r\,\mathrm{id}`).

## Source correspondence

Corresponds to `main.tex`, Section 2 (Proposition 1 and Remark, lines 169–213).

## Formalization Notes

In Proposition 1 (`main.tex:175–202`), the source states that `\mathcal{L}`
is unitary by simplifying `\mathrm{diag}^*(\mathrm{diag}(U^T \mathcal{M}(\bm{x}) V))` to
`U^T \mathcal{M}(\bm{x}) V` and `U U^T`, `V V^T` to identities at lines 198–199. In fact,
`\mathcal{L}^*` is the exact adjoint (`main.tex:178`) and `\mathcal{L}\mathcal{L}^* =
\mathrm{id}_{\mathbb{R}^r}` holds (making `\mathcal{L}` a co-isometry / Parseval tight frame),
while `\mathcal{L}^*\mathcal{L}` is the orthogonal projection onto `\mathrm{span}\{\mathcal{M}^{-1}
(u_i v_i^T)\}` and fails to be `\mathrm{id}_{\mathbb{R}^{NT}}` whenever `NT > r` (witnessed by
`not_lowRankAdj_lowRankOp_eq_self_fin_two`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_20977

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Low-Rank Operator `\mathcal{L}` and Adjoint `\mathcal{L}^*` -/

section LowRankOperators

/-- The low-rank analysis operator
`\mathcal{L} : \bm{x} \mapsto \mathrm{diag}(U^T \mathcal{M}(\bm{x}) V)` (`main.tex:171`). -/
def lowRankOp {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ) :
    ImageSeq T Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 (Matrix.diag (Uᵀ * casoratiOp T Nr Nc x * V))
  map_add' x y := by
    ext i
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    ext i
    simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional expansion of `lowRankOp`. -/
theorem lowRankOp_def {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ) :
    ⇑(lowRankOp U V) =
      fun x : ImageSeq T Nr Nc ↦ WithLp.toLp 2 (Matrix.diag (Uᵀ * casoratiOp T Nr Nc x * V)) := by
  rfl

@[simp, grind =]
theorem lowRankOp_apply {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ)
    (x : ImageSeq T Nr Nc) (i : Fin r) :
    WithLp.ofLp (lowRankOp U V x) i = (Uᵀ * casoratiOp T Nr Nc x * V) i i := by rfl

/-- The adjoint synthesis operator
`\mathcal{L}^* : y \mapsto \mathcal{M}^{-1}(U \mathrm{diag}^*(y) V^T)` (`main.tex:178`). -/
def lowRankAdj {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun y := casoratiInv T Nr Nc (U * Matrix.diagonal (WithLp.ofLp y) * Vᵀ)
  map_add' y z := by
    have hd : Matrix.diagonal (WithLp.ofLp (y + z)) =
        Matrix.diagonal (WithLp.ofLp y) + Matrix.diagonal (WithLp.ofLp z) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hd, Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c y := by
    have hd : Matrix.diagonal (WithLp.ofLp (c • y)) =
        c • Matrix.diagonal (WithLp.ofLp y) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, map_smul]
    simp

/-- Definitional expansion of `lowRankAdj`. -/
theorem lowRankAdj_def {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ) :
    ⇑(lowRankAdj U V) =
      fun y : EuclideanSpace ℝ (Fin r) ↦
        casoratiInv T Nr Nc (U * Matrix.diagonal (WithLp.ofLp y) * Vᵀ) := by
  rfl

@[simp, grind =]
theorem casoratiOp_lowRankAdj {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ)
    (y : EuclideanSpace ℝ (Fin r)) :
    casoratiOp T Nr Nc (lowRankAdj U V y) = U * Matrix.diagonal (WithLp.ofLp y) * Vᵀ := by
  simp [lowRankAdj]

/-- Exact adjointness
`\langle \mathcal{L}\bm{x}, y \rangle = \langle \bm{x}, \mathcal{L}^* y \rangle`
(`Proposition 1`, `main.tex:177–179`). -/
theorem lowRankOp_adjoint_inner {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ)
    (x : ImageSeq T Nr Nc) (y : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (lowRankOp U V x) y = inner ℝ x (lowRankAdj U V y) := by
  rw [lowRankOp, LinearMap.coe_mk, AddHom.coe_mk, inner_diag_eq_frobeniusBilin_diagonal,
    Matrix.frobeniusBilin_eq_trace_transpose_mul]
  rw [← frobeniusBilin_casoratiOp_eq, casoratiOp_lowRankAdj,
    Matrix.frobeniusBilin_eq_trace_transpose_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Vᵀ]
  simp only [Matrix.mul_assoc]

/-- Characterization of `LinearMap.adjoint (lowRankOp U V)` as `lowRankAdj U V`. -/
theorem adjoint_lowRankOp_eq {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ) :
    LinearMap.adjoint (lowRankOp U V) = lowRankAdj U V := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_right, lowRankOp_adjoint_inner]

/-- Co-isometry identity `\mathcal{L}(\mathcal{L}^* y) = y` when `U` and `V` have orthonormal
columns (`Proposition 1`, line 193–194). -/
theorem lowRankOp_lowRankAdj {T Nr Nc r : ℕ}
    {U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ} {V : Matrix (Fin T) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (y : EuclideanSpace ℝ (Fin r)) :
    lowRankOp U V (lowRankAdj U V y) = y := by
  rw [Matrix.isOrthonormalCols_iff] at hU hV
  ext i
  have hmat : Uᵀ * casoratiOp T Nr Nc (lowRankAdj U V y) * V =
      Matrix.diagonal (WithLp.ofLp y) := by
    rw [casoratiOp_lowRankAdj]
    calc
      Uᵀ * (U * Matrix.diagonal (WithLp.ofLp y) * Vᵀ) * V
          = (Uᵀ * U) * Matrix.diagonal (WithLp.ofLp y) * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (WithLp.ofLp y) := by
            rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  simp only [lowRankOp_apply, hmat, Matrix.diagonal_apply_eq]

/-- Operator composition `\mathcal{L} \circ \mathcal{L}^* = \mathrm{id}` when `U` and `V` have
orthonormal columns. -/
theorem lowRankOp_comp_lowRankAdj {T Nr Nc r : ℕ}
    {U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ} {V : Matrix (Fin T) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    (lowRankOp U V).comp (lowRankAdj U V) = LinearMap.id :=
  LinearMap.ext fun y ↦ lowRankOp_lowRankAdj hU hV y

/-- Isometric embedding property `‖\mathcal{L}^* y‖ = ‖y‖` when `U` and `V` have orthonormal
columns. -/
theorem lowRankAdj_norm_eq {T Nr Nc r : ℕ}
    {U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ} {V : Matrix (Fin T) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (y : EuclideanSpace ℝ (Fin r)) :
    ‖lowRankAdj U V y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← lowRankOp_adjoint_inner, lowRankOp_lowRankAdj hU hV]

/-- Exact formula for `\mathcal{L}^*\mathcal{L}\bm{x}` as the orthogonal projection onto the
rank-one outer products `u_i v_i^T`. -/
theorem lowRankAdj_lowRankOp_eq_rankOneSum {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ)
    (x : ImageSeq T Nr Nc) :
    lowRankAdj U V (lowRankOp U V x) =
      casoratiInv T Nr Nc (∑ i : Fin r,
        Matrix.frobeniusBilin (Fin (Nr * Nc)) (Fin T) (casoratiOp T Nr Nc x)
          (Matrix.vecMulVec (fun a ↦ U a i) (fun b ↦ V b i)) •
          Matrix.vecMulVec (fun a ↦ U a i) (fun b ↦ V b i)) := by
  refine congrArg (casoratiInv T Nr Nc) ?_
  ext a b
  simp only [lowRankOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.diag_apply, Matrix.frobeniusBilin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : (∑ k : Fin r, U a k * (if k = i then
      ∑ q : Fin T, (∑ p : Fin (Nr * Nc), U p k * casoratiOp T Nr Nc x p q) * V q k else 0)) =
      U a i * (∑ q : Fin T, (∑ p : Fin (Nr * Nc), U p i * casoratiOp T Nr Nc x p q) * V q i) := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag]
  have hinner : (∑ q : Fin T, (∑ p : Fin (Nr * Nc), U p i * casoratiOp T Nr Nc x p q) * V q i) =
      ∑ p : Fin (Nr * Nc), ∑ q : Fin T, casoratiOp T Nr Nc x p q * (U p i * V q i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hinner]
  ring

/-- Counterexample showing `\mathcal{L}^*\mathcal{L} \neq \mathrm{id}` (so `\mathcal{L}` is a
co-isometry rather than unitary) even when `Nr * Nc = T = r = 2` and `U = V = I_2`. -/
theorem not_lowRankAdj_lowRankOp_eq_self_fin_two :
    ∃ (U : Matrix (Fin (2 * 1)) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
      (x : ImageSeq 2 2 1),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧
      lowRankAdj U V (lowRankOp U V x) ≠ x := by
  let U : Matrix (Fin (2 * 1)) (Fin 2) ℝ := 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let F : Matrix (Fin (2 * 1)) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 0
  let x : ImageSeq 2 2 1 := casoratiInv 2 2 1 F
  refine ⟨U, V, x, ?_, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]; simp [U]
  · rw [Matrix.isOrthonormalCols_iff]; simp [V]
  · intro h
    have hxF : casoratiOp 2 2 1 x = F := casoratiOp_casoratiInv F
    have h0 : lowRankOp U V x = 0 := by
      ext i
      fin_cases i <;>
        simp [lowRankOp_apply, hxF, U, V, F, Matrix.mul_apply, Fin.sum_univ_two]
    have hx0 : x = 0 := by
      rw [← h, h0, map_zero]
    have hF0 : F = 0 := by
      rw [← hxF, hx0, map_zero]
    have h01 : F ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by rw [hF0]; rfl
    simp [F] at h01

end LowRankOperators

/-! ### 2. Exact Recovery of Singular Values and Alternative GLR Formulation (`main.tex:205–207`)
-/

section GLREquivalence

/-- When `(U, s, V)` is a compact SVD of `\mathcal{M}\bm{f}`, `\mathcal{L}\bm{f}` recovers the
vector `s` of singular values. -/
theorem lowRankOp_svd_eq {T Nr Nc r : ℕ}
    {D : Matrix.CompactSVD (Nr * Nc) T r} {f : ImageSeq T Nr Nc}
    (hD : D.IsCompactSVD (casoratiOp T Nr Nc f)) :
    lowRankOp D.U D.V f = WithLp.toLp 2 D.s := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D (casoratiOp T Nr Nc f)).mp hD with
    ⟨hU, hV, _, hEval⟩
  ext i
  have hmat : D.Uᵀ * casoratiOp T Nr Nc f * D.V = Matrix.diagonal D.s := by
    rw [hEval, Matrix.CompactSVD.eval_def]
    calc
      D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * Matrix.diagonal D.s * (D.Vᵀ * D.V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal D.s := by
            rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  simp only [lowRankOp_apply, hmat, Matrix.diagonal_apply_eq]

/-- At the sequence `\bm{f}` whose SVD defines `U` and `V`, `\mathcal{L}^*\mathcal{L}\bm{f} =
\bm{f}`. -/
theorem lowRankAdj_lowRankOp_svd_eq {T Nr Nc r : ℕ}
    {D : Matrix.CompactSVD (Nr * Nc) T r} {f : ImageSeq T Nr Nc}
    (hD : D.IsCompactSVD (casoratiOp T Nr Nc f)) :
    lowRankAdj D.U D.V (lowRankOp D.U D.V f) = f := by
  rw [lowRankOp_svd_eq hD, lowRankAdj]
  rcases hD with ⟨_, _, _, hEval⟩
  have hEq : D.U * Matrix.diagonal D.s * D.Vᵀ = casoratiOp T Nr Nc f := hEval.symm
  simp [hEq]

/-- The `\ell^1`-norm of `\mathcal{L}\bm{f}` equals the nuclear norm `\|\mathcal{M}\bm{f}\|_*`. -/
theorem sum_abs_lowRankOp_eq_nuclearNorm {T Nr Nc r : ℕ}
    {D : Matrix.CompactSVD (Nr * Nc) T r} {f : ImageSeq T Nr Nc}
    (hD : D.IsCompactSVD (casoratiOp T Nr Nc f)) :
    ∑ i : Fin r, |WithLp.ofLp (lowRankOp D.U D.V f) i| =
      Matrix.nuclearNorm (casoratiOp T Nr Nc f) := by
  rw [Matrix.CompactSVD.IsCompactSVD.nuclearNorm_eq hD, lowRankOp_svd_eq hD]
  rcases hD with ⟨_, _, hs, _⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact abs_of_nonneg (hs i)

/-- Alternative GLR formulation (`main.tex:205–207`):
`\mathrm{GLR}(\bm{f}) = \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 +
\lambda \|\mathcal{L}\bm{f}\|_1`. -/
theorem glrFunctional_eq_lowRankOp_l1 {T Nr Nc r : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ)
    {D : Matrix.CompactSVD (Nr * Nc) T r} {f : ImageSeq T Nr Nc}
    (hD : D.IsCompactSVD (casoratiOp T Nr Nc f)) :
    glrFunctional A m lam f =
      ‖blockDiagForward A f - m‖ ^ 2 +
        lam * ∑ i : Fin r, |WithLp.ofLp (lowRankOp D.U D.V f) i| := by
  rw [glrFunctional_def, sum_abs_lowRankOp_eq_nuclearNorm hD]

end GLREquivalence

/-! ### 3. Remark on `\Sigma \mathbf{1}` vs `\mathrm{diag}` and `r`-Fold Redundancy -/

section RemarkOnesOperator

/-- Column vector `\mathbf{1} \in \mathbb{R}^r` of all ones. -/
def onesVec (r : ℕ) : Fin r → ℝ := fun _ ↦ 1

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (r : ℕ) : onesVec r = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply (r : ℕ) (i : Fin r) : onesVec r i = 1 := by rfl

/-- On diagonal matrices `\Sigma = \mathrm{diag}^*(d)`, `\mathrm{diag}(\Sigma)` and
`\Sigma\mathbf{1}` agree (`Remark`, line 211). -/
theorem diag_diagonal_eq_mulVec_ones {r : ℕ} (d : Fin r → ℝ) :
    Matrix.diag (Matrix.diagonal d) = (Matrix.diagonal d) *ᵥ onesVec r := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- Alternative operator `\widetilde{\mathcal{L}}(\bm{x}) = (U^T \mathcal{M}(\bm{x}) V)\mathbf{1}`
replacing `\mathrm{diag}` by multiplication with `\mathbf{1}` (`Remark`, lines 210–212). -/
def onesOp {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ) :
    ImageSeq T Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 ((Uᵀ * casoratiOp T Nr Nc x * V) *ᵥ onesVec r)
  map_add' x y := by
    ext i
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
  map_smul' c x := by
    ext i
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]

/-- Adjoint `\widetilde{\mathcal{L}}^*(y) = \mathcal{M}^{-1}(U (y \mathbf{1}^T) V^T)` of
`onesOp`. -/
def onesAdj {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun y := casoratiInv T Nr Nc (U * Matrix.vecMulVec (WithLp.ofLp y) (onesVec r) * Vᵀ)
  map_add' y z := by
    have hv : Matrix.vecMulVec (WithLp.ofLp (y + z)) (onesVec r) =
        Matrix.vecMulVec (WithLp.ofLp y) (onesVec r) +
          Matrix.vecMulVec (WithLp.ofLp z) (onesVec r) := by
      ext i j; simp [Matrix.vecMulVec]
    rw [hv, Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c y := by
    have hv : Matrix.vecMulVec (WithLp.ofLp (c • y)) (onesVec r) =
        c • Matrix.vecMulVec (WithLp.ofLp y) (onesVec r) := by
      ext i j; simp [Matrix.vecMulVec]
    rw [hv, Matrix.mul_smul, Matrix.smul_mul, map_smul]
    simp

/-- Exact adjointness `\langle \widetilde{\mathcal{L}}\bm{x}, y \rangle =
\langle \bm{x}, \widetilde{\mathcal{L}}^* y \rangle`. -/
theorem onesOp_adjoint_inner {T Nr Nc r : ℕ}
    (U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ) (V : Matrix (Fin T) (Fin r) ℝ)
    (x : ImageSeq T Nr Nc) (y : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (onesOp U V x) y = inner ℝ x (onesAdj U V y) := by
  have hlhs : inner ℝ (onesOp U V x) y =
      Matrix.frobeniusBilin (Fin r) (Fin r) (Uᵀ * casoratiOp T Nr Nc x * V)
        (Matrix.vecMulVec (WithLp.ofLp y) (onesVec r)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.frobeniusBilin_apply]
    simp only [onesOp, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec_apply,
      Matrix.row_apply, onesVec_apply, Matrix.vecMulVec_apply, star_trivial, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Finset.sum_mul]
  rw [hlhs, Matrix.frobeniusBilin_eq_trace_transpose_mul, ← frobeniusBilin_casoratiOp_eq]
  simp only [onesAdj, LinearMap.coe_mk, AddHom.coe_mk, casoratiOp_casoratiInv,
    Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Vᵀ
    ((casoratiOp T Nr Nc x)ᵀ * (U * Matrix.vecMulVec (WithLp.ofLp y) (onesVec r)))]
  simp only [Matrix.mul_assoc]

/-- `r`-fold redundancy `\widetilde{\mathcal{L}}(\widetilde{\mathcal{L}}^* y) = r \cdot y`
(`Remark`, line 212). -/
theorem onesOp_onesAdj {T Nr Nc r : ℕ}
    {U : Matrix (Fin (Nr * Nc)) (Fin r) ℝ} {V : Matrix (Fin T) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (y : EuclideanSpace ℝ (Fin r)) :
    onesOp U V (onesAdj U V y) = (r : ℝ) • y := by
  rw [Matrix.isOrthonormalCols_iff] at hU hV
  ext i
  have hmat : Uᵀ * casoratiOp T Nr Nc (onesAdj U V y) * V =
      Matrix.vecMulVec (WithLp.ofLp y) (onesVec r) := by
    simp only [onesAdj, LinearMap.coe_mk, AddHom.coe_mk, casoratiOp_casoratiInv]
    calc
      Uᵀ * (U * Matrix.vecMulVec (WithLp.ofLp y) (onesVec r) * Vᵀ) * V
          = (Uᵀ * U) * Matrix.vecMulVec (WithLp.ofLp y) (onesVec r) * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.vecMulVec (WithLp.ofLp y) (onesVec r) := by
            rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  simp only [onesOp, LinearMap.coe_mk, AddHom.coe_mk, hmat, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, onesVec, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- Non-equality `\Sigma \mathbf{1} \mathbf{1}^T \neq \Sigma` for a non-constant diagonal matrix
`\Sigma = \mathrm{diag}(1, 2)` (`Remark`, line 211). -/
theorem not_diagonal_mulVec_ones_outer_eq_self_fin_two :
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    Matrix.vecMulVec (Sigma *ᵥ onesVec 2) (onesVec 2) ≠ Sigma := by
  intro Sigma h
  have h01 := congrFun (congrFun h 0) 1
  simp [Sigma, Matrix.vecMulVec, Matrix.mulVec, dotProduct, onesVec, Matrix.diagonal] at h01

end RemarkOnesOperator

end Papers.arxiv_2502_20977
