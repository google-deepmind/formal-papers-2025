module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Chao Chen, Vishwas Rao,
   Arvind K. Saibaba, "Parametric Hierarchical Matrix Approximations to Kernel Matrices",
   arXiv:2511.03109v2, https://arxiv.org/abs/2511.03109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03109.ParametricH2MVM

/-!
# Modified Parametric $\mathcal{H}^2$-Matrix MVM via Implicit TT-Core Contractions

Formalization of `main_draft.tex` (`arXiv:2511.03109v2`,
*Parametric Hierarchical Matrix Approximations to Kernel Matrices*), Section 4.5.2 and
Algorithm `alg:ttmv`, under standard Lean axioms:

1. **Spatial TT-core unfoldings**: unfolded left spatial TT cores `pttkLeftCoreUnfold2`
   ($\mathbf{G}_{b, k+1}^{\{2\}}$), unfolded right spatial TT cores `pttkRightCoreUnfold1`
   ($\mathbf{G}_{b, d+d_\theta+m+1}^{\{1\}}$), and unit-boundary core matrices
   `pttkFirstLeftCoreMat` and `pttkLastRightCoreMat`.
2. **Implicit right and left TT-core contraction loops**: `ttmvRightAux`, `ttmvRightLoop`,
   `ttmvLeftAux`, and `ttmvLeftLoop`, implementing the column-major `Matrix.reshapeVec` /
   `Matrix.flattenMat` loops of `alg:ttmv` and proved equal to multiplication by
   `pttkRightMatTranspose` and `pttkLeftMat` for all spatial dimensions `d : ℕ` by vec-Kronecker
   induction (`ttmvRightLoop_eq_mulVec`, `ttmvLeftLoop_eq_mulVec`).
3. **Implicit coupling MVM and explicit $d = 2$ expansion**: `ttmvCoupleMulVec`,
   `ttmvCoupleMulVec_eq_mulVec`, and the explicit three-step $d = 2$ vec-Kronecker formulas
   `ttmvCoupleMulVec_fin_two` and `paramH2OnlineCoupling_mulVec_fin_two`.
4. **Full three-stage Modified $\mathcal{H}^2$-Matrix MVM**: `modifiedH2MVM`, its exact agreement
   with `h2MatrixMVMWith` (`modifiedH2MVM_eq_h2MatrixMVMWith`), its matrix-vector product
   correctness `modifiedH2MVM_eq_mulVec`, and its exact equivalence with the parametric
   $\mathcal{H}$-matrix MVM `modifiedH2MVM_eq_paramHMatrixMVM`.

## Main declarations

* `Papers.arxiv_2511_03109.pttkLeftCoreUnfold2`,
  `Papers.arxiv_2511_03109.pttkRightCoreUnfold1`,
  `Papers.arxiv_2511_03109.pttkFirstLeftCoreMat`,
  `Papers.arxiv_2511_03109.pttkLastRightCoreMat`.
* `Papers.arxiv_2511_03109.ttmvRightAux`,
  `Papers.arxiv_2511_03109.ttmvRightLoop`,
  `Papers.arxiv_2511_03109.ttmvRightLoop_eq_mulVec`,
  `Papers.arxiv_2511_03109.ttmvLeftAux`,
  `Papers.arxiv_2511_03109.ttmvLeftLoop`,
  `Papers.arxiv_2511_03109.ttmvLeftLoop_eq_mulVec`.
* `Papers.arxiv_2511_03109.ttmvCoupleMulVec`,
  `Papers.arxiv_2511_03109.ttmvCoupleMulVec_eq_mulVec`,
  `Papers.arxiv_2511_03109.ttmvCoupleMulVec_fin_two`,
  `Papers.arxiv_2511_03109.paramH2OnlineCoupling_mulVec_fin_two`.
* `Papers.arxiv_2511_03109.modifiedH2MVM`,
  `Papers.arxiv_2511_03109.modifiedH2MVM_eq_h2MatrixMVMWith`,
  `Papers.arxiv_2511_03109.modifiedH2MVM_eq_mulVec`,
  `Papers.arxiv_2511_03109.modifiedH2MVM_eq_paramHMatrixMVM`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 4.5.2 (`\label{ssec:h_mat_mvm}`, lines 825–863): `pttkLeftCoreUnfold2`,
  `pttkRightCoreUnfold1`, `pttkFirstLeftCoreMat`, `pttkLastRightCoreMat`,
  `ttmvCoupleMulVec_fin_two`, and `paramH2OnlineCoupling_mulVec_fin_two`.
* Algorithm `alg:ttmv` (`\label{alg:ttmv}`, lines 880–914): `ttmvRightAux`, `ttmvRightLoop`,
  `ttmvRightLoop_eq_mulVec`, `ttmvLeftAux`, `ttmvLeftLoop`, `ttmvLeftLoop_eq_mulVec`,
  `ttmvCoupleMulVec`, `ttmvCoupleMulVec_eq_mulVec`, `modifiedH2MVM`,
  `modifiedH2MVM_eq_h2MatrixMVMWith`, `modifiedH2MVM_eq_mulVec`, and
  `modifiedH2MVM_eq_paramHMatrixMVM`.

## Formalization Notes

In `main_draft.tex` Section 4.5.2 (line 845), the $d = 2$ display writes
$\mathbf{L}_b \mathbf{H}_b(\bar{\vec{\theta}}) \mathbf{R}_b \widehat{\vec{x}}$ omitting the
transpose on $\mathbf{R}_b$, whereas line 838, line 847, and Algorithm `alg:ttmv` use
$\mathbf{R}_b^\top$, which is used here. In lines 842–856, for $d = 2$ the 1-based index offset
for the two right spatial TT cores is $k = d + d_\theta = d_\theta + 2$ (matching lines 833–836
and Algorithm `alg:ttmv`) rather than $d_\theta + 1$.
-/

public section

namespace Papers.arxiv_2511_03109

open scoped Matrix Kronecker

/-! ### 1. Spatial TT-Core Unfoldings and Index Reassociation Helpers -/

section CoreUnfoldings

private lemma pow_sub_succ {d m : ℕ} (p : ℕ) (hlt : m < d) :
    p ^ (d - m) = p ^ (d - (m + 1)) * p := by
  rw [show d - m = d - (m + 1) + 1 by omega, pow_succ]

private lemma pow_eq_pow_sub_mul_pow {d m : ℕ} (p : ℕ) (hm : m ≤ d) :
    p ^ d = p ^ (d - m) * p ^ m := by
  rw [← pow_add, Nat.sub_add_cancel hm]

private lemma finProdFinEquiv_assoc {a b c : ℕ} (x : Fin a) (y : Fin b) (z : Fin c) :
    Fin.cast (Nat.mul_assoc a b c) (finProdFinEquiv (finProdFinEquiv (x, y), z)) =
      finProdFinEquiv (x, finProdFinEquiv (y, z)) :=
  Fin.ext <| by simp only [Fin.val_cast, finProdFinEquiv_apply_val]; ring

private lemma finProdFinEquiv_symm_assoc_symm {a b c : ℕ} (x : Fin a) (y : Fin b) (z : Fin c) :
    finProdFinEquiv.symm (Fin.cast (Nat.mul_assoc a b c).symm
      (finProdFinEquiv (x, finProdFinEquiv (y, z)))) = (finProdFinEquiv (x, y), z) := by
  rw [← finProdFinEquiv_assoc, Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]

private lemma symm_cast_one_mul {m : ℕ} (x : Fin m) :
    finProdFinEquiv.symm (Fin.cast (one_mul m).symm x) = (⟨0, Nat.one_pos⟩, x) :=
  finProdFinEquiv.symm_apply_eq.mpr <| Fin.ext <| by simp [finProdFinEquiv_apply_val]

private lemma last_right_rank_mul_eq {d dθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) {m k q : ℕ}
    (hm : m = d) (hk : k < deltaDim d dθ + 1) (hval : k = d + dθ + m) :
    ranks ⟨k, hk⟩ * q = q := by
  have hlast : (⟨k, hk⟩ : Fin (deltaDim d dθ + 1)) = Fin.last (deltaDim d dθ) :=
    Fin.ext (by simp [deltaDim_def, hval, hm]; omega)
  rw [hlast, hrLast, one_mul]

/-- Second unfolding $\mathbf{G}_{b, k+1}^{\{2\}} \in
\mathbb{R}^{(p_s r_{b, k}) \times r_{b, k+1}}$ of the $(k+1)$-th left spatial TT core
(`0 ≤ k < d`) in little-endian row order. -/
def pttkLeftCoreUnfold2 {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (k : ℕ) (hk : k < d) :
    Matrix (Fin (pₛ * ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le (Nat.le_of_succ_le hk))⟩))
      (Fin (ranks ⟨k + 1, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩)) ℝ :=
  (coreUnfold2 (T.cores ⟨k, lt_deltaDim_of_lt hk⟩)).submatrix
    (finCongr (congrArg
      (· * ranks (⟨k, lt_deltaDim_of_lt hk⟩ : Fin (deltaDim d dθ)).castSucc)
      (pttkModeDims_left d dθ pₛ pθ ⟨k, hk⟩))).symm id

/-- Definitional expansion of `pttkLeftCoreUnfold2`. -/
theorem pttkLeftCoreUnfold2_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (k : ℕ) (hk : k < d) :
    pttkLeftCoreUnfold2 T k hk =
      (coreUnfold2 (T.cores ⟨k, lt_deltaDim_of_lt hk⟩)).submatrix
        (finCongr (congrArg
          (· * ranks (⟨k, lt_deltaDim_of_lt hk⟩ : Fin (deltaDim d dθ)).castSucc)
          (pttkModeDims_left d dθ pₛ pθ ⟨k, hk⟩))).symm id := by rfl

/-- First unfolding $\mathbf{G}_{b, d+d_\theta+m+1}^{\{1\}} \in
\mathbb{R}^{r_{b, d+d_\theta+m} \times (r_{b, d+d_\theta+m+1} p_s)}$ of the $(m+1)$-th right
spatial TT core (`0 ≤ m < d`) in little-endian column order. -/
def pttkRightCoreUnfold1 {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (m : ℕ) (hlt : m < d) :
    Matrix (Fin (ranks ⟨d + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim hlt.le)⟩))
      (Fin (ranks ⟨d + dθ + (m + 1), Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ * pₛ)) ℝ :=
  (coreUnfold1 (T.cores ⟨d + dθ + m, add_add_lt_deltaDim hlt⟩)).submatrix id
    (finCongr (congrArg
      (ranks (⟨d + dθ + m, add_add_lt_deltaDim hlt⟩ : Fin (deltaDim d dθ)).succ * ·)
      (pttkModeDims_right d dθ pₛ pθ ⟨m, hlt⟩))).symm

/-- Definitional expansion of `pttkRightCoreUnfold1`. -/
theorem pttkRightCoreUnfold1_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (m : ℕ) (hlt : m < d) :
    pttkRightCoreUnfold1 T m hlt =
      (coreUnfold1 (T.cores ⟨d + dθ + m, add_add_lt_deltaDim hlt⟩)).submatrix id
        (finCongr (congrArg
          (ranks (⟨d + dθ + m, add_add_lt_deltaDim hlt⟩ : Fin (deltaDim d dθ)).succ * ·)
          (pttkModeDims_right d dθ pₛ pθ ⟨m, hlt⟩))).symm := by rfl

private lemma pttkLeftPrefix_succ_eq {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) :
    pttkLeftPrefix T (k + 1) hk =
      (((1 : Matrix (Fin pₛ) (Fin pₛ) ℝ) ⊗ₖ
          pttkLeftPrefix T k (Nat.le_of_succ_le hk)).submatrix
        ((finCongr (pow_succ' pₛ k)).trans finProdFinEquiv.symm) finProdFinEquiv.symm) *
        pttkLeftCoreUnfold2 T k hk := by
  rw [pttkLeftPrefix_succ, pttkLeftCoreUnfold2_def]

private lemma pttkRightSuffixTranspose_lt_eq {d dθ pₛ pθ : ℕ}
    {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    {m : ℕ} (hm : m ≤ d) (hlt : m < d) :
    pttkRightSuffixTranspose T m hm =
      pttkRightCoreUnfold1 T m hlt *
        ((pttkRightSuffixTranspose T (m + 1) hlt ⊗ₖ (1 : Matrix (Fin pₛ) (Fin pₛ) ℝ)).submatrix
          finProdFinEquiv.symm
          ((finCongr (pow_sub_succ pₛ hlt)).trans finProdFinEquiv.symm)) := by
  rw [pttkRightSuffixTranspose_lt T hm hlt, pttkRightCoreUnfold1_def]

/-- Boundary-squeezed second unfolding $\mathbf{G}_{b, 1}^{\{2\}} \in
\mathbb{R}^{p_s \times r_{b, 1}}$ of the first left spatial TT core when $r_{b, 0} = 1$ and
$0 < d$. -/
def pttkFirstLeftCoreMat {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hd : 0 < d) (hrZero : ranks 0 = 1) :
    Matrix (Fin pₛ) (Fin (ranks ⟨1, Nat.lt_succ_of_le (le_deltaDim_of_le hd)⟩)) ℝ :=
  (pttkLeftCoreUnfold2 T 0 hd).submatrix
    (finCongr (by change pₛ * ranks 0 = pₛ; rw [hrZero, mul_one])).symm id

/-- Definitional expansion of `pttkFirstLeftCoreMat`. -/
theorem pttkFirstLeftCoreMat_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hd : 0 < d) (hrZero : ranks 0 = 1) :
    pttkFirstLeftCoreMat T hd hrZero =
      (pttkLeftCoreUnfold2 T 0 hd).submatrix
        (finCongr (by change pₛ * ranks 0 = pₛ; rw [hrZero, mul_one])).symm id := by rfl

/-- Boundary-squeezed first unfolding $\mathbf{G}_{b, \Delta}^{\{1\}} \in
\mathbb{R}^{r_{b, \Delta - 1} \times p_s}$ of the last right spatial TT core when
$r_{b, \Delta} = 1$ and $0 < d$. -/
def pttkLastRightCoreMat {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hd : 0 < d) (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) :
    Matrix
      (Fin (ranks ⟨d + dθ + (d - 1), Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.sub_le d 1))⟩))
      (Fin pₛ) ℝ :=
  (pttkRightCoreUnfold1 T (d - 1) (Nat.sub_lt hd Nat.one_pos)).submatrix id
    (finCongr (last_right_rank_mul_eq hrLast (Nat.sub_add_cancel hd) _ rfl)).symm

/-- Definitional expansion of `pttkLastRightCoreMat`. -/
theorem pttkLastRightCoreMat_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hd : 0 < d) (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) :
    pttkLastRightCoreMat T hd hrLast =
      (pttkRightCoreUnfold1 T (d - 1) (Nat.sub_lt hd Nat.one_pos)).submatrix id
        (finCongr (by
          rw [show (⟨d + dθ + (d - 1 + 1), _⟩ : Fin (deltaDim d dθ + 1)) =
              Fin.last (deltaDim d dθ) from Fin.ext (by simp [deltaDim_def]; omega),
            hrLast, one_mul])).symm := by rfl

end CoreUnfoldings

/-! ### 2. Implicit Right Spatial TT-Core Contraction Loop -/

section RightLoop

/-- Auxiliary recursive state for the implicit right TT-core contraction loop over `m ≤ d`,
maintaining `Fin (r_{d + dθ + m} * pₛ ^ m) → ℝ` via `Matrix.reshapeVec`, right-multiplication
by `(pttkRightCoreUnfold1 T m hlt)ᵀ`, and `Matrix.flattenMat`. -/
def ttmvRightAux {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) (xhat : Fin (pₛ ^ d) → ℝ)
    (m : ℕ) (hm : m ≤ d) :
    Fin (ranks ⟨d + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim hm)⟩ * pₛ ^ m) → ℝ :=
  if hlt : m < d then
    let zCast :
        Fin ((ranks ⟨d + dθ + (m + 1), Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ * pₛ) *
          pₛ ^ m) → ℝ :=
      fun idx ↦ ttmvRightAux T hrLast xhat (m + 1) hlt
        (Fin.cast (by rw [Nat.mul_assoc, ← pow_succ']) idx)
    Matrix.flattenMat (Matrix.reshapeVec zCast * (pttkRightCoreUnfold1 T m hlt)ᵀ)
  else
    fun idx ↦ xhat (Fin.cast (by
      have hmd : m = d := by omega
      exact (last_right_rank_mul_eq hrLast hmd _ rfl).trans (congrArg (pₛ ^ ·) hmd)) idx)
termination_by d - m
decreasing_by omega

/-- Step equation (`m < d`) of `ttmvRightAux`. -/
theorem ttmvRightAux_lt {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) (xhat : Fin (pₛ ^ d) → ℝ)
    {m : ℕ} (hm : m ≤ d) (hlt : m < d) :
    ttmvRightAux T hrLast xhat m hm =
      Matrix.flattenMat (Matrix.reshapeVec
        (fun idx : Fin ((ranks ⟨d + dθ + (m + 1),
            Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ * pₛ) * pₛ ^ m) ↦
          ttmvRightAux T hrLast xhat (m + 1) hlt
            (Fin.cast (by rw [Nat.mul_assoc, ← pow_succ']) idx)) *
        (pttkRightCoreUnfold1 T m hlt)ᵀ) := by
  rw [ttmvRightAux]; simp only [hlt, ↓reduceDIte]

/-- Base equation (`m = d`) of `ttmvRightAux`. -/
theorem ttmvRightAux_self {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) (xhat : Fin (pₛ ^ d) → ℝ) :
    ttmvRightAux T hrLast xhat d le_rfl =
      fun idx ↦ xhat (Fin.cast (by
        rw [show (⟨d + dθ + d, _⟩ : Fin (deltaDim d dθ + 1)) =
            Fin.last (deltaDim d dθ) from Fin.ext (by simp [deltaDim_def]; omega),
          hrLast, one_mul]) idx) := by
  rw [ttmvRightAux]; simp

private lemma ttmvRightAux_eq {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) (xhat : Fin (pₛ ^ d) → ℝ) :
    ∀ (t m : ℕ) (hm : m ≤ d), d - m = t →
      ttmvRightAux T hrLast xhat m hm =
        (((pttkRightSuffixTranspose T m hm ⊗ₖ
            (1 : Matrix (Fin (pₛ ^ m)) (Fin (pₛ ^ m)) ℝ)).submatrix
          finProdFinEquiv.symm
          ((finCongr (pow_eq_pow_sub_mul_pow pₛ hm)).trans finProdFinEquiv.symm)) *ᵥ xhat) := by
  intro t; induction t with
  | zero =>
      intro m hm hdiff
      obtain rfl : m = d := by omega
      have hr1 : ranks ⟨m + dθ + m, Nat.lt_succ_of_le (add_add_le_deltaDim le_rfl)⟩ = 1 := by
        simpa using last_right_rank_mul_eq (ranks := ranks) hrLast (q := 1) rfl
          (Nat.lt_succ_of_le (add_add_le_deltaDim le_rfl)) rfl
      ext idx; rw [ttmvRightAux_self]; dsimp only
      obtain ⟨⟨α, γ⟩, rfl⟩ := finProdFinEquiv.surjective idx
      have hα0 : α.1 = 0 := by have := α.2; omega
      have hcast : Fin.cast (last_right_rank_mul_eq hrLast rfl _ rfl)
          (finProdFinEquiv (α, γ)) = γ :=
        Fin.ext <| by simp [finProdFinEquiv_apply_val, hα0]
      rw [hcast]; simp only [Matrix.mulVec, dotProduct]; symm
      refine (Finset.sum_eq_single γ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · intro c _ hc
        have hne : γ ≠
            (finProdFinEquiv.symm (Fin.cast (pow_eq_pow_sub_mul_pow pₛ le_rfl) c)).2 := by
          intro heq; apply hc
          obtain ⟨⟨u, δ⟩, huδ⟩ :=
            finProdFinEquiv.surjective (Fin.cast (pow_eq_pow_sub_mul_pow pₛ le_rfl) c)
          rw [← huδ, Equiv.symm_apply_apply] at heq
          have hu0 : u.1 = 0 := Nat.lt_one_iff.mp (by simpa using u.2)
          have hval := congrArg Fin.val huδ
          simp only [finProdFinEquiv_apply_val, Fin.val_cast, hu0, mul_zero, add_zero] at hval
          ext; rw [← hval, heq]
        simp only [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply,
          Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hne, ↓reduceIte,
          mul_zero, zero_mul]
      · have h2 : (finProdFinEquiv.symm
            (Fin.cast (pow_eq_pow_sub_mul_pow pₛ le_rfl) γ)).2 = γ := by
          have heq : Fin.cast (pow_eq_pow_sub_mul_pow pₛ le_rfl) γ =
              finProdFinEquiv (⟨0, by simp⟩, γ) :=
            Fin.ext <| by simp [finProdFinEquiv_apply_val]
          rw [heq, Equiv.symm_apply_apply]
        simp only [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply,
          Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, pttkRightSuffixTranspose_self,
          Matrix.of_apply, Matrix.one_apply, hα0, h2, ↓reduceIte, mul_one, one_mul]
  | succ t ih =>
      intro m hm hdiff
      have hlt : m < d := by omega
      rw [ttmvRightAux_lt T hrLast xhat hm hlt, Matrix.flattenMat_mul_right,
        Matrix.transpose_transpose]
      have hdim :
          (ranks ⟨d + dθ + (m + 1), Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ * pₛ) * pₛ ^ m =
            ranks ⟨d + dθ + (m + 1), Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ *
              pₛ ^ (m + 1) := by rw [Nat.mul_assoc, ← pow_succ']
      have hzCast :
          (fun idx : Fin ((ranks ⟨d + dθ + (m + 1),
              Nat.lt_succ_of_le (add_add_le_deltaDim hlt)⟩ * pₛ) * pₛ ^ m) ↦
            ttmvRightAux T hrLast xhat (m + 1) hlt (Fin.cast hdim idx)) =
          (((pttkRightSuffixTranspose T (m + 1) hlt ⊗ₖ
              (1 : Matrix (Fin (pₛ ^ (m + 1))) (Fin (pₛ ^ (m + 1))) ℝ)).submatrix
            ((finCongr hdim).trans finProdFinEquiv.symm)
            ((finCongr (pow_eq_pow_sub_mul_pow pₛ hlt)).trans finProdFinEquiv.symm)) *ᵥ
            xhat) := by rw [ih (m + 1) hlt (by omega)]; rfl
      rw [hzCast, Matrix.mulVec_mulVec]; congr 1
      rw [pttkRightSuffixTranspose_lt_eq T hm hlt]
      have h1 : (1 : Matrix (Fin (pₛ ^ m)) (Fin (pₛ ^ m)) ℝ) =
          (1 : Matrix (Fin (pₛ ^ m)) (Fin (pₛ ^ m)) ℝ) * 1 := (Matrix.mul_one 1).symm
      conv_rhs =>
        rw [h1, Matrix.mul_kronecker_mul,
          ← Matrix.submatrix_mul_equiv _ _ finProdFinEquiv.symm finProdFinEquiv.symm
            ((finCongr (pow_eq_pow_sub_mul_pow pₛ hm)).trans finProdFinEquiv.symm)]
      congr 1; ext r c
      obtain ⟨⟨q, γ⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨β, s⟩, rfl⟩ := finProdFinEquiv.surjective q
      have hpow3 : (pₛ ^ (d - (m + 1)) * pₛ) * pₛ ^ m = pₛ ^ d := by
        rw [← pow_sub_succ pₛ hlt, ← pow_eq_pow_sub_mul_pow pₛ hm]
      obtain ⟨c₀, rfl⟩ := (finCongr hpow3).surjective c
      obtain ⟨⟨q', γ'⟩, rfl⟩ := finProdFinEquiv.surjective c₀
      obtain ⟨⟨u', s'⟩, rfl⟩ := finProdFinEquiv.surjective q'
      have hr_rhs : finProdFinEquiv.symm (finCongr hdim
          (finProdFinEquiv (finProdFinEquiv (β, s), γ))) =
          (β, Fin.cast (pow_succ' pₛ m).symm (finProdFinEquiv (s, γ))) :=
        finProdFinEquiv.symm_apply_eq.mpr <| Fin.ext <| by
          simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, pow_succ']; ring
      have hc_rhs : finProdFinEquiv.symm (finCongr (pow_eq_pow_sub_mul_pow pₛ hlt)
          (finCongr hpow3 (finProdFinEquiv (finProdFinEquiv (u', s'), γ')))) =
          (u', Fin.cast (pow_succ' pₛ m).symm (finProdFinEquiv (s', γ'))) :=
        finProdFinEquiv.symm_apply_eq.mpr <| Fin.ext <| by
          simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, pow_succ']; ring
      have hc_lhs : finProdFinEquiv.symm (finCongr (pow_eq_pow_sub_mul_pow pₛ hm)
          (finCongr hpow3 (finProdFinEquiv (finProdFinEquiv (u', s'), γ')))) =
          (Fin.cast (pow_sub_succ pₛ hlt).symm (finProdFinEquiv (u', s')), γ') :=
        finProdFinEquiv.symm_apply_eq.mpr <| Fin.ext <| by
          simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
      have hc_lhs2 : finProdFinEquiv.symm (finCongr (pow_sub_succ pₛ hlt)
          (Fin.cast (pow_sub_succ pₛ hlt).symm (finProdFinEquiv (u', s')))) = (u', s') := by simp
      simp only [Matrix.submatrix_apply, Equiv.trans_apply, hr_rhs, hc_rhs, hc_lhs,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, hc_lhs2, Matrix.one_apply,
        Fin.cast_inj, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
      by_cases hs : s = s' <;> by_cases hγ : γ = γ' <;> simp [hs, hγ]

/-- Implicit right spatial TT-core contraction loop computing
$\mathbf{R}_b^\top \widehat{\mathbf{x}}_\tau \in \mathbb{R}^{r_{b, d+d_\theta}}$ via repeated
`Matrix.reshapeVec`, right-multiplication by $(\mathbf{G}_{b, \Delta - i}^{\{1\}})^\top$, and
`Matrix.flattenMat` without forming $\mathbf{R}_b$ explicitly. -/
def ttmvRightLoop {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) (xhat : Fin (pₛ ^ d) → ℝ) :
    Fin (ranks ⟨d + dθ, Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le d))⟩) → ℝ :=
  fun α ↦ ttmvRightAux T hrLast xhat 0 (Nat.zero_le d) (Fin.cast (by simp) α)

/-- Definitional expansion of `ttmvRightLoop` at boundary index `m = 0`. -/
theorem ttmvRightLoop_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) (xhat : Fin (pₛ ^ d) → ℝ) :
    ttmvRightLoop T hrLast xhat =
      fun α ↦ ttmvRightAux T hrLast xhat 0 (Nat.zero_le d) (Fin.cast (by simp) α) := by rfl

/-- **Correctness of `ttmvRightLoop`**: for all spatial dimensions `d : ℕ` and any TT
decomposition with right boundary rank `1`, the implicit right reshape/flatten loop equals
`pttkRightMatTranspose T *ᵥ xhat`. -/
theorem ttmvRightLoop_eq_mulVec {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrLast : ranks (Fin.last (deltaDim d dθ)) = 1) (xhat : Fin (pₛ ^ d) → ℝ) :
    ttmvRightLoop T hrLast xhat = pttkRightMatTranspose T *ᵥ xhat := by
  ext α
  rw [ttmvRightLoop_def, ttmvRightAux_eq T hrLast xhat d 0 (Nat.zero_le d) (Nat.sub_zero d),
    pttkRightMatTranspose_def]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrow : finProdFinEquiv.symm (Fin.cast (by simp) α :
      Fin (ranks ⟨d + dθ + 0, Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le d))⟩ *
        pₛ ^ 0)) =
      ((α : Fin (ranks ⟨d + dθ + 0, Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le d))⟩)),
       (⟨0, Nat.one_pos⟩ : Fin (pₛ ^ 0))) :=
    finProdFinEquiv.symm_apply_eq.mpr <| Fin.ext <| by
      simp only [Fin.val_cast, finProdFinEquiv_apply_val, pow_zero, one_mul, zero_add]
  have hcol : finProdFinEquiv.symm (Fin.cast (pow_eq_pow_sub_mul_pow pₛ (Nat.zero_le d)) c) =
      (finCongr (congrArg (pₛ ^ ·) (Nat.sub_zero d)) c, (⟨0, Nat.one_pos⟩ : Fin (pₛ ^ 0))) :=
    finProdFinEquiv.symm_apply_eq.mpr <| Fin.ext <| by
      simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, pow_zero, one_mul,
        zero_add]
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply, id_eq, hrow, hcol,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one]

end RightLoop

/-! ### 3. Implicit Left Spatial TT-Core Contraction Loop -/

section LeftLoop

/-- Tail-recursive auxiliary loop for the implicit left TT-core contraction over `k ≤ d` with
outer width `q`, computing `((I_q ⊗ L_{b, ≤ k}) z)` via `Matrix.reshapeVec`, left-multiplication
by `pttkLeftCoreUnfold2`, and `Matrix.flattenMat`. -/
def ttmvLeftAux {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrZero : ranks 0 = 1) :
    (k : ℕ) → (hk : k ≤ d) → (q : ℕ) →
      (Fin (q * ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩) → ℝ) → Fin (q * pₛ ^ k) → ℝ
  | 0, _, q, z =>
      fun idx ↦ z (Fin.cast (by change q * pₛ ^ 0 = q * ranks 0; rw [pow_zero, hrZero]) idx)
  | k + 1, hk, q, z =>
      let w : Fin (q * (pₛ * ranks ⟨k,
          Nat.lt_succ_of_le (le_deltaDim_of_le (Nat.le_of_succ_le hk))⟩)) → ℝ :=
        Matrix.flattenMat (pttkLeftCoreUnfold2 T k hk * Matrix.reshapeVec z)
      fun idx ↦
        ttmvLeftAux T hrZero k (Nat.le_of_succ_le hk) (q * pₛ)
          (fun j ↦ w (Fin.cast (Nat.mul_assoc q pₛ _) j))
          (Fin.cast (by rw [pow_succ', ← Nat.mul_assoc]) idx)

/-- Base equation (`k = 0`) of `ttmvLeftAux`. -/
theorem ttmvLeftAux_zero {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrZero : ranks 0 = 1) (h0 : 0 ≤ d) (q : ℕ)
    (z : Fin (q * ranks ⟨0, Nat.lt_succ_of_le (le_deltaDim_of_le h0)⟩) → ℝ) :
    ttmvLeftAux T hrZero 0 h0 q z =
      fun idx ↦
        z (Fin.cast (by change q * pₛ ^ 0 = q * ranks 0; rw [pow_zero, hrZero]) idx) := by rfl

/-- Step equation (`k + 1`) of `ttmvLeftAux`. -/
theorem ttmvLeftAux_succ {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrZero : ranks 0 = 1) (k : ℕ) (hk : k + 1 ≤ d) (q : ℕ)
    (z : Fin (q * ranks ⟨k + 1, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩) → ℝ) :
    ttmvLeftAux T hrZero (k + 1) hk q z =
      fun idx ↦
        ttmvLeftAux T hrZero k (Nat.le_of_succ_le hk) (q * pₛ)
          (fun j ↦ Matrix.flattenMat (pttkLeftCoreUnfold2 T k hk * Matrix.reshapeVec z)
            (Fin.cast (Nat.mul_assoc q pₛ _) j))
          (Fin.cast (by rw [pow_succ', ← Nat.mul_assoc]) idx) := by rfl

private lemma ttmvLeftAux_eq {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrZero : ranks 0 = 1) :
    ∀ (k : ℕ) (hk : k ≤ d) (q : ℕ)
      (z : Fin (q * ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩) → ℝ),
      ttmvLeftAux T hrZero k hk q z =
        ((((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ pttkLeftPrefix T k hk).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ z)
  | 0, hk, q, z => by
      ext idx; rw [ttmvLeftAux_zero]; dsimp only
      obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective idx
      have hv0 : v.1 = 0 := Nat.lt_one_iff.mp (by simpa using v.2)
      let c₀ : Fin (q * ranks ⟨0, Nat.lt_succ_of_le (le_deltaDim_of_le hk)⟩) :=
        finProdFinEquiv (u, ⟨0, by change 0 < ranks 0; rw [hrZero]; exact Nat.one_pos⟩)
      have hcast :
          Fin.cast (by change q * pₛ ^ 0 = q * ranks 0; rw [pow_zero, hrZero])
            (finProdFinEquiv (u, v)) = c₀ := Fin.ext <| by
        simp only [Fin.val_cast, finProdFinEquiv_apply_val, c₀]
        change (v : ℕ) + pₛ ^ 0 * (u : ℕ) = 0 + ranks 0 * (u : ℕ)
        rw [hv0, pow_zero, hrZero]
      rw [hcast]; simp only [Matrix.mulVec, dotProduct]; symm
      refine (Finset.sum_eq_single c₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · intro c _ hc
        obtain ⟨⟨u', β⟩, rfl⟩ := finProdFinEquiv.surjective c
        have hβ0 : β.1 = 0 := by have : β.1 < ranks 0 := β.2; omega
        have hne : u ≠ u' := fun hu ↦
          hc (by subst hu; simp only [c₀]; congr 2; ext; exact hβ0)
        simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, hne, ↓reduceIte, zero_mul]
      · simp only [c₀, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
          pttkLeftPrefix_zero, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one, one_mul]
  | k + 1, hk, q, z => by
      rw [ttmvLeftAux_succ]
      have hk' : k ≤ d := Nat.le_of_succ_le hk
      let w : Fin (q * (pₛ * ranks ⟨k, Nat.lt_succ_of_le (le_deltaDim_of_le hk')⟩)) → ℝ :=
        Matrix.flattenMat (pttkLeftCoreUnfold2 T k hk * Matrix.reshapeVec z)
      have hw : w =
          ((((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ pttkLeftCoreUnfold2 T k hk).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ z) :=
        Matrix.flattenMat_mul_left (pttkLeftCoreUnfold2 T k hk) z
      have houter :
          (fun idx : Fin (q * pₛ ^ (k + 1)) ↦
            ttmvLeftAux T hrZero k hk' (q * pₛ)
              (fun j ↦ w (Fin.cast (Nat.mul_assoc q pₛ _) j))
              (Fin.cast (by rw [pow_succ', ← Nat.mul_assoc]) idx)) =
          ((((1 : Matrix (Fin (q * pₛ)) (Fin (q * pₛ)) ℝ) ⊗ₖ pttkLeftPrefix T k hk').submatrix
            ((finCongr (by rw [pow_succ', ← Nat.mul_assoc])).trans finProdFinEquiv.symm)
            ((finCongr (Nat.mul_assoc q pₛ _).symm).trans finProdFinEquiv.symm)) *ᵥ w) := by
        rw [ttmvLeftAux_eq T hrZero k hk' (q * pₛ)
          (fun idx ↦ w (Fin.cast (Nat.mul_assoc q pₛ _) idx))]
        ext idx
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.trans_apply,
          finCongr_apply]
        exact Fintype.sum_equiv (finCongr (Nat.mul_assoc q pₛ _)) _ _ fun j ↦ by simp
      rw [houter, hw, Matrix.mulVec_mulVec]; congr 1
      rw [pttkLeftPrefix_succ_eq T k hk]
      have h1 : (1 : Matrix (Fin q) (Fin q) ℝ) = (1 : Matrix (Fin q) (Fin q) ℝ) * 1 :=
        (Matrix.mul_one 1).symm
      conv_rhs =>
        rw [h1, Matrix.mul_kronecker_mul,
          ← Matrix.submatrix_mul_equiv _ _ finProdFinEquiv.symm finProdFinEquiv.symm
            finProdFinEquiv.symm]
      congr 1; ext r c
      obtain ⟨⟨u, γ₀⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨γ₁, rfl⟩ := (finCongr (pow_succ' pₛ k).symm).surjective γ₀
      obtain ⟨⟨s, γ⟩, rfl⟩ := finProdFinEquiv.surjective γ₁
      obtain ⟨⟨u', c₀⟩, rfl⟩ := finProdFinEquiv.surjective c
      obtain ⟨⟨s', α⟩, rfl⟩ := finProdFinEquiv.surjective c₀
      have hr_lhs : finProdFinEquiv.symm (finCongr (by rw [pow_succ', ← Nat.mul_assoc])
          (finProdFinEquiv (u, finCongr (pow_succ' pₛ k).symm (finProdFinEquiv (s, γ))))) =
          (finProdFinEquiv (u, s), γ) :=
        finProdFinEquiv.symm_apply_eq.mpr <| Fin.ext <| by
          simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, pow_succ']; ring
      have hc_lhs : finProdFinEquiv.symm (finCongr (Nat.mul_assoc q pₛ _).symm
          (finProdFinEquiv (u', finProdFinEquiv (s', α)))) = (finProdFinEquiv (u', s'), α) :=
        finProdFinEquiv_symm_assoc_symm u' s' α
      simp only [Matrix.submatrix_apply, Equiv.trans_apply, hr_lhs, hc_lhs,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
      by_cases hu : u = u' <;> by_cases hs : s = s' <;> simp [hu, hs]

/-- Implicit left spatial TT-core contraction loop computing
$\mathbf{L}_b \mathbf{w} \in \mathbb{R}^{p_s^d}$ via repeated `Matrix.reshapeVec`,
left-multiplication by $\mathbf{G}_{b, d - i}^{\{2\}}$, and `Matrix.flattenMat` without forming
$\mathbf{L}_b$ explicitly. -/
def ttmvLeftLoop {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrZero : ranks 0 = 1)
    (w : Fin (ranks ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩) → ℝ) : Fin (pₛ ^ d) → ℝ :=
  fun idx ↦
    ttmvLeftAux T hrZero d le_rfl 1 (fun j ↦ w (Fin.cast (one_mul _) j))
      (Fin.cast (one_mul _).symm idx)

/-- Definitional expansion of `ttmvLeftLoop` at initial width `q = 1`. -/
theorem ttmvLeftLoop_def {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrZero : ranks 0 = 1)
    (w : Fin (ranks ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩) → ℝ) :
    ttmvLeftLoop T hrZero w =
      fun idx ↦
        ttmvLeftAux T hrZero d le_rfl 1 (fun j ↦ w (Fin.cast (one_mul _) j))
          (Fin.cast (one_mul _).symm idx) := by rfl

/-- **Correctness of `ttmvLeftLoop`**: for all spatial dimensions `d : ℕ` and any TT
decomposition with left boundary rank `1`, the implicit left reshape/flatten loop equals
`pttkLeftMat T *ᵥ w`. -/
theorem ttmvLeftLoop_eq_mulVec {d dθ pₛ pθ : ℕ} {ranks : Fin (deltaDim d dθ + 1) → ℕ}
    (T : TensorTrain.TTDecomposition (deltaDim d dθ) (pttkModeDims d dθ pₛ pθ) ranks ℝ)
    (hrZero : ranks 0 = 1)
    (w : Fin (ranks ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩) → ℝ) :
    ttmvLeftLoop T hrZero w = pttkLeftMat T *ᵥ w := by
  ext idx
  rw [ttmvLeftLoop_def, ttmvLeftAux_eq T hrZero d le_rfl 1, pttkLeftMat_def]
  simp only [Matrix.mulVec, dotProduct]
  refine ((finCongr
      (one_mul (ranks ⟨d, Nat.lt_succ_of_le (le_deltaDim_of_le le_rfl)⟩))).symm.sum_comp
    _).symm.trans (Finset.sum_congr rfl fun β _ ↦ ?_)
  simp only [Matrix.submatrix_apply, finCongr_symm_apply, symm_cast_one_mul,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul,
    Fin.cast_cast, Fin.cast_refl, id_eq]

end LeftLoop

/-! ### 4. Implicit TT-Coupling Multiplication and Explicit $d = 2$ Expansion -/

section CouplingMulVec

/-- Implicit TT-coupling matrix-vector product computing
$\mathbf{C}_b(\vec{\theta}) \widehat{\mathbf{x}}_\tau =
\mathbf{L}_b (\mathbf{H}_b(\vec{\theta}) (\mathbf{R}_b^\top \widehat{\mathbf{x}}_\tau))$
via `ttmvRightLoop`, `pttkOnlineParamMat`, and `ttmvLeftLoop` without forming $\mathbf{L}_b$,
$\mathbf{R}_b$, or $\mathbf{C}_b(\vec{\theta})$ explicitly. -/
noncomputable def ttmvCoupleMulVec {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)
    (xhat : Fin (pₛ ^ d) → ℝ) : Fin (pₛ ^ d) → ℝ :=
  ttmvLeftLoop (F.ffTT b) (F.ffRankZero b)
    (pttkOnlineParamMat (F.ffTT b) Bθ hpθ θ *ᵥ ttmvRightLoop (F.ffTT b) (F.ffRankLast b) xhat)

/-- Definitional expansion of `ttmvCoupleMulVec`. -/
theorem ttmvCoupleMulVec_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)
    (xhat : Fin (pₛ ^ d) → ℝ) :
    ttmvCoupleMulVec F Bθ hpθ θ b xhat =
      ttmvLeftLoop (F.ffTT b) (F.ffRankZero b)
        (pttkOnlineParamMat (F.ffTT b) Bθ hpθ θ *ᵥ
          ttmvRightLoop (F.ffTT b) (F.ffRankLast b) xhat) := by rfl

/-- **Correctness of implicit TT-coupling multiplication**: for all spatial dimensions `d : ℕ`,
`ttmvCoupleMulVec` equals matrix-vector multiplication by `paramH2OnlineCoupling`. -/
theorem ttmvCoupleMulVec_eq_mulVec {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ)
    (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)
    (xhat : Fin (pₛ ^ d) → ℝ) :
    ttmvCoupleMulVec F Bθ hpθ θ b xhat = paramH2OnlineCoupling F Bθ hpθ θ b *ᵥ xhat := by
  rw [ttmvCoupleMulVec_def, ttmvRightLoop_eq_mulVec, ttmvLeftLoop_eq_mulVec,
    paramH2OnlineCoupling_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Explicit three-step $d = 2$ vec-Kronecker expansion of `ttmvCoupleMulVec`**:
for $d = 2$, the implicit TT-coupling product decomposes into
$\widehat{\mathbf{x}}_1 = \mathrm{vec}(\mathrm{reshape}(\widehat{\mathbf{x}}, [p_s, p_s])
(\mathbf{G}_{b, \Delta}^{\{1\}})^\top)$,
$\widehat{\mathbf{x}}_2 = \mathbf{G}_{b, 2}^{\{2\}} \mathbf{H}_b(\vec{\theta})
\mathbf{G}_{b, 2 + d_\theta + 1}^{\{1\}} \widehat{\mathbf{x}}_1$, and
$\mathrm{vec}(\mathbf{G}_{b, 1}^{\{2\}}
\mathrm{reshape}(\widehat{\mathbf{x}}_2, [r_{b, 1}, p_s]))$. -/
theorem ttmvCoupleMulVec_fin_two {dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} {B : ClusterTree.Box 2} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode 2 lmax × ClusterTree.DyadicNode 2 lmax)
    (xhat : Fin (pₛ ^ 2) → ℝ) :
    let xhat₁ := Matrix.flattenMat
      (Matrix.reshapeVec (m := pₛ) (n := pₛ) (xhat ∘ Fin.cast (sq pₛ).symm) *
        (pttkLastRightCoreMat (F.ffTT b) (by decide) (F.ffRankLast b))ᵀ)
    let xhat₂ := pttkLeftCoreUnfold2 (F.ffTT b) 1 (by decide) *ᵥ
      (pttkOnlineParamMat (F.ffTT b) Bθ hpθ θ *ᵥ
        (pttkRightCoreUnfold1 (F.ffTT b) 0 (by decide) *ᵥ xhat₁))
    ttmvCoupleMulVec F Bθ hpθ θ b xhat =
      Matrix.flattenMat
        (pttkFirstLeftCoreMat (F.ffTT b) (by decide) (F.ffRankZero b) *
          Matrix.reshapeVec xhat₂) ∘ Fin.cast (sq pₛ) := by
  dsimp only
  let T := F.ffTT b
  have hright1 :
      (fun idx : Fin (F.ffRanks b ⟨2 + dθ + 1,
          Nat.lt_succ_of_le (add_add_le_deltaDim (by decide : 1 ≤ 2))⟩ * pₛ) ↦
        ttmvRightAux T (F.ffRankLast b) xhat 1 (by decide) (Fin.cast (by rw [pow_one]) idx)) =
      Matrix.flattenMat
        (Matrix.reshapeVec (m := pₛ) (n := pₛ) (xhat ∘ Fin.cast (sq pₛ).symm) *
          (pttkLastRightCoreMat T (by decide) (F.ffRankLast b))ᵀ) := by
    rw [ttmvRightAux_lt T (F.ffRankLast b) xhat (by decide : 1 ≤ 2) (by decide : 1 < 2),
      ttmvRightAux_self]
    ext idx; obtain ⟨⟨α, s⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hcast_idx : Fin.cast (by rw [pow_one]) (finProdFinEquiv (α, s)) =
        finProdFinEquiv (α, Fin.cast (pow_one pₛ).symm s) :=
      Fin.ext <| by simp [finProdFinEquiv_apply_val]
    rw [hcast_idx, Matrix.flattenMat_finProdFinEquiv, Matrix.flattenMat_finProdFinEquiv,
      Matrix.mul_apply, Matrix.mul_apply, pttkLastRightCoreMat_def]
    let eCol := finCongr (last_right_rank_mul_eq (F.ffRankLast b) rfl
      (Nat.lt_succ_of_le (add_add_le_deltaDim (by decide : 1 < 2))) rfl :
      F.ffRanks b ⟨2 + dθ + 2, _⟩ * pₛ = pₛ)
    refine (eCol.symm.sum_comp _).symm.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
    simp only [Matrix.reshapeVec_apply, Function.comp_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq]
    congr 2; ext; simp [eCol, finProdFinEquiv_apply_val]
  have hright0 :
      ttmvRightLoop T (F.ffRankLast b) xhat =
      pttkRightCoreUnfold1 T 0 (by decide) *ᵥ
        Matrix.flattenMat
          (Matrix.reshapeVec (m := pₛ) (n := pₛ) (xhat ∘ Fin.cast (sq pₛ).symm) *
            (pttkLastRightCoreMat T (by decide) (F.ffRankLast b))ᵀ) := by
    rw [ttmvRightLoop_def,
      ttmvRightAux_lt T (F.ffRankLast b) xhat (Nat.zero_le 2) (by decide : 0 < 2), ← hright1]
    ext α
    have hcast_α : (Fin.cast (by simp) α :
        Fin (F.ffRanks b ⟨2 + dθ + 0,
          Nat.lt_succ_of_le (add_add_le_deltaDim (Nat.zero_le 2))⟩ * pₛ ^ 0)) =
        finProdFinEquiv
          ((α : Fin (F.ffRanks b ⟨2 + dθ + 0, _⟩)), (⟨0, Nat.one_pos⟩ : Fin (pₛ ^ 0))) :=
      Fin.ext <| by
        simp only [Fin.val_cast, finProdFinEquiv_apply_val, pow_zero, one_mul, zero_add]
    rw [hcast_α, Matrix.flattenMat_finProdFinEquiv, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Matrix.reshapeVec_apply, Matrix.transpose_apply, mul_comm]
    congr 2; ext; simp only [Fin.val_cast, finProdFinEquiv_apply_val, pow_zero, one_mul, zero_add]
  rw [ttmvCoupleMulVec_def, hright0]
  set vMid := pttkOnlineParamMat T Bθ hpθ θ *ᵥ
    (pttkRightCoreUnfold1 T 0 (by decide) *ᵥ
      Matrix.flattenMat
        (Matrix.reshapeVec (m := pₛ) (n := pₛ) (xhat ∘ Fin.cast (sq pₛ).symm) *
          (pttkLastRightCoreMat T (by decide) (F.ffRankLast b))ᵀ))
  rw [ttmvLeftLoop_def, ttmvLeftAux_succ, ttmvLeftAux_succ, ttmvLeftAux_zero]
  have hw2 :
      (fun idx : Fin ((1 * pₛ) * F.ffRanks b ⟨1,
          Nat.lt_succ_of_le (le_deltaDim_of_le (by decide : 1 ≤ 2))⟩) ↦
        Matrix.flattenMat
          (pttkLeftCoreUnfold2 T 1 (by decide) *
            Matrix.reshapeVec (fun j : Fin (1 * F.ffRanks b ⟨2,
                Nat.lt_succ_of_le (le_deltaDim_of_le (le_rfl : 2 ≤ 2))⟩) ↦
              vMid (Fin.cast (one_mul _) j)))
          (Fin.cast (Nat.mul_assoc 1 pₛ _) idx)) =
      fun idx ↦
        (pttkLeftCoreUnfold2 T 1 (by decide) *ᵥ vMid) (Fin.cast (by rw [one_mul]) idx) := by
    ext idx
    have hidx : Fin.cast (Nat.mul_assoc 1 pₛ _) idx =
        finProdFinEquiv (⟨0, Nat.one_pos⟩, Fin.cast (by rw [one_mul]) idx) :=
      Fin.ext <| by simp [finProdFinEquiv_apply_val]
    rw [hidx, Matrix.flattenMat_finProdFinEquiv, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Matrix.reshapeVec_apply]; congr 2
  rw [hw2]; ext idx
  simp only [Function.comp_apply, Fin.cast_cast, pttkFirstLeftCoreMat_def]
  obtain ⟨⟨s₂, s₁⟩, hpair⟩ := finProdFinEquiv.surjective (Fin.cast (sq pₛ) idx)
  rw [← hpair, Matrix.flattenMat_finProdFinEquiv]
  have hval := congrArg Fin.val hpair
  simp only [Fin.val_cast, finProdFinEquiv_apply_val] at hval
  have hcast_irrel :
      ∀ h : pₛ ^ 2 = (1 * pₛ) * (pₛ * F.ffRanks b ⟨0,
          Nat.lt_succ_of_le (le_deltaDim_of_le (Nat.zero_le 2))⟩),
        Fin.cast h idx =
          finProdFinEquiv (Fin.cast (one_mul pₛ).symm s₂,
            finProdFinEquiv (s₁,
              ⟨0, by change 0 < F.ffRanks b 0; rw [F.ffRankZero b]; exact Nat.one_pos⟩)) :=
    fun _ ↦ Fin.ext <| by
      simp only [Fin.val_cast, finProdFinEquiv_apply_val]
      change (idx : ℕ) = (0 + F.ffRanks b 0 * (s₁ : ℕ)) + (pₛ * F.ffRanks b 0) * (s₂ : ℕ)
      rw [F.ffRankZero b, mul_one, one_mul, zero_add]; exact hval.symm
  rw [hcast_irrel, Matrix.flattenMat_finProdFinEquiv, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, Matrix.reshapeVec_apply]
  congr 2; ext
  simp only [finCongr_symm_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  change (0 : ℕ) + F.ffRanks b 0 * (s₁ : ℕ) = s₁
  rw [F.ffRankZero b, one_mul, zero_add]

/-- **Explicit three-step $d = 2$ vec-Kronecker formula for `paramH2OnlineCoupling`**:
multiplying `paramH2OnlineCoupling` by `xhat` when $d = 2$ equals the explicit three-step
reshape/flatten evaluation. -/
theorem paramH2OnlineCoupling_mulVec_fin_two {dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} {B : ClusterTree.Box 2} {pₛ pθ : ℕ}
    (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (b : ClusterTree.DyadicNode 2 lmax × ClusterTree.DyadicNode 2 lmax)
    (xhat : Fin (pₛ ^ 2) → ℝ) :
    let xhat₁ := Matrix.flattenMat
      (Matrix.reshapeVec (m := pₛ) (n := pₛ) (xhat ∘ Fin.cast (sq pₛ).symm) *
        (pttkLastRightCoreMat (F.ffTT b) (by decide) (F.ffRankLast b))ᵀ)
    let xhat₂ := pttkLeftCoreUnfold2 (F.ffTT b) 1 (by decide) *ᵥ
      (pttkOnlineParamMat (F.ffTT b) Bθ hpθ θ *ᵥ
        (pttkRightCoreUnfold1 (F.ffTT b) 0 (by decide) *ᵥ xhat₁))
    paramH2OnlineCoupling F Bθ hpθ θ b *ᵥ xhat =
      Matrix.flattenMat
        (pttkFirstLeftCoreMat (F.ffTT b) (by decide) (F.ffRankZero b) *
          Matrix.reshapeVec xhat₂) ∘ Fin.cast (sq pₛ) := by
  dsimp only; rw [← ttmvCoupleMulVec_eq_mulVec]; exact ttmvCoupleMulVec_fin_two F Bθ hpθ θ b xhat

end CouplingMulVec

/-! ### 5. Full Three-Stage Modified $\mathcal{H}^2$-Matrix MVM -/

section ModifiedH2MVM

/-- Full three-stage Modified $\mathcal{H}^2$-Matrix–vector multiplication:
1. Upward pass `fastForward` computing $\widehat{\mathbf{x}}_\tau$ for all cluster nodes;
2. Multiplication stage accumulating `ttmvCoupleMulVec` over far-field blocks and scattering
   `paramNearFieldBlock` products over near-field blocks;
3. Downward pass `fastBackward` from `ClusterTree.DyadicNode.root d lmax`. -/
noncomputable def modifiedH2MVM {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  let xhat := fastForward X B pₛ hpₛ x
  let yhat : ClusterTree.DyadicNode d lmax → (Fin (pₛ ^ d) → ℝ) := fun σ ↦
    ∑ b ∈ (farFieldBlocks (lmax := lmax) B η).filter (fun b ↦ b.1 = σ),
      ttmvCoupleMulVec F Bθ hpθ θ b (xhat b.2)
  let yNear := ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
    scatterBlockVec T b.1 (paramNearFieldBlock F Bθ hpθ θ b *ᵥ vecRestrict T b.2 x)
  yNear + fastBackward X B pₛ hpₛ yhat (ClusterTree.DyadicNode.root d lmax)

/-- Definitional expansion of `modifiedH2MVM`. -/
theorem modifiedH2MVM_def {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (x : Fin n → ℝ) :
    modifiedH2MVM hpₛ F η Bθ hpθ θ x =
      (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
        scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) b.1
          (paramNearFieldBlock F Bθ hpθ θ b *ᵥ
            vecRestrict (ClusterTree.bisectClusterTree lmax X B) b.2 x)) +
      fastBackward X B pₛ hpₛ
        (fun σ ↦ ∑ b ∈ (farFieldBlocks (lmax := lmax) B η).filter (fun b ↦ b.1 = σ),
          ttmvCoupleMulVec F Bθ hpθ θ b (fastForward X B pₛ hpₛ x b.2))
        (ClusterTree.DyadicNode.root d lmax) := by rfl

/-- Exact step-for-step equivalence between `modifiedH2MVM` and the general three-stage
$\mathcal{H}^2$-matrix MVM `h2MatrixMVMWith` instantiated with `paramH2OnlineCoupling` and
`paramNearFieldBlock`. -/
theorem modifiedH2MVM_eq_h2MatrixMVMWith {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ) (η : ℝ)
    (Bθ : ClusterTree.Box dθ) (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ))
    (x : Fin n → ℝ) :
    modifiedH2MVM hpₛ F η Bθ hpθ θ x =
      h2MatrixMVMWith X B η pₛ hpₛ
        (paramH2OnlineCoupling F Bθ hpθ θ) (paramNearFieldBlock F Bθ hpθ θ) x := by
  rw [modifiedH2MVM_def, h2MatrixMVMWith_def]; congr 2; funext σ
  have hbij :
      (∑ b ∈ (farFieldBlocks (lmax := lmax) B η).filter (fun b ↦ b.1 = σ),
          ttmvCoupleMulVec F Bθ hpθ θ b (fastForward X B pₛ hpₛ x b.2)) =
        ∑ τ ∈ Finset.univ.filter (fun τ ↦ (σ, τ) ∈ farFieldBlocks (lmax := lmax) B η),
          paramH2OnlineCoupling F Bθ hpθ θ (σ, τ) *ᵥ fastForward X B pₛ hpₛ x τ := by
    refine Finset.sum_bij (fun b _ ↦ b.2) ?_ ?_ ?_ ?_
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_mem, hb_eq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hb_eq, Prod.mk.eta]⟩
    · intro b₁ hb₁ b₂ hb₂ h2
      exact Prod.ext ((Finset.mem_filter.mp hb₁).2.trans (Finset.mem_filter.mp hb₂).2.symm) h2
    · intro τ hτ
      exact ⟨(σ, τ), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).2, rfl⟩, rfl⟩
    · intro b hb
      have hb_eq : (σ, b.2) = b := by rw [← (Finset.mem_filter.mp hb).2, Prod.mk.eta]
      rw [hb_eq, ttmvCoupleMulVec_eq_mulVec]
  rw [hbij, Finset.sum_filter]

/-- **Correctness of Modified $\mathcal{H}^2$-Matrix MVM**: for all spatial dimensions `d : ℕ`,
whenever the root bounding box `B` has strictly positive edge lengths in all coordinates,
`modifiedH2MVM` equals matrix-vector multiplication by `paramH2MatrixOnline`. -/
theorem modifiedH2MVM_eq_mulVec {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ)
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (x : Fin n → ℝ) :
    modifiedH2MVM hpₛ F η Bθ hpθ θ x = paramH2MatrixOnline hpₛ F η Bθ hpθ θ *ᵥ x := by
  rw [modifiedH2MVM_eq_h2MatrixMVMWith, paramH2MatrixOnline_def,
    h2MatrixMVMWith_eq_mulVec X B η pₛ hpₛ _ _ hB]

/-- **Exact equivalence of Modified $\mathcal{H}^2$-Matrix MVM and Parametric $\mathcal{H}$-Matrix
MVM**: in exact arithmetic, `modifiedH2MVM` produces the exact same output vector as running
`paramHMatrixMVM` on the precomputed offline factors `F.toParamHMatrixOffline hpₛ`. -/
theorem modifiedH2MVM_eq_paramHMatrixMVM {d dθ lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {pₛ pθ : ℕ}
    (hpₛ : 0 < pₛ) (F : ParamH2OfflineFactors dθ lmax X B pₛ pθ)
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (η : ℝ) (Bθ : ClusterTree.Box dθ)
    (hpθ : 0 < pθ) (θ : EuclideanSpace ℝ (Fin dθ)) (x : Fin n → ℝ) :
    modifiedH2MVM hpₛ F η Bθ hpθ θ x =
      paramHMatrixMVM (F.toParamHMatrixOffline hpₛ) η Bθ hpθ θ x := by
  rw [modifiedH2MVM_eq_mulVec hpₛ F hB η Bθ hpθ θ x,
    paramH2MatrixOnline_eq_paramHMatrixOnline hpₛ F η Bθ hpθ θ, ← paramHMatrixMVM_eq_mulVec]

end ModifiedH2MVM

end Papers.arxiv_2511_03109
