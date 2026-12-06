module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussam Al Daas, Grey Ballard, Laura
   Grigori, Mariana Martinez Aguilar, Arvind K. Saibaba, Bhisham Dev Verma, "Adaptive Randomized
   Tensor Train Rounding Using Khatri–Rao Products", arXiv:2511.03598,
   https://arxiv.org/abs/2511.03598, DOI: https://doi.org/10.1137/25m181708x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03598.ClassicalRounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# KRP Suffix Contractions, Residual Sketching, and Double-QR Basis Expansion

Block-size formulas, Khatri–Rao product (KRP) suffix partial contractions, Algorithm 5 residual
sketching with repaired column-expansion width, residual projection identities, and double-QR
basis re-orthogonalization with incremental next-core block updates from Section 3.3 of Al Daas,
Ballard, Grigori, Martinez Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved under standard
Lean axioms.

## Main declarations

- `maxCoreRank`, `coreMaxPossibleRank`, `initBlockSize`, `incBlockSize`: block-size formulas and
  bounds from Section 3.3.
- `sliceCols`, `krpSuffixContraction`, `krpSuffixContraction_step`,
  `krpSuffixContraction_appendCols`, `sliceCols_krpSuffixContraction`: KRP suffix partial
  contractions and right-to-left recurrence.
- `exists_resdSketching_unrepaired_width_lt`, `expandKRPContractions`, `generateResidualSketch`,
  `expandKRPFactors`, `generateResidualSketch_snd_eq_krpSuffixContraction`,
  `generateResidualSketch_fst_eq_proj_mul`, `generateResidualSketch_fst_eq_krp_proj_mul`:
  Algorithm 5, width-expansion counterexample, and residual
  projection identities.
- `reorthogonalizeBlock`, `expandOrthonormalBasis`, `isOrthonormalCols_expandOrthonormalBasis`,
  `colRange_le_expandOrthonormalBasis`, `appendRows`, `transpose_appendCols_mul_eq_appendRows`:
  double-QR re-orthogonalization and incremental next-core block
  update.

## Source correspondence

- `main.tex` lines 302–365, 483–496.
- `algo/ResdSketching.tex`,
  `algo/KRP_TTRounding_AdapRank_new.tex` (Lines 28–32).

## Formalization Notes

- Algorithm 5 (`algo/ResdSketching.tex:6`) writes `b - col(W_{k+1})` instead of
  `(col(Q) + b) - col(W_{k+1})` for the number of fresh random columns needed when
  `col(W_{k+1}) < col(Q) + b`; `exists_resdSketching_unrepaired_width_lt` exhibits a
  counterexample under the paper's default fractions `(0.1, 0.05)`, and `expandKRPContractions` /
  `generateResidualSketch` use the repaired width `(col(Q) + b) - col(W_{k+1})`.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Block-size formulas and KRP suffix partial contractions -/

section BlockSizesAndKRP

/-- Maximum interior TT bond rank `max_{1 ≤ j ≤ d - 1} r_j` of a rank profile `r`. -/
@[nolint defsWithUnderscore]
def maxCoreRank (d : ℕ) (r : Fin (d + 1) → ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (d + 1) ↦ 0 < j.1 ∧ j.1 < d).sup r

theorem maxCoreRank_def (d : ℕ) (r : Fin (d + 1) → ℕ) :
    maxCoreRank d r = (Finset.univ.filter fun j : Fin (d + 1) ↦ 0 < j.1 ∧ j.1 < d).sup r := by rfl

theorem le_maxCoreRank {d : ℕ} (r : Fin (d + 1) → ℕ) {j : Fin (d + 1)} (hj0 : 0 < j.1)
    (hjd : j.1 < d) : r j ≤ maxCoreRank d r :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hjd⟩)

@[simp, grind =] theorem maxCoreRank_le_iff {d : ℕ} {r : Fin (d + 1) → ℕ} {B : ℕ} :
    maxCoreRank d r ≤ B ↔ ∀ j : Fin (d + 1), 0 < j.1 → j.1 < d → r j ≤ B := by
  simp [maxCoreRank, Finset.sup_le_iff]

/-- Maximum possible rank `min (n_k * rL) rR` of the `k`-th core unfolding `V(Y_k)`. -/
@[nolint defsWithUnderscore]
def coreMaxPossibleRank (n_k rL rR : ℕ) : ℕ := min (n_k * rL) rR

theorem coreMaxPossibleRank_def (n_k rL rR : ℕ) :
    coreMaxPossibleRank n_k rL rR = min (n_k * rL) rR := by rfl

@[simp] theorem coreMaxPossibleRank_le_rows (n_k rL rR : ℕ) :
    coreMaxPossibleRank n_k rL rR ≤ n_k * rL := Nat.min_le_left _ _

@[simp] theorem coreMaxPossibleRank_le_cols (n_k rL rR : ℕ) :
    coreMaxPossibleRank n_k rL rR ≤ rR := Nat.min_le_right _ _

theorem one_le_coreMaxPossibleRank {n_k rL rR : ℕ} (hn : 1 ≤ n_k) (hrL : 1 ≤ rL) (hrR : 1 ≤ rR) :
    1 ≤ coreMaxPossibleRank n_k rL rR :=
  le_min (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hrR

/-- Initial sketching block size `⌈f_init * rBar⌉₊` at mode `k`. -/
@[nolint defsWithUnderscore]
noncomputable def initBlockSize (f_init : ℝ) (rBar : ℕ) : ℕ := ⌈f_init * (rBar : ℝ)⌉₊

theorem initBlockSize_def (f_init : ℝ) (rBar : ℕ) :
    initBlockSize f_init rBar = ⌈f_init * (rBar : ℝ)⌉₊ := by rfl

/-- When `0 < f_init` and `1 ≤ rBar`, the initial block size is at least `1`. -/
theorem one_le_initBlockSize {f_init : ℝ} {rBar : ℕ} (hf : 0 < f_init) (hr : 1 ≤ rBar) :
    1 ≤ initBlockSize f_init rBar :=
  Nat.ceil_pos.mpr (mul_pos hf (Nat.cast_pos.mpr hr))

/-- When `f_init ≤ 1`, the initial block size does not exceed `rBar`. -/
theorem initBlockSize_le {f_init : ℝ} (hf : f_init ≤ 1) (rBar : ℕ) :
    initBlockSize f_init rBar ≤ rBar :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg rBar) hf)

/-- Incremental sketching block size `⌈f_inc * rBar⌉₊` at mode `k`. -/
@[nolint defsWithUnderscore]
noncomputable def incBlockSize (f_inc : ℝ) (rBar : ℕ) : ℕ := ⌈f_inc * (rBar : ℝ)⌉₊

theorem incBlockSize_def (f_inc : ℝ) (rBar : ℕ) :
    incBlockSize f_inc rBar = ⌈f_inc * (rBar : ℝ)⌉₊ := by rfl

/-- When `0 < f_inc` and `1 ≤ rBar`, the incremental block size is at least `1`. -/
theorem one_le_incBlockSize {f_inc : ℝ} {rBar : ℕ} (hf : 0 < f_inc) (hr : 1 ≤ rBar) :
    1 ≤ incBlockSize f_inc rBar :=
  Nat.ceil_pos.mpr (mul_pos hf (Nat.cast_pos.mpr hr))

/-- When `f_inc ≤ 1`, the incremental block size does not exceed `rBar`. -/
theorem incBlockSize_le {f_inc : ℝ} (hf : f_inc ≤ 1) (rBar : ℕ) :
    incBlockSize f_inc rBar ≤ rBar :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg rBar) hf)

/-- Contiguous column slice `M(:, start : start + len)` of a `Fin w`-column matrix. -/
@[nolint defsWithUnderscore]
def sliceCols {α R : Type*} {w : ℕ} (M : Matrix α (Fin w) R) (start len : ℕ)
    (h : start + len ≤ w) : Matrix α (Fin len) R :=
  M.submatrix id fun j : Fin len ↦ ⟨start + j.1, by omega⟩

theorem sliceCols_def {α R : Type*} {w : ℕ} (M : Matrix α (Fin w) R) (start len : ℕ)
    (h : start + len ≤ w) :
    sliceCols M start len h = M.submatrix id fun j : Fin len ↦ ⟨start + j.1, by omega⟩ := by rfl

@[simp, grind =] theorem sliceCols_apply {α R : Type*} {w : ℕ} (M : Matrix α (Fin w) R)
    (start len : ℕ) (h : start + len ≤ w) (i : α) (j : Fin len) :
    sliceCols M start len h i j = M i ⟨start + j.1, by omega⟩ := by rfl

/-- KRP suffix partial contraction `W_s = H(X_{s:d}) (Ω_d ⊙ ⋯ ⊙ Ω_s)` for `s ≤ d`. -/
@[nolint defsWithUnderscore]
def krpSuffixContraction {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (s : ℕ) (hs : s ≤ d) {ℓ : ℕ}
    (Ω : ∀ t : Fin (d - s), Matrix (Fin (n ⟨s + t.1, by omega⟩)) (Fin ℓ) ℝ) :
    Matrix (Fin (r ⟨s, by omega⟩)) (Fin ℓ) ℝ :=
  suffixHorizUnfold T s hs * (piKhatriRao Ω : Matrix (TTSuffixIdx n s) (Fin ℓ) ℝ)

theorem krpSuffixContraction_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (s : ℕ) (hs : s ≤ d) {ℓ : ℕ}
    (Ω : ∀ t : Fin (d - s), Matrix (Fin (n ⟨s + t.1, by omega⟩)) (Fin ℓ) ℝ) :
    krpSuffixContraction T s hs Ω =
      suffixHorizUnfold T s hs * (piKhatriRao Ω : Matrix (TTSuffixIdx n s) (Fin ℓ) ℝ) := by rfl

@[simp, grind =] theorem krpSuffixContraction_apply {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (s : ℕ) (hs : s ≤ d) {ℓ : ℕ}
    (Ω : ∀ t : Fin (d - s), Matrix (Fin (n ⟨s + t.1, by omega⟩)) (Fin ℓ) ℝ)
    (α : Fin (r ⟨s, by omega⟩)) (c : Fin ℓ) :
    krpSuffixContraction T s hs Ω α c =
      ∑ I : TTSuffixIdx n s, suffixHorizUnfold T s hs α I * ∏ t : Fin (d - s), Ω t (I t) c := by
  simp [krpSuffixContraction_def, Matrix.mul_apply, piKhatriRao_apply]

private lemma fin_dep_val_eq {α : Type*} {m : α → ℕ} {a b : α} (f : ∀ x, Fin (m x))
    (h : a = b) : (f a : ℕ) = f b := by
  subst h; rfl

private lemma fin_dep_mat_apply {ι β R : Type*} {m : ι → ℕ} (F : ∀ t, Matrix (Fin (m t)) β R)
    {t₁ t₂ : ι} (ht : t₁ = t₂) {x : Fin (m t₁)} {y : Fin (m t₂)} (hxy : x.1 = y.1) (c : β) :
    F t₁ x c = F t₂ y c := by
  subst ht; rw [Fin.ext hxy]

/-- Right-to-left KRP recurrence `W_s = H(X_s) [W_{s+1} ⊙ Ω_s]` (Equation (3.3), `main.tex:210`). -/
theorem krpSuffixContraction_step {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (s : ℕ) (hs : s < d) {ℓ : ℕ}
    (Ω : ∀ t : Fin (d - s), Matrix (Fin (n ⟨s + t.1, by omega⟩)) (Fin ℓ) ℝ) :
    krpSuffixContraction T s hs.le Ω =
      coreHorizUnfold T s hs *
        ((krpSuffixContraction T (s + 1) hs fun t : Fin (d - (s + 1)) ↦
            (Ω ⟨t.1 + 1, by omega⟩).submatrix
              (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id).khatriRao
          ((Ω ⟨0, by omega⟩).submatrix
            (finCongr (congr_arg n (Fin.ext (Nat.add_zero s)))) id)) := by
  let Ωtail : ∀ t : Fin (d - (s + 1)), Matrix (Fin (n ⟨s + 1 + t.1, by omega⟩)) (Fin ℓ) ℝ :=
    fun t ↦ (Ω ⟨t.1 + 1, by omega⟩).submatrix
      (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id
  let Ωhead : Matrix (Fin (n ⟨s, hs⟩)) (Fin ℓ) ℝ :=
    (Ω ⟨0, by omega⟩).submatrix (finCongr (congr_arg n (Fin.ext (Nat.add_zero s)))) id
  have hpi : ((piKhatriRao Ω : Matrix (TTSuffixIdx n s) (Fin ℓ) ℝ)).submatrix
      (suffixIdxConsEquiv n s hs).symm id =
      (piKhatriRao Ωtail : Matrix (TTSuffixIdx n (s + 1)) (Fin ℓ) ℝ).khatriRao Ωhead := by
    ext ⟨J, x⟩ c
    simp only [submatrix_apply, id_eq, piKhatriRao_apply, khatriRao_apply, Ωtail, Ωhead]
    let e : Fin ((d - (s + 1)) + 1) ≃ Fin (d - s) := finCongr (by omega)
    rw [← e.prod_comp, Fin.prod_univ_succ, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      refine fin_dep_mat_apply Ω (Fin.ext (by simp [e])) ?_ c
      have hne : (e t.succ).1 ≠ 0 := by simp [e]
      simp only [suffixIdxConsEquiv_symm_apply, hne, ↓reduceDIte, Fin.val_cast, finCongr_apply]
      exact fin_dep_val_eq J (Fin.ext (by simp [e]))
    · exact fin_dep_mat_apply Ω (Fin.ext (by simp [e])) (by simp [e]) c
  rw [krpSuffixContraction_def, suffixHorizUnfold_eq_mul_kronecker T s hs]
  have hmul : ∀ {α β β' γ : Type} [Fintype β] [Fintype β'] (e : β ≃ β')
      (A : Matrix α β' ℝ) (B : Matrix β γ ℝ), A.submatrix id e * B = A * B.submatrix e.symm id := by
    intro α β β' γ _ _ e A B; ext i j; simp only [Matrix.mul_apply, submatrix_apply, id_eq]
    exact Fintype.sum_equiv e _ _ fun x ↦ by simp
  rw [hmul (suffixIdxConsEquiv n s hs), hpi, Matrix.mul_assoc, kronecker_mul_khatriRao,
    Matrix.one_mul, ← krpSuffixContraction_def]

theorem krpSuffixContraction_appendCols {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (s : ℕ) (hs : s ≤ d) {ℓ₁ ℓ₂ : ℕ}
    (Ω₁ : ∀ t : Fin (d - s), Matrix (Fin (n ⟨s + t.1, by omega⟩)) (Fin ℓ₁) ℝ)
    (Ω₂ : ∀ t : Fin (d - s), Matrix (Fin (n ⟨s + t.1, by omega⟩)) (Fin ℓ₂) ℝ) :
    appendCols (krpSuffixContraction T s hs Ω₁) (krpSuffixContraction T s hs Ω₂) =
      krpSuffixContraction T s hs (fun t ↦ appendCols (Ω₁ t) (Ω₂ t)) := by
  ext α j; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
    simp [krpSuffixContraction_def, Matrix.mul_apply, piKhatriRao_apply]

theorem sliceCols_krpSuffixContraction {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (s : ℕ) (hs : s ≤ d) {w : ℕ}
    (Ω : ∀ t : Fin (d - s), Matrix (Fin (n ⟨s + t.1, by omega⟩)) (Fin w) ℝ)
    (start len : ℕ) (h : start + len ≤ w) :
    sliceCols (krpSuffixContraction T s hs Ω) start len h =
      krpSuffixContraction T s hs (fun t ↦ sliceCols (Ω t) start len h) := by
  ext α j; simp [krpSuffixContraction_def, sliceCols_def, Matrix.mul_apply, piKhatriRao_apply]

end BlockSizesAndKRP

/-! ### 2. Algorithm 5: Residual sketching using KRPs and width adjustment -/

section ResidualSketchingAlg5

/-- Under the paper's default fractions `(f_init, f_inc) = (1/10, 1/20)` and `rBar = 20`,
`colW < colQ + b` holds while the unrepaired formula `b - colW` is negative in `ℤ` and leaves
fewer than `colQ + b` columns in both `ℤ` and `ℕ`, whereas `(colQ + b) - colW` yields exact width
`colQ + b`. -/
theorem exists_resdSketching_unrepaired_width_lt :
    ∃ (rBar : ℕ) (f_init f_inc : ℝ),
      0 < f_init ∧ f_init < 1 ∧ 0 < f_inc ∧ f_inc < 1 ∧
      let colW := initBlockSize f_init rBar
      let colQ := initBlockSize f_init rBar
      let b := incBlockSize f_inc rBar
      colW < colQ + b ∧
      (b : ℤ) - (colW : ℤ) < 0 ∧
      (colW : ℤ) + ((b : ℤ) - (colW : ℤ)) < (colQ : ℤ) + (b : ℤ) ∧
      colW + (b - colW) < colQ + b ∧
      colW + ((colQ + b) - colW) = colQ + b := by
  refine ⟨20, 1 / 10, 1 / 20, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h1 : initBlockSize (1 / 10) 20 = 2 := by
    rw [initBlockSize_def]
    norm_num
  have h2 : incBlockSize (1 / 20) 20 = 1 := by
    rw [incBlockSize_def]
    norm_num
  dsimp only
  rw [h1, h2]
  omega

/-- Repaired column width `max colW (colQ + b)` after optional KRP partial contraction expansion. -/
@[nolint defsWithUnderscore]
abbrev resdSketchWidth (colW colQ b : ℕ) : ℕ := max colW (colQ + b)

theorem resdSketchWidth_def (colW colQ b : ℕ) :
    resdSketchWidth colW colQ b = max colW (colQ + b) := by rfl

/-- Expand KRP partial contractions `{W_j}_{j=k+1}^d` by `(colQ + b) - colW` fresh KRP columns
whenever `colW < colQ + b` (Algorithm 5, Lines 5–11). -/
@[nolint defsWithUnderscore]
def expandKRPContractions {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d) {colW colQ b : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin (resdSketchWidth colW colQ b)) ℝ :=
  fun t ↦
    if hlt : colW < colQ + b then
      let W_new := krpSuffixContraction T (k + 1 + t.1) (by omega)
        fun u : Fin (d - (k + 1 + t.1)) ↦
          (Ω_new ⟨t.1 + u.1, by omega⟩).submatrix
            (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id
      (appendCols (W t) W_new).submatrix id (finCongr (by dsimp [resdSketchWidth]; omega))
    else
      (W t).submatrix id (finCongr (by dsimp [resdSketchWidth]; omega))

theorem expandKRPContractions_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d) {colW colQ b : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ)
    (t : Fin (d - (k + 1))) :
    expandKRPContractions T k hk W Ω_new t =
      if hlt : colW < colQ + b then
        let W_new := krpSuffixContraction T (k + 1 + t.1) (by omega)
          fun u : Fin (d - (k + 1 + t.1)) ↦
            (Ω_new ⟨t.1 + u.1, by omega⟩).submatrix
              (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id
        (appendCols (W t) W_new).submatrix id (finCongr (by dsimp [resdSketchWidth]; omega))
      else
        (W t).submatrix id (finCongr (by dsimp [resdSketchWidth]; omega)) := by rfl

/-- **Algorithm 5 (`generateResidualSketch`)**: expand partial
contractions when `colW < colQ + b`, slice columns `colQ .. colQ + b - 1` of `W_{k+1}`, and
orthogonalize `S - Q * (Qᵀ * S)` against `Q`. -/
@[nolint defsWithUnderscore]
def generateResidualSketch {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {m : Type*}
    [Fintype m] (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d)
    (Z : Matrix m (Fin (r ⟨k + 1, by omega⟩)) ℝ) {colQ colW : ℕ}
    (Q : Matrix m (Fin colQ) ℝ)
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (b : ℕ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    Matrix m (Fin b) ℝ ×
      (∀ t : Fin (d - (k + 1)),
        Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin (resdSketchWidth colW colQ b)) ℝ) :=
  let W' := expandKRPContractions T k hk W Ω_new
  let W_k1 : Matrix (Fin (r ⟨k + 1, by omega⟩)) (Fin (resdSketchWidth colW colQ b)) ℝ :=
    (W' ⟨0, by omega⟩).submatrix (finCongr (congr_arg r (Fin.ext (Nat.add_zero (k + 1))))) id
  let W_slice := sliceCols W_k1 colQ b (Nat.le_max_right _ _)
  (residualSketch Z Q W_slice, W')

theorem generateResidualSketch_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {m : Type*}
    [Fintype m] (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d)
    (Z : Matrix m (Fin (r ⟨k + 1, by omega⟩)) ℝ) {colQ colW : ℕ} (Q : Matrix m (Fin colQ) ℝ)
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ) (b : ℕ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    generateResidualSketch T k hk Z Q W b Ω_new =
      let W' := expandKRPContractions T k hk W Ω_new
      let W_k1 := (W' ⟨0, by omega⟩).submatrix
        (finCongr (congr_arg r (Fin.ext (Nat.add_zero (k + 1))))) id
      (residualSketch Z Q (sliceCols W_k1 colQ b (Nat.le_max_right _ _)), W') := by rfl

theorem generateResidualSketch_snd_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {m : Type*} [Fintype m] (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d)
    (Z : Matrix m (Fin (r ⟨k + 1, by omega⟩)) ℝ) {colQ colW : ℕ} (Q : Matrix m (Fin colQ) ℝ)
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (b : ℕ) (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    (generateResidualSketch T k hk Z Q W b Ω_new).2 =
      expandKRPContractions T k hk W Ω_new := by rfl

/-- Combined factor matrices `[Ω_old | Ω_new]` matching `expandKRPContractions`. -/
@[nolint defsWithUnderscore]
def expandKRPFactors {d : ℕ} {n : Fin d → ℕ} (k : ℕ) (hk : k + 1 < d) {colW colQ b : ℕ}
    (Ω_old : ∀ t : Fin (d - (k + 1)), Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin (resdSketchWidth colW colQ b)) ℝ :=
  fun t ↦
    if hlt : colW < colQ + b then
      (appendCols (Ω_old t) (Ω_new t)).submatrix id (finCongr (by dsimp [resdSketchWidth]; omega))
    else
      (Ω_old t).submatrix id (finCongr (by dsimp [resdSketchWidth]; omega))

/-- Definitional unfolding of `expandKRPFactors`. -/
theorem expandKRPFactors_def {d : ℕ} {n : Fin d → ℕ} (k : ℕ) (hk : k + 1 < d) {colW colQ b : ℕ}
    (Ω_old : ∀ t : Fin (d - (k + 1)), Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    expandKRPFactors k hk Ω_old Ω_new =
      fun t ↦
        if hlt : colW < colQ + b then
          (appendCols (Ω_old t) (Ω_new t)).submatrix id
            (finCongr (by dsimp [resdSketchWidth]; omega))
        else
          (Ω_old t).submatrix id (finCongr (by dsimp [resdSketchWidth]; omega)) := by
  rfl

/-- Evaluation of `expandKRPFactors` at mode index `t`. -/
@[simp, grind =]
theorem expandKRPFactors_apply {d : ℕ} {n : Fin d → ℕ} (k : ℕ) (hk : k + 1 < d)
    {colW colQ b : ℕ}
    (Ω_old : ∀ t : Fin (d - (k + 1)), Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ)
    (t : Fin (d - (k + 1))) :
    expandKRPFactors k hk Ω_old Ω_new t =
      if hlt : colW < colQ + b then
        (appendCols (Ω_old t) (Ω_new t)).submatrix id
          (finCongr (by dsimp [resdSketchWidth]; omega))
      else
        (Ω_old t).submatrix id (finCongr (by dsimp [resdSketchWidth]; omega)) := by
  rfl

/-- KRP partial-contraction invariant preserved by `generateResidualSketch`. -/
theorem generateResidualSketch_snd_eq_krpSuffixContraction {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {m : Type*} [Fintype m] (T : TTDecomposition d n r ℝ)
    (k : ℕ) (hk : k + 1 < d) (Z : Matrix m (Fin (r ⟨k + 1, by omega⟩)) ℝ) {colQ colW : ℕ}
    (Q : Matrix m (Fin colQ) ℝ)
    (Ω_old : ∀ t : Fin (d - (k + 1)), Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (hW : ∀ t : Fin (d - (k + 1)), W t = krpSuffixContraction T (k + 1 + t.1) (by omega)
      fun u : Fin (d - (k + 1 + t.1)) ↦ (Ω_old ⟨t.1 + u.1, by omega⟩).submatrix
        (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id)
    (b : ℕ) (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ)
    (t : Fin (d - (k + 1))) :
    (generateResidualSketch T k hk Z Q W b Ω_new).2 t =
      krpSuffixContraction T (k + 1 + t.1) (by omega) fun u : Fin (d - (k + 1 + t.1)) ↦
        (expandKRPFactors k hk Ω_old Ω_new ⟨t.1 + u.1, by omega⟩).submatrix
          (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id := by
  dsimp only [generateResidualSketch, expandKRPContractions, expandKRPFactors]
  split_ifs with hlt
  · rw [hW t, krpSuffixContraction_appendCols]
    ext α j
    simp only [submatrix_apply, id_eq, krpSuffixContraction_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ congr_arg (suffixHorizUnfold T _ _ α idx * ·) ?_
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    let j' : Fin (colW + ((colQ + b) - colW)) :=
      finCongr (by dsimp [resdSketchWidth]; omega) j
    change appendCols _ _ _ j' = appendCols _ _ _ j'
    exact Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) j'
  · rw [hW t]
    ext α j
    simp

/-- **Residual Projection Identity (`main.tex:485-492`)**: when `W_{k+1} = H(X_{k+1:d}) * Ω_all`
already has at least `colQ + b` columns, the residual sketch output equals
`((1 - Q * Qᵀ) * (Z * H(X_{k+1:d}))) * sliceCols Ω_all colQ b`. -/
theorem generateResidualSketch_fst_eq_proj_mul {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {m : Type*} [Fintype m] [DecidableEq m] (T : TTDecomposition d n r ℝ)
    (k : ℕ) (hk : k + 1 < d) (Z : Matrix m (Fin (r ⟨k + 1, by omega⟩)) ℝ) {colQ colW : ℕ}
    (Q : Matrix m (Fin colQ) ℝ)
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (b : ℕ) (hcol : colQ + b ≤ colW)
    (Ω_all : Matrix (TTSuffixIdx n (k + 1)) (Fin colW) ℝ)
    (hW0 : (W ⟨0, by omega⟩).submatrix (finCongr (congr_arg r (Fin.ext (Nat.add_zero (k + 1)))))
        id = suffixHorizUnfold T (k + 1) hk.le * Ω_all)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    (generateResidualSketch T k hk Z Q W b Ω_new).1 =
      ((1 - Q * Qᵀ) * (Z * suffixHorizUnfold T (k + 1) hk.le)) * sliceCols Ω_all colQ b hcol := by
  have hnot : ¬ colW < colQ + b := Nat.not_lt.mpr hcol
  rw [generateResidualSketch_def]
  dsimp only [expandKRPContractions]
  rw [residualSketch_eq_one_sub_proj_mul, Matrix.mul_assoc (1 - Q * Qᵀ),
    Matrix.mul_assoc (1 - Q * Qᵀ), Matrix.mul_assoc Z]
  congr 2
  simp only [hnot, ↓reduceDIte]
  ext α j
  simpa [sliceCols_def, Matrix.mul_apply] using
    congr_fun (congr_fun hW0 α) ⟨colQ + j.1, by omega⟩

/-- **KRP Residual Projection Identity (`main.tex:485-492`)**: across both the non-expanding and
column-expanding branches of `generateResidualSketch`, when `W` is the KRP contraction of `Ω_old`,
the residual sketch equals `((1 - Q * Qᵀ) * (Z * H(X_{k+1:d}))) * piKhatriRao Ω_slice`. -/
theorem generateResidualSketch_fst_eq_krp_proj_mul {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {m : Type*} [Fintype m] [DecidableEq m] (T : TTDecomposition d n r ℝ)
    (k : ℕ) (hk : k + 1 < d) (Z : Matrix m (Fin (r ⟨k + 1, by omega⟩)) ℝ) {colQ colW : ℕ}
    (Q : Matrix m (Fin colQ) ℝ)
    (Ω_old : ∀ t : Fin (d - (k + 1)), Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (hW : ∀ t : Fin (d - (k + 1)), W t = krpSuffixContraction T (k + 1 + t.1) (by omega)
      fun u : Fin (d - (k + 1 + t.1)) ↦ (Ω_old ⟨t.1 + u.1, by omega⟩).submatrix
        (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id)
    (b : ℕ) (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    (generateResidualSketch T k hk Z Q W b Ω_new).1 =
      ((1 - Q * Qᵀ) * (Z * suffixHorizUnfold T (k + 1) hk.le)) *
        (piKhatriRao (fun t : Fin (d - (k + 1)) ↦
          sliceCols (expandKRPFactors k hk Ω_old Ω_new t) colQ b (Nat.le_max_right _ _)) :
          Matrix (TTSuffixIdx n (k + 1)) (Fin b) ℝ) := by
  have hsnd := generateResidualSketch_snd_eq_krpSuffixContraction T k hk Z Q Ω_old W hW b Ω_new
    ⟨0, by omega⟩
  change residualSketch Z Q (sliceCols (((generateResidualSketch T k hk Z Q W b Ω_new).2
    ⟨0, by omega⟩).submatrix (finCongr (congr_arg r (Fin.ext (Nat.add_zero (k + 1))))) id)
    colQ b (Nat.le_max_right _ _)) = _
  rw [residualSketch_eq_one_sub_proj_mul, hsnd]
  have hkrp : sliceCols ((krpSuffixContraction T (k + 1 + 0) (by omega)
      fun u : Fin (d - (k + 1 + 0)) ↦
        (expandKRPFactors k hk Ω_old Ω_new ⟨0 + u.1, by omega⟩).submatrix
          (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id).submatrix
        (finCongr (congr_arg r (Fin.ext (Nat.add_zero (k + 1))))) id) colQ b
      (Nat.le_max_right _ _) =
      suffixHorizUnfold T (k + 1) hk.le *
        (piKhatriRao (fun t : Fin (d - (k + 1)) ↦
          sliceCols (expandKRPFactors k hk Ω_old Ω_new t) colQ b (Nat.le_max_right _ _)) :
          Matrix (TTSuffixIdx n (k + 1)) (Fin b) ℝ) := by
    have h0 : k + 1 + 0 = k + 1 := Nat.add_zero (k + 1)
    cases h0
    ext α j
    simp only [sliceCols_apply, submatrix_apply, id_eq, krpSuffixContraction_apply,
      Matrix.mul_apply, piKhatriRao_apply, finCongr_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ congr_arg (suffixHorizUnfold T _ _ α idx * ·) ?_
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    exact fin_dep_mat_apply (expandKRPFactors k hk Ω_old Ω_new)
      (Fin.ext (Nat.zero_add u.1)) (by simp) ⟨colQ + j.1, by dsimp [resdSketchWidth]; omega⟩
  rw [hkrp, ← Matrix.mul_assoc, Matrix.mul_assoc (1 - Q * Qᵀ)]

end ResidualSketchingAlg5

/-! ### 3. Double-QR re-orthogonalization and incremental next-core block update -/

section DoubleQRAndBlockUpdate

private lemma exists_unit_vec {m : Type*} [Fintype m] {u : m → ℝ} (hu : u ≠ 0) :
    ∃ (q : m → ℝ) (c : ℝ), (∑ x, q x ^ 2 = 1) ∧ q = c⁻¹ • u ∧ u = c • q := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
  have hpos : 0 < ∑ x, u x ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hx₀)
    (Finset.single_le_sum (fun x _ ↦ sq_nonneg (u x)) (Finset.mem_univ x₀))
  refine ⟨(Real.sqrt (∑ x, u x ^ 2))⁻¹ • u, Real.sqrt (∑ x, u x ^ 2), ?_, rfl,
    by rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma exists_orth_thinQR {m : Type*} [Fintype m] {colQ : ℕ} {Q : Matrix m (Fin colQ) ℝ}
    (hQ : Q.IsOrthonormalCols) :
    ∀ {b : ℕ} (P : Matrix m (Fin b) ℝ), Qᵀ * P = 0 → colQ + b ≤ Fintype.card m →
      ∃ Q_new : Matrix m (Fin b) ℝ,
        Q_new.IsOrthonormalCols ∧ Qᵀ * Q_new = 0 ∧ Q_new * (Q_newᵀ * P) = P := by
  classical
  intro b; induction b with
  | zero =>
    intro P _ _
    exact ⟨0, by rw [isOrthonormalCols_iff]; ext i; exact i.elim0,
      by ext _ j; exact j.elim0, by ext _ j; exact j.elim0⟩
  | succ b ih =>
    intro P hQP hdim
    let P₀ : Matrix m (Fin b) ℝ := of fun x j ↦ P x j.castSucc
    have hQP₀ : Qᵀ * P₀ = 0 := by
      ext i j; simpa [P₀, Matrix.mul_apply] using congr_fun (congr_fun hQP i) j.castSucc
    obtain ⟨Q₀, hQ₀, hQQ₀, hrec₀⟩ := ih P₀ hQP₀ (by omega)
    let Qall : Matrix m (Fin (colQ + b)) ℝ := appendCols Q Q₀
    have hQall : Qall.IsOrthonormalCols := by
      rw [isOrthonormalCols_iff]; ext i j
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simpa [Qall, Matrix.mul_apply, Matrix.one_apply] using
          congr_fun (congr_fun (isOrthonormalCols_iff.mp hQ) i₁) j₁
      · simpa [Qall, Matrix.mul_apply, one_apply_ne (Fin.ne_of_val_ne (by simp; omega) :
          Fin.castAdd b i₁ ≠ Fin.natAdd colQ j₂)] using congr_fun (congr_fun hQQ₀ i₁) j₂
      · simpa [Qall, Matrix.mul_apply, mul_comm, one_apply_ne (Fin.ne_of_val_ne (by simp; omega) :
          Fin.natAdd colQ i₂ ≠ Fin.castAdd b j₁)] using congr_fun (congr_fun hQQ₀ j₁) i₂
      · simpa [Qall, Matrix.mul_apply, Matrix.one_apply] using
          congr_fun (congr_fun (isOrthonormalCols_iff.mp hQ₀) i₂) j₂
    let v : m → ℝ := fun x ↦ P x (Fin.last b)
    have hQv : Qᵀ *ᵥ v = 0 := by
      ext i; simpa [v, Matrix.mul_apply, mulVec, dotProduct] using
        congr_fun (congr_fun hQP i) (Fin.last b)
    let w : m → ℝ := v - Q₀ *ᵥ (Q₀ᵀ *ᵥ v)
    have hw_Q : Qᵀ *ᵥ w = 0 := by
      have hQQ₀_mv (u : Fin b → ℝ) : Qᵀ *ᵥ (Q₀ *ᵥ u) = 0 := by
        rw [mulVec_mulVec, hQQ₀, zero_mulVec]
      rw [mulVec_sub, hQv, hQQ₀_mv, sub_self]
    have hw_Q₀ : Q₀ᵀ *ᵥ w = 0 := by
      rw [mulVec_sub, mulVec_mulVec, isOrthonormalCols_iff.mp hQ₀, one_mulVec, sub_self]
    have hq_ex : ∃ (q : m → ℝ) (c : ℝ),
        (∑ x, q x ^ 2 = 1) ∧ Qᵀ *ᵥ q = 0 ∧ Q₀ᵀ *ᵥ q = 0 ∧ w = c • q := by
      by_cases hw : w = 0
      · have h1 := LinearMap.finrank_range_add_finrank_ker Qallᵀ.mulVecLin
        have h2 : Module.finrank ℝ (LinearMap.range Qallᵀ.mulVecLin) ≤ colQ + b :=
          (Submodule.finrank_le _).trans (by simp)
        obtain ⟨u, hu0, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (Submodule.finrank_eq_zero.not.mp (by simp only [Module.finrank_pi] at h1; omega) :
            LinearMap.ker Qallᵀ.mulVecLin ≠ ⊥)
        obtain ⟨q, _, hunit, rfl, _⟩ := exists_unit_vec hu_ne
        have hu_all : Qallᵀ *ᵥ u = 0 := hu0
        have hu_Q : Qᵀ *ᵥ u = 0 := by
          ext i; simpa [Qall, mulVec, dotProduct] using congr_fun hu_all (Fin.castAdd b i)
        have hu_Q₀ : Q₀ᵀ *ᵥ u = 0 := by
          ext i; simpa [Qall, mulVec, dotProduct] using congr_fun hu_all (Fin.natAdd colQ i)
        exact ⟨_, 0, hunit, by rw [mulVec_smul, hu_Q, smul_zero],
          by rw [mulVec_smul, hu_Q₀, smul_zero], by simp [hw]⟩
      · obtain ⟨q, c, hunit, rfl, hwc⟩ := exists_unit_vec hw
        exact ⟨_, c, hunit, by rw [mulVec_smul, hw_Q, smul_zero],
          by rw [mulVec_smul, hw_Q₀, smul_zero], hwc⟩
    obtain ⟨q, c, hq_unit, hq_Q, hq_Q₀, hw_eq⟩ := hq_ex
    let Q_new : Matrix m (Fin (b + 1)) ℝ :=
      of fun x j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin b ↦ Q₀ x i) (q x) j
    have hQ_new : Q_new.IsOrthonormalCols := by
      rw [isOrthonormalCols_iff]; ext i j
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simpa [Q_new, Matrix.mul_apply, Function.swap, sq] using hq_unit
      · simpa [Q_new, Matrix.mul_apply, Function.swap,
          one_apply_ne (Fin.castSucc_ne_last j₀).symm, mulVec, dotProduct, mul_comm] using
          congr_fun hq_Q₀ j₀
      · simpa [Q_new, Matrix.mul_apply, Function.swap,
          one_apply_ne (Fin.castSucc_ne_last i₀), mulVec, dotProduct] using congr_fun hq_Q₀ i₀
      · simpa [Q_new, Matrix.mul_apply, Function.swap, Matrix.one_apply] using
          congr_fun (congr_fun (isOrthonormalCols_iff.mp hQ₀) i₀) j₀
    have hQQ_new : Qᵀ * Q_new = 0 := by
      ext i j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simpa [Q_new, Matrix.mul_apply, mulVec, dotProduct] using congr_fun hq_Q i
      · simpa [Q_new, Matrix.mul_apply] using congr_fun (congr_fun hQQ₀ i) j₀
    refine ⟨Q_new, hQ_new, hQQ_new, ?_⟩
    rw [← Matrix.mul_assoc]
    refine mul_transpose_mul_eq_self_of_colRange_le hQ_new ?_
    intro v hv
    obtain ⟨u, rfl⟩ := mem_colRange_iff.mp hv
    have hcol : ∀ j : Fin (b + 1), P.col j ∈ colRange Q_new := by
      intro j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · refine mem_colRange_iff.mpr ⟨Fin.snoc (Q₀ᵀ *ᵥ v) c, funext fun x ↦ ?_⟩
        simp only [Q_new, of_apply, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last]
        simpa only [v, col_apply, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm, add_comm] using (congr_fun (sub_eq_iff_eq_add.mp hw_eq) x).symm
      · refine mem_colRange_iff.mpr ⟨Fin.snoc (fun i ↦ (Q₀ᵀ * P₀) i j₀) 0, funext fun x ↦ ?_⟩
        simpa [Q_new, P₀, mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.mul_apply] using
          congr_fun (congr_fun hrec₀ x) j₀
    rw [show P *ᵥ u = ∑ j, u j • P.col j by ext x; simp [mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcol j)

private lemma orth_proj_sub_eq_zero {m : Type*} [Fintype m] {colQ b : ℕ}
    {Q : Matrix m (Fin colQ) ℝ} (hQ : Q.IsOrthonormalCols) (Q1 : Matrix m (Fin b) ℝ) :
    Qᵀ * (Q1 - Q * (Qᵀ * Q1)) = 0 := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, isOrthonormalCols_iff.mp hQ, Matrix.one_mul, sub_self]

/-- **Double-QR re-orthogonalized block (Algorithm 6, Line 29, `main.tex:349-354`)**:
first computes `Q_new1 = thinQRQ S`, projects `P = Q_new1 - Q * (Qᵀ * Q_new1)`, and extracts an
orthonormal QR factor of `P` inside `(colRange Q)ᗮ`. -/
@[nolint defsWithUnderscore]
noncomputable def reorthogonalizeBlock {m : Type*} [Fintype m] {colQ b : ℕ}
    (Q : Matrix m (Fin colQ) ℝ) (S : Matrix m (Fin b) ℝ) (hdim : colQ + b ≤ Fintype.card m) :
    Matrix m (Fin b) ℝ := by
  classical
  let hb : b ≤ Fintype.card m := by omega
  let Q1 := thinQRQ S hb
  let P := Q1 - Q * (Qᵀ * Q1)
  exact if hQ : Q.IsOrthonormalCols then
    (exists_orth_thinQR hQ P (orth_proj_sub_eq_zero hQ Q1) hdim).choose
  else thinQRQ P hb

theorem isOrthonormalCols_reorthogonalizeBlock {m : Type*} [Fintype m] {colQ b : ℕ}
    (Q : Matrix m (Fin colQ) ℝ) (S : Matrix m (Fin b) ℝ) (hdim : colQ + b ≤ Fintype.card m) :
    (reorthogonalizeBlock Q S hdim).IsOrthonormalCols := by
  dsimp only [reorthogonalizeBlock]
  split_ifs with hQ
  · exact (exists_orth_thinQR hQ _ (orth_proj_sub_eq_zero hQ _) hdim).choose_spec.1
  · exact isOrthonormalCols_thinQRQ _ _

theorem transpose_mul_reorthogonalizeBlock_eq_zero {m : Type*} [Fintype m] {colQ b : ℕ}
    {Q : Matrix m (Fin colQ) ℝ} (hQ : Q.IsOrthonormalCols) (S : Matrix m (Fin b) ℝ)
    (hdim : colQ + b ≤ Fintype.card m) :
    Qᵀ * reorthogonalizeBlock Q S hdim = 0 := by
  dsimp only [reorthogonalizeBlock]
  simp only [hQ, ↓reduceDIte]
  exact (exists_orth_thinQR hQ _ (orth_proj_sub_eq_zero hQ _) hdim).choose_spec.2.1

theorem reorthogonalizeBlock_mul_transpose_mul_proj {m : Type*} [Fintype m] {colQ b : ℕ}
    (Q : Matrix m (Fin colQ) ℝ) (S : Matrix m (Fin b) ℝ) (hdim : colQ + b ≤ Fintype.card m) :
    let Q1 := thinQRQ S (by omega)
    let P := Q1 - Q * (Qᵀ * Q1)
    let Q_new := reorthogonalizeBlock Q S hdim
    Q_new * (Q_newᵀ * P) = P := by
  dsimp only [reorthogonalizeBlock]
  split_ifs with hQ
  · exact (exists_orth_thinQR hQ _ (orth_proj_sub_eq_zero hQ _) hdim).choose_spec.2.2
  · exact thinQRQ_mul_transpose_mul_self _ _

/-- Basis expansion `[Q | reorthogonalizeBlock Q S hdim]` in Algorithm 6, Line 30. -/
@[nolint defsWithUnderscore]
noncomputable def expandOrthonormalBasis {m : Type*} [Fintype m] {colQ b : ℕ}
    (Q : Matrix m (Fin colQ) ℝ) (S : Matrix m (Fin b) ℝ) (hdim : colQ + b ≤ Fintype.card m) :
    Matrix m (Fin (colQ + b)) ℝ :=
  appendCols Q (reorthogonalizeBlock Q S hdim)

theorem expandOrthonormalBasis_def {m : Type*} [Fintype m] {colQ b : ℕ}
    (Q : Matrix m (Fin colQ) ℝ) (S : Matrix m (Fin b) ℝ) (hdim : colQ + b ≤ Fintype.card m) :
    expandOrthonormalBasis Q S hdim = appendCols Q (reorthogonalizeBlock Q S hdim) := by rfl

@[simp, grind =] theorem expandOrthonormalBasis_apply {m : Type*} [Fintype m] {colQ b : ℕ}
    (Q : Matrix m (Fin colQ) ℝ) (S : Matrix m (Fin b) ℝ) (hdim : colQ + b ≤ Fintype.card m)
    (i : m) (j : Fin (colQ + b)) :
    expandOrthonormalBasis Q S hdim i j = appendCols Q (reorthogonalizeBlock Q S hdim) i j := by
  rfl

/-- Double-QR basis expansion preserves exact column orthonormality for all `S` (including
rank-deficient blocks) whenever `Q.IsOrthonormalCols` and `colQ + b ≤ Fintype.card m`. -/
theorem isOrthonormalCols_expandOrthonormalBasis {m : Type*} [Fintype m] {colQ b : ℕ}
    {Q : Matrix m (Fin colQ) ℝ} (hQ : Q.IsOrthonormalCols) (S : Matrix m (Fin b) ℝ)
    (hdim : colQ + b ≤ Fintype.card m) :
    (expandOrthonormalBasis Q S hdim).IsOrthonormalCols := by
  have hQnew := isOrthonormalCols_reorthogonalizeBlock Q S hdim
  have horth := transpose_mul_reorthogonalizeBlock_eq_zero hQ S hdim
  rw [expandOrthonormalBasis_def, isOrthonormalCols_iff]; ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (isOrthonormalCols_iff.mp hQ) i₁) j₁
  · simpa [Matrix.mul_apply, one_apply_ne (Fin.ne_of_val_ne (by simp; omega) :
      Fin.castAdd b i₁ ≠ Fin.natAdd colQ j₂)] using congr_fun (congr_fun horth i₁) j₂
  · simpa [Matrix.mul_apply, mul_comm, one_apply_ne (Fin.ne_of_val_ne (by simp; omega) :
      Fin.natAdd colQ i₂ ≠ Fin.castAdd b j₁)] using congr_fun (congr_fun horth j₁) i₂
  · simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (isOrthonormalCols_iff.mp hQnew) i₂) j₂

/-- `expandOrthonormalBasis Q S hdim` contains both `colRange Q` and `colRange S`. -/
theorem colRange_le_expandOrthonormalBasis {m : Type*} [Fintype m] {colQ b : ℕ}
    (Q : Matrix m (Fin colQ) ℝ) (S : Matrix m (Fin b) ℝ) (hdim : colQ + b ≤ Fintype.card m) :
    colRange Q ⊔ colRange S ≤ colRange (expandOrthonormalBasis Q S hdim) := by
  let hb : b ≤ Fintype.card m := by omega
  let Q1 := thinQRQ S hb
  let P := Q1 - Q * (Qᵀ * Q1)
  let Q_new := reorthogonalizeBlock Q S hdim
  have hQ_le : colRange Q ≤ colRange (expandOrthonormalBasis Q S hdim) := fun _ hv ↦ by
    obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hv
    exact mem_colRange_iff.mpr ⟨Fin.addCases c 0,
      by ext; simp [expandOrthonormalBasis, mulVec, dotProduct, Fin.sum_univ_add]⟩
  have hQn_le : colRange Q_new ≤ colRange (expandOrthonormalBasis Q S hdim) := fun _ hv ↦ by
    obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hv
    exact mem_colRange_iff.mpr ⟨Fin.addCases 0 c, by
      ext
      dsimp only [Q_new]
      simp [expandOrthonormalBasis, mulVec, dotProduct, Fin.sum_univ_add]⟩
  refine sup_le hQ_le ((colRange_le_colRange_thinQRQ S hb).trans fun _ hv ↦ ?_)
  obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hv
  have hP : Q_new * (Q_newᵀ * P) = P := reorthogonalizeBlock_mul_transpose_mul_proj Q S hdim
  have hsplit : Q1 *ᵥ c = Q *ᵥ ((Qᵀ * Q1) *ᵥ c) + Q_new *ᵥ ((Q_newᵀ * P) *ᵥ c) := by
    rw [mulVec_mulVec c Q_new, hP]
    simp [P, sub_mulVec, mulVec_mulVec]
  rw [hsplit]
  exact Submodule.add_mem _ (hQ_le (mem_colRange_iff.mpr ⟨_, rfl⟩))
    (hQn_le (mem_colRange_iff.mpr ⟨_, rfl⟩))

/-- Vertical block concatenation `[A ; B] : Matrix (Fin (r₁ + r₂)) n R` of two matrices. -/
@[nolint defsWithUnderscore]
def appendRows {r₁ r₂ : ℕ} {n R : Type*} (A : Matrix (Fin r₁) n R) (B : Matrix (Fin r₂) n R) :
    Matrix (Fin (r₁ + r₂)) n R :=
  of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i

theorem appendRows_def {r₁ r₂ : ℕ} {n R : Type*} (A : Matrix (Fin r₁) n R)
    (B : Matrix (Fin r₂) n R) :
    appendRows A B = of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i := by rfl

@[simp, grind =] theorem appendRows_castAdd {r₁ r₂ : ℕ} {n R : Type*} (A : Matrix (Fin r₁) n R)
    (B : Matrix (Fin r₂) n R) (i : Fin r₁) (j : n) :
    appendRows A B (Fin.castAdd r₂ i) j = A i j := by simp [appendRows]

@[simp, grind =] theorem appendRows_natAdd {r₁ r₂ : ℕ} {n R : Type*} (A : Matrix (Fin r₁) n R)
    (B : Matrix (Fin r₂) n R) (i : Fin r₂) (j : n) :
    appendRows A B (Fin.natAdd r₁ i) j = B i j := by simp [appendRows]

/-- **Incremental Next-Core Block Update Identity (`main.tex:358`)**: updating `H(Y_{k+1})` under
horizontally expanded `[Q | Q_new]` stacks `(Qᵀ * Z) * H` and `(Q_newᵀ * Z) * H` vertically. -/
theorem transpose_appendCols_mul_eq_appendRows {m p q : Type*} [Fintype m] [Fintype p]
    {r₁ r₂ : ℕ} (Q : Matrix m (Fin r₁) ℝ) (Q_new : Matrix m (Fin r₂) ℝ)
    (Z : Matrix m p ℝ) (H : Matrix p q ℝ) :
    (appendCols Q Q_new)ᵀ * Z * H = appendRows (Qᵀ * Z * H) (Q_newᵀ * Z * H) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [Matrix.mul_apply]

end DoubleQRAndBlockUpdate

end Papers.arxiv_2511_03598
