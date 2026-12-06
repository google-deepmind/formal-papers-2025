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

public import Papers.arxiv_2511_03598.AdaptiveRoundingAlg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Remark 3.2 (`Adap-R`) Right-to-Left Post-Compression and Compression Ratio

Right-to-left deterministic SVD post-compression (`Adap-R`, Remark 3.2) applied to the
left-orthogonal tensor train produced by Algorithm 6, complete accuracy guarantees combining the
Algorithm 6 relative Frobenius bound with the right-to-left truncation pass, and storage
compression-ratio monotonicity from Sections 3.3 and 4.2 of Al Daas, Ballard, Grigori, Martinez
Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved under standard Lean axioms.

## Main declarations

- `compressRLStep`, `compressRLAux`, `compressRLFromLeftOrthRank`, `compressRLFromLeftOrth`:
  right-to-left SVD post-compression sweep.
- `isRightOrthogonalTT_compressRLFromLeftOrth`, `compressRLFromLeftOrthRank_le`,
  `frobeniusNorm_sub_compressRLFromLeftOrth_le`: right-orthogonality, rank monotonicity, and
  `√((d - 1) * maxCoreRank d r) * τ` perturbation bound for `compressRLFromLeftOrth`.
- `ttRoundingAdapRProfile`, `ttRoundingAdapR`, `isRightOrthogonalTT_ttRoundingAdapR`,
  `ttRoundingAdapR_rank_le_adap`, `frobeniusNorm_sub_ttRoundingAdapR_le`: `Adap-R` algorithm
  definition and full relative error guarantee `(√ζ + √(maxCoreRank d r_adap)) * ε * nrmx`.
- `compressionRatio`, `storageCount_le_of_rank_le`, `compressionRatio_ttRoundingAdapR_ge`,
  `exists_ttRoundingAdapR_witness_fin_three`: storage compression ratio, monotonicity under
  `Adap-R`, and non-vacuity witness on `d = 3`.

## Source correspondence

- `main.tex` lines 387–392, 539–568.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

section AdapRPostCompression

/-- Single right-to-left SVD truncation step at mode `m + 1` in `Adap-R` post-compression. -/
@[nolint defsWithUnderscore]
noncomputable def compressRLStep {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (τ : ℝ) :
    Σ ρ : ℕ, TTDecomposition d n (updateBondRank r m hm ρ) ℝ :=
  let H := coreHorizUnfold T (m + 1) hm
  let Hhat := Hᵀ.truncSvdTol τ
  let ρ := Hhat.rank
  let U := (lowRankFactorQ Hhat (by simpa using rank_le_card_height Hhat) :
      Matrix (Fin (r ⟨m + 2, Nat.succ_lt_succ hm⟩) × Fin (n ⟨m + 1, hm⟩)) (Fin ρ) ℝ)
  ⟨ρ, updateCorePair T m hm ρ (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ) Uᵀ⟩

/-- Right-to-left SVD post-compression recursion for Remark 3.2 (`Adap-R`). -/
@[nolint defsWithUnderscore]
noncomputable def compressRLAux {d : ℕ} (n : Fin d → ℕ) (τ : ℝ) :
    (s : ℕ) → (hs : s ≤ d) → (r : Fin (d + 1) → ℕ) → TTDecomposition d n r ℝ →
      Σ r' : Fin (d + 1) → ℕ, TTDecomposition d n r' ℝ
  | 0, _, r, T => ⟨r, T⟩
  | 1, _, r, T => ⟨r, T⟩
  | m + 2, _, _, T =>
      let step := compressRLStep T m (by omega) τ
      compressRLAux n τ (m + 1) (by omega) _ step.2

private lemma compressRLAux_rank_zero {d : ℕ} (n : Fin d → ℕ) (τ : ℝ) :
    ∀ (s : ℕ) (hs : s ≤ d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ),
      (compressRLAux n τ s hs r T).1 0 = r 0
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | m + 2, _, r, T => by
      have hm : m + 1 < d := by omega
      let step := compressRLStep T m hm τ
      exact (compressRLAux_rank_zero n τ (m + 1) (by omega) _ step.2).trans
        (updateBondRank_of_ne r m hm step.1 (i := 0) (j := 0))

private lemma compressRLAux_rank_last {d : ℕ} (n : Fin d → ℕ) (τ : ℝ) :
    ∀ (s : ℕ) (hs : s ≤ d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ),
      (compressRLAux n τ s hs r T).1 (Fin.last d) = r (Fin.last d)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | m + 2, _, r, T => by
      have hm : m + 1 < d := by omega
      let step := compressRLStep T m hm τ
      exact (compressRLAux_rank_last n τ (m + 1) (by omega) _ step.2).trans
        (updateBondRank_of_ne r m hm step.1 (i := Fin.last d) (j := Fin.last d))

private lemma compressRLAux_spec {d : ℕ} (n : Fin d → ℕ) (τ : ℝ) :
    ∀ (s : ℕ) (hs : s ≤ d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ),
      (∀ k : Fin d, s ≤ k.1 → IsRightOrthonormalHoriz (T.cores k)) →
      IsRightOrthogonalTT (compressRLAux n τ s hs r T).2 ∧
      (compressRLAux n τ s hs r T).1 0 = r 0 ∧
      (compressRLAux n τ s hs r T).1 (Fin.last d) = r (Fin.last d) ∧
      (∀ j : Fin (d + 1), (compressRLAux n τ s hs r T).1 j ≤ r j)
  | 0, _, _, _, horth =>
    ⟨isRightOrthogonalTT_iff.mpr fun k _ ↦ horth k (Nat.zero_le _), rfl, rfl, fun _ ↦ le_rfl⟩
  | 1, _, _, _, horth =>
    ⟨isRightOrthogonalTT_iff.mpr fun k hk ↦ horth k hk, rfl, rfl, fun _ ↦ le_rfl⟩
  | m + 2, _, r, T, horth => by
    have hm : m + 1 < d := by omega
    let step := compressRLStep T m hm τ
    have hrank_le : step.1 ≤ r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ := by
      dsimp only [step, compressRLStep]
      simpa using rank_le_card_width ((coreHorizUnfold T (m + 1) hm)ᵀ.truncSvdTol τ)
    have horth' : ∀ k : Fin d, m + 1 ≤ k.1 → IsRightOrthonormalHoriz (step.2.cores k) := by
      intro k hk
      by_cases hkm : k.1 = m + 1
      · rw [show k = ⟨m + 1, hm⟩ from Fin.ext hkm]
        dsimp only [step, compressRLStep]
        refine updateCorePair_horiz_succ T m hm _ _ ?_
        rw [transpose_transpose]
        exact isOrthonormalCols_lowRankFactorQ _ _
      · exact (updateCorePair_other_cores T m hm _ _ _ k (by omega) hkm).2
          (horth k (by omega))
    have hrec := compressRLAux_spec n τ (m + 1) (by omega) _ step.2 horth'
    have hr0 := updateBondRank_of_ne r m hm step.1 (i := 0) (j := 0)
    have hrd := updateBondRank_of_ne r m hm step.1 (i := Fin.last d) (j := Fin.last d)
    refine ⟨hrec.1, hrec.2.1.trans hr0, hrec.2.2.1.trans hrd, fun j ↦ (hrec.2.2.2 j).trans ?_⟩
    by_cases hjm : j.1 = m + 1
    · rw [updateBondRank_self r m hm step.1 hjm]
      exact (congr_arg r (Fin.ext hjm.symm) : r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ = r j) ▸ hrank_le
    · rw [updateBondRank_of_ne r m hm step.1 ⟨hjm, rfl⟩]

/-- Output bond-rank profile of right-to-left SVD post-compression (`Remark 3.2`) on `T`. -/
@[nolint defsWithUnderscore]
noncomputable def compressRLFromLeftOrthRank {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ) : Fin (d + 1) → ℕ :=
  (compressRLAux n τ d le_rfl r T).1

/-- **Right-to-Left SVD Post-Compression (`Remark 3.2`, `Adap-R` second pass)**:
sweeps `m = d - 2` down to `0` on an already left-orthogonal TT tensor using `Matrix.truncSvdTol τ`
to remove residual rank redundancy. -/
@[nolint defsWithUnderscore]
noncomputable def compressRLFromLeftOrth {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ) :
    TTDecomposition d n (compressRLFromLeftOrthRank T τ) ℝ :=
  (compressRLAux n τ d le_rfl r T).2

theorem compressRLFromLeftOrth_sigma_eq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ) :
    (⟨compressRLFromLeftOrthRank T τ, compressRLFromLeftOrth T τ⟩ :
      Σ r', TTDecomposition d n r' ℝ) = compressRLAux n τ d le_rfl r T := by rfl

@[simp, grind =] theorem compressRLFromLeftOrthRank_zero {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} (T : TTDecomposition d n r ℝ) (τ : ℝ) :
    compressRLFromLeftOrthRank T τ 0 = r 0 :=
  compressRLAux_rank_zero n τ d le_rfl r T

@[simp, grind =] theorem compressRLFromLeftOrthRank_last {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} (T : TTDecomposition d n r ℝ) (τ : ℝ) :
    compressRLFromLeftOrthRank T τ (Fin.last d) = r (Fin.last d) :=
  compressRLAux_rank_last n τ d le_rfl r T

instance instNeZeroCompressRLRankZero {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (T : TTDecomposition d n r ℝ) (τ : ℝ) :
    NeZero (compressRLFromLeftOrthRank T τ 0) :=
  ⟨compressRLFromLeftOrthRank_zero T τ ▸ NeZero.ne (r 0)⟩

instance instNeZeroCompressRLRankLast {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r (Fin.last d))] (T : TTDecomposition d n r ℝ) (τ : ℝ) :
    NeZero (compressRLFromLeftOrthRank T τ (Fin.last d)) :=
  ⟨compressRLFromLeftOrthRank_last T τ ▸ NeZero.ne (r (Fin.last d))⟩

/-- `compressRLFromLeftOrth` produces a right-orthogonal TT decomposition. -/
theorem isRightOrthogonalTT_compressRLFromLeftOrth {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ) :
    IsRightOrthogonalTT (compressRLFromLeftOrth T τ) :=
  (compressRLAux_spec n τ d le_rfl r T fun _ _ ↦ by omega).1

/-- Every bond rank of `compressRLFromLeftOrth T τ` is bounded above by the input bond rank. -/
theorem compressRLFromLeftOrthRank_le {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ) (j : Fin (d + 1)) :
    compressRLFromLeftOrthRank T τ j ≤ r j :=
  (compressRLAux_spec n τ d le_rfl r T fun _ _ ↦ by omega).2.2.2 j

end AdapRPostCompression

section AdapRAccuracy

private lemma prefixVertUnfold_mul_coreVertUnfold_isOrthonormalCols {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] (hr0 : r 0 = 1) (T : TTDecomposition d n r ℝ)
    (m : ℕ) (hm : m + 1 < d)
    (horth : ∀ k : Fin d, k.1 ≤ m → (vertUnfold (T.cores k)).IsOrthonormalCols) :
    (((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
        prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le) *
      coreVertUnfold T m (Nat.lt_of_succ_lt hm)).IsOrthonormalCols :=
  (isOrthonormalCols_prefixVertUnfold hr0 T m (Nat.lt_of_succ_lt hm).le
    fun k hk ↦ horth k hk.le).one_kronecker.mul (horth ⟨m, Nat.lt_of_succ_lt hm⟩ le_rfl)

private lemma suffixIdxConsEquiv_submatrix_frobenius {d : ℕ} (n : Fin d → ℕ)
    {r₁ : ℕ} (k : ℕ) (hk : k < d)
    (A B : Matrix (Fin r₁) (TTSuffixIdx n (k + 1) × Fin (n ⟨k, hk⟩)) ℝ) :
    ‖A.submatrix id (suffixIdxConsEquiv n k hk) -
        B.submatrix id (suffixIdxConsEquiv n k hk)‖ = ‖A - B‖ := by
  have heq : A.submatrix id (suffixIdxConsEquiv n k hk) -
      B.submatrix id (suffixIdxConsEquiv n k hk) =
      (A - B).submatrix id (suffixIdxConsEquiv n k hk) := by ext i j; simp
  rw [heq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (suffixIdxConsEquiv n k hk).sum_comp fun j ↦ (A - B) i j * (A - B) i j)

private lemma prefixVertUnfold_congr_rl {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₂ 0)]
    {T₁ : TTDecomposition d n r₁ ℝ} {T₂ : TTDecomposition d n r₂ ℝ} (k : ℕ) (hk : k ≤ d)
    (hr : ∀ (j : ℕ) (_ : j ≤ k), r₁ ⟨j, by omega⟩ = r₂ ⟨j, by omega⟩)
    (hc : ∀ (j : ℕ) (hj : j < k) (α s β),
      T₁.cores ⟨j, Nat.lt_of_lt_of_le hj hk⟩ α s β =
        T₂.cores ⟨j, Nat.lt_of_lt_of_le hj hk⟩ (Fin.cast (hr j hj.le) α) s
          (Fin.cast (hr (j + 1) hj) β)) :
    prefixVertUnfold T₁ k hk =
      (prefixVertUnfold T₂ k hk).submatrix id (finCongr (hr k le_rfl)) := by
  induction k with
  | zero =>
    ext I₁ β
    rw [submatrix_apply, id_eq, prefixVertUnfold_zero, prefixVertUnfold_zero]
    simp only [Matrix.one_apply, Fin.ext_iff, finCongr_apply, Fin.val_cast]
  | succ k ih =>
    rw [prefixVertUnfold_succ_eq_kronecker_mul, prefixVertUnfold_succ_eq_kronecker_mul,
      ih (Nat.le_of_succ_le hk) (fun j hj ↦ hr j (by omega))
        (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj))]
    ext I₁ β
    simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← (finCongr (hr k (Nat.le_succ k))).sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [hc k (Nat.lt_succ_self k)]

private lemma suffixHorizUnfold_congr_rl {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    {T₁ : TTDecomposition d n r₁ ℝ} {T₂ : TTDecomposition d n r₂ ℝ} (k : ℕ) (hk : k ≤ d)
    (hr : ∀ j, k ≤ j → (hj : j ≤ d) → r₁ ⟨j, by omega⟩ = r₂ ⟨j, by omega⟩)
    (hc : ∀ (j : ℕ) (hjk : k ≤ j) (hj : j < d) (α s β), T₁.cores ⟨j, hj⟩ α s β =
      T₂.cores ⟨j, hj⟩ (Fin.cast (hr j hjk hj.le) α) s (Fin.cast (hr (j + 1) (by omega) hj) β)) :
    suffixHorizUnfold T₁ k hk =
      (suffixHorizUnfold T₂ k hk).submatrix (finCongr (hr k le_rfl hk)) id := by
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    obtain rfl : k = d := by omega
    obtain rfl : hk = le_rfl := Subsingleton.elim _ _
    ext α I₂; simp
  | succ m ih =>
    have hlt : k < d := by omega
    obtain rfl : hk = hlt.le := Subsingleton.elim _ _
    rw [suffixHorizUnfold_eq_mul_kronecker T₁ k hlt, suffixHorizUnfold_eq_mul_kronecker T₂ k hlt,
      ih (k + 1) hlt (fun j hj hjd ↦ hr j (by omega) hjd)
        (fun j hjk hj ↦ hc j (by omega) hj) (by omega)]
    ext α I₂
    simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
    rw [← (finCongr (hr (k + 1) (Nat.le_succ k) hlt)).sum_comp]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp [hc k le_rfl hlt]

private lemma frobenius_inner_submatrix_rl {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] (e₁ : α' ≃ α) (e₂ : β' ≃ β) (A B : Matrix α β ℝ) :
    ⟪A.submatrix e₁ e₂, B.submatrix e₁ e₂⟫_ℝ = ⟪A, B⟫_ℝ := by
  simp_rw [frobenius_real_inner_eq_sum_mul, submatrix_apply]
  refine (e₁.sum_comp fun a ↦ ∑ b', A a (e₂ b') * B a (e₂ b')).trans ?_
  refine Finset.sum_congr rfl fun a _ ↦ e₂.sum_comp fun b ↦ A a b * B a b

private lemma frobenius_norm_submatrix_rl {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] (e₁ : α' ≃ α) (e₂ : β' ≃ β) (M : Matrix α β ℝ) :
    ‖M.submatrix e₁ e₂‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, frobenius_inner_submatrix_rl])

private lemma submatrix_mul_equiv_rl {α β β' γ : Type*} [Fintype β] [Fintype β']
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (e : β' ≃ β) :
    A.submatrix id e * B.submatrix e id = A * B := by
  ext i j; simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  exact e.sum_comp fun b ↦ A i b * B b j

private lemma tt_sigma_eval_rl {d : ℕ} {n : Fin d → ℕ}
    {p₁ p₂ : Σ r : Fin (d + 1) → ℕ, TTDecomposition d n r ℝ} (h : p₁ = p₂)
    [NeZero (p₁.1 0)] [NeZero (p₁.1 (Fin.last d))]
    [NeZero (p₂.1 0)] [NeZero (p₂.1 (Fin.last d))] :
    p₁.2.eval = p₂.2.eval := by
  cases h; rfl

private lemma compressRLAux_rank_ge {d : ℕ} (n : Fin d → ℕ) (τ : ℝ) :
    ∀ (s : ℕ) (hs : s ≤ d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
      (j : Fin (d + 1)), s ≤ j.1 →
      (compressRLAux n τ s hs r T).1 j = r j
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | m + 2, _, r, T, j, hj => by
    have hm : m + 1 < d := by omega
    let step := compressRLStep T m hm τ
    have hrec := compressRLAux_rank_ge n τ (m + 1) (by omega) _ step.2 j (by omega)
    refine hrec.trans ?_
    exact updateBondRank_of_ne r m hm step.1 (i := j) (j := j) (by constructor <;> simp; omega)

private lemma compressRLAux_suffix_cores {d : ℕ} (n : Fin d → ℕ) (τ : ℝ) :
    ∀ (s : ℕ) (hs : s ≤ d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
      (j : ℕ) (hjs : s ≤ j) (hj : j < d) (α x β),
      (compressRLAux n τ s hs r T).2.cores ⟨j, hj⟩ α x β =
        T.cores ⟨j, hj⟩
          (Fin.cast (compressRLAux_rank_ge n τ s hs r T ⟨j, by omega⟩ hjs) α) x
          (Fin.cast (compressRLAux_rank_ge n τ s hs r T ⟨j + 1, by omega⟩
            (hjs.trans (Nat.le_succ j))) β)
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _, _, _, _, _ => rfl
  | m + 2, hs, r, T, j, hjs, hj, α, x, β => by
    have hm : m + 1 < d := by omega
    let step := compressRLStep T m hm τ
    have hrec := compressRLAux_suffix_cores n τ (m + 1) (by omega) _ step.2 j (by omega) hj
      α x β
    have hstep_other : ∀ α' β', step.2.cores ⟨j, hj⟩ α' x β' =
        T.cores ⟨j, hj⟩ (Fin.cast (updateBondRank_of_ne r m hm step.1) α') x
          (Fin.cast (updateBondRank_of_ne r m hm step.1) β') := fun α' β' ↦ by
      dsimp only [step, compressRLStep]
      exact updateCorePair_cores_other T m hm step.1 _ _ ⟨j, hj⟩ (by dsimp; omega)
        (by dsimp; omega) α' x β'
    change (compressRLAux n τ (m + 1) (by omega) _ step.2).2.cores ⟨j, hj⟩ α x β = _
    rw [hrec, hstep_other]
    exact congr_arg₂ (T.cores ⟨j, hj⟩ · x ·) (Fin.ext rfl) (Fin.ext rfl)

private lemma compressRL_updateCorePair_diff {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r ℝ)
    (m : ℕ) (hm : m + 1 < d) {ρ : ℕ}
    (U : Matrix (Fin (r ⟨m + 2, Nat.succ_lt_succ hm⟩) × Fin (n ⟨m + 1, hm⟩)) (Fin ρ) ℝ)
    [NeZero (updateBondRank r m hm ρ 0)] [NeZero (updateBondRank r m hm ρ (Fin.last d))] :
    let H := coreHorizUnfold T (m + 1) hm
    let T' := updateCorePair T m hm ρ (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ) Uᵀ
    let PL := ((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩))
      (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) ℝ) ⊗ₖ
      prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le) * coreVertUnfold T m (Nat.lt_of_succ_lt hm)
    let SR := suffixHorizUnfold T (m + 2) hm ⊗ₖ
      (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ)
    ttUnfold (m + 1) hm.le T.eval - ttUnfold (m + 1) hm.le T'.eval =
      (PL * ((H - (U * (Uᵀ * Hᵀ))ᵀ) * SR)).submatrix
        (prefixIdxSuccEquiv n m hm.le) (suffixIdxConsEquiv n (m + 1) hm) := by
  intro H T' PL SR
  have hpT' : prefixVertUnfold T' m (Nat.lt_of_succ_lt hm).le =
      (prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le).submatrix id
        (finCongr (updateBondRank_of_ne r m hm ρ)) := by
    refine prefixVertUnfold_congr_rl m (Nat.lt_of_succ_lt hm).le
      (fun j _ ↦ updateBondRank_of_ne r m hm ρ) ?_
    intro j hj α s β
    exact updateCorePair_cores_other T m hm ρ _ _
      ⟨j, Nat.lt_of_lt_of_le hj (Nat.lt_of_succ_lt hm).le⟩ (by dsimp; omega) (by dsimp; omega)
      α s β
  have hsT' : suffixHorizUnfold T' (m + 2) hm =
      (suffixHorizUnfold T (m + 2) hm).submatrix
        (finCongr (updateBondRank_of_ne r m hm ρ)) id := by
    refine suffixHorizUnfold_congr_rl (m + 2) hm (fun j _ _ ↦ updateBondRank_of_ne r m hm ρ) ?_
    intro j _ hj α s β
    exact updateCorePair_cores_other T m hm ρ _ _ ⟨j, hj⟩ (by dsimp; omega) (by dsimp; omega)
      α s β
  rw [ttUnfold_eval_eq_four_factors T m hm, ttUnfold_eval_eq_four_factors T' m hm, hpT', hsT']
  let PL₀ := (1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩))
    (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) ℝ) ⊗ₖ
    prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le
  have hL' : ((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩))
          (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) ℝ) ⊗ₖ
        (prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le).submatrix id
          (finCongr (updateBondRank_of_ne r m hm ρ))) *
        coreVertUnfold T' m (Nat.lt_of_succ_lt hm) =
      (PL₀ * (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ)).submatrix id
        (finCongr (updateBondRank_self r m hm ρ rfl)) := by
    ext ⟨s, I₁⟩ γ
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply,
      id_eq, PL₀]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← (finCongr (updateBondRank_of_ne r m hm ρ
      (i := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)
      (j := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))).symm.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcT' : coreVertUnfold T' m (Nat.lt_of_succ_lt hm)
          (t, (finCongr (updateBondRank_of_ne r m hm ρ
            (i := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)
            (j := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))).symm α) γ =
        (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ) (t, α)
          (finCongr (updateBondRank_self r m hm ρ rfl) γ) := by
      have hcv : coreVertUnfold T' m (Nat.lt_of_succ_lt hm) =
          vertUnfold (T'.cores ⟨m, Nat.lt_of_succ_lt hm⟩) := rfl
      rw [hcv, vertUnfold_apply, show T' = updateCorePair T m hm ρ
        (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ) Uᵀ from rfl,
        updateCorePair_cores_curr]
      rfl
    have h1eq : (1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩))
          (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) ℝ)
          (s, I₁).1 (t, (finCongr (updateBondRank_of_ne r m hm ρ
            (i := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)
            (j := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))).symm α).1 =
        (1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩))
          (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) ℝ) (s, I₁).1 (t, α).1 := rfl
    have hpeq : prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le I₁
          (finCongr (updateBondRank_of_ne r m hm ρ
            (i := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)
            (j := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))
            ((finCongr (updateBondRank_of_ne r m hm ρ
              (i := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)
              (j := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))).symm α)) =
        prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le I₁ α := by
      rw [Equiv.apply_symm_apply]
    rw [h1eq, hpeq, hcT', Matrix.mul_apply]
  have hR' : coreHorizUnfold T' (m + 1) hm *
        ((suffixHorizUnfold T (m + 2) hm).submatrix
          (finCongr (updateBondRank_of_ne r m hm ρ)) id ⊗ₖ
          (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ)) =
      (Uᵀ * SR).submatrix (finCongr (updateBondRank_self r m hm ρ rfl)) id := by
    ext γ ⟨I₂, s⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply,
      id_eq, SR]
    rw [← (finCongr (updateBondRank_of_ne r m hm ρ (i := ⟨m + 2, Nat.succ_lt_succ hm⟩)
      (j := ⟨m + 2, Nat.succ_lt_succ hm⟩))).symm.sum_comp]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp [T', updateCorePair_cores_succ]
  have hprod' : (PL₀ * (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ)).submatrix id
        (finCongr (updateBondRank_self r m hm ρ (i := ⟨m + 1, Nat.lt_succ_of_lt hm⟩) rfl)) *
        (Uᵀ * SR).submatrix
          (finCongr (updateBondRank_self r m hm ρ (i := ⟨m + 1, Nat.lt_succ_of_lt hm⟩) rfl)) id =
      PL * ((U * (Uᵀ * Hᵀ))ᵀ * SR) := by
    rw [submatrix_mul_equiv_rl]
    have hHhatT : (Uᵀ * Hᵀ)ᵀ * Uᵀ = (U * (Uᵀ * Hᵀ))ᵀ := by
      rw [← transpose_mul]
    calc (PL₀ * (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ)) * (Uᵀ * SR)
        = PL * (((Uᵀ * Hᵀ)ᵀ * Uᵀ) * SR) := by simp only [PL, PL₀, Matrix.mul_assoc]
      _ = PL * ((U * (Uᵀ * Hᵀ))ᵀ * SR) := by rw [hHhatT]
  rw [hL', hR', hprod']
  ext I₁ I₂
  simp only [submatrix_apply, Matrix.sub_apply, PL, SR, H, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]

private lemma compressRL_updateCorePair_suffix {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) {ρ : ℕ}
    (V' : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ)
    (U : Matrix (Fin (r ⟨m + 2, Nat.succ_lt_succ hm⟩) × Fin (n ⟨m + 1, hm⟩)) (Fin ρ) ℝ) :
    let T' := updateCorePair T m hm ρ V' Uᵀ
    let SR := suffixHorizUnfold T (m + 2) hm ⊗ₖ
      (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ)
    suffixHorizUnfold T' (m + 1) hm.le =
      (Uᵀ * SR).submatrix (finCongr (updateBondRank_self r m hm ρ rfl))
        (suffixIdxConsEquiv n (m + 1) hm) := by
  intro T' SR
  have hsT' : suffixHorizUnfold T' (m + 2) hm =
      (suffixHorizUnfold T (m + 2) hm).submatrix
        (finCongr (updateBondRank_of_ne r m hm ρ)) id := by
    refine suffixHorizUnfold_congr_rl (m + 2) hm (fun j _ _ ↦ updateBondRank_of_ne r m hm ρ) ?_
    intro j _ hj α s' β
    exact updateCorePair_cores_other T m hm ρ _ _ ⟨j, hj⟩ (by dsimp; omega) (by dsimp; omega)
      α s' β
  rw [suffixHorizUnfold_eq_mul_kronecker T' (m + 1) hm, hsT']
  ext γ I₂
  simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    SR]
  rw [← (finCongr (updateBondRank_of_ne r m hm ρ (i := ⟨m + 2, Nat.succ_lt_succ hm⟩)
    (j := ⟨m + 2, Nat.succ_lt_succ hm⟩))).symm.sum_comp]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  simp [T', updateCorePair_cores_succ]

private lemma frobenius_norm_sub_compressRLStep_of_core {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r ℝ)
    (m : ℕ) (hm : m + 1 < d) {τ : ℝ} (hτ : 0 ≤ τ)
    (horthL : ∀ k : Fin d, k.1 ≤ m → (vertUnfold (T.cores k)).IsOrthonormalCols)
    (horthR : ∀ k : Fin d, m + 2 ≤ k.1 → IsRightOrthonormalHoriz (T.cores k))
    {ρ : ℕ}
    (U : Matrix (Fin (r ⟨m + 2, Nat.succ_lt_succ hm⟩) × Fin (n ⟨m + 1, hm⟩)) (Fin ρ) ℝ)
    (Hhat : Matrix (Fin (r ⟨m + 2, Nat.succ_lt_succ hm⟩) × Fin (n ⟨m + 1, hm⟩))
      (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (hHhat : Hhat = (coreHorizUnfold T (m + 1) hm)ᵀ.truncSvdTol τ)
    (hU_mul : U * (Uᵀ * (coreHorizUnfold T (m + 1) hm)ᵀ) = Hhat)
    [NeZero (updateBondRank r m hm ρ 0)] [NeZero (updateBondRank r m hm ρ (Fin.last d))] :
    let H := coreHorizUnfold T (m + 1) hm
    let T' := updateCorePair T m hm ρ
      (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ) Uᵀ
    frobeniusNorm (T.eval - T'.eval) ^ 2 ≤
      (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ : ℝ) * τ ^ 2 := by
  intro H T'
  have hP : (((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
      prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le) *
      coreVertUnfold T m (Nat.lt_of_succ_lt hm)).IsOrthonormalCols :=
    prefixVertUnfold_mul_coreVertUnfold_isOrthonormalCols hr0 T m hm horthL
  have hS : (suffixHorizUnfold T (m + 2) hm ⊗ₖ
      (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ))ᵀ.IsOrthonormalCols := by
    have hS0 : suffixHorizUnfold T (m + 2) hm * (suffixHorizUnfold T (m + 2) hm)ᵀ = 1 :=
      suffixHorizUnfold_mul_transpose_eq_one hrd T (m + 2) hm fun j hj ↦ horthR j hj
    rw [isOrthonormalCols_iff, transpose_transpose, ← kroneckerMap_transpose, ← mul_kronecker_mul,
      hS0, transpose_one, Matrix.one_mul, one_kronecker_one]
  have hU_diff := compressRL_updateCorePair_diff T m hm U
  have hU_diff' : ttUnfold (m + 1) hm.le T.eval - ttUnfold (m + 1) hm.le T'.eval =
      ((((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩))
          (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) ℝ) ⊗ₖ
          prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le) *
          coreVertUnfold T m (Nat.lt_of_succ_lt hm)) *
        ((H - Hhatᵀ) * (suffixHorizUnfold T (m + 2) hm ⊗ₖ
          (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ)))).submatrix
        (prefixIdxSuccEquiv n m hm.le) (suffixIdxConsEquiv n (m + 1) hm) := by
    refine hU_diff.trans ?_
    rw [hU_mul]
  have hnorm_eq : frobeniusNorm (T.eval - T'.eval) = ‖Hᵀ - Hhat‖ := by
    rw [← frobeniusNorm_ttUnfold (m + 1) hm.le, ← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub,
      ttUnfoldLinearEquiv_apply, ttUnfoldLinearEquiv_apply, hU_diff',
      frobenius_norm_submatrix_rl, hP.frobenius_norm_mul_left]
    rw [← frobenius_norm_transpose, transpose_mul, hS.frobenius_norm_mul_left,
      transpose_sub, transpose_transpose]
  rw [hnorm_eq, hHhat]
  have hle := frobenius_norm_sub_truncSvdTol_sq_le Hᵀ τ
  rw [max_eq_left hτ] at hle
  have hrank : Hᵀ.rank ≤ r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ := by
    simpa using rank_le_card_width Hᵀ
  exact hle.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrank) (sq_nonneg _))

private lemma frobenius_norm_sub_compressRLStep_sq_le {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r ℝ)
    (m : ℕ) (hm : m + 1 < d) {τ : ℝ} (hτ : 0 ≤ τ)
    (horthL : ∀ k : Fin d, k.1 ≤ m → (vertUnfold (T.cores k)).IsOrthonormalCols)
    (horthR : ∀ k : Fin d, m + 2 ≤ k.1 → IsRightOrthonormalHoriz (T.cores k)) :
    let step := compressRLStep T m hm τ
    let _ : NeZero (updateBondRank r m hm step.1 0) :=
      ⟨by rw [updateBondRank_of_ne r m hm step.1 (i := 0) (j := 0), hr0]; exact Nat.one_ne_zero⟩
    let _ : NeZero (updateBondRank r m hm step.1 (Fin.last d)) :=
      ⟨by rw [updateBondRank_of_ne r m hm step.1 (i := Fin.last d) (j := Fin.last d), hrd]
          exact Nat.one_ne_zero⟩
    frobeniusNorm (T.eval - step.2.eval) ^ 2 ≤
      (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ : ℝ) * τ ^ 2 := by
  intro step i0' id'
  let H := coreHorizUnfold T (m + 1) hm
  let Hhat := Hᵀ.truncSvdTol τ
  let ρ := Hhat.rank
  let U := lowRankFactorQ Hhat (by simpa using rank_le_card_height Hhat)
  have _ : NeZero (updateBondRank r m hm ρ 0) := i0'
  have _ : NeZero (updateBondRank r m hm ρ (Fin.last d)) := id'
  have hU_mul : U * (Uᵀ * Hᵀ) = Hhat := by
    have hq :=
      lowRankFactorQ_mul_transpose_mul_eq Hhat le_rfl (by simpa using rank_le_card_height Hhat)
    have htr := (transpose_truncSvdTol_mul_sub Hᵀ τ)
    have hUsub : Uᵀ * (Hᵀ - Hhat) = 0 := by
      exact lowRankFactorQ_transpose_mul_sub_eq_zero_of_orth Hᵀ Hhat le_rfl
        (by simpa using rank_le_card_height Hhat) htr (Or.inr rfl)
    have hUeq : Uᵀ * Hᵀ = Uᵀ * Hhat := sub_eq_zero.mp (by rw [← Matrix.mul_sub]; exact hUsub)
    rw [hUeq]; exact hq
  exact frobenius_norm_sub_compressRLStep_of_core hr0 hrd T m hm hτ horthL horthR U Hhat rfl hU_mul

private lemma frobenius_inner_mul_right_adj {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (X : Matrix a b ℝ) (Y : Matrix c b ℝ) (Z : Matrix a c ℝ) :
    ⟪X * Yᵀ, Z⟫_ℝ = ⟪X, Z * Y⟫_ℝ := by
  simp_rw [frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma compressRL_updateCorePair_right_factor {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) {ρ : ℕ}
    (V' : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ)
    (U : Matrix (Fin (r ⟨m + 2, Nat.succ_lt_succ hm⟩) × Fin (n ⟨m + 1, hm⟩)) (Fin ρ) ℝ)
    [NeZero (updateBondRank r m hm ρ 0)] [NeZero (updateBondRank r m hm ρ (Fin.last d))]
    {r_out : Fin (d + 1) → ℕ} [NeZero (r_out 0)] [NeZero (r_out (Fin.last d))]
    (T_out : TTDecomposition d n r_out ℝ)
    (hr_out : ∀ (j : Fin (d + 1)), m + 1 ≤ j.1 → r_out j = updateBondRank r m hm ρ j)
    (hc_out : ∀ (j : ℕ) (hj : m + 1 ≤ j) (hjd : j < d) (α x β),
      T_out.cores ⟨j, hjd⟩ α x β =
        (updateCorePair T m hm ρ V' Uᵀ).cores ⟨j, hjd⟩
          (Fin.cast (hr_out ⟨j, by omega⟩ hj) α) x
          (Fin.cast (hr_out ⟨j + 1, by omega⟩ (hj.trans (Nat.le_succ j))) β)) :
    let T' := updateCorePair T m hm ρ V' Uᵀ
    let SR := suffixHorizUnfold T (m + 2) hm ⊗ₖ
      (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ)
    let P₁ : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) × TTPrefixIdx n m
        (Nat.lt_of_succ_lt hm).le) (Fin ρ) ℝ :=
      (prefixVertUnfold T' (m + 1) hm.le).submatrix (prefixIdxSuccEquiv n m hm.le).symm
        (finCongr (updateBondRank_self r m hm ρ rfl)).symm
    let P₂ : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) × TTPrefixIdx n m
        (Nat.lt_of_succ_lt hm).le) (Fin ρ) ℝ :=
      (prefixVertUnfold T_out (m + 1) hm.le).submatrix (prefixIdxSuccEquiv n m hm.le).symm
        (finCongr ((hr_out ⟨m + 1, Nat.lt_succ_of_lt hm⟩ le_rfl).trans
          (updateBondRank_self r m hm ρ rfl))).symm
    ttUnfold (m + 1) hm.le T'.eval - ttUnfold (m + 1) hm.le T_out.eval =
      ((P₁ - P₂) * (Uᵀ * SR)).submatrix
        (prefixIdxSuccEquiv n m hm.le) (suffixIdxConsEquiv n (m + 1) hm) := by
  intro T' SR P₁ P₂
  have hsuf_step := compressRL_updateCorePair_suffix T m hm V' U
  have hsuf_out : suffixHorizUnfold T_out (m + 1) hm.le =
      (Uᵀ * SR).submatrix (finCongr ((hr_out ⟨m + 1, Nat.lt_succ_of_lt hm⟩ le_rfl).trans
        (updateBondRank_self r m hm ρ rfl))) (suffixIdxConsEquiv n (m + 1) hm) := by
    have hcg : suffixHorizUnfold T_out (m + 1) hm.le =
        (suffixHorizUnfold T' (m + 1) hm.le).submatrix
          (finCongr (hr_out ⟨m + 1, Nat.lt_succ_of_lt hm⟩ le_rfl)) id := by
      refine suffixHorizUnfold_congr_rl (m + 1) hm.le
        (fun j hj _ ↦ hr_out ⟨j, by omega⟩ hj) ?_
      intro j hjm hjd α s' β
      exact hc_out j hjm hjd α s' β
    rw [hcg, hsuf_step]
    ext γ I₂
    rfl
  rw [ttUnfold_eval_eq_mul T' (m + 1) hm.le, ttUnfold_eval_eq_mul T_out (m + 1) hm.le,
    hsuf_step, hsuf_out]
  have hmul1 : prefixVertUnfold T' (m + 1) hm.le *
        (Uᵀ * SR).submatrix (finCongr (updateBondRank_self r m hm ρ rfl))
          (suffixIdxConsEquiv n (m + 1) hm) =
      (P₁ * (Uᵀ * SR)).submatrix
        (prefixIdxSuccEquiv n m hm.le) (suffixIdxConsEquiv n (m + 1) hm) := by
    ext I₁ I₂
    simp only [Matrix.mul_apply, submatrix_apply, P₁, Equiv.symm_apply_apply]
    rw [← (finCongr (updateBondRank_self r m hm ρ rfl)).symm.sum_comp]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp
  have hmul2 : prefixVertUnfold T_out (m + 1) hm.le *
        (Uᵀ * SR).submatrix (finCongr ((hr_out ⟨m + 1, Nat.lt_succ_of_lt hm⟩ le_rfl).trans
          (updateBondRank_self r m hm ρ rfl))) (suffixIdxConsEquiv n (m + 1) hm) =
      (P₂ * (Uᵀ * SR)).submatrix
        (prefixIdxSuccEquiv n m hm.le) (suffixIdxConsEquiv n (m + 1) hm) := by
    ext I₁ I₂
    simp only [Matrix.mul_apply, submatrix_apply, P₂, Equiv.symm_apply_apply]
    rw [← (finCongr ((hr_out ⟨m + 1, Nat.lt_succ_of_lt hm⟩ le_rfl).trans
      (updateBondRank_self r m hm ρ rfl))).symm.sum_comp]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp
  rw [hmul1, hmul2]
  ext I₁ I₂
  simp [Matrix.sub_mul]

private lemma compressRL_inner_zero_of_factors {a b c p q : Type*} [Fintype a] [Fintype b]
    [Fintype c] [DecidableEq c] [Fintype p] [Fintype q]
    (PL : Matrix a b ℝ) (D : Matrix b c ℝ) (U : Matrix c p ℝ) (SR : Matrix c q ℝ)
    (Pdiff : Matrix a p ℝ)
    (hSR : SR * SRᵀ = 1) (hDU : D * U = 0) :
    ⟪PL * (D * SR), Pdiff * (Uᵀ * SR)⟫_ℝ = 0 := by
  rw [← Matrix.mul_assoc Pdiff Uᵀ SR]
  calc ⟪PL * (D * SR), Pdiff * Uᵀ * SR⟫_ℝ
      = ⟪PL * D * SR, Pdiff * Uᵀ * SR⟫_ℝ := by simp only [Matrix.mul_assoc]
    _ = ⟪(PL * D * SR) * SRᵀ, Pdiff * Uᵀ⟫_ℝ :=
        (frobenius_inner_mul_right_adj (PL * D * SR) SR (Pdiff * Uᵀ)).symm
    _ = ⟪PL * D, Pdiff * Uᵀ⟫_ℝ := by
        rw [Matrix.mul_assoc (PL * D) SR SRᵀ, hSR, Matrix.mul_one]
    _ = ⟪(PL * D) * U, Pdiff⟫_ℝ := by
        simpa only [transpose_transpose] using
          (frobenius_inner_mul_right_adj (PL * D) Uᵀ Pdiff).symm
    _ = ⟪PL * (D * U), Pdiff⟫_ℝ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hDU, Matrix.mul_zero, inner_zero_left]

private lemma compressRLAux_pythagoras_of_core {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hrd : r (Fin.last d) = 1)
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d)
    (horthR : ∀ k : Fin d, m + 2 ≤ k.1 → IsRightOrthonormalHoriz (T.cores k))
    {ρ : ℕ}
    (U : Matrix (Fin (r ⟨m + 2, Nat.succ_lt_succ hm⟩) × Fin (n ⟨m + 1, hm⟩)) (Fin ρ) ℝ)
    (Hhat : Matrix (Fin (r ⟨m + 2, Nat.succ_lt_succ hm⟩) × Fin (n ⟨m + 1, hm⟩))
      (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (hU_mul : U * (Uᵀ * (coreHorizUnfold T (m + 1) hm)ᵀ) = Hhat)
    (hU_orth : (coreHorizUnfold T (m + 1) hm - Hhatᵀ) * U = 0)
    [NeZero (updateBondRank r m hm ρ 0)] [NeZero (updateBondRank r m hm ρ (Fin.last d))]
    {r_out : Fin (d + 1) → ℕ} [NeZero (r_out 0)] [NeZero (r_out (Fin.last d))]
    (T_out : TTDecomposition d n r_out ℝ)
    (hr_out : ∀ (j : Fin (d + 1)), m + 1 ≤ j.1 → r_out j = updateBondRank r m hm ρ j)
    (hc_out : ∀ (j : ℕ) (hj : m + 1 ≤ j) (hjd : j < d) (α x β),
      T_out.cores ⟨j, hjd⟩ α x β =
        (updateCorePair T m hm ρ
          (coreVertUnfold T m (Nat.lt_of_succ_lt hm) *
            (Uᵀ * (coreHorizUnfold T (m + 1) hm)ᵀ)ᵀ) Uᵀ).cores ⟨j, hjd⟩
          (Fin.cast (hr_out ⟨j, by omega⟩ hj) α) x
          (Fin.cast (hr_out ⟨j + 1, by omega⟩ (hj.trans (Nat.le_succ j))) β)) :
    let H := coreHorizUnfold T (m + 1) hm
    let T' := updateCorePair T m hm ρ
      (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ) Uᵀ
    ⟪ttUnfold (m + 1) hm.le (T.eval - T'.eval),
      ttUnfold (m + 1) hm.le (T'.eval - T_out.eval)⟫_ℝ = 0 := by
  intro H T'
  let PL := ((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩))
    (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) ℝ) ⊗ₖ
    prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le) *
    coreVertUnfold T m (Nat.lt_of_succ_lt hm)
  let SR := suffixHorizUnfold T (m + 2) hm ⊗ₖ
    (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ)
  have hS_orth : suffixHorizUnfold T (m + 2) hm * (suffixHorizUnfold T (m + 2) hm)ᵀ = 1 :=
    suffixHorizUnfold_mul_transpose_eq_one hrd T (m + 2) hm fun j hj ↦ horthR j hj
  have hSR_orth : SR * SRᵀ = 1 := by
    rw [show SRᵀ = (suffixHorizUnfold T (m + 2) hm)ᵀ ⊗ₖ
        (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ)ᵀ from
      (kroneckerMap_transpose _ _ _).symm]
    rw [← mul_kronecker_mul, hS_orth, transpose_one, Matrix.one_mul, one_kronecker_one]
  have hstep_fac := compressRL_updateCorePair_diff T m hm U
  have hstep_fac' : ttUnfold (m + 1) hm.le T.eval - ttUnfold (m + 1) hm.le T'.eval =
      (PL * ((H - Hhatᵀ) * SR)).submatrix
        (prefixIdxSuccEquiv n m hm.le) (suffixIdxConsEquiv n (m + 1) hm) := by
    refine hstep_fac.trans ?_
    rw [hU_mul]
  have hrec_fac := compressRL_updateCorePair_right_factor T m hm
    (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * (Uᵀ * Hᵀ)ᵀ) U T_out hr_out hc_out
  rw [← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub, ttUnfoldLinearEquiv_apply,
    ttUnfoldLinearEquiv_apply, hstep_fac',
    ← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub, ttUnfoldLinearEquiv_apply,
    ttUnfoldLinearEquiv_apply, hrec_fac, frobenius_inner_submatrix_rl]
  exact compressRL_inner_zero_of_factors PL (H - Hhatᵀ) U SR _ hSR_orth hU_orth

private lemma compressRLAux_pythagoras_inner {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hrd : r (Fin.last d) = 1)
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (τ : ℝ)
    (horthR : ∀ k : Fin d, m + 2 ≤ k.1 → IsRightOrthonormalHoriz (T.cores k)) :
    let step := compressRLStep T m hm τ
    let out := compressRLAux n τ (m + 1) (by omega) _ step.2
    let _ : NeZero (updateBondRank r m hm step.1 0) :=
      ⟨by rw [updateBondRank_of_ne r m hm step.1 (i := 0) (j := 0)]; exact NeZero.ne (r 0)⟩
    let _ : NeZero (updateBondRank r m hm step.1 (Fin.last d)) :=
      ⟨by rw [updateBondRank_of_ne r m hm step.1 (i := Fin.last d) (j := Fin.last d), hrd]
          exact Nat.one_ne_zero⟩
    let _ : NeZero (out.1 0) :=
      ⟨by rw [compressRLAux_rank_zero n τ (m + 1) (by omega) _ step.2,
            updateBondRank_of_ne r m hm step.1 (i := 0) (j := 0)]
          exact NeZero.ne (r 0)⟩
    let _ : NeZero (out.1 (Fin.last d)) :=
      ⟨by rw [compressRLAux_rank_last n τ (m + 1) (by omega) _ step.2,
            updateBondRank_of_ne r m hm step.1 (i := Fin.last d) (j := Fin.last d), hrd]
          exact Nat.one_ne_zero⟩
    ⟪ttUnfold (m + 1) hm.le (T.eval - step.2.eval),
      ttUnfold (m + 1) hm.le (step.2.eval - out.2.eval)⟫_ℝ = 0 := by
  intro step out i0s ids i0o ido
  let H := coreHorizUnfold T (m + 1) hm
  let Hhat := Hᵀ.truncSvdTol τ
  let ρ := Hhat.rank
  let U := lowRankFactorQ Hhat (by simpa using rank_le_card_height Hhat)
  have _ : NeZero (updateBondRank r m hm ρ 0) := i0s
  have _ : NeZero (updateBondRank r m hm ρ (Fin.last d)) := ids
  have hU_mul : U * (Uᵀ * Hᵀ) = Hhat := by
    have hq :=
      lowRankFactorQ_mul_transpose_mul_eq Hhat le_rfl (by simpa using rank_le_card_height Hhat)
    have hUsub := lowRankFactorQ_transpose_mul_sub_eq_zero_of_orth Hᵀ Hhat le_rfl
      (by simpa using rank_le_card_height Hhat) (transpose_truncSvdTol_mul_sub Hᵀ τ) (Or.inr rfl)
    have hUeq : Uᵀ * Hᵀ = Uᵀ * Hhat := sub_eq_zero.mp (by rw [← Matrix.mul_sub]; exact hUsub)
    rw [hUeq]; exact hq
  have hU_orth : (H - Hhatᵀ) * U = 0 := by
    have h0 := lowRankFactorQ_transpose_mul_sub_eq_zero_of_orth Hᵀ Hhat le_rfl
      (by simpa using rank_le_card_height Hhat) (transpose_truncSvdTol_mul_sub Hᵀ τ) (Or.inr rfl)
    have hT := congr_arg transpose h0
    simpa [transpose_mul, transpose_sub, transpose_transpose, U] using hT
  exact compressRLAux_pythagoras_of_core hrd T m hm horthR U Hhat hU_mul hU_orth out.2
    (fun j hj ↦ compressRLAux_rank_ge n τ (m + 1) (by omega) _ step.2 j hj)
    (fun j hjm hjd α s' β ↦ compressRLAux_suffix_cores n τ (m + 1) (by omega) _ step.2
      j hjm hjd α s' β)

private lemma compressRLAux_eval_sub_norm_sq_le {d : ℕ} {n : Fin d → ℕ} :
    ∀ (s : ℕ) (hs : s ≤ d) (r : Fin (d + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last d))]
      (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r ℝ)
      {τ : ℝ} (hτ : 0 ≤ τ)
      (horthL : ∀ k : Fin d, k.1 + 1 < s → (vertUnfold (T.cores k)).IsOrthonormalCols)
      (horthR : ∀ k : Fin d, s ≤ k.1 → IsRightOrthonormalHoriz (T.cores k)),
      let out := compressRLAux n τ s hs r T
      let _ : NeZero (out.1 0) :=
        ⟨by rw [compressRLAux_rank_zero n τ s hs r T]; exact NeZero.ne (r 0)⟩
      let _ : NeZero (out.1 (Fin.last d)) :=
        ⟨by rw [compressRLAux_rank_last n τ s hs r T]; exact NeZero.ne (r (Fin.last d))⟩
      frobeniusNorm (T.eval - out.2.eval) ^ 2 ≤
        ((s - 1 : ℕ) : ℝ) * (maxCoreRank d r : ℝ) * τ ^ 2 := by
  intro s
  induction s with
  | zero =>
    intro hs r i0 id hr0 hrd T τ hτ horthL horthR out i0_out id_out
    have hev : out.2.eval = T.eval := rfl
    rw [hev, sub_self, frobeniusNorm_zero, sq, mul_zero]
    positivity
  | succ s ih =>
    cases s with
    | zero =>
      intro hs r i0 id hr0 hrd T τ hτ horthL horthR out i0_out id_out
      have hev : out.2.eval = T.eval := rfl
      rw [hev, sub_self, frobeniusNorm_zero, sq, mul_zero]
      positivity
    | succ m =>
      intro hs r i0 id hr0 hrd T τ hτ horthL horthR out i0_out id_out
      have hm : m + 1 < d := by omega
      let step := compressRLStep T m hm τ
      have hr0_step : updateBondRank r m hm step.1 0 = 1 :=
        (updateBondRank_of_ne r m hm step.1 (i := 0) (j := 0)).trans hr0
      have hrd_step : updateBondRank r m hm step.1 (Fin.last d) = 1 :=
        (updateBondRank_of_ne r m hm step.1 (i := Fin.last d) (j := Fin.last d)).trans hrd
      have i0_step : NeZero (updateBondRank r m hm step.1 0) :=
        ⟨by rw [hr0_step]; exact Nat.one_ne_zero⟩
      have id_step : NeZero (updateBondRank r m hm step.1 (Fin.last d)) :=
        ⟨by rw [hrd_step]; exact Nat.one_ne_zero⟩
      have horthL_step : ∀ k : Fin d, k.1 + 1 < m + 1 →
          (vertUnfold (step.2.cores k)).IsOrthonormalCols := fun k hk ↦
        (updateCorePair_other_cores T m hm step.1 _ _ k (by omega) (by omega)).1
          (horthL k (by omega))
      have horthR_step : ∀ k : Fin d, m + 1 ≤ k.1 →
          IsRightOrthonormalHoriz (step.2.cores k) := fun k hk ↦ by
        by_cases hkm : k.1 = m + 1
        · rw [show k = ⟨m + 1, hm⟩ from Fin.ext hkm]
          exact updateCorePair_horiz_succ T m hm _ _ (by
            rw [transpose_transpose]; exact isOrthonormalCols_lowRankFactorQ _ _)
        · exact (updateCorePair_other_cores T m hm step.1 _ _ k (by omega) hkm).2
            (horthR k (by omega))
      let out_rec := compressRLAux n τ (m + 1) (by omega) _ step.2
      have hout_rec : out = out_rec := rfl
      have hspec_rec := compressRLAux_spec n τ (m + 1) (by omega) _ step.2 horthR_step
      have i0_rec : NeZero (out_rec.1 0) := ⟨hspec_rec.2.1 ▸ NeZero.ne _⟩
      have id_rec : NeZero (out_rec.1 (Fin.last d)) := ⟨hspec_rec.2.2.1 ▸ NeZero.ne _⟩
      have hrec := ih (by omega) (updateBondRank r m hm step.1) hr0_step hrd_step step.2 hτ
        horthL_step horthR_step
      have hstep_sq := frobenius_norm_sub_compressRLStep_sq_le hr0 hrd T m hm hτ
        (fun k hk ↦ horthL k (by omega)) (fun k hk ↦ horthR k hk)
      have hrank_le : (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ : ℝ) ≤ maxCoreRank d r :=
        Nat.cast_le.mpr (le_maxCoreRank r (by simp) (by dsimp; omega))
      have hstep_le : frobeniusNorm (T.eval - step.2.eval) ^ 2 ≤ (maxCoreRank d r : ℝ) * τ ^ 2 :=
        hstep_sq.trans (mul_le_mul_of_nonneg_right hrank_le (sq_nonneg _))
      have hmax_step : maxCoreRank d (updateBondRank r m hm step.1) ≤ maxCoreRank d r := by
        rw [maxCoreRank_le_iff]
        intro j hj0 hjd
        by_cases hjm : j.1 = m + 1
        · rw [updateBondRank_self r m hm step.1 hjm]
          have hst : step.1 ≤ r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ := by
            dsimp only [step, compressRLStep]
            simpa using rank_le_card_width ((coreHorizUnfold T (m + 1) hm)ᵀ.truncSvdTol τ)
          exact hst.trans (le_maxCoreRank r (by simp) (by dsimp; omega))
        · rw [updateBondRank_of_ne r m hm step.1 ⟨hjm, rfl⟩]
          exact le_maxCoreRank r hj0 hjd
      have heval_rec : out.2.eval = out_rec.2.eval := tt_sigma_eval_rl hout_rec
      have hrec' : frobeniusNorm (step.2.eval - out.2.eval) ^ 2 ≤
          ((m : ℕ) : ℝ) * (maxCoreRank d r : ℝ) * τ ^ 2 := by
        rw [heval_rec]
        refine hrec.trans ?_
        have hm1 : m + 1 - 1 = m := by omega
        rw [hm1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr hmax_step) (Nat.cast_nonneg m)) (sq_nonneg τ)
      have dinner := compressRLAux_pythagoras_inner hrd T m hm τ horthR
      have hpyth_sq : frobeniusNorm (T.eval - out.2.eval) ^ 2 =
          frobeniusNorm (T.eval - step.2.eval) ^ 2 +
            frobeniusNorm (step.2.eval - out.2.eval) ^ 2 := by
        rw [← frobeniusNorm_ttUnfold (m + 1) hm.le (T.eval - out.2.eval),
          ← frobeniusNorm_ttUnfold (m + 1) hm.le (T.eval - step.2.eval),
          ← frobeniusNorm_ttUnfold (m + 1) hm.le (step.2.eval - out.2.eval)]
        have hsum : ttUnfold (m + 1) hm.le (T.eval - out.2.eval) =
            ttUnfold (m + 1) hm.le (T.eval - step.2.eval) +
              ttUnfold (m + 1) hm.le (step.2.eval - out.2.eval) := by
          rw [← ttUnfoldLinearEquiv_apply (R := ℝ), ← ttUnfoldLinearEquiv_apply (R := ℝ),
            ← ttUnfoldLinearEquiv_apply (R := ℝ), ← map_add, sub_add_sub_cancel]
        have hev_out : out.2.eval = out_rec.2.eval := heval_rec
        rw [hev_out] at hsum ⊢
        rw [hsum, norm_add_sq_real, dinner, mul_zero, add_zero]
      have hcomb : ((1 : ℕ) : ℝ) * (maxCoreRank d r : ℝ) * τ ^ 2 +
          ((m : ℕ) : ℝ) * (maxCoreRank d r : ℝ) * τ ^ 2 =
          ((m + 2 - 1 : ℕ) : ℝ) * (maxCoreRank d r : ℝ) * τ ^ 2 := by
        have hm2 : m + 2 - 1 = 1 + m := by omega
        rw [hm2, Nat.cast_add]
        ring
      calc frobeniusNorm (T.eval - out.2.eval) ^ 2
          = frobeniusNorm (T.eval - step.2.eval) ^ 2 +
              frobeniusNorm (step.2.eval - out.2.eval) ^ 2 := hpyth_sq
        _ ≤ (maxCoreRank d r : ℝ) * τ ^ 2 + ((m : ℕ) : ℝ) * (maxCoreRank d r : ℝ) * τ ^ 2 :=
            add_le_add hstep_le hrec'
        _ = ((m + 2 - 1 : ℕ) : ℝ) * (maxCoreRank d r : ℝ) * τ ^ 2 := by
            simpa using hcomb

/-- **Remark 3.2 Right-to-Left Post-Compression Accuracy (`main.tex:390`)**:
when `T` is left-orthogonal with boundary ranks `1`, right-to-left SVD post-compression
`compressRLFromLeftOrth T τ` (`0 ≤ τ`) satisfies
`‖T.eval - (compressRLFromLeftOrth T τ).eval‖_F ≤ √((d - 1) * maxCoreRank d r) * τ`. -/
theorem frobeniusNorm_sub_compressRLFromLeftOrth_le {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (T : TTDecomposition d n r ℝ) (hT : IsLeftOrthogonalTT T) {τ : ℝ} (hτ : 0 ≤ τ) :
    frobeniusNorm (T.eval - (compressRLFromLeftOrth T τ).eval) ≤
      Real.sqrt (((d - 1 : ℕ) : ℝ) * (maxCoreRank d r : ℝ)) * τ := by
  have hspec := compressRLAux_spec n τ d le_rfl r T fun _ hj ↦ by omega
  have _ : NeZero (compressRLFromLeftOrthRank T τ 0) :=
    ⟨by simpa [compressRLFromLeftOrthRank] using hspec.2.1 ▸ NeZero.ne (r 0)⟩
  have _ : NeZero (compressRLFromLeftOrthRank T τ (Fin.last d)) :=
    ⟨by simpa [compressRLFromLeftOrthRank] using hspec.2.2.1 ▸ NeZero.ne (r (Fin.last d))⟩
  have hsq := compressRLAux_eval_sub_norm_sq_le d le_rfl r hr0 hrd T hτ
    (fun k hk ↦ (isLeftOrthogonalTT_iff.mp hT) k hk) (fun _ hj ↦ by omega)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hτ)
  calc frobeniusNorm (T.eval - (compressRLFromLeftOrth T τ).eval) ^ 2
      ≤ ((d - 1 : ℕ) : ℝ) * (maxCoreRank d r : ℝ) * τ ^ 2 := hsq
    _ = (Real.sqrt (((d - 1 : ℕ) : ℝ) * (maxCoreRank d r : ℝ)) * τ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]

end AdapRAccuracy

section AdapR

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  (T : TTDecomposition d n r ℝ) (nrmx ε f_init f_inc : ℝ)
  (Ω_init : ∀ t : Fin (d - 1),
    Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin (initBlockSize f_init (maxCoreRank d r))) ℝ)
  (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)

/-- Output bond-rank profile of `Adap-R` (`ttRoundingRandOrthKRPAdaptive` followed by
right-to-left SVD post-compression at threshold `τ = ttRoundingThreshold nrmx ε d`). -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingAdapRProfile : Fin (d + 1) → ℕ :=
  compressRLFromLeftOrthRank
    (ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream)
    (ttRoundingThreshold nrmx ε d)

/-- **`Adap-R` (Remark 3.2, `main.tex:387-391, 539, 567`)**:
Algorithm 6 followed by right-to-left SVD post-compression on the left-orthogonal cores. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingAdapR :
    TTDecomposition d n (ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream) ℝ :=
  compressRLFromLeftOrth
    (ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream)
    (ttRoundingThreshold nrmx ε d)

theorem ttRoundingAdapR_sigma_eq :
    (⟨ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream,
      ttRoundingAdapR T nrmx ε f_init f_inc Ω_init Ω_stream⟩ :
      Σ r', TTDecomposition d n r' ℝ) =
      compressRLAux n (ttRoundingThreshold nrmx ε d) d le_rfl _
        (ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream) := by rfl

@[simp, grind =] theorem ttRoundingAdapRProfile_zero :
    ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream 0 = r 0 :=
  (compressRLFromLeftOrthRank_zero _ _).trans
    (ttRoundingRandOrthKRPAdaptiveProfile_zero T nrmx ε f_init f_inc Ω_init Ω_stream)

@[simp, grind =] theorem ttRoundingAdapRProfile_last :
    ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream (Fin.last d) = r (Fin.last d) :=
  (compressRLFromLeftOrthRank_last _ _).trans
    (ttRoundingRandOrthKRPAdaptiveProfile_last T nrmx ε f_init f_inc Ω_init Ω_stream)

instance instNeZeroAdapRProfileZero [NeZero (r 0)] :
    NeZero (ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream 0) :=
  ⟨ttRoundingAdapRProfile_zero T nrmx ε f_init f_inc Ω_init Ω_stream ▸ NeZero.ne (r 0)⟩

instance instNeZeroAdapRProfileLast [NeZero (r (Fin.last d))] :
    NeZero (ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream (Fin.last d)) :=
  ⟨ttRoundingAdapRProfile_last T nrmx ε f_init f_inc Ω_init Ω_stream ▸
    NeZero.ne (r (Fin.last d))⟩

/-- `ttRoundingAdapR` outputs a right-orthogonal TT decomposition. -/
theorem isRightOrthogonalTT_ttRoundingAdapR :
    IsRightOrthogonalTT (ttRoundingAdapR T nrmx ε f_init f_inc Ω_init Ω_stream) :=
  isRightOrthogonalTT_compressRLFromLeftOrth _ _

/-- Every bond rank of `ttRoundingAdapR` is at most the bond rank produced by Algorithm 6. -/
theorem ttRoundingAdapR_rank_le_adap (j : Fin (d + 1)) :
    ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream j ≤
      ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream j :=
  compressRLFromLeftOrthRank_le _ _ j

/-- **Full `Adap-R` Relative Accuracy Bound (Remark 3.2, `main.tex:387-391, 567`)**:
combining Algorithm 6 with right-to-left SVD post-compression at
threshold `τ = ε * nrmx / √(d - 1)` yields
`‖T.eval - (ttRoundingAdapR ...).eval‖_F ≤ (√ζ + √(maxCoreRank d r_adap)) * (ε * nrmx)`
whenever each Algorithm 6 mode satisfies the exact or `ζ`-accurate stopping criterion. -/
theorem frobeniusNorm_sub_ttRoundingAdapR_le [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 2 ≤ d)
    {nrmx ε ζ : ℝ} (hnrmx : 0 ≤ nrmx) (hε : 0 ≤ ε) (hζ : 1 ≤ ζ)
    (hmode : ∀ k : Fin (d - 1),
      let bOf : (i : ℕ) → i + 1 < d → ℕ → ℕ := fun _ _ rBar ↦ initBlockSize f_init rBar
      let Qk := (adapModeQ T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)).2
      let Vk := adapModeV T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)
      let bLast := adapModeBLast T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)
      let SLast := adapModeSLast T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)
      let A_k := (1 - Qk * Qkᵀ) * (Vk * suffixHorizUnfold T (k.1 + 1) (by omega))
      ‖A_k‖ ≤ ttRoundingThreshold nrmx ε d ∨
        (1 ≤ bLast ∧ ‖SLast‖ / Real.sqrt (bLast : ℝ) ≤ ttRoundingThreshold nrmx ε d ∧
          (1 / ζ) * ‖A_k‖ ^ 2 ≤ (1 / (bLast : ℝ)) * ‖SLast‖ ^ 2)) :
    frobeniusNorm (T.eval -
        (ttRoundingAdapR T nrmx ε f_init f_inc Ω_init Ω_stream).eval) ≤
      (Real.sqrt ζ +
        Real.sqrt (maxCoreRank d
          (ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream) : ℝ)) *
        (ε * nrmx) := by
  let Y := ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream
  let YR := ttRoundingAdapR T nrmx ε f_init f_inc Ω_init Ω_stream
  let rY := ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream
  have htri : frobeniusNorm (T.eval - YR.eval) ≤
      frobeniusNorm (T.eval - Y.eval) + frobeniusNorm (Y.eval - YR.eval) := by
    have heq : T.eval - YR.eval = (T.eval - Y.eval) + (Y.eval - YR.eval) := by abel
    rw [heq, ← frobeniusNorm_ttUnfold 0 (Nat.zero_le d), ← ttUnfoldLinearEquiv_apply (R := ℝ),
      map_add]
    simp only [← ttUnfoldLinearEquiv_apply (R := ℝ), ← frobeniusNorm_ttUnfold 0 (Nat.zero_le d)]
    exact norm_add_le _ _
  have h1 := frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptive_le_sqrt_zeta hr0 hd T hnrmx hε hζ
    f_init f_inc Ω_init Ω_stream hmode
  have hr0_Y : rY 0 = 1 :=
    (ttRoundingRandOrthKRPAdaptiveProfile_zero T nrmx ε f_init f_inc Ω_init Ω_stream).trans hr0
  have hrd_Y : rY (Fin.last d) = 1 :=
    (ttRoundingRandOrthKRPAdaptiveProfile_last T nrmx ε f_init f_inc Ω_init Ω_stream).trans hrd
  have hτ_nn : 0 ≤ ttRoundingThreshold nrmx ε d := by
    rw [ttRoundingThreshold_def]
    exact div_nonneg (mul_nonneg hε hnrmx) (Real.sqrt_nonneg _)
  have h2_raw := frobeniusNorm_sub_compressRLFromLeftOrth_le hr0_Y hrd_Y Y
    (isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream)
    hτ_nn
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hd))
  have h2 : frobeniusNorm (Y.eval - YR.eval) ≤ Real.sqrt (maxCoreRank d rY : ℝ) * (ε * nrmx) := by
    refine h2_raw.trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg (d - 1)), mul_assoc, ttRoundingThreshold_def]
    have hd1_eq : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hd)), Nat.cast_one]
    rw [hd1_eq]
    calc Real.sqrt (((d - 1 : ℕ) : ℝ)) * (Real.sqrt (maxCoreRank d rY : ℝ) *
          (ε * nrmx / Real.sqrt (((d - 1 : ℕ) : ℝ))))
        = Real.sqrt (maxCoreRank d rY : ℝ) *
            ((Real.sqrt (((d - 1 : ℕ) : ℝ)) * (ε * nrmx)) /
              Real.sqrt (((d - 1 : ℕ) : ℝ))) := by ring
      _ = Real.sqrt (maxCoreRank d rY : ℝ) * (ε * nrmx) := by
            rw [mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr hd1_pos)]
  calc frobeniusNorm (T.eval - YR.eval)
      ≤ frobeniusNorm (T.eval - Y.eval) + frobeniusNorm (Y.eval - YR.eval) := htri
    _ ≤ Real.sqrt ζ * (ε * nrmx) + Real.sqrt (maxCoreRank d rY : ℝ) * (ε * nrmx) :=
        add_le_add h1 h2
    _ = (Real.sqrt ζ + Real.sqrt (maxCoreRank d rY : ℝ)) * (ε * nrmx) := by ring

end AdapR

section CompressionRatio

/-- Storage compression ratio `(storageCount d n r : ℝ) / (storageCount d n r_comp : ℝ)`
(`main.tex:552, 563`). -/
@[nolint defsWithUnderscore]
noncomputable def compressionRatio (d : ℕ) (n : Fin d → ℕ) (r r_comp : Fin (d + 1) → ℕ) : ℝ :=
  (storageCount d n r : ℝ) / (storageCount d n r_comp : ℝ)

theorem compressionRatio_def (d : ℕ) (n : Fin d → ℕ) (r r_comp : Fin (d + 1) → ℕ) :
    compressionRatio d n r r_comp = (storageCount d n r : ℝ) / (storageCount d n r_comp : ℝ) := by
  rfl

/-- Parameter count is monotone in the bond-rank profile. -/
theorem storageCount_le_of_rank_le {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    (h : ∀ j : Fin (d + 1), r₁ j ≤ r₂ j) :
    storageCount d n r₁ ≤ storageCount d n r₂ := by
  rw [storageCount_def, storageCount_def]
  exact Finset.sum_le_sum fun p _ ↦
    Nat.mul_le_mul (Nat.mul_le_mul_right (n p) (h p.castSucc)) (h p.succ)

/-- **`Adap-R` Compression Ratio Monotonicity**: post-compression never degrades the storage
compression ratio when `0 < storageCount d n r_adapR`. -/
theorem compressionRatio_ttRoundingAdapR_ge {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (nrmx ε f_init f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1),
      Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin (initBlockSize f_init (maxCoreRank d r))) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (hpos : 0 < storageCount d n
      (ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream)) :
    compressionRatio d n r
        (ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream) ≤
      compressionRatio d n r (ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream) := by
  have hle_nat := storageCount_le_of_rank_le (n := n)
    (ttRoundingAdapR_rank_le_adap T nrmx ε f_init f_inc Ω_init Ω_stream)
  have hle : (storageCount d n (ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream) : ℝ) ≤
      (storageCount d n
        (ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream) : ℝ) :=
    Nat.cast_le.mpr hle_nat
  have hpos_r : (0 : ℝ) <
      storageCount d n (ttRoundingAdapRProfile T nrmx ε f_init f_inc Ω_init Ω_stream) :=
    Nat.cast_pos.mpr hpos
  rw [compressionRatio_def, compressionRatio_def]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos_r hle

/-- **Intended-Domain Non-Vacuity Witness (`d = 3`, `n = 2`, ranks `[1, 2, 2, 1]`)**:
concrete nontrivial order-3 tensor with identity-block sketching satisfying left-orthogonality
of Algorithm 6, right-orthogonality of `Adap-R`, and positive Frobenius norm. -/
theorem exists_ttRoundingAdapR_witness_fin_three :
    ∃ (T : TTDecomposition 3 (fun _ ↦ 2) ![1, 2, 2, 1] ℝ)
      (Ω_init : ∀ t : Fin 2, Matrix (Fin 2) (Fin (initBlockSize (1 / 2)
        (maxCoreRank 3 ![1, 2, 2, 1]))) ℝ)
      (Ω_stream : ℕ → ℕ → ∀ (_ : Fin 3) (w : ℕ), Matrix (Fin 2) (Fin w) ℝ),
      let _ : NeZero (![1, 2, 2, 1] 0) := ⟨by decide⟩
      let _ : NeZero (![1, 2, 2, 1] (Fin.last 3)) := ⟨by decide⟩
      frobeniusNorm T.eval ≠ 0 ∧
      IsLeftOrthogonalTT (ttRoundingRandOrthKRPAdaptive T 1 (1 / 2) (1 / 2) (1 / 2)
        Ω_init Ω_stream) ∧
      IsRightOrthogonalTT (ttRoundingAdapR T 1 (1 / 2) (1 / 2) (1 / 2) Ω_init Ω_stream) := by
  let _ : NeZero (![1, 2, 2, 1] 0) := ⟨by decide⟩
  let _ : NeZero (![1, 2, 2, 1] (Fin.last 3)) := ⟨by decide⟩
  let T : TTDecomposition 3 (fun _ ↦ 2) ![1, 2, 2, 1] ℝ :=
    ⟨fun p α s β ↦ if α.1 = 0 ∧ s.1 = β.1 then 1 else 0⟩
  let Ω_init : ∀ t : Fin 2,
      Matrix (Fin 2) (Fin (initBlockSize (1 / 2) (maxCoreRank 3 ![1, 2, 2, 1]))) ℝ :=
    fun _ ↦ of fun i j ↦ if i.1 = j.1 then 1 else 0
  let Ω_stream : ℕ → ℕ → ∀ (_ : Fin 3) (w : ℕ), Matrix (Fin 2) (Fin w) ℝ :=
    fun _ _ _ _ ↦ of fun i j ↦ if i.1 = j.1 then 1 else 0
  refine ⟨T, Ω_init, Ω_stream, ?_,
    isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptive _ _ _ _ _ _ _,
    isRightOrthogonalTT_ttRoundingAdapR _ _ _ _ _ _ _⟩
  intro h0
  have hsq : frobeniusNorm T.eval ^ 2 = 0 := by rw [h0]; norm_num
  have hge : (T.eval (fun _ ↦ 0)) ^ 2 ≤ frobeniusNorm T.eval ^ 2 := by
    rw [frobeniusNorm_def, frobeniusInner_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
    simpa [sq] using Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (T.eval i))
      (Finset.mem_univ (fun _ : Fin 3 ↦ (0 : Fin 2)))
  have hval : T.eval (fun _ ↦ 0) = 1 := by
    rw [T.eval_def, T.prefixMat_succ, T.prefixMat_succ, T.prefixMat_succ, T.prefixMat_zero,
      Matrix.one_mul]
    simp only [Matrix.mul_apply, TTDecomposition.slice_apply, T, Finset.sum_fin_eq_sum_range]
    simp [Finset.sum_range_succ]
  rw [hval, hsq] at hge
  norm_num at hge

end CompressionRatio

end Papers.arxiv_2511_03598
