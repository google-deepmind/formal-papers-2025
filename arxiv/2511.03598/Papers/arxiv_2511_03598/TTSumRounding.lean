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
public import Papers.arxiv_2511_03598.FixedRankRounding
import Mathlib.Algebra.BigOperators.Fin

/-!
# Adaptive KRP TT-Rounding for Sums of Tensor-Train Tensors

Formalizes Remark 3.3 and Appendix D of Al Daas, Ballard, Grigori, Martinez Aguilar, Saibaba,
and Verma (`arXiv:2511.03598`) under standard Lean axioms:

- `formalTTSumRank`, `formalTTSum`, `eval_formalTTSum`: block-diagonal formal sum of an
  `s`-summand TT family with interior bond ranks `∑ i, r i k`.
- `maxTTSummandBondRank`, `maxTTSummandRank`: modewise and global maximum interior summand rank
  `b_init^{(k)} = max_i r_k^{(i)}` and `r = max_{1≤j≤d-1, 1≤i≤s} r_j^{(i)}`
  (`algo/Adaptive_ttsum.tex:8, 23`, `main.tex:585`).
- `krpSuffixContraction_formalTTSum`, `krpInitialNormEst_formalTTSum`: linearity of right-to-left
  KRP partial contractions (`W_j^{sum}` stacks `W_j^{(i)}` vertically) and the mode-`1` initial
  norm estimator (`V(Y_1) * W_2^{sum} = ∑ i, V(X_1^{(i)}) * W_2^{(i)}`).
- `exists_adaptive_ttsum_unrepaired_index_mismatch`: explicit `d = 3`, `s = 2` counterexample to
  the `W_1^{(i)}` / `W_k^{(i)}` contraction-index typos in Algorithm 11
  (`algo/Adaptive_ttsum.tex:17, 25`).
- `generateResidualSketchTTSum`, `generateResidualSketchTTSum_eq`,
  `blockwise_nextCore_eq_mul_horizUnfold`, `ttRoundingRandOrthKRPAdaptiveSum`,
  `ttRoundingRandOrthKRPAdaptiveSum_eq_formalTTSum`,
  `isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptiveSum`,
  `ttRoundingRandOrthKRPAdaptiveSum_rank_le_sum`: Algorithms 10–11 with repaired expansion width
  `(colQ + b) - colW`, repaired contraction index `k + 1`, blockwise next-core update identity,
  equivalence to single-tensor adaptive rounding (`ttRoundingRandOrthKRPAdaptiveWith`) on
  `formalTTSum`, left-orthogonality, and interior rank bounds.
- `ttSumClassicalFlops`, `ttSumNaiveRandFlops`, `ttSumFusedKRPFlops`, and cubic/quadratic/linear
  scaling comparisons in the number of summands `s` (`main.tex:680-683`), plus a concrete
  `d = 3`, `s = 2` non-vacuity witness.

## Source correspondence

- `main.tex` lines 393–402, line 585, and
  lines 678–700.
- `algo/ResdSketching_ttsum.tex`,
  `algo/Adaptive_ttsum.tex`.

## Formalization Notes

- Algorithm 10 (`algo/ResdSketching_ttsum.tex:6`) writes `b - col(W_{k+1}^{(1)})` instead of
  `(col(Q) + b) - col(W_{k+1}^{(1)})` (same width-expansion discrepancy as Algorithm 5).
- Algorithm 11 (`algo/Adaptive_ttsum.tex:17, 25`) writes `W_1^{(i)}` instead of `W_2^{(i)}` in the
  initial norm sketch and `W_k^{(i)}` instead of `W_{k+1}^{(i)}` inside the `k`-loop;
  `exists_adaptive_ttsum_unrepaired_index_mismatch` proves the dimension mismatch for `d = 3`,
  `s = 2`, and `ttRoundingRandOrthKRPAdaptiveSum` uses the repaired index `k + 1`.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain Filter Asymptotics
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Formal TT sum and linearity of KRP partial contractions -/

section FormalTTSumAndLinearity

/-- Bond-rank profile of the formal block-diagonal sum of `s` TT decompositions with boundary
ranks `1`: `1` at `k = 0, d` and `∑ i : Fin s, r i k` on interior bonds `1 ≤ k ≤ d - 1`. -/
@[nolint defsWithUnderscore]
def formalTTSumRank {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) (k : Fin (d + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = d then 1 else ∑ i : Fin s, r i k

theorem formalTTSumRank_def {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    formalTTSumRank r k = if k.1 = 0 ∨ k.1 = d then 1 else ∑ i : Fin s, r i k := by rfl

@[simp, grind =] theorem formalTTSumRank_zero {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) :
    formalTTSumRank r 0 = 1 := by simp [formalTTSumRank]

@[simp, grind =] theorem formalTTSumRank_last {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) :
    formalTTSumRank r (Fin.last d) = 1 := by simp [formalTTSumRank]

theorem formalTTSumRank_interior {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) :
    formalTTSumRank r k = ∑ i : Fin s, r i k := by
  simp [formalTTSumRank, hk0, hkd]

instance instNeZeroFormalTTSumRankZero {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) :
    NeZero (formalTTSumRank r 0) :=
  ⟨by rw [formalTTSumRank_zero]; exact Nat.one_ne_zero⟩

instance instNeZeroFormalTTSumRankLast {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) :
    NeZero (formalTTSumRank r (Fin.last d)) :=
  ⟨by rw [formalTTSumRank_last]; exact Nat.one_ne_zero⟩

/-- Modewise maximum bond rank `max_{1 ≤ i ≤ s} r_j^{(i)}` (`algo/Adaptive_ttsum.tex:23`). -/
@[nolint defsWithUnderscore]
def maxTTSummandBondRank {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) (j : Fin (d + 1)) : ℕ :=
  Finset.univ.sup fun i : Fin s ↦ r i j

theorem maxTTSummandBondRank_def {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) (j : Fin (d + 1)) :
    maxTTSummandBondRank r j = Finset.univ.sup fun i : Fin s ↦ r i j := by rfl

theorem le_maxTTSummandBondRank {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) (i : Fin s)
    (j : Fin (d + 1)) :
    r i j ≤ maxTTSummandBondRank r j :=
  Finset.le_sup (f := fun t : Fin s ↦ r t j) (Finset.mem_univ i)

/-- Global maximum interior bond rank `max_{1 ≤ i ≤ s} max_{1 ≤ j ≤ d - 1} r_j^{(i)}` across
all summands (`algo/Adaptive_ttsum.tex:8`). -/
@[nolint defsWithUnderscore]
def maxTTSummandRank {s : ℕ} (d : ℕ) (r : Fin s → Fin (d + 1) → ℕ) : ℕ :=
  Finset.univ.sup fun i : Fin s ↦ maxCoreRank d (r i)

theorem maxTTSummandRank_def {s : ℕ} (d : ℕ) (r : Fin s → Fin (d + 1) → ℕ) :
    maxTTSummandRank d r = Finset.univ.sup fun i : Fin s ↦ maxCoreRank d (r i) := by rfl

theorem maxTTSummandBondRank_le_maxTTSummandRank {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ)
    {j : Fin (d + 1)} (hj0 : 0 < j.1) (hjd : j.1 < d) :
    maxTTSummandBondRank r j ≤ maxTTSummandRank d r :=
  Finset.sup_le fun i _ ↦ (le_maxCoreRank (r i) hj0 hjd).trans
    (Finset.le_sup (f := fun t : Fin s ↦ maxCoreRank d (r t)) (Finset.mem_univ i))

theorem maxTTSummandRank_le_formalTTSumRank {s d : ℕ} (r : Fin s → Fin (d + 1) → ℕ) :
    maxTTSummandRank d r ≤ maxCoreRank d (formalTTSumRank r) := by
  refine Finset.sup_le fun i _ ↦ ?_
  rw [maxCoreRank_le_iff]
  intro j hj0 hjd
  exact (Finset.single_le_sum (fun t _ ↦ Nat.zero_le (r t j)) (Finset.mem_univ i)).trans
    (by
      rw [← formalTTSumRank_interior r hj0.ne' hjd.ne]
      exact le_maxCoreRank (formalTTSumRank r) hj0 hjd)

/-- Formal block-diagonal sum of `s` TT decompositions `X i` with boundary ranks `r i 0 = 1` and
`r i (Fin.last d) = 1` (`main.tex:395, 680`). -/
@[nolint defsWithUnderscore]
def formalTTSum {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1) :
    TTDecomposition d n (formalTTSumRank r) ℝ where
  cores p α x β :=
    if hp0 : p.1 = 0 then
      if hpd : p.1 + 1 = d then
        ∑ j : Fin s, (X j).cores p
          (Fin.cast ((congr_arg (r j) (Fin.ext hp0)).trans (hr0 j)).symm ⟨0, Nat.zero_lt_one⟩) x
          (Fin.cast ((congr_arg (r j) (Fin.ext hpd)).trans (hrd j)).symm ⟨0, Nat.zero_lt_one⟩)
      else
        let ⟨i, β'⟩ := finSigmaFinEquiv.symm
          (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)) β)
        (X i).cores p
          (Fin.cast ((congr_arg (r i) (Fin.ext hp0)).trans (hr0 i)).symm ⟨0, Nat.zero_lt_one⟩) x
          β'
    else if hpd : p.1 + 1 = d then
      let ⟨i, α'⟩ := finSigmaFinEquiv.symm
        (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)) α)
      (X i).cores p α' x
        (Fin.cast ((congr_arg (r i) (Fin.ext (by dsimp; omega))).trans (hrd i)).symm
          ⟨0, Nat.zero_lt_one⟩)
    else
      let ⟨i, α'⟩ := finSigmaFinEquiv.symm
        (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)) α)
      let ⟨j, β'⟩ := finSigmaFinEquiv.symm
        (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)) β)
      if hij : i = j then
        (X i).cores p α' x (hij ▸ β')
      else 0

private lemma formalTTSum_cores_zero_lt {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (α : Fin (formalTTSumRank r (⟨0, Nat.zero_lt_of_lt hd⟩ : Fin d).castSucc))
    (x : Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩)) (i : Fin s) (β' : Fin (r i ⟨1, by omega⟩)) :
    (formalTTSum X hr0 hrd).cores ⟨0, Nat.zero_lt_of_lt hd⟩ α x
        (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero 0) (by dsimp; omega)).symm
          (finSigmaFinEquiv ⟨i, β'⟩)) =
      (X i).cores ⟨0, Nat.zero_lt_of_lt hd⟩
        (Fin.cast (hr0 i).symm ⟨0, Nat.zero_lt_one⟩) x β' := by
  dsimp only [formalTTSum]
  have h1d : ¬ ((⟨0, Nat.zero_lt_of_lt hd⟩ : Fin d).1 + 1 = d) := by dsimp; omega
  simp only [↓reduceDIte, h1d]
  have hcast : Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega))
      (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero 0) (by dsimp; omega)).symm
        (finSigmaFinEquiv ⟨i, β'⟩)) = finSigmaFinEquiv ⟨i, β'⟩ := Fin.ext rfl
  rw [hcast, finSigmaFinEquiv.symm_apply_apply]

private lemma formalTTSum_cores_zero_eq {s : ℕ} {n : Fin 1 → ℕ} {r : Fin s → Fin 2 → ℕ}
    (X : ∀ i : Fin s, TTDecomposition 1 n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last 1) = 1)
    (α : Fin (formalTTSumRank r (0 : Fin 1).castSucc)) (x : Fin (n 0))
    (β : Fin (formalTTSumRank r (0 : Fin 1).succ)) :
    (formalTTSum X hr0 hrd).cores 0 α x β =
      ∑ j : Fin s, (X j).cores 0 (Fin.cast (hr0 j).symm ⟨0, Nat.zero_lt_one⟩) x
        (Fin.cast (hrd j).symm ⟨0, Nat.zero_lt_one⟩) := by
  dsimp only [formalTTSum]
  simp only [Fin.val_zero, ↓reduceDIte]

private lemma formalTTSum_cores_interior {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (p : Fin d) (hp0 : p.1 ≠ 0) (hpd : p.1 + 1 ≠ d) (x : Fin (n p))
    (i j : Fin s) (α' : Fin (r i p.castSucc)) (β' : Fin (r j p.succ)) :
    (formalTTSum X hr0 hrd).cores p
        (Fin.cast (formalTTSumRank_interior r hp0 (by dsimp; omega)).symm
          (finSigmaFinEquiv ⟨i, α'⟩)) x
        (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero _) hpd).symm
          (finSigmaFinEquiv ⟨j, β'⟩)) =
      if hij : i = j then (X i).cores p α' x (hij ▸ β') else 0 := by
  dsimp only [formalTTSum]
  simp only [hp0, ↓reduceDIte, hpd]
  have hca : Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega))
      (Fin.cast (formalTTSumRank_interior r hp0 (by dsimp; omega)).symm
        (finSigmaFinEquiv ⟨i, α'⟩)) = finSigmaFinEquiv ⟨i, α'⟩ := Fin.ext rfl
  have hcb : Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega))
      (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero _) hpd).symm
        (finSigmaFinEquiv ⟨j, β'⟩)) = finSigmaFinEquiv ⟨j, β'⟩ := Fin.ext rfl
  rw [hca, hcb, finSigmaFinEquiv.symm_apply_apply, finSigmaFinEquiv.symm_apply_apply]

private lemma formalTTSum_cores_last {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (p : Fin d) (hp0 : p.1 ≠ 0) (hpd : p.1 + 1 = d) (x : Fin (n p))
    (i : Fin s) (α' : Fin (r i p.castSucc)) (β : Fin (formalTTSumRank r p.succ)) :
    (formalTTSum X hr0 hrd).cores p
        (Fin.cast (formalTTSumRank_interior r hp0 (by dsimp; omega)).symm
          (finSigmaFinEquiv ⟨i, α'⟩)) x β =
      (X i).cores p α' x
        (Fin.cast ((congr_arg (r i) (Fin.ext (by dsimp; omega))).trans (hrd i)).symm
          ⟨0, Nat.zero_lt_one⟩) := by
  dsimp only [formalTTSum]
  simp only [hp0, ↓reduceDIte, hpd]
  have hca : Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega))
      (Fin.cast (formalTTSumRank_interior r hp0 (by dsimp; omega)).symm
        (finSigmaFinEquiv ⟨i, α'⟩)) = finSigmaFinEquiv ⟨i, α'⟩ := Fin.ext rfl
  rw [hca, finSigmaFinEquiv.symm_apply_apply]

/-- **Formal TT-Sum Evaluation (`main.tex:395, 680`)**: whenever `0 < d` and every summand has
boundary ranks `1`, `(formalTTSum X hr0 hrd).eval = ∑ i : Fin s, (X i).eval`. -/
theorem eval_formalTTSum {s d : ℕ} (hd : 0 < d) {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    [∀ i, NeZero (r i 0)] [∀ i, NeZero (r i (Fin.last d))]
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1) :
    (formalTTSum X hr0 hrd).eval = ∑ i : Fin s, (X i).eval := by
  ext I
  rw [Finset.sum_apply, (formalTTSum X hr0 hrd).eval_def]
  have hprefix_lt : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d) (i : Fin s)
      (α₀ : Fin (formalTTSumRank r ⟨0, Nat.zero_lt_succ d⟩))
      (α₁ : Fin (r i ⟨0, Nat.zero_lt_succ d⟩))
      (β' : Fin (r i ⟨k, by omega⟩)),
      (formalTTSum X hr0 hrd).prefixMat k hkd.le I α₀
          (Fin.cast (formalTTSumRank_interior r hk0.ne' hkd.ne).symm (finSigmaFinEquiv ⟨i, β'⟩)) =
        (X i).prefixMat k hkd.le I α₁ β' := by
    intro k
    induction k with
    | zero => intro hk0; exact absurd hk0 (lt_irrefl 0)
    | succ k ih =>
      intro _ hkd i α₀ α₁ β'
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, TTDecomposition.prefixMat_succ,
        Matrix.mul_apply]
      by_cases hk0 : k = 0
      · subst hk0
        rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
        rw [Finset.sum_eq_single α₀]
        · rw [Finset.sum_eq_single α₁]
          · simp only [Matrix.one_apply_eq, one_mul, TTDecomposition.slice_apply]
            have hc := formalTTSum_cores_zero_lt X hr0 hrd hkd α₀ (I ⟨0, by omega⟩) i β'
            have hα₁ : α₁ = Fin.cast (hr0 i).symm ⟨0, Nat.zero_lt_one⟩ := by
              apply Fin.ext
              have hlt := α₁.2
              have h1 : r i ⟨0, Nat.zero_lt_succ d⟩ = 1 := hr0 i
              dsimp; omega
            rw [hα₁]
            exact hc
          · intro y _ hy
            rw [Matrix.one_apply_ne hy.symm, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro x _ hx
          rw [Matrix.one_apply_ne hx.symm, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hk_lt : k < d := by omega
        let ec : (Σ j : Fin s, Fin (r j ⟨k, by omega⟩)) ≃ Fin (formalTTSumRank r ⟨k, by omega⟩) :=
          finSigmaFinEquiv.trans (finCongr (formalTTSumRank_interior r hk_pos.ne' hk_lt.ne).symm)
        rw [← ec.sum_comp, Fintype.sum_sigma]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun α' _ ↦ ?_
          have hp := ih hk_pos hk_lt i α₀ α₁ α'
          simp only [ec, Equiv.trans_apply, finCongr_apply, TTDecomposition.slice_apply]
          have hc := formalTTSum_cores_interior X hr0 hrd ⟨k, hk_lt⟩ hk0 (by dsimp; omega)
            (I ⟨k, hk_lt⟩) i i α' β'
          simp only [↓reduceDIte] at hc
          exact congr_arg₂ (· * ·) hp hc
        · intro j _ hj
          refine Finset.sum_eq_zero fun α' _ ↦ ?_
          simp only [ec, Equiv.trans_apply, finCongr_apply, TTDecomposition.slice_apply]
          have hc := formalTTSum_cores_interior X hr0 hrd ⟨k, hk_lt⟩ hk0 (by dsimp; omega)
            (I ⟨k, hk_lt⟩) j i α' β'
          simp only [hj, ↓reduceDIte] at hc
          rw [hc, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  by_cases hd1 : d = 1
  · subst hd1
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
      TTDecomposition.slice_apply]
    have h0eq := formalTTSum_cores_zero_eq X hr0 hrd
      ⟨0, NeZero.pos (formalTTSumRank r 0)⟩ (I ⟨0, Nat.zero_lt_one⟩)
      ⟨0, NeZero.pos (formalTTSumRank r (Fin.last 1))⟩
    have h0eq' : (formalTTSum X hr0 hrd).cores ⟨0, Nat.zero_lt_one⟩
        ⟨0, NeZero.pos (formalTTSumRank r 0)⟩
        (I ⟨0, Nat.zero_lt_one⟩) ⟨0, NeZero.pos (formalTTSumRank r (Fin.last 1))⟩ =
        ∑ j : Fin s, (X j).cores 0 (Fin.cast (hr0 j).symm ⟨0, Nat.zero_lt_one⟩) (I 0)
          (Fin.cast (hrd j).symm ⟨0, Nat.zero_lt_one⟩) := by
      exact h0eq
    rw [h0eq']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(X i).eval_def, (X i).prefixMat_succ, (X i).prefixMat_zero, Matrix.one_mul,
      TTDecomposition.slice_apply]
    congr 1
  · obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    subst hm
    have hm_pos : 0 < m := by omega
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    let ec : (Σ j : Fin s, Fin (r j ⟨m, by omega⟩)) ≃ Fin (formalTTSumRank r ⟨m, by omega⟩) :=
      finSigmaFinEquiv.trans
        (finCongr (formalTTSumRank_interior r hm_pos.ne' (Nat.lt_succ_self m).ne).symm)
    rw [← ec.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(X i).eval_def, (X i).prefixMat_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    simp only [ec, Equiv.trans_apply, finCongr_apply, TTDecomposition.slice_apply]
    have hp := hprefix_lt m hm_pos (Nat.lt_succ_self m) i
      ⟨0, NeZero.pos (formalTTSumRank r 0)⟩ ⟨0, NeZero.pos (r i 0)⟩ α'
    have hc := formalTTSum_cores_last X hr0 hrd ⟨m, Nat.lt_succ_self m⟩ hm_pos.ne'
      (by dsimp) (I ⟨m, Nat.lt_succ_self m⟩) i α'
      ⟨0, NeZero.pos (formalTTSumRank r (Fin.last (m + 1)))⟩
    have hcore_eq : (formalTTSum X hr0 hrd).cores ⟨m, Nat.lt_succ_self m⟩
          (Fin.cast (formalTTSumRank_interior r hm_pos.ne' (Nat.lt_succ_self m).ne).symm
            (finSigmaFinEquiv ⟨i, α'⟩)) (I ⟨m, Nat.lt_succ_self m⟩)
          ⟨0, NeZero.pos (formalTTSumRank r (Fin.last (m + 1)))⟩ =
        (X i).cores ⟨m, Nat.lt_succ_self m⟩ α' (I ⟨m, Nat.lt_succ_self m⟩)
          ⟨0, NeZero.pos (r i (Fin.last (m + 1)))⟩ := by
      rw [hc]
      congr 1
    exact congr_arg₂ (· * ·) hp hcore_eq

private lemma suffixHorizUnfold_formalTTSum {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1) :
    ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d) (i : Fin s) (α' : Fin (r i ⟨k, by omega⟩))
      (I₂ : TTSuffixIdx n k),
      suffixHorizUnfold (formalTTSum X hr0 hrd) k hkd.le
          (Fin.cast (formalTTSumRank_interior r hk0.ne' hkd.ne).symm (finSigmaFinEquiv ⟨i, α'⟩))
          I₂ =
        suffixHorizUnfold (X i) k hkd.le α' I₂ := by
  intro k
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero => intro _ hkd; omega
  | succ m ih =>
    intro hk0 hkd i α' I₂
    rw [suffixHorizUnfold_eq_mul_kronecker _ k hkd, suffixHorizUnfold_eq_mul_kronecker (X i) k hkd]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply,
      Matrix.one_apply]
    by_cases hkd1 : k + 1 = d
    · have hsum_one : formalTTSumRank r ⟨k + 1, by omega⟩ = 1 := by
        simp [formalTTSumRank, hkd1]
      have hri1 : r i ⟨k + 1, by omega⟩ = 1 :=
        (congr_arg (r i) (Fin.ext hkd1)).trans (hrd i)
      let ec1 : Fin 1 ≃ Fin (formalTTSumRank r ⟨k + 1, by omega⟩) := finCongr hsum_one.symm
      let ec2 : Fin 1 ≃ Fin (r i ⟨k + 1, by omega⟩) := finCongr hri1.symm
      rw [← ec1.sum_comp, ← ec2.sum_comp, Fin.sum_univ_one, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun s_k _ ↦ ?_
      simp only [ec1, ec2, finCongr_apply, horizUnfold_apply]
      have hc := formalTTSum_cores_last X hr0 hrd ⟨k, hkd⟩ hk0.ne' hkd1 s_k i α'
        (Fin.cast hsum_one.symm (0 : Fin 1))
      have hcore_eq : (formalTTSum X hr0 hrd).cores ⟨k, hkd⟩
            (Fin.cast (formalTTSumRank_interior r hk0.ne' hkd.ne).symm
              (finSigmaFinEquiv ⟨i, α'⟩)) s_k (Fin.cast hsum_one.symm 0) =
          (X i).cores ⟨k, hkd⟩ α' s_k (Fin.cast hri1.symm 0) := by
        rw [hc]
        congr 1
      have hsuf0 : suffixHorizUnfold (formalTTSum X hr0 hrd) (k + 1) hkd
            (Fin.cast hsum_one.symm 0) ((suffixIdxConsEquiv n k hkd) I₂).1 =
          suffixHorizUnfold (X i) (k + 1) hkd
            (Fin.cast hri1.symm 0) ((suffixIdxConsEquiv n k hkd) I₂).1 := by
        subst hkd1
        simp [suffixHorizUnfold_last]
      exact congr_arg₂ (· * ·) hcore_eq (congr_arg₂ (· * ·) hsuf0 rfl)
    · have hk1_lt : k + 1 < d := by omega
      let ec : (Σ j : Fin s, Fin (r j ⟨k + 1, by omega⟩)) ≃
          Fin (formalTTSumRank r ⟨k + 1, by omega⟩) :=
        finSigmaFinEquiv.trans
          (finCongr (formalTTSumRank_interior r (Nat.succ_ne_zero k) hk1_lt.ne).symm)
      rw [← ec.sum_comp, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun β' _ ↦ Finset.sum_congr rfl fun s_k _ ↦ ?_
        simp only [ec, Equiv.trans_apply, finCongr_apply, horizUnfold_apply]
        have hc := formalTTSum_cores_interior X hr0 hrd ⟨k, hkd⟩ hk0.ne' hkd1 s_k i i α' β'
        simp only [↓reduceDIte] at hc
        have hsuf := ih (k + 1) (by omega) (Nat.succ_pos k) hk1_lt i β'
          ((suffixIdxConsEquiv n k hkd) I₂).1
        exact congr_arg₂ (· * ·) hc (congr_arg₂ (· * ·) hsuf rfl)
      · intro j _ hj
        refine Finset.sum_eq_zero fun β' _ ↦ Finset.sum_eq_zero fun s_k _ ↦ ?_
        simp only [ec, Equiv.trans_apply, finCongr_apply, horizUnfold_apply, id_eq]
        have hc := formalTTSum_cores_interior X hr0 hrd ⟨k, hkd⟩ hk0.ne' hkd1 s_k i j α' β'
        simp only [hj.symm, ↓reduceDIte] at hc
        rw [hc, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Linearity of KRP Suffix Partial Contractions (`main.tex:396-397, 682`)**:
for any interior bond `0 < k < d`, the KRP partial contraction `W_k` of `formalTTSum X hr0 hrd`
equals the vertical stack over `i : Fin s` of `krpSuffixContraction (X i) k _ Ω`
(reindexed along `finSigmaFinEquiv`). -/
theorem krpSuffixContraction_formalTTSum {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (k : ℕ) (hk0 : 0 < k) (hkd : k < d) {ℓ : ℕ}
    (Ω : ∀ t : Fin (d - k), Matrix (Fin (n ⟨k + t.1, by omega⟩)) (Fin ℓ) ℝ)
    (i : Fin s) (α' : Fin (r i ⟨k, by omega⟩)) (c : Fin ℓ) :
    krpSuffixContraction (formalTTSum X hr0 hrd) k hkd.le Ω
        (Fin.cast (formalTTSumRank_interior r hk0.ne' hkd.ne).symm (finSigmaFinEquiv ⟨i, α'⟩))
        c =
      krpSuffixContraction (X i) k hkd.le Ω α' c := by
  simp only [krpSuffixContraction_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [suffixHorizUnfold_formalTTSum X hr0 hrd k hk0 hkd i α' idx]

/-- **Mode-`1` Initial Norm Estimator Linearity (`main.tex:397, 682`, Algorithm 11 Line 17)**:
with repaired contraction index `k = 2` (`W_2`), the sketch `V(Y_1) * W_2^{sum}` equals the sum
`∑ i, V(X_1^{(i)}) * W_2^{(i)}`, so `krpInitialNormEst` of `formalTTSum` equals
`‖∑ i, V(X_1^{(i)}) * W_2^{(i)}‖_F / √ℓ`. -/
theorem krpInitialNormEst_formalTTSum {s d : ℕ} (hd : 1 < d) {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1) {ℓ : ℕ}
    (Ω : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin ℓ) ℝ) :
    (coreVertUnfold (formalTTSum X hr0 hrd) 0 (Nat.zero_lt_of_lt hd)).submatrix
          (Equiv.prodCongr (Equiv.refl (Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩)))
            (finCongr ((congr_arg (formalTTSumRank r)
              (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
                Fin (d + 1)).1 = 0 from rfl))).trans (formalTTSumRank_zero r))).symm) id *
        (krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω).submatrix
          (finCongr (congr_arg (formalTTSumRank r)
            (Fin.ext (show (⟨1, by omega⟩ : Fin (d + 1)).1 = 1 from rfl)))) id =
      ∑ i : Fin s,
        (coreVertUnfold (X i) 0 (Nat.zero_lt_of_lt hd)).submatrix
          (Equiv.prodCongr (Equiv.refl (Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩)))
            (finCongr ((congr_arg (r i)
              (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
                Fin (d + 1)).1 = 0 from rfl))).trans (hr0 i))).symm) id *
          (krpSuffixContraction (X i) 1 hd.le Ω).submatrix
            (finCongr (congr_arg (r i)
              (Fin.ext (show (⟨1, by omega⟩ : Fin (d + 1)).1 = 1 from rfl)))) id := by
  ext ⟨x, α⟩ c
  simp only [Matrix.mul_apply, Matrix.sum_apply, submatrix_apply, id_eq, Equiv.prodCongr_apply,
    finCongr_apply]
  let ec : (Σ i : Fin s, Fin (r i ⟨1, by omega⟩)) ≃ Fin (formalTTSumRank r ⟨1, by omega⟩) :=
    finSigmaFinEquiv.trans
      (finCongr (formalTTSumRank_interior r Nat.one_ne_zero (by dsimp; omega)).symm)
  rw [← ec.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  simp only [ec, Equiv.trans_apply, finCongr_apply, vertUnfold_apply]
  have hc := formalTTSum_cores_zero_lt X hr0 hrd hd
    (Fin.cast ((congr_arg (formalTTSumRank r)
      (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
        Fin (d + 1)).1 = 0 from rfl))).trans (formalTTSumRank_zero r)).symm α) x i β'
  have hw := krpSuffixContraction_formalTTSum X hr0 hrd 1 Nat.one_pos hd Ω i β' c
  have h0_eq : (Fin.cast (hr0 i).symm ⟨0, Nat.zero_lt_one⟩ :
      Fin (r i (⟨0, Nat.zero_lt_of_lt hd⟩ : Fin d).castSucc)) =
      Fin.cast ((congr_arg (r i) (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
        Fin (d + 1)).1 = 0 from rfl))).trans (hr0 i)).symm α := by
    apply Fin.ext
    have hα : α.1 = 0 := by have := α.2; omega
    exact hα.symm
  have hL : (formalTTSum X hr0 hrd).cores ⟨0, Nat.zero_lt_of_lt hd⟩
        (Fin.cast ((congr_arg (formalTTSumRank r)
          (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
            Fin (d + 1)).1 = 0 from rfl))).trans (formalTTSumRank_zero r)).symm α) x
        (Fin.cast (formalTTSumRank_interior r Nat.one_ne_zero (by dsimp; omega)).symm
          (finSigmaFinEquiv ⟨i, β'⟩)) =
      (X i).cores ⟨0, Nat.zero_lt_of_lt hd⟩
        (Fin.cast ((congr_arg (r i)
          (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
            Fin (d + 1)).1 = 0 from rfl))).trans (hr0 i)).symm α) x β' := by
    rw [hc, h0_eq]
  have hR : krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω
        (Fin.cast (congr_arg (formalTTSumRank r)
          (Fin.ext (show (⟨1, by omega⟩ : Fin (d + 1)).1 = 1 from rfl)))
          (Fin.cast (formalTTSumRank_interior r Nat.one_ne_zero (by dsimp; omega)).symm
            (finSigmaFinEquiv ⟨i, β'⟩))) c =
      krpSuffixContraction (X i) 1 hd.le Ω
        (Fin.cast (congr_arg (r i)
          (Fin.ext (show (⟨1, by omega⟩ : Fin (d + 1)).1 = 1 from rfl))) β') c := by
    have ha : Fin.cast (congr_arg (formalTTSumRank r)
          (Fin.ext (show (⟨1, by omega⟩ : Fin (d + 1)).1 = 1 from rfl)))
          (Fin.cast (formalTTSumRank_interior r Nat.one_ne_zero (by dsimp; omega)).symm
            (finSigmaFinEquiv ⟨i, β'⟩)) =
        Fin.cast (formalTTSumRank_interior r Nat.one_ne_zero (by dsimp; omega)).symm
          (finSigmaFinEquiv ⟨i, β'⟩) := Fin.ext rfl
    have hb : Fin.cast (congr_arg (r i)
          (Fin.ext (show (⟨1, by omega⟩ : Fin (d + 1)).1 = 1 from rfl))) β' = β' := Fin.ext rfl
    rw [ha, hb, hw]
  exact congr_arg₂ (· * ·) hL hR

end FormalTTSumAndLinearity

/-! ### 2. Appendix D index discrepancy counterexample and Algorithms 10–11 -/

section Algorithms10And11

/-- **Appendix D Index Discrepancy Counterexample (`algo/Adaptive_ttsum.tex:17, 25`)**:
in `algo/Adaptive_ttsum.tex`, Line 17 uses `W_1^{(i)}` instead of `W_2^{(i)}` and Line 25 uses
`W_k^{(i)}` instead of `W_{k+1}^{(i)}`. For `d = 3`, `s = 2` with rank profiles `![1, 2, 3, 1]`
and `![1, 2, 4, 1]`:
- `W_1^{(i)}` has `r_0^{(i)} = 1` row (`∑ i, r_0^{(i)} = 2`), whereas `V(Y_1)` has
  `∑ i, r_1^{(i)} = 4` columns (`2 ≠ 4`), and
- at `k = 2` (`0`-based `k = 1`), `W_k^{(i)} = W_2^{(i)}` has `∑ i, r_1^{(i)} = 4` rows,
  whereas `V(Y_2)` has `∑ i, r_2^{(i)} = 7` columns (`4 ≠ 7`), while repaired `W_{k+1}^{(i)}`
  matches `V(Y_k)` and Algorithm 10 (`algo/ResdSketching_ttsum.tex`). -/
theorem exists_adaptive_ttsum_unrepaired_index_mismatch :
    ∃ (r : Fin 2 → Fin 4 → ℕ),
      (∀ i, r i 0 = 1) ∧ (∀ i, r i (Fin.last 3) = 1) ∧
      (∑ i : Fin 2, r i 0) ≠ (∑ i : Fin 2, r i ⟨1, by decide⟩) ∧
      (∑ i : Fin 2, r i ⟨1, by decide⟩) ≠ (∑ i : Fin 2, r i ⟨2, by decide⟩) ∧
      (∑ i : Fin 2, r i ⟨1, by decide⟩) = formalTTSumRank r ⟨1, by decide⟩ ∧
      (∑ i : Fin 2, r i ⟨2, by decide⟩) = formalTTSumRank r ⟨2, by decide⟩ := by
  let r : Fin 2 → Fin 4 → ℕ := fun i ↦ if i = 0 then ![1, 2, 3, 1] else ![1, 2, 4, 1]
  refine ⟨r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · decide
  · decide
  · simp [formalTTSumRank, Fin.sum_univ_two, r]
  · simp [formalTTSumRank, Fin.sum_univ_two, r]

/-- **Algorithm 10 (`generateResidualSketchTTSum`)**:
expands each summand's KRP partial contractions `{W_j^{(i)}}_{j=k+1}^d` by `(colQ + b) - colW`
fresh columns when `colW < colQ + b` (repaired from `b - colW`), stacks `W_{k+1}^{(i)}(:, colQ :
colQ + b)` vertically via `finSigmaFinEquiv`, multiplies by `Z`, and orthogonalizes
`S - Q * (Qᵀ * S)`. -/
@[nolint defsWithUnderscore]
def generateResidualSketchTTSum {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    {m : Type*} [Fintype m]
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (k : ℕ) (hk : k + 1 < d)
    (Z : Matrix m (Fin (formalTTSumRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) ℝ)
    {colQ colW : ℕ} (Q : Matrix m (Fin colQ) ℝ)
    (W : ∀ i : Fin s, ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (r i ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (b : ℕ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    Matrix m (Fin b) ℝ ×
      (∀ i : Fin s, ∀ t : Fin (d - (k + 1)),
        Matrix (Fin (r i ⟨k + 1 + t.1, by omega⟩)) (Fin (resdSketchWidth colW colQ b)) ℝ) :=
  let W' : ∀ i : Fin s, ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (r i ⟨k + 1 + t.1, by omega⟩)) (Fin (resdSketchWidth colW colQ b)) ℝ :=
    fun i ↦ expandKRPContractions (X i) k hk (W i) Ω_new
  let W_stack : Matrix (Fin (formalTTSumRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) (Fin b) ℝ :=
    of fun α j ↦
      let ⟨i, α'⟩ := finSigmaFinEquiv.symm
        (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)) α)
      let W_k1 : Matrix (Fin (r i ⟨k + 1, Nat.lt_succ_of_lt hk⟩))
          (Fin (resdSketchWidth colW colQ b)) ℝ :=
        (W' i ⟨0, Nat.zero_lt_sub_of_lt hk⟩).submatrix
          (finCongr (congr_arg (r i) (Fin.ext (Nat.add_zero (k + 1))))) id
      sliceCols W_k1 colQ b (Nat.le_max_right _ _) α' j
  (residualSketch Z Q W_stack, W')

/-- Vertical block combination of summand KRP partial contractions `W^{(i)}_t` across `i : Fin s`.
-/
@[nolint defsWithUnderscore]
noncomputable def combineTTSumContractions {s d : ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    {k : ℕ} (hk : k + 1 < d) {colW : ℕ}
    (W : ∀ i : Fin s, ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (r i ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ) :
    ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (formalTTSumRank r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ :=
  fun t ↦ of fun α c ↦
    let ⟨i, α'⟩ := finSigmaFinEquiv.symm
      (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)) α)
    W i t α' c

private lemma combineTTSumContractions_expand {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (k : ℕ) (hk : k + 1 < d) {colW colQ b : ℕ}
    (W : ∀ i : Fin s, ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (r i ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    combineTTSumContractions hk (fun i ↦ expandKRPContractions (X i) k hk (W i) Ω_new) =
      expandKRPContractions (formalTTSum X hr0 hrd) k hk
        (combineTTSumContractions hk W) Ω_new := by
  ext t α c
  simp only [combineTTSumContractions, expandKRPContractions_def]
  split_ifs with hlt
  · simp only [of_apply, submatrix_apply, id_eq]
    refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_)
      (finCongr (by rw [resdSketchWidth_def]; omega) c)
    · rw [appendCols_castAdd, appendCols_castAdd]; rfl
    · rw [appendCols_natAdd, appendCols_natAdd]
      let p := finSigmaFinEquiv.symm
        (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)) α)
      have hα : α = Fin.cast (formalTTSumRank_interior r (by dsimp; omega)
          (by dsimp; omega)).symm (finSigmaFinEquiv p) := by
        apply Fin.ext
        have h := congr_arg Fin.val (finSigmaFinEquiv.apply_symm_apply
          (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)) α))
        exact h.symm
      rw [hα]
      have hkpos : 0 < k + 1 + t.1 := Nat.add_pos_left (Nat.succ_pos k) t.1
      simp only [krpSuffixContraction_apply, submatrix_apply, id_eq]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hsuf : suffixHorizUnfold (X p.1) (k + 1 + t.1) (by omega) p.2 idx =
          suffixHorizUnfold (formalTTSum X hr0 hrd) (k + 1 + t.1) (by omega)
            (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)).symm
              (finSigmaFinEquiv p)) idx :=
        (suffixHorizUnfold_formalTTSum X hr0 hrd (k + 1 + t.1) hkpos (by omega) p.1 p.2 idx).symm
      have hsym : finSigmaFinEquiv.symm
          (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega))
            (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)).symm
              (finSigmaFinEquiv p))) = p := by
        have hc : Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega))
            (Fin.cast (formalTTSumRank_interior r (by dsimp; omega) (by dsimp; omega)).symm
              (finSigmaFinEquiv p)) = finSigmaFinEquiv p := Fin.ext rfl
        rw [hc, finSigmaFinEquiv.symm_apply_apply]
      rw [hsym]
      exact congr_arg₂ (· * ·) hsuf rfl
  · rfl

private lemma finSigmaFinEquiv_symm_cast_idx {s : ℕ} {α : Type*} (f : Fin s → α → ℕ)
    {a b : α} (hab : a = b) (x : Fin (∑ i : Fin s, f i a)) :
    (finSigmaFinEquiv.symm (Fin.cast (congr_arg (fun t ↦ ∑ i : Fin s, f i t) hab) x)).1 =
      (finSigmaFinEquiv.symm x).1 ∧
    ((finSigmaFinEquiv.symm (Fin.cast (congr_arg (fun t ↦ ∑ i : Fin s, f i t) hab) x)).2 : ℕ) =
      (finSigmaFinEquiv.symm x).2 := by
  subst hab
  exact ⟨rfl, rfl⟩

/-- **Algorithm 10 Equivalence to Single-Tensor Algorithm 5**:
`generateResidualSketchTTSum` produces the exact same residual sketch matrix and combined
expanded KRP partial contractions as `generateResidualSketch` on `formalTTSum X hr0 hrd`. -/
theorem generateResidualSketchTTSum_eq {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    {m : Type*} [Fintype m]
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (k : ℕ) (hk : k + 1 < d)
    (Z : Matrix m (Fin (formalTTSumRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) ℝ)
    {colQ colW : ℕ} (Q : Matrix m (Fin colQ) ℝ)
    (W : ∀ i : Fin s, ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (r i ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (b : ℕ)
    (Ω_new : ∀ t : Fin (d - (k + 1)),
      Matrix (Fin (n ⟨k + 1 + t.1, by omega⟩)) (Fin ((colQ + b) - colW)) ℝ) :
    (generateResidualSketchTTSum X k hk Z Q W b Ω_new).1 =
      (generateResidualSketch (formalTTSum X hr0 hrd) k hk Z Q
        (combineTTSumContractions hk W) b Ω_new).1 ∧
    combineTTSumContractions hk (generateResidualSketchTTSum X k hk Z Q W b Ω_new).2 =
      (generateResidualSketch (formalTTSum X hr0 hrd) k hk Z Q
        (combineTTSumContractions hk W) b Ω_new).2 := by
  have hsnd := combineTTSumContractions_expand X hr0 hrd k hk W Ω_new
  refine ⟨?_, ?_⟩
  · rw [generateResidualSketch_def]
    dsimp only [generateResidualSketchTTSum]
    congr 1
    ext α j
    simp only [of_apply, sliceCols_apply, submatrix_apply, id_eq, finCongr_apply]
    have hidx_k1 : (⟨k + 1 + 0, by omega⟩ : Fin (d + 1)) =
        ⟨k + 1, Nat.lt_succ_of_lt hk⟩ := Fin.ext (Nat.add_zero (k + 1))
    have hcol := congr_fun (congr_fun (congr_fun hsnd ⟨0, Nat.zero_lt_sub_of_lt hk⟩)
      (Fin.cast (congr_arg (formalTTSumRank r) hidx_k1.symm) α))
      ⟨colQ + j.1, by rw [resdSketchWidth_def]; omega⟩
    rw [← hcol]
    simp only [combineTTSumContractions, of_apply]
    have hk_ne1 : (⟨k + 1 + 0, by omega⟩ : Fin (d + 1)).1 ≠ 0 := by dsimp; omega
    have hk_ne2 : (⟨k + 1 + 0, by omega⟩ : Fin (d + 1)).1 ≠ d := by dsimp; omega
    have hcast_eq : Fin.cast (formalTTSumRank_interior r hk_ne1 hk_ne2)
        (Fin.cast (congr_arg (formalTTSumRank r) hidx_k1.symm) α) =
        Fin.cast (congr_arg (fun t ↦ ∑ i : Fin s, r i t) hidx_k1.symm)
          (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)) α) :=
      Fin.ext rfl
    rw [hcast_eq]
    have hf := finSigmaFinEquiv_symm_cast_idx (fun i t ↦ r i t) hidx_k1.symm
      (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)) α)
    set pL := finSigmaFinEquiv.symm
      (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)) α)
    set pR := finSigmaFinEquiv.symm
      (Fin.cast (congr_arg (fun t ↦ ∑ i : Fin s, r i t) hidx_k1.symm)
        (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)) α))
    have hi : pR.1 = pL.1 := hf.1
    have hv : (pR.2 : ℕ) = pL.2 := hf.2
    clear hcol hcast_eq hf
    have hpi : ∀ (j₁ j₂ : Fin s) (hj : j₁ = j₂)
        (αL : Fin (r j₁ ⟨k + 1, Nat.lt_succ_of_lt hk⟩))
        (αR : Fin (r j₂ ⟨k + 1 + 0, by omega⟩)) (hv' : (αR : ℕ) = αL),
        expandKRPContractions (X j₁) k hk (W j₁) Ω_new ⟨0, Nat.zero_lt_sub_of_lt hk⟩
            (Fin.cast (congr_arg (r j₁) hidx_k1.symm) αL) ⟨colQ + j.1, by
              rw [resdSketchWidth_def]; omega⟩ =
          expandKRPContractions (X j₂) k hk (W j₂) Ω_new ⟨0, Nat.zero_lt_sub_of_lt hk⟩
            αR ⟨colQ + j.1, by rw [resdSketchWidth_def]; omega⟩ := by
      intro j₁ j₂ hj αL αR hv'
      subst hj
      have hcast : Fin.cast (congr_arg (r j₁) hidx_k1.symm) αL = αR :=
        Fin.ext (by dsimp; omega)
      rw [hcast]
    exact hpi pL.1 pR.1 hi.symm pL.2 pR.2 hv
  · rw [generateResidualSketch_snd_def]
    exact hsnd

/-- **Blockwise Next-Core Update Equivalence (`algo/Adaptive_ttsum.tex:28-36, 47-55`)**:
partitioning `Q_kᵀ * V(Y_k)` into `s` column blocks `M_k^{(i)}` (`Fin colQ × Fin (r i (k + 1))`)
and horizontally stacking `[M_k^{(1)} * H(X_2^{(1)}), ..., M_k^{(s)} * H(X_2^{(s)})]` equals
multiplying `(Q_kᵀ * V(Y_k))` by `coreHorizUnfold (formalTTSum X hr0 hrd) (k + 1) hk`. -/
theorem blockwise_nextCore_eq_mul_horizUnfold {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    {k colQ : ℕ} {mRows : Type*} [Fintype mRows] (hk : k + 1 < d)
    (Q : Matrix mRows (Fin colQ) ℝ) (V : Matrix mRows (Fin (formalTTSumRank r ⟨k + 1, by omega⟩)) ℝ)
    (M : ∀ i : Fin s, Matrix (Fin colQ) (Fin (r i ⟨k + 1, by omega⟩)) ℝ)
    (hM : ∀ i α γ', M i α γ' =
      (Qᵀ * V) α (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k)
        (Nat.ne_of_lt hk)).symm (finSigmaFinEquiv ⟨i, γ'⟩)))
    (α : Fin colQ) :
    ((Qᵀ * V) * coreHorizUnfold (formalTTSum X hr0 hrd) (k + 1) hk) α =
      fun ⟨β, s_k1⟩ ↦
        if hk2 : k + 2 = d then
          ∑ i : Fin s, (M i * coreHorizUnfold (X i) (k + 1) hk) α
            (Fin.cast ((congr_arg (r i) (Fin.ext hk2)).trans (hrd i)).symm ⟨0, Nat.zero_lt_one⟩,
              s_k1)
        else
          let ⟨j, β'⟩ := finSigmaFinEquiv.symm
            (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero _) hk2) β)
          (M j * coreHorizUnfold (X j) (k + 1) hk) α (β', s_k1) := by
  ext ⟨β, s_k1⟩
  simp only [Matrix.mul_apply, horizUnfold_apply]
  let ec : (Σ i : Fin s, Fin (r i ⟨k + 1, by omega⟩)) ≃
      Fin (formalTTSumRank r ⟨k + 1, by omega⟩) :=
    finSigmaFinEquiv.trans
      (finCongr (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)).symm)
  rw [← ec.sum_comp, Fintype.sum_sigma]
  split_ifs with hk2
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun γ' _ ↦ ?_
    simp only [ec, Equiv.trans_apply, finCongr_apply]
    have hL : (∑ x : mRows, Qᵀ α x * V x
        (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)).symm
          (finSigmaFinEquiv ⟨i, γ'⟩))) = M i α γ' := by
      rw [hM i α γ', Matrix.mul_apply]
    have hR := formalTTSum_cores_last X hr0 hrd ⟨k + 1, hk⟩ (Nat.succ_ne_zero k) hk2 s_k1 i γ' β
    rw [hL, hR]
  · let p := finSigmaFinEquiv.symm
      (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero _) hk2) β)
    have hβ_eq : β = Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero _) hk2).symm
        (finSigmaFinEquiv p) := by
      apply Fin.ext
      have h := congr_arg Fin.val (finSigmaFinEquiv.apply_symm_apply
        (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero _) hk2) β))
      exact h.symm
    rw [Finset.sum_eq_single p.1]
    · refine Finset.sum_congr rfl fun γ' _ ↦ ?_
      simp only [ec, Equiv.trans_apply, finCongr_apply]
      have hL : (∑ x : mRows, Qᵀ α x * V x
          (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)).symm
            (finSigmaFinEquiv ⟨p.1, γ'⟩))) = M p.1 α γ' := by
        rw [hM p.1 α γ', Matrix.mul_apply]
      have hc := formalTTSum_cores_interior X hr0 hrd ⟨k + 1, hk⟩ (Nat.succ_ne_zero k) hk2
        s_k1 p.1 p.1 γ' p.2
      simp only [↓reduceDIte] at hc
      have hR : (formalTTSum X hr0 hrd).cores ⟨k + 1, hk⟩
          (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)).symm
            (finSigmaFinEquiv ⟨p.1, γ'⟩)) s_k1 β =
          (X p.1).cores ⟨k + 1, hk⟩ γ' s_k1 p.2 := by
        rw [hβ_eq]; exact hc
      rw [hL, hR]
    · intro i _ hij
      refine Finset.sum_eq_zero fun γ' _ ↦ ?_
      simp only [ec, Equiv.trans_apply, finCongr_apply]
      have hc := formalTTSum_cores_interior X hr0 hrd ⟨k + 1, hk⟩ (Nat.succ_ne_zero k) hk2
        s_k1 i p.1 γ' p.2
      simp only [hij, ↓reduceDIte] at hc
      have hR : (formalTTSum X hr0 hrd).cores ⟨k + 1, hk⟩
          (Fin.cast (formalTTSumRank_interior r (Nat.succ_ne_zero k) (Nat.ne_of_lt hk)).symm
            (finSigmaFinEquiv ⟨i, γ'⟩)) s_k1 β = 0 := by
        rw [hβ_eq]; exact hc
      rw [hR, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Algorithm 11 (`ttRoundingRandOrthKRPAdaptiveSum`)**:
adaptive-rank KRP randomized TT-rounding for sums of `s` TT tensors. Computes individual
summand partial contractions `W_j^{(i)}` of global width `r_init = maxTTSummandRank d r`, forms the
mode-`1` norm estimate `‖∑ i, V(X_1^{(i)}) * W_2^{(i)}‖_F / √(maxTTSummandRank d r)`, and
executes generalized adaptive KRP rounding (`ttRoundingRandOrthKRPAdaptiveWith`) with modewise
initial block sizes `b_init^{(k)} = max_i r_k^{(i)}` (using repaired contraction index `k + 1` and
repaired expansion width `(colQ + b) - colW`). -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingRandOrthKRPAdaptiveSumProfile {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    Fin (d + 1) → ℕ :=
  let nrmx := krpInitialNormEst hd (formalTTSum X hr0 hrd)
    (krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω_init)
  let bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ := fun k hk _ ↦
    maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩
  ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) nrmx ε bInitOf f_inc Ω_init
    Ω_stream

/-- Output TT decomposition of Algorithm 11 (`TT-Rounding-RandOrth-KRP-Adaptive` for TT sums). -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingRandOrthKRPAdaptiveSum {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    TTDecomposition d n
      (ttRoundingRandOrthKRPAdaptiveSumProfile X hr0 hrd hd ε f_inc Ω_init Ω_stream) ℝ :=
  let nrmx := krpInitialNormEst hd (formalTTSum X hr0 hrd)
    (krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω_init)
  let bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ := fun k hk _ ↦
    maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩
  ttRoundingRandOrthKRPAdaptiveWith (formalTTSum X hr0 hrd) nrmx ε bInitOf f_inc Ω_init Ω_stream

@[simp, grind =] theorem ttRoundingRandOrthKRPAdaptiveSumProfile_zero {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    ttRoundingRandOrthKRPAdaptiveSumProfile X hr0 hrd hd ε f_inc Ω_init Ω_stream 0 = 1 :=
  (ttRoundingRandOrthKRPAdaptiveProfileWith_zero (formalTTSum X hr0 hrd) _ _ _ f_inc Ω_init
    Ω_stream).trans (formalTTSumRank_zero r)

@[simp, grind =] theorem ttRoundingRandOrthKRPAdaptiveSumProfile_last {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    ttRoundingRandOrthKRPAdaptiveSumProfile X hr0 hrd hd ε f_inc Ω_init Ω_stream
      (Fin.last d) = 1 :=
  (ttRoundingRandOrthKRPAdaptiveProfileWith_last (formalTTSum X hr0 hrd) _ _ _ f_inc Ω_init
    Ω_stream).trans (formalTTSumRank_last r)

instance instNeZeroAdapSumProfileZero {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    NeZero
      (ttRoundingRandOrthKRPAdaptiveSumProfile X hr0 hrd hd ε f_inc Ω_init Ω_stream 0) :=
  ⟨by rw [ttRoundingRandOrthKRPAdaptiveSumProfile_zero]; exact Nat.one_ne_zero⟩

instance instNeZeroAdapSumProfileLast {s d : ℕ} {n : Fin d → ℕ} {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    NeZero (ttRoundingRandOrthKRPAdaptiveSumProfile X hr0 hrd hd ε f_inc Ω_init Ω_stream
      (Fin.last d)) :=
  ⟨by rw [ttRoundingRandOrthKRPAdaptiveSumProfile_last]; exact Nat.one_ne_zero⟩

/-- **Equivalence to Single-Tensor Rounding on Formal TT Sum**:
`ttRoundingRandOrthKRPAdaptiveSum` agrees identically in rank profile, cores, and evaluated tensor
with `ttRoundingRandOrthKRPAdaptiveWith` applied to `formalTTSum X hr0 hrd` using the summed
initial norm estimate `‖∑ i, V(X_1^{(i)}) * W_2^{(i)}‖_F / √(maxTTSummandRank d r)` and
modewise initial block sizes `maxTTSummandBondRank r (k + 1)`. -/
theorem ttRoundingRandOrthKRPAdaptiveSum_eq_formalTTSum {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    let nrmx := ‖∑ i : Fin s,
      (coreVertUnfold (X i) 0 (Nat.zero_lt_of_lt hd)).submatrix
        (Equiv.prodCongr (Equiv.refl (Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩)))
          (finCongr ((congr_arg (r i)
            (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
              Fin (d + 1)).1 = 0 from rfl))).trans (hr0 i))).symm) id *
        (krpSuffixContraction (X i) 1 hd.le Ω_init).submatrix
          (finCongr (congr_arg (r i)
            (Fin.ext (show (⟨1, by omega⟩ : Fin (d + 1)).1 = 1 from rfl)))) id‖ /
      Real.sqrt (maxTTSummandRank d r : ℝ)
    let bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ := fun k hk _ ↦
      maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩
    ∃ hr_eq : ttRoundingRandOrthKRPAdaptiveSumProfile X hr0 hrd hd ε f_inc Ω_init
        Ω_stream =
      ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) nrmx ε bInitOf f_inc Ω_init
        Ω_stream,
      (∀ (p : Fin d) (α x β),
        (ttRoundingRandOrthKRPAdaptiveSum X hr0 hrd hd ε f_inc Ω_init Ω_stream).cores
            p α x β =
          (ttRoundingRandOrthKRPAdaptiveWith (formalTTSum X hr0 hrd) nrmx ε bInitOf f_inc Ω_init
            Ω_stream).cores p (Fin.cast (congr_fun hr_eq p.castSucc) α) x
            (Fin.cast (congr_fun hr_eq p.succ) β)) ∧
      (ttRoundingRandOrthKRPAdaptiveSum X hr0 hrd hd ε f_inc Ω_init Ω_stream).eval =
        (ttRoundingRandOrthKRPAdaptiveWith (formalTTSum X hr0 hrd) nrmx ε bInitOf f_inc Ω_init
          Ω_stream).eval := by
  dsimp only [ttRoundingRandOrthKRPAdaptiveSum, ttRoundingRandOrthKRPAdaptiveSumProfile]
  have hsub := krpInitialNormEst_formalTTSum hd X hr0 hrd Ω_init
  have hnorm_eq : ‖coreVertUnfold (formalTTSum X hr0 hrd) 0 (Nat.zero_lt_of_lt hd) *
        (krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω_init).submatrix
          (finCongr (congr_arg (formalTTSumRank r) (Fin.ext (Nat.zero_add 1)))) id‖ =
      ‖(coreVertUnfold (formalTTSum X hr0 hrd) 0 (Nat.zero_lt_of_lt hd)).submatrix
          (Equiv.prodCongr (Equiv.refl (Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩)))
            (finCongr ((congr_arg (formalTTSumRank r)
              (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
                Fin (d + 1)).1 = 0 from rfl))).trans (formalTTSumRank_zero r))).symm) id *
        (krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω_init).submatrix
          (finCongr (congr_arg (formalTTSumRank r)
            (Fin.ext (show (⟨1, Nat.lt_succ_of_lt hd⟩ : Fin (d + 1)).1 = 1 from rfl)))) id‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let e0 : Fin (formalTTSumRank r ⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩) ≃ Fin 1 :=
      finCongr ((congr_arg (formalTTSumRank r)
        (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
          Fin (d + 1)).1 = 0 from rfl))).trans (formalTTSumRank_zero r))
    rw [← e0.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hmul : (coreVertUnfold (formalTTSum X hr0 hrd) 0 (Nat.zero_lt_of_lt hd) *
          (krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω_init).submatrix
            (finCongr (congr_arg (formalTTSumRank r) (Fin.ext (Nat.zero_add 1)))) id :
          Matrix (Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩) ×
            Fin (formalTTSumRank r ⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩))
            (Fin (maxTTSummandRank d r)) ℝ) (x, α) c =
        ((coreVertUnfold (formalTTSum X hr0 hrd) 0 (Nat.zero_lt_of_lt hd)).submatrix
            (Equiv.prodCongr (Equiv.refl (Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩))) e0.symm) id *
          (krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω_init).submatrix
            (finCongr (congr_arg (formalTTSumRank r)
              (Fin.ext (show (⟨1, Nat.lt_succ_of_lt hd⟩ : Fin (d + 1)).1 = 1 from rfl)))) id :
          Matrix (Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩) × Fin 1)
            (Fin (maxTTSummandRank d r)) ℝ)
          (x, e0 α) c := by
      simp only [Matrix.mul_apply, submatrix_apply, id_eq, Equiv.prodCongr_apply, Prod.map_apply,
        finCongr_apply, Equiv.refl_apply, e0.symm_apply_apply]
    exact congr_arg₂ (· * ·) hmul hmul
  have hnrmx : krpInitialNormEst hd (formalTTSum X hr0 hrd)
      (krpSuffixContraction (formalTTSum X hr0 hrd) 1 hd.le Ω_init) =
      ‖∑ i : Fin s,
        (coreVertUnfold (X i) 0 (Nat.zero_lt_of_lt hd)).submatrix
          (Equiv.prodCongr (Equiv.refl (Fin (n ⟨0, Nat.zero_lt_of_lt hd⟩)))
            (finCongr ((congr_arg (r i)
              (Fin.ext (show (⟨0, Nat.lt_succ_of_lt (Nat.zero_lt_of_lt hd)⟩ :
                Fin (d + 1)).1 = 0 from rfl))).trans (hr0 i))).symm) id *
          (krpSuffixContraction (X i) 1 hd.le Ω_init).submatrix
            (finCongr (congr_arg (r i)
              (Fin.ext (show (⟨1, Nat.lt_succ_of_lt hd⟩ : Fin (d + 1)).1 = 1 from rfl)))) id‖ /
        Real.sqrt (maxTTSummandRank d r : ℝ) := by
    rw [krpInitialNormEst_def, hnorm_eq, hsub]
  refine ⟨by rw [hnrmx], fun p α x β ↦ ?_, ?_⟩
  · have hfn : ∀ {a b : ℝ} (h : a = b) (p : Fin d)
        (α : Fin (ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) a ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc
          Ω_init Ω_stream p.castSucc))
        (x : Fin (n p))
        (β : Fin (ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) a ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc
          Ω_init Ω_stream p.succ)),
        (ttRoundingRandOrthKRPAdaptiveWith (formalTTSum X hr0 hrd) a ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc Ω_init
          Ω_stream).cores p α x β =
        (ttRoundingRandOrthKRPAdaptiveWith (formalTTSum X hr0 hrd) b ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc Ω_init
          Ω_stream).cores p
          (Fin.cast (congr_fun (congr_arg (fun t ↦
            ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) t ε
              (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc Ω_init
              Ω_stream) h) p.castSucc) α) x
          (Fin.cast (congr_fun (congr_arg (fun t ↦
            ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) t ε
              (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc Ω_init
              Ω_stream) h) p.succ) β) := by
      rintro a b rfl p α x β; rfl
    exact hfn hnrmx p α x β
  · have heval_fn : ∀ {a b : ℝ} (h : a = b)
        [h0a : NeZero (ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) a ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc
          Ω_init Ω_stream 0)]
        [hla : NeZero (ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) a ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc
          Ω_init Ω_stream (Fin.last d))]
        [h0b : NeZero (ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) b ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc
          Ω_init Ω_stream 0)]
        [hlb : NeZero (ttRoundingRandOrthKRPAdaptiveProfileWith (formalTTSum X hr0 hrd) b ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc
          Ω_init Ω_stream (Fin.last d))],
        (ttRoundingRandOrthKRPAdaptiveWith (formalTTSum X hr0 hrd) a ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc Ω_init
          Ω_stream).eval =
        (ttRoundingRandOrthKRPAdaptiveWith (formalTTSum X hr0 hrd) b ε
          (fun k hk _ ↦ maxTTSummandBondRank r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) f_inc Ω_init
          Ω_stream).eval := by
      rintro a b rfl h0a hla h0b hlb
      congr 1
    exact heval_fn hnrmx

/-- Output of Algorithm 11 (`ttRoundingRandOrthKRPAdaptiveSum`) is left-orthogonal for all
parameters and sketch matrices. -/
theorem isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptiveSum {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    IsLeftOrthogonalTT
      (ttRoundingRandOrthKRPAdaptiveSum X hr0 hrd hd ε f_inc Ω_init Ω_stream) :=
  isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptiveWith _ _ _ _ _ _ _

/-- Every interior bond rank `0 < j < d` of `ttRoundingRandOrthKRPAdaptiveSum` is bounded by the
sum of summand ranks `∑ i : Fin s, r i j`. -/
theorem ttRoundingRandOrthKRPAdaptiveSum_rank_le_sum {s d : ℕ} {n : Fin d → ℕ}
    {r : Fin s → Fin (d + 1) → ℕ}
    (X : ∀ i : Fin s, TTDecomposition d n (r i) ℝ)
    (hr0 : ∀ i, r i 0 = 1) (hrd : ∀ i, r i (Fin.last d) = 1)
    (hd : 1 < d) (ε f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩))
      (Fin (maxTTSummandRank d r)) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    {j : Fin (d + 1)} (hj0 : j.1 ≠ 0) (hjd : j.1 ≠ d) :
    ttRoundingRandOrthKRPAdaptiveSumProfile X hr0 hrd hd ε f_inc Ω_init Ω_stream j ≤
      ∑ i : Fin s, r i j :=
  (ttRoundingRandOrthKRPAdaptiveWith_rank_le _ _ _ _ _ _ _ j).trans
    (le_of_eq (formalTTSumRank_interior r hj0 hjd))

end Algorithms10And11

/-! ### 3. Summand flop scaling comparison and `d = 3`, `s = 2` non-vacuity witness -/

section ScalingAndWitness

/-- Leading-order flop count of classical deterministic TT-rounding (Algorithm 1) applied directly
to the formal sum of `s` rank-`r` TT tensors of order `d` and mode size `n`: cubic `O(s^3)`
scaling in `s` (`main.tex:680`). -/
@[nolint defsWithUnderscore]
def ttSumClassicalFlops (d n r ℓ s : ℕ) : ℕ :=
  6 * d * n * (s * r) ^ 3 + 2 * d * n * (s * r) ^ 2 * ℓ

theorem ttSumClassicalFlops_def (d n r ℓ s : ℕ) :
    ttSumClassicalFlops d n r ℓ s = 6 * d * n * (s * r) ^ 3 + 2 * d * n * (s * r) ^ 2 * ℓ := by
  rfl

/-- Leading-order flop count of naive randomized TT-rounding applied directly to the formal sum of
`s` rank-`r` TT tensors: quadratic `O(s^2)` scaling in `s` (`main.tex:680`). -/
@[nolint defsWithUnderscore]
def ttSumNaiveRandFlops (d n r ℓ s : ℕ) : ℕ :=
  2 * (d - 2) * n * (s * r) ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * (s * r) ^ 2 +
    4 * (d - 2) * n * ℓ ^ 2 * (s * r) + 4 * (d - 1) * n * ℓ ^ 3 + 4 * n * ℓ * (s * r)

theorem ttSumNaiveRandFlops_def (d n r ℓ s : ℕ) :
    ttSumNaiveRandFlops d n r ℓ s =
      2 * (d - 2) * n * (s * r) ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * (s * r) ^ 2 +
        4 * (d - 2) * n * ℓ ^ 2 * (s * r) + 4 * (d - 1) * n * ℓ ^ 3 + 4 * n * ℓ * (s * r) := by
  rfl

/-- Leading-order flop count of fused KRP TT-sum rounding (Algorithms 10–11) sketching each
`r`-rank summand individually and accumulating sketches: linear `O(s)` scaling in `s`
(`main.tex:682`). -/
@[nolint defsWithUnderscore]
def ttSumFusedKRPFlops (d n r ℓ s : ℕ) : ℕ :=
  s * (2 * (d - 2) * n * r ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * r ^ 2 +
      4 * (d - 2) * n * ℓ ^ 2 * r + 4 * n * ℓ * r) +
    4 * (d - 1) * n * ℓ ^ 3

theorem ttSumFusedKRPFlops_def (d n r ℓ s : ℕ) :
    ttSumFusedKRPFlops d n r ℓ s =
      s * (2 * (d - 2) * n * r ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * r ^ 2 +
          4 * (d - 2) * n * ℓ ^ 2 * r + 4 * n * ℓ * r) +
        4 * (d - 1) * n * ℓ ^ 3 := by
  rfl

/-- For a single summand (`s = 1`), `ttSumFusedKRPFlops` equals `fixRankFlops`. -/
theorem ttSumFusedKRPFlops_one_eq_fixRankFlops (d n r ℓ : ℕ) :
    ttSumFusedKRPFlops d n r ℓ 1 = fixRankFlops d n r ℓ := by
  rw [ttSumFusedKRPFlops_def, fixRankFlops_eq]
  ring

/-- For a single summand (`s = 1`), `ttSumNaiveRandFlops` equals `fixRankFlops`. -/
theorem ttSumNaiveRandFlops_one_eq_fixRankFlops (d n r ℓ : ℕ) :
    ttSumNaiveRandFlops d n r ℓ 1 = fixRankFlops d n r ℓ := by
  rw [ttSumNaiveRandFlops_def, fixRankFlops_eq]
  ring

private lemma ttSumNaiveRandFlops_le {d n r ℓ : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hℓ : ℓ ≤ r) :
    ttSumNaiveRandFlops d n r ℓ 1 ≤ 12 * d * n * r ^ 2 * ℓ := by
  rw [ttSumNaiveRandFlops_def, one_mul]
  have h1 : ℓ ^ 2 * r ≤ r ^ 2 * ℓ := by
    calc ℓ ^ 2 * r = ℓ * ℓ * r := by ring
      _ ≤ r * ℓ * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_right ℓ hℓ)
      _ = r ^ 2 * ℓ := by ring
  have h2 : ℓ ^ 3 ≤ r ^ 2 * ℓ := by
    calc ℓ ^ 3 = ℓ ^ 2 * ℓ := by ring
      _ ≤ r ^ 2 * ℓ := Nat.mul_le_mul_right ℓ (Nat.pow_le_pow_left hℓ 2)
  have h3 : ℓ * r ≤ r ^ 2 * ℓ := by
    calc ℓ * r = 1 * (ℓ * r) := (Nat.one_mul _).symm
      _ ≤ r * (ℓ * r) := Nat.mul_le_mul_right _ hr
      _ = r ^ 2 * ℓ := by ring
  have h4 : 4 * (d - 2) + 4 * (d - 2) + 4 * (d - 1) + 4 ≤ 12 * d := by omega
  calc 2 * (d - 2) * n * r ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * r ^ 2 +
        4 * (d - 2) * n * ℓ ^ 2 * r + 4 * (d - 1) * n * ℓ ^ 3 + 4 * n * ℓ * r
      = 4 * (d - 2) * n * (r ^ 2 * ℓ) + 4 * (d - 2) * n * (ℓ ^ 2 * r) +
        4 * (d - 1) * n * (ℓ ^ 3) + 4 * n * (ℓ * r) := by ring
    _ ≤ 4 * (d - 2) * n * (r ^ 2 * ℓ) + 4 * (d - 2) * n * (r ^ 2 * ℓ) +
        4 * (d - 1) * n * (r ^ 2 * ℓ) + 4 * n * (r ^ 2 * ℓ) := by gcongr
    _ = (4 * (d - 2) + 4 * (d - 2) + 4 * (d - 1) + 4) * (n * r ^ 2 * ℓ) := by ring
    _ ≤ 12 * d * (n * r ^ 2 * ℓ) := Nat.mul_le_mul_right _ h4
    _ = 12 * d * n * r ^ 2 * ℓ := by ring

private lemma ttSumNaiveRandFlops_le_sq {d n r ℓ s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hℓ : ℓ ≤ r) :
    ttSumNaiveRandFlops d n r ℓ s ≤ (12 * d * n * r ^ 2 * ℓ) * s ^ 2 := by
  have hsr : 1 ≤ s * r := Nat.mul_pos hs hr
  have hℓsr : ℓ ≤ s * r := hℓ.trans (Nat.le_mul_of_pos_left r hs)
  have h0 := ttSumNaiveRandFlops_le (d := d) (n := n) (r := s * r) (ℓ := ℓ) hd hsr hℓsr
  have heq : ttSumNaiveRandFlops d n r ℓ s = ttSumNaiveRandFlops d n (s * r) ℓ 1 := by
    simp [ttSumNaiveRandFlops_def]
  have hring : 12 * d * n * (s * r) ^ 2 * ℓ = (12 * d * n * r ^ 2 * ℓ) * s ^ 2 := by ring
  omega

/-- Asymptotic `O(s)` linear scaling of fused KRP TT-sum rounding as `s → ∞`. -/
theorem ttSumFusedKRPFlops_isBigO_linear {d n r ℓ : ℕ} :
    (fun s : ℕ ↦ (ttSumFusedKRPFlops d n r ℓ s : ℝ)) =O[atTop] (fun s : ℕ ↦ (s : ℝ)) := by
  refine IsBigO.of_bound
    ((2 * (d - 2) * n * r ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * r ^ 2 +
      4 * (d - 2) * n * ℓ ^ 2 * r + 4 * n * ℓ * r +
      4 * (d - 1) * n * ℓ ^ 3 : ℕ) : ℝ) (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  rw [Real.norm_natCast, Real.norm_natCast]
  have hle : ttSumFusedKRPFlops d n r ℓ s ≤
      (2 * (d - 2) * n * r ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * r ^ 2 +
        4 * (d - 2) * n * ℓ ^ 2 * r + 4 * n * ℓ * r +
        4 * (d - 1) * n * ℓ ^ 3) * s := by
    rw [ttSumFusedKRPFlops_def]
    have hconst : 4 * (d - 1) * n * ℓ ^ 3 ≤ 4 * (d - 1) * n * ℓ ^ 3 * s :=
      Nat.le_mul_of_pos_right _ hs
    nlinarith
  exact_mod_cast hle

/-- Asymptotic `O(s^2)` quadratic scaling of naive randomized TT-sum rounding as `s → ∞`. -/
theorem ttSumNaiveRandFlops_isBigO_sq {d n r ℓ : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hℓ : ℓ ≤ r) :
    (fun s : ℕ ↦ (ttSumNaiveRandFlops d n r ℓ s : ℝ)) =O[atTop]
      (fun s : ℕ ↦ ((s ^ 2 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound (12 * d * n * r ^ 2 * ℓ : ℝ)
    (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast ttSumNaiveRandFlops_le_sq hd hs hr hℓ

/-- Asymptotic `O(s^3)` cubic scaling of classical deterministic TT-sum rounding as `s → ∞`. -/
theorem ttSumClassicalFlops_isBigO_cube {d n r ℓ : ℕ} (hℓ : ℓ ≤ r) :
    (fun s : ℕ ↦ (ttSumClassicalFlops d n r ℓ s : ℝ)) =O[atTop]
      (fun s : ℕ ↦ ((s ^ 3 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound (8 * d * n * r ^ 3 : ℝ)
    (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  rw [Real.norm_natCast, Real.norm_natCast]
  have hle : ttSumClassicalFlops d n r ℓ s ≤ (8 * d * n * r ^ 3) * s ^ 3 := by
    dsimp only [ttSumClassicalFlops]
    have h1 : (s * r) ^ 2 * ℓ ≤ (s * r) ^ 3 := by
      have : ℓ ≤ s * r := hℓ.trans (Nat.le_mul_of_pos_left r hs)
      nlinarith [sq_nonneg (s * r)]
    have h2 : 6 * d * n * (s * r) ^ 3 + 2 * d * n * ((s * r) ^ 2 * ℓ) ≤
        6 * d * n * (s * r) ^ 3 + 2 * d * n * (s * r) ^ 3 := by gcongr
    have h3 : 6 * d * n * (s * r) ^ 3 + 2 * d * n * (s * r) ^ 3 =
        (8 * d * n * r ^ 3) * s ^ 3 := by ring
    linarith
  exact_mod_cast hle

/-- Strict polynomial separation (`fused KRP < naive randomized < classical`) for sufficiently
large summand counts `s` whenever `3 ≤ d`, `1 ≤ n`, `1 ≤ r`, `1 ≤ ℓ`, and `ℓ ≤ r`. -/
theorem ttSumFlops_strict_separation {d n r ℓ : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ r) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ttSumFusedKRPFlops d n r ℓ s < ttSumNaiveRandFlops d n r ℓ s ∧
        ttSumNaiveRandFlops d n r ℓ s < ttSumClassicalFlops d n r ℓ s := by
  let A : ℕ :=
    2 * (d - 2) * n * r ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * r ^ 2 +
      4 * (d - 2) * n * ℓ ^ 2 * r + 4 * n * ℓ * r
  let B : ℕ := 4 * (d - 1) * n * ℓ ^ 3
  have hlead : 4 * (d - 2) * n * r ^ 2 * ℓ ≥ 1 := by
    have hd2 : 1 ≤ d - 2 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hd2) hn)
      (Nat.pow_pos hr)) hℓ1
  refine ⟨A + B + 12 * d * n + 1, fun s hs ↦ ?_⟩
  have hnaive_ge : 4 * (d - 2) * n * r ^ 2 * ℓ * s ^ 2 ≤ ttSumNaiveRandFlops d n r ℓ s := by
    rw [ttSumNaiveRandFlops_def]
    have : 4 * (d - 2) * n * r ^ 2 * ℓ * s ^ 2 =
        2 * (d - 2) * n * (s * r) ^ 2 * ℓ + 2 * (d - 2) * n * ℓ * (s * r) ^ 2 := by ring
    omega
  have hnaive_le : ttSumNaiveRandFlops d n r ℓ s ≤ (12 * d * n * r ^ 2 * ℓ) * s ^ 2 :=
    ttSumNaiveRandFlops_le_sq (by omega) (by omega) hr hℓ
  constructor
  · have hfused : ttSumFusedKRPFlops d n r ℓ s = A * s + B := by
      rw [ttSumFusedKRPFlops_def]
      dsimp only [A, B]
      ring
    have hs_gt : A + B < s := by omega
    have hlt : A * s + B < s ^ 2 := by
      calc A * s + B ≤ A * s + B * s := by
            gcongr; exact Nat.le_mul_of_pos_right B (by omega)
        _ = (A + B) * s := by ring
        _ < s * s := Nat.mul_lt_mul_of_pos_right hs_gt (by omega)
        _ = s ^ 2 := by ring
    exact lt_of_lt_of_le (hfused ▸ hlt) (le_trans (by nlinarith) hnaive_ge)
  · have hclass_ge : 6 * d * n * r ^ 3 * s ^ 3 ≤ ttSumClassicalFlops d n r ℓ s := by
      dsimp only [ttSumClassicalFlops]
      have : 6 * d * n * (s * r) ^ 3 = 6 * d * n * r ^ 3 * s ^ 3 := by ring
      omega
    have h1 : (12 * d * n * r ^ 2 * ℓ) * s ^ 2 < 6 * d * n * r ^ 3 * s ^ 3 := by
      have h2 : 12 * d * n * r ^ 2 * ℓ ≤ 12 * d * n * r ^ 3 := by
        calc 12 * d * n * r ^ 2 * ℓ = (12 * d * n * r ^ 2) * ℓ := by ring
          _ ≤ (12 * d * n * r ^ 2) * r := Nat.mul_le_mul_left _ hℓ
          _ = 12 * d * n * r ^ 3 := by ring
      have hpos : 0 < d * n * r ^ 3 * s ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn) (Nat.pow_pos hr))
          (Nat.pow_pos (by omega))
      have hdn : 12 ≤ 12 * d * n := by nlinarith
      have h12_lt : 12 < 6 * s := by
        have : 3 ≤ s := by omega
        omega
      have h3 : 12 * (d * n * r ^ 3 * s ^ 2) < 6 * s * (d * n * r ^ 3 * s ^ 2) :=
        Nat.mul_lt_mul_of_pos_right h12_lt hpos
      have h3' : 12 * d * n * r ^ 3 * s ^ 2 < 6 * d * n * r ^ 3 * s ^ 3 := by
        calc 12 * d * n * r ^ 3 * s ^ 2 = 12 * (d * n * r ^ 3 * s ^ 2) := by ring
          _ < 6 * s * (d * n * r ^ 3 * s ^ 2) := h3
          _ = 6 * d * n * r ^ 3 * s ^ 3 := by ring
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (s ^ 2) h2) h3'
    exact lt_of_le_of_lt hnaive_le (lt_of_lt_of_le h1 hclass_ge)

/-- **Intended-Domain Non-Vacuity Witness (`d = 3`, `s = 2`, `n = 2`)**:
concrete 2-summand order-3 TT sum with `eval = X_0.eval + X_1.eval`, nonvanishing norm,
Algorithm 11 left-orthogonality, and interior rank bound `≤ ∑ i, r i j`. -/
theorem exists_ttRoundingRandOrthKRPAdaptiveSum_witness_fin_three_two :
    ∃ (X : ∀ _ : Fin 2, TTDecomposition 3 (fun _ ↦ 2) ![1, 2, 2, 1] ℝ)
      (Ω_init : ∀ _ : Fin 2, Matrix (Fin 2)
        (Fin (maxTTSummandRank 3 (fun (_ : Fin 2) ↦ ![1, 2, 2, 1]))) ℝ)
      (Ω_stream : ℕ → ℕ → ∀ (_ : Fin 3) (w : ℕ), Matrix (Fin 2) (Fin w) ℝ),
      let _ : NeZero (![1, 2, 2, 1] 0) := ⟨by decide⟩
      let _ : NeZero (![1, 2, 2, 1] (Fin.last 3)) := ⟨by decide⟩
      let hr0 : ∀ _ : Fin 2, (![1, 2, 2, 1] : Fin 4 → ℕ) 0 = 1 := fun _ ↦ rfl
      let hrd : ∀ _ : Fin 2, (![1, 2, 2, 1] : Fin 4 → ℕ) (Fin.last 3) = 1 := fun _ ↦ rfl
      (formalTTSum X hr0 hrd).eval = (X 0).eval + (X 1).eval ∧
      (formalTTSum X hr0 hrd).eval ≠ 0 ∧
      IsLeftOrthogonalTT
        (ttRoundingRandOrthKRPAdaptiveSum X hr0 hrd (by decide) (1 / 2) (1 / 2)
          Ω_init Ω_stream) ∧
      ttRoundingRandOrthKRPAdaptiveSumProfile X hr0 hrd (by decide) (1 / 2) (1 / 2)
          Ω_init Ω_stream ⟨1, by decide⟩ ≤
        (![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by decide⟩ +
          (![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by decide⟩ := by
  let _ : NeZero (![1, 2, 2, 1] 0) := ⟨by decide⟩
  let _ : NeZero (![1, 2, 2, 1] (Fin.last 3)) := ⟨by decide⟩
  let r : Fin 2 → Fin 4 → ℕ := fun _ ↦ ![1, 2, 2, 1]
  let hr0 : ∀ i : Fin 2, r i 0 = 1 := fun _ ↦ rfl
  let hrd : ∀ i : Fin 2, r i (Fin.last 3) = 1 := fun _ ↦ rfl
  let X : ∀ i : Fin 2, TTDecomposition 3 (fun _ ↦ 2) (r i) ℝ :=
    fun _ ↦ ⟨fun _ α s β ↦ if α.1 = 0 ∧ s.1 = β.1 then 1 else 0⟩
  let Ω_init : ∀ t : Fin 2, Matrix (Fin 2) (Fin (maxTTSummandRank 3 r)) ℝ :=
    fun _ ↦ of fun i j ↦ if i.1 = j.1 then 1 else 0
  let Ω_stream : ℕ → ℕ → ∀ (_ : Fin 3) (w : ℕ), Matrix (Fin 2) (Fin w) ℝ :=
    fun _ _ _ _ ↦ of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hev : (formalTTSum X hr0 hrd).eval = (X 0).eval + (X 1).eval := by
    simpa [Fin.sum_univ_two] using eval_formalTTSum (by decide : 0 < 3) X hr0 hrd
  have hne : (formalTTSum X hr0 hrd).eval ≠ 0 := by
    intro h0
    have hval : (X 0).eval (fun _ ↦ 0) = 1 := by
      rw [(X 0).eval_def, (X 0).prefixMat_succ, (X 0).prefixMat_succ, (X 0).prefixMat_succ,
        (X 0).prefixMat_zero, Matrix.one_mul]
      simp only [Matrix.mul_apply, TTDecomposition.slice_apply, X, r]
      rw [Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_univ _),
        Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_univ _)] <;> simp
    have hsum : (formalTTSum X hr0 hrd).eval (fun _ ↦ 0) = 2 := by
      rw [hev, Pi.add_apply, hval]; norm_num
    rw [h0, Pi.zero_apply] at hsum
    norm_num at hsum
  have hrank := ttRoundingRandOrthKRPAdaptiveSum_rank_le_sum X hr0 hrd (by decide)
    (1 / 2) (1 / 2) Ω_init Ω_stream (j := ⟨1, by decide⟩) (by decide) (by decide)
  rw [Fin.sum_univ_two] at hrank
  exact ⟨X, Ω_init, Ω_stream, hev, hne,
    isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptiveSum X hr0 hrd (by decide) (1 / 2)
      (1 / 2) Ω_init Ω_stream, hrank⟩

end ScalingAndWitness

end Papers.arxiv_2511_03598
