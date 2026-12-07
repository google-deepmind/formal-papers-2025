module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zilong Cui and Ran Gu, "Heuristic Bundle Upper Bound Based Polyhedral Bundle Method for
Semidefinite Programming", arXiv:2510.12374 (v1), https://arxiv.org/abs/2510.12374.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

import Papers.arxiv_2510_12374.Complementarity
public import Papers.arxiv_2510_12374.Subproblem

/-!
# Polyhedral Bundle Updates, Lemma 4.1 Verification, Rank Prediction, and Algorithm 5.1

This module formalizes the polyhedral bundle update scheme (3.1)–(3.5) (`jcm_template.tex:355–378`),
the verification of the three proximal-bundle approximation conditions in Lemma 4.1
(`jcm_template.tex:518–576`), the heuristic bundle upper-bound schedule, the single-iteration rank
prediction step (Algorithm 3.2, `jcm_template.tex:445–470`), and the random sparse SDP data
generator (Algorithm 5.1, `jcm_template.tex:623–635`).

## Main declarations

- `Papers.arxiv_2510_12374.heuristicBundleMax`:
  $l_{\max}(r^\star) = r^\star(r^\star + 1)/2 + r^\star$.
- `Papers.arxiv_2510_12374.BundleState`, `Papers.arxiv_2510_12374.BundleState.IsConsistent`,
  `Papers.arxiv_2510_12374.selectBundlePartition`, `Papers.arxiv_2510_12374.BundleState.update`,
  `Papers.arxiv_2510_12374.BundleState.isConsistent_update`:
  immutable bundle state and one update transition (3.1)–(3.5) preserving PSD,
  trace $\le 1$, unit-norm columns, and exact affine consistency.
- `Papers.arxiv_2510_12374.lowerApproxModel_step_eq_cond1_to_cond3` (Lemma 4.1,
  `jcm_template.tex:518–576`): proves (2.4), (2.5), and (2.6) for the updated lower approximation
  model.
- `Papers.arxiv_2510_12374.lemma2_neg_eq_counterexample`: concrete `Fin 2` counterexample showing
  that line 547's equality $F_{\mathcal{W}_{4,k+1}}(y) = -b^T y$ can fail strictly when
  $W_{k+1} \ne 0$, whereas the inequality $\ge$ required for (2.5) always holds.
- `Papers.arxiv_2510_12374.qp_reg_cond3_counterexample`: concrete `Fin 2` counterexample showing
  why (2.6) requires the unregularized QP ((2.13), $\xi = 0$) rather than regularized (2.14)
  ($\xi > 0$).
- `Papers.arxiv_2510_12374.RankPredState`, `Papers.arxiv_2510_12374.rankPredictStep`,
  `Papers.arxiv_2510_12374.argmaxGapPos_eq_of_unique_max`:
  single-iteration rank prediction state update and exact gap recovery (Algorithm 3.2,
  `jcm_template.tex:445–470`).
- `Papers.arxiv_2510_12374.randomSparseSDPOptimalPair`: constructive verification of Algorithm 5.1
  (`jcm_template.tex:623–635`) producing feasible primal–dual optimal solutions satisfying strict
  complementarity.

## Source correspondence

Formalizes Section 1.3 (`l_max`, `jcm_template.tex:131`), Section 3.1 ((3.1)–(3.5),
`jcm_template.tex:355–378`), Section 3.3, Section 4, and Section 5.1.1 of `arXiv:2510.12374v1`:
- Section 1.3 / 5.1.3 (`jcm_template.tex:131,667`): `heuristicBundleMax`.
- Equations (3.1)–(3.5) (`jcm_template.tex:355–378`): `BundleState`, `BundleState.update`,
  `BundleState.isConsistent_update`, `card_retained_selectBundlePartition`.
- Lemma 4.1 (`jcm_template.tex:518–576`): `lowerApproxModel_step_eq_cond1_to_cond3`,
  `lemma2_neg_eq_counterexample`, `qp_reg_cond3_counterexample`.
- Algorithm 3.2 (`jcm_template.tex:445–470`): `RankPredState`, `rankPredictStep`,
  `rankPredictStep_of_gt`, `argmaxGapPos_eq_of_unique_max`.
- Algorithm 5.1 (`jcm_template.tex:623–635`): `randomSparseSDPOptimalPair`.

## Formalization Notes

1. In Lemma 4.1 proof (`arXiv:2510.12374v1`, `jcm_template.tex:547`), when
   $\lambda_{\max}(\mathcal{A}^T z_{k+1} - C) \le 0$, the paper writes
   $F_{\mathcal{W}_{4,k+1}}(y) = -b^T y$. Only the lower bound
   $F_{\mathcal{W}_{4,k+1}}(y) \ge -b^T y$ holds in general (since $\mathcal{W}_{4,k+1}$ also
   contains nonzero matrices); we prove the true lower bound `≥` sufficient for (2.5)
   (`jcm_template.tex:175`) and record `lemma2_neg_eq_counterexample` for
   `README.md#formalization-notes`.
2. In Lemma 4.1 / Section 4 (`arXiv:2510.12374v1`, `jcm_template.tex:551,606–609`), condition
   (2.6) (`jcm_template.tex:179`) is proved using the optimal solution $u_k^\star$ of the
   unregularized subproblem (2.13) ($\xi = 0$, `jcm_template.tex:290`), whereas Algorithm 3.3
   (`jcm_template.tex:490`) solves subproblem (2.14) ($\xi = 10^{-8} > 0$,
   `jcm_template.tex:300`). We prove (2.6) for $\xi = 0$ and record `qp_reg_cond3_counterexample`
   showing strict failure when $\xi > 0$.
-/

public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_12374

/-! ### 1. Heuristic bundle upper bound and bundle state updates ((3.1)–(3.5)) -/

section BundleUpdate

variable {m n : ℕ}

/-- Heuristic upper bound on the number of active polyhedral bundles in low-condition-number
rank-`rStar` SDPs: $l_{\max}(r^\star) = \frac{1}{2} r^\star (r^\star + 1) + r^\star$. -/
def heuristicBundleMax (rStar : ℕ) : ℕ :=
  rStar * (rStar + 1) / 2 + rStar

/-- Definitional formula for `Papers.arxiv_2510_12374.heuristicBundleMax`. -/
lemma heuristicBundleMax_def (rStar : ℕ) :
    heuristicBundleMax rStar = rStar * (rStar + 1) / 2 + rStar := by rfl

lemma le_heuristicBundleMax_add_sub (rStar : ℕ) :
    rStar ≤ heuristicBundleMax rStar := by
  rw [heuristicBundleMax_def]
  omega

/-- State of the polyhedral bundle at iteration `k` with `l` active rank-1 atoms:
- `W`: aggregate matrix `W_k ∈ 𝕊^n` with `W_k ⪰ 0`, `trace W_k ≤ 1`;
- `P`: active unit-norm direction columns `v_{k,1}, …, v_{k,l} ∈ ℝ^n`;
- `aBar`: scalar `⟪C, W_k⟫_ℝ`;
- `BBar`: vector `A W_k`;
- `aHat`: vector `(⟪C, v_{k,j} v_{k,j}ᵀ⟫_ℝ)_{j}`;
- `BHat`: constraint columns `(A (v_{k,j} v_{k,j}ᵀ))_{j}`. -/
@[ext]
structure BundleState (m n l : ℕ) where
  /-- Aggregate symmetric matrix `W_k ∈ 𝕊^n`. -/
  W : Matrix.SymmFrobenius (Fin n)
  /-- Active direction columns `P_k = [v_{k,1}, …, v_{k,l}]`. -/
  P : Fin l → EuclideanSpace ℝ (Fin n)
  /-- Aggregate scalar `aBar_k = ⟪C, W_k⟫_ℝ`. -/
  aBar : ℝ
  /-- Aggregate constraint vector `BBar_k = A W_k`. -/
  BBar : EuclideanSpace ℝ (Fin m)
  /-- Active scalar vector `aHat_k(j) = ⟪C, v_{k,j} v_{k,j}ᵀ⟫_ℝ`. -/
  aHat : Fin l → ℝ
  /-- Active constraint vectors `BHat_k(j) = A (v_{k,j} v_{k,j}ᵀ)`. -/
  BHat : Fin l → EuclideanSpace ℝ (Fin m)

/-- Structural invariant on `BundleState`: PSD and sub-unit trace on `W`, unit-bounded columns of
`P`, and exact affine consistency of `aBar`, `BBar`, `aHat`, `BHat` with `(A, C)`. -/
@[expose] def BundleState.IsConsistent {l : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n)) (st : BundleState m n l) : Prop :=
  st.W.toMatrix.PosSemidef ∧
  st.W.toMatrix.trace ≤ 1 ∧
  (∀ j : Fin l, ‖st.P j‖ ≤ 1) ∧
  st.aBar = ⟪C, st.W⟫_ℝ ∧
  st.BBar = A st.W ∧
  (∀ j : Fin l, st.aHat j = ⟪C, Matrix.SymmFrobenius.outerSelf (st.P j)⟫_ℝ) ∧
  (∀ j : Fin l, st.BHat j = A (Matrix.SymmFrobenius.outerSelf (st.P j)))

/-- Definitional unfolding of `BundleState.IsConsistent`. -/
lemma BundleState.isConsistent_iff {l : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n)) (st : BundleState m n l) :
    st.IsConsistent A C ↔
      st.W.toMatrix.PosSemidef ∧
      st.W.toMatrix.trace ≤ 1 ∧
      (∀ j : Fin l, ‖st.P j‖ ≤ 1) ∧
      st.aBar = ⟪C, st.W⟫_ℝ ∧
      st.BBar = A st.W ∧
      (∀ j : Fin l, st.aHat j = ⟪C, Matrix.SymmFrobenius.outerSelf (st.P j)⟫_ℝ) ∧
      (∀ j : Fin l, st.BHat j = A (Matrix.SymmFrobenius.outerSelf (st.P j))) := by rfl

/-- Total-key sorting list used for selecting the smallest-weight bundles when `l > lMax - rStar`.
-/
noncomputable def bundleSortList {l : ℕ} (x : Fin l → ℝ) : List (Fin l) := by
  classical
  exact (List.finRange l).mergeSort (fun i j ↦ decide (x i < x j ∨ (x i = x j ∧ i.1 ≤ j.1)))

private lemma bundleSortList_nodup {l : ℕ} (x : Fin l → ℝ) :
    (bundleSortList x).Nodup := by
  classical
  dsimp only [bundleSortList]
  exact (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr (List.nodup_finRange l)

private lemma bundleSortList_length {l : ℕ} (x : Fin l → ℝ) :
    (bundleSortList x).length = l := by
  classical
  dsimp only [bundleSortList]
  rw [List.length_mergeSort, List.length_finRange]

/-- Partition `(pBar, pHat)` of the `l` bundle indices into aggregated positions `pBar` and
retained positions `pHat` satisfying the bundle-size cap `l_k - #pBar + rStar ≤ lMax` whenever
`rStar ≤ lMax`. -/
noncomputable def selectBundlePartition {l : ℕ} (x : Fin l → ℝ)
    (lMax rStar : ℕ) (γ₁ γ₂ : ℝ) : Finset (Fin l) × Finset (Fin l) :=
  let _ : DecidablePred fun j : Fin l ↦ x j ≤ γ₁ := Classical.decPred _
  let _ : DecidablePred fun j : Fin l ↦ x j ≤ γ₂ := Classical.decPred _
  if l ≤ lMax - rStar then
    let pBar : Finset (Fin l) := Finset.univ.filter fun j ↦ x j ≤ γ₁
    (pBar, Finset.univ \ pBar)
  else
    let need : ℕ := l - (lMax - rStar)
    let pSmallest : Finset (Fin l) := ((bundleSortList x).take need).toFinset
    let pThresh : Finset (Fin l) := Finset.univ.filter fun j ↦ x j ≤ γ₂
    let pBar : Finset (Fin l) := pThresh ∪ pSmallest
    (pBar, Finset.univ \ pBar)

/-- Number of retained bundles in `selectBundlePartition`. -/
lemma card_retained_selectBundlePartition {l : ℕ} (x : Fin l → ℝ)
    (lMax rStar : ℕ) (γ₁ γ₂ : ℝ) (hr : rStar ≤ lMax) :
    (selectBundlePartition x lMax rStar γ₁ γ₂).2.card + rStar ≤ lMax := by
  classical
  dsimp only [selectBundlePartition]
  split_ifs with hle
  · have hsub : (Finset.univ \ Finset.univ.filter (fun j : Fin l ↦ x j ≤ γ₁)).card ≤ l := by
      simpa [Fintype.card_fin] using Finset.card_le_univ
        (Finset.univ \ Finset.univ.filter (fun j : Fin l ↦ x j ≤ γ₁))
    dsimp only
    omega
  · let need : ℕ := l - (lMax - rStar)
    have hsorted_nd : (bundleSortList x).Nodup := bundleSortList_nodup x
    have hsorted_len : (bundleSortList x).length = l := bundleSortList_length x
    have htake_len : ((bundleSortList x).take need).length = need := by
      rw [List.length_take]
      have hneed : need ≤ (bundleSortList x).length := by rw [hsorted_len]; omega
      exact Nat.min_eq_left hneed
    have htake_nd : ((bundleSortList x).take need).Nodup :=
      hsorted_nd.sublist (List.take_sublist _ _)
    have hsmall_card : ((bundleSortList x).take need).toFinset.card = need := by
      rw [List.toFinset_card_of_nodup htake_nd, htake_len]
    let pBar : Finset (Fin l) :=
      (Finset.univ.filter fun j ↦ x j ≤ γ₂) ∪ ((bundleSortList x).take need).toFinset
    have hpBar_ge : need ≤ pBar.card := by
      rw [← hsmall_card]
      exact Finset.card_le_card Finset.subset_union_right
    have hcard_diff : (Finset.univ \ pBar).card = l - pBar.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    change (Finset.univ \ pBar).card + rStar ≤ lMax
    rw [hcard_diff]
    omega

/-- Retained index list of length `lHat` formed by sorting the retained finset `pHat` in
increasing order of `Fin.val`. -/
noncomputable def retainedIndexFun {l : ℕ} (pHat : Finset (Fin l)) :
    Fin pHat.card → Fin l :=
  fun j ↦ (pHat.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort]; exact j.2⟩

/-- Concatenating `pHat.card` retained columns with `rStar` new eigenvector columns `V` from
`C - A.adjoint z_{k+1}` ((3.3)). -/
noncomputable def combineColumns {n lHat rStar : ℕ}
    (PHat : Fin lHat → EuclideanSpace ℝ (Fin n)) (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    Fin (lHat + rStar) → EuclideanSpace ℝ (Fin n) :=
  Fin.addCases PHat V

/-- Concatenating retained scalar entries and new scalar entries ((3.4)). -/
def combineScalars {lHat rStar : ℕ} (aRet : Fin lHat → ℝ) (aNew : Fin rStar → ℝ) :
    Fin (lHat + rStar) → ℝ :=
  Fin.addCases aRet aNew

/-- Concatenating retained constraint vectors and new constraint vectors ((3.5)). -/
def combineVectors {m lHat rStar : ℕ}
    (BRet : Fin lHat → EuclideanSpace ℝ (Fin m)) (BNew : Fin rStar → EuclideanSpace ℝ (Fin m)) :
    Fin (lHat + rStar) → EuclideanSpace ℝ (Fin m) :=
  Fin.addCases BRet BNew

@[simp, grind =] lemma combineColumns_castAdd {n lHat rStar : ℕ}
    (PHat : Fin lHat → EuclideanSpace ℝ (Fin n)) (V : Fin rStar → EuclideanSpace ℝ (Fin n))
    (i : Fin lHat) :
    combineColumns PHat V (Fin.castAdd rStar i) = PHat i :=
  Fin.addCases_left i

@[simp, grind =] lemma combineColumns_natAdd {n lHat rStar : ℕ}
    (PHat : Fin lHat → EuclideanSpace ℝ (Fin n)) (V : Fin rStar → EuclideanSpace ℝ (Fin n))
    (j : Fin rStar) :
    combineColumns PHat V (Fin.natAdd lHat j) = V j :=
  Fin.addCases_right j

@[simp, grind =] lemma combineScalars_castAdd {lHat rStar : ℕ}
    (aRet : Fin lHat → ℝ) (aNew : Fin rStar → ℝ) (i : Fin lHat) :
    combineScalars aRet aNew (Fin.castAdd rStar i) = aRet i :=
  Fin.addCases_left i

@[simp, grind =] lemma combineScalars_natAdd {lHat rStar : ℕ}
    (aRet : Fin lHat → ℝ) (aNew : Fin rStar → ℝ) (j : Fin rStar) :
    combineScalars aRet aNew (Fin.natAdd lHat j) = aNew j :=
  Fin.addCases_right j

@[simp, grind =] lemma combineVectors_castAdd {m lHat rStar : ℕ}
    (BRet : Fin lHat → EuclideanSpace ℝ (Fin m)) (BNew : Fin rStar → EuclideanSpace ℝ (Fin m))
    (i : Fin lHat) :
    combineVectors BRet BNew (Fin.castAdd rStar i) = BRet i :=
  Fin.addCases_left i

@[simp, grind =] lemma combineVectors_natAdd {m lHat rStar : ℕ}
    (BRet : Fin lHat → EuclideanSpace ℝ (Fin m)) (BNew : Fin rStar → EuclideanSpace ℝ (Fin m))
    (j : Fin rStar) :
    combineVectors BRet BNew (Fin.natAdd lHat j) = BNew j :=
  Fin.addCases_right j

/-- Next bundle state length `lNext (l, pBar, rStar) = (Finset.univ \ pBar).card + rStar`. -/
@[expose] def nextBundleLen {l : ℕ} (pBar : Finset (Fin l)) (rStar : ℕ) : ℕ :=
  (Finset.univ \ pBar).card + rStar

/-- Definitional formula for `Papers.arxiv_2510_12374.nextBundleLen`. -/
lemma nextBundleLen_def {l : ℕ} (pBar : Finset (Fin l)) (rStar : ℕ) :
    nextBundleLen pBar rStar = (Finset.univ \ pBar).card + rStar := by rfl

/-- Bundle state update ((3.1)–(3.5)) from current state `st`, QP solution
`u = (η; x)`, aggregated index set `pBar`, new unit eigenvectors `V : Fin rStar → ℝ^n`, and
problem data `(A, C)`. Handles the zero-denominator branch `η + ∑_{j ∈ pBar} x_j = 0` by setting
`W_{k+1} = 0`, `aBar_{k+1} = 0`, `BBar_{k+1} = 0` as specified in Section 3.1. -/
noncomputable def BundleState.update {l rStar : ℕ}
    (st : BundleState m n l)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (η : ℝ) (x : Fin l → ℝ) (pBar : Finset (Fin l))
    (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    BundleState m n (nextBundleLen pBar rStar) :=
  let denom : ℝ := η + ∑ j ∈ pBar, x j
  let Wnext : Matrix.SymmFrobenius (Fin n) :=
    if denom = 0 then 0
    else (1 / denom) • (η • st.W + ∑ j ∈ pBar, x j • Matrix.SymmFrobenius.outerSelf (st.P j))
  let aBarnext : ℝ :=
    if denom = 0 then 0
    else (η * st.aBar + ∑ j ∈ pBar, x j * st.aHat j) / denom
  let BBarnext : EuclideanSpace ℝ (Fin m) :=
    if denom = 0 then 0
    else (1 / denom) • (η • st.BBar + ∑ j ∈ pBar, x j • st.BHat j)
  let pHat : Finset (Fin l) := Finset.univ \ pBar
  let idx : Fin pHat.card → Fin l := retainedIndexFun pHat
  let PHat : Fin pHat.card → EuclideanSpace ℝ (Fin n) := fun j ↦ st.P (idx j)
  let aRet : Fin pHat.card → ℝ := fun j ↦ st.aHat (idx j)
  let BRet : Fin pHat.card → EuclideanSpace ℝ (Fin m) := fun j ↦ st.BHat (idx j)
  let aNew : Fin rStar → ℝ := fun j ↦ ⟪C, Matrix.SymmFrobenius.outerSelf (V j)⟫_ℝ
  let BNew : Fin rStar → EuclideanSpace ℝ (Fin m) :=
    fun j ↦ A (Matrix.SymmFrobenius.outerSelf (V j))
  { W := Wnext
    P := combineColumns PHat V
    aBar := aBarnext
    BBar := BBarnext
    aHat := combineScalars aRet aNew
    BHat := combineVectors BRet BNew }

/-- Definitional `W` accessor for `BundleState.update`. -/
lemma BundleState.update_W {l rStar : ℕ}
    (st : BundleState m n l)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (η : ℝ) (x : Fin l → ℝ) (pBar : Finset (Fin l))
    (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    (st.update A C η x pBar V).W =
      if η + ∑ j ∈ pBar, x j = 0 then 0
      else (1 / (η + ∑ j ∈ pBar, x j)) •
        (η • st.W + ∑ j ∈ pBar, x j • Matrix.SymmFrobenius.outerSelf (st.P j)) := by rfl

/-- Definitional `aBar` accessor for `BundleState.update`. -/
lemma BundleState.update_aBar {l rStar : ℕ}
    (st : BundleState m n l)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (η : ℝ) (x : Fin l → ℝ) (pBar : Finset (Fin l))
    (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    (st.update A C η x pBar V).aBar =
      if η + ∑ j ∈ pBar, x j = 0 then 0
      else (η * st.aBar + ∑ j ∈ pBar, x j * st.aHat j) / (η + ∑ j ∈ pBar, x j) := by rfl

/-- Definitional `BBar` accessor for `BundleState.update`. -/
lemma BundleState.update_BBar {l rStar : ℕ}
    (st : BundleState m n l)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (η : ℝ) (x : Fin l → ℝ) (pBar : Finset (Fin l))
    (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    (st.update A C η x pBar V).BBar =
      if η + ∑ j ∈ pBar, x j = 0 then 0
      else (1 / (η + ∑ j ∈ pBar, x j)) • (η • st.BBar + ∑ j ∈ pBar, x j • st.BHat j) := by rfl

/-- Definitional `P` accessor for `BundleState.update`. -/
lemma BundleState.update_P {l rStar : ℕ}
    (st : BundleState m n l)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (η : ℝ) (x : Fin l → ℝ) (pBar : Finset (Fin l))
    (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    (st.update A C η x pBar V).P =
      combineColumns (fun j ↦ st.P (retainedIndexFun (Finset.univ \ pBar) j)) V := by rfl

/-- Definitional `aHat` accessor for `BundleState.update`. -/
lemma BundleState.update_aHat {l rStar : ℕ}
    (st : BundleState m n l)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (η : ℝ) (x : Fin l → ℝ) (pBar : Finset (Fin l))
    (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    (st.update A C η x pBar V).aHat =
      combineScalars (fun j ↦ st.aHat (retainedIndexFun (Finset.univ \ pBar) j))
        (fun j ↦ ⟪C, Matrix.SymmFrobenius.outerSelf (V j)⟫_ℝ) := by rfl

/-- Definitional `BHat` accessor for `BundleState.update`. -/
lemma BundleState.update_BHat {l rStar : ℕ}
    (st : BundleState m n l)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (η : ℝ) (x : Fin l → ℝ) (pBar : Finset (Fin l))
    (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    (st.update A C η x pBar V).BHat =
      combineVectors (fun j ↦ st.BHat (retainedIndexFun (Finset.univ \ pBar) j))
        (fun j ↦ A (Matrix.SymmFrobenius.outerSelf (V j))) := by rfl

/-- Preservation of consistency (`W_{k+1} ⪰ 0`, `trace W_{k+1} ≤ 1`, unit columns of `P_{k+1}`,
and exact affine formulas for `aBar_{k+1}, BBar_{k+1}, aHat_{k+1}, BHat_{k+1}`) across
`BundleState.update` ((3.1)–(3.5)). -/
theorem BundleState.isConsistent_update {l rStar : ℕ}
    {st : BundleState m n l}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)}
    (hst : st.IsConsistent A C)
    {η : ℝ} (hη : 0 ≤ η) {x : Fin l → ℝ} (hx : ∀ j, 0 ≤ x j)
    (pBar : Finset (Fin l)) {V : Fin rStar → EuclideanSpace ℝ (Fin n)} (hV : ∀ j, ‖V j‖ ≤ 1) :
    (st.update A C η x pBar V).IsConsistent A C := by
  obtain ⟨hWpsd, hWtr, hPnorm, haBar, hBBar, haHat, hBHat⟩ := hst
  set denom : ℝ := η + ∑ j ∈ pBar, x j
  have hdenom_nn : 0 ≤ denom := add_nonneg hη (Finset.sum_nonneg fun j _ ↦ hx j)
  have hW_psd : (st.update A C η x pBar V).W.toMatrix.PosSemidef := by
    rw [BundleState.update_W]
    split_ifs with h0
    · simpa using Matrix.PosSemidef.zero
    · rw [map_smul, map_add, map_smul, map_sum]
      refine Matrix.PosSemidef.smul ?_ (by positivity)
      refine (hWpsd.smul hη).add (Matrix.posSemidef_sum pBar fun j _ ↦ ?_)
      rw [map_smul]
      exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf (st.P j)).smul (hx j)
  have hW_tr : (st.update A C η x pBar V).W.toMatrix.trace ≤ 1 := by
    rw [BundleState.update_W]
    split_ifs with h0
    · simp
    · rw [map_smul, map_add, map_smul, map_sum, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.trace_sum]
      have hP_tr : ∑ j ∈ pBar,
            ((x j • Matrix.SymmFrobenius.outerSelf (st.P j)).toMatrix).trace ≤
          ∑ j ∈ pBar, x j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [map_smul, Matrix.trace_smul, smul_eq_mul, trace_outerSelf_eq_norm_sq]
        have hsq : ‖st.P j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (st.P j), hPnorm j]
        nlinarith [hx j]
      have hW_b : η * st.W.toMatrix.trace ≤ η := by nlinarith
      have hsum_le : η * st.W.toMatrix.trace +
          ∑ j ∈ pBar, ((x j • Matrix.SymmFrobenius.outerSelf (st.P j)).toMatrix).trace ≤
          denom := by linarith
      have h1 := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / denom by positivity)
      exact h1.trans_eq (one_div_mul_cancel h0)
  have haBar_eq : (st.update A C η x pBar V).aBar = ⟪C, (st.update A C η x pBar V).W⟫_ℝ := by
    rw [BundleState.update_aBar, BundleState.update_W]
    split_ifs with h0
    · simp
    · rw [inner_smul_right, inner_add_right, inner_smul_right, inner_sum, ← haBar]
      have hinner_smul : ∀ j ∈ pBar,
          ⟪C, x j • Matrix.SymmFrobenius.outerSelf (st.P j)⟫_ℝ = x j * st.aHat j := fun j _ ↦ by
        rw [inner_smul_right, haHat j]
      rw [Finset.sum_congr rfl hinner_smul, one_div_mul_eq_div]
  have hBBar_eq : (st.update A C η x pBar V).BBar = A (st.update A C η x pBar V).W := by
    rw [BundleState.update_BBar, BundleState.update_W]
    split_ifs with h0
    · simp
    · rw [map_smul, map_add, map_smul, map_sum, ← hBBar]
      have hmap_smul : ∀ j ∈ pBar,
          A (x j • Matrix.SymmFrobenius.outerSelf (st.P j)) = x j • st.BHat j := fun j _ ↦ by
        rw [map_smul, hBHat j]
      rw [Finset.sum_congr rfl hmap_smul]
  refine ⟨hW_psd, hW_tr, ?_, haBar_eq, hBBar_eq, ?_, ?_⟩
  · intro j
    rw [BundleState.update_P]
    refine Fin.addCases (motive := fun k ↦ ‖combineColumns
      (fun i ↦ st.P (retainedIndexFun (Finset.univ \ pBar) i)) V k‖ ≤ 1) ?_ ?_ j
    · intro i; rw [combineColumns_castAdd]; exact hPnorm _
    · intro i; rw [combineColumns_natAdd]; exact hV _
  · intro j
    rw [BundleState.update_aHat]
    refine Fin.addCases (motive := fun k ↦ combineScalars
      (fun i ↦ st.aHat (retainedIndexFun (Finset.univ \ pBar) i))
      (fun i ↦ ⟪C, Matrix.SymmFrobenius.outerSelf (V i)⟫_ℝ) k =
      ⟪C, Matrix.SymmFrobenius.outerSelf ((st.update A C η x pBar V).P k)⟫_ℝ) ?_ ?_ j
    · intro i
      rw [combineScalars_castAdd, BundleState.update_P, combineColumns_castAdd]
      exact haHat _
    · intro i
      rw [combineScalars_natAdd, BundleState.update_P, combineColumns_natAdd]
  · intro j
    rw [BundleState.update_BHat]
    refine Fin.addCases (motive := fun k ↦ combineVectors
      (fun i ↦ st.BHat (retainedIndexFun (Finset.univ \ pBar) i))
      (fun i ↦ A (Matrix.SymmFrobenius.outerSelf (V i))) k =
      A (Matrix.SymmFrobenius.outerSelf ((st.update A C η x pBar V).P k))) ?_ ?_ j
    · intro i
      rw [combineVectors_castAdd, BundleState.update_P, combineColumns_castAdd]
      exact hBHat _
    · intro i
      rw [combineVectors_natAdd, BundleState.update_P, combineColumns_natAdd]

end BundleUpdate

/-! ### 2. Lemma 4.1: Verification of conditions (2.4)–(2.6) -/

section Lemma2

variable {m n : ℕ}

/-- Lower bound on `lowerApproxModel` by evaluating any symmetric matrix in `polyhedralBundleSet4`.
-/
theorem le_lowerApproxModel_of_mem_polyhedralBundleSet4 {l : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : EuclideanSpace ℝ (Fin m)) {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ polyhedralBundleSet4 W P ρ) :
    -⟪b, y⟫_ℝ + ⟪X, A.adjoint y - C⟫_ℝ ≤ lowerApproxModel A b C W P ρ y := by
  obtain ⟨η, x, hη, hx0, hsum, rfl⟩ := hX
  let u : EuclideanSpace ℝ (Fin (l + 1)) := WithLp.toLp 2 (Fin.cases η x)
  have hu : u ∈ simplexBall (l + 1) ρ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · refine Fin.cases hη hx0 i
    · simpa [u, Fin.sum_univ_succ] using hsum
  have hcomp := (isCompact_and_convex_simplexBall (l + 1) hρ).1
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (l + 1)) ↦
      ⟪polyhedralDataOp A W P v, y⟫_ℝ - ⟪polyhedralDataVec C W P, v⟫_ℝ) :=
    (continuous_inner.comp ((polyhedralDataOp A W P).continuous.prodMk continuous_const)).sub
      (continuous_inner.comp (continuous_const.prodMk continuous_id))
  have hbdd : BddAbove ((fun v : EuclideanSpace ℝ (Fin (l + 1)) ↦
      ⟪polyhedralDataOp A W P v, y⟫_ℝ - ⟪polyhedralDataVec C W P, v⟫_ℝ) ''
      simplexBall (l + 1) ρ) :=
    (hcomp.image hcont).bddAbove
  have heq : ⟪polyhedralDataOp A W P u, y⟫_ℝ - ⟪polyhedralDataVec C W P, u⟫_ℝ =
      ⟪polyhedralBundleMatrix W P η x, A.adjoint y - C⟫_ℝ := by
    rw [polyhedralDataOp_apply_eq, inner_polyhedralDataVec_eq,
      ← ContinuousLinearMap.adjoint_inner_right, inner_sub_right, real_inner_comm C]
    congr 1
  rw [lowerApproxModel_def]
  have hsup := le_csSup hbdd ⟨u, hu, rfl⟩
  dsimp only at hsup
  rw [heq] at hsup
  linarith

/-- Linearization identity used in Lemma 4.1:
`-bᵀ y + ⟪X, Aᵀ y - C⟫ = (-bᵀ z + ⟪X, Aᵀ z - C⟫) + ⟪-b + A X, y - z⟫`. -/
private lemma affine_cut_identity
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n))
    (y z : EuclideanSpace ℝ (Fin m)) :
    -⟪b, y⟫_ℝ + ⟪X, A.adjoint y - C⟫_ℝ =
      (-⟪b, z⟫_ℝ + ⟪X, A.adjoint z - C⟫_ℝ) + ⟪-b + A X, y - z⟫_ℝ := by
  have hadj : ⟪A X, y - z⟫_ℝ = ⟪X, A.adjoint y - A.adjoint z⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, map_sub]
  rw [inner_add_left, inner_neg_left, inner_sub_right b y z, hadj]
  have hC : ⟪X, A.adjoint y - A.adjoint z⟫_ℝ =
      ⟪X, A.adjoint y - C⟫_ℝ - ⟪X, A.adjoint z - C⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  rw [hC]
  ring

private lemma sum_retainedIndexFun_eq {l : ℕ} {α : Type*} [AddCommMonoid α]
    (pHat : Finset (Fin l)) (g : Fin l → α) :
    (∑ j : Fin pHat.card, g (retainedIndexFun pHat j)) = ∑ j ∈ pHat, g j := by
  let sList : List (Fin l) := pHat.sort (· ≤ ·)
  have hsList_nd : sList.Nodup := Finset.sort_nodup pHat (· ≤ ·)
  have hsList_len : sList.length = pHat.card := Finset.length_sort (· ≤ ·)
  have hsList_finset : sList.toFinset = pHat := Finset.sort_toFinset pHat (· ≤ ·)
  have hsum1 : (∑ j : Fin pHat.card, g (retainedIndexFun pHat j)) = (sList.map g).sum := by
    have heq : (∑ j : Fin pHat.card, g (retainedIndexFun pHat j)) =
        ∑ j : Fin sList.length, g (sList[j.1]) := by
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hsList_len.symm ▸ j.2⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro k _; exact ⟨⟨k.1, hsList_len ▸ k.2⟩, Finset.mem_univ _, rfl⟩
      · intro j _; rfl
    have hlist : (List.ofFn fun j : Fin sList.length ↦ g (sList[j.1])) = sList.map g := by
      calc (List.ofFn fun j : Fin sList.length ↦ g (sList[j.1]))
          = (List.ofFn fun j : Fin sList.length ↦ sList[j.1]).map g := by
              rw [List.map_ofFn]; rfl
        _ = sList.map g := by rw [List.ofFn_getElem]
    rw [heq, ← List.sum_ofFn, hlist]
  have hsum2 : (sList.map g).sum = ∑ j ∈ pHat, g j := by
    rw [← hsList_finset, ← List.sum_toFinset _ hsList_nd]
  exact hsum1.trans hsum2

/-- Helper: decomposing `W_k^* = polyhedralBundleMatrix st.W st.P η x` into its updated
representation in `polyhedralBundleSet4 st'.W st'.P ρ`. -/
theorem bundleStar_mem_polyhedralBundleSet4_update {l rStar : ℕ}
    {st : BundleState m n l}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    {η : ℝ} (hη : 0 ≤ η) {x : Fin l → ℝ} (hx : ∀ j, 0 ≤ x j)
    {ρ : ℝ} (hsum : η + ∑ j, x j ≤ ρ)
    (pBar : Finset (Fin l)) (V : Fin rStar → EuclideanSpace ℝ (Fin n)) :
    polyhedralBundleMatrix st.W st.P η x ∈
      polyhedralBundleSet4 (st.update A C η x pBar V).W (st.update A C η x pBar V).P ρ := by
  set pHat : Finset (Fin l) := Finset.univ \ pBar
  set η' : ℝ := η + ∑ j ∈ pBar, x j
  have hη' : 0 ≤ η' := add_nonneg hη (Finset.sum_nonneg fun j _ ↦ hx j)
  let xRet : Fin pHat.card → ℝ := fun j ↦ x (retainedIndexFun pHat j)
  let xNext : Fin (nextBundleLen pBar rStar) → ℝ := Fin.addCases xRet (fun _ ↦ 0)
  have hxNext : ∀ j, (0 : ℝ) ≤ xNext j := fun j ↦ by
    refine Fin.addCases (motive := fun t ↦ (0 : ℝ) ≤ xNext t) ?_ ?_ j
    · intro i
      have hxL : xNext (Fin.castAdd rStar i) = xRet i := Fin.addCases_left i
      rw [hxL]
      exact hx (retainedIndexFun pHat i)
    · intro k
      have hxR : xNext (Fin.natAdd pHat.card k) = 0 := Fin.addCases_right k
      rw [hxR]
  have hsum_ret : ∑ j : Fin pHat.card, xRet j = ∑ j ∈ pHat, x j :=
    sum_retainedIndexFun_eq pHat x
  have hsum_next : ∑ j : Fin (nextBundleLen pBar rStar), xNext j = ∑ j ∈ pHat, x j := by
    change ∑ j : Fin (pHat.card + rStar), Fin.addCases xRet (fun _ ↦ 0) j = ∑ j ∈ pHat, x j
    rw [Fin.sum_univ_add]
    simp [hsum_ret]
  have hsum_tot : η' + ∑ j, xNext j ≤ ρ := by
    rw [hsum_next]
    have hpart : ∑ j ∈ pBar, x j + ∑ j ∈ pHat, x j = ∑ j : Fin l, x j := by
      have hdisj : Disjoint pBar pHat := disjoint_sdiff_self_right
      have hunion : pBar ∪ pHat = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.sum_union hdisj, hunion]
    linarith
  refine ⟨η', xNext, hη', hxNext, hsum_tot, ?_⟩
  have hW_eq : η' • (st.update A C η x pBar V).W =
      η • st.W + ∑ j ∈ pBar, x j • Matrix.SymmFrobenius.outerSelf (st.P j) := by
    rw [BundleState.update_W]
    split_ifs with h0
    · rw [smul_zero]
      have hη0 : η = 0 := by linarith [Finset.sum_nonneg fun j (_ : j ∈ pBar) ↦ hx j]
      have hsum0 : ∑ j ∈ pBar, x j = 0 := by linarith
      have hx0 : ∀ j ∈ pBar, x j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx j).mp hsum0
      rw [hη0, zero_smul, zero_add]
      symm
      exact Finset.sum_eq_zero fun j hj ↦ by rw [hx0 j hj, zero_smul]
    · rw [smul_smul, mul_one_div_cancel h0, one_smul]
  have hP_eq : ∑ j : Fin (nextBundleLen pBar rStar),
        xNext j • Matrix.SymmFrobenius.outerSelf ((st.update A C η x pBar V).P j) =
      ∑ j ∈ pHat, x j • Matrix.SymmFrobenius.outerSelf (st.P j) := by
    rw [BundleState.update_P]
    have hsum_split : (∑ j : Fin (nextBundleLen pBar rStar),
        xNext j • Matrix.SymmFrobenius.outerSelf
          (combineColumns (fun i ↦ st.P (retainedIndexFun pHat i)) V j)) =
        (∑ i : Fin pHat.card,
          xNext (Fin.castAdd rStar i) • Matrix.SymmFrobenius.outerSelf
            (combineColumns (fun k ↦ st.P (retainedIndexFun pHat k)) V (Fin.castAdd rStar i))) +
        (∑ j : Fin rStar,
          xNext (Fin.natAdd pHat.card j) • Matrix.SymmFrobenius.outerSelf
            (combineColumns (fun k ↦ st.P (retainedIndexFun pHat k)) V
              (Fin.natAdd pHat.card j))) :=
      Fin.sum_univ_add (fun t : Fin (pHat.card + rStar) ↦
        xNext t • Matrix.SymmFrobenius.outerSelf
          (combineColumns (fun i ↦ st.P (retainedIndexFun pHat i)) V t))
    have hleft : ∀ i : Fin pHat.card,
        xNext (Fin.castAdd rStar i) • Matrix.SymmFrobenius.outerSelf
          (combineColumns (fun k ↦ st.P (retainedIndexFun pHat k)) V (Fin.castAdd rStar i)) =
        xRet i • Matrix.SymmFrobenius.outerSelf (st.P (retainedIndexFun pHat i)) := fun i ↦ by
      rw [combineColumns_castAdd]
      have hxL : xNext (Fin.castAdd rStar i) = xRet i := Fin.addCases_left i
      rw [hxL]
    have hright : ∀ j : Fin rStar,
        xNext (Fin.natAdd pHat.card j) • Matrix.SymmFrobenius.outerSelf
          (combineColumns (fun k ↦ st.P (retainedIndexFun pHat k)) V (Fin.natAdd pHat.card j)) =
        0 := fun j ↦ by
      have hxR : xNext (Fin.natAdd pHat.card j) = 0 := Fin.addCases_right j
      rw [hxR, zero_smul]
    rw [hsum_split, Finset.sum_congr rfl (fun i _ ↦ hleft i),
      Finset.sum_congr rfl (fun j _ ↦ hright j), Finset.sum_const_zero, add_zero]
    exact sum_retainedIndexFun_eq pHat (fun j ↦ x j • Matrix.SymmFrobenius.outerSelf (st.P j))
  have hpart : ∑ j : Fin l, x j • Matrix.SymmFrobenius.outerSelf (st.P j) =
      (∑ j ∈ pBar, x j • Matrix.SymmFrobenius.outerSelf (st.P j)) +
        (∑ j ∈ pHat, x j • Matrix.SymmFrobenius.outerSelf (st.P j)) := by
    have hdisj : Disjoint pBar pHat := disjoint_sdiff_self_right
    have hunion : pBar ∪ pHat = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← Finset.sum_union hdisj, hunion]
  rw [polyhedralBundleMatrix_def, polyhedralBundleMatrix_def, hW_eq, hP_eq, hpart]
  abel

/-- **Lemma 4.1 (`jcm_template.tex:518–576`)**: Under consistency of `st`, `0 ≤ ρ`, `0 < t`,
`rStar > 0` with `V` containing a unit eigenvector of `C - A.adjoint zNext` for its smallest
eigenvalue (`maxEig` of `A.adjoint zNext - C`), and unregularized QP minimizer
`uStar ∈ simplexBall (l + 1) ρ` (`ξ = 0`, `zNext = y + t (b - B uStar)`), the updated polyhedral
model `F_{k+1} = lowerApproxModel A b C st'.W st'.P ρ` satisfies all three bundle conditions:
1. (2.4): `F_{k+1}(y') ≤ F(y')` for all `y'`;
2. (2.5): `∃ g_{k+1} ∈ ∂F(z_{k+1})` such that
   `F(z_{k+1}) + ⟪g_{k+1}, y' - z_{k+1}⟫ ≤ F_{k+1}(y')`;
3. (2.6): `F_k(z_{k+1}) + ⟪(1 / t) • (y_k - z_{k+1}), y' - z_{k+1}⟫ ≤ F_{k+1}(y')`. -/
theorem lowerApproxModel_step_eq_cond1_to_cond3 [NeZero n] {l rStar : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {st : BundleState m n l} (hst : BundleState.IsConsistent A C st)
    {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t)
    {y : EuclideanSpace ℝ (Fin m)}
    {uStar : EuclideanSpace ℝ (Fin (l + 1))} (huStar : uStar ∈ simplexBall (l + 1) ρ)
    (hmin_u : ∀ u ∈ simplexBall (l + 1) ρ,
      polyhedralQPObj A b C st.W st.P t 0 y uStar ≤
        polyhedralQPObj A b C st.W st.P t 0 y u)
    (pBar : Finset (Fin l))
    {V : Fin rStar → EuclideanSpace ℝ (Fin n)} (hV_norm : ∀ j, ‖V j‖ ≤ 1)
    (hV_eig : let zNext := y + t • (b - polyhedralDataOp A st.W st.P uStar)
      ∃ j₀ : Fin rStar, ‖V j₀‖ = 1 ∧
        (A.adjoint zNext - C).toMatrix *ᵥ (V j₀).ofLp =
          maxEig (A.adjoint zNext - C) • (V j₀).ofLp) :
    let zNext := y + t • (b - polyhedralDataOp A st.W st.P uStar)
    let st' := st.update A C (uStar.ofLp 0) (fun j ↦ uStar.ofLp j.succ) pBar V
    (∀ y', lowerApproxModel A b C st'.W st'.P ρ y' ≤ dualPenalty A b C ρ y') ∧
    (∃ g : EuclideanSpace ℝ (Fin m),
      (∀ w, dualPenalty A b C ρ zNext + ⟪g, w - zNext⟫_ℝ ≤ dualPenalty A b C ρ w) ∧
      (∀ y', dualPenalty A b C ρ zNext + ⟪g, y' - zNext⟫_ℝ ≤
        lowerApproxModel A b C st'.W st'.P ρ y')) ∧
    (∀ y', lowerApproxModel A b C st.W st.P ρ zNext +
        ⟪(1 / t) • (y - zNext), y' - zNext⟫_ℝ ≤
      lowerApproxModel A b C st'.W st'.P ρ y') := by
  intro zNext st'
  have hst' : BundleState.IsConsistent A C st' :=
    BundleState.isConsistent_update hst (huStar.1 0) (fun j ↦ huStar.1 j.succ) pBar hV_norm
  have hcond1 : ∀ y', lowerApproxModel A b C st'.W st'.P ρ y' ≤ dualPenalty A b C ρ y' :=
    fun y' ↦ lowerApproxModel_le_dualPenalty hρ hst'.1 hst'.2.1 hst'.2.2.1 y'
  have hcond2 : ∃ g : EuclideanSpace ℝ (Fin m),
      (∀ w, dualPenalty A b C ρ zNext + ⟪g, w - zNext⟫_ℝ ≤ dualPenalty A b C ρ w) ∧
      (∀ y', dualPenalty A b C ρ zNext + ⟪g, y' - zNext⟫_ℝ ≤
        lowerApproxModel A b C st'.W st'.P ρ y') := by
    by_cases hpos : 0 < maxEig (A.adjoint zNext - C)
    · obtain ⟨j₀, hj₀_norm, hj₀_vec⟩ := hV_eig
      let v : EuclideanSpace ℝ (Fin n) := V j₀
      let Xv : Matrix.SymmFrobenius (Fin n) := ρ • Matrix.SymmFrobenius.outerSelf v
      let g : EuclideanSpace ℝ (Fin m) := -b + ρ • A (Matrix.SymmFrobenius.outerSelf v)
      have hg_sub : ∀ w, dualPenalty A b C ρ zNext + ⟪g, w - zNext⟫_ℝ ≤ dualPenalty A b C ρ w :=
        eigenvectorSubgradient_mem_subgrad hρ hj₀_norm hj₀_vec hpos.le
      have hXv_mem4 : Xv ∈ polyhedralBundleSet4 st'.W st'.P ρ := by
        let pHatCard : ℕ := (Finset.univ \ pBar).card
        let idxCol : Fin (nextBundleLen pBar rStar) := Fin.natAdd pHatCard j₀
        let xvec : Fin (nextBundleLen pBar rStar) → ℝ := fun k ↦ if k = idxCol then ρ else 0
        refine ⟨0, xvec, le_rfl, fun k ↦ by dsimp [xvec]; split_ifs <;> [exact hρ; exact le_rfl],
          ?_, ?_⟩
        · simp [xvec]
        · rw [polyhedralBundleMatrix_def, zero_smul, zero_add]
          rw [Finset.sum_eq_single idxCol]
          · dsimp only [xvec, Xv]
            simp only [↓reduceIte]
            congr 2
            dsimp only [st']
            rw [BundleState.update_P]
            exact (combineColumns_natAdd _ V j₀).symm
          · intro k _ hk
            dsimp only [xvec]
            simp only [hk, ↓reduceIte, zero_smul]
          · intro hmem
            exact absurd (Finset.mem_univ idxCol) hmem
      have hFzNext : dualPenalty A b C ρ zNext = -⟪b, zNext⟫_ℝ + ⟪Xv, A.adjoint zNext - C⟫_ℝ := by
        rw [dualPenalty_def, maxEigPos_def, max_eq_left hpos.le]
        congr 1
        dsimp only [Xv]
        rw [inner_smul_left, RCLike.conj_to_real, Matrix.SymmFrobenius.inner_outerSelf_left,
          hj₀_vec, dotProduct_smul, smul_eq_mul]
        have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, sq]
        rw [hvv, hj₀_norm, one_pow, mul_one]
      refine ⟨g, hg_sub, fun y' ↦ ?_⟩
      have hcut := le_lowerApproxModel_of_mem_polyhedralBundleSet4 A b C st'.W st'.P hρ y' hXv_mem4
      have hid := affine_cut_identity A b C Xv y' zNext
      have hg_eq : -b + A Xv = g := by
        dsimp only [Xv, g]
        rw [map_smul]
      rw [hFzNext, ← hg_eq, ← hid]
      exact hcut
    · push Not at hpos
      have hg_sub : ∀ w, dualPenalty A b C ρ zNext + ⟪-b, w - zNext⟫_ℝ ≤
          dualPenalty A b C ρ w :=
        neg_b_mem_subgrad_of_maxEig_nonpos hρ hpos
      have hzero_mem4 : (0 : Matrix.SymmFrobenius (Fin n)) ∈ polyhedralBundleSet4 st'.W st'.P ρ :=
        ⟨0, fun _ ↦ 0, le_rfl, fun _ ↦ le_rfl, by simpa using hρ,
          by simp [polyhedralBundleMatrix_def]⟩
      have hFzNext : dualPenalty A b C ρ zNext = -⟪b, zNext⟫_ℝ := by
        rw [dualPenalty_def, maxEigPos_def, max_eq_right hpos, mul_zero, add_zero]
      refine ⟨-b, hg_sub, fun y' ↦ ?_⟩
      have hcut := le_lowerApproxModel_of_mem_polyhedralBundleSet4 A b C st'.W st'.P hρ y'
        hzero_mem4
      rw [inner_zero_left, add_zero] at hcut
      rw [hFzNext, inner_neg_left, inner_sub_right]
      linarith
  have hcond3 : ∀ y', lowerApproxModel A b C st.W st.P ρ zNext +
      ⟪(1 / t) • (y - zNext), y' - zNext⟫_ℝ ≤
      lowerApproxModel A b C st'.W st'.P ρ y' := by
    intro y'
    have hqp := proximal_lowerApprox_eq_of_qp_min hρ ht huStar hmin_u
    have hval := hqp.2
    let Wstar : Matrix.SymmFrobenius (Fin n) :=
      polyhedralBundleMatrix st.W st.P (uStar.ofLp 0) (fun j ↦ uStar.ofLp j.succ)
    have hWstar_mem4 : Wstar ∈ polyhedralBundleSet4 st'.W st'.P ρ :=
      bundleStar_mem_polyhedralBundleSet4_update A C (huStar.1 0) (fun j ↦ huStar.1 j.succ)
        (by simpa [Fin.sum_univ_succ] using huStar.2) pBar V
    have hcut := le_lowerApproxModel_of_mem_polyhedralBundleSet4 A b C st'.W st'.P hρ y'
      hWstar_mem4
    have hz_eq : (1 / t) • (y - zNext) = -b + A Wstar := by
      have hzdef : zNext = y + t • (b - polyhedralDataOp A st.W st.P uStar) := rfl
      have hdiff : y - zNext = (-t) • (b - polyhedralDataOp A st.W st.P uStar) := by
        rw [hzdef]; module
      rw [hdiff, smul_smul, show (1 / t) * (-t) = -1 by field_simp [ht.ne'], neg_one_smul,
        neg_sub, polyhedralDataOp_apply_eq]
      change A Wstar - b = -b + A Wstar
      abel
    have hFz : lowerApproxModel A b C st.W st.P ρ zNext =
        -⟪b, zNext⟫_ℝ + ⟪Wstar, A.adjoint zNext - C⟫_ℝ := by
      have hval' : lowerApproxModel A b C st.W st.P ρ zNext =
          -⟪b, zNext⟫_ℝ + ⟪polyhedralDataOp A st.W st.P uStar, zNext⟫_ℝ -
            ⟪polyhedralDataVec C st.W st.P, uStar⟫_ℝ := hval
      have hadj_z : ⟪polyhedralDataOp A st.W st.P uStar, zNext⟫_ℝ =
          ⟪Wstar, A.adjoint zNext⟫_ℝ := by
        rw [polyhedralDataOp_apply_eq]
        exact (ContinuousLinearMap.adjoint_inner_right A Wstar zNext).symm
      have hC_w : ⟪polyhedralDataVec C st.W st.P, uStar⟫_ℝ = ⟪Wstar, C⟫_ℝ := by
        rw [inner_polyhedralDataVec_eq, real_inner_comm C Wstar]
      rw [hval', hadj_z, hC_w, inner_sub_right]
      ring
    rw [hz_eq, hFz, ← affine_cut_identity A b C Wstar y' zNext]
    exact hcut
  exact ⟨hcond1, hcond2, hcond3⟩

/-- Counterexample for Lemma 4.1 (`jcm_template.tex:547`): when `λ_max(Aᵀ z_{k+1} - C) ≤ 0`, the
paper writes $F_{\mathcal{W}_{4,k+1}}(y) = -b^T y$, whereas only `≥ -b^T y` holds in general
whenever $\mathcal{W}_{4,k+1}$ contains a nonzero PSD atom. Here on a `Fin 2` SDP satisfying both
Slater conditions (Assumptions 1.1–1.2) with `A(X) = X_{00}`, `b = 1`, `C = I`, `W = E_{00}`,
`P = [e_0]`, `z = 0` (`maxEig (-C) = -1 ≤ 0`), and `y = 2`, we have
`-⟪b, y⟫_ℝ = -2 < 0 ≤ lowerApproxModel A b C W P 2 y`. -/
theorem lemma2_neg_eq_counterexample :
    let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := sdpConstraintOp ![A0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1
    let W : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let P : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    HasPrimalSlater A b ∧ HasDualSlater A C ∧
      maxEig (A.adjoint z - C) ≤ 0 ∧
      -⟪b, y⟫_ℝ < lowerApproxModel A b C W P 2 y := by
  let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := sdpConstraintOp ![A0]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let C : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1
  let W : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let P : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hC_one : C.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hPsl : HasPrimalSlater A b := by
    refine ⟨C, ?_, by rw [hC_one]; exact Matrix.PosDef.one⟩
    ext i; fin_cases i
    change (sdpConstraintOp ![A0] C).ofLp 0 = b.ofLp 0
    rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one, inner_add_right,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_right]
    simp [A0, b, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hDsl : HasDualSlater A C :=
    ⟨0, C, by simp [sdpSlack_zero], by rw [hC_one]; exact Matrix.PosDef.one⟩
  refine ⟨hPsl, hDsl, ?_, ?_⟩
  · have hz0 : A.adjoint z = 0 := by
      rw [adjoint_sdpConstraintOp_apply]
      simp [z]
    rw [hz0, zero_sub, maxEig_neg_eq_neg_minEig]
    have hneg_psd : C.toMatrix.PosSemidef := by
      rw [hC_one]; exact Matrix.PosDef.one.posSemidef
    linarith [(posSemidef_iff_minEig_nonneg C).mp hneg_psd]
  · have hmem4 : (2 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 ∈
        polyhedralBundleSet4 W P 2 := by
      refine ⟨2, fun _ ↦ 0, by norm_num, fun _ ↦ le_rfl, by norm_num, ?_⟩
      simp [polyhedralBundleMatrix_def, W]
    have hlb := le_lowerApproxModel_of_mem_polyhedralBundleSet4 A b C W P (by norm_num) y hmem4
    have hA : A (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0) = WithLp.toLp 2 ![1] := by
      ext i; fin_cases i
      change (sdpConstraintOp ![A0] _).ofLp 0 = 1
      rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one,
        Matrix.SymmFrobenius.inner_symmSingle_self_left]
      simp
    have hinner : ⟪(2 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0,
        A.adjoint y - C⟫_ℝ = 2 := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right]
      have hadj : ⟪Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0, A.adjoint y⟫_ℝ =
          ⟪A (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0), y⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right A _ y
      rw [hadj, hA]
      have hy_in : ⟪WithLp.toLp 2 (![1] : Fin 1 → ℝ), y⟫_ℝ = 2 := by
        simp [PiLp.inner_apply, y]
      have hC_in : ⟪Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0, C⟫_ℝ = 1 := by
        rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
        simp [C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      rw [hy_in, hC_in]
      norm_num
    have hby : -⟪b, y⟫_ℝ = -2 := by simp [b, y, PiLp.inner_apply]
    linarith

/-- Concrete `Fin 2` counterexample on a strictly complementary, unique-primal-optimal SDP
satisfying linear independence of constraints, both Slater conditions (Assumptions 1.1–1.2), and
the exact penalty threshold $\rho = 2 > 1 = \sup_{X^\star \in P^\star} \mathrm{Tr}(X^\star)$,
showing why Lemma 4.1 requires the unregularized QP ((2.13), `ξ = 0`) for condition (2.6) rather
than regularized (2.14) (`ξ > 0`): for `A(X) = X_{00}`, `b = 1`, `C = E_{11}`, consistent
`st : BundleState 1 2 1` (`W = E_{00}`, `P = [e_0]`), `ρ = 2`, `t = 1`, `y = 0`, and `ξ = 1`, the
minimizer of (2.14) on `simplexBall 2 2` is `uReg = (1/3, 1/3)` giving `zReg = 1/3`, unit top
eigenvector `e_0` of `A.adjoint zReg - C`, and for every aggregation subset `pBar` the updated
bundle state `st' = st.update A C (uReg 0) (uReg ∘ Fin.succ) pBar (fun _ ↦ e_0)` stays consistent
and satisfies `F_{k+1}(y) = 0 < 1/9 ≤ F_k(zReg) + ⟪(1/t)(y - zReg), y - zReg⟫`, strictly violating
(2.6). -/
theorem qp_reg_cond3_counterexample :
    let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := sdpConstraintOp ![A0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let XStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let st : BundleState 1 2 1 :=
      { W := XStar
        P := fun _ ↦ e0
        aBar := 0
        BBar := WithLp.toLp 2 ![1]
        aHat := fun _ ↦ 0
        BHat := fun _ ↦ WithLp.toLp 2 ![1] }
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let uReg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 3]
    let zReg : EuclideanSpace ℝ (Fin 1) := y + (1 : ℝ) • (b - polyhedralDataOp A st.W st.P uReg)
    LinearIndependent ℝ ![A0] ∧
      HasPrimalSlater A b ∧ HasDualSlater A C ∧
      IsPrimalOptimal A b C XStar ∧ (∀ X, IsPrimalOptimal A b C X → X = XStar) ∧
      IsDualOptimal A b C yStar SStar ∧ XStar.toMatrix.rank + SStar.toMatrix.rank = 2 ∧
      (∀ X, IsPrimalOptimal A b C X → X.toMatrix.trace < 2) ∧
      st.IsConsistent A C ∧
      uReg ∈ simplexBall 2 2 ∧
      (∀ u ∈ simplexBall 2 2,
        polyhedralQPObj A b C st.W st.P 1 1 y uReg ≤ polyhedralQPObj A b C st.W st.P 1 1 y u) ∧
      ‖e0‖ = 1 ∧
      (A.adjoint zReg - C).toMatrix *ᵥ e0.ofLp = maxEig (A.adjoint zReg - C) • e0.ofLp ∧
      (∀ pBar : Finset (Fin 1),
        let st' := st.update A C (uReg.ofLp 0) (fun j ↦ uReg.ofLp j.succ) pBar (fun _ : Fin 1 ↦ e0)
        st'.IsConsistent A C ∧
          lowerApproxModel A b C st'.W st'.P 2 y <
            lowerApproxModel A b C st.W st.P 2 zReg +
              ⟪(1 : ℝ) • (y - zReg), y - zReg⟫_ℝ) := by
  let A0 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := sdpConstraintOp ![A0]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let XStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let st : BundleState 1 2 1 :=
    { W := XStar
      P := fun _ ↦ e0
      aBar := 0
      BBar := WithLp.toLp 2 ![1]
      aHat := fun _ ↦ 0
      BHat := fun _ ↦ WithLp.toLp 2 ![1] }
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let uReg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 3]
  let zReg : EuclideanSpace ℝ (Fin 1) := y + (1 : ℝ) • (b - polyhedralDataOp A st.W st.P uReg)
  obtain ⟨hPsl, hDsl, hXopt, hSopt, _, hrank⟩ := finTwo_slater_kkt_strict_complementarity
  have hli : LinearIndependent ℝ ![A0] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h00 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hc) 0) 0
    simpa [A0, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using h00
  have huniq : ∀ X, IsPrimalOptimal A b C X → X = XStar := by
    intro X hX
    have h00 : X.toMatrix 0 0 = 1 := by
      have h0 := congrFun (congrArg WithLp.ofLp hX.1.1) 0
      simpa [A, b, sdpConstraintOp_apply, A0, Matrix.SymmFrobenius.inner_symmSingle_self_left]
        using h0
    have h11_le : X.toMatrix 1 1 ≤ 0 := by
      have hle := hX.2 XStar hXopt.1
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at hle
      simpa [XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using hle
    have h11 : X.toMatrix 1 1 = 0 := le_antisymm h11_le hX.1.2.diag_nonneg
    have hsym : X.toMatrix 1 0 = X.toMatrix 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun X.transpose_toMatrix 0) 1
    have h01 : X.toMatrix 0 1 = 0 := by
      set c : ℝ := X.toMatrix 0 1
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX.1.2).2 ![c, -2]
      rw [star_trivial] at hq
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, h00, h11, hsym] at hq
      have hval : c * (1 * c + c * -2) + -2 * (c * c + 0 * -2) = -3 * c ^ 2 := by ring
      rw [hval] at hq
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c])
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [XStar, h00, h11, h01, hsym, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have htr_lt : ∀ X, IsPrimalOptimal A b C X → X.toMatrix.trace < 2 := by
    intro X hX
    rw [huniq X hX]
    simp [XStar, Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hAW : A st.W = WithLp.toLp 2 ![1] := by
    ext i; fin_cases i
    change (sdpConstraintOp ![A0] XStar).ofLp 0 = 1
    rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one,
      Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [XStar]
  have hAP : A (Matrix.SymmFrobenius.outerSelf e0) = WithLp.toLp 2 ![1] := by
    ext i; fin_cases i
    change (sdpConstraintOp ![A0] _).ofLp 0 = 1
    rw [sdpConstraintOp_apply, Matrix.cons_val_fin_one,
      Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [e0]
  have hCW : ⟪C, st.W⟫_ℝ = 0 := by
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [st, XStar, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hCe0 : ⟪C, Matrix.SymmFrobenius.outerSelf e0⟫_ℝ = 0 := by
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
    simp [e0, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  have hst_cons : st.IsConsistent A C := by
    refine ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [st, XStar, Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · intro _; simp [st, he0_norm]
    · exact hCW.symm
    · exact hAW.symm
    · intro _; exact hCe0.symm
    · intro _; exact hAP.symm
  have hB : ∀ u : EuclideanSpace ℝ (Fin 2),
      polyhedralDataOp A st.W st.P u = (u.ofLp 0 + u.ofLp 1) • WithLp.toLp 2 ![1] := fun u ↦ by
    change u.ofLp 0 • A st.W +
        ∑ j : Fin 1, u.ofLp j.succ • A (Matrix.SymmFrobenius.outerSelf (st.P j)) = _
    rw [Fin.sum_univ_one, hAW]
    change u.ofLp 0 • WithLp.toLp 2 ![1] +
        u.ofLp 1 • A (Matrix.SymmFrobenius.outerSelf e0) = _
    rw [hAP]
    ext i; fin_cases i; simp
  have ha0 : polyhedralDataVec C st.W st.P = 0 := by
    ext i
    fin_cases i
    · change (polyhedralDataVec C st.W st.P).ofLp 0 = 0
      rw [polyhedralDataVec_zero, hCW]
    · change (polyhedralDataVec C st.W st.P).ofLp (0 : Fin 1).succ = 0
      rw [polyhedralDataVec_succ]
      exact hCe0
  have hQP_formula : ∀ u : EuclideanSpace ℝ (Fin 2),
      polyhedralQPObj A b C st.W st.P 1 1 y u =
        (1 / 2) * (u.ofLp 0 + u.ofLp 1) ^ 2 + (1 / 2) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) -
          (u.ofLp 0 + u.ofLp 1) := fun u ↦ by
    rw [polyhedralQPObj_def, hB u, ha0, inner_zero_left, zero_sub]
    have hnorm1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have hnormB : ‖(u.ofLp 0 + u.ofLp 1) • WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ ^ 2 =
        (u.ofLp 0 + u.ofLp 1) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm1, mul_one]
    have hnormU : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hinnerB : ⟪(u.ofLp 0 + u.ofLp 1) • WithLp.toLp 2 (![1] : Fin 1 → ℝ), y + (1 : ℝ) • b⟫_ℝ =
        u.ofLp 0 + u.ofLp 1 := by
      rw [inner_smul_left, RCLike.conj_to_real]
      have hys : y + (1 : ℝ) • b = WithLp.toLp 2 ![1] := by
        ext i; fin_cases i; simp [y, b]
      rw [hys, real_inner_self_eq_norm_sq, hnorm1, mul_one]
    rw [hnormB, hnormU, hinnerB]
    ring
  have huReg_mem : uReg ∈ simplexBall 2 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [uReg], by rw [Fin.sum_univ_two]; norm_num [uReg]⟩
  have huReg_min : ∀ u ∈ simplexBall 2 2,
      polyhedralQPObj A b C st.W st.P 1 1 y uReg ≤ polyhedralQPObj A b C st.W st.P 1 1 y u := by
    intro u _
    rw [hQP_formula uReg, hQP_formula u]
    have huReg0 : uReg.ofLp 0 = 1 / 3 := by simp [uReg]
    have huReg1 : uReg.ofLp 1 = 1 / 3 := by simp [uReg]
    rw [huReg0, huReg1]
    nlinarith [sq_nonneg (u.ofLp 0 - 1 / 3), sq_nonneg (u.ofLp 1 - 1 / 3),
      sq_nonneg (u.ofLp 0 + u.ofLp 1 - 2 / 3)]
  have hzReg_eq : zReg = WithLp.toLp 2 ![1 / 3] := by
    dsimp only [zReg]
    rw [hB uReg]
    have huReg0 : uReg.ofLp 0 = 1 / 3 := by simp [uReg]
    have huReg1 : uReg.ofLp 1 = 1 / 3 := by simp [uReg]
    rw [huReg0, huReg1]
    ext i; fin_cases i; simp [y, b]; norm_num
  have hM_mat : (A.adjoint zReg - C).toMatrix = Matrix.diagonal ![1 / 3, -1] := by
    rw [adjoint_sdpConstraintOp_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hzReg_eq, A0, C, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hM_e0 : (A.adjoint zReg - C).toMatrix *ᵥ e0.ofLp = (1 / 3 : ℝ) • e0.ofLp := by
    rw [hM_mat]
    ext i; fin_cases i <;> simp [e0, Matrix.mulVec, dotProduct]
  have hmaxEig : maxEig (A.adjoint zReg - C) = 1 / 3 := by
    apply le_antisymm
    · obtain ⟨v, hv_norm, _, hq⟩ := exists_unit_eigenvector_maxEig (A.adjoint zReg - C)
      have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
        have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
      have hq_diag : v.ofLp ⬝ᵥ ((A.adjoint zReg - C).toMatrix *ᵥ v.ofLp) =
          (1 / 3) * v.ofLp 0 ^ 2 - v.ofLp 1 ^ 2 := by
        rw [hM_mat]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      nlinarith [sq_nonneg (v.ofLp 1)]
    · have hle := quadForm_le_maxEig (A.adjoint zReg - C) e0
      rw [hM_e0, he0_norm, one_pow, mul_one, dotProduct_smul, smul_eq_mul] at hle
      have hee : e0.ofLp ⬝ᵥ e0.ofLp = 1 := by simp [e0, dotProduct]
      rw [hee, mul_one] at hle
      exact hle
  have hmod_z : 0 ≤ lowerApproxModel A b C st.W st.P 2 zReg := by
    have hmem1 : (1 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 ∈
        polyhedralBundleSet4 st.W st.P 2 := by
      refine ⟨1, fun _ ↦ 0, zero_le_one, fun _ ↦ le_rfl, by norm_num, ?_⟩
      simp [polyhedralBundleMatrix_def, st, XStar]
    have h2 := le_lowerApproxModel_of_mem_polyhedralBundleSet4 A b C st.W st.P (by norm_num) zReg
      hmem1
    have hinner1 : -⟪b, zReg⟫_ℝ +
        ⟪(1 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0, A.adjoint zReg - C⟫_ℝ = 0 := by
      rw [one_smul, inner_sub_right]
      have hadj : ⟪Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0, A.adjoint zReg⟫_ℝ =
          ⟪A (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0), zReg⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right A _ zReg
      have hC0 : ⟪Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0, C⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact hCW
      rw [hadj, hAW, hC0, sub_zero]
      have hb1 : b = WithLp.toLp 2 ![1] := rfl
      rw [← hb1]
      ring
    linarith
  have hnorm_pos : ⟪(1 : ℝ) • (y - zReg), y - zReg⟫_ℝ = 1 / 9 := by
    rw [one_smul, hzReg_eq, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [y]
    norm_num
  refine ⟨hli, hPsl, hDsl, hXopt, huniq, hSopt, hrank, htr_lt, hst_cons, huReg_mem, huReg_min,
    he0_norm, by rw [hmaxEig]; exact hM_e0, fun pBar ↦ ?_⟩
  let st' := st.update A C (uReg.ofLp 0) (fun j ↦ uReg.ofLp j.succ) pBar (fun _ : Fin 1 ↦ e0)
  have hst'_cons : st'.IsConsistent A C :=
    BundleState.isConsistent_update hst_cons (huReg_mem.1 0) (fun j ↦ huReg_mem.1 j.succ) pBar
      (fun _ ↦ he0_norm.le)
  have haBar' : st'.aBar = 0 := by
    dsimp only [st', BundleState.update]
    split_ifs <;> simp [st]
  have haHat' : ∀ j, st'.aHat j = 0 := by
    intro j
    dsimp only [st', BundleState.update]
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · rw [combineScalars_castAdd]
    · rw [combineScalars_natAdd]
      exact hCe0
  have ha'0 : polyhedralDataVec C st'.W st'.P = 0 := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (polyhedralDataVec C st'.W st'.P).ofLp 0 = 0
      rw [polyhedralDataVec_zero, ← hst'_cons.2.2.2.1, haBar']
    · change (polyhedralDataVec C st'.W st'.P).ofLp j.succ = 0
      rw [polyhedralDataVec_succ, ← hst'_cons.2.2.2.2.2.1 j, haHat' j]
  have hmod'_y : lowerApproxModel A b C st'.W st'.P 2 y = 0 := by
    rw [lowerApproxModel_def]
    have hy0 : y = 0 := by ext i; fin_cases i; simp [y]
    have hfn0 : ∀ u : EuclideanSpace ℝ (Fin (nextBundleLen pBar 1 + 1)),
        ⟪polyhedralDataOp A st'.W st'.P u, y⟫_ℝ - ⟪polyhedralDataVec C st'.W st'.P, u⟫_ℝ = 0 :=
      fun u ↦ by rw [ha'0, hy0, inner_zero_left, inner_zero_right, sub_zero]
    have him : (fun u ↦ ⟪polyhedralDataOp A st'.W st'.P u, y⟫_ℝ -
          ⟪polyhedralDataVec C st'.W st'.P, u⟫_ℝ) '' simplexBall (nextBundleLen pBar 1 + 1) 2 =
        {0} := by
      ext r; simp only [Set.mem_image, hfn0, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨u, _, rfl⟩; rfl, fun hr ↦ ⟨0, ⟨fun _ ↦ le_rfl, by simp⟩, hr.symm⟩⟩
    rw [him, csSup_singleton, hy0, inner_zero_right, neg_zero, zero_add]
  exact ⟨hst'_cons, by linarith⟩

end Lemma2

/-! ### 3. Rank prediction (Algorithm 3.2) and random sparse SDP generation (Algorithm 5.1) -/

section Alg4AndAlg5

/-- State of the single-iteration rank prediction procedure (Algorithm 3.2,
`jcm_template.tex:445–470`). -/
structure RankPredState where
  /-- Current prior rank estimate `r`. -/
  rankCur : ℕ
  /-- Previous iteration's predicted rank `r_{k-1}`. -/
  rankPrev : ℕ
  /-- Consecutive unchanged rank count `predcount`. -/
  predCount : ℕ
  /-- Maximum consecutive count threshold `predcountmax`. -/
  predCountMax : ℕ
  /-- Active step size `t`. -/
  stepSize : ℝ
  /-- Predicted final rank `rStar`. -/
  rankStar : ℕ

/-- Position (1-indexed) attaining the maximum of the first `r` gaps `v(i) - v(i + 1)`. -/
noncomputable def argmaxGapPos (v : ℕ → ℝ) (r : ℕ) : ℕ :=
  if h : r = 0 then 0
  else
    let gaps : Fin r → ℝ := fun i ↦ v i.1 - v (i.1 + 1)
    let chosen := (List.finRange r).foldl
      (fun a b : Fin r ↦ if gaps b > gaps a then b else a) ⟨0, Nat.pos_of_ne_zero h⟩
    chosen.1 + 1

/-- Single-iteration scalar rank-prediction state and step-size update of Algorithm 3.2
(`jcm_template.tex:445–470`), tracking `(rankCur, rankPrev, predCount, predCountMax, stepSize,
rankStar)` (omitting the heuristic bundle-reset assignment in lines 15–16, which carries no
theorem in the paper). When `predCount ≤ predCountMax`, sets
`rk = max (argmaxGapPos σ r) (argmaxGapPos λ r)` and increments `predCount` if `rk = rankPrev`
(otherwise resets to `0`). When `predCount > predCountMax`, halves `stepSize` and freezes
`rankStar = rankPrev`. -/
noncomputable def rankPredictStep (st : RankPredState) (σ lam : ℕ → ℝ) : RankPredState :=
  if st.predCount ≤ st.predCountMax then
    let rk := max (argmaxGapPos σ st.rankCur) (argmaxGapPos lam st.rankCur)
    if rk = st.rankPrev then
      { st with rankPrev := rk, predCount := st.predCount + 1 }
    else
      { st with rankPrev := rk, predCount := 0 }
  else
    { st with stepSize := st.stepSize / 2, rankStar := st.rankPrev }

/-- When the rank prediction loop terminates (`st.predCount > st.predCountMax`), `rankPredictStep`
halves the step size and outputs `st.rankPrev` as `rankStar`. -/
theorem rankPredictStep_of_gt {st : RankPredState} (h : st.predCountMax < st.predCount)
    (σ lam : ℕ → ℝ) :
    (rankPredictStep st σ lam).stepSize = st.stepSize / 2 ∧
      (rankPredictStep st σ lam).rankStar = st.rankPrev := by
  simp [rankPredictStep, not_le.mpr h]

/-- **Rank-gap recovery (Section 3.3, Algorithm 3.2)**: if the `1`-indexed position `rStar`
(`1 ≤ rStar ≤ r`) achieves a strictly largest gap `v (rStar - 1) - v rStar > v i - v (i + 1)` over
all other `i ∈ {0, …, r - 1}`, then `argmaxGapPos v r = rStar`. -/
theorem argmaxGapPos_eq_of_unique_max {v : ℕ → ℝ} {r rStar : ℕ}
    (hrStar1 : 1 ≤ rStar) (hrStar_le : rStar ≤ r)
    (hmax : ∀ i : Fin r, i.1 ≠ rStar - 1 → v i.1 - v (i.1 + 1) < v (rStar - 1) - v rStar) :
    argmaxGapPos v r = rStar := by
  have hr0 : r ≠ 0 := by omega
  dsimp only [argmaxGapPos]
  rw [dite_eq_right hr0]
  let gaps : Fin r → ℝ := fun i ↦ v i.1 - v (i.1 + 1)
  let step : Fin r → Fin r → Fin r := fun a b ↦ if gaps b > gaps a then b else a
  let jStar : Fin r := ⟨rStar - 1, by omega⟩
  have hstrict : ∀ i : Fin r, i ≠ jStar → gaps i < gaps jStar := fun i hi ↦ by
    have hne : i.1 ≠ rStar - 1 := fun h ↦ hi (Fin.ext h)
    have hsucc : rStar - 1 + 1 = rStar := by omega
    simpa [gaps, jStar, hsucc] using hmax i hne
  have hge_all : ∀ (l : List (Fin r)) (init : Fin r),
      gaps init ≤ gaps (l.foldl step init) ∧
        ∀ x ∈ l, gaps x ≤ gaps (l.foldl step init) := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨le_rfl, fun _ hx ↦ by cases hx⟩
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (step init hd)
      have hstep_init : gaps init ≤ gaps (step init hd) := by
        dsimp only [step]; split_ifs with h <;> [exact h.le; exact le_rfl]
      have hstep_hd : gaps hd ≤ gaps (step init hd) := by
        dsimp only [step]; split_ifs with h <;> [exact le_rfl; exact not_lt.mp h]
      refine ⟨hstep_init.trans h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact hstep_hd.trans h1
      · exact h2 x hxtl
  have hchosen_ge : gaps jStar ≤ gaps ((List.finRange r).foldl step ⟨0, Nat.pos_of_ne_zero hr0⟩) :=
    (hge_all (List.finRange r) ⟨0, Nat.pos_of_ne_zero hr0⟩).2 jStar (List.mem_finRange jStar)
  have hchosen_eq : (List.finRange r).foldl step ⟨0, Nat.pos_of_ne_zero hr0⟩ = jStar := by
    by_contra hne
    linarith [hstrict _ hne]
  rw [hchosen_eq]
  dsimp only [jStar]
  omega

/-- **Algorithm 5.1 (`jcm_template.tex:623–635`) verification**: Given an orthogonal matrix `U` with
`U * Uᵀ = 1` (split into `U₁ ∈ ℝ^{n×r}` and `U₂ ∈ ℝ^{n×(n-r)}`), diagonal positive definite
matrices `Σ₁ ≻ 0` and `Σ₂ ≻ 0`, linear constraint operator `A`, and dual vector `yStar`, setting
`XStar = U₁ Σ₁ U₁ᵀ`, `SStar = U₂ Σ₂ U₂ᵀ`, `C = SStar + Aᵀ yStar`, and `b = A XStar` produces
primal–dual optimal KKT solutions `(XStar, yStar, SStar)` satisfying `rank XStar = r`,
`rank SStar = n - r`, and strict complementarity `rank XStar + rank SStar = n`. -/
theorem randomSparseSDPOptimalPair {m n r : ℕ} (hr : r ≤ n)
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (U : Matrix (Fin n) (Fin n) ℝ) (hUU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (d₁ : Fin r → ℝ) (hd₁ : ∀ i, 0 < d₁ i)
    (d₂ : Fin (n - r) → ℝ) (hd₂ : ∀ j, 0 < d₂ j)
    (yStar : EuclideanSpace ℝ (Fin m)) :
    let lam : Fin n → ℝ := fun k ↦
      if hk : k.1 < r then d₁ ⟨k.1, hk⟩ else 0
    let w : Fin n → ℝ := fun k ↦
      if hk : k.1 < r then 0 else d₂ ⟨k.1 - r, by omega⟩
    let XStar : Matrix.SymmFrobenius (Fin n) :=
      Matrix.SymmFrobenius.ofIsSymm (U * Matrix.diagonal lam * Uᵀ) <| by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
    let SStar : Matrix.SymmFrobenius (Fin n) :=
      Matrix.SymmFrobenius.ofIsSymm (U * Matrix.diagonal w * Uᵀ) <| by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
    let C : Matrix.SymmFrobenius (Fin n) := SStar + A.adjoint yStar
    let b : EuclideanSpace ℝ (Fin m) := A XStar
    SatisfiesKKT A b C XStar yStar SStar ∧
      IsPrimalOptimal A b C XStar ∧ IsDualOptimal A b C yStar SStar ∧
      XStar.toMatrix.rank = r ∧ SStar.toMatrix.rank = n - r ∧
      XStar.toMatrix.rank + SStar.toMatrix.rank = n := by
  classical
  intro lam w XStar SStar C b
  have hXpsd : XStar.toMatrix.PosSemidef := by
    have hdiag : (Matrix.diagonal lam).PosSemidef :=
      Matrix.PosSemidef.diagonal fun k ↦ by
        dsimp [lam]; split_ifs with hk <;> [exact (hd₁ _).le; exact le_rfl]
    simpa [XStar, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.mul_mul_conjTranspose_same U
  have hSpsd : SStar.toMatrix.PosSemidef := by
    have hdiag : (Matrix.diagonal w).PosSemidef :=
      Matrix.PosSemidef.diagonal fun k ↦ by
        dsimp [w]; split_ifs <;> [exact le_rfl; exact (hd₂ _).le]
    simpa [SStar, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.mul_mul_conjTranspose_same U
  have hS_slack : SStar = sdpSlack A C yStar := by
    rw [sdpSlack_def]
    simp only [C]
    abel
  have hcs : ∀ k : Fin n, lam k * w k = 0 := fun k ↦ by
    dsimp [lam, w]; split_ifs <;> ring
  have hmul0 : XStar.toMatrix * SStar.toMatrix = 0 := by
    simp only [XStar, SStar, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal w * Uᵀ)
        = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal w * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal w) * Uᵀ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.diagonal_mul_diagonal]
            have h0 : (fun k ↦ lam k * w k) = 0 := funext hcs
            rw [h0, Pi.zero_def, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hcompl : ⟪XStar, SStar⟫_ℝ = 0 := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, hmul0, Matrix.trace_zero]
  have hkkt : SatisfiesKKT A b C XStar yStar SStar :=
    ⟨⟨rfl, hXpsd⟩, ⟨hS_slack, hSpsd⟩, hcompl⟩
  have hopt := (isOptimal_zeroGap_iff_exists_orthogonal_diag_compl
    (⟨rfl, hXpsd⟩ : IsPrimalFeasible A b XStar)
    (⟨hS_slack, hSpsd⟩ : IsDualFeasible A C yStar SStar)).mpr
    ⟨U, lam, w, hUU, hUUt, rfl, rfl, hcs⟩
  have hdetU : IsUnit U.det := by
    have hmul : U.det * Uᵀ.det = 1 := by
      rw [← Matrix.det_mul, hUUt, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Uᵀ.det, hmul⟩
  have hdetUt : IsUnit Uᵀ.det := by
    simpa [Matrix.det_transpose] using hdetU
  have hrX : XStar.toMatrix.rank = r := by
    rw [show XStar.toMatrix = U * Matrix.diagonal lam * Uᵀ from rfl,
      Matrix.rank_mul_eq_left_of_isUnit_det Uᵀ _ hdetUt,
      Matrix.rank_mul_eq_right_of_isUnit_det U _ hdetU,
      Matrix.rank_diagonal]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ lam k ≠ 0) =
        Finset.univ.filter fun k : Fin n ↦ k.1 < r := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lam]
      split_ifs with hk
      · exact iff_of_true (hd₁ _).ne' hk
      · simp [hk]
    have hcard_eq : Fintype.card { i : Fin n // lam i ≠ 0 } =
        (Finset.univ.filter fun k : Fin n ↦ lam k ≠ 0).card := Fintype.card_subtype _
    rw [hcard_eq, hfilt]
    have hbij : (Finset.univ.filter fun k : Fin n ↦ k.1 < r).card = r := by
      conv_rhs => rw [← Finset.card_fin r]
      refine Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro k _; exact ⟨⟨k.1, lt_of_lt_of_le k.2 hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
    exact hbij
  have hrS : SStar.toMatrix.rank = n - r := by
    rw [show SStar.toMatrix = U * Matrix.diagonal w * Uᵀ from rfl,
      Matrix.rank_mul_eq_left_of_isUnit_det Uᵀ _ hdetUt,
      Matrix.rank_mul_eq_right_of_isUnit_det U _ hdetU,
      Matrix.rank_diagonal]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0) =
        Finset.univ.filter fun k : Fin n ↦ r ≤ k.1 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      split_ifs with hk
      · simp [not_le.mpr hk]
      · exact iff_of_true (hd₂ _).ne' (not_lt.mp hk)
    have hcard_eq : Fintype.card { i : Fin n // w i ≠ 0 } =
        (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card := Fintype.card_subtype _
    rw [hcard_eq, hfilt]
    have hbij : (Finset.univ.filter fun k : Fin n ↦ r ≤ k.1).card = n - r := by
      rw [← Finset.card_fin (n - r)]
      refine Finset.card_bij (fun k hk ↦ ⟨k.1 - r, by
          have hk' := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by have := Fin.mk.inj h; omega)
      · intro k _
        exact ⟨⟨r + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
          by ext; simp⟩
    exact hbij
  exact ⟨hkkt, hopt.1, hopt.2.1, hrX, hrS, by omega⟩

end Alg4AndAlg5

end Papers.arxiv_2510_12374
