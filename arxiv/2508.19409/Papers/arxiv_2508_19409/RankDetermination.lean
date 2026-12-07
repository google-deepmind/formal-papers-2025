module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Wei, Alec Dektor, Chungen Shen,
   Zaiwen Wen, Chao Yang, "Numerical Optimization for Tensor Disentanglement", arXiv:2508.19409,
   https://arxiv.org/abs/2508.19409v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19409.TensorOperators
public import Papers.arxiv_2508_19409.SpectralObjectives
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Tensor Disentanglement: Rank Determination, Bisection Search, and Non-Convexity

This module formalizes Section 6 (*Practical Issues: Rank initialization and determination, Rank
minimization, Local minima*) and the exact minimal-rank benchmark calculations of Section 7
(*Numerical examples*) of Wei, Dektor, Shen, Wen, and Yang (`arXiv:2508.19409v1`, *Numerical
Optimization for Tensor Disentanglement*).

## Main declarations

* **Exact rank-$k$ disentangling equivalence (Equations (6.1)–(6.2))**:
  `Papers.arxiv_2508_19409.rank_disentangleMap_mul_le_iff_exists`,
  `Papers.arxiv_2508_19409.svTailCost_eq_zero_iff_exists_transpose_mul_disentangleMap_symm`.
* **Degree-of-freedom count & Section 7.3 benchmark (Equation (6.3))**:
  `Papers.arxiv_2508_19409.disentangleDof`,
  `Papers.arxiv_2508_19409.disentangleDof_eq_choose`,
  `Papers.arxiv_2508_19409.disentangleDof_cast_real`,
  `Papers.arxiv_2508_19409.disentangleDof_benchmark_isoTNS_lt`,
  `Papers.arxiv_2508_19409.disentangleDof_benchmark_isoTNS_ge`,
  `Papers.arxiv_2508_19409.disentangleDof_benchmark_isoTNS_iff`.
* **Closed-form optimal ranks $k^*_l$ and $k^*_{l,c}$ & Section 7.1 benchmark
  (Equations (6.4)–(6.6))**:
  `Papers.arxiv_2508_19409.optimalRankSquare`,
  `Papers.arxiv_2508_19409.optimalRankRect`,
  `Papers.arxiv_2508_19409.optimalRankRect_self`,
  `Papers.arxiv_2508_19409.le_disentangleDof_iff_optimalRankRect_le`,
  `Papers.arxiv_2508_19409.le_disentangleDof_iff_optimalRankSquare_le`,
  `Papers.arxiv_2508_19409.optimalRankSquare_twelve`.
* **Good rank-$k$ disentanglers & binary search rank selection (Equation (6.7) & Algorithm 6)**:
  `Papers.arxiv_2508_19409.IsGoodDisentangler`,
  `Papers.arxiv_2508_19409.BisectionState`,
  `Papers.arxiv_2508_19409.bisectionStep`,
  `Papers.arxiv_2508_19409.bisectionInit`,
  `Papers.arxiv_2508_19409.bisectionRankSearchState`,
  `Papers.arxiv_2508_19409.bisectionRankSearch`,
  `Papers.arxiv_2508_19409.bisectionRankSearch_feasible_and_monotone`,
  `Papers.arxiv_2508_19409.bisectionStep_searchWidth_halves`,
  `Papers.arxiv_2508_19409.bisectionRankSearchState_terminates`,
  `Papers.arxiv_2508_19409.bisectionRankSearchState_exhausts_interval`.
* **Non-convexity & symmetry multiplicity of minimizers (Section 6.3)**:
  `Papers.arxiv_2508_19409.svTailCost_neg_left`,
  `Papers.arxiv_2508_19409.spectralDisentangleCost_neg_left`,
  `Papers.arxiv_2508_19409.isMinOn_spectralDisentangleCost_kronecker_mul_left_iff`,
  `Papers.arxiv_2508_19409.exists_distinct_isMinOn_spectralDisentangleCost`,
  `Papers.arxiv_2508_19409.exists_distinct_isMinOn_svTailCost`.

## Source correspondence

* Section 6.1, Equations (6.1)–(6.2) (`\label{eq:exactrank}`, lines 682–691):
  `rank_disentangleMap_mul_le_iff_exists`,
  `svTailCost_eq_zero_iff_exists_transpose_mul_disentangleMap_symm`.
* Section 6.1, Equation (6.3) (`\label{eq:exactrankdim}`, lines 693–708):
  `disentangleDof`, `disentangleDof_eq_choose`, `disentangleDof_cast_real`.
* Section 6.1, Equations (6.4)–(6.6) (`\label{eq:exactrankn}`,
  lines 710–730): `optimalRankSquare`, `optimalRankRect`, `optimalRankRect_self`,
  `le_disentangleDof_iff_optimalRankRect_le`, `le_disentangleDof_iff_optimalRankSquare_le`.
* Section 6.2, Equation (6.7) & Algorithm 6 (`\label{eq:convcheck}`,
  lines 736–780): `IsGoodDisentangler`, `BisectionState`, `bisectionStep`, `bisectionInit`,
  `bisectionRankSearchState`, `bisectionRankSearch`, and the feasibility, monotonicity,
  interval-halving, and termination theorems.
* Section 6.3 (`Local minima`, lines 782–790): `svTailCost_neg_left`,
  `spectralDisentangleCost_neg_left`, `isMinOn_spectralDisentangleCost_kronecker_mul_left_iff`,
  `exists_distinct_isMinOn_spectralDisentangleCost`, `exists_distinct_isMinOn_svTailCost`.
* Section 7.1 (line 808) & Section 7.3 (line 895): `optimalRankSquare_twelve`,
  `disentangleDof_benchmark_isoTNS_lt`, `disentangleDof_benchmark_isoTNS_ge`,
  `disentangleDof_benchmark_isoTNS_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_19409

open scoped Matrix Kronecker InnerProductSpace

/-! ### 1. Exact Rank-$k$ Disentangling Equivalence (Equations (6.1)–(6.2)) -/

section ExactRankFactorization

private lemma rank_le_iff_exists_mul_transpose {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.rank ≤ k ↔
      ∃ (Y : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin n) (Fin k) ℝ), Y * Wᵀ = M := by
  refine ⟨fun hrank ↦ ?_, ?_⟩
  · let D := Matrix.canonicalThinSVD M
    have hD : D.IsOrderedThinSVD M := Matrix.isOrderedThinSVD_canonicalThinSVD M
    let Y : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦
      if hj : j.1 < min m n then D.U i ⟨j.1, hj⟩ * D.s ⟨j.1, hj⟩ else 0
    let W : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun r j ↦
      if hj : j.1 < min m n then D.V r ⟨j.1, hj⟩ else 0
    refine ⟨Y, W, ?_⟩
    ext i r
    let term : ℕ → ℝ := fun t ↦
      if htm : t < min m n then D.U i ⟨t, htm⟩ * D.s ⟨t, htm⟩ * D.V r ⟨t, htm⟩ else 0
    have hfin_k : ∑ j : Fin k, Y i j * Wᵀ j r = ∑ j : Fin k, term j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Y, W, term, Matrix.transpose_apply, Matrix.of_apply]
      split_ifs with htm
      · rfl
      · ring
    rw [Matrix.mul_apply, hfin_k, Fin.sum_univ_eq_sum_range term k]
    have hsum_k :
        ∑ t ∈ Finset.range k, term t = ∑ t ∈ Finset.range (min k (min m n)), term t := by
      rw [← Finset.sum_subset (s₁ := Finset.range (min k (min m n)))
        (Finset.range_subset_range.mpr (min_le_left _ _))]
      intro t ht hnot
      have hge : ¬ t < min k (min m n) := Finset.mem_range.not.mp hnot
      have htk : t < k := Finset.mem_range.mp ht
      have hnotm : ¬ t < min m n := by omega
      simp only [term, dite_eq_right hnotm]
    rw [hsum_k]
    have hmin_eq :
        ∑ t ∈ Finset.range (min k (min m n)), term t = ∑ t ∈ Finset.range (min m n), term t := by
      rw [← Finset.sum_subset (s₁ := Finset.range (min k (min m n)))
        (Finset.range_subset_range.mpr (min_le_right _ _))]
      intro t ht hnot
      have htm : t < min m n := Finset.mem_range.mp ht
      have hge : ¬ t < min k (min m n) := Finset.mem_range.not.mp hnot
      have hkt : k ≤ t := by omega
      have hnot_lt_rank : ¬ (⟨t, htm⟩ : Fin (min m n)).1 < M.rank := by
        dsimp; omega
      have hs0 : D.s ⟨t, htm⟩ = 0 :=
        le_antisymm (not_lt.mp ((hD.singularValues_pos_iff_lt_rank ⟨t, htm⟩).not.mpr hnot_lt_rank))
          (hD.1.2.2.1 ⟨t, htm⟩)
      simp only [term, dite_eq_left htm, hs0]
      ring
    have hfin_min :
        ∑ j : Fin (min m n), D.U i j * D.s j * D.V r j = ∑ j : Fin (min m n), term j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [term, dite_eq_left j.2]
    rw [hmin_eq, hD.1.2.2.2, Matrix.CompactSVD.eval_apply, hfin_min,
      Fin.sum_univ_eq_sum_range term (min m n)]
  · rintro ⟨Y, W, rfl⟩
    exact (Matrix.rank_mul_le_left Y Wᵀ).trans
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Y)

/-- Rank-$k$ factorization characterization of the re-bipartitioned unfolding $\mathbf{A}(QX)$. -/
theorem rank_disentangleMap_mul_le_iff_exists {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    (disentangleMap l r b c (Q * X)).rank ≤ k ↔
      ∃ (Y : Matrix (Fin l × Fin c) (Fin k) ℝ) (W : Matrix (Fin r × Fin b) (Fin k) ℝ),
        Y * Wᵀ = disentangleMap l r b c (Q * X) := by
  let M := disentangleMap l r b c (Q * X)
  let M' : Matrix (Fin (l * c)) (Fin (r * b)) ℝ :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv M
  have hrank : M.rank = M'.rank :=
    (Matrix.rank_reindex finProdFinEquiv finProdFinEquiv M).symm
  rw [show (disentangleMap l r b c (Q * X)).rank = M'.rank from hrank,
    rank_le_iff_exists_mul_transpose]
  refine ⟨?_, ?_⟩
  · rintro ⟨Y', W', hYW'⟩
    refine ⟨Matrix.reindex finProdFinEquiv.symm (Equiv.refl _) Y',
      Matrix.reindex finProdFinEquiv.symm (Equiv.refl _) W', ?_⟩
    ext p q
    have hpq := congrFun (congrFun hYW' (finProdFinEquiv p)) (finProdFinEquiv q)
    simpa only [M', Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.symm_apply_apply] using hpq
  · rintro ⟨Y, W, hYW⟩
    refine ⟨Matrix.reindex finProdFinEquiv (Equiv.refl _) Y,
      Matrix.reindex finProdFinEquiv (Equiv.refl _) W, ?_⟩
    ext i j
    have hij := congrFun (congrFun hYW (finProdFinEquiv.symm i)) (finProdFinEquiv.symm j)
    simpa only [M', M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply] using hij

/-- **Exact rank-$k$ disentangling equivalence (Equations (6.1)–(6.2))**: for $Q \in O(lr)$,
$c_k(Q) = 0$ if and only if $Q^\top \mathbf{A}^{-1}(Y W^\top) = X$ for some
$Y \in \mathbb{R}^{lc \times k}$ and $W \in \mathbb{R}^{rb \times k}$. -/
theorem svTailCost_eq_zero_iff_exists_transpose_mul_disentangleMap_symm
    {l r b c : ℕ} (k : ℕ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    svTailCost k X Q = 0 ↔
      ∃ (Y : Matrix (Fin l × Fin c) (Fin k) ℝ) (W : Matrix (Fin r × Fin b) (Fin k) ℝ),
        Qᵀ * (disentangleMap l r b c).symm (Y * Wᵀ) = X := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  rw [svTailCost_eq_zero_iff_rank_le, rank_disentangleMap_mul_le_iff_exists]
  refine exists₂_congr fun Y W ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsymm : (disentangleMap l r b c).symm (Y * Wᵀ) = Q * X :=
      (LinearEquiv.symm_apply_eq _).mpr h
    rw [hsymm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  · refine (LinearEquiv.symm_apply_eq _).mp ?_
    calc
      (disentangleMap l r b c).symm (Y * Wᵀ)
          = (Q * Qᵀ) * (disentangleMap l r b c).symm (Y * Wᵀ) := by rw [hQQ, Matrix.one_mul]
      _ = Q * (Qᵀ * (disentangleMap l r b c).symm (Y * Wᵀ)) := Matrix.mul_assoc _ _ _
      _ = Q * X := by rw [h]

end ExactRankFactorization

/-! ### 2. Degree-of-Freedom Count & Section 7.3 Benchmark (Equation (6.3)) -/

section DegreeOfFreedomCount

/-- Net number of degrees of freedom in the rank-$k$ disentangled representation
$Q^\top \mathbf{A}^{-1}(Y W^\top)$ when $lr \le bc$ (Equation (6.3)). -/
@[expose] def disentangleDof (l r b c k : ℕ) : ℤ :=
  (k : ℤ) * ((l : ℤ) * c + (r : ℤ) * b) - (k : ℤ) ^ 2 +
    ((l : ℤ) * r * ((l : ℤ) * r - 1)) / 2 -
    ((l : ℤ) * ((l : ℤ) - 1)) / 2 - ((r : ℤ) * ((r : ℤ) - 1)) / 2

/-- Definitional expansion of `disentangleDof`. -/
theorem disentangleDof_def (l r b c k : ℕ) :
    disentangleDof l r b c k =
      (k : ℤ) * ((l : ℤ) * c + (r : ℤ) * b) - (k : ℤ) ^ 2 +
        ((l : ℤ) * r * ((l : ℤ) * r - 1)) / 2 -
        ((l : ℤ) * ((l : ℤ) - 1)) / 2 - ((r : ℤ) * ((r : ℤ) - 1)) / 2 := rfl

private lemma nat_choose_two_cast_int (n : ℕ) :
    (Nat.choose n 2 : ℤ) = ((n : ℤ) * ((n : ℤ) - 1)) / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : (m + 1) * m = 2 * ((m + 1) * m / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd).symm
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hmul
    push_cast at hcast
    have hsub : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
    rw [hsub]
    omega

private lemma nat_choose_two_cast_real (n : ℕ) :
    (Nat.choose n 2 : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : (m + 1) * m = 2 * ((m + 1) * m / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd).symm
    have hreal := congrArg (Nat.cast : ℕ → ℝ) hmul
    push_cast at hreal
    have hsub : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
    rw [hsub, Nat.cast_add, Nat.cast_one]
    linarith

/-- Binomial-coefficient form of `disentangleDof`. -/
theorem disentangleDof_eq_choose (l r b c k : ℕ) :
    disentangleDof l r b c k =
      k * (l * c) + k * (r * b) + Nat.choose (l * r) 2 -
        Nat.choose l 2 - Nat.choose r 2 - k ^ 2 := by
  rw [disentangleDof_def, nat_choose_two_cast_int (l * r), nat_choose_two_cast_int l,
    nat_choose_two_cast_int r]
  push_cast
  ring

/-- Real-valued form of Equation (6.3) with rational halves. -/
theorem disentangleDof_cast_real (l r b c k : ℕ) :
    (disentangleDof l r b c k : ℝ) =
      (k : ℝ) * ((l : ℝ) * c + (r : ℝ) * b) - (k : ℝ) ^ 2 +
        ((l : ℝ) * r * ((l : ℝ) * r - 1)) / 2 -
        ((l : ℝ) * ((l : ℝ) - 1)) / 2 - ((r : ℝ) * ((r : ℝ) - 1)) / 2 := by
  rw [disentangleDof_eq_choose]
  push_cast [nat_choose_two_cast_real (l * r), nat_choose_two_cast_real l,
    nat_choose_two_cast_real r]
  ring

/-- **Section 7.3 numerical benchmark (line 895)**: for $(l, r, b, c) = (8, 8, 60, 12)$, at
$k = 90$ the degree-of-freedom count is $45700 < 46080 = 8 \cdot 8 \cdot 60 \cdot 12$. -/
theorem disentangleDof_benchmark_isoTNS_lt :
    disentangleDof 8 8 60 12 90 < 8 * 8 * 60 * 12 := by
  rw [disentangleDof_def]
  norm_num

/-- **Section 7.3 numerical benchmark (line 895)**: for $(l, r, b, c) = (8, 8, 60, 12)$, at
$k = 91$ the degree-of-freedom count is $46095 \ge 46080 = 8 \cdot 8 \cdot 60 \cdot 12$. -/
theorem disentangleDof_benchmark_isoTNS_ge :
    8 * 8 * 60 * 12 ≤ disentangleDof 8 8 60 12 91 := by
  rw [disentangleDof_def]
  norm_num

/-- **Section 7.3 minimal integer rank characterization**: for $(l, r, b, c) = (8, 8, 60, 12)$
and $k \le 8 \cdot 12 = 96$, the degree-of-freedom threshold $lrbc \le \mathrm{dof}(k)$ holds
if and only if $91 \le k$. -/
theorem disentangleDof_benchmark_isoTNS_iff {k : ℕ} (hk : k ≤ 8 * 12) :
    (8 * 8 * 60 * 12 : ℤ) ≤ disentangleDof 8 8 60 12 k ↔ 91 ≤ k := by
  rw [disentangleDof_def]
  norm_num
  have hk_int : (k : ℤ) ≤ 96 := by exact_mod_cast hk
  have hk_nonneg : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hlt
    have hk90 : (k : ℤ) ≤ 90 := by omega
    nlinarith
  · have hk91 : (91 : ℤ) ≤ k := by exact_mod_cast h
    nlinarith

end DegreeOfFreedomCount

/-! ### 3. Closed-Form Optimal Ranks $k^*_l$ and $k^*_{l,c}$ (Equations (6.4)–(6.6)) -/

section ClosedFormOptimalRank

/-- Closed-form optimal rank estimate $k^*_l$ for an equal-dimensional $l \times l \times l
\times l$ tensor (Equation (6.5)). -/
@[expose] noncomputable def optimalRankSquare (l : ℕ) : ℤ :=
  ⌈(l : ℝ) ^ 2 - (Real.sqrt 2 / 2) * Real.sqrt (((l : ℝ) - 1) ^ 2 * (l : ℝ) * ((l : ℝ) + 2))⌉

/-- Definitional expansion of `optimalRankSquare`. -/
theorem optimalRankSquare_def (l : ℕ) :
    optimalRankSquare l =
      ⌈(l : ℝ) ^ 2 -
        (Real.sqrt 2 / 2) * Real.sqrt (((l : ℝ) - 1) ^ 2 * (l : ℝ) * ((l : ℝ) + 2))⌉ := rfl

/-- Closed-form optimal rank estimate $k^*_{l,c}$ for an $l \times l \times c \times c$ tensor
(Equation (6.6)). -/
@[expose] noncomputable def optimalRankRect (l c : ℕ) : ℤ :=
  ⌈(l : ℝ) * (c : ℝ) -
    (Real.sqrt 2 / 2) * Real.sqrt (((l : ℝ) - 1) ^ 2 * (l : ℝ) * ((l : ℝ) + 2))⌉

/-- Definitional expansion of `optimalRankRect`. -/
theorem optimalRankRect_def (l c : ℕ) :
    optimalRankRect l c =
      ⌈(l : ℝ) * (c : ℝ) -
        (Real.sqrt 2 / 2) * Real.sqrt (((l : ℝ) - 1) ^ 2 * (l : ℝ) * ((l : ℝ) + 2))⌉ := rfl

/-- Specialization $k^*_{l,l} = k^*_l$ when $c = l$. -/
@[simp, grind =] theorem optimalRankRect_self (l : ℕ) :
    optimalRankRect l l = optimalRankSquare l := by
  simp only [optimalRankRect_def, optimalRankSquare_def, sq]

/-- **Equation (6.6) characterization**: for $c \ge l \ge 2$ and $0 \le k \le lc$, the
degree-of-freedom inequality $l^2 c^2 \le \mathrm{dof}(l, l, c, c, k)$ holds if and only if
$k^*_{l,c} \le k$. -/
theorem le_disentangleDof_iff_optimalRankRect_le {l c k : ℕ}
    (_hl : 2 ≤ l) (_hlc : l ≤ c) (hk : k ≤ l * c) :
    (l : ℤ) ^ 2 * (c : ℤ) ^ 2 ≤ disentangleDof l l c c k ↔ optimalRankRect l c ≤ (k : ℤ) := by
  let Δ : ℝ := (Real.sqrt 2 / 2) * Real.sqrt (((l : ℝ) - 1) ^ 2 * (l : ℝ) * ((l : ℝ) + 2))
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  have hΔ_sq : Δ ^ 2 = (((l : ℝ) - 1) ^ 2 * (l : ℝ) * ((l : ℝ) + 2)) / 2 := by
    dsimp [Δ]
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hdiff_nonneg : 0 ≤ (l : ℝ) * (c : ℝ) - (k : ℝ) := by
    have hk_real : (k : ℝ) ≤ (l : ℝ) * (c : ℝ) := by exact_mod_cast hk
    linarith
  rw [← Int.cast_le (R := ℝ), Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast,
    Int.cast_natCast, disentangleDof_cast_real]
  have hpoly :
      ((l : ℝ) ^ 2 * (c : ℝ) ^ 2 ≤
        (k : ℝ) * ((l : ℝ) * c + (l : ℝ) * c) - (k : ℝ) ^ 2 +
          ((l : ℝ) * l * ((l : ℝ) * l - 1)) / 2 -
          ((l : ℝ) * ((l : ℝ) - 1)) / 2 - ((l : ℝ) * ((l : ℝ) - 1)) / 2) ↔
      ((l : ℝ) * (c : ℝ) - (k : ℝ)) ^ 2 ≤ Δ ^ 2 := by
    rw [hΔ_sq]
    constructor <;> intro h <;> linarith [show
      (((l : ℝ) - 1) ^ 2 * (l : ℝ) * ((l : ℝ) + 2)) / 2 - ((l : ℝ) * (c : ℝ) - (k : ℝ)) ^ 2 =
        ((k : ℝ) * ((l : ℝ) * c + (l : ℝ) * c) - (k : ℝ) ^ 2 +
          ((l : ℝ) * l * ((l : ℝ) * l - 1)) / 2 -
          ((l : ℝ) * ((l : ℝ) - 1)) / 2 - ((l : ℝ) * ((l : ℝ) - 1)) / 2) -
        (l : ℝ) ^ 2 * (c : ℝ) ^ 2 by ring]
  rw [hpoly, sq_le_sq₀ hdiff_nonneg hΔ_nonneg]
  change (l : ℝ) * (c : ℝ) - (k : ℝ) ≤ Δ ↔ ⌈(l : ℝ) * (c : ℝ) - Δ⌉ ≤ (k : ℤ)
  rw [Int.ceil_le, Int.cast_natCast]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Equations (6.4)–(6.5) characterization**: for $l \ge 2$ and $0 \le k \le l^2$, the
degree-of-freedom inequality $l^4 \le \mathrm{dof}(l, l, l, l, k)$ holds if and only if
$k^*_l \le k$. -/
theorem le_disentangleDof_iff_optimalRankSquare_le {l k : ℕ}
    (hl : 2 ≤ l) (hk : k ≤ l ^ 2) :
    (l : ℤ) ^ 4 ≤ disentangleDof l l l l k ↔ optimalRankSquare l ≤ (k : ℤ) := by
  have h := le_disentangleDof_iff_optimalRankRect_le hl le_rfl (by simpa only [sq] using hk)
  rw [optimalRankRect_self] at h
  convert h using 2
  ring

/-- **Section 7.1 numerical benchmark (line 808)**: for an equal-dimensional tensor with $l = 12$,
the closed-form optimal rank estimate is $k^*_{12} = 44$. -/
theorem optimalRankSquare_twelve : optimalRankSquare 12 = 44 := by
  let Δ : ℝ :=
    (Real.sqrt 2 / 2) * Real.sqrt (((12 : ℝ) - 1) ^ 2 * (12 : ℝ) * ((12 : ℝ) + 2))
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  have hΔ_sq : Δ ^ 2 = 10164 := by
    dsimp [Δ]
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hΔ_gt : 100 < Δ := by nlinarith
  have hΔ_lt : Δ < 101 := by nlinarith
  change ⌈(12 : ℝ) ^ 2 - Δ⌉ = 44
  rw [Int.ceil_eq_iff]
  norm_num
  constructor <;> linarith

end ClosedFormOptimalRank

/-! ### 4. Good Rank-$k$ Disentanglers & Binary Search Rank Selection (Algorithm 6) -/

section BisectionRankSelection

/-- A matrix $Q$ is a good rank-$k$ disentangler for $X$ at tolerance $\epsilon$ if
$c_k(Q) \le \epsilon$ (Equation (6.7)). -/
@[expose] def IsGoodDisentangler {l r b c : ℕ} (k : ℕ) (ε : ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : Prop :=
  svTailCost k X Q ≤ ε

/-- Definitional expansion of `IsGoodDisentangler`. -/
theorem isGoodDisentangler_def {l r b c : ℕ} (k : ℕ) (ε : ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    IsGoodDisentangler k ε X Q ↔ svTailCost k X Q ≤ ε := Iff.rfl

/-- Loop state of the binary search rank selection algorithm (Algorithm 6). -/
@[ext]
structure BisectionState (l r : ℕ) where
  /-- Current lower rank bound $k_l$. -/
  k_l : ℕ
  /-- Current upper rank bound $k_r$. -/
  k_r : ℕ
  /-- Current best feasible truncation rank $k_{\mathrm{opt}}$. -/
  k_opt : ℕ
  /-- Current incumbent orthogonal disentangler $Q \in O(lr)$. -/
  Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ
  /-- Current iteration counter $\mathrm{iter}$. -/
  iter : ℕ

/-- Width of the active search interval $[k_l, k_r]$, equal to $k_r - k_l + 1$ when
$k_l \le k_r$ and $0$ once $k_l > k_r$. -/
@[expose] def BisectionState.searchWidth {l r : ℕ} (s : BisectionState l r) : ℕ :=
  if s.k_l ≤ s.k_r then s.k_r - s.k_l + 1 else 0

/-- Definitional expansion of `BisectionState.searchWidth`. -/
theorem BisectionState.searchWidth_def {l r : ℕ} (s : BisectionState l r) :
    s.searchWidth = if s.k_l ≤ s.k_r then s.k_r - s.k_l + 1 else 0 := rfl

/-- One step of the binary search rank selection loop (Algorithm 6, lines 6–16), parameterized by
a fixed-rank disentangler solver `solveRank`. -/
@[expose] noncomputable def bisectionStep {l r b c : ℕ}
    (solveRank : ℕ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (ε : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (s : BisectionState l r) : BisectionState l r :=
  if s.k_l ≤ s.k_r then
    let k := (s.k_l + s.k_r) / 2
    let Q_k := solveRank k
    if svTailCost k X Q_k ≤ ε then
      if 0 < k then
        { k_l := s.k_l, k_r := k - 1, k_opt := k, Q := Q_k, iter := s.iter + 1 }
      else
        { k_l := 1, k_r := 0, k_opt := k, Q := Q_k, iter := s.iter + 1 }
    else
      { k_l := k + 1, k_r := s.k_r, k_opt := s.k_opt, Q := s.Q, iter := s.iter + 1 }
  else
    s

/-- Initial bisection state $(k_l, k_r, k_{\mathrm{opt}}, Q, \mathrm{iter}) =
(0, k_{r,0}, k_{r,0}, Q_0, 1)$ (Algorithm 6, lines 1–5). -/
@[expose] def bisectionInit {l r : ℕ} (k_r₀ : ℕ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : BisectionState l r :=
  { k_l := 0, k_r := k_r₀, k_opt := k_r₀, Q := Q₀, iter := 1 }

/-- State returned by running Algorithm 6 up to `maxiter` iterations. -/
@[expose] noncomputable def bisectionRankSearchState {l r b c : ℕ}
    (solveRank : ℕ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (ε : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (k_r₀ : ℕ) (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (maxiter : ℕ) : BisectionState l r :=
  (bisectionStep solveRank ε X)^[maxiter - 1] (bisectionInit k_r₀ Q₀)

/-- Pair $(k_{\mathrm{opt}}, Q)$ returned by Algorithm 6 (`bisectionRankSearch`). -/
@[expose] noncomputable def bisectionRankSearch {l r b c : ℕ}
    (solveRank : ℕ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (ε : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (k_r₀ : ℕ) (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (maxiter : ℕ) : ℕ × Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  let s := bisectionRankSearchState solveRank ε X k_r₀ Q₀ maxiter
  (s.k_opt, s.Q)

private lemma bisectionStep_invariant {l r b c : ℕ}
    (solveRank : ℕ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (hsolve : ∀ k, solveRank k ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (ε : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {s : BisectionState l r}
    (hinv : s.Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ ∧
      IsGoodDisentangler s.k_opt ε X s.Q ∧ s.k_r ≤ s.k_opt) :
    let s' := bisectionStep solveRank ε X s
    s'.Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ ∧
      IsGoodDisentangler s'.k_opt ε X s'.Q ∧ s'.k_r ≤ s'.k_opt ∧ s'.k_opt ≤ s.k_opt := by
  rcases hinv with ⟨hQ, hgood, hkr⟩
  dsimp only [bisectionStep]
  split_ifs with hlr hcost hk0
  · refine ⟨hsolve _, hcost, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
  · refine ⟨hsolve _, hcost, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
  · exact ⟨hQ, hgood, hkr, le_rfl⟩
  · exact ⟨hQ, hgood, hkr, le_rfl⟩

/-- **Feasibility and incumbent monotonicity invariant (Algorithm 6, line 745)**: starting from
$Q_0 \in O(lr)$ with $c_{k_{r,0}}(Q_0) \le \epsilon$, for any step budget `maxiter`, the returned
pair $(k_{\mathrm{opt}}, Q_{\mathrm{out}})$ satisfies $Q_{\mathrm{out}} \in O(lr)$,
$c_{k_{\mathrm{opt}}}(Q_{\mathrm{out}}) \le \epsilon$, and $k_{\mathrm{opt}} \le k_{r,0}$. -/
theorem bisectionRankSearch_feasible_and_monotone {l r b c : ℕ}
    (solveRank : ℕ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (hsolve : ∀ k, solveRank k ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (ε : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {k_r₀ : ℕ} {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (hgood₀ : IsGoodDisentangler k_r₀ ε X Q₀) (maxiter : ℕ) :
    let res := bisectionRankSearch solveRank ε X k_r₀ Q₀ maxiter
    res.2 ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ ∧
      IsGoodDisentangler res.1 ε X res.2 ∧ res.1 ≤ k_r₀ := by
  suffices h : ∀ n : ℕ,
      let s := (bisectionStep solveRank ε X)^[n] (bisectionInit k_r₀ Q₀)
      s.Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ ∧
        IsGoodDisentangler s.k_opt ε X s.Q ∧ s.k_r ≤ s.k_opt ∧ s.k_opt ≤ k_r₀ by
    obtain ⟨h1, h2, _, h4⟩ := h (maxiter - 1)
    exact ⟨h1, h2, h4⟩
  intro n
  induction n with
  | zero => exact ⟨hQ₀, hgood₀, le_rfl, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3, h4⟩ := bisectionStep_invariant solveRank hsolve ε X ⟨ih.1, ih.2.1, ih.2.2.1⟩
    exact ⟨h1, h2, h3, h4.trans ih.2.2.2⟩

/-- **Interval halving**: at every active bisection step ($k_l \le k_r$), the search-interval
width $k_r - k_l + 1$ at least halves. -/
theorem bisectionStep_searchWidth_halves {l r b c : ℕ}
    (solveRank : ℕ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (ε : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {s : BisectionState l r} (hlr : s.k_l ≤ s.k_r) :
    2 * (bisectionStep solveRank ε X s).searchWidth ≤ s.searchWidth := by
  dsimp only [bisectionStep, BisectionState.searchWidth]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlr h), ite_eq_left_iff.mpr (fun h ↦ absurd hlr h)]
  split_ifs <;> dsimp only at * <;> omega

/-- **Iteration-bound termination of Algorithm 6**: `bisectionRankSearchState` executes at most
`maxiter - 1` active iterations and terminates with either $k_l > k_r$ or
$\mathrm{iter} \ge \mathrm{maxiter}$. -/
theorem bisectionRankSearchState_terminates {l r b c : ℕ}
    (solveRank : ℕ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (ε : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (k_r₀ : ℕ) (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (maxiter : ℕ) :
    let s := bisectionRankSearchState solveRank ε X k_r₀ Q₀ maxiter
    s.iter ≤ max 1 maxiter ∧ (¬ (s.k_l ≤ s.k_r) ∨ maxiter ≤ s.iter) := by
  suffices h : ∀ n : ℕ,
      let s := (bisectionStep solveRank ε X)^[n] (bisectionInit k_r₀ Q₀)
      s.iter ≤ 1 + n ∧ (¬ (s.k_l ≤ s.k_r) ∨ s.iter = 1 + n) by
    dsimp only [bisectionRankSearchState]
    obtain ⟨h1, h2⟩ := h (maxiter - 1)
    refine ⟨by omega, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (by omega)
  intro n
  induction n with
  | zero => exact ⟨le_rfl, Or.inr rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only at ih ⊢
    set s := (bisectionStep solveRank ε X)^[n] (bisectionInit k_r₀ Q₀)
    by_cases hlr : s.k_l ≤ s.k_r
    · have hstep_iter : (bisectionStep solveRank ε X s).iter = s.iter + 1 := by
        dsimp only [bisectionStep]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlr h)]
        split_ifs <;> rfl
      rw [hstep_iter]
      rcases ih.2 with hnot | heq
      · exact absurd hlr hnot
      · exact ⟨by omega, Or.inr (by omega)⟩
    · have hstep_eq : bisectionStep solveRank ε X s = s := by
        dsimp only [bisectionStep]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlr)]
      rw [hstep_eq]
      exact ⟨by omega, Or.inl hlr⟩

/-- **Logarithmic convergence bound**: starting from $[0, k_{r,0}]$, the search interval is
guaranteed to be exhausted ($k_l > k_r$) within $\lceil \log_2(k_{r,0} + 1) \rceil + 1$ steps. -/
theorem bisectionRankSearchState_exhausts_interval {l r b c : ℕ}
    (solveRank : ℕ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (ε : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (k_r₀ : ℕ) (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    {n : ℕ} (hn : Nat.clog 2 (k_r₀ + 1) + 1 ≤ n) :
    let s := (bisectionStep solveRank ε X)^[n] (bisectionInit k_r₀ Q₀)
    ¬ (s.k_l ≤ s.k_r) := by
  have hpow_le : ∀ t : ℕ,
      2 ^ t * ((bisectionStep solveRank ε X)^[t] (bisectionInit k_r₀ Q₀)).searchWidth ≤
        k_r₀ + 1 := by
    intro t
    induction t with
    | zero =>
      simp [bisectionInit, BisectionState.searchWidth]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set s := (bisectionStep solveRank ε X)^[t] (bisectionInit k_r₀ Q₀)
      by_cases hlr : s.k_l ≤ s.k_r
      · have hhalf := bisectionStep_searchWidth_halves solveRank ε X hlr
        calc
          2 ^ (t + 1) * (bisectionStep solveRank ε X s).searchWidth
              = 2 ^ t * (2 * (bisectionStep solveRank ε X s).searchWidth) := by ring
          _ ≤ 2 ^ t * s.searchWidth := Nat.mul_le_mul_left _ hhalf
          _ ≤ k_r₀ + 1 := ih
      · have hzero : (bisectionStep solveRank ε X s).searchWidth = 0 := by
          simp [bisectionStep, BisectionState.searchWidth, hlr]
        rw [hzero, mul_zero]
        exact Nat.zero_le _
  have hclog : k_r₀ + 1 ≤ 2 ^ Nat.clog 2 (k_r₀ + 1) :=
    Nat.le_pow_clog (by norm_num) (k_r₀ + 1)
  have hpow_ge : 2 ^ (Nat.clog 2 (k_r₀ + 1) + 1) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) hn
  rw [pow_succ] at hpow_ge
  dsimp only
  intro hlr_n
  have hw_pos : 1 ≤ ((bisectionStep solveRank ε X)^[n] (bisectionInit k_r₀ Q₀)).searchWidth := by
    dsimp only [BisectionState.searchWidth]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlr_n h)]
    omega
  have hcontra := calc
    2 ^ n = 2 ^ n * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ n * ((bisectionStep solveRank ε X)^[n] (bisectionInit k_r₀ Q₀)).searchWidth :=
      Nat.mul_le_mul_left _ hw_pos
    _ ≤ k_r₀ + 1 := hpow_le n
  omega

end BisectionRankSelection

/-! ### 5. Non-Convexity and Symmetry Multiplicity of Minimizers (Section 6.3) -/

section NonConvexityMultiplicity

private lemma neg_one_kronecker_one_eq_neg_one (l r : ℕ) :
    (-(1 : Matrix (Fin l) (Fin l) ℝ)) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) =
      -(1 : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) := by
  ext ⟨il, ir⟩ ⟨jl, jr⟩
  by_cases h1 : il = jl <;> by_cases h2 : ir = jr <;> simp [h1, h2]

private lemma neg_one_mem_orthogonalGroup (n : ℕ) :
    -(1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simp

/-- Global sign inversion $Q \mapsto -Q$ leaves the singular-value tail cost $c_k(Q)$ invariant. -/
theorem svTailCost_neg_left {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    svTailCost k X (-Q) = svTailCost k X Q := by
  have h := svTailCost_kronecker_mul_left k (neg_one_mem_orthogonalGroup l)
    (one_mem (Matrix.orthogonalGroup (Fin r) ℝ)) X Q
  simpa only [neg_one_kronecker_one_eq_neg_one, neg_mul, one_mul] using h

/-- Global sign inversion $Q \mapsto -Q$ leaves every spectral disentangling objective
$f(Q) = \sum_i \phi(\sigma_i(\mathbf{A}(QX)))$ invariant. -/
theorem spectralDisentangleCost_neg_left {l r b c : ℕ} (φ : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    spectralDisentangleCost φ X (-Q) = spectralDisentangleCost φ X Q := by
  have h := spectralDisentangleCost_kronecker_mul_left φ (neg_one_mem_orthogonalGroup l)
    (one_mem (Matrix.orthogonalGroup (Fin r) ℝ)) X Q
  simpa only [neg_one_kronecker_one_eq_neg_one, neg_mul, one_mul] using h

/-- If $Q \in O(lr)$, then $-Q \in O(lr)$. -/
theorem neg_mem_orthogonalGroup {l r : ℕ}
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    -Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hQ ⊢
  simpa only [Matrix.transpose_neg, neg_mul_neg] using hQ

/-- Whenever $l > 0$ and $r > 0$ (in particular when $l \ge 2$ or $r \ge 2$ with non-empty
modes), no orthogonal matrix $Q \in O(lr)$ equals $-Q$. -/
theorem neg_ne_self_of_mem_orthogonalGroup {l r : ℕ} (hl : 0 < l) (hr : 0 < r)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    -Q ≠ Q := by
  intro hneg
  let p₀ : Fin l × Fin r := (⟨0, hl⟩, ⟨0, hr⟩)
  have hcol0 : ∀ q : Fin l × Fin r, Q q p₀ = 0 := by
    intro q
    have hq := congrFun (congrFun hneg q) p₀
    simp only [Matrix.neg_apply] at hq
    linarith
  have horth := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ) p₀) p₀
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, hcol0, mul_zero,
    Finset.sum_const_zero] at horth
  exact zero_ne_one horth

/-- Local orthogonal symmetry orbit of global minimizers on $O(lr)$: for any
$(Q_l, Q_r) \in O(l) \times O(r)$, $(Q_l \otimes Q_r) Q \in O(lr)$ is a global minimizer of
`spectralDisentangleCost φ X` if and only if $Q$ is. -/
theorem isMinOn_spectralDisentangleCost_kronecker_mul_left_iff {l r b c : ℕ} (φ : ℝ → ℝ)
    {Q_l : Matrix (Fin l) (Fin l) ℝ} {Q_r : Matrix (Fin r) (Fin r) ℝ}
    (hQl : Q_l ∈ Matrix.orthogonalGroup (Fin l) ℝ)
    (hQr : Q_r ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ} :
    IsMinOn (spectralDisentangleCost φ X)
        (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) ((Q_l ⊗ₖ Q_r) * Q) ↔
      IsMinOn (spectralDisentangleCost φ X)
        (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    spectralDisentangleCost_kronecker_mul_left φ hQl hQr]

/-- **Multiplicity of global minimizers for general spectral objectives (Section 6.3)**:
whenever $l > 0$ and $r > 0$ (in particular when $l \ge 2$ or $r \ge 2$ with positive modes)
and $\phi$ is continuous on $[0, \infty)$, there exist distinct orthogonal minimizers
$Q_1 \ne Q_2$ in $O(lr)$ achieving the same optimal objective value. -/
theorem exists_distinct_isMinOn_spectralDisentangleCost {l r b c : ℕ} (hl : 0 < l) (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ici 0))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ∃ Q₁ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ,
      ∃ Q₂ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ,
        Q₁ ≠ Q₂ ∧
        IsMinOn (spectralDisentangleCost φ X)
          (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q₁ ∧
        IsMinOn (spectralDisentangleCost φ X)
          (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q₂ ∧
        spectralDisentangleCost φ X Q₁ = spectralDisentangleCost φ X Q₂ := by
  obtain ⟨Q, hQ, hmin⟩ := exists_isMinOn_spectralDisentangleCost hφ X
  refine ⟨Q, hQ, -Q, neg_mem_orthogonalGroup hQ,
    (neg_ne_self_of_mem_orthogonalGroup hl hr hQ).symm, hmin, ?_,
    (spectralDisentangleCost_neg_left φ X Q).symm⟩
  intro Q' hQ'
  change spectralDisentangleCost φ X (-Q) ≤ spectralDisentangleCost φ X Q'
  rw [spectralDisentangleCost_neg_left]
  exact hmin hQ'

open scoped Matrix.Norms.Frobenius in
private lemma continuous_svTailCost {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    Continuous (svTailCost k X) := by
  have hsing (i : ℕ) : Continuous fun Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
      (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i := by
    rcases lt_or_ge i (min (l * c) (r * b)) with hi | hi
    · have hcard : i < min (Fintype.card (Fin r × Fin b)) (Fintype.card (Fin l × Fin c)) := by
        simpa only [Fintype.card_prod, Fintype.card_fin, min_comm] using hi
      let idx : Fin (min (Fintype.card (Fin r × Fin b)) (Fintype.card (Fin l × Fin c))) :=
        ⟨i, hcard⟩
      have hlip : LipschitzWith 1 (fun Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ ↦
          (Matrix.toEuclideanLin Y).singularValues idx) := by
        refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        have hle := Finset.single_le_sum
          (f := fun j : Fin (min (Fintype.card (Fin r × Fin b)) (Fintype.card (Fin l × Fin c))) ↦
            ((Matrix.toEuclideanLin A).singularValues j -
              (Matrix.toEuclideanLin B).singularValues j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
        have hsq := hle.trans
          (Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B)
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
      have hdis : Continuous fun Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
          disentangleMap l r b c (Q * X) := by
        refine continuous_pi fun ⟨il, ic⟩ ↦ continuous_pi fun ⟨ir, ib⟩ ↦ ?_
        simp only [disentangleMap_apply, Matrix.mul_apply]
        fun_prop
      exact hlip.continuous.comp hdis
    · have hzero : (fun Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
          (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) =
          fun _ ↦ 0 := by
        ext Q
        rcases le_total (l * c) (r * b) with hle | hle
        · exact LinearMap.singularValues_of_finrank_le_right _
            (by simpa [Fintype.card_prod] using (show l * c ≤ i by omega))
        · exact LinearMap.singularValues_of_finrank_le _
            (by simpa [Fintype.card_prod] using (show r * b ≤ i by omega))
      rw [hzero]
      exact continuous_const
  suffices ∀ s : Finset ℕ, Continuous fun Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
      ∑ i ∈ s, ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) ^ 2
    from this (Finset.Ico k (min (l * c) (r * b)))
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact ((hsing i).pow 2).add ih

/-- **Multiplicity of global minimizers for the truncation-error objective $c_k(Q)$
(Section 6.3)**: whenever $l > 0$ and $r > 0$ (in particular when $l \ge 2$ or $r \ge 2$ with
positive modes), `svTailCost k X` attains its global minimum on $O(lr)$ at distinct orthogonal
matrices $Q_1 \ne Q_2$ with identical objective value. -/
theorem exists_distinct_isMinOn_svTailCost {l r b c : ℕ} (hl : 0 < l) (hr : 0 < r)
    (k : ℕ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ∃ Q₁ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ,
      ∃ Q₂ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ,
        Q₁ ≠ Q₂ ∧
        IsMinOn (svTailCost k X)
          (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q₁ ∧
        IsMinOn (svTailCost k X)
          (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q₂ ∧
        svTailCost k X Q₁ = svTailCost k X Q₂ := by
  have heq : (Matrix.orthogonalGroup (Fin l × Fin r) ℝ :
      Set (Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)) =
      (Matrix.unitaryGroup (Fin l × Fin r) ℝ :
        Set (Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)) := by
    ext Q
    exact Iff.rfl
  have hcompact : IsCompact (Matrix.orthogonalGroup (Fin l × Fin r) ℝ :
      Set (Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)) := by
    rw [heq]
    exact TauCeti.Matrix.isCompact_unitaryGroup
  obtain ⟨Q, hQ, hmin⟩ := hcompact.exists_isMinOn ⟨1, one_mem _⟩
    (continuous_svTailCost k X).continuousOn
  refine ⟨Q, hQ, -Q, neg_mem_orthogonalGroup hQ,
    (neg_ne_self_of_mem_orthogonalGroup hl hr hQ).symm, hmin, ?_,
    (svTailCost_neg_left k X Q).symm⟩
  intro Q' hQ'
  change svTailCost k X (-Q) ≤ svTailCost k X Q'
  rw [svTailCost_neg_left]
  exact hmin hQ'

end NonConvexityMultiplicity

end Papers.arxiv_2508_19409
