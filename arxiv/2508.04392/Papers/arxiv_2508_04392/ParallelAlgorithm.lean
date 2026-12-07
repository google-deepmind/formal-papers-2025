module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lunji Song, Zilan Cheng, Juan Diego
   Toscano, Li-Lian Wang, "Explicit Construction of Approximate Kolmogorov Superpositions with
   C2 Smoothness", arXiv:2508.04392, https://arxiv.org/abs/2508.04392. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2508_04392.OuterApproximation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Evaluation Algorithm and Gap-Snapped Convergence (Section 4.2, Algorithm 1)

Formalization of the parallel numerical evaluation scheme (Algorithm 1) from Section 4.2 of
*Explicit Construction of Approximate
Kolmogorov Superpositions with C2 Smoothness* (`arXiv:2508.04392v2`) under standard Lean axioms.

## Main declarations

* `algCellIndex`, `algSnapPoint`, `algLayerEval`, `algApproxKST`, `algPointwiseError`: cell lookup,
  gap-to-hypercube snapping, local two-point `shapeS` evaluation, parallel layer sum, and pointwise
  error.
* `algCellIndex_mem_Icc`, `algCellIndex_eq_of_mem_hypercube`, `algSnapPoint_eq_of_mem_hypercube`,
  `algLayerEval_eq_outerFun_of_mem_hypercube`: exact recovery and agreement with `outerFun` on
  covered non-boundary-row hypercubes.
* `algSnapPoint_mem_hypercube_of_interior`, `dist_algSnapPoint_le`,
  `algPointwiseError_le_interiorCube`, `algPointwiseError_sSup_le_interiorCube`,
  `algPointwiseError_sSup_tendsto_zero`, `algPointwiseError_coordProj_tendsto_zero`: interior
  snapping, uniform `O(N^{-α})` convergence, and concrete coordinate-projection instantiation.

## Source correspondence

* Section 4.2, Algorithm 1, Lines 1–19: `algCellIndex`,
  `algSnapPoint`, `algLayerEval`, `algApproxKST`, `algPointwiseError`, and the exact agreement and
  `O(N^{-α})` convergence theorems above.

## Formalization Notes

In Lines 8–13 of Algorithm 1, identifying the closest left/right neighbor of `Ψ_q(c_q^j)` in `A_q`
with `k ± 1` requires `0 ≤ j_1 ≤ N - 2` (`algLayerEval_eq_outerFun_of_mem_hypercube`); on
`interiorCube d N` with `3 ≤ N`, every coordinate satisfies `0 ≤ j_p ≤ N - 2` at all levels
`1 ≤ q ≤ N` (`algSnapPoint_mem_hypercube_of_interior`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_04392

open Set

/-! ### Parallel evaluation operators -/

/-- Coordinate cell index `⌊(x_p - q δ) / h⌋` locating the shifted block at level `q`. -/
@[nolint defsWithUnderscore]
noncomputable def algCellIndex {d : ℕ} (N q : ℕ) (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) : ℤ :=
  ⌊(x p - (q : ℝ) * gridGap N) / gridStep N⌋

theorem algCellIndex_def {d : ℕ} :
    algCellIndex (d := d) = fun (N q : ℕ) (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) ↦
      ⌊(x p - (q : ℝ) * gridGap N) / gridStep N⌋ := by rfl

@[simp]
theorem algCellIndex_apply {d : ℕ} (N q : ℕ) (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    algCellIndex N q x p = ⌊(x p - (q : ℝ) * gridGap N) / gridStep N⌋ := by rfl

/-- Gap-snapped evaluation point subtracting `gridGap N` in coordinates exceeding the relocated
upper corner `upperCornerCoord N q (algCellIndex N q x p)`. -/
@[nolint defsWithUnderscore]
noncomputable def algSnapPoint {d : ℕ} (N q : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun p ↦
    if upperCornerCoord N q (algCellIndex N q x p) < x p then x p - gridGap N else x p

theorem algSnapPoint_def {d : ℕ} :
    algSnapPoint (d := d) = fun N q x ↦ WithLp.toLp 2 fun p ↦
      if upperCornerCoord N q (algCellIndex N q x p) < x p then x p - gridGap N else x p := by rfl

@[simp]
theorem algSnapPoint_apply {d : ℕ} (N q : ℕ) (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    algSnapPoint N q x p =
      if upperCornerCoord N q (algCellIndex N q x p) < x p then x p - gridGap N else x p := by rfl

/-- Per-layer parallel evaluation of the outer interpolation using `algSnapPoint` and adjacent
row-major abscissas around `rowMajorIndex d N (algCellIndex N q x)`. -/
@[nolint defsWithUnderscore]
noncomputable def algLayerEval (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let ν := nuStar d (gridStep N)
  let lam := lambdaStar d (gridStep N)
  let j := algCellIndex N q x
  let xSnap := algSnapPoint N q x
  let t := kolmogorovMap N ν lam q xSnap
  let k := rowMajorIndex d N j
  if t ≤ mappedCenter N ν lam q j then
    if hk : 0 < k ∧ k < (N + 1) ^ d then
      sampleSeq d N f q ⟨k - 1, by omega⟩ +
        (sampleSeq d N f q ⟨k, hk.2⟩ - sampleSeq d N f q ⟨k - 1, by omega⟩) *
          shapeS ((t - abscissaSeq d N ν lam q ⟨k - 1, by omega⟩) /
            (abscissaSeq d N ν lam q ⟨k, hk.2⟩ - abscissaSeq d N ν lam q ⟨k - 1, by omega⟩))
    else sampledVal f N q j
  else
    if hk : k + 1 < (N + 1) ^ d then
      sampleSeq d N f q ⟨k, by omega⟩ +
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) *
          shapeS ((t - abscissaSeq d N ν lam q ⟨k, by omega⟩) /
            (abscissaSeq d N ν lam q ⟨k + 1, hk⟩ - abscissaSeq d N ν lam q ⟨k, by omega⟩))
    else sampledVal f N q j

theorem algLayerEval_def (d N : ℕ) :
    algLayerEval d N = fun f q x ↦
      let ν := nuStar d (gridStep N)
      let lam := lambdaStar d (gridStep N)
      let j := algCellIndex N q x
      let xSnap := algSnapPoint N q x
      let t := kolmogorovMap N ν lam q xSnap
      let k := rowMajorIndex d N j
      if t ≤ mappedCenter N ν lam q j then
        if hk : 0 < k ∧ k < (N + 1) ^ d then
          sampleSeq d N f q ⟨k - 1, by omega⟩ +
            (sampleSeq d N f q ⟨k, hk.2⟩ - sampleSeq d N f q ⟨k - 1, by omega⟩) *
              shapeS ((t - abscissaSeq d N ν lam q ⟨k - 1, by omega⟩) /
                (abscissaSeq d N ν lam q ⟨k, hk.2⟩ - abscissaSeq d N ν lam q ⟨k - 1, by omega⟩))
        else sampledVal f N q j
      else
        if hk : k + 1 < (N + 1) ^ d then
          sampleSeq d N f q ⟨k, by omega⟩ +
            (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) *
              shapeS ((t - abscissaSeq d N ν lam q ⟨k, by omega⟩) /
                (abscissaSeq d N ν lam q ⟨k + 1, hk⟩ - abscissaSeq d N ν lam q ⟨k, by omega⟩))
        else sampledVal f N q j := by rfl

@[simp]
theorem algLayerEval_apply (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    algLayerEval d N f q x =
      let ν := nuStar d (gridStep N)
      let lam := lambdaStar d (gridStep N)
      let j := algCellIndex N q x
      let xSnap := algSnapPoint N q x
      let t := kolmogorovMap N ν lam q xSnap
      let k := rowMajorIndex d N j
      if t ≤ mappedCenter N ν lam q j then
        if hk : 0 < k ∧ k < (N + 1) ^ d then
          sampleSeq d N f q ⟨k - 1, by omega⟩ +
            (sampleSeq d N f q ⟨k, hk.2⟩ - sampleSeq d N f q ⟨k - 1, by omega⟩) *
              shapeS ((t - abscissaSeq d N ν lam q ⟨k - 1, by omega⟩) /
                (abscissaSeq d N ν lam q ⟨k, hk.2⟩ - abscissaSeq d N ν lam q ⟨k - 1, by omega⟩))
        else sampledVal f N q j
      else
        if hk : k + 1 < (N + 1) ^ d then
          sampleSeq d N f q ⟨k, by omega⟩ +
            (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) *
              shapeS ((t - abscissaSeq d N ν lam q ⟨k, by omega⟩) /
                (abscissaSeq d N ν lam q ⟨k + 1, hk⟩ - abscissaSeq d N ν lam q ⟨k, by omega⟩))
        else sampledVal f N q j := by rfl

/-- Parallel sum `∑_{q=1}^N algLayerEval d N f q x` approximating `f x`. -/
@[nolint defsWithUnderscore]
noncomputable def algApproxKST (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N, algLayerEval d N f q x

theorem algApproxKST_def (d N : ℕ) :
    algApproxKST d N = fun f x ↦ ∑ q ∈ Finset.Icc 1 N, algLayerEval d N f q x := by rfl

@[simp]
theorem algApproxKST_apply (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    algApproxKST d N f x = ∑ q ∈ Finset.Icc 1 N, algLayerEval d N f q x := by rfl

/-- Pointwise absolute approximation error `|f x - algApproxKST d N f x|`. -/
@[nolint defsWithUnderscore]
noncomputable def algPointwiseError (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |f x - algApproxKST d N f x|

theorem algPointwiseError_def (d N : ℕ) :
    algPointwiseError d N = fun f x ↦ |f x - algApproxKST d N f x| := by rfl

@[simp]
theorem algPointwiseError_apply (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    algPointwiseError d N f x = |f x - algApproxKST d N f x| := by rfl

/-! ### Grid arithmetic and cell-index lookup -/

private lemma gridStep_lt_one {N : ℕ} (hN : 2 ≤ N) : gridStep N < 1 := by
  rw [gridStep_apply, div_lt_one (by exact_mod_cast (by omega : 0 < N))]
  exact_mod_cast (by omega : 1 < N)

private lemma grid_shift_facts {N q : ℕ} (hN : 1 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    0 < gridGap N ∧ 0 < gridStep N ∧ (N : ℝ) * gridGap N = gridStep N ∧
      (N : ℝ) * gridStep N = 1 ∧ 0 < (q : ℝ) * gridGap N ∧ (q : ℝ) * gridGap N ≤ gridStep N := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hδpos : 0 < gridGap N := gridGap_pos hN
  have hhpos : 0 < gridStep N := gridStep_pos hN
  have hNδ : (N : ℝ) * gridGap N = gridStep N := by rw [gridGap_apply, gridStep_apply]; field_simp
  have hNh : (N : ℝ) * gridStep N = 1 := by rw [gridStep_apply]; exact mul_one_div_cancel hNne
  exact ⟨hδpos, hhpos, hNδ, hNh, mul_pos (by exact_mod_cast hq1) hδpos,
    hNδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hqN) hδpos.le⟩

private lemma algCellIndex_coord_bounds {d N q : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    (algCellIndex N q x p : ℝ) * gridStep N + (q : ℝ) * gridGap N ≤ x p ∧
      x p < ((algCellIndex N q x p : ℝ) + 1) * gridStep N + (q : ℝ) * gridGap N := by
  have hhpos : 0 < gridStep N := gridStep_pos hN
  have hlo := (le_div_iff₀ hhpos).mp (Int.floor_le ((x p - (q : ℝ) * gridGap N) / gridStep N))
  have hhi := (div_lt_iff₀ hhpos).mp
    (Int.lt_floor_add_one ((x p - (q : ℝ) * gridGap N) / gridStep N))
  rw [algCellIndex_apply]
  exact ⟨by linarith, by linarith⟩

/-- For any `x ∈ unitCube d`, every coordinate of `algCellIndex N q x` lies in `[-1, N - 1]`. -/
theorem algCellIndex_mem_Icc {d N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) (p : Fin d) :
    algCellIndex N q x p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1) := by
  rcases grid_shift_facts (by omega : 1 ≤ N) hq1 hqN with ⟨_, hhpos, _, hNh, hqδ_pos, hqδ_le⟩
  rcases mem_unitCube_iff.mp hx p with ⟨hxp0, hxp1⟩
  rw [algCellIndex_apply, mem_Icc]
  refine ⟨Int.le_floor.mpr ?_, ?_⟩
  · rw [Int.cast_neg, Int.cast_one, le_div_iff₀ hhpos]; linarith
  · have hlt : ⌊(x p - (q : ℝ) * gridGap N) / gridStep N⌋ < (N : ℤ) := by
      rw [Int.floor_lt, Int.cast_natCast, div_lt_iff₀ hhpos]; linarith
    omega

/-- When `x` belongs to an active hypercube `hypercubeSet N q j`, `algCellIndex N q x` recovers
`j` identically. -/
theorem algCellIndex_eq_of_mem_hypercube {d N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : Fin d → ℤ} (hj : ∀ p, j p ∈ activeIndexSet N q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercubeSet N q j) :
    algCellIndex N q x = j := by
  have hhpos : 0 < gridStep N := gridStep_pos (by omega)
  have hδpos : 0 < gridGap N := gridGap_pos (by omega)
  ext p
  have hmem : x p ∈ shiftedIntervalSet N q (j p) ∩ Icc (0 : ℝ) 1 := by
    rw [← Icc_lowerCornerCoord_upperCornerCoord hN hq1 hqN (activeIndexSet_subset_Icc N q (hj p))]
    exact mem_hypercubeSet_iff.mp hx p
  have hsh := hmem.1
  rw [shiftedIntervalSet_apply, mem_Icc, gridTDelta_apply, gridT_apply, gridT_apply,
    Int.cast_add, Int.cast_one] at hsh
  rw [algCellIndex_apply, Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hhpos).mpr (by linarith [hsh.1]),
    (div_lt_iff₀ hhpos).mpr (by linarith [hsh.2])⟩

/-- When `x` belongs to an active hypercube `hypercubeSet N q j`, gap snapping leaves `x`
unchanged. -/
theorem algSnapPoint_eq_of_mem_hypercube {d N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : Fin d → ℤ} (hj : ∀ p, j p ∈ activeIndexSet N q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercubeSet N q j) :
    algSnapPoint N q x = x := by
  have hj_eq := algCellIndex_eq_of_mem_hypercube hN hq1 hqN hj hx
  ext p
  have hx_hi := (mem_hypercubeSet_iff.mp hx p).2
  rw [algSnapPoint_apply, hj_eq, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hx_hi))]

/-! ### Exact outer-function agreement on non-boundary-row hypercubes -/

private lemma algLayerEval_eq_outerFun_of_snap_mem {d N q : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hj : ∀ p, algCellIndex N q x p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1))
    (hj0_lo : 0 ≤ algCellIndex N q x ⟨0, by omega⟩)
    (hj0_hi : algCellIndex N q x ⟨0, by omega⟩ ≤ (N : ℤ) - 2)
    (hxSnap : algSnapPoint N q x ∈ hypercubeSet N q (algCellIndex N q x)) :
    algLayerEval d N f q x =
      outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
        (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q
          (algSnapPoint N q x)) := by
  let ν := nuStar d (gridStep N)
  let lam := lambdaStar d (gridStep N)
  have hh0 : 0 < gridStep N := gridStep_pos (by omega)
  have hh1 : gridStep N < 1 := gridStep_lt_one hN
  have hsep : IsSepCondition d (gridStep N) ν lam :=
    ((mem_admissibleLambdaSet_iff d (gridStep N) ν lam).mp
      (lambdaStar_mem_admissibleLambdaSet hd hh0 hh1)).1
  have hmono : StrictMono (abscissaSeq d N ν lam q) := abscissaSeq_strictMono_star hd hN hq1 hqN
  have hpiece := exists_same_row_piece_of_mem_hypercube hd hN (nuStar_pos hd hh0 hh1)
    (nuStar_lt_h hd hh0 hh1) hq1 hqN hsep hj hj0_lo hj0_hi hxSnap
  rw [algLayerEval_apply]
  dsimp only
  split_ifs with hle hk_left hk_right
  · have hm : (rowMajorIndex d N (algCellIndex N q x) - 1) + 1 < (N + 1) ^ d := by omega
    have hfin : (⟨(rowMajorIndex d N (algCellIndex N q x) - 1) + 1, hm⟩ : Fin ((N + 1) ^ d)) =
        ⟨rowMajorIndex d N (algCellIndex N q x), hk_left.2⟩ := Fin.ext (by dsimp; omega)
    have ht_mem : kolmogorovMap N ν lam q (algSnapPoint N q x) ∈
        Icc (abscissaSeq d N ν lam q ⟨rowMajorIndex d N (algCellIndex N q x) - 1, by omega⟩)
          (abscissaSeq d N ν lam q ⟨rowMajorIndex d N (algCellIndex N q x), hk_left.2⟩) := by
      rcases hpiece with ⟨_, _, hmem, _⟩ | ⟨hge, _, _, _⟩
      · exact hmem
      · have ht_eq : kolmogorovMap N ν lam q (algSnapPoint N q x) =
            abscissaSeq d N ν lam q ⟨rowMajorIndex d N (algCellIndex N q x), hk_left.2⟩ := by
          rw [abscissaSeq_apply, rowMajorTuple_rowMajorIndex hj]; linarith
        rw [ht_eq]
        exact ⟨(hmono (show (⟨rowMajorIndex d N (algCellIndex N q x) - 1, by omega⟩ :
          Fin ((N + 1) ^ d)) < ⟨rowMajorIndex d N (algCellIndex N q x), hk_left.2⟩ by
            change rowMajorIndex d N (algCellIndex N q x) - 1 <
              rowMajorIndex d N (algCellIndex N q x); omega)).le, le_rfl⟩
    have ht_mem' : kolmogorovMap N ν lam q (algSnapPoint N q x) ∈
        Icc (abscissaSeq d N ν lam q ⟨rowMajorIndex d N (algCellIndex N q x) - 1, by omega⟩)
          (abscissaSeq d N ν lam q ⟨(rowMajorIndex d N (algCellIndex N q x) - 1) + 1, hm⟩) := by
      simpa only [hfin] using ht_mem
    rw [outerFun_eq_on_piece hmono f hm ht_mem']
    simp only [hfin, ν, lam]
  · exfalso
    have hk_pos : 0 < rowMajorIndex d N (algCellIndex N q x) := by
      have := rowMajorIndex_update_zero_sub_one (N := N) (j := algCellIndex N q x)
        (by omega : 0 < d) hj0_lo
      omega
    exact hk_left ⟨hk_pos, rowMajorIndex_lt hj⟩
  · rcases hpiece with ⟨hle', _, _, _⟩ | ⟨_, _, hmem, _⟩
    · exact absurd hle' hle
    · rw [outerFun_eq_on_piece hmono f hk_right hmem]
  · rcases hpiece with ⟨hle', _, _, _⟩ | ⟨_, hk_succ, _, _⟩
    · exact absurd hle' hle
    · exact absurd hk_succ hk_right

/-- Exact agreement between `algLayerEval` and `outerFun` composed with `kolmogorovMap` on every
active hypercube with non-boundary first index `0 ≤ j 0 ≤ N - 2`. -/
theorem algLayerEval_eq_outerFun_of_mem_hypercube {d N q : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {j : Fin d → ℤ} (hj : ∀ p, j p ∈ activeIndexSet N q)
    (hj0_lo : 0 ≤ j ⟨0, by omega⟩) (hj0_hi : j ⟨0, by omega⟩ ≤ (N : ℤ) - 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercubeSet N q j) :
    algLayerEval d N f q x =
      outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
        (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x) := by
  obtain rfl := (algCellIndex_eq_of_mem_hypercube hN hq1 hqN hj hx).symm
  have hxSnap : algSnapPoint N q x = x := algSnapPoint_eq_of_mem_hypercube hN hq1 hqN hj hx
  have hj_icc : ∀ p, algCellIndex N q x p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1) :=
    fun p ↦ activeIndexSet_subset_Icc N q (hj p)
  rw [algLayerEval_eq_outerFun_of_snap_mem hd hN hq1 hqN f x hj_icc hj0_lo hj0_hi
    (hxSnap.symm ▸ hx), hxSnap]

/-! ### Interior snapping geometry and Euclidean distance bounds -/

private lemma abs_sub_algSnapPoint_le {d : ℕ} (N q : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (p : Fin d) : |x p - algSnapPoint N q x p| ≤ gridGap N := by
  have hδ_nn : 0 ≤ gridGap N := by rw [gridGap_apply]; positivity
  rw [algSnapPoint_apply]
  split_ifs
  · rw [sub_sub_cancel, abs_of_nonneg hδ_nn]
  · simp [hδ_nn]

private lemma dist_le_sqrt_mul_of_abs_sub_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {B : ℝ} (hB : 0 ≤ B) (hxy : ∀ p : Fin d, |x p - y p| ≤ B) :
    dist x y ≤ Real.sqrt (d : ℝ) * B := by
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ p : Fin d, dist (x p) (y p) ^ 2) ≤ (d : ℝ) * B ^ 2 := by
    calc (∑ p : Fin d, dist (x p) (y p) ^ 2)
        ≤ ∑ _p : Fin d, B ^ 2 := Finset.sum_le_sum fun p _ ↦ by
          rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hxy p) 2
      _ = (d : ℝ) * B ^ 2 := by simp
  calc Real.sqrt (∑ p : Fin d, dist (x p) (y p) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (B ^ 2)
    _ = Real.sqrt (d : ℝ) * B := by rw [Real.sqrt_sq hB]

/-- On `interiorCube d N` with `3 ≤ N` and `1 ≤ q ≤ N`, every coordinate of `algCellIndex N q x`
is strictly interior (`0 ≤ j_p ≤ N - 2`) and `algSnapPoint N q x` belongs to the corresponding
hypercube `hypercubeSet N q (algCellIndex N q x)`. -/
theorem algSnapPoint_mem_hypercube_of_interior {d N q : ℕ} (hN : 3 ≤ N) (hq1 : 1 ≤ q)
    (hqN : q ≤ N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interiorCube d N) :
    (∀ p, 0 ≤ algCellIndex N q x p ∧ algCellIndex N q x p ≤ (N : ℤ) - 2) ∧
      algSnapPoint N q x ∈ hypercubeSet N q (algCellIndex N q x) := by
  have hN1 : 1 ≤ N := by omega
  rcases grid_shift_facts hN1 hq1 hqN with ⟨hδpos, hhpos, hNδ, hNh, hqδ_pos, hqδ_le⟩
  have h3δ : 3 * gridGap N ≤ gridStep N :=
    hNδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hδpos.le
  have hj_int : ∀ p, 0 ≤ algCellIndex N q x p ∧ algCellIndex N q x p ≤ (N : ℤ) - 2 := fun p ↦ by
    rcases mem_interiorCube_iff.mp hx p with ⟨hxp_lo, hxp_hi⟩
    rw [algCellIndex_apply]
    refine ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hhpos.le), ?_⟩
    have hlt : ⌊(x p - (q : ℝ) * gridGap N) / gridStep N⌋ < (N : ℤ) - 1 := by
      rw [Int.floor_lt, div_lt_iff₀ hhpos]; push_cast; linarith
    omega
  refine ⟨hj_int, mem_hypercubeSet_iff.mpr fun p ↦ ?_⟩
  rcases hj_int p with ⟨hjp0, hjpN2⟩
  rcases algCellIndex_coord_bounds (q := q) hN1 x p with ⟨hx_lo, hx_hi⟩
  have hne_lo : algCellIndex N q x p ≠ -1 := by omega
  have hne_hi : algCellIndex N q x p ≠ (N : ℤ) - 1 := by omega
  have hlo_eq : lowerCornerCoord N q (algCellIndex N q x p) =
      (algCellIndex N q x p : ℝ) * gridStep N + (q : ℝ) * gridGap N := by
    simp only [lowerCornerCoord_apply, hne_lo, ↓reduceIte, gridTDelta_apply, gridT_apply]; ring
  have hhi_eq : upperCornerCoord N q (algCellIndex N q x p) =
      ((algCellIndex N q x p : ℝ) + 1) * gridStep N + ((q : ℝ) - 1) * gridGap N := by
    simp only [upperCornerCoord_apply, hne_hi, ↓reduceIte, gridT_apply, Int.cast_add, Int.cast_one]
  rw [algSnapPoint_apply, mem_Icc]
  split_ifs with hgt
  · rw [hhi_eq] at hgt; rw [hlo_eq, hhi_eq]; exact ⟨by linarith, by linarith⟩
  · exact ⟨hlo_eq ▸ hx_lo, not_lt.mp hgt⟩

/-- Euclidean distance between `x` and `algSnapPoint N q x` is at most `√d * gridGap N`. -/
theorem dist_algSnapPoint_le {d : ℕ} (N q : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dist x (algSnapPoint N q x) ≤ Real.sqrt (d : ℝ) * gridGap N := by
  have hδ_nn : 0 ≤ gridGap N := by rw [gridGap_apply]; positivity
  exact dist_le_sqrt_mul_of_abs_sub_le hδ_nn (abs_sub_algSnapPoint_le N q x)

/-! ### Uniform `O(N^{-α})` convergence on `interiorCube d N` -/

private lemma dist_hypercubeCenter_update {d N q : ℕ} (j : Fin d → ℤ) (p₀ : Fin d) (v : ℤ) :
    dist (hypercubeCenter N q (Function.update j p₀ v)) (hypercubeCenter N q j) =
      |centerCoord N q v - centerCoord N q (j p₀)| := by
  classical
  rw [EuclideanSpace.dist_eq]
  have hsum :
      (∑ p : Fin d, dist (hypercubeCenter N q (Function.update j p₀ v) p)
        (hypercubeCenter N q j p) ^ 2) = (centerCoord N q v - centerCoord N q (j p₀)) ^ 2 := by
    rw [Finset.sum_eq_single p₀]
    · simp [Real.dist_eq, sq_abs]
    · intro p _ hp; simp [Function.update_of_ne hp]
    · intro hp₀; exact absurd (Finset.mem_univ p₀) hp₀
  rw [hsum, Real.sqrt_sq_eq_abs]

private lemma holder_center_update_le {d N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d))
    {j : Fin d → ℤ} (hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) (p₀ : Fin d) (v : ℤ)
    (hv : v ∈ Icc (-1 : ℤ) ((N : ℤ) - 1))
    (hstep : |centerCoord N q v - centerCoord N q (j p₀)| ≤ (3 / 2 : ℝ) * gridStep N) :
    |f (hypercubeCenter N q (Function.update j p₀ v)) - f (hypercubeCenter N q j)| ≤
      (c : ℝ) * ((3 / 2 : ℝ) * gridStep N) ^ (α : ℝ) := by
  have hj_upd : ∀ p, Function.update j p₀ v p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1) := fun p ↦ by
    by_cases hp : p = p₀
    · subst hp; simpa using hv
    · simpa [Function.update_of_ne hp] using hj p
  have hc_upd := (hypercubeCenter_mem_unitCube hN hq1 hqN hj_upd).2
    (hypercubeCenter_mem_unitCube hN hq1 hqN hj_upd).1
  have hc_j := (hypercubeCenter_mem_unitCube hN hq1 hqN hj).2
    (hypercubeCenter_mem_unitCube hN hq1 hqN hj).1
  simpa only [Real.dist_eq] using hf.dist_le_of_le hc_upd hc_j
    ((dist_hypercubeCenter_update j p₀ v).le.trans hstep)

/-- Uniform `O(N^{-α})` pointwise error bound for the parallel evaluation scheme on
`interiorCube d N`. -/
theorem algPointwiseError_le_interiorCube {d N : ℕ} (hd : 2 ≤ d) (hN : 3 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interiorCube d N) :
    algPointwiseError d N f x ≤
      ((3 / 2 : ℝ) ^ (α : ℝ) + (d : ℝ) ^ ((α : ℝ) / 2)) * ((c : ℝ) / (N : ℝ) ^ (α : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hh0 : 0 < gridStep N := gridStep_pos hN1
  have hh1 : gridStep N < 1 := gridStep_lt_one hN2
  have hδ_lt_h := gridGap_lt_gridStep hN2
  have hx_unit : x ∈ unitCube d := interiorCube_subset_unitCube hN1 hx
  let ν := nuStar d (gridStep N)
  let lam := lambdaStar d (gridStep N)
  have hsep : IsSepCondition d (gridStep N) ν lam :=
    ((mem_admissibleLambdaSet_iff d (gridStep N) ν lam).mp
      (lambdaStar_mem_admissibleLambdaSet hd hh0 hh1)).1
  let B : ℝ := (c : ℝ) * (Real.sqrt (d : ℝ) * gridStep N) ^ (α : ℝ) +
    (c : ℝ) * ((3 / 2 : ℝ) * gridStep N) ^ (α : ℝ)
  have hlayer : ∀ q ∈ Finset.Icc 1 N,
      |f x / (N : ℝ) - algLayerEval d N f q x| ≤ B / (N : ℝ) := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hqN⟩
    rcases grid_shift_facts hN1 hq1 hqN with ⟨_, _, hNδ, _, _, _⟩
    rcases algSnapPoint_mem_hypercube_of_interior hN hq1 hqN hx with ⟨hj_int, hxSnap⟩
    let j := algCellIndex N q x
    let p₀ : Fin d := ⟨0, by omega⟩
    have hj_icc : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1) :=
      fun p ↦ ⟨by linarith [(hj_int p).1], by linarith [(hj_int p).2]⟩
    have hmono : StrictMono (abscissaSeq d N ν lam q) := abscissaSeq_strictMono_star hd hN2 hq1 hqN
    rw [algLayerEval_eq_outerFun_of_snap_mem hd hN2 hq1 hqN f x hj_icc
      (hj_int p₀).1 (hj_int p₀).2 hxSnap]
    have hc_j := (hypercubeCenter_mem_unitCube hN2 hq1 hqN hj_icc).2
      (hypercubeCenter_mem_unitCube hN2 hq1 hqN hj_icc).1
    have hdist_x_cj : dist x (hypercubeCenter N q j) ≤ Real.sqrt (d : ℝ) * gridStep N := by
      refine dist_le_sqrt_mul_of_abs_sub_le hh0.le fun p ↦ ?_
      have h1 := abs_sub_algSnapPoint_le N q x p
      have h2 := abs_sub_centerCoord_le_interior hN2 (hj_int p).1 (hj_int p).2
        (mem_hypercubeSet_iff.mp hxSnap p)
      have htri : |x p - hypercubeCenter N q j p| ≤
          |x p - algSnapPoint N q x p| + |algSnapPoint N q x p - centerCoord N q (j p)| := by
        rw [hypercubeCenter_apply, show x p - centerCoord N q (j p) =
          (x p - algSnapPoint N q x p) + (algSnapPoint N q x p - centerCoord N q (j p)) by ring]
        exact abs_add_le _ _
      linarith
    have hfx_cj : |f x - f (hypercubeCenter N q j)| ≤
        (c : ℝ) * (Real.sqrt (d : ℝ) * gridStep N) ^ (α : ℝ) := by
      simpa only [Real.dist_eq] using hf.dist_le_of_le hx_unit hc_j hdist_x_cj
    have hk_tuple := rowMajorTuple_rowMajorIndex (N := N) hj_icc
    rcases exists_same_row_piece_of_mem_hypercube hd hN2 (nuStar_pos hd hh0 hh1)
        (nuStar_lt_h hd hh0 hh1) hq1 hqN hsep hj_icc (hj_int p₀).1 (hj_int p₀).2 hxSnap with
      ⟨_, _, ht_mem, htuple_prev⟩ | ⟨_, hk_succ, ht_mem, htuple_next⟩
    · have hm : (rowMajorIndex d N j - 1) + 1 < (N + 1) ^ d := by
        have := rowMajorIndex_lt hj_icc; omega
      have hfin : (⟨(rowMajorIndex d N j - 1) + 1, hm⟩ : Fin ((N + 1) ^ d)) =
          ⟨rowMajorIndex d N j, rowMajorIndex_lt hj_icc⟩ := Fin.ext (by dsimp; omega)
      have ht_mem' : kolmogorovMap N ν lam q (algSnapPoint N q x) ∈
          Icc (abscissaSeq d N ν lam q ⟨rowMajorIndex d N j - 1, by omega⟩)
            (abscissaSeq d N ν lam q ⟨(rowMajorIndex d N j - 1) + 1, hm⟩) := by
        simpa only [hfin] using ht_mem
      have hosc := abs_div_sub_outerFun_le_right hN1 hmono f x hm ht_mem'
      have hstep_bds := centerCoord_succ_sub_bounds (N := N) (q := q) hN2 hq1 hqN
        (j := j p₀ - 1) (by linarith [(hj_int p₀).1]) (by linarith [(hj_int p₀).2])
      rw [sub_add_cancel] at hstep_bds
      have hadj := holder_center_update_le hN2 hq1 hqN hf hj_icc p₀ (j p₀ - 1)
        ⟨by linarith [(hj_int p₀).1], by linarith [(hj_int p₀).2]⟩
        (by rw [abs_sub_comm, abs_of_pos hstep_bds.1]; exact hstep_bds.2)
      have hdiff : |sampleSeq d N f q ⟨rowMajorIndex d N j, rowMajorIndex_lt hj_icc⟩ -
          sampleSeq d N f q ⟨rowMajorIndex d N j - 1, by omega⟩| ≤
          ((c : ℝ) * ((3 / 2 : ℝ) * gridStep N) ^ (α : ℝ)) / (N : ℝ) := by
        simp only [sampleSeq_apply, sampledVal_apply, hk_tuple, htuple_prev]
        rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
        exact div_le_div_of_nonneg_right hadj hNpos.le
      rw [hfin, hk_tuple] at hosc
      dsimp only [ν, lam, B] at hosc ⊢
      rw [add_div]; linarith [div_le_div_of_nonneg_right hfx_cj hNpos.le]
    · have hosc := abs_div_sub_outerFun_le_left hN1 hmono f x hk_succ ht_mem
      have hstep_bds := centerCoord_succ_sub_bounds (N := N) (q := q) hN2 hq1 hqN
        (j := j p₀) (by linarith [(hj_int p₀).1]) (hj_int p₀).2
      have hadj := holder_center_update_le hN2 hq1 hqN hf hj_icc p₀ (j p₀ + 1)
        ⟨by linarith [(hj_int p₀).1], by linarith [(hj_int p₀).2]⟩
        (by rw [abs_of_pos hstep_bds.1]; exact hstep_bds.2)
      have hfin0 : (⟨rowMajorIndex d N j, by omega⟩ : Fin ((N + 1) ^ d)) =
          ⟨rowMajorIndex d N j, rowMajorIndex_lt hj_icc⟩ := rfl
      have hdiff : |sampleSeq d N f q ⟨rowMajorIndex d N j + 1, hk_succ⟩ -
          sampleSeq d N f q ⟨rowMajorIndex d N j, rowMajorIndex_lt hj_icc⟩| ≤
          ((c : ℝ) * ((3 / 2 : ℝ) * gridStep N) ^ (α : ℝ)) / (N : ℝ) := by
        simp only [sampleSeq_apply, sampledVal_apply, hk_tuple, htuple_next]
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right hadj hNpos.le
      rw [hfin0, hk_tuple] at hosc
      dsimp only [ν, lam, B] at hosc ⊢
      rw [add_div]; linarith [div_le_div_of_nonneg_right hfx_cj hNpos.le]
  have hsum_eq : f x - algApproxKST d N f x =
      ∑ q ∈ Finset.Icc 1 N, (f x / (N : ℝ) - algLayerEval d N f q x) := by
    rw [algApproxKST_apply, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
  have herr_le : algPointwiseError d N f x ≤ B := by
    rw [algPointwiseError_apply, hsum_eq]
    calc |∑ q ∈ Finset.Icc 1 N, (f x / (N : ℝ) - algLayerEval d N f q x)|
        ≤ ∑ q ∈ Finset.Icc 1 N, |f x / (N : ℝ) - algLayerEval d N f q x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Finset.Icc 1 N, (B / (N : ℝ)) := Finset.sum_le_sum hlayer
      _ = B := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            mul_div_cancel₀ _ hNpos.ne']
  have hh_rpow : (gridStep N) ^ (α : ℝ) = 1 / (N : ℝ) ^ (α : ℝ) := by
    rw [gridStep_apply, Real.div_rpow zero_le_one hNpos.le, Real.one_rpow]
  have hsqrt_rpow : (Real.sqrt (d : ℝ)) ^ (α : ℝ) = (d : ℝ) ^ ((α : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d),
      show (1 / 2 : ℝ) * (α : ℝ) = (α : ℝ) / 2 by ring]
  refine herr_le.trans_eq ?_
  dsimp only [B]
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hh0.le, Real.mul_rpow (by norm_num) hh0.le,
    hh_rpow, hsqrt_rpow]
  ring

/-- Boundedness above and uniform supremum (`L^∞`) error bound for `algPointwiseError` over
`interiorCube d N`. -/
theorem algPointwiseError_sSup_le_interiorCube {d N : ℕ} (hd : 2 ≤ d) (hN : 3 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d)) :
    BddAbove (algPointwiseError d N f '' interiorCube d N) ∧
      sSup (algPointwiseError d N f '' interiorCube d N) ≤
        ((3 / 2 : ℝ) ^ (α : ℝ) + (d : ℝ) ^ ((α : ℝ) / 2)) * ((c : ℝ) / (N : ℝ) ^ (α : ℝ)) := by
  have hbd : ∀ y ∈ algPointwiseError d N f '' interiorCube d N,
      y ≤ ((3 / 2 : ℝ) ^ (α : ℝ) + (d : ℝ) ^ ((α : ℝ) / 2)) *
        ((c : ℝ) / (N : ℝ) ^ (α : ℝ)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact algPointwiseError_le_interiorCube hd hN hf hx
  rcases interiorCube_nonempty (d := d) (by omega : 2 ≤ N) with ⟨x₀, hx₀⟩
  exact ⟨⟨_, hbd⟩, csSup_le ⟨algPointwiseError d N f x₀, x₀, hx₀, rfl⟩ hbd⟩

/-- Uniform convergence `sup_{x ∈ interiorCube d N} algPointwiseError d N f x → 0` as `N → ∞`
whenever `0 < α` and `HolderOnWith c α f (unitCube d)`. -/
theorem algPointwiseError_sSup_tendsto_zero {d : ℕ} (hd : 2 ≤ d) {c α : NNReal} (hα0 : 0 < α)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d)) :
    Filter.Tendsto (fun N : ℕ ↦ sSup (algPointwiseError d N f '' interiorCube d N))
      Filter.atTop (nhds 0) := by
  let K : ℝ := ((3 / 2 : ℝ) ^ (α : ℝ) + (d : ℝ) ^ ((α : ℝ) / 2)) * (c : ℝ)
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα0
  have htend : Filter.Tendsto (fun N : ℕ ↦ K * (N : ℝ) ^ (-(α : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop).const_mul K
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩) htend
  · rcases interiorCube_nonempty (d := d) (by omega : 2 ≤ N) with ⟨x₀, hx₀⟩
    have hbdd := (algPointwiseError_sSup_le_interiorCube hd hN hf).1
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  · refine (algPointwiseError_sSup_le_interiorCube hd hN hf).2.trans_eq ?_
    rw [Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]
    dsimp only [K]
    ring

/-- Non-degenerate instantiation on any coordinate projection `fun x ↦ x p`: the projection is
`(1, 1)`-Hölder on `unitCube d` and its uniform `algPointwiseError` over `interiorCube d N`
converges to `0` as `N → ∞`. -/
theorem algPointwiseError_coordProj_tendsto_zero {d : ℕ} (hd : 2 ≤ d) (p : Fin d) :
    HolderOnWith 1 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x p) (unitCube d) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          sSup (algPointwiseError d N (fun x : EuclideanSpace ℝ (Fin d) ↦ x p) ''
            interiorCube d N))
        Filter.atTop (nhds 0) := by
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x p) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, PiLp.sub_apply] using
        PiLp.norm_apply_le (x - y) p
  have hhol : HolderOnWith 1 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x p) (unitCube d) :=
    (holderWith_one.mpr hlip).holderOnWith (unitCube d)
  exact ⟨hhol, algPointwiseError_sSup_tendsto_zero hd zero_lt_one hhol⟩

end Papers.arxiv_2508_04392

end
