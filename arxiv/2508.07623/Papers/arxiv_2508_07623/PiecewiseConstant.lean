module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07623.Stability
public import Papers.arxiv_2508_07623.WaterFilling

/-!
# Piecewise Constant Density Differential Games

This module formalizes Section 5 of Gou–Huang–Kang–Yao (`arXiv:2508.07623v2`), extending
noncooperative and mixed differential games with infinite-dimensional density constraints from
time-invariant control densities to piecewise constant density curves on a finite partition
`T_0 < T_1 < ... < T_l` of `[s, T]`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.TimePartition`,
  `Papers.arxiv_2508_07623.piecewiseDensityCurve`,
  `Papers.arxiv_2508_07623.piecewiseDensityCurve_apply_of_mem_Icc_zero`,
  `Papers.arxiv_2508_07623.piecewiseDensityCurve_apply_of_mem_Ioc`,
  `Papers.arxiv_2508_07623.piecewiseDensityCurve_subEnd`,
  `Papers.arxiv_2508_07623.piecewiseDensityCurve_mem_admissibleMarketSet`:
  strictly increasing time partitions `T_0 < T_1 < ... < T_l`, piecewise constant control curves
  `\widetilde{u}(t) = \widetilde{u}_1 \mathbb{I}_{[T_0, T_1]}(t) +`
  `\sum_{m=2}^l \widetilde{u}_m \mathbb{I}_{(T_{m-1}, T_m]}(t)`,
  sub-interval evaluation identities, and preservation of the admissible density constraint set.
- `Papers.arxiv_2508_07623.PiecewiseDifferentialGame`,
  `Papers.arxiv_2508_07623.piecewiseSubPayoff`,
  `Papers.arxiv_2508_07623.piecewiseTotalWAP`:
  multi-stage differential game data on `[T_{m-1}, T_m]`, sub-interval value functions
  `\widehat{\widetilde{V}}_{im}`, and total weighted aggregate payoff across `[s, T]`.
- `Papers.arxiv_2508_07623.IsPiecewiseNNE`,
  `Papers.arxiv_2508_07623.IsPiecewiseNNEVI`,
  `Papers.arxiv_2508_07623.isPiecewiseNNE_iff_forall_subgame`,
  `Papers.arxiv_2508_07623.IsPiecewiseMNE`,
  `Papers.arxiv_2508_07623.IsPiecewiseMNEVI`,
  `Papers.arxiv_2508_07623.isPiecewiseMNE_iff_forall_subgame`:
  Problem 5.1, Problem 5.2, their variational inequality
  formulations, and sub-interval decomposition theorems.
- `Papers.arxiv_2508_07623.existsUnique_isPiecewiseNNEVI`,
  `Papers.arxiv_2508_07623.existsUnique_isPiecewiseStrongNNE`,
  `Papers.arxiv_2508_07623.existsUnique_isPiecewiseMNEVI`,
  `Papers.arxiv_2508_07623.existsUnique_isPiecewiseMNE`,
  `Papers.arxiv_2508_07623.isPiecewiseNNEStable_of_forall_isCoerciveOperator`,
  `Papers.arxiv_2508_07623.isPiecewiseMNEStable_of_forall_isNegativeDefiniteOperator`:
  unique existence and perturbation stability for piecewise constant NNE and MNE problems.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Section 5 setup, Problem 5.1, Problem 5.2, and Section 5
  existence, uniqueness, and stability results (lines 969–1002):
  `TimePartition`, `piecewiseDensityCurve`, `PiecewiseDifferentialGame`, `piecewiseSubPayoff`,
  `piecewiseTotalWAP`, `IsPiecewiseNNE`, `IsPiecewiseNNEVI`, `isPiecewiseNNE_iff_forall_subgame`,
  `IsPiecewiseMNE`, `IsPiecewiseMNEVI`, `isPiecewiseMNE_iff_forall_subgame`,
  `existsUnique_isPiecewiseNNEVI`, `existsUnique_isPiecewiseStrongNNE`,
  `existsUnique_isPiecewiseMNEVI`, `existsUnique_isPiecewiseMNE`,
  `isPiecewiseNNEStable_of_forall_isCoerciveOperator`,
  `isPiecewiseMNEStable_of_forall_isNegativeDefiniteOperator`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2508_07623

/-! ### Time Partitions and Piecewise Constant Density Curves -/

/-- Finite partition `T_0 < T_1 < ... < T_l` of a compact time horizon `[T_0, T_l]` into `l`
sub-intervals. -/
@[ext]
structure TimePartition (l : ℕ) where
  /-- Ordered time breakpoints `T_0 < T_1 < ... < T_l`. -/
  breakpoint : Fin (l + 1) → ℝ
  /-- Strict monotonicity of the time breakpoints `T_0 < T_1 < ... < T_l`. -/
  strictMono_breakpoint : StrictMono breakpoint

namespace TimePartition

/-- Initial horizon time `T_0`. -/
@[expose] def startTime {l : ℕ} (P : TimePartition l) : ℝ := P.breakpoint 0

/-- Terminal horizon time `T_l`. -/
@[expose] def endTime {l : ℕ} (P : TimePartition l) : ℝ := P.breakpoint (Fin.last l)

/-- Left endpoint `T_m` of the `m`-th sub-interval `(0 ≤ m < l)`. -/
@[expose] def subStart {l : ℕ} (P : TimePartition l) (m : Fin l) : ℝ := P.breakpoint m.castSucc

/-- Right endpoint `T_{m+1}` of the `m`-th sub-interval `(0 ≤ m < l)`. -/
@[expose] def subEnd {l : ℕ} (P : TimePartition l) (m : Fin l) : ℝ := P.breakpoint m.succ

/-- Strict ordering `T_m < T_{m+1}` on each sub-interval. -/
theorem sub_lt {l : ℕ} (P : TimePartition l) (m : Fin l) : P.subStart m < P.subEnd m :=
  P.strictMono_breakpoint Fin.castSucc_lt_succ

/-- Non-strict ordering `T_m ≤ T_{m+1}` on each sub-interval. -/
theorem sub_le {l : ℕ} (P : TimePartition l) (m : Fin l) : P.subStart m ≤ P.subEnd m :=
  (P.sub_lt m).le

/-- Non-strict ordering `T_0 ≤ T_l` across the full time horizon. -/
theorem startTime_le_endTime {l : ℕ} (P : TimePartition l) : P.startTime ≤ P.endTime :=
  P.strictMono_breakpoint.monotone (Fin.zero_le (Fin.last l))

/-- Strict ordering `T_0 < T_l` when `0 < l`. -/
theorem startTime_lt_endTime {l : ℕ} (P : TimePartition l) (hl : 0 < l) :
    P.startTime < P.endTime :=
  P.strictMono_breakpoint (Fin.mk_lt_mk.mpr hl)

/-- Right endpoint of sub-interval `m` is at most the left endpoint of sub-interval `k`
whenever `m < k`. -/
theorem subEnd_le_subStart_of_lt {l : ℕ} (P : TimePartition l) {m k : Fin l} (hmk : m < k) :
    P.subEnd m ≤ P.subStart k :=
  P.strictMono_breakpoint.monotone (Fin.succ_le_castSucc_iff.mpr hmk)

/-- The `m`-th partition cell `[T_0, T_1]` (for `m = 0`) or `(T_m, T_{m+1}]` (for `m > 0`). -/
@[expose] def subCell {l : ℕ} (P : TimePartition l) (m : Fin l) : Set ℝ :=
  if m.1 = 0 then Icc (P.subStart m) (P.subEnd m) else Ioc (P.subStart m) (P.subEnd m)

/-- Distinct partition cells `subCell P m` and `subCell P k` are disjoint. -/
theorem disjoint_subCell {l : ℕ} (P : TimePartition l) {m k : Fin l} (hmk : m ≠ k) :
    Disjoint (P.subCell m) (P.subCell k) := by
  rw [Set.disjoint_left]
  intro t htm htk
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have hk0 : k.1 ≠ 0 := by omega
    have htm_le : t ≤ P.subEnd m := by
      dsimp [subCell] at htm; split_ifs at htm <;> exact htm.2
    have htk_gt : P.subStart k < t := by
      dsimp [subCell] at htk; split_ifs at htk with h
      · exact absurd h hk0
      · exact htk.1
    linarith [P.subEnd_le_subStart_of_lt hlt]
  · have hm0 : m.1 ≠ 0 := by omega
    have htk_le : t ≤ P.subEnd k := by
      dsimp [subCell] at htk; split_ifs at htk <;> exact htk.2
    have htm_gt : P.subStart m < t := by
      dsimp [subCell] at htm; split_ifs at htm with h
      · exact absurd h hm0
      · exact htm.1
    linarith [P.subEnd_le_subStart_of_lt hgt]

/-- Every time `t ∈ [T_0, T_l]` belongs to `subCell P m` for some `m : Fin l` when `0 < l`. -/
theorem exists_mem_subCell {l : ℕ} (P : TimePartition l) (hl : 0 < l) {t : ℝ}
    (ht : t ∈ Icc P.startTime P.endTime) : ∃ m : Fin l, t ∈ P.subCell m := by
  let S : Finset (Fin l) := Finset.univ.filter fun k : Fin l ↦ t ≤ P.subEnd k
  have hS : S.Nonempty := by
    let mlast : Fin l := ⟨l - 1, by omega⟩
    refine ⟨mlast, Finset.mem_filter.mpr ⟨Finset.mem_univ mlast, ?_⟩⟩
    have hlast : P.subEnd mlast = P.endTime := by
      dsimp [subEnd, endTime, mlast]
      congr 1
      ext
      simp only [Fin.val_last]
      omega
    rw [hlast]; exact ht.2
  let m : Fin l := S.min' hS
  have hm_mem : t ≤ P.subEnd m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine ⟨m, ?_⟩
  dsimp [subCell]
  split_ifs with hm0
  · refine ⟨?_, hm_mem⟩
    have hstart : P.subStart m = P.startTime := by
      dsimp [subStart, startTime]
      congr 1
      ext
      simp [hm0]
    rw [hstart]; exact ht.1
  · let m' : Fin l := ⟨m.1 - 1, by omega⟩
    have hm'_lt : m' < m := by change m.1 - 1 < m.1; omega
    have hm'_gt : P.subEnd m' < t := by
      by_contra hle
      have hmem : m' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m', not_lt.mp hle⟩
      exact not_lt_of_ge (Finset.min'_le S m' hmem) hm'_lt
    have hstep : P.subEnd m' = P.subStart m := by
      dsimp [subEnd, subStart, m']
      congr 1
      ext
      simp only [Fin.val_castSucc]
      omega
    rw [← hstep]; exact ⟨hm'_gt, hm_mem⟩

end TimePartition

/-- Piecewise constant density curve
`\widetilde{u}(t) = \widetilde{u}_1 \mathbb{I}_{[T_0, T_1]}(t) +`
`\sum_{m=2}^l \widetilde{u}_m \mathbb{I}_{(T_{m-1}, T_m]}(t)`
generated by sub-interval density profiles `u : Fin l → MarketL2 a b n` on `P : TimePartition l`. -/
@[expose]
noncomputable def piecewiseDensityCurve {a b : ℝ} {n l : ℕ} (P : TimePartition l)
    (u : Fin l → MarketL2 a b n) (t : ℝ) : MarketL2 a b n :=
  ∑ m : Fin l,
    (if m.1 = 0 then Icc (P.subStart m) (P.subEnd m) else Ioc (P.subStart m) (P.subEnd m)).indicator
      (fun _ ↦ u m) t

/-- Definitional unfolding of `piecewiseDensityCurve`. -/
theorem piecewiseDensityCurve_def {a b : ℝ} {n l : ℕ} (P : TimePartition l)
    (u : Fin l → MarketL2 a b n) (t : ℝ) :
    piecewiseDensityCurve P u t =
      ∑ m : Fin l,
        (if m.1 = 0 then Icc (P.subStart m) (P.subEnd m)
          else Ioc (P.subStart m) (P.subEnd m)).indicator (fun _ ↦ u m) t :=
  rfl

/-- Evaluation of `piecewiseDensityCurve P u t` on the initial closed cell `[T_0, T_1]`. -/
theorem piecewiseDensityCurve_apply_of_mem_Icc_zero {a b : ℝ} {n l : ℕ} (P : TimePartition l)
    (u : Fin l → MarketL2 a b n) {m : Fin l} (hm : m.1 = 0) {t : ℝ}
    (ht : t ∈ Icc (P.subStart m) (P.subEnd m)) :
    piecewiseDensityCurve P u t = u m := by
  rw [piecewiseDensityCurve_def, Finset.sum_eq_single m]
  · simp only [hm, ↓reduceIte, Set.indicator_of_mem ht]
  · intro k _ hkm
    have htm : t ∈ P.subCell m := by
      dsimp [TimePartition.subCell]; simp only [hm, ↓reduceIte]; exact ht
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (P.disjoint_subCell hkm.symm) htm) _
  · intro hm_univ
    exact False.elim (hm_univ (Finset.mem_univ m))

/-- Evaluation of `piecewiseDensityCurve P u t` on any subsequent half-open cell `(T_m, T_{m+1}]`
(`0 < m`). -/
theorem piecewiseDensityCurve_apply_of_mem_Ioc {a b : ℝ} {n l : ℕ} (P : TimePartition l)
    (u : Fin l → MarketL2 a b n) {m : Fin l} (hm : 0 < m.1) {t : ℝ}
    (ht : t ∈ Ioc (P.subStart m) (P.subEnd m)) :
    piecewiseDensityCurve P u t = u m := by
  have hm0 : m.1 ≠ 0 := Nat.ne_of_gt hm
  rw [piecewiseDensityCurve_def, Finset.sum_eq_single m]
  · simp only [hm0, ↓reduceIte, Set.indicator_of_mem ht]
  · intro k _ hkm
    have htm : t ∈ P.subCell m := by
      dsimp [TimePartition.subCell]; simp only [hm0, ↓reduceIte]; exact ht
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (P.disjoint_subCell hkm.symm) htm) _
  · intro hm_univ
    exact False.elim (hm_univ (Finset.mem_univ m))

/-- Evaluation of `piecewiseDensityCurve P u` at the right endpoint `T_{m+1}` of cell `m`. -/
@[simp, grind =]
theorem piecewiseDensityCurve_subEnd {a b : ℝ} {n l : ℕ} (P : TimePartition l)
    (u : Fin l → MarketL2 a b n) (m : Fin l) :
    piecewiseDensityCurve P u (P.subEnd m) = u m := by
  rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
  · exact piecewiseDensityCurve_apply_of_mem_Icc_zero P u hm0 (right_mem_Icc.mpr (P.sub_le m))
  · exact piecewiseDensityCurve_apply_of_mem_Ioc P u hmpos (right_mem_Ioc.mpr (P.sub_lt m))

/-- Admissibility preservation: if `0 < l` and `u m ∈ admissibleMarketSet a b n` for every
sub-interval `m`, then `piecewiseDensityCurve P u t ∈ admissibleMarketSet a b n` for all
`t ∈ [T_0, T_l]`. -/
theorem piecewiseDensityCurve_mem_admissibleMarketSet {a b : ℝ} {n l : ℕ} (P : TimePartition l)
    (hl : 0 < l) {u : Fin l → MarketL2 a b n}
    (hu : ∀ m : Fin l, u m ∈ admissibleMarketSet a b n) {t : ℝ}
    (ht : t ∈ Icc P.startTime P.endTime) :
    piecewiseDensityCurve P u t ∈ admissibleMarketSet a b n := by
  obtain ⟨m, hm_cell⟩ := P.exists_mem_subCell hl ht
  dsimp [TimePartition.subCell] at hm_cell
  split_ifs at hm_cell with hm0
  · rw [piecewiseDensityCurve_apply_of_mem_Icc_zero P u hm0 hm_cell]; exact hu m
  · rw [piecewiseDensityCurve_apply_of_mem_Ioc P u (Nat.pos_of_ne_zero hm0) hm_cell]; exact hu m

/-! ### Piecewise Differential Game, Payoffs, Problem 5.1, and Problem 5.2 -/

/-- Differential game with piecewise constant control densities on a finite partition
`T_0 < T_1 < ... < T_l`, specified by a `TimePartition l` and a sub-game on each sub-interval
`[T_m, T_{m+1}]`. -/
structure PiecewiseDifferentialGame (a b : ℝ) (n l : ℕ) where
  /-- Time partition `T_0 < T_1 < ... < T_l`. -/
  partition : TimePartition l
  /-- Sub-interval differential game data on `[T_m, T_{m+1}]` for each `m : Fin l`. -/
  subgame : ∀ m : Fin l, DifferentialGame a b (partition.subStart m) (partition.subEnd m) n

/-- Sub-interval value function `\widehat{\widetilde{V}}_{im} ∈ H` in market `i` on
`[T_m, T_{m+1}]`. -/
@[expose]
noncomputable def piecewiseSubPayoff {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) (m : Fin l) (i : Fin n) : SpatialL2 a b :=
  marketPayoff (PG.subgame m) (PG.partition.sub_le m) (u m) i

/-- Definitional unfolding of `piecewiseSubPayoff`. -/
theorem piecewiseSubPayoff_def {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) (m : Fin l) (i : Fin n) :
    piecewiseSubPayoff PG u m i = marketPayoff (PG.subgame m) (PG.partition.sub_le m) (u m) i :=
  rfl

/-- Total weighted aggregate payoff
`\sum_{m \in L} \langle \widetilde{u}_{im}, \widetilde{V}_{im} \rangle_H`
of market `i` across the entire time horizon `[T_0, T_l]`. -/
@[expose]
noncomputable def piecewiseTotalWAP {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) (i : Fin n) : ℝ :=
  ∑ m : Fin l, ⟪u m i, piecewiseSubPayoff PG u m i⟫

/-- Definitional unfolding of `piecewiseTotalWAP`. -/
theorem piecewiseTotalWAP_def {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) (i : Fin n) :
    piecewiseTotalWAP PG u i = ∑ m : Fin l, ⟪u m i, piecewiseSubPayoff PG u m i⟫ :=
  rfl

/-- Problem 5.1: piecewise noncooperative Nash equilibrium (NNE) predicate for
piecewise constant densities `u : Fin l → MarketL2 a b n`. -/
@[expose]
def IsPiecewiseNNE {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) : Prop :=
  (∀ m : Fin l, u m ∈ admissibleMarketSet a b n) ∧
    ∀ (i : Fin n) (m : Fin l), ∀ᵐ x ∂spatialMeasure a b,
      0 < u m i x → ⟪piecewiseSubPayoff PG u m i, u m i⟫ ≤ piecewiseSubPayoff PG u m i x

/-- Definitional unfolding of `IsPiecewiseNNE`. -/
theorem isPiecewiseNNE_def {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) :
    IsPiecewiseNNE PG u =
      ((∀ m : Fin l, u m ∈ admissibleMarketSet a b n) ∧
        ∀ (i : Fin n) (m : Fin l), ∀ᵐ x ∂spatialMeasure a b,
          0 < u m i x → ⟪piecewiseSubPayoff PG u m i, u m i⟫ ≤ piecewiseSubPayoff PG u m i x) :=
  rfl

@[grind =]
theorem isPiecewiseNNE_iff {a b : ℝ} {n l : ℕ} {PG : PiecewiseDifferentialGame a b n l}
    {u : Fin l → MarketL2 a b n} :
    IsPiecewiseNNE PG u ↔
      (∀ m : Fin l, u m ∈ admissibleMarketSet a b n) ∧
        ∀ (i : Fin n) (m : Fin l), ∀ᵐ x ∂spatialMeasure a b,
          0 < u m i x → ⟪piecewiseSubPayoff PG u m i, u m i⟫ ≤ piecewiseSubPayoff PG u m i x :=
  Iff.rfl

/-- Strengthened variational inequality formulation for Problem 5.1: `u m` solves the product-space
noncooperative variational inequality `IsNNEVI` on every sub-interval `[T_m, T_{m+1}]`. -/
@[expose]
def IsPiecewiseNNEVI {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) : Prop :=
  ∀ m : Fin l, IsNNEVI (PG.subgame m) (PG.partition.sub_le m) (u m)

/-- Definitional unfolding of `IsPiecewiseNNEVI`. -/
theorem isPiecewiseNNEVI_def {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) :
    IsPiecewiseNNEVI PG u =
      ∀ m : Fin l, IsNNEVI (PG.subgame m) (PG.partition.sub_le m) (u m) :=
  rfl

@[simp, grind =]
theorem isPiecewiseNNEVI_iff {a b : ℝ} {n l : ℕ} {PG : PiecewiseDifferentialGame a b n l}
    {u : Fin l → MarketL2 a b n} :
    IsPiecewiseNNEVI PG u ↔
      ∀ m : Fin l, IsNNEVI (PG.subgame m) (PG.partition.sub_le m) (u m) :=
  Iff.rfl

/-- Equivalence between `IsPiecewiseNNE` (Problem 5.1) and sub-interval `IsNNE` on every
partition interval `[T_m, T_{m+1}]`. -/
theorem isPiecewiseNNE_iff_forall_subgame {a b : ℝ} {n l : ℕ}
    (PG : PiecewiseDifferentialGame a b n l) (u : Fin l → MarketL2 a b n) :
    IsPiecewiseNNE PG u ↔ ∀ m : Fin l, IsNNE (PG.subgame m) (PG.partition.sub_le m) (u m) := by
  rw [isPiecewiseNNE_iff]
  simp_rw [isNNE_iff, piecewiseSubPayoff_def]
  exact ⟨fun ⟨hu, h⟩ m ↦ ⟨hu m, fun i ↦ h i m⟩, fun h ↦ ⟨fun m ↦ (h m).1, fun i m ↦ (h m).2 i⟩⟩

/-- Every solution of `IsPiecewiseNNEVI` is a piecewise NNE (`IsPiecewiseNNE`). -/
theorem IsPiecewiseNNEVI.isPiecewiseNNE {a b : ℝ} {n l : ℕ}
    {PG : PiecewiseDifferentialGame a b n l} {u : Fin l → MarketL2 a b n}
    (h : IsPiecewiseNNEVI PG u) : IsPiecewiseNNE PG u :=
  (isPiecewiseNNE_iff_forall_subgame PG u).mpr fun m ↦
    ((isComponentwiseNNEVI_iff_isNNEVI (PG.subgame m) (PG.partition.sub_le m) (u m)).mpr
      (h m)).isNNE

/-- Problem 5.2: piecewise mixed Nash equilibrium (MNE) predicate requiring each
market `i` to maximize its total weighted aggregate payoff across `[T_0, T_l]` over all piecewise
constant admissible deviations `v : Fin l → SpatialL2 a b`. -/
@[expose]
def IsPiecewiseMNE {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) : Prop :=
  (∀ m : Fin l, u m ∈ admissibleMarketSet a b n) ∧
    ∀ (i : Fin n) (v : Fin l → SpatialL2 a b),
      (∀ m : Fin l, v m ∈ admissibleDensitySet a b) →
      piecewiseTotalWAP PG (fun m ↦ updateMarketStrategy (u m) i (v m)) i ≤
        piecewiseTotalWAP PG u i

/-- Definitional unfolding of `IsPiecewiseMNE`. -/
theorem isPiecewiseMNE_def {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) :
    IsPiecewiseMNE PG u =
      ((∀ m : Fin l, u m ∈ admissibleMarketSet a b n) ∧
        ∀ (i : Fin n) (v : Fin l → SpatialL2 a b),
          (∀ m : Fin l, v m ∈ admissibleDensitySet a b) →
          piecewiseTotalWAP PG (fun m ↦ updateMarketStrategy (u m) i (v m)) i ≤
            piecewiseTotalWAP PG u i) :=
  rfl

@[grind =]
theorem isPiecewiseMNE_iff {a b : ℝ} {n l : ℕ} {PG : PiecewiseDifferentialGame a b n l}
    {u : Fin l → MarketL2 a b n} :
    IsPiecewiseMNE PG u ↔
      (∀ m : Fin l, u m ∈ admissibleMarketSet a b n) ∧
        ∀ (i : Fin n) (v : Fin l → SpatialL2 a b),
          (∀ m : Fin l, v m ∈ admissibleDensitySet a b) →
          piecewiseTotalWAP PG (fun m ↦ updateMarketStrategy (u m) i (v m)) i ≤
            piecewiseTotalWAP PG u i :=
  Iff.rfl

/-- Variational inequality formulation for Problem 5.2: `u m` solves `IsMNEVI` on every
sub-interval `[T_m, T_{m+1}]`. -/
@[expose]
def IsPiecewiseMNEVI {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) : Prop :=
  ∀ m : Fin l, IsMNEVI (PG.subgame m) (PG.partition.sub_le m) (u m)

/-- Definitional unfolding of `IsPiecewiseMNEVI`. -/
theorem isPiecewiseMNEVI_def {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) :
    IsPiecewiseMNEVI PG u =
      ∀ m : Fin l, IsMNEVI (PG.subgame m) (PG.partition.sub_le m) (u m) :=
  rfl

@[simp, grind =]
theorem isPiecewiseMNEVI_iff {a b : ℝ} {n l : ℕ} {PG : PiecewiseDifferentialGame a b n l}
    {u : Fin l → MarketL2 a b n} :
    IsPiecewiseMNEVI PG u ↔
      ∀ m : Fin l, IsMNEVI (PG.subgame m) (PG.partition.sub_le m) (u m) :=
  Iff.rfl

/-- Sub-interval decomposition theorem for Problem 5.2: maximizing the total weighted aggregate
payoff over `[T_0, T_l]` is equivalent to solving the single-stage mixed Nash equilibrium problem
`IsMNE` on every sub-interval `[T_m, T_{m+1}]`. -/
theorem isPiecewiseMNE_iff_forall_subgame {a b : ℝ} {n l : ℕ}
    (PG : PiecewiseDifferentialGame a b n l) (u : Fin l → MarketL2 a b n) :
    IsPiecewiseMNE PG u ↔ ∀ m : Fin l, IsMNE (PG.subgame m) (PG.partition.sub_le m) (u m) := by
  rw [isPiecewiseMNE_iff]
  simp_rw [isMNE_iff]
  refine ⟨fun ⟨hu, hopt⟩ m ↦ ⟨hu m, fun i v_m hv_m ↦ ?_⟩,
    fun h ↦ ⟨fun m ↦ (h m).1, fun i v hv ↦ ?_⟩⟩
  · let v : Fin l → SpatialL2 a b := Function.update (fun k ↦ u k i) m v_m
    have hv_adm : ∀ k : Fin l, v k ∈ admissibleDensitySet a b := fun k ↦ by
      rcases eq_or_ne k m with rfl | hkm
      · simpa [v] using hv_m
      · simpa [v, hkm] using mem_admissibleMarketSet_iff.mp (hu k) i
    have hsum := hopt i v hv_adm
    rw [piecewiseTotalWAP_def, piecewiseTotalWAP_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      ← Finset.add_sum_erase _ (fun k ↦ ⟪u k i, piecewiseSubPayoff PG u k i⟫)
        (Finset.mem_univ m)] at hsum
    have herase :
        ∑ k ∈ Finset.univ.erase m,
          ⟪updateMarketStrategy (u k) i (v k) i,
            piecewiseSubPayoff PG (fun r ↦ updateMarketStrategy (u r) i (v r)) k i⟫ =
        ∑ k ∈ Finset.univ.erase m, ⟪u k i, piecewiseSubPayoff PG u k i⟫ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hvk : v k = u k i :=
        Function.update_of_ne (Finset.ne_of_mem_erase hk) v_m (fun r ↦ u r i)
      simp [hvk, piecewiseSubPayoff_def]
    have hm_term :
        ⟪updateMarketStrategy (u m) i (v m) i,
          piecewiseSubPayoff PG (fun r ↦ updateMarketStrategy (u r) i (v r)) m i⟫ =
        ⟪v_m, playerPayoffMap (PG.subgame m) (PG.partition.sub_le m) (u m) i v_m⟫ := by
      have hvm : v m = v_m := Function.update_self m v_m (fun r ↦ u r i)
      simp [hvm, piecewiseSubPayoff_def, playerPayoffMap_def]
    rw [herase, hm_term, piecewiseSubPayoff_def] at hsum
    linarith
  · rw [piecewiseTotalWAP_def, piecewiseTotalWAP_def]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    simpa [piecewiseSubPayoff_def, playerPayoffMap_def] using (h m).2 i (v m) (hv m)

/-! ### Single-Stage MNE Variational Equivalence and Perturbation Stability -/

private lemma nonpos_of_linear_quad_nonpos {c₁ c₂ : ℝ}
    (h : ∀ k : ℕ, (1 / ((k : ℝ) + 2)) * c₁ + (2 : ℝ)⁻¹ * (1 / ((k : ℝ) + 2)) ^ 2 * c₂ ≤ 0) :
    c₁ ≤ 0 := by
  let seq : ℕ → ℝ := fun k ↦ c₁ + (2 : ℝ)⁻¹ * (1 / ((k : ℝ) + 2)) * c₂
  have hseq_nonpos : ∀ k : ℕ, seq k ≤ 0 := by
    intro k
    let t : ℝ := 1 / ((k : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have hmul : t * seq k ≤ 0 := by
      have hk := h k
      have hid : t * seq k = t * c₁ + (2 : ℝ)⁻¹ * t ^ 2 * c₂ := by
        dsimp only [seq, t]
        ring
      rw [hid]
      exact hk
    exact nonpos_of_mul_nonpos_right hmul ht_pos
  have hlim : Tendsto seq atTop (𝓝 c₁) := by
    have ht_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h1.congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    have hmul_lim : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ * (1 / ((k : ℝ) + 2)) * c₂) atTop (𝓝 0) := by
      have h0 : (2 : ℝ)⁻¹ * (0 * c₂) = 0 := by ring
      have hmul' : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ * ((1 / ((k : ℝ) + 2)) * c₂)) atTop (𝓝 0) := by
        rw [← h0]
        exact (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul (ht_lim.mul_const c₂)
      simpa only [mul_assoc] using hmul'
    change Tendsto (fun k : ℕ ↦ c₁ + (2 : ℝ)⁻¹ * (1 / ((k : ℝ) + 2)) * c₂) atTop (𝓝 c₁)
    conv_rhs => rw [← add_zero c₁]
    exact (tendsto_const_nhds (x := c₁)).add hmul_lim
  exact le_of_tendsto hlim (Eventually.of_forall hseq_nonpos)

private lemma isMNE_to_isMNEVI {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {hsT : s ≤ T} {u : MarketL2 a b n}
    (hu : IsMNE G hsT u) : IsMNEVI G hsT u := by
  rw [isMNE_iff] at hu
  rw [isMNEVI_iff]
  refine ⟨hu.1, fun Z hZ ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [PiLp.add_apply, PiLp.sub_apply]
  refine nonpos_of_linear_quad_nonpos
    (c₁ := ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, Z i - u i⟫)
    (c₂ := ⟪mneGameOperator G hsT (WithLp.toLp 2 (Pi.single i (Z i - u i))) i, Z i - u i⟫)
    fun k ↦ ?_
  let t : ℝ := 1 / ((k : ℝ) + 2)
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hwi_mem : (1 - t) • u i + t • Z i ∈ admissibleDensitySet a b :=
    convex_admissibleDensitySet a b
      (mem_admissibleMarketSet_iff.mp hu.1 i) (mem_admissibleMarketSet_iff.mp hZ i)
      (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
  have hwi_sub : ((1 - t) • u i + t • Z i) - u i = t • (Z i - u i) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hsingle : (WithLp.toLp 2 (Pi.single i (((1 - t) • u i + t • Z i) - u i)) : MarketL2 a b n) =
      t • (WithLp.toLp 2 (Pi.single i (Z i - u i)) : MarketL2 a b n) := by
    refine PiLp.ext fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · change (Pi.single j (((1 - t) • u j + t • Z j) - u j) : Fin n → SpatialL2 a b) j =
        t • (Pi.single j (Z j - u j) : Fin n → SpatialL2 a b) j
      rw [Pi.single_eq_same, Pi.single_eq_same, hwi_sub]
    · change (Pi.single i (((1 - t) • u i + t • Z i) - u i) : Fin n → SpatialL2 a b) j =
        t • (Pi.single i (Z i - u i) : Fin n → SpatialL2 a b) j
      rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, smul_zero]
  have hopt := hu.2 i ((1 - t) • u i + t • Z i) hwi_mem
  have hexp := inner_playerPayoffMap_sub_eq G hsT u i ((1 - t) • u i + t • Z i)
  rw [hsingle, hwi_sub, map_smul, PiLp.smul_apply, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right] at hexp
  have hring :
      t * ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, Z i - u i⟫ +
        (2 : ℝ)⁻¹ *
          (t * (t * ⟪mneGameOperator G hsT (WithLp.toLp 2 (Pi.single i (Z i - u i))) i,
            Z i - u i⟫)) =
      t * ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, Z i - u i⟫ +
        (2 : ℝ)⁻¹ * t ^ 2 *
          ⟪mneGameOperator G hsT (WithLp.toLp 2 (Pi.single i (Z i - u i))) i, Z i - u i⟫ := by
    ring
  linarith

private lemma isMNEVI_to_isMNE_of_isNegativeDefiniteOperator {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {hsT : s ≤ T} {ε' : ℝ} (hε' : 0 ≤ ε')
    (hP : IsNegativeDefiniteOperator ε' (mneGameOperator G hsT)) {u : MarketL2 a b n}
    (hvi : IsMNEVI G hsT u) : IsMNE G hsT u := by
  rw [isMNEVI_iff] at hvi
  rw [isMNE_iff]
  refine ⟨hvi.1, fun i v_i hv ↦ ?_⟩
  let Z : MarketL2 a b n := updateMarketStrategy u i v_i
  have hvi_Z := hvi.2 Z (updateMarketStrategy_mem_admissibleMarketSet hvi.1 i hv)
  rw [PiLp.inner_apply, Finset.sum_eq_single i] at hvi_Z
  · have hZi : (Z - u) i = v_i - u i := by simp [Z]
    rw [PiLp.add_apply, hZi] at hvi_Z
    let d : MarketL2 a b n := WithLp.toLp 2 (Pi.single i (v_i - u i))
    have hquad_eq : ⟪mneGameOperator G hsT d i, v_i - u i⟫ = ⟪mneGameOperator G hsT d, d⟫ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [d]
      · intro j _ hji
        have hdj : d j = 0 := by simp [d, hji]
        rw [hdj, inner_zero_right]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hnegdef : ⟪mneGameOperator G hsT d, d⟫ ≤ 0 := by
      have hnd := isNegativeDefiniteOperator_iff.mp hP d
      have hnonpos : -ε' * ‖d‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε') (sq_nonneg _)
      linarith
    have hexp := inner_playerPayoffMap_sub_eq G hsT u i v_i
    change ⟪v_i, playerPayoffMap G hsT u i v_i⟫ - ⟪u i, marketPayoff G hsT u i⟫ =
      ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, v_i - u i⟫ +
        (2 : ℝ)⁻¹ * ⟪mneGameOperator G hsT d i, v_i - u i⟫ at hexp
    rw [hquad_eq] at hexp
    linarith
  · intro j _ hji
    have hZj : (Z - u) j = 0 := by simp [Z, hji]
    rw [hZj, inner_zero_right]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem isMNE_iff_isMNEVI_of_isNegativeDefiniteOperator {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {hsT : s ≤ T} {ε' : ℝ} (hε' : 0 ≤ ε')
    (hP : IsNegativeDefiniteOperator ε' (mneGameOperator G hsT)) (u : MarketL2 a b n) :
    IsMNE G hsT u ↔ IsMNEVI G hsT u :=
  ⟨isMNE_to_isMNEVI, isMNEVI_to_isMNE_of_isNegativeDefiniteOperator hε' hP⟩

private theorem existsUnique_isMNEVI {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε' : ℝ} (hε' : 0 < ε')
    (hP : IsNegativeDefiniteOperator ε' (mneGameOperator G hsT)) :
    ∃! u : MarketL2 a b n, IsMNEVI G hsT u := by
  simp_rw [isMNEVI_iff_isVariationalInequalitySol]
  have hcoer := (isNegativeDefiniteOperator_iff_isCoerciveOperator_neg ε' _).mp hP
  have heq : (fun z : MarketL2 a b n ↦ -(mneGameOperator G hsT z + gamePayoffConst G hsT)) =
      fun z ↦ (-mneGameOperator G hsT) z + (-gamePayoffConst G hsT) := by
    ext z
    rw [neg_apply, neg_add', sub_eq_add_neg]
  simp_rw [heq]
  exact existsUnique_isVariationalInequalitySol_affine hab n hε' hcoer (-gamePayoffConst G hsT)

private def IsMNEStable {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
    (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
    TendstoPerturbedGame G G_seq ε₁ ε₂ →
      (∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
      Tendsto (fun k ↦ ‖u - v_seq k‖) atTop (𝓝 0)

private theorem isMNEStable_of_isNegativeDefiniteOperator {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε' : ℝ} (hε' : 0 < ε') (hP : IsNegativeDefiniteOperator ε' (mneGameOperator G hsT))
    {u : MarketL2 a b n} (hu : IsMNEVI G hsT u) :
    IsMNEStable G hsT u := by
  intro G_seq ε₁ ε₂ v_seq hG hv
  rw [isMNEVI_iff_isVariationalInequalitySol] at hu
  simp_rw [isPerturbedMNEVI_iff_isVariationalInequalitySol] at hv
  have hcoer := (isNegativeDefiniteOperator_iff_isCoerciveOperator_neg ε' _).mp hP
  have hP_lim :
      Tendsto (fun k ↦ ‖(-mneGameOperator G hsT) - (-mneGameOperator (G_seq k) hsT)‖)
        atTop (𝓝 0) := by
    simpa only [← neg_sub', norm_neg] using
      tendsto_mneGameOperator_of_tendstoPerturbedGame hsT hG
  have hQ_lim :
      Tendsto (fun k ↦ ‖(-gamePayoffConst G hsT) - (-gamePayoffConst (G_seq k) hsT)‖)
        atTop (𝓝 0) := by
    simpa only [← neg_sub', norm_neg] using
      tendsto_gamePayoffConst_of_tendstoPerturbedGame hsT hG
  have hu' :
      GameTheory.IsVariationalInequalitySol (admissibleMarketSet a b n)
        (fun z ↦ (-mneGameOperator G hsT) z + (-gamePayoffConst G hsT)) u := by
    convert hu using 2 with z
    rw [neg_apply, neg_add', sub_eq_add_neg]
  have hv' : ∀ᶠ k in atTop,
      GameTheory.IsVariationalInequalitySol (perturbedMarketSet a b (ε₁ k) (ε₂ k))
        (fun z ↦ (-mneGameOperator (G_seq k) hsT) z + (-gamePayoffConst (G_seq k) hsT))
        (v_seq k) := by
    filter_upwards [hv] with k hvk
    convert hvk using 2 with z
    rw [neg_apply, neg_add', sub_eq_add_neg]
  exact tendsto_perturbedAffineVI hab hε' hcoer (-gamePayoffConst G hsT)
    (fun k ↦ -gamePayoffConst (G_seq k) hsT) hP_lim hQ_lim hG.tendsto_eps1 hG.tendsto_eps2 hu' hv'

/-! ### Section 5 Existence, Uniqueness, and Stability Theorems -/

/-- Unique existence of a piecewise noncooperative variational equilibrium (`IsPiecewiseNNEVI PG`)
when `a < b` and `nneGameOperator (PG.subgame m) _` is `ε m`-coercive (`0 < ε m`) on every
partition interval `[T_m, T_{m+1}]`. -/
theorem existsUnique_isPiecewiseNNEVI {a b : ℝ} (hab : a < b) {n l : ℕ}
    (PG : PiecewiseDifferentialGame a b n l) {ε : Fin l → ℝ}
    (hP : ∀ m : Fin l,
      0 < ε m ∧ IsCoerciveOperator (ε m) (nneGameOperator (PG.subgame m) (PG.partition.sub_le m))) :
    ∃! u : Fin l → MarketL2 a b n, IsPiecewiseNNEVI PG u := by
  have hex : ∀ m : Fin l,
      ∃! u_m : MarketL2 a b n, IsNNEVI (PG.subgame m) (PG.partition.sub_le m) u_m := fun m ↦
    existsUnique_isNNEVI hab (PG.subgame m) (PG.partition.sub_le m) (hP m).1 (hP m).2
  refine ⟨fun m ↦ Classical.choose (hex m), fun m ↦ (Classical.choose_spec (hex m)).1,
    fun y hy ↦ funext fun m ↦ (Classical.choose_spec (hex m)).2 (y m) (hy m)⟩

/-- Unique existence of a strengthened global a.e. piecewise NNE (`∀ m, IsStrongNNE ...`) when
`a < b` and `nneGameOperator (PG.subgame m) _` is coercive on every partition interval. -/
theorem existsUnique_isPiecewiseStrongNNE {a b : ℝ} (hab : a < b) {n l : ℕ}
    (PG : PiecewiseDifferentialGame a b n l) {ε : Fin l → ℝ}
    (hP : ∀ m : Fin l,
      0 < ε m ∧ IsCoerciveOperator (ε m) (nneGameOperator (PG.subgame m) (PG.partition.sub_le m))) :
    ∃! u : Fin l → MarketL2 a b n,
      ∀ m : Fin l, IsStrongNNE (PG.subgame m) (PG.partition.sub_le m) (u m) := by
  simp_rw [← isComponentwiseNNEVI_iff_isStrongNNE, isComponentwiseNNEVI_iff_isNNEVI]
  exact existsUnique_isPiecewiseNNEVI hab PG hP

/-- Unique existence of a piecewise mixed variational equilibrium (`IsPiecewiseMNEVI PG`) when
`a < b` and `mneGameOperator (PG.subgame m) _` is `ε' m`-negative-definite (`0 < ε' m`) on every
partition interval `[T_m, T_{m+1}]`. -/
theorem existsUnique_isPiecewiseMNEVI {a b : ℝ} (hab : a < b) {n l : ℕ}
    (PG : PiecewiseDifferentialGame a b n l) {ε' : Fin l → ℝ}
    (hP : ∀ m : Fin l,
      0 < ε' m ∧
        IsNegativeDefiniteOperator (ε' m)
          (mneGameOperator (PG.subgame m) (PG.partition.sub_le m))) :
    ∃! u : Fin l → MarketL2 a b n, IsPiecewiseMNEVI PG u := by
  have hex : ∀ m : Fin l,
      ∃! u_m : MarketL2 a b n, IsMNEVI (PG.subgame m) (PG.partition.sub_le m) u_m := fun m ↦
    existsUnique_isMNEVI hab (PG.subgame m) (PG.partition.sub_le m) (hP m).1 (hP m).2
  refine ⟨fun m ↦ Classical.choose (hex m), fun m ↦ (Classical.choose_spec (hex m)).1,
    fun y hy ↦ funext fun m ↦ (Classical.choose_spec (hex m)).2 (y m) (hy m)⟩

/-- Unique existence of a piecewise mixed Nash equilibrium (`IsPiecewiseMNE PG`, Problem 5.2) when
`a < b` and `mneGameOperator (PG.subgame m) _` is `ε' m`-negative-definite (`0 < ε' m`) on every
partition interval `[T_m, T_{m+1}]`. -/
theorem existsUnique_isPiecewiseMNE {a b : ℝ} (hab : a < b) {n l : ℕ}
    (PG : PiecewiseDifferentialGame a b n l) {ε' : Fin l → ℝ}
    (hP : ∀ m : Fin l,
      0 < ε' m ∧
        IsNegativeDefiniteOperator (ε' m)
          (mneGameOperator (PG.subgame m) (PG.partition.sub_le m))) :
    ∃! u : Fin l → MarketL2 a b n, IsPiecewiseMNE PG u := by
  simp_rw [isPiecewiseMNE_iff_forall_subgame,
    fun m ↦ isMNE_iff_isMNEVI_of_isNegativeDefiniteOperator (hP m).1.le (hP m).2]
  exact existsUnique_isPiecewiseMNEVI hab PG hP

/-- Sub-interval stability predicate for a piecewise noncooperative variational equilibrium `u`:
on every partition interval `[T_m, T_{m+1}]`, `lim_{k → ∞} ‖u m - v_seq k m‖_{H^n} = 0` under
`TendstoPerturbedGame` perturbations. -/
@[expose]
def IsPiecewiseNNEStable {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) : Prop :=
  ∀ (PG_seq : ℕ → ∀ m : Fin l,
      DifferentialGame a b (PG.partition.subStart m) (PG.partition.subEnd m) n)
    (ε₁ : ℕ → Fin l → ℝ) (ε₂ : ℕ → Fin l → EuclideanSpace ℝ (Fin n))
    (v_seq : ℕ → Fin l → MarketL2 a b n),
    (∀ m : Fin l,
      TendstoPerturbedGame (PG.subgame m) (fun k ↦ PG_seq k m)
        (fun k ↦ ε₁ k m) (fun k ↦ ε₂ k m)) →
      (∀ m : Fin l, ∀ᶠ k in atTop,
        IsPerturbedNNEVI (PG_seq k m) (PG.partition.sub_le m) (ε₁ k m) (ε₂ k m) (v_seq k m)) →
      ∀ m : Fin l, Tendsto (fun k ↦ ‖u m - v_seq k m‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsPiecewiseNNEStable`. -/
theorem isPiecewiseNNEStable_def {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) :
    IsPiecewiseNNEStable PG u =
      ∀ (PG_seq : ℕ → ∀ m : Fin l,
          DifferentialGame a b (PG.partition.subStart m) (PG.partition.subEnd m) n)
        (ε₁ : ℕ → Fin l → ℝ) (ε₂ : ℕ → Fin l → EuclideanSpace ℝ (Fin n))
        (v_seq : ℕ → Fin l → MarketL2 a b n),
        (∀ m : Fin l,
          TendstoPerturbedGame (PG.subgame m) (fun k ↦ PG_seq k m)
            (fun k ↦ ε₁ k m) (fun k ↦ ε₂ k m)) →
          (∀ m : Fin l, ∀ᶠ k in atTop,
            IsPerturbedNNEVI (PG_seq k m) (PG.partition.sub_le m) (ε₁ k m) (ε₂ k m) (v_seq k m)) →
          ∀ m : Fin l, Tendsto (fun k ↦ ‖u m - v_seq k m‖) atTop (𝓝 0) :=
  rfl

/-- Sub-interval stability of piecewise noncooperative variational equilibria under coercivity of
`nneGameOperator (PG.subgame m) _` on every partition interval `[T_m, T_{m+1}]`. -/
theorem isPiecewiseNNEStable_of_forall_isCoerciveOperator {a b : ℝ} (hab : a < b) {n l : ℕ}
    (PG : PiecewiseDifferentialGame a b n l) {ε : Fin l → ℝ}
    (hP : ∀ m : Fin l,
      0 < ε m ∧ IsCoerciveOperator (ε m) (nneGameOperator (PG.subgame m) (PG.partition.sub_le m)))
    {u : Fin l → MarketL2 a b n} (hu : IsPiecewiseNNEVI PG u) :
    IsPiecewiseNNEStable PG u :=
  fun _ _ _ _ hG hv m ↦
    isNNEStable_of_isCoerciveOperator hab (PG.partition.sub_le m) (hP m).1 (hP m).2 (hu m)
      _ _ _ _ (hG m) (hv m)

/-- Sub-interval stability predicate for a piecewise mixed variational equilibrium `u`:
on every partition interval `[T_m, T_{m+1}]`, `lim_{k → ∞} ‖u m - v_seq k m‖_{H^n} = 0` under
`TendstoPerturbedGame` perturbations. -/
@[expose]
def IsPiecewiseMNEStable {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) : Prop :=
  ∀ (PG_seq : ℕ → ∀ m : Fin l,
      DifferentialGame a b (PG.partition.subStart m) (PG.partition.subEnd m) n)
    (ε₁ : ℕ → Fin l → ℝ) (ε₂ : ℕ → Fin l → EuclideanSpace ℝ (Fin n))
    (v_seq : ℕ → Fin l → MarketL2 a b n),
    (∀ m : Fin l,
      TendstoPerturbedGame (PG.subgame m) (fun k ↦ PG_seq k m)
        (fun k ↦ ε₁ k m) (fun k ↦ ε₂ k m)) →
      (∀ m : Fin l, ∀ᶠ k in atTop,
        IsPerturbedMNEVI (PG_seq k m) (PG.partition.sub_le m) (ε₁ k m) (ε₂ k m) (v_seq k m)) →
      ∀ m : Fin l, Tendsto (fun k ↦ ‖u m - v_seq k m‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsPiecewiseMNEStable`. -/
theorem isPiecewiseMNEStable_def {a b : ℝ} {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l)
    (u : Fin l → MarketL2 a b n) :
    IsPiecewiseMNEStable PG u =
      ∀ (PG_seq : ℕ → ∀ m : Fin l,
          DifferentialGame a b (PG.partition.subStart m) (PG.partition.subEnd m) n)
        (ε₁ : ℕ → Fin l → ℝ) (ε₂ : ℕ → Fin l → EuclideanSpace ℝ (Fin n))
        (v_seq : ℕ → Fin l → MarketL2 a b n),
        (∀ m : Fin l,
          TendstoPerturbedGame (PG.subgame m) (fun k ↦ PG_seq k m)
            (fun k ↦ ε₁ k m) (fun k ↦ ε₂ k m)) →
          (∀ m : Fin l, ∀ᶠ k in atTop,
            IsPerturbedMNEVI (PG_seq k m) (PG.partition.sub_le m) (ε₁ k m) (ε₂ k m) (v_seq k m)) →
          ∀ m : Fin l, Tendsto (fun k ↦ ‖u m - v_seq k m‖) atTop (𝓝 0) :=
  rfl

/-- Sub-interval stability of piecewise mixed variational equilibria under negative definiteness
of `mneGameOperator (PG.subgame m) _` on every partition interval `[T_m, T_{m+1}]`. -/
theorem isPiecewiseMNEStable_of_forall_isNegativeDefiniteOperator {a b : ℝ} (hab : a < b)
    {n l : ℕ} (PG : PiecewiseDifferentialGame a b n l) {ε' : Fin l → ℝ}
    (hP : ∀ m : Fin l,
      0 < ε' m ∧
        IsNegativeDefiniteOperator (ε' m)
          (mneGameOperator (PG.subgame m) (PG.partition.sub_le m)))
    {u : Fin l → MarketL2 a b n} (hu : IsPiecewiseMNEVI PG u) :
    IsPiecewiseMNEStable PG u :=
  fun _ _ _ _ hG hv m ↦
    isMNEStable_of_isNegativeDefiniteOperator hab (PG.partition.sub_le m) (hP m).1 (hP m).2
      (hu m) _ _ _ _ (hG m) (hv m)

end Papers.arxiv_2508_07623
