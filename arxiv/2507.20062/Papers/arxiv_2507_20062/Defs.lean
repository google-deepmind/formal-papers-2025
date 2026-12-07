module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polymath Jr. 2020 Collaboration (Hadi Hammoud,
   Andrew D Harsh, Antonio Marino, Assaf Marzan, Daniil Nikolievich Shaposhnikov, Kealan Vasquez,
   Hui Xiao, Yunus Zeytuncu), "Type R $\lambda$-Permutation Approach to Velleman's Open Problem",
   arXiv:2507.20062, https://arxiv.org/abs/2507.20062v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecificLimits.RiemannRearrangement
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Type R $\lambda$-Permutations and Conditionally Divergent Series: Core Definitions

This module formalizes the foundational definitions, block-counting combinatorics, same-sign block
decompositions, and basic convergence/divergence properties for real series rearranged by
permutations of `ℕ`, under standard Lean axioms.

Sequential convergence of a real series $\sum_{n=0}^{\infty} a_n$ is modeled directly via finite
partial sums over `Finset.range` (and `Finset.Iic`), capturing conditional convergence and
conditional divergence without conflating them with unconditional summability.

## Main declarations

* `Papers.arxiv_2507_20062.partialSum`, `Papers.arxiv_2507_20062.partialSumIic`: finite partial
  sums of a sequence `a : ℕ → ℝ` over `Finset.range n` and `Finset.Iic n`.
* `Papers.arxiv_2507_20062.SeriesTendsto`, `Papers.arxiv_2507_20062.SeriesConverges`,
  `Papers.arxiv_2507_20062.SeriesDiverges`,
  `Papers.arxiv_2507_20062.seriesConverges_iff_isSeriesConvergent`: sequential convergence and
  divergence of real series, bridged to `Filter.IsSeriesConvergent`, with uniqueness, term-decay,
  algebraic operations, and the Cauchy tail criterion.
* `Papers.arxiv_2507_20062.IsConvergencePreserving`, `Papers.arxiv_2507_20062.FixesSeriesTo`,
  `Papers.arxiv_2507_20062.FixesSeries`, `Papers.arxiv_2507_20062.IsConditionallyDivergent`,
  `Papers.arxiv_2507_20062.IsLambdaPerm`: permuted series, conditionally divergent series, and
  $\lambda$-permutations, together with term decay to zero, unboundedness of positive and negative
  subsums, and finiteness of each same-sign block (`IsConditionallyDivergent.tendsto_zero`,
  `IsConditionallyDivergent.forall_exists_pos_sum_gt`,
  `IsConditionallyDivergent.forall_exists_neg_sum_lt`,
  `IsConditionallyDivergent.hasAlternatingBlocks`,
  `IsConditionallyDivergent.posBlockSet_finite`,
  `IsConditionallyDivergent.negBlockSet_finite`).
* `Papers.arxiv_2507_20062.finsetBlockCount`, `Papers.arxiv_2507_20062.permPrefix`,
  `Papers.arxiv_2507_20062.permutedSumUpTo`, `Papers.arxiv_2507_20062.blockNumberSeq`,
  `Papers.arxiv_2507_20062.IsBoundedBlockNumber`,
  `Papers.arxiv_2507_20062.HasBoundedBlockNumber`: connected integer block counts of finite sets
  of natural numbers, permutation prefix images, block number sequences (including the four-step
  illustrative example `blockNumberSeq_four_step_example`), and bounded block numbers.
* `Papers.arxiv_2507_20062.posIndices`, `Papers.arxiv_2507_20062.negIndices`,
  `Papers.arxiv_2507_20062.blockIndexOf`, `Papers.arxiv_2507_20062.posBlockSet`,
  `Papers.arxiv_2507_20062.negBlockSet`, `Papers.arxiv_2507_20062.posBlockSum`,
  `Papers.arxiv_2507_20062.negBlockSum`, `Papers.arxiv_2507_20062.posBlockRangeSum`,
  `Papers.arxiv_2507_20062.negBlockRangeSum`: positive and nonpositive index sets, 0-indexed
  same-sign block partitions, and sums over individual or consecutive ranges of same-sign blocks.
* `Papers.arxiv_2507_20062.IsTypeRPerm`, `Papers.arxiv_2507_20062.IsTypeRLambdaPerm`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet`, `Papers.arxiv_2507_20062.HasPosSubstantialProp`,
  `Papers.arxiv_2507_20062.HasNegSubstantialProp`: Type R permutations, Type R
  $\lambda$-permutations, the achievable limit set $Z_R$, and the positive and negative substantial
  properties $ST_P$ and $ST_N$.

## Source correspondence

* `TypeRLambda_draft.tex`, Section 1 (Introduction), Subsection 1.1
  (Bounded block number), and Subsection 1.2 (Conditionally divergent series).
* `TypeRLambda_draft.tex`, Section 2 (Definition and Notation):
  Definitions 2.1, 2.2, 2.3, 2.5, and 2.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20062

/-! ### Partial Sums, Permuted Series, and Sequential Convergence -/

/-- The finite partial sum $\sum_{k=0}^{n-1} a_k$ of the first `n` terms of `a : ℕ → ℝ`. -/
def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k

/-- Unfolding identity for `partialSum`. -/
theorem partialSum_def (a : ℕ → ℝ) (n : ℕ) :
    partialSum a n = ∑ k ∈ Finset.range n, a k := by rfl

@[simp]
theorem partialSum_zero (a : ℕ → ℝ) : partialSum a 0 = 0 := by simp [partialSum]

@[simp]
theorem partialSum_succ (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a n :=
  Finset.sum_range_succ a n

theorem partialSum_add_le {a : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    partialSum a m + ∑ k ∈ Finset.Ico m n, a k = partialSum a n := by
  rw [partialSum, partialSum, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 m n),
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) h]

theorem partialSum_sub_partialSum {a : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    partialSum a n - partialSum a m = ∑ k ∈ Finset.Ico m n, a k := by
  linarith [partialSum_add_le (a := a) h]

theorem partialSum_congr {a b : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, a k = b k) :
    partialSum a n = partialSum b n :=
  Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_range.mp hk)

/-- The inclusive finite partial sum $\sum_{k=0}^{n} a_k$ over `Finset.Iic n`. -/
def partialSumIic (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Iic n, a k

/-- Unfolding identity for `partialSumIic`. -/
theorem partialSumIic_def (a : ℕ → ℝ) (n : ℕ) :
    partialSumIic a n = ∑ k ∈ Finset.Iic n, a k := by rfl

@[simp]
theorem partialSumIic_eq_partialSum_succ (a : ℕ → ℝ) (n : ℕ) :
    partialSumIic a n = partialSum a (n + 1) := by
  rw [partialSumIic, partialSum, Nat.range_succ_eq_Iic]

/-- Sequential convergence of the series $\sum_{n=0}^{\infty} a_n$ to `L : ℝ`, defined via the
partial sums `partialSum a`. -/
def SeriesTendsto (a : ℕ → ℝ) (L : ℝ) : Prop :=
  Filter.Tendsto (partialSum a) Filter.atTop (nhds L)

/-- Unfolding identity for `SeriesTendsto`. -/
theorem seriesTendsto_def (a : ℕ → ℝ) (L : ℝ) :
    SeriesTendsto a L ↔ Filter.Tendsto (partialSum a) Filter.atTop (nhds L) := by rfl

theorem seriesTendsto_iff_tendsto_partialSumIic {a : ℕ → ℝ} {L : ℝ} :
    SeriesTendsto a L ↔ Filter.Tendsto (partialSumIic a) Filter.atTop (nhds L) := by
  simp only [SeriesTendsto, funext (partialSumIic_eq_partialSum_succ a)]
  exact (Filter.tendsto_add_atTop_iff_nat 1).symm

theorem SeriesTendsto.unique {a : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : SeriesTendsto a L₁) (h₂ : SeriesTendsto a L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

theorem SeriesTendsto.tendsto_zero {a : ℕ → ℝ} {L : ℝ} (h : SeriesTendsto a L) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hsub := ((Filter.tendsto_add_atTop_iff_nat 1).mpr h).sub h
  simpa [partialSum_succ] using hsub

theorem SeriesTendsto.add {a b : ℕ → ℝ} {L₁ L₂ : ℝ}
    (ha : SeriesTendsto a L₁) (hb : SeriesTendsto b L₂) :
    SeriesTendsto (fun n ↦ a n + b n) (L₁ + L₂) := by
  have hsum : partialSum (fun k ↦ a k + b k) = fun n ↦ partialSum a n + partialSum b n := by
    ext n; simp [partialSum, Finset.sum_add_distrib]
  rw [SeriesTendsto, hsum]
  exact Filter.Tendsto.add ha hb

theorem SeriesTendsto.neg {a : ℕ → ℝ} {L : ℝ} (ha : SeriesTendsto a L) :
    SeriesTendsto (fun n ↦ -a n) (-L) := by
  have hsum : partialSum (fun k ↦ -a k) = fun n ↦ -partialSum a n := by
    ext n; simp [partialSum]
  rw [SeriesTendsto, hsum]
  exact Filter.Tendsto.neg ha

theorem SeriesTendsto.sub {a b : ℕ → ℝ} {L₁ L₂ : ℝ}
    (ha : SeriesTendsto a L₁) (hb : SeriesTendsto b L₂) :
    SeriesTendsto (fun n ↦ a n - b n) (L₁ - L₂) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

theorem SeriesTendsto.cauchySeq {a : ℕ → ℝ} {L : ℝ} (h : SeriesTendsto a L) :
    CauchySeq (partialSum a) :=
  Filter.Tendsto.cauchySeq h

theorem SeriesTendsto.cauchy_tail {a : ℕ → ℝ} {L : ℝ} (h : SeriesTendsto a L) :
    ∀ ε > 0, ∃ N : ℕ, ∀ u v : ℕ, N ≤ u → u ≤ v → |∑ k ∈ Finset.Icc u v, a k| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq ε hε
  refine ⟨N, fun u v hu huv ↦ ?_⟩
  have hdist := hN (v + 1) (by omega) u hu
  have hIco : Finset.Ico u (v + 1) = Finset.Icc u v := Finset.Ico_succ_right_eq_Icc u v
  rwa [Real.dist_eq, partialSum_sub_partialSum (by omega : u ≤ v + 1), hIco] at hdist

/-- Sequential convergence of the series $\sum_{n=0}^{\infty} a_n$ to some real limit. -/
def SeriesConverges (a : ℕ → ℝ) : Prop := ∃ L : ℝ, SeriesTendsto a L

/-- Unfolding identity for `SeriesConverges`. -/
theorem seriesConverges_def (a : ℕ → ℝ) :
    SeriesConverges a ↔ ∃ L : ℝ, SeriesTendsto a L := by rfl

theorem SeriesTendsto.seriesConverges {a : ℕ → ℝ} {L : ℝ} (h : SeriesTendsto a L) :
    SeriesConverges a := ⟨L, h⟩

theorem SeriesConverges.tendsto_zero {a : ℕ → ℝ} (h : SeriesConverges a) :
    Filter.Tendsto a Filter.atTop (nhds 0) :=
  let ⟨_, hL⟩ := h; hL.tendsto_zero

theorem seriesConverges_iff_cauchy {a : ℕ → ℝ} :
    SeriesConverges a ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ u v : ℕ, N ≤ u → u ≤ v → |∑ k ∈ Finset.Icc u v, a k| < ε := by
  refine ⟨fun ⟨_, hL⟩ ↦ hL.cauchy_tail, fun hcauchy ↦ cauchySeq_tendsto_of_complete ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy ε hε
  have haux : ∀ x y : ℕ, N ≤ x → x ≤ y → dist (partialSum a x) (partialSum a y) < ε := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simpa using hε
    · obtain ⟨v, rfl⟩ : ∃ v, y = v + 1 := ⟨y - 1, by omega⟩
      have hIco : Finset.Ico x (v + 1) = Finset.Icc x v := Finset.Ico_succ_right_eq_Icc x v
      rw [dist_comm, Real.dist_eq, partialSum_sub_partialSum hxy, hIco]
      exact hN x v hx (by omega)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact haux m n hm hmn
  · rw [dist_comm]; exact haux n m hn hnm

/-- Divergence of the series $\sum_{n=0}^{\infty} a_n$ (non-convergence of partial sums in `ℝ`). -/
def SeriesDiverges (a : ℕ → ℝ) : Prop := ¬ SeriesConverges a

/-- Unfolding identity for `SeriesDiverges`. -/
theorem seriesDiverges_def (a : ℕ → ℝ) : SeriesDiverges a ↔ ¬ SeriesConverges a := by rfl

theorem seriesDiverges_iff {a : ℕ → ℝ} : SeriesDiverges a ↔ ¬ SeriesConverges a := by rfl

@[simp]
theorem not_seriesConverges_iff {a : ℕ → ℝ} : ¬ SeriesConverges a ↔ SeriesDiverges a := by rfl

/-- Equivalence between `SeriesConverges` and `Filter.IsSeriesConvergent` from
`PaperLib.Analysis.SpecificLimits.RiemannRearrangement`. -/
theorem seriesConverges_iff_isSeriesConvergent {a : ℕ → ℝ} :
    SeriesConverges a ↔ Filter.IsSeriesConvergent a :=
  (Filter.isSeriesConvergent_iff).symm

/-- Equivalence between `SeriesDiverges` and `¬ Filter.IsSeriesConvergent`. -/
theorem seriesDiverges_iff_not_isSeriesConvergent {a : ℕ → ℝ} :
    SeriesDiverges a ↔ ¬ Filter.IsSeriesConvergent a :=
  not_congr seriesConverges_iff_isSeriesConvergent

/-- A permutation `σ` of `ℕ` is convergence-preserving if rearranging every convergent real series
by `σ` produces a convergent series. -/
def IsConvergencePreserving (σ : Equiv.Perm ℕ) : Prop :=
  ∀ a : ℕ → ℝ, SeriesConverges a → SeriesConverges (a ∘ σ)

/-- Unfolding identity for `IsConvergencePreserving`. -/
theorem isConvergencePreserving_def (σ : Equiv.Perm ℕ) :
    IsConvergencePreserving σ ↔ ∀ a : ℕ → ℝ, SeriesConverges a → SeriesConverges (a ∘ σ) := by rfl

/-- A permutation `σ` fixes a series `a` to `r : ℝ` if the rearranged series $\sum_n a_{\sigma(n)}$
converges to `r`. -/
def FixesSeriesTo (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) (r : ℝ) : Prop := SeriesTendsto (a ∘ σ) r

/-- Unfolding identity for `FixesSeriesTo`. -/
theorem fixesSeriesTo_def (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) (r : ℝ) :
    FixesSeriesTo a σ r ↔ SeriesTendsto (a ∘ σ) r := by rfl

/-- A permutation `σ` fixes a series `a` if the rearranged series $\sum_n a_{\sigma(n)}$ converges
to some real value. -/
def FixesSeries (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) : Prop := SeriesConverges (a ∘ σ)

/-- Unfolding identity for `FixesSeries`. -/
theorem fixesSeries_def (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) :
    FixesSeries a σ ↔ SeriesConverges (a ∘ σ) := by rfl

theorem fixesSeries_iff_exists_fixesSeriesTo {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} :
    FixesSeries a σ ↔ ∃ r : ℝ, FixesSeriesTo a σ r := by rfl

theorem FixesSeriesTo.fixesSeries {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} {r : ℝ}
    (h : FixesSeriesTo a σ r) : FixesSeries a σ := ⟨r, h⟩

/-- A series `a` is conditionally divergent if it diverges, yet can be rearranged by some
permutation of `ℕ` to converge. -/
def IsConditionallyDivergent (a : ℕ → ℝ) : Prop :=
  SeriesDiverges a ∧ ∃ σ : Equiv.Perm ℕ, FixesSeries a σ

/-- Unfolding identity for `IsConditionallyDivergent`. -/
theorem isConditionallyDivergent_def (a : ℕ → ℝ) :
    IsConditionallyDivergent a ↔ (SeriesDiverges a ∧ ∃ σ : Equiv.Perm ℕ, FixesSeries a σ) := by rfl

theorem IsConditionallyDivergent.seriesDiverges {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) : SeriesDiverges a := ha.1

theorem IsConditionallyDivergent.exists_fixesSeries {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) : ∃ σ : Equiv.Perm ℕ, FixesSeries a σ := ha.2

/-- A permutation `σ` of `ℕ` is a $\lambda$-permutation if it is convergence-preserving and fixes
at least one divergent series. -/
def IsLambdaPerm (σ : Equiv.Perm ℕ) : Prop :=
  IsConvergencePreserving σ ∧ ∃ a : ℕ → ℝ, SeriesDiverges a ∧ FixesSeries a σ

/-- Unfolding identity for `IsLambdaPerm`. -/
theorem isLambdaPerm_def (σ : Equiv.Perm ℕ) :
    IsLambdaPerm σ ↔
      (IsConvergencePreserving σ ∧ ∃ a : ℕ → ℝ, SeriesDiverges a ∧ FixesSeries a σ) := by rfl

/-! ### Block Number Sequence and Bounded Block Number -/

/-- The number of maximal contiguous integer intervals (blocks) in a finite set `F : Finset ℕ`,
counted via right endpoints `x ∈ F` satisfying `x + 1 ∉ F`. -/
def finsetBlockCount (F : Finset ℕ) : ℕ := (F.filter (fun x ↦ x + 1 ∉ F)).card

/-- Unfolding identity for `finsetBlockCount`. -/
theorem finsetBlockCount_def (F : Finset ℕ) :
    finsetBlockCount F = (F.filter (fun x ↦ x + 1 ∉ F)).card := by rfl

@[simp]
theorem finsetBlockCount_empty : finsetBlockCount ∅ = 0 := by simp [finsetBlockCount]

@[simp]
theorem finsetBlockCount_singleton (x : ℕ) : finsetBlockCount {x} = 1 := by
  have hfilter : ({x} : Finset ℕ).filter (fun y ↦ y + 1 ∉ ({x} : Finset ℕ)) = {x} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_singleton]; omega
  rw [finsetBlockCount, hfilter, Finset.card_singleton]

theorem finsetBlockCount_icc {u v : ℕ} (h : u ≤ v) : finsetBlockCount (Finset.Icc u v) = 1 := by
  have hfilter : (Finset.Icc u v).filter (fun x ↦ x + 1 ∉ Finset.Icc u v) = {v} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [finsetBlockCount, hfilter, Finset.card_singleton]

theorem finsetBlockCount_pos_iff {F : Finset ℕ} : 0 < finsetBlockCount F ↔ F.Nonempty := by
  rw [finsetBlockCount, Finset.card_pos]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).1⟩, fun hne ↦ ?_⟩
  refine ⟨F.max' hne, Finset.mem_filter.mpr ⟨Finset.max'_mem F hne, fun hmem ↦ ?_⟩⟩
  have := Finset.le_max' F (F.max' hne + 1) hmem; omega

theorem finsetBlockCount_eq_zero_iff {F : Finset ℕ} : finsetBlockCount F = 0 ↔ F = ∅ := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, finsetBlockCount_pos_iff,
    Finset.nonempty_iff_ne_empty]

theorem finsetBlockCount_union_of_separated {F G : Finset ℕ} (hdisj : Disjoint F G)
    (hFG : ∀ x ∈ F, x + 1 ∉ G) (hGF : ∀ y ∈ G, y + 1 ∉ F) :
    finsetBlockCount (F ∪ G) = finsetBlockCount F + finsetBlockCount G := by
  have hfilter :
      (F ∪ G).filter (fun x ↦ x + 1 ∉ F ∪ G) =
        F.filter (fun x ↦ x + 1 ∉ F) ∪ G.filter (fun x ↦ x + 1 ∉ G) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, not_or]
    exact ⟨fun ⟨hx, hnF, hnG⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨h, hnF⟩) (fun h ↦ Or.inr ⟨h, hnG⟩),
      fun h ↦ h.elim (fun ⟨hx, hnF⟩ ↦ ⟨Or.inl hx, hnF, hFG x hx⟩)
        (fun ⟨hx, hnG⟩ ↦ ⟨Or.inr hx, hGF x hx, hnG⟩)⟩
  rw [finsetBlockCount, hfilter, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ F) (Finset.filter_subset _ G) hdisj)]
  rfl

theorem finsetBlockCount_biUnion_of_separated {ι : Type*} (s : Finset ι) (f : ι → Finset ℕ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j) ∧ ∀ x ∈ f i, x + 1 ∉ f j) :
    finsetBlockCount (s.biUnion f) = ∑ i ∈ s, finsetBlockCount (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have ha_mem := Finset.mem_insert_self a s
    have hdisj : Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ (hsep a ha_mem j (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))).1
    have hFG : ∀ x ∈ f a, x + 1 ∉ s.biUnion f := fun x hx hm ↦ by
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hm
      exact (hsep a ha_mem j (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))).2 x hx hxj
    have hGF : ∀ y ∈ s.biUnion f, y + 1 ∉ f a := fun y hy hm ↦ by
      obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
      exact (hsep j (Finset.mem_insert_of_mem hj) a ha_mem (fun h ↦ ha (h ▸ hj))).2 y hyj hm
    rw [finsetBlockCount_union_of_separated hdisj hFG hGF, ih]
    exact fun i hi j hj ↦ hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)

theorem card_le_finsetBlockCount_of_separated_subsets {ι : Type*} {F : Finset ℕ} (s : Finset ι)
    (f : ι → Finset ℕ) (hne : ∀ i ∈ s, (f i).Nonempty) (hsub : s.biUnion f = F)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j) ∧ ∀ x ∈ f i, x + 1 ∉ f j) :
    s.card ≤ finsetBlockCount F := by
  rw [← hsub, finsetBlockCount_biUnion_of_separated s f hsep, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Nat.succ_le_of_lt (finsetBlockCount_pos_iff.mpr (hne i hi))

theorem finsetBlockCount_union_le (F G : Finset ℕ) :
    finsetBlockCount (F ∪ G) ≤ finsetBlockCount F + finsetBlockCount G := by
  have hsub : (F ∪ G).filter (fun x ↦ x + 1 ∉ F ∪ G) ⊆
      F.filter (fun x ↦ x + 1 ∉ F) ∪ G.filter (fun x ↦ x + 1 ∉ G) := fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_union, not_or] at hx ⊢
    exact hx.1.elim (fun h ↦ Or.inl ⟨h, hx.2.1⟩) (fun h ↦ Or.inr ⟨h, hx.2.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem finsetBlockCount_image_add_right (F : Finset ℕ) (c : ℕ) :
    finsetBlockCount (F.image (· + c)) = finsetBlockCount F := by
  have hfilter : (F.image (· + c)).filter (fun y ↦ y + 1 ∉ F.image (· + c)) =
      (F.filter (fun x ↦ x + 1 ∉ F)).image (· + c) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx, rfl⟩, hny⟩
      exact ⟨x, ⟨hx, fun hx1 ↦ hny ⟨x + 1, hx1, by omega⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hnx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ hnx ((by omega : z = x + 1) ▸ hz)⟩
  rw [finsetBlockCount, hfilter, Finset.card_image_of_injective _ (add_left_injective c)]
  rfl

theorem finsetBlockCount_erase_zero_le (F : Finset ℕ) :
    finsetBlockCount (F.erase 0) ≤ finsetBlockCount F := by
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
  exact ⟨hx.1.2, fun hx1 ↦ hx.2 ⟨Nat.succ_ne_zero x, hx1⟩⟩

theorem finsetBlockCount_eq_leftEndpoint_card (F : Finset ℕ) :
    finsetBlockCount F = (F.filter (fun x ↦ x = 0 ∨ x - 1 ∉ F)).card := by
  rw [finsetBlockCount]
  apply Finset.card_bij (fun r _ ↦ (Finset.Iic r \ F).sup (· + 1))
  · intro r hr
    rw [Finset.mem_filter] at hr
    let S := Finset.Iic r \ F
    let l := S.sup (· + 1)
    have hlr : l ≤ r := Finset.sup_le fun z hz ↦ by
      rw [Finset.mem_sdiff, Finset.mem_Iic] at hz
      have : z ≠ r := fun h ↦ hz.2 (h ▸ hr.1); omega
    have hIcc : ∀ y, l ≤ y → y ≤ r → y ∈ F := fun y hly hyr ↦ by
      by_contra hyF
      have hle : y + 1 ≤ l :=
        Finset.le_sup (f := (· + 1)) (Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr hyr, hyF⟩)
      omega
    refine Finset.mem_filter.mpr ⟨hIcc l le_rfl hlr, ?_⟩
    rcases eq_or_ne l 0 with hl0 | hl0
    · exact Or.inl hl0
    · right
      have hex : ∃ z ∈ S, l ≤ z + 1 := by
        by_contra! hlt
        have hsup : S.sup (· + 1) ≤ l - 1 := Finset.sup_le fun z hz ↦ by have := hlt z hz; omega
        change l ≤ l - 1 at hsup; omega
      obtain ⟨z, hzS, hlz⟩ := hex
      have hzl : z + 1 ≤ l := Finset.le_sup (f := (· + 1)) hzS
      exact (by omega : z = l - 1) ▸ (Finset.mem_sdiff.mp hzS).2
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_filter] at hr₁ hr₂
    change (Finset.Iic r₁ \ F).sup (· + 1) = (Finset.Iic r₂ \ F).sup (· + 1) at heq
    have hsup_le : ∀ r ∈ F, (Finset.Iic r \ F).sup (· + 1) ≤ r := fun r hrF ↦
      Finset.sup_le fun z hz ↦ by
        rw [Finset.mem_sdiff, Finset.mem_Iic] at hz
        have : z ≠ r := fun h ↦ hz.2 (h ▸ hrF); omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Finset.le_sup (f := (· + 1)) (Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr hlt, hr₁.2⟩)
      have := hsup_le r₁ hr₁.1; omega
    · have := Finset.le_sup (f := (· + 1)) (Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr hgt, hr₂.2⟩)
      have := hsup_le r₂ hr₂.1; omega
  · intro l hl
    rw [Finset.mem_filter] at hl
    have hneF : F.Nonempty := ⟨l, hl.1⟩
    let T := (Finset.Ico l (F.max' hneF + 2)).filter (· ∉ F)
    have hTne : T.Nonempty := ⟨F.max' hneF + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨by have := Finset.le_max' F l hl.1; omega, by omega⟩,
      fun hm ↦ by have := Finset.le_max' F _ hm; omega⟩⟩
    let m := T.min' hTne
    have hmT : m ∈ T := Finset.min'_mem T hTne
    rw [Finset.mem_filter, Finset.mem_Ico] at hmT
    have hml : l < m := Nat.lt_of_le_of_ne hmT.1.1 (fun h ↦ hmT.2 (h ▸ hl.1))
    let r := m - 1
    have hcont : ∀ y, l ≤ y → y ≤ r → y ∈ F := fun y hly hyr ↦ by
      by_contra hyF
      have hmy : m ≤ y :=
        Finset.min'_le T y (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hly, by omega⟩, hyF⟩)
      omega
    refine ⟨r, Finset.mem_filter.mpr ⟨hcont r (by omega) le_rfl, (by omega : r + 1 = m).symm ▸
      hmT.2⟩, le_antisymm (Finset.sup_le fun z hz ↦ ?_) ?_⟩
    · rw [Finset.mem_sdiff, Finset.mem_Iic] at hz
      by_contra! hlt; exact hz.2 (hcont z (by omega) hz.1)
    · rcases hl.2 with rfl | hlpred
      · exact Nat.zero_le _
      · have hl0 : 0 < l := Nat.pos_of_ne_zero fun h ↦ hlpred (h ▸ hl.1)
        have hle := Finset.le_sup (f := (· + 1))
          (Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (by omega : l - 1 ≤ r), hlpred⟩)
        omega

/-- The finite image `σ '' {0, …, n}` of the inclusive prefix `Finset.Iic n` under `σ`. -/
def permPrefix (σ : Equiv.Perm ℕ) (n : ℕ) : Finset ℕ := (Finset.Iic n).image σ

/-- Unfolding identity for `permPrefix`. -/
theorem permPrefix_def (σ : Equiv.Perm ℕ) (n : ℕ) :
    permPrefix σ n = (Finset.Iic n).image σ := by rfl

@[simp]
theorem permPrefix_zero (σ : Equiv.Perm ℕ) : permPrefix σ 0 = {σ 0} := by
  rw [permPrefix, ← Nat.range_succ_eq_Iic]; simp

theorem mem_permPrefix_iff {σ : Equiv.Perm ℕ} {n x : ℕ} :
    x ∈ permPrefix σ n ↔ σ.symm x ≤ n := by
  simp only [permPrefix, Finset.mem_image, Finset.mem_Iic]
  exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ by simpa using hk, fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩

theorem permPrefix_eq_image_range_succ (σ : Equiv.Perm ℕ) (n : ℕ) :
    permPrefix σ n = (Finset.range (n + 1)).image σ := by
  rw [permPrefix, Nat.range_succ_eq_Iic]

@[simp]
theorem card_permPrefix (σ : Equiv.Perm ℕ) (n : ℕ) : (permPrefix σ n).card = n + 1 := by
  rw [permPrefix, Finset.card_image_of_injective _ σ.injective, Nat.card_Iic]

theorem sum_permPrefix (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) (n : ℕ) :
    ∑ x ∈ permPrefix σ n, a x = partialSumIic (a ∘ σ) n := by
  rw [permPrefix, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h), partialSumIic]; rfl

/-- The partial sum of the rearranged series `a ∘ σ` up to the step where the original index `m`
is selected, i.e., $S^{\sigma}_m = \sum_{k=0}^{\sigma^{-1}(m)} a_{\sigma(k)}$. -/
def permutedSumUpTo (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) (m : ℕ) : ℝ :=
  partialSumIic (a ∘ σ) (σ.symm m)

/-- Unfolding identity for `permutedSumUpTo`. -/
theorem permutedSumUpTo_def (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) (m : ℕ) :
    permutedSumUpTo a σ m = partialSumIic (a ∘ σ) (σ.symm m) := by rfl

theorem permutedSumUpTo_eq_sum_permPrefix (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) (m : ℕ) :
    permutedSumUpTo a σ m = ∑ x ∈ permPrefix σ (σ.symm m), a x :=
  (sum_permPrefix a σ (σ.symm m)).symm

theorem tendsto_permutedSumUpTo_of_injective {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} {r : ℝ}
    {u : ℕ → ℕ} (hu : Function.Injective u) (h : SeriesTendsto (a ∘ σ) r) :
    Filter.Tendsto (fun i ↦ permutedSumUpTo a σ (u i)) Filter.atTop (nhds r) :=
  (seriesTendsto_iff_tendsto_partialSumIic.mp h).comp (σ.symm.injective.comp hu).nat_tendsto_atTop

/-- The block number sequence of a permutation `σ` of `ℕ`: `blockNumberSeq σ n` is the number of
contiguous integer blocks in `permPrefix σ n = σ '' {0, …, n}`. -/
def blockNumberSeq (σ : Equiv.Perm ℕ) (n : ℕ) : ℕ := finsetBlockCount (permPrefix σ n)

/-- Unfolding identity for `blockNumberSeq`. -/
theorem blockNumberSeq_def (σ : Equiv.Perm ℕ) (n : ℕ) :
    blockNumberSeq σ n = finsetBlockCount (permPrefix σ n) := by rfl

@[simp]
theorem blockNumberSeq_zero (σ : Equiv.Perm ℕ) : blockNumberSeq σ 0 = 1 := by simp [blockNumberSeq]

/-- Verification of the four-step block number sequence `(1, 2, 2, 1)` for any permutation `σ`
whose first four values (0-indexed) are `(0, 2, 3, 1)`, together with existence of such a
permutation of `ℕ`. -/
theorem blockNumberSeq_four_step_example :
    (∃ σ : Equiv.Perm ℕ, σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 1) ∧
    ∀ σ : Equiv.Perm ℕ, σ 0 = 0 → σ 1 = 2 → σ 2 = 3 → σ 3 = 1 →
      blockNumberSeq σ 0 = 1 ∧ blockNumberSeq σ 1 = 2 ∧
      blockNumberSeq σ 2 = 2 ∧ blockNumberSeq σ 3 = 1 := by
  refine ⟨⟨Equiv.swap 1 2 * Equiv.swap 2 3, by decide, by decide, by decide, by decide⟩, ?_⟩
  intro σ h0 h1 h2 h3
  have hp1 : permPrefix σ 1 = {2, 0} := by
    simp [permPrefix_eq_image_range_succ, Finset.range_add_one, h0, h1]
  have hp2 : permPrefix σ 2 = {3, 2, 0} := by
    simp [permPrefix_eq_image_range_succ, Finset.range_add_one, h0, h1, h2]
  have hp3 : permPrefix σ 3 = {1, 3, 2, 0} := by
    simp [permPrefix_eq_image_range_succ, Finset.range_add_one, h0, h1, h2, h3]
  refine ⟨blockNumberSeq_zero σ, ?_, ?_, ?_⟩
  · rw [blockNumberSeq, hp1]; decide
  · rw [blockNumberSeq, hp2]; decide
  · rw [blockNumberSeq, hp3]; decide

/-- `C` is a bounded block number for `σ` if every prefix of `σ` decomposes into at most `C`
contiguous integer blocks. -/
def IsBoundedBlockNumber (σ : Equiv.Perm ℕ) (C : ℕ) : Prop := ∀ n : ℕ, blockNumberSeq σ n ≤ C

/-- Unfolding identity for `IsBoundedBlockNumber`. -/
theorem isBoundedBlockNumber_def (σ : Equiv.Perm ℕ) (C : ℕ) :
    IsBoundedBlockNumber σ C ↔ ∀ n : ℕ, blockNumberSeq σ n ≤ C := by rfl

theorem IsBoundedBlockNumber.one_le {σ : Equiv.Perm ℕ} {C : ℕ}
    (h : IsBoundedBlockNumber σ C) : 1 ≤ C := by simpa [blockNumberSeq_zero] using h 0

theorem IsBoundedBlockNumber.mono {σ : Equiv.Perm ℕ} {C₁ C₂ : ℕ}
    (h : IsBoundedBlockNumber σ C₁) (hC : C₁ ≤ C₂) : IsBoundedBlockNumber σ C₂ :=
  fun n ↦ (h n).trans hC

theorem IsBoundedBlockNumber.finsetBlockCount_permPrefix_le {σ : Equiv.Perm ℕ} {C : ℕ}
    (h : IsBoundedBlockNumber σ C) (n : ℕ) : finsetBlockCount (permPrefix σ n) ≤ C := h n

theorem IsBoundedBlockNumber.finsetBlockCount_image_range_le {σ : Equiv.Perm ℕ} {C : ℕ}
    (h : IsBoundedBlockNumber σ C) (m : ℕ) :
    finsetBlockCount ((Finset.range m).image σ) ≤ C := by
  cases m with
  | zero => simp
  | succ n => rw [← permPrefix_eq_image_range_succ]; exact h n

/-- A permutation `σ` has a bounded block number if its block number sequence is bounded above. -/
def HasBoundedBlockNumber (σ : Equiv.Perm ℕ) : Prop := ∃ C : ℕ, IsBoundedBlockNumber σ C

/-- Unfolding identity for `HasBoundedBlockNumber`. -/
theorem hasBoundedBlockNumber_def (σ : Equiv.Perm ℕ) :
    HasBoundedBlockNumber σ ↔ ∃ C : ℕ, IsBoundedBlockNumber σ C := by rfl

/-! ### Positive and Negative Blocks, Type R Permutations, and Substantial Properties -/

/-- The set $P_S = \{n \in \mathbb{N} : a_n > 0\}$ of strictly positive indices of `a`. -/
def posIndices (a : ℕ → ℝ) : Set ℕ := {n : ℕ | 0 < a n}

/-- Unfolding identity for `posIndices`. -/
theorem posIndices_def (a : ℕ → ℝ) : posIndices a = {n : ℕ | 0 < a n} := by rfl

@[simp]
theorem mem_posIndices_iff {a : ℕ → ℝ} {n : ℕ} : n ∈ posIndices a ↔ 0 < a n := by rfl

/-- The set $N_S = \{n \in \mathbb{N} : a_n \le 0\}$ of nonpositive indices of `a`. -/
def negIndices (a : ℕ → ℝ) : Set ℕ := {n : ℕ | a n ≤ 0}

/-- Unfolding identity for `negIndices`. -/
theorem negIndices_def (a : ℕ → ℝ) : negIndices a = {n : ℕ | a n ≤ 0} := by rfl

@[simp]
theorem mem_negIndices_iff {a : ℕ → ℝ} {n : ℕ} : n ∈ negIndices a ↔ a n ≤ 0 := by rfl

theorem posIndices_disjoint_negIndices (a : ℕ → ℝ) : Disjoint (posIndices a) (negIndices a) := by
  refine Set.disjoint_left.mpr fun n hp hn ↦ ?_
  rw [mem_posIndices_iff] at hp; rw [mem_negIndices_iff] at hn
  exact not_lt_of_ge hn hp

theorem posIndices_union_negIndices (a : ℕ → ℝ) : posIndices a ∪ negIndices a = Set.univ := by
  ext n; simp [lt_or_ge 0 (a n)]

theorem not_mem_posIndices_iff_mem_negIndices {a : ℕ → ℝ} {n : ℕ} :
    n ∉ posIndices a ↔ n ∈ negIndices a := by
  rw [mem_posIndices_iff, mem_negIndices_iff, not_lt]

/-- The 0-based index of the maximal contiguous block of `A : Set ℕ` at or immediately following
`n`, defined as the number of block right endpoints strictly below `n`. -/
noncomputable def blockIndexOf (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((Finset.range n).filter (fun m ↦ m ∈ A ∧ m + 1 ∉ A)).card

theorem blockIndexOf_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    blockIndexOf A n = ((Finset.range n).filter (fun m ↦ m ∈ A ∧ m + 1 ∉ A)).card := by
  classical unfold blockIndexOf; congr 1; ext m; simp

@[simp]
theorem blockIndexOf_zero (A : Set ℕ) : blockIndexOf A 0 = 0 := by classical simp [blockIndexOf]

theorem blockIndexOf_succ_of_not_rightEndpoint {A : Set ℕ} {n : ℕ}
    (h : ¬ (n ∈ A ∧ n + 1 ∉ A)) : blockIndexOf A (n + 1) = blockIndexOf A n := by
  classical simp [blockIndexOf, Finset.range_add_one, Finset.filter_insert, h]

theorem blockIndexOf_succ_of_rightEndpoint {A : Set ℕ} {n : ℕ}
    (hn : n ∈ A) (hn1 : n + 1 ∉ A) : blockIndexOf A (n + 1) = blockIndexOf A n + 1 := by
  classical
  have hcond : n ∈ A ∧ n + 1 ∉ A := ⟨hn, hn1⟩
  have hnot : n ∉ (Finset.range n).filter (fun m ↦ m ∈ A ∧ m + 1 ∉ A) := by simp
  simp [blockIndexOf, Finset.range_add_one, Finset.filter_insert, hcond,
    Finset.card_insert_of_notMem hnot]

theorem blockIndexOf_mono (A : Set ℕ) : Monotone (blockIndexOf A) := by
  classical exact fun _ _ hmn ↦
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

/-- The `i`-th positive block of `a` (0-indexed), consisting of all strictly positive indices in
the `i`-th maximal contiguous positive interval. -/
def posBlockSet (a : ℕ → ℝ) (i : ℕ) : Set ℕ :=
  {n : ℕ | 0 < a n ∧ blockIndexOf (posIndices a) n = i}

/-- Unfolding identity for `posBlockSet`. -/
theorem posBlockSet_def (a : ℕ → ℝ) (i : ℕ) :
    posBlockSet a i = {n : ℕ | 0 < a n ∧ blockIndexOf (posIndices a) n = i} := by rfl

@[simp]
theorem mem_posBlockSet_iff {a : ℕ → ℝ} {i n : ℕ} :
    n ∈ posBlockSet a i ↔ 0 < a n ∧ blockIndexOf (posIndices a) n = i := by rfl

theorem posBlockSet_subset_posIndices (a : ℕ → ℝ) (i : ℕ) : posBlockSet a i ⊆ posIndices a :=
  fun _ hn ↦ hn.1

theorem pairwise_disjoint_posBlockSet (a : ℕ → ℝ) :
    Pairwise (Function.onFun Disjoint (posBlockSet a)) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hni hnj ↦ hij (hni.2.symm.trans hnj.2)

theorem iUnion_posBlockSet (a : ℕ → ℝ) : (⋃ i : ℕ, posBlockSet a i) = posIndices a := by
  ext n; simp

/-- The `i`-th negative (nonpositive) block of `a` (0-indexed), consisting of all indices with
`a n ≤ 0` in the `i`-th maximal contiguous nonpositive interval. -/
def negBlockSet (a : ℕ → ℝ) (i : ℕ) : Set ℕ :=
  {n : ℕ | a n ≤ 0 ∧ blockIndexOf (negIndices a) n = i}

/-- Unfolding identity for `negBlockSet`. -/
theorem negBlockSet_def (a : ℕ → ℝ) (i : ℕ) :
    negBlockSet a i = {n : ℕ | a n ≤ 0 ∧ blockIndexOf (negIndices a) n = i} := by rfl

@[simp]
theorem mem_negBlockSet_iff {a : ℕ → ℝ} {i n : ℕ} :
    n ∈ negBlockSet a i ↔ a n ≤ 0 ∧ blockIndexOf (negIndices a) n = i := by rfl

theorem negBlockSet_subset_negIndices (a : ℕ → ℝ) (i : ℕ) : negBlockSet a i ⊆ negIndices a :=
  fun _ hn ↦ hn.1

theorem pairwise_disjoint_negBlockSet (a : ℕ → ℝ) :
    Pairwise (Function.onFun Disjoint (negBlockSet a)) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hni hnj ↦ hij (hni.2.symm.trans hnj.2)

theorem iUnion_negBlockSet (a : ℕ → ℝ) : (⋃ i : ℕ, negBlockSet a i) = negIndices a := by
  ext n; simp

/-- The sum of `a` over the `i`-th positive block `posBlockSet a i`. -/
noncomputable def posBlockSum (a : ℕ → ℝ) (i : ℕ) : ℝ := ∑ᶠ n ∈ posBlockSet a i, a n

/-- Unfolding identity for `posBlockSum`. -/
theorem posBlockSum_def (a : ℕ → ℝ) (i : ℕ) :
    posBlockSum a i = ∑ᶠ n ∈ posBlockSet a i, a n := by rfl

/-- The sum of `a` over the `i`-th negative block `negBlockSet a i`. -/
noncomputable def negBlockSum (a : ℕ → ℝ) (i : ℕ) : ℝ := ∑ᶠ n ∈ negBlockSet a i, a n

/-- Unfolding identity for `negBlockSum`. -/
theorem negBlockSum_def (a : ℕ → ℝ) (i : ℕ) :
    negBlockSum a i = ∑ᶠ n ∈ negBlockSet a i, a n := by rfl

/-- The sum $S_{[P_i, P_j]}$ of `a` over the consecutive positive blocks `posBlockSet a k` for
`i ≤ k ≤ j`. -/
noncomputable def posBlockRangeSum (a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ᶠ n ∈ ⋃ k ∈ Finset.Icc i j, posBlockSet a k, a n

/-- Unfolding identity for `posBlockRangeSum`. -/
theorem posBlockRangeSum_def (a : ℕ → ℝ) (i j : ℕ) :
    posBlockRangeSum a i j = ∑ᶠ n ∈ ⋃ k ∈ Finset.Icc i j, posBlockSet a k, a n := by rfl

/-- The sum $S_{[N_i, N_j]}$ of `a` over the consecutive negative blocks `negBlockSet a k` for
`i ≤ k ≤ j`. -/
noncomputable def negBlockRangeSum (a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ᶠ n ∈ ⋃ k ∈ Finset.Icc i j, negBlockSet a k, a n

/-- Unfolding identity for `negBlockRangeSum`. -/
theorem negBlockRangeSum_def (a : ℕ → ℝ) (i j : ℕ) :
    negBlockRangeSum a i j = ∑ᶠ n ∈ ⋃ k ∈ Finset.Icc i j, negBlockSet a k, a n := by rfl

@[simp]
theorem posBlockRangeSum_self (a : ℕ → ℝ) (i : ℕ) : posBlockRangeSum a i i = posBlockSum a i := by
  simp [posBlockRangeSum, posBlockSum]

@[simp]
theorem negBlockRangeSum_self (a : ℕ → ℝ) (i : ℕ) : negBlockRangeSum a i i = negBlockSum a i := by
  simp [negBlockRangeSum, negBlockSum]

theorem posBlockSum_eq_sum_toFinset {a : ℕ → ℝ} {i : ℕ} (hfin : (posBlockSet a i).Finite) :
    posBlockSum a i = ∑ n ∈ hfin.toFinset, a n :=
  finsum_mem_eq_finite_toFinset_sum a hfin

theorem negBlockSum_eq_sum_toFinset {a : ℕ → ℝ} {i : ℕ} (hfin : (negBlockSet a i).Finite) :
    negBlockSum a i = ∑ n ∈ hfin.toFinset, a n :=
  finsum_mem_eq_finite_toFinset_sum a hfin

theorem posBlockRangeSum_eq_sum_icc {a : ℕ → ℝ} {i j : ℕ}
    (hfin : ∀ k ∈ Finset.Icc i j, (posBlockSet a k).Finite) :
    posBlockRangeSum a i j = ∑ k ∈ Finset.Icc i j, posBlockSum a k := by
  have hI : ((Finset.Icc i j : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
  have hdisj : ((Finset.Icc i j : Finset ℕ) : Set ℕ).PairwiseDisjoint (posBlockSet a) :=
    (pairwise_disjoint_posBlockSet a).set_pairwise _
  have hunion : (⋃ k ∈ Finset.Icc i j, posBlockSet a k) =
      ⋃ k ∈ ((Finset.Icc i j : Finset ℕ) : Set ℕ), posBlockSet a k := by simp
  rw [posBlockRangeSum, hunion, finsum_mem_biUnion hdisj hI (by simpa using hfin),
    finsum_mem_coe_finset]; rfl

theorem negBlockRangeSum_eq_sum_icc {a : ℕ → ℝ} {i j : ℕ}
    (hfin : ∀ k ∈ Finset.Icc i j, (negBlockSet a k).Finite) :
    negBlockRangeSum a i j = ∑ k ∈ Finset.Icc i j, negBlockSum a k := by
  have hI : ((Finset.Icc i j : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
  have hdisj : ((Finset.Icc i j : Finset ℕ) : Set ℕ).PairwiseDisjoint (negBlockSet a) :=
    (pairwise_disjoint_negBlockSet a).set_pairwise _
  have hunion : (⋃ k ∈ Finset.Icc i j, negBlockSet a k) =
      ⋃ k ∈ ((Finset.Icc i j : Finset ℕ) : Set ℕ), negBlockSet a k := by simp
  rw [negBlockRangeSum, hunion, finsum_mem_biUnion hdisj hI (by simpa using hfin),
    finsum_mem_coe_finset]; rfl

/-- A permutation `σ` is a Type R permutation of `a` if it preserves the relative order of
positive terms and of nonpositive terms. -/
def IsTypeRPerm (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) : Prop :=
  ∀ i j : ℕ, σ i < σ j → ((0 < a (σ i) ∧ 0 < a (σ j)) ∨ (a (σ i) ≤ 0 ∧ a (σ j) ≤ 0)) → i < j

/-- Unfolding identity for `IsTypeRPerm`. -/
theorem isTypeRPerm_def (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) :
    IsTypeRPerm a σ ↔
      ∀ i j : ℕ, σ i < σ j →
        ((0 < a (σ i) ∧ 0 < a (σ j)) ∨ (a (σ i) ≤ 0 ∧ a (σ j) ≤ 0)) → i < j := by rfl

theorem IsTypeRPerm.symm_lt_of_pos {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} (h : IsTypeRPerm a σ)
    {u v : ℕ} (huv : u < v) (hu : 0 < a u) (hv : 0 < a v) : σ.symm u < σ.symm v :=
  h (σ.symm u) (σ.symm v) (by simpa using huv) (Or.inl (by simpa using ⟨hu, hv⟩))

theorem IsTypeRPerm.symm_lt_of_nonpos {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} (h : IsTypeRPerm a σ)
    {u v : ℕ} (huv : u < v) (hu : a u ≤ 0) (hv : a v ≤ 0) : σ.symm u < σ.symm v :=
  h (σ.symm u) (σ.symm v) (by simpa using huv) (Or.inr (by simpa using ⟨hu, hv⟩))

theorem isTypeRPerm_iff_strictMonoOn_symm {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} :
    IsTypeRPerm a σ ↔ StrictMonoOn σ.symm (posIndices a) ∧ StrictMonoOn σ.symm (negIndices a) := by
  refine ⟨fun h ↦ ⟨fun u hu v hv huv ↦ h.symm_lt_of_pos huv hu hv,
    fun u hu v hv huv ↦ h.symm_lt_of_nonpos huv hu hv⟩, fun ⟨hpos, hneg⟩ i j hij hsign ↦ ?_⟩
  rw [← σ.symm_apply_apply i, ← σ.symm_apply_apply j]
  exact hsign.elim (fun ⟨hpi, hpj⟩ ↦ hpos hpi hpj hij) (fun ⟨hni, hnj⟩ ↦ hneg hni hnj hij)

/-- A permutation `σ` is a Type R $\lambda$-permutation of `a` if it fixes `a`, is a Type R
permutation of `a`, and has a bounded block number. -/
def IsTypeRLambdaPerm (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) : Prop :=
  FixesSeries a σ ∧ IsTypeRPerm a σ ∧ HasBoundedBlockNumber σ

/-- Unfolding identity for `IsTypeRLambdaPerm`. -/
theorem isTypeRLambdaPerm_def (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) :
    IsTypeRLambdaPerm a σ ↔ (FixesSeries a σ ∧ IsTypeRPerm a σ ∧ HasBoundedBlockNumber σ) := by rfl

/-- The set $Z_R$ of all real limits to which `a` can be rearranged by a Type R
$\lambda$-permutation. -/
def typeRLambdaSumSet (a : ℕ → ℝ) : Set ℝ :=
  {r : ℝ | ∃ σ : Equiv.Perm ℕ, IsTypeRLambdaPerm a σ ∧ FixesSeriesTo a σ r}

/-- Unfolding identity for `typeRLambdaSumSet`. -/
theorem typeRLambdaSumSet_def (a : ℕ → ℝ) :
    typeRLambdaSumSet a =
      {r : ℝ | ∃ σ : Equiv.Perm ℕ, IsTypeRLambdaPerm a σ ∧ FixesSeriesTo a σ r} := by rfl

theorem mem_typeRLambdaSumSet_iff {a : ℕ → ℝ} {r : ℝ} :
    r ∈ typeRLambdaSumSet a ↔
      ∃ σ : Equiv.Perm ℕ, IsTypeRPerm a σ ∧ HasBoundedBlockNumber σ ∧ SeriesTendsto (a ∘ σ) r := by
  simp only [typeRLambdaSumSet, Set.mem_ofPred_eq, IsTypeRLambdaPerm, FixesSeriesTo]
  exact ⟨fun ⟨σ, ⟨_, hR, hB⟩, hlim⟩ ↦ ⟨σ, hR, hB, hlim⟩,
    fun ⟨σ, hR, hB, hlim⟩ ↦ ⟨σ, ⟨⟨r, hlim⟩, hR, hB⟩, hlim⟩⟩

theorem typeRLambdaSumSet_nonempty_iff {a : ℕ → ℝ} :
    (typeRLambdaSumSet a).Nonempty ↔ ∃ σ : Equiv.Perm ℕ, IsTypeRLambdaPerm a σ :=
  ⟨fun ⟨_, σ, hσ, _⟩ ↦ ⟨σ, hσ⟩, fun ⟨σ, hσ⟩ ↦ let ⟨r, hr⟩ := hσ.1; ⟨r, σ, hσ, hr⟩⟩

theorem typeRLambdaSumSet_eq_empty_iff {a : ℕ → ℝ} :
    typeRLambdaSumSet a = ∅ ↔ ¬ ∃ σ : Equiv.Perm ℕ, IsTypeRLambdaPerm a σ := by
  rw [← Set.not_nonempty_iff_eq_empty, typeRLambdaSumSet_nonempty_iff]

/-- The positive substantial property $ST_P$: there exist `k : ℕ`, `ε > 0`, and `i₀ : ℕ` such that
for all `i > i₀`, the sum over positive blocks `i` through `i + k` is at least `ε`. -/
def HasPosSubstantialProp (a : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ i₀ : ℕ, ∀ i : ℕ, i₀ < i → ε ≤ posBlockRangeSum a i (i + k)

/-- Unfolding identity for `HasPosSubstantialProp`. -/
theorem hasPosSubstantialProp_def (a : ℕ → ℝ) :
    HasPosSubstantialProp a ↔
      (∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ i₀ : ℕ,
        ∀ i : ℕ, i₀ < i → ε ≤ posBlockRangeSum a i (i + k)) := by rfl

/-- The negative substantial property $ST_N$: there exist `k : ℕ`, `ε > 0`, and `i₀ : ℕ` such that
for all `i > i₀`, the sum over negative blocks `i` through `i + k` is at most `-ε`. -/
def HasNegSubstantialProp (a : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ i₀ : ℕ, ∀ i : ℕ, i₀ < i → negBlockRangeSum a i (i + k) ≤ -ε

/-- Unfolding identity for `HasNegSubstantialProp`. -/
theorem hasNegSubstantialProp_def (a : ℕ → ℝ) :
    HasNegSubstantialProp a ↔
      (∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ i₀ : ℕ,
        ∀ i : ℕ, i₀ < i → negBlockRangeSum a i (i + k) ≤ -ε) := by rfl

/-! ### Structural Properties of Conditionally Divergent Series -/

/-- The terms of any conditionally divergent series tend to zero. -/
theorem IsConditionallyDivergent.tendsto_zero {a : ℕ → ℝ} (ha : IsConditionallyDivergent a) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  obtain ⟨σ, hfix⟩ := ha.exists_fixesSeries
  have heq : (a ∘ σ) ∘ σ.symm = a := funext fun _ ↦ by simp
  simpa [heq] using hfix.tendsto_zero.comp σ.symm.injective.nat_tendsto_atTop

private theorem posSubsum_range_converges_of_bddAbove {a : ℕ → ℝ}
    (hbdd : BddAbove (Set.range fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n)) :
    ∃ L : ℝ, Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n) Filter.atTop (nhds L) :=
  ⟨_, tendsto_atTop_ciSup (fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.range_mono hmn))
    (fun _ hk _ ↦ le_of_lt (Finset.mem_filter.mp hk).2)) hbdd⟩

private theorem isConditionallyDivergent_neg {a : ℕ → ℝ} (ha : IsConditionallyDivergent a) :
    IsConditionallyDivergent (fun n ↦ -a n) :=
  ⟨fun ⟨L, hL⟩ ↦ ha.seriesDiverges ⟨-L, by simpa using hL.neg⟩,
    let ⟨σ, r, hr⟩ := ha.exists_fixesSeries; ⟨σ, -r, hr.neg⟩⟩

private theorem neg_subsum_converges_of_bddBelow {a : ℕ → ℝ}
    (hbdd : BddBelow (Set.range fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n)) :
    ∃ L : ℝ, Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n) Filter.atTop (nhds L) :=
  ⟨_, tendsto_atTop_ciInf (fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonpos
    (Finset.filter_subset_filter _ (Finset.range_mono hmn))
    (fun _ hk _ ↦ (Finset.mem_filter.mp hk).2)) hbdd⟩

private theorem sum_filter_pos_add_nonpos (F : Finset ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ F.filter (fun n ↦ 0 < a n), a n) + (∑ n ∈ F.filter (fun n ↦ a n ≤ 0), a n) =
      ∑ n ∈ F, a n := by
  simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not F (fun n ↦ 0 < a n) a

private theorem seriesConverges_of_pos_bdd_and_neg_bdd {a : ℕ → ℝ}
    (hpos : BddAbove (Set.range fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n))
    (hneg :
      BddBelow (Set.range fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n)) :
    SeriesConverges a := by
  obtain ⟨Lp, hLp⟩ := posSubsum_range_converges_of_bddAbove hpos
  obtain ⟨Ln, hLn⟩ := neg_subsum_converges_of_bddBelow hneg
  refine ⟨Lp + Ln, ?_⟩
  have heq : partialSum a = fun M : ℕ ↦
      (∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n) +
        (∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n) :=
    funext fun M ↦ (sum_filter_pos_add_nonpos (Finset.range M) a).symm
  rw [SeriesTendsto, heq]; exact hLp.add hLn

private theorem not_bddAbove_pos_range {a : ℕ → ℝ} (ha : IsConditionallyDivergent a) :
    ¬ BddAbove (Set.range fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n) := by
  intro hpos
  by_cases hneg :
      BddBelow (Set.range fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n)
  · exact ha.seriesDiverges (seriesConverges_of_pos_bdd_and_neg_bdd hpos hneg)
  · obtain ⟨C, hC⟩ := hpos
    obtain ⟨σ, r, hlim⟩ := ha.exists_fixesSeries
    have hlim' := seriesTendsto_iff_tendsto_partialSumIic.mp hlim
    have hev : ∀ᶠ K in Filter.atTop, r - 1 < partialSumIic (a ∘ σ) K :=
      hlim'.eventually (lt_mem_nhds (by linarith))
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨_, ⟨M, rfl⟩, hM⟩ := not_bddBelow_iff.mp hneg (r - 1 - max C 0)
    let K : ℕ := max K₀ (((Finset.range M).image σ.symm).sup id)
    have hSK : ∀ n < M, n ∈ permPrefix σ K := fun n hn ↦ by
      rw [mem_permPrefix_iff]
      exact (Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)).trans (le_max_right K₀ _)
    let U : ℕ := (permPrefix σ K).sup id + 1
    have hpos_le : ∑ x ∈ (permPrefix σ K).filter (fun x ↦ 0 < a x), a x ≤ max C 0 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ fun _ hx ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)))
        fun _ hx _ ↦ le_of_lt (Finset.mem_filter.mp hx).2).trans
        ((hC ⟨U, rfl⟩).trans (le_max_left C 0))
    have hneg_le : ∑ x ∈ (permPrefix σ K).filter (fun x ↦ a x ≤ 0), a x ≤
        ∑ x ∈ (Finset.range M).filter (fun x ↦ a x ≤ 0), a x :=
      Finset.sum_le_sum_of_subset_of_nonpos
        (Finset.filter_subset_filter _ fun x hx ↦ hSK x (Finset.mem_range.mp hx))
        fun _ hx _ ↦ (Finset.mem_filter.mp hx).2
    have hK_sum : partialSumIic (a ∘ σ) K =
        (∑ x ∈ (permPrefix σ K).filter (fun x ↦ 0 < a x), a x) +
          (∑ x ∈ (permPrefix σ K).filter (fun x ↦ a x ≤ 0), a x) := by
      rw [← sum_permPrefix, sum_filter_pos_add_nonpos]
    linarith [hK₀ K (le_max_left K₀ _)]

/-- For any conditionally divergent series, the positive subsums over `[N, M)` are unbounded
above. -/
theorem IsConditionallyDivergent.forall_exists_pos_sum_gt {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (B : ℝ) (N : ℕ) :
    ∃ M ≥ N, B < ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ 0 < a n), a n := by
  let S₀ : ℝ := ∑ n ∈ (Finset.range N).filter (fun n ↦ 0 < a n), a n
  obtain ⟨_, ⟨M₀, rfl⟩, hM₀⟩ := not_bddAbove_iff.mp (not_bddAbove_pos_range ha) (max B 0 + S₀)
  let M := max M₀ N
  refine ⟨M, le_max_right M₀ N, ?_⟩
  have hM_ge := Finset.sum_le_sum_of_subset_of_nonneg (f := a)
    (Finset.filter_subset_filter _ (Finset.range_mono (le_max_left M₀ N)))
    fun _ hk _ ↦ le_of_lt (Finset.mem_filter.mp hk).2
  have hrange_split : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) (le_max_right M₀ N)]
  have hdisj : Disjoint ((Finset.range N).filter (fun n ↦ 0 < a n))
      ((Finset.Ico N M).filter (fun n ↦ 0 < a n)) := by
    refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 N M
  have hsum_eq : ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n =
      S₀ + ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ 0 < a n), a n := by
    rw [hrange_split, Finset.filter_union, Finset.sum_union hdisj]
  linarith [le_max_left B 0]

/-- For any conditionally divergent series, the nonpositive subsums over `[N, M)` are unbounded
below. -/
theorem IsConditionallyDivergent.forall_exists_neg_sum_lt {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (B : ℝ) (N : ℕ) :
    ∃ M ≥ N, ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ a n ≤ 0), a n < B := by
  obtain ⟨M, hMN, hM⟩ := (isConditionallyDivergent_neg ha).forall_exists_pos_sum_gt (-B) N
  refine ⟨M, hMN, ?_⟩
  have hsub : (Finset.Ico N M).filter (fun n ↦ 0 < -a n) ⊆
      (Finset.Ico N M).filter (fun n ↦ a n ≤ 0) := fun n hn ↦ by
    simp only [Finset.mem_filter, neg_pos] at hn ⊢; exact ⟨hn.1, le_of_lt hn.2⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonpos hsub fun _ hk _ ↦ (Finset.mem_filter.mp hk).2
  rw [Finset.sum_neg_distrib] at hM; linarith

/-- A sequence `a` has infinitely many positive and infinitely many nonpositive indices, ensuring
an infinite sequence of alternating positive and negative blocks. -/
def HasAlternatingBlocks (a : ℕ → ℝ) : Prop :=
  (posIndices a).Infinite ∧ (negIndices a).Infinite

/-- Unfolding identity for `HasAlternatingBlocks`. -/
theorem hasAlternatingBlocks_def (a : ℕ → ℝ) :
    HasAlternatingBlocks a ↔ ((posIndices a).Infinite ∧ (negIndices a).Infinite) := by rfl

theorem IsConditionallyDivergent.posIndices_infinite {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) : (posIndices a).Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro N
  obtain ⟨M, _, hM⟩ := ha.forall_exists_pos_sum_gt 0 (N + 1)
  have hne : ((Finset.Ico (N + 1) M).filter (fun n ↦ 0 < a n)).Nonempty := by
    by_contra hemp; simp [Finset.not_nonempty_iff_eq_empty.mp hemp] at hM
  obtain ⟨n, hn⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ico] at hn; exact ⟨n, hn.2, by omega⟩

theorem IsConditionallyDivergent.negIndices_infinite {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) : (negIndices a).Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro N
  obtain ⟨M, _, hM⟩ := ha.forall_exists_neg_sum_lt 0 (N + 1)
  have hne : ((Finset.Ico (N + 1) M).filter (fun n ↦ a n ≤ 0)).Nonempty := by
    by_contra hemp; simp [Finset.not_nonempty_iff_eq_empty.mp hemp] at hM
  obtain ⟨n, hn⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ico] at hn; exact ⟨n, hn.2, by omega⟩

theorem IsConditionallyDivergent.hasAlternatingBlocks {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) : HasAlternatingBlocks a :=
  ⟨ha.posIndices_infinite, ha.negIndices_infinite⟩

private theorem blockSet_finite_of_compl_infinite {A : Set ℕ}
    (hcompl : ∀ N : ℕ, ∃ m > N, m ∉ A) (i : ℕ) :
    {n : ℕ | n ∈ A ∧ blockIndexOf A n = i}.Finite := by
  classical
  by_cases hne : ∃ n₀, n₀ ∈ A ∧ blockIndexOf A n₀ = i
  · obtain ⟨n₀, hn₀A, hn₀i⟩ := hne
    obtain ⟨m, hmn₀, hmA⟩ := hcompl n₀
    let T := (Finset.Icc (n₀ + 1) m).filter (fun x ↦ x ∉ A)
    have hTne : T.Nonempty :=
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hmA⟩⟩
    let q := T.min' hTne
    have hqT : q ∈ T := Finset.min'_mem T hTne
    rw [Finset.mem_filter, Finset.mem_Icc] at hqT
    have hprev : q - 1 ∈ A := by
      rcases eq_or_lt_of_le hqT.1.1 with hqeq | hqgt
      · exact (by omega : q - 1 = n₀).symm ▸ hn₀A
      · by_contra hpA
        have := Finset.min'_le T (q - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpA⟩)
        omega
    have hsucc_idx : blockIndexOf A q = blockIndexOf A (q - 1) + 1 := by
      have hqeq : q - 1 + 1 = q := by omega
      rw [← hqeq]
      exact blockIndexOf_succ_of_rightEndpoint hprev (hqeq.symm ▸ hqT.2)
    refine (Set.finite_lt_nat q).subset fun n ⟨hnA, hni⟩ ↦ ?_
    change n < q
    by_contra! hqn
    have h1 := blockIndexOf_mono A (by omega : n₀ ≤ q - 1)
    have h2 := blockIndexOf_mono A hqn
    omega
  · push Not at hne
    exact Set.finite_empty.subset fun n ⟨hnA, hni⟩ ↦ (hne n hnA hni).elim

theorem IsConditionallyDivergent.posBlockSet_finite {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (i : ℕ) : (posBlockSet a i).Finite := by
  change {n : ℕ | n ∈ posIndices a ∧ blockIndexOf (posIndices a) n = i}.Finite
  refine blockSet_finite_of_compl_infinite (fun N ↦ ?_) i
  obtain ⟨m, hmA, hmN⟩ := Set.infinite_iff_exists_gt.mp ha.negIndices_infinite N
  exact ⟨m, hmN, not_mem_posIndices_iff_mem_negIndices.mpr hmA⟩

theorem IsConditionallyDivergent.negBlockSet_finite {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (i : ℕ) : (negBlockSet a i).Finite := by
  change {n : ℕ | n ∈ negIndices a ∧ blockIndexOf (negIndices a) n = i}.Finite
  refine blockSet_finite_of_compl_infinite (fun N ↦ ?_) i
  obtain ⟨m, hmA, hmN⟩ := Set.infinite_iff_exists_gt.mp ha.posIndices_infinite N
  rw [mem_posIndices_iff] at hmA
  exact ⟨m, hmN, fun hmneg ↦ not_lt_of_ge (mem_negIndices_iff.mp hmneg) hmA⟩

end Papers.arxiv_2507_20062
