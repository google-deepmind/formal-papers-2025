module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Andrea Pietracaprina,
   Geppino Pucci, Francesco VisonÃ, "Fair Center Clustering in Sliding Windows",
   arXiv:2503.05260, https://arxiv.org/abs/2503.05260. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Topology.MetricSpace.Defs
public import PaperLib.Combinatorics.Matroid.BasisExchange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Fair Center Clustering in Sliding Windows

Formalizes Section 2 (`sec:prelim`) and the sliding-window and guess-grid primitives of
Section 3.1 (`sec-algorithm`) of Ceccarello, Pietracaprina, Pucci, and Visonà,
*"Fair Center Clustering in Sliding Windows"* (`arXiv:2503.05260`).

## Main definitions

* `Papers.arxiv_2503_05260.fairMatroid`: the partition matroid on a ground set with a coloring
  and per-color capacities, reusing `PaperLib`'s `Matroid.partitionMatroid`.
* `Papers.arxiv_2503_05260.IsFairSolution`: feasibility of a center set under `fairMatroid`.
* `Papers.arxiv_2503_05260.clusterRadius` and `optFairRadius` / `optFairRadiusReal`: cluster
  radius `r_C(W)` (built on `Cslib.Algorithms.Lean.KCenter.centerDist`) and optimal fair center
  radius `OPT_W`.
* `Papers.arxiv_2503_05260.HasDoublingDim` and `doublingDim`: doubling dimension of a finite
  metric subset `W`.
* `Papers.arxiv_2503_05260.window`, `ttl`, `expiredPoint`: sliding-window point indices and
  Time-To-Live.
* `Papers.arxiv_2503_05260.guessExponents` and `guessVal`: geometric guess grid `Γ`.

## Main results

* `fairMatroid_indep_finset_iff`, `fairMatroid_isBasis_finset_iff`: combinatorial
  characterizations of independence and maximal independence (bases) in the partition matroid.
* `exists_optFairSolution`, `optFairRadius_eq_coe`, `lt_optFairRadiusReal_of_pairwise_lt`:
  attainment of `OPT_W` and the packing lower bound (via
  `Cslib.Algorithms.Lean.KCenter.length_le_card_of_pairwise_lt`).
* `hasDoublingDim_doublingDim`, `doubling_packing_card_le`: attainment of `doublingDim` and
  the doubling packing bound `|Y| ≤ (4 R / ρ)^D`.
* `card_guessExponents_le`: upper bound `|Γ| ≤ log(Δ) / log(1 + β) + 3`.
-/

public section

namespace Papers.arxiv_2503_05260

open Cslib.Algorithms.Lean.KCenter

/-! ### Partition matroid and fair center feasibility -/

section PartitionMatroid

variable {V ι : Type*}

/-- The color class `{v | col v = i}` for a coloring `col : V → ι`. -/
@[nolint defsWithUnderscore]
def colorBlock (col : V → ι) (i : ι) : Set V :=
  {v | col v = i}

/-- Distinct color classes are pairwise disjoint. -/
theorem pairwise_disjoint_colorBlock (col : V → ι) :
    Pairwise (Function.onFun Disjoint (colorBlock col)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro v hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- The partition matroid on ground set `E` induced by coloring `col : V → ι` and per-color
capacities `cap : ι → ℕ`, built directly on `PaperLib`'s `Matroid.partitionMatroid`. -/
@[nolint defsWithUnderscore]
def fairMatroid (E : Set V) (col : V → ι) (cap : ι → ℕ) : Matroid V :=
  Matroid.partitionMatroid E (colorBlock col) cap (pairwise_disjoint_colorBlock col)

/-- Color classes cover the entire ambient type. -/
theorem subset_iUnion_colorBlock (E : Set V) (col : V → ι) :
    E ⊆ ⋃ i, colorBlock col i := by
  intro v _
  exact Set.mem_iUnion.mpr ⟨col v, rfl⟩

/-- Independence in `fairMatroid E col cap` reduces to `I ⊆ E` and colorwise capacity bounds. -/
theorem fairMatroid_indep_iff {E : Set V} {col : V → ι} {cap : ι → ℕ} {I : Set V} :
    (fairMatroid E col cap).Indep I ↔
      I ⊆ E ∧ ∀ i, (I ∩ colorBlock col i).encard ≤ cap i := by
  simpa [fairMatroid] using
    Matroid.partitionMatroid_indep_iff_of_subset (d := cap)
      (hP := pairwise_disjoint_colorBlock col) (subset_iUnion_colorBlock E col)

/-- A finite subset `C ⊆ W` is a feasible fair center solution for `(W, col, cap)` if it is
independent in `fairMatroid (W : Set V) col cap`. -/
@[nolint defsWithUnderscore]
def IsFairSolution (W : Finset V) (col : V → ι) (cap : ι → ℕ) (C : Finset V) : Prop :=
  (fairMatroid (W : Set V) col cap).Indep (C : Set V)

/-- Combinatorial characterization of `IsFairSolution` on `Finset`s. -/
theorem isFairSolution_iff [DecidableEq ι] {W C : Finset V} {col : V → ι} {cap : ι → ℕ} :
    IsFairSolution W col cap C ↔
      C ⊆ W ∧ ∀ i, (C.filter fun v ↦ col v = i).card ≤ cap i := by
  rw [IsFairSolution, fairMatroid_indep_iff, Finset.coe_subset]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hEq :
      ((C : Set V) ∩ colorBlock col i) =
        ((C.filter fun v ↦ col v = i : Finset V) : Set V) := by
    ext v
    simp [colorBlock]
  rw [hEq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Every feasible fair center solution has cardinality at most `∑ i, cap i`. -/
theorem isFairSolution_card_le [Fintype ι] {W C : Finset V} {col : V → ι} {cap : ι → ℕ}
    (hC : IsFairSolution W col cap C) : C.card ≤ ∑ i : ι, cap i := by
  classical
  rw [isFairSolution_iff] at hC
  have hsum : C.card = ∑ i : ι, (C.filter fun v ↦ col v = i).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  rw [hsum]
  exact Finset.sum_le_sum fun i _ ↦ hC.2 i

/-- The empty set is always a feasible fair center solution. -/
theorem isFairSolution_empty (W : Finset V) (col : V → ι) (cap : ι → ℕ) :
    IsFairSolution W col cap ∅ := by
  classical
  rw [isFairSolution_iff]
  exact ⟨Finset.empty_subset W, fun _ ↦ by simp⟩

/-- Any subset of a feasible fair center solution is feasible. -/
theorem IsFairSolution.subset {W C C' : Finset V} {col : V → ι} {cap : ι → ℕ}
    (hC : IsFairSolution W col cap C) (hsub : C' ⊆ C) : IsFairSolution W col cap C' :=
  Matroid.Indep.subset hC (Finset.coe_subset.mpr hsub)

/-- Feasibility transfers along enlargement of the ground set `W`. -/
theorem IsFairSolution.mono_ground {W W' C : Finset V} {col : V → ι} {cap : ι → ℕ}
    (hC : IsFairSolution W col cap C) (hW : W ⊆ W') : IsFairSolution W' col cap C := by
  classical
  rw [isFairSolution_iff] at hC ⊢
  exact ⟨hC.1.trans hW, hC.2⟩

/-- Any singleton `{v}` with `v ∈ W` is feasible when `0 < cap (col v)`. -/
theorem isFairSolution_singleton {W : Finset V} {col : V → ι} {cap : ι → ℕ} {v : V}
    (hv : v ∈ W) (hcap : 0 < cap (col v)) : IsFairSolution W col cap {v} := by
  classical
  rw [isFairSolution_iff]
  refine ⟨Finset.singleton_subset_iff.mpr hv, fun i ↦ ?_⟩
  by_cases hi : col v = i
  · subst hi
    simp only [Finset.filter_singleton, ite_true, Finset.card_singleton]
    exact Nat.succ_le_of_lt hcap
  · simp [Finset.filter_singleton, hi]

/-- Characterization of a maximal independent set (`Matroid.IsBasis`) of `fairMatroid` restricted
to a finite subset `U ⊆ W`. -/
theorem fairMatroid_isBasis_finset_iff [DecidableEq ι] {W U S : Finset V} {col : V → ι}
    {cap : ι → ℕ} (hUW : U ⊆ W) :
    (fairMatroid (W : Set V) col cap).IsBasis (S : Set V) (U : Set V) ↔
      S ⊆ U ∧ ∀ i, (S.filter fun v ↦ col v = i).card =
        min (cap i) (U.filter fun v ↦ col v = i).card := by
  classical
  rw [Matroid.isBasis_iff]
  constructor
  · rintro ⟨hInd, hSU_set, hMax⟩
    have hSU : S ⊆ U := Finset.coe_subset.mp hSU_set
    have hSol : IsFairSolution W col cap S := hInd
    rw [isFairSolution_iff] at hSol
    refine ⟨hSU, fun i ↦ le_antisymm
      (le_min (hSol.2 i) (Finset.card_le_card (Finset.filter_subset_filter _ hSU))) ?_⟩
    by_contra hlt
    push Not at hlt
    have hlt_cap : (S.filter fun v ↦ col v = i).card < cap i :=
      lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_U : (S.filter fun v ↦ col v = i).card < (U.filter fun v ↦ col v = i).card :=
      lt_of_lt_of_le hlt (min_le_right _ _)
    have hssub : (S.filter fun v ↦ col v = i) ⊂ (U.filter fun v ↦ col v = i) :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter _ hSU, fun heq ↦ hlt_U.ne (congrArg Finset.card heq)⟩
    obtain ⟨x, hxU, hxS⟩ := Finset.exists_of_ssubset hssub
    have hxU_mem : x ∈ U := (Finset.mem_filter.mp hxU).1
    have hx_col : col x = i := (Finset.mem_filter.mp hxU).2
    have hx_notS : x ∉ S := fun h ↦ hxS (Finset.mem_filter.mpr ⟨h, hx_col⟩)
    have hInsInd : IsFairSolution W col cap (insert x S) := by
      rw [isFairSolution_iff]
      refine ⟨Finset.insert_subset (hUW hxU_mem) (hSU.trans hUW), fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj
        rw [Finset.filter_insert]
        simp only [hx_col, ↓reduceIte, Finset.card_insert_of_notMem hxS]
        exact Nat.succ_le_of_lt hlt_cap
      · rw [Finset.filter_insert]
        have hne : col x ≠ j := fun h ↦ hj (h.symm.trans hx_col)
        simp only [hne, ↓reduceIte]
        exact hSol.2 j
    have hEq := hMax (insert x S : Finset V) hInsInd (by simp) (by
      rw [Finset.coe_insert]
      exact Set.insert_subset hxU_mem hSU_set)
    have hx_in_S : x ∈ (S : Set V) := by
      rw [hEq]
      exact Finset.mem_coe.mpr (Finset.mem_insert_self x S)
    exact hx_notS hx_in_S
  · rintro ⟨hSU, hCard⟩
    have hInd : (fairMatroid (W : Set V) col cap).Indep (S : Set V) := by
      change IsFairSolution W col cap S
      rw [isFairSolution_iff]
      exact ⟨hSU.trans hUW, fun i ↦ (hCard i).le.trans (min_le_left _ _)⟩
    refine ⟨hInd, Finset.coe_subset.mpr hSU, fun T hTInd hST hTU ↦ ?_⟩
    have hTfin : T.Finite := (Finset.finite_toSet U).subset hTU
    let Tf : Finset V := hTfin.toFinset
    have hTf_coe : (Tf : Set V) = T := Set.Finite.coe_toFinset hTfin
    have hSTf : S ⊆ Tf := Finset.coe_subset.mp (by rw [hTf_coe]; exact hST)
    have hTfU : Tf ⊆ U := Finset.coe_subset.mp (by rw [hTf_coe]; exact hTU)
    have hTfInd : IsFairSolution W col cap Tf := by
      rw [IsFairSolution, hTf_coe]; exact hTInd
    rw [isFairSolution_iff] at hTfInd
    have hST_eq : S = Tf := by
      refine Finset.eq_of_subset_of_card_le hSTf ?_
      by_contra hlt
      push Not at hlt
      have hssub : S ⊂ Tf := Finset.ssubset_iff_subset_ne.mpr
        ⟨hSTf, fun heq ↦ hlt.ne (congrArg Finset.card heq)⟩
      obtain ⟨x, hxTf, hxS⟩ := Finset.exists_of_ssubset hssub
      let i := col x
      have hSfilt_sub : (S.filter fun v ↦ col v = i) ⊂ (Tf.filter fun v ↦ col v = i) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset_filter _ hSTf, fun heq ↦ ?_⟩
        have hxInTf : x ∈ Tf.filter fun v ↦ col v = i := Finset.mem_filter.mpr ⟨hxTf, rfl⟩
        rw [← heq] at hxInTf
        exact hxS (Finset.mem_filter.mp hxInTf).1
      have hlt_filt : (S.filter fun v ↦ col v = i).card < (Tf.filter fun v ↦ col v = i).card :=
        Finset.card_lt_card hSfilt_sub
      have hle_min : (Tf.filter fun v ↦ col v = i).card ≤
          min (cap i) (U.filter fun v ↦ col v = i).card :=
        le_min (hTfInd.2 i) (Finset.card_le_card (Finset.filter_subset_filter _ hTfU))
      rw [hCard i] at hlt_filt
      exact hlt_filt.not_ge hle_min
    rw [← hTf_coe, hST_eq]

end PartitionMatroid

/-! ### Cluster radius and optimal fair center radius -/

section FairCenterRadius

variable {V ι : Type*}

/-- The clustering radius `r_C(W) = max_{p ∈ W} d(p, C)` in `WithTop ℝ`, reusing
`Cslib.Algorithms.Lean.KCenter.centerDist`. Equals `⊤` when `W` is nonempty and `C = ∅`, and `0`
when `W = ∅`. -/
@[nolint defsWithUnderscore]
noncomputable def clusterRadius (d : V → V → ℝ) (W C : Finset V) : WithTop ℝ :=
  if hW : W.Nonempty then W.sup' hW (centerDist d C) else (0 : ℝ)

/-- Characterization of `clusterRadius d W C ≤ r` on nonempty `W`. -/
theorem clusterRadius_le_coe_iff {d : V → V → ℝ} {W C : Finset V} (hW : W.Nonempty) {r : ℝ} :
    clusterRadius d W C ≤ (r : WithTop ℝ) ↔ ∀ p ∈ W, ∃ c ∈ C, d p c ≤ r := by
  simp only [clusterRadius, hW, ↓reduceDIte, Finset.sup'_le_iff, centerDist_le_coe_iff]

/-- Every point `p ∈ W` has `centerDist d C p ≤ clusterRadius d W C`. -/
theorem centerDist_le_clusterRadius {d : V → V → ℝ} {W C : Finset V} {p : V} (hp : p ∈ W) :
    centerDist d C p ≤ clusterRadius d W C := by
  have hW : W.Nonempty := ⟨p, hp⟩
  simp only [clusterRadius, hW, ↓reduceDIte]
  exact Finset.le_sup' (centerDist d C) hp

/-- Adding centers never increases `clusterRadius`. -/
theorem clusterRadius_anti_centers {d : V → V → ℝ} {W C₁ C₂ : Finset V} (hC : C₁ ⊆ C₂) :
    clusterRadius d W C₂ ≤ clusterRadius d W C₁ := by
  by_cases hW : W.Nonempty
  · simp only [clusterRadius, hW, ↓reduceDIte, Finset.sup'_le_iff]
    intro p hp
    exact (centerDist_anti hC p).trans (Finset.le_sup' (centerDist d C₁) hp)
  · simp [clusterRadius, hW]

/-- Shrinking the point set `W` never increases `clusterRadius` (when `W₁` is nonempty). -/
theorem clusterRadius_mono_points {d : V → V → ℝ} {W₁ W₂ C : Finset V} (hW₁ : W₁.Nonempty)
    (hsub : W₁ ⊆ W₂) : clusterRadius d W₁ C ≤ clusterRadius d W₂ C := by
  have hW₂ : W₂.Nonempty := hW₁.mono hsub
  simp only [clusterRadius, hW₁, hW₂, ↓reduceDIte, Finset.sup'_le_iff]
  intro p hp
  exact Finset.le_sup' (centerDist d C) (hsub hp)

/-- Any nonempty center set `C` gives a finite `clusterRadius d W C < ⊤`. -/
theorem clusterRadius_lt_top {d : V → V → ℝ} {W C : Finset V} (hC : C.Nonempty) :
    clusterRadius d W C < ⊤ := by
  by_cases hW : W.Nonempty
  · obtain ⟨c, hc⟩ := hC
    simp only [clusterRadius, hW, ↓reduceDIte, Finset.sup'_lt_iff]
    intro p _
    exact (centerDist_le_of_mem hc).trans_lt (WithTop.coe_lt_top _)
  · simp [clusterRadius, hW]

/-- On a finite nonempty type with `W = Finset.univ`, `clusterRadius` coincides with
`Cslib.Algorithms.Lean.KCenter.radius`. -/
theorem clusterRadius_univ_eq_radius [Fintype V] [Nonempty V] (d : V → V → ℝ) (C : Finset V) :
    clusterRadius d Finset.univ C = radius d C := by
  simp [clusterRadius, radius, Finset.univ_nonempty]

/-- Optimal fair center radius `OPT_W` in `WithTop ℝ`, minimized over all feasible fair center
solutions `C ⊆ W`. -/
@[nolint defsWithUnderscore]
noncomputable def optFairRadius (d : V → V → ℝ) (W : Finset V) (col : V → ι)
    (cap : ι → ℕ) : WithTop ℝ := by
  classical
  exact (W.powerset.filter fun C ↦ IsFairSolution W col cap C).inf (clusterRadius d W)

/-- Every feasible fair center solution has radius at least `optFairRadius`. -/
theorem optFairRadius_le_clusterRadius {d : V → V → ℝ} {W C : Finset V} {col : V → ι}
    {cap : ι → ℕ} (hC : IsFairSolution W col cap C) :
    optFairRadius d W col cap ≤ clusterRadius d W C := by
  classical
  have hCW : C ⊆ W := (isFairSolution_iff.mp hC).1
  exact Finset.inf_le (f := clusterRadius d W)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCW, hC⟩)

/-- Some feasible fair center solution `C ⊆ W` attains `optFairRadius d W col cap`. -/
theorem exists_optFairSolution (d : V → V → ℝ) (W : Finset V) (col : V → ι) (cap : ι → ℕ) :
    ∃ C : Finset V, IsFairSolution W col cap C ∧
      clusterRadius d W C = optFairRadius d W col cap := by
  classical
  have hne : (W.powerset.filter fun C ↦ IsFairSolution W col cap C).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset W),
      isFairSolution_empty W col cap⟩⟩
  obtain ⟨C, hCmem, hCeq⟩ := Finset.exists_mem_eq_inf _ hne (clusterRadius d W)
  exact ⟨C, (Finset.mem_filter.mp hCmem).2, hCeq.symm⟩

/-- Upper bound characterization of `optFairRadius`. -/
theorem optFairRadius_le_iff {d : V → V → ℝ} {W : Finset V} {col : V → ι} {cap : ι → ℕ}
    {r : WithTop ℝ} :
    optFairRadius d W col cap ≤ r ↔
      ∃ C : Finset V, IsFairSolution W col cap C ∧ clusterRadius d W C ≤ r := by
  constructor
  · intro h
    obtain ⟨C, hC, hEq⟩ := exists_optFairSolution d W col cap
    exact ⟨C, hC, hEq ▸ h⟩
  · rintro ⟨C, hC, hle⟩
    exact (optFairRadius_le_clusterRadius hC).trans hle

/-- When `W` is nonempty and all color capacities are positive, `optFairRadius` is finite. -/
theorem optFairRadius_lt_top {d : V → V → ℝ} {W : Finset V} {col : V → ι} {cap : ι → ℕ}
    (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) : optFairRadius d W col cap < ⊤ := by
  obtain ⟨w, hw⟩ := hW
  exact (optFairRadius_le_clusterRadius
    (isFairSolution_singleton hw (hcap (col w)))).trans_lt
      (clusterRadius_lt_top (Finset.singleton_nonempty w))

/-- Real-valued optimal fair center radius `OPT_W : ℝ` (equals `(optFairRadius ...).untop` whenever
`W` is nonempty and `∀ i, 0 < cap i`). -/
@[nolint defsWithUnderscore]
noncomputable def optFairRadiusReal (d : V → V → ℝ) (W : Finset V) (col : V → ι)
    (cap : ι → ℕ) : ℝ :=
  (optFairRadius d W col cap).untopD 0

/-- Coercion bridge between `optFairRadiusReal` and `optFairRadius`. -/
theorem optFairRadius_eq_coe {d : V → V → ℝ} {W : Finset V} {col : V → ι} {cap : ι → ℕ}
    (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) :
    optFairRadius d W col cap = (optFairRadiusReal d W col cap : WithTop ℝ) := by
  rw [optFairRadiusReal]
  have hlt := (optFairRadius_lt_top (d := d) (col := col) hW hcap).ne
  cases h : optFairRadius d W col cap with
  | top => exact absurd h hlt
  | coe r => rfl

/-- Attainment of `optFairRadiusReal` by a nonempty feasible fair center solution. -/
theorem exists_optFairSolution_real {d : V → V → ℝ} {W : Finset V} {col : V → ι} {cap : ι → ℕ}
    (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) :
    ∃ C : Finset V, IsFairSolution W col cap C ∧ C.Nonempty ∧
      clusterRadius d W C = (optFairRadiusReal d W col cap : WithTop ℝ) := by
  obtain ⟨C, hC, hEq⟩ := exists_optFairSolution d W col cap
  rw [optFairRadius_eq_coe hW hcap] at hEq
  have hCne : C.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    subst hEmpty
    obtain ⟨w, hw⟩ := hW
    have htop : clusterRadius d W ∅ = ⊤ :=
      top_unique ((centerDist_empty d w).symm.le.trans (centerDist_le_clusterRadius hw))
    rw [htop] at hEq
    exact WithTop.top_ne_coe hEq
  exact ⟨C, hC, hCne, hEq⟩

/-- Nonnegativity of `optFairRadiusReal` for a nonnegative distance `d`. -/
theorem optFairRadiusReal_nonneg {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) {W : Finset V}
    {col : V → ι} {cap : ι → ℕ} (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) :
    0 ≤ optFairRadiusReal d W col cap := by
  obtain ⟨C, _, _, hEq⟩ := exists_optFairSolution_real (d := d) (col := col) hW hcap
  have ⟨w, hw⟩ := hW
  obtain ⟨c, _, hwc⟩ := (clusterRadius_le_coe_iff hW).mp hEq.le w hw
  exact (hd w c).trans hwc

/-- `optFairRadiusReal` is attained as a pairwise distance `d p c` for some `p, c ∈ W`. -/
theorem optFairRadiusReal_exists_dist {d : V → V → ℝ}
    {W : Finset V} {col : V → ι} {cap : ι → ℕ} (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i) :
    ∃ p ∈ W, ∃ c ∈ W, d p c = optFairRadiusReal d W col cap := by
  obtain ⟨C, hC, hCne, hEq⟩ := exists_optFairSolution_real (d := d) (col := col) hW hcap
  have hCW : C ⊆ W := by classical exact (isFairSolution_iff.mp hC).1
  simp only [clusterRadius, hW, ↓reduceDIte] at hEq
  obtain ⟨p, hpW, hpEq⟩ := Finset.exists_mem_eq_sup' hW (centerDist d C)
  rw [hpEq] at hEq
  obtain ⟨c, hcC, hcEq⟩ := Finset.exists_mem_eq_inf C hCne (fun c ↦ (d p c : WithTop ℝ))
  have hpc : (d p c : WithTop ℝ) = (optFairRadiusReal d W col cap : WithTop ℝ) := by
    simpa [centerDist] using hcEq.symm.trans hEq
  exact ⟨p, hpW, c, hCW hcC, WithTop.coe_injective hpc⟩

/-- **Packing lower bound on `OPT_W`**: if `M` is a list of more than `k = ∑ i, cap i` points of
`W` that are pairwise farther than `2 * r` apart, then `r < optFairRadiusReal d W col cap`.
Directly reuses `Cslib.Algorithms.Lean.KCenter.length_le_card_of_pairwise_lt`. -/
theorem lt_optFairRadiusReal_of_pairwise_lt [Fintype ι] {d : V → V → ℝ}
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {W : Finset V} {col : V → ι} {cap : ι → ℕ} (hW : W.Nonempty) (hcap : ∀ i, 0 < cap i)
    {r : ℝ} {M : List V} (hMW : ∀ v ∈ M, v ∈ W)
    (hM : M.Pairwise fun a b ↦ 2 * r < d a b) (hk : ∑ i : ι, cap i < M.length) :
    r < optFairRadiusReal d W col cap := by
  by_contra hle
  push Not at hle
  obtain ⟨C, hC, _, hEq⟩ := exists_optFairSolution_real hW hcap
  have hcov : ∀ v ∈ M, ∃ c ∈ C, d v c ≤ r := by
    intro v hv
    obtain ⟨c, hc, hvc⟩ := (clusterRadius_le_coe_iff hW).mp hEq.le v (hMW v hv)
    exact ⟨c, hc, hvc.trans hle⟩
  have hlen := length_le_card_of_pairwise_lt hsymm htri hcov hM
  have hCcard := isFairSolution_card_le hC
  omega

end FairCenterRadius

/-! ### Doubling dimension and doubling packing bound -/

section DoublingDimension

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite subset `W` has doubling dimension at most `D ≥ 0` if every closed ball `B_W(x, r)`
(`x ∈ W`, `r > 0`) is covered by at most `2 ^ D` closed balls of radius `r / 2` centered in `W`. -/
@[nolint defsWithUnderscore]
def HasDoublingDim (W : Finset X) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ x ∈ W, ∀ r : ℝ, 0 < r →
    ∃ C : Finset X, C ⊆ W ∧ (C.card : ℝ) ≤ (2 : ℝ) ^ D ∧
      ∀ p ∈ W, dist x p ≤ r → ∃ c ∈ C, dist c p ≤ r / 2

/-- Characterization of `HasDoublingDim W D`. -/
theorem hasDoublingDim_iff {W : Finset X} {D : ℝ} :
    HasDoublingDim W D ↔
      0 ≤ D ∧ ∀ x ∈ W, ∀ r : ℝ, 0 < r →
        ∃ C : Finset X, C ⊆ W ∧ (C.card : ℝ) ≤ (2 : ℝ) ^ D ∧
          ∀ p ∈ W, dist x p ≤ r → ∃ c ∈ C, dist c p ≤ r / 2 := by
  rfl

/-- `HasDoublingDim` is monotone in `D`. -/
theorem HasDoublingDim.mono {W : Finset X} {D₁ D₂ : ℝ} (h : HasDoublingDim W D₁) (hle : D₁ ≤ D₂) :
    HasDoublingDim W D₂ := by
  refine ⟨h.1.trans hle, fun x hx r hr ↦ ?_⟩
  obtain ⟨C, hCW, hcard, hcov⟩ := h.2 x hx r hr
  exact ⟨C, hCW, hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle), hcov⟩

/-- Every finite set `W` has finite doubling dimension (bounded by `log₂(max 1 |W|)`). -/
theorem exists_hasDoublingDim (W : Finset X) : ∃ D : ℝ, HasDoublingDim W D := by
  refine ⟨Real.log (max 1 (W.card : ℝ)) / Real.log 2, ?_, fun x _ r hr ↦ ?_⟩
  · exact div_nonneg (Real.log_nonneg (le_max_left 1 _)) (Real.log_nonneg (by norm_num))
  · refine ⟨W, Finset.Subset.rfl, ?_, fun p hp _ ↦ ⟨p, hp, by simp; linarith⟩⟩
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hmax : (0 : ℝ) < max 1 (W.card : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log hmax]
    exact le_max_right 1 _

/-- The doubling dimension `D_W` of a finite metric subset `W`, defined as the infimum of all
valid `D ≥ 0` satisfying `HasDoublingDim W D`. -/
@[nolint defsWithUnderscore]
noncomputable def doublingDim (W : Finset X) : ℝ :=
  sInf {D : ℝ | HasDoublingDim W D}

/-- `doublingDim W` is nonnegative. -/
theorem doublingDim_nonneg (W : Finset X) : 0 ≤ doublingDim W :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- `doublingDim W` is bounded above by any valid `D` satisfying `HasDoublingDim W D`. -/
theorem doublingDim_le {W : Finset X} {D : ℝ} (h : HasDoublingDim W D) : doublingDim W ≤ D :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ h

/-- The infimum `doublingDim W` is attained: every finite subset `W` satisfies
`HasDoublingDim W (doublingDim W)`. -/
theorem hasDoublingDim_doublingDim (W : Finset X) : HasDoublingDim W (doublingDim W) := by
  refine ⟨doublingDim_nonneg W, fun x hx r hr ↦ ?_⟩
  let S : Finset (Finset X) :=
    W.powerset.filter fun C ↦ ∀ p ∈ W, dist x p ≤ r → ∃ c ∈ C, dist c p ≤ r / 2
  have hSne : S.Nonempty := by
    refine ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      fun p hp _ ↦ ⟨p, hp, by simp; linarith⟩⟩⟩
  obtain ⟨C₀, hC₀mem, hC₀min⟩ := Finset.exists_min_image S Finset.card hSne
  have hC₀sub : C₀ ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₀mem).1
  have hC₀cov : ∀ p ∈ W, dist x p ≤ r → ∃ c ∈ C₀, dist c p ≤ r / 2 :=
    (Finset.mem_filter.mp hC₀mem).2
  refine ⟨C₀, hC₀sub, ?_, hC₀cov⟩
  have hbound : ∀ D ∈ {D : ℝ | HasDoublingDim W D}, (C₀.card : ℝ) ≤ (2 : ℝ) ^ D := by
    intro D hD
    obtain ⟨C, hCW, hCcard, hCcov⟩ := hD.2 x hx r hr
    have hCmem : C ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCW, hCcov⟩
    exact (Nat.cast_le.mpr (hC₀min C hCmem)).trans hCcard
  have hne : ({D : ℝ | HasDoublingDim W D}).Nonempty := exists_hasDoublingDim W
  have hbdd : BddBelow {D : ℝ | HasDoublingDim W D} := ⟨0, fun _ h ↦ h.1⟩
  by_contra hlt
  push Not at hlt
  have hcont : Continuous fun D : ℝ ↦ (2 : ℝ) ^ D :=
    continuous_const.rpow continuous_id fun _ ↦ Or.inl (by norm_num)
  have hopen : IsOpen {D : ℝ | (2 : ℝ) ^ D < (C₀.card : ℝ)} :=
    isOpen_lt hcont continuous_const
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen (doublingDim W) hlt
  obtain ⟨D, hDmem, hDlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (doublingDim W) hεpos)
  have hDge : doublingDim W ≤ D := csInf_le hbdd hDmem
  have hDball : D ∈ Metric.ball (doublingDim W) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hDge)]
    linarith
  exact (hball hDball).not_ge (hbound D hDmem)

/-- Iterated doubling covering: if `HasDoublingDim W D`, every ball `B_W(x, r)` (`x ∈ W`, `r > 0`)
is covered by at most `(2 ^ m) ^ D` balls of radius `r / 2 ^ m` centered in `W`. -/
theorem doubling_iterated_cover {W : Finset X} {D : ℝ} (hD : HasDoublingDim W D)
    {x : X} (hx : x ∈ W) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ C : Finset X, C ⊆ W ∧ (C.card : ℝ) ≤ ((2 : ℝ) ^ m) ^ D ∧
      ∀ p ∈ W, dist x p ≤ r → ∃ c ∈ C, dist c p ≤ r / (2 : ℝ) ^ m := by
  classical
  induction m with
  | zero =>
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, fun p _ hxp ↦ ⟨x, by simp, by simpa⟩⟩
  | succ m ih =>
    obtain ⟨C, hCW, hCcard, hCcov⟩ := ih
    have hrm : 0 < r / (2 : ℝ) ^ m := div_pos hr (by positivity)
    have hstep : ∀ c : X, ∃ F : Finset X,
        (c ∈ W → F ⊆ W ∧ (F.card : ℝ) ≤ (2 : ℝ) ^ D ∧
          ∀ p ∈ W, dist c p ≤ r / (2 : ℝ) ^ m → ∃ z ∈ F, dist z p ≤ r / (2 : ℝ) ^ m / 2) := by
      intro c
      by_cases hc : c ∈ W
      · obtain ⟨F, hFW, hFcard, hFcov⟩ := hD.2 c hc (r / (2 : ℝ) ^ m) hrm
        exact ⟨F, fun _ ↦ ⟨hFW, hFcard, hFcov⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hc⟩
    choose F hF using hstep
    refine ⟨C.biUnion F, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨c, hcC, hzF⟩ := Finset.mem_biUnion.mp hz
      exact (hF c (hCW hcC)).1 hzF
    · have hcard_union : ((C.biUnion F).card : ℝ) ≤ ∑ c ∈ C, ((F c).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hsum_le : ∑ c ∈ C, ((F c).card : ℝ) ≤ ∑ _c ∈ C, (2 : ℝ) ^ D :=
        Finset.sum_le_sum fun c hcC ↦ (hF c (hCW hcC)).2.1
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hmul : (C.card : ℝ) * (2 : ℝ) ^ D ≤ ((2 : ℝ) ^ m) ^ D * (2 : ℝ) ^ D :=
        mul_le_mul_of_nonneg_right hCcard (by positivity)
      have hpow : ((2 : ℝ) ^ m) ^ D * (2 : ℝ) ^ D = ((2 : ℝ) ^ (m + 1)) ^ D := by
        rw [← Real.mul_rpow (by positivity) (by positivity), pow_succ]
      exact (hcard_union.trans hsum_le).trans (hmul.trans hpow.le)
    · intro p hpW hxp
      obtain ⟨c, hcC, hcp⟩ := hCcov p hpW hxp
      obtain ⟨z, hzF, hzp⟩ := (hF c (hCW hcC)).2.2 p hpW hcp
      refine ⟨z, Finset.mem_biUnion.mpr ⟨c, hcC, hzF⟩, ?_⟩
      rwa [div_div, ← pow_succ] at hzp

/-- **Doubling packing lemma**: in a finite metric set `W` with `HasDoublingDim W D`, any subset
`Y ⊆ W` contained in `B_W(x, R)` (`x ∈ W`, `R > 0`) whose distinct elements are pairwise farther
than `ρ > 0` apart (with `1 ≤ 2 * R / ρ`) has cardinality at most `(4 * R / ρ) ^ D`. -/
theorem doubling_packing_card_le {W Y : Finset X} {D : ℝ} (hD : HasDoublingDim W D)
    (hYW : Y ⊆ W) {x : X} (hx : x ∈ W) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hRatio : 1 ≤ 2 * R / ρ) (hBall : ∀ y ∈ Y, dist x y ≤ R)
    (hSep : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → ρ < dist y₁ y₂) :
    (Y.card : ℝ) ≤ (4 * R / ρ) ^ D := by
  classical
  have h2R_pos : 0 < 2 * R / ρ := lt_of_lt_of_le zero_lt_one hRatio
  -- Choose the smallest `m : ℕ` such that `2 * R / ρ ≤ 2 ^ m`.
  have hex : ∃ m : ℕ, 2 * R / ρ ≤ (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * R / ρ)
    refine ⟨m, hm.le.trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  let m : ℕ := Nat.find hex
  have hm_ge : 2 * R / ρ ≤ (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_lt : ((2 : ℝ) ^ m) ≤ 4 * R / ρ := by
    have h4 : 4 * R / ρ = 2 * (2 * R / ρ) := by ring
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, pow_zero, h4]
      linarith
    · have hprev : ¬ (2 * R / ρ ≤ (2 : ℝ) ^ (m - 1)) :=
        Nat.find_min hex (Nat.sub_lt hmpos Nat.zero_lt_one)
      push Not at hprev
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hmpos]
        rw [pow_succ, mul_comm]
      rw [hpow, h4]
      linarith
  obtain ⟨C, _, hCcard, hCcov⟩ := doubling_iterated_cover hD hx hR m
  -- Map each `y ∈ Y` to a covering center `c ∈ C` with `dist c y ≤ R / 2 ^ m ≤ ρ / 2`.
  have hYcov : ∀ y : Y, ∃ c ∈ C, dist c y.1 ≤ R / (2 : ℝ) ^ m := fun y ↦
    hCcov y.1 (hYW y.2) (hBall y.1 y.2)
  choose f hfC hfd using hYcov
  have hrad : R / (2 : ℝ) ^ m ≤ ρ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_right hm_ge hρ.le
    rw [div_mul_cancel₀ _ hρ.ne'] at hmul
    linarith
  have hfinj : Function.Injective f := by
    intro y₁ y₂ hEq
    by_contra hne
    have hval_ne : y₁.1 ≠ y₂.1 := fun h ↦ hne (Subtype.ext h)
    have hgt : ρ < dist y₁.1 y₂.1 := hSep y₁.1 y₁.2 y₂.1 y₂.2 hval_ne
    have htri : dist y₁.1 y₂.1 ≤ dist y₁.1 (f y₁) + dist (f y₁) y₂.1 := dist_triangle _ _ _
    have hd1 : dist y₁.1 (f y₁) ≤ ρ / 2 := by rw [dist_comm]; exact (hfd y₁).trans hrad
    have hd2 : dist (f y₁) y₂.1 ≤ ρ / 2 := by rw [hEq]; exact (hfd y₂).trans hrad
    linarith
  have hYleC : Y.card ≤ C.card := by
    have h1 : Fintype.card Y ≤ Fintype.card C :=
      Fintype.card_le_of_injective (fun y ↦ ⟨f y, hfC y⟩)
        (fun _ _ h ↦ hfinj (congrArg Subtype.val h))
    simpa only [Fintype.card_coe] using h1
  calc
    (Y.card : ℝ) ≤ (C.card : ℝ) := Nat.cast_le.mpr hYleC
    _ ≤ ((2 : ℝ) ^ m) ^ D := hCcard
    _ ≤ (4 * R / ρ) ^ D := Real.rpow_le_rpow (by positivity) hm_lt hD.1

end DoublingDimension

/-! ### Sliding windows, Time-To-Live, and geometric guess grid -/

section SlidingWindow

/-- The sliding window `W_t` of size `n` at discrete time `t`, represented as the `Finset` of
active arrival timestamps `{s | t - n < s ∧ s ≤ t}`. -/
@[nolint defsWithUnderscore]
def window (n t : ℕ) : Finset ℕ :=
  Finset.Ioc (t - n) t

/-- Membership characterization for `window n t`. -/
theorem mem_window_iff {n t s : ℕ} : s ∈ window n t ↔ t - n < s ∧ s ≤ t :=
  Finset.mem_Ioc

/-- Every element of `window n t` has positive arrival time `1 ≤ s`. -/
theorem pos_of_mem_window {n t s : ℕ} (hs : s ∈ window n t) : 0 < s := by
  rw [mem_window_iff] at hs
  omega

/-- For `n > 0` and `t > 0`, `t ∈ window n t`. -/
theorem self_mem_window {n t : ℕ} (hn : 0 < n) (ht : 0 < t) : t ∈ window n t := by
  rw [mem_window_iff]
  omega

/-- For `n > 0` and `t > 0`, `window n t` is nonempty. -/
theorem window_nonempty {n t : ℕ} (hn : 0 < n) (ht : 0 < t) : (window n t).Nonempty :=
  ⟨t, self_mem_window hn ht⟩

/-- At `t = 0`, `window n 0 = ∅`. -/
@[simp] theorem window_zero (n : ℕ) : window n 0 = ∅ := by
  ext s
  simp [window]

/-- The point expiring when arrival `t + 1` occurs (equals `0`, which is never in `window n t`,
when `t + 1 ≤ n`). -/
@[expose, nolint defsWithUnderscore] def expiredPoint (n t : ℕ) : ℕ :=
  t - n

/-- No stream point expires while `t ≤ n`. -/
theorem expiredPoint_eq_zero_of_le {n t : ℕ} (h : t ≤ n) : expiredPoint n t = 0 :=
  Nat.sub_eq_zero_of_le h

/-- At arrival `n + m`, the expiring point is `m`. -/
theorem expiredPoint_add_left (n m : ℕ) : expiredPoint n (n + m) = m :=
  Nat.add_sub_cancel_left n m

/-- If `t ≤ n + m`, the expiring point at time `t` is at most `m`. -/
theorem expiredPoint_le_of_le_add {n t m : ℕ} (h : t ≤ n + m) : expiredPoint n t ≤ m :=
  Nat.sub_le_of_le_add (by omega)

/-- Sliding-window one-step recurrence for `n > 0`. -/
theorem window_succ {n : ℕ} (hn : 0 < n) (t : ℕ) :
    window n (t + 1) = insert (t + 1) ((window n t).erase (expiredPoint n (t + 1))) := by
  ext s
  simp only [window, expiredPoint, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_erase]
  omega

/-- Every point in `window n (t + 1)` has arrival time strictly greater than
`expiredPoint n (t + 1)`. -/
theorem expiredPoint_lt_of_mem_window_succ {n t q : ℕ} (hq : q ∈ window n (t + 1)) :
    expiredPoint n (t + 1) < q := by
  rw [mem_window_iff] at hq
  exact hq.1

/-- Any point `q ∈ window n (t + 1)` with `q ≤ t` already belonged to `window n t`. -/
theorem mem_window_of_mem_window_succ {n t q : ℕ} (hq : q ∈ window n (t + 1)) (hqt : q ≤ t) :
    q ∈ window n t := by
  rw [mem_window_iff] at hq ⊢
  omega

/-- Time-To-Live `TTL_t(s) = max(0, n - (t - s))` for an arrival `s ≤ t`. -/
@[nolint defsWithUnderscore]
def ttl (n t s : ℕ) : ℕ :=
  if s ≤ t then n - (t - s) else 0

/-- An arrival `s` lies in `window n t` iff `0 < ttl n t s` (and `0 < s`). -/
theorem mem_window_iff_ttl_pos {n t s : ℕ} (hs : 0 < s) :
    s ∈ window n t ↔ 0 < ttl n t s := by
  simp only [window, Finset.mem_Ioc, ttl]
  split_ifs <;> omega

/-- On active points `s₁, s₂ ∈ window n t`, `TTL` strictly preserves arrival-time order. -/
theorem ttl_lt_ttl_iff {n t s₁ s₂ : ℕ} (h₁ : s₁ ∈ window n t) (h₂ : s₂ ∈ window n t) :
    ttl n t s₁ < ttl n t s₂ ↔ s₁ < s₂ := by
  rw [mem_window_iff] at h₁ h₂
  simp only [ttl, h₁.2, h₂.2, ↓reduceIte]
  omega

/-- On active points `s₁, s₂ ∈ window n t`, `TTL` preserves `≤` on arrival times. -/
theorem ttl_le_ttl_iff {n t s₁ s₂ : ℕ} (h₁ : s₁ ∈ window n t) (h₂ : s₂ ∈ window n t) :
    ttl n t s₁ ≤ ttl n t s₂ ↔ s₁ ≤ s₂ := by
  rw [mem_window_iff] at h₁ h₂
  simp only [ttl, h₁.2, h₂.2, ↓reduceIte]
  omega

end SlidingWindow

section GuessGrid

/-- Minimum exponent `⌊log_{1+β}(d_min)⌋` in the geometric guess grid `Γ`. -/
@[nolint defsWithUnderscore]
noncomputable def minExp (dmin β : ℝ) : ℤ :=
  ⌊Real.log dmin / Real.log (1 + β)⌋

/-- Maximum exponent `⌈log_{1+β}(d_max)⌉` in the geometric guess grid `Γ`. -/
@[nolint defsWithUnderscore]
noncomputable def maxExp (dmax β : ℝ) : ℤ :=
  ⌈Real.log dmax / Real.log (1 + β)⌉

/-- The finite set of integer exponents indexing the geometric guess grid `Γ`. -/
@[nolint defsWithUnderscore]
noncomputable def guessExponents (dmin dmax β : ℝ) : Finset ℤ :=
  Finset.Icc (minExp dmin β) (maxExp dmax β)

/-- Membership characterization for `guessExponents dmin dmax β`. -/
theorem mem_guessExponents_iff {dmin dmax β : ℝ} {i : ℤ} :
    i ∈ guessExponents dmin dmax β ↔ minExp dmin β ≤ i ∧ i ≤ maxExp dmax β :=
  Finset.mem_Icc

/-- The geometric guess value `(1 + β) ^ i` for `i : ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def guessVal (β : ℝ) (i : ℤ) : ℝ :=
  (1 + β) ^ i

/-- Every guess value is strictly positive for `β > 0`. -/
theorem guessVal_pos {β : ℝ} (hβ : 0 < β) (i : ℤ) : 0 < guessVal β i :=
  zpow_pos (by linarith) i

/-- The `0`-th guess value is `1`. -/
@[simp] theorem guessVal_zero (β : ℝ) : guessVal β 0 = 1 := by
  simp [guessVal]

/-- `guessVal β` is strictly increasing for `β > 0`. -/
theorem guessVal_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (guessVal β) := by
  intro i j hij
  exact zpow_lt_zpow_right₀ (by linarith : (1 : ℝ) < 1 + β) hij

/-- Consecutive guess ratio: `guessVal β (i + 1) = (1 + β) * guessVal β i`. -/
theorem guessVal_add_one {β : ℝ} (hβ : 0 < β) (i : ℤ) :
    guessVal β (i + 1) = (1 + β) * guessVal β i := by
  rw [guessVal, guessVal, zpow_add_one₀ (by linarith : (1 + β : ℝ) ≠ 0), mul_comm]

/-- The smallest guess in `Γ` is at most `d_min`. -/
theorem guessVal_minExp_le {dmin β : ℝ} (hd : 0 < dmin) (hβ : 0 < β) :
    guessVal β (minExp dmin β) ≤ dmin := by
  have hlog : 0 < Real.log (1 + β) := Real.log_pos (by linarith)
  have hfl : (minExp dmin β : ℝ) ≤ Real.log dmin / Real.log (1 + β) := Int.floor_le _
  have hmul : (minExp dmin β : ℝ) * Real.log (1 + β) ≤ Real.log dmin :=
    (le_div_iff₀ hlog).mp hfl
  rw [guessVal, ← Real.rpow_intCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + β),
    mul_comm]
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log hd)

/-- The largest guess in `Γ` is at least `d_max`. -/
theorem le_guessVal_maxExp {dmax β : ℝ} (hd : 0 < dmax) (hβ : 0 < β) :
    dmax ≤ guessVal β (maxExp dmax β) := by
  have hlog : 0 < Real.log (1 + β) := Real.log_pos (by linarith)
  have hcl : Real.log dmax / Real.log (1 + β) ≤ (maxExp dmax β : ℝ) := Int.le_ceil _
  have hmul : Real.log dmax ≤ (maxExp dmax β : ℝ) * Real.log (1 + β) :=
    (div_le_iff₀ hlog).mp hcl
  rw [guessVal, ← Real.rpow_intCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + β),
    mul_comm]
  exact (Real.exp_log hd).symm.trans_le (Real.exp_le_exp.mpr hmul)

/-- `minExp dmin β ≤ maxExp dmax β` whenever `0 < dmin ≤ dmax` and `0 < β`. -/
theorem minExp_le_maxExp {dmin dmax β : ℝ} (hd : 0 < dmin) (hle : dmin ≤ dmax) (hβ : 0 < β) :
    minExp dmin β ≤ maxExp dmax β := by
  have hlog : 0 < Real.log (1 + β) := Real.log_pos (by linarith)
  have h1 : (minExp dmin β : ℝ) ≤ Real.log dmin / Real.log (1 + β) := Int.floor_le _
  have h2 : Real.log dmin / Real.log (1 + β) ≤ Real.log dmax / Real.log (1 + β) :=
    div_le_div_of_nonneg_right (Real.log_le_log hd hle) hlog.le
  have h3 : Real.log dmax / Real.log (1 + β) ≤ (maxExp dmax β : ℝ) := Int.le_ceil _
  exact_mod_cast h1.trans (h2.trans h3)

/-- If `0 < dmin ≤ 1 ≤ dmax` and `β > 0`, then exponent `0` (guess `1`) lies in `Γ`. -/
theorem zero_mem_guessExponents {dmin dmax β : ℝ} (hd0 : 0 < dmin) (hd1 : dmin ≤ 1)
    (hdmax1 : 1 ≤ dmax) (hβ : 0 < β) : (0 : ℤ) ∈ guessExponents dmin dmax β := by
  rw [mem_guessExponents_iff]
  have hlogβ : 0 < Real.log (1 + β) := Real.log_pos (by linarith)
  constructor
  · have h1 : Real.log dmin ≤ 0 := Real.log_nonpos hd0.le hd1
    have h2 : Real.log dmin / Real.log (1 + β) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hlogβ.le
    have hfl : (minExp dmin β : ℝ) ≤ Real.log dmin / Real.log (1 + β) := Int.floor_le _
    exact_mod_cast hfl.trans h2
  · have h1 : 0 ≤ Real.log dmax := Real.log_nonneg hdmax1
    have h2 : 0 ≤ Real.log dmax / Real.log (1 + β) := div_nonneg h1 hlogβ.le
    have hcl : Real.log dmax / Real.log (1 + β) ≤ (maxExp dmax β : ℝ) := Int.le_ceil _
    exact_mod_cast h2.trans hcl

/-- Explicit cardinality bound `|Γ| ≤ log(dmax / dmin) / log(1 + β) + 3`. -/
theorem card_guessExponents_le {dmin dmax β : ℝ} (hd : 0 < dmin) (hle : dmin ≤ dmax)
    (hβ : 0 < β) :
    ((guessExponents dmin dmax β).card : ℝ) ≤
      Real.log (dmax / dmin) / Real.log (1 + β) + 3 := by
  have hlog : 0 < Real.log (1 + β) := Real.log_pos (by linarith)
  have hdmax : 0 < dmax := lt_of_lt_of_le hd hle
  have hle_exp : minExp dmin β ≤ maxExp dmax β := minExp_le_maxExp hd hle hβ
  have hcard_int : ((guessExponents dmin dmax β).card : ℤ) =
      maxExp dmax β + 1 - minExp dmin β := by
    rw [guessExponents, Int.card_Icc]
    exact Int.toNat_of_nonneg (by omega)
  have hcard_real : ((guessExponents dmin dmax β).card : ℝ) =
      (maxExp dmax β : ℝ) + 1 - (minExp dmin β : ℝ) := by
    exact_mod_cast hcard_int
  have hceil : (maxExp dmax β : ℝ) < Real.log dmax / Real.log (1 + β) + 1 :=
    Int.ceil_lt_add_one _
  have hfloor : Real.log dmin / Real.log (1 + β) - 1 < (minExp dmin β : ℝ) :=
    Int.sub_one_lt_floor _
  have hdiff : Real.log (dmax / dmin) / Real.log (1 + β) =
      Real.log dmax / Real.log (1 + β) - Real.log dmin / Real.log (1 + β) := by
    rw [Real.log_div hdmax.ne' hd.ne', sub_div]
  linarith

/-- For `ε ∈ (0, 1)`, `ε / 2 ≤ Real.log (1 + ε)`. -/
theorem half_le_log_one_add {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 : 0 < 1 + ε := by linarith
  have h2 : (1 + ε)⁻¹ ≤ Real.exp (-(ε / (1 + ε))) := by
    have hexp := Real.add_one_le_exp (-(ε / (1 + ε)))
    have h3 : (1 : ℝ) - ε / (1 + ε) = (1 + ε)⁻¹ := by
      field_simp
      ring
    linarith
  have h4 : Real.log ((1 + ε)⁻¹) ≤ -(ε / (1 + ε)) := by
    rw [← Real.exp_le_exp, Real.exp_log (inv_pos.mpr h1)]
    exact h2
  rw [Real.log_inv] at h4
  have h5 : ε / 2 ≤ ε / (1 + ε) := by
    rw [div_le_div_iff₀ (by norm_num) h1]
    nlinarith
  linarith

end GuessGrid

end Papers.arxiv_2503_05260
