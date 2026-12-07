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

public import Papers.arxiv_2507_20062.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Velleman's Bounded Block Number Characterization and $\lambda$-Permutations

This module formalizes Velleman's theorem characterizing convergence-preserving permutations of `ℕ`
as precisely the permutations with bounded block number sequences, together with the resulting
characterizations of $\lambda$-permutations and Type R $\lambda$-permutations of divergent and
conditionally divergent real series, under standard Lean axioms.

For the sufficiency direction, any finite subset `F : Finset ℕ` is decomposed into
`finsetBlockCount F` pairwise-separated maximal contiguous intervals, bounding finite sums over
arbitrary tail subsets via the Cauchy tail criterion. For the necessity direction, an unbounded
block number sequence yields a sliding-hump sequence of alternating canceling pairs whose original
series converges to `0` while its rearrangement by `σ` has unbounded partial sums.

## Main declarations

* `Papers.arxiv_2507_20062.exists_icc_biUnion_finsetBlockCount`: decomposition of any finite set
  `F : Finset ℕ` into `finsetBlockCount F` pairwise-separated contiguous integer intervals.
* `Papers.arxiv_2507_20062.abs_sum_le_finsetBlockCount_mul`: bound `|∑ x ∈ G, a x| ≤
  finsetBlockCount G * ε` whenever `G` lies in `[N, ∞)` and contiguous interval sums above `N` are
  at most `ε`.
* `Papers.arxiv_2507_20062.SeriesTendsto.comp_perm_of_hasBoundedBlockNumber`: every permutation
  with a bounded block number preserves both convergence and the sum of any convergent real series.
* `Papers.arxiv_2507_20062.HasBoundedBlockNumber.isConvergencePreserving`: bounded block number
  implies `IsConvergencePreserving`.
* `Papers.arxiv_2507_20062.IsConvergencePreserving.hasBoundedBlockNumber`: sliding-hump proof
  that every convergence-preserving permutation has a bounded block number.
* `Papers.arxiv_2507_20062.isConvergencePreserving_iff_hasBoundedBlockNumber`: Velleman's
  equivalence `IsConvergencePreserving σ ↔ HasBoundedBlockNumber σ`.
* `Papers.arxiv_2507_20062.isLambdaPerm_iff_hasBoundedBlockNumber_of_fixes`,
  `Papers.arxiv_2507_20062.isTypeRLambdaPerm_iff_isLambdaPerm`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet_eq_setOf_isLambdaPerm`: characterizations of
  $\lambda$-permutations, Type R $\lambda$-permutations, and the achievable limit set $Z_R$.

## Source correspondence

* `TypeRLambda_draft.tex`, Section 1 (Introduction) and
  Subsection 1.1 (Bounded block number), lines 45–56.
* `TypeRLambda_draft.tex`, Section 1 (Abstract and Subsection 1.2)
  and Section 2, Definition 2.5 (Type R $\lambda$-permutation and the achievable limit set $Z_R$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20062

/-! ### Finite-Set Contiguous Interval Decomposition and Block-Sum Bound -/

/-- Splits off the leftmost maximal contiguous integer interval `[min' F, v]` of a nonempty finite
set `F : Finset ℕ`, decreasing the block count by `1` and leaving a remainder strictly above
`v + 1`. -/
private theorem exists_leftmost_block_split {F : Finset ℕ} (hF : F.Nonempty) :
    ∃ v : ℕ,
      F.min' hF ≤ v ∧
      Finset.Icc (F.min' hF) v ⊆ F ∧
      v + 1 ∉ F ∧
      (∀ y ∈ F \ Finset.Icc (F.min' hF) v, v + 2 ≤ y) ∧
      finsetBlockCount F = 1 + finsetBlockCount (F \ Finset.Icc (F.min' hF) v) := by
  let u := F.min' hF
  have huF : u ∈ F := Finset.min'_mem F hF
  have hu_le_max : u ≤ F.max' hF := Finset.le_max' F u huF
  have hmax_succ_notMem : F.max' hF + 1 ∉ F := fun hm ↦ by
    have := Finset.le_max' F (F.max' hF + 1) hm
    omega
  let T := (Finset.Icc u (F.max' hF + 1)).filter (· ∉ F)
  have hT : T.Nonempty :=
    ⟨F.max' hF + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      hmax_succ_notMem⟩⟩
  let m := T.min' hT
  have hmT : m ∈ T := Finset.min'_mem T hT
  rw [Finset.mem_filter, Finset.mem_Icc] at hmT
  have hum : u < m := Nat.lt_of_le_of_ne hmT.1.1 (fun h ↦ hmT.2 (h ▸ huF))
  let v := m - 1
  have huv : u ≤ v := by omega
  have hsub : Finset.Icc u v ⊆ F := fun y hy ↦ by
    rw [Finset.mem_Icc] at hy
    by_contra hyF
    have hmy : m ≤ y :=
      Finset.min'_le T y (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy.1, by omega⟩, hyF⟩)
    omega
  have hv1 : v + 1 ∉ F := (by omega : v + 1 = m).symm ▸ hmT.2
  let G := F \ Finset.Icc u v
  have hgap : ∀ y ∈ G, v + 2 ≤ y := fun y hy ↦ by
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hy
    have huy : u ≤ y := Finset.min'_le F y hy.1
    have hvy : v < y := by
      by_contra! hyv
      exact hy.2 ⟨huy, hyv⟩
    have hne : y ≠ v + 1 := fun h ↦ hv1 (h ▸ hy.1)
    omega
  have hunion : Finset.Icc u v ∪ G = F := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint (Finset.Icc u v) G := disjoint_sdiff_self_right
  have hFG : ∀ x ∈ Finset.Icc u v, x + 1 ∉ G := fun x hx hxG ↦ by
    rw [Finset.mem_Icc] at hx
    have := hgap (x + 1) hxG
    omega
  have hGF : ∀ y ∈ G, y + 1 ∉ Finset.Icc u v := fun y hy hyI ↦ by
    rw [Finset.mem_Icc] at hyI
    have := hgap y hy
    omega
  refine ⟨v, huv, hsub, hv1, hgap, ?_⟩
  change finsetBlockCount F = 1 + finsetBlockCount G
  rw [← hunion, finsetBlockCount_union_of_separated hdisj hFG hGF, finsetBlockCount_icc huv]

/-- Every finite set `F : Finset ℕ` decomposes as the union of `finsetBlockCount F` strictly
separated contiguous integer intervals `Finset.Icc (u i) (v i)`. -/
theorem exists_icc_biUnion_finsetBlockCount (F : Finset ℕ) :
    ∃ u v : ℕ → ℕ,
      (∀ i < finsetBlockCount F, u i ≤ v i) ∧
      (∀ i j, i < j → j < finsetBlockCount F → v i + 2 ≤ u j) ∧
      (Finset.range (finsetBlockCount F)).biUnion (fun i ↦ Finset.Icc (u i) (v i)) = F := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · refine ⟨fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, ?_⟩ <;> simp
    · obtain ⟨v₀, huv₀, hsub, _, hgap, hcnt⟩ := exists_leftmost_block_split hF
      let u₀ := F.min' hF
      let G := F \ Finset.Icc u₀ v₀
      change finsetBlockCount F = 1 + finsetBlockCount G at hcnt
      have hu₀_mem : u₀ ∈ Finset.Icc u₀ v₀ := Finset.mem_Icc.mpr ⟨le_rfl, huv₀⟩
      have hssub : G ⊂ F := by
        refine ⟨Finset.sdiff_subset, fun hFG ↦ ?_⟩
        exact (Finset.mem_sdiff.mp (hFG (hsub hu₀_mem))).2 hu₀_mem
      have hcard : G.card < n := hn ▸ Finset.card_lt_card hssub
      obtain ⟨u', v', hle', hsep', hbi'⟩ := ih G.card hcard G rfl
      let u : ℕ → ℕ := fun i ↦ match i with | 0 => u₀ | k + 1 => u' k
      let v : ℕ → ℕ := fun i ↦ match i with | 0 => v₀ | k + 1 => v' k
      refine ⟨u, v, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact huv₀
        | succ k => exact hle' k (by omega)
      · intro i j hij hj
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < finsetBlockCount G := by omega
          cases i with
          | zero =>
            have hu'j_mem : u' j' ∈ G := by
              rw [← hbi', Finset.mem_biUnion]
              exact ⟨j', Finset.mem_range.mpr hj', Finset.mem_Icc.mpr ⟨le_rfl, hle' j' hj'⟩⟩
            exact hgap (u' j') hu'j_mem
          | succ i' => exact hsep' i' j' (by omega) hj'
      · have hcnt' : finsetBlockCount F = finsetBlockCount G + 1 := by omega
        have hsplit :
            (Finset.range (finsetBlockCount G + 1)).biUnion (fun i ↦ Finset.Icc (u i) (v i)) =
              Finset.Icc u₀ v₀ ∪
                (Finset.range (finsetBlockCount G)).biUnion (fun i ↦ Finset.Icc (u' i) (v' i)) := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
          refine ⟨?_, ?_⟩
          · rintro ⟨i, hi, hx⟩
            cases i with
            | zero => exact Or.inl hx
            | succ k => exact Or.inr ⟨k, by omega, hx⟩
          · rintro (hx | ⟨k, hk, hx⟩)
            · exact ⟨0, by omega, hx⟩
            · exact ⟨k + 1, by omega, hx⟩
        rw [hcnt', hsplit, hbi', Finset.union_sdiff_of_subset hsub]

/-- If every contiguous interval sum `∑ k ∈ Finset.Icc u v, a k` with `N ≤ u ≤ v` has absolute value
at most `ε`, then for every finite set `G : Finset ℕ` contained in `[N, ∞)`, the sum `∑ x ∈ G, a x`
has absolute value at most `finsetBlockCount G * ε`. -/
theorem abs_sum_le_finsetBlockCount_mul {a : ℕ → ℝ} {N : ℕ} {ε : ℝ}
    (hIcc : ∀ u v : ℕ, N ≤ u → u ≤ v → |∑ k ∈ Finset.Icc u v, a k| ≤ ε)
    (G : Finset ℕ) (hG : ∀ x ∈ G, N ≤ x) :
    |∑ x ∈ G, a x| ≤ (finsetBlockCount G : ℝ) * ε := by
  induction hn : G.card using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rcases G.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨v, huv, hsub, _, _, hcnt⟩ := exists_leftmost_block_split hne
      let u := G.min' hne
      let G' := G \ Finset.Icc u v
      have huG : u ∈ G := Finset.min'_mem G hne
      have hu_mem : u ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨le_rfl, huv⟩
      have hssub : G' ⊂ G := by
        refine ⟨Finset.sdiff_subset, fun hGG' ↦ ?_⟩
        exact (Finset.mem_sdiff.mp (hGG' huG)).2 hu_mem
      have hcard : G'.card < n := hn ▸ Finset.card_lt_card hssub
      have hG' : ∀ x ∈ G', N ≤ x := fun x hx ↦ hG x (Finset.sdiff_subset hx)
      have hsum_eq : ∑ x ∈ G, a x = (∑ x ∈ Finset.Icc u v, a x) + ∑ x ∈ G', a x := by
        rw [← Finset.union_sdiff_of_subset hsub,
          Finset.sum_union disjoint_sdiff_self_right]
      have hhead : |∑ x ∈ Finset.Icc u v, a x| ≤ ε := hIcc u v (hG u huG) huv
      have htail : |∑ x ∈ G', a x| ≤ (finsetBlockCount G' : ℝ) * ε := ih G'.card hcard G' hG' rfl
      have htri : |∑ x ∈ G, a x| ≤ |∑ x ∈ Finset.Icc u v, a x| + |∑ x ∈ G', a x| := by
        rw [hsum_eq]
        exact abs_add_le _ _
      have hcast : (finsetBlockCount G : ℝ) * ε = ε + (finsetBlockCount G' : ℝ) * ε := by
        rw [hcnt]
        push_cast
        ring
      linarith

/-! ### Bounded Block Number Implies Sum-Preserving and Convergence-Preserving -/

private theorem exists_permPrefix_superset_iic (σ : Equiv.Perm ℕ) (N : ℕ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, Finset.Iic N ⊆ permPrefix σ K := by
  let K₀ : ℕ := ((Finset.Iic N).image σ.symm).sup id
  refine ⟨K₀, fun K hK x hx ↦ ?_⟩
  rw [mem_permPrefix_iff]
  have hx_img : σ.symm x ∈ (Finset.Iic N).image σ.symm := Finset.mem_image_of_mem σ.symm hx
  exact (Finset.le_sup (f := id) hx_img).trans hK

/-- Any permutation `σ` of `ℕ` with a bounded block number preserves both convergence and the limit
value of every convergent real series. -/
theorem SeriesTendsto.comp_perm_of_hasBoundedBlockNumber {a : ℕ → ℝ} {L : ℝ} {σ : Equiv.Perm ℕ}
    (ha : SeriesTendsto a L) (hσ : HasBoundedBlockNumber σ) : SeriesTendsto (a ∘ σ) L := by
  obtain ⟨C, hC⟩ := (hasBoundedBlockNumber_def σ).mp hσ
  rw [seriesTendsto_iff_tendsto_partialSumIic, Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / ((C : ℝ) + 1)
  have hC1_pos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hC1_pos
  have ha_iic := Metric.tendsto_atTop.mp (seriesTendsto_iff_tendsto_partialSumIic.mp ha)
  obtain ⟨N₁, hN₁⟩ := ha_iic δ hδ
  obtain ⟨N₂, hN₂⟩ := ha.cauchy_tail δ hδ
  let N := max N₁ N₂
  obtain ⟨K₀, hK₀⟩ := exists_permPrefix_superset_iic σ N
  refine ⟨K₀, fun K hK ↦ ?_⟩
  let F := permPrefix σ K
  have hsubN : Finset.Iic N ⊆ F := hK₀ K hK
  have h0F : 0 ∈ F := hsubN (Finset.mem_Iic.mpr (Nat.zero_le N))
  have hFne : F.Nonempty := ⟨0, h0F⟩
  have hmin0 : F.min' hFne = 0 :=
    le_antisymm (Finset.min'_le F 0 h0F) (Nat.zero_le _)
  obtain ⟨m, _, hIcc_sub, hm1_notMem, hgap, hcnt⟩ := exists_leftmost_block_split hFne
  rw [hmin0] at hIcc_sub hgap hcnt
  have hNm : N ≤ m := by
    by_contra! hmN
    exact hm1_notMem (hsubN (Finset.mem_Iic.mpr (by omega)))
  let G := F \ Finset.Icc 0 m
  change finsetBlockCount F = 1 + finsetBlockCount G at hcnt
  have hIcc_eq_Iic : Finset.Icc 0 m = Finset.Iic m := by
    ext x
    simp
  have hF_sum : partialSumIic (a ∘ σ) K = partialSumIic a m + ∑ x ∈ G, a x := by
    rw [← sum_permPrefix]
    change ∑ x ∈ F, a x = partialSumIic a m + ∑ x ∈ G, a x
    rw [← Finset.union_sdiff_of_subset hIcc_sub, Finset.sum_union disjoint_sdiff_self_right]
    change (∑ x ∈ Finset.Icc 0 m, a x) + ∑ x ∈ G, a x = partialSumIic a m + ∑ x ∈ G, a x
    rw [hIcc_eq_Iic, partialSumIic_def]
  have hhead : |partialSumIic a m - L| < δ := by
    simpa [Real.dist_eq] using hN₁ m ((le_max_left N₁ N₂).trans hNm)
  have hG_ge : ∀ x ∈ G, N₂ ≤ x := fun x hx ↦ by
    have := hgap x hx
    have : N₂ ≤ N := le_max_right N₁ N₂
    omega
  have hIcc_le : ∀ u v : ℕ, N₂ ≤ u → u ≤ v → |∑ k ∈ Finset.Icc u v, a k| ≤ δ :=
    fun u v hu huv ↦ le_of_lt (hN₂ u v hu huv)
  have htail_G : |∑ x ∈ G, a x| ≤ (finsetBlockCount G : ℝ) * δ :=
    abs_sum_le_finsetBlockCount_mul hIcc_le G hG_ge
  have hcnt_le : finsetBlockCount G ≤ C := by
    have hFC : finsetBlockCount F ≤ C := hC.finsetBlockCount_permPrefix_le K
    omega
  have htail : |∑ x ∈ G, a x| ≤ (C : ℝ) * δ :=
    htail_G.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt_le) (le_of_lt hδ))
  have hδ_sum : δ + (C : ℝ) * δ = ε := by
    have hmul : ((C : ℝ) + 1) * δ = ε := mul_div_cancel₀ ε (ne_of_gt hC1_pos)
    linarith
  rw [Real.dist_eq, hF_sum]
  have htri : |partialSumIic a m + ∑ x ∈ G, a x - L| ≤
      |partialSumIic a m - L| + |∑ x ∈ G, a x| := by
    have heq : partialSumIic a m + ∑ x ∈ G, a x - L =
        (partialSumIic a m - L) + ∑ x ∈ G, a x := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

/-- Every permutation of `ℕ` with a bounded block number is convergence-preserving. -/
theorem HasBoundedBlockNumber.isConvergencePreserving {σ : Equiv.Perm ℕ}
    (hσ : HasBoundedBlockNumber σ) : IsConvergencePreserving σ := by
  rw [isConvergencePreserving_def]
  intro a ha
  rw [seriesConverges_def] at ha ⊢
  obtain ⟨L, hL⟩ := ha
  exact ⟨L, hL.comp_perm_of_hasBoundedBlockNumber hσ⟩

/-! ### Convergence-Preserving Implies Bounded Block Number (Sliding-Hump Construction) -/

/-- If `σ` does not have a bounded block number, then arbitrarily far out (so that `permPrefix σ n`
contains `Finset.Iic M`) its block number sequence exceeds any given bound `B`. -/
private theorem exists_step_with_large_blocks {σ : Equiv.Perm ℕ}
    (hunb : ¬ HasBoundedBlockNumber σ) (M B : ℕ) :
    ∃ n : ℕ, Finset.Iic M ⊆ permPrefix σ n ∧ B ≤ blockNumberSeq σ n := by
  obtain ⟨K₀, hK₀⟩ := exists_permPrefix_superset_iic σ M
  let C₀ : ℕ := (Finset.Iic K₀).sup (blockNumberSeq σ)
  let C : ℕ := max B C₀
  have hnotC : ¬ IsBoundedBlockNumber σ C := fun hC ↦
    hunb ((hasBoundedBlockNumber_def σ).mpr ⟨C, hC⟩)
  rw [isBoundedBlockNumber_def] at hnotC
  push Not at hnotC
  obtain ⟨n, hn⟩ := hnotC
  have hK₀_lt : K₀ < n := by
    by_contra! hnK₀
    have hle : blockNumberSeq σ n ≤ C₀ :=
      Finset.le_sup (f := blockNumberSeq σ) (Finset.mem_Iic.mpr hnK₀)
    have : C₀ ≤ C := le_max_right B C₀
    omega
  exact ⟨n, hK₀ n (le_of_lt hK₀_lt), (le_max_left B C₀).trans (le_of_lt hn)⟩

/-- Data for a single stage of the sliding-hump construction above `M` with `k` separated block
right-endpoints. -/
private structure HumpStage (σ : Equiv.Perm ℕ) (M k : ℕ) where
  step : ℕ
  nextBound : ℕ
  endpoints : Finset ℕ
  lt_nextBound : M < nextBound
  iic_subset : Finset.Iic M ⊆ permPrefix σ step
  permPrefix_lt : ∀ x ∈ permPrefix σ step, x < nextBound
  card_endpoints : endpoints.card = k
  endpoints_gt : ∀ v ∈ endpoints, M < v
  endpoints_succ_lt : ∀ v ∈ endpoints, v + 1 < nextBound
  endpoints_mem : ∀ v ∈ endpoints, v ∈ permPrefix σ step
  endpoints_succ_notMem : ∀ v ∈ endpoints, v + 1 ∉ permPrefix σ step

private theorem exists_humpStage {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ)
    (M k : ℕ) : Nonempty (HumpStage σ M k) := by
  obtain ⟨n, hsubM, hblk⟩ := exists_step_with_large_blocks hunb M (k + 1)
  let F := permPrefix σ n
  have h0F : 0 ∈ F := hsubM (Finset.mem_Iic.mpr (Nat.zero_le M))
  have hFne : F.Nonempty := ⟨0, h0F⟩
  have hmin0 : F.min' hFne = 0 :=
    le_antisymm (Finset.min'_le F 0 h0F) (Nat.zero_le _)
  obtain ⟨r₀, _, hIcc_sub, hr₀1_notMem, hgap, hcnt⟩ := exists_leftmost_block_split hFne
  rw [hmin0] at hIcc_sub hgap hcnt
  have hMr₀ : M ≤ r₀ := by
    by_contra! hr₀M
    exact hr₀1_notMem (hsubM (Finset.mem_Iic.mpr (by omega)))
  let G := F \ Finset.Icc 0 r₀
  change finsetBlockCount F = 1 + finsetBlockCount G at hcnt
  have hcntG : k ≤ finsetBlockCount G := by
    rw [blockNumberSeq_def] at hblk
    change k + 1 ≤ finsetBlockCount F at hblk
    omega
  let R₀ := G.filter (fun x ↦ x + 1 ∉ G)
  have hcardR₀ : k ≤ R₀.card := by
    rwa [← finsetBlockCount_def]
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hcardR₀
  let nextBound := F.sup id + 2
  have hMF : M ∈ F := hsubM (Finset.mem_Iic.mpr le_rfl)
  have hlt_next : M < nextBound := by
    have : M ≤ F.sup id := Finset.le_sup (f := id) hMF
    omega
  have hF_lt : ∀ x ∈ F, x < nextBound := fun x hx ↦ by
    have : x ≤ F.sup id := Finset.le_sup (f := id) hx
    omega
  have hR_memG : ∀ v ∈ R, v ∈ G := fun v hv ↦ (Finset.mem_filter.mp (hR_sub hv)).1
  have hR_gt : ∀ v ∈ R, M < v := fun v hv ↦ by
    have := hgap v (hR_memG v hv)
    omega
  have hR_memF : ∀ v ∈ R, v ∈ F := fun v hv ↦ Finset.sdiff_subset (hR_memG v hv)
  have hR_succ_lt : ∀ v ∈ R, v + 1 < nextBound := fun v hv ↦ by
    have : v ≤ F.sup id := Finset.le_sup (f := id) (hR_memF v hv)
    omega
  have hR_succ_notMemF : ∀ v ∈ R, v + 1 ∉ F := fun v hv hv1F ↦ by
    have hvR₀ := Finset.mem_filter.mp (hR_sub hv)
    have hv_gap := hgap v hvR₀.1
    have hv1_notIcc : v + 1 ∉ Finset.Icc 0 r₀ := by
      rw [Finset.mem_Icc]
      omega
    exact hvR₀.2 (Finset.mem_sdiff.mpr ⟨hv1F, hv1_notIcc⟩)
  exact ⟨⟨n, nextBound, R, hlt_next, hsubM, hF_lt, hR_card, hR_gt, hR_succ_lt,
    hR_memF, hR_succ_notMemF⟩⟩

private noncomputable def chooseHumpStage {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ)
    (M k : ℕ) : HumpStage σ M k :=
  Classical.choice (exists_humpStage hunb M k)

private noncomputable def humpBound {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ) :
    ℕ → ℕ
  | 0 => 0
  | m + 1 => (chooseHumpStage hunb (humpBound hunb m) ((m + 1) ^ 2)).nextBound

private noncomputable def humpStageAt {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ)
    (m : ℕ) : HumpStage σ (humpBound hunb m) ((m + 1) ^ 2) :=
  chooseHumpStage hunb (humpBound hunb m) ((m + 1) ^ 2)

private theorem humpBound_succ {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ) (m : ℕ) :
    humpBound hunb (m + 1) = (humpStageAt hunb m).nextBound := rfl

private theorem strictMono_humpBound {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ) :
    StrictMono (humpBound hunb) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [humpBound_succ]
    exact (humpStageAt hunb m).lt_nextBound

private theorem endpoints_humpStageAt_unique {σ : Equiv.Perm ℕ}
    (hunb : ¬ HasBoundedBlockNumber σ) {y m₁ m₂ : ℕ}
    (h₁ : y ∈ (humpStageAt hunb m₁).endpoints)
    (h₂ : y ∈ (humpStageAt hunb m₂).endpoints) : m₁ = m₂ := by
  by_contra hne
  have hmono := (strictMono_humpBound hunb).monotone
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : humpBound hunb (m₁ + 1) ≤ humpBound hunb m₂ := hmono (Nat.succ_le_of_lt hlt)
    have hy1 := (humpStageAt hunb m₁).endpoints_succ_lt y h₁
    have hy2 := (humpStageAt hunb m₂).endpoints_gt y h₂
    rw [← humpBound_succ] at hy1
    omega
  · have hle : humpBound hunb (m₂ + 1) ≤ humpBound hunb m₁ := hmono (Nat.succ_le_of_lt hgt)
    have hy2 := (humpStageAt hunb m₂).endpoints_succ_lt y h₂
    have hy1 := (humpStageAt hunb m₁).endpoints_gt y h₁
    rw [← humpBound_succ] at hy2
    omega

/-- The partial-sum profile `ψ` of the sliding-hump series: `ψ (y + 1) = 1 / (m + 1)` whenever `y`
is one of the `(m + 1)^2` chosen right-endpoints at stage `m`, and `0` everywhere else. -/
private noncomputable def humpPotential {σ : Equiv.Perm ℕ}
    (hunb : ¬ HasBoundedBlockNumber σ) : ℕ → ℝ
  | 0 => 0
  | y + 1 =>
    let _ := Classical.propDecidable
    if h : ∃ m : ℕ, y ∈ (humpStageAt hunb m).endpoints then
      (1 : ℝ) / ((Classical.choose h + 1 : ℕ) : ℝ)
    else
      0

private theorem humpPotential_zero {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ) :
    humpPotential hunb 0 = 0 := rfl

private theorem humpPotential_succ_of_mem {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ)
    {y m : ℕ} (hy : y ∈ (humpStageAt hunb m).endpoints) :
    humpPotential hunb (y + 1) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  classical
  change (if h : ∃ m' : ℕ, y ∈ (humpStageAt hunb m').endpoints then
    (1 : ℝ) / ((Classical.choose h + 1 : ℕ) : ℝ) else 0) = _
  split_ifs with hex
  · rw [endpoints_humpStageAt_unique hunb (Classical.choose_spec hex) hy]
  · exact False.elim (hex ⟨m, hy⟩)

private theorem humpPotential_succ_of_notMem {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ)
    {y : ℕ} (hy : ∀ m : ℕ, y ∉ (humpStageAt hunb m).endpoints) :
    humpPotential hunb (y + 1) = 0 := by
  classical
  change (if h : ∃ m' : ℕ, y ∈ (humpStageAt hunb m').endpoints then
    (1 : ℝ) / ((Classical.choose h + 1 : ℕ) : ℝ) else 0) = 0
  split_ifs with hex
  · obtain ⟨m, hm⟩ := hex
    exact False.elim (hy m hm)
  · rfl

private theorem notMem_endpoints_of_bounds {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ)
    {y m j : ℕ} (hlo : humpBound hunb m ≤ y) (hhi : y < humpBound hunb (m + 1)) (hjm : j ≠ m) :
    y ∉ (humpStageAt hunb j).endpoints := by
  intro hy
  have hmono := (strictMono_humpBound hunb).monotone
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · have hle : humpBound hunb (j + 1) ≤ humpBound hunb m := hmono (Nat.succ_le_of_lt hlt)
    have hy1 := (humpStageAt hunb j).endpoints_succ_lt y hy
    rw [← humpBound_succ] at hy1
    omega
  · have hle : humpBound hunb (m + 1) ≤ humpBound hunb j := hmono (Nat.succ_le_of_lt hgt)
    have hy1 := (humpStageAt hunb j).endpoints_gt y hy
    omega

private theorem humpPotential_humpBound {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ)
    (m : ℕ) : humpPotential hunb (humpBound hunb m) = 0 := by
  rcases Nat.eq_zero_or_pos (humpBound hunb m) with h0 | hpos
  · rw [h0]
    exact humpPotential_zero hunb
  · obtain ⟨y, hy_eq⟩ : ∃ y : ℕ, humpBound hunb m = y + 1 := ⟨humpBound hunb m - 1, by omega⟩
    rw [hy_eq]
    refine humpPotential_succ_of_notMem hunb fun j hyj ↦ ?_
    have hmono := (strictMono_humpBound hunb).monotone
    rcases lt_or_ge j m with hlt | hge
    · have hle : humpBound hunb (j + 1) ≤ humpBound hunb m := hmono (Nat.succ_le_of_lt hlt)
      have hy1 := (humpStageAt hunb j).endpoints_succ_lt y hyj
      rw [← humpBound_succ] at hy1
      omega
    · have hle : humpBound hunb m ≤ humpBound hunb j := hmono hge
      have hy1 := (humpStageAt hunb j).endpoints_gt y hyj
      omega

private theorem tendsto_humpPotential_zero {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ) :
    Filter.Tendsto (humpPotential hunb) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
  refine ⟨humpBound hunb m₀ + 1, fun k hk ↦ ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, k = y + 1 := ⟨k - 1, by omega⟩
  classical
  by_cases hex : ∃ m : ℕ, y ∈ (humpStageAt hunb m).endpoints
  · obtain ⟨m, hm⟩ := hex
    rw [humpPotential_succ_of_mem hunb hm, Real.dist_eq, sub_zero]
    have hy_lt : y + 1 < humpBound hunb (m + 1) := by
      rw [humpBound_succ]
      exact (humpStageAt hunb m).endpoints_succ_lt y hm
    have hbound_lt : humpBound hunb m₀ < humpBound hunb (m + 1) := by omega
    have hm₀_lt : m₀ < m + 1 := (strictMono_humpBound hunb).lt_iff_lt.mp hbound_lt
    have hm₀_le : m₀ ≤ m := by omega
    have hpos_m : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpos_m₀ : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by positivity
    rw [abs_of_pos (div_pos one_pos hpos_m)]
    have hle_div : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((m₀ + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpos_m₀ (by exact_mod_cast Nat.add_le_add_right hm₀_le 1)
    exact lt_of_le_of_lt hle_div (by simpa using hm₀)
  · push Not at hex
    rw [humpPotential_succ_of_notMem hunb hex, dist_self]
    exact hε

private noncomputable def humpSeries {σ : Equiv.Perm ℕ} (hunb : ¬ HasBoundedBlockNumber σ)
    (n : ℕ) : ℝ :=
  humpPotential hunb (n + 1) - humpPotential hunb n

private theorem seriesTendsto_humpSeries_zero {σ : Equiv.Perm ℕ}
    (hunb : ¬ HasBoundedBlockNumber σ) : SeriesTendsto (humpSeries hunb) 0 := by
  rw [seriesTendsto_def]
  have hpart : partialSum (humpSeries hunb) = humpPotential hunb := by
    ext k
    rw [partialSum_def]
    change ∑ x ∈ Finset.range k, (humpPotential hunb (x + 1) - humpPotential hunb x) =
      humpPotential hunb k
    rw [Finset.sum_range_sub (humpPotential hunb) k, humpPotential_zero, sub_zero]
  rw [hpart]
  exact tendsto_humpPotential_zero hunb

private theorem partialSumIic_humpSeries_comp_perm {σ : Equiv.Perm ℕ}
    (hunb : ¬ HasBoundedBlockNumber σ) (m : ℕ) :
    partialSumIic (humpSeries hunb ∘ σ) (humpStageAt hunb m).step = ((m + 1 : ℕ) : ℝ) := by
  let S := humpStageAt hunb m
  let F := permPrefix σ S.step
  let F₁ := Finset.range (humpBound hunb m)
  let F₂ := F \ F₁
  have hF₁_sub : F₁ ⊆ F := fun x hx ↦
    S.iic_subset (Finset.mem_Iic.mpr (le_of_lt (Finset.mem_range.mp hx)))
  have hsum_F₁ : ∑ x ∈ F₁, humpSeries hunb x = 0 := by
    change ∑ x ∈ Finset.range (humpBound hunb m),
      (humpPotential hunb (x + 1) - humpPotential hunb x) = 0
    rw [Finset.sum_range_sub (humpPotential hunb), humpPotential_humpBound, humpPotential_zero,
      sub_zero]
  have hF₂_term : ∀ x ∈ F₂,
      humpSeries hunb x = if x ∈ S.endpoints then (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0 := by
    intro x hx
    have hxF : x ∈ F := (Finset.mem_sdiff.mp hx).1
    have hx_ge : humpBound hunb m ≤ x := by
      have hx_not := (Finset.mem_sdiff.mp hx).2
      rw [Finset.mem_range, not_lt] at hx_not
      exact hx_not
    have hx_lt : x < humpBound hunb (m + 1) := by
      rw [humpBound_succ]
      exact S.permPrefix_lt x hxF
    have hpot_x : humpPotential hunb x = 0 := by
      rcases eq_or_lt_of_le hx_ge with h_eq | h_gt
      · rw [← h_eq]
        exact humpPotential_humpBound hunb m
      · obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y + 1 := ⟨x - 1, by omega⟩
        refine humpPotential_succ_of_notMem hunb fun j hyj ↦ ?_
        by_cases hjm : j = m
        · subst hjm
          exact S.endpoints_succ_notMem y hyj hxF
        · exact notMem_endpoints_of_bounds hunb (by omega) (by omega) hjm hyj
    have hpot_succ :
        humpPotential hunb (x + 1) =
          if x ∈ S.endpoints then (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0 := by
      split_ifs with hxS
      · exact humpPotential_succ_of_mem hunb hxS
      · refine humpPotential_succ_of_notMem hunb fun j hxj ↦ ?_
        by_cases hjm : j = m
        · subst hjm
          exact hxS hxj
        · exact notMem_endpoints_of_bounds hunb hx_ge hx_lt hjm hxj
    change humpPotential hunb (x + 1) - humpPotential hunb x = _
    rw [hpot_x, sub_zero, hpot_succ]
  have hR_sub : S.endpoints ⊆ F₂ := fun v hv ↦ by
    refine Finset.mem_sdiff.mpr ⟨S.endpoints_mem v hv, ?_⟩
    rw [Finset.mem_range, not_lt]
    exact le_of_lt (S.endpoints_gt v hv)
  have hsum_F₂ : ∑ x ∈ F₂, humpSeries hunb x = ((m + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl hF₂_term, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hR_sub,
      Finset.sum_const, S.card_endpoints, nsmul_eq_mul]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [← sum_permPrefix]
  change ∑ x ∈ F, humpSeries hunb x = _
  rw [← Finset.union_sdiff_of_subset hF₁_sub,
    Finset.sum_union disjoint_sdiff_self_right, hsum_F₁, hsum_F₂, zero_add]

/-- Every convergence-preserving permutation of `ℕ` has a bounded block number. -/
theorem IsConvergencePreserving.hasBoundedBlockNumber {σ : Equiv.Perm ℕ}
    (hσ : IsConvergencePreserving σ) : HasBoundedBlockNumber σ := by
  by_contra hunb
  have hconv : SeriesConverges (humpSeries hunb) :=
    (seriesTendsto_humpSeries_zero hunb).seriesConverges
  have hperm_conv : SeriesConverges (humpSeries hunb ∘ σ) :=
    (isConvergencePreserving_def σ).mp hσ (humpSeries hunb) hconv
  obtain ⟨L, hL⟩ := (seriesConverges_def _).mp hperm_conv
  have hL_iic := Metric.tendsto_atTop.mp (seriesTendsto_iff_tendsto_partialSumIic.mp hL)
  obtain ⟨K₀, hK₀⟩ := hL_iic 1 one_pos
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt L
  let m := max K₀ m₁
  have hm_le_bound : m ≤ humpBound hunb m := (strictMono_humpBound hunb).id_le m
  have hbound_le_step : humpBound hunb m ≤ (humpStageAt hunb m).step := by
    have hcard_le := Finset.card_le_card (humpStageAt hunb m).iic_subset
    rw [Nat.card_Iic, card_permPrefix] at hcard_le
    omega
  have hstep_ge : K₀ ≤ (humpStageAt hunb m).step :=
    ((le_max_left K₀ m₁).trans hm_le_bound).trans hbound_le_step
  have hdist := hK₀ (humpStageAt hunb m).step hstep_ge
  rw [Real.dist_eq, partialSumIic_humpSeries_comp_perm hunb m] at hdist
  have hlt : ((m + 1 : ℕ) : ℝ) - L < 1 := (abs_lt.mp hdist).2
  have hm_gt : L < (m : ℝ) := lt_of_lt_of_le hm₁ (Nat.cast_le.mpr (le_max_right K₀ m₁))
  push_cast at hlt
  linarith

/-! ### Velleman's Equivalence and Characterizations of $\lambda$-Permutations -/

/-- Velleman's characterization: a permutation of `ℕ` is convergence-preserving if and only if it
has a bounded block number. -/
theorem isConvergencePreserving_iff_hasBoundedBlockNumber (σ : Equiv.Perm ℕ) :
    IsConvergencePreserving σ ↔ HasBoundedBlockNumber σ :=
  ⟨IsConvergencePreserving.hasBoundedBlockNumber, HasBoundedBlockNumber.isConvergencePreserving⟩

/-- If `a` is a divergent real series and `σ` fixes `a`, then `σ` is a $\lambda$-permutation if
and only if `σ` has a bounded block number. -/
theorem isLambdaPerm_iff_hasBoundedBlockNumber_of_fixes {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (hdiv : SeriesDiverges a) (hfix : FixesSeries a σ) :
    IsLambdaPerm σ ↔ HasBoundedBlockNumber σ := by
  rw [isLambdaPerm_def, isConvergencePreserving_iff_hasBoundedBlockNumber]
  exact ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, a, hdiv, hfix⟩⟩

/-- For any divergent real series `a`, `σ` is a Type R $\lambda$-permutation of `a` if and only if
`σ` fixes `a`, is a Type R permutation of `a`, and is a $\lambda$-permutation. -/
theorem isTypeRLambdaPerm_iff_isLambdaPerm {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (hdiv : SeriesDiverges a) :
    IsTypeRLambdaPerm a σ ↔ FixesSeries a σ ∧ IsTypeRPerm a σ ∧ IsLambdaPerm σ := by
  rw [isTypeRLambdaPerm_def]
  exact ⟨fun ⟨hfix, hR, hb⟩ ↦
      ⟨hfix, hR, (isLambdaPerm_iff_hasBoundedBlockNumber_of_fixes hdiv hfix).mpr hb⟩,
    fun ⟨hfix, hR, hlam⟩ ↦
      ⟨hfix, hR, (isLambdaPerm_iff_hasBoundedBlockNumber_of_fixes hdiv hfix).mp hlam⟩⟩

/-- For any conditionally divergent series `a`, the Type R $\lambda$-permutation limit set
`typeRLambdaSumSet a` agrees with the set of limits achieved by permutations that are both Type R
on `a` and $\lambda$-permutations. -/
theorem typeRLambdaSumSet_eq_setOf_isLambdaPerm {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) :
    typeRLambdaSumSet a =
      {r : ℝ | ∃ σ : Equiv.Perm ℕ, IsTypeRPerm a σ ∧ IsLambdaPerm σ ∧ FixesSeriesTo a σ r} := by
  ext r
  rw [typeRLambdaSumSet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨fun ⟨σ, hRL, hr⟩ ↦ ?_, fun ⟨σ, hR, hlam, hr⟩ ↦ ?_⟩
  · obtain ⟨_, hR, hlam⟩ := (isTypeRLambdaPerm_iff_isLambdaPerm ha.seriesDiverges).mp hRL
    exact ⟨σ, hR, hlam, hr⟩
  · exact ⟨σ,
      (isTypeRLambdaPerm_iff_isLambdaPerm ha.seriesDiverges).mpr ⟨hr.fixesSeries, hR, hlam⟩, hr⟩

end Papers.arxiv_2507_20062
