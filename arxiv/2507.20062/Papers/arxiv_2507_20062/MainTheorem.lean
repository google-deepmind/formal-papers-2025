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

import Mathlib.Tactic.Linarith
import Papers.arxiv_2507_20062.RiemannRearrangement
import Papers.arxiv_2507_20062.SignBlocks
import Papers.arxiv_2507_20062.Velleman

/-!
# Trichotomy Classification of the Type R $\lambda$-Permutation Sum Set

This module formalizes the main classification and trichotomy theorem for the set $Z_R$ of real
limits achievable by rearranging a conditionally divergent series via Type R
$\lambda$-permutations, under standard Lean axioms.

For any conditionally divergent real series `a : ℕ → ℝ`, we establish:
1. If no Type R $\lambda$-permutation fixes `a`, then `typeRLambdaSumSet a = ∅`.
2. If `typeRLambdaSumSet a` is nonempty and `a` satisfies both the positive substantial property
   `HasPosSubstantialProp a` ($ST_P$) and the negative substantial property
   `HasNegSubstantialProp a` ($ST_N$), then `typeRLambdaSumSet a = Set.univ`: for every `r : ℝ`,
   the greedy Riemann rearrangement `riemannPerm a r` has a bounded block number and therefore
   is a Type R $\lambda$-permutation fixing `a` to `r`.
3. If `a` fails either `HasPosSubstantialProp a` or `HasNegSubstantialProp a`, then
   `typeRLambdaSumSet a` is subsingleton, and hence a singleton `{r}` whenever nonempty.
4. Consequently, for every conditionally divergent series `a`, `typeRLambdaSumSet a` is either
   `∅`, a singleton `{r}`, or `Set.univ`.

All public theorems apply directly to arbitrary conditionally divergent series `a : ℕ → ℝ`
without assuming `a 0 ≤ 0`, lifting from the nonpositive-initial-term case via `prependZero`.

## Main declarations

* `Papers.arxiv_2507_20062.typeRLambdaSumSet_eq_empty_of_not_exists`: empty sum set when no
  Type R $\lambda$-permutation exists.
* `Papers.arxiv_2507_20062.typeRLambdaSumSet_eq_univ`: full real line `typeRLambdaSumSet a =
  Set.univ` when `typeRLambdaSumSet a` is nonempty and both $ST_P$ and $ST_N$ hold.
* `Papers.arxiv_2507_20062.typeRLambdaSumSet_subsingleton`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet_eq_singleton`: subsingleton and singleton results
  when $ST_P$ or $ST_N$ fails.
* `Papers.arxiv_2507_20062.typeRLambdaSumSet_eq_univ_iff`,
  `Papers.arxiv_2507_20062.exists_typeRLambdaSumSet_eq_singleton_iff`: sharp necessary and
  sufficient characterizations of the full-line and singleton regimes.
* `Papers.arxiv_2507_20062.typeRLambdaSumSet_classification`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet_trichotomy`,
  `Papers.arxiv_2507_20062.setOf_isTypeRPerm_and_isLambdaPerm_trichotomy`: complete case
  classification and unconditional trichotomy for $Z_R$.

## Source correspondence

* `TypeRLambda_draft.tex`, Section 3 (Main theorem): Theorem 3.1,
  including the empty-set observation, Part (1) via Inequalities (3.1)–(3.8), and Part (2) via
  Inequalities (3.9)–(3.16).
* `TypeRLambda_draft.tex`, Abstract and Subsection 1.2: trichotomy
  for the set of real limits achieved by Type R $\lambda$-permutations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20062

/-! ### Empty-Case Observation -/

/-- If a real series `a` admits no Type R $\lambda$-permutation, then its Type R
$\lambda$-permutation sum set `typeRLambdaSumSet a` is empty. -/
theorem typeRLambdaSumSet_eq_empty_of_not_exists {a : ℕ → ℝ}
    (h : ¬ ∃ σ : Equiv.Perm ℕ, IsTypeRLambdaPerm a σ) :
    typeRLambdaSumSet a = ∅ :=
  typeRLambdaSumSet_eq_empty_iff.mpr h

/-! ### Block-Range Chunk Accumulation and Interval Block-Count Helpers -/

private theorem icc_split_at (u v w : ℕ) (huv : u ≤ v) (hvw : v ≤ w) :
    Finset.Icc u w = Finset.Icc u v ∪ Finset.Icc (v + 1) w := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

private theorem icc_disjoint_succ (u v w : ℕ) :
    Disjoint (Finset.Icc u v) (Finset.Icc (v + 1) w) := by
  refine Finset.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
  rw [Finset.mem_Icc] at hm1 hm2
  omega

private theorem negBlockRangeSum_split {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    negBlockRangeSum a u w = negBlockRangeSum a u v + negBlockRangeSum a (v + 1) w := by
  rw [negBlockRangeSum_eq_sum ha u w, negBlockRangeSum_eq_sum ha u v,
    negBlockRangeSum_eq_sum ha (v + 1) w, icc_split_at u v w huv hvw,
    Finset.sum_union (icc_disjoint_succ u v w)]

private theorem posBlockRangeSum_split {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    posBlockRangeSum a u w = posBlockRangeSum a u v + posBlockRangeSum a (v + 1) w := by
  rw [posBlockRangeSum_eq_sum ha u w, posBlockRangeSum_eq_sum ha u v,
    posBlockRangeSum_eq_sum ha (v + 1) w, icc_split_at u v w huv hvw,
    Finset.sum_union (icc_disjoint_succ u v w)]

/-- Accumulates `M` consecutive chunks of `(k₁ + 1)` negative blocks above `v`, each bounded above
by `-ε₁`. -/
private theorem negBlockRangeSum_add_chunks_le {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    {k₁ i₁ u v : ℕ} {ε₁ : ℝ}
    (hn : ∀ j : ℕ, i₁ < j → negBlockRangeSum a j (j + k₁) ≤ -ε₁)
    (huv : u ≤ v) (hi₁v : i₁ ≤ v) (M : ℕ) :
    negBlockRangeSum a u (v + M * (k₁ + 1)) ≤ negBlockRangeSum a u v - (M : ℝ) * ε₁ := by
  induction M with
  | zero => simp
  | succ M ih =>
    let v' := v + M * (k₁ + 1)
    have hv' : u ≤ v' := by omega
    have hw : v' ≤ v' + 1 + k₁ := by omega
    have heq : v + (M + 1) * (k₁ + 1) = v' + 1 + k₁ := by
      change v + (M + 1) * (k₁ + 1) = v + M * (k₁ + 1) + 1 + k₁
      ring
    rw [heq, negBlockRangeSum_split ha hv' hw]
    have hchunk : negBlockRangeSum a (v' + 1) (v' + 1 + k₁) ≤ -ε₁ := hn (v' + 1) (by omega)
    push_cast
    linarith

/-- Accumulates `M` consecutive chunks of `(k₂ + 1)` positive blocks above `v`, each bounded below
by `ε₂`. -/
private theorem posBlockRangeSum_add_chunks_ge {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    {k₂ i₂ u v : ℕ} {ε₂ : ℝ}
    (hp : ∀ j : ℕ, i₂ < j → ε₂ ≤ posBlockRangeSum a j (j + k₂))
    (huv : u ≤ v) (hi₂v : i₂ ≤ v) (M : ℕ) :
    posBlockRangeSum a u v + (M : ℝ) * ε₂ ≤ posBlockRangeSum a u (v + M * (k₂ + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    let v' := v + M * (k₂ + 1)
    have hv' : u ≤ v' := by omega
    have hw : v' ≤ v' + 1 + k₂ := by omega
    have heq : v + (M + 1) * (k₂ + 1) = v' + 1 + k₂ := by
      change v + (M + 1) * (k₂ + 1) = v + M * (k₂ + 1) + 1 + k₂
      ring
    rw [heq, posBlockRangeSum_split ha hv' hw]
    have hchunk : ε₂ ≤ posBlockRangeSum a (v' + 1) (v' + 1 + k₂) := hp (v' + 1) (by omega)
    push_cast
    linarith

/-- Subadditivity of `finsetBlockCount` over a union of `v - u` sets each of block count at most
`1`. -/
private theorem finsetBlockCount_biUnion_ico_le (f : ℕ → Finset ℕ) (u v : ℕ)
    (hf : ∀ k ∈ Finset.Ico u v, finsetBlockCount (f k) ≤ 1) :
    finsetBlockCount ((Finset.Ico u v).biUnion f) ≤ v - u := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases huv : u ≤ v
    · have hico : Finset.Ico u (v + 1) = insert v (Finset.Ico u v) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.biUnion_insert]
      have hfv : finsetBlockCount (f v) ≤ 1 :=
        hf v (Finset.mem_Ico.mpr ⟨huv, Nat.lt_succ_self v⟩)
      have hrest : finsetBlockCount ((Finset.Ico u v).biUnion f) ≤ v - u :=
        ih fun k hk ↦ hf k (Finset.Ico_subset_Ico_right (Nat.le_succ v) hk)
      have hunion := finsetBlockCount_union_le (f v) ((Finset.Ico u v).biUnion f)
      omega
    · have hico : Finset.Ico u (v + 1) = ∅ := by
        ext x
        simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
        omega
      rw [hico]
      simp

/-! ### Case (1): Full Real Line under Both Substantial Properties -/

/-- Negative-lag bound for `riemannPerm a r` when `a 0 ≤ 0`: under `HasNegSubstantialProp a` and
existence of at least one Type R $\lambda$-permutation, there exist `I₀` and `C₁ ≥ 1` such that
for all `i > I₀`, `riemannPerm a r` selects `posBlockStart a (i + 1)` before
`negBlockStart a (i + C₁)`. -/
private theorem exists_neg_lag_bound_riemannPerm {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (ha0 : a 0 ≤ 0)
    (hne : (typeRLambdaSumSet a).Nonempty) (hn : HasNegSubstantialProp a) (r : ℝ) :
    ∃ I₀ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ i : ℕ, I₀ < i →
      (riemannPerm a r).symm (posBlockStart a (i + 1)) <
        (riemannPerm a r).symm (negBlockStart a (i + C₁)) := by
  have hha : HasAlternatingBlocks a := ha.hasAlternatingBlocks
  obtain ⟨r₀, hr₀⟩ := hne
  obtain ⟨σ₀, hR₀, hB₀', hlim₀⟩ := mem_typeRLambdaSumSet_iff.mp hr₀
  obtain ⟨C₀, hB₀⟩ := (hasBoundedBlockNumber_def σ₀).mp hB₀'
  have hC₀ : 1 ≤ C₀ := hB₀.one_le
  have hlim₀_sub := tendsto_permutedSumUpTo_of_injective (strictMono_negBlockEnd hha).injective
    hlim₀
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hlim₀_sub.eventually (gt_mem_nhds (by linarith : r₀ < r₀ + 1)))
  obtain ⟨k₁, ε₁, hε₁, i₁, hi₁⟩ := (hasNegSubstantialProp_def a).mp hn
  obtain ⟨M, hM_div⟩ := exists_nat_gt ((r₀ + 1 - r) / ε₁)
  have hM : (r₀ + 1) - (M : ℝ) * ε₁ < r := by
    have := (div_lt_iff₀ hε₁).mp hM_div
    linarith
  let C₁ := C₀ + M * (k₁ + 1) + 1
  let I₀ := max N₀ i₁
  let σ := riemannPerm a r
  have hR : IsTypeRPerm a σ := ha.isTypeRPerm_riemannPerm r
  refine ⟨I₀, C₁, by omega, fun i hi ↦ ?_⟩
  have hN₀_le : N₀ ≤ i + C₀ := by
    have : N₀ ≤ I₀ := le_max_left N₀ i₁
    omega
  have hi₁_le : i₁ ≤ i + C₀ := by
    have : i₁ ≤ I₀ := le_max_right N₀ i₁
    omega
  have horig_low :
      partialSumIic a (posBlockEnd a i) + negBlockRangeSum a (i + 1) (i + C₀) < r₀ + 1 := by
    have hlow := permutedSumUpTo_negBlockEnd_orig_lower hha ha0 hR₀ hB₀
      (i := i + C₀) (by omega : C₀ ≤ i + C₀)
    have h1 : i + C₀ - C₀ = i := by omega
    rw [h1] at hlow
    exact lt_of_le_of_lt hlow (hN₀ (i + C₀) hN₀_le)
  have hchunks := negBlockRangeSum_add_chunks_le hha hi₁ (u := i + 1) (v := i + C₀)
    (by omega) hi₁_le M
  have hsum_lt_r :
      partialSumIic a (posBlockEnd a i) +
        negBlockRangeSum a (i + 1) (i + C₀ + M * (k₁ + 1)) < r := by
    linarith
  by_contra! hle
  let k := σ.symm (negBlockStart a (i + C₁))
  let y := negBlockStart a (i + C₁)
  let x := posBlockStart a (i + 1)
  have hy_nonpos : a y ≤ 0 := nonpos_of_mem_negBlock hha (negBlockStart_mem_negBlock hha (i + C₁))
  have hx_pos : 0 < a x := pos_of_mem_posBlock hha (posBlockStart_mem_posBlock hha (i + 1))
  have hr_lt : r < partialSum (a ∘ σ) k := ha.lt_partialSum_riemannPerm_of_nonpos hy_nonpos
  let S := (Finset.range k).image σ
  have hpart_eq : partialSum (a ∘ σ) k =
      (∑ z ∈ S.filter (fun z ↦ a z ≤ 0), a z) + ∑ z ∈ S.filter (fun z ↦ 0 < a z), a z := by
    have himg : ∑ z ∈ S, a z = partialSum (a ∘ σ) k := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h), partialSum_def]
      rfl
    rw [← himg, ← Finset.sum_filter_add_sum_filter_not S (fun z ↦ a z ≤ 0) a]
    simp only [not_le]
  have hS_neg : S.filter (fun z ↦ a z ≤ 0) = (Finset.range (i + C₁)).biUnion (negBlock a) :=
    filter_nonpos_image_range_of_eq_negBlockStart hha hR (σ.apply_symm_apply y)
  have hx_notMem : x ∉ S := by
    intro hxS
    obtain ⟨m, hm, hσm⟩ := Finset.mem_image.mp hxS
    rw [Finset.mem_range] at hm
    have hm_eq : m = σ.symm x := by rw [← hσm, σ.symm_apply_apply]
    change k ≤ σ.symm x at hle
    omega
  have hS_pos_sub :
      S.filter (fun z ↦ 0 < a z) ⊆ (Finset.range (i + 1)).biUnion (posBlock a) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact (mem_biUnion_range_posBlock_iff_lt hha hz.2).mpr
      (hR.lt_of_pos_notMem_image_range (mem_posIndices_iff.mpr hx_pos) hx_notMem hz.1 hz.2)
  have hpos_le :
      ∑ z ∈ S.filter (fun z ↦ 0 < a z), a z ≤ ∑ m ∈ Finset.range (i + 1), posBlockSum a m := by
    rw [← sum_biUnion_posBlock hha]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_pos_sub fun z hz _ ↦ by
      obtain ⟨m, _, hzm⟩ := Finset.mem_biUnion.mp hz
      exact le_of_lt (pos_of_mem_posBlock hha hzm)
  have hneg_eq :
      ∑ z ∈ S.filter (fun z ↦ a z ≤ 0), a z =
        (∑ m ∈ Finset.range (i + 1), negBlockSum a m) +
          negBlockRangeSum a (i + 1) (i + C₀ + M * (k₁ + 1)) := by
    rw [hS_neg, sum_biUnion_negBlock hha,
      negBlockRangeSum_eq_sum hha (i + 1) (i + C₀ + M * (k₁ + 1))]
    have hsplit : Finset.range (i + C₁) =
        Finset.range (i + 1) ∪ Finset.Icc (i + 1) (i + C₀ + M * (k₁ + 1)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      change m < i + (C₀ + M * (k₁ + 1) + 1) ↔ _
      omega
    have hdisj : Disjoint (Finset.range (i + 1))
        (Finset.Icc (i + 1) (i + C₀ + M * (k₁ + 1))) := by
      refine Finset.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
      rw [Finset.mem_range] at hm1
      rw [Finset.mem_Icc] at hm2
      omega
    rw [hsplit, Finset.sum_union hdisj]
  have hcomb : partialSum (a ∘ σ) k ≤
      partialSumIic a (posBlockEnd a i) +
        negBlockRangeSum a (i + 1) (i + C₀ + M * (k₁ + 1)) := by
    rw [hpart_eq, hneg_eq, partialSumIic_posBlockEnd hha ha0 i]
    linarith
  linarith

/-- Positive-lag bound for `riemannPerm a r` when `a 0 ≤ 0`: under `HasPosSubstantialProp a` and
existence of at least one Type R $\lambda$-permutation, there exist `J₀` and `C₂ ≥ 1` such that
for all `i > J₀`, `riemannPerm a r` selects `negBlockStart a (i + 1)` before
`posBlockStart a (i + C₂)`. -/
private theorem exists_pos_lag_bound_riemannPerm {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (ha0 : a 0 ≤ 0)
    (hne : (typeRLambdaSumSet a).Nonempty) (hp : HasPosSubstantialProp a) (r : ℝ) :
    ∃ J₀ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ i : ℕ, J₀ < i →
      (riemannPerm a r).symm (negBlockStart a (i + 1)) <
        (riemannPerm a r).symm (posBlockStart a (i + C₂)) := by
  have hha : HasAlternatingBlocks a := ha.hasAlternatingBlocks
  obtain ⟨r₀, hr₀⟩ := hne
  obtain ⟨σ₀, hR₀, hB₀', hlim₀⟩ := mem_typeRLambdaSumSet_iff.mp hr₀
  obtain ⟨C₀, hB₀⟩ := (hasBoundedBlockNumber_def σ₀).mp hB₀'
  have hC₀ : 1 ≤ C₀ := hB₀.one_le
  have hlim₀_sub := tendsto_permutedSumUpTo_of_injective (strictMono_negBlockEnd hha).injective
    hlim₀
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hlim₀_sub.eventually (lt_mem_nhds (by linarith : r₀ - 1 < r₀)))
  obtain ⟨k₂, ε₂, hε₂, i₂, hi₂⟩ := (hasPosSubstantialProp_def a).mp hp
  obtain ⟨M', hM'_div⟩ := exists_nat_gt ((r - (r₀ - 1)) / ε₂)
  have hM' : r < (r₀ - 1) + (M' : ℝ) * ε₂ := by
    have := (div_lt_iff₀ hε₂).mp hM'_div
    linarith
  let C₂ := C₀ + M' * (k₂ + 1)
  let J₀ := max N₀ i₂
  let σ := riemannPerm a r
  have hR : IsTypeRPerm a σ := ha.isTypeRPerm_riemannPerm r
  refine ⟨J₀, C₂, by omega, fun i hi ↦ ?_⟩
  have hN₀_le : N₀ ≤ i := by
    have : N₀ ≤ J₀ := le_max_left N₀ i₂
    omega
  have hi₂_le : i₂ ≤ i + C₀ - 1 := by
    have : i₂ ≤ J₀ := le_max_right N₀ i₂
    omega
  have horig_upp :
      r₀ - 1 < partialSumIic a (negBlockEnd a i) + posBlockRangeSum a i (i + C₀ - 1) :=
    lt_of_lt_of_le (hN₀ i hN₀_le) (permutedSumUpTo_negBlockEnd_orig_upper hha ha0 hR₀ hB₀ i)
  have hchunks := posBlockRangeSum_add_chunks_ge hha hi₂ (u := i) (v := i + C₀ - 1)
    (by omega) hi₂_le M'
  have hidx_eq : i + C₀ - 1 + M' * (k₂ + 1) = i + C₂ - 1 := by
    change i + C₀ - 1 + M' * (k₂ + 1) = i + (C₀ + M' * (k₂ + 1)) - 1
    omega
  rw [hidx_eq] at hchunks
  have hr_lt_sum :
      r < partialSumIic a (negBlockEnd a i) + posBlockRangeSum a i (i + C₂ - 1) := by
    linarith
  by_contra! hle
  let k := σ.symm (posBlockStart a (i + C₂))
  let x := posBlockStart a (i + C₂)
  let y := negBlockStart a (i + 1)
  have hx_pos : 0 < a x := pos_of_mem_posBlock hha (posBlockStart_mem_posBlock hha (i + C₂))
  have hy_nonpos : a y ≤ 0 := nonpos_of_mem_negBlock hha (negBlockStart_mem_negBlock hha (i + 1))
  have hpart_le_r : partialSum (a ∘ σ) k ≤ r := ha.partialSum_riemannPerm_le_of_pos hx_pos
  let S := (Finset.range k).image σ
  have hpart_eq : partialSum (a ∘ σ) k =
      (∑ z ∈ S.filter (fun z ↦ a z ≤ 0), a z) + ∑ z ∈ S.filter (fun z ↦ 0 < a z), a z := by
    have himg : ∑ z ∈ S, a z = partialSum (a ∘ σ) k := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h), partialSum_def]
      rfl
    rw [← himg, ← Finset.sum_filter_add_sum_filter_not S (fun z ↦ a z ≤ 0) a]
    simp only [not_le]
  have hS_pos : S.filter (fun z ↦ 0 < a z) = (Finset.range (i + C₂)).biUnion (posBlock a) :=
    filter_pos_image_range_of_eq_posBlockStart hha hR (σ.apply_symm_apply x)
  have hy_notMem : y ∉ S := by
    intro hyS
    obtain ⟨m, hm, hσm⟩ := Finset.mem_image.mp hyS
    rw [Finset.mem_range] at hm
    have hm_eq : m = σ.symm y := by rw [← hσm, σ.symm_apply_apply]
    change k ≤ σ.symm y at hle
    omega
  have hS_neg_sub :
      S.filter (fun z ↦ a z ≤ 0) ⊆ (Finset.range (i + 1)).biUnion (negBlock a) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact (mem_biUnion_range_negBlock_iff_lt hha hz.2).mpr
      (hR.lt_of_nonpos_notMem_image_range (mem_negIndices_iff.mpr hy_nonpos) hy_notMem hz.1 hz.2)
  have hneg_ge :
      ∑ m ∈ Finset.range (i + 1), negBlockSum a m ≤ ∑ z ∈ S.filter (fun z ↦ a z ≤ 0), a z := by
    rw [← sum_biUnion_negBlock hha]
    exact Finset.sum_le_sum_of_subset_of_nonpos hS_neg_sub fun z hz _ ↦ by
      obtain ⟨m, _, hzm⟩ := Finset.mem_biUnion.mp hz
      exact nonpos_of_mem_negBlock hha hzm
  have hpos_eq :
      ∑ z ∈ S.filter (fun z ↦ 0 < a z), a z =
        (∑ m ∈ Finset.range i, posBlockSum a m) + posBlockRangeSum a i (i + C₂ - 1) := by
    rw [hS_pos, sum_biUnion_posBlock hha, posBlockRangeSum_eq_sum hha i (i + C₂ - 1)]
    have hsplit : Finset.range (i + C₂) = Finset.range i ∪ Finset.Icc i (i + C₂ - 1) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      change m < i + (C₀ + M' * (k₂ + 1)) ↔ m < i ∨ i ≤ m ∧ m ≤ i + (C₀ + M' * (k₂ + 1)) - 1
      omega
    have hdisj : Disjoint (Finset.range i) (Finset.Icc i (i + C₂ - 1)) := by
      refine Finset.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
      rw [Finset.mem_range] at hm1
      rw [Finset.mem_Icc] at hm2
      omega
    rw [hsplit, Finset.sum_union hdisj]
  have hcomb :
      partialSumIic a (negBlockEnd a i) + posBlockRangeSum a i (i + C₂ - 1) ≤
        partialSum (a ∘ σ) k := by
    rw [hpart_eq, hpos_eq, partialSumIic_negBlockEnd hha ha0 i]
    linarith
  linarith

/-- Decomposes the positive part of `permPrefix σ n` under a Type R permutation into complete
positive blocks below `b_idx` together with an initial contiguous interval of block `b_idx`. -/
private theorem filter_pos_permPrefix_decomp {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (ha : HasAlternatingBlocks a) (hR : IsTypeRPerm a σ) {n : ℕ}
    (hpos : ((permPrefix σ n).filter (fun x ↦ 0 < a x)).Nonempty) :
    let F_pos := (permPrefix σ n).filter (fun x ↦ 0 < a x)
    let x_max := F_pos.max' hpos
    let b_idx := blockIndexOf (posIndices a) x_max
    posBlockStart a b_idx ≤ x_max ∧
      posBlockStart a b_idx ∈ permPrefix σ n ∧
      x_max ≤ posBlockEnd a b_idx ∧
      F_pos = (Finset.range b_idx).biUnion (posBlock a) ∪
        Finset.Icc (posBlockStart a b_idx) x_max := by
  intro F_pos x_max b_idx
  have hx_mem : x_max ∈ F_pos := Finset.max'_mem F_pos hpos
  obtain ⟨hx_F, hx_pos⟩ := Finset.mem_filter.mp hx_mem
  have hx_blk : x_max ∈ posBlock a b_idx :=
    (mem_posBlock_iff ha).mpr (mem_posBlockSet_iff.mpr ⟨hx_pos, rfl⟩)
  have hstart_le : posBlockStart a b_idx ≤ x_max := posBlockStart_le_of_mem ha hx_blk
  have hle_end : x_max ≤ posBlockEnd a b_idx := le_posBlockEnd_of_mem ha hx_blk
  have hstart_pos : 0 < a (posBlockStart a b_idx) :=
    pos_of_mem_posBlock ha (posBlockStart_mem_posBlock ha b_idx)
  have hstart_F : posBlockStart a b_idx ∈ permPrefix σ n :=
    hR.mem_permPrefix_of_le_pos hx_F hx_pos hstart_le hstart_pos
  refine ⟨hstart_le, hstart_F, hle_end, ?_⟩
  ext z
  rw [Finset.mem_union, Finset.mem_Icc]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hz_le : z ≤ x_max := Finset.le_max' F_pos z hz
    obtain ⟨_, hz_pos⟩ := Finset.mem_filter.mp hz
    rcases lt_or_ge z (posBlockStart a b_idx) with hlt | hge
    · exact Or.inl ((mem_biUnion_range_posBlock_iff_lt ha hz_pos).mpr hlt)
    · exact Or.inr ⟨hge, hz_le⟩
  · rcases hz with hzB | ⟨hge, hle⟩
    · obtain ⟨m, _, hzm⟩ := Finset.mem_biUnion.mp hzB
      have hz_pos : 0 < a z := pos_of_mem_posBlock ha hzm
      have hz_lt : z < posBlockStart a b_idx := (mem_biUnion_range_posBlock_iff_lt ha hz_pos).mp hzB
      exact Finset.mem_filter.mpr
        ⟨hR.mem_permPrefix_of_le_pos hx_F hx_pos (hz_lt.le.trans hstart_le) hz_pos, hz_pos⟩
    · have hz_blk : z ∈ posBlock a b_idx := by
        rw [posBlock_eq_icc ha b_idx, Finset.mem_Icc]
        exact ⟨hge, hle.trans hle_end⟩
      have hz_pos : 0 < a z := pos_of_mem_posBlock ha hz_blk
      exact Finset.mem_filter.mpr ⟨hR.mem_permPrefix_of_le_pos hx_F hx_pos hle hz_pos, hz_pos⟩

/-- Decomposes the nonpositive part of `permPrefix σ n` under a Type R permutation into complete
negative blocks below `a_idx` together with an initial contiguous interval of block `a_idx`. -/
private theorem filter_nonpos_permPrefix_decomp {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (ha : HasAlternatingBlocks a) (hR : IsTypeRPerm a σ) {n : ℕ}
    (hneg : ((permPrefix σ n).filter (fun x ↦ a x ≤ 0)).Nonempty) :
    let F_neg := (permPrefix σ n).filter (fun x ↦ a x ≤ 0)
    let y_max := F_neg.max' hneg
    let a_idx := blockIndexOf (negIndices a) y_max
    negBlockStart a a_idx ≤ y_max ∧
      negBlockStart a a_idx ∈ permPrefix σ n ∧
      y_max ≤ negBlockEnd a a_idx ∧
      F_neg = (Finset.range a_idx).biUnion (negBlock a) ∪
        Finset.Icc (negBlockStart a a_idx) y_max := by
  intro F_neg y_max a_idx
  have hy_mem : y_max ∈ F_neg := Finset.max'_mem F_neg hneg
  obtain ⟨hy_F, hy_nonpos⟩ := Finset.mem_filter.mp hy_mem
  have hy_blk : y_max ∈ negBlock a a_idx :=
    (mem_negBlock_iff ha).mpr (mem_negBlockSet_iff.mpr ⟨hy_nonpos, rfl⟩)
  have hstart_le : negBlockStart a a_idx ≤ y_max := negBlockStart_le_of_mem ha hy_blk
  have hle_end : y_max ≤ negBlockEnd a a_idx := le_negBlockEnd_of_mem ha hy_blk
  have hstart_nonpos : a (negBlockStart a a_idx) ≤ 0 :=
    nonpos_of_mem_negBlock ha (negBlockStart_mem_negBlock ha a_idx)
  have hstart_F : negBlockStart a a_idx ∈ permPrefix σ n :=
    hR.mem_permPrefix_of_le_nonpos hy_F hy_nonpos hstart_le hstart_nonpos
  refine ⟨hstart_le, hstart_F, hle_end, ?_⟩
  ext z
  rw [Finset.mem_union, Finset.mem_Icc]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hz_le : z ≤ y_max := Finset.le_max' F_neg z hz
    obtain ⟨_, hz_nonpos⟩ := Finset.mem_filter.mp hz
    rcases lt_or_ge z (negBlockStart a a_idx) with hlt | hge
    · exact Or.inl ((mem_biUnion_range_negBlock_iff_lt ha hz_nonpos).mpr hlt)
    · exact Or.inr ⟨hge, hz_le⟩
  · rcases hz with hzB | ⟨hge, hle⟩
    · obtain ⟨m, _, hzm⟩ := Finset.mem_biUnion.mp hzB
      have hz_nonpos : a z ≤ 0 := nonpos_of_mem_negBlock ha hzm
      have hz_lt : z < negBlockStart a a_idx :=
        (mem_biUnion_range_negBlock_iff_lt ha hz_nonpos).mp hzB
      exact Finset.mem_filter.mpr
        ⟨hR.mem_permPrefix_of_le_nonpos hy_F hy_nonpos (hz_lt.le.trans hstart_le) hz_nonpos,
          hz_nonpos⟩
    · have hz_blk : z ∈ negBlock a a_idx := by
        rw [negBlock_eq_icc ha a_idx, Finset.mem_Icc]
        exact ⟨hge, hle.trans hle_end⟩
      have hz_nonpos : a z ≤ 0 := nonpos_of_mem_negBlock ha hz_blk
      exact Finset.mem_filter.mpr
        ⟨hR.mem_permPrefix_of_le_nonpos hy_F hy_nonpos hle hz_nonpos, hz_nonpos⟩

private theorem finsetBlockCount_posBlock_tail_le {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    {m b_idx x : ℕ} (hx : posBlockStart a b_idx ≤ x) :
    finsetBlockCount ((Finset.Ico m b_idx).biUnion (posBlock a) ∪
      Finset.Icc (posBlockStart a b_idx) x) ≤ (b_idx - m) + 1 := by
  have h1 : finsetBlockCount ((Finset.Ico m b_idx).biUnion (posBlock a)) ≤ b_idx - m := by
    refine finsetBlockCount_biUnion_ico_le (posBlock a) m b_idx fun k _ ↦ ?_
    rw [posBlock_eq_icc ha k, finsetBlockCount_icc (posBlockStart_le_posBlockEnd ha k)]
  have h2 : finsetBlockCount (Finset.Icc (posBlockStart a b_idx) x) = 1 := finsetBlockCount_icc hx
  have hunion := finsetBlockCount_union_le
    ((Finset.Ico m b_idx).biUnion (posBlock a)) (Finset.Icc (posBlockStart a b_idx) x)
  omega

private theorem finsetBlockCount_negBlock_tail_le {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    {m a_idx y : ℕ} (hy : negBlockStart a a_idx ≤ y) :
    finsetBlockCount ((Finset.Ico m a_idx).biUnion (negBlock a) ∪
      Finset.Icc (negBlockStart a a_idx) y) ≤ (a_idx - m) + 1 := by
  have h1 : finsetBlockCount ((Finset.Ico m a_idx).biUnion (negBlock a)) ≤ a_idx - m := by
    refine finsetBlockCount_biUnion_ico_le (negBlock a) m a_idx fun k _ ↦ ?_
    rw [negBlock_eq_icc ha k, finsetBlockCount_icc (negBlockStart_le_negBlockEnd ha k)]
  have h2 : finsetBlockCount (Finset.Icc (negBlockStart a a_idx) y) = 1 := finsetBlockCount_icc hy
  have hunion := finsetBlockCount_union_le
    ((Finset.Ico m a_idx).biUnion (negBlock a)) (Finset.Icc (negBlockStart a a_idx) y)
  omega

private theorem biUnion_union_left (s t : Finset ℕ) (f : ℕ → Finset ℕ) :
    (s ∪ t).biUnion f = s.biUnion f ∪ t.biUnion f := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_union, or_and_right, exists_or]

private theorem union_six_reassoc (A B C D E H : Finset ℕ) :
    ((A ∪ B) ∪ C) ∪ ((D ∪ E) ∪ H) = ((A ∪ D) ∪ (B ∪ C)) ∪ (E ∪ H) := by
  ext z
  simp only [Finset.mem_union]
  refine ⟨?_, ?_⟩
  · rintro (((h | h) | h) | ((h | h) | h))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (((h | h) | (h | h)) | (h | h))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)

/-- Mutual block-lag bounds on a Type R permutation `σ` imply `HasBoundedBlockNumber σ`. -/
private theorem hasBoundedBlockNumber_of_lag_bounds {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0) (hR : IsTypeRPerm a σ)
    {I₀ C₁ J₀ C₂ : ℕ}
    (hneg_lag : ∀ i : ℕ, I₀ < i →
      σ.symm (posBlockStart a (i + 1)) < σ.symm (negBlockStart a (i + C₁)))
    (hpos_lag : ∀ i : ℕ, J₀ < i →
      σ.symm (negBlockStart a (i + 1)) < σ.symm (posBlockStart a (i + C₂))) :
    HasBoundedBlockNumber σ := by
  let K := max (I₀ + C₁) (J₀ + C₂)
  have hK₁ : I₀ + C₁ ≤ K := le_max_left _ _
  have hK₂ : J₀ + C₂ ≤ K := le_max_right _ _
  rw [hasBoundedBlockNumber_def]
  refine ⟨2 * K + 3, (isBoundedBlockNumber_def σ _).mpr fun n ↦ ?_⟩
  rw [blockNumberSeq_def]
  let F := permPrefix σ n
  change finsetBlockCount F ≤ 2 * K + 3
  let F_neg := F.filter (fun x ↦ a x ≤ 0)
  let F_pos := F.filter (fun x ↦ 0 < a x)
  have hF_split : F = F_neg ∪ F_pos := by
    ext z
    simp only [F_neg, F_pos, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hz ↦ (le_or_gt (a z) 0).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  rcases F_neg.eq_empty_or_nonempty with hneg_emp | hneg_ne
  · rcases F_pos.eq_empty_or_nonempty with hpos_emp | hpos_ne
    · rw [hF_split, hneg_emp, hpos_emp, Finset.empty_union, finsetBlockCount_empty]
      omega
    · obtain ⟨hx_start, hx_F, _, hFpos_eq⟩ := filter_pos_permPrefix_decomp ha hR hpos_ne
      let x_max := F_pos.max' hpos_ne
      let b_idx := blockIndexOf (posIndices a) x_max
      change posBlockStart a b_idx ≤ x_max at hx_start
      change F_pos = (Finset.range b_idx).biUnion (posBlock a) ∪
        Finset.Icc (posBlockStart a b_idx) x_max at hFpos_eq
      have hb_le : b_idx ≤ J₀ + C₂ := by
        by_contra! hgt
        let i := b_idx - C₂
        have hi_gt : J₀ < i := by omega
        have hi_eq : i + C₂ = b_idx := by omega
        have hlt := hpos_lag i hi_gt
        rw [hi_eq] at hlt
        have hn_mem : negBlockStart a (i + 1) ∈ F :=
          mem_permPrefix_iff.mpr (hlt.le.trans (mem_permPrefix_iff.mp hx_F))
        have hn_Fneg : negBlockStart a (i + 1) ∈ F_neg := Finset.mem_filter.mpr
          ⟨hn_mem, nonpos_of_mem_negBlock ha (negBlockStart_mem_negBlock ha (i + 1))⟩
        rw [hneg_emp] at hn_Fneg
        exact Finset.notMem_empty _ hn_Fneg
      rw [hF_split, hneg_emp, Finset.empty_union, hFpos_eq, Finset.range_eq_Ico]
      have hcnt := finsetBlockCount_posBlock_tail_le ha (m := 0) hx_start
      omega
  · obtain ⟨hy_start, hy_F, hy_end, hFneg_eq⟩ := filter_nonpos_permPrefix_decomp ha hR hneg_ne
    let y_max := F_neg.max' hneg_ne
    let a_idx := blockIndexOf (negIndices a) y_max
    change negBlockStart a a_idx ≤ y_max at hy_start
    change F_neg = (Finset.range a_idx).biUnion (negBlock a) ∪
      Finset.Icc (negBlockStart a a_idx) y_max at hFneg_eq
    rcases F_pos.eq_empty_or_nonempty with hpos_emp | hpos_ne
    · have ha_le : a_idx ≤ I₀ + C₁ := by
        by_contra! hgt
        let i := a_idx - C₁
        have hi_gt : I₀ < i := by omega
        have hi_eq : i + C₁ = a_idx := by omega
        have hlt := hneg_lag i hi_gt
        rw [hi_eq] at hlt
        have hp_mem : posBlockStart a (i + 1) ∈ F :=
          mem_permPrefix_iff.mpr (hlt.le.trans (mem_permPrefix_iff.mp hy_F))
        have hp_Fpos : posBlockStart a (i + 1) ∈ F_pos := Finset.mem_filter.mpr
          ⟨hp_mem, pos_of_mem_posBlock ha (posBlockStart_mem_posBlock ha (i + 1))⟩
        rw [hpos_emp] at hp_Fpos
        exact Finset.notMem_empty _ hp_Fpos
      rw [hF_split, hpos_emp, Finset.union_empty, hFneg_eq, Finset.range_eq_Ico]
      have hcnt := finsetBlockCount_negBlock_tail_le ha (m := 0) hy_start
      omega
    · obtain ⟨hx_start, hx_F, hx_end, hFpos_eq⟩ := filter_pos_permPrefix_decomp ha hR hpos_ne
      let x_max := F_pos.max' hpos_ne
      let b_idx := blockIndexOf (posIndices a) x_max
      change posBlockStart a b_idx ≤ x_max at hx_start
      change F_pos = (Finset.range b_idx).biUnion (posBlock a) ∪
        Finset.Icc (posBlockStart a b_idx) x_max at hFpos_eq
      have ha_bound : a_idx ≤ max (I₀ + C₁) (b_idx + C₁) := by
        by_cases hgt : I₀ + C₁ < a_idx
        · let i := a_idx - C₁
          have hi_gt : I₀ < i := by omega
          have hi_eq : i + C₁ = a_idx := by omega
          have hlt := hneg_lag i hi_gt
          rw [hi_eq] at hlt
          have hp_mem : posBlockStart a (i + 1) ∈ F :=
            mem_permPrefix_iff.mpr (hlt.le.trans (mem_permPrefix_iff.mp hy_F))
          have hp_Fpos : posBlockStart a (i + 1) ∈ F_pos := Finset.mem_filter.mpr
            ⟨hp_mem, pos_of_mem_posBlock ha (posBlockStart_mem_posBlock ha (i + 1))⟩
          have hp_le : posBlockStart a (i + 1) ≤ posBlockEnd a b_idx :=
            (Finset.le_max' F_pos _ hp_Fpos).trans hx_end
          have hib : i + 1 ≤ b_idx := by
            by_contra! hbi
            exact not_lt_of_ge hp_le (posBlockEnd_lt_posBlockStart_of_lt ha hbi)
          exact le_trans (by omega : a_idx ≤ b_idx + C₁) (le_max_right _ _)
        · exact le_trans (by omega : a_idx ≤ I₀ + C₁) (le_max_left _ _)
      have hb_bound : b_idx ≤ max (J₀ + C₂) (a_idx + C₂) := by
        by_cases hgt : J₀ + C₂ < b_idx
        · let i := b_idx - C₂
          have hi_gt : J₀ < i := by omega
          have hi_eq : i + C₂ = b_idx := by omega
          have hlt := hpos_lag i hi_gt
          rw [hi_eq] at hlt
          have hn_mem : negBlockStart a (i + 1) ∈ F :=
            mem_permPrefix_iff.mpr (hlt.le.trans (mem_permPrefix_iff.mp hx_F))
          have hn_Fneg : negBlockStart a (i + 1) ∈ F_neg := Finset.mem_filter.mpr
            ⟨hn_mem, nonpos_of_mem_negBlock ha (negBlockStart_mem_negBlock ha (i + 1))⟩
          have hn_le : negBlockStart a (i + 1) ≤ negBlockEnd a a_idx :=
            (Finset.le_max' F_neg _ hn_Fneg).trans hy_end
          have hia : i + 1 ≤ a_idx := by
            by_contra! hai
            exact not_lt_of_ge hn_le (negBlockEnd_lt_negBlockStart_of_lt ha hai)
          exact le_trans (by omega : b_idx ≤ a_idx + C₂) (le_max_right _ _)
        · exact le_trans (by omega : b_idx ≤ J₀ + C₂) (le_max_left _ _)
      let m := min a_idx b_idx
      have hma : m ≤ a_idx := min_le_left a_idx b_idx
      have hmb : m ≤ b_idx := min_le_right a_idx b_idx
      have ha_diff : a_idx - m ≤ K := by
        rcases le_max_iff.mp ha_bound with h1 | h2 <;>
          (have : m = a_idx ∨ m = b_idx := min_choice a_idx b_idx; omega)
      have hb_diff : b_idx - m ≤ K := by
        rcases le_max_iff.mp hb_bound with h1 | h2 <;>
          (have : m = a_idx ∨ m = b_idx := min_choice a_idx b_idx; omega)
      have hrng_a : Finset.range a_idx = Finset.range m ∪ Finset.Ico m a_idx := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hma]
      have hrng_b : Finset.range b_idx = Finset.range m ∪ Finset.Ico m b_idx := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hmb]
      let G_pre := (Finset.range m).biUnion (negBlock a) ∪ (Finset.range m).biUnion (posBlock a)
      let G_neg := (Finset.Ico m a_idx).biUnion (negBlock a) ∪
        Finset.Icc (negBlockStart a a_idx) y_max
      let G_pos := (Finset.Ico m b_idx).biUnion (posBlock a) ∪
        Finset.Icc (posBlockStart a b_idx) x_max
      have hF_three : F = (G_pre ∪ G_neg) ∪ G_pos := by
        rw [hF_split, hFneg_eq, hFpos_eq, hrng_a, hrng_b, biUnion_union_left, biUnion_union_left]
        exact union_six_reassoc _ _ _ _ _ _
      have hcnt_pre : finsetBlockCount G_pre ≤ 1 := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · have hGpre_emp : G_pre = ∅ := by
            change (Finset.range m).biUnion (negBlock a) ∪
              (Finset.range m).biUnion (posBlock a) = ∅
            simp [hm0]
          rw [hGpre_emp, finsetBlockCount_empty]
          omega
        · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have hGpre_eq : G_pre = Finset.Icc 0 (posBlockEnd a m') := by
            change (Finset.range m).biUnion (negBlock a) ∪
                (Finset.range m).biUnion (posBlock a) = _
            rw [hm', ← iic_posBlockEnd_eq ha ha0 m']
            ext z
            simp
          rw [hGpre_eq, finsetBlockCount_icc (Nat.zero_le _)]
      have hcnt_neg : finsetBlockCount G_neg ≤ K + 1 :=
        (finsetBlockCount_negBlock_tail_le ha hy_start).trans (Nat.add_le_add_right ha_diff 1)
      have hcnt_pos : finsetBlockCount G_pos ≤ K + 1 :=
        (finsetBlockCount_posBlock_tail_le ha hx_start).trans (Nat.add_le_add_right hb_diff 1)
      have u1 := finsetBlockCount_union_le (G_pre ∪ G_neg) G_pos
      have u2 := finsetBlockCount_union_le G_pre G_neg
      rw [hF_three]
      omega

private theorem typeRLambdaSumSet_eq_univ_of_nonpos_zero {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (ha0 : a 0 ≤ 0)
    (hne : (typeRLambdaSumSet a).Nonempty)
    (hp : HasPosSubstantialProp a) (hn : HasNegSubstantialProp a) :
    typeRLambdaSumSet a = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun r ↦ mem_typeRLambdaSumSet_iff.mpr ?_
  obtain ⟨I₀, C₁, _, hneg_lag⟩ := exists_neg_lag_bound_riemannPerm ha ha0 hne hn r
  obtain ⟨J₀, C₂, _, hpos_lag⟩ := exists_pos_lag_bound_riemannPerm ha ha0 hne hp r
  exact ⟨riemannPerm a r, ha.isTypeRPerm_riemannPerm r,
    hasBoundedBlockNumber_of_lag_bounds ha.hasAlternatingBlocks ha0
      (ha.isTypeRPerm_riemannPerm r) hneg_lag hpos_lag,
    ha.seriesTendsto_riemannPerm r⟩

/-- If `a` is conditionally divergent, `typeRLambdaSumSet a` is nonempty, and `a` satisfies both
`HasPosSubstantialProp a` and `HasNegSubstantialProp a`, then `typeRLambdaSumSet a = Set.univ`. -/
theorem typeRLambdaSumSet_eq_univ {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a)
    (hne : (typeRLambdaSumSet a).Nonempty)
    (hp : HasPosSubstantialProp a)
    (hn : HasNegSubstantialProp a) :
    typeRLambdaSumSet a = Set.univ := by
  have ha' : IsConditionallyDivergent (prependZero a) :=
    isConditionallyDivergent_prependZero_iff.mpr ha
  have hne' : (typeRLambdaSumSet (prependZero a)).Nonempty := by
    rwa [typeRLambdaSumSet_prependZero]
  have hp' : HasPosSubstantialProp (prependZero a) :=
    (hasPosSubstantialProp_prependZero_iff ha.hasAlternatingBlocks).mpr hp
  have hn' : HasNegSubstantialProp (prependZero a) :=
    (hasNegSubstantialProp_prependZero_iff ha.hasAlternatingBlocks).mpr hn
  rw [← typeRLambdaSumSet_prependZero a]
  exact typeRLambdaSumSet_eq_univ_of_nonpos_zero ha' (prependZero_zero_nonpos a) hne' hp' hn'

/-! ### Case (2): Subsingleton and Singleton under Violation of Substantial Properties -/

private theorem not_lt_of_mem_typeRLambdaSumSet_of_nonpos_zero {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (ha0 : a 0 ≤ 0)
    (hnot : ¬ HasPosSubstantialProp a ∨ ¬ HasNegSubstantialProp a)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ typeRLambdaSumSet a) (hr₂ : r₂ ∈ typeRLambdaSumSet a)
    (hlt : r₂ < r₁) : False := by
  have hha : HasAlternatingBlocks a := ha.hasAlternatingBlocks
  obtain ⟨σ₁, hR₁, hB₁', hlim₁⟩ := mem_typeRLambdaSumSet_iff.mp hr₁
  obtain ⟨σ₂, hR₂, hB₂', hlim₂⟩ := mem_typeRLambdaSumSet_iff.mp hr₂
  obtain ⟨C₁, hB₁⟩ := (hasBoundedBlockNumber_def σ₁).mp hB₁'
  obtain ⟨C₂, hB₂⟩ := (hasBoundedBlockNumber_def σ₂).mp hB₂'
  let C := max C₁ C₂
  have hC1 : 1 ≤ C := hB₁.one_le.trans (le_max_left C₁ C₂)
  have hBC₁ : IsBoundedBlockNumber σ₁ C := hB₁.mono (le_max_left C₁ C₂)
  have hBC₂ : IsBoundedBlockNumber σ₂ C := hB₂.mono (le_max_right C₁ C₂)
  let ε : ℝ := (r₁ - r₂) / 4
  have hε : 0 < ε := by
    change 0 < (r₁ - r₂) / 4
    linarith
  have hlim₁_sub := tendsto_permutedSumUpTo_of_injective (strictMono_negBlockEnd hha).injective
    hlim₁
  have hlim₂_sub := tendsto_permutedSumUpTo_of_injective (strictMono_negBlockEnd hha).injective
    hlim₂
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp
    (hlim₁_sub.eventually (lt_mem_nhds (by linarith : r₁ - ε < r₁)))
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    (hlim₂_sub.eventually (gt_mem_nhds (by linarith : r₂ < r₂ + ε)))
  let k₀ := max (max i₀ j₀) C
  have hk₀_C : C ≤ k₀ := le_max_right _ _
  have hk₀_i₀ : i₀ ≤ k₀ := (le_max_left i₀ j₀).trans (le_max_left _ _)
  have hk₀_j₀ : j₀ ≤ k₀ := (le_max_right i₀ j₀).trans (le_max_left _ _)
  have hlow₁ : ∀ i ≥ k₀, r₁ - ε < negBlockRangeSum a 0 i + posBlockRangeSum a 0 (i + C - 1) := by
    intro i hi
    exact lt_of_lt_of_le (hi₀ i (hk₀_i₀.trans hi))
      (permutedSumUpTo_negBlockEnd_rangeSum_bounds hha ha0 hR₁ hBC₁ (hk₀_C.trans hi)).2
  have hupp₂ : ∀ j ≥ k₀, negBlockRangeSum a 0 j + posBlockRangeSum a 0 (j - C) < r₂ + ε := by
    intro j hj
    exact lt_of_le_of_lt
      (permutedSumUpTo_negBlockEnd_rangeSum_bounds hha ha0 hR₂ hBC₂ (hk₀_C.trans hj)).1
      (hj₀ j (hk₀_j₀.trans hj))
  have heps_gap : (r₁ - ε) - (r₂ + ε) = (r₁ - r₂) / 2 := by
    change (r₁ - (r₁ - r₂) / 4) - (r₂ + (r₁ - r₂) / 4) = (r₁ - r₂) / 2
    ring
  rcases hnot with hnotP | hnotN
  · refine hnotP ((hasPosSubstantialProp_def a).mpr ⟨2 * C - 2, (r₁ - r₂) / 2, by linarith,
      k₀, fun u hu ↦ ?_⟩)
    have hu1 : 1 ≤ u := by omega
    let i := u + C - 1
    have hi_ge : k₀ ≤ i := by omega
    have h1 := hlow₁ i hi_ge
    have h2 := hupp₂ i hi_ge
    have hi_sub : i - C = u - 1 := by omega
    have hi_add : i + C - 1 = u + (2 * C - 2) := by omega
    rw [hi_sub] at h2
    rw [hi_add, posBlockRangeSum_split hha (Nat.zero_le (u - 1)) (by omega : u - 1 ≤ _),
      (by omega : u - 1 + 1 = u)] at h1
    linarith
  · refine hnotN ((hasNegSubstantialProp_def a).mpr ⟨2 * C - 2, (r₁ - r₂) / 2, by linarith,
      k₀, fun u hu ↦ ?_⟩)
    have hu1 : 1 ≤ u := by omega
    let i := u - 1
    let j := u + (2 * C - 2)
    have hi_ge : k₀ ≤ i := by omega
    have hj_ge : k₀ ≤ j := by omega
    have h1 := hlow₁ i hi_ge
    have h2 := hupp₂ j hj_ge
    have hj_sub : j - C = i + C - 1 := by omega
    rw [hj_sub, negBlockRangeSum_split hha (Nat.zero_le i) (by omega : i ≤ j),
      (by omega : i + 1 = u)] at h2
    linarith

/-- If `a` is conditionally divergent and fails either `HasPosSubstantialProp a` or
`HasNegSubstantialProp a`, then `typeRLambdaSumSet a` contains at most one real number. -/
theorem typeRLambdaSumSet_subsingleton {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a)
    (hnot : ¬ HasPosSubstantialProp a ∨ ¬ HasNegSubstantialProp a) :
    (typeRLambdaSumSet a).Subsingleton := by
  rw [← typeRLambdaSumSet_prependZero a]
  have ha' : IsConditionallyDivergent (prependZero a) :=
    isConditionallyDivergent_prependZero_iff.mpr ha
  have hnot' : ¬ HasPosSubstantialProp (prependZero a) ∨
      ¬ HasNegSubstantialProp (prependZero a) := by
    rwa [hasPosSubstantialProp_prependZero_iff ha.hasAlternatingBlocks,
      hasNegSubstantialProp_prependZero_iff ha.hasAlternatingBlocks]
  intro r₁ hr₁ r₂ hr₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (not_lt_of_mem_typeRLambdaSumSet_of_nonpos_zero ha' (prependZero_zero_nonpos a)
      hnot' hr₂ hr₁ hlt).elim
  · rfl
  · exact (not_lt_of_mem_typeRLambdaSumSet_of_nonpos_zero ha' (prependZero_zero_nonpos a)
      hnot' hr₁ hr₂ hgt).elim

/-- If `a` is conditionally divergent, `typeRLambdaSumSet a` is nonempty, and `a` fails either
`HasPosSubstantialProp a` or `HasNegSubstantialProp a`, then `typeRLambdaSumSet a` is a singleton
`{r}`. -/
theorem typeRLambdaSumSet_eq_singleton {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a)
    (hne : (typeRLambdaSumSet a).Nonempty)
    (hnot : ¬ HasPosSubstantialProp a ∨ ¬ HasNegSubstantialProp a) :
    ∃ r : ℝ, typeRLambdaSumSet a = {r} := by
  obtain ⟨r, hr⟩ := hne
  have hsub := typeRLambdaSumSet_subsingleton ha hnot
  exact ⟨r, Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hsub hx hr))
    (Set.singleton_subset_iff.mpr hr)⟩

/-! ### Sharp Equivalences, Combined Classification, and Unconditional Trichotomy -/

/-- For any conditionally divergent series `a`, `typeRLambdaSumSet a = Set.univ` if and only if
`typeRLambdaSumSet a` is nonempty and both `HasPosSubstantialProp a` and `HasNegSubstantialProp a`
hold. -/
theorem typeRLambdaSumSet_eq_univ_iff {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) :
    typeRLambdaSumSet a = Set.univ ↔
      (typeRLambdaSumSet a).Nonempty ∧ HasPosSubstantialProp a ∧ HasNegSubstantialProp a := by
  refine ⟨fun huniv ↦ ?_, fun ⟨hne, hp, hn⟩ ↦ typeRLambdaSumSet_eq_univ ha hne hp hn⟩
  have h0 : (0 : ℝ) ∈ typeRLambdaSumSet a := by simp [huniv]
  have h1 : (1 : ℝ) ∈ typeRLambdaSumSet a := by simp [huniv]
  refine ⟨⟨0, h0⟩, ?_, ?_⟩
  · by_contra hnotP
    have h01 : (0 : ℝ) = 1 := typeRLambdaSumSet_subsingleton ha (Or.inl hnotP) h0 h1
    linarith
  · by_contra hnotN
    have h01 : (0 : ℝ) = 1 := typeRLambdaSumSet_subsingleton ha (Or.inr hnotN) h0 h1
    linarith

/-- For any conditionally divergent series `a` with nonempty `typeRLambdaSumSet a`, the sum set is
a singleton if and only if `a` fails `HasPosSubstantialProp a` or fails
`HasNegSubstantialProp a`. -/
theorem exists_typeRLambdaSumSet_eq_singleton_iff {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a)
    (hne : (typeRLambdaSumSet a).Nonempty) :
    (∃ r : ℝ, typeRLambdaSumSet a = {r}) ↔
      (¬ HasPosSubstantialProp a ∨ ¬ HasNegSubstantialProp a) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, typeRLambdaSumSet_eq_singleton ha hne⟩
  by_contra! hboth
  have huniv : (Set.univ : Set ℝ) = {r} :=
    (typeRLambdaSumSet_eq_univ ha hne hboth.1 hboth.2).symm.trans hr
  have h0 : (0 : ℝ) = r := by simpa [huniv] using (Set.mem_univ (0 : ℝ))
  have h1 : (1 : ℝ) = r := by simpa [huniv] using (Set.mem_univ (1 : ℝ))
  linarith

/-- Complete classification of `typeRLambdaSumSet a` for any conditionally divergent series `a`:
either no Type R $\lambda$-permutation exists and `typeRLambdaSumSet a = ∅`, or
`typeRLambdaSumSet a` is nonempty and equals `Set.univ` when both substantial properties hold and
a singleton `{r}` otherwise. -/
theorem typeRLambdaSumSet_classification {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) :
    (¬ (∃ σ : Equiv.Perm ℕ, IsTypeRLambdaPerm a σ) ∧ typeRLambdaSumSet a = ∅) ∨
    ((typeRLambdaSumSet a).Nonempty ∧
      ((HasPosSubstantialProp a ∧ HasNegSubstantialProp a ∧
          typeRLambdaSumSet a = Set.univ) ∨
       ((¬ HasPosSubstantialProp a ∨ ¬ HasNegSubstantialProp a) ∧
          ∃ r : ℝ, typeRLambdaSumSet a = {r}))) := by
  by_cases hex : ∃ σ : Equiv.Perm ℕ, IsTypeRLambdaPerm a σ
  · have hne : (typeRLambdaSumSet a).Nonempty := typeRLambdaSumSet_nonempty_iff.mpr hex
    refine Or.inr ⟨hne, ?_⟩
    by_cases hp : HasPosSubstantialProp a
    · by_cases hn : HasNegSubstantialProp a
      · exact Or.inl ⟨hp, hn, typeRLambdaSumSet_eq_univ ha hne hp hn⟩
      · exact Or.inr ⟨Or.inr hn, typeRLambdaSumSet_eq_singleton ha hne (Or.inr hn)⟩
    · exact Or.inr ⟨Or.inl hp, typeRLambdaSumSet_eq_singleton ha hne (Or.inl hp)⟩
  · exact Or.inl ⟨hex, typeRLambdaSumSet_eq_empty_of_not_exists hex⟩

/-- Unconditional trichotomy for the Type R $\lambda$-permutation sum set of any conditionally
divergent real series `a`: `typeRLambdaSumSet a` is either `∅`, a singleton `{r}`, or `Set.univ`. -/
theorem typeRLambdaSumSet_trichotomy {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) :
    typeRLambdaSumSet a = ∅ ∨
      (∃ r : ℝ, typeRLambdaSumSet a = {r}) ∨
      typeRLambdaSumSet a = Set.univ := by
  rcases typeRLambdaSumSet_classification ha with ⟨_, hemp⟩ | ⟨_, ⟨_, _, huniv⟩ | ⟨_, hsing⟩⟩
  · exact Or.inl hemp
  · exact Or.inr (Or.inr huniv)
  · exact Or.inr (Or.inl hsing)

/-- Trichotomy formulated directly in terms of Velleman's $\lambda$-permutations: for any
conditionally divergent real series `a`, the set of limits achieved by permutations that are both
Type R on `a` and $\lambda$-permutations is either `∅`, a singleton `{r}`, or `Set.univ`. -/
theorem setOf_isTypeRPerm_and_isLambdaPerm_trichotomy {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) :
    {r : ℝ | ∃ σ : Equiv.Perm ℕ, IsTypeRPerm a σ ∧ IsLambdaPerm σ ∧ FixesSeriesTo a σ r} = ∅ ∨
      (∃ r : ℝ,
        {s : ℝ | ∃ σ : Equiv.Perm ℕ,
          IsTypeRPerm a σ ∧ IsLambdaPerm σ ∧ FixesSeriesTo a σ s} = {r}) ∨
      {r : ℝ | ∃ σ : Equiv.Perm ℕ,
        IsTypeRPerm a σ ∧ IsLambdaPerm σ ∧ FixesSeriesTo a σ r} = Set.univ := by
  rw [← typeRLambdaSumSet_eq_setOf_isLambdaPerm ha]
  exact typeRLambdaSumSet_trichotomy ha

end Papers.arxiv_2507_20062
