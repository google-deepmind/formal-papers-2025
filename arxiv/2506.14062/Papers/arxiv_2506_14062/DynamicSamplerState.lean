module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilith Orion Hafner, Adriano Meligrana,
   "Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision
   Weights", arXiv:2506.14062 (v2), https://arxiv.org/abs/2506.14062. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14062.Amortization
public import Papers.arxiv_2506_14062.IntraLevel
public import Papers.arxiv_2506_14062.Model
public import Papers.arxiv_2506_14062.ShiftPolicy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stateful EBUS Sampler Structure, Invariants, and Pre-Sample Lazy Shift Restoration

Formalizes the stateful Exact BUcket Sampling (`EBUSSampler`) data structure, `DynamicBucketTable`
item-weight and bounded-capacity invariants, choice-free slot bijections, word-RAM bit-width bounds,
internal summary-repair primitives, empty initialization, and pre-sample lazy shift restoration
(`arXiv:2506.14062v2`) in Lean with standard Lean axioms.

## Main declarations
- `DynamicBucketTable`: `deleteItem_itemWeight_self`, `deleteItem_itemWeight_ne`,
  `updateItem_itemWeight`, `insertItem_levelSigSumOfTable`, `deleteItem_levelSigSumOfTable`,
  `HasBoundedCapacity`, `empty_hasBoundedCapacity`, `insertItem_hasBoundedCapacity`,
  `deleteItem_hasBoundedCapacity`, `updateItem_hasBoundedCapacity`,
  `applyUpdates_hasBoundedCapacity`, `ofWeights_hasBoundedCapacity`,
  `HasBoundedCapacity.sum_cap_le_activeItemCount`, `sum_cap_le`.
- `lazyIncreaseShift_gt_of_not_good`: strict shift increase when `totalApproxWeight < 2 ^ K`.
- `EBUSSampler`: `weights`, `map_level_sig_weights`, `activeCount_weights`,
  `sigSum_eq_levelSigSum`, `approx_eq_approxLevelWeight`, `totalApprox_eq_totalApproxWeight`,
  `isSafeShift`, `approx_lt_two_pow_b`, `totalApprox_lt_two_pow_b`, `sigSum_lt_two_pow_two_mul_b`,
  `levelSlotEquiv`, `empty`, `prepareSample`, `prepareSample_summaryUpdates_le`,
  `prepareSampleCoarseReads`, `prepareSample_totalWork_le`.

## Source correspondence
- `lineno-lipics-v2021-sample-article.tex`:
  - Sections 3.1, 3.3–3.5 (`thm:global-shift-adjustments`, `thm:max-updated-levels`,
    and `thm:main-guarantee`).
  - Appendix B (`sec:restoration-levels`: `lem:upper-half-recomputation`,
    `cor:repair-upward-shift`).

## Formalization notes
All definitions and theorems in this module follow Sections 3.1, 3.3–3.5 and Appendix B of
`arXiv:2506.14062v2` directly; see `Papers/arxiv-2506.14062/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2506_14062

open scoped BigOperators

namespace DynamicBucketTable
private lemma getElem_congr_coll {α : Type*} {xs ys : List α} (h : xs = ys) (i : ℕ)
    (hx : i < xs.length) (hy : i < ys.length) : xs[i]'hx = ys[i]'hy := by subst h; rfl
section
variable {N n : ℕ}
/-- Swap-and-pop deletion of item `j` sets `itemWeight j` to `none`. -/
@[simp, grind =] theorem deleteItem_itemWeight_self (p : DynArrayPolicy)
    (t : DynamicBucketTable N n) (j : Fin n) : (t.deleteItem p j).1.itemWeight j = none :=
  itemWeight_of_locator_none _ (t.deleteItem_locator_self p j)
/-- Swap-and-pop deletion of item `j` preserves `itemWeight k` for every `k ≠ j`. -/
theorem deleteItem_itemWeight_ne (p : DynArrayPolicy) (t : DynamicBucketTable N n) (j : Fin n)
    {k : Fin n} (hne : k ≠ j) : (t.deleteItem p j).1.itemWeight k = t.itemWeight k := by
  change (match h : t.locator j with
    | none => (t, 0) | some (ℓ, p₀) => t.deleteItemAt p j ℓ p₀ h).1.itemWeight k = t.itemWeight k
  split; · rfl
  next ℓ p₀ h =>
    set t' := (t.deleteItemAt p j ℓ p₀ h).1; obtain ⟨hp₀, hj_val⟩ := (t.hloc j ℓ p₀).mp h
    have hlast := Nat.sub_lt (Nat.zero_lt_of_lt hp₀) Nat.one_pos
    set lastE := (t.entries ℓ)[(t.entries ℓ).length - 1]'hlast
    have hsp (i : ℕ) (h1 : i < (t'.entries ℓ).length)
        (h2 : i < (listSwapPop (t.entries ℓ) p₀ hp₀).length) :
        (t'.entries ℓ)[i]'h1 = (listSwapPop (t.entries ℓ) p₀ hp₀)[i]'h2 :=
      getElem_congr_coll (by change (if ℓ = ℓ then _ else _) = _; simp) i h1 h2
    by_cases hklast : k = lastE.2
    · subst hklast; have hp₀_ne : p₀ ≠ (t.entries ℓ).length - 1 := fun e ↦ hne
        ((congrArg Prod.snd (by congr 1 : (t.entries ℓ)[p₀]'hp₀ = lastE)).symm.trans hj_val)
      have hloc' : t'.locator lastE.2 = some (ℓ, p₀) := by
        change (if lastE.2 = j then none else if lastE.2 = lastE.2 then _ else _) = _; simp [hne]
      rw [itemWeight_of_locator_some t' hloc', itemWeight_of_locator_some t
        ((t.hloc lastE.2 ℓ _).mpr ⟨hlast, rfl⟩)]; congr 2
      rw [hsp p₀ _ (by rw [listSwapPop_length]; omega), listSwapPop_getElem]; simp
    · have hloc' : t'.locator k = t.locator k := by
        change (if k = j then none else if k = lastE.2 then _ else _) = _; simp [hne, hklast]
      rcases hk : t.locator k with _ | ⟨ℓ', pk⟩
      · rw [itemWeight_of_locator_none t' (hloc'.trans hk), itemWeight_of_locator_none t hk]
      · rw [itemWeight_of_locator_some t' (hloc'.trans hk), itemWeight_of_locator_some t hk]
        obtain ⟨hpk, hvalk⟩ := (t.hloc k ℓ' pk).mp hk; congr 2; by_cases hℓ : ℓ' = ℓ
        · subst hℓ
          have hpk_last : pk ≠ (t.entries ℓ').length - 1 := by rintro rfl; exact hklast hvalk.symm
          have hpk_p₀ : pk ≠ p₀ := by rintro rfl; exact hne (hvalk.symm.trans hj_val)
          rw [hsp pk _ (by rw [listSwapPop_length]; omega), listSwapPop_getElem]
          simp [hpk_p₀.symm]
        · exact congrArg Prod.fst (getElem_congr_coll
            (by change (if ℓ' = ℓ then _ else _) = _; simp [hℓ]) pk _ hpk)
/-- Logical update of item `j` to `w` updates `t.itemWeight` via `Function.update`. -/
@[simp, grind =] theorem updateItem_itemWeight (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (w : Option (Fin N × ℕ)) (k : Fin n) :
    (t.updateItem p j w).1.itemWeight k = Function.update t.itemWeight j w k := by
  rcases w with _ | ⟨ℓ, σ⟩
  · change (t.deleteItem p j).1.itemWeight k = _; by_cases hkj : k = j; { subst hkj; simp }
    rw [t.deleteItem_itemWeight_ne p j hkj, Function.update_of_ne hkj]
  · change ((t.deleteItem p j).1.insertItem p j ℓ σ
      (t.deleteItem_locator_self p j)).1.itemWeight k = _
    by_cases hkj : k = j; { subst hkj; rw [insertItem_itemWeight_self]; simp }
    rw [insertItem_itemWeight_ne _ _ _ _ _ _ hkj, t.deleteItem_itemWeight_ne p j hkj,
      Function.update_of_ne hkj]
/-- Inserting `(σ, j)` into `ℓ` adds `σ` to `levelSigSumOfTable ℓ` and `0` elsewhere. -/
theorem insertItem_levelSigSumOfTable (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ : Fin N) (σ : ℕ) (hnone : t.locator j = none) (ℓ' : Fin N) :
    (t.insertItem p j ℓ σ hnone).1.levelSigSumOfTable ℓ' =
      t.levelSigSumOfTable ℓ' + if ℓ' = ℓ then σ else 0 := by
  change ((if ℓ' = ℓ then t.entries ℓ ++ [(σ, j)] else t.entries ℓ').map Prod.fst).sum =
    ((t.entries ℓ').map Prod.fst).sum + if ℓ' = ℓ then σ else 0
  split_ifs with hℓ <;> [subst hℓ; skip] <;> simp
/-- Deleting item `j` subtracts its stored significand from its old level and `0` elsewhere. -/
theorem deleteItem_levelSigSumOfTable (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ' : Fin N) : (t.deleteItem p j).1.levelSigSumOfTable ℓ' =
      t.levelSigSumOfTable ℓ' - match t.itemWeight j with
        | none => 0 | some (ℓ_old, σ_old) => if ℓ' = ℓ_old then σ_old else 0 := by
  suffices h : (t.deleteItem p j).1.levelSigSumOfTable ℓ' + (match t.itemWeight j with
      | none => 0 | some (ℓ_old, σ_old) => if ℓ' = ℓ_old then σ_old else 0) =
      t.levelSigSumOfTable ℓ' by omega
  change (match h : t.locator j with
    | none => (t, 0) | some (ℓ_old, p₀) => t.deleteItemAt p j ℓ_old p₀ h).1.levelSigSumOfTable ℓ'
    + _ = _; split; · next h => rw [itemWeight_of_locator_none t h]; simp
  next ℓ_old p₀ h =>
    rw [itemWeight_of_locator_some t h]; have hp₀ := ((t.hloc j ℓ_old p₀).mp h).1
    change ((if ℓ' = ℓ_old then listSwapPop (t.entries ℓ_old) p₀ hp₀
        else t.entries ℓ').map Prod.fst).sum +
      (if ℓ' = ℓ_old then ((t.entries ℓ_old)[p₀]'hp₀).1 else 0) = _
    split_ifs with hℓ; { subst hℓ; exact listSwapPop_fst_sum (t.entries ℓ') p₀ hp₀ }; simp; rfl
/-- Per-level capacity invariant `cap ℓ ≤ max 1 ((1 / p.threshold) * |V_ℓ|)`. -/
def HasBoundedCapacity (p : DynArrayPolicy) (t : DynamicBucketTable N n) : Prop :=
  ∀ ℓ : Fin N, (t.cap ℓ : ℝ) ≤ max (1 : ℝ) ((1 / p.threshold) * ((t.entries ℓ).length : ℝ))
/-- Unfolding formula for `DynamicBucketTable.HasBoundedCapacity`. -/
lemma hasBoundedCapacity_def (p : DynArrayPolicy) (t : DynamicBucketTable N n) :
    t.HasBoundedCapacity p = (∀ ℓ : Fin N,
      (t.cap ℓ : ℝ) ≤ max (1 : ℝ) ((1 / p.threshold) * ((t.entries ℓ).length : ℝ))) := by rfl
/-- Characterization of `DynamicBucketTable.HasBoundedCapacity`. -/
@[simp, grind =] lemma hasBoundedCapacity_iff (p : DynArrayPolicy) (t : DynamicBucketTable N n) :
    t.HasBoundedCapacity p ↔ ∀ ℓ : Fin N,
      (t.cap ℓ : ℝ) ≤ max (1 : ℝ) ((1 / p.threshold) * ((t.entries ℓ).length : ℝ)) := by rfl
/-- `DynamicBucketTable.empty` satisfies `HasBoundedCapacity` for every policy `p`. -/
theorem empty_hasBoundedCapacity (N n : ℕ) (p : DynArrayPolicy) :
    (empty N n).HasBoundedCapacity p := by
  rw [hasBoundedCapacity_iff]; intro _; change ((1 : ℕ) : ℝ) ≤ _; push_cast; exact le_max_left 1 _
private lemma step_hasBoundedCapacity (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    {t t' : DynamicBucketTable N n} (hb : t.HasBoundedCapacity p) (ℓ : Fin N) (op : DynArrayOp)
    (hcap : ∀ ℓ', t'.cap ℓ' =
      if ℓ' = ℓ then (dynArrayStep p (t.bucketBuffer ℓ) op).1.cap else t.cap ℓ')
    (hlen : (t'.entries ℓ).length = (dynArrayStep p (t.bucketBuffer ℓ) op).1.size)
    (hother : ∀ ℓ' ≠ ℓ, (t'.entries ℓ').length = (t.entries ℓ').length) :
    t'.HasBoundedCapacity p := by
  rw [hasBoundedCapacity_iff] at hb ⊢; intro ℓ'; rw [hcap ℓ']; by_cases hℓ : ℓ' = ℓ
  · subst hℓ; simp only [↓reduceIte, hlen]; exact dynArrayStep_capacity_le p hp ht _ op (hb ℓ')
  · simp only [hℓ, ↓reduceIte, hother ℓ' hℓ]; exact hb ℓ'
/-- Under an eager policy with `0 < p.threshold`, `insertItem` preserves `HasBoundedCapacity`. -/
theorem insertItem_hasBoundedCapacity (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    {t : DynamicBucketTable N n} (hb : t.HasBoundedCapacity p) (j : Fin n) (ℓ : Fin N) (σ : ℕ)
    (hnone : t.locator j = none) : (t.insertItem p j ℓ σ hnone).1.HasBoundedCapacity p :=
  step_hasBoundedCapacity p hp ht hb ℓ .push (fun _ ↦ rfl)
    (by change (if ℓ = ℓ then t.entries ℓ ++ [(σ, j)] else _).length = (t.entries ℓ).length + 1
        simp)
    fun ℓ' hℓ ↦ by change (if ℓ' = ℓ then _ else t.entries ℓ').length = _; simp [hℓ]
/-- Under an eager policy with `0 < p.threshold`, `deleteItem` preserves `HasBoundedCapacity`. -/
theorem deleteItem_hasBoundedCapacity (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    {t : DynamicBucketTable N n} (hb : t.HasBoundedCapacity p) (j : Fin n) :
    (t.deleteItem p j).1.HasBoundedCapacity p := by
  change (match h : t.locator j with
    | none => (t, 0) | some (ℓ, p₀) => t.deleteItemAt p j ℓ p₀ h).1.HasBoundedCapacity p
  split; · exact hb
  next ℓ p₀ _ =>
    exact step_hasBoundedCapacity p hp ht hb ℓ .pop (fun _ ↦ rfl)
      (by change (if ℓ = ℓ then listSwapPop _ _ _ else _).length = (t.entries ℓ).length - 1
          simp [listSwapPop_length])
      fun ℓ' hℓ ↦ by change (if ℓ' = ℓ then _ else t.entries ℓ').length = _; simp [hℓ]
/-- Under an eager policy with `0 < p.threshold`, `updateItem` preserves `HasBoundedCapacity`. -/
theorem updateItem_hasBoundedCapacity (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    {t : DynamicBucketTable N n} (hb : t.HasBoundedCapacity p) (j : Fin n)
    (w : Option (Fin N × ℕ)) : (t.updateItem p j w).1.HasBoundedCapacity p := by
  have hd := deleteItem_hasBoundedCapacity p hp ht hb j; rcases w with _ | ⟨ℓ, σ⟩; · exact hd
  exact insertItem_hasBoundedCapacity p hp ht hd j ℓ σ (t.deleteItem_locator_self p j)
/-- Under an eager policy with `0 < p.threshold`, `applyUpdates` preserves bounded capacity. -/
theorem applyUpdates_hasBoundedCapacity (p : DynArrayPolicy) (hp : p.IsEager)
    (ht : 0 < p.threshold) {t : DynamicBucketTable N n} (hb : t.HasBoundedCapacity p)
    (us : List (Fin n × Option (Fin N × ℕ))) : (applyUpdates p t us).1.HasBoundedCapacity p := by
  induction us generalizing t with
  | nil => exact hb
  | cons u _ ih => exact ih (updateItem_hasBoundedCapacity p hp ht hb u.1 u.2)
private lemma ofWeightsAux_hasBoundedCapacity (p : DynArrayPolicy) (hp : p.IsEager)
    (ht : 0 < p.threshold) (w : Fin n → Option (Fin N × ℕ)) (js : List (Fin n)) (hnd : js.Nodup)
    (t : DynamicBucketTable N n) (h0 : ∀ j ∈ js, t.locator j = none)
    (hb : t.HasBoundedCapacity p) : (ofWeightsAux p w js hnd t h0).1.HasBoundedCapacity p := by
  induction js generalizing t with
  | nil => exact hb
  | cons j _ ih =>
    refine ih (List.nodup_cons.mp hnd).2 _ _ ?_; split; · exact hb
    next ℓ σ _ => exact insertItem_hasBoundedCapacity p hp ht hb j ℓ σ (h0 j (by simp))
/-- Under an eager policy with `0 < p.threshold`, `ofWeights` satisfies `HasBoundedCapacity p`. -/
theorem ofWeights_hasBoundedCapacity (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    (weights : Fin n → Option (Fin N × ℕ)) : (ofWeights p weights).1.HasBoundedCapacity p :=
  ofWeightsAux_hasBoundedCapacity p hp ht weights (List.finRange n) (List.nodup_finRange n)
    (empty N n) (fun _ _ ↦ rfl) (empty_hasBoundedCapacity N n p)
/-- Total bucket capacity under `HasBoundedCapacity p` is `≤ N + ⌈1 / p.threshold⌉₊ * active`. -/
theorem HasBoundedCapacity.sum_cap_le_activeItemCount {p : DynArrayPolicy}
    {t : DynamicBucketTable N n} (hb : t.HasBoundedCapacity p) (ht : 0 < p.threshold) :
    ∑ ℓ : Fin N, t.cap ℓ ≤ N + Nat.ceil (1 / p.threshold) * t.activeItemCount := by
  rw [hasBoundedCapacity_iff] at hb; refine totalBucketCapacity_le (fun ℓ ↦ (t.entries ℓ).length)
    t.cap (fun ℓ ↦ ?_) t.sum_bucket_length_eq_activeItemCount.le
  have hreal := hb ℓ; by_cases hlen : (t.entries ℓ).length = 0
  · rw [hlen] at hreal ⊢; simp only [Nat.cast_zero, mul_zero, max_eq_left zero_le_one] at hreal
    exact le_max_of_le_left (by exact_mod_cast hreal)
  · have h1 : (1 : ℝ) ≤ ((t.entries ℓ).length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hlen
    have h2 : (2 : ℝ) < 1 / p.threshold := by rw [lt_div_iff₀ ht]; linarith [p.threshold_lt_half]
    rw [max_eq_right (by nlinarith)] at hreal
    exact le_max_of_le_right (by exact_mod_cast (le_trans hreal
      (mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / p.threshold)) (by positivity))))
/-- Total bucket capacity under `HasBoundedCapacity p` is at most `N + ⌈1 / p.threshold⌉₊ * n`. -/
theorem HasBoundedCapacity.sum_cap_le {p : DynArrayPolicy} {t : DynamicBucketTable N n}
    (hb : t.HasBoundedCapacity p) (ht : 0 < p.threshold) :
    ∑ ℓ : Fin N, t.cap ℓ ≤ N + Nat.ceil (1 / p.threshold) * n :=
  le_trans (hb.sum_cap_le_activeItemCount ht)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_trans (Finset.card_le_univ _) (by simp))) N)
end
end DynamicBucketTable

/-- If `totalApproxWeight weights G < 2 ^ S.K` on a nonempty weight configuration with
`activeCount weights ≤ 2 ^ S.b`, then `lazyIncreaseShift S weights hne` strictly exceeds `G`. -/
theorem lazyIncreaseShift_gt_of_not_good (S : ShiftSchedule) {eMin : ℤ} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight (S.toFloatFormat eMin))) (G : ℤ)
    (hne : 0 < activeCount weights) (hact : activeCount weights ≤ 2 ^ S.b)
    (hnot : totalApproxWeight weights G < 2 ^ S.K) :
    G < lazyIncreaseShift S weights hne := by
  by_contra hle
  push Not at hle
  have hmono := totalApproxWeight_mono_shift weights hle
  have hgood : 2 ^ S.K ≤ totalApproxWeight weights (lazyIncreaseShift S weights hne) :=
    (lazyIncreaseShift_isSafe_and_isStronglyGood S weights hne hact).2.isGoodShift
      (le_trans S.hKL₀ S.hL₀L)
  omega

/-- Integrated stateful Exact BUcket Sampling (EBUS) data structure maintaining dynamic buckets
`V_ℓ`, locator table, `2b`-bit `SS_ℓ`, `b`-bit `A_ℓ` and `A`, and safe global shift `G`. -/
@[ext] structure EBUSSampler (S : ShiftSchedule) (eMin : ℤ) (n : ℕ) where
  /-- Per-level dynamic arrays of `(σ_j, j)` pairs together with reverse item locator table. -/
  table : DynamicBucketTable S.N n
  /-- Maintained `2b`-bit exact significand sums `SS_ℓ` for each exponent level. -/
  sigSum : Fin S.N → ℕ
  /-- Maintained `b`-bit approximate bucket weights `A_ℓ` for each exponent level. -/
  approx : Fin S.N → ℕ
  /-- Maintained `b`-bit total approximate mass `A = ∑ ℓ, A_ℓ`. -/
  totalApprox : ℕ
  /-- Current global shift `G`. -/
  G : ℤ
  /-- Every stored significand in `table` is normalized in `[2 ^ (S.b - 1), 2 ^ S.b)`. -/
  hnorm : ∀ (i : Fin S.N) (p : ℕ) (hp : p < (table.entries i).length),
    2 ^ (S.b - 1) ≤ (table.entries i)[p].1 ∧ (table.entries i)[p].1 < 2 ^ S.b
  /-- Maintained `sigSum` agrees with the sum of stored significands in each level bucket. -/
  hsigSum : ∀ i : Fin S.N, sigSum i = table.levelSigSumOfTable i
  /-- Maintained `approx` agrees with `0` on empty levels and `⌊(SS_ℓ * 2^ℓ) * 2^G⌋ + 1` else. -/
  happrox : ∀ i : Fin S.N, approx i = if sigSum i = 0 then 0 else Int.toNat
    ⌊((sigSum i : ℝ) * (2 : ℝ) ^ ((S.toFloatFormat eMin).levelExp i)) * (2 : ℝ) ^ G⌋ + 1
  /-- Maintained `totalApprox` equals the sum of per-level approximate weights. -/
  htotalApprox : totalApprox = ∑ i : Fin S.N, approx i
  /-- Maintained `totalApprox` fits strictly in one `b`-bit machine word (`A < 2 ^ b`). -/
  hsafe : totalApprox < 2 ^ S.b

namespace EBUSSampler
private abbrev Fmt (S : ShiftSchedule) (eMin : ℤ) : FloatFormat := S.toFloatFormat eMin
/-- Predicate asserting that every significand stored in `t : DynamicBucketTable S.N n` lies in
`[2 ^ (S.b - 1), 2 ^ S.b)`. -/
abbrev NormalizedEntries (S : ShiftSchedule) {n : ℕ} (t : DynamicBucketTable S.N n) : Prop :=
  ∀ (i : Fin S.N) (p : ℕ) (hp : p < (t.entries i).length),
    2 ^ (S.b - 1) ≤ (t.entries i)[p].1 ∧ (t.entries i)[p].1 < 2 ^ S.b
private lemma list_map_fst_sum_eq_fin_sum {α : Type*} (xs : List (ℕ × α)) :
    (xs.map Prod.fst).sum = ∑ k : Fin xs.length, xs[k.1].1 := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih, Fin.sum_univ_succ]; rfl
private lemma option_normalizedWeight_eq_of_map {fmt : FloatFormat}
    {o₁ o₂ : Option (NormalizedWeight fmt)}
    (h : o₁.map (fun w ↦ (w.level, w.sig)) = o₂.map (fun w ↦ (w.level, w.sig))) : o₁ = o₂ :=
  Option.map_injective (fun _ _ hw ↦ by
    injection hw with hl hs; ext; exacts [congrArg Fin.val hl, hs]) h
section
variable {S : ShiftSchedule} {eMin : ℤ} {n : ℕ}
private lemma act_le {fmt : FloatFormat} (w : Fin n → Option (NormalizedWeight fmt)) :
    activeCount w ≤ n := (Finset.card_le_univ _).trans (by simp)
/-- Normalized logical weight configuration decoded from a `DynamicBucketTable` satisfying
`NormalizedEntries S t`. -/
def tableWeights (t : DynamicBucketTable S.N n) (hnorm : NormalizedEntries S t)
    (j : Fin n) : Option (NormalizedWeight (S.toFloatFormat eMin)) :=
  match h : t.locator j with
  | none => none | some (i, p) =>
    let hp : p < (t.entries i).length := ((t.hloc j i p).mp h).1
    some ⟨i, (t.entries i)[p].1, (hnorm i p hp).1, (hnorm i p hp).2⟩
private abbrev TableActive (t : DynamicBucketTable S.N n) (hnorm : NormalizedEntries S t)
    (i : Fin S.N) := {j : Fin n //
  j ∈ levelActiveItems (tableWeights (eMin := eMin) t hnorm) ((Fmt S eMin).levelExp i)}
/-- Projecting `(level, sig)` from `tableWeights t hnorm j` recovers `t.itemWeight j`. -/
theorem map_level_sig_tableWeights (t : DynamicBucketTable S.N n) (hnorm : NormalizedEntries S t)
    (j : Fin n) :
    (tableWeights (eMin := eMin) t hnorm j).map (fun w ↦ (w.level, w.sig)) = t.itemWeight j := by
  dsimp only [tableWeights]; split; · next h => exact (t.itemWeight_of_locator_none h).symm
  next _ _ h => exact (t.itemWeight_of_locator_some h).symm
private lemma locator_of_mem_tableActive (t : DynamicBucketTable S.N n)
    (hnorm : NormalizedEntries S t) {i : Fin S.N} (x : TableActive (eMin := eMin) t hnorm i) :
    t.locator x.1 ≠ none ∧ ∀ i' p, t.locator x.1 = some (i', p) → i' = i := by
  obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff _ _ x.1).mp x.2
  have hm := map_level_sig_tableWeights (eMin := eMin) t hnorm x.1
  refine ⟨fun h0 ↦ (by rw [hw, t.itemWeight_of_locator_none h0] at hm; cases hm),
    fun i' p hs ↦ ?_⟩
  rw [hw, t.itemWeight_of_locator_some hs] at hm; injection hm with hp; injection hp with hl _
  exact (Fmt S eMin).levelExp_injective (by rwa [NormalizedWeight.exp_def, hl] at hexp)
private def tableSlotInv (t : DynamicBucketTable S.N n) (hnorm : NormalizedEntries S t)
    (i : Fin S.N) (x : TableActive (eMin := eMin) t hnorm i) : Fin (t.entries i).length :=
  match h : t.locator x.1 with
  | none => False.elim ((locator_of_mem_tableActive t hnorm x).1 h)
  | some (i', p) =>
    ⟨p, (locator_of_mem_tableActive t hnorm x).2 i' p h ▸ ((t.hloc x.1 i' p).mp h).1⟩
private lemma tableSlotInv_val (t : DynamicBucketTable S.N n) (hnorm : NormalizedEntries S t)
    (i : Fin S.N) (x : TableActive (eMin := eMin) t hnorm i) {p : ℕ}
    (hs : t.locator x.1 = some (i, p)) : (tableSlotInv t hnorm i x).1 = p := by
  dsimp only [tableSlotInv]; split; · next h0 => rw [hs] at h0; cases h0
  next _ _ hsome => rw [hs] at hsome; injection hsome with hp; exact (Prod.mk.inj hp).2.symm
private def tableSlotEquiv (t : DynamicBucketTable S.N n) (hnorm : NormalizedEntries S t)
    (i : Fin S.N) : Fin (t.entries i).length ≃ TableActive (eMin := eMin) t hnorm i where
  toFun k := ⟨(t.entries i)[k.1].2, (mem_levelActiveItems_iff _ _ _).mpr
    ⟨⟨i, (t.entries i)[k.1].1, (hnorm i k.1 k.2).1, (hnorm i k.1 k.2).2⟩,
      option_normalizedWeight_eq_of_map ((map_level_sig_tableWeights t hnorm _).trans
        (t.itemWeight_of_locator_some ((t.hloc _ i k.1).mpr ⟨k.2, rfl⟩))), rfl⟩⟩
  invFun := tableSlotInv t hnorm i
  left_inv k := Fin.ext (tableSlotInv_val t hnorm i _ ((t.hloc _ i k.1).mpr ⟨k.2, rfl⟩))
  right_inv x := Subtype.ext <| by
    dsimp only; rcases hloc : t.locator x.1 with _ | ⟨i', p⟩
    · exact False.elim ((locator_of_mem_tableActive t hnorm x).1 hloc)
    · have hi := (locator_of_mem_tableActive t hnorm x).2 i' p hloc; subst hi
      have hval := tableSlotInv_val t hnorm i' x hloc; have hp := ((t.hloc x.1 i' p).mp hloc).1
      exact (congrArg Prod.snd (by congr 1 : (t.entries i')[_] = (t.entries i')[p]'hp)).trans
        ((t.hloc x.1 i' p).mp hloc).2
private lemma levelSlotSig_tableSlotEquiv (t : DynamicBucketTable S.N n)
    (hnorm : NormalizedEntries S t) (i : Fin S.N) (k : Fin (t.entries i).length) :
    levelSlotSig (tableWeights (eMin := eMin) t hnorm) ((Fmt S eMin).levelExp i)
      (tableSlotEquiv t hnorm i) k = (t.entries i)[k.1].1 := by
  refine levelSlotSig_eq_of_eq_some (ι := Fin n)
    (w := ⟨i, (t.entries i)[k.1].1, (hnorm i k.1 k.2).1, (hnorm i k.1 k.2).2⟩) _ _ _ k
    (option_normalizedWeight_eq_of_map ?_)
  rw [map_level_sig_tableWeights, show (tableSlotEquiv t hnorm i k).1 = (t.entries i)[k.1].2
    from rfl, t.itemWeight_of_locator_some ((t.hloc _ i k.1).mpr ⟨k.2, rfl⟩)]; rfl
/-- The table bucket sum `t.levelSigSumOfTable i` agrees with `levelSigSum` of `tableWeights`. -/
theorem levelSigSumOfTable_eq_levelSigSum (t : DynamicBucketTable S.N n)
    (hnorm : NormalizedEntries S t) (i : Fin S.N) : t.levelSigSumOfTable i =
      levelSigSum (tableWeights (eMin := eMin) t hnorm) ((S.toFloatFormat eMin).levelExp i) := by
  rw [← sum_levelSlotSig_eq_levelSigSum (ι := Fin n) (tableWeights (eMin := eMin) t hnorm)
    ((Fmt S eMin).levelExp i) (tableSlotEquiv t hnorm i)]
  simp_rw [levelSlotSig_tableSlotEquiv]; exact list_map_fst_sum_eq_fin_sum (t.entries i)
/-- Logical finite-precision weight configuration represented by `s : EBUSSampler S eMin n`. -/
def weights (s : EBUSSampler S eMin n) :
    Fin n → Option (NormalizedWeight (S.toFloatFormat eMin)) := tableWeights s.table s.hnorm
/-- Unfolding formula for `EBUSSampler.weights`. -/
lemma weights_def (s : EBUSSampler S eMin n) (j : Fin n) : s.weights j =
    match h : s.table.locator j with
    | none => none | some (i, p) =>
      let hp : p < (s.table.entries i).length := ((s.table.hloc j i p).mp h).1
      some ⟨i, (s.table.entries i)[p].1, (s.hnorm i p hp).1, (s.hnorm i p hp).2⟩ := by rfl
/-- `tableWeights` on `s.table` and `s.hnorm` agrees with `s.weights`. -/
@[simp] theorem tableWeights_self (s : EBUSSampler S eMin n) :
    tableWeights (eMin := eMin) s.table s.hnorm = s.weights := by
  funext j; rw [weights_def]; rfl
/-- Projecting `(level, sig)` of `s.weights j` recovers `s.table.itemWeight j`. -/
@[simp, grind =] theorem map_level_sig_weights (s : EBUSSampler S eMin n) (j : Fin n) :
    (s.weights j).map (fun w ↦ (w.level, w.sig)) = s.table.itemWeight j :=
  map_level_sig_tableWeights s.table s.hnorm j
/-- `activeCount s.weights` equals `s.table.activeItemCount`. -/
@[simp, grind =] theorem activeCount_weights (s : EBUSSampler S eMin n) :
    activeCount s.weights = s.table.activeItemCount := by
  rw [activeCount_def]; change (Finset.univ.filter fun j ↦ (s.weights j).isSome).card =
    (Finset.univ.filter fun j ↦ (s.table.locator j).isSome).card
  congr 1; ext j; simp only [Finset.mem_filter, weights_def]; split <;> next h => simp [h]
/-- Maintained `s.sigSum i` equals `levelSigSum s.weights ((S.toFloatFormat eMin).levelExp i)`. -/
@[simp, grind =] theorem sigSum_eq_levelSigSum (s : EBUSSampler S eMin n) (i : Fin S.N) :
    s.sigSum i = levelSigSum s.weights ((S.toFloatFormat eMin).levelExp i) :=
  (s.hsigSum i).trans (levelSigSumOfTable_eq_levelSigSum s.table s.hnorm i)
/-- Maintained `s.approx i` equals `approxLevelWeight s.weights s.G (levelExp i)`. -/
@[simp, grind =] theorem approx_eq_approxLevelWeight (s : EBUSSampler S eMin n) (i : Fin S.N) :
    s.approx i = approxLevelWeight s.weights s.G ((S.toFloatFormat eMin).levelExp i) := by
  rw [s.happrox i, approxLevelWeight_def, levelExactWeight_def, s.sigSum_eq_levelSigSum i]
/-- Maintained `s.totalApprox` equals `totalApproxWeight s.weights s.G`. -/
@[simp, grind =] theorem totalApprox_eq_totalApproxWeight (s : EBUSSampler S eMin n) :
    s.totalApprox = totalApproxWeight s.weights s.G := by
  rw [s.htotalApprox, totalApproxWeight_def]
  exact Finset.sum_congr rfl fun i _ ↦ s.approx_eq_approxLevelWeight i
/-- Every `EBUSSampler` maintains a safe global shift (`A(G) < 2 ^ b`). -/
theorem isSafeShift (s : EBUSSampler S eMin n) :
    IsSafeShift (S.toFloatFormat eMin) s.weights s.G := by
  rw [isSafeShift_iff, ← s.totalApprox_eq_totalApproxWeight, S.toFloatFormat_b]; exact s.hsafe
/-- Word-RAM `b`-bit bound on every maintained approximate bucket weight `A_ℓ < 2 ^ b`. -/
theorem approx_lt_two_pow_b (s : EBUSSampler S eMin n) (i : Fin S.N) : s.approx i < 2 ^ S.b :=
  lt_of_le_of_lt (s.htotalApprox ▸ Finset.single_le_sum (f := s.approx)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) s.hsafe
/-- Word-RAM `b`-bit bound on the maintained total approximate mass `A < 2 ^ b`. -/
theorem totalApprox_lt_two_pow_b (s : EBUSSampler S eMin n) : s.totalApprox < 2 ^ S.b := s.hsafe
/-- Word-RAM `2b`-bit bound `SS_ℓ < 2 ^ (2 * b)` when `n ≤ 2 ^ b`. -/
theorem sigSum_lt_two_pow_two_mul_b (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b) (i : Fin S.N) :
    s.sigSum i < 2 ^ (2 * S.b) := by
  rw [s.sigSum_eq_levelSigSum i]
  by_cases hpos : 0 < levelSigSum s.weights ((Fmt S eMin).levelExp i)
  · exact lt_of_lt_of_le (levelSigSum_lt_activeCount_mul _ hpos)
      ((Nat.mul_le_mul_right _ ((act_le s.weights).trans hn)).trans_eq
        (by rw [S.toFloatFormat_b, two_mul, Nat.pow_add]))
  · rw [show levelSigSum s.weights ((Fmt S eMin).levelExp i) = 0 by omega]; positivity
/-- Concrete choice-free slot bijection between `s.table.entries i` and `levelActiveItems`. -/
def levelSlotEquiv (s : EBUSSampler S eMin n) (i : Fin S.N) : Fin (s.table.entries i).length ≃
    {j : Fin n // j ∈ levelActiveItems s.weights ((S.toFloatFormat eMin).levelExp i)} :=
  tableSlotEquiv s.table s.hnorm i
/-- Slot `k` of `s.levelSlotEquiv i` maps to the stored item index `(s.table.entries i)[k].2`. -/
@[simp, grind =] theorem levelSlotEquiv_coe (s : EBUSSampler S eMin n) (i : Fin S.N)
    (k : Fin (s.table.entries i).length) :
    (s.levelSlotEquiv i k).1 = (s.table.entries i)[k.1].2 := by rfl
/-- Under `s.levelSlotEquiv i`, `levelSlotSig` at slot `k` equals `(s.table.entries i)[k].1`. -/
@[simp, grind =] theorem levelSlotSig_levelSlotEquiv (s : EBUSSampler S eMin n) (i : Fin S.N)
    (k : Fin (s.table.entries i).length) :
    levelSlotSig s.weights ((S.toFloatFormat eMin).levelExp i) (s.levelSlotEquiv i) k =
      (s.table.entries i)[k.1].1 := levelSlotSig_tableSlotEquiv s.table s.hnorm i k
private abbrev fmtIdx (S : ShiftSchedule) (eMin : ℤ) (i : Fin S.N) : Fin (Fmt S eMin).N :=
  ⟨i.1, i.2⟩
/-- Approximate bucket weight `A_i` computed directly from exact significand sum `ss` at shift
`G`. -/
@[expose] noncomputable def approxOfSigSum (S : ShiftSchedule) (eMin : ℤ)
    (G : ℤ) (i : Fin S.N) (ss : ℕ) : ℕ :=
  if ss = 0 then 0
  else Int.toNat
    ⌊((ss : ℝ) * (2 : ℝ) ^ ((S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩)) * (2 : ℝ) ^ G⌋ + 1
/-- Evaluating `approxOfSigSum` at `levelSigSum weights` matches `approxLevelWeight`. -/
theorem approxOfSigSum_eq_approxLevelWeight {ι : Type*} [Fintype ι]
    (S : ShiftSchedule) (eMin : ℤ)
    (weights : ι → Option (NormalizedWeight (S.toFloatFormat eMin))) (G : ℤ) (i : Fin S.N) :
    approxOfSigSum S eMin G i
        (levelSigSum weights ((S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩)) =
      approxLevelWeight weights G ((S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩) := by
  rw [approxOfSigSum, approxLevelWeight_def, levelExactWeight_def]
/-- `approxOfSigSum` is monotone in the significand sum `ss`. -/
theorem approxOfSigSum_mono {S : ShiftSchedule} {eMin : ℤ} {G : ℤ} {i : Fin S.N}
    {ss₁ ss₂ : ℕ} (h : ss₁ ≤ ss₂) :
    approxOfSigSum S eMin G i ss₁ ≤ approxOfSigSum S eMin G i ss₂ := by
  dsimp only [approxOfSigSum]
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · apply Nat.succ_le_succ
    have hcast : (ss₁ : ℝ) ≤ (ss₂ : ℝ) := by exact_mod_cast h
    have hfl :
        ⌊((ss₁ : ℝ) * (2 : ℝ) ^ ((Fmt S eMin).levelExp (fmtIdx S eMin i))) * (2 : ℝ) ^ G⌋ ≤
          ⌊((ss₂ : ℝ) * (2 : ℝ) ^ ((Fmt S eMin).levelExp (fmtIdx S eMin i))) *
            (2 : ℝ) ^ G⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcast (by positivity)) (by positivity))
    exact Int.toNat_le_toNat hfl
private lemma sigSum_eq (s : EBUSSampler S eMin n) (i : Fin S.N) :
    s.sigSum i = levelSigSum s.weights ((Fmt S eMin).levelExp (fmtIdx S eMin i)) :=
  s.sigSum_eq_levelSigSum i
private lemma approx_eq (s : EBUSSampler S eMin n) (i : Fin S.N) :
    s.approx i = approxLevelWeight s.weights s.G ((Fmt S eMin).levelExp (fmtIdx S eMin i)) :=
  s.approx_eq_approxLevelWeight i
private lemma sum_update_eq_sub_add {N : ℕ} (f : Fin N → ℕ) (i₀ : Fin N) (v : ℕ) :
    ∑ i : Fin N, Function.update f i₀ v i = (∑ i : Fin N, f i) - f i₀ + v := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (Function.update f i₀ v) (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  have hcongr : ∑ i ∈ Finset.univ.erase i₀, Function.update f i₀ v i =
      ∑ i ∈ Finset.univ.erase i₀, f i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 v f
  rw [Function.update_self, hcongr] at h1
  omega
/-- Construct an updated `EBUSSampler` after modifying a single bucket level `i₀` without
changing the global shift `s.G`. -/
@[expose] noncomputable def updateSingleLevel (s : EBUSSampler S eMin n)
    (t' : DynamicBucketTable S.N n) (hnorm' : NormalizedEntries S t')
    (i₀ : Fin S.N) (ss' : ℕ)
    (hsig' : ∀ i : Fin S.N, Function.update s.sigSum i₀ ss' i = t'.levelSigSumOfTable i)
    (hsafe' : s.totalApprox - s.approx i₀ + approxOfSigSum S eMin s.G i₀ ss' < 2 ^ S.b) :
    EBUSSampler S eMin n :=
  let newA := approxOfSigSum S eMin s.G i₀ ss'
  { table := t'
    sigSum := Function.update s.sigSum i₀ ss'
    approx := Function.update s.approx i₀ newA
    totalApprox := s.totalApprox - s.approx i₀ + newA
    G := s.G
    hnorm := hnorm'
    hsigSum := hsig'
    happrox := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self]
        rfl
      · simp only [Function.update_of_ne hi]
        exact s.happrox i
    htotalApprox := by
      rw [s.htotalApprox, sum_update_eq_sub_add]
    hsafe := hsafe' }
private lemma sum_repairBand_eq_sub_add {N : ℕ} (f : Fin N → ℕ) (R : Finset (Fin N))
    (g : Fin N → ℕ) :
    (∑ i : Fin N, if i ∈ R then g i else f i) =
      (∑ i : Fin N, f i) - (∑ i ∈ R, f i) + (∑ i ∈ R, g i) := by
  classical
  have hfilt1 : Finset.univ.filter (fun i : Fin N ↦ i ∈ R) = R := by ext; simp
  have hfilt2 : Finset.univ.filter (fun i : Fin N ↦ ¬ (i ∈ R)) = Finset.univ \ R := by
    ext; simp
  have hsplit1 : (∑ i : Fin N, if i ∈ R then g i else f i) =
      (∑ i ∈ R, g i) + (∑ i ∈ Finset.univ \ R, f i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ R), hfilt1, hfilt2]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)
    · exact Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_sdiff.mp hi).2 h)
  have hsplit2 : (∑ i : Fin N, f i) = (∑ i ∈ R, f i) + (∑ i ∈ Finset.univ \ R, f i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ R), add_comm]
  omega
/-- Construct a repaired `EBUSSampler` at a safe shift `G'` by updating only the level summaries in
`R` and preserving `approx_old` outside `R`. -/
@[expose] noncomputable def repairBand
    (t' : DynamicBucketTable S.N n) (hnorm' : NormalizedEntries S t')
    (sigSum' : Fin S.N → ℕ) (hsig' : ∀ i : Fin S.N, sigSum' i = t'.levelSigSumOfTable i)
    (approx_old : Fin S.N → ℕ) (totalApprox_old : ℕ)
    (htot_old : totalApprox_old = ∑ i : Fin S.N, approx_old i)
    (G' : ℤ) (R : Finset (Fin S.N)) (repairAt : Fin S.N → ℕ)
    (hrepair_in : ∀ i ∈ R, repairAt i = approxOfSigSum S eMin G' i (sigSum' i))
    (hrepair_out : ∀ i ∉ R, approx_old i = approxOfSigSum S eMin G' i (sigSum' i))
    (hsafe_w : IsSafeShift (S.toFloatFormat eMin) (tableWeights (eMin := eMin) t' hnorm') G') :
    EBUSSampler S eMin n :=
  let approx' : Fin S.N → ℕ := fun i ↦ if i ∈ R then repairAt i else approx_old i
  let totalApprox' : ℕ := totalApprox_old - (∑ i ∈ R, approx_old i) + (∑ i ∈ R, repairAt i)
  { table := t'
    sigSum := sigSum'
    approx := approx'
    totalApprox := totalApprox'
    G := G'
    hnorm := hnorm'
    hsigSum := hsig'
    happrox := fun i ↦ by
      dsimp only [approx']
      by_cases hi : i ∈ R
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)]
        exact hrepair_in i hi
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]
        exact hrepair_out i hi
    htotalApprox := by
      dsimp only [totalApprox', approx']
      rw [htot_old, sum_repairBand_eq_sub_add]
    hsafe := by
      have htot_eq : totalApprox' =
          totalApproxWeight (tableWeights (eMin := eMin) t' hnorm') G' := by
        dsimp only [totalApprox']
        rw [htot_old, ← sum_repairBand_eq_sub_add, totalApproxWeight_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsig_eq : sigSum' i =
            levelSigSum (tableWeights (eMin := eMin) t' hnorm')
              ((Fmt S eMin).levelExp (fmtIdx S eMin i)) :=
          (hsig' i).trans (levelSigSumOfTable_eq_levelSigSum t' hnorm' (fmtIdx S eMin i))
        have hrhs : approxLevelWeight (tableWeights (eMin := eMin) t' hnorm') G'
            ((Fmt S eMin).levelExp i) = approxOfSigSum S eMin G' i (sigSum' i) := by
          have hfeq : ((Fmt S eMin).levelExp i) =
              ((Fmt S eMin).levelExp (fmtIdx S eMin i)) := rfl
          rw [hfeq, hsig_eq, approxOfSigSum_eq_approxLevelWeight]
        rw [hrhs]
        by_cases hi : i ∈ R
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)]
          exact hrepair_in i hi
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]
          exact hrepair_out i hi
      rw [htot_eq]
      exact hsafe_w }
/-- For any nonempty weight configuration and safe shift `G`, `topNonemptyLevelExp + G ≤ 0`. -/
theorem topNonemptyLevelExp_add_safe_le_zero {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight (S.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) {G : ℤ}
    (hsafe : IsSafeShift (S.toFloatFormat eMin) weights G) :
    topNonemptyLevelExp weights hne + G ≤ 0 := by
  set lam := topNonemptyLevelExp weights hne
  have hA_lt : approxLevelWeight weights G lam < 2 ^ (Fmt S eMin).b :=
    lt_of_le_of_lt (Finset.single_le_sum
      (f := fun i : Fin (Fmt S eMin).N ↦
        approxLevelWeight weights G ((Fmt S eMin).levelExp i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (topNonemptyLevelIdx weights hne))) hsafe
  have hmass_lt :
      levelExactWeight weights lam * (2 : ℝ) ^ G < (2 : ℝ) ^ ((Fmt S eMin).b : ℤ) := by
    have h1 :=
      (approxLevelWeight_bounds_of_pos G (levelSigSum_topNonemptyLevelExp_pos weights hne)).2
    have h2 : (approxLevelWeight weights G lam : ℝ) < ((2 ^ (Fmt S eMin).b : ℕ) : ℝ) := by
      exact_mod_cast hA_lt
    simpa using lt_trans h1 h2
  have hsig_r : (2 : ℝ) ^ (((Fmt S eMin).b : ℤ) - 1) ≤ (levelSigSum weights lam : ℝ) := by
    have hb1 : (((Fmt S eMin).b - 1 : ℕ) : ℤ) = ((Fmt S eMin).b : ℤ) - 1 := by
      have := (Fmt S eMin).hb; omega
    have hcast : ((2 ^ ((Fmt S eMin).b - 1) : ℕ) : ℝ) ≤ (levelSigSum weights lam : ℝ) := by
      exact_mod_cast two_pow_pred_le_levelSigSum_topNonemptyLevelExp weights hne
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hb1] at hcast
  have hpow_lt :
      (2 : ℝ) ^ (((Fmt S eMin).b : ℤ) - 1 + (lam + G)) < (2 : ℝ) ^ ((Fmt S eMin).b : ℤ) := by
    calc (2 : ℝ) ^ (((Fmt S eMin).b : ℤ) - 1 + (lam + G))
        = (2 : ℝ) ^ (((Fmt S eMin).b : ℤ) - 1) * (2 : ℝ) ^ (lam + G) :=
            zpow_add₀ (by norm_num) _ _
      _ ≤ (levelSigSum weights lam : ℝ) * (2 : ℝ) ^ (lam + G) :=
            mul_le_mul_of_nonneg_right hsig_r (by positivity)
      _ = levelExactWeight weights lam * (2 : ℝ) ^ G :=
            (levelExactWeight_mul_two_zpow weights G lam).symm
      _ < (2 : ℝ) ^ ((Fmt S eMin).b : ℤ) := hmass_lt
  have hexp_lt := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hpow_lt
  omega
/-- When `0 < activeCount weights < 2 ^ S.b`, `Nat.log 2 (activeCount weights) < S.b`. -/
theorem log_activeCount_lt_b {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight (S.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) (hact : activeCount weights < 2 ^ S.b) :
    Nat.log 2 (activeCount weights) < (S.toFloatFormat eMin).b := by
  by_contra hge
  push Not at hge
  have h1 := Nat.pow_le_pow_right (n := 2) (by norm_num) hge
  have h2 := Nat.pow_log_le_self 2 (Nat.ne_of_gt hne)
  have hact' : activeCount weights < 2 ^ (S.toFloatFormat eMin).b := hact
  omega
/-- At most `k` exponent levels `i : Fin S.N` lie in an integer interval `[lo, hi]` with
`hi - lo + 1 ≤ k`. -/
theorem card_levelExp_between_le (S : ShiftSchedule) (eMin lo hi : ℤ) (k : ℕ)
    (hk : hi - lo + 1 ≤ (k : ℤ)) :
    (Finset.univ.filter fun i : Fin S.N ↦
      lo ≤ (S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩ ∧
        (S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩ ≤ hi).card ≤ k := by
  classical
  set F := Finset.univ.filter fun i : Fin S.N ↦
    lo ≤ (Fmt S eMin).levelExp (fmtIdx S eMin i) ∧ (Fmt S eMin).levelExp (fmtIdx S eMin i) ≤ hi
  let φ : Fin S.N → ℕ := fun i ↦ ((Fmt S eMin).levelExp (fmtIdx S eMin i) - lo).toNat
  have hsub : F.image φ ⊆ Finset.range k := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨i, hiF, rfl⟩
    rw [Finset.mem_filter] at hiF; rw [Finset.mem_range]; dsimp [φ]
    simp only [FloatFormat.levelExp_def] at hiF ⊢; omega
  have hinj : Set.InjOn φ F := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
    dsimp [φ] at heq; simp only [FloatFormat.levelExp_def] at h1 h2 heq; ext; omega
  exact le_trans (Finset.card_image_of_injOn hinj).symm.le
    (le_trans (Finset.card_le_card hsub) (Finset.card_range k).le)
/-- At most `2 * S.b` exponent levels lie in the active unit-to-top band `[unitBucketThreshold,
topNonemptyLevelExp]` under a safe shift `G` when `0 < activeCount weights < 2 ^ S.b`. -/
theorem card_levelBand_le_two_mul_b {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight (S.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) (hact : activeCount weights < 2 ^ S.b) {G : ℤ}
    (hsafe : IsSafeShift (S.toFloatFormat eMin) weights G) :
    (Finset.univ.filter fun i : Fin S.N ↦
      unitBucketThreshold (S.toFloatFormat eMin) G (activeCount weights) ≤
          (S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩ ∧
        (S.toFloatFormat eMin).levelExp ⟨i.1, i.2⟩ ≤ topNonemptyLevelExp weights hne).card ≤
      2 * S.b := by
  have hlamG := topNonemptyLevelExp_add_safe_le_zero (S := S) (eMin := eMin) weights hne hsafe
  have hlog_lt := log_activeCount_lt_b (S := S) (eMin := eMin) weights hne hact
  have hlo : topNonemptyLevelExp weights hne - 2 * ((S.toFloatFormat eMin).b : ℤ) + 1 ≤
      unitBucketThreshold (S.toFloatFormat eMin) G (activeCount weights) := by
    rw [unitBucketThreshold_def]; omega
  refine le_trans (Finset.card_le_card fun i hi ↦ ?_)
    (card_levelExp_between_le S eMin
      (topNonemptyLevelExp weights hne - 2 * ((S.toFloatFormat eMin).b : ℤ) + 1)
      (topNonemptyLevelExp weights hne) (2 * S.b)
      (by have hb_eq : (S.toFloatFormat eMin).b = S.b := rfl; omega))
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, le_trans hlo hi.2.1, hi.2.2⟩
private lemma hnorm_iff_itemWeight (t : DynamicBucketTable S.N n) : NormalizedEntries S t ↔
    ∀ j i σ, t.itemWeight j = some (i, σ) → 2 ^ (S.b - 1) ≤ σ ∧ σ < 2 ^ S.b :=
  ⟨fun hn j i σ hw ↦ by
    rcases h : t.locator j with _ | ⟨i', p⟩; · rw [t.itemWeight_of_locator_none h] at hw; cases hw
    rw [t.itemWeight_of_locator_some h] at hw; injection hw with hp
    exact (Prod.mk.inj hp).2 ▸ hn i' p ((t.hloc j i' p).mp h).1,
   fun h i k hk ↦ h _ i _ (t.itemWeight_of_locator_some ((t.hloc _ i k).mpr ⟨hk, rfl⟩))⟩
/-- Deleting item `j` from a `DynamicBucketTable` preserves `NormalizedEntries`. -/
theorem hnorm_deleteItem (p : DynArrayPolicy) (t : DynamicBucketTable S.N n)
    (hn : NormalizedEntries S t) (j : Fin n) : NormalizedEntries S (t.deleteItem p j).1 :=
  (hnorm_iff_itemWeight _).mpr fun k i σ hw ↦ by
    by_cases hkj : k = j; · subst hkj; simp at hw
    rw [t.deleteItem_itemWeight_ne p j hkj] at hw; exact (hnorm_iff_itemWeight t).mp hn k i σ hw
/-- Inserting a normalized weight `w` at inactive slot `j` preserves `NormalizedEntries`. -/
theorem hnorm_insertItem (p : DynArrayPolicy) (t : DynamicBucketTable S.N n)
    (hn : NormalizedEntries S t) (j : Fin n) (w : NormalizedWeight (S.toFloatFormat eMin))
    (h0 : t.locator j = none) : NormalizedEntries S (t.insertItem p j w.level w.sig h0).1 :=
  (hnorm_iff_itemWeight _).mpr fun k i σ hw ↦ by
    by_cases hkj : k = j
    · subst hkj; rw [t.insertItem_itemWeight_self p k w.level w.sig h0] at hw
      injection hw with hp; exact (Prod.mk.inj hp).2 ▸ ⟨w.sig_ge, w.sig_lt⟩
    · rw [t.insertItem_itemWeight_ne p j w.level w.sig h0 hkj] at hw
      exact (hnorm_iff_itemWeight t).mp hn k i σ hw
/-- Initial empty `EBUSSampler` with no active weights and unit per-level bucket capacities. -/
def empty (S : ShiftSchedule) (eMin : ℤ) (n : ℕ) : EBUSSampler S eMin n :=
  ⟨DynamicBucketTable.empty S.N n, fun _ ↦ 0, fun _ ↦ 0, 0, 0,
    fun _ _ hp ↦ False.elim (Nat.not_lt_zero _ hp), fun _ ↦ rfl, fun _ ↦ by simp, by simp,
    Nat.pow_pos (by norm_num)⟩
/-- `(empty S eMin n).table` is `DynamicBucketTable.empty S.N n`. -/
@[simp, grind =] theorem empty_table (S : ShiftSchedule) (eMin : ℤ) (n : ℕ) :
    (empty S eMin n).table = DynamicBucketTable.empty S.N n := by rfl
/-- `(empty S eMin n).weights` assigns `none` to every item index. -/
@[simp, grind =] theorem empty_weights (S : ShiftSchedule) (eMin : ℤ) (n : ℕ) :
    (empty S eMin n).weights = fun _ ↦ none := by funext _; rfl
/-- `(empty S eMin n).G` starts at `0`. -/
@[simp, grind =] theorem empty_G (S : ShiftSchedule) (eMin : ℤ) (n : ℕ) :
    (empty S eMin n).G = 0 := by rfl
/-- Pre-sampling lazy shift adjustment (Rule 5 of `thm:global-shift-adjustments`) with
Appendix B banded summary restoration (`cor:repair-upward-shift`). -/
noncomputable def prepareSample (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) : EBUSSampler S eMin n × ℕ :=
  if hgood : 2 ^ S.K ≤ s.totalApprox then (s, 0) else
    let G' := lazyIncreaseShift S s.weights hne
    have hnot : totalApproxWeight s.weights s.G < 2 ^ S.K := by
      rw [← s.totalApprox_eq_totalApproxWeight]
      exact lt_of_not_ge hgood
    have hG_lt : s.G < G' :=
      lazyIncreaseShift_gt_of_not_good S s.weights s.G hne ((act_le s.weights).trans hn) hnot
    let R : Finset (Fin S.N) := Finset.univ.filter fun i : Fin S.N ↦
      unitBucketThreshold (Fmt S eMin) G' (activeCount s.weights) ≤
          (Fmt S eMin).levelExp (fmtIdx S eMin i) ∧
        (Fmt S eMin).levelExp (fmtIdx S eMin i) ≤ topNonemptyLevelExp s.weights hne
    let repairAt : Fin S.N → ℕ := fun i ↦
      if (Fmt S eMin).levelExp (fmtIdx S eMin i) < upperHalfThreshold (Fmt S eMin) G' then
        if s.sigSum i = 0 then 0
        else (s.sigSum i / 2 ^ S.b) /
          2 ^ (-((Fmt S eMin).levelExp (fmtIdx S eMin i) + G' + (S.b : ℤ))).toNat + 1
      else approxOfSigSum S eMin G' i (s.sigSum i)
    let s' := repairBand s.table s.hnorm s.sigSum s.hsigSum s.approx s.totalApprox
      s.htotalApprox G' R repairAt
      (fun i _ ↦ by
        dsimp only [repairAt]
        rw [s.sigSum_eq i, approxOfSigSum_eq_approxLevelWeight]
        by_cases hlt :
            (Fmt S eMin).levelExp (fmtIdx S eMin i) < upperHalfThreshold (Fmt S eMin) G'
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt),
            repair_upward_shift_low s.weights hlt, S.toFloatFormat_b]
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)])
      (fun i hi ↦ by
        rw [s.approx_eq i, s.sigSum_eq i, approxOfSigSum_eq_approxLevelWeight]
        have hi' : ¬ (unitBucketThreshold (Fmt S eMin) G' (activeCount s.weights) ≤
            (Fmt S eMin).levelExp (fmtIdx S eMin i) ∧
            (Fmt S eMin).levelExp (fmtIdx S eMin i) ≤ topNonemptyLevelExp s.weights hne) := by
          intro hmem
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        rcases not_and_or.mp hi' with hlt | hgt
        · rw [not_le] at hlt
          have hmin : (Fmt S eMin).levelExp (fmtIdx S eMin i) <
              min (unitBucketThreshold (Fmt S eMin) s.G (activeCount s.weights))
                (unitBucketThreshold (Fmt S eMin) G' (activeCount s.weights)) := by
            rw [min_unitBucketThreshold_eq, max_eq_right hG_lt.le]
            exact hlt
          exact (approxLevelWeight_eq_of_lt_min_threshold s.weights hne s.G G' _ hmin).1
        · rw [not_le] at hgt
          have h0 := levelSigSum_eq_zero_of_topNonemptyLevelExp_lt s.weights hne hgt
          rw [approxLevelWeight_eq_zero_of_sigSum_zero s.G h0,
            approxLevelWeight_eq_zero_of_sigSum_zero G' h0])
      (lazyIncreaseShift_isSafe_and_isStronglyGood S s.weights hne
        ((act_le s.weights).trans hn)).1
    (s', R.card)
/-- `prepareSample` preserves `table` identically. -/
@[simp, grind =] theorem prepareSample_table (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) : (s.prepareSample hn hne).1.table = s.table := by
  dsimp only [prepareSample]; split <;> rfl
/-- `prepareSample` preserves `s.weights` identically. -/
@[simp, grind =] theorem prepareSample_weights (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) : (s.prepareSample hn hne).1.weights = s.weights := by
  dsimp only [prepareSample]; split <;> rfl
/-- Post-preparation global shift `G` equals `s.G` if `2 ^ S.K ≤ s.totalApprox`, else
`lazyIncreaseShift S s.weights hne`. -/
theorem prepareSample_G (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) : (s.prepareSample hn hne).1.G =
      if 2 ^ S.K ≤ s.totalApprox then s.G else lazyIncreaseShift S s.weights hne := by
  by_cases hgood : 2 ^ S.K ≤ s.totalApprox
  · rw [prepareSample, dite_eq_left hgood, ite_eq_left_iff.mpr fun h ↦ False.elim (h hgood)]
  · rw [prepareSample, dite_eq_right hgood, ite_eq_right_iff.mpr fun h ↦ False.elim (hgood h)]
    rfl
/-- `prepareSample` always produces a state whose global shift `G` is both safe and good (`K`). -/
theorem prepareSample_isSafe_and_isGood (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) : let s' := (s.prepareSample hn hne).1
    IsSafeShift (S.toFloatFormat eMin) s'.weights s'.G ∧
      IsGoodShift (S.toFloatFormat eMin) S.K s'.weights s'.G := by
  refine ⟨(s.prepareSample hn hne).1.isSafeShift, ?_⟩
  dsimp only [prepareSample]
  split
  · next hgood =>
    rw [isGoodShift_iff, ← s.totalApprox_eq_totalApproxWeight]
    exact hgood
  · exact (lazyIncreaseShift_isSafe_and_isStronglyGood S s.weights hne
      ((act_le s.weights).trans hn)).2.isGoodShift (S.hKL₀.trans S.hL₀L)
/-- When `n < 2 ^ S.b`, `prepareSample` repairs at most `2 * S.b` level summaries. -/
theorem prepareSample_summaryUpdates_le (s : EBUSSampler S eMin n)
    (hne : 0 < activeCount s.weights) (hn_lt : n < 2 ^ S.b) :
    (s.prepareSample hn_lt.le hne).2 ≤ 2 * S.b := by
  dsimp only [prepareSample]
  split
  · exact Nat.zero_le _
  · exact card_levelBand_le_two_mul_b s.weights hne ((act_le s.weights).trans_lt hn_lt)
      (lazyIncreaseShift_isSafe_and_isStronglyGood S s.weights hne
        ((act_le s.weights).trans hn_lt.le)).1
/-- Number of `coarseEstimator` reads incurred by `prepareSample` (`0` when `2 ^ S.K ≤ totalApprox`,
and `S.b + 1` when Rule 5 fires). -/
@[expose] def prepareSampleCoarseReads (s : EBUSSampler S eMin n) : ℕ :=
  if 2 ^ S.K ≤ s.totalApprox then 0 else S.b + 1
/-- Unfolding formula for `EBUSSampler.prepareSampleCoarseReads`. -/
lemma prepareSampleCoarseReads_def (s : EBUSSampler S eMin n) :
    s.prepareSampleCoarseReads = if 2 ^ S.K ≤ s.totalApprox then 0 else S.b + 1 := rfl
/-- Total pre-sample work (coarse-estimator reads plus repaired level summaries) is at most
`3 * S.b + 1` when `n < 2 ^ S.b`. -/
theorem prepareSample_totalWork_le (s : EBUSSampler S eMin n)
    (hne : 0 < activeCount s.weights) (hn_lt : n < 2 ^ S.b) :
    s.prepareSampleCoarseReads + (s.prepareSample hn_lt.le hne).2 ≤ 3 * S.b + 1 := by
  have hsum := s.prepareSample_summaryUpdates_le hne hn_lt
  dsimp only [prepareSampleCoarseReads]
  split_ifs <;> omega
end
end EBUSSampler
end Papers.arxiv_2506_14062
