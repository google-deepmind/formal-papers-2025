module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.Dyadic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cardinality Invariant Sets

This module formalizes Section 5 of Jacek Marchwicki and Błażej Żmija's *Bounded ranges of
cardinal functions* (`arXiv:2508.13016`, lines 602–725), inside
`namespace Papers.arxiv_2508_13016`:

1. **Large elements of `Cis(x)` and the dyadic sequence (Lemma `trywialnefixy`)**:
   `(∑' n, x n, ∞) ⊆ cis x`, the equivalence `2 ∈ cardinalRange x ↔ (∑' n, x n) ∈ cis x`, and
   `cis dyadicSeq = [1, ∞)`.
2. **Prepending `1` to a non-dyadic extension of `dyadicSeq`**: for `a > 0`,
   `a + 1 ∈ cis (consSeq a dyadicSeq)`; when in addition `a ∈ (0, 1)` is non-dyadic,
   `1 ∈ cis (consSeq a dyadicSeq)`.
3. **Duplicated dyadic sequence (Example `ExampleFixMax2`)**: `dupDyadicSeq` (`1/2, 1/2, 1/4,
   1/4, ...`), its achievement set `[0, 2]`, multiplicity `𝔠` on `(0, 2)`, cardinal range
   `{1, 𝔠}`, membership `{1, 𝔠} ∈ I1Class`, 7-case evaluation of `cardinalFun (consSeq y
   dupDyadicSeq)`, and `cis dupDyadicSeq = (0, ∞) \ {2}`.
4. **Full cardinality invariant set `(0, ∞)` (Example `ExampleFixMax3`)**: sequences satisfying
   `HasPropertyA` (witnessed by `propABaseSeq`), the interleaved remainder sequence
   `interleaveTailSeq x`, complete proof that `cardinalRange (interleaveTailSeq x) =
   ℕ₊ ∪ {ℵ₀, 𝔠}`, and `cis (interleaveTailSeq x) = (0, ∞)`.
5. **Boundedness consequences (Proposition `zawieranaturalne` and corollaries)**: `cis x = (0, ∞)`
   forces `ℕ₊ ⊆ cardinalRange x`; for bounded `cardinalRange x`, `cis x ⊂ (0, ∞)` and
   `cardinalFun x t < sSup (cardinalRange x)` on `cis x ∩ achievementSet x`; and the
   characterization of unbounded `cardinalRange x`.

## Main declarations

- `Papers.arxiv_2508_13016.Ioi_tsum_subset_cis`
- `Papers.arxiv_2508_13016.two_mem_cardinalRange_iff_tsum_mem_cis`
- `Papers.arxiv_2508_13016.cis_dyadicSeq`
- `Papers.arxiv_2508_13016.one_mem_cis_consSeq_dyadicSeq_of_not_dyadic`
- `Papers.arxiv_2508_13016.dupDyadicSeq`
- `Papers.arxiv_2508_13016.cardinalRange_dupDyadicSeq`
- `Papers.arxiv_2508_13016.one_continuum_mem_I1Class`
- `Papers.arxiv_2508_13016.cis_dupDyadicSeq`
- `Papers.arxiv_2508_13016.HasPropertyA`
- `Papers.arxiv_2508_13016.interleaveTailSeq`
- `Papers.arxiv_2508_13016.cardinalRange_interleaveTailSeq`
- `Papers.arxiv_2508_13016.cis_interleaveTailSeq`
- `Papers.arxiv_2508_13016.exists_cis_eq_Ioi`
- `Papers.arxiv_2508_13016.nat_pos_subset_of_cis_eq_Ioi`
- `Papers.arxiv_2508_13016.cis_ssubset_Ioi_of_isBoundedRange`
- `Papers.arxiv_2508_13016.cardinalFun_lt_sSup_of_mem_cis_of_isBoundedRange`
- `Papers.arxiv_2508_13016.cardinalFun_lt_of_mem_cis_of_isBoundedRange`
- `Papers.arxiv_2508_13016.not_isBoundedRange_cardinalRange_iff`

## Source correspondence

- `arXiv:2508.13016v1`, Section 5 (`trywialnefixy`, unlabelled Example on line 635,
  `ExampleFixMax2`, `ExampleFixMax3`, `zawieranaturalne`, and corollaries/propositions on bounded
  cardinal ranges).

## Formalization Notes

- Section 5, Example 5.4 (`Bounded-ranges-of-cardinal-functions-FIN.tex:635`, unlabelled in TeX):
  omits `x₁ < 1` (`a < 1`) needed for `1 ∈ cis (consSeq a dyadicSeq)` (for `a = 4 / 3`,
  `1 ∉ cis`). See `README.md#formalization-notes` and `Papers/arxiv_2508_13016/Errata.lean`.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Large elements of `Cis(x)` and `cis dyadicSeq = [1, ∞)` -/

/-- Prepending `y > ∑' n, x n` to a nonnegative summable sequence `x` leaves `cardinalRange`
unchanged. -/
theorem cardinalRange_consSeq_eq_of_gt_tsum {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x)
    {y : ℝ} (hy : ∑' n, x n < y) :
    cardinalRange (consSeq y x) = cardinalRange x := by
  have hy0 : 0 < y := lt_of_le_of_lt (tsum_nonneg hx0) hy
  have hA := achievementSet_consSeq hy0.ne' hxs
  have hcf := cardinalFun_consSeq hy0.ne' hxs
  ext c
  simp only [mem_cardinalRange_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hA] at ht
    rcases ht with ht1 | ⟨u, hu, rfl⟩
    · have hnot : t - y ∉ achievementSet x := fun hm ↦ by
        linarith [(achievementSet_subset_Icc hx0 hxs ht1).2,
          (achievementSet_subset_Icc hx0 hxs hm).1]
      rw [hcf, cardinalFun_eq_zero_of_notMem hnot, add_zero]
      exact ⟨t, ht1, rfl⟩
    · have hnot : y + u ∉ achievementSet x := fun hm ↦ by
        linarith [(achievementSet_subset_Icc hx0 hxs hm).2,
          (achievementSet_subset_Icc hx0 hxs hu).1]
      rw [hcf, cardinalFun_eq_zero_of_notMem hnot, zero_add, add_sub_cancel_left]
      exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hnot : u - y ∉ achievementSet x := fun hm ↦ by
      linarith [(achievementSet_subset_Icc hx0 hxs hu).2,
        (achievementSet_subset_Icc hx0 hxs hm).1]
    refine ⟨u, hA ▸ Or.inl hu, ?_⟩
    rw [hcf, cardinalFun_eq_zero_of_notMem hnot, add_zero]

/-- Every real number strictly greater than `∑' n, x n` belongs to `cis x`. -/
theorem Ioi_tsum_subset_cis {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x) :
    Set.Ioi (∑' n, x n) ⊆ cis x := by
  intro y hy
  rw [mem_cis_iff]
  exact ⟨lt_of_le_of_lt (tsum_nonneg hx0) hy, cardinalRange_consSeq_eq_of_gt_tsum hx0 hxs hy⟩

/-- When `0 < ∑' n, x n`, prepending `∑' n, x n` to `x` inserts `2` into `cardinalRange x`. -/
theorem cardinalRange_consSeq_tsum_eq_insert_two {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) (hS : 0 < ∑' n, x n) :
    cardinalRange (consSeq (∑' n, x n) x) = insert 2 (cardinalRange x) := by
  let S := ∑' n, x n
  have hA := achievementSet_consSeq (y := S) hS.ne' hxs
  have hcf := cardinalFun_consSeq (y := S) hS.ne' hxs
  ext c; simp only [mem_cardinalRange_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hcf]
    rcases lt_trichotomy t S with hlt | rfl | hgt
    · have h0 : cardinalFun x (t - S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        linarith [(achievementSet_subset_Icc hx0 hxs hm).1]
      rw [h0, add_zero]; right; rw [hA] at ht
      rcases ht with ht1 | ⟨u, hu, rfl⟩
      · exact ⟨t, ht1, rfl⟩
      · exfalso; linarith [(achievementSet_subset_Icc hx0 hxs hu).1]
    · left; rw [sub_self, cardinalFun_tsum_eq_one hx0 hxs, cardinalFun_zero_eq_one hx0 hxs]
      norm_num
    · have h0 : cardinalFun x t = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        linarith [(achievementSet_subset_Icc hx0 hxs hm).2]
      rw [h0, zero_add]; right; rw [hA] at ht
      rcases ht with ht1 | ⟨u, hu, rfl⟩
      · exfalso; linarith [(achievementSet_subset_Icc hx0 hxs ht1).2]
      · exact ⟨u, hu, by simp [add_sub_cancel_left]⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · refine ⟨S, hA ▸ Or.inl (tsum_mem_achievementSet x), ?_⟩
      rw [hcf, sub_self, cardinalFun_tsum_eq_one hx0 hxs, cardinalFun_zero_eq_one hx0 hxs]
      norm_num
    · rcases eq_or_lt_of_le (achievementSet_subset_Icc hx0 hxs ht).2 with rfl | ht_lt
      · refine ⟨2 * S, hA ▸ Or.inr ⟨S, ht, by ring⟩, ?_⟩
        have h0 : cardinalFun x (2 * S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
          linarith [(achievementSet_subset_Icc hx0 hxs hm).2]
        rw [hcf, h0, zero_add, show 2 * S - S = S by ring]
      · refine ⟨t, hA ▸ Or.inl ht, ?_⟩
        have h0 : cardinalFun x (t - S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
          linarith [(achievementSet_subset_Icc hx0 hxs hm).1]
        rw [hcf, h0, add_zero]

/-- `2` belongs to `cardinalRange x` if and only if `∑' n, x n` belongs to `cis x`. -/
theorem two_mem_cardinalRange_iff_tsum_mem_cis {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) :
    (2 : Cardinal) ∈ cardinalRange x ↔ (∑' n, x n) ∈ cis x := by
  rcases eq_or_lt_of_le (tsum_nonneg hx0) with hS0 | hS
  · refine ⟨fun h2m ↦ ?_, fun hcis ↦ by linarith [(mem_cis_iff.mp hcis).1]⟩
    obtain ⟨t, ht, h2⟩ := mem_cardinalRange_iff.mp h2m
    have htIcc := achievementSet_subset_Icc hx0 hxs ht
    have ht0 : t = 0 := by linarith [htIcc.1, htIcc.2]
    rw [ht0, cardinalFun_zero_eq_one hx0 hxs] at h2; norm_num at h2
  · rw [mem_cis_iff, cardinalRange_consSeq_tsum_eq_insert_two hx0 hxs hS]
    exact ⟨fun h2 ↦ ⟨hS, Set.insert_eq_of_mem h2⟩,
      fun ⟨_, heq⟩ ↦ heq ▸ Set.mem_insert 2 (cardinalRange x)⟩

/-- The cardinality invariant set of `dyadicSeq` is `[1, ∞)`. -/
theorem cis_dyadicSeq : cis dyadicSeq = Set.Ici 1 := by
  ext y; simp only [Set.mem_Ici]
  constructor
  · intro hy
    obtain ⟨hy0, hrng⟩ := mem_cis_iff.mp hy
    by_contra hlt
    have hy1 : y < 1 := not_le.mp hlt
    rw [cardinalRange_dyadicSeq] at hrng
    by_cases hd : isDyadicReal y
    · rw [cardinalRange_consSeq_dyadicSeq_of_dyadic hy0 hy1 hd] at hrng
      have h3 : (3 : Cardinal) ∈ ({1, 2, 3, 4} : Set Cardinal) := by simp
      rw [hrng] at h3; rcases h3 with h | h <;> norm_num at h
    · rw [cardinalRange_consSeq_dyadicSeq_of_not_dyadic hy0 hy1 hd] at hrng
      have h3 : (3 : Cardinal) ∈ ({1, 2, 3} : Set Cardinal) := by simp
      rw [hrng] at h3; rcases h3 with h | h <;> norm_num at h
  · intro hy1
    rcases eq_or_lt_of_le hy1 with rfl | hgt
    · rw [← tsum_dyadicSeq]
      refine (two_mem_cardinalRange_iff_tsum_mem_cis dyadicSeq_nonneg summable_dyadicSeq).mp ?_
      rw [cardinalRange_dyadicSeq]; simp
    · exact Ioi_tsum_subset_cis dyadicSeq_nonneg summable_dyadicSeq (tsum_dyadicSeq ▸ hgt)

/-- There exists a sequence satisfying the standing convention with `cis x = [∑' n, x n, ∞)`. -/
theorem exists_cis_eq_Ici_tsum :
    ∃ x : ℕ → ℝ, IsPositiveAntitone x ∧ cis x = Set.Ici (∑' n, x n) :=
  ⟨dyadicSeq, isPositiveAntitone_dyadicSeq, by rw [cis_dyadicSeq, tsum_dyadicSeq]⟩

/-! ### Non-dyadic single-term extension of `dyadicSeq` -/

/-- For any `a > 0`, `a + 1` belongs to `cis (consSeq a dyadicSeq)`. -/
theorem add_one_mem_cis_consSeq_dyadicSeq_of_not_dyadic {a : ℝ} (ha0 : 0 < a) :
    a + 1 ∈ cis (consSeq a dyadicSeq) := by
  have hx0 : ∀ n, 0 ≤ consSeq a dyadicSeq n := fun n ↦ by
    cases n with
    | zero => rw [consSeq_zero]; exact ha0.le
    | succ k => rw [consSeq_succ]; exact dyadicSeq_nonneg k
  have hxs : Summable (consSeq a dyadicSeq) := summable_consSeq_iff.mpr summable_dyadicSeq
  have hsum : ∑' n, consSeq a dyadicSeq n = a + 1 := by
    rw [tsum_consSeq summable_dyadicSeq, tsum_dyadicSeq]
  rw [← hsum]
  refine (two_mem_cardinalRange_iff_tsum_mem_cis hx0 hxs).mp ?_
  have hmin : 0 < min a 1 := lt_min ha0 zero_lt_one
  obtain ⟨d, hd_Ioo, hdd⟩ := dense_iff_inter_open.mp dense_isDyadicReal (Set.Ioo 0 (min a 1))
    isOpen_Ioo ⟨(min a 1) / 2, by simp only [Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩⟩
  have hd_pos : 0 < d := hd_Ioo.1
  have hd_lt_a : d < a := lt_of_lt_of_le hd_Ioo.2 (min_le_left a 1)
  have hd_lt_one : d < 1 := lt_of_lt_of_le hd_Ioo.2 (min_le_right a 1)
  have hd_mem : d ∈ achievementSet (consSeq a dyadicSeq) := by
    rw [achievementSet_consSeq ha0.ne' summable_dyadicSeq]
    exact Or.inl (achievementSet_dyadicSeq ▸ ⟨hd_pos.le, hd_lt_one.le⟩)
  have hzero : cardinalFun dyadicSeq (d - a) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
    rw [achievementSet_dyadicSeq] at hm; linarith [hm.1]
  have hval : cardinalFun (consSeq a dyadicSeq) d = 2 := by
    rw [cardinalFun_consSeq ha0.ne' summable_dyadicSeq,
      cardinalFun_dyadicSeq_of_dyadic ⟨hd_pos, hd_lt_one⟩ hdd, hzero, add_zero]
  exact hval ▸ mem_cardinalRange_iff.mpr ⟨d, hd_mem, rfl⟩

/-- For non-dyadic `a ∈ (0, 1)`, `1` belongs to `cis (consSeq a dyadicSeq)` (strictly below the
total sum `a + 1`). Note `a < 1` is required: `a = 4 / 3` satisfies `IsPositiveAntitone` and
is non-dyadic, yet `1 ∉ cis (consSeq (4 / 3) dyadicSeq)`. -/
theorem one_mem_cis_consSeq_dyadicSeq_of_not_dyadic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (had : ¬ isDyadicReal a) :
    (1 : ℝ) ∈ cis (consSeq a dyadicSeq) := by
  rw [mem_cis_iff]; refine ⟨zero_lt_one, ?_⟩
  let u : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * consSeq 1 (consSeq a dyadicSeq) n
  let v : ℕ → ℝ := consSeq (a / 2) dyadicSeq
  have hu_ne : ∀ n, u n ≠ 0 := fun n ↦ by
    cases n with
    | zero => simp [u]
    | succ m => cases m with | zero => simp [u, ha0.ne'] | succ k => simp [u]
  have hv_ne : ∀ n, v n ≠ 0 := fun n ↦ by
    cases n with | zero => simp [v, ha0.ne'] | succ k => simp [v]
  let swap01 : ℕ ≃ ℕ := Equiv.swap 0 1
  let e : {n : ℕ // u n ≠ 0} ≃ {n : ℕ // v n ≠ 0} :=
    { toFun := fun ⟨n, _⟩ ↦ ⟨swap01 n, hv_ne (swap01 n)⟩
      invFun := fun ⟨n, _⟩ ↦ ⟨swap01 n, hu_ne (swap01 n)⟩
      left_inv := fun ⟨n, _⟩ ↦ by ext1; exact Equiv.swap_apply_self 0 1 n
      right_inv := fun ⟨n, _⟩ ↦ by ext1; exact Equiv.swap_apply_self 0 1 n }
  have he : ∀ i : {n : ℕ // u n ≠ 0}, u i.1 = v (e i).1 := by
    rintro ⟨n, _⟩
    cases n with
    | zero => dsimp [u, v, e, swap01]; rw [Equiv.swap_apply_left]; simp [dyadicSeq_apply]
    | succ m =>
      cases m with
      | zero => dsimp [u, v, e, swap01]; rw [Equiv.swap_apply_right]; simp [div_eq_inv_mul]
      | succ k =>
        dsimp [u, v, e, swap01]; rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        simp only [consSeq_succ, dyadicSeq_apply, pow_succ']; ring
  rw [← cardinalRange_smul (x := consSeq 1 (consSeq a dyadicSeq)) (c := 1 / 2) (by norm_num),
    cardinalRange_rearrange e he,
    cardinalRange_consSeq_dyadicSeq_of_not_dyadic (by linarith) (by linarith)
      (by rwa [isDyadicReal_div_two_iff]),
    cardinalRange_consSeq_dyadicSeq_of_not_dyadic ha0 ha1 had]

/-! ### Pairwise series grouping and duplicated dyadic sequence (`dupDyadicSeq`) -/

private def natModTwoEquiv : ℕ × Fin 2 ≃ ℕ where
  toFun p := 2 * p.1 + p.2.1
  invFun m := (m / 2, ⟨m % 2, Nat.mod_lt m (by norm_num)⟩)
  left_inv p := by rcases p with ⟨k, ⟨r, hr⟩⟩; ext <;> dsimp <;> omega
  right_inv m := by dsimp; omega

private lemma summable_and_tsum_pair {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hpair : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1))) :
    Summable f ∧ (∑' n, f n) = ∑' k, (f (2 * k) + f (2 * k + 1)) := by
  let g : ℕ × Fin 2 → ℝ := fun p ↦ f (natModTwoEquiv p)
  have hg0 : ∀ p, 0 ≤ g p := fun _ ↦ hf0 _
  have hrow : ∀ k : ℕ, (∑' r : Fin 2, g (k, r)) = f (2 * k) + f (2 * k + 1) := fun k ↦ by
    rw [tsum_fintype, Fin.sum_univ_two]; simp [g, natModTwoEquiv]
  have hg_sum : Summable g := (summable_prod_of_nonneg hg0).mpr
    ⟨fun _ ↦ Summable.of_finite, hpair.congr fun k ↦ (hrow k).symm⟩
  refine ⟨natModTwoEquiv.summable_iff.mp hg_sum, ?_⟩
  rw [← natModTwoEquiv.tsum_eq f]
  exact hg_sum.tsum_prod.trans (tsum_congr hrow)

/-- The duplicated dyadic sequence `(1/2, 1/2, 1/4, 1/4, 1/8, 1/8, ...)`, defined by
`n ↦ 1 / 2 ^ (n / 2 + 1)`. -/
noncomputable def dupDyadicSeq : ℕ → ℝ := fun n ↦ 1 / (2 : ℝ) ^ (n / 2 + 1)

/-- Unapplied definitional equality for `dupDyadicSeq`. -/
theorem dupDyadicSeq_def : dupDyadicSeq = fun n ↦ 1 / (2 : ℝ) ^ (n / 2 + 1) := by rfl

@[simp]
theorem dupDyadicSeq_apply (n : ℕ) : dupDyadicSeq n = 1 / (2 : ℝ) ^ (n / 2 + 1) := by rfl

/-- Even-indexed terms of `dupDyadicSeq` agree with `dyadicSeq`. -/
theorem dupDyadicSeq_even (k : ℕ) : dupDyadicSeq (2 * k) = dyadicSeq k := by
  simp [dupDyadicSeq_apply, dyadicSeq_apply]

/-- Odd-indexed terms of `dupDyadicSeq` agree with `dyadicSeq`. -/
theorem dupDyadicSeq_odd (k : ℕ) : dupDyadicSeq (2 * k + 1) = dyadicSeq k := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [dupDyadicSeq_apply, dyadicSeq_apply, hdiv]

/-- Every term of `dupDyadicSeq` is strictly positive. -/
theorem dupDyadicSeq_pos (n : ℕ) : 0 < dupDyadicSeq n := by rw [dupDyadicSeq_apply]; positivity

/-- Every term of `dupDyadicSeq` is nonnegative. -/
theorem dupDyadicSeq_nonneg (n : ℕ) : 0 ≤ dupDyadicSeq n := (dupDyadicSeq_pos n).le

/-- Every term of `dupDyadicSeq` is nonzero. -/
theorem dupDyadicSeq_ne_zero (n : ℕ) : dupDyadicSeq n ≠ 0 := (dupDyadicSeq_pos n).ne'

/-- `dupDyadicSeq` is nonincreasing. -/
theorem dupDyadicSeq_antitone : Antitone dupDyadicSeq := by
  intro m n hmn; simp only [dupDyadicSeq_apply]
  have hdiv : m / 2 ≤ n / 2 := Nat.div_le_div_right hmn
  gcongr; norm_num

/-- `dupDyadicSeq` is summable. -/
theorem summable_dupDyadicSeq : Summable dupDyadicSeq :=
  (summable_and_tsum_pair dupDyadicSeq_nonneg
    ((summable_dyadicSeq.add summable_dyadicSeq).congr fun k ↦ by
      rw [dupDyadicSeq_even, dupDyadicSeq_odd])).1

/-- `dupDyadicSeq` satisfies the standing positivity, monotonicity, and summability convention. -/
theorem isPositiveAntitone_dupDyadicSeq : IsPositiveAntitone dupDyadicSeq :=
  isPositiveAntitone_iff.mpr ⟨dupDyadicSeq_pos, dupDyadicSeq_antitone, summable_dupDyadicSeq⟩

/-- The sum of `dupDyadicSeq` is `2`. -/
theorem tsum_dupDyadicSeq : ∑' n, dupDyadicSeq n = 2 := by
  have hpair : Summable (fun k : ℕ ↦ dupDyadicSeq (2 * k) + dupDyadicSeq (2 * k + 1)) :=
    (summable_dyadicSeq.add summable_dyadicSeq).congr fun k ↦ by
      rw [dupDyadicSeq_even, dupDyadicSeq_odd]
  rw [(summable_and_tsum_pair dupDyadicSeq_nonneg hpair).2,
    show (fun k : ℕ ↦ dupDyadicSeq (2 * k) + dupDyadicSeq (2 * k + 1)) =
      fun k ↦ 2 * dyadicSeq k by ext k; rw [dupDyadicSeq_even, dupDyadicSeq_odd]; ring,
    tsum_mul_left, tsum_dyadicSeq, mul_one]

private def combineDupSel (η₁ η₂ : {k : ℕ // dyadicSeq k ≠ 0} → Bool) :
    {n : ℕ // dupDyadicSeq n ≠ 0} → Bool :=
  fun ⟨m, _⟩ ↦
    if m % 2 = 0 then η₁ ⟨m / 2, dyadicSeq_ne_zero (m / 2)⟩
    else η₂ ⟨m / 2, dyadicSeq_ne_zero (m / 2)⟩

private lemma subsum_combineDupSel (η₁ η₂ : {k : ℕ // dyadicSeq k ≠ 0} → Bool) :
    subsum dupDyadicSeq (combineDupSel η₁ η₂) = subsum dyadicSeq η₁ + subsum dyadicSeq η₂ := by
  let eDup : ℕ ≃ {n : ℕ // dupDyadicSeq n ≠ 0} :=
    ⟨fun m ↦ ⟨m, dupDyadicSeq_ne_zero m⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eDya : ℕ ≃ {k : ℕ // dyadicSeq k ≠ 0} :=
    ⟨fun k ↦ ⟨k, dyadicSeq_ne_zero k⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let f : ℕ → ℝ := fun m ↦ if combineDupSel η₁ η₂ (eDup m) then dupDyadicSeq m else 0
  let f₁ : ℕ → ℝ := fun k ↦ if η₁ (eDya k) then dyadicSeq k else 0
  let f₂ : ℕ → ℝ := fun k ↦ if η₂ (eDya k) then dyadicSeq k else 0
  have hf0 : ∀ m, 0 ≤ f m := fun m ↦ by
    dsimp [f]; split_ifs <;> [exact dupDyadicSeq_nonneg m; exact le_rfl]
  have hf₁ : Summable f₁ := summable_dyadicSeq.of_nonneg_of_le
    (fun k ↦ by dsimp [f₁]; split_ifs <;> [exact dyadicSeq_nonneg k; exact le_rfl])
    (fun k ↦ by dsimp [f₁]; split_ifs <;> [exact le_rfl; exact dyadicSeq_nonneg k])
  have hf₂ : Summable f₂ := summable_dyadicSeq.of_nonneg_of_le
    (fun k ↦ by dsimp [f₂]; split_ifs <;> [exact dyadicSeq_nonneg k; exact le_rfl])
    (fun k ↦ by dsimp [f₂]; split_ifs <;> [exact le_rfl; exact dyadicSeq_nonneg k])
  have hpair_eq : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) = f₁ k + f₂ k := fun k ↦ by
    have hm1 : (2 * k + 1) % 2 = 1 := by omega
    have hd1 : (2 * k + 1) / 2 = k := by omega
    have h2k : f (2 * k) = f₁ k := by dsimp [f, f₁, combineDupSel, eDup, eDya]; simp
    have h2k1 : f (2 * k + 1) = f₂ k := by
      dsimp [f, f₂, combineDupSel, eDup, eDya]; simp [hm1, hd1]
    rw [h2k, h2k1]
  have hpair : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) :=
    (hf₁.add hf₂).congr fun k ↦ (hpair_eq k).symm
  rw [subsum_def, subsum_def, subsum_def, ← eDup.tsum_eq, ← eDya.tsum_eq, ← eDya.tsum_eq]
  exact (summable_and_tsum_pair hf0 hpair).2.trans
    ((tsum_congr hpair_eq).trans (hf₁.tsum_add hf₂))

/-- The achievement set of `dupDyadicSeq` is `[0, 2]`. -/
theorem achievementSet_dupDyadicSeq : achievementSet dupDyadicSeq = Set.Icc 0 2 := by
  refine subset_antisymm ?_ fun t ht ↦ ?_
  · have hsub := achievementSet_subset_Icc dupDyadicSeq_nonneg summable_dupDyadicSeq
    rwa [tsum_dupDyadicSeq] at hsub
  · have hhalf : t / 2 ∈ achievementSet dyadicSeq := by
      rw [achievementSet_dyadicSeq]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨η, hη⟩ := mem_achievementSet_iff.mp hhalf
    exact mem_achievementSet_iff.mpr ⟨combineDupSel η η, by rw [subsum_combineDupSel, hη]; ring⟩

/-- `dupDyadicSeq` is an interval-filling sequence. -/
theorem isIntervalFilling_dupDyadicSeq : IsIntervalFilling dupDyadicSeq := by
  rw [isIntervalFilling_iff, achievementSet_dupDyadicSeq]
  exact ⟨isPositiveAntitone_dupDyadicSeq, isSingleInterval_Icc_zero zero_lt_two⟩

/-- `0` has a unique representation as a subsum of `dupDyadicSeq`. -/
theorem cardinalFun_dupDyadicSeq_zero : cardinalFun dupDyadicSeq 0 = 1 :=
  cardinalFun_zero_eq_one dupDyadicSeq_nonneg summable_dupDyadicSeq

/-- `2` has a unique representation as a subsum of `dupDyadicSeq`. -/
theorem cardinalFun_dupDyadicSeq_two : cardinalFun dupDyadicSeq 2 = 1 := by
  rw [← tsum_dupDyadicSeq]
  exact cardinalFun_tsum_eq_one dupDyadicSeq_nonneg summable_dupDyadicSeq

/-- Every `t ∈ (0, 2)` has continuum-many (`𝔠`) representations as a subsum of `dupDyadicSeq`. -/
theorem cardinalFun_dupDyadicSeq_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 2) :
    cardinalFun dupDyadicSeq t = 𝔠 := by
  let a : ℝ := max 0 (t - 1)
  let b : ℝ := min 1 t
  have hab : a < b :=
    max_lt_iff.mpr ⟨lt_min zero_lt_one ht.1, lt_min (by linarith [ht.2]) (by linarith)⟩
  have hu_ex : ∀ u : Set.Icc a b, ∃ η, subsum dyadicSeq η = u.1 := fun u ↦ by
    rw [← mem_achievementSet_iff, achievementSet_dyadicSeq]
    exact ⟨le_trans (le_max_left 0 (t - 1)) u.2.1, le_trans u.2.2 (min_le_left 1 t)⟩
  have htu_ex : ∀ u : Set.Icc a b, ∃ η, subsum dyadicSeq η = t - u.1 := fun u ↦ by
    rw [← mem_achievementSet_iff, achievementSet_dyadicSeq]
    exact ⟨by linarith [le_trans u.2.2 (min_le_right 1 t)],
      by linarith [le_trans (le_max_right 0 (t - 1)) u.2.1]⟩
  let f : Set.Icc a b → {ε : {n : ℕ // dupDyadicSeq n ≠ 0} → Bool // subsum dupDyadicSeq ε = t} :=
    fun u ↦ ⟨combineDupSel (hu_ex u).choose (htu_ex u).choose, by
      rw [subsum_combineDupSel, (hu_ex u).choose_spec, (htu_ex u).choose_spec]; ring⟩
  have hinj : Function.Injective f := by
    intro u₁ u₂ hEq
    have hleft : (hu_ex u₁).choose = (hu_ex u₂).choose := by
      ext i
      simpa [f, combineDupSel] using congrFun (congrArg Subtype.val hEq)
        ⟨2 * i.1, dupDyadicSeq_ne_zero (2 * i.1)⟩
    ext1; rw [← (hu_ex u₁).choose_spec, ← (hu_ex u₂).choose_spec, hleft]
  have hle : 𝔠 ≤ cardinalFun dupDyadicSeq t := by
    rw [← Cardinal.mk_Icc_real hab, cardinalFun_def]
    exact Cardinal.mk_le_of_injective hinj
  have ht_ach : t ∈ achievementSet dupDyadicSeq := by
    rw [achievementSet_dupDyadicSeq]; exact ⟨ht.1.le, ht.2.le⟩
  rcases cardinalFun_mem_range_values summable_dupDyadicSeq ht_ach with ⟨n, _, hn⟩ | hinf | hc
  · exact absurd hle (hn ▸ not_le_of_gt
      (Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
  · exact absurd hle (hinf ▸ not_le_of_gt Cardinal.aleph0_lt_continuum)
  · exact hc

/-- The cardinal range of `dupDyadicSeq` is `{1, 𝔠}`. -/
theorem cardinalRange_dupDyadicSeq : cardinalRange dupDyadicSeq = {1, 𝔠} := by
  ext c; simp only [mem_cardinalRange_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [achievementSet_dupDyadicSeq] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inl cardinalFun_dupDyadicSeq_zero
    rcases eq_or_lt_of_le ht.2 with rfl | ht2
    · exact Or.inl cardinalFun_dupDyadicSeq_two
    · exact Or.inr (cardinalFun_dupDyadicSeq_of_mem_Ioo ⟨ht0, ht2⟩)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mem_achievementSet _, cardinalFun_dupDyadicSeq_zero⟩
    · refine ⟨1, ?_, cardinalFun_dupDyadicSeq_of_mem_Ioo (by constructor <;> norm_num)⟩
      rw [achievementSet_dupDyadicSeq]; constructor <;> norm_num

/-- `{1, 𝔠}` belongs to `I1Class` (realized by `dupDyadicSeq`). -/
theorem one_continuum_mem_I1Class : ({1, 𝔠} : Set Cardinal) ∈ I1Class := by
  rw [mem_I1Class_iff]
  exact ⟨dupDyadicSeq, dupDyadicSeq_nonneg, summable_dupDyadicSeq,
    (isIntervalFilling_iff.mp isIntervalFilling_dupDyadicSeq).2, cardinalRange_dupDyadicSeq⟩

/-- For `y ∈ (0, 2]`, the achievement set of `consSeq y dupDyadicSeq` is `[0, 2 + y]`. -/
theorem achievementSet_consSeq_dupDyadicSeq {y : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2) :
    achievementSet (consSeq y dupDyadicSeq) = Set.Icc 0 (2 + y) := by
  rw [achievementSet_consSeq hy0.ne' summable_dupDyadicSeq, achievementSet_dupDyadicSeq]
  ext t; simp only [Set.mem_union, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro (⟨h0, h2⟩ | ⟨s, ⟨hs0, hs2⟩, rfl⟩) <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h2y⟩; rcases le_or_gt t 2 with ht2 | ht2
    · exact Or.inl ⟨h0, ht2⟩
    · exact Or.inr ⟨t - y, ⟨by linarith, by linarith⟩, by ring⟩

/-- Piecewise 7-case evaluation of `cardinalFun (consSeq y dupDyadicSeq)` on `[0, 2 + y]` when
`y ∈ (0, 2)`. -/
theorem cardinalFun_consSeq_dupDyadicSeq_cases {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    cardinalFun (consSeq y dupDyadicSeq) 0 = 1 ∧
      (∀ t ∈ Set.Ioo 0 y, cardinalFun (consSeq y dupDyadicSeq) t = 𝔠) ∧
      cardinalFun (consSeq y dupDyadicSeq) y = 𝔠 ∧
      (∀ t ∈ Set.Ioo y 2, cardinalFun (consSeq y dupDyadicSeq) t = 𝔠) ∧
      cardinalFun (consSeq y dupDyadicSeq) 2 = 𝔠 ∧
      (∀ t ∈ Set.Ioo 2 (2 + y), cardinalFun (consSeq y dupDyadicSeq) t = 𝔠) ∧
      cardinalFun (consSeq y dupDyadicSeq) (2 + y) = 1 := by
  have hcf := cardinalFun_consSeq hy0.ne' summable_dupDyadicSeq
  have hlt0 : ∀ u : ℝ, u < 0 → cardinalFun dupDyadicSeq u = 0 := fun u hu ↦
    cardinalFun_eq_zero_of_notMem fun hm ↦
      by rw [achievementSet_dupDyadicSeq] at hm; linarith [hm.1]
  have hgt2 : ∀ u : ℝ, 2 < u → cardinalFun dupDyadicSeq u = 0 := fun u hu ↦
    cardinalFun_eq_zero_of_notMem fun hm ↦
      by rw [achievementSet_dupDyadicSeq] at hm; linarith [hm.2]
  have h1le : (1 : Cardinal) ≤ 𝔠 :=
    le_of_lt (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
  have hc_inf : ℵ₀ ≤ 𝔠 := Cardinal.aleph0_lt_continuum.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcf, cardinalFun_dupDyadicSeq_zero, hlt0 _ (by linarith), add_zero]
  · intro t ht
    rw [hcf, cardinalFun_dupDyadicSeq_of_mem_Ioo ⟨ht.1, ht.2.trans hy2⟩,
      hlt0 _ (by linarith [ht.2]), add_zero]
  · rw [hcf, sub_self, cardinalFun_dupDyadicSeq_of_mem_Ioo ⟨hy0, hy2⟩,
      cardinalFun_dupDyadicSeq_zero, Cardinal.add_eq_left hc_inf h1le]
  · intro t ht
    rw [hcf, cardinalFun_dupDyadicSeq_of_mem_Ioo ⟨hy0.trans ht.1, ht.2⟩,
      cardinalFun_dupDyadicSeq_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Cardinal.add_eq_left hc_inf le_rfl]
  · rw [hcf, cardinalFun_dupDyadicSeq_two,
      cardinalFun_dupDyadicSeq_of_mem_Ioo ⟨by linarith, by linarith⟩,
      Cardinal.add_eq_right hc_inf h1le]
  · intro t ht
    rw [hcf, hgt2 t ht.1, zero_add,
      cardinalFun_dupDyadicSeq_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  · rw [hcf, hgt2 _ (by linarith), zero_add, add_sub_cancel_right, cardinalFun_dupDyadicSeq_two]

/-- For every `y ∈ (0, 2)`, `cardinalRange (consSeq y dupDyadicSeq) = {1, 𝔠}`. -/
theorem cardinalRange_consSeq_dupDyadicSeq {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    cardinalRange (consSeq y dupDyadicSeq) = {1, 𝔠} := by
  have hcases := cardinalFun_consSeq_dupDyadicSeq_cases hy0 hy2
  have hA := achievementSet_consSeq_dupDyadicSeq hy0 hy2.le
  ext c
  simp only [mem_cardinalRange_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hA] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inl hcases.1
    rcases lt_trichotomy t y with hty | rfl | hyt
    · exact Or.inr (hcases.2.1 t ⟨ht0, hty⟩)
    · exact Or.inr hcases.2.2.1
    rcases lt_trichotomy t 2 with ht2 | rfl | h2t
    · exact Or.inr (hcases.2.2.2.1 t ⟨hyt, ht2⟩)
    · exact Or.inr hcases.2.2.2.2.1
    rcases eq_or_lt_of_le ht.2 with rfl | ht2y
    · exact Or.inl hcases.2.2.2.2.2.2
    · exact Or.inr (hcases.2.2.2.2.2.1 t ⟨h2t, ht2y⟩)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mem_achievementSet _, hcases.1⟩
    · exact ⟨y, hA ▸ ⟨hy0.le, by linarith⟩, hcases.2.2.1⟩

/-- The cardinality invariant set of `dupDyadicSeq` is `(0, ∞) \ {2}`. -/
theorem cis_dupDyadicSeq : cis dupDyadicSeq = Set.Ioi 0 \ {2} := by
  ext y
  simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
  constructor
  · intro hy
    refine ⟨(mem_cis_iff.mp hy).1, ?_⟩
    rintro rfl
    rw [← tsum_dupDyadicSeq] at hy
    have h2 := (two_mem_cardinalRange_iff_tsum_mem_cis dupDyadicSeq_nonneg
      summable_dupDyadicSeq).mpr hy
    rw [cardinalRange_dupDyadicSeq] at h2
    rcases h2 with h21 | h2c
    · norm_num at h21
    · exact ((Cardinal.ofNat_lt_aleph0.trans Cardinal.aleph0_lt_continuum).ne h2c).elim
  · rintro ⟨hy0, hyne⟩
    rcases lt_or_gt_of_ne hyne with hy2 | hy2
    · rw [mem_cis_iff, cardinalRange_consSeq_dupDyadicSeq hy0 hy2, cardinalRange_dupDyadicSeq]
      exact ⟨hy0, rfl⟩
    · exact Ioi_tsum_subset_cis dupDyadicSeq_nonneg summable_dupDyadicSeq
        (tsum_dupDyadicSeq ▸ hy2)

/-- There exists a sequence satisfying the standing convention with
`cis x = (0, ∞) \ {∑' n, x n}`. -/
theorem exists_cis_eq_Ioi_diff_tsum :
    ∃ x : ℕ → ℝ, IsPositiveAntitone x ∧ cis x = Set.Ioi 0 \ {∑' n, x n} :=
  ⟨dupDyadicSeq, isPositiveAntitone_dupDyadicSeq, by rw [cis_dupDyadicSeq, tsum_dupDyadicSeq]⟩

/-! ### Sequences with `cis y = (0, ∞)`: `HasPropertyA` and `interleaveTailSeq` -/

/-- Rapid-decay condition `x_n > ∑_{k ≥ 0} (k + 2) x_{n + k + 1}` (with explicit summability of
the weighted tail series). -/
def HasPropertyA (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧ Summable x ∧
    (∀ n, Summable (fun k : ℕ ↦ (k + 2 : ℝ) * x (n + k + 1))) ∧
    ∀ n, (∑' k : ℕ, (k + 2 : ℝ) * x (n + k + 1)) < x n

theorem hasPropertyA_def (x : ℕ → ℝ) :
    HasPropertyA x ↔
      (∀ n, 0 < x n) ∧ Summable x ∧
        (∀ n, Summable (fun k : ℕ ↦ (k + 2 : ℝ) * x (n + k + 1))) ∧
        ∀ n, (∑' k : ℕ, (k + 2 : ℝ) * x (n + k + 1)) < x n := by rfl

@[simp]
theorem hasPropertyA_iff {x : ℕ → ℝ} :
    HasPropertyA x ↔
      (∀ n, 0 < x n) ∧ Summable x ∧
        (∀ n, Summable (fun k : ℕ ↦ (k + 2 : ℝ) * x (n + k + 1))) ∧
        ∀ n, (∑' k : ℕ, (k + 2 : ℝ) * x (n + k + 1)) < x n := by rfl

/-- `HasPropertyA` is preserved by taking any tail sequence `tailSeq k x`. -/
theorem HasPropertyA.tailSeq {x : ℕ → ℝ} (hx : HasPropertyA x) (k : ℕ) :
    HasPropertyA (tailSeq k x) := by
  rcases hasPropertyA_iff.mp hx with ⟨hpos, hsum, hwsum, hwlt⟩
  refine hasPropertyA_iff.mpr ⟨fun n ↦ by rw [tailSeq_apply]; exact hpos (n + k),
    summable_tailSeq hsum, fun n ↦ ?_, fun n ↦ ?_⟩
  · refine (hwsum (n + k)).congr fun j ↦ ?_; rw [tailSeq_apply]; congr 2; omega
  · rw [tailSeq_apply]; convert hwlt (n + k) using 2; ext j; rw [tailSeq_apply]; congr 2; omega

/-- Concrete geometric sequence `n ↦ 1 / 8 ^ (n + 1)` witnessing `HasPropertyA`. -/
noncomputable def propABaseSeq : ℕ → ℝ := fun n ↦ 1 / (8 : ℝ) ^ (n + 1)

theorem propABaseSeq_def : propABaseSeq = fun n ↦ 1 / (8 : ℝ) ^ (n + 1) := by rfl

@[simp]
theorem propABaseSeq_apply (n : ℕ) : propABaseSeq n = 1 / (8 : ℝ) ^ (n + 1) := by rfl

private lemma add_two_le_two_pow_succ (k : ℕ) : (k + 2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ']; push_cast at ih ⊢; linarith

/-- `propABaseSeq` satisfies `HasPropertyA`. -/
theorem hasPropertyA_propABaseSeq : HasPropertyA propABaseSeq := by
  have hpos : ∀ n, 0 < propABaseSeq n := fun n ↦ by rw [propABaseSeq_apply]; positivity
  have hgeom8 : Summable (fun n : ℕ ↦ (1 / 8 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable propABaseSeq := (hgeom8.mul_left (1 / 8)).congr fun n ↦ by
    rw [propABaseSeq_apply, one_div_pow, pow_succ']; ring
  have hgeom4_0 : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom4 : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) :=
    (hgeom4_0.mul_left (1 / 4)).congr fun k ↦ by rw [pow_succ']
  have htsum4 : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) = 1 / 3 := by
    have heq : (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
      ext k; rw [pow_succ']
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hdom : ∀ n k : ℕ,
      (k + 2 : ℝ) * propABaseSeq (n + k + 1) ≤ propABaseSeq n * (1 / 4 : ℝ) ^ (k + 1) := by
    intro n k
    have hk2 := add_two_le_two_pow_succ k
    have heq : (2 : ℝ) ^ (k + 1) * propABaseSeq (n + k + 1) =
        propABaseSeq n * (1 / 4 : ℝ) ^ (k + 1) := by
      simp only [propABaseSeq_apply]
      rw [one_div_pow, show n + k + 1 + 1 = (n + 1) + (k + 1) by omega,
        pow_add (8 : ℝ) (n + 1) (k + 1),
        show (8 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) by
          rw [← mul_pow]; norm_num]
      field_simp
    nlinarith [hpos (n + k + 1)]
  have hwsum : ∀ n, Summable (fun k : ℕ ↦ (k + 2 : ℝ) * propABaseSeq (n + k + 1)) := fun n ↦
    (hgeom4.mul_left (propABaseSeq n)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (hpos _).le) (hdom n)
  refine hasPropertyA_iff.mpr ⟨hpos, hsum, hwsum, fun n ↦ ?_⟩
  have hle := (hwsum n).tsum_le_tsum (hdom n) (hgeom4.mul_left (propABaseSeq n))
  rw [tsum_mul_left, htsum4] at hle; linarith [hpos n]

/-- Interleaved sequence `y` built from `x`: `y (2 * n) = ∑' k, x (n + k)` and
`y (2 * n + 1) = x n`. -/
noncomputable def interleaveTailSeq (x : ℕ → ℝ) : ℕ → ℝ :=
  fun m ↦ if m % 2 = 0 then ∑' k : ℕ, x (m / 2 + k) else x (m / 2)

theorem interleaveTailSeq_def (x : ℕ → ℝ) :
    interleaveTailSeq x = fun m ↦ if m % 2 = 0 then ∑' k : ℕ, x (m / 2 + k) else x (m / 2) := by
  rfl

theorem interleaveTailSeq_apply (x : ℕ → ℝ) (m : ℕ) :
    interleaveTailSeq x m = if m % 2 = 0 then ∑' k : ℕ, x (m / 2 + k) else x (m / 2) := by rfl

@[simp]
theorem interleaveTailSeq_even (x : ℕ → ℝ) (n : ℕ) :
    interleaveTailSeq x (2 * n) = ∑' k : ℕ, x (n + k) := by
  simp [interleaveTailSeq_apply]

@[simp]
theorem interleaveTailSeq_odd (x : ℕ → ℝ) (n : ℕ) :
    interleaveTailSeq x (2 * n + 1) = x n := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [interleaveTailSeq_apply, hmod, hdiv]

/-- Shifting `interleaveTailSeq x` by `2 * k` yields `interleaveTailSeq (tailSeq k x)`. -/
theorem tailSeq_two_mul_interleaveTailSeq (x : ℕ → ℝ) (k : ℕ) :
    tailSeq (2 * k) (interleaveTailSeq x) = interleaveTailSeq (tailSeq k x) := by
  ext m
  have hmod : (m + 2 * k) % 2 = m % 2 := by omega
  have hdiv : (m + 2 * k) / 2 = m / 2 + k := by omega
  simp only [tailSeq_apply, interleaveTailSeq_apply, hmod, hdiv]
  split_ifs
  · exact tsum_congr fun j ↦ by congr 1; omega
  · rfl

/-- Fundamental telescoping identity `y (2 * n) = y (2 * n + 1) + y (2 * n + 2)` for summable
`x`. -/
theorem interleaveTailSeq_even_eq_add {x : ℕ → ℝ} (hxs : Summable x) (n : ℕ) :
    interleaveTailSeq x (2 * n) =
      interleaveTailSeq x (2 * n + 1) + interleaveTailSeq x (2 * n + 2) := by
  have hs : Summable (fun k : ℕ ↦ x (n + k)) :=
    (summable_tailSeq (k := n) hxs).congr fun k ↦ by simp [add_comm]
  rw [interleaveTailSeq_even, show 2 * n + 2 = 2 * (n + 1) by omega, interleaveTailSeq_even,
    interleaveTailSeq_odd, hs.tsum_eq_zero_add]
  simp only [add_zero]; congr 1
  exact tsum_congr fun k ↦ by congr 1; omega

/-- Every term of `interleaveTailSeq x` is strictly positive when `x` is positive and summable. -/
theorem interleaveTailSeq_pos {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n) (hxs : Summable x) (m : ℕ) :
    0 < interleaveTailSeq x m := by
  by_cases hm : m % 2 = 0
  · have heq : m = 2 * (m / 2) := by omega
    have hnn : 0 ≤ ∑' k : ℕ, x (m / 2 + 1 + k) :=
      tsum_nonneg fun k ↦ (hx_pos (m / 2 + 1 + k)).le
    rw [heq, interleaveTailSeq_even_eq_add hxs, interleaveTailSeq_odd,
      show 2 * (m / 2) + 2 = 2 * (m / 2 + 1) by omega, interleaveTailSeq_even]
    linarith [hx_pos (m / 2)]
  · simp [interleaveTailSeq_apply, hm, hx_pos]

private def antiDiagEquiv : {p : ℕ × ℕ // p.2 ≤ p.1} ≃ ℕ × ℕ where
  toFun p := (p.1.2, p.1.1 - p.1.2)
  invFun q := ⟨(q.1 + q.2, q.1), by omega⟩
  left_inv p := by rcases p with ⟨⟨s, k⟩, h⟩; exact Subtype.ext (Prod.ext (by dsimp; omega) rfl)
  right_inv q := by rcases q with ⟨k, j⟩; exact Prod.ext rfl (by dsimp; omega)

private lemma summable_even_tail_and_eq {x : ℕ → ℝ} (hx : HasPropertyA x) (n : ℕ) :
    Summable (fun k : ℕ ↦ interleaveTailSeq x (2 * (n + k + 1))) ∧
      (∑' k : ℕ, interleaveTailSeq x (2 * (n + k + 1))) =
        ∑' s : ℕ, (s + 1 : ℝ) * x (n + s + 1) := by
  rcases hasPropertyA_iff.mp hx with ⟨hpos, _, hwsum, _⟩
  let D : ℕ × ℕ → ℝ := fun p ↦ if p.2 ≤ p.1 then x (n + p.1 + 1) else 0
  have hD_nn : ∀ p, 0 ≤ D p := fun p ↦ by dsimp [D]; split_ifs <;> [exact (hpos _).le; exact le_rfl]
  have hs1 : Summable (fun s : ℕ ↦ (s + 1 : ℝ) * x (n + s + 1)) :=
    (hwsum n).of_nonneg_of_le (fun s ↦ mul_nonneg (by positivity) (hpos _).le) fun s ↦ by
      nlinarith [hpos (n + s + 1)]
  have hD_row : ∀ s : ℕ, Summable (fun k : ℕ ↦ D (s, k)) ∧
      (∑' k : ℕ, D (s, k)) = (s + 1 : ℝ) * x (n + s + 1) := by
    intro s
    have hne0 : ∀ k ∉ Finset.range (s + 1), D (s, k) = 0 := fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      dsimp [D]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    refine ⟨summable_of_ne_finset_zero hne0, ?_⟩
    have hval : ∀ k ∈ Finset.range (s + 1), D (s, k) = x (n + s + 1) := fun k hk ↦ by
      simp [D, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    rw [tsum_eq_sum hne0, Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast; rfl
  have hD_sum : Summable D := (summable_prod_of_nonneg hD_nn).mpr
    ⟨fun s ↦ (hD_row s).1, hs1.congr fun s ↦ ((hD_row s).2).symm⟩
  let F : ℕ × ℕ → ℝ := fun q ↦ x (n + q.1 + 1 + q.2)
  have hF_nn : ∀ q, 0 ≤ F q := fun _ ↦ (hpos _).le
  have hsub_eq : ∀ p : {p : ℕ × ℕ // p.2 ≤ p.1}, F (antiDiagEquiv p) = D p.1 := by
    rintro ⟨⟨s, k⟩, hk⟩
    dsimp [F, D, antiDiagEquiv]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]; congr 1; omega
  have hD_sub_sum : Summable (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} ↦ D p.1) :=
    hD_sum.comp_injective Subtype.val_injective
  have hF_sum : Summable F :=
    antiDiagEquiv.summable_iff.mp (hD_sub_sum.congr fun p ↦ (hsub_eq p).symm)
  have hprod := (summable_prod_of_nonneg hF_nn).mp hF_sum
  have hrow_eq : ∀ k : ℕ, (∑' j : ℕ, F (k, j)) = interleaveTailSeq x (2 * (n + k + 1)) := by
    intro k; rw [interleaveTailSeq_even]
  refine ⟨hprod.2.congr hrow_eq, ?_⟩
  have htsum_sub : (∑' p : {p : ℕ × ℕ // p.2 ≤ p.1}, D p.1) = ∑' p : ℕ × ℕ, D p :=
    tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.2 ≤ p.1})
      (Function.support_subset_iff.mpr fun p hp ↦ by
        by_contra hnot; exact hp (by dsimp [D]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot))
  calc
    (∑' k : ℕ, interleaveTailSeq x (2 * (n + k + 1)))
      = ∑' k : ℕ, ∑' j : ℕ, F (k, j) := tsum_congr fun k ↦ (hrow_eq k).symm
    _ = ∑' q : ℕ × ℕ, F q := hF_sum.tsum_prod.symm
    _ = ∑' p : {p : ℕ × ℕ // p.2 ≤ p.1}, F (antiDiagEquiv p) := (antiDiagEquiv.tsum_eq F).symm
    _ = ∑' p : {p : ℕ × ℕ // p.2 ≤ p.1}, D p.1 := tsum_congr hsub_eq
    _ = ∑' p : ℕ × ℕ, D p := htsum_sub
    _ = ∑' s : ℕ, ∑' k : ℕ, D (s, k) := hD_sum.tsum_prod
    _ = ∑' s : ℕ, (s + 1 : ℝ) * x (n + s + 1) := tsum_congr fun s ↦ (hD_row s).2

/-- If `x` satisfies `HasPropertyA`, then `interleaveTailSeq x` is summable. -/
theorem summable_interleaveTailSeq {x : ℕ → ℝ} (hx : HasPropertyA x) :
    Summable (interleaveTailSeq x) := by
  rcases hasPropertyA_iff.mp hx with ⟨hpos, hxs, _, _⟩
  rw [← summable_nat_add_iff 2]
  refine (summable_and_tsum_pair (fun _ ↦ (interleaveTailSeq_pos hpos hxs _).le) ?_).1
  have hev := (summable_even_tail_and_eq hx 0).1
  have hod : Summable (fun k : ℕ ↦ x (k + 1)) :=
    (summable_tailSeq (k := 1) hxs).congr fun k ↦ by rw [tailSeq_apply]
  refine (hev.add hod).congr fun k ↦ ?_
  rw [show 2 * k + 2 = 2 * (0 + k + 1) by omega,
    show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, interleaveTailSeq_odd]

/-- Exact formula for odd-index remainders of `interleaveTailSeq x`, showing
`tailSum (interleaveTailSeq x) (2 * n + 1) < interleaveTailSeq x (2 * n + 1)`. -/
theorem tailSum_interleaveTailSeq_odd {x : ℕ → ℝ} (hx : HasPropertyA x) (n : ℕ) :
    tailSum (interleaveTailSeq x) (2 * n + 1) =
      ∑' k : ℕ, (k + 2 : ℝ) * x (n + k + 1) := by
  rcases hasPropertyA_iff.mp hx with ⟨hpos, hxs, _, _⟩
  obtain ⟨heven_sum, heven_eq⟩ := summable_even_tail_and_eq hx n
  have hodd_sum : Summable (fun k : ℕ ↦ x (n + k + 1)) :=
    (summable_tailSeq (k := n + 1) hxs).congr fun k ↦ by rw [tailSeq_apply]; congr 1; omega
  let f : ℕ → ℝ := fun m ↦ interleaveTailSeq x (2 * (n + 1) + m)
  have hf_pair : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) =
      interleaveTailSeq x (2 * (n + k + 1)) + x (n + k + 1) := fun k ↦ by
    dsimp [f]
    rw [show 2 * (n + 1) + 2 * k = 2 * (n + k + 1) by omega,
      show 2 * (n + 1) + (2 * k + 1) = 2 * (n + k + 1) + 1 by omega, interleaveTailSeq_odd]
  have hpair_sum : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) :=
    (heven_sum.add hodd_sum).congr fun k ↦ (hf_pair k).symm
  have hs1 : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * x (n + k + 1)) :=
    (hasPropertyA_iff.mp hx).2.2.1 n |>.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (hpos _).le) fun k ↦ by nlinarith [hpos (n + k + 1)]
  rw [tailSum_def, show (fun k : ℕ ↦ interleaveTailSeq x (2 * n + 1 + k + 1)) = f by
    ext m; dsimp [f]; congr 1; omega]
  rw [(summable_and_tsum_pair (fun _ ↦ (interleaveTailSeq_pos hpos hxs _).le) hpair_sum).2,
    tsum_congr hf_pair, heven_sum.tsum_add hodd_sum, heven_eq, ← hs1.tsum_add hodd_sum]
  exact tsum_congr fun k ↦ by ring

theorem tailSum_interleaveTailSeq_odd_lt {x : ℕ → ℝ} (hx : HasPropertyA x) (n : ℕ) :
    tailSum (interleaveTailSeq x) (2 * n + 1) < interleaveTailSeq x (2 * n + 1) := by
  rw [tailSum_interleaveTailSeq_odd hx n, interleaveTailSeq_odd]
  exact (hasPropertyA_iff.mp hx).2.2.2 n

/-- `interleaveTailSeq x` is strictly decreasing when `x` satisfies `HasPropertyA`. -/
theorem strictAnti_interleaveTailSeq {x : ℕ → ℝ} (hx : HasPropertyA x) :
    StrictAnti (interleaveTailSeq x) := by
  rcases hasPropertyA_iff.mp hx with ⟨hpos, hxs, _, _⟩
  have hys := summable_interleaveTailSeq hx
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  by_cases hm : m % 2 = 0
  · have heq : m = 2 * (m / 2) := by omega
    rw [heq, interleaveTailSeq_even_eq_add hxs]
    linarith [interleaveTailSeq_pos hpos hxs (2 * (m / 2) + 2)]
  · have heq : m = 2 * (m / 2) + 1 := by omega
    rw [heq]
    have hle : interleaveTailSeq x (2 * (m / 2) + 1 + 1) ≤
        tailSum (interleaveTailSeq x) (2 * (m / 2) + 1) := by
      rw [tailSum_eq_x_add_tailSum hys]
      linarith [tailSum_nonneg (fun j ↦ (interleaveTailSeq_pos hpos hxs j).le)
        (2 * (m / 2) + 1 + 1)]
    exact lt_of_le_of_lt hle (tailSum_interleaveTailSeq_odd_lt hx (m / 2))

/-- `interleaveTailSeq x` satisfies the standing positivity, monotonicity, and summability
convention when `x` satisfies `HasPropertyA`. -/
theorem isPositiveAntitone_interleaveTailSeq {x : ℕ → ℝ} (hx : HasPropertyA x) :
    IsPositiveAntitone (interleaveTailSeq x) := by
  rcases hasPropertyA_iff.mp hx with ⟨hpos, hxs, _, _⟩
  exact isPositiveAntitone_iff.mpr ⟨interleaveTailSeq_pos hpos hxs,
    (strictAnti_interleaveTailSeq hx).antitone, summable_interleaveTailSeq hx⟩

private lemma cardinalFun_interleaveTailSeq_expand {x : ℕ → ℝ} (hx : HasPropertyA x) (t : ℝ) :
    cardinalFun (interleaveTailSeq x) t =
      cardinalFun (interleaveTailSeq (tailSeq 1 x)) t +
        cardinalFun (interleaveTailSeq (tailSeq 1 x)) (t - interleaveTailSeq x 1) +
        cardinalFun (consSeq (interleaveTailSeq x 1) (interleaveTailSeq (tailSeq 1 x)))
          (t - interleaveTailSeq x 0) := by
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  have hpa1 := isPositiveAntitone_interleaveTailSeq (hx.tailSeq 1)
  have hdecomp : interleaveTailSeq x =
      consSeq (interleaveTailSeq x 0)
        (consSeq (interleaveTailSeq x 1) (interleaveTailSeq (tailSeq 1 x))) := by
    ext n
    cases n with
    | zero => rw [consSeq_zero]
    | succ m =>
      cases m with
      | zero => rw [consSeq_succ, consSeq_zero]
      | succ r =>
        rw [consSeq_succ, consSeq_succ, ← tailSeq_two_mul_interleaveTailSeq x 1, tailSeq_apply]
  conv_lhs => rw [hdecomp]
  rw [cardinalFun_consSeq (hpa.ne_zero 0) (summable_consSeq_iff.mpr hpa1.summable),
    cardinalFun_consSeq (hpa.ne_zero 1) hpa1.summable]

private lemma cardinalFun_interleaveTailSeq_eq_zero_of_gt_tsum {x : ℕ → ℝ} (hx : HasPropertyA x)
    {t : ℝ} (ht : tailSum (interleaveTailSeq x) 1 < t) :
    cardinalFun (interleaveTailSeq (tailSeq 1 x)) t = 0 := by
  have hpa := isPositiveAntitone_interleaveTailSeq (hx.tailSeq 1)
  refine cardinalFun_eq_zero_of_notMem fun hm ↦ ?_
  have hle := (achievementSet_subset_Icc hpa.nonneg hpa.summable hm).2
  have htsum : ∑' n, interleaveTailSeq (tailSeq 1 x) n = tailSum (interleaveTailSeq x) 1 := by
    rw [← tailSeq_two_mul_interleaveTailSeq x 1, Nat.mul_one, tailSum_eq_tsum_tailSeq]
  linarith

private lemma cardinalFun_interleaveTailSeq_eq_zero_of_neg {x : ℕ → ℝ} (hx : HasPropertyA x)
    {t : ℝ} (ht : t < 0) :
    cardinalFun (interleaveTailSeq x) t = 0 := by
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  exact cardinalFun_eq_zero_of_notMem fun hm ↦
    by linarith [(achievementSet_subset_Icc hpa.nonneg hpa.summable hm).1]

private lemma cardinalFun_cons_tail_eq_zero_of_neg {x : ℕ → ℝ} (hx : HasPropertyA x)
    {t : ℝ} (ht : t < 0) :
    cardinalFun (consSeq (interleaveTailSeq x 1) (interleaveTailSeq (tailSeq 1 x))) t = 0 := by
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  have hpa1 := isPositiveAntitone_interleaveTailSeq (hx.tailSeq 1)
  have hnn : ∀ n, 0 ≤ consSeq (interleaveTailSeq x 1) (interleaveTailSeq (tailSeq 1 x)) n := by
    intro n; cases n with
    | zero => rw [consSeq_zero]; exact hpa.nonneg 1
    | succ k => rw [consSeq_succ]; exact hpa1.nonneg k
  exact cardinalFun_eq_zero_of_notMem fun hm ↦
    by linarith [(achievementSet_subset_Icc hnn (summable_consSeq_iff.mpr hpa1.summable) hm).1]

private lemma cardinalFun_interleaveTailSeq_odd_eq_one (m : ℕ) :
    ∀ {x : ℕ → ℝ}, HasPropertyA x →
      cardinalFun (interleaveTailSeq x) (interleaveTailSeq x (2 * m + 1)) = 1 := by
  induction m with
  | zero =>
    intro x hx
    have hpa1 := isPositiveAntitone_interleaveTailSeq (hx.tailSeq 1)
    have hlt01 : interleaveTailSeq x 1 < interleaveTailSeq x 0 :=
      strictAnti_interleaveTailSeq hx zero_lt_one
    rw [cardinalFun_interleaveTailSeq_expand hx, sub_self,
      cardinalFun_interleaveTailSeq_eq_zero_of_gt_tsum hx
        (by simpa using tailSum_interleaveTailSeq_odd_lt hx 0),
      cardinalFun_zero_eq_one hpa1.nonneg hpa1.summable,
      cardinalFun_cons_tail_eq_zero_of_neg hx (by linarith)]
    simp
  | succ m ih =>
    intro x hx
    have hanti := strictAnti_interleaveTailSeq hx
    have hlt0 : interleaveTailSeq x (2 * (m + 1) + 1) < interleaveTailSeq x 0 := hanti (by omega)
    have hlt1 : interleaveTailSeq x (2 * (m + 1) + 1) < interleaveTailSeq x 1 := hanti (by omega)
    have hval : interleaveTailSeq x (2 * (m + 1) + 1) =
        interleaveTailSeq (tailSeq 1 x) (2 * m + 1) := by
      rw [← tailSeq_two_mul_interleaveTailSeq x 1, tailSeq_apply]; rfl
    rw [cardinalFun_interleaveTailSeq_expand hx,
      cardinalFun_interleaveTailSeq_eq_zero_of_neg (hx.tailSeq 1)
        (t := interleaveTailSeq x (2 * (m + 1) + 1) - interleaveTailSeq x 1) (by linarith),
      cardinalFun_cons_tail_eq_zero_of_neg hx (by linarith), add_zero, add_zero,
      hval, ih (hx.tailSeq 1)]

private lemma cardinalFun_interleaveTailSeq_zero_add_odd (k : ℕ) :
    ∀ {x : ℕ → ℝ}, HasPropertyA x →
      cardinalFun (interleaveTailSeq x)
        (interleaveTailSeq x 0 + interleaveTailSeq x (2 * k + 1)) = (k + 1 : Cardinal) := by
  induction k with
  | zero =>
    intro x hx
    have hpa := isPositiveAntitone_interleaveTailSeq hx
    have hpa1 := isPositiveAntitone_interleaveTailSeq (hx.tailSeq 1)
    have h0pos : 0 < interleaveTailSeq x 0 := hpa.pos 0
    have hgt1 : tailSum (interleaveTailSeq x) 1 < interleaveTailSeq x 1 := by
      simpa using tailSum_interleaveTailSeq_odd_lt hx 0
    have h1lt0 : interleaveTailSeq x 1 < interleaveTailSeq x 0 :=
      strictAnti_interleaveTailSeq hx zero_lt_one
    rw [cardinalFun_interleaveTailSeq_expand hx, add_sub_cancel_left, add_sub_cancel_right,
      cardinalFun_consSeq (hpa.ne_zero 1) hpa1.summable, sub_self,
      cardinalFun_interleaveTailSeq_eq_zero_of_gt_tsum hx (by linarith),
      cardinalFun_interleaveTailSeq_eq_zero_of_gt_tsum hx (by linarith),
      cardinalFun_interleaveTailSeq_eq_zero_of_gt_tsum hx hgt1,
      cardinalFun_zero_eq_one hpa1.nonneg hpa1.summable]
    simp
  | succ k ih =>
    intro x hx
    have hpa := isPositiveAntitone_interleaveTailSeq hx
    have hpa1 := isPositiveAntitone_interleaveTailSeq (hx.tailSeq 1)
    have hanti := strictAnti_interleaveTailSeq hx
    have hgt1 : tailSum (interleaveTailSeq x) 1 < interleaveTailSeq x 1 := by
      simpa using tailSum_interleaveTailSeq_odd_lt hx 0
    have h1lt0 : interleaveTailSeq x 1 < interleaveTailSeq x 0 := hanti zero_lt_one
    have hk_pos : 0 < interleaveTailSeq x (2 * (k + 1) + 1) := hpa.pos _
    have hk_lt1 : interleaveTailSeq x (2 * (k + 1) + 1) < interleaveTailSeq x 1 := hanti (by omega)
    have he0 : interleaveTailSeq x 2 = interleaveTailSeq (tailSeq 1 x) 0 := by
      rw [← tailSeq_two_mul_interleaveTailSeq x 1, tailSeq_apply]
    have hek : interleaveTailSeq x (2 * (k + 1) + 1) =
        interleaveTailSeq (tailSeq 1 x) (2 * k + 1) := by
      rw [← tailSeq_two_mul_interleaveTailSeq x 1, tailSeq_apply]; rfl
    have htele : interleaveTailSeq x 0 + interleaveTailSeq x (2 * (k + 1) + 1) -
        interleaveTailSeq x 1 =
        interleaveTailSeq (tailSeq 1 x) 0 + interleaveTailSeq (tailSeq 1 x) (2 * k + 1) := by
      have ht := interleaveTailSeq_even_eq_add (hasPropertyA_iff.mp hx).2.1 0
      simp only [Nat.mul_zero, zero_add] at ht
      linarith
    rw [cardinalFun_interleaveTailSeq_expand hx, add_sub_cancel_left,
      cardinalFun_consSeq (hpa.ne_zero 1) hpa1.summable,
      cardinalFun_interleaveTailSeq_eq_zero_of_gt_tsum hx (by linarith), zero_add,
      htele, ih (hx.tailSeq 1),
      cardinalFun_interleaveTailSeq_eq_zero_of_neg (hx.tailSeq 1)
        (t := interleaveTailSeq x (2 * (k + 1) + 1) - interleaveTailSeq x 1) (by linarith),
      add_zero, hek, cardinalFun_interleaveTailSeq_odd_eq_one k (hx.tailSeq 1)]
    push_cast; ring

private lemma cardinalFun_interleaveTailSeq_zero_step {x : ℕ → ℝ} (hx : HasPropertyA x) :
    cardinalFun (interleaveTailSeq x) (interleaveTailSeq x 0) =
      cardinalFun (interleaveTailSeq (tailSeq 1 x)) (interleaveTailSeq (tailSeq 1 x) 0) + 1 := by
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  have hpa1 := isPositiveAntitone_interleaveTailSeq (hx.tailSeq 1)
  have hgt1 : tailSum (interleaveTailSeq x) 1 < interleaveTailSeq x 1 := by
    simpa using tailSum_interleaveTailSeq_odd_lt hx 0
  have h1lt0 : interleaveTailSeq x 1 < interleaveTailSeq x 0 :=
    strictAnti_interleaveTailSeq hx zero_lt_one
  have htele : interleaveTailSeq x 0 - interleaveTailSeq x 1 =
      interleaveTailSeq (tailSeq 1 x) 0 := by
    have ht := interleaveTailSeq_even_eq_add (hasPropertyA_iff.mp hx).2.1 0
    have he0 : interleaveTailSeq x 2 = interleaveTailSeq (tailSeq 1 x) 0 := by
      rw [← tailSeq_two_mul_interleaveTailSeq x 1, tailSeq_apply]
    simp only [Nat.mul_zero, zero_add] at ht
    linarith
  have hc0 : cardinalFun (consSeq (interleaveTailSeq x 1) (interleaveTailSeq (tailSeq 1 x))) 0 =
      1 := cardinalFun_zero_eq_one (fun n ↦ by
        cases n with
        | zero => rw [consSeq_zero]; exact hpa.nonneg 1
        | succ k => rw [consSeq_succ]; exact hpa1.nonneg k)
        (summable_consSeq_iff.mpr hpa1.summable)
  rw [cardinalFun_interleaveTailSeq_expand hx, sub_self, hc0,
    cardinalFun_interleaveTailSeq_eq_zero_of_gt_tsum hx (by linarith), zero_add, htele]

private lemma aleph0_le_cardinalFun_interleaveTailSeq_zero {x : ℕ → ℝ} (hx : HasPropertyA x) :
    ℵ₀ ≤ cardinalFun (interleaveTailSeq x) (interleaveTailSeq x 0) := by
  have hge : ∀ N : ℕ, ∀ {z : ℕ → ℝ}, HasPropertyA z →
      (N : Cardinal) ≤ cardinalFun (interleaveTailSeq z) (interleaveTailSeq z 0) := by
    intro N; induction N with
    | zero => intro z _; simp
    | succ N ih =>
      intro z hz
      rw [cardinalFun_interleaveTailSeq_zero_step hz, Nat.cast_succ]
      exact add_le_add (ih (hz.tailSeq 1)) le_rfl
  exact Cardinal.aleph0_le.mpr fun N ↦ hge N hx

private lemma subsum_interleaveTailSeq_split {x : ℕ → ℝ} (hx : HasPropertyA x)
    (ε : {m : ℕ // interleaveTailSeq x m ≠ 0} → Bool) (K : ℕ) :
    subsum (interleaveTailSeq x) ε =
      (∑ m ∈ Finset.range K,
        if ε ⟨m, (isPositiveAntitone_interleaveTailSeq hx).ne_zero m⟩ then
          interleaveTailSeq x m else 0) +
      ∑' r : ℕ,
        if ε ⟨r + K, (isPositiveAntitone_interleaveTailSeq hx).ne_zero (r + K)⟩ then
          interleaveTailSeq x (r + K) else 0 := by
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  let eIdx : ℕ ≃ {m : ℕ // interleaveTailSeq x m ≠ 0} :=
    ⟨fun m ↦ ⟨m, hpa.ne_zero m⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let g : ℕ → ℝ := fun m ↦ if ε (eIdx m) then interleaveTailSeq x m else 0
  have hg : Summable g := hpa.summable.of_nonneg_of_le
    (fun m ↦ by dsimp [g]; split_ifs <;> [exact hpa.nonneg m; exact le_rfl])
    (fun m ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; exact hpa.nonneg m])
  rw [subsum_def, ← eIdx.tsum_eq]
  exact (hg.sum_add_tsum_nat_add K).symm

private lemma sum_range_two_mul_interleave {x : ℕ → ℝ} (b : ℕ → Bool) (q : ℕ)
    (heven : ∀ i < q, b (2 * i) = false) (hodd : ∀ i < q, b (2 * i + 1) = true) :
    (∑ m ∈ Finset.range (2 * q), if b m then interleaveTailSeq x m else 0) =
      ∑ i ∈ Finset.range q, x i := by
  induction q with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun i hi ↦ heven i (by omega)) (fun i hi ↦ hodd i (by omega)),
      heven r (by omega), hodd r (by omega), Finset.sum_range_succ]
    simp [interleaveTailSeq_odd]

private lemma cardinalFun_interleaveTailSeq_zero_eq_aleph0 {x : ℕ → ℝ} (hx : HasPropertyA x) :
    cardinalFun (interleaveTailSeq x) (interleaveTailSeq x 0) = ℵ₀ := by
  classical
  let y := interleaveTailSeq x
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  have hxs := (hasPropertyA_iff.mp hx).2.1
  let mkIdx (m : ℕ) : {n : ℕ // y n ≠ 0} := ⟨m, hpa.ne_zero m⟩
  let toOpt : {ε : {n : ℕ // y n ≠ 0} → Bool // subsum y ε = y 0} → Option ℕ :=
    fun ⟨ε, _⟩ ↦ if h : ∃ k : ℕ, ε (mkIdx (2 * k)) = true then some (Nat.find h) else none
  have hodd_forced : ∀ (ε : {n : ℕ // y n ≠ 0} → Bool), subsum y ε = y 0 →
      ∀ j : ℕ, (∀ i ≤ j, ε (mkIdx (2 * i)) = false) → ε (mkIdx (2 * j + 1)) = true := by
    intro ε hε j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro heven; by_contra hnot
      have hfalse : ε (mkIdx (2 * j + 1)) = false := by
        cases h : ε (mkIdx (2 * j + 1)) <;> simp_all
      have hprev_odd : ∀ i < j, ε (mkIdx (2 * i + 1)) = true :=
        fun i hi ↦ ih i hi fun r hr ↦ heven r (by omega)
      have hpref : (∑ m ∈ Finset.range (2 * j + 2), if ε (mkIdx m) then y m else 0) =
          ∑ i ∈ Finset.range j, x i := by
        rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, sum_range_two_mul_interleave (fun m ↦ ε (mkIdx m)) j
            (fun i hi ↦ heven i (by omega)) hprev_odd, heven j le_rfl, hfalse]
        simp
      have htail_sum : Summable (fun r : ℕ ↦ y (r + (2 * j + 2))) :=
        (summable_tailSeq (k := 2 * j + 2) hpa.summable).congr fun r ↦ by rw [tailSeq_apply]
      have hs_sub : Summable (fun r : ℕ ↦
          if ε (mkIdx (r + (2 * j + 2))) then y (r + (2 * j + 2)) else 0) :=
        htail_sum.of_nonneg_of_le
          (fun r ↦ by split_ifs <;> [exact hpa.nonneg _; exact le_rfl])
          (fun r ↦ by split_ifs <;> [exact le_rfl; exact hpa.nonneg _])
      have htail_le : (∑' r : ℕ, if ε (mkIdx (r + (2 * j + 2))) then y (r + (2 * j + 2)) else 0) ≤
          tailSum y (2 * j + 1) := by
        rw [tailSum_def]
        refine hs_sub.tsum_le_tsum (fun r ↦ ?_)
          (htail_sum.congr fun r ↦ by congr 1; omega)
        rw [show r + (2 * j + 2) = 2 * j + 1 + r + 1 by omega]
        split_ifs <;> [exact le_rfl; exact hpa.nonneg _]
      have hsplit := subsum_interleaveTailSeq_split hx ε (2 * j + 2)
      change subsum y ε = _ at hsplit; rw [hpref] at hsplit
      have hy0_split : y 0 = (∑ i ∈ Finset.range j, x i) + (x j + ∑' r : ℕ, x (r + (j + 1))) := by
        have h1 := (hxs.sum_add_tsum_nat_add j).symm
        have h2 := (summable_tailSeq (k := j) hxs).tsum_eq_zero_add
        simp only [tailSeq_apply, zero_add] at h2
        have h2' : (∑' r : ℕ, x (r + j)) = x j + ∑' r : ℕ, x (r + (j + 1)) := by
          rw [h2]; congr 1; exact tsum_congr fun r ↦ by congr 1; omega
        change interleaveTailSeq x (2 * 0) = _
        rw [interleaveTailSeq_even]; simp only [zero_add]; linarith
      have hlt_tail : tailSum y (2 * j + 1) < x j := by
        simpa [y, interleaveTailSeq_odd] using tailSum_interleaveTailSeq_odd_lt hx j
      have hnn_rem : 0 ≤ ∑' r : ℕ, x (r + (j + 1)) :=
        tsum_nonneg fun r ↦ ((hasPropertyA_iff.mp hx).1 (r + (j + 1))).le
      linarith
  have huniq_none : ∀ (ε : {n : ℕ // y n ≠ 0} → Bool), subsum y ε = y 0 →
      (¬ ∃ k : ℕ, ε (mkIdx (2 * k)) = true) →
      ∀ m : ℕ, ε (mkIdx m) = decide (m % 2 = 1) := by
    intro ε hε hno m
    have hev : ∀ k : ℕ, ε (mkIdx (2 * k)) = false := fun k ↦ by
      cases h : ε (mkIdx (2 * k)) <;> [rfl; exact False.elim (hno ⟨k, h⟩)]
    by_cases hm : m % 2 = 0
    · rw [show m = 2 * (m / 2) by omega, hev]; simp
    · rw [show m = 2 * (m / 2) + 1 by omega, hodd_forced ε hε (m / 2) fun i _ ↦ hev i]
      have h1 : (2 * (m / 2) + 1) % 2 = 1 := by omega
      simp [h1]
  have huniq_some : ∀ (ε : {n : ℕ // y n ≠ 0} → Bool) (_ : subsum y ε = y 0)
      (hex : ∃ k : ℕ, ε (mkIdx (2 * k)) = true),
      let k₀ := Nat.find hex
      ∀ m : ℕ, ε (mkIdx m) = decide (m = 2 * k₀ ∨ (m < 2 * k₀ ∧ m % 2 = 1)) := by
    intro ε hε hex k₀
    have hk₀_true : ε (mkIdx (2 * k₀)) = true := Nat.find_spec hex
    have hk₀_min : ∀ i < k₀, ε (mkIdx (2 * i)) = false := fun i hi ↦ by
      cases h : ε (mkIdx (2 * i)) <;> [rfl; exact False.elim (Nat.find_min hex hi h)]
    have hk₀_odd : ∀ i < k₀, ε (mkIdx (2 * i + 1)) = true :=
      fun i hi ↦ hodd_forced ε hε i fun r hr ↦ hk₀_min r (by omega)
    have hpref_k₀ : (∑ m ∈ Finset.range (2 * k₀ + 1), if ε (mkIdx m) then y m else 0) = y 0 := by
      rw [Finset.sum_range_succ, sum_range_two_mul_interleave (fun m ↦ ε (mkIdx m)) k₀
        hk₀_min hk₀_odd, hk₀_true]
      simp only [↓reduceIte, y]
      rw [interleaveTailSeq_even, show interleaveTailSeq x 0 = ∑' n, x n by
        simpa using interleaveTailSeq_even x 0]
      have h1 := hxs.sum_add_tsum_nat_add k₀
      have h2 : (∑' r : ℕ, x (k₀ + r)) = ∑' r : ℕ, x (r + k₀) :=
        tsum_congr fun r ↦ by congr 1; omega
      linarith
    have hafter_false : ∀ r : ℕ, ε (mkIdx (r + (2 * k₀ + 1))) = false := by
      intro r; by_contra hr
      have hr_true : ε (mkIdx (r + (2 * k₀ + 1))) = true := by
        cases h : ε (mkIdx (r + (2 * k₀ + 1))) <;> simp_all
      have hsplit := subsum_interleaveTailSeq_split hx ε (2 * k₀ + 1)
      change subsum y ε = _ at hsplit; rw [hpref_k₀] at hsplit
      have htail_s : Summable (fun j : ℕ ↦ y (j + (2 * k₀ + 1))) :=
        (summable_tailSeq (k := 2 * k₀ + 1) hpa.summable).congr fun j ↦ by rw [tailSeq_apply]
      have hs_sub : Summable (fun j : ℕ ↦
          if ε (mkIdx (j + (2 * k₀ + 1))) then y (j + (2 * k₀ + 1)) else 0) :=
        htail_s.of_nonneg_of_le
          (fun j ↦ by split_ifs <;> [exact hpa.nonneg _; exact le_rfl])
          (fun j ↦ by split_ifs <;> [exact le_rfl; exact hpa.nonneg _])
      have hle := hs_sub.le_tsum r fun j _ ↦ by split_ifs <;> [exact hpa.nonneg _; exact le_rfl]
      simp only [hr_true, ↓reduceIte] at hle
      linarith [hpa.pos (r + (2 * k₀ + 1))]
    intro m
    rcases lt_trichotomy m (2 * k₀) with hlt | rfl | hgt
    · by_cases hm : m % 2 = 0
      · rw [show m = 2 * (m / 2) by omega, hk₀_min (m / 2) (by omega)]
        have h1 : ¬ 2 * (m / 2) = 2 * k₀ := by omega
        simp [h1]
      · rw [show m = 2 * (m / 2) + 1 by omega, hk₀_odd (m / 2) (by omega)]
        have h2 : (2 * (m / 2) + 1) % 2 = 1 := by omega
        have h3 : 2 * (m / 2) + 1 < 2 * k₀ := by omega
        simp [h2, h3]
    · simp [hk₀_true]
    · rw [show m = (m - (2 * k₀ + 1)) + (2 * k₀ + 1) by omega, hafter_false]
      have h1 : ¬ (m - (2 * k₀ + 1) + (2 * k₀ + 1)) = 2 * k₀ := by omega
      have h2 : ¬ (m - (2 * k₀ + 1) + (2 * k₀ + 1)) < 2 * k₀ := by omega
      simp [h1, h2]
  have hinj : Function.Injective toOpt := by
    rintro ⟨ε₁, hε₁⟩ ⟨ε₂, hε₂⟩ heq
    dsimp [toOpt] at heq
    refine Subtype.ext (funext fun ⟨m, hm⟩ ↦ ?_)
    change ε₁ (mkIdx m) = ε₂ (mkIdx m)
    by_cases h1 : ∃ k : ℕ, ε₁ (mkIdx (2 * k)) = true <;>
      by_cases h2 : ∃ k : ℕ, ε₂ (mkIdx (2 * k)) = true
    · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at heq
      rw [huniq_some ε₁ hε₁ h1 m, huniq_some ε₂ hε₂ h2 m, heq]
    · simp [h1, h2] at heq
    · simp [h1, h2] at heq
    · rw [huniq_none ε₁ hε₁ h1 m, huniq_none ε₂ hε₂ h2 m]
  have hle : cardinalFun y (y 0) ≤ ℵ₀ := by
    rw [cardinalFun_def]; exact (Cardinal.mk_le_of_injective hinj).trans_eq (by simp)
  exact le_antisymm hle (aleph0_le_cardinalFun_interleaveTailSeq_zero hx)

private def modFourEquiv : ℕ × Fin 4 ≃ ℕ where
  toFun p := 4 * p.1 + p.2.1
  invFun m := (m / 4, ⟨m % 4, Nat.mod_lt m (by norm_num)⟩)
  left_inv p := by rcases p with ⟨k, ⟨r, hr⟩⟩; ext <;> dsimp <;> omega
  right_inv m := by dsimp; omega

private lemma exists_continuum_interleaveTailSeq {x : ℕ → ℝ} (hx : HasPropertyA x) :
    ∃ t ∈ achievementSet (interleaveTailSeq x), cardinalFun (interleaveTailSeq x) t = 𝔠 := by
  let y := interleaveTailSeq x
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  have hxs := (hasPropertyA_iff.mp hx).2.1
  let tc : ℝ := ∑' k : ℕ, y (4 * k)
  let mkSel (α : ℕ → Bool) : {m : ℕ // y m ≠ 0} → Bool :=
    fun ⟨m, _⟩ ↦
      if m % 4 = 0 then α (m / 4)
      else if m % 4 = 1 then !(α (m / 4))
      else if m % 4 = 2 then !(α (m / 4))
      else false
  have hsub : ∀ α : ℕ → Bool, subsum y (mkSel α) = tc := by
    intro α
    let eIdx : ℕ ≃ {m : ℕ // y m ≠ 0} :=
      ⟨fun m ↦ ⟨m, hpa.ne_zero m⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    let g : ℕ → ℝ := fun m ↦ if mkSel α (eIdx m) then y m else 0
    have hg : Summable g := hpa.summable.of_nonneg_of_le
      (fun m ↦ by dsimp [g]; split_ifs <;> [exact hpa.nonneg m; exact le_rfl])
      (fun m ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; exact hpa.nonneg m])
    have hg_prod : Summable (fun c : ℕ × Fin 4 ↦ g (modFourEquiv c)) :=
      modFourEquiv.summable_iff.mpr hg
    rw [subsum_def, ← eIdx.tsum_eq]
    change ∑' m : ℕ, g m = tc
    rw [← modFourEquiv.tsum_eq g, hg_prod.tsum_prod]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_four]
    have h0 : g (modFourEquiv (k, 0)) = if α k then y (4 * k) else 0 := by
      simp [g, modFourEquiv, mkSel, eIdx]
    have h1 : g (modFourEquiv (k, 1)) = if !(α k) then y (4 * k + 1) else 0 := by
      simp [g, modFourEquiv, mkSel, eIdx, show (4 * k + 1) % 4 = 1 by omega,
        show (4 * k + 1) / 4 = k by omega]
    have h2 : g (modFourEquiv (k, 2)) = if !(α k) then y (4 * k + 2) else 0 := by
      simp [g, modFourEquiv, mkSel, eIdx, show (4 * k + 2) % 4 = 2 by omega,
        show (4 * k + 2) / 4 = k by omega]
    have h3 : g (modFourEquiv (k, 3)) = 0 := by
      simp [g, modFourEquiv, mkSel, eIdx]
    rw [h0, h1, h2, h3]
    have htele : y (4 * k) = y (4 * k + 1) + y (4 * k + 2) := by
      simpa [y, show 2 * (2 * k) = 4 * k by omega] using interleaveTailSeq_even_eq_add hxs (2 * k)
    cases α k <;> simp [htele]
  have htc_mem : tc ∈ achievementSet y :=
    mem_achievementSet_iff.mpr ⟨mkSel (fun _ ↦ true), hsub (fun _ ↦ true)⟩
  let f : (ℕ → Bool) → {ε : {m : ℕ // y m ≠ 0} → Bool // subsum y ε = tc} :=
    fun α ↦ ⟨mkSel α, hsub α⟩
  have hinj : Function.Injective f := by
    intro α₁ α₂ hEq; ext k
    simpa [f, mkSel, show (4 * k) % 4 = 0 by omega, show (4 * k) / 4 = k by omega] using
      congrFun (congrArg Subtype.val hEq) ⟨4 * k, hpa.ne_zero (4 * k)⟩
  have hle : 𝔠 ≤ cardinalFun y tc := by
    have hmk : #(ℕ → Bool) = 𝔠 := by simp
    rw [← hmk, cardinalFun_def]; exact Cardinal.mk_le_of_injective hinj
  refine ⟨tc, htc_mem, ?_⟩
  rcases cardinalFun_mem_range_values hpa.summable htc_mem with ⟨n, _, hn⟩ | hinf | hc
  · exact absurd hle (hn ▸ not_le_of_gt
      (Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
  · exact absurd hle (hinf ▸ not_le_of_gt Cardinal.aleph0_lt_continuum)
  · exact hc

/-- For any sequence `x` satisfying `HasPropertyA`, the cardinal range of `interleaveTailSeq x` is
the largest possible set `ℕ₊ ∪ {ℵ₀, 𝔠}`. -/
theorem cardinalRange_interleaveTailSeq {x : ℕ → ℝ} (hx : HasPropertyA x) :
    cardinalRange (interleaveTailSeq x) =
      {c : Cardinal | (∃ n : ℕ, 1 ≤ n ∧ c = n) ∨ c = ℵ₀ ∨ c = 𝔠} := by
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  ext c
  simp only [mem_cardinalRange_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact cardinalFun_mem_range_values hpa.summable ht
  · rintro (⟨n, hn1, rfl⟩ | rfl | rfl)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      have hcf := cardinalFun_interleaveTailSeq_zero_add_odd k hx
      have hmem : interleaveTailSeq x 0 + interleaveTailSeq x (2 * k + 1) ∈
          achievementSet (interleaveTailSeq x) := by
        rw [← cardinalFun_ne_zero_iff, hcf]; exact_mod_cast (by omega : k + 1 ≠ 0)
      exact ⟨_, hmem, by simpa using hcf⟩
    · have hcf := cardinalFun_interleaveTailSeq_zero_eq_aleph0 hx
      have hmem : interleaveTailSeq x 0 ∈ achievementSet (interleaveTailSeq x) := by
        rw [← cardinalFun_ne_zero_iff, hcf]; exact Cardinal.aleph0_ne_zero
      exact ⟨_, hmem, hcf⟩
    · exact exists_continuum_interleaveTailSeq hx

/-- For any sequence `x` satisfying `HasPropertyA`, the cardinality invariant set of
`interleaveTailSeq x` is the entire open half-line `(0, ∞)`. -/
theorem cis_interleaveTailSeq {x : ℕ → ℝ} (hx : HasPropertyA x) :
    cis (interleaveTailSeq x) = Set.Ioi 0 := by
  let y := interleaveTailSeq x
  have hpa := isPositiveAntitone_interleaveTailSeq hx
  ext y₀
  simp only [mem_cis_iff, Set.mem_Ioi]
  refine ⟨fun h ↦ h.1, fun hy₀ ↦ ⟨hy₀, ?_⟩⟩
  have htend := tailSum_tendsto_zero hpa.summable
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend y₀ hy₀
  let k : ℕ := N + 1
  have htail_lt_y₀ : tailSum y (2 * k - 1) < y₀ := by
    have hd := hN (2 * k - 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tailSum_nonneg hpa.nonneg _)] at hd
  let z := interleaveTailSeq (tailSeq k x)
  have hpaz := isPositiveAntitone_interleaveTailSeq (hx.tailSeq k)
  have hz_eq : z = tailSeq (2 * k) y := (tailSeq_two_mul_interleaveTailSeq x k).symm
  have hSz : ∑' n, z n = tailSum y (2 * k - 1) := by
    rw [hz_eq, tailSum_eq_tsum_tailSeq, show 2 * k - 1 + 1 = 2 * k by omega]
  let v : Fin (2 * k + 1) → ℝ := fun i ↦ if i.1 = 0 then y₀ else y (i.1 - 1)
  have hv_gt : ∀ i : Fin (2 * k + 1), ∑' n, z n < v i := by
    intro i; rw [hSz]
    by_cases hi : i.1 = 0
    · dsimp [v]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]; exact htail_lt_y₀
    · dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have hle : y (2 * k - 1) ≤ y (i.1 - 1) := hpa.antitone (by omega)
      have hlt : tailSum y (2 * k - 1) < y (2 * k - 1) := by
        simpa [y, k, show 2 * (N + 1) - 1 = 2 * N + 1 by omega] using
          tailSum_interleaveTailSeq_odd_lt hx N
      linarith
  have hv_pos : ∀ i : Fin (2 * k + 1), 0 < v i := fun i ↦
    lt_of_le_of_lt (tsum_nonneg hpaz.nonneg) (hv_gt i)
  have hv_ne : ∀ i : Fin (2 * k + 1), v i ≠ 0 := fun i ↦ (hv_pos i).ne'
  have hcons_eq : consSeq y₀ y = prependFin v z := by
    ext m; cases m with
    | zero => rw [consSeq_zero, prependFin_lt v z (by omega)]; simp [v]
    | succ r =>
      rw [consSeq_succ]
      by_cases hr : r + 1 < 2 * k + 1
      · rw [prependFin_lt v z hr]; simp [v]
      · rw [prependFin_ge v z (by omega), hz_eq, tailSeq_apply]
        congr 1; omega
  have hcf_eq : ∀ t ∈ achievementSet z, cardinalFun (consSeq y₀ y) t = cardinalFun z t := by
    intro t ht
    have ht_le : t ≤ ∑' n, z n := (achievementSet_subset_Icc hpaz.nonneg hpaz.summable ht).2
    rw [hcons_eq, cardinalFun_prependFin hv_ne hpaz.summable t,
      Finset.sum_eq_single (fun _ ↦ false)]
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, sub_zero]; rfl
    · intro ε _ hε
      have hex : ∃ i, ε i = true := by
        by_contra hall; apply hε; ext i
        cases h : ε i <;> [rfl; exact False.elim (hall ⟨i, h⟩)]
      obtain ⟨i₀, hi₀⟩ := hex
      have hge_vi : v i₀ ≤ ∑ i : Fin (2 * k + 1), if ε i then v i else 0 := by
        have hle := Finset.single_le_sum
          (f := fun i : Fin (2 * k + 1) ↦ if ε i then v i else 0)
          (fun i _ ↦ by split_ifs <;> [exact (hv_pos i).le; exact le_rfl]) (Finset.mem_univ i₀)
        simpa [hi₀] using hle
      exact cardinalFun_eq_zero_of_notMem fun hm ↦
        by linarith [(achievementSet_subset_Icc hpaz.nonneg hpaz.summable hm).1, hv_gt i₀]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hsub1 : cardinalRange z ⊆ cardinalRange (consSeq y₀ y) := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hmem : t ∈ achievementSet (consSeq y₀ y) := by
      rw [← cardinalFun_ne_zero_iff, hcf_eq t ht, cardinalFun_ne_zero_iff]; exact ht
    exact mem_cardinalRange_iff.mpr ⟨t, hmem, hcf_eq t ht⟩
  have hsub2 : cardinalRange (consSeq y₀ y) ⊆
      {c : Cardinal | (∃ n : ℕ, 1 ≤ n ∧ c = n) ∨ c = ℵ₀ ∨ c = 𝔠} := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    exact cardinalFun_mem_range_values (summable_consSeq_iff.mpr hpa.summable) ht
  rw [cardinalRange_interleaveTailSeq (hx.tailSeq k)] at hsub1
  rw [le_antisymm hsub2 hsub1, cardinalRange_interleaveTailSeq hx]

/-- There exists a sequence satisfying the standing convention whose cardinality invariant set is
`(0, ∞)`. -/
theorem exists_cis_eq_Ioi :
    ∃ y : ℕ → ℝ, IsPositiveAntitone y ∧ cis y = Set.Ioi 0 :=
  ⟨interleaveTailSeq propABaseSeq, isPositiveAntitone_interleaveTailSeq hasPropertyA_propABaseSeq,
    cis_interleaveTailSeq hasPropertyA_propABaseSeq⟩

/-! ### Boundedness consequences of `Cis(x)` -/

/-- If `x` is a positive summable sequence with `cis x = (0, ∞)`, then every positive natural
number belongs to `cardinalRange x`. -/
theorem nat_pos_subset_of_cis_eq_Ioi {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n) (hxs : Summable x)
    (hcis : cis x = Set.Ioi 0) {k : ℕ} (hk : 1 ≤ k) :
    (k : Cardinal) ∈ cardinalRange x := by
  have hx0 : ∀ n, 0 ≤ x n := fun n ↦ (hx_pos n).le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using one_mem_cardinalRange hx0 hxs
  | succ m ih =>
    rcases m with _ | r
    · have hS : 0 < ∑' n, x n := by
        rw [tsum_eq_x_add_tailSum hxs]; linarith [hx_pos 0, tailSum_nonneg hx0 0]
      have hScis : (∑' n, x n) ∈ cis x := by rw [hcis]; exact hS
      simpa using (two_mem_cardinalRange_iff_tsum_mem_cis hx0 hxs).mpr hScis
    · have hm_mem : ((r + 2 : ℕ) : Cardinal) ∈ cardinalRange x := ih (by omega)
      obtain ⟨y, hy_ach, hy_cf⟩ := mem_cardinalRange_iff.mp hm_mem
      have hy_ne : y ≠ 0 := by
        rintro rfl; rw [cardinalFun_zero_eq_one hx0 hxs] at hy_cf
        have : r + 2 = 1 := by exact_mod_cast hy_cf.symm
        omega
      have hy_pos : 0 < y :=
        lt_of_le_of_ne (achievementSet_subset_Icc hx0 hxs hy_ach).1 hy_ne.symm
      have hy_cis : y ∈ cis x := by rw [hcis]; exact hy_pos
      have hrng := (mem_cis_iff.mp hy_cis).2
      have hcf : cardinalFun (consSeq y x) y = ((r + 3 : ℕ) : Cardinal) := by
        rw [cardinalFun_consSeq hy_pos.ne' hxs, sub_self, hy_cf, cardinalFun_zero_eq_one hx0 hxs]
        push_cast; ring
      have hy_cons_ach : y ∈ achievementSet (consSeq y x) := by
        rw [← cardinalFun_ne_zero_iff, hcf]; exact_mod_cast (by omega : r + 3 ≠ 0)
      rw [← hrng]
      exact mem_cardinalRange_iff.mpr ⟨y, hy_cons_ach, hcf⟩

/-- For any positive summable sequence `x` with bounded cardinal range, `cis x` is a strict subset
of `(0, ∞)`. -/
theorem cis_ssubset_Ioi_of_isBoundedRange {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n) (hxs : Summable x)
    (hb : IsBoundedRange (cardinalRange x)) :
    cis x ⊂ Set.Ioi 0 := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ hy ↦ (mem_cis_iff.mp hy).1, fun hcis ↦ ?_⟩
  obtain ⟨N, hN⟩ := isBoundedRange_iff.mp hb
  have hle : ((N + 1 : ℕ) : Cardinal) ≤ (N : Cardinal) :=
    hN _ (nat_pos_subset_of_cis_eq_Ioi hx_pos hxs hcis (k := N + 1) (by omega))
  have hnat : N + 1 ≤ N := Nat.cast_le.mp hle
  omega

/-- Every bounded `cardinalRange x` of a nonnegative summable sequence attains its supremum
`sSup (cardinalRange x)` as a finite natural cardinal. -/
theorem sSup_mem_cardinalRange_of_isBoundedRange {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) (hb : IsBoundedRange (cardinalRange x)) :
    sSup (cardinalRange x) ∈ cardinalRange x ∧
      (∀ c ∈ cardinalRange x, c ≤ sSup (cardinalRange x)) ∧
      sSup (cardinalRange x) < ℵ₀ := by
  classical
  obtain ⟨N, hN⟩ := isBoundedRange_iff.mp hb
  have hbdd : BddAbove (cardinalRange x) := ⟨N, hN⟩
  let S_nat : Finset ℕ := (Finset.range (N + 1)).filter fun n ↦ (n : Cardinal) ∈ cardinalRange x
  have h1_mem : 1 ∈ S_nat := by
    rw [Finset.mem_filter, Finset.mem_range]
    have h1 := one_mem_cardinalRange hx0 hxs
    have h1N : ((1 : ℕ) : Cardinal.{0}) ≤ (N : Cardinal.{0}) := by simpa using hN 1 h1
    have h1N' : 1 ≤ N := Nat.cast_le.mp h1N
    exact ⟨by omega, by simpa using h1⟩
  let m : ℕ := S_nat.max' ⟨1, h1_mem⟩
  have hm_in : (m : Cardinal) ∈ cardinalRange x :=
    (Finset.mem_filter.mp (Finset.max'_mem S_nat ⟨1, h1_mem⟩)).2
  have hm_ub : ∀ c ∈ cardinalRange x, c ≤ (m : Cardinal) := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hcN : cardinalFun x t ≤ (N : Cardinal) := hN _ hc
    rcases cardinalFun_mem_range_values hxs ht with ⟨n, _, hn⟩ | hinf | hcont
    · rw [hn] at hcN ⊢
      have hnN : n ≤ N := Nat.cast_le.mp hcN
      have hn_mem : n ∈ S_nat :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn ▸ hc⟩
      exact Nat.cast_le.mpr (Finset.le_max' S_nat n hn_mem)
    · exact absurd hcN (hinf ▸ not_le_of_gt Cardinal.natCast_lt_aleph0)
    · exact absurd hcN (hcont ▸ not_le_of_gt
        (Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
  have hsup_eq : sSup (cardinalRange x) = (m : Cardinal) :=
    le_antisymm (csSup_le ⟨1, one_mem_cardinalRange hx0 hxs⟩ hm_ub) (le_csSup hbdd hm_in)
  exact ⟨hsup_eq ▸ hm_in, fun c hc ↦ hsup_eq ▸ hm_ub c hc, hsup_eq ▸ Cardinal.natCast_lt_aleph0⟩

/-- If `M_max < ℵ₀` is a finite upper bound on `cardinalRange x`, then `cardinalFun x t < M_max`
for every `t ∈ cis x ∩ achievementSet x`. -/
theorem cardinalFun_lt_max_of_mem_cis {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x)
    {M_max : Cardinal} (hmax : ∀ c ∈ cardinalRange x, c ≤ M_max) (hfin : M_max < ℵ₀)
    {t : ℝ} (ht : t ∈ cis x ∩ achievementSet x) :
    cardinalFun x t < M_max := by
  obtain ⟨ht_cis, ht_ach⟩ := ht
  obtain ⟨ht_pos, hrng⟩ := mem_cis_iff.mp ht_cis
  have hle : cardinalFun x t ≤ M_max := hmax _ (mem_cardinalRange_iff.mpr ⟨t, ht_ach, rfl⟩)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hfin
  have hcf : cardinalFun (consSeq t x) t = ((n + 1 : ℕ) : Cardinal) := by
    rw [cardinalFun_consSeq ht_pos.ne' hxs, sub_self, heq, cardinalFun_zero_eq_one hx0 hxs]
    push_cast; ring
  have ht_cons_ach : t ∈ achievementSet (consSeq t x) := by
    rw [← cardinalFun_ne_zero_iff, hcf]; exact_mod_cast (by omega : n + 1 ≠ 0)
  have hmem_succ : ((n + 1 : ℕ) : Cardinal) ∈ cardinalRange x := by
    rw [← hrng]; exact mem_cardinalRange_iff.mpr ⟨t, ht_cons_ach, hcf⟩
  have hnat : n + 1 ≤ n := Nat.cast_le.mp (hmax _ hmem_succ)
  omega

/-- If `cardinalRange x` is bounded, then `cardinalFun x t < sSup (cardinalRange x)` for every
`t ∈ cis x ∩ achievementSet x`. -/
theorem cardinalFun_lt_sSup_of_mem_cis_of_isBoundedRange {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) (hb : IsBoundedRange (cardinalRange x))
    {t : ℝ} (ht : t ∈ cis x ∩ achievementSet x) :
    cardinalFun x t < sSup (cardinalRange x) := by
  obtain ⟨_, hmax, hfin⟩ := sSup_mem_cardinalRange_of_isBoundedRange hx0 hxs hb
  exact cardinalFun_lt_max_of_mem_cis hx0 hxs hmax hfin ht

/-- Existential form: when `cardinalRange x` is bounded and `t ∈ cis x ∩ achievementSet x`, there
exists `m ∈ cardinalRange x` with `cardinalFun x t < m`. -/
theorem cardinalFun_lt_of_mem_cis_of_isBoundedRange {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) (hb : IsBoundedRange (cardinalRange x))
    {t : ℝ} (ht : t ∈ cis x ∩ achievementSet x) :
    ∃ m ∈ cardinalRange x, cardinalFun x t < m := by
  obtain ⟨hmem, hmax, hfin⟩ := sSup_mem_cardinalRange_of_isBoundedRange hx0 hxs hb
  exact ⟨sSup (cardinalRange x), hmem, cardinalFun_lt_max_of_mem_cis hx0 hxs hmax hfin ht⟩

/-- For any summable sequence `x`, `cardinalRange x` is unbounded if and only if it contains
infinitely many natural numbers, or `ℵ₀`, or `𝔠`. -/
theorem not_isBoundedRange_cardinalRange_iff {x : ℕ → ℝ} (hxs : Summable x) :
    ¬ IsBoundedRange (cardinalRange x) ↔
      {n : ℕ | (n : Cardinal) ∈ cardinalRange x}.Infinite ∨
        ℵ₀ ∈ cardinalRange x ∨ 𝔠 ∈ cardinalRange x := by
  constructor
  · intro hnb
    by_contra h
    push Not at h
    rcases h with ⟨hfin, hninf, hncont⟩
    refine hnb (isBoundedRange_iff.mpr ⟨hfin.toFinset.sup id, fun c hc ↦ ?_⟩)
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    rcases cardinalFun_mem_range_values hxs ht with ⟨n, _, hn⟩ | hinf | hcont
    · have hnc : (n : Cardinal) ∈ cardinalRange x := hn ▸ hc
      rw [hn]
      exact Nat.cast_le.mpr (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hnc))
    · exact False.elim (hninf (hinf ▸ hc))
    · exact False.elim (hncont (hcont ▸ hc))
  · rintro (hinf | haleph | hcont) hb
    · obtain ⟨N, hN⟩ := isBoundedRange_iff.mp hb
      refine hinf ((Finset.range (N + 1)).finite_toSet.subset fun n hn ↦ ?_)
      have hnN : n ≤ N := Nat.cast_le.mp (hN _ hn)
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    · obtain ⟨N, hN⟩ := isBoundedRange_iff.mp hb
      exact (hN ℵ₀ haleph).not_gt Cardinal.natCast_lt_aleph0
    · obtain ⟨N, hN⟩ := isBoundedRange_iff.mp hb
      exact (hN 𝔠 hcont).not_gt
        (Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum)

end Papers.arxiv_2508_13016
