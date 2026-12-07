module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Aliabad, A. Taherifar, "An extension
   of $F$-spaces and its applications", arXiv:2509.07830, https://arxiv.org/abs/2509.07830.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07830.Defs
public import Mathlib.RingTheory.Bezout

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Topological Background: Complete Separation, $F$-Spaces, and Quasi-$F$-Spaces

This module proves the foundational topological characterizations from Section 2.1 of
A. R. Aliabad and A. Taherifar, *An extension of $F$-spaces and its applications*
(`arXiv:2509.07830`):

- Urysohn-type bounded continuous extension from subsets whose sublevel/superlevel pairs are
  completely separated (`exists_continuousMap_extends_unitInterval_of_level_sep`),
- **Lemma 2.1**: a space $X$ is an $F$-space if and only if any two disjoint
  cozero-sets in $X$ are completely separated (`isFSpace_iff_disjoint_cozero_completelySeparated`),
- **Lemma 2.2**: a space $X$ is a quasi-$F$-space if and only if any two disjoint
  $Z^\circ$-sets in $X$ have disjoint closures
  (`isQuasiFSpace_iff_disjoint_zZeroSet_disjoint_closure`).

## Main declarations

- `AreCompletelySeparated`, `exists_continuousMap_extends_unitInterval_of_level_sep`
- `isFSpace_iff_disjoint_cozero_completelySeparated`
- `isQuasiFSpace_iff_disjoint_zZeroSet_disjoint_closure`

## Source correspondence

- `AN_EXTENSION_OF_F-SP.new.tex`: Lemma 2.1 and Lemma 2.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_07830

open Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Complete Separation, $F$-Spaces (Lemma 2.1), and Quasi-$F$-Spaces (Lemma 2.2) -/

section TopologicalBackground

variable {X : Type*} [TopologicalSpace X]

/-- Two subsets $A, B \subseteq X$ are *completely separated* in $X$ if there exists a continuous
function $u \in C(X, \mathbb{R})$ with $0 \le u \le 1$, $u = 0$ on $A$, and $u = 1$ on $B$. -/
def AreCompletelySeparated (A B : Set X) : Prop :=
  ∃ u : C(X, ℝ), (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ x ∈ A, u x = 0) ∧ (∀ x ∈ B, u x = 1)

theorem areCompletelySeparated_iff {A B : Set X} :
    AreCompletelySeparated A B ↔
      ∃ u : C(X, ℝ), (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ x ∈ A, u x = 0) ∧ (∀ x ∈ B, u x = 1) := by
  exact Iff.rfl

lemma areCompletelySeparated_symm {A B : Set X} (h : AreCompletelySeparated A B) :
    AreCompletelySeparated B A := by
  rcases h with ⟨u, hu01, huA, huB⟩
  refine ⟨1 - u, fun x ↦ ⟨by simp [(hu01 x).2], by simp [(hu01 x).1]⟩,
    fun x hx ↦ by simp [huB x hx], fun x hx ↦ by simp [huA x hx]⟩

private noncomputable def tentHat (M q : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - (M : ℝ) * |t - (q : ℝ) / (M : ℝ)|)

private lemma tentHat_nonneg (M q : ℕ) (t : ℝ) : 0 ≤ tentHat M q t :=
  le_max_left 0 _

private lemma continuous_tentHat (M q : ℕ) : Continuous (tentHat M q) :=
  continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))

private lemma tentHat_eq_zero_of_one_div_le {M q : ℕ} (hM : 0 < M) {t : ℝ}
    (ht : 1 / (M : ℝ) ≤ |t - (q : ℝ) / (M : ℝ)|) : tentHat M q t = 0 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [tentHat, max_eq_left_iff, sub_nonpos]
  calc (1 : ℝ) = (M : ℝ) * (1 / (M : ℝ)) := (mul_one_div_cancel hMr.ne').symm
    _ ≤ (M : ℝ) * |t - (q : ℝ) / (M : ℝ)| := mul_le_mul_of_nonneg_left ht hMr.le

private lemma sum_tentHat_eq_one {M : ℕ} (hM : 0 < M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ q ∈ Finset.range (M + 1), tentHat M q t = 1 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMt0 : 0 ≤ (M : ℝ) * t := mul_nonneg hMr.le ht0
  have hMtM : (M : ℝ) * t ≤ (M : ℝ) := by nlinarith
  set k : ℕ := min ⌊(M : ℝ) * t⌋₊ (M - 1)
  have hk_lt : k < M := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM zero_lt_one)
  have hk_le_floor : (k : ℝ) ≤ (M : ℝ) * t := by
    have : k ≤ ⌊(M : ℝ) * t⌋₊ := Nat.min_le_left _ _
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hMt0)
  have hMt_le_k1 : (M : ℝ) * t ≤ (k : ℝ) + 1 := by
    by_cases hcase : ⌊(M : ℝ) * t⌋₊ ≤ M - 1
    · have hk_eq : k = ⌊(M : ℝ) * t⌋₊ := Nat.min_eq_left hcase
      rw [hk_eq]
      exact (Nat.lt_floor_add_one ((M : ℝ) * t)).le
    · push Not at hcase
      have hk_eq : k = M - 1 := Nat.min_eq_right hcase.le
      rw [hk_eq, Nat.cast_sub (Nat.one_le_of_lt hM), Nat.cast_one]
      linarith
  have htk0 : (k : ℝ) / (M : ℝ) ≤ t := (div_le_iff₀ hMr).mpr (by linarith)
  have htk1 : t ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMr, Nat.cast_add, Nat.cast_one]
    linarith
  have hzero : ∀ q ∈ Finset.range (M + 1), q ≠ k → q ≠ k + 1 → tentHat M q t = 0 := by
    intro q _ hqk hqk1
    refine tentHat_eq_zero_of_one_div_le hM ?_
    rcases lt_or_gt_of_ne hqk with hlt | hgt
    · have hq1 : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hMr).mpr (by linarith)))]
      rw [one_div, le_sub_iff_add_le]
      have h2 : (M : ℝ) * ((M : ℝ)⁻¹ + (q : ℝ) / (M : ℝ)) ≤ (M : ℝ) * t := by
        rw [mul_add, mul_inv_cancel₀ hMr.ne', mul_div_cancel₀ _ hMr.ne']
        linarith
      exact le_of_mul_le_mul_left h2 hMr
    · have hq2 : (k : ℝ) + 2 ≤ (q : ℝ) := by
        have : k + 2 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt hgt) hqk1.symm)
        exact_mod_cast this
      have hkq : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (q : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ q)) hMr.le
      rw [abs_of_nonpos (sub_nonpos.mpr (htk1.trans hkq)), neg_sub]
      rw [one_div, le_sub_iff_add_le]
      have h2 : (M : ℝ) * ((M : ℝ)⁻¹ + t) ≤ (M : ℝ) * ((q : ℝ) / (M : ℝ)) := by
        rw [mul_add, mul_inv_cancel₀ hMr.ne', mul_div_cancel₀ _ hMr.ne']
        linarith
      exact le_of_mul_le_mul_left h2 hMr
  rw [Finset.sum_eq_add k (k + 1) (Nat.ne_of_lt (Nat.lt_succ_self k))
    (fun q hq hne ↦ hzero q hq hne.1 hne.2)
    (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega))))
    (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega))))]
  have h1 : tentHat M k t = 1 - (M : ℝ) * (t - (k : ℝ) / (M : ℝ)) := by
    rw [tentHat, abs_of_nonneg (sub_nonneg.mpr htk0), max_eq_right]
    rw [sub_nonneg, mul_sub, mul_div_cancel₀ _ hMr.ne']
    linarith
  have h2 : tentHat M (k + 1) t = 1 - (M : ℝ) * (((k + 1 : ℕ) : ℝ) / (M : ℝ) - t) := by
    rw [tentHat, abs_of_nonpos (sub_nonpos.mpr htk1), neg_sub, max_eq_right]
    rw [sub_nonneg, mul_sub, mul_div_cancel₀ _ hMr.ne', Nat.cast_add, Nat.cast_one]
    linarith
  rw [h1, h2, mul_sub, mul_div_cancel₀ _ hMr.ne', mul_sub, mul_div_cancel₀ _ hMr.ne',
    Nat.cast_add, Nat.cast_one]
  ring

private lemma level_sep_sub_continuousMap {D : Set X} (g : D → ℝ)
    (hsep : ∀ ⦃r s : ℝ⦄, r < s →
      AreCompletelySeparated (Subtype.val '' {y : D | g y ≤ r})
        (Subtype.val '' {y : D | s ≤ g y}))
    (h : C(X, ℝ)) (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) {α β : ℝ} (hαβ : α < β) :
    AreCompletelySeparated (Subtype.val '' {y : D | g y - h y.1 ≤ α})
      (Subtype.val '' {y : D | β ≤ g y - h y.1}) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (β - α))
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (div_pos zero_lt_two (sub_pos.mpr hαβ)) hM
    exact Nat.cast_pos.mp this
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have h2M : 2 / (M : ℝ) < β - α := by
    have h1 : 2 < (M : ℝ) * (β - α) := (div_lt_iff₀ (sub_pos.mpr hαβ)).mp hM
    rw [mul_comm] at h1
    exact (div_lt_iff₀ hMr).mpr h1
  have hq : ∀ q : ℕ, ∃ w : C(X, ℝ), (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ y : D, g y ≤ α + ((q : ℝ) + 1) / (M : ℝ) → w y.1 = 0) ∧
      (∀ y : D, β + ((q : ℝ) - 1) / (M : ℝ) ≤ g y → w y.1 = 1) := by
    intro q
    have hlt : α + ((q : ℝ) + 1) / (M : ℝ) < β + ((q : ℝ) - 1) / (M : ℝ) := by
      have : ((q : ℝ) + 1) / (M : ℝ) - ((q : ℝ) - 1) / (M : ℝ) = 2 / (M : ℝ) := by ring
      linarith
    obtain ⟨w, hw01, hwA, hwB⟩ := hsep hlt
    exact ⟨w, hw01, fun y hy ↦ hwA y.1 ⟨y, hy, rfl⟩, fun y hy ↦ hwB y.1 ⟨y, hy, rfl⟩⟩
  choose w hw01 hwA hwB using hq
  have hcont_sum : Continuous (fun x ↦ ∑ q ∈ Finset.range (M + 1), tentHat M q (h x) * w q x) := by
    classical
    refine Finset.induction_on (Finset.range (M + 1)) continuous_const fun q s hqs ih ↦ ?_
    have heq : (fun x ↦ ∑ i ∈ insert q s, tentHat M i (h x) * w i x) =
        fun x ↦ tentHat M q (h x) * w q x + ∑ i ∈ s, tentHat M i (h x) * w i x := by
      ext x
      exact Finset.sum_insert hqs
    rw [heq]
    exact (((continuous_tentHat M q).comp h.continuous).mul (w q).continuous).add ih
  let u : C(X, ℝ) :=
    ⟨fun x ↦ ∑ q ∈ Finset.range (M + 1), tentHat M q (h x) * w q x, hcont_sum⟩
  refine ⟨u, fun x ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sum_nonneg (s := Finset.range (M + 1)) fun q _ ↦
      mul_nonneg (tentHat_nonneg M q (h x)) (hw01 q x).1
  · calc ∑ q ∈ Finset.range (M + 1), tentHat M q (h x) * w q x
        ≤ ∑ q ∈ Finset.range (M + 1), tentHat M q (h x) * 1 :=
          Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_left (hw01 q x).2 (tentHat_nonneg M q (h x))
      _ = 1 := by simp [sum_tentHat_eq_one hMpos (hh01 x).1 (hh01 x).2]
  · rintro _ ⟨y, hy, rfl⟩
    change ∑ q ∈ Finset.range (M + 1), tentHat M q (h y.1) * w q y.1 = 0
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hsupp : 1 / (M : ℝ) ≤ |h y.1 - (q : ℝ) / (M : ℝ)|
    · rw [tentHat_eq_zero_of_one_div_le hMpos hsupp, zero_mul]
    · push Not at hsupp
      have hhy : h y.1 ≤ ((q : ℝ) + 1) / (M : ℝ) := by
        have hlt := (abs_lt.mp hsupp).2
        rw [one_div, sub_lt_iff_lt_add] at hlt
        have hmul := mul_lt_mul_of_pos_left hlt hMr
        rw [mul_add, mul_inv_cancel₀ hMr.ne', mul_div_cancel₀ _ hMr.ne'] at hmul
        exact (le_div_iff₀ hMr).mpr (by linarith)
      change g y - h y.1 ≤ α at hy
      rw [hwA q y (by linarith), mul_zero]
  · rintro _ ⟨y, hy, rfl⟩
    change ∑ q ∈ Finset.range (M + 1), tentHat M q (h y.1) * w q y.1 = 1
    have hterm : ∀ q ∈ Finset.range (M + 1),
        tentHat M q (h y.1) * w q y.1 = tentHat M q (h y.1) := by
      intro q _
      by_cases hsupp : 1 / (M : ℝ) ≤ |h y.1 - (q : ℝ) / (M : ℝ)|
      · rw [tentHat_eq_zero_of_one_div_le hMpos hsupp, zero_mul]
      · push Not at hsupp
        have hhy : ((q : ℝ) - 1) / (M : ℝ) ≤ h y.1 := by
          have hlt := (abs_lt.mp hsupp).1
          rw [one_div, neg_lt_sub_iff_lt_add] at hlt
          have hmul := mul_lt_mul_of_pos_left hlt hMr
          rw [mul_add, mul_inv_cancel₀ hMr.ne', mul_div_cancel₀ _ hMr.ne'] at hmul
          exact (div_le_iff₀ hMr).mpr (by linarith)
        change β ≤ g y - h y.1 at hy
        rw [hwB q y (by linarith), mul_one]
    rw [Finset.sum_congr rfl hterm, sum_tentHat_eq_one hMpos (hh01 y.1).1 (hh01 y.1).2]

/-- Urysohn-type bounded continuous extension: if $g : D \to \mathbb{R}$ is bounded in $[0, 1]$ and
for every $r < s$ the sublevel set $\{y \in D \mid g(y) \le r\}$ and superlevel set
$\{y \in D \mid g(y) \ge s\}$ are completely separated in $X$, then $g$ extends to a continuous
function $\tilde{g} \in C(X, \mathbb{R})$ with $0 \le \tilde{g} \le 1$. -/
theorem exists_continuousMap_extends_unitInterval_of_level_sep {D : Set X} (g : D → ℝ)
    (hg01 : ∀ y : D, 0 ≤ g y ∧ g y ≤ 1)
    (hsep : ∀ ⦃r s : ℝ⦄, r < s →
      AreCompletelySeparated (Subtype.val '' {y : D | g y ≤ r})
        (Subtype.val '' {y : D | s ≤ g y})) :
    ∃ f : C(X, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ y : D, f y.1 = g y := by
  let a : ℕ → ℝ := fun n ↦ (2 / 3 : ℝ) ^ n
  have ha_pos : ∀ n, 0 < a n := fun n ↦ pow_pos (by norm_num) n
  have step : ∀ (n : ℕ) (h : C(X, ℝ)), (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      ∃ u : C(X, ℝ), (∀ x, 0 ≤ u x ∧ u x ≤ (1 / 3 : ℝ) * a n) ∧
        (∀ x, 0 ≤ h x + u x ∧ h x + u x ≤ 1) ∧
        ∀ y : D, 0 ≤ g y - h y.1 ∧ g y - h y.1 ≤ a n →
          0 ≤ g y - (h y.1 + u y.1) ∧ g y - (h y.1 + u y.1) ≤ a (n + 1) := by
    intro n h hh01
    have hlt : (1 / 3 : ℝ) * a n < (2 / 3 : ℝ) * a n := by linarith [ha_pos n]
    obtain ⟨w, hw01, hwA, hwB⟩ := level_sep_sub_continuousMap g hsep h hh01 hlt
    let c : ℝ := (1 / 3 : ℝ) * a n
    have hc_pos : 0 < c := mul_pos (by norm_num) (ha_pos n)
    let u : C(X, ℝ) :=
      ⟨fun x ↦ min (c * w x) (1 - h x),
        (continuous_const.mul w.continuous).min (continuous_const.sub h.continuous)⟩
    refine ⟨u, fun x ↦ ⟨le_min (mul_nonneg hc_pos.le (hw01 x).1) (sub_nonneg.mpr (hh01 x).2),
        (min_le_left _ _).trans (mul_le_of_le_one_right hc_pos.le (hw01 x).2)⟩,
      fun x ↦ ⟨add_nonneg (hh01 x).1
        (le_min (mul_nonneg hc_pos.le (hw01 x).1) (sub_nonneg.mpr (hh01 x).2)),
        by
          change h x + min (c * w x) (1 - h x) ≤ 1
          linarith [min_le_right (c * w x) (1 - h x)]⟩, fun y hy ↦ ?_⟩
    have hu_eq : u y.1 = c * w y.1 := by
      change min (c * w y.1) (1 - h y.1) = c * w y.1
      rw [min_eq_left_iff]
      by_cases hle : g y - h y.1 ≤ c
      · have hw0 : w y.1 = 0 := hwA y.1 ⟨y, hle, rfl⟩
        rw [hw0, mul_zero]
        exact sub_nonneg.mpr (hh01 y.1).2
      · push Not at hle
        calc c * w y.1 ≤ c * 1 := mul_le_mul_of_nonneg_left (hw01 y.1).2 hc_pos.le
          _ = c := mul_one c
          _ ≤ g y - h y.1 := hle.le
          _ ≤ 1 - h y.1 := sub_le_sub_right (hg01 y).2 (h y.1)
    rw [hu_eq]
    have ha_succ : a (n + 1) = (2 / 3 : ℝ) * a n := by
      change (2 / 3 : ℝ) ^ (n + 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n
      rw [pow_succ']
    rw [ha_succ]
    refine ⟨?_, ?_⟩
    · by_cases hle : g y - h y.1 ≤ c
      · have hw0 : w y.1 = 0 := hwA y.1 ⟨y, hle, rfl⟩
        rw [hw0, mul_zero, add_zero]
        exact hy.1
      · push Not at hle
        have : c * w y.1 ≤ c := mul_le_of_le_one_right hc_pos.le (hw01 y.1).2
        linarith
    · by_cases hge : (2 / 3 : ℝ) * a n ≤ g y - h y.1
      · have hw1 : w y.1 = 1 := hwB y.1 ⟨y, hge, rfl⟩
        rw [hw1, mul_one]
        dsimp only [c]
        linarith [hy.2]
      · push Not at hge
        have : 0 ≤ c * w y.1 := mul_nonneg hc_pos.le (hw01 y.1).1
        linarith
  let seq : ∀ n : ℕ, {p : C(X, ℝ) //
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
      (∀ y : D, 0 ≤ g y - p y.1 ∧ g y - p y.1 ≤ a n)} :=
    Nat.rec
      ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
        fun y ↦ ⟨by simpa using (hg01 y).1, by simpa [a] using (hg01 y).2⟩⟩
      fun n prev ↦
        let h_chosen := Classical.choose (step n prev.1 prev.2.1)
        have h_spec := Classical.choose_spec (step n prev.1 prev.2.1)
        ⟨prev.1 + h_chosen, h_spec.2.1, fun y ↦ h_spec.2.2 y (prev.2.2 y)⟩
  let uSeq : ℕ → C(X, ℝ) := fun n ↦ Classical.choose (step n (seq n).1 (seq n).2.1)
  have hu_bound : ∀ (n : ℕ) (x : X), ‖uSeq n x‖ ≤ (1 / 3 : ℝ) * a n := fun n x ↦ by
    have hspec := (Classical.choose_spec (step n (seq n).1 (seq n).2.1)).1 x
    rw [Real.norm_eq_abs, abs_of_nonneg hspec.1]
    exact hspec.2
  have hsum_geom : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) * a n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3 : ℝ)
  have hpartial : ∀ (n : ℕ) (x : X),
      (∑ i ∈ Finset.range n, uSeq i x) = (seq n).1 x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rfl
  let f : C(X, ℝ) :=
    ⟨fun x ↦ ∑' n : ℕ, uSeq n x,
      continuous_tsum (fun n ↦ (uSeq n).continuous) hsum_geom hu_bound⟩
  have hf_tendsto : ∀ x : X, Tendsto (fun n ↦ (seq n).1 x) atTop (𝓝 (f x)) := by
    intro x
    have hsumm : Summable (fun n ↦ uSeq n x) := hsum_geom.of_norm_bounded fun n ↦ hu_bound n x
    simpa only [f, ContinuousMap.coe_mk, hpartial] using hsumm.hasSum.tendsto_sum_nat
  refine ⟨f, fun x ↦ ⟨?_, ?_⟩, fun y ↦ ?_⟩
  · exact ge_of_tendsto' (hf_tendsto x) fun n ↦ ((seq n).2.1 x).1
  · exact le_of_tendsto' (hf_tendsto x) fun n ↦ ((seq n).2.1 x).2
  · have ha_tendsto : Tendsto a atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdiff : Tendsto (fun n ↦ g y - (seq n).1 y.1) atTop (𝓝 (g y - f y.1)) :=
      tendsto_const_nhds.sub (hf_tendsto y.1)
    have hge0 : 0 ≤ g y - f y.1 := ge_of_tendsto' hdiff fun n ↦ ((seq n).2.2 y).1
    have hle0 : g y - f y.1 ≤ 0 :=
      le_of_tendsto_of_tendsto' hdiff ha_tendsto fun n ↦ ((seq n).2.2 y).2
    linarith

private lemma abs_mem_span_of_disjoint_cozero_sep
    (hsep : ∀ ⦃A B : Set X⦄, A ∈ TopologicalSpace.cozeroSets X →
      B ∈ TopologicalSpace.cozeroSets X → Disjoint A B → AreCompletelySeparated A B)
    (f : C(X, ℝ)) :
    |f| ∈ Ideal.span ({f} : Set C(X, ℝ)) ∧ f ∈ Ideal.span ({|f|} : Set C(X, ℝ)) := by
  let posCoz : Set X := ({x : X | max (f x) 0 = 0})ᶜ
  let negCoz : Set X := ({x : X | max (-f x) 0 = 0})ᶜ
  have hpos_mem : posCoz ∈ TopologicalSpace.cozeroSets X :=
    TopologicalSpace.mem_cozeroSets_iff.mpr
      ⟨⟨fun x ↦ max (f x) 0, f.continuous.max continuous_const⟩, rfl⟩
  have hneg_mem : negCoz ∈ TopologicalSpace.cozeroSets X :=
    TopologicalSpace.mem_cozeroSets_iff.mpr
      ⟨⟨fun x ↦ max (-f x) 0, f.continuous.neg.max continuous_const⟩, rfl⟩
  have hdisj : Disjoint posCoz negCoz := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [posCoz, negCoz, Set.mem_compl_iff, Set.mem_ofPred_eq, max_eq_right_iff, not_le]
      at hx1 hx2
    linarith
  obtain ⟨u, _, huA, huB⟩ := hsep hpos_mem hneg_mem hdisj
  let w : C(X, ℝ) := 1 - 2 * u
  have hwx : ∀ x, w x = 1 - 2 * u x := fun _ ↦ rfl
  have hwf : w * f = |f| := by
    ext x
    rw [ContinuousMap.mul_apply, hwx, ContinuousMap.abs_apply]
    rcases lt_trichotomy (f x) 0 with hlt | heq | hgt
    · have hxu : u x = 1 := huB x (by
        simp only [negCoz, Set.mem_compl_iff, Set.mem_ofPred_eq, max_eq_right_iff, not_le]
        linarith)
      rw [hxu, abs_of_neg hlt]
      ring
    · rw [heq, abs_zero, mul_zero]
    · have hxu : u x = 0 := huA x (by
        simp only [posCoz, Set.mem_compl_iff, Set.mem_ofPred_eq, max_eq_right_iff, not_le]
        exact hgt)
      rw [hxu, abs_of_pos hgt]
      ring
  have hwabs : w * |f| = f := by
    ext x
    rw [ContinuousMap.mul_apply, hwx, ContinuousMap.abs_apply]
    rcases lt_trichotomy (f x) 0 with hlt | heq | hgt
    · have hxu : u x = 1 := huB x (by
        simp only [negCoz, Set.mem_compl_iff, Set.mem_ofPred_eq, max_eq_right_iff, not_le]
        linarith)
      rw [hxu, abs_of_neg hlt]
      ring
    · rw [heq, abs_zero, mul_zero]
    · have hxu : u x = 0 := huA x (by
        simp only [posCoz, Set.mem_compl_iff, Set.mem_ofPred_eq, max_eq_right_iff, not_le]
        exact hgt)
      rw [hxu, abs_of_pos hgt]
      ring
  have hmem_f : |f| ∈ Ideal.span ({f} : Set C(X, ℝ)) := by
    rw [← hwf]
    exact Ideal.mul_mem_left _ w (Ideal.subset_span (Set.mem_singleton f))
  have hmem_abs : f ∈ Ideal.span ({|f|} : Set C(X, ℝ)) := by
    have h1 := Ideal.mul_mem_left (Ideal.span ({(|f| : C(X, ℝ))} : Set C(X, ℝ))) w
      (Ideal.subset_span (Set.mem_singleton (|f| : C(X, ℝ))))
    rwa [hwabs] at h1
  exact ⟨hmem_f, hmem_abs⟩

/-- **Lemma 2.1 (Gillman–Jerison 14.N)**: A topological space $X$ is an $F$-space if
and only if any two disjoint cozero-sets in $X$ are completely separated. -/
theorem isFSpace_iff_disjoint_cozero_completelySeparated :
    TopologicalSpace.IsFSpace X ↔
      ∀ ⦃A B : Set X⦄, A ∈ TopologicalSpace.cozeroSets X →
        B ∈ TopologicalSpace.cozeroSets X → Disjoint A B → AreCompletelySeparated A B := by
  rw [TopologicalSpace.isFSpace_iff, IsBezout.iff_span_pair_isPrincipal]
  refine ⟨fun hBez A B hA hB hdisj ↦ ?_, fun hsep f g ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    obtain ⟨d, hd⟩ := hBez f g
    have hf_mem : f ∈ Submodule.span C(X, ℝ) ({d} : Set C(X, ℝ)) := by
      rw [← hd]; exact Ideal.subset_span (by simp)
    have hg_mem : g ∈ Submodule.span C(X, ℝ) ({d} : Set C(X, ℝ)) := by
      rw [← hd]; exact Ideal.subset_span (by simp)
    have hd_mem : d ∈ Ideal.span ({f, g} : Set C(X, ℝ)) := by
      rw [hd]; exact Submodule.subset_span rfl
    rw [Submodule.mem_span_singleton] at hf_mem hg_mem
    rw [Ideal.mem_span_pair] at hd_mem
    obtain ⟨a, ha⟩ := hf_mem
    obtain ⟨b, hb⟩ := hg_mem
    obtain ⟨u, v, huv⟩ := hd_mem
    let s : C(X, ℝ) :=
      ⟨fun x ↦ max 0 (min 1 |v x * b x|),
        continuous_const.max (continuous_const.min (v.continuous.mul b.continuous).abs)⟩
    refine ⟨s, fun x ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩, ?_, ?_⟩
    · intro x hxf
      have hfx0 : f x ≠ 0 := hxf
      have hgx0 : g x = 0 := by
        by_contra hgx
        exact Set.disjoint_left.mp hdisj hxf hgx
      have hdx0 : d x ≠ 0 := by
        intro hdx
        have := congrArg (fun φ : C(X, ℝ) ↦ φ x) ha
        simp only [smul_eq_mul, ContinuousMap.mul_apply, hdx, mul_zero] at this
        exact False.elim (hfx0 this.symm)
      have hbx0 : b x = 0 := by
        have := congrArg (fun φ : C(X, ℝ) ↦ φ x) hb
        simp only [smul_eq_mul, ContinuousMap.mul_apply, hgx0] at this
        exact (mul_eq_zero.mp this).resolve_right hdx0
      change max 0 (min 1 |v x * b x|) = 0
      rw [hbx0, mul_zero, abs_zero, min_eq_right zero_le_one, max_self]
    · intro x hxg
      have hgx0 : g x ≠ 0 := hxg
      have hfx0 : f x = 0 := by
        by_contra hfx
        exact Set.disjoint_left.mp hdisj hfx hxg
      have hdx0 : d x ≠ 0 := by
        intro hdx
        have := congrArg (fun φ : C(X, ℝ) ↦ φ x) hb
        simp only [smul_eq_mul, ContinuousMap.mul_apply, hdx, mul_zero] at this
        exact False.elim (hgx0 this.symm)
      have hax0 : a x = 0 := by
        have := congrArg (fun φ : C(X, ℝ) ↦ φ x) ha
        simp only [smul_eq_mul, ContinuousMap.mul_apply, hfx0] at this
        exact (mul_eq_zero.mp this).resolve_right hdx0
      have hvbx : v x * b x = 1 := by
        have h1 := congrArg (fun φ : C(X, ℝ) ↦ φ x) huv
        have h2 := congrArg (fun φ : C(X, ℝ) ↦ φ x) ha
        have h3 := congrArg (fun φ : C(X, ℝ) ↦ φ x) hb
        simp only [smul_eq_mul, ContinuousMap.add_apply, ContinuousMap.mul_apply] at h1 h2 h3
        rw [← h2, ← h3, hax0, zero_mul, mul_zero, zero_add] at h1
        have hmul : (v x * b x) * d x = 1 * d x := by linarith
        exact mul_right_cancel₀ hdx0 hmul
      change max 0 (min 1 |v x * b x|) = 1
      rw [hvbx, abs_one, min_self, max_eq_right zero_le_one]
  · obtain ⟨hf_abs, hf_back⟩ := abs_mem_span_of_disjoint_cozero_sep hsep f
    obtain ⟨hg_abs, hg_back⟩ := abs_mem_span_of_disjoint_cozero_sep hsep g
    let k : C(X, ℝ) := |f| + |g|
    let D : Set X := k.zeroSetᶜ
    have hk_nonneg : ∀ x, 0 ≤ k x := fun x ↦ add_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))
    have hk_pos_of_mem : ∀ y : D, 0 < k y.1 := fun y ↦
      lt_of_le_of_ne (hk_nonneg y.1) (Ne.symm y.2)
    let ratio : D → ℝ := fun y ↦ |f y.1| / k y.1
    have hratio01 : ∀ y : D, 0 ≤ ratio y ∧ ratio y ≤ 1 := fun y ↦ by
      refine ⟨div_nonneg (abs_nonneg _) (hk_pos_of_mem y).le, (div_le_one (hk_pos_of_mem y)).mpr ?_⟩
      change |f y.1| ≤ |f y.1| + |g y.1|
      exact le_add_of_nonneg_right (abs_nonneg _)
    obtain ⟨h_ext, _, hh_eq⟩ := exists_continuousMap_extends_unitInterval_of_level_sep ratio
      hratio01 fun r s hrs ↦ by
        let r' : ℝ := (2 * r + s) / 3
        let s' : ℝ := (r + 2 * s) / 3
        have hrr' : r < r' := by dsimp only [r']; linarith
        have hr's' : r' < s' := by dsimp only [r', s']; linarith
        have hs's : s' < s := by dsimp only [s']; linarith
        let φ₁ : C(X, ℝ) :=
          ⟨fun x ↦ max 0 (r' * k x - |f x|),
            continuous_const.max ((continuous_const.mul k.continuous).sub f.continuous.abs)⟩
        let φ₂ : C(X, ℝ) :=
          ⟨fun x ↦ max 0 (|f x| - s' * k x),
            continuous_const.max (f.continuous.abs.sub (continuous_const.mul k.continuous))⟩
        have hdisj12 : Disjoint (φ₁.zeroSetᶜ) (φ₂.zeroSetᶜ) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          simp only [φ₁, φ₂, ContinuousMap.mem_zeroSet_iff, Set.mem_compl_iff,
            ContinuousMap.coe_mk, max_eq_left_iff, not_le] at hx1 hx2
          have hkx : 0 < k x := by
            by_contra hle
            have hkx0 : k x = 0 := le_antisymm (not_lt.mp hle) (hk_nonneg x)
            have hfx0 : |f x| = 0 := by
              have : |f x| + |g x| = 0 := hkx0
              linarith [abs_nonneg (f x), abs_nonneg (g x)]
            rw [hkx0, hfx0, mul_zero, sub_self] at hx1
            exact lt_irrefl 0 hx1
          have : r' * k x < s' * k x := mul_lt_mul_of_pos_right hr's' hkx
          linarith
        obtain ⟨u, hu01, huA, huB⟩ := hsep
          (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨φ₁, rfl⟩)
          (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨φ₂, rfl⟩) hdisj12
        refine ⟨u, hu01, ?_, ?_⟩
        · rintro _ ⟨y, hy, rfl⟩
          refine huA y.1 ?_
          simp only [φ₁, ContinuousMap.coe_mk]
          have hfy : |f y.1| ≤ r * k y.1 := (div_le_iff₀ (hk_pos_of_mem y)).mp hy
          have : r * k y.1 < r' * k y.1 := mul_lt_mul_of_pos_right hrr' (hk_pos_of_mem y)
          change max 0 (r' * k y.1 - |f y.1|) ≠ 0
          rw [max_eq_right (by linarith)]
          intro h0
          linarith
        · rintro _ ⟨y, hy, rfl⟩
          refine huB y.1 ?_
          simp only [φ₂, ContinuousMap.coe_mk]
          have hfy : s * k y.1 ≤ |f y.1| := (le_div_iff₀ (hk_pos_of_mem y)).mp hy
          have : s' * k y.1 < s * k y.1 := mul_lt_mul_of_pos_right hs's (hk_pos_of_mem y)
          change max 0 (|f y.1| - s' * k y.1) ≠ 0
          rw [max_eq_right (by linarith)]
          intro h0
          linarith
    have habs_f_eq : |f| = h_ext * k := by
      ext x
      simp only [ContinuousMap.abs_apply, ContinuousMap.mul_apply]
      by_cases hxk : x ∈ D
      · rw [hh_eq ⟨x, hxk⟩]
        dsimp only [ratio]
        rw [div_mul_cancel₀ _ (hk_pos_of_mem ⟨x, hxk⟩).ne']
      · simp only [D, ContinuousMap.mem_zeroSet_iff, Set.mem_compl_iff, not_not] at hxk
        have hfx0 : |f x| = 0 := by
          have : |f x| + |g x| = 0 := hxk
          linarith [abs_nonneg (f x), abs_nonneg (g x)]
        rw [hfx0, hxk, mul_zero]
    have habs_g_eq : |g| = (1 - h_ext) * k := by
      calc |g| = k - |f| := by simp [k]
        _ = 1 * k - h_ext * k := by rw [one_mul, habs_f_eq]
        _ = (1 - h_ext) * k := by ring
    have hf_span : |f| ∈ Ideal.span ({f, g} : Set C(X, ℝ)) :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp)) hf_abs
    have hg_span : |g| ∈ Ideal.span ({f, g} : Set C(X, ℝ)) :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp)) hg_abs
    refine ⟨k, le_antisymm (Ideal.span_le.mpr ?_)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.add_mem _ hf_span hg_span)))⟩
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      obtain ⟨wf, hwf⟩ := Ideal.mem_span_singleton.mp hf_back
      exact ⟨wf * h_ext, by rw [smul_eq_mul, hwf, habs_f_eq]; ring⟩
    · rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      obtain ⟨wg, hwg⟩ := Ideal.mem_span_singleton.mp hg_back
      exact ⟨wg * (1 - h_ext), by rw [smul_eq_mul, hwg, habs_g_eq]; ring⟩

private lemma continuous_extend_cozero_of_bounded {u : C(X, ℝ)}
    (g : (u.zeroSetᶜ : Set X) →ᵇ ℝ) (F : X → ℝ)
    (hF_in : ∀ y : (u.zeroSetᶜ : Set X), F y.1 = max 0 (0 - g y) * |u y.1|)
    (hF_out : ∀ z ∉ (u.zeroSetᶜ : Set X), F z = 0) :
    Continuous F := by
  have hD_open : IsOpen (u.zeroSetᶜ : Set X) :=
    (isClosed_singleton.preimage u.continuous).isOpen_compl
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ (u.zeroSetᶜ : Set X)
  · have h_on : ContinuousOn F (u.zeroSetᶜ : Set X) := by
      have hc : Continuous (fun y : (u.zeroSetᶜ : Set X) ↦ max 0 (0 - g y) * |u y.1|) :=
        (continuous_const.max (continuous_const.sub g.continuous)).mul
          (u.continuous.comp continuous_subtype_val).abs
      rw [continuousOn_iff_continuous_domRestrict]
      convert hc using 1
      ext y
      exact hF_in y
    exact h_on.continuousAt (hD_open.mem_nhds hx)
  · have hux0 : u x = 0 := not_not.mp hx
    rw [ContinuousAt, hF_out x hx, Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := ‖g‖ + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg g) zero_lt_one
    have hu_nhds : ∀ᶠ z in 𝓝 x, |u z| < ε / M := by
      have hcont := (Metric.tendsto_nhds.mp (u.continuous.continuousAt (x := x)))
        (ε / M) (div_pos hε hM)
      refine hcont.mono fun z hz ↦ ?_
      simpa [Real.dist_eq, hux0] using hz
    refine hu_nhds.mono fun z hz ↦ ?_
    rw [Real.dist_eq, sub_zero]
    by_cases hzd : z ∈ (u.zeroSetᶜ : Set X)
    · rw [hF_in ⟨z, hzd⟩, abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _), abs_abs]
      have hmax : max 0 (0 - g ⟨z, hzd⟩) ≤ M := by
        refine max_le hM.le ?_
        have h1 : -g ⟨z, hzd⟩ ≤ |g ⟨z, hzd⟩| := neg_le_abs _
        have h2 : |g ⟨z, hzd⟩| ≤ ‖g‖ := g.norm_coe_le_norm ⟨z, hzd⟩
        linarith
      have hmul_le : max 0 (0 - g ⟨z, hzd⟩) * |u z| ≤ M * |u z| :=
        mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
      have hlt_eps : M * |u z| < ε := by
        calc M * |u z| < M * (ε / M) := mul_lt_mul_of_pos_left hz hM
          _ = ε := mul_div_cancel₀ ε hM.ne'
      change max 0 (0 - g ⟨z, hzd⟩) * |u z| < ε
      exact lt_of_le_of_lt hmul_le hlt_eps
    · rw [hF_out z hzd, abs_zero]
      exact hε

/-- **Lemma 2.2 (Henriksen–Vermeer–Woods Lemma 2.10)**: A topological space $X$ is a
quasi-$F$-space if and only if any two disjoint $Z^\circ$-sets in $X$ have disjoint closures. -/
theorem isQuasiFSpace_iff_disjoint_zZeroSet_disjoint_closure :
    IsQuasiFSpace X ↔
      ∀ ⦃U V : Set X⦄, IsZZeroSet X U → IsZZeroSet X V → Disjoint U V →
        Disjoint (closure U) (closure V) := by
  classical
  rw [isQuasiFSpace_iff]
  refine ⟨fun hq U V hU hV hdisj ↦ ?_, fun hcl D hD hdense g ↦ ?_⟩
  · obtain ⟨f₁, rfl⟩ := isZZeroSet_iff.mp hU
    obtain ⟨f₂, rfl⟩ := isZZeroSet_iff.mp hV
    let k : C(X, ℝ) := f₁ ^ 2 + f₂ ^ 2
    let D : Set X := {x : X | k x ≠ 0}
    have hk_nonneg : ∀ x, 0 ≤ k x := fun x ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hD_dense : Dense D := by
      rw [dense_iff_inter_open]
      intro W hWo hWne
      by_contra hdisjW
      rw [Set.not_nonempty_iff_eq_empty] at hdisjW
      have hW_sub : W ⊆ f₁.zeroSet ∩ f₂.zeroSet := by
        intro x hxW
        have hx0 : k x = 0 := by
          by_contra hkx
          have : x ∈ W ∩ D := ⟨hxW, hkx⟩
          rw [hdisjW] at this
          exact this
        have hf1 : f₁ x = 0 := by
          have : f₁ x ^ 2 + f₂ x ^ 2 = 0 := hx0
          nlinarith [sq_nonneg (f₁ x), sq_nonneg (f₂ x)]
        have hf2 : f₂ x = 0 := by
          have : f₁ x ^ 2 + f₂ x ^ 2 = 0 := hx0
          nlinarith [sq_nonneg (f₁ x), sq_nonneg (f₂ x)]
        exact ⟨hf1, hf2⟩
      obtain ⟨x₀, hx₀⟩ := hWne
      have hx₀_int : x₀ ∈ interior f₁.zeroSet ∩ interior f₂.zeroSet :=
        ⟨interior_maximal (hW_sub.trans Set.inter_subset_left) hWo hx₀,
          interior_maximal (hW_sub.trans Set.inter_subset_right) hWo hx₀⟩
      exact Set.disjoint_left.mp hdisj hx₀_int.1 hx₀_int.2
    have hk_pos : ∀ y : D, 0 < k y.1 := fun y ↦ lt_of_le_of_ne (hk_nonneg y.1) (Ne.symm y.2)
    let g : D →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y : D ↦ f₁ y.1 ^ 2 / k y.1)
        ((f₁.continuous.comp continuous_subtype_val).pow 2 |>.div
          (k.continuous.comp continuous_subtype_val) fun y ↦ (hk_pos y).ne')
        1 fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hk_pos y).le),
            div_le_one (hk_pos y)]
          change f₁ y.1 ^ 2 ≤ f₁ y.1 ^ 2 + f₂ y.1 ^ 2
          exact le_add_of_nonneg_right (sq_nonneg _)
    obtain ⟨g_ext, hg_ext⟩ := TopologicalSpace.isCStarEmbedded_iff.mp
      (hq (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨k, rfl⟩) hD_dense) g
    let f_ext : C(X, ℝ) := g_ext.toContinuousMap
    have hf_ext : ∀ y : D, f_ext y.1 = g y := fun y ↦
      congrArg (fun φ : D →ᵇ ℝ ↦ φ y) hg_ext
    have hcl1 : closure (interior f₁.zeroSet) ⊆ f_ext.zeroSet := by
      refine (isClosed_singleton.preimage f_ext.continuous).closure_subset_iff.mpr ?_
      intro x hx
      by_contra hfx
      have hopen : IsOpen (interior f₁.zeroSet ∩ f_ext.zeroSetᶜ) :=
        isOpen_interior.inter (isClosed_singleton.preimage f_ext.continuous).isOpen_compl
      obtain ⟨z, ⟨hz1, hzf⟩, hzD⟩ := dense_iff_inter_open.mp hD_dense
        (interior f₁.zeroSet ∩ f_ext.zeroSetᶜ) hopen ⟨x, hx, hfx⟩
      have hf1z : f₁ z = 0 := interior_subset hz1
      have hfz0 : f_ext z = 0 := by
        rw [hf_ext ⟨z, hzD⟩]
        change f₁ z ^ 2 / k z = 0
        rw [hf1z, zero_pow two_ne_zero, zero_div]
      exact hzf hfz0
    have hcl2 : closure (interior f₂.zeroSet) ⊆ (1 - f_ext).zeroSet := by
      refine (isClosed_singleton.preimage (1 - f_ext).continuous).closure_subset_iff.mpr ?_
      intro x hx
      by_contra hfx
      have hopen : IsOpen (interior f₂.zeroSet ∩ (1 - f_ext).zeroSetᶜ) :=
        isOpen_interior.inter (isClosed_singleton.preimage (1 - f_ext).continuous).isOpen_compl
      obtain ⟨z, ⟨hz2, hzf⟩, hzD⟩ := dense_iff_inter_open.mp hD_dense
        (interior f₂.zeroSet ∩ (1 - f_ext).zeroSetᶜ) hopen ⟨x, hx, hfx⟩
      have hf2z : f₂ z = 0 := interior_subset hz2
      have hfz1 : (1 - f_ext) z = 0 := by
        change 1 - f_ext z = 0
        rw [hf_ext ⟨z, hzD⟩]
        change 1 - (f₁ z ^ 2 / (f₁ z ^ 2 + f₂ z ^ 2)) = 0
        rw [hf2z, zero_pow two_ne_zero, add_zero]
        have hf1z : f₁ z ≠ 0 := fun h0 ↦ hzD (by simp [k, h0, hf2z])
        rw [div_self (pow_ne_zero 2 hf1z), sub_self]
      exact hzf hfz1
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h0 : f_ext x = 0 := hcl1 hx1
    have h1 : 1 - f_ext x = 0 := hcl2 hx2
    linarith
  · obtain ⟨u, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hD
    let D : Set X := {x : X | u x ≠ 0}
    have hD_open : IsOpen D := (isClosed_singleton.preimage u.continuous).isOpen_compl
    have hsep_cluster : ∀ (x : X) {L₁ L₂ : ℝ},
        ClusterPt L₁ (map g (comap Subtype.val (𝓝 x))) →
        ClusterPt L₂ (map g (comap Subtype.val (𝓝 x))) → L₁ = L₂ := by
      intro x L₁ L₂ hC₁ hC₂
      by_contra hne
      wlog hlt : L₁ < L₂ generalizing L₁ L₂
      · exact this hC₂ hC₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      let r : ℝ := (2 * L₁ + L₂) / 3
      let s : ℝ := (L₁ + 2 * L₂) / 3
      have hrs : r < s := by dsimp only [r, s]; linarith
      let g₁ : C(X, ℝ) :=
        ⟨fun z ↦ if hz : z ∈ D then max 0 (g ⟨z, hz⟩ - r) * |u z| else 0,
          continuous_extend_cozero_of_bounded (BoundedContinuousFunction.const _ r - g) _
            (fun y ↦ by
              split_ifs with hz
              · change max 0 (g ⟨y.1, hz⟩ - r) * |u y.1| =
                  max 0 (0 - (r - g ⟨y.1, hz⟩)) * |u y.1|
                rw [zero_sub, neg_sub]
              · exact False.elim (hz y.2))
            (fun z hz ↦ by
              change (if hz' : z ∈ D then max 0 (g ⟨z, hz'⟩ - r) * |u z| else 0) = 0
              split_ifs with hz'
              · exact False.elim (hz hz')
              · rfl)⟩
      let g₂ : C(X, ℝ) :=
        ⟨fun z ↦ if hz : z ∈ D then max 0 (s - g ⟨z, hz⟩) * |u z| else 0,
          continuous_extend_cozero_of_bounded (g - BoundedContinuousFunction.const _ s) _
            (fun y ↦ by
              split_ifs with hz
              · change max 0 (s - g ⟨y.1, hz⟩) * |u y.1| =
                  max 0 (0 - (g ⟨y.1, hz⟩ - s)) * |u y.1|
                rw [zero_sub, neg_sub]
              · exact False.elim (hz y.2))
            (fun z hz ↦ by
              change (if hz' : z ∈ D then max 0 (s - g ⟨z, hz'⟩) * |u z| else 0) = 0
              split_ifs with hz'
              · exact False.elim (hz hz')
              · rfl)⟩
      have hU1_sub : Subtype.val '' {y : D | g y < r} ⊆ interior g₁.zeroSet := by
        have hopen1 : IsOpen (Subtype.val '' {y : D | g y < r}) :=
          hD_open.isOpenMap_subtype_val _ (isOpen_lt g.continuous continuous_const)
        refine interior_maximal ?_ hopen1
        rintro _ ⟨y, hy, rfl⟩
        change (if hz : y.1 ∈ D then max 0 (g ⟨y.1, hz⟩ - r) * |u y.1| else 0) = 0
        split_ifs with hz
        · have hy' : g ⟨y.1, hz⟩ < r := hy
          rw [max_eq_left (sub_nonpos.mpr hy'.le), zero_mul]
        · exact False.elim (hz y.2)
      have hU2_sub : Subtype.val '' {y : D | s < g y} ⊆ interior g₂.zeroSet := by
        have hopen2 : IsOpen (Subtype.val '' {y : D | s < g y}) :=
          hD_open.isOpenMap_subtype_val _ (isOpen_lt continuous_const g.continuous)
        refine interior_maximal ?_ hopen2
        rintro _ ⟨y, hy, rfl⟩
        change (if hz : y.1 ∈ D then max 0 (s - g ⟨y.1, hz⟩) * |u y.1| else 0) = 0
        split_ifs with hz
        · have hy' : s < g ⟨y.1, hz⟩ := hy
          rw [max_eq_left (sub_nonpos.mpr hy'.le), zero_mul]
        · exact False.elim (hz y.2)
      have hdisj12 : Disjoint (interior g₁.zeroSet) (interior g₂.zeroSet) := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        obtain ⟨z, ⟨hz1, hz2⟩, hzD⟩ := dense_iff_inter_open.mp hdense
          (interior g₁.zeroSet ∩ interior g₂.zeroSet)
          (isOpen_interior.inter isOpen_interior) ⟨w, hw1, hw2⟩
        have hg1z : g₁ z = 0 := interior_subset hz1
        have hg2z : g₂ z = 0 := interior_subset hz2
        have huz : |u z| ≠ 0 := abs_ne_zero.mpr hzD
        change (if hz : z ∈ D then max 0 (g ⟨z, hz⟩ - r) * |u z| else 0) = 0 at hg1z
        change (if hz : z ∈ D then max 0 (s - g ⟨z, hz⟩) * |u z| else 0) = 0 at hg2z
        rw [dite_eq_left_of_eq_true (eq_true hzD)] at hg1z hg2z
        have h1 : g ⟨z, hzD⟩ - r ≤ 0 := max_eq_left_iff.mp ((mul_eq_zero.mp hg1z).resolve_right huz)
        have h2 : s - g ⟨z, hzD⟩ ≤ 0 := max_eq_left_iff.mp ((mul_eq_zero.mp hg2z).resolve_right huz)
        linarith
      have hx_cl1 : x ∈ closure (Subtype.val '' {y : D | g y < r}) := by
        rw [mem_closure_iff_clusterPt, ClusterPt, Filter.inf_principal_neBot_iff]
        intro U hU
        have hrL : 0 < r - L₁ := by dsimp only [r]; linarith
        obtain ⟨_, ⟨hzA, y, hyU, rfl⟩⟩ := hC₁.nonempty_of_mem
          (Filter.inter_mem_inf (Metric.ball_mem_nhds L₁ hrL)
            (Filter.image_mem_map (Filter.preimage_mem_comap hU)))
        simp only [Metric.mem_ball, Real.dist_eq] at hzA
        have hyr : g y < r := by
          have := (abs_lt.mp hzA).2
          dsimp only [r] at this ⊢; linarith
        exact ⟨y.1, And.intro hyU ⟨y, hyr, rfl⟩⟩
      have hx_cl2 : x ∈ closure (Subtype.val '' {y : D | s < g y}) := by
        rw [mem_closure_iff_clusterPt, ClusterPt, Filter.inf_principal_neBot_iff]
        intro U hU
        have hsL : 0 < L₂ - s := by dsimp only [s]; linarith
        obtain ⟨_, ⟨hzA, y, hyU, rfl⟩⟩ := hC₂.nonempty_of_mem
          (Filter.inter_mem_inf (Metric.ball_mem_nhds L₂ hsL)
            (Filter.image_mem_map (Filter.preimage_mem_comap hU)))
        simp only [Metric.mem_ball, Real.dist_eq] at hzA
        have hys : s < g y := by
          have := (abs_lt.mp hzA).1
          dsimp only [s] at this ⊢; linarith
        exact ⟨y.1, And.intro hyU ⟨y, hys, rfl⟩⟩
      have hdisj_cl := hcl (isZZeroSet_iff.mpr ⟨g₁, rfl⟩) (isZZeroSet_iff.mpr ⟨g₂, rfl⟩) hdisj12
      exact Set.disjoint_left.mp hdisj_cl (closure_mono hU1_sub hx_cl1)
        (closure_mono hU2_sub hx_cl2)
    have hcomap_ne : ∀ x : X, (comap (Subtype.val : D → X) (𝓝 x)).NeBot := fun x ↦
      Filter.comap_neBot fun U hU ↦ by
        obtain ⟨W, hWU, hWo, hWx⟩ := mem_nhds_iff.mp hU
        obtain ⟨z, hzW, hzD⟩ := dense_iff_inter_open.mp hdense W hWo ⟨x, hWx⟩
        exact ⟨⟨z, hzD⟩, hWU hzW⟩
    have hex_lim : ∀ x : X, ∃ L : ℝ, Tendsto g (comap Subtype.val (𝓝 x)) (𝓝 L) := by
      intro x
      have hne1 : (comap (Subtype.val : D → X) (𝓝 x)).NeBot := hcomap_ne x
      let ℱ : Filter ℝ := map g (comap Subtype.val (𝓝 x))
      have hmem_ball : Metric.closedBall (0 : ℝ) ‖g‖ ∈ ℱ := by
        rw [Filter.mem_map]
        refine Filter.mem_of_superset univ_mem fun y _ ↦ ?_
        change g y ∈ Metric.closedBall (0 : ℝ) ‖g‖
        rw [mem_closedBall_zero_iff]
        exact g.norm_coe_le_norm y
      obtain ⟨L, _, hL_clus⟩ := (isCompact_closedBall (0 : ℝ) ‖g‖).exists_clusterPt
        (Filter.le_principal_iff.mpr hmem_ball)
      refine ⟨L, ?_⟩
      by_contra hnot
      rw [Metric.tendsto_nhds] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      have hne_diff : (ℱ ⊓ 𝓟 (Metric.closedBall (0 : ℝ) ‖g‖ \ Metric.ball L ε)).NeBot := by
        rw [Filter.inf_principal_neBot_iff]
        intro U hU
        obtain ⟨y, hyU, hyball⟩ := Filter.frequently_iff.mp hfreq (Filter.mem_map.mp hU)
        refine ⟨g y, And.intro hyU ⟨?_, ?_⟩⟩
        · rw [mem_closedBall_zero_iff]
          exact g.norm_coe_le_norm y
        · simpa [Metric.mem_ball, dist_comm] using hyball
      have hcomp_diff : IsCompact (Metric.closedBall (0 : ℝ) ‖g‖ \ Metric.ball L ε) :=
        (isCompact_closedBall (0 : ℝ) ‖g‖).diff Metric.isOpen_ball
      let 𝒢 : Filter ℝ := ℱ ⊓ 𝓟 (Metric.closedBall (0 : ℝ) ‖g‖ \ Metric.ball L ε)
      obtain ⟨L', hL'_mem, hL'_clus⟩ := hcomp_diff.exists_clusterPt
        ((Filter.le_principal_iff (f := 𝒢)).mpr
          (Filter.mem_inf_of_right (Filter.mem_principal_self _)))
      have hL'_clus' : ClusterPt L' ℱ := hL'_clus.mono inf_le_left
      have hLL' : L = L' := hsep_cluster x hL_clus hL'_clus'
      rw [← hLL'] at hL'_mem
      exact hL'_mem.2 (Metric.mem_ball_self hε)
    let f_ext : X → ℝ := fun x ↦ Classical.choose (hex_lim x)
    have hf_tendsto : ∀ x : X, Tendsto g (comap Subtype.val (𝓝 x)) (𝓝 (f_ext x)) :=
      fun x ↦ Classical.choose_spec (hex_lim x)
    have hf_on_D : ∀ y : D, f_ext y.1 = g y := fun y ↦ by
      have hne1 : (comap (Subtype.val : D → X) (𝓝 y.1)).NeBot := hcomap_ne y.1
      have ht2 : Tendsto g (comap Subtype.val (𝓝 y.1)) (𝓝 (g y)) := by
        rw [← nhds_induced]
        exact g.continuous.continuousAt
      exact tendsto_nhds_unique (hf_tendsto y.1) ht2
    have hf_cont : Continuous f_ext := by
      rw [continuous_iff_continuousAt]
      intro x₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hmem0 : g ⁻¹' Metric.ball (f_ext x₀) (ε / 2) ∈ comap (Subtype.val : D → X) (𝓝 x₀) :=
        (hf_tendsto x₀) (Metric.ball_mem_nhds (f_ext x₀) (half_pos hε))
      obtain ⟨V, hVx₀, hVsub⟩ := Filter.mem_comap.mp hmem0
      obtain ⟨U, hUV, hUo, hUx₀⟩ := mem_nhds_iff.mp hVx₀
      refine Filter.mem_of_superset (hUo.mem_nhds hUx₀) fun x hxU ↦ ?_
      have hne1 : (comap (Subtype.val : D → X) (𝓝 x)).NeBot := hcomap_ne x
      have hmem_x : ∀ᶠ y : D in comap Subtype.val (𝓝 x),
          dist (g y) (f_ext x₀) ≤ ε / 2 := by
        refine Filter.mem_of_superset (Filter.preimage_mem_comap (hUo.mem_nhds hxU)) fun y hyU ↦ ?_
        have hball : g y ∈ Metric.ball (f_ext x₀) (ε / 2) := hVsub (hUV hyU)
        exact (Metric.mem_ball.mp hball).le
      have hdist_lim : dist (f_ext x) (f_ext x₀) ≤ ε / 2 :=
        le_of_tendsto ((hf_tendsto x).dist tendsto_const_nhds) hmem_x
      exact lt_of_le_of_lt hdist_lim (half_lt_self hε)
    have hf_bound : ∀ x : X, ‖f_ext x‖ ≤ ‖g‖ := fun x ↦ by
      have hne1 : (comap (Subtype.val : D → X) (𝓝 x)).NeBot := hcomap_ne x
      exact le_of_tendsto (hf_tendsto x).norm
        (Filter.Eventually.of_forall fun y ↦ g.norm_coe_le_norm y)
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f_ext hf_cont ‖g‖ hf_bound, ?_⟩
    ext y
    exact hf_on_D y

end TopologicalBackground


end Papers.arxiv_2509_07830
