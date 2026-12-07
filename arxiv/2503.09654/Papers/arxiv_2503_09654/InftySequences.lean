module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Mackey, "Revisiting products and
   powers of $(m,p)$ and $(m,\infty)$-isometries", arXiv:2503.09654,
   https://arxiv.org/abs/2503.09654v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Papers.arxiv_2503_09654.Defs

import PaperLib.Algebra.Order.FloorDiv
import Mathlib.Tactic.FinCases

/-!
# $(m,\infty)$-Sequences, $(2,\infty)$-Isometries, Two-Sided Extensions, and Power Counterexamples

Formalization of the sequence-theoretic and operator-theoretic results of Section 5 of Michael
Mackey's *Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries*
(`arXiv:2503.09654v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* General `(m, ∞)`-sequences: `IsMInftySeq.one_le`, `IsMInftySeq.evenWindowMax_eq_oddWindowMax`,
  `IsMInftySeq.windowMax_eq_const`, `IsMInftySeq.oddWindowMax_eq_const`,
  `IsMInftySeq.oddWindowMax_eq_evenWindowMax_zero`, `IsMInftySeq.le_windowMax_zero`,
  `IsMInftySeq.bddAbove`, `IsMInftySeq.iSup_eq_windowMax_zero`, `IsMInftySeq.attains_twice`,
  `IsMInftySeq.attains_max_twice_ne`, `isMInftySeq_const`.
* `(2, ∞)`-sequences and isometries: `isMInftySeq_two_iff`,
  `isMInftySeq_two_binary_cases`, `isMInftySeq_two_binary_eq_one_cases`,
  `IsMInftyIsometry.norm_apply_apply_two`, `IsMInftyIsometry.norm_eq_on_range_two`,
  `isometry_on_range_of_isMInftyIsometry_two`, `isometry_restrict_range_of_isMInftyIsometry_two`,
  `IsMInftySeq.regular_subseq_two`, `IsMInftyIsometry.pow_two`.
* Two-sided sequences, left extension, and tail stabilization: `IsZInftySeq.nat_restrict`,
  `IsZInftySeq.to_pred_of_even_z`, `IsZInftySeq.to_pred_of_even`, `IsZInftySeq.four_to_three`,
  `IsMInftyIsometry.pred_of_even_inv`, `IsMInftySeq.extend_left_to_even_z`,
  `isMInftySeq_odd_iff_exists_isZInftySeq_even`, `isZInftySeq_four_nat_restrict_iff`,
  `isZInftySeq_four_binary_nat_restrict_iff`, `fourNotThreeSeq`,
  `exists_isMInftySeq_four_not_three`, `isMInftySeq_of_le_of_const_tail`,
  `isMInftySeq_zero_one_tail`, `IsMInftySeq.subseq_zero_one`,
  `IsMInftySeq.regular_subseq_zero_one`, `IsMInftySeq.regular_subseq_zero_one_order`,
  `IsMInftyIsometry.pow_of_norm_stabilizes`, `IsMInftyIsometry.pow_of_norm_stabilizes_order`,
  `stabilizedPowOrder_le`, `stabilizedPowOrder_eq_ceil_iff`,
  `IsMInftyIsometry.pow_of_norm_stabilizes_ceil`.
* Corollary `\label{cor:fail}` counterexample on `Fin 4 → ℝ`: `cyclicShift4`, `weightDiag4`,
  `cyclicWeightedCLM`, `weightDiag4_cyclicShift4`, `norm_weightDiag4`,
  `cyclicWeightedCLM_pow_four`, `cyclicWeightedCLM_isMInftyIsometry_three`,
  `cyclicWeightedCLM_pow_three_isMInftyIsometry_three`, `norm_cyclicWeightedCLM_pow_witness`,
  `cyclicWeightedCLM_sq_not_isMInftyIsometry`,
  `exists_isMInftyIsometry_three_pow_not_isMInftyIsometry`.

## Source correspondence

* `main.tex` (Section 5):
  - General `(m, ∞)`-sequences (lines 580–585): `IsMInftySeq.windowMax_eq_const`,
    `IsMInftySeq.attains_twice`, `IsMInftySeq.attains_max_twice_ne`.
  - `(2, ∞)`-sequences, Lemma `\label{lem:13}`, regular subsequence Lemma, Corollary
    `\label{cor:14}` (lines 600–617): `isMInftySeq_two_iff`,
    `isometry_on_range_of_isMInftyIsometry_two`, `IsMInftySeq.regular_subseq_two`,
    `IsMInftyIsometry.pow_two`.
  - Corollary `\label{cor:fail}` and inverse remark (lines 697–722): `cyclicWeightedCLM*`,
    `exists_isMInftyIsometry_three_pow_not_isMInftyIsometry`.
  - Left extension to `ℤ` and even-order invertible reduction (lines 825–830):
    `isZInftySeq_four_nat_restrict_iff`, `isZInftySeq_four_binary_nat_restrict_iff`,
    `IsMInftyIsometry.pred_of_even_inv`, `exists_isMInftySeq_four_not_three`.
  - Tail-stabilizing `(m, ∞)`-isometry Proposition and order strengthening (lines 855–869):
    `IsMInftySeq.subseq_zero_one`, `IsMInftyIsometry.pow_of_norm_stabilizes`,
    `IsMInftyIsometry.pow_of_norm_stabilizes_order`, `stabilizedPowOrder_eq_ceil_iff`,
    `IsMInftyIsometry.pow_of_norm_stabilizes_ceil`.

## Formalization Notes

* On `main.tex` lines 868–869, under the norm-stabilization hypotheses of the Proposition on
  lines 861–866, the sharp universal `(μ, ∞)`-isometry order of `T^k` (`k ≥ 1`) is
  `(m - 2) / k + 2` (`IsMInftyIsometry.pow_of_norm_stabilizes_order`), which equals `⌈m / k⌉`
  if and only if `k ∣ m - 1` (`stabilizedPowOrder_eq_ceil_iff`); see `Errata.lean` and
  `README.md#formalization-notes` for the universal counterexample on `ℓ^∞(ℕ)` when
  `¬ (k ∣ m - 1)`.
-/

public section

namespace Papers.arxiv_2503_09654

/-! ### General `(m, ∞)`-sequence properties -/

section GeneralInftySeq

/-- Any `(m, ∞)`-sequence has parameter `1 ≤ m`. -/
theorem IsMInftySeq.one_le {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a) : 1 ≤ m :=
  (isMInftySeq_iff.mp ha).1

/-- For an `(m, ∞)`-sequence, the even and odd window maxima coincide on every `[r, r + m]`. -/
theorem IsMInftySeq.evenWindowMax_eq_oddWindowMax {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (r : ℕ) (hm : 1 ≤ m := ha.one_le) :
    evenWindowMax a r m hm = oddWindowMax a r m hm := by
  rw [isMInftySeq_def] at ha
  exact ha.2 r

private lemma IsMInftySeq.windowMax_succ {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (hm : 1 ≤ m) (r : ℕ) :
    evenWindowMax a (r + 1) m hm = evenWindowMax a r m hm := by
  have hcur := ha.evenWindowMax_eq_oddWindowMax r hm
  have hnext := ha.evenWindowMax_eq_oddWindowMax (r + 1) hm
  apply le_antisymm
  · obtain ⟨k, hk, hke, hkeq⟩ := exists_eq_evenWindowMax a (r := r + 1) hm
    rw [Finset.mem_Icc] at hk
    by_cases hkm : k ≤ r + m
    · rw [← hkeq]; exact le_evenWindowMax a hm (Finset.mem_Icc.mpr ⟨by omega, hkm⟩) hke
    · obtain ⟨j, hj, hjo, hjeq⟩ := exists_eq_oddWindowMax a (r := r + 1) hm
      rw [Finset.mem_Icc] at hj
      have hj_ne : j ≠ r + 1 + m :=
        fun h ↦ Nat.not_odd_iff_even.mpr (h ▸ (show k = r + 1 + m by omega) ▸ hke) hjo
      rw [hnext, ← hjeq, hcur]
      exact le_oddWindowMax a hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hjo
  · obtain ⟨k, hk, hke, hkeq⟩ := exists_eq_evenWindowMax a (r := r) hm
    rw [Finset.mem_Icc] at hk
    by_cases hkr : r + 1 ≤ k
    · rw [← hkeq]; exact le_evenWindowMax a hm (Finset.mem_Icc.mpr ⟨hkr, by omega⟩) hke
    · obtain ⟨j, hj, hjo, hjeq⟩ := exists_eq_oddWindowMax a (r := r) hm
      rw [Finset.mem_Icc] at hj
      have hj_ne : j ≠ r :=
        fun h ↦ Nat.not_odd_iff_even.mpr (h ▸ (show k = r by omega) ▸ hke) hjo
      rw [hcur, ← hjeq, hnext]
      exact le_oddWindowMax a hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hjo

/-- Every `(m, ∞)`-sequence has constant even window maximum across all starting indices `r`. -/
theorem IsMInftySeq.windowMax_eq_const {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (hm : 1 ≤ m := ha.one_le) :
    ∀ r : ℕ, evenWindowMax a r m hm = evenWindowMax a 0 m hm := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih => exact (ha.windowMax_succ hm r).trans ih

/-- Every `(m, ∞)`-sequence has constant odd window maximum across all starting indices `r`. -/
theorem IsMInftySeq.oddWindowMax_eq_const {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (hm : 1 ≤ m := ha.one_le) :
    ∀ r : ℕ, oddWindowMax a r m hm = oddWindowMax a 0 m hm := by
  intro r
  rw [← ha.evenWindowMax_eq_oddWindowMax r hm, ← ha.evenWindowMax_eq_oddWindowMax 0 hm]
  exact ha.windowMax_eq_const hm r

/-- On every window `[r, r + m]` of an `(m, ∞)`-sequence, the odd window maximum equals
`evenWindowMax a 0 m hm`. -/
theorem IsMInftySeq.oddWindowMax_eq_evenWindowMax_zero {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (hm : 1 ≤ m := ha.one_le) (r : ℕ) :
    oddWindowMax a r m hm = evenWindowMax a 0 m hm := by
  rw [← ha.evenWindowMax_eq_oddWindowMax r hm]
  exact ha.windowMax_eq_const hm r

/-- Every term `a k` of an `(m, ∞)`-sequence is bounded above by `evenWindowMax a 0 m hm`. -/
theorem IsMInftySeq.le_windowMax_zero {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (hm : 1 ≤ m := ha.one_le) :
    ∀ k : ℕ, a k ≤ evenWindowMax a 0 m hm := by
  intro k
  have hk_mem : k ∈ Finset.Icc k (k + m) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right k m⟩
  rcases Nat.even_or_odd k with hke | hko
  · rw [← ha.windowMax_eq_const hm k]; exact le_evenWindowMax a hm hk_mem hke
  · rw [← ha.oddWindowMax_eq_evenWindowMax_zero hm k]; exact le_oddWindowMax a hm hk_mem hko

/-- Every `(m, ∞)`-sequence is bounded above. -/
theorem IsMInftySeq.bddAbove {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a) :
    BddAbove (Set.range a) :=
  ⟨evenWindowMax a 0 m ha.one_le, Set.forall_mem_range.mpr (ha.le_windowMax_zero ha.one_le)⟩

/-- The global supremum of an `(m, ∞)`-sequence equals `evenWindowMax a 0 m hm`. -/
theorem IsMInftySeq.iSup_eq_windowMax_zero {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (hm : 1 ≤ m := ha.one_le) :
    ⨆ k : ℕ, a k = evenWindowMax a 0 m hm := by
  apply le_antisymm
  · exact ciSup_le (ha.le_windowMax_zero hm)
  · obtain ⟨k, _, _, hkeq⟩ := exists_eq_evenWindowMax a (r := 0) hm
    rw [← hkeq]; exact le_ciSup ha.bddAbove k

/-- In every window `[r, r + m]`, an `(m, ∞)`-sequence attains `evenWindowMax a 0 m hm` at both
an even index and an odd index. -/
theorem IsMInftySeq.attains_twice {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (hm : 1 ≤ m := ha.one_le) (r : ℕ) :
    ∃ k₁ ∈ Finset.Icc r (r + m), ∃ k₂ ∈ Finset.Icc r (r + m),
      Even k₁ ∧ Odd k₂ ∧
        a k₁ = evenWindowMax a 0 m hm ∧ a k₂ = evenWindowMax a 0 m hm := by
  obtain ⟨k₁, hk₁, hke₁, hk₁eq⟩ := exists_eq_evenWindowMax a (r := r) hm
  obtain ⟨k₂, hk₂, hko₂, hk₂eq⟩ := exists_eq_oddWindowMax a (r := r) hm
  rw [ha.windowMax_eq_const hm r] at hk₁eq
  rw [ha.oddWindowMax_eq_evenWindowMax_zero hm r] at hk₂eq
  exact ⟨k₁, hk₁, k₂, hk₂, hke₁, hko₂, hk₁eq, hk₂eq⟩

/-- In every window `[r, r + m]` of an `(m, ∞)`-sequence, the global maximum is attained at two
distinct indices. -/
theorem IsMInftySeq.attains_max_twice_ne {m : ℕ} {a : ℕ → ℝ} (ha : IsMInftySeq m a)
    (hm : 1 ≤ m := ha.one_le) (r : ℕ) :
    ∃ k₁ ∈ Finset.Icc r (r + m), ∃ k₂ ∈ Finset.Icc r (r + m),
      k₁ ≠ k₂ ∧ a k₁ = evenWindowMax a 0 m hm ∧ a k₂ = evenWindowMax a 0 m hm := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hke₁, hko₂, h1, h2⟩ := ha.attains_twice hm r
  exact ⟨k₁, hk₁, k₂, hk₂, fun h ↦ Nat.not_odd_iff_even.mpr (h ▸ hke₁) hko₂, h1, h2⟩

/-- Every constant real sequence is an `(m, ∞)`-sequence for every `1 ≤ m`. -/
theorem isMInftySeq_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    IsMInftySeq m (fun _ : ℕ ↦ c) := by
  rw [isMInftySeq_iff]
  refine ⟨hm, fun r ↦ ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := odd_filter_icc_nonempty r m hm
    rw [Finset.mem_filter] at hj; exact ⟨j, hj.1, hj.2, le_rfl⟩
  · obtain ⟨k, hk⟩ := even_filter_icc_nonempty r m hm
    rw [Finset.mem_filter] at hk; exact ⟨k, hk.1, hk.2, le_rfl⟩

end GeneralInftySeq

/-! ### `(2, ∞)`-sequences and `(2, ∞)`-isometries -/

section TwoInfty

/-- A real sequence `a : ℕ → ℝ` is a `(2, ∞)`-sequence if and only if `a 0 ≤ a 1` and `a n = a 1`
for every `n ≥ 1`. -/
theorem isMInftySeq_two_iff {a : ℕ → ℝ} :
    IsMInftySeq 2 a ↔ a 0 ≤ a 1 ∧ ∀ n : ℕ, 1 ≤ n → a n = a 1 := by
  rw [isMInftySeq_iff]
  constructor
  · rintro ⟨_, h⟩
    have hstep : ∀ k : ℕ, a k ≤ a (k + 1) ∧ a (k + 2) ≤ a (k + 1) := by
      intro k
      rcases Nat.even_or_odd k with hke | hko
      · have hw : ∀ m ∈ Finset.Icc k (k + 2), Even m → a m ≤ a (k + 1) := fun m hm hme ↦ by
          obtain ⟨j, hj, hjo, hle⟩ := (h k).1 m hm hme
          rw [Finset.mem_Icc] at hj
          have hj1 : j = k + 1 := by
            rcases (by omega : j = k ∨ j = k + 1 ∨ j = k + 2) with rfl | rfl | rfl
            · exact absurd hjo (Nat.not_odd_iff_even.mpr hke)
            · rfl
            · exact absurd hjo (Nat.not_odd_iff_even.mpr (hke.add even_two))
          exact hj1 ▸ hle
        exact ⟨hw k (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hke,
          hw (k + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (hke.add even_two)⟩
      · have hw : ∀ m ∈ Finset.Icc k (k + 2), Odd m → a m ≤ a (k + 1) := fun m hm hmo ↦ by
          obtain ⟨j, hj, hje, hle⟩ := (h k).2 m hm hmo
          rw [Finset.mem_Icc] at hj
          have hj1 : j = k + 1 := by
            rcases (by omega : j = k ∨ j = k + 1 ∨ j = k + 2) with rfl | rfl | rfl
            · exact absurd hje (Nat.not_even_iff_odd.mpr hko)
            · rfl
            · exact absurd hje (Nat.not_even_iff_odd.mpr (hko.add_even even_two))
          exact hj1 ▸ hle
        exact ⟨hw k (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hko,
          hw (k + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (hko.add_even even_two)⟩
    refine ⟨(hstep 0).1, fun n hn ↦ ?_⟩
    induction n with
    | zero => omega
    | succ m ih =>
      rcases m with _ | k
      · rfl
      · exact (le_antisymm (hstep k).2 (hstep (k + 1)).1).trans (ih (by omega))
  · rintro ⟨h01, hconst⟩
    refine ⟨by omega, fun r ↦ ?_⟩
    rcases r with _ | r
    · refine ⟨fun k hk hke ↦ ?_, fun j hj hjo ↦ ?_⟩ <;> rw [Finset.mem_Icc] at *
      · refine ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, odd_one, ?_⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact h01
        · exact absurd odd_one (Nat.not_odd_iff_even.mpr hke)
        · rw [hconst 2 (by omega)]
      · have hj1 : j = 1 := by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · exact absurd hjo (Nat.not_odd_iff_even.mpr Even.zero)
          · rfl
          · exact absurd hjo (Nat.not_odd_iff_even.mpr even_two)
        subst hj1
        exact ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, even_two, by rw [hconst 2 (by omega)]⟩
    · refine ⟨fun k hk _ ↦ ?_, fun j hj _ ↦ ?_⟩ <;> rw [Finset.mem_Icc] at *
      · obtain ⟨j, hj⟩ := odd_filter_icc_nonempty (r + 1) 2 (by omega)
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        exact ⟨j, Finset.mem_Icc.mpr hj.1, hj.2,
          by rw [hconst k (by omega), hconst j (by omega)]⟩
      · obtain ⟨k, hk⟩ := even_filter_icc_nonempty (r + 1) 2 (by omega)
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        exact ⟨k, Finset.mem_Icc.mpr hk.1, hk.2,
          by rw [hconst j (by omega), hconst k (by omega)]⟩

/-- Every binary `(2, ∞)`-sequence is either `(1, 1, 1, ...)`, `(0, 1, 1, ...)`, or
`(0, 0, 0, ...)`. -/
theorem isMInftySeq_two_binary_cases {a : ℕ → Fin 2}
    (ha : IsMInftySeq 2 (fun n ↦ ((a n : ℕ) : ℝ))) :
    a = (fun _ ↦ 1) ∨ a = (fun n ↦ if n = 0 then 0 else 1) ∨ a = (fun _ ↦ 0) := by
  obtain ⟨h01, hconst⟩ := isMInftySeq_two_iff.mp ha
  have hval : ∀ n, 1 ≤ n → a n = a 1 := fun n hn ↦ Fin.ext (by exact_mod_cast hconst n hn)
  have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    match x with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; rfl
  rcases hcases (a 0) with h0 | h0 <;> rcases hcases (a 1) with h1 | h1
  · right; right; exact funext fun n ↦ by
      cases n with | zero => exact h0 | succ k => exact (hval _ (by omega)).trans h1
  · right; left; exact funext fun n ↦ by
      cases n with | zero => exact h0 | succ k => exact (hval _ (by omega)).trans h1
  · exfalso; rw [h0, h1] at h01; norm_num at h01
  · left; exact funext fun n ↦ by
      cases n with | zero => exact h0 | succ k => exact (hval _ (by omega)).trans h1

/-- Every binary `(2, ∞)`-sequence attaining `1` has the form `(1, 1, 1, ...)` or
`(0, 1, 1, ...)`. -/
theorem isMInftySeq_two_binary_eq_one_cases {a : ℕ → Fin 2}
    (ha : IsMInftySeq 2 (fun n ↦ ((a n : ℕ) : ℝ))) (hone : ∃ n : ℕ, a n = 1) :
    a = (fun _ ↦ 1) ∨ a = (fun n ↦ if n = 0 then 0 else 1) := by
  rcases isMInftySeq_two_binary_cases ha with rfl | rfl | rfl
  · left; rfl
  · right; rfl
  · obtain ⟨n, hn⟩ := hone; simp at hn

/-- On any `(2, ∞)`-isometry `T`, `‖T (T x)‖ = ‖T x‖` for all `x`. -/
theorem IsMInftyIsometry.norm_apply_apply_two {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsMInftyIsometry 2 T) (x : X) :
    ‖T (T x)‖ = ‖T x‖ := by
  have hseq := (isMInftyIsometry_iff_isMInftySeq.mp hT x).2
  simpa [pow_two, pow_one, mul_apply_eq_comp] using (isMInftySeq_two_iff.mp hseq).2 2 (by omega)

/-- A `(2, ∞)`-isometry preserves the norm of every vector in its range. -/
theorem IsMInftyIsometry.norm_eq_on_range_two {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsMInftyIsometry 2 T) :
    ∀ y ∈ Set.range T, ‖T y‖ = ‖y‖ := by
  rintro y ⟨x, rfl⟩
  exact hT.norm_apply_apply_two x

/-- A `(2, ∞)`-isometry is an isometry on its range (`‖T y₁ - T y₂‖ = ‖y₁ - y₂‖`). -/
theorem isometry_on_range_of_isMInftyIsometry_two {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsMInftyIsometry 2 T) :
    ∀ y₁ ∈ Set.range T, ∀ y₂ ∈ Set.range T, ‖T y₁ - T y₂‖ = ‖y₁ - y₂‖ := by
  rintro y₁ ⟨x₁, rfl⟩ y₂ ⟨x₂, rfl⟩
  rw [← T.map_sub, ← T.map_sub]
  exact hT.norm_apply_apply_two (x₁ - x₂)

/-- Restriction of a `(2, ∞)`-isometry to its range is a metric `Isometry`. -/
theorem isometry_restrict_range_of_isMInftyIsometry_two {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsMInftyIsometry 2 T) :
    Isometry (fun y : Set.range T ↦ T y) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact isometry_on_range_of_isMInftyIsometry_two hT y₁.1 y₁.2 y₂.1 y₂.2

/-- Every regular subsequence `(a (r * n))` of a `(2, ∞)`-sequence is again a
`(2, ∞)`-sequence. -/
theorem IsMInftySeq.regular_subseq_two {a : ℕ → ℝ} (ha : IsMInftySeq 2 a) (r : ℕ) :
    IsMInftySeq 2 (fun n ↦ a (r * n)) := by
  rcases isMInftySeq_two_iff.mp ha with ⟨h01, hconst⟩
  rw [isMInftySeq_two_iff]
  rcases r with _ | r
  · simp
  · constructor
    · rw [mul_zero, mul_one, hconst (r + 1) (by omega)]; exact h01
    · intro n hn
      rw [mul_one, hconst ((r + 1) * n) (by nlinarith), hconst (r + 1) (by omega)]

/-- Every power `T ^ r` (`r : ℕ`) of a `(2, ∞)`-isometry `T` is again a `(2, ∞)`-isometry. -/
theorem IsMInftyIsometry.pow_two {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {T : X →L[𝕜] X} (hT : IsMInftyIsometry 2 T) (r : ℕ) :
    IsMInftyIsometry 2 (T ^ r) := by
  rw [isMInftyIsometry_iff_isMInftySeq] at hT ⊢
  intro x
  refine ⟨by omega, ?_⟩
  have hnorm : (fun n : ℕ ↦ ‖((T ^ r) ^ n) x‖) = fun n : ℕ ↦ ‖(T ^ (r * n)) x‖ := by
    ext n; rw [← pow_mul]
  rw [hnorm]
  exact (hT x).2.regular_subseq_two r

end TwoInfty

/-! ### Two-sided `(2m, ∞)`-sequences, left extensions, and `[0,…,0,1,1,…]` -/

section ZSeqAndTail

/-- The `ℕ`-restriction of any two-sided `ℤ`-indexed `(m, ∞)`-sequence is an `ℕ`-indexed
`(m, ∞)`-sequence. -/
theorem IsZInftySeq.nat_restrict {m : ℕ} {a : ℤ → ℝ} (ha : IsZInftySeq m a) :
    IsMInftySeq m (fun n : ℕ ↦ a (n : ℤ)) := by
  rw [isZInftySeq_iff] at ha; rw [isMInftySeq_iff]
  refine ⟨ha.1, fun r ↦ ⟨fun k hk hke ↦ ?_, fun j hj hjo ↦ ?_⟩⟩ <;> rw [Finset.mem_Icc] at *
  · obtain ⟨j, hjr, hjm, hjo, hle⟩ :=
      (ha.2 (r : ℤ)).1 (k : ℤ) (by omega) (by omega) (by rw [Int.even_natCast]; exact hke)
    have hj0 : 0 ≤ j := by omega
    exact ⟨j.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [← Int.odd_natCast, Int.toNat_of_nonneg hj0]; exact hjo,
      by simpa [Int.toNat_of_nonneg hj0] using hle⟩
  · obtain ⟨k, hkr, hkm, hke, hle⟩ :=
      (ha.2 (r : ℤ)).2 (j : ℤ) (by omega) (by omega) (by rw [Int.odd_natCast]; exact hjo)
    have hk0 : 0 ≤ k := by omega
    exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [← Int.even_natCast, Int.toNat_of_nonneg hk0]; exact hke,
      by simpa [Int.toNat_of_nonneg hk0] using hle⟩

/-- Every two-sided `ℤ`-indexed `(2 * m, ∞)`-sequence (`1 ≤ m`) is a two-sided
`(2 * m - 1, ∞)`-sequence. -/
theorem IsZInftySeq.to_pred_of_even_z {m : ℕ} {a : ℤ → ℝ} (hm : 1 ≤ m)
    (ha : IsZInftySeq (2 * m) a) :
    IsZInftySeq (2 * m - 1) a := by
  rw [isZInftySeq_iff] at ha ⊢
  refine ⟨by omega, fun r ↦ ?_⟩
  rw [show ((2 * m - 1 : ℕ) : ℤ) = (2 * m : ℤ) - 1 by omega]
  refine ⟨fun k hkr hkm hke ↦ ?_, fun j hjr hjm hjo ↦ ?_⟩
  · rcases Int.even_or_odd r with hre | hro
    · obtain ⟨j, hjr, hjm, hjo, hle⟩ := (ha.2 r).1 k hkr (by omega) hke
      have : j ≠ r + ((2 * m : ℕ) : ℤ) :=
        fun h ↦ Int.not_odd_iff_even.mpr (hre.add (by simp)) (h ▸ hjo)
      exact ⟨j, hjr, by omega, hjo, hle⟩
    · obtain ⟨j, hjr, hjm, hjo, hle⟩ := (ha.2 (r - 1)).1 k (by omega) (by omega) hke
      have : j ≠ r - 1 := fun h ↦ Int.not_odd_iff_even.mpr (hro.sub_odd odd_one) (h ▸ hjo)
      exact ⟨j, by omega, by omega, hjo, hle⟩
  · rcases Int.even_or_odd r with hre | hro
    · obtain ⟨k, hkr, hkm, hke, hle⟩ := (ha.2 (r - 1)).2 j (by omega) (by omega) hjo
      have : k ≠ r - 1 := fun h ↦ Int.not_odd_iff_even.mpr (h ▸ hke) (hre.sub_odd odd_one)
      exact ⟨k, by omega, by omega, hke, hle⟩
    · obtain ⟨k, hkr, hkm, hke, hle⟩ := (ha.2 r).2 j hjr (by omega) hjo
      have : k ≠ r + ((2 * m : ℕ) : ℤ) :=
        fun h ↦ Int.not_odd_iff_even.mpr (h ▸ hke) (hro.add_even (by simp))
      exact ⟨k, hkr, by omega, hke, hle⟩

/-- A two-sided `ℤ`-indexed `(2 * m, ∞)`-sequence (`1 ≤ m`) is a two-sided
`(2 * m - 1, ∞)`-sequence, and its `ℕ`-restriction is an `ℕ`-indexed `(2 * m - 1, ∞)`-sequence.
-/
theorem IsZInftySeq.to_pred_of_even {m : ℕ} {a : ℤ → ℝ} (hm : 1 ≤ m)
    (ha : IsZInftySeq (2 * m) a) :
    IsZInftySeq (2 * m - 1) a ∧ IsMInftySeq (2 * m - 1) (fun n : ℕ ↦ a (n : ℤ)) :=
  let h := ha.to_pred_of_even_z hm
  ⟨h, h.nat_restrict⟩

/-- Every `ℕ`-restriction of a two-sided `(4, ∞)`-sequence is a `(3, ∞)`-sequence. -/
theorem IsZInftySeq.four_to_three {a : ℤ → ℝ} (ha : IsZInftySeq 4 a) :
    IsMInftySeq 3 (fun n : ℕ ↦ a (n : ℤ)) :=
  (ha.to_pred_of_even (m := 2) (by omega)).2

/-- Every invertible `(m, ∞)`-isometry with `m` even is an `(m - 1, ∞)`-isometry. -/
theorem IsMInftyIsometry.pred_of_even_inv {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {T : X →L[𝕜] X} (hT : IsMInftyIsometry m T)
    (u : (X →L[𝕜] X)ˣ) (hu : (u : X →L[𝕜] X) = T) (hm : Even m) :
    IsMInftyIsometry (m - 1) T := by
  have hm1 : 1 ≤ m := hT.1
  rcases hm with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  rw [show k + k = 2 * k by omega] at hT ⊢
  rw [isMInftyIsometry_iff_isMInftySeq]
  intro x
  let a : ℤ → ℝ := fun z ↦ ‖((u ^ z : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) x‖
  have ha_z : IsZInftySeq (2 * k) a := by
    rw [isZInftySeq_iff]
    refine ⟨by omega, fun r ↦ ?_⟩
    let y : X := ((u ^ r : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) x
    have hy : ∀ d : ℕ, a (r + d) = ‖(T ^ d) y‖ := fun d ↦ by
      dsimp only [a, y]
      rw [add_comm r (d : ℤ), zpow_add, zpow_natCast, Units.val_mul, mul_apply_eq_comp,
        Units.val_pow_eq_pow_val, hu]
    have hTy := (isMInftyIsometry_iff.mp hT).2 y
    constructor
    · intro i hir him ⟨ci, hci⟩
      have hd_le : (i - r).toNat ≤ 2 * k := by omega
      have hd_mem : (i - r).toNat ∈ Finset.Icc 0 (2 * k) :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd_le⟩
      have hir_eq : i = r + ((i - r).toNat : ℤ) := by omega
      rcases Int.even_or_odd r with ⟨cr, hcr⟩ | ⟨cr, hcr⟩
      · obtain ⟨j, hj, ⟨cj, hcj⟩, hle⟩ := hTy.1 (i - r).toNat hd_mem ⟨(ci - cr).toNat, by omega⟩
        rw [Finset.mem_Icc] at hj
        refine ⟨r + (j : ℤ), by omega, by omega, ⟨cr + cj, by omega⟩, ?_⟩
        rw [hir_eq, hy (i - r).toNat, hy j]; exact hle
      · obtain ⟨j, hj, ⟨cj, hcj⟩, hle⟩ :=
          hTy.2 (i - r).toNat hd_mem ⟨(ci - cr - 1).toNat, by omega⟩
        rw [Finset.mem_Icc] at hj
        refine ⟨r + (j : ℤ), by omega, by omega, ⟨cr + cj, by omega⟩, ?_⟩
        rw [hir_eq, hy (i - r).toNat, hy j]; exact hle
    · intro i hir him ⟨ci, hci⟩
      have hd_le : (i - r).toNat ≤ 2 * k := by omega
      have hd_mem : (i - r).toNat ∈ Finset.Icc 0 (2 * k) :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd_le⟩
      have hir_eq : i = r + ((i - r).toNat : ℤ) := by omega
      rcases Int.even_or_odd r with ⟨cr, hcr⟩ | ⟨cr, hcr⟩
      · obtain ⟨j, hj, ⟨cj, hcj⟩, hle⟩ := hTy.2 (i - r).toNat hd_mem ⟨(ci - cr).toNat, by omega⟩
        rw [Finset.mem_Icc] at hj
        refine ⟨r + (j : ℤ), by omega, by omega, ⟨cr + cj, by omega⟩, ?_⟩
        rw [hir_eq, hy (i - r).toNat, hy j]; exact hle
      · obtain ⟨j, hj, ⟨cj, hcj⟩, hle⟩ := hTy.1 (i - r).toNat hd_mem ⟨(ci - cr).toNat, by omega⟩
        rw [Finset.mem_Icc] at hj
        refine ⟨r + (j : ℤ), by omega, by omega, ⟨cr + cj + 1, by omega⟩, ?_⟩
        rw [hir_eq, hy (i - r).toNat, hy j]; exact hle
  refine ⟨by omega, ?_⟩
  have hnat := (ha_z.to_pred_of_even hk).2
  have heq : (fun n : ℕ ↦ a (n : ℤ)) = fun n : ℕ ↦ ‖(T ^ n) x‖ := funext fun n ↦ by
    simp [a, hu]
  rwa [heq] at hnat

private lemma isZInftySeq_extend_left_aux {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : IsMInftySeq (2 * m - 1) a) :
    IsZInftySeq (2 * m)
      (fun z : ℤ ↦ if 0 ≤ z then a z.toNat else evenWindowMax a 0 (2 * m - 1) (by omega)) := by
  have hm' : 1 ≤ 2 * m - 1 := by omega
  let M : ℝ := evenWindowMax a 0 (2 * m - 1) hm'
  let b : ℤ → ℝ := fun z ↦ if 0 ≤ z then a z.toNat else M
  have hb_le : ∀ z : ℤ, b z ≤ M := fun z ↦ by
    dsimp only [b]; split_ifs
    · exact ha.le_windowMax_zero hm' z.toNat
    · exact le_rfl
  rw [isZInftySeq_iff]
  refine ⟨by omega, fun r ↦ ?_⟩
  by_cases hr0 : 0 ≤ r
  · obtain ⟨k₁, hk₁, k₂, hk₂, hke₁, hko₂, hk₁eq, hk₂eq⟩ := ha.attains_twice hm' r.toNat
    rw [Finset.mem_Icc] at hk₁ hk₂
    exact ⟨fun k _ _ _ ↦ ⟨(k₂ : ℤ), by omega, by omega, by rw [Int.odd_natCast]; exact hko₂,
        (hb_le k).trans_eq (by simpa [b, M, Int.toNat_natCast] using hk₂eq.symm)⟩,
      fun j _ _ _ ↦ ⟨(k₁ : ℤ), by omega, by omega, by rw [Int.even_natCast]; exact hke₁,
        (hb_le j).trans_eq (by simpa [b, M, Int.toNat_natCast] using hk₁eq.symm)⟩⟩
  · by_cases hr1 : r = -1
    · subst hr1
      obtain ⟨k₁, hk₁, _, _, hke₁, _, hk₁eq, _⟩ := ha.attains_twice hm' 0
      rw [Finset.mem_Icc] at hk₁
      have hb_neg : M = b (-1) := (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
      exact ⟨fun k _ _ _ ↦ ⟨-1, le_rfl, by omega, ⟨-1, by omega⟩, (hb_le k).trans_eq hb_neg⟩,
        fun j _ _ _ ↦ ⟨(k₁ : ℤ), by omega, by omega, by rw [Int.even_natCast]; exact hke₁,
          (hb_le j).trans_eq (by simpa [b, M, Int.toNat_natCast] using hk₁eq.symm)⟩⟩
    · have hb0 : M = b r := (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
      have hb1 : M = b (r + 1) := (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
      rcases Int.even_or_odd r with hre | hro
      · exact ⟨fun k _ _ _ ↦ ⟨r + 1, by omega, by omega, hre.add_odd odd_one,
            (hb_le k).trans_eq hb1⟩,
          fun j _ _ _ ↦ ⟨r, le_rfl, by omega, hre, (hb_le j).trans_eq hb0⟩⟩
      · exact ⟨fun k _ _ _ ↦ ⟨r, le_rfl, by omega, hro, (hb_le k).trans_eq hb0⟩,
          fun j _ _ _ ↦ ⟨r + 1, by omega, by omega, hro.add_odd odd_one,
            (hb_le j).trans_eq hb1⟩⟩

/-- Every `ℕ`-indexed `(2 * m - 1, ∞)`-sequence (`1 ≤ m`) extends to a `ℤ`-indexed
`(2 * m, ∞)`-sequence. -/
theorem IsMInftySeq.extend_left_to_even_z {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : IsMInftySeq (2 * m - 1) a) :
    ∃ b : ℤ → ℝ, IsZInftySeq (2 * m) b ∧ ∀ n : ℕ, b (n : ℤ) = a n :=
  ⟨fun z ↦ if 0 ≤ z then a z.toNat else evenWindowMax a 0 (2 * m - 1) (by omega),
    isZInftySeq_extend_left_aux hm ha, fun n ↦ by simp⟩

/-- An `ℕ`-indexed sequence (`1 ≤ m`) is a `(2 * m - 1, ∞)`-sequence if and only if it is the
`ℕ`-restriction of a two-sided `ℤ`-indexed `(2 * m, ∞)`-sequence. -/
theorem isMInftySeq_odd_iff_exists_isZInftySeq_even {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} :
    IsMInftySeq (2 * m - 1) a ↔
      ∃ b : ℤ → ℝ, IsZInftySeq (2 * m) b ∧ ∀ n : ℕ, b (n : ℤ) = a n := by
  refine ⟨fun ha ↦ ha.extend_left_to_even_z hm, ?_⟩
  rintro ⟨b, hb, hba⟩
  simpa [funext hba] using (hb.to_pred_of_even hm).2

/-- An `ℕ`-indexed sequence is a `(3, ∞)`-sequence if and only if it extends to the left to a
`ℤ`-indexed `(4, ∞)`-sequence. -/
theorem isZInftySeq_four_nat_restrict_iff {a : ℕ → ℝ} :
    IsMInftySeq 3 a ↔ ∃ b : ℤ → ℝ, IsZInftySeq 4 b ∧ ∀ n : ℕ, b (n : ℤ) = a n :=
  isMInftySeq_odd_iff_exists_isZInftySeq_even (m := 2) (by omega)

/-- Binary specialization: a binary sequence `a : ℕ → Fin 2` is a `(3, ∞)`-sequence if and only
if it is the `ℕ`-restriction of a `ℤ`-indexed binary `(4, ∞)`-sequence. -/
theorem isZInftySeq_four_binary_nat_restrict_iff {a : ℕ → Fin 2} :
    IsMInftySeq 3 (fun n ↦ ((a n : ℕ) : ℝ)) ↔
      ∃ b : ℤ → Fin 2, IsZInftySeq 4 (fun z ↦ ((b z : ℕ) : ℝ)) ∧ ∀ n : ℕ, b (n : ℤ) = a n := by
  classical
  constructor
  · intro ha
    by_cases hone : ∃ n : ℕ, a n = 1
    · obtain ⟨n₀, hn₀⟩ := hone
      have hmax : evenWindowMax (fun n ↦ ((a n : ℕ) : ℝ)) 0 3 (by omega) = 1 := by
        refine le_antisymm ?_ (by simpa [hn₀] using ha.le_windowMax_zero (by omega) n₀)
        rw [evenWindowMax_le_iff]
        exact fun k _ _ ↦ by exact_mod_cast Nat.lt_succ_iff.mp (a k).isLt
      refine ⟨fun z ↦ if 0 ≤ z then a z.toNat else 1, ?_, fun n ↦ by simp⟩
      have hz := isZInftySeq_extend_left_aux (m := 2) (by omega) ha
      rw [hmax] at hz
      have heq : (fun z : ℤ ↦ (((if 0 ≤ z then a z.toNat else 1 : Fin 2) : ℕ) : ℝ)) =
          fun z : ℤ ↦ if 0 ≤ z then ((a z.toNat : ℕ) : ℝ) else 1 :=
        funext fun z ↦ by split_ifs <;> simp
      rwa [heq]
    · have ha0 : ∀ n : ℕ, a n = 0 := fun n ↦ by
        match h : a n with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact False.elim (hone ⟨n, h⟩)
      refine ⟨fun _ ↦ 0, ⟨by omega, fun r ↦ ?_⟩, fun n ↦ (ha0 n).symm⟩
      rcases Int.even_or_odd r with hre | hro
      · exact ⟨fun _ _ _ _ ↦ ⟨r + 1, by omega, by omega, hre.add_odd odd_one, le_rfl⟩,
          fun _ _ _ _ ↦ ⟨r, le_rfl, by omega, hre, le_rfl⟩⟩
      · exact ⟨fun _ _ _ _ ↦ ⟨r, le_rfl, by omega, hro, le_rfl⟩,
          fun _ _ _ _ ↦ ⟨r + 1, by omega, by omega, hro.add_odd odd_one, le_rfl⟩⟩
  · rintro ⟨b, hb, hba⟩
    have heq : (fun n : ℕ ↦ ((b (n : ℤ) : ℕ) : ℝ)) = fun n ↦ ((a n : ℕ) : ℝ) :=
      funext fun n ↦ congrArg (fun x : Fin 2 ↦ ((x : ℕ) : ℝ)) (hba n)
    simpa [heq] using hb.four_to_three

/-- The binary sequence `(0, 0, 0, 1, 1, 0, 0, 1, 1, ...)` corresponding to the graph cycle
`P0 → P1 → P5 → P14 → P10 → P1 → ...` for `(4, ∞)`-sequences. -/
@[expose]
def fourNotThreeSeq (n : ℕ) : Fin 2 :=
  if n = 0 then 0 else if n % 4 = 0 ∨ n % 4 = 3 then 1 else 0

/-- Definitional unfolding equation for `fourNotThreeSeq`. -/
theorem fourNotThreeSeq_def :
    fourNotThreeSeq =
      fun n : ℕ ↦ if n = 0 then (0 : Fin 2) else if n % 4 = 0 ∨ n % 4 = 3 then 1 else 0 :=
  rfl

/-- Evaluation formula for `fourNotThreeSeq`. -/
@[simp]
theorem fourNotThreeSeq_apply (n : ℕ) :
    fourNotThreeSeq n = if n = 0 then 0 else if n % 4 = 0 ∨ n % 4 = 3 then 1 else 0 :=
  rfl

/-- `fourNotThreeSeq` is a `(4, ∞)`-sequence. -/
theorem isMInftySeq_four_fourNotThreeSeq :
    IsMInftySeq 4 (fun n ↦ ((fourNotThreeSeq n : ℕ) : ℝ)) := by
  rw [isMInftySeq_iff]
  refine ⟨by omega, fun r ↦ ?_⟩
  let t : ℕ := r + (4 - r % 4)
  have ht_val : fourNotThreeSeq t = 1 := by
    simp [fourNotThreeSeq, show t ≠ 0 by omega, show t % 4 = 0 by omega]
  have ht1_val : fourNotThreeSeq (t - 1) = 1 := by
    simp [fourNotThreeSeq, show t - 1 ≠ 0 by omega, show (t - 1) % 4 = 3 by omega]
  have hle1 : ∀ n : ℕ, ((fourNotThreeSeq n : ℕ) : ℝ) ≤ 1 := fun n ↦ by
    exact_mod_cast Nat.lt_succ_iff.mp (fourNotThreeSeq n).isLt
  refine ⟨fun k _ _ ↦ ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.odd_iff.mpr (by omega), by rw [ht1_val]; simpa using hle1 k⟩,
    fun j _ _ ↦ ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.even_iff.mpr (by omega), by rw [ht_val]; simpa using hle1 j⟩⟩

/-- `fourNotThreeSeq` fails to be a `(3, ∞)`-sequence on the initial window `[0, 3]`. -/
theorem not_isMInftySeq_three_fourNotThreeSeq :
    ¬ IsMInftySeq 3 (fun n ↦ ((fourNotThreeSeq n : ℕ) : ℝ)) := by
  intro h
  obtain ⟨_, hwin⟩ := isMInftySeq_iff.mp h
  obtain ⟨k, hk, hke, hle⟩ :=
    (hwin 0).2 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ⟨1, by omega⟩
  rw [Finset.mem_Icc] at hk
  rcases k with _ | _ | _ | _
  · norm_num at hle
  · exact Nat.not_odd_iff_even.mpr hke odd_one
  · norm_num at hle
  · exact Nat.not_odd_iff_even.mpr hke (Nat.odd_iff.mpr (by omega))

/-- One-sided `(4, ∞)`-sequences need not be `(3, ∞)`-sequences. -/
theorem exists_isMInftySeq_four_not_three :
    ∃ a : ℕ → ℝ, IsMInftySeq 4 a ∧ ¬ IsMInftySeq 3 a :=
  ⟨fun n ↦ ((fourNotThreeSeq n : ℕ) : ℝ),
    isMInftySeq_four_fourNotThreeSeq, not_isMInftySeq_three_fourNotThreeSeq⟩

/-- Any sequence bounded above by `M` that equals `M` from index `m - 1` onward is an
`(m, ∞)`-sequence (`1 ≤ m`). -/
theorem isMInftySeq_of_le_of_const_tail {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} {M : ℝ}
    (hle : ∀ n : ℕ, a n ≤ M) (htail : ∀ n : ℕ, m - 1 ≤ n → a n = M) :
    IsMInftySeq m a := by
  rw [isMInftySeq_iff]
  refine ⟨hm, fun r ↦ ?_⟩
  rcases Nat.even_or_odd (r + m) with hre | hro
  · have hodd : Odd (r + m - 1) := by rcases hre with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
    exact ⟨fun k _ _ ↦ ⟨r + m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hodd,
        by rw [htail (r + m - 1) (by omega)]; exact hle k⟩,
      fun j _ _ ↦ ⟨r + m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hre,
        by rw [htail (r + m) (by omega)]; exact hle j⟩⟩
  · have hev : Even (r + m - 1) := by rcases hro with ⟨t, ht⟩; exact ⟨t, by omega⟩
    exact ⟨fun k _ _ ↦ ⟨r + m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hro,
        by rw [htail (r + m) (by omega)]; exact hle k⟩,
      fun j _ _ ↦ ⟨r + m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hev,
        by rw [htail (r + m - 1) (by omega)]; exact hle j⟩⟩

/-- The sequence `(0, ..., 0, 1, 1, 1, ...)` with `m - 1` leading zeros (`1 ≤ m`) is an
`(m, ∞)`-sequence. -/
theorem isMInftySeq_zero_one_tail {m : ℕ} (hm : 1 ≤ m) :
    IsMInftySeq m (fun n : ℕ ↦ if n < m - 1 then (0 : ℝ) else 1) :=
  isMInftySeq_of_le_of_const_tail hm (M := 1)
    (fun n ↦ by split_ifs <;> norm_num) (fun n hn ↦ by simp [show ¬ n < m - 1 by omega])

/-- Any subsequence (indexed by a strictly increasing `f : ℕ → ℕ`) of `(0, ..., 0, 1, 1, ...)`
with `m - 1` leading zeros (`1 ≤ m`) is again an `(m, ∞)`-sequence. -/
theorem IsMInftySeq.subseq_zero_one {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℕ} (hf : StrictMono f) :
    IsMInftySeq m (fun n : ℕ ↦ if f n < m - 1 then (0 : ℝ) else 1) := by
  refine isMInftySeq_of_le_of_const_tail hm (M := 1)
    (fun n ↦ by split_ifs <;> norm_num) (fun n hn ↦ ?_)
  have hle : n ≤ f n := hf.id_le n
  simp [show ¬ f n < m - 1 by omega]

/-- Every regular subsequence `(n ↦ a (k * n))` of `(0, ..., 0, 1, 1, ...)` (`1 ≤ m`) is again
an `(m, ∞)`-sequence, for every `k : ℕ`. -/
theorem IsMInftySeq.regular_subseq_zero_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    IsMInftySeq m (fun n : ℕ ↦ if k * n < m - 1 then (0 : ℝ) else 1) := by
  rcases k with _ | k
  · simp only [zero_mul]; exact isMInftySeq_const hm _
  · exact IsMInftySeq.subseq_zero_one hm fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab (by omega)

/-- Sharp order for regular subsequences (`1 ≤ k`) of `(0, ..., 0, 1, 1, ...)` with `m - 1`
leading zeros (`2 ≤ m`): the regular subsequence `n ↦ a (k * n)` is a
`((m - 2) / k + 2, ∞)`-sequence. -/
theorem IsMInftySeq.regular_subseq_zero_one_order {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    IsMInftySeq ((m - 2) / k + 2) (fun n : ℕ ↦ if k * n < m - 1 then (0 : ℝ) else 1) := by
  refine isMInftySeq_of_le_of_const_tail (Nat.le_add_left 1 _) (M := 1)
    (fun n ↦ by split_ifs <;> norm_num) (fun n hn ↦ ?_)
  have hlt : (m - 2) / k < n := Nat.lt_of_succ_le (by simpa using hn)
  have hmul : m - 2 < n * k := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp hlt
  simp [show ¬ k * n < m - 1 by rw [mul_comm]; omega]

private lemma norm_tail_of_stabilizes {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {m : ℕ} (hm : 2 ≤ m) {T : X →L[𝕜] X}
    (hstab : ∀ x : X,
      ‖(T ^ m) x‖ = ‖(T ^ (m - 1)) x‖ ∧ ∀ ℓ : ℕ, ℓ < m - 1 → ‖(T ^ ℓ) x‖ ≤ ‖(T ^ m) x‖)
    (x : X) {n : ℕ} (hn : m - 1 ≤ n) :
    ‖(T ^ n) x‖ = ‖(T ^ (m - 1)) x‖ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : (T ^ (m - 1 + (t + 1))) x = (T ^ m) ((T ^ t) x) := by
      rw [← mul_apply_eq_comp, ← pow_add]; congr 2; omega
    have h2 : (T ^ (m - 1 + t)) x = (T ^ (m - 1)) ((T ^ t) x) := by
      rw [← mul_apply_eq_comp, ← pow_add]
    rw [h1, (hstab ((T ^ t) x)).1, ← h2]
    exact ih (by omega)

private lemma norm_le_of_stabilizes {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {m : ℕ} (hm : 2 ≤ m) {T : X →L[𝕜] X}
    (hstab : ∀ x : X,
      ‖(T ^ m) x‖ = ‖(T ^ (m - 1)) x‖ ∧ ∀ ℓ : ℕ, ℓ < m - 1 → ‖(T ^ ℓ) x‖ ≤ ‖(T ^ m) x‖)
    (x : X) (n : ℕ) :
    ‖(T ^ n) x‖ ≤ ‖(T ^ (m - 1)) x‖ := by
  by_cases hn : n < m - 1
  · have h := (hstab x).2 n hn; rwa [(hstab x).1] at h
  · exact (norm_tail_of_stabilizes hm hstab x (by omega)).le

/-- Sharp repaired order for the tail-stabilizing power proposition: under the stabilization
hypothesis with `1 ≤ k`, `T ^ k` is an `((m - 2) / k + 2, ∞)`-isometry. -/
theorem IsMInftyIsometry.pow_of_norm_stabilizes_order {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    {T : X →L[𝕜] X}
    (hstab : ∀ x : X,
      ‖(T ^ m) x‖ = ‖(T ^ (m - 1)) x‖ ∧ ∀ ℓ : ℕ, ℓ < m - 1 → ‖(T ^ ℓ) x‖ ≤ ‖(T ^ m) x‖) :
    IsMInftyIsometry ((m - 2) / k + 2) (T ^ k) := by
  rw [isMInftyIsometry_iff_isMInftySeq]
  intro x
  refine ⟨Nat.le_add_left 1 _, ?_⟩
  have hnorm : (fun n : ℕ ↦ ‖((T ^ k) ^ n) x‖) = fun n : ℕ ↦ ‖(T ^ (k * n)) x‖ := by
    ext n; rw [← pow_mul]
  rw [hnorm]
  refine isMInftySeq_of_le_of_const_tail (Nat.le_add_left 1 _) (M := ‖(T ^ (m - 1)) x‖)
    (fun n ↦ norm_le_of_stabilizes hm hstab x (k * n)) (fun n hn ↦ ?_)
  have hlt : (m - 2) / k < n := Nat.lt_of_succ_le (by simpa using hn)
  have hmul : m - 2 < n * k := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp hlt
  exact norm_tail_of_stabilizes hm hstab x (by rw [mul_comm]; omega)

/-- For `2 ≤ m` and `1 ≤ k`, the sharp stabilized power order `(m - 2) / k + 2` never exceeds
`m`. -/
theorem stabilizedPowOrder_le {m k : ℕ} (hm : 2 ≤ m) (_hk : 1 ≤ k) :
    (m - 2) / k + 2 ≤ m := by
  have h := Nat.div_le_self (m - 2) k; omega

/-- If `T` satisfies `‖(T ^ m) x‖ = ‖(T ^ (m - 1)) x‖` and `‖(T ^ ℓ) x‖ ≤ ‖(T ^ m) x‖` for all
`ℓ < m - 1` and all `x` (`2 ≤ m`), then every power `T ^ k` is an `(m, ∞)`-isometry. -/
theorem IsMInftyIsometry.pow_of_norm_stabilizes {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {m : ℕ} (hm : 2 ≤ m) {T : X →L[𝕜] X}
    (hstab : ∀ x : X,
      ‖(T ^ m) x‖ = ‖(T ^ (m - 1)) x‖ ∧ ∀ ℓ : ℕ, ℓ < m - 1 → ‖(T ^ ℓ) x‖ ≤ ‖(T ^ m) x‖)
    (k : ℕ) :
    IsMInftyIsometry m (T ^ k) := by
  rcases k with _ | k
  · rw [pow_zero, isMInftyIsometry_iff_isMInftySeq]
    exact fun x ↦ ⟨by omega, by simpa using isMInftySeq_const (by omega) ‖x‖⟩
  · have h := IsMInftyIsometry.pow_of_norm_stabilizes_order hm (by omega : 1 ≤ k + 1) hstab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (stabilizedPowOrder_le hm (by omega : 1 ≤ k + 1))
    rw [hd]; clear hd
    induction d with | zero => simpa using h | succ d ih => exact ih.succ

/-- For `2 ≤ m` and `1 ≤ k`, `(m - 2) / k + 2 = ⌈m / k⌉₊` if and only if `k ∣ m - 1`,
characterizing when the ceiling order bound holds. -/
theorem stabilizedPowOrder_eq_ceil_iff {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (m - 2) / k + 2 = Nat.ceil ((m : ℝ) / k) ↔ k ∣ m - 1 := by
  rw [Nat.ceil_div_eq_add_sub_one_div (K := ℝ) m k,
    show m + k - 1 = (m - 1) + k by omega, Nat.add_div_right (m - 1) (by omega),
    Nat.dvd_iff_mod_eq_zero]
  set q := (m - 1) / k; set r := (m - 1) % k
  have hdiv : k * q + r = m - 1 := Nat.div_add_mod (m - 1) k
  have hrlt : r < k := Nat.mod_lt (m - 1) (by omega)
  by_cases hr0 : r = 0
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hqz ↦ by
      rw [hqz, hr0, mul_zero, zero_add] at hdiv; omega
    have hkq : k * q = k * (q - 1) + k := by rw [← mul_add_one, Nat.sub_add_cancel hq1]
    have hq2 : (m - 2) / k = q - 1 := by
      rw [show m - 2 = k * (q - 1) + (k - 1) by omega, Nat.mul_add_div (by omega : 0 < k),
        Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
    simp [hr0, hq2, show q - 1 + 2 = q + 1 by omega]
  · have hq2 : (m - 2) / k = q := by
      rw [show m - 2 = k * q + (r - 1) by omega, Nat.mul_add_div (by omega : 0 < k),
        Nat.div_eq_of_lt (by omega : r - 1 < k), add_zero]
    simp [hr0, hq2]

/-- When `k ∣ m - 1` (`2 ≤ m`, `1 ≤ k`), the strengthened `⌈m / k⌉₊`-isometry conclusion holds
under the norm-stabilization hypothesis. -/
theorem IsMInftyIsometry.pow_of_norm_stabilizes_ceil {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hdvd : k ∣ m - 1) {T : X →L[𝕜] X}
    (hstab : ∀ x : X,
      ‖(T ^ m) x‖ = ‖(T ^ (m - 1)) x‖ ∧ ∀ ℓ : ℕ, ℓ < m - 1 → ‖(T ^ ℓ) x‖ ≤ ‖(T ^ m) x‖) :
    IsMInftyIsometry (Nat.ceil ((m : ℝ) / k)) (T ^ k) := by
  rw [← (stabilizedPowOrder_eq_ceil_iff hm hk).mpr hdvd]
  exact IsMInftyIsometry.pow_of_norm_stabilizes_order hm hk hstab

end ZSeqAndTail

/-! ### Counterexample for powers of `(m, ∞)`-isometries -/

section CorFailOperator

/-- The cyclic coordinate-shift operator `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃, x₀)` on
`Fin 4 → ℝ`. -/
@[expose]
def cyclicShift4 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) where
  toFun x i := x (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (i + 1)

/-- Coordinate action of `cyclicShift4`. -/
@[simp]
theorem cyclicShift4_apply (x : Fin 4 → ℝ) (i : Fin 4) : cyclicShift4 x i = x (i + 1) := rfl

/-- The diagonal scaling equivalence `(x₀, x₁, x₂, x₃) ↦ (2x₀, 2x₁, x₂, x₃)` on `Fin 4 → ℝ`,
whose pullback norm `‖weightDiag4 x‖` is `max (2|x₀|, 2|x₁|, |x₂|, |x₃|)`. -/
@[expose]
noncomputable def weightDiag4 : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) where
  toFun x i := if i.1 < 2 then 2 * x i else x i
  invFun y i := if i.1 < 2 then y i / 2 else y i
  left_inv x := by ext i; dsimp only; split_ifs <;> ring
  right_inv y := by ext i; dsimp only; split_ifs <;> ring
  map_add' x y := by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  continuous_toFun := continuous_pi fun i ↦ by split_ifs <;> continuity
  continuous_invFun := continuous_pi fun i ↦ by split_ifs <;> continuity

/-- Forward coordinate evaluation of `weightDiag4`. -/
@[simp]
theorem weightDiag4_apply (x : Fin 4 → ℝ) (i : Fin 4) :
    weightDiag4 x i = if i.1 < 2 then 2 * x i else x i := rfl

/-- Inverse coordinate evaluation of `weightDiag4.symm`. -/
@[simp]
theorem weightDiag4_symm_apply (y : Fin 4 → ℝ) (i : Fin 4) :
    weightDiag4.symm y i = if i.1 < 2 then y i / 2 else y i := rfl

/-- The weighted cyclic shift `(x₀, x₁, x₂, x₃) ↦ (x₁, 2x₂, x₃, x₀ / 2)` on `Fin 4 → ℝ`,
conjugate via `weightDiag4` to `cyclicShift4` under the weighted norm. -/
@[expose]
noncomputable def cyclicWeightedCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) where
  toFun x i :=
    match i with | ⟨0, _⟩ => x 1 | ⟨1, _⟩ => 2 * x 2 | ⟨2, _⟩ => x 3 | ⟨3, _⟩ => x 0 / 2
  map_add' x y := by ext i; fin_cases i <;> simp [add_div, mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_div_assoc, mul_left_comm]
  cont := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> continuity

/-- Coordinate `0` of `cyclicWeightedCLM x`. -/
@[simp] theorem cyclicWeightedCLM_apply_zero (x : Fin 4 → ℝ) : cyclicWeightedCLM x 0 = x 1 := rfl
/-- Coordinate `1` of `cyclicWeightedCLM x`. -/
@[simp] theorem cyclicWeightedCLM_apply_one (x : Fin 4 → ℝ) :
    cyclicWeightedCLM x 1 = 2 * x 2 := rfl
/-- Coordinate `2` of `cyclicWeightedCLM x`. -/
@[simp] theorem cyclicWeightedCLM_apply_two (x : Fin 4 → ℝ) : cyclicWeightedCLM x 2 = x 3 := rfl
/-- Coordinate `3` of `cyclicWeightedCLM x`. -/
@[simp] theorem cyclicWeightedCLM_apply_three (x : Fin 4 → ℝ) :
    cyclicWeightedCLM x 3 = x 0 / 2 := rfl

/-- Conjugacy intertwining `cyclicShift4` and `cyclicWeightedCLM` via `weightDiag4`. -/
theorem weightDiag4_cyclicShift4 (x : Fin 4 → ℝ) :
    weightDiag4 (cyclicShift4 x) = cyclicWeightedCLM (weightDiag4 x) := by
  ext i; fin_cases i <;> simp

/-- Power intertwining between `cyclicShift4` and `cyclicWeightedCLM` via `weightDiag4`. -/
theorem weightDiag4_cyclicShift4_pow (k : ℕ) (x : Fin 4 → ℝ) :
    weightDiag4 ((cyclicShift4 ^ k) x) = (cyclicWeightedCLM ^ k) (weightDiag4 x) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply_eq_comp, weightDiag4_cyclicShift4, ih]

private lemma norm_fin4_eq (x : Fin 4 → ℝ) :
    ‖x‖ = max (max |x 0| |x 1|) (max |x 2| |x 3|) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]; intro i; fin_cases i <;> simp [Real.norm_eq_abs, le_max_iff]
  · simp only [max_le_iff, ← Real.norm_eq_abs]
    exact ⟨⟨norm_le_pi_norm x 0, norm_le_pi_norm x 1⟩,
      ⟨norm_le_pi_norm x 2, norm_le_pi_norm x 3⟩⟩

/-- Exact weighted sup-norm formula `‖weightDiag4 x‖ = max (2|x₀|, 2|x₁|, |x₂|, |x₃|)`. -/
theorem norm_weightDiag4 (x : Fin 4 → ℝ) :
    ‖weightDiag4 x‖ = max (max (2 * |x 0|) (2 * |x 1|)) (max |x 2| |x 3|) := by
  rw [norm_fin4_eq]; simp [abs_mul]

private lemma max_four_weighted_eq {a b c d : ℝ} (ha : 0 ≤ a) :
    max (max (max (2 * a) (2 * b)) (max c d)) (max (max (2 * c) (2 * d)) (max a b)) =
      2 * max (max a b) (max c d) := by
  set M := max (max a b) (max c d)
  have hM : a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M := by simp [M, le_max_iff]
  refine le_antisymm ?_ ?_
  · simp only [max_le_iff]; refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  · rw [mul_max_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num),
      mul_max_of_nonneg _ _ (by norm_num)]
    simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [le_max_iff]

private lemma cyclicShift4_pow_two (x : Fin 4 → ℝ) (i : Fin 4) :
    (cyclicShift4 ^ 2) x i = x (i + 2) := by
  simp only [sq, mul_apply_eq_comp, cyclicShift4_apply, add_assoc]; rfl

private lemma cyclicShift4_pow_three (x : Fin 4 → ℝ) (i : Fin 4) :
    (cyclicShift4 ^ 3) x i = x (i + 3) := by
  simp only [pow_succ', pow_zero, mul_one, mul_apply_eq_comp, cyclicShift4_apply, add_assoc]; rfl

/-- Even-power norm maximum identity: `max ‖y‖ ‖(T ^ 2) y‖ = 2 * ‖x‖` for `y = weightDiag4 x`. -/
theorem cyclicWeightedCLM_max_even_eq (x : Fin 4 → ℝ) :
    max ‖weightDiag4 x‖ ‖(cyclicWeightedCLM ^ 2) (weightDiag4 x)‖ = 2 * ‖x‖ := by
  rw [← weightDiag4_cyclicShift4_pow 2 x, norm_weightDiag4, norm_weightDiag4, norm_fin4_eq x]
  simp only [cyclicShift4_pow_two]
  exact max_four_weighted_eq (abs_nonneg _)

/-- Odd-power norm maximum identity: `max ‖T y‖ ‖(T ^ 3) y‖ = 2 * ‖x‖` for `y = weightDiag4 x`.
-/
theorem cyclicWeightedCLM_max_odd_eq (x : Fin 4 → ℝ) :
    max ‖cyclicWeightedCLM (weightDiag4 x)‖ ‖(cyclicWeightedCLM ^ 3) (weightDiag4 x)‖ =
      2 * ‖x‖ := by
  rw [← weightDiag4_cyclicShift4 x, ← weightDiag4_cyclicShift4_pow 3 x, norm_weightDiag4,
    norm_weightDiag4, norm_fin4_eq x]
  simp only [cyclicShift4_apply, cyclicShift4_pow_three]
  have hperm : max (max |x 1| |x 2|) (max |x 3| |x 0|) =
      max (max |x 0| |x 1|) (max |x 2| |x 3|) := by
    apply le_antisymm <;> (simp only [max_le_iff]; simp [le_max_iff])
  rw [← hperm]
  exact max_four_weighted_eq (abs_nonneg _)

/-- `cyclicWeightedCLM ^ 4 = 1` on `Fin 4 → ℝ`. -/
@[simp]
theorem cyclicWeightedCLM_pow_four : cyclicWeightedCLM ^ 4 = 1 := by
  ext x i
  simp only [pow_succ', pow_zero, mul_one, mul_apply_eq_comp, one_apply_eq_self]
  fin_cases i <;> simp <;> ring

/-- `cyclicWeightedCLM` is a `(3, ∞)`-isometry on `Fin 4 → ℝ`. -/
theorem cyclicWeightedCLM_isMInftyIsometry_three :
    IsMInftyIsometry 3 cyclicWeightedCLM := by
  rw [isMInftyIsometry_iff]
  refine ⟨by omega, fun y ↦ ?_⟩
  let x := weightDiag4.symm y
  have hy : y = weightDiag4 x := (weightDiag4.apply_symm_apply y).symm
  have heven := cyclicWeightedCLM_max_even_eq x
  have hodd := cyclicWeightedCLM_max_odd_eq x
  rw [← hy] at heven hodd
  constructor
  · intro k hk hke
    rw [Finset.mem_Icc] at hk; obtain ⟨t, rfl⟩ := hke
    have hle : ‖(cyclicWeightedCLM ^ (t + t)) y‖ ≤
        max ‖cyclicWeightedCLM y‖ ‖(cyclicWeightedCLM ^ 3) y‖ := by
      rw [hodd, ← heven]
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp
      · exact le_max_right _ _
    rcases le_max_iff.mp hle with h1 | h3
    · exact ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, odd_one, by rw [pow_one]; exact h1⟩
    · exact ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨1, by omega⟩, h3⟩
  · intro j hj hjo
    rw [Finset.mem_Icc] at hj; obtain ⟨t, rfl⟩ := hjo
    have hle : ‖(cyclicWeightedCLM ^ (2 * t + 1)) y‖ ≤
        max ‖y‖ ‖(cyclicWeightedCLM ^ 2) y‖ := by
      rw [heven, ← hodd]
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp
      · exact le_max_right _ _
    rcases le_max_iff.mp hle with h0 | h2
    · exact ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Even.zero,
        by rw [pow_zero, one_apply_eq_self]; exact h0⟩
    · exact ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, even_two, h2⟩

/-- `cyclicWeightedCLM ^ 3` (the inverse of `cyclicWeightedCLM`) is also a `(3, ∞)`-isometry. -/
theorem cyclicWeightedCLM_pow_three_isMInftyIsometry_three :
    IsMInftyIsometry 3 (cyclicWeightedCLM ^ 3) := by
  let u : ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ))ˣ :=
    { val := cyclicWeightedCLM, inv := cyclicWeightedCLM ^ 3
      val_inv := by rw [← pow_succ', cyclicWeightedCLM_pow_four]
      inv_val := by rw [← pow_succ, cyclicWeightedCLM_pow_four] }
  exact cyclicWeightedCLM_isMInftyIsometry_three.inv u rfl

/-- Orbit norm sequence of `cyclicWeightedCLM` and `cyclicWeightedCLM ^ 2` at the witness vector
`y = weightDiag4 (0, 1, 0, 0) = (0, 2, 0, 0)`, realizing `(2, 2, 1, 1, ...)` and
`(2, 1, 2, 1, ...)`. -/
theorem norm_cyclicWeightedCLM_pow_witness (k : ℕ) :
    let y : Fin 4 → ℝ := weightDiag4 (fun i ↦ if i = 1 then 1 else 0)
    ‖(cyclicWeightedCLM ^ k) y‖ = (if k % 4 = 0 ∨ k % 4 = 1 then 2 else 1) ∧
      ‖((cyclicWeightedCLM ^ 2) ^ k) y‖ = (if Even k then 2 else 1) := by
  intro y
  have hmod : (cyclicWeightedCLM ^ k) y = (cyclicWeightedCLM ^ (k % 4)) y := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, cyclicWeightedCLM_pow_four,
      one_pow, one_mul]
  have h0 : ‖y‖ = 2 := by rw [norm_weightDiag4]; norm_num
  have h1 : ‖cyclicWeightedCLM y‖ = 2 := by
    rw [← weightDiag4_cyclicShift4, norm_weightDiag4]; norm_num
  have h2 : ‖(cyclicWeightedCLM ^ 2) y‖ = 1 := by
    rw [← weightDiag4_cyclicShift4_pow 2, norm_weightDiag4]
    simp only [cyclicShift4_pow_two]; norm_num
  have h3 : ‖(cyclicWeightedCLM ^ 3) y‖ = 1 := by
    rw [← weightDiag4_cyclicShift4_pow 3, norm_weightDiag4]
    simp only [cyclicShift4_pow_three]; norm_num
  constructor
  · rw [hmod]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
      simp [h, h0, h1, h2, h3]
  · rw [← pow_mul]
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · simp [show Even (t + t) from ⟨t, rfl⟩, show 2 * (t + t) = 4 * t by omega, pow_mul, h0]
    · simp [Nat.not_even_iff_odd.mpr ⟨t, rfl⟩,
        show 2 * (2 * t + 1) = 4 * t + 2 by omega, pow_add, pow_mul, h2]

/-- `cyclicWeightedCLM ^ 2` is not an `(m, ∞)`-isometry for any `m : ℕ`. -/
theorem cyclicWeightedCLM_sq_not_isMInftyIsometry (m : ℕ) :
    ¬ IsMInftyIsometry m (cyclicWeightedCLM ^ 2) := by
  intro hm
  rw [isMInftyIsometry_iff] at hm
  let y : Fin 4 → ℝ := weightDiag4 (fun i ↦ if i = 1 then 1 else 0)
  obtain ⟨j, _, hjo, hle⟩ :=
    (hm.2 y).1 0 (Finset.mem_Icc.mpr ⟨Nat.zero_le 0, Nat.zero_le m⟩) Even.zero
  have h0 : ‖((cyclicWeightedCLM ^ 2) ^ 0) y‖ = 2 := by
    simpa using (norm_cyclicWeightedCLM_pow_witness 0).2
  have hj : ‖((cyclicWeightedCLM ^ 2) ^ j) y‖ = 1 := by
    simpa [Nat.not_even_iff_odd.mpr hjo] using (norm_cyclicWeightedCLM_pow_witness j).2
  rw [h0, hj] at hle
  norm_num at hle

/-- A power of an `(m, ∞)`-isometry need not be an `(m, ∞)`-isometry: `cyclicWeightedCLM` is a
`(3, ∞)`-isometry on `Fin 4 → ℝ`, whereas `cyclicWeightedCLM ^ 2` is not an `(m, ∞)`-isometry
for any `m : ℕ`. -/
theorem exists_isMInftyIsometry_three_pow_not_isMInftyIsometry :
    ∃ T : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      IsMInftyIsometry 3 T ∧ ∀ m : ℕ, ¬ IsMInftyIsometry m (T ^ 2) :=
  ⟨cyclicWeightedCLM, cyclicWeightedCLM_isMInftyIsometry_three,
    cyclicWeightedCLM_sq_not_isMInftyIsometry⟩

end CorFailOperator

end Papers.arxiv_2503_09654
