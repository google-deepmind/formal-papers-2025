module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Counting the Collatz
   numbers", arXiv:2512.13760 (v2), https://arxiv.org/abs/2512.13760. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.Collatz.Accelerated
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Collatz Numbers, Levels, and Counting Functions

This module formalizes the foundational definitions from Section 1 (and Section 4's fixed-level
counter) of Chunlei Liu, *Counting the Collatz numbers* (`arXiv:2512.13760v2`), built directly on
the canonical Syracuse map `Nat.collatzSyracuseStep` and conjecture `Nat.CollatzConjecture` from
`PaperLib.NumberTheory.Collatz`:

1. `IsCollatzNumber`: odd natural numbers reaching `1` under `Nat.collatzSyracuseStep`.
2. `forall_odd_isCollatzNumber_iff`: equivalence with `Nat.CollatzConjecture`.
3. `collatzLevel`: minimal iteration depth reaching `1`, with characterization and one-step
   recurrence `collatzLevel_syracuseStep`.
4. `collatzCount` ($\pi(x)$) and `collatzLevelCount` ($\pi(x, l)$), with cardinality bounds and
   monotonicity.

All results in this module are proved unconditionally under standard Lean axioms (zero `sorry`).

## Main declarations

- `IsCollatzNumber`, `isCollatzNumber_iff_collatzTerminates`, `isCollatzNumber_syracuseStep_iff`,
  `forall_odd_isCollatzNumber_iff`.
- `collatzLevel`, `iterate_collatzLevel`, `lt_collatzLevel_ne_one`, `collatzLevel_eq_iff`,
  `collatzLevel_syracuseStep`.
- `collatzCount`, `collatzLevelCount`, `card_le_collatzCount`, `card_le_collatzLevelCount`,
  `collatzLevelCount_le_floor`, `collatzLevelCount_le_collatzCount`, `collatzCount_mono`.

## Source correspondence

- `collaz.tex` (`arXiv:2512.13760v2`):
  - Section 1: Syracuse map (`Nat.collatzSyracuseStep`), Collatz number (`IsCollatzNumber`),
    level (`collatzLevel`), Collatz conjecture (`forall_odd_isCollatzNumber_iff`), and Collatz
    number counter $\pi(x)$ (`collatzCount`).
  - Section 4: Fixed-level Collatz number counter $\pi(x, l)$ (`collatzLevelCount`).

## Formalization Notes

None for these definitions.
-/

@[expose] public section

namespace Papers.arxiv_2512_13760

/-- An odd natural number $n$ is a *Collatz number* if some iterate of the Syracuse map
`Nat.collatzSyracuseStep` reaches `1`. -/
def IsCollatzNumber (n : ℕ) : Prop :=
  Odd n ∧ ∃ l : ℕ, Nat.collatzSyracuseStep^[l] n = 1

/-- Definitional unfolding of `IsCollatzNumber`. -/
lemma isCollatzNumber_def (n : ℕ) :
    IsCollatzNumber n = (Odd n ∧ ∃ l : ℕ, Nat.collatzSyracuseStep^[l] n = 1) :=
  rfl

/-- Characterization of `IsCollatzNumber`. -/
@[simp, grind =]
theorem isCollatzNumber_iff (n : ℕ) :
    IsCollatzNumber n ↔ Odd n ∧ ∃ l : ℕ, Nat.collatzSyracuseStep^[l] n = 1 :=
  Iff.rfl

/-- Bridge between `IsCollatzNumber` and `Nat.CollatzTerminates`. -/
theorem isCollatzNumber_iff_collatzTerminates (n : ℕ) :
    IsCollatzNumber n ↔ Odd n ∧ Nat.CollatzTerminates n := by
  constructor
  · rintro ⟨hodd, hterm⟩
    exact ⟨hodd, (Nat.collatzTerminates_iff_exists_iterate_collatzSyracuseStep_eq_one hodd).mpr
      hterm⟩
  · rintro ⟨hodd, hterm⟩
    exact ⟨hodd, (Nat.collatzTerminates_iff_exists_iterate_collatzSyracuseStep_eq_one hodd).mp
      hterm⟩

/-- Any Collatz number is odd. -/
theorem IsCollatzNumber.odd {n : ℕ} (hn : IsCollatzNumber n) : Odd n :=
  hn.1

/-- Any Collatz number is at least `1`. -/
theorem IsCollatzNumber.one_le {n : ℕ} (hn : IsCollatzNumber n) : 1 ≤ n := by
  obtain ⟨k, hk⟩ := hn.odd
  omega

/-- `1` is a Collatz number. -/
theorem isCollatzNumber_one : IsCollatzNumber 1 :=
  ⟨odd_one, 0, rfl⟩

/-- `Nat.collatzSyracuseStep` preserves `IsCollatzNumber` in both directions on odd integers. -/
theorem isCollatzNumber_syracuseStep_iff {n : ℕ} (hn : Odd n) :
    IsCollatzNumber (Nat.collatzSyracuseStep n) ↔ IsCollatzNumber n := by
  constructor
  · rintro ⟨_, l, hl⟩
    refine ⟨hn, l + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hl
  · rintro ⟨_, l, hl⟩
    refine ⟨Nat.odd_collatzSyracuseStep n, ?_⟩
    cases l with
    | zero =>
      rw [Function.iterate_zero_apply] at hl
      subst hl
      exact ⟨0, Nat.collatzSyracuseStep_one⟩
    | succ l =>
      rw [Function.iterate_succ_apply] at hl
      exact ⟨l, hl⟩

section
open PaperLib
/-- Every odd integer is a Collatz number if and only if the canonical `Nat.CollatzConjecture`
holds. -/
theorem forall_odd_isCollatzNumber_iff :
    (∀ n : ℕ, Odd n → IsCollatzNumber n) ↔ Nat.CollatzConjecture := by
  rw [Nat.collatzConjecture_iff_syracuse]
  exact ⟨fun h n hn ↦ (h n hn).2, fun h n hn ↦ ⟨hn, h n hn⟩⟩
end

/-- The *level* of a Collatz number $n$ is the smallest $l \in \mathbb{N}$ such that $S^l(n) = 1$
(defaulting to `0` if $n$ does not reach `1`). -/
noncomputable def collatzLevel (n : ℕ) : ℕ := by
  classical exact if h : ∃ l : ℕ, Nat.collatzSyracuseStep^[l] n = 1 then Nat.find h else 0

/-- Definitional unfolding of `collatzLevel`. -/
lemma collatzLevel_def (n : ℕ) :
    collatzLevel n =
      by classical exact if h : ∃ l : ℕ, Nat.collatzSyracuseStep^[l] n = 1 then Nat.find h else 0 :=
  rfl

/-- `collatzLevel 1 = 0`. -/
@[simp, grind =]
theorem collatzLevel_one : collatzLevel 1 = 0 := by
  classical
  have h : ∃ l : ℕ, Nat.collatzSyracuseStep^[l] 1 = 1 := ⟨0, rfl⟩
  rw [collatzLevel_def, dite_eq_left h]
  exact Nat.eq_zero_of_le_zero (Nat.find_le (n := 0) rfl)

/-- If $n$ is a Collatz number, iterating `Nat.collatzSyracuseStep` `collatzLevel n` times
yields `1`. -/
theorem iterate_collatzLevel {n : ℕ} (hn : IsCollatzNumber n) :
    Nat.collatzSyracuseStep^[collatzLevel n] n = 1 := by
  classical
  rw [collatzLevel_def, dite_eq_left hn.2]
  exact Nat.find_spec hn.2

/-- For every $j < \mathrm{collatzLevel}\ n$, the $j$-th Syracuse iterate is not `1`. -/
theorem lt_collatzLevel_ne_one {n j : ℕ} (hj : j < collatzLevel n) :
    Nat.collatzSyracuseStep^[j] n ≠ 1 := by
  classical
  by_cases h : ∃ l : ℕ, Nat.collatzSyracuseStep^[l] n = 1
  · rw [collatzLevel_def, dite_eq_left h] at hj
    exact Nat.find_min h hj
  · rw [collatzLevel_def, dite_eq_right h] at hj
    omega

/-- Minimal-hitting-time characterization of `collatzLevel`. -/
theorem collatzLevel_eq_iff {n l : ℕ} (hn : IsCollatzNumber n) :
    collatzLevel n = l ↔
      Nat.collatzSyracuseStep^[l] n = 1 ∧ ∀ j < l, Nat.collatzSyracuseStep^[j] n ≠ 1 := by
  classical
  constructor
  · rintro rfl
    exact ⟨iterate_collatzLevel hn, fun _ hj ↦ lt_collatzLevel_ne_one hj⟩
  · rintro ⟨hl, hmin⟩
    rw [collatzLevel_def, dite_eq_left hn.2]
    refine le_antisymm (Nat.find_le hl) ?_
    by_contra! hlt
    exact hmin (Nat.find hn.2) hlt (Nat.find_spec hn.2)

/-- Once the Syracuse orbit reaches `1`, all subsequent iterates stay at `1`. -/
theorem iterate_syracuse_eq_one_of_le {n j k : ℕ}
    (hj : Nat.collatzSyracuseStep^[j] n = 1) (hjk : j ≤ k) :
    Nat.collatzSyracuseStep^[k] n = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm, Function.iterate_add_apply, hj, Nat.collatzSyracuseStep_iterate_one]

/-- Any Collatz number $n > 1$ has level at least `1`. -/
theorem one_le_collatzLevel_of_one_lt {n : ℕ} (hn : IsCollatzNumber n) (hn1 : 1 < n) :
    1 ≤ collatzLevel n := by
  by_contra! h0
  have h0' : collatzLevel n = 0 := by omega
  have hit := iterate_collatzLevel hn
  rw [h0', Function.iterate_zero_apply] at hit
  omega

/-- Single-step minimality criterion for `collatzLevel`: for $l \ge 1$, `collatzLevel n = l` holds
if and only if $S^l(n) = 1$ and $S^{l-1}(n) \ne 1$. -/
theorem collatzLevel_eq_iff_pred_ne_one {n l : ℕ} (hn : IsCollatzNumber n) (hl : 1 ≤ l) :
    collatzLevel n = l ↔
      Nat.collatzSyracuseStep^[l] n = 1 ∧ Nat.collatzSyracuseStep^[l - 1] n ≠ 1 := by
  rw [collatzLevel_eq_iff hn]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 (l - 1) (by omega)⟩
  · rintro ⟨h1, hpred⟩
    refine ⟨h1, fun j hj hEq ↦ hpred ?_⟩
    exact iterate_syracuse_eq_one_of_le hEq (by omega)

/-- For $n > 1$ a Collatz number, `collatzLevel (S(n)) = collatzLevel n - 1`. -/
theorem collatzLevel_syracuseStep {n : ℕ} (hn : IsCollatzNumber n) (hn1 : 1 < n) :
    collatzLevel (Nat.collatzSyracuseStep n) = collatzLevel n - 1 := by
  have hl1 : 1 ≤ collatzLevel n := one_le_collatzLevel_of_one_lt hn hn1
  have hS : IsCollatzNumber (Nat.collatzSyracuseStep n) :=
    (isCollatzNumber_syracuseStep_iff hn.odd).mpr hn
  rw [collatzLevel_eq_iff hS]
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_succ_apply, show (collatzLevel n - 1).succ = collatzLevel n by omega]
    exact iterate_collatzLevel hn
  · intro j hj
    rw [← Function.iterate_succ_apply]
    exact lt_collatzLevel_ne_one (by omega)

/-- The Collatz number counter $\pi(x) = \#\{n \le x \mid n \text{ is a Collatz number}\}$. -/
noncomputable def collatzCount (x : ℝ) : ℕ := by
  classical exact ((Finset.Icc 1 (Nat.floor x)).filter IsCollatzNumber).card

/-- The fixed-level Collatz number counter
$\pi(x, l) = \#\{n \le x \mid n \text{ is a Collatz number of level } l\}$. -/
noncomputable def collatzLevelCount (x : ℝ) (l : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (Nat.floor x)).filter fun n ↦ IsCollatzNumber n ∧ collatzLevel n = l).card

/-- Definitional unfolding of `collatzCount`. -/
lemma collatzCount_def (x : ℝ) :
    collatzCount x =
      by classical exact ((Finset.Icc 1 (Nat.floor x)).filter IsCollatzNumber).card :=
  rfl

/-- Definitional unfolding of `collatzLevelCount`. -/
lemma collatzLevelCount_def (x : ℝ) (l : ℕ) :
    collatzLevelCount x l =
      by
        classical
        exact ((Finset.Icc 1 (Nat.floor x)).filter fun n ↦
          IsCollatzNumber n ∧ collatzLevel n = l).card :=
  rfl

/-- Any finite set of Collatz numbers $\le x$ has cardinality at most `collatzCount x`. -/
theorem card_le_collatzCount {x : ℝ} (hx : 0 ≤ x) {s : Finset ℕ}
    (hs : ∀ n ∈ s, (n : ℝ) ≤ x ∧ IsCollatzNumber n) : s.card ≤ collatzCount x := by
  classical
  rw [collatzCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  obtain ⟨hnx, hcol⟩ := hs n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcol.one_le, (Nat.le_floor_iff hx).mpr hnx⟩,
    hcol⟩

/-- Any finite set of level-$l$ Collatz numbers $\le x$ has cardinality at most
`collatzLevelCount x l`. -/
theorem card_le_collatzLevelCount {x : ℝ} (hx : 0 ≤ x) {l : ℕ} {s : Finset ℕ}
    (hs : ∀ n ∈ s, (n : ℝ) ≤ x ∧ IsCollatzNumber n ∧ collatzLevel n = l) :
    s.card ≤ collatzLevelCount x l := by
  classical
  rw [collatzLevelCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  obtain ⟨hnx, hcol, hlvl⟩ := hs n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcol.one_le, (Nat.le_floor_iff hx).mpr hnx⟩,
    hcol, hlvl⟩

/-- Upper bound `collatzLevelCount x l ≤ Nat.floor x`. -/
theorem collatzLevelCount_le_floor (x : ℝ) (l : ℕ) :
    collatzLevelCount x l ≤ Nat.floor x := by
  classical
  rw [collatzLevelCount_def]
  calc ((Finset.Icc 1 (Nat.floor x)).filter _).card
      ≤ (Finset.Icc 1 (Nat.floor x)).card := Finset.card_filter_le _ _
    _ = Nat.floor x := by simp

/-- For every $x \in \mathbb{R}$ and $l \in \mathbb{N}$, $\pi(x, l) \le \pi(x)$. -/
theorem collatzLevelCount_le_collatzCount (x : ℝ) (l : ℕ) :
    collatzLevelCount x l ≤ collatzCount x := by
  classical
  rw [collatzLevelCount_def, collatzCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1⟩

/-- Monotonicity of `collatzCount` in $x$. -/
theorem collatzCount_mono {x y : ℝ} (hxy : x ≤ y) : collatzCount x ≤ collatzCount y := by
  classical
  rw [collatzCount_def, collatzCount_def]
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)

end Papers.arxiv_2512_13760
