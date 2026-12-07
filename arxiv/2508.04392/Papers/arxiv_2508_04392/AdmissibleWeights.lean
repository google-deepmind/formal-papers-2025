module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lunji Song, Zilan Cheng, Juan Diego
   Toscano, Li-Lian Wang, "Explicit Construction of Approximate Kolmogorov Superpositions with
   C2 Smoothness", arXiv:2508.04392, https://arxiv.org/abs/2508.04392. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible Weight Sets and Tail-Sum Recurrence Bounds

Formalization of the weight admissibility characterization and two-sided tail-sum recurrence
brackets from Section 3.2 of *Explicit Construction of Approximate Kolmogorov Superpositions with
C2 Smoothness* (`arXiv:2508.04392v2`).

## Main declarations

* `IsSepCondition`, `admissibleLambdaSet`, `tailSum`: separation inequalities on positive weight
  vectors `lam : Fin d → ℝ`, normalized admissible weight set `𝔸_h(ν)`, and tail sums `S_p`.
* `admissibleLambdaSet_iff_tailSum`: equivalence between `lam ∈ admissibleLambdaSet d h ν` and the
  backward tail-sum recurrence (Eq. (3.27)).
* `qLower`, `qUpper`, `qLower_lt_tailSum_lt_qUpper`: explicit recurrence sequences `Q_p` and
  `Q̃_p` strictly bracketing `tailSum` (Eq. (3.28), Eq. (3.29)).

## Source correspondence

* Eq. (3.13): `IsSepCondition`.
* Eqs. (3.21)–(3.27): `tailSum`, `admissibleLambdaSet`,
  `admissibleLambdaSet_iff_tailSum`.
* Eq. (3.28), Eq. (3.29): `qLower`, `qUpper`, `qLower_lt_tailSum_lt_qUpper`.
-/

public section

namespace Papers.arxiv_2508_04392

open Finset Set

/-! ### Admissibility condition and tail sums -/

/-- Hypercube separation condition on weight vectors `lam : Fin d → ℝ` for grid step `h` and
gap parameter `ν`. -/
@[nolint defsWithUnderscore]
def IsSepCondition (d : ℕ) (h ν : ℝ) (lam : Fin d → ℝ) : Prop :=
  (∀ p, 0 < lam p) ∧
    ∀ p : Fin d,
      (∑ k ∈ Finset.univ.filter (· < p), lam k) +
          (h - ν) * (∑ l ∈ Finset.univ.filter (p < ·), lam l) < lam p * ν

/-- Definitional equality for `IsSepCondition`. -/
theorem isSepCondition_def :
    IsSepCondition = fun d h ν lam ↦
      (∀ p, 0 < lam p) ∧
        ∀ p : Fin d,
          (∑ k ∈ Finset.univ.filter (· < p), lam k) +
              (h - ν) * (∑ l ∈ Finset.univ.filter (p < ·), lam l) < lam p * ν := by rfl

/-- Characterization of `IsSepCondition` at a given weight vector. -/
@[simp]
theorem isSepCondition_iff (d : ℕ) (h ν : ℝ) (lam : Fin d → ℝ) :
    IsSepCondition d h ν lam ↔
      (∀ p, 0 < lam p) ∧
        ∀ p : Fin d,
          (∑ k ∈ Finset.univ.filter (· < p), lam k) +
              (h - ν) * (∑ l ∈ Finset.univ.filter (p < ·), lam l) < lam p * ν := Iff.rfl

/-- Normalized admissible weight set of positive weights summing to `1` that satisfy the
separation inequalities. -/
@[nolint defsWithUnderscore]
def admissibleLambdaSet (d : ℕ) (h ν : ℝ) : Set (Fin d → ℝ) :=
  {lam | IsSepCondition d h ν lam ∧ ∑ p : Fin d, lam p = 1}

/-- Definitional equality for `admissibleLambdaSet`. -/
theorem admissibleLambdaSet_def :
    admissibleLambdaSet = fun d h ν ↦
      {lam | IsSepCondition d h ν lam ∧ ∑ p : Fin d, lam p = 1} := by rfl

/-- Membership characterization for `admissibleLambdaSet`. -/
@[simp]
theorem mem_admissibleLambdaSet_iff (d : ℕ) (h ν : ℝ) (lam : Fin d → ℝ) :
    lam ∈ admissibleLambdaSet d h ν ↔
      IsSepCondition d h ν lam ∧ ∑ p : Fin d, lam p = 1 := Iff.rfl

/-- Tail sum `∑ k ≥ p, lam k` for 0-indexed coordinates `p : Fin d`. -/
@[nolint defsWithUnderscore]
def tailSum (d : ℕ) (lam : Fin d → ℝ) (p : Fin d) : ℝ :=
  ∑ k ∈ Finset.univ.filter (p ≤ ·), lam k

/-- Definitional equality for `tailSum`. -/
theorem tailSum_def :
    tailSum = fun (d : ℕ) (lam : Fin d → ℝ) (p : Fin d) ↦
      ∑ k ∈ Finset.univ.filter (p ≤ ·), lam k := by rfl

/-- Evaluation of `tailSum` at coordinate `p`. -/
@[simp]
theorem tailSum_apply (d : ℕ) (lam : Fin d → ℝ) (p : Fin d) :
    tailSum d lam p = ∑ k ∈ Finset.univ.filter (p ≤ ·), lam k := by rfl

/-- The initial tail sum equals the total sum of all weights. -/
theorem tailSum_zero {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) :
    tailSum d lam ⟨0, hd⟩ = ∑ p : Fin d, lam p := by
  rw [tailSum_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [Fin.le_def]

/-- The final tail sum equals the last weight coordinate. -/
theorem tailSum_last {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) :
    tailSum d lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
      lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  rw [tailSum_apply]
  have hfilt :
      Finset.univ.filter (fun k : Fin d ↦ (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) ≤ k) =
        {(⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d)} := by
    ext k
    have hk := k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.le_def]
    omega
  rw [hfilt, sum_singleton]

/-- Successive differences of `tailSum` recover individual weights. -/
theorem tailSum_sub_succ {d : ℕ} (lam : Fin d → ℝ) {p : Fin d} (hp : (p : ℕ) + 1 < d) :
    tailSum d lam p - tailSum d lam ⟨p.1 + 1, hp⟩ = lam p := by
  rw [tailSum_apply, tailSum_apply]
  have hfilt : Finset.univ.filter (p ≤ ·) =
      insert p (Finset.univ.filter (⟨p.1 + 1, hp⟩ ≤ ·)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.le_def]
    omega
  have hp_not : p ∉ Finset.univ.filter (⟨p.1 + 1, hp⟩ ≤ ·) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [hfilt, sum_insert hp_not]
  ring

private theorem sum_lt_eq_sub_tailSum {d : ℕ} (lam : Fin d → ℝ) (p : Fin d) :
    (∑ k ∈ Finset.univ.filter (· < p), lam k) = (∑ k : Fin d, lam k) - tailSum d lam p := by
  rw [tailSum_apply]
  have hpart := sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d)) (· < p) lam
  have hnot : Finset.univ.filter (fun k : Fin d ↦ ¬ k < p) = Finset.univ.filter (p ≤ ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hnot] at hpart
  linarith

private theorem sum_gt_eq_tailSum_succ {d : ℕ} (lam : Fin d → ℝ) {p : Fin d}
    (hp : (p : ℕ) + 1 < d) :
    (∑ l ∈ Finset.univ.filter (p < ·), lam l) = tailSum d lam ⟨p.1 + 1, hp⟩ := by
  rw [tailSum_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

private theorem sum_gt_last_eq_zero {d : ℕ} (lam : Fin d → ℝ) {p : Fin d}
    (hp : ¬ ((p : ℕ) + 1 < d)) :
    (∑ l ∈ Finset.univ.filter (p < ·), lam l) = 0 := by
  have hfilt : Finset.univ.filter (p < ·) = ∅ := by
    ext l
    have hl : l.1 < d := l.isLt
    have hp1 : ¬ (p.1 + 1 < d) := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.notMem_empty,
      iff_false]
    omega
  rw [hfilt, sum_empty]

/-- Any admissible weight vector satisfies the strict backward tail-sum recurrence and final
lower bound. -/
theorem tailSum_gt_recurrence {d : ℕ} (hd : 0 < d) {h ν : ℝ} (hν : 0 < ν) {lam : Fin d → ℝ}
    (hlam : lam ∈ admissibleLambdaSet d h ν) :
    (∀ (p : Fin d) (hp : (p : ℕ) + 1 < d),
      (h / (ν + 1)) * tailSum d lam ⟨p.1 + 1, hp⟩ + 1 / (ν + 1) < tailSum d lam p) ∧
      1 / (ν + 1) < tailSum d lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  rcases (mem_admissibleLambdaSet_iff d h ν lam).mp hlam with ⟨⟨_, hsep⟩, hsum⟩
  have hν1 : 0 < ν + 1 := by linarith
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hsp := hsep p
    rw [sum_lt_eq_sub_tailSum, hsum, sum_gt_eq_tailSum_succ lam hp,
      ← tailSum_sub_succ lam hp] at hsp
    have hmul : 1 + h * tailSum d lam ⟨p.1 + 1, hp⟩ < (ν + 1) * tailSum d lam p := by linarith
    rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hν1]
    linarith
  · have hlast := hsep ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    have hnot : ¬ (d - 1 + 1 < d) := by omega
    rw [sum_lt_eq_sub_tailSum, hsum, sum_gt_last_eq_zero lam hnot, tailSum_last hd] at hlast
    rw [tailSum_last hd, div_lt_iff₀ hν1]
    linarith

/-- Any sequence `S : Fin d → ℝ` satisfying `S 0 = 1`, the backward recurrence, and
`S (d - 1) > 1 / (ν + 1)` is strictly positive, bounded by `1`, and strictly decreasing. -/
theorem tailSum_recurrence_implies_pos {d : ℕ} (hd : 0 < d) {h ν : ℝ} (hν : 0 < ν) (hνh : ν < h)
    {S : Fin d → ℝ} (h0 : S ⟨0, hd⟩ = 1)
    (hrec : ∀ (p : Fin d) (hp : (p : ℕ) + 1 < d),
      (h / (ν + 1)) * S ⟨p.1 + 1, hp⟩ + 1 / (ν + 1) < S p)
    (hlast : 1 / (ν + 1) < S ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) :
    (∀ p : Fin d, 0 < S p) ∧ (∀ p : Fin d, S p ≤ 1) ∧
      ∀ (p : Fin d) (hp : (p : ℕ) + 1 < d), S ⟨p.1 + 1, hp⟩ < S p := by
  have hh : 0 < h := lt_trans hν hνh
  have hν1 : 0 < ν + 1 := by linarith
  have hpos : ∀ k : ℕ, ∀ p : Fin d, d - 1 - p.1 = k → 0 < S p := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hlt := p.isLt
      have hpeq : p = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hpeq]
      exact lt_trans (div_pos one_pos hν1) hlast
    | succ k ih =>
      intro p hp
      have hp_lt : p.1 + 1 < d := by omega
      have hnext : 0 < S ⟨p.1 + 1, hp_lt⟩ := ih ⟨p.1 + 1, hp_lt⟩ (by simp; omega)
      have h1 : 0 < (h / (ν + 1)) * S ⟨p.1 + 1, hp_lt⟩ + 1 / (ν + 1) := by positivity
      exact lt_trans h1 (hrec p hp_lt)
  have hpos_all : ∀ p : Fin d, 0 < S p := fun p ↦ hpos (d - 1 - p.1) p rfl
  have step_lt : ∀ p : Fin d, S p ≤ 1 → ∀ hp : (p : ℕ) + 1 < d, S ⟨p.1 + 1, hp⟩ < S p := by
    intro p hp1 hp
    have hr := hrec p hp
    rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hν1] at hr
    have hSp_pos : 0 < S p := hpos_all p
    have hbound : (ν + 1 - h) * S p < 1 := by
      rcases le_or_gt (ν + 1 - h) 0 with hle | hgt <;> nlinarith
    exact lt_of_mul_lt_mul_left (by linarith : h * S ⟨p.1 + 1, hp⟩ < h * S p) hh.le
  have hle_one : ∀ n : ℕ, ∀ p : Fin d, p.1 = n → S p ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro p hp
      have hpeq : p = ⟨0, hd⟩ := Fin.ext hp
      rw [hpeq, h0]
    | succ n ih =>
      intro p hp
      have hp0 : n < d := by have := p.isLt; omega
      have hprev := ih ⟨n, hp0⟩ rfl
      have hn1 : (⟨n, hp0⟩ : Fin d).1 + 1 < d := by simp; omega
      have hlt := step_lt ⟨n, hp0⟩ hprev hn1
      have hpeq : p = ⟨(⟨n, hp0⟩ : Fin d).1 + 1, hn1⟩ := Fin.ext (by simp [hp])
      rw [hpeq]
      exact hlt.le.trans hprev
  have hle_all : ∀ p : Fin d, S p ≤ 1 := fun p ↦ hle_one p.1 p rfl
  exact ⟨hpos_all, hle_all, fun p hp ↦ step_lt p (hle_all p) hp⟩

/-- Equivalence between weight admissibility and the tail-sum recurrence characterization. -/
theorem admissibleLambdaSet_iff_tailSum {d : ℕ} (hd : 2 ≤ d) {h ν : ℝ} (hν : 0 < ν)
    (hνh : ν < h) (lam : Fin d → ℝ) :
    lam ∈ admissibleLambdaSet d h ν ↔
      tailSum d lam ⟨0, by omega⟩ = 1 ∧
        (∀ (p : Fin d) (hp : (p : ℕ) + 1 < d),
          (h / (ν + 1)) * tailSum d lam ⟨p.1 + 1, hp⟩ + 1 / (ν + 1) < tailSum d lam p) ∧
        1 / (ν + 1) < tailSum d lam ⟨d - 1, by omega⟩ := by
  have hd0 : 0 < d := by omega
  have hν1 : 0 < ν + 1 := by linarith
  constructor
  · intro hlam
    have hsum : ∑ p : Fin d, lam p = 1 := ((mem_admissibleLambdaSet_iff d h ν lam).mp hlam).2
    have hrec := tailSum_gt_recurrence hd0 hν hlam
    exact ⟨by rw [tailSum_zero hd0, hsum], hrec.1, hrec.2⟩
  · rintro ⟨h0, hrec, hlast⟩
    have hpos := tailSum_recurrence_implies_pos hd0 hν hνh h0 hrec hlast
    have hsum : ∑ p : Fin d, lam p = 1 := by rw [← tailSum_zero hd0, h0]
    refine (mem_admissibleLambdaSet_iff d h ν lam).mpr ⟨⟨fun p ↦ ?_, fun p ↦ ?_⟩, hsum⟩
    · by_cases hp : p.1 + 1 < d
      · rw [← tailSum_sub_succ lam hp]
        linarith [hpos.2.2 p hp]
      · have hlt := p.isLt
        have hpeq : p = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [hpeq, ← tailSum_last hd0 lam]
        exact hpos.1 ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩
    · rw [sum_lt_eq_sub_tailSum, hsum]
      by_cases hp : p.1 + 1 < d
      · rw [sum_gt_eq_tailSum_succ lam hp, ← tailSum_sub_succ lam hp]
        have hr := hrec p hp
        rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hν1] at hr
        linarith
      · have hlt := p.isLt
        have hpeq : p = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [sum_gt_last_eq_zero lam hp, hpeq, tailSum_last hd0]
        have hl := hlast
        rw [tailSum_last hd0, div_lt_iff₀ hν1] at hl
        linarith

/-! ### Explicit recurrence bounds `Q_p` and `Q̃_p` -/

/-- Lower tail-sum bound `Q_p` (1-indexed for `1 ≤ p ≤ d`). -/
@[nolint defsWithUnderscore]
noncomputable def qLower (d : ℕ) (h ν : ℝ) (p : ℕ) : ℝ :=
  (1 - (h / (ν + 1)) ^ (d - p + 1)) / (ν + 1 - h)

/-- Definitional equality for `qLower`. -/
theorem qLower_def :
    qLower = fun d h ν p ↦ (1 - (h / (ν + 1)) ^ (d - p + 1)) / (ν + 1 - h) := by rfl

/-- Evaluation of `qLower`. -/
@[simp]
theorem qLower_apply (d : ℕ) (h ν : ℝ) (p : ℕ) :
    qLower d h ν p = (1 - (h / (ν + 1)) ^ (d - p + 1)) / (ν + 1 - h) := by rfl

/-- Upper tail-sum bound `Q̃_p` (1-indexed for `1 ≤ p`). -/
@[nolint defsWithUnderscore]
noncomputable def qUpper (h ν : ℝ) (p : ℕ) : ℝ :=
  (1 - (h - ν) * ((ν + 1) / h) ^ (p - 1)) / (ν + 1 - h)

/-- Definitional equality for `qUpper`. -/
theorem qUpper_def :
    qUpper = fun h ν p ↦ (1 - (h - ν) * ((ν + 1) / h) ^ (p - 1)) / (ν + 1 - h) := by rfl

/-- Evaluation of `qUpper`. -/
@[simp]
theorem qUpper_apply (h ν : ℝ) (p : ℕ) :
    qUpper h ν p = (1 - (h - ν) * ((ν + 1) / h) ^ (p - 1)) / (ν + 1 - h) := by rfl

/-- Base value of `qLower` at `p = d`. -/
theorem qLower_last {d : ℕ} {h ν : ℝ} (hν1 : ν + 1 ≠ 0) (hζ : ν + 1 - h ≠ 0) :
    qLower d h ν d = 1 / (ν + 1) := by
  rw [qLower_apply, Nat.sub_self, zero_add, pow_one]
  field_simp

/-- Backward recurrence satisfied by `qLower` for `p < d`. -/
theorem qLower_rec {d p : ℕ} {h ν : ℝ} (hp : p < d) (hν1 : ν + 1 ≠ 0) (hζ : ν + 1 - h ≠ 0) :
    qLower d h ν p = (h / (ν + 1)) * qLower d h ν (p + 1) + 1 / (ν + 1) := by
  rw [qLower_apply, qLower_apply, show d - p + 1 = (d - (p + 1) + 1) + 1 by omega, pow_succ]
  field_simp
  ring

/-- Base value of `qUpper` at `p = 1`. -/
theorem qUpper_one {h ν : ℝ} (hζ : ν + 1 - h ≠ 0) :
    qUpper h ν 1 = 1 := by
  rw [qUpper_apply, Nat.sub_self, pow_zero]
  field_simp
  ring

/-- Value of `qUpper` at `p = 2`. -/
theorem qUpper_two {h ν : ℝ} (hh : h ≠ 0) (hζ : ν + 1 - h ≠ 0) :
    qUpper h ν 2 = ν / h := by
  rw [qUpper_apply, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  field_simp
  ring

/-- Forward recurrence satisfied by `qUpper` for `1 ≤ p`. -/
theorem qUpper_rec {p : ℕ} {h ν : ℝ} (hp : 1 ≤ p) (hh : h ≠ 0) (hζ : ν + 1 - h ≠ 0) :
    qUpper h ν (p + 1) = ((ν + 1) / h) * qUpper h ν p - 1 / h := by
  rw [qUpper_apply, qUpper_apply, show p + 1 - 1 = (p - 1) + 1 by omega, pow_succ]
  field_simp
  ring

/-- Strict lower bound `qLower d h ν p < tailSum d lam ⟨p - 1, _⟩` for `1 ≤ p ≤ d`. -/
theorem qLower_lt_tailSum {d : ℕ} (hd : 2 ≤ d) {h ν : ℝ} (hν : 0 < ν) (hνh : ν < h)
    (hζ : ν + 1 - h ≠ 0) {lam : Fin d → ℝ} (hlam : lam ∈ admissibleLambdaSet d h ν)
    {p : ℕ} (hp1 : 1 ≤ p) (hpd : p ≤ d) :
    qLower d h ν p < tailSum d lam ⟨p - 1, by omega⟩ := by
  have hν1 : 0 < ν + 1 := by linarith
  have hh : 0 < h := lt_trans hν hνh
  have hrec := (admissibleLambdaSet_iff_tailSum hd hν hνh lam).mp hlam
  have hind : ∀ k m : ℕ, ∀ (_hm1 : 1 ≤ m) (_hmd : m ≤ d), d - m = k →
      qLower d h ν m < tailSum d lam ⟨m - 1, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro m hm1 hmd hk
      have hmeq : m = d := by omega
      subst hmeq
      rw [qLower_last hν1.ne' hζ]
      exact hrec.2.2
    | succ k ih =>
      intro m hm1 hmd hk
      have hmlt : m < d := by omega
      have hnext := ih (m + 1) (by omega) (by omega) (by omega)
      rw [qLower_rec hmlt hν1.ne' hζ]
      have hstep := hrec.2.1 ⟨m - 1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨(⟨m - 1, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) =
          ⟨m + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hstep
      have hpos : 0 < h / (ν + 1) := div_pos hh hν1
      have hmul : (h / (ν + 1)) * qLower d h ν (m + 1) + 1 / (ν + 1) <
          (h / (ν + 1)) * tailSum d lam ⟨m + 1 - 1, by omega⟩ + 1 / (ν + 1) := by nlinarith
      exact lt_trans hmul hstep
  exact hind (d - p) p hp1 hpd rfl

/-- Strict upper bound `tailSum d lam ⟨p - 1, _⟩ < qUpper h ν p` for `2 ≤ p ≤ d`. -/
theorem tailSum_lt_qUpper {d : ℕ} (hd : 2 ≤ d) {h ν : ℝ} (hν : 0 < ν) (hνh : ν < h)
    (hζ : ν + 1 - h ≠ 0) {lam : Fin d → ℝ} (hlam : lam ∈ admissibleLambdaSet d h ν)
    {p : ℕ} (hp2 : 2 ≤ p) (hpd : p ≤ d) :
    tailSum d lam ⟨p - 1, by omega⟩ < qUpper h ν p := by
  have hν1 : 0 < ν + 1 := by linarith
  have hh : 0 < h := lt_trans hν hνh
  have hrec := (admissibleLambdaSet_iff_tailSum hd hν hνh lam).mp hlam
  have hS_step : ∀ m : ℕ, ∀ (_hm1 : 1 ≤ m) (_hmd : m < d),
      tailSum d lam ⟨m, by omega⟩ <
        ((ν + 1) / h) * tailSum d lam ⟨m - 1, by omega⟩ - 1 / h := by
    intro m hm1 hmd
    have hstep := hrec.2.1 ⟨m - 1, by omega⟩ (by dsimp; omega)
    have hidx : (⟨(⟨m - 1, by omega⟩ : Fin d).1 + 1, by dsimp; omega⟩ : Fin d) =
        ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hstep
    rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hν1] at hstep
    rw [div_mul_eq_mul_div, ← sub_div, lt_div_iff₀ hh]
    linarith
  have hle : ∀ m : ℕ, ∀ (_hm1 : 1 ≤ m) (_hmd : m ≤ d),
      tailSum d lam ⟨m - 1, by omega⟩ ≤ qUpper h ν m := by
    intro m
    induction m with
    | zero => intro hm1; omega
    | succ m ih =>
      intro hm1 hmd
      rcases eq_or_lt_of_le hm1 with h1 | h1
      · have hmeq : m = 0 := by omega
        subst hmeq
        rw [qUpper_one hζ]
        exact hrec.1.le
      · have hprev := ih (by omega) (by omega)
        have hlt := hS_step m (by omega) (by omega)
        rw [qUpper_rec (by omega) hh.ne' hζ]
        simp only [Nat.add_sub_cancel]
        have hpos : 0 < (ν + 1) / h := div_pos hν1 hh
        nlinarith
  have hlt := hS_step (p - 1) (by omega) (by omega)
  have hprev := hle (p - 1) (by omega) (by omega)
  have hq_eq : qUpper h ν p = ((ν + 1) / h) * qUpper h ν (p - 1) - 1 / h := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega]
    exact qUpper_rec (by omega) hh.ne' hζ
  rw [hq_eq]
  have hlt' : tailSum d lam ⟨p - 1, by omega⟩ <
      ((ν + 1) / h) * tailSum d lam ⟨p - 1 - 1, by omega⟩ - 1 / h := hlt
  have hprev' : tailSum d lam ⟨p - 1 - 1, by omega⟩ ≤ qUpper h ν (p - 1) := hprev
  have hpos : 0 < (ν + 1) / h := div_pos hν1 hh
  nlinarith

/-- Two-sided strict tail-sum bracket `qLower < tailSum < qUpper` for `2 ≤ p ≤ d`. -/
theorem qLower_lt_tailSum_lt_qUpper {d : ℕ} (hd : 2 ≤ d) {h ν : ℝ} (hν : 0 < ν) (hνh : ν < h)
    (hζ : ν + 1 - h ≠ 0) {lam : Fin d → ℝ} (hlam : lam ∈ admissibleLambdaSet d h ν)
    {p : ℕ} (hp2 : 2 ≤ p) (hpd : p ≤ d) :
    qLower d h ν p < tailSum d lam ⟨p - 1, by omega⟩ ∧
      tailSum d lam ⟨p - 1, by omega⟩ < qUpper h ν p :=
  ⟨qLower_lt_tailSum hd hν hνh hζ hlam (by omega) hpd,
    tailSum_lt_qUpper hd hν hνh hζ hlam hp2 hpd⟩

end Papers.arxiv_2508_04392

end
