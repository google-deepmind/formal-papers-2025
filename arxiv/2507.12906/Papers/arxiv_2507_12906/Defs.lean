module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouèssi Norbert Adédji, Marija Bliznac
   Trebješanin, Jelena Pleština, "Thabit and Williams Numbers Base $b$ as a Sum or Difference
   of Two $g$-Repdigits", arXiv:2507.12906, https://arxiv.org/abs/2507.12906, DOI:
   https://doi.org/10.1007/s10474-026-01610-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Repdigit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Repdigits, Thabit and Williams Numbers, and Parametric Families

Foundational definitions, basic arithmetic identities, base-$2$ classification, and infinite
parametric solution families under standard Lean axioms in `Papers.arxiv_2507_12906` for
Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, and Jelena Pleština, *Thabit and Williams
Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits* (`arXiv:2507.12906v2`, `main.tex`),
reusing canonical `Nat.IsRepdigit` and `Nat.repunit` from `PaperLib.Data.Nat.Repdigit`.

## Main declarations

- **Base-$g$ repdigits**: `IsRepdigit`, `IsDecimalRepdigit`, `repdigitVal`,
  `repdigitVal_eq_mul_pow_sub_one_div`, `sub_one_dvd_pow_sub_one`, `repdigitVal_mul_sub_one`,
  `intCast_repdigitVal_mul_sub_one`, `realCast_repdigitVal`, `repdigitVal_eq_geom_sum`,
  `repdigitVal_succ`, `digits_repdigitVal`, `isRepdigit_iff_exists_repdigitVal`,
  `repdigitVal_inj`, `isDecimalRepdigit_777`, `not_isDecimalRepdigit_12`.
- **Thabit and Williams numbers in base $b$ and Diophantine equations**: `IsSign`,
  `thabitWilliamsVal`, `thabitNumber`, `thabitSecondKind`, `williamsFirstKind`,
  `williamsSecondKind`, `thabitWilliamsVal_nonneg`, `thabitWilliamsVal_eq_zero_iff`,
  `thabitWilliamsVal_pos_iff`, `IsSumRepdigitSolution`, `IsDiffRepdigitSolution`.
- **Base $g = 2$ complete classification**: `eq_zero_and_base_eq_of_isSumRepdigitSolution_two`,
  `eq_zero_and_base_eq_of_isDiffRepdigitSolution_two`.
- **Infinite parametric families (Propositions 1 and 2) and exception predicates**:
  `isSumRepdigitSolution_prop_a`, `infinite_sumRepdigitSolution_prop_a`,
  `isSumRepdigitSolution_prop_b`, `infinite_sumRepdigitSolution_prop_b`,
  `isSumRepdigitSolution_prop_c`, `infinite_sumRepdigitSolution_prop_c`,
  `isSumRepdigitSolution_prop_c_eq`,
  `isSumRepdigitSolution_prop_d`, `infinite_sumRepdigitSolution_prop_d`,
  `isSumRepdigitSolution_prop_e`, `infinite_sumRepdigitSolution_prop_e`,
  `isDiffRepdigitSolution_two_zero_mm`, `infinite_diffRepdigitSolution_two_zero_mm`,
  `IsProp12OrderedException`, `IsMulDepSubbaseException`,
  `isSumRepdigitSolution_shift_of_mulDepSubbaseException`, `IsSumOrderedException`,
  `IsSumException`, `isSumOrderedException_of_prop_{a,b,c,d,e}`.

## Source correspondence

- Section 1 (`main.tex`, lines 124–196):
  - Thabit and Williams numbers in base $b$ (lines 126–131): `thabitWilliamsVal`, `thabitNumber`,
    `thabitNumber_two_init`, `thabitSecondKind`, `williamsFirstKind`, `williamsSecondKind`.
  - Definition 1 (`\label{def:repdigit}`, lines 133–138): `IsRepdigit`, `IsDecimalRepdigit`,
    `repdigitVal`, `repdigitVal_eq_mul_pow_sub_one_div`, `isRepdigit_iff_exists_repdigitVal`.
  - Diophantine equations (1) and (2) (`\label{eq:first_sum}`, `\label{eq:second_diff}`,
    lines 140–147): `IsSumRepdigitSolution`, `IsDiffRepdigitSolution`.
  - Proposition 1(a)–(e) and equations (3)–(5) (`\label{prop:infinitely_sum}`, `\label{eq:sum_mp}`,
    `\label{eq:sum_mm}`, `\label{eq:sum_pm}`, lines 152–187):
    `isSumRepdigitSolution_prop_{a,b,c,d,e}`, `infinite_sumRepdigitSolution_prop_{a,b,c,d,e}`,
    `IsProp12OrderedException`, `IsMulDepSubbaseException`, `IsSumOrderedException`,
    `IsSumException`.
  - Proposition 2 and equation (6) (`\label{prop:infinitely_diff}`, `\label{eq:diff_mm}`,
    lines 191–196): `isDiffRepdigitSolution_two_zero_mm`,
    `infinite_diffRepdigitSolution_two_zero_mm`.
- Section 2 (`main.tex`, lines 309–322):
  - Lemma 8 (`\label{lemma:g_2}`, lines 309–322):
    `eq_zero_and_base_eq_of_isSumRepdigitSolution_two`,
    `eq_zero_and_base_eq_of_isDiffRepdigitSolution_two`.

## Formalization notes

- All five infinite parametric families of Proposition 1(a)–(e) (`\label{prop:infinitely_sum}`)
  lie in `IsSumOrderedException` (`isSumOrderedException_of_prop_{a,b,c,d,e}`), and every solution
  in `IsMulDepSubbaseException` is shift-periodic along common-root bases $b = a^\gamma$,
  $g = a^\delta$ (`isSumRepdigitSolution_shift_of_mulDepSubbaseException`).
- Excluding Proposition 2 (`\label{prop:infinitely_diff}`) in the difference equation is
  equivalent to $0 < (b + s_1) b^n + s_2$ (`thabitWilliamsVal_pos_iff`).
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Base-$g$ repdigits -/

/-- Positive integers `N` whose base-`g` expansion (`g ≥ 2`) has all equal digits. -/
abbrev IsRepdigit (g N : ℕ) : Prop := Nat.IsRepdigit g N

@[grind =] theorem isRepdigit_iff {g N : ℕ} :
    IsRepdigit g N ↔ 2 ≤ g ∧ 0 < N ∧ ∀ x ∈ Nat.digits g N, ∀ y ∈ Nat.digits g N, x = y := by
  constructor
  · intro h
    have hg : 2 ≤ g := h.two_le_base
    obtain ⟨hN, d, hd⟩ := (Nat.isRepdigit_iff_pos_and_digits_const hg).mp h
    exact ⟨hg, hN, fun x hx y hy ↦ (hd x hx).trans (hd y hy).symm⟩
  · rintro ⟨hg, hN, hall⟩
    have hne : Nat.digits g N ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    obtain ⟨d, hd_mem⟩ := List.exists_mem_of_ne_nil (Nat.digits g N) hne
    exact (Nat.isRepdigit_iff_pos_and_digits_const hg).mpr
      ⟨hN, d, fun x hx ↦ hall x hx d hd_mem⟩

/-- A positive integer `N` is a decimal repdigit if it is a repdigit in base `10`. -/
abbrev IsDecimalRepdigit (N : ℕ) : Prop := Nat.IsRepdigit 10 N

@[grind =] theorem isDecimalRepdigit_iff {N : ℕ} : IsDecimalRepdigit N ↔ IsRepdigit 10 N := Iff.rfl

/-- Value `d * Nat.repunit g m` of the `m`-digit base-`g` repdigit with digit `d`. -/
abbrev repdigitVal (g d m : ℕ) : ℕ := d * Nat.repunit g m

/-- Definitional unfolding of `repdigitVal g d m`. -/
theorem repdigitVal_def (g d m : ℕ) : repdigitVal g d m = d * Nat.repunit g m := rfl

/-- Closed form `d * (g ^ m - 1) / (g - 1)` of `repdigitVal g d m` when `2 ≤ g`. -/
theorem repdigitVal_eq_mul_pow_sub_one_div {g : ℕ} (hg : 2 ≤ g) (d m : ℕ) :
    repdigitVal g d m = d * (g ^ m - 1) / (g - 1) := by
  rw [repdigitVal_def, ← Nat.mul_div_cancel_left (d * Nat.repunit g m) (by omega : 0 < g - 1),
    mul_left_comm, Nat.sub_one_mul_repunit]

@[simp] theorem repdigitVal_zero_right (g d : ℕ) : repdigitVal g d 0 = 0 := by simp
theorem repdigitVal_zero_mid (g m : ℕ) : repdigitVal g 0 m = 0 := by simp

@[simp] theorem repdigitVal_one_right {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : repdigitVal g d 1 = d := by
  rw [repdigitVal_eq_mul_pow_sub_one_div hg, pow_one]
  exact Nat.mul_div_cancel d (by omega)

/-- For every base `g` and exponent `m`, `g - 1` divides `g ^ m - 1` in `ℕ`. -/
theorem sub_one_dvd_pow_sub_one (g m : ℕ) : (g - 1) ∣ g ^ m - 1 :=
  ⟨Nat.repunit g m, (Nat.sub_one_mul_repunit g m).symm⟩

/-- Clearing `g - 1` from `repdigitVal g d m` when `2 ≤ g` recovers `d * (g ^ m - 1)`. -/
theorem repdigitVal_mul_sub_one {g : ℕ} (hg : 2 ≤ g) (d m : ℕ) :
    repdigitVal g d m * (g - 1) = d * (g ^ m - 1) := by
  rw [repdigitVal_eq_mul_pow_sub_one_div hg,
    Nat.div_mul_cancel (dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one g m) d)]

/-- Integer-cast cleared-denominator identity for `repdigitVal g d m` when `2 ≤ g`. -/
theorem intCast_repdigitVal_mul_sub_one {g : ℕ} (hg : 2 ≤ g) (d m : ℕ) :
    (repdigitVal g d m : ℤ) * ((g : ℤ) - 1) = (d : ℤ) * ((g : ℤ) ^ m - 1) := by
  have hnat := congrArg (Nat.cast (R := ℤ)) (repdigitVal_mul_sub_one hg d m)
  have hg1 : 1 ≤ g := by omega
  simpa [Nat.cast_mul, Nat.cast_sub hg1, Nat.cast_sub (Nat.one_le_pow m g hg1)] using hnat

/-- Real-cast closed form `(d : ℝ) * ((g : ℝ) ^ m - 1) / ((g : ℝ) - 1)` for `repdigitVal g d m`. -/
theorem realCast_repdigitVal {g : ℕ} (hg : 2 ≤ g) (d m : ℕ) :
    (repdigitVal g d m : ℝ) = (d : ℝ) * ((g : ℝ) ^ m - 1) / ((g : ℝ) - 1) := by
  have hg_ne : (g : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ g := mod_cast hg; linarith
  rw [eq_div_iff hg_ne]
  simpa using congrArg (Int.cast (R := ℝ)) (intCast_repdigitVal_mul_sub_one hg d m)

/-- Geometric-series representation `d * ∑ i ∈ Finset.range m, g ^ i` of `repdigitVal g d m`. -/
theorem repdigitVal_eq_geom_sum {g : ℕ} (hg : 2 ≤ g) (d m : ℕ) :
    repdigitVal g d m = d * ∑ i ∈ Finset.range m, g ^ i := by
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < g - 1)
  rw [repdigitVal_mul_sub_one hg, mul_assoc, ← Nat.repunit_def,
    mul_comm (Nat.repunit g m), Nat.sub_one_mul_repunit]

/-- One-step base-`g` shift recurrence `repdigitVal g d (m + 1) = d + g * repdigitVal g d m`. -/
theorem repdigitVal_succ {g : ℕ} (hg : 2 ≤ g) (d m : ℕ) :
    repdigitVal g d (m + 1) = d + g * repdigitVal g d m := by
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < g - 1)
  rw [repdigitVal_def, Nat.repunit_succ', repdigitVal_def]
  ring

/-- For `2 ≤ g`, `1 ≤ d`, and `1 ≤ m`, `repdigitVal g d m` is strictly positive. -/
theorem repdigitVal_pos {g d m : ℕ} (hg : 2 ≤ g) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    0 < repdigitVal g d m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [repdigitVal_succ hg]
  omega

/-- Lower bound `g ^ (m - 1) ≤ repdigitVal g d m` for `2 ≤ g`, `1 ≤ d`, and `1 ≤ m`. -/
theorem pow_pred_le_repdigitVal {g d m : ℕ} (hg : 2 ≤ g) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    g ^ (m - 1) ≤ repdigitVal g d m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => simpa [repdigitVal_one_right hg] using hd
  | succ k ih =>
    rw [repdigitVal_succ hg, pow_succ']
    exact (Nat.mul_le_mul_left g (ih (Nat.succ_pos k))).trans (Nat.le_add_left _ _)

/-- Upper bound `repdigitVal g d m ≤ g ^ m - 1` when `2 ≤ g` and `d ≤ g - 1`. -/
theorem repdigitVal_le_pow_sub_one {g d m : ℕ} (hg : 2 ≤ g) (hd : d ≤ g - 1) :
    repdigitVal g d m ≤ g ^ m - 1 := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < g - 1)
  rw [repdigitVal_mul_sub_one hg, mul_comm (g ^ m - 1) (g - 1)]
  exact Nat.mul_le_mul_right (g ^ m - 1) hd

/-- Strict upper bound `repdigitVal g d m < g ^ m` when `2 ≤ g` and `d ≤ g - 1`. -/
theorem repdigitVal_lt_pow {g d m : ℕ} (hg : 2 ≤ g) (hd : d ≤ g - 1) :
    repdigitVal g d m < g ^ m :=
  have hpos : 1 ≤ g ^ m := Nat.one_le_pow m g (by omega)
  (repdigitVal_le_pow_sub_one hg hd).trans_lt (by omega)

/-- The base-`g` digit list of `repdigitVal g d m` (`2 ≤ g`, `1 ≤ d ≤ g - 1`) is
`List.replicate m d`. -/
theorem digits_repdigitVal {g d m : ℕ} (hg : 2 ≤ g) (hd₁ : 1 ≤ d) (hd₂ : d ≤ g - 1) :
    Nat.digits g (repdigitVal g d m) = List.replicate m d := by
  rcases m with _ | k
  · rw [repdigitVal_zero_right, Nat.digits_zero]
    rfl
  · exact Nat.digits_mul_repunit hg (Nat.succ_pos k) hd₁ (by omega)

/-- For `2 ≤ g`, `N` is a base-`g` repdigit iff `N = repdigitVal g d m` with `1 ≤ d ≤ g - 1`
and `1 ≤ m`. -/
theorem isRepdigit_iff_exists_repdigitVal {g N : ℕ} (hg : 2 ≤ g) :
    IsRepdigit g N ↔ ∃ d m, 1 ≤ d ∧ d ≤ g - 1 ∧ 1 ≤ m ∧ N = repdigitVal g d m := by
  change Nat.IsRepdigit g N ↔ _
  rw [Nat.isRepdigit_iff]
  constructor
  · rintro ⟨m, d, hm, hd₁, hdg, rfl⟩
    exact ⟨d, m, hd₁, by omega, hm, rfl⟩
  · rintro ⟨d, m, hd₁, hd₂, hm, rfl⟩
    exact ⟨m, d, hm, hd₁, by omega, rfl⟩

/-- Uniqueness of `(d, m)` in `repdigitVal g d m` (`2 ≤ g`, `1 ≤ d₁, d₂ ≤ g - 1`, `1 ≤ m₁, m₂`). -/
theorem repdigitVal_inj {g d₁ d₂ m₁ m₂ : ℕ} (hg : 2 ≤ g) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ g - 1)
    (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ g - 1) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h : repdigitVal g d₁ m₁ = repdigitVal g d₂ m₂) : d₁ = d₂ ∧ m₁ = m₂ := by
  have hrep : List.replicate m₁ d₁ = List.replicate m₂ d₂ := by
    rw [← digits_repdigitVal hg hd₁ hd₁', h, digits_repdigitVal hg hd₂ hd₂']
  have hm : m₁ = m₂ := by simpa using congrArg List.length hrep
  subst hm
  have hd : d₁ = d₂ :=
    (List.mem_replicate.mp (hrep ▸ List.mem_replicate.mpr ⟨by omega, rfl⟩)).2
  exact ⟨hd, rfl⟩

/-- Concrete witness that `777` is a decimal repdigit. -/
theorem isDecimalRepdigit_777 : IsDecimalRepdigit 777 := by
  refine ⟨3, 7, by decide, by decide, by decide, ?_⟩
  rw [Nat.repunit_def]
  decide

/-- Concrete witness that `12` is not a decimal repdigit. -/
theorem not_isDecimalRepdigit_12 : ¬ IsDecimalRepdigit 12 := Nat.not_isRepdigit_ten_12

/-! ### Thabit and Williams numbers in base $b$ and repdigit Diophantine equations -/

/-- Predicate asserting that an integer `s` is a unit sign `-1` or `1`. -/
@[expose] def IsSign (s : ℤ) : Prop := s = -1 ∨ s = 1

@[grind =] theorem isSign_iff {s : ℤ} : IsSign s ↔ s = -1 ∨ s = 1 := Iff.rfl

/-- Every sign `s` satisfying `IsSign s` has absolute value `1`. -/
theorem abs_eq_one_of_isSign {s : ℤ} (hs : IsSign s) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Unified value `((b : ℤ) + s₁) * (b : ℤ) ^ n + s₂` for base-`b` Thabit and Williams numbers. -/
@[expose] def thabitWilliamsVal (b n : ℕ) (s₁ s₂ : ℤ) : ℤ := ((b : ℤ) + s₁) * (b : ℤ) ^ n + s₂

/-- Definitional unfolding of `thabitWilliamsVal b n s₁ s₂`. -/
theorem thabitWilliamsVal_def (b n : ℕ) (s₁ s₂ : ℤ) :
    thabitWilliamsVal b n s₁ s₂ = ((b : ℤ) + s₁) * (b : ℤ) ^ n + s₂ := rfl

/-- Thabit number of the first kind in base `b`: `((b : ℤ) + 1) * (b : ℤ) ^ n - 1`. -/
@[expose] def thabitNumber (b n : ℕ) : ℤ := ((b : ℤ) + 1) * (b : ℤ) ^ n - 1

/-- Specialization identifying `thabitNumber b n` with `thabitWilliamsVal b n 1 (-1)`. -/
theorem thabitNumber_eq_thabitWilliamsVal (b n : ℕ) :
    thabitNumber b n = thabitWilliamsVal b n 1 (-1) := sub_eq_add_neg _ _

/-- Initial terms `2, 5, 11, 23, 47` of the classical base-`2` Thabit sequence for `n = 0..4`. -/
theorem thabitNumber_two_init :
    List.map (thabitNumber 2) [0, 1, 2, 3, 4] = [2, 5, 11, 23, 47] := by decide

/-- Thabit number of the second kind in base `b`: `((b : ℤ) + 1) * (b : ℤ) ^ n + 1`. -/
@[expose] def thabitSecondKind (b n : ℕ) : ℤ := ((b : ℤ) + 1) * (b : ℤ) ^ n + 1

/-- Specialization identifying `thabitSecondKind b n` with `thabitWilliamsVal b n 1 1`. -/
theorem thabitSecondKind_eq_thabitWilliamsVal (b n : ℕ) :
    thabitSecondKind b n = thabitWilliamsVal b n 1 1 := rfl

/-- Williams number of the first kind in base `b`: `((b : ℤ) - 1) * (b : ℤ) ^ n - 1`. -/
@[expose] def williamsFirstKind (b n : ℕ) : ℤ := ((b : ℤ) - 1) * (b : ℤ) ^ n - 1

/-- Specialization identifying `williamsFirstKind b n` with `thabitWilliamsVal b n (-1) (-1)`. -/
theorem williamsFirstKind_eq_thabitWilliamsVal (b n : ℕ) :
    williamsFirstKind b n = thabitWilliamsVal b n (-1) (-1) := by
  simp [williamsFirstKind, thabitWilliamsVal, sub_eq_add_neg]

/-- Williams number of the second kind in base `b`: `((b : ℤ) - 1) * (b : ℤ) ^ n + 1`. -/
@[expose] def williamsSecondKind (b n : ℕ) : ℤ := ((b : ℤ) - 1) * (b : ℤ) ^ n + 1

/-- Specialization identifying `williamsSecondKind b n` with `thabitWilliamsVal b n (-1) 1`. -/
theorem williamsSecondKind_eq_thabitWilliamsVal (b n : ℕ) :
    williamsSecondKind b n = thabitWilliamsVal b n (-1) 1 := by
  simp [williamsSecondKind, thabitWilliamsVal, sub_eq_add_neg]

/-- Every Thabit or Williams value in base `b ≥ 2` is nonnegative. -/
theorem thabitWilliamsVal_nonneg {b n : ℕ} {s₁ s₂ : ℤ}
    (hb : 2 ≤ b) (hs₁ : IsSign s₁) (hs₂ : IsSign s₂) :
    0 ≤ thabitWilliamsVal b n s₁ s₂ := by
  rw [thabitWilliamsVal_def]
  have hb1 : (1 : ℤ) ≤ (b : ℤ) + s₁ := by rcases hs₁ with rfl | rfl <;> omega
  have hbn : (1 : ℤ) ≤ (b : ℤ) ^ n := one_le_pow₀ (by omega : (1 : ℤ) ≤ b)
  have hmul : (1 : ℤ) ≤ ((b : ℤ) + s₁) * (b : ℤ) ^ n := one_le_mul_of_one_le_of_one_le hb1 hbn
  rcases hs₂ with rfl | rfl <;> omega

/-- For `b ≥ 2` and signs `s₁, s₂`, `thabitWilliamsVal b n s₁ s₂ = 0` holds if and only if
`(b, n, s₁, s₂) = (2, 0, -1, -1)`. -/
theorem thabitWilliamsVal_eq_zero_iff {b n : ℕ} {s₁ s₂ : ℤ}
    (hb : 2 ≤ b) (hs₁ : IsSign s₁) (hs₂ : IsSign s₂) :
    thabitWilliamsVal b n s₁ s₂ = 0 ↔ b = 2 ∧ n = 0 ∧ s₁ = -1 ∧ s₂ = -1 := by
  constructor
  · intro h0; rw [thabitWilliamsVal_def] at h0
    have hb1 : (1 : ℤ) ≤ (b : ℤ) + s₁ := by rcases hs₁ with rfl | rfl <;> omega
    have hbn : (1 : ℤ) ≤ (b : ℤ) ^ n := one_le_pow₀ (by omega : (1 : ℤ) ≤ b)
    have hmul : (1 : ℤ) ≤ ((b : ℤ) + s₁) * (b : ℤ) ^ n := one_le_mul_of_one_le_of_one_le hb1 hbn
    obtain rfl : s₂ = -1 := by rcases hs₂ with rfl | rfl <;> omega
    have hbn_eq : (b : ℤ) ^ n = 1 := by nlinarith
    have hbs₁_eq : (b : ℤ) + s₁ = 1 := by nlinarith
    have hn0 : n = 0 := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · exact hn0
      · exfalso
        have h2 : (2 : ℤ) ≤ (b : ℤ) ^ n :=
          (by simpa using (by omega : (2 : ℤ) ≤ b) : (2 : ℤ) ≤ (b : ℤ) ^ 1).trans
            (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ b) hn_pos)
        omega
    rcases hs₁ with rfl | rfl <;> omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num [thabitWilliamsVal]

/-- For `b ≥ 2` and signs `s₁, s₂`, `thabitWilliamsVal b n s₁ s₂` is strictly positive if and
only if `(b, n, s₁, s₂) ≠ (2, 0, -1, -1)`. -/
theorem thabitWilliamsVal_pos_iff {b n : ℕ} {s₁ s₂ : ℤ}
    (hb : 2 ≤ b) (hs₁ : IsSign s₁) (hs₂ : IsSign s₂) :
    0 < thabitWilliamsVal b n s₁ s₂ ↔ ¬ (b = 2 ∧ n = 0 ∧ s₁ = -1 ∧ s₂ = -1) := by
  rw [lt_iff_le_and_ne, ne_eq, eq_comm, thabitWilliamsVal_eq_zero_iff hb hs₁ hs₂]
  exact and_iff_right (thabitWilliamsVal_nonneg hb hs₁ hs₂)

/-- Solution predicate for `(b + s₁) * b ^ n + s₂ = repdigitVal g d₁ l + repdigitVal g d₂ m`
with `b, g ≥ 2`, signs `s₁, s₂ ∈ {-1, 1}`, digits `1 ≤ d₁, d₂ ≤ g - 1`, and lengths `l, m ≥ 1`. -/
def IsSumRepdigitSolution (b g : ℕ) (s₁ s₂ : ℤ) (d₁ d₂ l m n : ℕ) : Prop :=
  2 ≤ b ∧ 2 ≤ g ∧ IsSign s₁ ∧ IsSign s₂ ∧ 1 ≤ d₁ ∧ d₁ ≤ g - 1 ∧ 1 ≤ d₂ ∧ d₂ ≤ g - 1 ∧
  1 ≤ l ∧ 1 ≤ m ∧ thabitWilliamsVal b n s₁ s₂ = (repdigitVal g d₁ l : ℤ) + repdigitVal g d₂ m

@[grind =] theorem isSumRepdigitSolution_iff {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n ↔
      2 ≤ b ∧ 2 ≤ g ∧ IsSign s₁ ∧ IsSign s₂ ∧ 1 ≤ d₁ ∧ d₁ ≤ g - 1 ∧ 1 ≤ d₂ ∧ d₂ ≤ g - 1 ∧
      1 ≤ l ∧ 1 ≤ m ∧
      thabitWilliamsVal b n s₁ s₂ = (repdigitVal g d₁ l : ℤ) + repdigitVal g d₂ m := Iff.rfl

/-- Symmetry of `IsSumRepdigitSolution` under swapping `(d₁, l)` and `(d₂, m)`. -/
theorem IsSumRepdigitSolution.swap {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (h : IsSumRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    IsSumRepdigitSolution b g s₁ s₂ d₂ d₁ m l n := by
  rcases h with ⟨hb, hg, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, heq⟩
  exact ⟨hb, hg, hs₁, hs₂, hd₂, hd₂', hd₁, hd₁', hm, hl, by linarith⟩

/-- Solution predicate for `(b + s₁) * b ^ n + s₂ = repdigitVal g d₁ l - repdigitVal g d₂ m`
with `b, g ≥ 2`, signs `s₁, s₂ ∈ {-1, 1}`, digits `1 ≤ d₁, d₂ ≤ g - 1`, and lengths `l, m ≥ 1`. -/
def IsDiffRepdigitSolution (b g : ℕ) (s₁ s₂ : ℤ) (d₁ d₂ l m n : ℕ) : Prop :=
  2 ≤ b ∧ 2 ≤ g ∧ IsSign s₁ ∧ IsSign s₂ ∧ 1 ≤ d₁ ∧ d₁ ≤ g - 1 ∧ 1 ≤ d₂ ∧ d₂ ≤ g - 1 ∧
  1 ≤ l ∧ 1 ≤ m ∧ thabitWilliamsVal b n s₁ s₂ = (repdigitVal g d₁ l : ℤ) - repdigitVal g d₂ m

@[grind =] theorem isDiffRepdigitSolution_iff {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n ↔
      2 ≤ b ∧ 2 ≤ g ∧ IsSign s₁ ∧ IsSign s₂ ∧ 1 ≤ d₁ ∧ d₁ ≤ g - 1 ∧ 1 ≤ d₂ ∧ d₂ ≤ g - 1 ∧
      1 ≤ l ∧ 1 ≤ m ∧
      thabitWilliamsVal b n s₁ s₂ = (repdigitVal g d₁ l : ℤ) - repdigitVal g d₂ m := Iff.rfl

/-! ### Complete solution in base $g = 2$ -/

private lemma n_eq_zero_of_even_thabitWilliamsVal {b n : ℕ} {s₁ s₂ k : ℤ}
    (hs₁ : IsSign s₁) (hs₂ : IsSign s₂)
    (heven : thabitWilliamsVal b n s₁ s₂ = 2 * k) : n = 0 := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · exact hn0
  · exfalso
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
    have hprod_even : ∃ q : ℤ, ((b : ℤ) + s₁) * (b : ℤ) = 2 * q := by
      rcases Int.even_or_odd (b : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨(r + r + s₁) * r, by rw [hr]; ring⟩
      · rcases hs₁ with rfl | rfl
        · exact ⟨r * (2 * r + 1), by rw [hr]; ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by rw [hr]; ring⟩
    obtain ⟨q, hq⟩ := hprod_even
    rw [thabitWilliamsVal_def, pow_succ', ← mul_assoc, hq] at heven
    have hs2 : s₂ = 2 * (k - q * (b : ℤ) ^ n') := by linarith
    rcases hs₂ with rfl | rfl <;> omega

private lemma intCast_repdigitVal_two_one (m : ℕ) :
    (repdigitVal 2 1 m : ℤ) = (2 : ℤ) ^ m - 1 := by
  simpa using intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 2) 1 m

/-- Every base-`2` sum-of-two-repdigits solution has digits `d₁ = d₂ = 1`, exponent `n = 0`,
and base `b = (2 ^ l - 1) + (2 ^ m - 1) - s₁ - s₂`. -/
theorem eq_zero_and_base_eq_of_isSumRepdigitSolution_two {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (h : IsSumRepdigitSolution b 2 s₁ s₂ d₁ d₂ l m n) :
    d₁ = 1 ∧ d₂ = 1 ∧ n = 0 ∧ (b : ℤ) = (2 ^ l - 1) + (2 ^ m - 1) - s₁ - s₂ := by
  rcases h with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, heq⟩
  obtain ⟨rfl, rfl⟩ : d₁ = 1 ∧ d₂ = 1 := ⟨by omega, by omega⟩
  rw [intCast_repdigitVal_two_one, intCast_repdigitVal_two_one] at heq
  obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm
  have heven : thabitWilliamsVal b n s₁ s₂ = 2 * ((2 : ℤ) ^ l' + (2 : ℤ) ^ m' - 1) := by
    rw [heq, hl', hm', pow_succ, pow_succ]; ring
  obtain rfl : n = 0 := n_eq_zero_of_even_thabitWilliamsVal hs₁ hs₂ heven
  rw [thabitWilliamsVal_def, pow_zero, mul_one] at heq
  exact ⟨rfl, rfl, rfl, by linarith⟩

/-- Every base-`2` difference-of-two-repdigits solution has digits `d₁ = d₂ = 1`, exponent `n = 0`,
and base `b = (2 ^ l - 1) - (2 ^ m - 1) - s₁ - s₂`. -/
theorem eq_zero_and_base_eq_of_isDiffRepdigitSolution_two {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (h : IsDiffRepdigitSolution b 2 s₁ s₂ d₁ d₂ l m n) :
    d₁ = 1 ∧ d₂ = 1 ∧ n = 0 ∧ (b : ℤ) = (2 ^ l - 1) - (2 ^ m - 1) - s₁ - s₂ := by
  rcases h with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, heq⟩
  obtain ⟨rfl, rfl⟩ : d₁ = 1 ∧ d₂ = 1 := ⟨by omega, by omega⟩
  rw [intCast_repdigitVal_two_one, intCast_repdigitVal_two_one] at heq
  obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm
  have heven : thabitWilliamsVal b n s₁ s₂ = 2 * ((2 : ℤ) ^ l' - (2 : ℤ) ^ m') := by
    rw [heq, hl', hm', pow_succ, pow_succ]; ring
  obtain rfl : n = 0 := n_eq_zero_of_even_thabitWilliamsVal hs₁ hs₂ heven
  rw [thabitWilliamsVal_def, pow_zero, mul_one] at heq
  exact ⟨rfl, rfl, rfl, by linarith⟩

/-! ### Infinite parametric families (Propositions 1 and 2) and exception predicates -/

private lemma four_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k :=
  (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by omega) hk

private lemma exists_nat_linear_diophantine {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hcop : Nat.Coprime α β) (k : ℕ) :
    ∃ l₀ n₀ : ℕ, 1 ≤ l₀ ∧ β * n₀ = α * l₀ + k := by
  have hbez := Nat.gcd_eq_gcd_ab α β
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set u : ℤ := -(k : ℤ) * Nat.gcdA α β
  set v : ℤ := (k : ℤ) * Nat.gcdB α β
  have huv : (β : ℤ) * v = (α : ℤ) * u + (k : ℤ) := by
    have hmul := congrArg (fun x : ℤ ↦ (k : ℤ) * x) hbez
    dsimp only [u, v]
    linarith
  set C : ℕ := u.natAbs + v.natAbs + 1
  have hu_pos : (1 : ℤ) ≤ u + (C : ℤ) * (β : ℤ) := by
    have h1 : (C : ℤ) ≤ (C : ℤ) * (β : ℤ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg C) (by exact_mod_cast hβ)
    have h2 : -(u.natAbs : ℤ) ≤ u := by omega
    have h3 : (u.natAbs : ℤ) + 1 ≤ (C : ℤ) := by dsimp only [C]; omega
    linarith
  have hv_pos : (1 : ℤ) ≤ v + (C : ℤ) * (α : ℤ) := by
    have h1 : (C : ℤ) ≤ (C : ℤ) * (α : ℤ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg C) (by exact_mod_cast hα)
    have h2 : -(v.natAbs : ℤ) ≤ v := by omega
    have h3 : (v.natAbs : ℤ) + 1 ≤ (C : ℤ) := by dsimp only [C]; omega
    linarith
  refine ⟨(u + (C : ℤ) * (β : ℤ)).toNat, (v + (C : ℤ) * (α : ℤ)).toNat, by omega, ?_⟩
  zify
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  linarith

/-- Proposition 1(a): when `b = 2` and `g = 2 ^ k` (`k ≥ 2`), every `m ≥ 1` gives
`(2, 2 ^ k - 1, 1, m, m * k)` solving `(b - 1) b ^ n + 1 = R_g(d₁, l) + R_g(d₂, m)`. -/
theorem isSumRepdigitSolution_prop_a {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    IsSumRepdigitSolution 2 (2 ^ k) (-1) 1 2 (2 ^ k - 1) 1 m (m * k) := by
  have hg4 : 4 ≤ 2 ^ k := four_le_two_pow hk
  have hg2 : 2 ≤ 2 ^ k := by omega
  refine ⟨by omega, hg2, Or.inl rfl, Or.inr rfl, by omega, by omega, by omega, by omega,
    by omega, hm, ?_⟩
  have hne : ((2 ^ k : ℕ) : ℤ) - 1 ≠ 0 := by have : (4 : ℤ) ≤ (2 ^ k : ℕ) := mod_cast hg4; omega
  apply mul_right_cancel₀ hne
  rw [add_mul, intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2,
    thabitWilliamsVal_def, Nat.cast_sub (by omega : 1 ≤ 2 ^ k), Nat.cast_pow]
  push_cast; rw [← pow_mul, mul_comm m k]; ring

/-- Infinitude of solutions in Proposition 1(a) when `b = 2` and `g = 2 ^ k` (`k ≥ 2`). -/
theorem infinite_sumRepdigitSolution_prop_a {k : ℕ} (hk : 2 ≤ k) :
    Set.Infinite {p : ℕ × ℕ × ℕ × ℕ × ℕ |
      p.1 = 2 ∧ p.2.1 = 2 ^ k - 1 ∧ p.2.2.1 = 1 ∧
      IsSumRepdigitSolution 2 (2 ^ k) (-1) 1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ (2, 2 ^ k - 1, 1, t + 1, (t + 1) * k)) ?_ ?_
  · intro t₁ t₂ h; have : t₁ + 1 = t₂ + 1 := congrArg (fun p ↦ p.2.2.2.1) h; omega
  · exact fun t ↦ ⟨rfl, rfl, rfl, isSumRepdigitSolution_prop_a hk (Nat.le_add_left 1 t)⟩

/-- Proposition 1(b): when `b = 2`, `g = 2 ^ k` (`k ≥ 2`), and `1 ≤ d₁ ≤ 2 ^ k - 2`, every `m ≥ 1`
gives `(d₁, 2 ^ k - 1 - d₁, m, m, m * k)` solving `(b - 1) b ^ n - 1 = R_g(d₁, l) + R_g(d₂, m)`. -/
theorem isSumRepdigitSolution_prop_b {k d₁ m : ℕ} (hk : 2 ≤ k) (hd₁ : 1 ≤ d₁)
    (hd₁' : d₁ ≤ 2 ^ k - 2) (hm : 1 ≤ m) :
    IsSumRepdigitSolution 2 (2 ^ k) (-1) (-1) d₁ (2 ^ k - 1 - d₁) m m (m * k) := by
  have hg4 : 4 ≤ 2 ^ k := four_le_two_pow hk
  have hg2 : 2 ≤ 2 ^ k := by omega
  refine ⟨by omega, hg2, Or.inl rfl, Or.inl rfl, hd₁, by omega, by omega, by omega, hm, hm, ?_⟩
  have hne : ((2 ^ k : ℕ) : ℤ) - 1 ≠ 0 := by have : (4 : ℤ) ≤ (2 ^ k : ℕ) := mod_cast hg4; omega
  apply mul_right_cancel₀ hne
  rw [add_mul, intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2,
    thabitWilliamsVal_def, Nat.cast_sub (by omega : d₁ ≤ 2 ^ k - 1),
    Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]
  push_cast; rw [← pow_mul, mul_comm m k]; ring

/-- Infinitude of solutions in Proposition 1(b) when `b = 2` and `g = 2 ^ k` (`k ≥ 2`), for each
fixed digit `1 ≤ d₁ ≤ 2 ^ k - 2`. -/
theorem infinite_sumRepdigitSolution_prop_b {k d₁ : ℕ} (hk : 2 ≤ k) (hd₁ : 1 ≤ d₁)
    (hd₁' : d₁ ≤ 2 ^ k - 2) :
    Set.Infinite {p : ℕ × ℕ × ℕ × ℕ × ℕ |
      p.1 = d₁ ∧ p.2.1 = 2 ^ k - 1 - d₁ ∧
      IsSumRepdigitSolution 2 (2 ^ k) (-1) (-1) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ (d₁, 2 ^ k - 1 - d₁, t + 1, t + 1, (t + 1) * k)) ?_ ?_
  · intro t₁ t₂ h; have : t₁ + 1 = t₂ + 1 := congrArg (fun p ↦ p.2.2.1) h; omega
  · exact fun t ↦ ⟨rfl, rfl, isSumRepdigitSolution_prop_b hk hd₁ hd₁' (Nat.le_add_left 1 t)⟩

/-- Proposition 1(c): for `b = a ^ β`, `g = a ^ α` (`a ≥ 2`, `1 ≤ β ≤ α`), `0 ≤ k ≤ α - β`
(with `0 < k` if `b = 2`), and `l ≥ 1`, `n` satisfying `β * n = α * l + k`, the quintuple
`(a ^ α - a ^ k * (a ^ β - 1), a ^ k * (a ^ β - 1) - 1, l, l + 1, n)` solves
`(b - 1) b ^ n - 1 = R_g(d₁, l) + R_g(d₂, m)`. -/
theorem isSumRepdigitSolution_prop_c {a α β k l n : ℕ}
    (ha : 2 ≤ a) (hβ : 1 ≤ β) (hβα : β ≤ α)
    (hk : k ≤ α - β) (hk2 : a ^ β = 2 → 0 < k)
    (hl : 1 ≤ l) (hlin : β * n = α * l + k) :
    IsSumRepdigitSolution (a ^ β) (a ^ α) (-1) (-1)
      (a ^ α - a ^ k * (a ^ β - 1)) (a ^ k * (a ^ β - 1) - 1) l (l + 1) n := by
  have hb2 : 2 ≤ a ^ β :=
    (by simpa using ha : 2 ≤ a ^ 1).trans (Nat.pow_le_pow_right (by omega) hβ)
  have hg2 : 2 ≤ a ^ α := hb2.trans (Nat.pow_le_pow_right (by omega) hβα)
  have hge2 : 2 ≤ a ^ k * (a ^ β - 1) := by
    by_cases h2 : a ^ β = 2
    · have hk_pos : 1 ≤ k := hk2 h2
      have hak : 2 ≤ a ^ k :=
        (by simpa using ha : 2 ≤ a ^ 1).trans (Nat.pow_le_pow_right (by omega) hk_pos)
      rw [h2]; omega
    · have h3 : 2 ≤ a ^ β - 1 := by omega
      exact h3.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hle_top : a ^ k * (a ^ β - 1) ≤ a ^ α - 1 := by
    have hpow_le : a ^ (k + β) ≤ a ^ α := Nat.pow_le_pow_right (by omega) (by omega)
    have hak_pos : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have hmul : a ^ k * (a ^ β - 1) + a ^ k = a ^ (k + β) := by
      rw [pow_add, ← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  refine ⟨hb2, hg2, Or.inl rfl, Or.inl rfl, by omega, by omega, by omega, by omega,
    hl, by omega, ?_⟩
  have hne : ((a ^ α : ℕ) : ℤ) - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ (a ^ α : ℕ) := mod_cast hg2; omega
  apply mul_right_cancel₀ hne
  rw [add_mul, intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2,
    thabitWilliamsVal_def,
    Nat.cast_sub (by omega : a ^ k * (a ^ β - 1) ≤ a ^ α),
    Nat.cast_sub (by omega : 1 ≤ a ^ k * (a ^ β - 1)),
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a ^ β), pow_succ]
  have hpow : (((a ^ β : ℕ) : ℤ)) ^ n = ((a : ℤ) ^ k) * (((a ^ α : ℕ) : ℤ)) ^ l := by
    push_cast; rw [← pow_mul, ← pow_mul, ← pow_add, hlin, add_comm]
  rw [hpow]; push_cast; ring

/-- Infinitude of solutions in Proposition 1(c) when `b = a ^ β`, `g = a ^ α` (`a ≥ 2`), with
either `β < α` and `gcd(α, β) = 1`, or `α = β` and `b ≠ 2`, for each `0 ≤ k ≤ α - β`
(`0 < k` if `b = 2`). -/
theorem infinite_sumRepdigitSolution_prop_c {a α β k : ℕ}
    (ha : 2 ≤ a) (hβ : 1 ≤ β)
    (hαβ : (β < α ∧ Nat.Coprime α β) ∨ (α = β ∧ a ^ β ≠ 2))
    (hk : k ≤ α - β) (hk2 : a ^ β = 2 → 0 < k) :
    Set.Infinite {p : ℕ × ℕ × ℕ × ℕ × ℕ |
      p.1 = a ^ α - a ^ k * (a ^ β - 1) ∧ p.2.1 = a ^ k * (a ^ β - 1) - 1 ∧
      p.2.2.2.1 = p.2.2.1 + 1 ∧ p.2.2.1 ≤ p.2.2.2.2 ∧
      β * p.2.2.2.2 = α * p.2.2.1 + k ∧
      IsSumRepdigitSolution (a ^ β) (a ^ α) (-1) (-1)
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  rcases hαβ with ⟨hβα, hcop⟩ | ⟨rfl, hne2⟩
  · obtain ⟨l₀, n₀, hl₀, hlin₀⟩ := exists_nat_linear_diophantine (by omega) hβ hcop k
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℕ ↦ (a ^ α - a ^ k * (a ^ β - 1), a ^ k * (a ^ β - 1) - 1,
        l₀ + t * β, l₀ + t * β + 1, n₀ + t * α)) ?_ ?_
    · intro t₁ t₂ h
      have h1 : l₀ + t₁ * β = l₀ + t₂ * β := congrArg (fun p ↦ p.2.2.1) h
      have h2 : t₁ * β = t₂ * β := by omega
      exact Nat.eq_of_mul_eq_mul_right hβ h2
    · intro t
      have hlin : β * (n₀ + t * α) = α * (l₀ + t * β) + k := by
        calc β * (n₀ + t * α) = β * n₀ + t * (β * α) := by ring
          _ = α * l₀ + k + t * (β * α) := by rw [hlin₀]
          _ = α * (l₀ + t * β) + k := by ring
      have hle : l₀ + t * β ≤ n₀ + t * α := by
        have hmul : β * (l₀ + t * β) ≤ β * (n₀ + t * α) := by
          rw [hlin]
          exact (Nat.mul_le_mul_right _ hβα.le).trans (Nat.le_add_right _ k)
        exact Nat.le_of_mul_le_mul_left hmul hβ
      exact ⟨rfl, rfl, rfl, hle, hlin,
        isSumRepdigitSolution_prop_c ha hβ hβα.le hk hk2 (Nat.le_add_right_of_le hl₀) hlin⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℕ ↦ (a ^ α - a ^ 0 * (a ^ α - 1), a ^ 0 * (a ^ α - 1) - 1,
        t + 1, t + 2, t + 1)) ?_ ?_
    · intro t₁ t₂ h
      have : t₁ + 1 = t₂ + 1 := congrArg (fun p ↦ p.2.2.1) h
      omega
    · intro t
      have hlin : α * (t + 1) = α * (t + 1) + 0 := by ring
      exact ⟨rfl, rfl, rfl, le_rfl, hlin,
        isSumRepdigitSolution_prop_c ha hβ le_rfl (by omega) hk2 (Nat.le_add_left 1 t) hlin⟩

/-- Equal-base specialization of Proposition 1(c): when `b = g ≥ 3`, every `n ≥ 1` gives
`(1, g - 2, n, n + 1, n)`. -/
theorem isSumRepdigitSolution_prop_c_eq {g n : ℕ} (hg : 3 ≤ g) (hn : 1 ≤ n) :
    IsSumRepdigitSolution g g (-1) (-1) 1 (g - 2) n (n + 1) n := by
  have h := isSumRepdigitSolution_prop_c (a := g) (α := 1) (β := 1) (k := 0) (l := n) (n := n)
    (by omega) le_rfl le_rfl (by omega) (by simp; omega) hn (by ring)
  have h1 : g - (g - 1) = 1 := by omega
  have h2 : g - 1 - 1 = g - 2 := by omega
  simpa [h1, h2] using h

/-- Proposition 1(d): for `b = a ^ β`, `g = a ^ α` (`a ≥ 2`, `1 ≤ β < α`), `0 ≤ k < α - β`,
and `l ≥ 1`, `n` satisfying `β * n = α * l + k`, the quintuple
`(a ^ α - a ^ k * (a ^ β + 1), a ^ k * (a ^ β + 1) - 1, l, l + 1, n)` solves
`(b + 1) b ^ n - 1 = R_g(d₁, l) + R_g(d₂, m)`. -/
theorem isSumRepdigitSolution_prop_d {a α β k l n : ℕ}
    (ha : 2 ≤ a) (hβ : 1 ≤ β) (hβα : β < α) (hk : k < α - β)
    (hl : 1 ≤ l) (hlin : β * n = α * l + k) :
    IsSumRepdigitSolution (a ^ β) (a ^ α) 1 (-1)
      (a ^ α - a ^ k * (a ^ β + 1)) (a ^ k * (a ^ β + 1) - 1) l (l + 1) n := by
  have hb2 : 2 ≤ a ^ β :=
    (by simpa using ha : 2 ≤ a ^ 1).trans (Nat.pow_le_pow_right (by omega) hβ)
  have hg2 : 2 ≤ a ^ α := hb2.trans (Nat.pow_le_pow_right (by omega) hβα.le)
  have hge3 : 3 ≤ a ^ k * (a ^ β + 1) :=
    (by omega : 3 ≤ a ^ β + 1).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hlt_top : a ^ k * (a ^ β + 1) < a ^ α := by
    have h1 : a ^ k < a ^ (k + β) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : a ^ k * (a ^ β + 1) = a ^ (k + β) + a ^ k := by rw [mul_add, mul_one, pow_add]
    have h3 : 2 * a ^ (k + β) ≤ a ^ (k + β + 1) := by
      rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ ha
    have h4 : a ^ (k + β + 1) ≤ a ^ α := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨hb2, hg2, Or.inr rfl, Or.inl rfl, by omega, by omega, by omega, by omega,
    hl, by omega, ?_⟩
  have hne : ((a ^ α : ℕ) : ℤ) - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ (a ^ α : ℕ) := mod_cast hg2; omega
  apply mul_right_cancel₀ hne
  rw [add_mul, intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2,
    thabitWilliamsVal_def,
    Nat.cast_sub hlt_top.le,
    Nat.cast_sub (by omega : 1 ≤ a ^ k * (a ^ β + 1)),
    Nat.cast_mul, Nat.cast_add, pow_succ]
  have hpow : (((a ^ β : ℕ) : ℤ)) ^ n = ((a : ℤ) ^ k) * (((a ^ α : ℕ) : ℤ)) ^ l := by
    push_cast; rw [← pow_mul, ← pow_mul, ← pow_add, hlin, add_comm]
  rw [hpow]; push_cast; ring

/-- Infinitude of solutions in Proposition 1(d) when `b = a ^ β`, `g = a ^ α` (`a ≥ 2`,
`1 ≤ β < α`, `gcd(α, β) = 1`), and `0 ≤ k < α - β`. -/
theorem infinite_sumRepdigitSolution_prop_d {a α β k : ℕ}
    (ha : 2 ≤ a) (hβ : 1 ≤ β) (hβα : β < α) (hcop : Nat.Coprime α β) (hk : k < α - β) :
    Set.Infinite {p : ℕ × ℕ × ℕ × ℕ × ℕ |
      p.1 = a ^ α - a ^ k * (a ^ β + 1) ∧ p.2.1 = a ^ k * (a ^ β + 1) - 1 ∧
      p.2.2.2.1 = p.2.2.1 + 1 ∧ p.2.2.1 < p.2.2.2.2 ∧
      β * p.2.2.2.2 = α * p.2.2.1 + k ∧
      IsSumRepdigitSolution (a ^ β) (a ^ α) 1 (-1)
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  obtain ⟨l₀, n₀, hl₀, hlin₀⟩ := exists_nat_linear_diophantine (by omega) hβ hcop k
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ (a ^ α - a ^ k * (a ^ β + 1), a ^ k * (a ^ β + 1) - 1,
      l₀ + t * β, l₀ + t * β + 1, n₀ + t * α)) ?_ ?_
  · intro t₁ t₂ h
    have h1 : l₀ + t₁ * β = l₀ + t₂ * β := congrArg (fun p ↦ p.2.2.1) h
    have h2 : t₁ * β = t₂ * β := by omega
    exact Nat.eq_of_mul_eq_mul_right hβ h2
  · intro t
    have hlin : β * (n₀ + t * α) = α * (l₀ + t * β) + k := by
      calc β * (n₀ + t * α) = β * n₀ + t * (β * α) := by ring
        _ = α * l₀ + k + t * (β * α) := by rw [hlin₀]
        _ = α * (l₀ + t * β) + k := by ring
    have hlt : l₀ + t * β < n₀ + t * α := by
      have hmul : β * (l₀ + t * β) < β * (n₀ + t * α) := by
        rw [hlin]
        have hpos : 0 < l₀ + t * β := by omega
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hβα hpos) (Nat.le_add_right _ k)
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact ⟨rfl, rfl, rfl, hlt, hlin,
      isSumRepdigitSolution_prop_d ha hβ hβα hk (Nat.le_add_right_of_le hl₀) hlin⟩

/-- Proposition 1(e): when `b = 2 ^ k` and `g = 2 ^ (k + 1)` (`k ≥ 1`), every `t ≥ 1` gives
`(g - 2, 1, k * (t + 1) - 1, k * (t + 1) + 1, (k + 1) * t + k)` solving
`(b + 1) b ^ n - 1 = R_g(d₁, l) + R_g(d₂, m)`. -/
theorem isSumRepdigitSolution_prop_e {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsSumRepdigitSolution (2 ^ k) (2 ^ (k + 1)) 1 (-1)
      (2 ^ (k + 1) - 2) 1 (k * (t + 1) - 1) (k * (t + 1) + 1) ((k + 1) * t + k) := by
  have hb2 : 2 ≤ 2 ^ k :=
    (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) hk)
  have hg4 : 4 ≤ 2 ^ (k + 1) := four_le_two_pow (by omega)
  have hg2 : 2 ≤ 2 ^ (k + 1) := by omega
  have hl_ge : 2 ≤ k * (t + 1) := by nlinarith
  refine ⟨hb2, hg2, Or.inr rfl, Or.inl rfl, by omega, by omega, by omega, by omega,
    by omega, by omega, ?_⟩
  have hne : ((2 ^ (k + 1) : ℕ) : ℤ) - 1 ≠ 0 := by
    have : (4 : ℤ) ≤ (2 ^ (k + 1) : ℕ) := mod_cast hg4; omega
  apply mul_right_cancel₀ hne
  conv_rhs => rw [add_mul]
  rw [intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2,
    thabitWilliamsVal_def, Nat.cast_sub (by omega : 2 ≤ 2 ^ (k + 1))]
  have hsplit : k * (t + 1) + 1 = (k * (t + 1) - 1) + 2 := by omega
  have hexp : k * ((k + 1) * t + k) = (k + 1) * (k * (t + 1) - 1) + 1 := by
    zify [show 1 ≤ k * (t + 1) by omega]; ring
  have hpow : (((2 ^ k : ℕ) : ℤ)) ^ ((k + 1) * t + k) =
      2 * (((2 ^ (k + 1) : ℕ) : ℤ)) ^ (k * (t + 1) - 1) := by
    push_cast
    rw [← pow_mul, ← pow_mul, hexp, pow_succ']
  rw [hsplit, hpow, pow_add]
  push_cast
  rw [pow_succ]
  ring

/-- Infinitude of solutions in Proposition 1(e) when `b = 2 ^ k` and `g = 2 ^ (k + 1)` (`k ≥ 1`). -/
theorem infinite_sumRepdigitSolution_prop_e {k : ℕ} (hk : 1 ≤ k) :
    Set.Infinite {p : ℕ × ℕ × ℕ × ℕ × ℕ |
      p.1 = 2 ^ (k + 1) - 2 ∧ p.2.1 = 1 ∧
      IsSumRepdigitSolution (2 ^ k) (2 ^ (k + 1)) 1 (-1)
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ (2 ^ (k + 1) - 2, 1,
      k * (t + 2) - 1, k * (t + 2) + 1, (k + 1) * (t + 1) + k)) ?_ ?_
  · intro t₁ t₂ h
    have h1 : k * (t₁ + 2) + 1 = k * (t₂ + 2) + 1 := congrArg (fun p ↦ p.2.2.2.1) h
    have h2 : k * (t₁ + 2) = k * (t₂ + 2) := by omega
    have h3 := Nat.eq_of_mul_eq_mul_left hk h2
    omega
  · exact fun t ↦ ⟨rfl, rfl, isSumRepdigitSolution_prop_e hk (Nat.le_add_left 1 t)⟩

/-- Proposition 2: equal-repdigit infinite family for the difference equation at
`(b, n, s₁, s₂) = (2, 0, -1, -1)`; every digit `1 ≤ d ≤ g - 1` and length `l ≥ 1` gives
`(d, d, l, l, 0)` in any base `g ≥ 2`. -/
theorem isDiffRepdigitSolution_two_zero_mm {g d l : ℕ}
    (hg : 2 ≤ g) (hd₁ : 1 ≤ d) (hd₂ : d ≤ g - 1) (hl : 1 ≤ l) :
    IsDiffRepdigitSolution 2 g (-1) (-1) d d l l 0 :=
  ⟨by omega, hg, Or.inl rfl, Or.inl rfl, hd₁, hd₂, hd₁, hd₂, hl, hl, by simp [thabitWilliamsVal]⟩

/-- Infinitude of solutions in Proposition 2 for every base `g ≥ 2`. -/
theorem infinite_diffRepdigitSolution_two_zero_mm {g : ℕ} (hg : 2 ≤ g) :
    Set.Infinite {p : ℕ × ℕ × ℕ × ℕ × ℕ |
      IsDiffRepdigitSolution 2 g (-1) (-1) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ∧
        p.2.2.2.2 = 0} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ (1, 1, t + 1, t + 1, 0)) ?_ ?_
  · intro t₁ t₂ h; have : t₁ + 1 = t₂ + 1 := congrArg (fun p ↦ p.2.2.1) h; omega
  · exact fun t ↦ ⟨isDiffRepdigitSolution_two_zero_mm hg (le_refl 1)
      (Nat.le_sub_one_of_lt hg) (Nat.le_add_left 1 t), rfl⟩

/-- Ordered (`l ≤ m`) predicate for Proposition 1(a), Proposition 1(b), and the equal-base
(`b = g ≥ 3`) case of Proposition 1(c). -/
def IsProp12OrderedException (b g : ℕ) (s₁ s₂ : ℤ) (d₁ d₂ l m n : ℕ) : Prop :=
  (b = 2 ∧ s₁ = -1 ∧ s₂ = 1 ∧ ∃ k ≥ 2, g = 2 ^ k ∧ d₁ = 2 ∧ d₂ = g - 1 ∧ l = 1 ∧ n = m * k) ∨
  (b = 2 ∧ s₁ = -1 ∧ s₂ = -1 ∧
    ∃ k ≥ 2, g = 2 ^ k ∧ d₁ + d₂ = g - 1 ∧ l = m ∧ n = m * k) ∨
  (3 ≤ g ∧ b = g ∧ s₁ = -1 ∧ s₂ = -1 ∧ d₁ = 1 ∧ d₂ = g - 2 ∧ m = l + 1 ∧ n = l)

@[grind =] theorem isProp12OrderedException_iff {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    IsProp12OrderedException b g s₁ s₂ d₁ d₂ l m n ↔
      (b = 2 ∧ s₁ = -1 ∧ s₂ = 1 ∧
        ∃ k ≥ 2, g = 2 ^ k ∧ d₁ = 2 ∧ d₂ = g - 1 ∧ l = 1 ∧ n = m * k) ∨
      (b = 2 ∧ s₁ = -1 ∧ s₂ = -1 ∧
        ∃ k ≥ 2, g = 2 ^ k ∧ d₁ + d₂ = g - 1 ∧ l = m ∧ n = m * k) ∨
      (3 ≤ g ∧ b = g ∧ s₁ = -1 ∧ s₂ = -1 ∧ d₁ = 1 ∧ d₂ = g - 2 ∧ m = l + 1 ∧ n = l) := Iff.rfl

/-- Ordered (`l ≤ m`) predicate for the common-root subbase family where `b = a ^ γ`, `g = a ^ δ`
(`2 ≤ a`, `1 ≤ γ < δ`), `s₂ = -1`, `d₁ + d₂ = g - 1`, and
`(b + s₁) b ^ n = g ^ l (1 + repdigitVal g d₂ (m - l))`. This subsumes the `β < α` branch of
Proposition 1(c), Proposition 1(d), and Proposition 1(e). -/
def IsMulDepSubbaseException (b g : ℕ) (s₁ s₂ : ℤ) (d₁ d₂ l m n : ℕ) : Prop :=
  s₂ = -1 ∧ d₁ + d₂ = g - 1 ∧ l ≤ m ∧
  ((b : ℤ) + s₁) * (b : ℤ) ^ n = (g : ℤ) ^ l * (1 + (repdigitVal g d₂ (m - l) : ℤ)) ∧
  ∃ a γ δ : ℕ, 2 ≤ a ∧ 1 ≤ γ ∧ γ < δ ∧ b = a ^ γ ∧ g = a ^ δ

@[grind =] theorem isMulDepSubbaseException_iff {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    IsMulDepSubbaseException b g s₁ s₂ d₁ d₂ l m n ↔
      s₂ = -1 ∧ d₁ + d₂ = g - 1 ∧ l ≤ m ∧
      ((b : ℤ) + s₁) * (b : ℤ) ^ n = (g : ℤ) ^ l * (1 + (repdigitVal g d₂ (m - l) : ℤ)) ∧
      ∃ a γ δ : ℕ, 2 ≤ a ∧ 1 ≤ γ ∧ γ < δ ∧ b = a ^ γ ∧ g = a ^ δ := Iff.rfl

/-- Shift-periodicity along common-root bases `b = a ^ γ` and `g = a ^ δ`: every solution with
`s₂ = -1`, `d₁ + d₂ = g - 1`, `l ≤ m`, and `(b + s₁) b ^ n = g ^ l (1 + repdigitVal g d₂ (m - l))`
shifts to `(l + t * γ, m + t * γ, n + t * δ)` for all `t : ℕ`. -/
theorem isSumRepdigitSolution_shift_of_mulDepSubbaseException
    {b g a γ δ : ℕ} {s₁ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b g s₁ (-1) d₁ d₂ l m n)
    (hd : d₁ + d₂ = g - 1) (hlm : l ≤ m)
    (heq : ((b : ℤ) + s₁) * (b : ℤ) ^ n = (g : ℤ) ^ l * (1 + (repdigitVal g d₂ (m - l) : ℤ)))
    (hb : b = a ^ γ) (hg : g = a ^ δ) (t : ℕ) :
    IsSumRepdigitSolution b g s₁ (-1) d₁ d₂ (l + t * γ) (m + t * γ) (n + t * δ) := by
  rcases hsol with ⟨hb2, hg2, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, _⟩
  refine ⟨hb2, hg2, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', by omega, by omega, ?_⟩
  have hpow_shift : (b : ℤ) ^ (t * δ) = (g : ℤ) ^ (t * γ) := by
    rw [hb, hg]; push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hshift_eq : ((b : ℤ) + s₁) * (b : ℤ) ^ (n + t * δ) =
      (g : ℤ) ^ (l + t * γ) * (1 + (repdigitVal g d₂ (m - l) : ℤ)) := by
    rw [pow_add, ← mul_assoc, heq, hpow_shift, pow_add]; ring
  apply mul_right_cancel₀ (b := (g : ℤ) - 1) (by omega)
  have hd_cast : (d₁ : ℤ) + (d₂ : ℤ) = (g : ℤ) - 1 := by
    simpa [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ g)] using congrArg (Nat.cast (R := ℤ)) hd
  have hm_split : m + t * γ = (l + t * γ) + (m - l) := by omega
  calc
    thabitWilliamsVal b (n + t * δ) s₁ (-1) * ((g : ℤ) - 1)
        = (g : ℤ) ^ (l + t * γ) *
            (((g : ℤ) - 1) + (repdigitVal g d₂ (m - l) : ℤ) * ((g : ℤ) - 1)) - ((g : ℤ) - 1) := by
          rw [thabitWilliamsVal_def, hshift_eq]; ring
    _ = (g : ℤ) ^ (l + t * γ) *
          (((d₁ : ℤ) + (d₂ : ℤ)) + (d₂ : ℤ) * ((g : ℤ) ^ (m - l) - 1)) - ((d₁ : ℤ) + (d₂ : ℤ)) := by
          rw [intCast_repdigitVal_mul_sub_one hg2, hd_cast]
    _ = (d₁ : ℤ) * ((g : ℤ) ^ (l + t * γ) - 1) +
          (d₂ : ℤ) * ((g : ℤ) ^ (l + t * γ) * (g : ℤ) ^ (m - l) - 1) := by ring
    _ = ((repdigitVal g d₁ (l + t * γ) : ℤ) + repdigitVal g d₂ (m + t * γ)) * ((g : ℤ) - 1) := by
          rw [add_mul, intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2,
            hm_split, pow_add (g : ℤ) (l + t * γ) (m - l)]

/-- Combined ordered (`l ≤ m`) exceptional-solution predicate for sum-of-two-repdigits equations. -/
def IsSumOrderedException (b g : ℕ) (s₁ s₂ : ℤ) (d₁ d₂ l m n : ℕ) : Prop :=
  IsProp12OrderedException b g s₁ s₂ d₁ d₂ l m n ∨
  IsMulDepSubbaseException b g s₁ s₂ d₁ d₂ l m n

@[grind =] theorem isSumOrderedException_iff {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    IsSumOrderedException b g s₁ s₂ d₁ d₂ l m n ↔
      IsProp12OrderedException b g s₁ s₂ d₁ d₂ l m n ∨
      IsMulDepSubbaseException b g s₁ s₂ d₁ d₂ l m n := Iff.rfl

/-- Symmetric exceptional-solution predicate closing `IsSumOrderedException` under swapping
`(d₁, l)` and `(d₂, m)`. -/
def IsSumException (b g : ℕ) (s₁ s₂ : ℤ) (d₁ d₂ l m n : ℕ) : Prop :=
  IsSumOrderedException b g s₁ s₂ d₁ d₂ l m n ∨
  IsSumOrderedException b g s₁ s₂ d₂ d₁ m l n

@[grind =] theorem isSumException_iff {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    IsSumException b g s₁ s₂ d₁ d₂ l m n ↔
      IsSumOrderedException b g s₁ s₂ d₁ d₂ l m n ∨
      IsSumOrderedException b g s₁ s₂ d₂ d₁ m l n := Iff.rfl

/-- Every Proposition 1(a) tuple lies in `IsSumOrderedException`. -/
theorem isSumOrderedException_of_prop_a {k m : ℕ} (hk : 2 ≤ k) :
    IsSumOrderedException 2 (2 ^ k) (-1) 1 2 (2 ^ k - 1) 1 m (m * k) :=
  Or.inl (Or.inl ⟨rfl, rfl, rfl, k, hk, rfl, rfl, rfl, rfl, rfl⟩)

/-- Every Proposition 1(b) tuple lies in `IsSumOrderedException`. -/
theorem isSumOrderedException_of_prop_b {k d₁ m : ℕ} (hk : 2 ≤ k) (hd₁' : d₁ ≤ 2 ^ k - 2) :
    IsSumOrderedException 2 (2 ^ k) (-1) (-1) d₁ (2 ^ k - 1 - d₁) m m (m * k) := by
  have hg4 : 4 ≤ 2 ^ k := four_le_two_pow hk
  exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl, k, hk, rfl, by omega, rfl, rfl⟩))

/-- Every Proposition 1(c) tuple lies in `IsSumOrderedException`. -/
theorem isSumOrderedException_of_prop_c {a α β k l n : ℕ}
    (ha : 2 ≤ a) (hβ : 1 ≤ β) (hβα : β ≤ α) (hk : k ≤ α - β)
    (hk2 : a ^ β = 2 → 0 < k) (hlin : β * n = α * l + k) :
    IsSumOrderedException (a ^ β) (a ^ α) (-1) (-1)
      (a ^ α - a ^ k * (a ^ β - 1)) (a ^ k * (a ^ β - 1) - 1) l (l + 1) n := by
  have hb2 : 2 ≤ a ^ β :=
    (by simpa using ha : 2 ≤ a ^ 1).trans (Nat.pow_le_pow_right (by omega) hβ)
  have hg2 : 2 ≤ a ^ α := hb2.trans (Nat.pow_le_pow_right (by omega) hβα)
  have hge2 : 2 ≤ a ^ k * (a ^ β - 1) := by
    by_cases h2 : a ^ β = 2
    · have hak : 2 ≤ a ^ k :=
        (by simpa using ha : 2 ≤ a ^ 1).trans (Nat.pow_le_pow_right (by omega) (hk2 h2))
      rw [h2]; omega
    · exact (by omega : 2 ≤ a ^ β - 1).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hle_top : a ^ k * (a ^ β - 1) ≤ a ^ α - 1 := by
    have hpow_le : a ^ (k + β) ≤ a ^ α := Nat.pow_le_pow_right (by omega) (by omega)
    have hak_pos : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have hmul : a ^ k * (a ^ β - 1) + a ^ k = a ^ (k + β) := by
      rw [pow_add, ← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · have hk0 : k = 0 := by omega
    subst hk0
    have hne2 : a ^ β ≠ 2 := fun h2 ↦ by have := hk2 h2; omega
    have hnl : n = l := Nat.eq_of_mul_eq_mul_left hβ (by omega)
    refine Or.inl (Or.inr (Or.inr ⟨by omega, rfl, rfl, rfl, ?_, ?_, rfl, hnl⟩)) <;> simp <;> omega
  · refine Or.inr ⟨rfl, by omega, Nat.le_succ l, ?_, a, β, α, ha, hβ, hlt, rfl, rfl⟩
    rw [Nat.add_sub_cancel_left, repdigitVal_one_right hg2,
      Nat.cast_sub (by omega : 1 ≤ a ^ k * (a ^ β - 1)), Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ a ^ β)]
    have hpow : (((a ^ β : ℕ) : ℤ)) ^ n = ((a : ℤ) ^ k) * (((a ^ α : ℕ) : ℤ)) ^ l := by
      push_cast; rw [← pow_mul, ← pow_mul, ← pow_add, hlin, add_comm]
    rw [hpow]; push_cast; ring

/-- Every Proposition 1(d) tuple lies in `IsSumOrderedException`. -/
theorem isSumOrderedException_of_prop_d {a α β k l n : ℕ}
    (ha : 2 ≤ a) (hβ : 1 ≤ β) (hβα : β < α) (hk : k < α - β)
    (hlin : β * n = α * l + k) :
    IsSumOrderedException (a ^ β) (a ^ α) 1 (-1)
      (a ^ α - a ^ k * (a ^ β + 1)) (a ^ k * (a ^ β + 1) - 1) l (l + 1) n := by
  have hb2 : 2 ≤ a ^ β :=
    (by simpa using ha : 2 ≤ a ^ 1).trans (Nat.pow_le_pow_right (by omega) hβ)
  have hg2 : 2 ≤ a ^ α := hb2.trans (Nat.pow_le_pow_right (by omega) hβα.le)
  have hge3 : 3 ≤ a ^ k * (a ^ β + 1) :=
    (by omega : 3 ≤ a ^ β + 1).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hlt_top : a ^ k * (a ^ β + 1) < a ^ α := by
    have h1 : a ^ k < a ^ (k + β) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : a ^ k * (a ^ β + 1) = a ^ (k + β) + a ^ k := by rw [mul_add, mul_one, pow_add]
    have h3 : 2 * a ^ (k + β) ≤ a ^ (k + β + 1) := by
      rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ ha
    have h4 : a ^ (k + β + 1) ≤ a ^ α := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine Or.inr ⟨rfl, by omega, Nat.le_succ l, ?_, a, β, α, ha, hβ, hβα, rfl, rfl⟩
  rw [Nat.add_sub_cancel_left, repdigitVal_one_right hg2,
    Nat.cast_sub (by omega : 1 ≤ a ^ k * (a ^ β + 1)), Nat.cast_mul, Nat.cast_add]
  have hpow : (((a ^ β : ℕ) : ℤ)) ^ n = ((a : ℤ) ^ k) * (((a ^ α : ℕ) : ℤ)) ^ l := by
    push_cast; rw [← pow_mul, ← pow_mul, ← pow_add, hlin, add_comm]
  rw [hpow]; push_cast; ring

/-- Every Proposition 1(e) tuple lies in `IsSumOrderedException`. -/
theorem isSumOrderedException_of_prop_e {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsSumOrderedException (2 ^ k) (2 ^ (k + 1)) 1 (-1)
      (2 ^ (k + 1) - 2) 1 (k * (t + 1) - 1) (k * (t + 1) + 1) ((k + 1) * t + k) := by
  have hg4 : 4 ≤ 2 ^ (k + 1) := four_le_two_pow (by omega)
  have hg2 : 2 ≤ 2 ^ (k + 1) := by omega
  have hl_ge : 2 ≤ k * (t + 1) := by nlinarith
  refine Or.inr ⟨rfl, by omega, by omega, ?_, 2, k, k + 1, by omega, hk, by omega, rfl, rfl⟩
  have hdiff : k * (t + 1) + 1 - (k * (t + 1) - 1) = 2 := by omega
  rw [hdiff, repdigitVal_succ hg2, repdigitVal_one_right hg2]
  have hexp : k * ((k + 1) * t + k) = (k + 1) * (k * (t + 1) - 1) + 1 := by
    zify [show 1 ≤ k * (t + 1) by omega]; ring
  have hpow : (((2 ^ k : ℕ) : ℤ)) ^ ((k + 1) * t + k) =
      2 * (((2 ^ (k + 1) : ℕ) : ℤ)) ^ (k * (t + 1) - 1) := by
    push_cast; rw [← pow_mul, ← pow_mul, hexp, pow_succ']
  rw [hpow]; push_cast; rw [pow_succ]; ring

end Papers.arxiv_2507_12906

end
