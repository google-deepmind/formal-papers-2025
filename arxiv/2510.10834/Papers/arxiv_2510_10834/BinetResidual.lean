module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "The Tribonacci constant
   and finite automata", arXiv:2510.10834 (v2), https://arxiv.org/abs/2510.10834v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.NumberTheory.Beatty.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2510_10834.Tribonacci

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beatty/Sturmian Sequences $a(n), b(n), c(n)$ and Binet Residuals $\psi T_n - T_{n+1}$

This module formalizes the Beatty/Sturmian sequences and Binet residual analysis in Section 4
("The main theorem", lines 163–225) of Jeffrey Shallit,
*The Tribonacci constant and finite automata* (`arXiv:2510.10834v2`):

1. **The sequences $a(n)$, $b(n)$, $c(n)$ and shift/recoding identities** (`aSeq`, `aNatSeq`,
   `bSeq`, `bNatSeq`, `cSeq`, `cNatSeq`):
   - $a(n) = \lfloor \psi n \rfloor$,
   - $b(n) = \lfloor (\psi - 1)(n + 2) \rfloor - \lfloor (\psi - 1)(n + 1) \rfloor \in \{0, 1\}$,
   - $c(n) = \lfloor \psi(n + 1) \rfloor - \lfloor \psi n \rfloor \in \{1, 2\}$,
   - the shift/recoding relation $c(n + 1) = b(n) + 1$, the sharp first-order characterization
     $b(n) = 1 \iff a(n + 2) = a(n + 1) + 2$, and the counterexample
     `erratum_bSeq_formula_false` to the swapped equation $z = y + 2$ on `trib2.tex:182`,
   - the fractional-part criterion $c(n) = 1 \iff \{\psi n\} < 2 - \psi$.
2. **Binet residual formula for $\psi T_n - T_{n+1}$ and tail bound for $n \ge 5$**
   (`tribResidual`, `psi_mul_tribonacci_sub_succ`, `fract_psi_mul_tribonacci`,
   `abs_tribResidual_lt_two_sub_psi`, `cSeq_tribonacci_eq_one_iff`, `cSeq_tribonacci_eq_two_iff`).

## Source correspondence

* `trib2.tex`, Section 4 (lines 163–225, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

open Filter Topology

/-! ### 1. The Sequences $a(n)$, $b(n)$, $c(n)$ and Shift/Recoding Identities -/

/-- The sequence $a(n) = \lfloor \psi n \rfloor$ (as an integer). -/
noncomputable def aSeq (n : ℕ) : ℤ := ⌊psi * (n : ℝ)⌋

theorem aSeq_def (n : ℕ) : aSeq n = ⌊psi * (n : ℝ)⌋ := by rfl

/-- The sequence $a(n) = \lfloor \psi n \rfloor$ as a natural number. -/
noncomputable def aNatSeq (n : ℕ) : ℕ := (aSeq n).toNat

theorem aNatSeq_def (n : ℕ) : aNatSeq n = (aSeq n).toNat := by rfl

/-- The first-difference Sturmian sequence
$b(n) = \lfloor (\psi - 1)(n + 2) \rfloor - \lfloor (\psi - 1)(n + 1) \rfloor$. -/
noncomputable def bSeq (n : ℕ) : ℤ :=
  ⌊(psi - 1) * ((n : ℝ) + 2)⌋ - ⌊(psi - 1) * ((n : ℝ) + 1)⌋

theorem bSeq_def (n : ℕ) :
    bSeq n = ⌊(psi - 1) * ((n : ℝ) + 2)⌋ - ⌊(psi - 1) * ((n : ℝ) + 1)⌋ := by rfl

/-- The sequence $b(n)$ as a natural number in $\{0, 1\}$. -/
noncomputable def bNatSeq (n : ℕ) : ℕ := (bSeq n).toNat

theorem bNatSeq_def (n : ℕ) : bNatSeq n = (bSeq n).toNat := by rfl

/-- The first-difference sequence
$c(n) = \lfloor \psi(n + 1) \rfloor - \lfloor \psi n \rfloor$. -/
noncomputable def cSeq (n : ℕ) : ℤ :=
  ⌊psi * ((n : ℝ) + 1)⌋ - ⌊psi * (n : ℝ)⌋

theorem cSeq_def (n : ℕ) : cSeq n = ⌊psi * ((n : ℝ) + 1)⌋ - ⌊psi * (n : ℝ)⌋ := by rfl

/-- The sequence $c(n)$ as a natural number in $\{1, 2\}$. -/
noncomputable def cNatSeq (n : ℕ) : ℕ := (cSeq n).toNat

theorem cNatSeq_def (n : ℕ) : cNatSeq n = (cSeq n).toNat := by rfl

/-- Nonnegativity $0 \le a(n)$ for all $n \in \mathbb{N}$. -/
theorem aSeq_nonneg (n : ℕ) : 0 ≤ aSeq n :=
  Int.floor_nonneg.mpr (mul_nonneg psi_pos.le (Nat.cast_nonneg n))

/-- Coercion identity `(aNatSeq n : ℤ) = aSeq n`. -/
@[simp]
theorem natCast_aNatSeq (n : ℕ) : (aNatSeq n : ℤ) = aSeq n :=
  Int.toNat_of_nonneg (aSeq_nonneg n)

/-- First-difference relation $c(n) = a(n + 1) - a(n)$. -/
theorem cSeq_eq_aSeq_sub (n : ℕ) : cSeq n = aSeq (n + 1) - aSeq n := by
  rw [cSeq_def, aSeq_def, aSeq_def]
  push_cast
  rfl

/-- Shift relation $\lfloor (\psi - 1) k \rfloor = a(k) - k$ for all $k \in \mathbb{N}$. -/
theorem floor_psi_sub_one_mul (k : ℕ) :
    ⌊(psi - 1) * (k : ℝ)⌋ = aSeq k - (k : ℤ) := by
  rw [aSeq_def]
  have h : psi * (k : ℝ) = (psi - 1) * (k : ℝ) + ((k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, Int.floor_add_intCast]
  ring

/-- Expression of $b(n)$ in terms of $a(n + 2)$ and $a(n + 1)$:
$b(n) = a(n + 2) - a(n + 1) - 1$. -/
theorem bSeq_eq_aSeq_sub (n : ℕ) :
    bSeq n = aSeq (n + 2) - aSeq (n + 1) - 1 := by
  rw [bSeq_def]
  have h2 : (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  have h1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h2, h1, floor_psi_sub_one_mul (n + 2), floor_psi_sub_one_mul (n + 1)]
  push_cast
  ring

/-- Initial value $a(0) = 0$. -/
@[simp]
theorem aSeq_zero : aSeq 0 = 0 := by
  rw [aSeq_def]; simp

/-- Initial value $a(1) = \lfloor \psi \rfloor = 1$. -/
@[simp]
theorem aSeq_one : aSeq 1 = 1 := by
  rw [aSeq_def, Nat.cast_one, mul_one, Int.floor_eq_iff]
  push_cast
  exact ⟨one_lt_psi.le, by linarith [psi_lt_two]⟩

/-- Initial value $a(2) = \lfloor 2\psi \rfloor = 3$. -/
@[simp]
theorem aSeq_two : aSeq 2 = 3 := by
  rw [aSeq_def, Int.floor_eq_iff]
  push_cast
  exact ⟨by linarith [psi_gt_183928], by linarith [psi_lt_183929]⟩

@[simp]
theorem aNatSeq_zero : aNatSeq 0 = 0 := by rw [aNatSeq_def, aSeq_zero]; rfl

@[simp]
theorem aNatSeq_one : aNatSeq 1 = 1 := by rw [aNatSeq_def, aSeq_one]; rfl

@[simp]
theorem aNatSeq_two : aNatSeq 2 = 3 := by rw [aNatSeq_def, aSeq_two]; rfl

/-- Initial value $b(0) = 1$. -/
@[simp]
theorem bSeq_zero : bSeq 0 = 1 := by
  rw [bSeq_eq_aSeq_sub 0, aSeq_two, aSeq_one]
  norm_num

/-- Initial value $c(0) = \lfloor \psi \rfloor = 1$. -/
@[simp]
theorem cSeq_zero : cSeq 0 = 1 := by
  rw [cSeq_eq_aSeq_sub 0, aSeq_one, aSeq_zero, sub_zero]

/-- The sequence $c(n + 1)$ is a shift and recoding of $b(n)$: $c(n + 1) = b(n) + 1$. -/
theorem cSeq_add_one_eq_bSeq_add_one (n : ℕ) : cSeq (n + 1) = bSeq n + 1 := by
  rw [cSeq_eq_aSeq_sub (n + 1), bSeq_eq_aSeq_sub n]
  ring

/-- Inverse recoding identity $b(n) = c(n + 1) - 1$. -/
theorem bSeq_eq_cSeq_add_one_sub_one (n : ℕ) : bSeq n = cSeq (n + 1) - 1 := by
  linarith [cSeq_add_one_eq_bSeq_add_one n]

/-- First-order characterization of $b(n) = 1$ in terms of $a(n + 2)$ and $a(n + 1)$:
$b(n) = 1 \iff a(n + 2) = a(n + 1) + 2$. -/
theorem bSeq_eq_one_iff_aSeq (n : ℕ) :
    bSeq n = 1 ↔ aSeq (n + 2) = aSeq (n + 1) + 2 := by
  rw [bSeq_eq_aSeq_sub]
  omega

/-- Sharp existential first-order characterization repairing the swapped variables in
`trib2.tex:182`: $b(n) = 1 \iff \exists y, z,\, (y = a(n + 2) \wedge z = a(n + 1) \wedge
y = z + 2)$. -/
theorem bSeq_eq_one_iff_exists_aNatSeq (n : ℕ) :
    bSeq n = 1 ↔ ∃ y z : ℕ, y = aNatSeq (n + 2) ∧ z = aNatSeq (n + 1) ∧ y = z + 2 := by
  rw [bSeq_eq_one_iff_aSeq]
  have h2 := natCast_aNatSeq (n + 2)
  have h1 := natCast_aNatSeq (n + 1)
  constructor
  · intro h
    exact ⟨aNatSeq (n + 2), aNatSeq (n + 1), rfl, rfl, by omega⟩
  · rintro ⟨y, z, rfl, rfl, hyz⟩
    omega

/-- Representation of $c(n)$ via the fractional part $\{\psi n\}$:
$c(n) = \lfloor \{\psi n\} + \psi \rfloor$. -/
theorem cSeq_eq_floor_fract_add_psi (n : ℕ) :
    cSeq n = ⌊Int.fract (psi * (n : ℝ)) + psi⌋ := by
  rw [cSeq_def]
  have h : psi * ((n : ℝ) + 1) =
      (Int.fract (psi * (n : ℝ)) + psi) + (⌊psi * (n : ℝ)⌋ : ℝ) := by
    unfold Int.fract
    ring
  rw [h, Int.floor_add_intCast]
  ring

/-- Fractional-part criterion for $c(n) = 1$:
$c(n) = 1 \iff \{\psi n\} < 2 - \psi$. -/
theorem cSeq_eq_one_iff_fract_lt (n : ℕ) :
    cSeq n = 1 ↔ Int.fract (psi * (n : ℝ)) < 2 - psi := by
  rw [cSeq_eq_floor_fract_add_psi, Int.floor_eq_iff]
  have hnn : 0 ≤ Int.fract (psi * (n : ℝ)) := Int.fract_nonneg _
  have hpsi : 1 < psi := one_lt_psi
  push_cast
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Fractional-part criterion for $c(n) = 2$:
$c(n) = 2 \iff 2 - \psi \le \{\psi n\}$. -/
theorem cSeq_eq_two_iff_le_fract (n : ℕ) :
    cSeq n = 2 ↔ 2 - psi ≤ Int.fract (psi * (n : ℝ)) := by
  rw [cSeq_eq_floor_fract_add_psi, Int.floor_eq_iff]
  have hlt : Int.fract (psi * (n : ℝ)) < 1 := Int.fract_lt_one _
  have hpsi : psi < 2 := psi_lt_two
  push_cast
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Since $1 < \psi < 2$, every term $c(n)$ belongs to $\{1, 2\}$. -/
theorem cSeq_eq_one_or_two (n : ℕ) : cSeq n = 1 ∨ cSeq n = 2 := by
  rcases lt_or_ge (Int.fract (psi * (n : ℝ))) (2 - psi) with h | h
  · exact Or.inl ((cSeq_eq_one_iff_fract_lt n).mpr h)
  · exact Or.inr ((cSeq_eq_two_iff_le_fract n).mpr h)

/-- Every term $b(n)$ belongs to $\{0, 1\}$. -/
theorem bSeq_eq_zero_or_one (n : ℕ) : bSeq n = 0 ∨ bSeq n = 1 := by
  have hc := cSeq_eq_one_or_two (n + 1)
  have hb := bSeq_eq_cSeq_add_one_sub_one n
  omega

/-- Nonnegativity $0 \le b(n)$ for all $n \in \mathbb{N}$. -/
theorem bSeq_nonneg (n : ℕ) : 0 ≤ bSeq n := by
  rcases bSeq_eq_zero_or_one n with h | h <;> omega

/-- Strict positivity $1 \le c(n)$ for all $n \in \mathbb{N}$. -/
theorem one_le_cSeq (n : ℕ) : 1 ≤ cSeq n := by
  rcases cSeq_eq_one_or_two n with h | h <;> omega

/-- Nonnegativity $0 \le c(n)$ for all $n \in \mathbb{N}$. -/
theorem cSeq_nonneg (n : ℕ) : 0 ≤ cSeq n :=
  le_trans zero_le_one (one_le_cSeq n)

/-- **Source Erratum 1 (`trib2.tex:182`, `arXiv:2510.10834v2`)**:
The formula $\exists y, z\, (A(n + 2, y) \wedge A(n + 1, z) \wedge z = y + 2)$ printed on line 182
has $y$ and $z$ swapped: since $a(n + 2) - a(n + 1) = c(n + 1) \ge 1$, the equation $z = y + 2$
is unsatisfiable for every $n \in \mathbb{N}$. The sharp repair is $y = z + 2$
(`bSeq_eq_one_iff_exists_aNatSeq`). -/
theorem erratum_bSeq_formula_false (n : ℕ) :
    ¬ ∃ y z : ℕ, y = aNatSeq (n + 2) ∧ z = aNatSeq (n + 1) ∧ z = y + 2 := by
  rintro ⟨y, z, rfl, rfl, hzy⟩
  have h1 := one_le_cSeq (n + 1)
  rw [cSeq_eq_aSeq_sub (n + 1), ← natCast_aNatSeq (n + 2), ← natCast_aNatSeq (n + 1)] at h1
  omega

/-- Concrete $n = 0$ witness for Source Erratum 1 (`trib2.tex:182`): $b(0) = 1$, $a(2) = 3$,
$a(1) = 1$, yet $\neg \exists y, z\, (y = a(2) \wedge z = a(1) \wedge z = y + 2)$. -/
theorem erratum_bSeq_formula_counterexample_zero :
    bSeq 0 = 1 ∧ aNatSeq 2 = 3 ∧ aNatSeq 1 = 1 ∧
      ¬ ∃ y z : ℕ, y = aNatSeq 2 ∧ z = aNatSeq 1 ∧ z = y + 2 :=
  ⟨bSeq_zero, aNatSeq_two, aNatSeq_one, erratum_bSeq_formula_false 0⟩

/-- Coercion identity `(bNatSeq n : ℤ) = bSeq n`. -/
@[simp]
theorem natCast_bNatSeq (n : ℕ) : (bNatSeq n : ℤ) = bSeq n :=
  Int.toNat_of_nonneg (bSeq_nonneg n)

/-- Coercion identity `(cNatSeq n : ℤ) = cSeq n`. -/
@[simp]
theorem natCast_cNatSeq (n : ℕ) : (cNatSeq n : ℤ) = cSeq n :=
  Int.toNat_of_nonneg (cSeq_nonneg n)

/-- Natural-number shift and recoding identity `cNatSeq (n + 1) = bNatSeq n + 1`. -/
theorem cNatSeq_add_one_eq_bNatSeq_add_one (n : ℕ) :
    cNatSeq (n + 1) = bNatSeq n + 1 := by
  have h := cSeq_add_one_eq_bSeq_add_one n
  rw [← natCast_cNatSeq (n + 1), ← natCast_bNatSeq n] at h
  omega

/-- Every term `cNatSeq n` belongs to $\{1, 2\}$. -/
theorem cNatSeq_eq_one_or_two (n : ℕ) : cNatSeq n = 1 ∨ cNatSeq n = 2 := by
  have h := cSeq_eq_one_or_two n
  rw [← natCast_cNatSeq n] at h
  omega

/-- Every term `bNatSeq n` belongs to $\{0, 1\}$. -/
theorem bNatSeq_eq_zero_or_one (n : ℕ) : bNatSeq n = 0 ∨ bNatSeq n = 1 := by
  have h := bSeq_eq_zero_or_one n
  rw [← natCast_bNatSeq n] at h
  omega

/-- Carrier bridge identifying `aSeq n = ⌊ψ n⌋` with Mathlib's `beattySeq psi n`. -/
theorem aSeq_eq_beattySeq (n : ℕ) : aSeq n = beattySeq psi n := by
  rw [aSeq_def, beattySeq, Int.cast_natCast, mul_comm]

/-- Carrier bridge identifying `aNatSeq n` with `Beatty.natSeq psi n`. -/
theorem aNatSeq_eq_beattyNatSeq (n : ℕ) : aNatSeq n = Beatty.natSeq psi n := by
  have h : (aNatSeq n : ℤ) = (Beatty.natSeq psi n : ℤ) := by
    rw [natCast_aNatSeq, aSeq_eq_beattySeq, Beatty.natSeq_eq_beattySeq psi_pos.le n]
  exact Int.natCast_inj.mp h

/-- Carrier bridge identifying `bSeq n = 1` with the `true` entries of the characteristic
Sturmian word `List.characteristicSturmian (psi - 1)`. -/
theorem bSeq_eq_one_iff_characteristicSturmian (n : ℕ) :
    bSeq n = 1 ↔ List.characteristicSturmian (psi - 1) n = true := by
  rw [List.characteristicSturmian_def, List.lowerSturmian_def, decide_eq_true_eq, gt_iff_lt]
  have h1 : ((n + 1 : ℕ) : ℝ) * (psi - 1) = (psi - 1) * ((n : ℝ) + 1) := by
    push_cast
    ring
  have h2 : ((n + 1 + 1 : ℕ) : ℝ) * (psi - 1) = (psi - 1) * ((n : ℝ) + 2) := by
    push_cast
    ring
  rw [h1, h2]
  have hb := bSeq_eq_zero_or_one n
  rw [bSeq_def] at hb ⊢
  omega

/-- Carrier bridge identifying `bSeq n = 0` with the `false` entries of the characteristic
Sturmian word `List.characteristicSturmian (psi - 1)`. -/
theorem bSeq_eq_zero_iff_characteristicSturmian (n : ℕ) :
    bSeq n = 0 ↔ List.characteristicSturmian (psi - 1) n = false := by
  have h1 := bSeq_eq_one_iff_characteristicSturmian n
  have h01 := bSeq_eq_zero_or_one n
  cases hc : List.characteristicSturmian (psi - 1) n
  · simp only [hc, Bool.false_eq_true, iff_false] at h1
    simp only [iff_true]
    omega
  · simp only [hc, iff_true] at h1
    simp only [Bool.true_eq_false, iff_false]
    omega

/-- Carrier bridge expressing `bNatSeq n` as the `{0, 1}`-valued indicator of
`List.characteristicSturmian (psi - 1) n`. -/
theorem bNatSeq_eq_characteristicSturmian (n : ℕ) :
    bNatSeq n = if List.characteristicSturmian (psi - 1) n then 1 else 0 := by
  have hb := natCast_bNatSeq n
  cases hc : List.characteristicSturmian (psi - 1) n
  · have h0 := (bSeq_eq_zero_iff_characteristicSturmian n).mpr hc
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have h1 := (bSeq_eq_one_iff_characteristicSturmian n).mpr hc
    simp only [↓reduceIte]
    omega

/-! ### 2. Binet Residual Formula for $\psi T_n - T_{n+1}$ and Tail Bound for $n \ge 5$ -/

/-- The oscillatory Binet residual
$2 \mathrm{Re}(c_2 (\psi - \alpha) \alpha^n) = \psi T_n - T_{n+1}$. -/
noncomputable def tribResidual (n : ℕ) : ℝ :=
  2 * (c2 * ((psi : ℂ) - alpha) * alpha ^ n).re

theorem tribResidual_def (n : ℕ) :
    tribResidual n = 2 * (c2 * ((psi : ℂ) - alpha) * alpha ^ n).re := by rfl

/-- Algebraic simplification $c_2(\psi - \alpha) = -\frac{\alpha}{\alpha - \beta}$. -/
theorem c2_mul_psi_sub_alpha :
    c2 * ((psi : ℂ) - alpha) = -alpha / (alpha - beta) := by
  rw [c2_def]
  have h1 : alpha - (psi : ℂ) ≠ 0 := sub_ne_zero.mpr alpha_ne_psi
  have h2 : alpha - beta ≠ 0 := sub_ne_zero.mpr alpha_ne_beta
  field_simp
  ring

/-- Algebraic simplification $c_3(\psi - \beta) = \frac{\beta}{\alpha - \beta}$. -/
theorem c3_mul_psi_sub_beta :
    c3 * ((psi : ℂ) - beta) = beta / (alpha - beta) := by
  rw [c3_def]
  have h1 : beta - (psi : ℂ) ≠ 0 := sub_ne_zero.mpr beta_ne_psi
  have h2 : beta - alpha ≠ 0 := sub_ne_zero.mpr alpha_ne_beta.symm
  have h3 : alpha - beta ≠ 0 := sub_ne_zero.mpr alpha_ne_beta
  field_simp
  ring

/-- Complex Binet residual formula:
$\psi T_n - T_{n+1} = c_2(\psi - \alpha)\alpha^n + c_3(\psi - \beta)\beta^n$. -/
theorem psi_mul_tribonacci_sub_succ_complex (n : ℕ) :
    (psi : ℂ) * (tribonacci n : ℂ) - (tribonacci (n + 1) : ℂ) =
      c2 * ((psi : ℂ) - alpha) * alpha ^ n + c3 * ((psi : ℂ) - beta) * beta ^ n := by
  rw [tribonacci_binet n, tribonacci_binet (n + 1), pow_succ, pow_succ, pow_succ]
  ring

/-- Closed quotient formula for $\psi T_n - T_{n+1}$:
$\psi T_n - T_{n+1} = \frac{\beta^{n+1} - \alpha^{n+1}}{\alpha - \beta}$. -/
theorem psi_mul_tribonacci_sub_succ_eq_div (n : ℕ) :
    (psi : ℂ) * (tribonacci n : ℂ) - (tribonacci (n + 1) : ℂ) =
      (beta ^ (n + 1) - alpha ^ (n + 1)) / (alpha - beta) := by
  rw [psi_mul_tribonacci_sub_succ_complex, c2_mul_psi_sub_alpha, c3_mul_psi_sub_beta,
    pow_succ, pow_succ]
  ring

/-- Real Binet residual identity:
$\psi T_n - T_{n+1} = 2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n)$. -/
theorem psi_mul_tribonacci_sub_succ (n : ℕ) :
    psi * (tribonacci n : ℝ) - (tribonacci (n + 1) : ℝ) = tribResidual n := by
  have hc := congrArg Complex.re (psi_mul_tribonacci_sub_succ_complex n)
  have hconj :
      starRingEnd ℂ (c2 * ((psi : ℂ) - alpha) * alpha ^ n) =
        c3 * ((psi : ℂ) - beta) * beta ^ n := by
    simp [map_mul, map_sub, map_pow, Complex.conj_ofReal, conj_c2]
  have hre :
      (c3 * ((psi : ℂ) - beta) * beta ^ n).re =
        (c2 * ((psi : ℂ) - alpha) * alpha ^ n).re := by
    rw [← hconj, Complex.conj_re]
  have lhs_re :
      ((psi : ℂ) * (tribonacci n : ℂ) - (tribonacci (n + 1) : ℂ)).re =
        psi * (tribonacci n : ℝ) - (tribonacci (n + 1) : ℝ) := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [lhs_re, Complex.add_re, hre] at hc
  rw [tribResidual_def]
  linarith

/-- Fractional-part identity
$\{\psi T_n\} = \{2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n)\}$. -/
theorem fract_psi_mul_tribonacci (n : ℕ) :
    Int.fract (psi * (tribonacci n : ℝ)) = Int.fract (tribResidual n) := by
  have h : psi * (tribonacci n : ℝ) =
      tribResidual n + ((tribonacci (n + 1) : ℤ) : ℝ) := by
    push_cast
    linarith [psi_mul_tribonacci_sub_succ n]
  rw [h, Int.fract_add_intCast]

/-- Since $\psi$ is irrational and $T_n \ge 1$ for $n \ge 1$, the Binet residual
$\psi T_n - T_{n+1}$ is nonzero for every $n \ge 1$. -/
theorem tribResidual_ne_zero {n : ℕ} (hn : 1 ≤ n) : tribResidual n ≠ 0 := by
  intro h0
  have hsub := psi_mul_tribonacci_sub_succ n
  rw [h0] at hsub
  have htn_pos : (0 : ℝ) < (tribonacci n : ℝ) := Nat.cast_pos.mpr (tribonacci_pos hn)
  have hpsi_rat : psi = (((tribonacci (n + 1) : ℚ) / (tribonacci n : ℚ) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff htn_pos.ne']
    linarith
  exact irrational_psi.ne_rat _ hpsi_rat

/-- Unconditional nonvanishing of the Binet residual: $\psi T_n - T_{n+1} \ne 0$ for every
$n \in \mathbb{N}$ (at $n = 0$, the value is $\psi \cdot 0 - 1 = -1$). -/
theorem tribResidual_ne_zero_all (n : ℕ) : tribResidual n ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := psi_mul_tribonacci_sub_succ 0
    rw [tribonacci_zero, tribonacci_one] at h0
    rw [← h0]
    norm_num
  · exact tribResidual_ne_zero hn

/-- Squared norm identity
$\|c_2(\psi - \alpha)\|^2 = \frac{\psi^2 - \psi - 1}{3\psi^2 - 2\psi - 5}$. -/
theorem norm_c2_mul_psi_sub_alpha_sq :
    ‖c2 * ((psi : ℂ) - alpha)‖ ^ 2 =
      (psi ^ 2 - psi - 1) / (3 * psi ^ 2 - 2 * psi - 5) := by
  rw [c2_mul_psi_sub_alpha, norm_div, norm_neg, div_pow, norm_alpha,
    Real.sq_sqrt psi_sq_sub_psi_sub_one_pos.le]
  have hdiff : ‖alpha - beta‖ ^ 2 = 3 * psi ^ 2 - 2 * psi - 5 := by
    rw [← Complex.normSq_eq_norm_sq, alpha_sub_beta, Complex.normSq_mk]
    linarith [tribDiscSqrt_sq]
  rw [hdiff]

/-- Strict positivity $0 < \|c_2(\psi - \alpha)\|$. -/
theorem norm_c2_mul_psi_sub_alpha_pos : 0 < ‖c2 * ((psi : ℂ) - alpha)‖ := by
  rw [c2_mul_psi_sub_alpha, norm_div, norm_neg]
  exact div_pos norm_alpha_pos (norm_pos_iff.mpr (sub_ne_zero.mpr alpha_ne_beta))

/-- Rational upper bound $\|c_2(\psi - \alpha)\| < 61 / 100$
(numerically $\|c_2(\psi - \alpha)\| = 0.608085\cdots$). -/
theorem norm_c2_mul_psi_sub_alpha_lt : ‖c2 * ((psi : ℂ) - alpha)‖ < 61 / 100 := by
  have hsq : ‖c2 * ((psi : ℂ) - alpha)‖ ^ 2 < (61 / 100 : ℝ) ^ 2 := by
    rw [norm_c2_mul_psi_sub_alpha_sq, div_lt_iff₀ three_mul_psi_sq_sub_two_psi_sub_five_pos]
    have h1 := psi_gt_183928
    have h2 := psi_lt_183929
    nlinarith
  nlinarith [norm_c2_mul_psi_sub_alpha_pos]

/-- Rational upper bound $\|\alpha\| < 74 / 100$
(numerically $\|\alpha\| = 0.7373527\cdots$). -/
theorem norm_alpha_lt_74_div_100 : ‖alpha‖ < 74 / 100 := by
  rw [norm_alpha]
  have hlt : psi ^ 2 - psi - 1 < (74 / 100 : ℝ) ^ 2 := by
    have h1 := psi_gt_183928
    have h2 := psi_lt_183929
    nlinarith
  exact (Real.sqrt_lt' (by norm_num)).mpr hlt

/-- Pointwise norm bound
$|\psi T_n - T_{n+1}| \le 2 \|c_2(\psi - \alpha)\| \|\alpha\|^n$. -/
theorem abs_tribResidual_le (n : ℕ) :
    |tribResidual n| ≤ 2 * ‖c2 * ((psi : ℂ) - alpha)‖ * ‖alpha‖ ^ n := by
  rw [tribResidual_def, abs_mul, abs_of_pos zero_lt_two]
  have hle := Complex.abs_re_le_norm (c2 * ((psi : ℂ) - alpha) * alpha ^ n)
  rw [norm_mul, norm_pow] at hle
  linarith

/-- The Binet residual $\psi T_n - T_{n+1} = 2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n)$
converges to $0$ as $n \to \infty$. -/
theorem tendsto_tribResidual : Tendsto tribResidual atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ ‖alpha‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one norm_alpha_pos.le norm_alpha_lt_one
  have hbound :
      Tendsto (fun n : ℕ ↦ 2 * ‖c2 * ((psi : ℂ) - alpha)‖ * ‖alpha‖ ^ n) atTop (𝓝 0) := by
    simpa [mul_assoc] using hpow.const_mul (2 * ‖c2 * ((psi : ℂ) - alpha)‖)
  refine squeeze_zero_norm (fun n ↦ ?_) hbound
  rw [Real.norm_eq_abs]
  exact abs_tribResidual_le n

/-- Tail bound $|2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n)| < 2 - \psi$ for all $n \ge 5$. -/
theorem abs_tribResidual_lt_two_sub_psi {n : ℕ} (hn : 5 ≤ n) :
    |tribResidual n| < 2 - psi := by
  rcases eq_or_lt_of_le hn with rfl | hn6
  · rw [← psi_mul_tribonacci_sub_succ 5, tribonacci_five, tribonacci_six]
    push_cast
    rw [abs_lt]
    constructor <;> linarith [psi_gt_183928, psi_lt_183929]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn6) with rfl | hn7
    · rw [← psi_mul_tribonacci_sub_succ 6, tribonacci_six, tribonacci_seven]
      push_cast
      rw [abs_lt]
      constructor <;> linarith [psi_gt_183928, psi_lt_183929]
    · have hn7' : 7 ≤ n := Nat.succ_le_of_lt hn7
      have hpow_le : ‖alpha‖ ^ n ≤ ‖alpha‖ ^ 7 :=
        pow_le_pow_of_le_one norm_alpha_pos.le norm_alpha_lt_one.le hn7'
      have hpow7 : ‖alpha‖ ^ 7 ≤ (74 / 100 : ℝ) ^ 7 := by
        gcongr
        exact norm_alpha_lt_74_div_100.le
      have hc2 : ‖c2 * ((psi : ℂ) - alpha)‖ ≤ 61 / 100 :=
        norm_c2_mul_psi_sub_alpha_lt.le
      have hpos_pow : 0 ≤ ‖alpha‖ ^ n := pow_nonneg norm_alpha_pos.le n
      have h1 : |tribResidual n| ≤ 2 * (61 / 100 : ℝ) * (74 / 100 : ℝ) ^ 7 := by
        calc
          |tribResidual n| ≤ 2 * ‖c2 * ((psi : ℂ) - alpha)‖ * ‖alpha‖ ^ n :=
            abs_tribResidual_le n
          _ ≤ 2 * (61 / 100 : ℝ) * (74 / 100 : ℝ) ^ 7 := by
            have := hpow_le.trans hpow7
            nlinarith [norm_c2_mul_psi_sub_alpha_pos]
      have h2 : 2 * (61 / 100 : ℝ) * (74 / 100 : ℝ) ^ 7 < 2 - psi := by
        linarith [psi_lt_183929]
      exact lt_of_le_of_lt h1 h2

/-- Sign criterion for $c(T_n) = 1$ when $n \ge 5$:
$c(T_n) = 1 \iff 2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n) > 0$. -/
theorem cSeq_tribonacci_eq_one_iff {n : ℕ} (hn : 5 ≤ n) :
    cSeq (tribonacci n) = 1 ↔ 0 < tribResidual n := by
  rw [cSeq_eq_one_iff_fract_lt, fract_psi_mul_tribonacci]
  have habs := abs_lt.mp (abs_tribResidual_lt_two_sub_psi hn)
  have hne : tribResidual n ≠ 0 := tribResidual_ne_zero (by omega)
  have hpsi1 := psi_gt_183928
  have hpsi2 := psi_lt_183929
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hfr : Int.fract (tribResidual n) = tribResidual n + 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
    rw [hfr]
    constructor <;> intro h <;> linarith
  · have hfr : Int.fract (tribResidual n) = tribResidual n :=
      Int.fract_eq_iff.mpr ⟨hpos.le, by linarith, ⟨0, by simp⟩⟩
    rw [hfr]
    exact ⟨fun _ ↦ hpos, fun _ ↦ habs.2⟩

/-- Sign criterion for $c(T_n) = 2$ when $n \ge 5$:
$c(T_n) = 2 \iff 2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n) < 0$. -/
theorem cSeq_tribonacci_eq_two_iff {n : ℕ} (hn : 5 ≤ n) :
    cSeq (tribonacci n) = 2 ↔ tribResidual n < 0 := by
  have h12 := cSeq_eq_one_or_two (tribonacci n)
  have h1 := cSeq_tribonacci_eq_one_iff hn
  have hne : tribResidual n ≠ 0 := tribResidual_ne_zero (by omega)
  constructor
  · intro h2
    have hnot1 : cSeq (tribonacci n) ≠ 1 := by omega
    have hle : tribResidual n ≤ 0 := not_lt.mp (mt h1.mpr hnot1)
    exact lt_of_le_of_ne hle hne
  · intro hneg
    have hnot1 : cSeq (tribonacci n) ≠ 1 := mt h1.mp (not_lt.mpr hneg.le)
    rcases h12 with h | h
    · exact absurd h hnot1
    · exact h

end Papers.arxiv_2510_10834
