module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi,
   "Cantor's Non-Equinumerosity Theorems, Inductively", arXiv:2510.15321
   (2026-08-25 source), https://arxiv.org/abs/2510.15321v3. Original paper
   copyright (c) 2026 Saeed Salehi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Analysis.Real.NonterminatingRadix
public import Mathlib.Data.Set.Countable

/-!
# Uncountability of the Real Interval via Inductive Radix Constructions

This module formalizes Section 2.2 ("Real Numbers") of Saeed Salehi,
*Cantor's Non-Equinumerosity Theorems, Inductively* (`arXiv:2510.15321`,
`Cantor-Induction-1.tex`, lines 127–187) under standard Lean axioms. (Subsubsection 2.2.1 binary
pair constructions are formalized separately in `BinaryRealExpansions.lean`.)

Reusing the canonical non-terminating base-`b` radix expansion theory on `Set.Ioc (0 : ℝ) 1` from
`PaperLib.Analysis.Real.NonterminatingRadix`, we formalize:

* **Preliminary Section 2.2 recalls**: `nonterminatingDigits`,
  `existsUnique_ofDigits_not_isTerminatingDigits`, `nonterminatingDigitsEquivIoc`,
  `terminating_base_nonunique`, and `nonterminatingTrunc`.
* **Classical `(1, 2)` anti-diagonal construction (`b > 2`)**: `classicalRealDiagDigits`,
  `classicalRealDiag`, `not_isTerminatingDigits_classicalRealDiagDigits`,
  `classicalRealDiag_mem_Ioc`, `classicalRealDiag_ne`, and `classicalRealDiag_notMem_range`.
* **Salehi's strong-inductive `(1, 2)` construction (`b > 2`)**: `inductiveRealDiagDigits`,
  `inductiveRealDiag`, `not_isTerminatingDigits_inductiveRealDiagDigits`,
  `inductiveRealDiag_mem_Ioc`, `nonterminatingTrunc_inductiveRealDiag_ne`, `inductiveRealDiag_ne`,
  and `inductiveRealDiag_notMem_range`.
* **Uncountability of `(0, 1]` and `ℝ`**: `not_countable_Ioc_zero_one` and
  `not_countable_real_of_inductive`, proved via `inductiveRealDiag` at base `b = 3`.
* **Concrete six-term separation example (`b > 2`) and witness**: `salehiExampleDigits`,
  `salehiExampleSeq`, `classicalRealDiagDigits_salehiExampleSeq_first_six`,
  `inductiveRealDiagDigits_salehiExampleSeq_first_six`,
  `classicalRealDiag_ne_inductiveRealDiag_salehiExampleSeq`, and `salehiExampleSeq_three_witness`.

## Source correspondence

* `Cantor-Induction-1.tex`:
  - Subsection 2.2 ("Real Numbers", lines 127–139): `nonterminatingDigits`,
    `existsUnique_ofDigits_not_isTerminatingDigits`, `nonterminatingDigitsEquivIoc`,
    `terminating_base_nonunique`, `classicalRealDiag`, `classicalRealDiag_ne`.
  - Theorem 2 and proof (lines 141–162): `nonterminatingTrunc`, `inductiveRealDiagDigits`,
    `inductiveRealDiag`, `nonterminatingTrunc_inductiveRealDiag_ne`, `inductiveRealDiag_ne`,
    `not_countable_Ioc_zero_one`, `not_countable_real_of_inductive`.
  - Separation example (lines 165–187): `salehiExampleDigits`, `salehiExampleSeq`,
    `classicalRealDiagDigits_salehiExampleSeq_first_six`,
    `inductiveRealDiagDigits_salehiExampleSeq_first_six`,
    `classicalRealDiag_ne_inductiveRealDiag_salehiExampleSeq`, `salehiExampleSeq_three_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15321

open Real

/-! ### Preliminary Section 2.2 recalls from `PaperLib.Analysis.Real.NonterminatingRadix` -/

section RadixRecalls

/-- Canonical non-terminating (not ultimately `0`) base-`b` digit expansion of a real number
`r ∈ (0, 1]`, recalled from `Real.nonterminatingDigits`. -/
public noncomputable abbrev nonterminatingDigits (b : ℕ) [NeZero b] (r : ℝ) (i : ℕ) : Fin b :=
  Real.nonterminatingDigits b r i

/-- Every real number `r ∈ (0, 1]` has a unique non-terminating (not ultimately `0`) expansion in
any base `b > 1`. -/
theorem existsUnique_ofDigits_not_isTerminatingDigits {b : ℕ} (hb : 1 < b) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! d : ℕ → Fin b, ¬ IsTerminatingDigits d ∧ ofDigits d = r :=
  Real.existsUnique_ofDigits_not_isTerminatingDigits hb hr

/-- Canonical equivalence between non-terminating base-`b` digit sequences and `Set.Ioc (0 : ℝ) 1`
for `b > 1`. -/
public noncomputable abbrev nonterminatingDigitsEquivIoc {b : ℕ} [NeZero b] (hb : 1 < b) :
    {d : ℕ → Fin b // ¬ IsTerminatingDigits d} ≃ Set.Ioc (0 : ℝ) 1 :=
  Real.nonterminatingDigitsEquivIoc hb

/-- Non-uniqueness of terminating base-`b` expansions (`b > 1`):
`(0.1000…)_b = (0.0(b-1)(b-1)(b-1)…)_b`. -/
theorem terminating_base_nonunique {b : ℕ} [NeZero b] (hb : 1 < b) :
    ofDigits (fun i ↦ if i = 0 then (⟨1, hb⟩ : Fin b) else 0) =
      ofDigits (fun i ↦ if i = 0 then 0 else (⟨b - 1, Nat.sub_one_lt_of_lt hb⟩ : Fin b)) :=
  Real.terminating_base_nonunique hb

/-- Finite partial-sum truncation `r|_{≤ n}` of the non-terminating base-`b` expansion of `x` to
its first `n` summands. -/
public noncomputable abbrev nonterminatingTrunc (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) : ℝ :=
  Real.nonterminatingTrunc b x n

end RadixRecalls

/-! ### Private helpers -/

private lemma ofDigitsTerm_eq {b : ℕ} (a : ℕ → Fin b) (i : ℕ) :
    ofDigitsTerm a i = (a i : ℝ) * ((b : ℝ) ^ (i + 1))⁻¹ :=
  rfl

private lemma val_ite_one_two_ne_zero {b : ℕ} (hb : 2 < b) {P : Prop} [Decidable P] :
    (((if P then (⟨1, one_lt_two.trans hb⟩ : Fin b) else (⟨2, hb⟩ : Fin b)) : Fin b) : ℕ) ≠
      0 := by
  split_ifs <;> simp

/-! ### Classical `(1, 2)` anti-diagonal and Salehi's inductive `(1, 2)` construction (`b > 2`) -/

section BaseGtTwo

/-- Classical `(1, 2)` anti-diagonal base-`b` digit sequence (`b > 2`) for a real sequence
`r : ℕ → ℝ`: digit `1` if the `i`-th non-terminating digit of `r i` is not `1`, and `2`
otherwise. -/
noncomputable def classicalRealDiagDigits (b : ℕ) (hb : 2 < b) (r : ℕ → ℝ) (i : ℕ) : Fin b :=
  let _ : NeZero b := ⟨(Nat.zero_lt_of_lt hb).ne'⟩
  if nonterminatingDigits b (r i) i ≠ ⟨1, one_lt_two.trans hb⟩ then
    ⟨1, one_lt_two.trans hb⟩
  else
    ⟨2, hb⟩

/-- Definitional expansion of `classicalRealDiagDigits`. -/
theorem classicalRealDiagDigits_def {b : ℕ} [NeZero b] (hb : 2 < b) (r : ℕ → ℝ) :
    classicalRealDiagDigits b hb r = fun i ↦
      if nonterminatingDigits b (r i) i ≠ ⟨1, one_lt_two.trans hb⟩ then
        ⟨1, one_lt_two.trans hb⟩
      else
        ⟨2, hb⟩ :=
  rfl

/-- Pointwise formula for `classicalRealDiagDigits`. -/
@[simp, grind =]
theorem classicalRealDiagDigits_apply {b : ℕ} [NeZero b] (hb : 2 < b) (r : ℕ → ℝ) (i : ℕ) :
    classicalRealDiagDigits b hb r i =
      if nonterminatingDigits b (r i) i ≠ ⟨1, one_lt_two.trans hb⟩ then
        ⟨1, one_lt_two.trans hb⟩
      else
        ⟨2, hb⟩ :=
  rfl

/-- Classical `(1, 2)` anti-diagonal real number in `(0, 1]` associated to `r : ℕ → ℝ` in base
`b > 2`. -/
noncomputable def classicalRealDiag (b : ℕ) (hb : 2 < b) (r : ℕ → ℝ) : ℝ :=
  ofDigits (classicalRealDiagDigits b hb r)

/-- Definitional expansion of `classicalRealDiag`. -/
theorem classicalRealDiag_def (b : ℕ) (hb : 2 < b) (r : ℕ → ℝ) :
    classicalRealDiag b hb r = ofDigits (classicalRealDiagDigits b hb r) :=
  rfl

/-- `classicalRealDiagDigits b hb r` is never terminating, since every digit is `1` or `2`. -/
theorem not_isTerminatingDigits_classicalRealDiagDigits {b : ℕ} (hb : 2 < b) (r : ℕ → ℝ) :
    ¬ IsTerminatingDigits (classicalRealDiagDigits b hb r) := by
  have : NeZero b := ⟨by omega⟩
  rw [isTerminatingDigits_iff]
  rintro ⟨N, hN⟩
  have h := hN N le_rfl
  rw [classicalRealDiagDigits_apply] at h
  exact val_ite_one_two_ne_zero hb h

/-- For any base `b > 2` and `r : ℕ → ℝ`, `classicalRealDiag b hb r` lies in `(0, 1]`. -/
theorem classicalRealDiag_mem_Ioc {b : ℕ} (hb : 2 < b) (r : ℕ → ℝ) :
    classicalRealDiag b hb r ∈ Set.Ioc (0 : ℝ) 1 :=
  ofDigits_mem_Ioc_of_not_isTerminatingDigits (one_lt_two.trans hb)
    (not_isTerminatingDigits_classicalRealDiagDigits hb r)

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]` and base `b > 2`, the classical `(1, 2)`
anti-diagonal real differs from every `r n`. -/
theorem classicalRealDiag_ne {b : ℕ} (hb : 2 < b) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    classicalRealDiag b hb r ≠ r n := by
  have : NeZero b := ⟨by omega⟩
  have hb1 : 1 < b := one_lt_two.trans hb
  intro heq
  have hof : ofDigits (classicalRealDiagDigits b hb r) =
      ofDigits (Real.nonterminatingDigits b (r n)) :=
    heq.trans (ofDigits_nonterminatingDigits hb1 (hr n)).symm
  have hd_eq : classicalRealDiagDigits b hb r = Real.nonterminatingDigits b (r n) :=
    eq_of_ofDigits_eq_of_not_isTerminatingDigits hb1
      (not_isTerminatingDigits_classicalRealDiagDigits hb r)
      (not_isTerminatingDigits_nonterminatingDigits hb1 (hr n)) hof
  have hn := congrFun hd_eq n
  rw [classicalRealDiagDigits_apply] at hn
  split_ifs at hn with hne
  · exact hne hn.symm
  · push Not at hne
    have hval : (2 : ℕ) = 1 := by
      have := congrArg Fin.val (hn.trans hne)
      simp at this
    omega

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]` and base `b > 2`, `classicalRealDiag b hb r` is not
in `Set.range r`. -/
theorem classicalRealDiag_notMem_range {b : ℕ} (hb : 2 < b) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) :
    classicalRealDiag b hb r ∉ Set.range r := by
  rintro ⟨n, hn⟩
  exact classicalRealDiag_ne hb hr n hn.symm

/-- Salehi's strong-inductive `(1, 2)` base-`b` digit sequence (`b > 2`) for `r : ℕ → ℝ`: at step
`n`, choose digit `1` if extending the prior partial sum by `1 * b^{-(n+1)}` differs from the
`(n + 1)`-digit truncation of `r n`, and choose digit `2` otherwise. -/
noncomputable def inductiveRealDiagDigits (b : ℕ) (hb : 2 < b) (r : ℕ → ℝ) (n : ℕ) : Fin b :=
  let _ : NeZero b := ⟨(Nat.zero_lt_of_lt hb).ne'⟩
  if (∑ i ∈ (Finset.range n).attach,
        (inductiveRealDiagDigits b hb r i.1 : ℝ) * ((b : ℝ) ^ (i.1 + 1))⁻¹) +
      ((b : ℝ) ^ (n + 1))⁻¹ ≠ nonterminatingTrunc b (r n) (n + 1) then
    ⟨1, one_lt_two.trans hb⟩
  else
    ⟨2, hb⟩
termination_by n
decreasing_by exact Finset.mem_range.mp i.2

/-- Strong-inductive unfolding recurrence for `inductiveRealDiagDigits`. -/
theorem inductiveRealDiagDigits_apply {b : ℕ} [NeZero b] (hb : 2 < b) (r : ℕ → ℝ) (n : ℕ) :
    inductiveRealDiagDigits b hb r n =
      if (∑ i ∈ Finset.range n, ofDigitsTerm (inductiveRealDiagDigits b hb r) i) +
          ((b : ℝ) ^ (n + 1))⁻¹ ≠ nonterminatingTrunc b (r n) (n + 1) then
        ⟨1, one_lt_two.trans hb⟩
      else
        ⟨2, hb⟩ := by
  conv_lhs => rw [inductiveRealDiagDigits]
  have hsum : (∑ i ∈ (Finset.range n).attach,
        (inductiveRealDiagDigits b hb r i.1 : ℝ) * ((b : ℝ) ^ (i.1 + 1))⁻¹) =
      ∑ i ∈ Finset.range n, ofDigitsTerm (inductiveRealDiagDigits b hb r) i :=
    Finset.sum_attach (Finset.range n) (fun i ↦ ofDigitsTerm (inductiveRealDiagDigits b hb r) i)
  rw [hsum]

/-- Salehi's strong-inductive `(1, 2)` real number in `(0, 1]` associated to `r : ℕ → ℝ` in base
`b > 2`. -/
noncomputable def inductiveRealDiag (b : ℕ) (hb : 2 < b) (r : ℕ → ℝ) : ℝ :=
  ofDigits (inductiveRealDiagDigits b hb r)

/-- Definitional expansion of `inductiveRealDiag`. -/
theorem inductiveRealDiag_def (b : ℕ) (hb : 2 < b) (r : ℕ → ℝ) :
    inductiveRealDiag b hb r = ofDigits (inductiveRealDiagDigits b hb r) :=
  rfl

/-- `inductiveRealDiagDigits b hb r` is non-terminating, since every digit is `1` or `2`. -/
theorem not_isTerminatingDigits_inductiveRealDiagDigits {b : ℕ} (hb : 2 < b) (r : ℕ → ℝ) :
    ¬ IsTerminatingDigits (inductiveRealDiagDigits b hb r) := by
  have : NeZero b := ⟨by omega⟩
  rw [isTerminatingDigits_iff]
  rintro ⟨N, hN⟩
  have h := hN N le_rfl
  rw [inductiveRealDiagDigits_apply] at h
  exact val_ite_one_two_ne_zero hb h

/-- For any base `b > 2` and `r : ℕ → ℝ`, `inductiveRealDiag b hb r` lies in `(0, 1]`. -/
theorem inductiveRealDiag_mem_Ioc {b : ℕ} (hb : 2 < b) (r : ℕ → ℝ) :
    inductiveRealDiag b hb r ∈ Set.Ioc (0 : ℝ) 1 :=
  ofDigits_mem_Ioc_of_not_isTerminatingDigits (one_lt_two.trans hb)
    (not_isTerminatingDigits_inductiveRealDiagDigits hb r)

/-- At every stage `n`, the `(n + 1)`-digit truncation of `inductiveRealDiag b hb r` differs from
the `(n + 1)`-digit truncation of `r n`. -/
theorem nonterminatingTrunc_inductiveRealDiag_ne {b : ℕ} [NeZero b] (hb : 2 < b) (r : ℕ → ℝ)
    (n : ℕ) :
    nonterminatingTrunc b (inductiveRealDiag b hb r) (n + 1) ≠
      nonterminatingTrunc b (r n) (n + 1) := by
  have hb1 : 1 < b := one_lt_two.trans hb
  have hd : Real.nonterminatingDigits b (inductiveRealDiag b hb r) =
      inductiveRealDiagDigits b hb r :=
    nonterminatingDigits_ofDigits hb1 (not_isTerminatingDigits_inductiveRealDiagDigits hb r)
  dsimp only [nonterminatingTrunc]
  rw [Real.nonterminatingTrunc_apply, hd, Finset.sum_range_succ, ofDigitsTerm_eq]
  have hstep := inductiveRealDiagDigits_apply hb r n
  rw [hstep]
  split_ifs with hne
  · simpa using hne
  · push Not at hne
    have hpow_pos : 0 < ((b : ℝ) ^ (n + 1))⁻¹ := by positivity
    intro heq
    have hval : ((⟨2, hb⟩ : Fin b) : ℝ) = 2 := by norm_num
    rw [hval] at heq
    linarith

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]` and base `b > 2`, Salehi's strong-inductive real
`inductiveRealDiag b hb r` differs from every `r n`. -/
theorem inductiveRealDiag_ne {b : ℕ} (hb : 2 < b) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    inductiveRealDiag b hb r ≠ r n := by
  have : NeZero b := ⟨by omega⟩
  have hb1 : 1 < b := one_lt_two.trans hb
  intro heq
  have hof : ofDigits (inductiveRealDiagDigits b hb r) =
      ofDigits (Real.nonterminatingDigits b (r n)) :=
    heq.trans (ofDigits_nonterminatingDigits hb1 (hr n)).symm
  have hd_eq : inductiveRealDiagDigits b hb r = Real.nonterminatingDigits b (r n) :=
    eq_of_ofDigits_eq_of_not_isTerminatingDigits hb1
      (not_isTerminatingDigits_inductiveRealDiagDigits hb r)
      (not_isTerminatingDigits_nonterminatingDigits hb1 (hr n)) hof
  have htrunc_eq : nonterminatingTrunc b (inductiveRealDiag b hb r) (n + 1) =
      nonterminatingTrunc b (r n) (n + 1) := by
    dsimp only [nonterminatingTrunc]
    rw [Real.nonterminatingTrunc_apply, Real.nonterminatingTrunc_apply, inductiveRealDiag_def,
      nonterminatingDigits_ofDigits hb1 (not_isTerminatingDigits_inductiveRealDiagDigits hb r),
      hd_eq]
  exact nonterminatingTrunc_inductiveRealDiag_ne hb r n htrunc_eq

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]` and base `b > 2`, `inductiveRealDiag b hb r` does
not belong to `Set.range r`. -/
theorem inductiveRealDiag_notMem_range {b : ℕ} (hb : 2 < b) {r : ℕ → ℝ}
    (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) :
    inductiveRealDiag b hb r ∉ Set.range r := by
  rintro ⟨n, hn⟩
  exact inductiveRealDiag_ne hb hr n hn.symm

end BaseGtTwo

/-! ### Uncountability of `(0, 1]` and `ℝ` via Salehi's inductive construction -/

section Uncountability

/-- **Uncountability of `(0, 1]`** (Cantor, 1874; proved via Salehi's strong-inductive `(1, 2)`
construction at base `b = 3`): the half-open real interval `Set.Ioc (0 : ℝ) 1` is not countable. -/
theorem not_countable_Ioc_zero_one : ¬ (Set.Ioc (0 : ℝ) 1).Countable := by
  intro hcount
  obtain ⟨r, hr_eq⟩ := hcount.exists_eq_range ⟨1, zero_lt_one, le_rfl⟩
  have hr_mem : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1 := fun i ↦ hr_eq ▸ Set.mem_range_self i
  have hmem : inductiveRealDiag 3 (by decide) r ∈ Set.range r :=
    hr_eq ▸ inductiveRealDiag_mem_Ioc (by decide) r
  exact inductiveRealDiag_notMem_range (by decide) hr_mem hmem

/-- The type `ℝ` of real numbers is uncountable, deduced directly from
`not_countable_Ioc_zero_one`. -/
theorem not_countable_real_of_inductive : ¬ Countable ℝ := by
  intro _
  exact not_countable_Ioc_zero_one (Set.to_countable (Set.Ioc (0 : ℝ) 1))

end Uncountability

/-! ### Concrete six-term separation example (`b > 2`) -/

section SeparationExample

/-- Digit sequences for Salehi's six-term periodic family over any base `b > 2`:
`r₀ = 0.12̅`, `r₁ = 0.1̅`, `r₂ = 0.2̅`, `r₃ = 0.21̅`, `r₄ = 0.21̅₁` (`0.2` followed by all `1`s),
`r₅ = 0.12̅₁₂`, and `0.1̅` for `n ≥ 6`. -/
def salehiExampleDigits (b : ℕ) (hb : 2 < b) (n j : ℕ) : Fin b :=
  match n with
  | 0 => if j = 0 then ⟨1, one_lt_two.trans hb⟩ else ⟨2, hb⟩
  | 1 => ⟨1, one_lt_two.trans hb⟩
  | 2 => ⟨2, hb⟩
  | 3 => if j % 2 = 0 then ⟨2, hb⟩ else ⟨1, one_lt_two.trans hb⟩
  | 4 => if j = 0 then ⟨2, hb⟩ else ⟨1, one_lt_two.trans hb⟩
  | 5 => if j % 2 = 0 then ⟨1, one_lt_two.trans hb⟩ else ⟨2, hb⟩
  | _ + 6 => ⟨1, one_lt_two.trans hb⟩

/-- Definitional expansion of `salehiExampleDigits`. -/
theorem salehiExampleDigits_def (b : ℕ) (hb : 2 < b) (n j : ℕ) :
    salehiExampleDigits b hb n j =
      match n with
      | 0 => if j = 0 then ⟨1, one_lt_two.trans hb⟩ else ⟨2, hb⟩
      | 1 => ⟨1, one_lt_two.trans hb⟩
      | 2 => ⟨2, hb⟩
      | 3 => if j % 2 = 0 then ⟨2, hb⟩ else ⟨1, one_lt_two.trans hb⟩
      | 4 => if j = 0 then ⟨2, hb⟩ else ⟨1, one_lt_two.trans hb⟩
      | 5 => if j % 2 = 0 then ⟨1, one_lt_two.trans hb⟩ else ⟨2, hb⟩
      | _ + 6 => ⟨1, one_lt_two.trans hb⟩ :=
  rfl

/-- Salehi's concrete sequence of real numbers in `(0, 1]` over any base `b > 2`, separating the
classical `(1, 2)` anti-diagonal real from the strong-inductive `(1, 2)` real. -/
noncomputable def salehiExampleSeq (b : ℕ) (hb : 2 < b) (n : ℕ) : ℝ :=
  ofDigits (salehiExampleDigits b hb n)

/-- Definitional expansion of `salehiExampleSeq`. -/
theorem salehiExampleSeq_def (b : ℕ) (hb : 2 < b) :
    salehiExampleSeq b hb = fun n ↦ ofDigits (salehiExampleDigits b hb n) :=
  rfl

/-- Pointwise formula for `salehiExampleSeq`. -/
@[simp, grind =]
theorem salehiExampleSeq_apply (b : ℕ) (hb : 2 < b) (n : ℕ) :
    salehiExampleSeq b hb n = ofDigits (salehiExampleDigits b hb n) :=
  rfl

/-- Every digit sequence in `salehiExampleDigits b hb` is non-terminating. -/
theorem not_isTerminatingDigits_salehiExampleDigits {b : ℕ} (hb : 2 < b) (n : ℕ) :
    ¬ IsTerminatingDigits (salehiExampleDigits b hb n) := by
  rw [isTerminatingDigits_iff]
  rintro ⟨N, hN⟩
  have h := hN N le_rfl
  rcases n with _ | _ | _ | _ | _ | _ | n <;>
    by_cases h0 : N = 0 <;> by_cases h2 : N % 2 = 0 <;>
    simp [salehiExampleDigits, h0, h2] at h

/-- Every term of `salehiExampleSeq b hb` lies in `Set.Ioc (0 : ℝ) 1`. -/
theorem salehiExampleSeq_mem_Ioc {b : ℕ} (hb : 2 < b) (n : ℕ) :
    salehiExampleSeq b hb n ∈ Set.Ioc (0 : ℝ) 1 :=
  ofDigits_mem_Ioc_of_not_isTerminatingDigits (one_lt_two.trans hb)
    (not_isTerminatingDigits_salehiExampleDigits hb n)

private lemma nonterminatingDigits_salehiExampleSeq {b : ℕ} [NeZero b] (hb : 2 < b) (n : ℕ) :
    nonterminatingDigits b (salehiExampleSeq b hb n) = salehiExampleDigits b hb n :=
  nonterminatingDigits_ofDigits (one_lt_two.trans hb)
    (not_isTerminatingDigits_salehiExampleDigits hb n)

/-- On `salehiExampleSeq b hb`, the classical `(1, 2)` anti-diagonal sequence begins with
`(2, 2, 1, 2, 2, 1)` (`c = 0.221221…`). -/
theorem classicalRealDiagDigits_salehiExampleSeq_first_six {b : ℕ} (hb : 2 < b) :
    (classicalRealDiagDigits b hb (salehiExampleSeq b hb) 0 : ℕ) = 2 ∧
      (classicalRealDiagDigits b hb (salehiExampleSeq b hb) 1 : ℕ) = 2 ∧
      (classicalRealDiagDigits b hb (salehiExampleSeq b hb) 2 : ℕ) = 1 ∧
      (classicalRealDiagDigits b hb (salehiExampleSeq b hb) 3 : ℕ) = 2 ∧
      (classicalRealDiagDigits b hb (salehiExampleSeq b hb) 4 : ℕ) = 2 ∧
      (classicalRealDiagDigits b hb (salehiExampleSeq b hb) 5 : ℕ) = 1 := by
  have : NeZero b := ⟨by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [classicalRealDiagDigits_apply, nonterminatingDigits_salehiExampleSeq];
     simp [salehiExampleDigits, Fin.ext_iff])

private lemma inductiveRealDiagDigits_eq_iff_prefix {b : ℕ} [NeZero b] (hb : 2 < b)
    (r : ℕ → ℝ) (n : ℕ) :
    ((∑ i ∈ Finset.range n, ofDigitsTerm (inductiveRealDiagDigits b hb r) i) +
        ((b : ℝ) ^ (n + 1))⁻¹ = nonterminatingTrunc b (r n) (n + 1)) ↔
      (∀ i < n, inductiveRealDiagDigits b hb r i = nonterminatingDigits b (r n) i) ∧
        nonterminatingDigits b (r n) n = ⟨1, one_lt_two.trans hb⟩ := by
  have hb1 : 1 < b := one_lt_two.trans hb
  let cand : ℕ → Fin b := fun i ↦
    if i < n then inductiveRealDiagDigits b hb r i else ⟨1, hb1⟩
  have hcand_sum : ∑ i ∈ Finset.range (n + 1), ofDigitsTerm cand i =
      (∑ i ∈ Finset.range n, ofDigitsTerm (inductiveRealDiagDigits b hb r) i) +
        ((b : ℝ) ^ (n + 1))⁻¹ := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ofDigitsTerm_eq, ofDigitsTerm_eq]
      simp [cand, Finset.mem_range.mp hi]
    · rw [ofDigitsTerm_eq]
      simp [cand]
  dsimp only [nonterminatingTrunc, nonterminatingDigits]
  rw [← hcand_sum, Real.nonterminatingTrunc_apply, sum_ofDigitsTerm_eq_iff hb1]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa [cand, hi] using h i (by omega)
    · simpa [cand] using (h n (by omega)).symm
  · rintro ⟨hpre, hlast⟩ i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · simpa [cand, hlt] using hpre i hlt
    · simpa [cand] using hlast.symm

/-- On `salehiExampleSeq b hb`, Salehi's strong-inductive `(1, 2)` sequence begins with
`(2, 1, 1, 1, 2, 1)` (`σ = 0.211121…`). -/
theorem inductiveRealDiagDigits_salehiExampleSeq_first_six {b : ℕ} (hb : 2 < b) :
    (inductiveRealDiagDigits b hb (salehiExampleSeq b hb) 0 : ℕ) = 2 ∧
      (inductiveRealDiagDigits b hb (salehiExampleSeq b hb) 1 : ℕ) = 1 ∧
      (inductiveRealDiagDigits b hb (salehiExampleSeq b hb) 2 : ℕ) = 1 ∧
      (inductiveRealDiagDigits b hb (salehiExampleSeq b hb) 3 : ℕ) = 1 ∧
      (inductiveRealDiagDigits b hb (salehiExampleSeq b hb) 4 : ℕ) = 2 ∧
      (inductiveRealDiagDigits b hb (salehiExampleSeq b hb) 5 : ℕ) = 1 := by
  have : NeZero b := ⟨by omega⟩
  let r := salehiExampleSeq b hb
  have h_eq {n : ℕ}
      (hq : (∀ i < n, inductiveRealDiagDigits b hb r i = salehiExampleDigits b hb n i) ∧
        salehiExampleDigits b hb n n = ⟨1, one_lt_two.trans hb⟩) :
      inductiveRealDiagDigits b hb r n = ⟨2, hb⟩ := by
    rw [inductiveRealDiagDigits_apply]
    split_ifs with hne
    · exfalso
      exact hne ((inductiveRealDiagDigits_eq_iff_prefix hb r n).mpr
        (by rwa [nonterminatingDigits_salehiExampleSeq hb n]))
    · rfl
  have h_ne {n : ℕ}
      (hq : ¬ ((∀ i < n, inductiveRealDiagDigits b hb r i = salehiExampleDigits b hb n i) ∧
        salehiExampleDigits b hb n n = ⟨1, one_lt_two.trans hb⟩)) :
      inductiveRealDiagDigits b hb r n = ⟨1, one_lt_two.trans hb⟩ := by
    rw [inductiveRealDiagDigits_apply]
    split_ifs with hne
    · rfl
    · push Not at hne
      exfalso
      exact hq (by rwa [← nonterminatingDigits_salehiExampleSeq hb n,
        ← inductiveRealDiagDigits_eq_iff_prefix hb r n])
  have h0 : inductiveRealDiagDigits b hb r 0 = ⟨2, hb⟩ :=
    h_eq ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simp [salehiExampleDigits]⟩
  have h1 : inductiveRealDiagDigits b hb r 1 = ⟨1, one_lt_two.trans hb⟩ := by
    refine h_ne fun ⟨hpre, _⟩ ↦ ?_
    have := congrArg Fin.val (hpre 0 Nat.zero_lt_one)
    rw [h0] at this
    simp [salehiExampleDigits] at this
  have h2 : inductiveRealDiagDigits b hb r 2 = ⟨1, one_lt_two.trans hb⟩ := by
    refine h_ne fun ⟨_, hlast⟩ ↦ ?_
    have := congrArg Fin.val hlast
    simp [salehiExampleDigits] at this
  have h3 : inductiveRealDiagDigits b hb r 3 = ⟨1, one_lt_two.trans hb⟩ := by
    refine h_ne fun ⟨hpre, _⟩ ↦ ?_
    have := congrArg Fin.val (hpre 2 (by omega))
    rw [h2] at this
    simp [salehiExampleDigits] at this
  have h4 : inductiveRealDiagDigits b hb r 4 = ⟨2, hb⟩ := by
    refine h_eq ⟨fun i hi ↦ ?_, by simp [salehiExampleDigits]⟩
    interval_cases i
    · simp [h0, salehiExampleDigits]
    · simp [h1, salehiExampleDigits]
    · simp [h2, salehiExampleDigits]
    · simp [h3, salehiExampleDigits]
  have h5 : inductiveRealDiagDigits b hb r 5 = ⟨1, one_lt_two.trans hb⟩ := by
    refine h_ne fun ⟨hpre, _⟩ ↦ ?_
    have := congrArg Fin.val (hpre 0 (by omega))
    rw [h0] at this
    simp [salehiExampleDigits] at this
  exact ⟨by simp [r, h0], by simp [r, h1], by simp [r, h2], by simp [r, h3], by simp [r, h4],
    by simp [r, h5]⟩

/-- For every base `b > 2`, `salehiExampleSeq b hb` strictly separates the classical `(1, 2)`
anti-diagonal real from Salehi's strong-inductive `(1, 2)` real. -/
theorem classicalRealDiag_ne_inductiveRealDiag_salehiExampleSeq {b : ℕ} (hb : 2 < b) :
    classicalRealDiag b hb (salehiExampleSeq b hb) ≠
      inductiveRealDiag b hb (salehiExampleSeq b hb) := by
  intro heq
  have hd_eq : classicalRealDiagDigits b hb (salehiExampleSeq b hb) =
      inductiveRealDiagDigits b hb (salehiExampleSeq b hb) :=
    eq_of_ofDigits_eq_of_not_isTerminatingDigits (one_lt_two.trans hb)
      (not_isTerminatingDigits_classicalRealDiagDigits hb _)
      (not_isTerminatingDigits_inductiveRealDiagDigits hb _) heq
  have hc1 := (classicalRealDiagDigits_salehiExampleSeq_first_six hb).2.1
  have hi1 := (inductiveRealDiagDigits_salehiExampleSeq_first_six hb).2.1
  have hcongr : (classicalRealDiagDigits b hb (salehiExampleSeq b hb) 1 : ℕ) =
      (inductiveRealDiagDigits b hb (salehiExampleSeq b hb) 1 : ℕ) :=
    congrArg (fun f : ℕ → Fin b ↦ (f 1 : ℕ)) hd_eq
  omega

/-- Concrete non-degenerate joint-hypothesis witness at base `b = 3`: `salehiExampleSeq 3` is a
sequence in `(0, 1]` whose classical `(1, 2)` anti-diagonal real and Salehi strong-inductive
`(1, 2)` real both lie outside `Set.range (salehiExampleSeq 3)` and are strictly distinct. -/
theorem salehiExampleSeq_three_witness :
    (∀ i, salehiExampleSeq 3 (by decide) i ∈ Set.Ioc (0 : ℝ) 1) ∧
      classicalRealDiag 3 (by decide) (salehiExampleSeq 3 (by decide)) ∉
        Set.range (salehiExampleSeq 3 (by decide)) ∧
      inductiveRealDiag 3 (by decide) (salehiExampleSeq 3 (by decide)) ∉
        Set.range (salehiExampleSeq 3 (by decide)) ∧
      classicalRealDiag 3 (by decide) (salehiExampleSeq 3 (by decide)) ≠
        inductiveRealDiag 3 (by decide) (salehiExampleSeq 3 (by decide)) :=
  ⟨salehiExampleSeq_mem_Ioc (by decide),
    classicalRealDiag_notMem_range (by decide) (salehiExampleSeq_mem_Ioc (by decide)),
    inductiveRealDiag_notMem_range (by decide) (salehiExampleSeq_mem_Ioc (by decide)),
    classicalRealDiag_ne_inductiveRealDiag_salehiExampleSeq (by decide)⟩

end SeparationExample

end Papers.arxiv_2510_15321
