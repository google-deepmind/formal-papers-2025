module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, Brittany Ohlinger,
   Jennifer Wilson, "Sequential Apportionment from Stationary Divisor Methods", arXiv:2512.20686
   (v2), https://arxiv.org/abs/2512.20686. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20686.TwoPartyClassification
public import Papers.arxiv_2512_20686.MultiPartyCharacterization
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Source Discrepancy Counterexamples

This module formalizes the worked numerical and parameterized examples across Sections 2-5 of
`arXiv:2512.20686v2`, together with the Hill-Huntington geometric-mean sequential method and
concrete verification/counterexample lemmas, all proved under standard Lean axioms:
1. Two-party votes `(32, 14)` (`example_thirtyTwo_fourteen_prefixes`,
   `example_thirtyTwo_fourteen_counts`, `example_thirtyTwo_fourteen_periodicity`):
   Adams (`c = 0`) and D'Hondt (`c = 1`) prefixes and seat counts at `h = 2, 5, 6, 23, 46`.
2. Hill-Huntington geometric-mean divisor method (`hillHuntingtonRounding`,
   `isRoundingRule_hillHuntingtonRounding`, `hillHuntingtonWinner`, `hillHuntingtonSeq`,
   `hillHuntingtonCount`, `hillHuntingtonPrefix`) and non-periodicity on `(23, 4)` despite weak
   proportionality (`hillHuntington_twentyThree_four_prefixes`,
   `hillHuntington_twentyThree_four_not_periodic_twentySeven`,
   `hillHuntington_twentyThree_four_not_periodic`).
3. Two-party votes `(16, 7)` (`example_sixteen_seven_count_and_period`,
   `example_sixteen_seven_key_cutPoints`, `example_sixteen_seven_table`): period `23`, exactly
   `10` distinct stationary sequences on `[0, 1]`, explicit block vectors at `c = 0, 1/2, 1`,
   and all nine half-open interval rows `[ℓ / 9, (ℓ + 1) / 9)`.
4. Parameterized family `p₂ = 7, p₁ = 7 * a + 2` (`example_seven_mul_add_two_nu_indep`,
   `example_seven_mul_add_two_jumps`): independence of `k_2, ..., k_7` from `ν` and explicit
   jump indices for `ℓ' = 0, 1, 2`.
5. Three-party lifting on `![16, 11, 7]` (`example_lift_sixteen_eleven_seven`): pairwise periodic
   lists of lengths `27, 23, 18` and exact 34-seat lifted sequence on `c ∈ [0, 1/9)`.
6. Four-party executive-committee comparison on `![27, 25, 17, 9]`
   (`seqApportCount_const_of_adams_eq_dhondt`, `example_northern_ireland_ten_seats`):
   first `10` seats under D'Hondt and Adams, shared `[0, 1, 2]` opening, and identical
   `![4, 3, 2, 1]` 10-seat allocation across all `c ∈ [0, 1]`.
7. Source discrepancy counterexamples (`erratum_reversed_vote_order`,
   `erratum_divisor_bound_zero_seat`, `erratum_amax_trailing_sign`).

## Main declarations
* `Papers.«arxiv-2512.20686».hillHuntingtonRounding`: geometric-mean rounding rule
  `f(k) = √((k - 1) k)`.
* `Papers.«arxiv-2512.20686».isRoundingRule_hillHuntingtonRounding`: proof that
  `hillHuntingtonRounding` satisfies `IsRoundingRule`.
* `Papers.«arxiv-2512.20686».hillHuntingtonSeq`, `hillHuntingtonCount`, `hillHuntingtonPrefix`:
  sequential two-party Hill-Huntington allocation.
* `Papers.«arxiv-2512.20686».hillHuntington_twentyThree_four_not_periodic_twentySeven`,
  `Papers.«arxiv-2512.20686».hillHuntington_twentyThree_four_not_periodic`: weak proportionality
  at `h = 27, 54` alongside failure of period `27` and of every positive period `Q > 0`.
* `Papers.«arxiv-2512.20686».example_thirtyTwo_fourteen_prefixes`,
  `Papers.«arxiv-2512.20686».example_sixteen_seven_key_cutPoints`,
  `Papers.«arxiv-2512.20686».example_seven_mul_add_two_jumps`,
  `Papers.«arxiv-2512.20686».example_lift_sixteen_eleven_seven`,
  `Papers.«arxiv-2512.20686».example_northern_ireland_ten_seats`: worked paper examples.
* `Papers.«arxiv-2512.20686».erratum_reversed_vote_order`,
  `Papers.«arxiv-2512.20686».erratum_divisor_bound_zero_seat`,
  `Papers.«arxiv-2512.20686».erratum_amax_trailing_sign`: source discrepancy counterexamples.

## Source correspondence
* `jones-wilson-arxiv2.tex`:
  Worked examples across Sections 2-5.
-/

public section

namespace Papers.arxiv_2512_20686

/-! ### Computable Integer Bridge for D'Hondt (`c = 1`) -/

private def natDhondtBeats {n : ℕ} (p a : Fin n → ℕ) (i j : Fin n) : Bool :=
  decide (p j * (a i + 1) < p i * (a j + 1) ∨
    (p j * (a i + 1) = p i * (a j + 1) ∧ i < j))

private def natDhondtWinner {n : ℕ} [NeZero n] (p a : Fin n → ℕ) : Fin n :=
  ((List.finRange n).find? fun w ↦
    (List.finRange n).all fun j ↦ decide (j = w) || natDhondtBeats p a w j).getD 0

private def natDhondtState {n : ℕ} [NeZero n] (p : Fin n → ℕ) : ℕ → (Fin n → ℕ)
  | 0 => fun _ ↦ 0
  | t + 1 =>
    let w := natDhondtWinner p (natDhondtState p t)
    fun i ↦ if i = w then natDhondtState p t i + 1 else natDhondtState p t i

private def natDhondtSeq {n : ℕ} [NeZero n] (p : Fin n → ℕ) (t : ℕ) : Fin n :=
  natDhondtWinner p (natDhondtState p t)

private lemma stationaryBeats_one_iff_natDhondtBeats {n : ℕ} (p a : Fin n → ℕ) (i j : Fin n) :
    stationaryBeats (fun k ↦ (p k : ℝ)) 1 a i j ↔ natDhondtBeats p a i j = true := by
  have hi : (0 : ℝ) < (a i : ℝ) + 1 := by positivity
  have hj : (0 : ℝ) < (a j : ℝ) + 1 := by positivity
  rw [stationaryBeats_iff_of_pos hi hj]
  unfold natDhondtBeats
  rw [decide_eq_true_iff]
  constructor
  · rintro (hlt | ⟨heq, hij⟩)
    · left; exact_mod_cast hlt
    · right; exact ⟨by exact_mod_cast heq, hij⟩
  · rintro (hlt | ⟨heq, hij⟩)
    · left; exact_mod_cast hlt
    · right; exact ⟨by exact_mod_cast heq, hij⟩

private lemma stationaryWinner_one_eq_natDhondtWinner {n : ℕ} [NeZero n] (p a : Fin n → ℕ) :
    stationaryWinner (fun k ↦ (p k : ℝ)) 1 a = natDhondtWinner p a := by
  set w₀ := stationaryWinner (fun k ↦ (p k : ℝ)) 1 a
  set P : Fin n → Bool := fun w ↦
    (List.finRange n).all fun j ↦ decide (j = w) || natDhondtBeats p a w j
  have hw₀ : P w₀ = true := by
    dsimp [P]
    rw [List.all_eq_true]
    intro j _
    by_cases hj : j = w₀
    · simp [hj]
    · simp only [hj, decide_false, Bool.false_or]
      exact (stationaryBeats_one_iff_natDhondtBeats p a w₀ j).mp
        (stationaryBeats_of_stationaryWinner zero_le_one hj)
  unfold natDhondtWinner
  change w₀ = ((List.finRange n).find? P).getD 0
  cases hfind : (List.finRange n).find? P with
  | none =>
    exact False.elim (by
      have hnone := List.find?_eq_none.mp hfind w₀ (List.mem_finRange w₀)
      exact hnone hw₀)
  | some w =>
    have hPw : P w = true := List.find?_some hfind
    dsimp [P] at hPw
    rw [List.all_eq_true] at hPw
    have heq : stationaryWinner (fun k ↦ (p k : ℝ)) 1 a = w := by
      rw [stationaryWinner_eq_iff zero_le_one]
      intro j hj
      have hj_or := hPw j (List.mem_finRange j)
      simp only [hj, decide_false, Bool.false_or] at hj_or
      exact (stationaryBeats_one_iff_natDhondtBeats p a w j).mpr hj_or
    simpa [w₀] using heq

private lemma seqApportCount_one_eq_natDhondtState {n : ℕ} [NeZero n] (p : Fin n → ℕ) (t : ℕ) :
    seqApportCount (fun k ↦ (p k : ℝ)) 1 t = natDhondtState p t := by
  induction t with
  | zero =>
    ext i; simp [natDhondtState]
  | succ t ih =>
    ext i
    rw [seqApportCount_succ_apply, seqApport_def, ih, stationaryWinner_one_eq_natDhondtWinner]
    rfl

private lemma seqApport_one_eq_natDhondtSeq {n : ℕ} [NeZero n] (p : Fin n → ℕ) (t : ℕ) :
    seqApport (fun k ↦ (p k : ℝ)) 1 t = natDhondtSeq p t := by
  rw [seqApport_def, seqApportCount_one_eq_natDhondtState,
    stationaryWinner_one_eq_natDhondtWinner]
  rfl

private lemma seqApportPrefix_one_eq_natDhondt {n : ℕ} [NeZero n] (p : Fin n → ℕ) (h : ℕ) :
    seqApportPrefix (fun k ↦ (p k : ℝ)) 1 h = List.ofFn fun k : Fin h ↦ natDhondtSeq p k := by
  rw [seqApportPrefix_def]
  exact congrArg List.ofFn (funext fun k ↦ seqApport_one_eq_natDhondtSeq p k)

/-! ### Worked Example on Votes `(32, 14)` (`firstex` and Periodic Continuation) -/

private lemma seqApport_thirtyTwo_fourteen_zero :
    seqApport (twoPartyVotes 32 14) 0 = twoPartySeq 16 7 (twoPartyEllBlock 16 7 0) := by
  have hgcd := seqApport_twoParty_div_gcd (p₁ := 32) (p₂ := 14) (by decide) (le_rfl : (0 : ℝ) ≤ 0)
  norm_num at hgcd
  have hmem : (0 : ℝ) ∈ Set.Ico (((0 : ℕ) : ℝ) / ((16 : ℝ) - 7))
      (((0 + 1 : ℕ) : ℝ) / ((16 : ℝ) - 7)) := by
    rw [Set.mem_Ico]; norm_num
  have hell := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 16) (p₂ := 7) (ℓ := 0)
    (by decide) (by decide) (by decide) hmem
  norm_num at hell
  exact hgcd.trans hell

private lemma seqApport_thirtyTwo_fourteen_one :
    seqApport (twoPartyVotes 32 14) 1 = twoPartySeq 16 7 (twoPartyEllBlock 16 7 9) := by
  have hgcd := seqApport_twoParty_div_gcd (p₁ := 32) (p₂ := 14) (by decide) zero_le_one
  norm_num at hgcd
  have hmem : (1 : ℝ) ∈ Set.Ico (((9 : ℕ) : ℝ) / ((16 : ℝ) - 7))
      (((9 + 1 : ℕ) : ℝ) / ((16 : ℝ) - 7)) := by
    rw [Set.mem_Ico]; norm_num
  have hell := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 16) (p₂ := 7) (ℓ := 9)
    (by decide) (by decide) (by decide) hmem
  norm_num at hell
  exact hgcd.trans hell

/-- For two-party votes `(32, 14)`:
* under Adams (`c = 0`), the first `5` seats are `[0, 1, 0, 0, 1]` (`1, 2, 1, 1, 2`), and after
  the initial `2` seats `[0, 1]` the next `3` seats `[0, 0, 1]` match D'Hondt's first `3` seats;
* under D'Hondt (`c = 1`), after `4` seats `[0, 0, 1, 0]` (`a = (3, 1)`), the fifth-seat
  comparison `32 / 4 = 8 > 7 = 14 / 2` awards the fifth seat to party `0` rather than party `1`,
  giving `seqApportPrefix (twoPartyVotes 32 14) 1 5 = [0, 0, 1, 0, 0]` and
  `seqApportPrefix (twoPartyVotes 32 14) 1 6 = [0, 0, 1, 0, 0, 1]`. -/
theorem example_thirtyTwo_fourteen_prefixes :
    seqApportPrefix (twoPartyVotes 32 14) 0 5 = [0, 1, 0, 0, 1] ∧
      seqApportPrefix (twoPartyVotes 32 14) 1 3 = [0, 0, 1] ∧
      (seqApportPrefix (twoPartyVotes 32 14) 0 5).drop 2 =
        seqApportPrefix (twoPartyVotes 32 14) 1 3 ∧
      ((32 : ℝ) / 4 > (14 : ℝ) / 2 ∧
        seqApportPrefix (twoPartyVotes 32 14) 1 5 = [0, 0, 1, 0, 0] ∧
        seqApportPrefix (twoPartyVotes 32 14) 1 5 ≠ [0, 0, 1, 0, 1]) ∧
      seqApportPrefix (twoPartyVotes 32 14) 1 6 = [0, 0, 1, 0, 0, 1] := by
  have hp0 : seqApportPrefix (twoPartyVotes 32 14) 0 5 = [0, 1, 0, 0, 1] := by
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_zero]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  have hp1_3 : seqApportPrefix (twoPartyVotes 32 14) 1 3 = [0, 0, 1] := by
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_one]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  have hp1_5 : seqApportPrefix (twoPartyVotes 32 14) 1 5 = [0, 0, 1, 0, 0] := by
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_one]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  have hp1_6 : seqApportPrefix (twoPartyVotes 32 14) 1 6 = [0, 0, 1, 0, 0, 1] := by
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_one]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  exact ⟨hp0, hp1_3, by rw [hp0, hp1_3]; rfl,
    ⟨by norm_num, hp1_5, by rw [hp1_5]; decide⟩, hp1_6⟩

/-- Seat counts for two-party votes `(32, 14)` under Adams (`c = 0`) and D'Hondt (`c = 1`) at
house sizes `h = 2, 5, 6`: at `h = 2` they differ (`(1, 1)` vs. `(2, 0)`), at `h = 5` Adams
gives `(3, 2)` while D'Hondt gives `(4, 1)`, and at `h = 6` both agree on `(4, 2)`. -/
theorem example_thirtyTwo_fourteen_counts :
    seqApportCount (twoPartyVotes 32 14) 0 5 = twoPartyNatVotes 3 2 ∧
      seqApportCount (twoPartyVotes 32 14) 1 5 = twoPartyNatVotes 4 1 ∧
      seqApportCount (twoPartyVotes 32 14) 0 6 = twoPartyNatVotes 4 2 ∧
      seqApportCount (twoPartyVotes 32 14) 1 6 = twoPartyNatVotes 4 2 ∧
      seqApportCount (twoPartyVotes 32 14) 0 2 = twoPartyNatVotes 1 1 ∧
      seqApportCount (twoPartyVotes 32 14) 1 2 = twoPartyNatVotes 2 0 ∧
      seqApportCount (twoPartyVotes 32 14) 0 2 ≠ seqApportCount (twoPartyVotes 32 14) 1 2 := by
  obtain ⟨hp0_5, _, _, ⟨_, hp1_5, _⟩, hp1_6⟩ := example_thirtyTwo_fourteen_prefixes
  have hp0_6 : seqApportPrefix (twoPartyVotes 32 14) 0 6 = [0, 1, 0, 0, 1, 0] := by
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_zero]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  have hp0_2 : seqApportPrefix (twoPartyVotes 32 14) 0 2 = [0, 1] := by
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_zero]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  have hp1_2 : seqApportPrefix (twoPartyVotes 32 14) 1 2 = [0, 0] := by
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_one]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  have hc0_5 : seqApportCount (twoPartyVotes 32 14) 0 5 = twoPartyNatVotes 3 2 := by
    ext i; rw [seqApportCount_eq_count, hp0_5, twoPartyNatVotes_def]; fin_cases i <;> decide
  have hc1_5 : seqApportCount (twoPartyVotes 32 14) 1 5 = twoPartyNatVotes 4 1 := by
    ext i; rw [seqApportCount_eq_count, hp1_5, twoPartyNatVotes_def]; fin_cases i <;> decide
  have hc0_6 : seqApportCount (twoPartyVotes 32 14) 0 6 = twoPartyNatVotes 4 2 := by
    ext i; rw [seqApportCount_eq_count, hp0_6, twoPartyNatVotes_def]; fin_cases i <;> decide
  have hc1_6 : seqApportCount (twoPartyVotes 32 14) 1 6 = twoPartyNatVotes 4 2 := by
    ext i; rw [seqApportCount_eq_count, hp1_6, twoPartyNatVotes_def]; fin_cases i <;> decide
  have hc0_2 : seqApportCount (twoPartyVotes 32 14) 0 2 = twoPartyNatVotes 1 1 := by
    ext i; rw [seqApportCount_eq_count, hp0_2, twoPartyNatVotes_def]; fin_cases i <;> decide
  have hc1_2 : seqApportCount (twoPartyVotes 32 14) 1 2 = twoPartyNatVotes 2 0 := by
    ext i; rw [seqApportCount_eq_count, hp1_2, twoPartyNatVotes_def]; fin_cases i <;> decide
  refine ⟨hc0_5, hc1_5, hc0_6, hc1_6, hc0_2, hc1_2, ?_⟩
  rw [hc0_2, hc1_2]
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- For two-party votes `(32, 14)` under D'Hondt (`c = 1`), the allocations at proportional
house sizes `h = 23` and `h = 46` are `(16, 7)` and `(32, 14)`, with the 23-seat prefix equal
to `twoPartyWord 16 7 ![2, 2, 2, 3, 2, 2, 3]` and the 46-seat prefix repeating it twice. -/
theorem example_thirtyTwo_fourteen_periodicity :
    let w := twoPartyWord 16 7 ![2, 2, 2, 3, 2, 2, 3]
    seqApportCount (twoPartyVotes 32 14) 1 23 = twoPartyNatVotes 16 7 ∧
      seqApportCount (twoPartyVotes 32 14) 1 46 = twoPartyNatVotes 32 14 ∧
      seqApportPrefix (twoPartyVotes 32 14) 1 23 = w ∧
      seqApportPrefix (twoPartyVotes 32 14) 1 46 = w ++ w := by
  intro w
  have hp23 : seqApportPrefix (twoPartyVotes 32 14) 1 23 = w := by
    dsimp only [w]
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_one]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  have hp46 : seqApportPrefix (twoPartyVotes 32 14) 1 46 = w ++ w := by
    dsimp only [w]
    rw [seqApportPrefix_def, seqApport_thirtyTwo_fourteen_one]
    simp_rw [twoPartySeq_def, twoPartyWord_def, twoPartyEllBlock_def]
    decide
  have hc23 : seqApportCount (twoPartyVotes 32 14) 1 23 = twoPartyNatVotes 16 7 := by
    ext i
    rw [seqApportCount_eq_count, hp23]
    dsimp only [w]
    rw [twoPartyWord_def, twoPartyNatVotes_def]
    fin_cases i <;> decide
  have hc46 : seqApportCount (twoPartyVotes 32 14) 1 46 = twoPartyNatVotes 32 14 := by
    ext i
    rw [seqApportCount_eq_count, hp46]
    dsimp only [w]
    rw [twoPartyWord_def, twoPartyNatVotes_def]
    fin_cases i <;> decide
  exact ⟨hc23, hc46, hp23, hp46⟩

/-! ### Hill-Huntington Method and Non-Periodicity on `(23, 4)` -/

/-- The Hill-Huntington (geometric-mean) rounding rule `f(k) = √((k - 1) k)`. -/
noncomputable def hillHuntingtonRounding (k : ℕ) : ℝ :=
  Real.sqrt (((k : ℝ) - 1) * k)

lemma hillHuntingtonRounding_def :
    hillHuntingtonRounding = fun k : ℕ ↦ Real.sqrt (((k : ℝ) - 1) * k) := by
  unfold hillHuntingtonRounding; rfl

@[simp]
lemma hillHuntingtonRounding_apply (k : ℕ) :
    hillHuntingtonRounding k = Real.sqrt (((k : ℝ) - 1) * k) := by
  unfold hillHuntingtonRounding; rfl

/-- The Hill-Huntington geometric-mean function `f(k) = √((k - 1) k)` is a valid Balinski-Young
rounding rule. -/
theorem isRoundingRule_hillHuntingtonRounding : IsRoundingRule hillHuntingtonRounding := by
  rw [isRoundingRule_def]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · simp only [hillHuntingtonRounding_apply]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hsub_nn : 0 ≤ (k : ℝ) - 1 := by linarith
    have hprod_nn : 0 ≤ ((k : ℝ) - 1) * k := mul_nonneg hsub_nn (by linarith)
    refine ⟨?_, ?_⟩
    · rw [Real.le_sqrt hsub_nn hprod_nn]
      nlinarith
    · rw [Real.sqrt_le_left (by linarith)]
      nlinarith
  · rintro ⟨a, b, _, hb, _, hfb⟩
    simp only [hillHuntingtonRounding_apply] at hfb
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hprod_nn : 0 ≤ ((b : ℝ) - 1) * b := mul_nonneg (by linarith) (by linarith)
    have hsq := (Real.sqrt_eq_iff_eq_sq hprod_nn (by linarith)).mp hfb
    nlinarith

/-- Next-seat winner for two-party sequential Hill-Huntington apportionment using geometric-mean
denominators `√(a_i (a_i + 1))`, zero-seat priority matching Adams' rule, and smallest-index
tie-breaking. -/
noncomputable def hillHuntingtonWinner (p₁ p₂ : ℝ) (a : Fin 2 → ℕ) : Fin 2 :=
  if a 0 = 0 then
    if a 1 = 0 then (if p₁ < p₂ then 1 else 0) else 0
  else if a 1 = 0 then 1
  else if p₂ / Real.sqrt ((a 1 : ℝ) * ((a 1 : ℝ) + 1)) ≤
      p₁ / Real.sqrt ((a 0 : ℝ) * ((a 0 : ℝ) + 1)) then 0 else 1

lemma hillHuntingtonWinner_def (p₁ p₂ : ℝ) (a : Fin 2 → ℕ) :
    hillHuntingtonWinner p₁ p₂ a =
      if a 0 = 0 then
        if a 1 = 0 then (if p₁ < p₂ then 1 else 0) else 0
      else if a 1 = 0 then 1
      else if p₂ / Real.sqrt ((a 1 : ℝ) * ((a 1 : ℝ) + 1)) ≤
          p₁ / Real.sqrt ((a 0 : ℝ) * ((a 0 : ℝ) + 1)) then 0 else 1 := by
  unfold hillHuntingtonWinner; rfl

/-- Recursive seat-count state for two-party sequential Hill-Huntington apportionment. -/
noncomputable def hillHuntingtonState (p₁ p₂ : ℝ) : ℕ → (Fin 2 → ℕ)
  | 0 => fun _ ↦ 0
  | t + 1 =>
    let w := hillHuntingtonWinner p₁ p₂ (hillHuntingtonState p₁ p₂ t)
    Function.update (hillHuntingtonState p₁ p₂ t) w (hillHuntingtonState p₁ p₂ t w + 1)

/-- Infinite sequential two-party Hill-Huntington apportionment sequence `ℕ → Fin 2`. -/
noncomputable def hillHuntingtonSeq (p₁ p₂ : ℝ) (t : ℕ) : Fin 2 :=
  hillHuntingtonWinner p₁ p₂ (hillHuntingtonState p₁ p₂ t)

lemma hillHuntingtonSeq_def (p₁ p₂ : ℝ) :
    hillHuntingtonSeq p₁ p₂ = fun t ↦ hillHuntingtonWinner p₁ p₂ (hillHuntingtonState p₁ p₂ t) := by
  unfold hillHuntingtonSeq; rfl

/-- Seat-count allocation vector after `h` seats under two-party Hill-Huntington apportionment. -/
noncomputable def hillHuntingtonCount (p₁ p₂ : ℝ) (h : ℕ) : Fin 2 → ℕ :=
  hillHuntingtonState p₁ p₂ h

lemma hillHuntingtonCount_def (p₁ p₂ : ℝ) (h : ℕ) :
    hillHuntingtonCount p₁ p₂ h = hillHuntingtonState p₁ p₂ h := by
  unfold hillHuntingtonCount; rfl

/-- Finite prefix of length `h` of the two-party Hill-Huntington apportionment sequence. -/
noncomputable def hillHuntingtonPrefix (p₁ p₂ : ℝ) (h : ℕ) : List (Fin 2) :=
  List.ofFn fun k : Fin h ↦ hillHuntingtonSeq p₁ p₂ k

lemma hillHuntingtonPrefix_def (p₁ p₂ : ℝ) (h : ℕ) :
    hillHuntingtonPrefix p₁ p₂ h = List.ofFn fun k : Fin h ↦ hillHuntingtonSeq p₁ p₂ k := by
  unfold hillHuntingtonPrefix; rfl

@[simp]
lemma hillHuntingtonCount_zero (p₁ p₂ : ℝ) (i : Fin 2) :
    hillHuntingtonCount p₁ p₂ 0 i = 0 := by
  unfold hillHuntingtonCount hillHuntingtonState; rfl

@[simp]
lemma hillHuntingtonCount_succ_apply (p₁ p₂ : ℝ) (h : ℕ) (i : Fin 2) :
    hillHuntingtonCount p₁ p₂ (h + 1) i =
      if i = hillHuntingtonSeq p₁ p₂ h then hillHuntingtonCount p₁ p₂ h i + 1
      else hillHuntingtonCount p₁ p₂ h i := by
  classical
  unfold hillHuntingtonCount hillHuntingtonSeq
  rw [hillHuntingtonState, Function.update_apply]
  split_ifs with hi
  · subst hi; rfl
  · rfl

@[simp]
lemma length_hillHuntingtonPrefix (p₁ p₂ : ℝ) (h : ℕ) :
    (hillHuntingtonPrefix p₁ p₂ h).length = h := by
  simp [hillHuntingtonPrefix_def]

@[simp]
lemma getElem_hillHuntingtonPrefix (p₁ p₂ : ℝ) (h : ℕ)
    {k : ℕ} (hk : k < (hillHuntingtonPrefix p₁ p₂ h).length) :
    (hillHuntingtonPrefix p₁ p₂ h)[k] = hillHuntingtonSeq p₁ p₂ k := by
  simp [hillHuntingtonPrefix_def]

lemma hillHuntingtonPrefix_succ (p₁ p₂ : ℝ) (h : ℕ) :
    hillHuntingtonPrefix p₁ p₂ (h + 1) =
      hillHuntingtonPrefix p₁ p₂ h ++ [hillHuntingtonSeq p₁ p₂ h] := by
  rw [hillHuntingtonPrefix_def, List.ofFn_succ', List.concat_eq_append, hillHuntingtonPrefix_def]
  rfl

/-- Each party's Hill-Huntington seat count equals its occurrence count in the finite prefix. -/
theorem hillHuntingtonCount_eq_count (p₁ p₂ : ℝ) (h : ℕ) (i : Fin 2) :
    hillHuntingtonCount p₁ p₂ h i = (hillHuntingtonPrefix p₁ p₂ h).count i := by
  induction h with
  | zero => simp [hillHuntingtonPrefix_def]
  | succ h ih =>
    simp only [hillHuntingtonPrefix_succ, List.count_append, List.count_singleton,
      hillHuntingtonCount_succ_apply, ih, beq_iff_eq]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

private def hillHuntingtonNatWinner (p₁ p₂ : ℕ) (a : Fin 2 → ℕ) : Fin 2 :=
  if a 0 = 0 then
    if a 1 = 0 then (if p₁ < p₂ then 1 else 0) else 0
  else if a 1 = 0 then 1
  else if p₂ ^ 2 * (a 0 * (a 0 + 1)) ≤ p₁ ^ 2 * (a 1 * (a 1 + 1)) then 0 else 1

private def hillHuntingtonNatState (p₁ p₂ : ℕ) : ℕ → (Fin 2 → ℕ)
  | 0 => fun _ ↦ 0
  | t + 1 =>
    let w := hillHuntingtonNatWinner p₁ p₂ (hillHuntingtonNatState p₁ p₂ t)
    fun i ↦ if i = w then hillHuntingtonNatState p₁ p₂ t i + 1
      else hillHuntingtonNatState p₁ p₂ t i

private def hillHuntingtonNatSeq (p₁ p₂ : ℕ) (t : ℕ) : Fin 2 :=
  hillHuntingtonNatWinner p₁ p₂ (hillHuntingtonNatState p₁ p₂ t)

private lemma hillHuntingtonNatState_succ (p₁ p₂ t : ℕ) (i : Fin 2) :
    hillHuntingtonNatState p₁ p₂ (t + 1) i =
      if i = hillHuntingtonNatSeq p₁ p₂ t then hillHuntingtonNatState p₁ p₂ t i + 1
      else hillHuntingtonNatState p₁ p₂ t i := rfl

private lemma hillHuntingtonWinner_nat_eq (p₁ p₂ : ℕ) (a : Fin 2 → ℕ) :
    hillHuntingtonWinner (p₁ : ℝ) (p₂ : ℝ) a = hillHuntingtonNatWinner p₁ p₂ a := by
  rw [hillHuntingtonWinner_def]
  unfold hillHuntingtonNatWinner
  by_cases ha0 : a 0 = 0
  · simp [ha0]
  · by_cases ha1 : a 1 = 0
    · simp [ha0, ha1]
    · simp only [ha0, ha1, ↓reduceIte]
      have ha0_pos : 0 < a 0 := Nat.pos_of_ne_zero ha0
      have ha1_pos : 0 < a 1 := Nat.pos_of_ne_zero ha1
      set X : ℝ := (a 0 : ℝ) * ((a 0 : ℝ) + 1)
      set Y : ℝ := (a 1 : ℝ) * ((a 1 : ℝ) + 1)
      have hX : 0 < X := by dsimp [X]; positivity
      have hY : 0 < Y := by dsimp [Y]; positivity
      have hsX : 0 < Real.sqrt X := by
        simpa [Real.sqrt_zero] using Real.sqrt_lt_sqrt le_rfl hX
      have hsY : 0 < Real.sqrt Y := by
        simpa [Real.sqrt_zero] using Real.sqrt_lt_sqrt le_rfl hY
      have hiff : (p₂ : ℝ) / Real.sqrt Y ≤ (p₁ : ℝ) / Real.sqrt X ↔
          p₂ ^ 2 * (a 0 * (a 0 + 1)) ≤ p₁ ^ 2 * (a 1 * (a 1 + 1)) := by
        rw [div_le_div_iff₀ hsY hsX]
        have hsq : (p₂ : ℝ) * Real.sqrt X ≤ (p₁ : ℝ) * Real.sqrt Y ↔
            ((p₂ : ℝ) * Real.sqrt X) ^ 2 ≤ ((p₁ : ℝ) * Real.sqrt Y) ^ 2 :=
          ⟨fun h ↦ by nlinarith [(by positivity : 0 ≤ (p₂ : ℝ) * Real.sqrt X),
            (by positivity : 0 ≤ (p₁ : ℝ) * Real.sqrt Y)],
           fun h ↦ by nlinarith [(by positivity : 0 ≤ (p₂ : ℝ) * Real.sqrt X),
            (by positivity : 0 ≤ (p₁ : ℝ) * Real.sqrt Y)]⟩
        rw [hsq, mul_pow, mul_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hY.le]
        dsimp [X, Y]
        exact_mod_cast Iff.rfl
      by_cases hcmp : p₂ ^ 2 * (a 0 * (a 0 + 1)) ≤ p₁ ^ 2 * (a 1 * (a 1 + 1))
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hcmp) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hcmp h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hcmp),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcmp)]

private lemma hillHuntingtonState_nat_eq (p₁ p₂ : ℕ) (t : ℕ) :
    hillHuntingtonState (p₁ : ℝ) (p₂ : ℝ) t = hillHuntingtonNatState p₁ p₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext i
    rw [hillHuntingtonState, hillHuntingtonNatState_succ, Function.update_apply, ih,
      hillHuntingtonWinner_nat_eq]
    change (if i = hillHuntingtonNatSeq p₁ p₂ t then
        hillHuntingtonNatState p₁ p₂ t (hillHuntingtonNatSeq p₁ p₂ t) + 1
      else hillHuntingtonNatState p₁ p₂ t i) = _
    split_ifs with hi
    · subst hi; rfl
    · rfl

private lemma hillHuntingtonSeq_nat_eq (p₁ p₂ : ℕ) :
    hillHuntingtonSeq (p₁ : ℝ) (p₂ : ℝ) = hillHuntingtonNatSeq p₁ p₂ := by
  funext t
  unfold hillHuntingtonSeq
  rw [hillHuntingtonState_nat_eq, hillHuntingtonWinner_nat_eq]
  rfl

/-- Exact 27-seat and 54-seat Hill-Huntington apportionment prefixes for `p = (23, 4)`:
`S_H(27, p) = 1, 2, 1^7, 2, 1^6, 2, 1^6, 2, 1^3` and
`S_H(54, p) = S_H(27, p) ++ (1^3, 2, 1^5, 2, 1^6, 2, 1^6, 2, 1^3)`, agreeing through the
first `28` terms with `S_H(27, p) ++ S_H(27, p)`. -/
theorem hillHuntington_twentyThree_four_prefixes :
    let w₂₇ : List (Fin 2) :=
      [0, 1] ++ List.replicate 7 0 ++ [1] ++ List.replicate 6 0 ++ [1] ++
        List.replicate 6 0 ++ [1] ++ List.replicate 3 0
    let w₅₄_tail : List (Fin 2) :=
      List.replicate 3 0 ++ [1] ++ List.replicate 5 0 ++ [1] ++ List.replicate 6 0 ++ [1] ++
        List.replicate 6 0 ++ [1] ++ List.replicate 3 0
    hillHuntingtonPrefix 23 4 27 = w₂₇ ∧
      hillHuntingtonPrefix 23 4 54 = w₂₇ ++ w₅₄_tail ∧
      (hillHuntingtonPrefix 23 4 54).take 28 = (w₂₇ ++ w₂₇).take 28 := by
  intro w₂₇ w₅₄_tail
  have hcast : hillHuntingtonSeq 23 4 = hillHuntingtonNatSeq 23 4 := by
    simpa using hillHuntingtonSeq_nat_eq 23 4
  have h27 : hillHuntingtonPrefix 23 4 27 = w₂₇ := by
    dsimp only [w₂₇]
    rw [hillHuntingtonPrefix_def, hcast]
    decide
  have h54 : hillHuntingtonPrefix 23 4 54 = w₂₇ ++ w₅₄_tail := by
    dsimp only [w₂₇, w₅₄_tail]
    rw [hillHuntingtonPrefix_def, hcast]
    decide
  refine ⟨h27, h54, ?_⟩
  rw [h54]
  dsimp only [w₂₇, w₅₄_tail]
  decide

/-- For `p = (23, 4)` under Hill-Huntington's method, seat index `1` (the 2nd seat) is `1`,
seat counts at `h = 27` and `h = 54` are `(23, 4)` and `(46, 8)` (satisfying weak
proportionality `IsDivisorApportionment`), yet seat index `28` (`= 27 + 1`, the 29th seat) is
`0`, so `S_H(54, p)` does not equal `S_H(27, p)` repeated twice and period `27` fails. -/
theorem hillHuntington_twentyThree_four_not_periodic_twentySeven :
    hillHuntingtonSeq 23 4 1 = 1 ∧
      hillHuntingtonCount 23 4 27 = twoPartyNatVotes 23 4 ∧
      hillHuntingtonCount 23 4 54 = twoPartyNatVotes 46 8 ∧
      IsDivisorApportionment hillHuntingtonRounding 27 (twoPartyVotes 23 4)
        (hillHuntingtonCount 23 4 27) ∧
      hillHuntingtonSeq 23 4 28 = 0 ∧
      hillHuntingtonPrefix 23 4 54 ≠
        hillHuntingtonPrefix 23 4 27 ++ hillHuntingtonPrefix 23 4 27 ∧
      ¬ Function.Periodic (hillHuntingtonSeq 23 4) 27 := by
  have hcast : hillHuntingtonSeq 23 4 = hillHuntingtonNatSeq 23 4 := by
    simpa using hillHuntingtonSeq_nat_eq 23 4
  obtain ⟨h27, h54, _⟩ := hillHuntington_twentyThree_four_prefixes
  have hs1 : hillHuntingtonSeq 23 4 1 = 1 := by rw [hcast]; decide
  have hs28 : hillHuntingtonSeq 23 4 28 = 0 := by rw [hcast]; decide
  have hc27 : hillHuntingtonCount 23 4 27 = twoPartyNatVotes 23 4 := by
    ext i
    rw [hillHuntingtonCount_eq_count, h27, twoPartyNatVotes_def]
    fin_cases i <;> decide
  have hc54 : hillHuntingtonCount 23 4 54 = twoPartyNatVotes 46 8 := by
    ext i
    rw [hillHuntingtonCount_eq_count, h54, twoPartyNatVotes_def]
    fin_cases i <;> decide
  have hdiv : IsDivisorApportionment hillHuntingtonRounding 27 (twoPartyVotes 23 4)
      (hillHuntingtonCount 23 4 27) := by
    rw [hc27, isDivisorApportionment_def]
    refine ⟨by rw [Fin.sum_univ_two]; simp, 1, zero_lt_one, fun i ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, twoPartyNatVotes_zero, OfNat.ofNat_ne_zero,
        IsEmpty.forall_iff, true_and, twoPartyVotes_zero, div_one, hillHuntingtonRounding_apply,
        Nat.cast_ofNat]
      intro _
      exact ⟨(Real.sqrt_le_left (by norm_num)).mpr (by norm_num),
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)⟩
    · simp only [Fin.mk_one, Fin.isValue, twoPartyNatVotes_one, OfNat.ofNat_ne_zero,
        IsEmpty.forall_iff, true_and, twoPartyVotes_one, div_one, hillHuntingtonRounding_apply,
        Nat.cast_ofNat]
      intro _
      exact ⟨(Real.sqrt_le_left (by norm_num)).mpr (by norm_num),
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  have hneq_pfx : hillHuntingtonPrefix 23 4 54 ≠
      hillHuntingtonPrefix 23 4 27 ++ hillHuntingtonPrefix 23 4 27 := by
    rw [h54, h27]
    decide
  have hnot_per : ¬ Function.Periodic (hillHuntingtonSeq 23 4) 27 := by
    intro hper
    have heq := hper 1
    rw [hs28, hs1] at heq
    exact Fin.zero_ne_one heq
  exact ⟨hs1, hc27, hc54, hdiv, hs28, hneq_pfx, hnot_per⟩

private lemma hillHuntingtonNatState_mono (p₁ p₂ : ℕ) (i : Fin 2) :
    Monotone (fun t ↦ hillHuntingtonNatState p₁ p₂ t i) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [hillHuntingtonNatState_succ]
  split_ifs <;> omega

private lemma hillHuntingtonNatState_step_zero {p₁ p₂ t : ℕ}
    (h : hillHuntingtonNatSeq p₁ p₂ t = 0) :
    hillHuntingtonNatState p₁ p₂ (t + 1) 0 = hillHuntingtonNatState p₁ p₂ t 0 + 1 ∧
      hillHuntingtonNatState p₁ p₂ (t + 1) 1 = hillHuntingtonNatState p₁ p₂ t 1 := by
  rw [hillHuntingtonNatState_succ, hillHuntingtonNatState_succ, h]
  simp

private lemma hillHuntingtonNatState_step_one {p₁ p₂ t : ℕ}
    (h : hillHuntingtonNatSeq p₁ p₂ t = 1) :
    hillHuntingtonNatState p₁ p₂ (t + 1) 0 = hillHuntingtonNatState p₁ p₂ t 0 ∧
      hillHuntingtonNatState p₁ p₂ (t + 1) 1 = hillHuntingtonNatState p₁ p₂ t 1 + 1 := by
  rw [hillHuntingtonNatState_succ, hillHuntingtonNatState_succ, h]
  simp

private lemma hillHuntingtonNatState_steps_zero {p₁ p₂ t m : ℕ}
    (h : ∀ r < m, hillHuntingtonNatSeq p₁ p₂ (t + r) = 0) :
    hillHuntingtonNatState p₁ p₂ (t + m) 0 = hillHuntingtonNatState p₁ p₂ t 0 + m ∧
      hillHuntingtonNatState p₁ p₂ (t + m) 1 = hillHuntingtonNatState p₁ p₂ t 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih0, ih1⟩ := ih fun r hr ↦ h r (Nat.lt_succ_of_lt hr)
    obtain ⟨s0, s1⟩ := hillHuntingtonNatState_step_zero (h m (Nat.lt_succ_self m))
    rw [← Nat.add_assoc]
    exact ⟨by omega, by omega⟩

private lemma hillHuntington_quad_contradiction {X Y : ℕ} (hY : 1 ≤ Y)
    (h1 : 529 * (Y * (Y + 1)) < 16 * (X * (X + 1)))
    (h2 : 16 * ((X + 6) * (X + 7)) ≤ 529 * ((Y + 1) * (Y + 2))) : False := by
  zify at hY h1 h2
  have hdiffX : (16 : ℤ) * (((X : ℤ) + 6) * ((X : ℤ) + 7)) -
      16 * ((X : ℤ) * ((X : ℤ) + 1)) = 192 * (X : ℤ) + 672 := by ring
  have hdiffY : (529 : ℤ) * (((Y : ℤ) + 1) * ((Y : ℤ) + 2)) -
      529 * ((Y : ℤ) * ((Y : ℤ) + 1)) = 1058 * (Y : ℤ) + 1058 := by ring
  have hlin2 : 192 * (X : ℤ) + 672 < 1058 * (Y : ℤ) + 1058 := by linarith
  have hlin : 96 * (X : ℤ) ≤ 529 * (Y : ℤ) + 192 := by omega
  have h0 : 0 ≤ 96 * (X : ℤ) := by positivity
  have hsq1 : (96 * (X : ℤ)) * (96 * (X : ℤ) + 96) ≤
      (529 * (Y : ℤ) + 192) * (529 * (Y : ℤ) + 288) := by nlinarith
  have hsq2 : 576 * (529 * ((Y : ℤ) * ((Y : ℤ) + 1))) <
      (96 * (X : ℤ)) * (96 * (X : ℤ) + 96) := by nlinarith
  nlinarith

/-- Stronger non-periodicity on `(23, 4)`: `hillHuntingtonSeq 23 4` has no positive period
`Q > 0` whatsoever, because the initial block of seven consecutive party-`0` seats after step `1`
can never recur once both parties hold at least one seat. -/
theorem hillHuntington_twentyThree_four_not_periodic (Q : ℕ) (hQ : 0 < Q) :
    ¬ Function.Periodic (hillHuntingtonSeq 23 4) Q := by
  intro hper
  have hcast : hillHuntingtonSeq 23 4 = hillHuntingtonNatSeq 23 4 := by
    simpa using hillHuntingtonSeq_nat_eq 23 4
  rw [hcast] at hper
  set u := 1 + Q
  have hu2 : 2 ≤ u := by omega
  have hst2_0 : hillHuntingtonNatState 23 4 2 0 = 1 := by decide
  have hst2_1 : hillHuntingtonNatState 23 4 2 1 = 1 := by decide
  have hX1 : 1 ≤ hillHuntingtonNatState 23 4 u 0 :=
    le_of_eq_of_le hst2_0.symm (hillHuntingtonNatState_mono 23 4 0 hu2)
  have hY1 : 1 ≤ hillHuntingtonNatState 23 4 u 1 :=
    le_of_eq_of_le hst2_1.symm (hillHuntingtonNatState_mono 23 4 1 hu2)
  have hi1 : hillHuntingtonNatSeq 23 4 1 = 1 := by decide
  have hi_zero : ∀ r < 7, hillHuntingtonNatSeq 23 4 (2 + r) = 0 := by decide
  have hsu : hillHuntingtonNatSeq 23 4 u = 1 := (hper 1).trans hi1
  have hs_zero : ∀ r < 7, hillHuntingtonNatSeq 23 4 ((u + 1) + r) = 0 := fun r hr ↦ by
    rw [(by omega : (u + 1) + r = (2 + r) + Q)]
    exact (hper (2 + r)).trans (hi_zero r hr)
  obtain ⟨ha1, hb1⟩ := hillHuntingtonNatState_step_one hsu
  obtain ⟨hz0, hz1⟩ := hillHuntingtonNatState_steps_zero (m := 6)
    (fun r hr ↦ hs_zero r (by omega))
  have hs8 : hillHuntingtonNatSeq 23 4 ((u + 1) + 6) = 0 := hs_zero 6 (by decide)
  have hineq1 : 529 * (hillHuntingtonNatState 23 4 u 1 * (hillHuntingtonNatState 23 4 u 1 + 1)) <
      16 * (hillHuntingtonNatState 23 4 u 0 * (hillHuntingtonNatState 23 4 u 0 + 1)) := by
    have hw := hsu
    unfold hillHuntingtonNatSeq hillHuntingtonNatWinner at hw
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hw
    by_contra hle
    have hle' : 4 ^ 2 * (hillHuntingtonNatState 23 4 u 0 *
        (hillHuntingtonNatState 23 4 u 0 + 1)) ≤
      23 ^ 2 * (hillHuntingtonNatState 23 4 u 1 *
        (hillHuntingtonNatState 23 4 u 1 + 1)) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle' h)] at hw
    exact Fin.zero_ne_one hw
  have hX7 : hillHuntingtonNatState 23 4 ((u + 1) + 6) 0 =
      hillHuntingtonNatState 23 4 u 0 + 6 := by rw [hz0, ha1]
  have hY7 : hillHuntingtonNatState 23 4 ((u + 1) + 6) 1 =
      hillHuntingtonNatState 23 4 u 1 + 1 := by rw [hz1, hb1]
  have hineq2 : 16 * ((hillHuntingtonNatState 23 4 u 0 + 6) *
      (hillHuntingtonNatState 23 4 u 0 + 7)) ≤
    529 * ((hillHuntingtonNatState 23 4 u 1 + 1) *
      (hillHuntingtonNatState 23 4 u 1 + 2)) := by
    have hw := hs8
    unfold hillHuntingtonNatSeq hillHuntingtonNatWinner at hw
    rw [hX7, hY7, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hw
    by_contra hgt
    have hnot : ¬ (4 ^ 2 * ((hillHuntingtonNatState 23 4 u 0 + 6) *
        (hillHuntingtonNatState 23 4 u 0 + 6 + 1)) ≤
      23 ^ 2 * ((hillHuntingtonNatState 23 4 u 1 + 1) *
        (hillHuntingtonNatState 23 4 u 1 + 1 + 1))) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hw
    exact Fin.zero_ne_one hw.symm
  exact hillHuntington_quad_contradiction hY1 hineq1 hineq2

/-! ### Worked Example on Votes `(16, 7)` (`first-sequential-example`) -/

/-- For two-party votes `(16, 7)`, every stationary divisor method `c ∈ [0, 1]` is periodic of
period `23` and there are exactly `10` distinct apportionment sequences across `c ∈ [0, 1]`. -/
theorem example_sixteen_seven_count_and_period :
    (∀ c ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (seqApport (twoPartyVotes 16 7) c) 23) ∧
      Set.ncard ((fun c : ℝ ↦ seqApport (twoPartyVotes 16 7) c) '' Set.Icc 0 1) = 10 := by
  refine ⟨fun c ⟨hc0, hc1⟩ ↦ ?_, ?_⟩
  · simpa using seqApport_twoParty_periodic (p₁ := 16) (p₂ := 7) (by decide) (by decide) hc0 hc1
  · simpa using ncard_twoParty_seqApport (p₁ := 16) (p₂ := 7) (by decide) (by decide) (by decide)

/-- Explicit block-exponent representations and trailing party-`0` counts for `p = (16, 7)` at
Adams (`c = 0`), Sainte-Lague/Webster (`c = 1 / 2`), and D'Hondt (`c = 1`). -/
theorem example_sixteen_seven_key_cutPoints :
    let k₀ : Fin 7 → ℕ := ![1, 2, 2, 2, 3, 2, 2]
    let k_half : Fin 7 → ℕ := ![1, 2, 3, 2, 2, 3, 2]
    let k₁ : Fin 7 → ℕ := ![2, 2, 2, 3, 2, 2, 3]
    (seqApport (twoPartyVotes 16 7) 0 = twoPartySeq 16 7 k₀ ∧ 16 - ∑ i, k₀ i = 2) ∧
      (seqApport (twoPartyVotes 16 7) (1 / 2) = twoPartySeq 16 7 k_half ∧
        16 - ∑ i, k_half i = 1) ∧
      (seqApport (twoPartyVotes 16 7) 1 = twoPartySeq 16 7 k₁ ∧ 16 - ∑ i, k₁ i = 0) := by
  intro k₀ k_half k₁
  have hk₀_eq : twoPartyEllBlock 16 7 0 = k₀ := by
    ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide
  have hk_half_eq : twoPartyEllBlock 16 7 4 = k_half := by
    ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide
  have hk₁_eq : twoPartyEllBlock 16 7 9 = k₁ := by
    ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide
  have hs₀ := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 16) (p₂ := 7) (ℓ := 0) (c := 0)
    (by decide) (by decide) (by decide) (by rw [Set.mem_Ico]; norm_num)
  have hs_half := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 16) (p₂ := 7) (ℓ := 4)
    (c := 1 / 2) (by decide) (by decide) (by decide) (by rw [Set.mem_Ico]; norm_num)
  have hs₁ := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 16) (p₂ := 7) (ℓ := 9) (c := 1)
    (by decide) (by decide) (by decide) (by rw [Set.mem_Ico]; norm_num)
  norm_num at hs₀ hs_half hs₁
  refine ⟨⟨hk₀_eq ▸ hs₀, by decide⟩, ⟨hk_half_eq ▸ hs_half, by decide⟩,
    ⟨hk₁_eq ▸ hs₁, by decide⟩⟩

/-- Complete classification of the nine half-open cut-point intervals `[ℓ / 9, (ℓ + 1) / 9)`
(`0 ≤ ℓ < 9`) for `p = (16, 7)`. -/
theorem example_sixteen_seven_table :
    (∀ c ∈ Set.Ico (0 : ℝ) (1 / 9),
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![1, 2, 2, 2, 3, 2, 2]) ∧
    (∀ c ∈ Set.Ico (1 / 9 : ℝ) (2 / 9),
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![1, 2, 2, 3, 2, 2, 2]) ∧
    (∀ c ∈ Set.Ico (2 / 9 : ℝ) (3 / 9),
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![1, 2, 2, 3, 2, 2, 3]) ∧
    (∀ c ∈ Set.Ico (3 / 9 : ℝ) (4 / 9),
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![1, 2, 3, 2, 2, 2, 3]) ∧
    (∀ c ∈ Set.Ico (4 / 9 : ℝ) (5 / 9),
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![1, 2, 3, 2, 2, 3, 2]) ∧
    (∀ c ∈ Set.Ico (5 / 9 : ℝ) (6 / 9),
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![1, 3, 2, 2, 2, 3, 2]) ∧
    (∀ c ∈ Set.Ico (6 / 9 : ℝ) (7 / 9),
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![1, 3, 2, 2, 3, 2, 2]) ∧
    (∀ c ∈ Set.Ico (7 / 9 : ℝ) (8 / 9),
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![2, 2, 2, 2, 3, 2, 2]) ∧
    (∀ c ∈ Set.Ico (8 / 9 : ℝ) 1,
      seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 ![2, 2, 2, 3, 2, 2, 2]) := by
  have row : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ 9) (k : Fin 7 → ℕ),
      twoPartyEllBlock 16 7 ℓ = k →
      ∀ c ∈ Set.Ico ((ℓ : ℝ) / 9) (((ℓ + 1 : ℕ) : ℝ) / 9),
        seqApport (twoPartyVotes 16 7) c = twoPartySeq 16 7 k := by
    intro ℓ hℓ k hk c hc
    have h9 : ((16 : ℝ) - 7) = 9 := by norm_num
    have hc' : c ∈ Set.Ico ((ℓ : ℝ) / ((16 : ℝ) - 7)) (((ℓ + 1 : ℕ) : ℝ) / ((16 : ℝ) - 7)) := by
      rwa [h9]
    have hs := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 16) (p₂ := 7)
      (by decide) (by decide) hℓ hc'
    norm_num at hs
    exact hk ▸ hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact row 0 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)
  · intro c hc
    exact row 1 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)
  · intro c hc
    exact row 2 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)
  · intro c hc
    exact row 3 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)
  · intro c hc
    exact row 4 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)
  · intro c hc
    exact row 5 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)
  · intro c hc
    exact row 6 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)
  · intro c hc
    exact row 7 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)
  · intro c hc
    exact row 8 (by decide) _ (by ext i; fin_cases i <;> rw [twoPartyEllBlock_def] <;> decide)
      c (by norm_num at hc ⊢; exact hc)

/-! ### Parameterized Family `p₂ = 7, p₁ = 7 * a + 2` (`ex:m7`) -/

/-- For `p₁ = 7 * a + 2`, `p₂ = 7`, and `ℓ = 7 * ν + ℓ'` with `ℓ' < 7`, the initial block exponent
is `ν + 1` and the subsequent exponents `k i` (`0 < i.1`) depend only on `a`, `i`, and `ℓ'`
(and are independent of `ν`). -/
theorem example_seven_mul_add_two_nu_indep (a ν : ℕ) {ℓ' : ℕ} (hℓ' : ℓ' < 7) :
    twoPartyEllBlock (7 * a + 2) 7 (7 * ν + ℓ') 0 = ν + 1 ∧
      ∀ i : Fin 7, 0 < i.1 →
        twoPartyEllBlock (7 * a + 2) 7 (7 * ν + ℓ') i =
          a + ((2 * i.1 + ℓ') / 7 - (2 * (i.1 - 1) + ℓ') / 7) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [twoPartyEllBlock_def]
    simp only [Fin.val_zero, ↓reduceIte]
    omega
  · rw [twoPartyEllBlock_def, ite_eq_right_iff.mpr (by omega)]
    have h1 : ((7 * a + 2) * i.1 + (7 * ν + ℓ')) / 7 = a * i.1 + ν + (2 * i.1 + ℓ') / 7 := by
      have heq : (7 * a + 2) * i.1 + (7 * ν + ℓ') = (2 * i.1 + ℓ') + 7 * (a * i.1 + ν) := by ring
      rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 7)]
      omega
    have h2 : ((7 * a + 2) * (i.1 - 1) + (7 * ν + ℓ')) / 7 =
        a * (i.1 - 1) + ν + (2 * (i.1 - 1) + ℓ') / 7 := by
      have heq : (7 * a + 2) * (i.1 - 1) + (7 * ν + ℓ') =
          (2 * (i.1 - 1) + ℓ') + 7 * (a * (i.1 - 1) + ν) := by ring
      rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 7)]
      omega
    have hmono : (2 * (i.1 - 1) + ℓ') / 7 ≤ (2 * i.1 + ℓ') / 7 :=
      Nat.div_le_div_right (by omega)
    have hai : a * i.1 = a * (i.1 - 1) + a := by
      conv_lhs => rw [(by omega : i.1 = (i.1 - 1) + 1), Nat.mul_succ]
    rw [h1, h2, hai]
    omega

/-- Explicit jump indices and stationary realization for `p₂ = 7` and `p₁ = 7 * a + 2` (`2 ≤ a`):
* for `ℓ = 7 * ν + 0 < p₁ - 7`, the unique jump `0 < i.1` with `k i = a + 1` is `i = 4`
  (1-indexed `5`), giving `![ν + 1, a, a, a, a + 1, a, a]`;
* for `ℓ = 7 * ν + 1 < p₁ - 7`, the unique jump `0 < i.1` with `k i = a + 1` is `i = 3`
  (1-indexed `4`), giving `![ν + 1, a, a, a + 1, a, a, a]`;
* for `ℓ = 7 * ν + 2 < p₁ - 7`, the jump indices `0 < i.1` with `k i = a + 1` are `i = 3` and
  `i = 6` (1-indexed `4` and `7`), giving `![ν + 1, a, a, a + 1, a, a, a + 1]`. -/
theorem example_seven_mul_add_two_jumps {a : ℕ} (ha : 2 ≤ a) (ν : ℕ) :
    let p₁ := 7 * a + 2
    (7 * ν < p₁ - 7 →
      twoPartyEllBlock p₁ 7 (7 * ν) = ![ν + 1, a, a, a, a + 1, a, a] ∧
      {i : Fin 7 | 0 < i.1 ∧ twoPartyEllBlock p₁ 7 (7 * ν) i = a + 1} = {4} ∧
      ∀ c ∈ Set.Ico (((7 * ν : ℕ) : ℝ) / ((p₁ : ℝ) - 7))
          (((7 * ν + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - 7)),
        seqApport (twoPartyVotes (p₁ : ℝ) 7) c =
          twoPartySeq p₁ 7 ![ν + 1, a, a, a, a + 1, a, a]) ∧
    (7 * ν + 1 < p₁ - 7 →
      twoPartyEllBlock p₁ 7 (7 * ν + 1) = ![ν + 1, a, a, a + 1, a, a, a] ∧
      {i : Fin 7 | 0 < i.1 ∧ twoPartyEllBlock p₁ 7 (7 * ν + 1) i = a + 1} = {3} ∧
      ∀ c ∈ Set.Ico (((7 * ν + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - 7))
          (((7 * ν + 2 : ℕ) : ℝ) / ((p₁ : ℝ) - 7)),
        seqApport (twoPartyVotes (p₁ : ℝ) 7) c =
          twoPartySeq p₁ 7 ![ν + 1, a, a, a + 1, a, a, a]) ∧
    (7 * ν + 2 < p₁ - 7 →
      twoPartyEllBlock p₁ 7 (7 * ν + 2) = ![ν + 1, a, a, a + 1, a, a, a + 1] ∧
      {i : Fin 7 | 0 < i.1 ∧ twoPartyEllBlock p₁ 7 (7 * ν + 2) i = a + 1} = {3, 6} ∧
      ∀ c ∈ Set.Ico (((7 * ν + 2 : ℕ) : ℝ) / ((p₁ : ℝ) - 7))
          (((7 * ν + 3 : ℕ) : ℝ) / ((p₁ : ℝ) - 7)),
        seqApport (twoPartyVotes (p₁ : ℝ) 7) c =
          twoPartySeq p₁ 7 ![ν + 1, a, a, a + 1, a, a, a + 1]) := by
  intro p₁
  have hp : 7 < p₁ := by dsimp [p₁]; omega
  obtain ⟨h0_0, h0_i⟩ := example_seven_mul_add_two_nu_indep a ν (ℓ' := 0) (by decide)
  obtain ⟨h1_0, h1_i⟩ := example_seven_mul_add_two_nu_indep a ν (ℓ' := 1) (by decide)
  obtain ⟨h2_0, h2_i⟩ := example_seven_mul_add_two_nu_indep a ν (ℓ' := 2) (by decide)
  have hk0 : twoPartyEllBlock p₁ 7 (7 * ν) = ![ν + 1, a, a, a, a + 1, a, a] := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simpa [p₁] using h0_0
    · have hi_pos : 0 < i.1 := Fin.pos_iff_ne_zero.mpr hi0
      have hi := h0_i i hi_pos
      dsimp [p₁] at hi ⊢
      rw [hi]
      fin_cases i <;> [exact absurd rfl hi0; simp; simp; simp; simp; simp; simp]
  have hk1 : twoPartyEllBlock p₁ 7 (7 * ν + 1) = ![ν + 1, a, a, a + 1, a, a, a] := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simpa [p₁] using h1_0
    · have hi_pos : 0 < i.1 := Fin.pos_iff_ne_zero.mpr hi0
      have hi := h1_i i hi_pos
      dsimp [p₁] at hi ⊢
      rw [hi]
      fin_cases i <;> [exact absurd rfl hi0; simp; simp; simp; simp; simp; simp]
  have hk2 : twoPartyEllBlock p₁ 7 (7 * ν + 2) = ![ν + 1, a, a, a + 1, a, a, a + 1] := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simpa [p₁] using h2_0
    · have hi_pos : 0 < i.1 := Fin.pos_iff_ne_zero.mpr hi0
      have hi := h2_i i hi_pos
      dsimp [p₁] at hi ⊢
      rw [hi]
      fin_cases i <;> [exact absurd rfl hi0; simp; simp; simp; simp; simp; simp]
  refine ⟨fun hℓ ↦ ⟨hk0, ?_, fun c hc ↦ ?_⟩,
    fun hℓ ↦ ⟨hk1, ?_, fun c hc ↦ ?_⟩,
    fun hℓ ↦ ⟨hk2, ?_, fun c hc ↦ ?_⟩⟩
  · ext i; rw [hk0]; fin_cases i <;> simp
  · rw [← hk0]
    exact seqApport_twoParty_eq_twoPartyEllBlock (by decide) hp hℓ.le hc
  · ext i; rw [hk1]; fin_cases i <;> simp
  · rw [← hk1]
    exact seqApport_twoParty_eq_twoPartyEllBlock (by decide) hp hℓ.le hc
  · ext i; rw [hk2]; fin_cases i <;> simp
  · rw [← hk2]
    exact seqApport_twoParty_eq_twoPartyEllBlock (by decide) hp hℓ.le hc

/-! ### Three-Party Lifting Example on `![16, 11, 7]` (`example-lift`) -/

/-- For `p = ![16, 11, 7]` and any cut point `c ∈ [0, 1 / 9)` (in particular `c = 0`), the
pairwise periodic lists have lengths `27, 23, 18` and the lifting algorithm produces the exact
34-seat period `[0, 1, 2, 0, 1, 0, 2, 1, 0, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2,
1, 0, 0, 1, 2, 0, 1, 0]`. -/
theorem example_lift_sixteen_eleven_seven :
    let p : Fin 3 → ℕ := ![16, 11, 7]
    let w : List (Fin 3) :=
      [0, 1, 2, 0, 1, 0, 2, 1, 0, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0,
        1, 2, 0, 1, 0]
    (liftAlgorithm p 0).length = 34 ∧
      liftAlgorithm p 0 = w ∧
      (pairPeriodLists p 0 0 1).length = 27 ∧
      (pairPeriodLists p 0 0 2).length = 23 ∧
      (pairPeriodLists p 0 1 2).length = 18 ∧
      (∀ c ∈ Set.Ico (0 : ℝ) (1 / 9),
        liftAlgorithm p c = w ∧ seqApportPrefix (fun k ↦ (p k : ℝ)) c 34 = w) := by
  intro p w
  have hp_pos : ∀ k : Fin 3, 0 < p k := fun k ↦ by fin_cases k <;> decide
  have hp_anti : Antitone p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hpR_anti : Antitone (fun k : Fin 3 ↦ (p k : ℝ)) := fun i j hij ↦
    Nat.cast_le.mpr (hp_anti hij)
  have hdiv : (∑ i : Fin 3, p i) / Finset.univ.gcd p = 34 := by decide
  have hp1_31 : seqApportPrefix (fun k : Fin 3 ↦ (p k : ℝ)) 1 31 = w.drop 3 := by
    rw [seqApportPrefix_one_eq_natDhondt]
    dsimp only [p, w]
    decide
  have hp0_34 : seqApportPrefix (fun k : Fin 3 ↦ (p k : ℝ)) 0 34 = w := by
    have hadams := seqApportPrefix_adams_add hpR_anti 31
    change seqApportPrefix (fun k : Fin 3 ↦ (p k : ℝ)) 0 34 =
      List.finRange 3 ++ seqApportPrefix (fun k : Fin 3 ↦ (p k : ℝ)) 1 31 at hadams
    rw [hadams, hp1_31]
    dsimp only [w]
    decide
  have hlift0 : liftAlgorithm p 0 = w := by
    rw [liftAlgorithm_eq_seqApportPrefix hp_pos hp_anti le_rfl zero_le_one, hdiv, hp0_34]
  have hlen0 : (liftAlgorithm p 0).length = 34 := by rw [hlift0]; decide
  have hpair01 : (pairPeriodLists p 0 0 1).length = 27 := by rw [length_pairPeriodLists]; decide
  have hpair02 : (pairPeriodLists p 0 0 2).length = 23 := by rw [length_pairPeriodLists]; decide
  have hpair12 : (pairPeriodLists p 0 1 2).length = 18 := by rw [length_pairPeriodLists]; decide
  obtain ⟨_, _, _, _, hc_const⟩ := threeParty_sixteen_eleven_seven_adams_interval
  refine ⟨hlen0, hlift0, hpair01, hpair02, hpair12, fun c hc ↦ ?_⟩
  have hseq_eq : seqApport (fun k : Fin 3 ↦ (p k : ℝ)) c =
      seqApport (fun k : Fin 3 ↦ (p k : ℝ)) 0 := hc_const c hc
  have hpfx_c : seqApportPrefix (fun k : Fin 3 ↦ (p k : ℝ)) c 34 = w := by
    rw [seqApportPrefix_def, hseq_eq, ← seqApportPrefix_def, hp0_34]
  have hc1 : c ≤ 1 := by linarith [hc.2]
  have hlift_c : liftAlgorithm p c = w := by
    rw [liftAlgorithm_eq_seqApportPrefix hp_pos hp_anti hc.1 hc1, hdiv, hpfx_c]
  exact ⟨hlift_c, hpfx_c⟩

/-! ### Four-Party Executive-Committee Comparison (`![27, 25, 17, 9]`) -/

/-- Relative-bias sandwich theorem: if positive strictly decreasing votes `p` receive the same
seat allocation at house size `h` under Adams (`c = 0`) and D'Hondt (`c = 1`), then every
stationary divisor method `c ∈ [0, 1]` produces that identical allocation at house size `h`. -/
theorem seqApportCount_const_of_adams_eq_dhondt {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ k, 0 < p k) (hp_strict : StrictAnti p) {h : ℕ}
    (heq : seqApportCount p 0 h = seqApportCount p 1 h)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    seqApportCount p c h = seqApportCount p 0 h := by
  rcases eq_or_lt_of_le hc.1 with rfl | hc0_pos
  · rfl
  · rcases eq_or_lt_of_le hc.2 with rfl | hc1_lt
    · exact heq.symm
    · by_contra hne
      set a := seqApportCount p c h
      set b := seqApportCount p 0 h
      have hsum_a : ∑ k : Fin n, a k = h := sum_seqApportCount p c h
      have hsum_b : ∑ k : Fin n, b k = h := sum_seqApportCount p 0 h
      have hex_lt : ∃ u : Fin n, a u < b u := by
        by_contra hge
        push Not at hge
        have heq_fn : b = a := by
          ext k
          by_contra hne_k
          have hlt_k : b k < a k := lt_of_le_of_ne (hge k) hne_k
          have hsum_lt : ∑ m : Fin n, b m < ∑ m : Fin n, a m :=
            Finset.sum_lt_sum (fun m _ ↦ hge m) ⟨k, Finset.mem_univ k, hlt_k⟩
          omega
        exact hne heq_fn.symm
      have hex_gt : ∃ v : Fin n, b v < a v := by
        by_contra hle
        push Not at hle
        have heq_fn : a = b := by
          ext k
          by_contra hne_k
          have hlt_k : a k < b k := lt_of_le_of_ne (hle k) hne_k
          have hsum_lt : ∑ m : Fin n, a m < ∑ m : Fin n, b m :=
            Finset.sum_lt_sum (fun m _ ↦ hle m) ⟨k, Finset.mem_univ k, hlt_k⟩
          omega
        exact hne heq_fn
      obtain ⟨u, hu⟩ := hex_lt
      obtain ⟨v, hv⟩ := hex_gt
      have huv : u ≠ v := fun h ↦ by subst h; omega
      rcases lt_or_gt_of_ne huv with hlt_uv | hgt_uv
      · have hbias0 := favorsLargeParties_stationary (le_rfl : (0 : ℝ) ≤ 0) hc0_pos
        rw [favorsLargeParties_def] at hbias0
        rcases hbias0 h p hp hp_strict.antitone u v (hp_strict hlt_uv) with h1 | h2
        · change b u ≤ a u at h1; omega
        · change a v ≤ b v at h2; omega
      · have hbias1 := favorsLargeParties_stationary hc0_pos.le hc1_lt
        rw [favorsLargeParties_def] at hbias1
        rcases hbias1 h p hp hp_strict.antitone v u (hp_strict hgt_uv) with h1 | h2
        · have h1' : a v ≤ b v := by simpa [b, heq] using h1
          omega
        · have h2' : b u ≤ a u := by simpa [b, heq] using h2
          omega

private lemma list_cons_le_cons_head_tail {n : ℕ} {a x : Fin n} {t₁ t₂ : List (Fin n)}
    (hle : a :: t₁ ≤ x :: t₂) :
    a ≤ x ∧ (x = a → t₁ ≤ t₂) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · cases (List.lt_iff_lex_lt _ _).mp hlt with
    | rel h => exact ⟨h.le, fun hxa ↦ absurd (hxa ▸ h) (lt_irrefl a)⟩
    | cons h => exact ⟨le_rfl, fun _ ↦ le_of_lt ((List.lt_iff_lex_lt _ _).mpr h)⟩
  · injection heq with hax ht
    exact ⟨hax.le, fun _ ↦ ht.le⟩

private lemma list_take_three_of_lex_sandwich {n : ℕ}
    {a b d : Fin n} {t₁ t₂ l : List (Fin n)}
    (hle₁ : a :: b :: d :: t₁ ≤ l) (hle₂ : l ≤ a :: b :: d :: t₂)
    (hlen : l.length = (a :: b :: d :: t₁).length) :
    l.take 3 = [a, b, d] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, tl⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · obtain ⟨hx1, ht1⟩ := list_cons_le_cons_head_tail hle₁
    obtain ⟨hx2, ht2⟩ := list_cons_le_cons_head_tail hle₂
    have hx : x = a := le_antisymm hx2 hx1
    subst hx
    obtain ⟨hy1, hu1⟩ := list_cons_le_cons_head_tail (ht1 rfl)
    obtain ⟨hy2, hu2⟩ := list_cons_le_cons_head_tail (ht2 rfl)
    have hy : y = b := le_antisymm hy2 hy1
    subst hy
    obtain ⟨hz1, _⟩ := list_cons_le_cons_head_tail (hu1 rfl)
    obtain ⟨hz2, _⟩ := list_cons_le_cons_head_tail (hu2 rfl)
    have hz : z = d := le_antisymm hz2 hz1
    subst hz
    rfl

/-- For the four-party vote vector `p = ![27, 25, 17, 9]`, the first `10` seats are
`[0, 1, 2, 0, 1, 0, 3, 2, 1, 0]` (`1, 2, 3, 1, 2, 1, 4, 3, 2, 1`) under D'Hondt (`c = 1`) and
`[0, 1, 2, 3, 0, 1, 2, 0, 1, 0]` (`1, 2, 3, 4, 1, 2, 3, 1, 2, 1`) under Adams (`c = 0`),
and every stationary divisor method `c ∈ [0, 1]` starts `[0, 1, 2]` and allocates `![4, 3, 2, 1]`
after `10` seats. -/
theorem example_northern_ireland_ten_seats :
    let pNat : Fin 4 → ℕ := ![27, 25, 17, 9]
    let p : Fin 4 → ℝ := fun k ↦ (pNat k : ℝ)
    seqApportPrefix p 1 10 = [0, 1, 2, 0, 1, 0, 3, 2, 1, 0] ∧
      seqApportPrefix p 0 10 = [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] ∧
      seqApportCount p 1 10 = ![4, 3, 2, 1] ∧
      seqApportCount p 0 10 = ![4, 3, 2, 1] ∧
      ∀ c ∈ Set.Icc (0 : ℝ) 1,
        (seqApportPrefix p c 10).take 3 = [0, 1, 2] ∧
          seqApportCount p c 10 = ![4, 3, 2, 1] := by
  intro pNat p
  have hp_pos : ∀ k : Fin 4, 0 < p k := fun k ↦ by
    fin_cases k <;> simp [p, pNat]
  have hpNat_strict : StrictAnti pNat := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [pNat]
  have hp_strict : StrictAnti p := fun i j hij ↦
    Nat.cast_lt.mpr (hpNat_strict hij)
  have hp1 : seqApportPrefix p 1 10 = [0, 1, 2, 0, 1, 0, 3, 2, 1, 0] := by
    dsimp only [p]
    rw [seqApportPrefix_one_eq_natDhondt]
    dsimp only [pNat]
    decide
  have hp1_6 : seqApportPrefix p 1 6 = [0, 1, 2, 0, 1, 0] := by
    dsimp only [p]
    rw [seqApportPrefix_one_eq_natDhondt]
    dsimp only [pNat]
    decide
  have hp0 : seqApportPrefix p 0 10 = [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] := by
    have hadams := seqApportPrefix_adams_add hp_strict.antitone 6
    change seqApportPrefix p 0 10 = List.finRange 4 ++ seqApportPrefix p 1 6 at hadams
    rw [hadams, hp1_6]
    decide
  have hc1 : seqApportCount p 1 10 = ![4, 3, 2, 1] := by
    ext i; rw [seqApportCount_eq_count, hp1]; fin_cases i <;> decide
  have hc0 : seqApportCount p 0 10 = ![4, 3, 2, 1] := by
    ext i; rw [seqApportCount_eq_count, hp0]; fin_cases i <;> decide
  refine ⟨hp1, hp0, hc1, hc0, fun c hc ↦ ?_⟩
  have hle1 := seqApportPrefix_antitone_cutPoint hp_pos hp_strict.antitone hc.1 hc.2 10
  have hle2 := seqApportPrefix_antitone_cutPoint hp_pos hp_strict.antitone le_rfl hc.1 10
  rw [hp1] at hle1
  rw [hp0] at hle2
  have htake := list_take_three_of_lex_sandwich hle1 hle2 (by simp)
  have hcnt := seqApportCount_const_of_adams_eq_dhondt hp_pos hp_strict (hc0.trans hc1.symm) hc
  exact ⟨htake, hcnt.trans hc0⟩

/-! ### Remaining Source Discrepancy Counterexamples -/

/-- **Reversed vote-ordering counterexample**:
The vote vector `p = twoPartyVotes 1 3` has positive entries and satisfies `j < i → p j ≤ p i`
(the literal inequality printed in the preliminaries instead of `Antitone p`), yet:
1. Adams (`c = 0`) awards the initial seat to party `1` rather than party `0`;
2. D'Hondt (`c = 1`) awards the first two seats consecutively to party `1`;
3. `seqApportPrefix p 0 2 = [1, 0] < [1, 1] = seqApportPrefix p 1 2`, reversing the lexicographic
   comparison `S_1 ≤ S_0`. -/
theorem erratum_reversed_vote_order :
    let p := twoPartyVotes 1 3
    (∀ k : Fin 2, 0 < p k) ∧
      (∀ i j : Fin 2, j < i → p j ≤ p i) ∧
      (seqApport p 0 0 = 1 ∧ seqApport p 0 0 ≠ 0) ∧
      (seqApport p 1 0 = 1 ∧ seqApport p 1 1 = 1) ∧
      seqApportPrefix p 0 2 = [1, 0] ∧
      seqApportPrefix p 1 2 = [1, 1] ∧
      seqApportPrefix p 0 2 < seqApportPrefix p 1 2 := by
  intro p
  have hp_pos : ∀ k : Fin 2, 0 < p k := twoPartyVotes_pos zero_lt_one (by norm_num)
  have hp_mono : ∀ i j : Fin 2, j < i → p j ≤ p i := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hs0_0 : seqApport p 0 0 = 1 := by
    rw [seqApport_eq_iff le_rfl]
    intro j hj
    have hj0 : j = 0 := by fin_cases j <;> [rfl; exact absurd rfl hj]
    subst hj0
    rw [stationaryBeats_def]
    simp [p]
  have hs0_1 : seqApport p 0 1 = 0 := by
    rw [seqApport_eq_iff le_rfl]
    intro j hj
    have hj1 : j = 1 := by fin_cases j <;> [exact absurd rfl hj; rfl]
    subst hj1
    apply stationaryBeats_of_zero_pos
    · rw [seqApportCount_succ_apply, hs0_0]; norm_num
    · rw [seqApportCount_succ_apply, hs0_0]; norm_num
  have hp0_2 : seqApportPrefix p 0 2 = [1, 0] := by
    rw [seqApportPrefix_succ, seqApportPrefix_succ, seqApportPrefix_zero, hs0_0, hs0_1]
    rfl
  have hp_cast : p = fun k : Fin 2 ↦ (twoPartyNatVotes 1 3 k : ℝ) := by
    ext k; fin_cases k <;> simp [p]
  have hs1_0 : seqApport p 1 0 = 1 := by
    rw [hp_cast, seqApport_one_eq_natDhondtSeq]
    simp_rw [natDhondtSeq, natDhondtState, natDhondtWinner, natDhondtBeats, twoPartyNatVotes_def]
    decide
  have hs1_1 : seqApport p 1 1 = 1 := by
    rw [hp_cast, seqApport_one_eq_natDhondtSeq]
    simp_rw [natDhondtSeq, natDhondtState, natDhondtWinner, natDhondtBeats, twoPartyNatVotes_def]
    decide
  have hp1_2 : seqApportPrefix p 1 2 = [1, 1] := by
    rw [seqApportPrefix_succ, seqApportPrefix_succ, seqApportPrefix_zero, hs1_0, hs1_1]
    rfl
  refine ⟨hp_pos, hp_mono, ⟨hs0_0, by rw [hs0_0]; decide⟩, ⟨hs1_0, hs1_1⟩, hp0_2, hp1_2, ?_⟩
  rw [hp0_2, hp1_2]
  decide

/-- **Zero-seat divisor-bound counterexample**:
For `p = twoPartyVotes 32 14`, `c = 1 / 2`, and `h = 1`, the allocation is
`a = seqApportCount p (1 / 2) 1 = twoPartyNatVotes 1 0`, which satisfies
`IsDivisorApportionment (stationaryRounding (1 / 2)) 1 p a`, yet
`p 1 / ((a 1 : ℝ) - 1 + 1 / 2) = -28 < 64 / 3 = p 0 / ((a 0 : ℝ) + 1 / 2)`, refuting the
unguarded bound `max_i p_i / (a_i + c) ≤ d ≤ min_i p_i / (a_i - 1 + c)` when `a_i = 0` is
included. -/
theorem erratum_divisor_bound_zero_seat :
    let p := twoPartyVotes 32 14
    let a := seqApportCount p (1 / 2) 1
    a = twoPartyNatVotes 1 0 ∧
      IsDivisorApportionment (stationaryRounding (1 / 2)) 1 p a ∧
      p 1 / ((a 1 : ℝ) - 1 + 1 / 2) = -28 ∧
      p 0 / ((a 0 : ℝ) + 1 / 2) = 64 / 3 ∧
      p 1 / ((a 1 : ℝ) - 1 + 1 / 2) < p 0 / ((a 0 : ℝ) + 1 / 2) ∧
      ¬ ∃ d : ℝ, ∀ i j : Fin 2,
        p i / ((a i : ℝ) + 1 / 2) ≤ d ∧ d ≤ p j / ((a j : ℝ) - 1 + 1 / 2) := by
  intro p a
  have hp_pos : ∀ k : Fin 2, 0 < p k := twoPartyVotes_pos (by norm_num) (by norm_num)
  have hp_anti : Antitone p := twoPartyVotes_antitone (by norm_num)
  have hs0 : seqApport p (1 / 2) 0 = 0 := seqApport_zero hp_anti (by norm_num)
  have ha_eq : a = twoPartyNatVotes 1 0 := by
    ext i
    dsimp [a]
    rw [seqApportCount_succ_apply, hs0, seqApportCount_zero]
    fin_cases i <;> simp
  have hdiv : IsDivisorApportionment (stationaryRounding (1 / 2)) 1 p a :=
    seqApportCount_isDivisorApportionment hp_pos hp_anti (by norm_num) 1 (Or.inl (by norm_num))
  have hr1 : p 1 / ((a 1 : ℝ) - 1 + 1 / 2) = -28 := by
    rw [ha_eq]; simp [p]; norm_num
  have hr0 : p 0 / ((a 0 : ℝ) + 1 / 2) = 64 / 3 := by
    rw [ha_eq]; simp [p]; norm_num
  refine ⟨ha_eq, hdiv, hr1, hr0, by rw [hr1, hr0]; norm_num, ?_⟩
  rintro ⟨d, hd⟩
  obtain ⟨hlo, hhi⟩ := hd 0 1
  rw [hr0] at hlo
  rw [hr1] at hhi
  linarith

/-- **Trailing-exponent sign counterexample**:
For `p₁ = 16, p₂ = 7, a = 2, b = 2, c = 0`, and `k = twoPartyEllBlock 16 7 0`,
`seqApport (twoPartyVotes 16 7) 0 = twoPartySeq 16 7 k` and the actual trailing party-`0` count
is `16 - ∑ i, k i = 2` (matching `a + b - 1 - ⌊(b / p₂)(p₂ - 1) + C_0⌋ = 2`), whereas the
printed expression with `+` gives `a + b - 1 + ⌊(b / p₂)(p₂ - 1) + C_0⌋ = 4 ≠ 2`. -/
theorem erratum_amax_trailing_sign :
    let k := twoPartyEllBlock 16 7 0
    let C₀ : ℝ := ((16 : ℝ) - 7) * 0 / 7
    seqApport (twoPartyVotes 16 7) 0 = twoPartySeq 16 7 k ∧
      16 - ∑ i : Fin 7, k i = 2 ∧
      (2 : ℤ) + 2 - 1 - ⌊(2 : ℝ) / 7 * ((7 : ℝ) - 1) + C₀⌋ = 2 ∧
      (2 : ℤ) + 2 - 1 + ⌊(2 : ℝ) / 7 * ((7 : ℝ) - 1) + C₀⌋ = 4 ∧
      (2 : ℤ) + 2 - 1 + ⌊(2 : ℝ) / 7 * ((7 : ℝ) - 1) + C₀⌋ ≠
        ((16 - ∑ i : Fin 7, k i : ℕ) : ℤ) := by
  intro k C₀
  have hseq := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 16) (p₂ := 7) (ℓ := 0) (c := 0)
    (by decide) (by decide) (by decide) (by rw [Set.mem_Ico]; norm_num)
  norm_num at hseq
  have htail : 16 - ∑ i : Fin 7, k i = 2 := by
    dsimp only [k]
    simp_rw [twoPartyEllBlock_def]
    decide
  have hfloor : ⌊(2 : ℝ) / 7 * ((7 : ℝ) - 1) + C₀⌋ = 1 := by
    dsimp [C₀]
    rw [Int.floor_eq_iff]
    norm_num
  refine ⟨hseq, htail, by rw [hfloor]; norm_num, by rw [hfloor]; norm_num, ?_⟩
  rw [hfloor, htail]
  norm_num

-- Suppress false-positive `defsWithUnderscore` triggered by the `arxiv_2512_20686` namespace.
attribute [nolint defsWithUnderscore]
  hillHuntingtonRounding hillHuntingtonWinner hillHuntingtonState
  hillHuntingtonSeq hillHuntingtonCount hillHuntingtonPrefix

end Papers.arxiv_2512_20686
