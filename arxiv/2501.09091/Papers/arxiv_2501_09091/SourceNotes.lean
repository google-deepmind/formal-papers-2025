module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09091.EDF
public import Papers.arxiv_2501_09091.Laminar
public import Papers.arxiv_2501_09091.NonDegWitness
public import Papers.arxiv_2501_09091.Runtime
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Formalization Notes: Compiling Counterexamples (`arXiv:2501.09091`)

This module provides compiling counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the literal source discrepancies documented in
`Papers/arxiv_2501_09091/README.md` (`## Formalization Notes`):

1. **Proposition 1 (`prop:unique`, `main.tex:512-515`)** — `prop_unique_literal_false`:
   witnesses all three failure modes of the literal Section 3.2 statement:
   - the maximum level `laminarMaxLevel t ρ` can exceed `ρ` (`t = 64, n = 2^64, q = 2`,
     where `ρ = 7` but `laminarMaxLevel 64 7 = 10 > 7`);
   - existence fails even for an unguessed job trapped into a length-1 level-1 interval
     (`Fin 8`, `m = 2, q = 2, T = 4`, with terminated level-0 guess set `{0, 1, 2, 3, 5, 6, 7}`);
   - uniqueness fails under Section 3.2's literal cumulative guess sets: with terminated
     guess sets `prop1Guess 0..2`, boundary jobs in `G^(1)` trap
     `Prop1Job.star ∈ J_top^(0)` into a single level-2 interval where it remains flexible,
     placing `Prop1Job.star ∈ J_top^(0) ∩ J_top^(2)` (`m = 3, q = 2, T = 2^20`).
2. **Lemma 7 (`lemma:waste`, `main.tex:724-728`)** — `lemma_waste_literal_false`:
   extracted directly from the `130560`-job strict partial order `NonDegJob` (`m = 4, q = 4`,
   `T = 2^15 = 32768`, `ρ = 7`, `L₁ = 256`, `L₂ = 2`) with terminated Section 3.2 guess sets
   `nonDegGuess 0` and `nonDegGuess 1` (checked against the exact real threshold
   `ε * T / (m * 2^⌈log₂ log₂ n⌉) = 64`): on the verified level-2 meta-interval `Î = [2, 510)`,
   every slot has a pending non-degenerate top job, yet EDF leaves an idle machine on `60` slots
   (`60 > |Î| * ε / (m * log₂ n)`).
3. **Lemma 8 (`lem:non-deg`, `main.tex:761-763`)** — `lemma_non_deg_literal_false`:
   on `NonDegJob` (`m = 4, q = 4, T = 32768, n = 130560, ρ = 7`, descending from `J_top^(0)`
   with a 1-level gap to level-2 partition `P` of segment length `L₂ = 2` where `J_top^(1) = ∅`),
   every chain in `J_top` has length `≤ 61 < 64 = ε * T / (m * 2^⌈log₂ log₂ n⌉)`, every job in
   `J_top` is non-degenerate, yet `edfRun` discards at least `3776` non-degenerate jobs in
   `J_top` (purely from `blkU` blocked behind the length-60 chains `blkC`), strictly exceeding
   Lemma 8's claimed bound `4 * 32768 * (2 * (1/4) / (log₂ n)^2 + (1/4) / log₂ n) < 2304`.
4. **Theorem 1 vs Lemma 1 runtime exponent (`main.tex:916-918` vs `main.tex:406-416`)** —
   `algorithm_branches_exceed_theorem_exponent`: for every `m ≥ 1, q ≥ 1` and constant `C : ℕ`,
   Section 2's single-node branching count `(1 + n * T)^(paramK m q n)` (and `solveFixedTWork`)
   eventually exceeds `n ^ (C * (Nat.log 2 n)^(m * q))`.

See `Laminar.lean` (`laminarNumLevels_literal_counterexample`) for the fifth note on Lemma 2's
0-based level count (`main.tex:442-456`).

## Main definitions

* `Prop1Job`, `prop1Prec`, `prop1Opt`, `prop1Guess`: concrete strict partial order refuting
  uniqueness in literal Proposition 1 (reusing `literalIsFlexible`, `literalJTop`, and
  `NonDegJob` / `nonDeg_witness_props` from `NonDegWitness.lean`).

## Main results

* `prop_unique_literal_false`: disproof of literal Proposition 1 (`prop:unique`).
* `lemma_waste_literal_false`: disproof of literal Lemma 7 (`lemma:waste`).
* `lemma_non_deg_literal_false`: disproof of literal Lemma 8 (`lem:non-deg`).
* `algorithm_branches_exceed_theorem_exponent`: proof that Section 2's branching count exceeds
  `n ^ (C * (Nat.log 2 n)^(m * q))` for every constant `C`.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ### 1. Counterexample to literal Proposition 1 (`prop:unique`, `main.tex:489-515`) -/

section Prop1Counterexample

/-- Small 8-job DAG on `Fin 8` witnessing failure of existence in literal Proposition 1
(even for unguessed job `4`). -/
@[expose] def prop1ExistPrec (u v : Fin 8) : Prop :=
  (u.val < v.val ∧ u.val < 4 ∧ v.val < 4) ∨
  (u = 0 ∧ v = 4) ∨
  (u = 4 ∧ (v = 2 ∨ v = 3))

instance instDecidableRelProp1ExistPrec : DecidableRel prop1ExistPrec := fun u v => by
  unfold prop1ExistPrec; infer_instance

/-- Concrete job type for the uniqueness counterexample to literal Proposition 1 (`m = 3, q = 2`,
`T = 2^20`, `n = 2^20 + 601`, `ρ = 6`, `L_1 = 2^14 = 16384`, `L_2 = 2^8 = 256`, `L_3 = 4`). -/
inductive Prop1Job where
  | c0 (i : Fin (2 ^ 20))
  | cL (i : Fin 300)
  | cR (i : Fin 300)
  | star
  deriving DecidableEq

/-- Explicit `Equiv` showing `Prop1Job` is finite of cardinality `2^20 + 601`. -/
def prop1JobEquiv : Prop1Job ≃ Fin (2 ^ 20) ⊕ Fin 300 ⊕ Fin 300 ⊕ Unit where
  toFun
    | .c0 i => Sum.inl i
    | .cL i => Sum.inr (Sum.inl i)
    | .cR i => Sum.inr (Sum.inr (Sum.inl i))
    | .star => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl i => .c0 i
    | Sum.inr (Sum.inl i) => .cL i
    | Sum.inr (Sum.inr (Sum.inl i)) => .cR i
    | Sum.inr (Sum.inr (Sum.inr ())) => .star
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

instance instFintypeProp1Job : Fintype Prop1Job :=
  Fintype.ofEquiv _ prop1JobEquiv.symm

/-- Transitive irreflexive strict partial order on `Prop1Job`. -/
@[expose] def prop1Prec : Prop1Job → Prop1Job → Prop
  | .c0 a, .c0 b => a.val < b.val
  | .c0 a, .cL _ => a.val = 0
  | .c0 a, .cR _ => a.val ≤ 16384
  | .c0 a, .star => a.val = 0
  | .cL a, .cL b => a.val < b.val
  | .cL _, .star => True
  | .cL _, .cR _ => True
  | .cL _, .c0 b => 16384 ≤ b.val
  | .star, .cR _ => True
  | .star, .c0 b => 32767 ≤ b.val
  | .cR a, .cR b => a.val < b.val
  | .cR _, .c0 b => 32767 ≤ b.val
  | _, _ => False

instance instDecidableRelProp1Prec : DecidableRel prop1Prec := fun x y => by
  cases x <;> cases y <;> unfold prop1Prec <;> infer_instance

/-- Optimal schedule `sOpt` on `Prop1Job` using `m = 3` machines on `[0, 2^20)`. -/
@[expose] def prop1Opt : Prop1Job → ℕ
  | .c0 i => i.val
  | .cL i => 16084 + i.val
  | .cR i => 16640 + i.val
  | .star => 16385

/-- Boolean decision predicate for `prop1Guess` (pairwise disjoint per-level guesses). -/
@[expose] def prop1GuessBool (ℓ : ℕ) (j : Prop1Job) : Bool :=
  match ℓ, j with
  | 0, .c0 i => decide (i.val % 16384 = 0 ∨ i.val % 16384 = 16383)
  | 1, .c0 i => decide ((i.val % 256 = 0 ∨ i.val % 256 = 255) ∧
      ¬ (i.val % 16384 = 0 ∨ i.val % 16384 = 16383))
  | 1, .cL i => decide (i.val = 0 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 299)
  | 1, .cR i => decide (i.val = 0 ∨ i.val = 255 ∨ i.val = 256 ∨ i.val = 299)
  | 2, .c0 i => decide ((i.val % 4 = 0 ∨ i.val % 4 = 3) ∧
      ¬ (i.val % 256 = 0 ∨ i.val % 256 = 255))
  | 2, .cL i => decide ((i.val % 4 = 0 ∨ i.val % 4 = 3) ∧
      ¬ (i.val = 0 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 299))
  | 2, .cR i => decide ((i.val % 4 = 0 ∨ i.val % 4 = 3) ∧
      ¬ (i.val = 0 ∨ i.val = 255 ∨ i.val = 256 ∨ i.val = 299))
  | _, _ => false

/-- Exact level-`ℓ` guess sets produced by Section 3.2's chain-breaking procedure on `Prop1Job`. -/
def prop1Guess (ℓ : ℕ) : Finset Prop1Job :=
  Finset.univ.filter fun j => prop1GuessBool ℓ j = true

private theorem mem_prop1Guess {ℓ : ℕ} {j : Prop1Job} :
    j ∈ prop1Guess ℓ ↔ prop1GuessBool ℓ j = true := by
  simp [prop1Guess]

private theorem isStrictOrder_prop1Prec : IsStrictOrder Prop1Job prop1Prec where
  irrefl x := by cases x <;> simp [prop1Prec]
  trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [prop1Prec] at h1 h2 ⊢ <;> omega

private theorem isFeasible_prop1Opt :
    IsFeasible 3 prop1Prec unitProc prop1Opt ∧ optMakespan 3 prop1Prec = 2 ^ 20 := by
  have hfeas : IsFeasible 3 prop1Prec unitProc prop1Opt := by
    rw [isFeasible_unit_iff]
    refine ⟨fun u v huv => ?_, fun τ => ?_⟩
    · cases u <;> cases v <;> simp [prop1Prec, prop1Opt] at huv ⊢ <;> omega
    · let A0 : Finset Prop1Job :=
        if h : τ < 2 ^ 20 then {Prop1Job.c0 ⟨τ, h⟩} else ∅
      let AL : Finset Prop1Job :=
        if h : 16084 ≤ τ ∧ τ < 16384 then {Prop1Job.cL ⟨τ - 16084, by omega⟩} else ∅
      let AR : Finset Prop1Job :=
        if h : 16640 ≤ τ ∧ τ < 16940 then {Prop1Job.cR ⟨τ - 16640, by omega⟩} else ∅
      have hsub : (Finset.univ.filter fun j : Prop1Job => prop1Opt j = τ) ⊆
          A0 ∪ AL ∪ AR ∪ {Prop1Job.star} := by
        intro j hj
        have hEq : prop1Opt j = τ := (Finset.mem_filter.mp hj).2
        cases j with
        | c0 i =>
          have hlt : τ < 2 ^ 20 := by dsimp only [prop1Opt] at hEq; omega
          have hi : i = ⟨τ, hlt⟩ := Fin.ext (by dsimp only [prop1Opt] at hEq ⊢; exact hEq)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          rw [show A0 = {Prop1Job.c0 ⟨τ, hlt⟩} by simp only [A0, hlt, ↓reduceDIte], hi]
          exact Finset.mem_singleton_self _
        | cL i =>
          have hrg : 16084 ≤ τ ∧ τ < 16384 := by
            have := i.isLt; dsimp only [prop1Opt] at hEq; omega
          have hi : i = ⟨τ - 16084, by omega⟩ := Fin.ext (by dsimp only [prop1Opt] at hEq ⊢; omega)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          rw [show AL = {Prop1Job.cL ⟨τ - 16084, by omega⟩} by simp [AL, hrg], hi]
          exact Finset.mem_singleton_self _
        | cR i =>
          have hrg : 16640 ≤ τ ∧ τ < 16940 := by
            have := i.isLt; dsimp only [prop1Opt] at hEq; omega
          have hi : i = ⟨τ - 16640, by omega⟩ := Fin.ext (by dsimp only [prop1Opt] at hEq ⊢; omega)
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [show AR = {Prop1Job.cR ⟨τ - 16640, by omega⟩} by simp [AR, hrg], hi]
          exact Finset.mem_singleton_self _
        | star => simp
      refine (Finset.card_le_card hsub).trans ?_
      have hc0 : #A0 ≤ 1 := by dsimp [A0]; split_ifs <;> simp
      have hcL : #AL ≤ 1 := by dsimp [AL]; split_ifs <;> simp
      have hcR : #AR ≤ 1 := by dsimp [AR]; split_ifs <;> simp
      have hcLR : #AL + #AR ≤ 1 := by
        dsimp [AL, AR]
        by_cases hL : 16084 ≤ τ ∧ τ < 16384
        · have hR : ¬(16640 ≤ τ ∧ τ < 16940) := by omega
          simp [hL, hR]
        · simp only [hL, ↓reduceDIte, Finset.card_empty, Nat.zero_add]
          split_ifs <;> simp
      calc #(A0 ∪ AL ∪ AR ∪ {Prop1Job.star})
          ≤ #(A0 ∪ AL ∪ AR) + #({Prop1Job.star} : Finset Prop1Job) := Finset.card_union_le _ _
        _ ≤ #(A0 ∪ AL) + #AR + 1 := by
            simp only [Finset.card_singleton]
            exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ #A0 + #AL + #AR + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) 1
        _ ≤ 3 := by omega
  have hmk_le : makespan unitProc prop1Opt ≤ 2 ^ 20 := by
    rw [makespan_unit_le_iff]
    intro j
    cases j <;> simp [prop1Opt] <;> omega
  have hopt_le : optMakespan 3 prop1Prec ≤ 2 ^ 20 := (optMakespan_le hfeas).trans hmk_le
  have hopt_ge : 2 ^ 20 ≤ optMakespan 3 prop1Prec := by
    obtain ⟨s, hs, hmk⟩ := exists_optMakespan (m := 3) (by omega) isStrictOrder_prop1Prec
    have hprec_s := (isFeasible_unit_iff.mp hs).1
    have hchain : ∀ k (hk : k < 2 ^ 20), k ≤ s (.c0 ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hprec_s (.c0 ⟨k, by omega⟩) (.c0 ⟨k + 1, hk⟩) (by simp [prop1Prec])
        omega
    have hlast := hchain (2 ^ 20 - 1) (by norm_num)
    have hfin := le_makespan_unit s (.c0 ⟨2 ^ 20 - 1, by norm_num⟩)
    omega
  exact ⟨hfeas, le_antisymm hopt_le hopt_ge⟩

/-- **Disproof of literal Proposition 1 (`prop:unique`, `main.tex:512-515`)**:
1. The upper level bound `ρ` in `{0, ..., ρ}` can be strictly exceeded
   (`laminarMaxLevel 64 7 = 10 > 7 = laminarRho (2^64) 2`).
2. Existence fails on a concrete 8-job DAG (`m = 2, q = 2, T = 4`, `optMakespan = 4`): with
   terminated level-0 guess set `{0, 1, 2, 3, 5, 6, 7}`, zero flexible jobs remain at any level
   (`literalJTop ... ℓ = ∅` for all `ℓ`), so the unguessed job `4 : Fin 8` belongs to
   `literalJTop ℓ` for NO level `ℓ : ℕ`.
3. Uniqueness fails on the transitive strict partial order `Prop1Job` (`m = 3, q = 2, T = 2^20`,
   `n = 2^20 + 601`, `laminarRho n 2 = 6`, `⌈log₂ log₂ n⌉ = 5`): with terminated level-`0..2`
   guess sets `prop1Guess` (every flexible chain at levels `0..2` has length `≤ 1`, strictly
   below `ε * L_ℓ / (m * 2^⌈log₂ log₂ n⌉)`), boundary jobs `cL 299 ∈ prop1Guess 1` (slot `16383`)
   and `cR 0 ∈ prop1Guess 1` (slot `16640`) trap `Prop1Job.star` into level-2 interval
   `[16384, 16640)`, placing `Prop1Job.star ∈ literalJTop 0 ∩ literalJTop 2`. -/
theorem prop_unique_literal_false :
    (laminarRho (2 ^ 64) 2 < laminarMaxLevel 64 (laminarRho (2 ^ 64) 2)) ∧
    (IsStrictOrder (Fin 8) prop1ExistPrec ∧
      optMakespan 2 prop1ExistPrec = 4 ∧
      laminarRho 8 2 = 3 ∧
      let G0 : ℕ → Finset (Fin 8) := fun ℓ => if ℓ = 0 then {0, 1, 2, 3, 5, 6, 7} else ∅
      let s0 : Fin 8 → ℕ := ![0, 1, 2, 3, 1, 0, 2, 3]
      IsFeasible 2 prop1ExistPrec unitProc s0 ∧
      (4 : Fin 8) ∉ G0 0 ∧
      ∀ ℓ : ℕ, literalJTop prop1ExistPrec 2 3 G0 s0 ℓ = ∅) ∧
    (IsStrictOrder Prop1Job prop1Prec ∧
      optMakespan 3 prop1Prec = 2 ^ 20 ∧
      laminarRho (Fintype.card Prop1Job) 2 = 6 ∧
      (∀ ℓ < 3, ∀ c : List Prop1Job, c.IsChain prop1Prec →
        (∀ z ∈ c, z ∈ literalJTop prop1Prec 20 6 prop1Guess prop1Opt ℓ) →
        (c.length : ℝ) < ((1 : ℝ) / 2) * (laminarLevelLen 20 6 ℓ : ℝ) /
          (3 * ((2 ^ Nat.ceil (Real.logb 2 (Real.logb 2 (Fintype.card Prop1Job : ℝ))) : ℕ) : ℝ))) ∧
      Prop1Job.star ∈ literalJTop prop1Prec 20 6 prop1Guess prop1Opt 0 ∧
      Prop1Job.star ∈ literalJTop prop1Prec 20 6 prop1Guess prop1Opt 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrho : laminarRho (2 ^ 64) 2 = 7 := by
      refine laminarRho_eq_of_bounds (by omega) ?_ ?_
      · rw [real_logb_two_pow 64]; norm_num
      · rw [real_logb_two_pow 64]; norm_num
    rw [hrho]; decide
  · have hord8 : IsStrictOrder (Fin 8) prop1ExistPrec :=
      { irrefl := by decide
        trans := by decide }
    have hrho8 : laminarRho 8 2 = 3 := by
      refine laminarRho_eq_of_bounds (by omega) ?_ ?_
      · have h8 : ((8 : ℕ) : ℝ) = ((2 ^ 3 : ℕ) : ℝ) := by norm_num
        rw [h8, real_logb_two_pow 3]; norm_num
      · have h8 : ((8 : ℕ) : ℝ) = ((2 ^ 3 : ℕ) : ℝ) := by norm_num
        rw [h8, real_logb_two_pow 3]; norm_num
    let s0 : Fin 8 → ℕ := ![0, 1, 2, 3, 1, 0, 2, 3]
    have hs0 : IsFeasible 2 prop1ExistPrec unitProc s0 := by
      rw [isFeasible_unit_iff]
      refine ⟨by decide, fun τ => ?_⟩
      by_cases hτ : τ < 4
      · interval_cases τ <;> decide
      · have hemp : (Finset.univ.filter fun j : Fin 8 => s0 j = τ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          fin_cases j <;> simp [s0] <;> omega
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le 2
    have hopt8 : optMakespan 2 prop1ExistPrec = 4 := by
      have hmk_le : makespan unitProc s0 ≤ 4 := by
        rw [makespan_unit_le_iff]
        intro j; fin_cases j <;> simp [s0]
      have hle := (optMakespan_le hs0).trans hmk_le
      have hge : 4 ≤ optMakespan 2 prop1ExistPrec := by
        obtain ⟨s, hs, _⟩ := exists_optMakespan (m := 2) (by omega) hord8
        have hprec := (isFeasible_unit_iff.mp hs).1
        have h01 : s 0 + 1 ≤ s 1 := hprec 0 1 (by decide)
        have h12 : s 1 + 1 ≤ s 2 := hprec 1 2 (by decide)
        have h23 : s 2 + 1 ≤ s 3 := hprec 2 3 (by decide)
        have hfin := le_makespan_unit s 3
        omega
      exact le_antisymm hle hge
    refine ⟨hord8, hopt8, hrho8, ?_⟩
    dsimp only
    refine ⟨hs0, by decide, fun ℓ => ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hmem
    have hflex := mem_literalJTop.mp hmem
    cases ℓ with
    | zero =>
      have hj4 : j = 4 := by
        have hng := hflex.2.1
        simp only [Nat.zero_add, Finset.range_one, Finset.singleton_biUnion, ↓reduceIte,
          Finset.mem_insert, Finset.mem_singleton] at hng
        fin_cases j <;> simp_all
      subst hj4
      have hnot := hflex.2.2.2 1 (by decide)
      apply hnot
      have hI1 : laminarInterval 2 3 1 1 = ⟨1, 2⟩ := by
        have hlen : laminarLevelLen 2 3 1 = 1 := by decide
        ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen]
      rw [hI1]
      have hGcum : (Finset.range 1).biUnion
          (fun ℓ : ℕ => if ℓ = 0 then ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 8)) else ∅) =
          {0, 1, 2, 3, 5, 6, 7} := by simp
      rw [hGcum]
      refine ⟨by dsimp; omega, ?_, ?_⟩
      · exact le_earliestSlot_iff.mpr (Or.inr ⟨0, by decide, by decide, by simp⟩)
      · exact latestSlot_le_iff.mpr (Or.inr ⟨2, by decide, by decide, by simp⟩)
    | succ ℓ' =>
      have hlen1 : laminarLevelLen 2 3 (ℓ' + 1) = 1 :=
        laminarLevelLen_eq_one_of_gt (by omega)
      have h1 := hflex.1
      rw [hlen1] at h1
      omega
  · have hcard : Fintype.card Prop1Job = 2 ^ 20 + 601 := by
      rw [Fintype.card_congr prop1JobEquiv]
      simp [Fintype.card_sum, Fintype.card_fin]
    have hlog_gt20 : (20 : ℝ) < Real.logb 2 ((2 ^ 20 + 601 : ℕ) : ℝ) := by
      have hgt : ((2 ^ 20 : ℕ) : ℝ) < ((2 ^ 20 + 601 : ℕ) : ℝ) := by norm_num
      have h20 : (20 : ℝ) = Real.logb 2 ((2 ^ 20 : ℕ) : ℝ) := by
        rw [real_logb_two_pow]; norm_num
      rw [h20]; exact Real.logb_lt_logb (by norm_num) (by positivity) hgt
    have hlog_le21 : Real.logb 2 ((2 ^ 20 + 601 : ℕ) : ℝ) ≤ (21 : ℝ) := by
      have hlt : ((2 ^ 20 + 601 : ℕ) : ℝ) ≤ ((2 ^ 21 : ℕ) : ℝ) := by norm_num
      have h21 : Real.logb 2 ((2 ^ 21 : ℕ) : ℝ) = (21 : ℝ) := by
        rw [real_logb_two_pow]; norm_num
      rw [← h21]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hlt
    have hrho20 : laminarRho (Fintype.card Prop1Job) 2 = 6 := by
      rw [hcard]
      refine laminarRho_eq_of_bounds (by omega) ?_ ?_
      · norm_num at hlog_gt20 ⊢; linarith
      · norm_num at hlog_le21 ⊢; linarith
    have hceil5 : Nat.ceil (Real.logb 2 (Real.logb 2 (Fintype.card Prop1Job : ℝ))) = 5 := by
      rw [hcard, Nat.ceil_eq_iff (by norm_num)]
      have h16 : (4 : ℝ) = Real.logb 2 ((2 ^ 4 : ℕ) : ℝ) := by rw [real_logb_two_pow]; norm_num
      have h32 : Real.logb 2 ((2 ^ 5 : ℕ) : ℝ) = (5 : ℝ) := by rw [real_logb_two_pow]; norm_num
      have hgt16 : ((2 ^ 4 : ℕ) : ℝ) < Real.logb 2 ((2 ^ 20 + 601 : ℕ) : ℝ) := by
        rw [show ((2 ^ 4 : ℕ) : ℝ) = 16 by norm_num]; exact lt_trans (by norm_num) hlog_gt20
      have hle32 : Real.logb 2 ((2 ^ 20 + 601 : ℕ) : ℝ) ≤ ((2 ^ 5 : ℕ) : ℝ) := by
        rw [show ((2 ^ 5 : ℕ) : ℝ) = 32 by norm_num]; linarith
      refine ⟨?_, ?_⟩
      · have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hgt16
        rw [← h16] at h; norm_num; exact h
      · have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hle32
        rw [h32] at h; norm_num; exact h
    have hlen0 : laminarLevelLen 20 6 0 = 2 ^ 20 := by decide
    have hlen1 : laminarLevelLen 20 6 1 = 16384 := by decide
    have hlen2 : laminarLevelLen 20 6 2 = 256 := by decide
    have hlen3 : laminarLevelLen 20 6 3 = 4 := by decide
    have hstar0 : Prop1Job.star ∈ literalJTop prop1Prec 20 6 prop1Guess prop1Opt 0 := by
      rw [mem_literalJTop]
      have hG0 : (Finset.range 1).biUnion prop1Guess = prop1Guess 0 := by simp
      have hGprev0 : (Finset.range 0).biUnion prop1Guess = ∅ := by simp
      refine ⟨by rw [hlen0]; omega, ?_, ?_, ?_⟩
      · rw [hG0, mem_prop1Guess]; simp [prop1GuessBool]
      · refine ⟨0, by rw [hlen0]; omega, ?_⟩
        rw [hGprev0]
        have hI0 : laminarInterval 20 6 0 0 = ⟨0, 2 ^ 20⟩ := by
          ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen0] <;> omega
        rw [hI0]
        exact ⟨by positivity, Nat.zero_le _, latestSlot_le_iff.mpr (Or.inl le_rfl)⟩
      · intro i' _ hforced
        rw [hG0] at hforced
        have hearl : earliestSlot prop1Prec ⟨0, 2 ^ 20⟩ (prop1Guess 0) prop1Opt .star ≤ 1 := by
          rw [earliestSlot_le_iff]
          refine ⟨Nat.zero_le 1, fun g hg hprec => ?_⟩
          cases g with
          | c0 a => have ha : a.val = 0 := hprec; simp [prop1Opt, ha]
          | cL _ => rw [mem_prop1Guess] at hg; simp [prop1GuessBool] at hg
          | cR _ => rw [mem_prop1Guess] at hg; simp [prop1GuessBool] at hg
          | star => simp [prop1Prec] at hprec
        have hlate : 32767 ≤ latestSlot prop1Prec ⟨0, 2 ^ 20⟩ (prop1Guess 0) prop1Opt .star := by
          rw [le_latestSlot_iff]
          refine ⟨by norm_num, fun g hg hprec => ?_⟩
          cases g with
          | c0 b => have hb : 32767 ≤ b.val := hprec; simpa [prop1Opt] using hb
          | cL _ => rw [mem_prop1Guess] at hg; simp [prop1GuessBool] at hg
          | cR _ => rw [mem_prop1Guess] at hg; simp [prop1GuessBool] at hg
          | star => simp [prop1Prec] at hprec
        have hlo : i' * 16384 ≤ 1 := by
          have := hforced.2.1; rw [laminarInterval_lo, hlen1] at this; omega
        have hhi : 32767 ≤ (i' + 1) * 16384 := by
          have := hforced.2.2; rw [laminarInterval_hi, hlen1] at this; omega
        omega
    have hstar2 : Prop1Job.star ∈ literalJTop prop1Prec 20 6 prop1Guess prop1Opt 2 := by
      rw [mem_literalJTop]
      refine ⟨by rw [hlen2]; omega, ?_, ?_, ?_⟩
      · intro hmem
        obtain ⟨ℓ, hℓ, hstar⟩ := Finset.mem_biUnion.mp hmem
        have hlt3 : ℓ < 3 := Finset.mem_range.mp hℓ
        rw [mem_prop1Guess] at hstar
        interval_cases ℓ <;> simp [prop1GuessBool] at hstar
      · refine ⟨64, by rw [hlen2]; omega, ?_⟩
        have hI2 : laminarInterval 20 6 2 64 = ⟨16384, 16640⟩ := by
          ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen2]
        rw [hI2]
        refine ⟨by dsimp; omega, ?_, ?_⟩
        · refine le_earliestSlot_iff.mpr (Or.inr ⟨.cL ⟨299, by omega⟩, ?_, by simp [prop1Prec],
            by simp [prop1Opt]⟩)
          exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr (by omega),
            mem_prop1Guess.mpr (by simp [prop1GuessBool])⟩
        · refine latestSlot_le_iff.mpr (Or.inr ⟨.cR ⟨0, by omega⟩, ?_, by simp [prop1Prec],
            by simp [prop1Opt]⟩)
          exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr (by omega),
            mem_prop1Guess.mpr (by simp [prop1GuessBool])⟩
      · intro i' _ hforced
        have hearl : earliestSlot prop1Prec ⟨0, 2 ^ 20⟩
            ((Finset.range (2 + 1)).biUnion prop1Guess) prop1Opt .star ≤ 16384 := by
          rw [earliestSlot_le_iff]
          refine ⟨Nat.zero_le _, fun g _ hprec => ?_⟩
          cases g with
          | c0 a => have ha : a.val = 0 := hprec; simp [prop1Opt, ha]
          | cL a => have := a.isLt; dsimp [prop1Opt]; omega
          | cR _ => simp [prop1Prec] at hprec
          | star => simp [prop1Prec] at hprec
        have hlate : 16640 ≤ latestSlot prop1Prec ⟨0, 2 ^ 20⟩
            ((Finset.range (2 + 1)).biUnion prop1Guess) prop1Opt .star := by
          rw [le_latestSlot_iff]
          refine ⟨by norm_num, fun g _ hprec => ?_⟩
          cases g with
          | c0 b => have hb : 32767 ≤ b.val := hprec; dsimp [prop1Opt]; omega
          | cL _ => simp [prop1Prec] at hprec
          | cR b => dsimp [prop1Opt]; omega
          | star => simp [prop1Prec] at hprec
        have hlo : i' * 4 ≤ 16384 := by
          have := hforced.2.1; rw [laminarInterval_lo, hlen3] at this; omega
        have hhi : 16640 ≤ (i' + 1) * 4 := by
          have := hforced.2.2; rw [laminarInterval_hi, hlen3] at this; omega
        omega
    -- Every flexible job at levels 0..2 can only be `Prop1Job.star` (and none at level 1).
    have honly_star : ∀ ℓ < 3, ∀ j,
        j ∈ literalJTop prop1Prec 20 6 prop1Guess prop1Opt ℓ → j = .star := by
      have hc0_in0 : ∀ i : Fin (2 ^ 20), i.val % 16384 = 0 ∨ i.val % 16384 = 16383 →
          Prop1Job.c0 i ∈ (Finset.range 1).biUnion prop1Guess := fun i hi =>
        Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega),
          mem_prop1Guess.mpr (by simp only [prop1GuessBool, decide_eq_true_eq]; exact hi)⟩
      have hc0_in1 : ∀ i : Fin (2 ^ 20), i.val % 256 = 0 ∨ i.val % 256 = 255 →
          Prop1Job.c0 i ∈ (Finset.range 2).biUnion prop1Guess := by
        intro i hi
        by_cases h0 : i.val % 16384 = 0 ∨ i.val % 16384 = 16383
        · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega),
            mem_prop1Guess.mpr (by simp only [prop1GuessBool, decide_eq_true_eq]; exact h0)⟩
        · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr (by omega),
            mem_prop1Guess.mpr (by simp only [prop1GuessBool, decide_eq_true_eq]; exact ⟨hi, h0⟩)⟩
      have hc0_in2 : ∀ i : Fin (2 ^ 20), i.val % 4 = 0 ∨ i.val % 4 = 3 →
          Prop1Job.c0 i ∈ (Finset.range 3).biUnion prop1Guess := by
        intro i hi
        by_cases h1 : i.val % 256 = 0 ∨ i.val % 256 = 255
        · obtain ⟨k, hk, hkg⟩ := Finset.mem_biUnion.mp (hc0_in1 i h1)
          exact Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), hkg⟩
        · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_range.mpr (by omega),
            mem_prop1Guess.mpr (by simp only [prop1GuessBool, decide_eq_true_eq]; exact ⟨hi, h1⟩)⟩
      have hcL_in1 : ∀ i : Fin 300, i.val = 0 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 299 →
          Prop1Job.cL i ∈ (Finset.range 2).biUnion prop1Guess := fun i hi =>
        Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr (by omega),
          mem_prop1Guess.mpr (by simp only [prop1GuessBool, decide_eq_true_eq]; exact hi)⟩
      have hcR_in1 : ∀ i : Fin 300, i.val = 0 ∨ i.val = 255 ∨ i.val = 256 ∨ i.val = 299 →
          Prop1Job.cR i ∈ (Finset.range 2).biUnion prop1Guess := fun i hi =>
        Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr (by omega),
          mem_prop1Guess.mpr (by simp only [prop1GuessBool, decide_eq_true_eq]; exact hi)⟩
      have hcL_in2 : ∀ i : Fin 300, i.val % 4 = 0 ∨ i.val % 4 = 3 →
          Prop1Job.cL i ∈ (Finset.range 3).biUnion prop1Guess := by
        intro i hi
        by_cases h1 : i.val = 0 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 299
        · obtain ⟨k, hk, hkg⟩ := Finset.mem_biUnion.mp (hcL_in1 i h1)
          exact Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), hkg⟩
        · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_range.mpr (by omega),
            mem_prop1Guess.mpr (by simp only [prop1GuessBool, decide_eq_true_eq]; exact ⟨hi, h1⟩)⟩
      have hcR_in2 : ∀ i : Fin 300, i.val % 4 = 0 ∨ i.val % 4 = 3 →
          Prop1Job.cR i ∈ (Finset.range 3).biUnion prop1Guess := by
        intro i hi
        by_cases h1 : i.val = 0 ∨ i.val = 255 ∨ i.val = 256 ∨ i.val = 299
        · obtain ⟨k, hk, hkg⟩ := Finset.mem_biUnion.mp (hcR_in1 i h1)
          exact Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), hkg⟩
        · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_range.mpr (by omega),
            mem_prop1Guess.mpr (by simp only [prop1GuessBool, decide_eq_true_eq]; exact ⟨hi, h1⟩)⟩
      intro ℓ hℓ j hmem
      have hflex := mem_literalJTop.mp hmem
      have hI1 : ∀ i, laminarInterval 20 6 1 i = ⟨i * 16384, (i + 1) * 16384⟩ := fun i => by
        ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen1]
      have hI2 : ∀ i, laminarInterval 20 6 2 i = ⟨i * 256, (i + 1) * 256⟩ := fun i => by
        ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen2]
      have hI3 : ∀ i, laminarInterval 20 6 3 i = ⟨i * 4, (i + 1) * 4⟩ := fun i => by
        ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen3]
      interval_cases ℓ
      · cases j with
        | c0 i =>
          by_cases hmod : i.val % 16384 = 0 ∨ i.val % 16384 = 16383
          · exact absurd (hc0_in0 i hmod) hflex.2.1
          · exfalso
            refine hflex.2.2.2 (i.val / 16384) (by have := i.isLt; rw [hlen1]; omega) ?_
            rw [hI1]
            refine ⟨by dsimp; omega, ?_, ?_⟩
            · exact le_earliestSlot_iff.mpr (Or.inr ⟨.c0 ⟨i.val / 16384 * 16384, by omega⟩,
                hc0_in0 _ (Or.inl (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
            · exact latestSlot_le_iff.mpr (Or.inr ⟨.c0 ⟨i.val / 16384 * 16384 + 16383, by omega⟩,
                hc0_in0 _ (Or.inr (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
        | cL i =>
          exfalso
          refine hflex.2.2.2 0 (by rw [hlen1]; omega) ?_
          rw [hI1]
          refine ⟨by dsimp; omega, ?_, ?_⟩
          · exact le_earliestSlot_iff.mpr (Or.inr ⟨.c0 ⟨0, by decide⟩,
              hc0_in0 _ (Or.inl rfl), by simp [prop1Prec], by simp [prop1Opt]⟩)
          · exact latestSlot_le_iff.mpr (Or.inr ⟨.c0 ⟨16384, by decide⟩,
              hc0_in0 _ (Or.inl rfl), by simp [prop1Prec], by simp [prop1Opt]⟩)
        | cR i =>
          exfalso
          refine hflex.2.2.2 1 (by rw [hlen1]; omega) ?_
          rw [hI1]
          refine ⟨by dsimp; omega, ?_, ?_⟩
          · exact le_earliestSlot_iff.mpr (Or.inr ⟨.c0 ⟨16384, by decide⟩,
              hc0_in0 _ (Or.inl rfl), by simp [prop1Prec], by simp [prop1Opt]⟩)
          · exact latestSlot_le_iff.mpr (Or.inr ⟨.c0 ⟨32767, by decide⟩,
              hc0_in0 _ (Or.inr rfl), by simp [prop1Prec], by simp [prop1Opt]⟩)
        | star => rfl
      · exfalso
        cases j with
        | c0 i =>
          by_cases hmod : i.val % 256 = 0 ∨ i.val % 256 = 255
          · exact absurd (hc0_in1 i hmod) hflex.2.1
          · refine hflex.2.2.2 (i.val / 256) (by have := i.isLt; rw [hlen2]; omega) ?_
            rw [hI2]
            refine ⟨by dsimp; omega, ?_, ?_⟩
            · exact le_earliestSlot_iff.mpr (Or.inr ⟨.c0 ⟨i.val / 256 * 256, by omega⟩,
                hc0_in1 _ (Or.inl (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
            · exact latestSlot_le_iff.mpr (Or.inr ⟨.c0 ⟨i.val / 256 * 256 + 255, by omega⟩,
                hc0_in1 _ (Or.inr (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
        | cL i =>
          by_cases hmod : i.val = 0 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 299
          · exact absurd (hcL_in1 i hmod) hflex.2.1
          · by_cases h43 : i.val < 43
            · refine hflex.2.2.2 62 (by rw [hlen2]; omega) ?_
              rw [hI2]
              refine ⟨by dsimp; omega, ?_, ?_⟩
              · exact le_earliestSlot_iff.mpr (Or.inr ⟨.cL ⟨0, by omega⟩,
                  hcL_in1 _ (Or.inl rfl), by simp [prop1Prec]; omega,
                  by dsimp [prop1Opt]; omega⟩)
              · exact latestSlot_le_iff.mpr (Or.inr ⟨.cL ⟨43, by omega⟩,
                  hcL_in1 _ (Or.inr (Or.inl rfl)), by simp [prop1Prec]; omega,
                  by dsimp [prop1Opt]; omega⟩)
            · have := i.isLt
              refine hflex.2.2.2 63 (by rw [hlen2]; omega) ?_
              rw [hI2]
              refine ⟨by dsimp; omega, ?_, ?_⟩
              · exact le_earliestSlot_iff.mpr (Or.inr ⟨.cL ⟨44, by omega⟩,
                  hcL_in1 _ (Or.inr (Or.inr (Or.inl rfl))), by simp [prop1Prec]; omega,
                  by dsimp [prop1Opt]; omega⟩)
              · exact latestSlot_le_iff.mpr (Or.inr ⟨.cL ⟨299, by omega⟩,
                  hcL_in1 _ (Or.inr (Or.inr (Or.inr rfl))), by simp [prop1Prec]; omega,
                  by dsimp [prop1Opt]; omega⟩)
        | cR i =>
          by_cases hmod : i.val = 0 ∨ i.val = 255 ∨ i.val = 256 ∨ i.val = 299
          · exact absurd (hcR_in1 i hmod) hflex.2.1
          · by_cases h255 : i.val < 255
            · refine hflex.2.2.2 65 (by rw [hlen2]; omega) ?_
              rw [hI2]
              refine ⟨by dsimp; omega, ?_, ?_⟩
              · exact le_earliestSlot_iff.mpr (Or.inr ⟨.cR ⟨0, by omega⟩,
                  hcR_in1 _ (Or.inl rfl), by simp [prop1Prec]; omega,
                  by dsimp [prop1Opt]; omega⟩)
              · exact latestSlot_le_iff.mpr (Or.inr ⟨.cR ⟨255, by omega⟩,
                  hcR_in1 _ (Or.inr (Or.inl rfl)), by simp [prop1Prec]; omega,
                  by dsimp [prop1Opt]; omega⟩)
            · have := i.isLt
              refine hflex.2.2.2 66 (by rw [hlen2]; omega) ?_
              rw [hI2]
              refine ⟨by dsimp; omega, ?_, ?_⟩
              · exact le_earliestSlot_iff.mpr (Or.inr ⟨.cR ⟨256, by omega⟩,
                  hcR_in1 _ (Or.inr (Or.inr (Or.inl rfl))), by simp [prop1Prec]; omega,
                  by dsimp [prop1Opt]; omega⟩)
              · exact latestSlot_le_iff.mpr (Or.inr ⟨.cR ⟨299, by omega⟩,
                  hcR_in1 _ (Or.inr (Or.inr (Or.inr rfl))), by simp [prop1Prec]; omega,
                  by dsimp [prop1Opt]; omega⟩)
        | star =>
          refine hflex.2.2.2 64 (by rw [hlen2]; omega) ?_
          rw [hI2]
          refine ⟨by dsimp; omega, ?_, ?_⟩
          · exact le_earliestSlot_iff.mpr (Or.inr ⟨.cL ⟨299, by omega⟩,
              hcL_in1 _ (Or.inr (Or.inr (Or.inr rfl))), by simp [prop1Prec],
              by dsimp [prop1Opt]; omega⟩)
          · exact latestSlot_le_iff.mpr (Or.inr ⟨.cR ⟨0, by omega⟩,
              hcR_in1 _ (Or.inl rfl), by simp [prop1Prec], by dsimp [prop1Opt]; omega⟩)
      · cases j with
        | c0 i =>
          by_cases hmod : i.val % 4 = 0 ∨ i.val % 4 = 3
          · exact absurd (hc0_in2 i hmod) hflex.2.1
          · exfalso
            refine hflex.2.2.2 (i.val / 4) (by have := i.isLt; rw [hlen3]; omega) ?_
            rw [hI3]
            refine ⟨by dsimp; omega, ?_, ?_⟩
            · exact le_earliestSlot_iff.mpr (Or.inr ⟨.c0 ⟨i.val / 4 * 4, by omega⟩,
                hc0_in2 _ (Or.inl (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
            · exact latestSlot_le_iff.mpr (Or.inr ⟨.c0 ⟨i.val / 4 * 4 + 3, by omega⟩,
                hc0_in2 _ (Or.inr (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
        | cL i =>
          by_cases hmod : i.val % 4 = 0 ∨ i.val % 4 = 3
          · exact absurd (hcL_in2 i hmod) hflex.2.1
          · exfalso
            have := i.isLt
            refine hflex.2.2.2 (4021 + i.val / 4) (by rw [hlen3]; omega) ?_
            rw [hI3]
            refine ⟨by dsimp; omega, ?_, ?_⟩
            · exact le_earliestSlot_iff.mpr (Or.inr ⟨.cL ⟨i.val / 4 * 4, by omega⟩,
                hcL_in2 _ (Or.inl (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
            · exact latestSlot_le_iff.mpr (Or.inr ⟨.cL ⟨i.val / 4 * 4 + 3, by omega⟩,
                hcL_in2 _ (Or.inr (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
        | cR i =>
          by_cases hmod : i.val % 4 = 0 ∨ i.val % 4 = 3
          · exact absurd (hcR_in2 i hmod) hflex.2.1
          · exfalso
            have := i.isLt
            refine hflex.2.2.2 (4160 + i.val / 4) (by rw [hlen3]; omega) ?_
            rw [hI3]
            refine ⟨by dsimp; omega, ?_, ?_⟩
            · exact le_earliestSlot_iff.mpr (Or.inr ⟨.cR ⟨i.val / 4 * 4, by omega⟩,
                hcR_in2 _ (Or.inl (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
            · exact latestSlot_le_iff.mpr (Or.inr ⟨.cR ⟨i.val / 4 * 4 + 3, by omega⟩,
                hcR_in2 _ (Or.inr (by dsimp; omega)), by simp [prop1Prec]; omega,
                by dsimp [prop1Opt]; omega⟩)
        | star => rfl
    refine ⟨isStrictOrder_prop1Prec, isFeasible_prop1Opt.2, hrho20, ?_, hstar0, hstar2⟩
    intro ℓ hℓ c hch hmem
    have hlen_le1 : c.length ≤ 1 := by
      cases c with
      | nil => simp
      | cons a t =>
        cases t with
        | nil => simp
        | cons b rest =>
          rw [List.isChain_cons_cons] at hch
          have ha := honly_star ℓ hℓ a (hmem a List.mem_cons_self)
          have hb := honly_star ℓ hℓ b (hmem b (List.mem_cons_of_mem a List.mem_cons_self))
          subst ha; subst hb
          exact absurd hch.1 (isStrictOrder_prop1Prec.irrefl .star)
    have hL_ge : 256 ≤ laminarLevelLen 20 6 ℓ := by
      interval_cases ℓ <;> decide
    rw [hceil5]
    have hlenR : (c.length : ℝ) ≤ 1 := by exact_mod_cast hlen_le1
    have hLR : (256 : ℝ) ≤ (laminarLevelLen 20 6 ℓ : ℝ) := by exact_mod_cast hL_ge
    rw [show ((2 ^ 5 : ℕ) : ℝ) = 32 by norm_num]
    norm_num
    linarith

end Prop1Counterexample

/-! ### 2–3. Counterexamples to literal Lemma 7 (`lemma:waste`) and Lemma 8 (`lem:non-deg`) -/

section Lemma7And8Counterexamples

/-- **Disproof of literal Lemma 7 (`lemma:waste`, `main.tex:724-728`)**:
Extracted directly from the `130560`-job strict partial order `NonDegJob` (`m = 4`, `q = 4`,
`T = 2^15 = 32768`, `ρ = 7`, level-`2` partition `P` of segment length `L₂ = 2` with
terminated Section 3.2 guess sets `nonDegGuess 0` and `nonDegGuess 1` checked against
`ε * T / (m * 2^⌈log₂ log₂ n⌉) = 64`): on the verified meta-interval `Î = [2, 510)` (block `0`),
every slot `t ∈ Î` has a pending non-degenerate top job (`u₀ ∈ blkU 0 \ edf.1`), no pending
job from `Î` crosses `510`, yet `edf` leaves at least one machine idle on all `60` slots of
`[226, 286) ⊆ Î`, strictly exceeding Lemma 7's bound `|Î| * ε / (m * log₂ n) < 2`. -/
theorem lemma_waste_literal_false :
    let m : ℕ := 4
    let q : ℕ := 4
    let T : ℕ := 32768
    let P := IntervalPartition.uniform 0 16384 2 (by omega : 0 < 16384)
    let G := nonDegGuess 0 ∪ nonDegGuess 1
    let Jtop := topJobs nonDegPrec P G nonDegOpt Finset.univ
    let baseJobs := G ∪ bottomJobs nonDegPrec P G nonDegOpt Finset.univ
    let busy := fun τ => #(baseJobs.filter fun u => nonDegOpt u = τ)
    let rf := releaseDate nonDegPrec P G nonDegOpt Finset.univ
    let df := deadline nonDegPrec P G nonDegOpt Finset.univ
    let edf := edfRun m nonDegPrec busy Jtop rf df ⟨0, T⟩
    let Î : TimeInterval := ⟨2, 510⟩
    IsStrictOrder NonDegJob nonDegPrec ∧
    optMakespan m nonDegPrec = T ∧
    laminarRho (Fintype.card NonDegJob) q = 7 ∧
    Nat.ceil (Real.logb 2 (Real.logb 2 (Fintype.card NonDegJob : ℝ))) = 5 ∧
    (∀ c : List NonDegJob, c.IsChain nonDegPrec →
      (∀ z ∈ c, z ∈ literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 0) →
      (c.length : ℝ) < ((1 : ℝ) / (q : ℝ)) * (T : ℝ) /
        ((m : ℝ) *
          ((2 ^ Nat.ceil (Real.logb 2 (Real.logb 2 (Fintype.card NonDegJob : ℝ))) : ℕ) : ℝ))) ∧
    literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 1 = ∅ ∧
    Jtop = literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 0 ∧
    (∀ j ∈ Jtop, rf j < df j) ∧
    (Î.lo < Î.hi ∧ Î.lo ∈ P.pts ∧ Î.hi ∈ P.pts) ∧
    (∀ j ∈ Jtop, rf j < df j → rf j < Î.hi → (j ∈ edf.1 ∧ edf.2 j < Î.hi) ∨ df j ≤ Î.hi) ∧
    (∀ t, Î.contains t → ∃ j ∈ Jtop, rf j < df j ∧ rf j ≤ t ∧ t < df j ∧ j ∉ edf.1) ∧
    60 ≤ #(Î.toFinset.filter fun t => busy t + #(edf.1.filter fun j => edf.2 j = t) < m) ∧
    ((Î.len : ℝ) * ((1 : ℝ) / (q : ℝ)) / ((m : ℝ) * Real.logb 2 (Fintype.card NonDegJob : ℝ))) <
      (#(Î.toFinset.filter fun t => busy t + #(edf.1.filter fun j => edf.2 j = t) < m) : ℝ) := by
  intro m q T P G Jtop baseJobs busy rf df edf Î
  have hlog := nonDeg_log_bounds
  rcases nonDeg_witness_props with
    ⟨hJtop_lit0, hlit1_empty, hmem_Jtop, hnondeg, hinv, hbusy_eq, hrf_top, hdf_top, _⟩
  have hP : P = nonDegP := by dsimp only [P]; rw [nonDegP_eq]
  have hG : G = nonDegG := by dsimp only [G]; rw [nonDegG_eq]
  have hJ : Jtop = nonDegJtop := by dsimp only [Jtop]; rw [nonDegJtop_eq, hP, hG]
  have hb : busy = nonDegBusy := by
    funext τ; dsimp only [busy, baseJobs]; rw [nonDegBusy_eq, hP, hG]
  have hr : rf = nonDegRf := by dsimp only [rf]; rw [nonDegRf_eq, hP, hG]
  have hd : df = nonDegDf := by dsimp only [df]; rw [nonDegDf_eq, hP, hG]
  have he : edf = nonDegEdf := by
    dsimp only [edf, m, T]; rw [nonDegEdf_eq, hJ, hb, hr, hd]
  -- In block `0`, `blkV 0` fills `[2, 226)` completely (`2` jobs per slot).
  have hV0_fill : ∀ τ, 2 ≤ τ → τ < 226 →
      #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = τ) = 2 ∧
      ∀ j ∈ nonDegEdf.1, nonDegEdf.2 j = τ → ∃ i : Fin 448, j = .blkV 0 i := by
    intro τ
    induction τ using Nat.strong_induction_on with
    | ind τ ih =>
      intro hlo hhi
      have honlyV : ∀ j ∈ nonDegEdf.1, nonDegEdf.2 j = τ →
          (∃ i : Fin 448, j = .blkV 0 i) ∨ (∃ k : Fin 60, j = .blkC 0 k) := by
        intro j hjE hslot
        rcases (hmem_Jtop j).mp (hinv.sub_top hjE) with
            ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩
        · have hrg := (hinv.slot_range _ hjE).2.2.1
          rw [(hrf_top s).1 i] at hrg
          have hs0 : s = 0 := Fin.ext (by omega)
          subst hs0; exact Or.inr ⟨i, rfl⟩
        · have hrg := (hinv.slot_range _ hjE).2.2.1
          rw [(hrf_top s).2.1 i] at hrg
          have hs0 : s = 0 := Fin.ext (by omega)
          subst hs0
          rcases hinv.pred_done (.blkC 0 ⟨0, by omega⟩)
              ((hmem_Jtop _).mpr (Or.inl ⟨0, ⟨0, by omega⟩, rfl⟩))
              (.blkU 0 i) hjE (nonDegPrec_blkC_blkU 0 ⟨0, by omega⟩ i) with ⟨hcE, hlt⟩ | hdfC
          · have hrgC := (hinv.slot_range _ hcE).2.2.1
            rw [(hrf_top 0).1 ⟨0, by omega⟩] at hrgC
            have hlt_tau := (ih (nonDegEdf.2 (.blkC 0 ⟨0, by omega⟩)) (by omega) hrgC (by omega)).2
              (.blkC 0 ⟨0, by omega⟩) hcE rfl
            rcases hlt_tau with ⟨_, hc⟩; cases hc
          · rw [(hdf_top 0).1 ⟨0, by omega⟩] at hdfC; omega
        · have hrg := (hinv.slot_range _ hjE).2.2.1
          rw [(hrf_top s).2.2 i] at hrg
          have hs0 : s = 0 := Fin.ext (by omega)
          subst hs0; exact Or.inl ⟨i, rfl⟩
      -- At most `2 * (τ - 2)` jobs of `blkV 0` are scheduled strictly before `τ`.
      have hbefore_le : #(nonDegEdf.1.filter fun j =>
          (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j < τ) ≤ 2 * (τ - 2) := by
        have hsub : (nonDegEdf.1.filter fun j =>
            (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j < τ) ⊆
            (Finset.Ico 2 τ).biUnion fun t => nonDegEdf.1.filter fun j => nonDegEdf.2 j = t := by
          intro j hj
          obtain ⟨hjE, ⟨i, rfl⟩, hlt⟩ := Finset.mem_filter.mp hj
          have hrg := (hinv.slot_range (.blkV 0 i) hjE).2.2.1
          rw [(hrf_top 0).2.2 i] at hrg
          exact Finset.mem_biUnion.mpr ⟨nonDegEdf.2 (.blkV 0 i), Finset.mem_Ico.mpr ⟨hrg, hlt⟩,
            Finset.mem_filter.mpr ⟨hjE, rfl⟩⟩
        calc #(nonDegEdf.1.filter fun j =>
              (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j < τ)
            ≤ #((Finset.Ico 2 τ).biUnion fun t =>
                nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) :=
              Finset.card_le_card hsub
          _ ≤ ∑ t ∈ Finset.Ico 2 τ, #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) :=
              Finset.card_biUnion_le
          _ = ∑ _t ∈ Finset.Ico 2 τ, 2 := Finset.sum_congr rfl fun t ht =>
              (ih t (Finset.mem_Ico.mp ht).2 (Finset.mem_Ico.mp ht).1 (by
                have := (Finset.mem_Ico.mp ht).2; omega)).1
          _ = #(Finset.Ico 2 τ) * 2 := by simp
          _ = 2 * (τ - 2) := by rw [Nat.card_Ico]; ring
      have hcardV_at : #(nonDegEdf.1.filter fun j =>
          (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j = τ) = 2 := by
        by_contra hne
        have hcap := hinv.cap_le τ
        rw [hbusy_eq τ (by omega)] at hcap
        have hle2 : #(nonDegEdf.1.filter fun j =>
            (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j = τ) ≤ 2 := by
          have hsub : (nonDegEdf.1.filter fun j =>
              (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j = τ) ⊆
              (nonDegEdf.1.filter fun j => nonDegEdf.2 j = τ) := fun j hj => by
            rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩
          exact (Finset.card_le_card hsub).trans (by omega)
        have hlt2 : #(nonDegEdf.1.filter fun j =>
            (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j = τ) ≤ 1 := by omega
        let schedLe : Finset (Fin 448) :=
          Finset.univ.filter fun i =>
            NonDegJob.blkV 0 i ∈ nonDegEdf.1 ∧ nonDegEdf.2 (.blkV 0 i) ≤ τ
        have hinj : Function.Injective (fun i : Fin 448 => NonDegJob.blkV 0 i) := by
          intro a b h; cases h; rfl
        have hle_tot : #schedLe ≤ 2 * (τ - 2) + 1 := by
          have hsub_u : schedLe.image (NonDegJob.blkV 0) ⊆
              (nonDegEdf.1.filter fun j => (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j < τ) ∪
              (nonDegEdf.1.filter fun j => (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j = τ) := by
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨hiE, hle⟩ := (Finset.mem_filter.mp hi).2
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiE, ⟨i, rfl⟩, hlt⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiE, ⟨i, rfl⟩, heq⟩)
          rw [← Finset.card_image_of_injective schedLe hinj]
          exact (Finset.card_le_card hsub_u).trans
            ((Finset.card_union_le _ _).trans (by omega))
        have hlt_448 : #schedLe < #(Finset.univ : Finset (Fin 448)) := by
          simp only [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_448
        have hor : NonDegJob.blkV 0 i₀ ∉ nonDegEdf.1 ∨ τ < nonDegEdf.2 (.blkV 0 i₀) := by
          simp only [schedLe, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_le] at hi₀
          by_cases hm : NonDegJob.blkV 0 i₀ ∈ nonDegEdf.1
          · exact Or.inr (hi₀ hm)
          · exact Or.inl hm
        have hpr := hinv.priority τ (by omega) (by omega) (.blkV 0 i₀)
          ((hmem_Jtop _).mpr (Or.inr (Or.inr ⟨0, i₀, rfl⟩))) hor
          (by rw [(hrf_top 0).2.2 i₀]; omega) (by rw [(hdf_top 0).2.2 i₀]; omega)
          (fun u hu hprec => (not_nonDegPrec_to_blkV u 0 i₀ ((hmem_Jtop u).mp hu) hprec).elim)
        rw [hbusy_eq τ (by omega)] at hpr
        have hsub_df : (nonDegEdf.1.filter fun x =>
            nonDegEdf.2 x = τ ∧ nonDegDf x ≤ nonDegDf (.blkV 0 i₀)) ⊆
            (nonDegEdf.1.filter fun j => (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j = τ) := by
          intro x hx
          obtain ⟨hxE, hxSlot, hle⟩ := Finset.mem_filter.mp hx
          rw [(hdf_top 0).2.2 i₀] at hle
          rcases honlyV x hxE hxSlot with ⟨i, rfl⟩ | ⟨k, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hxE, ⟨i, rfl⟩, hxSlot⟩
          · rw [(hdf_top 0).1 k] at hle; omega
        have := Finset.card_le_card hsub_df
        omega
      have hcap := hinv.cap_le τ
      rw [hbusy_eq τ (by omega)] at hcap
      have hsub_eq : (nonDegEdf.1.filter fun j =>
          (∃ i : Fin 448, j = .blkV 0 i) ∧ nonDegEdf.2 j = τ) =
          (nonDegEdf.1.filter fun j => nonDegEdf.2 j = τ) := by
        refine Finset.eq_of_subset_of_card_le (fun j hj => by
          rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩) (by omega)
      refine ⟨by rw [← hsub_eq, hcardV_at], fun j hjE hslot => ?_⟩
      have hmem : j ∈ nonDegEdf.1.filter (fun j => nonDegEdf.2 j = τ) :=
        Finset.mem_filter.mpr ⟨hjE, hslot⟩
      rw [← hsub_eq, Finset.mem_filter] at hmem
      exact hmem.2.1
  -- All `448` jobs of `blkV 0` are scheduled in `[2, 226)`.
  have hV0_all_lt226 : ∀ i : Fin 448,
      NonDegJob.blkV 0 i ∈ nonDegEdf.1 ∧ nonDegEdf.2 (.blkV 0 i) < 226 := by
    let V0 := (Finset.univ : Finset (Fin 448)).image (NonDegJob.blkV 0)
    have hsub : ((Finset.Ico 2 226).biUnion fun t =>
        nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) ⊆ V0 ∩ nonDegEdf.1 := by
      intro j hj
      obtain ⟨t, ht, hjt⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨hjE, hslot⟩ := Finset.mem_filter.mp hjt
      have hrg := Finset.mem_Ico.mp ht
      obtain ⟨i, rfl⟩ := (hV0_fill t hrg.1 hrg.2).2 j hjE hslot
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hjE⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.Ico 2 226 : Finset ℕ) : Set ℕ)
        (fun t => nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) := by
      intro a _ b _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard_ge : 448 ≤ #(V0 ∩ nonDegEdf.1) := by
      calc 448 = ∑ _t ∈ Finset.Ico 2 226, 2 := by simp
        _ = ∑ t ∈ Finset.Ico 2 226, #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) :=
            Finset.sum_congr rfl fun t ht =>
              (hV0_fill t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2).1.symm
        _ = #((Finset.Ico 2 226).biUnion fun t => nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ #(V0 ∩ nonDegEdf.1) := Finset.card_le_card hsub
    have hV0_card : #V0 = 448 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]; simp
    have hV0_sub : V0 ⊆ nonDegEdf.1 := by
      have heq := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left : V0 ∩ nonDegEdf.1 ⊆ V0) (by omega)
      rw [← heq]; exact Finset.inter_subset_right
    intro i
    have hm : NonDegJob.blkV 0 i ∈ nonDegEdf.1 :=
      hV0_sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    refine ⟨hm, ?_⟩
    by_contra hge
    have hle : 226 ≤ nonDegEdf.2 (.blkV 0 i) := by omega
    have hnot : NonDegJob.blkV 0 i ∉
        (Finset.Ico 2 226).biUnion fun t => nonDegEdf.1.filter fun j => nonDegEdf.2 j = t := by
      intro hmem
      obtain ⟨t, ht, hjt⟩ := Finset.mem_biUnion.mp hmem
      have := (Finset.mem_filter.mp hjt).2
      have := (Finset.mem_Ico.mp ht).2
      omega
    have heq : ((Finset.Ico 2 226).biUnion fun t =>
        nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) = V0 := by
      refine Finset.eq_of_subset_of_card_le (hsub.trans Finset.inter_subset_left) ?_
      rw [hV0_card, Finset.card_biUnion hdisj]
      exact le_of_eq (by
        calc 448 = ∑ _t ∈ Finset.Ico 2 226, 2 := by simp
          _ = _ := Finset.sum_congr rfl fun t ht =>
              (hV0_fill t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2).1.symm)
    rw [heq] at hnot
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  -- No job of `blkC 0` or `blkU 0` is scheduled before `226`, and no `blkU 0` before `286`.
  have hC0_ge226 : ∀ (k : Fin 60), NonDegJob.blkC 0 k ∈ nonDegEdf.1 →
      226 + k.val ≤ nonDegEdf.2 (.blkC 0 k) := by
    intro k
    obtain ⟨kv, hkv⟩ := k
    induction kv with
    | zero =>
      intro hE
      by_contra hlt
      dsimp only at hlt
      have hrg := (hinv.slot_range (.blkC 0 ⟨0, hkv⟩) hE).2.2.1
      rw [(hrf_top 0).1 ⟨0, hkv⟩] at hrg
      obtain ⟨i, hc⟩ := (hV0_fill (nonDegEdf.2 (.blkC 0 ⟨0, hkv⟩)) hrg (by omega)).2 _ hE rfl
      cases hc
    | succ kv ih =>
      intro hE
      rcases hinv.pred_done (.blkC 0 ⟨kv, by omega⟩)
          ((hmem_Jtop _).mpr (Or.inl ⟨0, ⟨kv, by omega⟩, rfl⟩))
          (.blkC 0 ⟨kv + 1, hkv⟩) hE
          (nonDegPrec_blkC_blkC (by dsimp only; omega)) with ⟨hpE, hlt⟩ | hdf
      · have := ih (by omega) hpE; dsimp only at this ⊢; omega
      · rw [(hdf_top 0).1 ⟨kv, by omega⟩] at hdf
        have hrg := (hinv.slot_range (.blkC 0 ⟨kv + 1, hkv⟩) hE).2.2.2
        rw [(hdf_top 0).1 ⟨kv + 1, hkv⟩] at hrg
        omega
  have hU0_ge286 : ∀ (i : Fin 508), NonDegJob.blkU 0 i ∈ nonDegEdf.1 →
      286 ≤ nonDegEdf.2 (.blkU 0 i) := by
    intro i hE
    rcases hinv.pred_done (.blkC 0 ⟨59, by omega⟩)
        ((hmem_Jtop _).mpr (Or.inl ⟨0, ⟨59, by omega⟩, rfl⟩))
        (.blkU 0 i) hE (nonDegPrec_blkC_blkU 0 ⟨59, by omega⟩ i) with ⟨hpE, hlt⟩ | hdf
    · have := hC0_ge226 ⟨59, by omega⟩ hpE; dsimp only at this; omega
    · rw [(hdf_top 0).1 ⟨59, by omega⟩] at hdf
      have hrg := (hinv.slot_range (.blkU 0 i) hE).2.2.2
      rw [(hdf_top 0).2.1 i] at hrg
      omega
  -- All `60` slots in `[226, 286)` have an idle machine (`≤ 1` job in `edf` + `2` busy = `3 < 4`).
  have h_idle_226 : ∀ τ, 226 ≤ τ → τ < 286 →
      nonDegBusy τ + #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = τ) < 4 := by
    intro τ hlo hhi
    rw [hbusy_eq τ (by omega)]
    have hle1 : #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = τ) ≤ 1 := by
      by_contra hgt
      have h1 : 1 < #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = τ) := by omega
      rw [Finset.one_lt_card] at h1
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      have haE := (Finset.mem_filter.mp ha).1
      have haS := (Finset.mem_filter.mp ha).2
      have hbE := (Finset.mem_filter.mp hb).1
      have hbS := (Finset.mem_filter.mp hb).2
      have honlyC : ∀ j ∈ nonDegEdf.1, nonDegEdf.2 j = τ → ∃ k : Fin 60, j = .blkC 0 k := by
        intro j hjE hjS
        rcases (hmem_Jtop j).mp (hinv.sub_top hjE) with
            ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩
        · have hrg := (hinv.slot_range _ hjE).2.2.1
          rw [(hrf_top s).1 i] at hrg
          have hs0 : s = 0 := Fin.ext (by omega)
          subst hs0; exact ⟨i, rfl⟩
        · have hrg := (hinv.slot_range _ hjE).2.2.1
          rw [(hrf_top s).2.1 i] at hrg
          have hs0 : s = 0 := Fin.ext (by omega)
          subst hs0; have := hU0_ge286 i hjE; omega
        · have hrg := (hinv.slot_range _ hjE).2.2.1
          rw [(hrf_top s).2.2 i] at hrg
          have hs0 : s = 0 := Fin.ext (by omega)
          subst hs0; have := (hV0_all_lt226 i).2; omega
      obtain ⟨ka, rfl⟩ := honlyC a haE haS
      obtain ⟨kb, rfl⟩ := honlyC b hbE hbS
      rcases lt_trichotomy ka.val kb.val with hlt | heq | hgt'
      · have := hinv.prec_le haE hbE (nonDegPrec_blkC_blkC hlt); omega
      · exact hab (congrArg (NonDegJob.blkC 0) (Fin.ext heq))
      · have := hinv.prec_le hbE haE (nonDegPrec_blkC_blkC hgt'); omega
    omega
  -- At least one `blkU 0` job is never scheduled in `edf.1`.
  have hex_u0_unsched : ∃ i₀ : Fin 508, NonDegJob.blkU 0 i₀ ∉ nonDegEdf.1 := by
    let schedU : Finset (Fin 508) :=
      Finset.univ.filter fun i => NonDegJob.blkU 0 i ∈ nonDegEdf.1
    have hinj : Function.Injective (fun i : Fin 508 => NonDegJob.blkU 0 i) := by
      intro a b h; cases h; rfl
    have hsub : schedU.image (NonDegJob.blkU 0) ⊆
        (Finset.Ico 286 510).biUnion fun t => nonDegEdf.1.filter fun j => nonDegEdf.2 j = t := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hiE : NonDegJob.blkU 0 i ∈ nonDegEdf.1 := (Finset.mem_filter.mp hi).2
      have hge := hU0_ge286 i hiE
      have hrg := (hinv.slot_range _ hiE).2.2.2
      rw [(hdf_top 0).2.1 i] at hrg
      exact Finset.mem_biUnion.mpr ⟨nonDegEdf.2 (.blkU 0 i), Finset.mem_Ico.mpr ⟨hge, hrg⟩,
        Finset.mem_filter.mpr ⟨hiE, rfl⟩⟩
    have hcard_le : #schedU ≤ 448 := by
      rw [← Finset.card_image_of_injective schedU hinj]
      calc #(schedU.image (NonDegJob.blkU 0))
          ≤ #((Finset.Ico 286 510).biUnion fun t =>
              nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) :=
            Finset.card_le_card hsub
        _ ≤ ∑ t ∈ Finset.Ico 286 510, #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.Ico 286 510, 2 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hcap := hinv.cap_le t
            have htlt : t < 32768 := by have := (Finset.mem_Ico.mp ht).2; omega
            rw [hbusy_eq t htlt] at hcap
            omega
        _ = 448 := by simp
    have hlt_508 : #schedU < #(Finset.univ : Finset (Fin 508)) := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_508
    exact ⟨i₀, by simpa [schedU] using hi₀⟩
  rw [hP, hJ, hb, hr, hd, he]
  refine ⟨isStrictOrder_nonDegPrec, isFeasible_nonDegOpt.2, hlog.2.2.1, hlog.2.2.2,
    ?_, hlit1_empty, hJtop_lit0, hnondeg, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hch hmem
    have hlen61 := nonDeg_chain_length_le_61 c hch fun z hz =>
      (hmem_Jtop z).mp (hJtop_lit0 ▸ hmem z hz)
    rw [hlog.2.2.2]
    have hlenR : (c.length : ℝ) ≤ 61 := by exact_mod_cast hlen61
    dsimp only [m, q, T]; norm_num at hlenR ⊢; linarith
  · refine ⟨by dsimp [Î]; omega, ?_, ?_⟩
    · rw [nonDegP_eq, IntervalPartition.mem_pts_uniform_iff]; exact ⟨1, by omega, rfl⟩
    · rw [nonDegP_eq, IntervalPartition.mem_pts_uniform_iff]; exact ⟨255, by omega, rfl⟩
  · intro j hj _ hrf_lt
    right
    rcases (hmem_Jtop j).mp hj with ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩
    · rw [(hrf_top s).1 i] at hrf_lt
      have hs0 : s = 0 := Fin.ext (by dsimp [Î] at hrf_lt; omega)
      subst hs0; rw [(hdf_top 0).1 i]; dsimp [Î]; omega
    · rw [(hrf_top s).2.1 i] at hrf_lt
      have hs0 : s = 0 := Fin.ext (by dsimp [Î] at hrf_lt; omega)
      subst hs0; rw [(hdf_top 0).2.1 i]; dsimp [Î]; omega
    · rw [(hrf_top s).2.2 i] at hrf_lt
      have hs0 : s = 0 := Fin.ext (by dsimp [Î] at hrf_lt; omega)
      subst hs0; rw [(hdf_top 0).2.2 i]; dsimp [Î]; omega
  · obtain ⟨i₀, hi₀⟩ := hex_u0_unsched
    intro t ht
    rw [TimeInterval.contains_iff] at ht
    refine ⟨.blkU 0 i₀, (hmem_Jtop _).mpr (Or.inr (Or.inl ⟨0, i₀, rfl⟩)), ?_, ?_, ?_, hi₀⟩
    · rw [(hrf_top 0).2.1 i₀, (hdf_top 0).2.1 i₀]; omega
    · rw [(hrf_top 0).2.1 i₀]; dsimp [Î] at ht; omega
    · rw [(hdf_top 0).2.1 i₀]; dsimp [Î] at ht; omega
  · have hsub : Finset.Ico 226 286 ⊆
        Î.toFinset.filter fun t =>
          nonDegBusy t + #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) < 4 := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      exact Finset.mem_filter.mpr
        ⟨TimeInterval.mem_toFinset.mpr ⟨by dsimp [Î]; omega, by dsimp [Î]; omega⟩,
         h_idle_226 t ht.1 ht.2⟩
    calc 60 = #(Finset.Ico 226 286) := by simp
      _ ≤ _ := Finset.card_le_card hsub
  · have hidle60 : (60 : ℝ) ≤
        (#(Î.toFinset.filter fun t =>
          nonDegBusy t + #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) < 4) : ℝ) := by
      have hsub : Finset.Ico 226 286 ⊆
          Î.toFinset.filter fun t =>
            nonDegBusy t + #(nonDegEdf.1.filter fun j => nonDegEdf.2 j = t) < 4 := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        exact Finset.mem_filter.mpr
          ⟨TimeInterval.mem_toFinset.mpr ⟨by dsimp [Î]; omega, by dsimp [Î]; omega⟩,
           h_idle_226 t ht.1 ht.2⟩
      exact_mod_cast (by calc 60 = #(Finset.Ico 226 286) := by simp
        _ ≤ _ := Finset.card_le_card hsub)
    have hinv1 : (1 : ℝ) / Real.logb 2 (Fintype.card NonDegJob : ℝ) < 1 / 16 :=
      one_div_lt_one_div_of_lt (by norm_num) hlog.1
    have hlen : (Î.len : ℝ) = 508 := by
      rw [show Î = ⟨2, 510⟩ from rfl, TimeInterval.len_mk]; norm_num
    rw [hlen]
    dsimp only [m, q]
    have hbound : (508 : ℝ) * ((1 : ℝ) / 4) / ((4 : ℝ) * Real.logb 2 (Fintype.card NonDegJob : ℝ)) <
        (508 : ℝ) * (1 / 4) / (4 * 16) := by
      calc (508 : ℝ) * ((1 : ℝ) / 4) / ((4 : ℝ) * Real.logb 2 (Fintype.card NonDegJob : ℝ))
          = ((508 : ℝ) * (1 / 4) / 4) * (1 / Real.logb 2 (Fintype.card NonDegJob : ℝ)) := by ring
        _ < ((508 : ℝ) * (1 / 4) / 4) * (1 / 16) := by
            apply mul_lt_mul_of_pos_left hinv1; norm_num
        _ = (508 : ℝ) * (1 / 4) / (4 * 16) := by ring
    have hnum : (508 : ℝ) * (1 / 4) / (4 * 16) < 60 := by norm_num
    linarith

/-- **Disproof of literal Lemma 8 (`lem:non-deg`, `main.tex:761-763`)**:
On `NonDegJob` (`m = 4`, `q = 4`, `ε = 1/4`, `T = 2^15 = 32768`, `n = 130560`, `ρ = 7`,
`L₁ = 256`, `L₂ = 2`), relative to Section 3.2's terminated level-`0, 1` guess sets
`nonDegGuess 0`, `nonDegGuess 1` and the level-2 uniform partition `P` (1-level gap from
`J_top^(0)`, with `J_top^(1) = ∅`):
1. `IsStrictOrder NonDegJob nonDegPrec`, `optMakespan 4 nonDegPrec = 32768`,
   `laminarRho (Fintype.card NonDegJob) 4 = 7`, and
   `Nat.ceil (Real.logb 2 (Real.logb 2 (Fintype.card NonDegJob : ℝ))) = 5`.
2. Every chain in `J_top = topJobs nonDegPrec P G nonDegOpt univ = literalJTop ... 0` has length
   `≤ 61 < 64 = ε * T / (m * 2^⌈log₂ log₂ n⌉)` (under the exact real `⌈log₂ log₂ n⌉`
   threshold of `main.tex:508`), `literalJTop ... 1 = ∅`, and every job in `J_top` is
   non-degenerate (`rf j < df j`).
3. When `comb` schedules all guessed and bottom jobs at `nonDegOpt`, `edfRun` discards at least
   `3776` non-degenerate jobs in `J_top` (purely from `blkU` blocked behind the length-60
   chains `blkC`), strictly exceeding Lemma 8's claimed upper bound
   `4 * 32768 * (2 * (1/4) / (log₂ n)^2 + (1/4) / log₂ n) < 2304`. -/
theorem lemma_non_deg_literal_false :
    let m := 4
    let q := 4
    let T := 32768
    let P := IntervalPartition.uniform 0 16384 2 (by omega : 0 < 16384)
    let G := nonDegGuess 0 ∪ nonDegGuess 1
    let Jtop := topJobs nonDegPrec P G nonDegOpt Finset.univ
    let baseJobs := G ∪ bottomJobs nonDegPrec P G nonDegOpt Finset.univ
    let busy := fun τ => #(baseJobs.filter fun u => nonDegOpt u = τ)
    let rf := releaseDate nonDegPrec P G nonDegOpt Finset.univ
    let df := deadline nonDegPrec P G nonDegOpt Finset.univ
    let edf := edfRun m nonDegPrec busy Jtop rf df ⟨0, T⟩
    IsStrictOrder NonDegJob nonDegPrec ∧
    optMakespan m nonDegPrec = T ∧
    laminarRho (Fintype.card NonDegJob) q = 7 ∧
    Nat.ceil (Real.logb 2 (Real.logb 2 (Fintype.card NonDegJob : ℝ))) = 5 ∧
    literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 1 = ∅ ∧
    Jtop = literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 0 ∧
    (∀ c : List NonDegJob, c.IsChain nonDegPrec → (∀ z ∈ c, z ∈ Jtop) → c.length ≤ 61) ∧
    (61 : ℝ) < ((1 : ℝ) / (q : ℝ)) * (T : ℝ) /
      ((m : ℝ) *
        ((2 ^ Nat.ceil (Real.logb 2 (Real.logb 2 (Fintype.card NonDegJob : ℝ))) : ℕ) : ℝ)) ∧
    (∀ j ∈ Jtop, rf j < df j) ∧
    3776 ≤ #(Jtop \ edf.1) ∧
    ((m : ℝ) * (T : ℝ) *
      ((2 * ((1 : ℝ) / (q : ℝ))) / (Real.logb 2 (Fintype.card NonDegJob : ℝ)) ^ 2 +
        ((1 : ℝ) / (q : ℝ)) / Real.logb 2 (Fintype.card NonDegJob : ℝ))) <
      (#(Jtop \ edf.1) : ℝ) := by
  intro m q T P G Jtop baseJobs busy rf df edf
  have hlog := nonDeg_log_bounds
  rcases nonDeg_witness_props with
    ⟨hJtop_lit0, hlit1_empty, hmem_Jtop, hnondeg, _, _, _, _, hdisc_tot⟩
  have hP : P = nonDegP := by dsimp only [P]; rw [nonDegP_eq]
  have hG : G = nonDegG := by dsimp only [G]; rw [nonDegG_eq]
  have hJ : Jtop = nonDegJtop := by dsimp only [Jtop]; rw [nonDegJtop_eq, hP, hG]
  have hb : busy = nonDegBusy := by
    funext τ; dsimp only [busy, baseJobs]; rw [nonDegBusy_eq, hP, hG]
  have hr : rf = nonDegRf := by dsimp only [rf]; rw [nonDegRf_eq, hP, hG]
  have hd : df = nonDegDf := by dsimp only [df]; rw [nonDegDf_eq, hP, hG]
  have he : edf = nonDegEdf := by
    dsimp only [edf, m, T]; rw [nonDegEdf_eq, hJ, hb, hr, hd]
  rw [hJ, hr, hd, he]
  refine ⟨isStrictOrder_nonDegPrec, isFeasible_nonDegOpt.2, hlog.2.2.1, hlog.2.2.2,
    hlit1_empty, hJtop_lit0,
    fun c hch hmem => nonDeg_chain_length_le_61 c hch fun z hz => (hmem_Jtop z).mp (hmem z hz),
    ?_, hnondeg, hdisc_tot, ?_⟩
  · rw [hlog.2.2.2]; dsimp only [m, q, T]; norm_num
  · have hinv1 : (1 : ℝ) / Real.logb 2 (Fintype.card NonDegJob : ℝ) < 1 / 16 :=
      one_div_lt_one_div_of_lt (by norm_num) hlog.1
    have hsq : (16 : ℝ) ^ 2 < (Real.logb 2 (Fintype.card NonDegJob : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlog.1 (by norm_num) (by norm_num)
    have hinv2 : (1 : ℝ) / (Real.logb 2 (Fintype.card NonDegJob : ℝ)) ^ 2 < 1 / 16 ^ 2 :=
      one_div_lt_one_div_of_lt (by norm_num) hsq
    have hdiscR : (3776 : ℝ) ≤ (#(nonDegJtop \ nonDegEdf.1) : ℝ) := by
      rw [← Nat.cast_ofNat (n := 3776)]
      exact Nat.cast_le.mpr hdisc_tot
    have h1 : (2 * ((1 : ℝ) / 4)) / (Real.logb 2 (Fintype.card NonDegJob : ℝ)) ^ 2 <
        (1 / 512 : ℝ) := by
      calc (2 * ((1 : ℝ) / 4)) / (Real.logb 2 (Fintype.card NonDegJob : ℝ)) ^ 2
          = (1 / 2) * (1 / (Real.logb 2 (Fintype.card NonDegJob : ℝ)) ^ 2) := by ring
        _ < (1 / 2) * (1 / 16 ^ 2) := mul_lt_mul_of_pos_left hinv2 (by norm_num)
        _ = 1 / 512 := by norm_num
    have h2 : ((1 : ℝ) / 4) / Real.logb 2 (Fintype.card NonDegJob : ℝ) < (1 / 64 : ℝ) := by
      calc ((1 : ℝ) / 4) / Real.logb 2 (Fintype.card NonDegJob : ℝ)
          = (1 / 4) * (1 / Real.logb 2 (Fintype.card NonDegJob : ℝ)) := by ring
        _ < (1 / 4) * (1 / 16) := mul_lt_mul_of_pos_left hinv1 (by norm_num)
        _ = 1 / 64 := by norm_num
    dsimp only [m, q, T]
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, show ((32768 : ℕ) : ℝ) = 32768 by norm_num]
    linarith

end Lemma7And8Counterexamples

/-! ### 4. Theorem 1 vs Lemma 1 runtime exponent (`main.tex:916-918` vs `main.tex:406-416`) -/

section Theorem1RuntimeNote

/-- **Theorem 1 vs Lemma 1 runtime comparison (`main.tex:917` vs `main.tex:408`)**:
For every `m ≥ 1`, `q ≥ 1`, and every constant `C : ℕ`, once `n ≥ max 4 (2 ^ (C + 1))` and
`T ≥ 1`, Section 2's single-node job-guessing branching factor `(1 + n * T)^(paramK m q n)`
(and hence `solveFixedTWork m q n T`) strictly exceeds `n ^ (C * (Nat.log 2 n) ^ (m * q))`,
confirming that the `O_{m,ε}` constant belongs inside the exponent as in Lemma 1 (`main.tex:408`)
rather than outside as written in Theorem 1 (`main.tex:917`). -/
theorem algorithm_branches_exceed_theorem_exponent {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (C : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ T ≥ 1,
      n ^ (C * (Nat.log 2 n) ^ (m * q)) < (1 + n * T) ^ (paramK m q n) ∧
      n ^ (C * (Nat.log 2 n) ^ (m * q)) < solveFixedTWork m q n T := by
  refine ⟨max 4 (2 ^ (C + 1)), fun n hn T hT => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnC : 2 ^ (C + 1) ≤ n := le_trans (le_max_right _ _) hn
  set L := Nat.log 2 n
  have hL_ge : C + 1 ≤ L :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hnC
  have hL2 : 2 ≤ L :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 2 ≤ n)
  have hk_ge : L ^ (m * q + 1) ≤ paramK m q n :=
    log_pow_le_paramK hm hq (by omega)
  have hexp_lt : C * L ^ (m * q) < paramK m q n := by
    have hpow_pos : 0 < L ^ (m * q) := Nat.pow_pos (by omega)
    calc C * L ^ (m * q) < L * L ^ (m * q) := Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
      _ = L ^ (m * q + 1) := by rw [pow_succ']
      _ ≤ paramK m q n := hk_ge
  have hbase_lt : n < 1 + n * T := by
    have : n ≤ n * T := Nat.le_mul_of_pos_right n hT
    omega
  have hbr : n ^ (C * L ^ (m * q)) < (1 + n * T) ^ (paramK m q n) := by
    calc n ^ (C * L ^ (m * q))
        < n ^ (paramK m q n) := Nat.pow_lt_pow_right (by omega) hexp_lt
      _ ≤ (1 + n * T) ^ (paramK m q n) := Nat.pow_le_pow_left hbase_lt.le _
  exact ⟨hbr, lt_of_lt_of_le hbr (branch_le_solveFixedTWork m q n T)⟩

end Theorem1RuntimeNote

end Papers.arxiv_2501_09091
