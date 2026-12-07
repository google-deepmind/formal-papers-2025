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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Witness Construction for Literal Lemma 7 and Lemma 8 Counterexamples (`arXiv:2501.09091`)

This module constructs the `130560`-job strict partial order `NonDegJob` (`m = 4, q = 4`,
`ε = 1/4`, `T = 2^15 = 32768`, `ρ = 7`, `L₁ = 256`, `L₂ = 2`) and proves its structural,
Section 3.2 termination, and EDF discard invariants used by `lemma_waste_literal_false` and
`lemma_non_deg_literal_false` in `SourceNotes.lean`.

## Main definitions

* `NonDegJob`, `nonDegPrec`, `nonDegOpt`, `nonDegGuess`: `130560`-job strict partial order,
  `m = 4` optimal schedule of makespan `2^15`, and disjoint Section 3.2 guesses at levels `0, 1`.
* `nonDegP`, `nonDegG`, `nonDegJtop`, `nonDegBusy`, `nonDegRf`, `nonDegDf`, `nonDegEdf`:
  level-2 uniform partition, induced top jobs, busy profile, release dates, deadlines, and EDF run.

## Main results

* `isStrictOrder_nonDegPrec`, `isFeasible_nonDegOpt`: strict order and exact `optMakespan = 32768`.
* `nonDeg_log_bounds`, `nonDeg_chain_length_le_61`: exact `Real.logb` bounds, `ρ = 7`,
  `⌈log₂ log₂ n⌉ = 5`, and chain length bound `≤ 61 < 64`.
* `nonDeg_witness_props`: termination at levels `0, 1`, `Jtop = literalJTop 0`, non-degeneracy,
  EDF invariant, exact release dates/deadlines, and `3776` discarded jobs.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

/-- Exact `Real.logb 2 (2 ^ k)` evaluation. -/
theorem real_logb_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  push_cast
  exact (Real.logb_pow (b := 2) (x := 2) (k := k)).trans (by
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one])

/-- Concrete `130560`-job type for the unified Lemma 7 (`lemma:waste`) and Lemma 8 (`lem:non-deg`)
counterexample (`m = 4, q = 4, ε = 1/4`, `T = 2^15 = 32768`, `n = 130560`, `ρ = 7`, `L₁ = 256`,
`L₂ = 2`, `64` pairwise incomparable blocks `[512*s, 512*(s+1))`, each spanning two level-1
intervals):
- `fullSpine τ`: disconnected full chain of length `32768` (`optMakespan = 32768`);
- `blkSpine s τ`: length-`512` block spine chain (guessed at levels 0 and 1);
- `blkC s i`: length-`60` chain `C_s` (`r = 512*s + 2, d = 512*s + 510`);
- `blkU s i`: `508` independent successors `U_s` (`C_s ≺ u`, `r = 512*s + 2, d = 512*s + 510`);
- `blkV s i`: `448` earlier-deadline independent jobs `V_s` (`r = 512*s + 2, d = 512*s + 256`). -/
inductive NonDegJob where
  | fullSpine (τ : Fin 32768)
  | blkSpine (s : Fin 64) (τ : Fin 512)
  | blkC (s : Fin 64) (i : Fin 60)
  | blkU (s : Fin 64) (i : Fin 508)
  | blkV (s : Fin 64) (i : Fin 448)
  deriving DecidableEq

/-- Explicit `Equiv` showing `NonDegJob` is finite of cardinality `130560`. -/
def nonDegJobEquiv :
    NonDegJob ≃
      Fin 32768 ⊕
      Fin (64 * 512) ⊕
      Fin (64 * 60) ⊕
      Fin (64 * 508) ⊕
      Fin (64 * 448) where
  toFun
    | .fullSpine τ => .inl τ
    | .blkSpine s τ => .inr (.inl (finProdFinEquiv (s, τ)))
    | .blkC s i => .inr (.inr (.inl (finProdFinEquiv (s, i))))
    | .blkU s i => .inr (.inr (.inr (.inl (finProdFinEquiv (s, i)))))
    | .blkV s i => .inr (.inr (.inr (.inr (finProdFinEquiv (s, i)))))
  invFun
    | .inl τ => .fullSpine τ
    | .inr (.inl p) => let q := finProdFinEquiv.symm p; .blkSpine q.1 q.2
    | .inr (.inr (.inl p)) => let q := finProdFinEquiv.symm p; .blkC q.1 q.2
    | .inr (.inr (.inr (.inl p))) => let q := finProdFinEquiv.symm p; .blkU q.1 q.2
    | .inr (.inr (.inr (.inr p))) => let q := finProdFinEquiv.symm p; .blkV q.1 q.2
  left_inv x := by cases x <;> simp
  right_inv x := by rcases x with _ | _ | _ | _ | _ <;> simp

/-- Canonical injective `ℕ` encoding for `NonDegJob` inducing a computable `LinearOrder`. -/
@[expose] def nonDegCode : NonDegJob → ℕ
  | .fullSpine τ => τ.val
  | .blkSpine s τ => 32768 + s.val * 512 + τ.val
  | .blkC s i => 65536 + s.val * 60 + i.val
  | .blkU s i => 69376 + s.val * 508 + i.val
  | .blkV s i => 101888 + s.val * 448 + i.val

/-- Injectivity of `nonDegCode`. -/
theorem nonDegCode_injective : Function.Injective nonDegCode := by
  intro x y h
  cases x <;> cases y <;> simp only [nonDegCode] at h <;> try omega
  · congr 1; exact Fin.ext h
  · exact congrArg₂ NonDegJob.blkSpine (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact congrArg₂ NonDegJob.blkC (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact congrArg₂ NonDegJob.blkU (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact congrArg₂ NonDegJob.blkV (Fin.ext (by omega)) (Fin.ext (by omega))

instance instFintypeNonDegJob : Fintype NonDegJob :=
  Fintype.ofEquiv _ nonDegJobEquiv.symm

instance instLinearOrderNonDegJob : LinearOrder NonDegJob :=
  LinearOrder.lift' nonDegCode nonDegCode_injective

/-- Transitive irreflexive strict partial order on `NonDegJob`: `fullSpine` and each block
`s ∈ Fin 64` are pairwise incomparable, so every chain in `J_top` lies inside one block
and has length at most `61`. -/
@[expose] def nonDegPrec : NonDegJob → NonDegJob → Prop
  | .fullSpine a, .fullSpine b => a.val < b.val
  | .blkSpine s a, .blkSpine s' b => s = s' ∧ a.val < b.val
  | .blkSpine s a, .blkC s' _ => s = s' ∧ a.val = 0
  | .blkSpine s a, .blkU s' _ => s = s' ∧ a.val = 0
  | .blkSpine s a, .blkV s' _ => s = s' ∧ a.val = 0
  | .blkC s a, .blkC s' b => s = s' ∧ a.val < b.val
  | .blkC s _, .blkU s' _ => s = s'
  | .blkC s _, .blkSpine s' b => s = s' ∧ b.val = 511
  | .blkU s _, .blkSpine s' b => s = s' ∧ b.val = 511
  | .blkV s _, .blkSpine s' b => s = s' ∧ 257 ≤ b.val
  | _, _ => False

instance instDecidableRelNonDegPrec : DecidableRel nonDegPrec := fun x y => by
  cases x <;> cases y <;> unfold nonDegPrec <;> infer_instance

/-- Every `blkC s a` precedes every `blkU s b` in the same block `s`. -/
theorem nonDegPrec_blkC_blkU (s : Fin 64) (a : Fin 60) (b : Fin 508) :
    nonDegPrec (.blkC s a) (.blkU s b) := by
  simp [nonDegPrec]

/-- `blkC s a` precedes `blkC s b` whenever `a.val < b.val`. -/
theorem nonDegPrec_blkC_blkC {s : Fin 64} {a b : Fin 60} (h : a.val < b.val) :
    nonDegPrec (.blkC s a) (.blkC s b) := by
  simp [nonDegPrec, h]

/-- No top-level job (`blkC`, `blkU`, or `blkV`) precedes any `blkV`. -/
theorem not_nonDegPrec_to_blkV (u : NonDegJob) (s : Fin 64) (i : Fin 448)
    (hu : (∃ s' k, u = .blkC s' k) ∨ (∃ s' k, u = .blkU s' k) ∨ (∃ s' k, u = .blkV s' k)) :
    ¬ nonDegPrec u (.blkV s i) := by
  rcases hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [nonDegPrec]

/-- Optimal schedule `nonDegOpt` on `m = 4` machines in `[0, 32768)`. -/
@[expose] def nonDegOpt : NonDegJob → ℕ
  | .fullSpine τ => τ.val
  | .blkSpine s τ => 512 * s.val + τ.val
  | .blkC s i => 512 * s.val + 1 + i.val
  | .blkU s i => 512 * s.val + 256 + i.val / 2
  | .blkV s i =>
    if i.val < 60 then 512 * s.val + 1 + i.val
    else 512 * s.val + 61 + (i.val - 60) / 2

/-- Boolean decision predicate for `nonDegGuess` (disjoint per-level Section 3.2 guesses). -/
@[expose] def nonDegGuessBool (ℓ : ℕ) : NonDegJob → Bool
  | .fullSpine τ =>
    if ℓ = 0 then decide (τ.val % 256 = 0 ∨ τ.val % 256 = 255)
    else if ℓ = 1 then decide (τ.val % 256 ≠ 0 ∧ τ.val % 256 ≠ 255)
    else false
  | .blkSpine _ τ =>
    if ℓ = 0 then decide (τ.val % 256 = 0 ∨ τ.val % 256 = 255)
    else if ℓ = 1 then decide (τ.val % 256 ≠ 0 ∧ τ.val % 256 ≠ 255)
    else false
  | _ => false

/-- Per-level guess sets `G^(ℓ)` produced by Section 3.2 on `NonDegJob`. -/
def nonDegGuess (ℓ : ℕ) : Finset NonDegJob :=
  Finset.univ.filter fun j => nonDegGuessBool ℓ j = true

private theorem mem_nonDegGuess {ℓ : ℕ} {j : NonDegJob} :
    j ∈ nonDegGuess ℓ ↔ nonDegGuessBool ℓ j = true := by
  simp [nonDegGuess]

/-- Literal Section 3.2 flexibility relative to cumulative guess sets `G_prev`, `G_cum`. -/
@[expose] def literalIsFlexible {J : Type*} (prec : J → J → Prop)
    [DecidableRel prec] (t ρ ℓ : ℕ) (G_prev G_cum : Finset J) (sOpt : J → ℕ) (j : J) : Prop :=
  1 < laminarLevelLen t ρ ℓ ∧
  j ∉ G_cum ∧
  (∃ i < 2 ^ t / laminarLevelLen t ρ ℓ,
    isForcedInto prec ⟨0, 2 ^ t⟩ G_prev sOpt j (laminarInterval t ρ ℓ i)) ∧
  (∀ i' < 2 ^ t / laminarLevelLen t ρ (ℓ + 1),
    ¬ isForcedInto prec ⟨0, 2 ^ t⟩ G_cum sOpt j (laminarInterval t ρ (ℓ + 1) i'))

/-- Literal Section 3.2 `J_top^(ℓ)` given per-level guess sets `G : ℕ → Finset J`. -/
noncomputable def literalJTop {J : Type*} [Fintype J] [DecidableEq J] (prec : J → J → Prop)
    [DecidableRel prec] (t ρ : ℕ) (G : ℕ → Finset J) (sOpt : J → ℕ) (ℓ : ℕ) : Finset J := by
  classical
  exact Finset.univ.filter fun j =>
    literalIsFlexible prec t ρ ℓ ((Finset.range ℓ).biUnion G) ((Finset.range (ℓ + 1)).biUnion G)
      sOpt j

/-- Membership characterization for `literalJTop`. -/
theorem mem_literalJTop {J : Type*} [Fintype J] [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] {t ρ : ℕ} {G : ℕ → Finset J} {sOpt : J → ℕ} {ℓ : ℕ} {j : J} :
    j ∈ literalJTop prec t ρ G sOpt ℓ ↔
      literalIsFlexible prec t ρ ℓ ((Finset.range ℓ).biUnion G) ((Finset.range (ℓ + 1)).biUnion G)
        sOpt j := by
  classical
  unfold literalJTop
  simp

/-- Cardinality of `NonDegJob`. -/
theorem nonDeg_card : Fintype.card NonDegJob = 130560 := by
  rw [Fintype.card_congr nonDegJobEquiv]
  simp [Fintype.card_sum, Fintype.card_fin]

/-- Exact `Real.logb 2`, `laminarRho`, and `⌈log₂ log₂ n⌉` evaluations for `NonDegJob`. -/
theorem nonDeg_log_bounds :
    (16 : ℝ) < Real.logb 2 (Fintype.card NonDegJob : ℝ) ∧
    Real.logb 2 (Fintype.card NonDegJob : ℝ) < (17 : ℝ) ∧
    laminarRho (Fintype.card NonDegJob) 4 = 7 ∧
    Nat.ceil (Real.logb 2 (Real.logb 2 (Fintype.card NonDegJob : ℝ))) = 5 := by
  rw [nonDeg_card]
  have hgt : (16 : ℝ) < Real.logb 2 ((130560 : ℕ) : ℝ) := by
    have hlt : ((2 ^ 16 : ℕ) : ℝ) < ((130560 : ℕ) : ℝ) := by norm_num
    have h16 : (16 : ℝ) = Real.logb 2 ((2 ^ 16 : ℕ) : ℝ) := by rw [real_logb_two_pow]; norm_num
    rw [h16]; exact Real.logb_lt_logb (by norm_num) (by positivity) hlt
  have hlt : Real.logb 2 ((130560 : ℕ) : ℝ) < (17 : ℝ) := by
    have hlt' : ((130560 : ℕ) : ℝ) < ((2 ^ 17 : ℕ) : ℝ) := by norm_num
    have h17 : Real.logb 2 ((2 ^ 17 : ℕ) : ℝ) = (17 : ℝ) := by rw [real_logb_two_pow]; norm_num
    rw [← h17]; exact Real.logb_lt_logb (by norm_num) (by positivity) hlt'
  have hrho : laminarRho 130560 4 = 7 := by
    refine laminarRho_eq_of_bounds (by omega) ?_ ?_
    · norm_num at hgt ⊢; linarith
    · norm_num at hlt ⊢; linarith
  have hceil : Nat.ceil (Real.logb 2 (Real.logb 2 ((130560 : ℕ) : ℝ))) = 5 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    have h16 : (4 : ℝ) = Real.logb 2 ((2 ^ 4 : ℕ) : ℝ) := by rw [real_logb_two_pow]; norm_num
    have h32 : Real.logb 2 ((2 ^ 5 : ℕ) : ℝ) = (5 : ℝ) := by rw [real_logb_two_pow]; norm_num
    have hgt16 : ((2 ^ 4 : ℕ) : ℝ) < Real.logb 2 ((130560 : ℕ) : ℝ) := by
      rw [show ((2 ^ 4 : ℕ) : ℝ) = 16 by norm_num]; exact hgt
    have hle32 : Real.logb 2 ((130560 : ℕ) : ℝ) ≤ ((2 ^ 5 : ℕ) : ℝ) := by
      rw [show ((2 ^ 5 : ℕ) : ℝ) = 32 by norm_num]; linarith
    refine ⟨?_, ?_⟩
    · have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hgt16
      rw [← h16] at h; norm_num; exact h
    · have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hle32
      rw [h32] at h; norm_num; exact h
  exact ⟨hgt, hlt, hrho, hceil⟩

/-- `nonDegPrec` is a strict partial order. -/
theorem isStrictOrder_nonDegPrec : IsStrictOrder NonDegJob nonDegPrec where
  irrefl x := by cases x <;> simp [nonDegPrec]
  trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp only [nonDegPrec] at h1 h2 ⊢ <;> grind

/-- `nonDegOpt` is feasible on `m = 4` machines with exact optimal makespan `32768`. -/
theorem isFeasible_nonDegOpt :
    IsFeasible 4 nonDegPrec unitProc nonDegOpt ∧ optMakespan 4 nonDegPrec = 32768 := by
  have hfeas : IsFeasible 4 nonDegPrec unitProc nonDegOpt := by
    rw [isFeasible_unit_iff]
    refine ⟨fun u v huv => ?_, fun τ => ?_⟩
    · match u, v with
      | .fullSpine a, .fullSpine b => simp only [nonDegPrec, nonDegOpt] at huv ⊢; omega
      | .blkSpine s a, .blkSpine s' b =>
        rcases huv with ⟨rfl, h⟩; simp only [nonDegOpt]; omega
      | .blkSpine s a, .blkC s' _ =>
        rcases huv with ⟨rfl, h⟩; simp only [nonDegOpt]; omega
      | .blkSpine s a, .blkU s' _ =>
        rcases huv with ⟨rfl, h⟩; simp only [nonDegOpt]; omega
      | .blkSpine s a, .blkV s' _ =>
        rcases huv with ⟨rfl, h⟩; simp only [nonDegOpt]; split_ifs <;> omega
      | .blkC s a, .blkC s' b =>
        rcases huv with ⟨rfl, h⟩; simp only [nonDegOpt]; omega
      | .blkC s a, .blkU s' _ =>
        dsimp only [nonDegPrec] at huv; subst huv
        simp only [nonDegOpt]; have := a.isLt; omega
      | .blkC s a, .blkSpine s' b =>
        rcases huv with ⟨rfl, h⟩; simp only [nonDegOpt]; have := a.isLt; omega
      | .blkU s i, .blkSpine s' b =>
        rcases huv with ⟨rfl, h⟩; simp only [nonDegOpt]; have := i.isLt; omega
      | .blkV s i, .blkSpine s' b =>
        rcases huv with ⟨rfl, h⟩; simp only [nonDegOpt]; split_ifs <;> omega
      | .fullSpine _, .blkSpine _ _ | .fullSpine _, .blkC _ _ | .fullSpine _, .blkU _ _
      | .fullSpine _, .blkV _ _ | .blkSpine _ _, .fullSpine _ | .blkC _ _, .fullSpine _
      | .blkC _ _, .blkV _ _ | .blkU _ _, .fullSpine _ | .blkU _ _, .blkC _ _
      | .blkU _ _, .blkU _ _ | .blkU _ _, .blkV _ _ | .blkV _ _, .fullSpine _
      | .blkV _ _, .blkC _ _ | .blkV _ _, .blkU _ _ | .blkV _ _, .blkV _ _ => cases huv
    · by_cases hτ : τ < 32768
      · set s₀ := τ / 512
        set r₀ := τ % 512
        have hs₀ : s₀ < 64 := by omega
        have hr₀ : r₀ < 512 := Nat.mod_lt τ (by omega)
        have hdm : 512 * s₀ + r₀ = τ := Nat.div_add_mod τ 512
        let Ssp : Finset NonDegJob :=
          {NonDegJob.fullSpine ⟨τ, hτ⟩, NonDegJob.blkSpine ⟨s₀, hs₀⟩ ⟨r₀, hr₀⟩}
        let SC : Finset NonDegJob :=
          if hr : 1 ≤ r₀ ∧ r₀ < 61 then {NonDegJob.blkC ⟨s₀, hs₀⟩ ⟨r₀ - 1, by omega⟩} else ∅
        let SU : Finset NonDegJob :=
          if hr : 256 ≤ r₀ ∧ r₀ < 510 then
            {NonDegJob.blkU ⟨s₀, hs₀⟩ ⟨2 * (r₀ - 256), by omega⟩,
             NonDegJob.blkU ⟨s₀, hs₀⟩ ⟨2 * (r₀ - 256) + 1, by omega⟩} else ∅
        let SV : Finset NonDegJob :=
          if hr : 1 ≤ r₀ ∧ r₀ < 61 then
            {NonDegJob.blkV ⟨s₀, hs₀⟩ ⟨r₀ - 1, by omega⟩}
          else if hr2 : 61 ≤ r₀ ∧ r₀ < 255 then
            {NonDegJob.blkV ⟨s₀, hs₀⟩ ⟨60 + 2 * (r₀ - 61), by omega⟩,
             NonDegJob.blkV ⟨s₀, hs₀⟩ ⟨60 + 2 * (r₀ - 61) + 1, by omega⟩}
          else ∅
        have hsub : (Finset.univ.filter fun j : NonDegJob => nonDegOpt j = τ) ⊆
            Ssp ∪ SC ∪ SU ∪ SV := by
          intro j hj
          have hEq : nonDegOpt j = τ := (Finset.mem_filter.mp hj).2
          cases j with
          | fullSpine a =>
            have ha : a = ⟨τ, hτ⟩ := Fin.ext (by simpa [nonDegOpt] using hEq)
            simp [Ssp, ha]
          | blkSpine s a =>
            have hs_lt := s.isLt; have ha_lt := a.isLt
            dsimp only [nonDegOpt] at hEq
            have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
            have ha' : a = ⟨r₀, hr₀⟩ := Fin.ext (by dsimp only; omega)
            simp [Ssp, hs', ha']
          | blkC s i =>
            have hs_lt := s.isLt; have hi_lt := i.isLt
            dsimp only [nonDegOpt] at hEq
            have hr : 1 ≤ r₀ ∧ r₀ < 61 := by omega
            have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
            have hi' : i = ⟨r₀ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [SC, hr, hs', hi']
          | blkU s i =>
            have hs_lt := s.isLt; have hi_lt := i.isLt
            dsimp only [nonDegOpt] at hEq
            have hr : 256 ≤ r₀ ∧ r₀ < 510 := by omega
            have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
            have hi_or : i = ⟨2 * (r₀ - 256), by omega⟩ ∨
                i = ⟨2 * (r₀ - 256) + 1, by omega⟩ := by
              rcases Nat.even_or_odd' i.val with ⟨k, hk | hk⟩
              · left; exact Fin.ext (by dsimp only; omega)
              · right; exact Fin.ext (by dsimp only; omega)
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            simp only [SU, hr, hs']
            rcases hi_or with h | h <;> simp [h]
          | blkV s i =>
            have hs_lt := s.isLt; have hi_lt := i.isLt
            dsimp only [nonDegOpt] at hEq
            split_ifs at hEq with h60
            · have hr : 1 ≤ r₀ ∧ r₀ < 61 := by omega
              have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
              have hi' : i = ⟨r₀ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp [SV, hr, hs', hi']
            · have hr1 : ¬ (1 ≤ r₀ ∧ r₀ < 61) := by omega
              have hr2 : 61 ≤ r₀ ∧ r₀ < 255 := by omega
              have hs' : s = ⟨s₀, hs₀⟩ := Fin.ext (by dsimp only; omega)
              have hi_or : i = ⟨60 + 2 * (r₀ - 61), by omega⟩ ∨
                  i = ⟨60 + 2 * (r₀ - 61) + 1, by omega⟩ := by
                rcases Nat.even_or_odd' (i.val - 60) with ⟨k, hk | hk⟩
                · left; exact Fin.ext (by dsimp only; omega)
                · right; exact Fin.ext (by dsimp only; omega)
              refine Finset.mem_union_right _ ?_
              simp only [SV, hr1, ↓reduceDIte, hr2, hs']
              rcases hi_or with h | h <;> simp [h]
        refine (Finset.card_le_card hsub).trans ?_
        have hsp : #Ssp ≤ 2 := Finset.card_le_two
        have hcuv : #SC + #SU + #SV ≤ 2 := by
          dsimp [SC, SU, SV]
          by_cases h1 : 1 ≤ r₀ ∧ r₀ < 61
          · have h3 : ¬ (256 ≤ r₀ ∧ r₀ < 510) := by omega
            simp [h1, h3]
          · by_cases h2 : 61 ≤ r₀ ∧ r₀ < 255
            · have h3 : ¬ (256 ≤ r₀ ∧ r₀ < 510) := by omega
              simp only [h1, ↓reduceDIte, Finset.card_empty, h3, Nat.add_zero, h2, Nat.zero_add]
              exact Finset.card_le_two
            · by_cases h3 : 256 ≤ r₀ ∧ r₀ < 510
              · simp only [h1, ↓reduceDIte, Finset.card_empty, h3, Nat.zero_add, h2, Nat.add_zero]
                exact Finset.card_le_two
              · simp [h1, h2, h3]
        calc #(Ssp ∪ SC ∪ SU ∪ SV)
            ≤ #(Ssp ∪ SC ∪ SU) + #SV := Finset.card_union_le _ _
          _ ≤ #(Ssp ∪ SC) + #SU + #SV := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ #Ssp + #SC + #SU + #SV :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
          _ ≤ 4 := by omega
      · have hemp : (Finset.univ.filter fun j : NonDegJob => nonDegOpt j = τ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          cases j <;> dsimp [nonDegOpt] <;> (try split_ifs) <;> omega
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le 4
  have hmk_le : makespan unitProc nonDegOpt ≤ 32768 := by
    rw [makespan_unit_le_iff]
    intro j
    cases j <;> dsimp only [nonDegOpt] <;> (try split_ifs) <;> omega
  have hopt_le : optMakespan 4 nonDegPrec ≤ 32768 := (optMakespan_le hfeas).trans hmk_le
  have hopt_ge : 32768 ≤ optMakespan 4 nonDegPrec := by
    obtain ⟨s, hs, _⟩ := exists_optMakespan (m := 4) (by omega) isStrictOrder_nonDegPrec
    have hprec_s := (isFeasible_unit_iff.mp hs).1
    have hchain : ∀ k (hk : k < 32768), k ≤ s (.fullSpine ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hprec_s (.fullSpine ⟨k, by omega⟩) (.fullSpine ⟨k + 1, hk⟩)
          (by simp [nonDegPrec])
        omega
    have hlast := hchain 32767 (by omega)
    have hfin := le_makespan_unit s (.fullSpine ⟨32767, by omega⟩)
    omega
  exact ⟨hfeas, le_antisymm hopt_le hopt_ge⟩

/-- Every precedence chain contained in `blkC ∪ blkU ∪ blkV` has length at most `61`. -/
theorem nonDeg_chain_length_le_61 (c : List NonDegJob)
    (hch : c.IsChain nonDegPrec)
    (htop : ∀ z ∈ c, (∃ s i, z = .blkC s i) ∨ (∃ s i, z = .blkU s i) ∨ (∃ s i, z = .blkV s i)) :
    c.length ≤ 61 := by
  let rk : NonDegJob → ℕ
    | .blkC _ i => i.val
    | _ => 60
  have hrk_lt : ∀ x y, nonDegPrec x y →
      ((∃ s i, x = .blkC s i) ∨ (∃ s i, x = .blkU s i) ∨ (∃ s i, x = .blkV s i)) →
      ((∃ s i, y = .blkC s i) ∨ (∃ s i, y = .blkU s i) ∨ (∃ s i, y = .blkV s i)) →
      rk x < rk y := by
    intro x y hxy hx hy
    rcases hx with ⟨sx, ix, rfl⟩ | ⟨sx, ix, rfl⟩ | ⟨sx, ix, rfl⟩ <;>
      rcases hy with ⟨sy, iy, rfl⟩ | ⟨sy, iy, rfl⟩ | ⟨sy, iy, rfl⟩ <;>
      simp only [nonDegPrec] at hxy
    · exact hxy.2
    · dsimp [rk]; exact ix.isLt
  have haux : ∀ (l : List NonDegJob), l.IsChain nonDegPrec →
      (∀ z ∈ l, (∃ s i, z = .blkC s i) ∨ (∃ s i, z = .blkU s i) ∨ (∃ s i, z = .blkV s i)) →
      ∀ x, l.head? = some x → rk x + l.length ≤ 61 := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons a t ih =>
      intro hch_l htop_l x hx
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      cases t with
      | nil =>
        have ha : rk a ≤ 60 := by cases a <;> dsimp [rk] <;> omega
        simp; omega
      | cons b rest =>
        rw [List.isChain_cons_cons] at hch_l
        have hlt := hrk_lt a b hch_l.1 (htop_l a List.mem_cons_self)
          (htop_l b (List.mem_cons_of_mem a List.mem_cons_self))
        have hrec := ih hch_l.2 (fun z hz => htop_l z (List.mem_cons_of_mem a hz)) b rfl
        simp only [List.length_cons] at hrec ⊢
        omega
  cases c with
  | nil => simp
  | cons a t =>
    have := haux (a :: t) hch htop a rfl
    omega

/-- Level-2 uniform partition of `[0, 32768)` into `16384` segments of length `L₂ = 2`. -/
def nonDegP : IntervalPartition ⟨0, 32768⟩ :=
  IntervalPartition.uniform 0 16384 2 (by omega : 0 < 16384)

/-- Combined level-`0, 1` Section 3.2 guess set on `NonDegJob`. -/
def nonDegG : Finset NonDegJob :=
  nonDegGuess 0 ∪ nonDegGuess 1

/-- Top jobs `topJobs nonDegPrec nonDegP nonDegG nonDegOpt univ`. -/
def nonDegJtop : Finset NonDegJob :=
  topJobs nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ

/-- Busy-machine profile from `nonDegG ∪ bottomJobs`. -/
def nonDegBusy (τ : ℕ) : ℕ :=
  #((nonDegG ∪ bottomJobs nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ).filter
    fun u => nonDegOpt u = τ)

/-- Artificial release dates induced by `(nonDegP, nonDegG, nonDegOpt)`. -/
def nonDegRf : NonDegJob → ℕ :=
  releaseDate nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ

/-- Artificial deadlines induced by `(nonDegP, nonDegG, nonDegOpt)`. -/
def nonDegDf : NonDegJob → ℕ :=
  deadline nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ

/-- EDF run on `(nonDegBusy, nonDegJtop, nonDegRf, nonDegDf)` over `[0, 32768)`. -/
def nonDegEdf : Finset NonDegJob × (NonDegJob → ℕ) :=
  edfRun 4 nonDegPrec nonDegBusy nonDegJtop nonDegRf nonDegDf ⟨0, 32768⟩

/-- Equation lemma for `nonDegP`. -/
theorem nonDegP_eq :
    nonDegP = IntervalPartition.uniform 0 16384 2 (by omega : 0 < 16384) := by rfl

/-- Equation lemma for `nonDegG`. -/
theorem nonDegG_eq : nonDegG = nonDegGuess 0 ∪ nonDegGuess 1 := by rfl

/-- Equation lemma for `nonDegJtop`. -/
theorem nonDegJtop_eq :
    nonDegJtop = topJobs nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ := by rfl

/-- Equation lemma for `nonDegBusy`. -/
theorem nonDegBusy_eq (τ : ℕ) :
    nonDegBusy τ =
      #((nonDegG ∪ bottomJobs nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ).filter
        fun u => nonDegOpt u = τ) := by rfl

/-- Equation lemma for `nonDegRf`. -/
theorem nonDegRf_eq :
    nonDegRf = releaseDate nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ := by rfl

/-- Equation lemma for `nonDegDf`. -/
theorem nonDegDf_eq :
    nonDegDf = deadline nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ := by rfl

/-- Equation lemma for `nonDegEdf`. -/
theorem nonDegEdf_eq :
    nonDegEdf = edfRun 4 nonDegPrec nonDegBusy nonDegJtop nonDegRf nonDegDf ⟨0, 32768⟩ := by rfl

/-- Verified properties of the `NonDegJob` witness:
1. `nonDegJtop = literalJTop ... 0` and `literalJTop ... 1 = ∅`.
2. Membership characterization of `nonDegJtop`, non-degeneracy `nonDegRf < nonDegDf`, and `EdfInv`.
3. `nonDegBusy τ = 2` on `[0, 32768)`, exact `nonDegRf`/`nonDegDf`, and `3776` discarded jobs. -/
theorem nonDeg_witness_props :
    nonDegJtop = literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 0 ∧
    literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 1 = ∅ ∧
    (∀ j : NonDegJob, j ∈ nonDegJtop ↔
      (∃ s i, j = .blkC s i) ∨ (∃ s i, j = .blkU s i) ∨ (∃ s i, j = .blkV s i)) ∧
    (∀ j ∈ nonDegJtop, nonDegRf j < nonDegDf j) ∧
    EdfInv 4 nonDegPrec nonDegBusy nonDegJtop nonDegRf nonDegDf 0 32768
      nonDegEdf.1 nonDegEdf.2 ∧
    (∀ τ < 32768, nonDegBusy τ = 2) ∧
    (∀ s : Fin 64,
      (∀ i : Fin 60, nonDegRf (.blkC s i) = 512 * s.val + 2) ∧
      (∀ i : Fin 508, nonDegRf (.blkU s i) = 512 * s.val + 2) ∧
      (∀ i : Fin 448, nonDegRf (.blkV s i) = 512 * s.val + 2)) ∧
    (∀ s : Fin 64,
      (∀ i : Fin 60, nonDegDf (.blkC s i) = 512 * s.val + 510) ∧
      (∀ i : Fin 508, nonDegDf (.blkU s i) = 512 * s.val + 510) ∧
      (∀ i : Fin 448, nonDegDf (.blkV s i) = 512 * s.val + 256)) ∧
    3776 ≤ #(nonDegJtop \ nonDegEdf.1) := by
  have hlen0 : laminarLevelLen 15 7 0 = 2 ^ 15 := by decide
  have hlen1 : laminarLevelLen 15 7 1 = 256 := by decide
  have hmem_G : ∀ j : NonDegJob, j ∈ nonDegG ↔
      (∃ τ, j = .fullSpine τ) ∨ (∃ s τ, j = .blkSpine s τ) := by
    intro j
    simp only [nonDegG, Finset.mem_union, mem_nonDegGuess]
    cases j with
    | fullSpine τ =>
      simp only [nonDegGuessBool, ↓reduceIte, Nat.one_ne_zero, decide_eq_true_eq]
      exact ⟨fun _ => Or.inl ⟨τ, rfl⟩,
        fun _ => by by_cases h : τ.val % 256 = 0 ∨ τ.val % 256 = 255 <;> tauto⟩
    | blkSpine s τ =>
      simp only [nonDegGuessBool, ↓reduceIte, Nat.one_ne_zero, decide_eq_true_eq]
      exact ⟨fun _ => Or.inr ⟨s, τ, rfl⟩,
        fun _ => by by_cases h : τ.val % 256 = 0 ∨ τ.val % 256 = 255 <;> tauto⟩
    | blkC _ _ => simp [nonDegGuessBool]
    | blkU _ _ => simp [nonDegGuessBool]
    | blkV _ _ => simp [nonDegGuessBool]
  have hmem_G0 : ∀ j : NonDegJob, j ∈ nonDegGuess 0 ↔
      (∃ τ : Fin 32768, j = .fullSpine τ ∧ (τ.val % 256 = 0 ∨ τ.val % 256 = 255)) ∨
      (∃ (s : Fin 64) (τ : Fin 512), j = .blkSpine s τ ∧
        (τ.val % 256 = 0 ∨ τ.val % 256 = 255)) := by
    intro j
    rw [mem_nonDegGuess]
    cases j <;> simp [nonDegGuessBool]
  have hnot_forced_L1 : ∀ (s : Fin 64) (j : NonDegJob),
      (∀ a : Fin 32768, ¬ nonDegPrec (.fullSpine a) j) →
      (∀ (s' : Fin 64) (a : Fin 512), nonDegPrec (.blkSpine s' a) j → s' = s ∧ a.val = 0) →
      (∀ b : Fin 32768, ¬ nonDegPrec j (.fullSpine b)) →
      (∀ (s' : Fin 64) (b : Fin 512), nonDegPrec j (.blkSpine s' b) → s' = s ∧ 257 ≤ b.val) →
      ∀ i' < 2 ^ 15 / laminarLevelLen 15 7 1,
        ¬ isForcedInto nonDegPrec ⟨0, 2 ^ 15⟩ (nonDegGuess 0) nonDegOpt j
          (laminarInterval 15 7 1 i') := by
    intro s j hpf hpb hsf hsb i' _ hf
    have hearl : earliestSlot nonDegPrec ⟨0, 2 ^ 15⟩ (nonDegGuess 0) nonDegOpt j ≤
        512 * s.val + 1 := by
      rw [earliestSlot_le_iff]
      refine ⟨Nat.zero_le _, fun g hg hprec => ?_⟩
      cases g with
      | fullSpine a => exact (hpf a hprec).elim
      | blkSpine s' a => rcases hpb s' a hprec with ⟨rfl, ha⟩; simp [nonDegOpt, ha]
      | blkC _ _ => rw [mem_nonDegGuess] at hg; simp [nonDegGuessBool] at hg
      | blkU _ _ => rw [mem_nonDegGuess] at hg; simp [nonDegGuessBool] at hg
      | blkV _ _ => rw [mem_nonDegGuess] at hg; simp [nonDegGuessBool] at hg
    have hlate : 512 * s.val + 511 ≤
        latestSlot nonDegPrec ⟨0, 2 ^ 15⟩ (nonDegGuess 0) nonDegOpt j := by
      rw [le_latestSlot_iff]
      refine ⟨by dsimp; omega, fun g hg hprec => ?_⟩
      cases g with
      | fullSpine b => exact (hsf b hprec).elim
      | blkSpine s' b =>
        rcases hsb s' b hprec with ⟨rfl, hb⟩
        have hb0 : b.val % 256 = 0 ∨ b.val % 256 = 255 := by
          rcases (hmem_G0 _).mp hg with ⟨_, h, _⟩ | ⟨_, _, h, hmod⟩
          · cases h
          · cases h; exact hmod
        have hb511 : b.val = 511 := by have := b.isLt; omega
        dsimp only [nonDegOpt]; omega
      | blkC _ _ => rw [mem_nonDegGuess] at hg; simp [nonDegGuessBool] at hg
      | blkU _ _ => rw [mem_nonDegGuess] at hg; simp [nonDegGuessBool] at hg
      | blkV _ _ => rw [mem_nonDegGuess] at hg; simp [nonDegGuessBool] at hg
    have h1 := hf.2.1; have h2 := hf.2.2
    rw [laminarInterval_lo, hlen1] at h1
    rw [laminarInterval_hi, hlen1] at h2
    omega
  have hmem_lit0 : ∀ j : NonDegJob,
      j ∈ literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 0 ↔
        (∃ s i, j = .blkC s i) ∨ (∃ s i, j = .blkU s i) ∨ (∃ s i, j = .blkV s i) := by
    intro j
    rw [mem_literalJTop]
    have hG0 : (Finset.range 1).biUnion nonDegGuess = nonDegGuess 0 := by simp
    have hGp0 : (Finset.range 0).biUnion nonDegGuess = ∅ := by simp
    have hI0 : laminarInterval 15 7 0 0 = ⟨0, 2 ^ 15⟩ := by
      ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen0] <;> omega
    have hI1 : ∀ i, laminarInterval 15 7 1 i = ⟨i * 256, (i + 1) * 256⟩ := fun i => by
      ext <;> simp only [laminarInterval_lo, laminarInterval_hi, hlen1]
    cases j with
    | fullSpine τ =>
      constructor
      · intro hflex
        rw [hG0] at hflex
        by_cases hmod : τ.val % 256 = 0 ∨ τ.val % 256 = 255
        · exact absurd ((hmem_G0 _).mpr (Or.inl ⟨τ, rfl, hmod⟩)) hflex.2.1
        · exfalso
          refine hflex.2.2.2 (τ.val / 256) (by have := τ.isLt; rw [hlen1]; omega) ?_
          rw [hI1]
          refine ⟨by dsimp; omega, ?_, ?_⟩
          · exact le_earliestSlot_iff.mpr (Or.inr ⟨.fullSpine ⟨τ.val / 256 * 256, by omega⟩,
              (hmem_G0 _).mpr (Or.inl ⟨_, rfl, Or.inl (by dsimp; omega)⟩),
              by simp [nonDegPrec]; omega, by dsimp [nonDegOpt]; omega⟩)
          · exact latestSlot_le_iff.mpr (Or.inr ⟨.fullSpine ⟨τ.val / 256 * 256 + 255, by omega⟩,
              (hmem_G0 _).mpr (Or.inl ⟨_, rfl, Or.inr (by dsimp; omega)⟩),
              by simp [nonDegPrec]; omega, by dsimp [nonDegOpt]; omega⟩)
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    | blkSpine s τ =>
      constructor
      · intro hflex
        rw [hG0] at hflex
        by_cases hmod : τ.val % 256 = 0 ∨ τ.val % 256 = 255
        · exact absurd ((hmem_G0 _).mpr (Or.inr ⟨s, τ, rfl, hmod⟩)) hflex.2.1
        · exfalso
          refine hflex.2.2.2 (2 * s.val + τ.val / 256)
            (by have := s.isLt; have := τ.isLt; rw [hlen1]; omega) ?_
          rw [hI1]
          refine ⟨by dsimp; omega, ?_, ?_⟩
          · exact le_earliestSlot_iff.mpr (Or.inr ⟨.blkSpine s ⟨τ.val / 256 * 256, by omega⟩,
              (hmem_G0 _).mpr (Or.inr ⟨s, _, rfl, Or.inl (by dsimp; omega)⟩),
              by simp [nonDegPrec]; omega, by dsimp [nonDegOpt]; omega⟩)
          · exact latestSlot_le_iff.mpr (Or.inr ⟨.blkSpine s ⟨τ.val / 256 * 256 + 255, by omega⟩,
              (hmem_G0 _).mpr (Or.inr ⟨s, _, rfl, Or.inr (by dsimp; omega)⟩),
              by simp [nonDegPrec]; omega, by dsimp [nonDegOpt]; omega⟩)
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    | blkC s i =>
      refine ⟨fun _ => Or.inl ⟨s, i, rfl⟩, fun _ => ?_⟩
      rw [hG0, hGp0]
      refine ⟨by rw [hlen0]; omega, by rw [mem_nonDegGuess]; simp [nonDegGuessBool],
        ⟨0, by rw [hlen0]; omega, by rw [hI0]; exact ⟨by positivity, Nat.zero_le _,
          latestSlot_le_iff.mpr (Or.inl le_rfl)⟩⟩,
        hnot_forced_L1 s _ (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
          (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩)⟩
    | blkU s i =>
      refine ⟨fun _ => Or.inr (Or.inl ⟨s, i, rfl⟩), fun _ => ?_⟩
      rw [hG0, hGp0]
      refine ⟨by rw [hlen0]; omega, by rw [mem_nonDegGuess]; simp [nonDegGuessBool],
        ⟨0, by rw [hlen0]; omega, by rw [hI0]; exact ⟨by positivity, Nat.zero_le _,
          latestSlot_le_iff.mpr (Or.inl le_rfl)⟩⟩,
        hnot_forced_L1 s _ (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
          (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩)⟩
    | blkV s i =>
      refine ⟨fun _ => Or.inr (Or.inr ⟨s, i, rfl⟩), fun _ => ?_⟩
      rw [hG0, hGp0]
      refine ⟨by rw [hlen0]; omega, by rw [mem_nonDegGuess]; simp [nonDegGuessBool],
        ⟨0, by rw [hlen0]; omega, by rw [hI0]; exact ⟨by positivity, Nat.zero_le _,
          latestSlot_le_iff.mpr (Or.inl le_rfl)⟩⟩,
        hnot_forced_L1 s _ (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
          (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2⟩)⟩
  have hlit1_empty : literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hflex := mem_literalJTop.mp hj
    have hGprev : (Finset.range 1).biUnion nonDegGuess = nonDegGuess 0 := by simp
    have hGcum : (Finset.range 2).biUnion nonDegGuess = nonDegG := by
      rw [show (Finset.range 2) = {0, 1} by decide, Finset.biUnion_insert,
        Finset.singleton_biUnion, nonDegG]
    rw [hGprev, hGcum] at hflex
    cases j with
    | fullSpine τ => exact hflex.2.1 ((hmem_G _).mpr (Or.inl ⟨τ, rfl⟩))
    | blkSpine s τ => exact hflex.2.1 ((hmem_G _).mpr (Or.inr ⟨s, τ, rfl⟩))
    | blkC s i =>
      obtain ⟨i', hi', hf⟩ := hflex.2.2.1
      exact hnot_forced_L1 s (.blkC s i) (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
        (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩) i' hi' hf
    | blkU s i =>
      obtain ⟨i', hi', hf⟩ := hflex.2.2.1
      exact hnot_forced_L1 s (.blkU s i) (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
        (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩) i' hi' hf
    | blkV s i =>
      obtain ⟨i', hi', hf⟩ := hflex.2.2.1
      exact hnot_forced_L1 s (.blkV s i) (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
        (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2⟩) i' hi' hf
  have hnot_forced_blk : ∀ (s : Fin 64) (j : NonDegJob),
      j ∉ nonDegG →
      (∀ a : Fin 32768, ¬ nonDegPrec (.fullSpine a) j) →
      (∀ (s' : Fin 64) (a : Fin 512), nonDegPrec (.blkSpine s' a) j → s' = s ∧ a.val = 0) →
      (∀ b : Fin 32768, ¬ nonDegPrec j (.fullSpine b)) →
      (∀ (s' : Fin 64) (b : Fin 512), nonDegPrec j (.blkSpine s' b) → s' = s ∧ 257 ≤ b.val) →
      (j ∈ Finset.univ ∧ j ∉ nonDegG) ∧
      ¬ ((j ∈ Finset.univ ∧ j ∉ nonDegG) ∧
          ∃ idx : Fin nonDegP.numSegs,
            isForcedInto nonDegPrec ⟨0, 0 + 16384 * 2⟩ nonDegG nonDegOpt j (nonDegP.seg idx)) := by
    intro s j hng hpf hpb hsf hsb
    refine ⟨⟨Finset.mem_univ _, hng⟩, fun ⟨_, idx, hf⟩ => ?_⟩
    have he : earliestSlot nonDegPrec ⟨0, 0 + 16384 * 2⟩ nonDegG nonDegOpt j ≤
        512 * s.val + 1 := by
      rw [earliestSlot_le_iff]
      refine ⟨Nat.zero_le _, fun g hg hprec => ?_⟩
      rcases (hmem_G g).mp hg with ⟨a, rfl⟩ | ⟨s', a, rfl⟩
      · exact (hpf a hprec).elim
      · rcases hpb s' a hprec with ⟨rfl, ha⟩; simp [nonDegOpt, ha]
    have hl : 512 * s.val + 257 ≤
        latestSlot nonDegPrec ⟨0, 0 + 16384 * 2⟩ nonDegG nonDegOpt j := by
      rw [le_latestSlot_iff]
      refine ⟨by dsimp; omega, fun g hg hprec => ?_⟩
      rcases (hmem_G g).mp hg with ⟨b, rfl⟩ | ⟨s', b, rfl⟩
      · exact (hsf b hprec).elim
      · rcases hsb s' b hprec with ⟨rfl, hb⟩; dsimp only [nonDegOpt]; omega
    have hseg : nonDegP.seg idx = ⟨idx.val * 2, (idx.val + 1) * 2⟩ := by
      rcases idx with ⟨k, hk⟩
      simp [nonDegP]
    rw [hseg] at hf
    have h1 := hf.2.1; have h2 := hf.2.2
    dsimp only [TimeInterval.lo, TimeInterval.hi] at h1 h2; omega
  have hmem_Jtop : ∀ j : NonDegJob, j ∈ nonDegJtop ↔
      (∃ s i, j = .blkC s i) ∨ (∃ s i, j = .blkU s i) ∨ (∃ s i, j = .blkV s i) := by
    intro j
    rw [nonDegJtop, mem_topJobs, Finset.mem_sdiff, mem_bottomJobs, Finset.mem_sdiff]
    cases j with
    | fullSpine τ =>
      exact ⟨fun ⟨⟨_, hng⟩, _⟩ => absurd ((hmem_G _).mpr (Or.inl ⟨τ, rfl⟩)) hng,
        by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h⟩
    | blkSpine s τ =>
      exact ⟨fun ⟨⟨_, hng⟩, _⟩ => absurd ((hmem_G _).mpr (Or.inr ⟨s, τ, rfl⟩)) hng,
        by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h⟩
    | blkC s i =>
      exact ⟨fun _ => Or.inl ⟨s, i, rfl⟩, fun _ =>
        hnot_forced_blk s _ (by simp [nonDegG, mem_nonDegGuess, nonDegGuessBool])
          (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩)⟩
    | blkU s i =>
      exact ⟨fun _ => Or.inr (Or.inl ⟨s, i, rfl⟩), fun _ =>
        hnot_forced_blk s _ (by simp [nonDegG, mem_nonDegGuess, nonDegGuessBool])
          (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩)⟩
    | blkV s i =>
      exact ⟨fun _ => Or.inr (Or.inr ⟨s, i, rfl⟩), fun _ =>
        hnot_forced_blk s _ (by simp [nonDegG, mem_nonDegGuess, nonDegGuessBool])
          (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2⟩)⟩
  have hJtop_lit0 : nonDegJtop = literalJTop nonDegPrec 15 7 nonDegGuess nonDegOpt 0 := by
    ext j; rw [hmem_Jtop, hmem_lit0]
  let baseJobs := nonDegG ∪ bottomJobs nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ
  have hmem_base : ∀ j : NonDegJob, j ∈ baseJobs ↔
      (∃ τ, j = .fullSpine τ) ∨ (∃ s τ, j = .blkSpine s τ) := by
    intro j
    have hcomp : j ∈ baseJobs ↔ j ∉ nonDegJtop := by
      constructor
      · intro hb ht
        obtain ⟨h1, h2⟩ := mem_topJobs.mp ht
        rcases Finset.mem_union.mp hb with hg | hbot
        · exact (Finset.mem_sdiff.mp h1).2 hg
        · exact h2 hbot
      · intro hnt
        by_cases hg : j ∈ nonDegG
        · exact Finset.mem_union_left _ hg
        · by_cases hbot : j ∈ bottomJobs nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ
          · exact Finset.mem_union_right _ hbot
          · exact absurd (mem_topJobs.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hg⟩, hbot⟩) hnt
    rw [hcomp, hmem_Jtop]
    cases j <;> simp
  have hopt_on : IsFeasibleOn 4 nonDegPrec ⟨0, 0 + 16384 * 2⟩ Finset.univ nonDegOpt :=
    isFeasibleOn_of_isFeasible isFeasible_nonDegOpt.1
      (by rw [makespan_unit_le_iff]; intro j; cases j <;> dsimp only [nonDegOpt] <;>
        (try split_ifs) <;> omega)
      Finset.univ
  have hval : IsValidGuess 4 nonDegPrec ⟨0, 0 + 16384 * 2⟩ nonDegG nonDegOpt Finset.univ := by
    refine ⟨⟨fun g _ => hopt_on.slot_mem g (Finset.mem_univ g),
      fun u _ v _ huv => hopt_on.prec_le u (Finset.mem_univ u) v (Finset.mem_univ v) huv,
      fun τ => (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_univ _))).trans (hopt_on.card_le τ)⟩, fun j _ => ?_⟩
    have hwin := earliestSlot_le_and_lt_latestSlot hopt_on (Finset.subset_univ nonDegG)
      (fun _ _ => rfl) (Finset.mem_univ j)
    omega
  have hbusy_eq : ∀ τ < 32768, nonDegBusy τ = 2 := by
    intro τ hτ
    have hdm : 512 * (τ / 512) + τ % 512 = τ := Nat.div_add_mod τ 512
    have hset : (baseJobs.filter fun u => nonDegOpt u = τ) =
        {.fullSpine ⟨τ, hτ⟩,
         .blkSpine ⟨τ / 512, by omega⟩ ⟨τ % 512, Nat.mod_lt τ (by omega)⟩} := by
      ext u
      simp only [Finset.mem_filter, hmem_base, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, rfl⟩ | ⟨s, a, rfl⟩, hEq⟩
        · exact Or.inl (congrArg NonDegJob.fullSpine
            (Fin.ext (by dsimp only [nonDegOpt] at hEq ⊢; exact hEq)))
        · right
          have hs_lt := s.isLt; have ha_lt := a.isLt
          dsimp only [nonDegOpt] at hEq
          exact congrArg₂ NonDegJob.blkSpine
            (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl ⟨_, rfl⟩, rfl⟩
        · exact ⟨Or.inr ⟨_, _, rfl⟩, by dsimp [nonDegOpt]; omega⟩
    have hbase : nonDegG ∪ bottomJobs nonDegPrec nonDegP nonDegG nonDegOpt Finset.univ =
        baseJobs := rfl
    rw [nonDegBusy, hbase, hset, Finset.card_pair (by intro h; cases h)]
  have hbusy_le : ∀ τ, nonDegBusy τ ≤ 4 := fun τ =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (hopt_on.card_le τ)
  have hseg_blkS : ∀ (s : Fin 64) (τ : Fin 512),
      nonDegP.seg (fixedSegIdx nonDegPrec nonDegP nonDegG nonDegOpt (.blkSpine s τ)) =
        ⟨(256 * s.val + τ.val / 2) * 2, (256 * s.val + τ.val / 2 + 1) * 2⟩ := by
    intro s τ
    have hmem : NonDegJob.blkSpine s τ ∈ baseJobs := (hmem_base _).mpr (Or.inr ⟨s, τ, rfl⟩)
    have hopt_s := opt_mem_fixedSeg (Finset.subset_univ nonDegG) (fun _ _ => rfl)
      hopt_on hval hmem
    have hidx : fixedSegIdx nonDegPrec nonDegP nonDegG nonDegOpt (.blkSpine s τ) =
        ⟨256 * s.val + τ.val / 2, by
          dsimp only [nonDegP]; rw [IntervalPartition.numSegs_uniform]; omega⟩ := by
      have hu : (⟨0, 0 + 16384 * 2⟩ : TimeInterval).contains (nonDegOpt (.blkSpine s τ)) :=
        hopt_on.slot_mem _ (Finset.mem_univ _)
      refine (nonDegP.existsUnique_seg_contains hu).unique hopt_s ?_
      dsimp only [nonDegP]
      rw [IntervalPartition.seg_uniform, TimeInterval.contains_iff]
      simp only [nonDegOpt]
      omega
    rw [hidx]; dsimp only [nonDegP]; rw [IntervalPartition.seg_uniform]
    ext <;> dsimp <;> omega
  have hrf_top : ∀ s : Fin 64,
      (∀ i : Fin 60, nonDegRf (.blkC s i) = 512 * s.val + 2) ∧
      (∀ i : Fin 508, nonDegRf (.blkU s i) = 512 * s.val + 2) ∧
      (∀ i : Fin 448, nonDegRf (.blkV s i) = 512 * s.val + 2) := by
    intro s
    have hrf_of : ∀ j : NonDegJob,
        (∀ a : Fin 32768, ¬ nonDegPrec (.fullSpine a) j) →
        (∀ (s' : Fin 64) (a : Fin 512), nonDegPrec (.blkSpine s' a) j ↔ s' = s ∧ a.val = 0) →
        nonDegRf j = 512 * s.val + 2 := by
      intro j hpf hpb
      refine le_antisymm ?_ ?_
      · rw [nonDegRf, releaseDate_le_iff]
        refine ⟨Nat.zero_le _, fun u hu hprec => ?_⟩
        rcases (hmem_base u).mp hu with ⟨a, rfl⟩ | ⟨s', a, rfl⟩
        · exact (hpf a hprec).elim
        · rcases (hpb s' a).mp hprec with ⟨rfl, ha⟩
          rw [hseg_blkS s' a]; dsimp only [TimeInterval.hi]; omega
      · by_contra hlt
        push Not at hlt
        have hle := releaseDate_le_iff.mp (le_rfl : nonDegRf j ≤ nonDegRf j)
        have hmem0 : NonDegJob.blkSpine s ⟨0, by omega⟩ ∈ baseJobs :=
          (hmem_base _).mpr (Or.inr ⟨s, ⟨0, by omega⟩, rfl⟩)
        have hhi := hle.2 _ hmem0 ((hpb s ⟨0, by omega⟩).mpr ⟨rfl, rfl⟩)
        rw [hseg_blkS s ⟨0, by omega⟩] at hhi
        dsimp only [TimeInterval.hi] at hhi; omega
    exact ⟨fun i => hrf_of (.blkC s i) (fun _ h => h) (fun _ _ => Iff.rfl),
           fun i => hrf_of (.blkU s i) (fun _ h => h) (fun _ _ => Iff.rfl),
           fun i => hrf_of (.blkV s i) (fun _ h => h) (fun _ _ => Iff.rfl)⟩
  have hdf_top : ∀ s : Fin 64,
      (∀ i : Fin 60, nonDegDf (.blkC s i) = 512 * s.val + 510) ∧
      (∀ i : Fin 508, nonDegDf (.blkU s i) = 512 * s.val + 510) ∧
      (∀ i : Fin 448, nonDegDf (.blkV s i) = 512 * s.val + 256) := by
    intro s
    have hdf_of : ∀ (j : NonDegJob) (dval : ℕ) (b₀ : Fin 512),
        nonDegPrec j (.blkSpine s b₀) →
        (256 * s.val + b₀.val / 2) * 2 = dval →
        dval ≤ 32768 →
        (∀ a : Fin 32768, ¬ nonDegPrec j (.fullSpine a)) →
        (∀ (s' : Fin 64) (a : Fin 512), nonDegPrec j (.blkSpine s' a) →
          dval ≤ (256 * s'.val + a.val / 2) * 2) →
        nonDegDf j = dval := by
      intro j dval b₀ hprec₀ hlo₀ hdle hsf hsb
      refine le_antisymm ?_ ?_
      · by_contra hgt
        push Not at hgt
        have hge := le_deadline_iff.mp (le_rfl : nonDegDf j ≤ nonDegDf j)
        have hle := hge.2 (.blkSpine s b₀) ((hmem_base _).mpr (Or.inr ⟨s, b₀, rfl⟩)) hprec₀
        rw [hseg_blkS] at hle
        dsimp only [TimeInterval.lo] at hle; omega
      · rw [nonDegDf, le_deadline_iff]
        refine ⟨show dval ≤ 0 + 16384 * 2 by omega, fun w hw hprec => ?_⟩
        rcases (hmem_base w).mp hw with ⟨a, rfl⟩ | ⟨s', a, rfl⟩
        · exact (hsf a hprec).elim
        · rw [hseg_blkS]; exact hsb s' a hprec
    exact ⟨fun i => hdf_of (.blkC s i) (512 * s.val + 510) ⟨511, by omega⟩ ⟨rfl, rfl⟩
             (by dsimp only; omega) (by omega) (fun _ h => h)
             (fun _ _ ⟨h1, h2⟩ => by subst h1; omega),
           fun i => hdf_of (.blkU s i) (512 * s.val + 510) ⟨511, by omega⟩ ⟨rfl, rfl⟩
             (by dsimp only; omega) (by omega) (fun _ h => h)
             (fun _ _ ⟨h1, h2⟩ => by subst h1; omega),
           fun i => hdf_of (.blkV s i) (512 * s.val + 256) ⟨257, by omega⟩ ⟨rfl, by dsimp; omega⟩
             (by dsimp only; omega) (by omega) (fun _ h => h)
             (fun _ _ ⟨h1, h2⟩ => by subst h1; omega)⟩
  have hnondeg : ∀ j ∈ nonDegJtop, nonDegRf j < nonDegDf j := by
    intro j hj
    rcases (hmem_Jtop j).mp hj with ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩
    · rw [(hrf_top s).1 i, (hdf_top s).1 i]; omega
    · rw [(hrf_top s).2.1 i, (hdf_top s).2.1 i]; omega
    · rw [(hrf_top s).2.2 i, (hdf_top s).2.2 i]; omega
  have hinv := edfRun_inv (m := 4) (prec := nonDegPrec) hbusy_le (topSet := nonDegJtop)
    (r := nonDegRf) (d := nonDegDf) (I := ⟨0, 32768⟩) (Nat.zero_le 32768)
  change EdfInv 4 nonDegPrec nonDegBusy nonDegJtop nonDegRf nonDegDf 0 32768
    nonDegEdf.1 nonDegEdf.2 at hinv
  let blkTop : Fin 64 → Finset NonDegJob := fun s =>
    ((Finset.univ : Finset (Fin 60)).image (NonDegJob.blkC s)) ∪
    ((Finset.univ : Finset (Fin 508)).image (NonDegJob.blkU s)) ∪
    ((Finset.univ : Finset (Fin 448)).image (NonDegJob.blkV s))
  have hblk_sub : ∀ s : Fin 64, blkTop s ⊆ nonDegJtop := by
    intro s j hj
    rw [hmem_Jtop]
    simp only [blkTop, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hj
    rcases hj with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Or.inl ⟨s, i, rfl⟩
    · exact Or.inr (Or.inl ⟨s, i, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, i, rfl⟩)
  have hblk_card : ∀ s : Fin 64, #(blkTop s) = 1016 := by
    intro s
    have hd1 : Disjoint ((Finset.univ : Finset (Fin 60)).image (NonDegJob.blkC s))
        ((Finset.univ : Finset (Fin 508)).image (NonDegJob.blkU s)) := by
      rw [Finset.disjoint_left]; intro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    have hd2 : Disjoint (((Finset.univ : Finset (Fin 60)).image (NonDegJob.blkC s)) ∪
        ((Finset.univ : Finset (Fin 508)).image (NonDegJob.blkU s)))
        ((Finset.univ : Finset (Fin 448)).image (NonDegJob.blkV s)) := by
      rw [Finset.disjoint_left]; intro _ h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1 <;>
        rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩ <;> cases h
    dsimp only [blkTop]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    simp
  have hblk_disc : ∀ s : Fin 64, 59 ≤ #(blkTop s \ nonDegEdf.1) := by
    intro s
    by_cases hC59 : NonDegJob.blkC s ⟨59, by omega⟩ ∈ nonDegEdf.1
    · have hCall : ∀ k (hk : k < 60), NonDegJob.blkC s ⟨k, hk⟩ ∈ nonDegEdf.1 := by
        intro k hk
        by_cases hkeq : k = 59
        · subst hkeq; exact hC59
        · have hprec : nonDegPrec (.blkC s ⟨k, hk⟩) (.blkC s ⟨59, by omega⟩) := by
            simp [nonDegPrec]; omega
          rcases hinv.pred_done _ ((hmem_Jtop _).mpr (Or.inl ⟨s, _, rfl⟩)) _ hC59 hprec with
            ⟨hm, _⟩ | hd
          · exact hm
          · have hrg := (hinv.slot_range _ hC59).2.2.2
            rw [(hdf_top s).1 ⟨k, hk⟩] at hd
            rw [(hdf_top s).1 ⟨59, by omega⟩] at hrg
            omega
      have hCmono : ∀ (a b : Fin 60), a.val < b.val →
          nonDegEdf.2 (.blkC s a) < nonDegEdf.2 (.blkC s b) := fun a b hab => by
        have hstep := hinv.prec_le (hCall a.val a.isLt) (hCall b.val b.isLt)
          (by simp [nonDegPrec, hab])
        simp only [Fin.eta] at hstep
        omega
      let W : Finset ℕ := Finset.Ico (512 * s.val + 2) (512 * s.val + 510)
      let S59 : Finset ℕ := (Finset.Ico 1 60).image fun k =>
        if hk : k < 60 then nonDegEdf.2 (.blkC s ⟨k, hk⟩) else 0
      have hS59_sub : S59 ⊆ W := by
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hτ
        have hklt : k < 60 := (Finset.mem_Ico.mp hk).2
        simp only [hklt, ↓reduceDIte]
        have hrg := hinv.slot_range _ (hCall k hklt)
        rw [(hrf_top s).1 ⟨k, hklt⟩, (hdf_top s).1 ⟨k, hklt⟩] at hrg
        exact Finset.mem_Ico.mpr ⟨hrg.2.2.1, hrg.2.2.2⟩
      have hS59_card : #S59 = 59 := by
        have hinj : Set.InjOn (fun k => if hk : k < 60 then nonDegEdf.2 (.blkC s ⟨k, hk⟩) else 0)
            ((Finset.Ico 1 60 : Finset ℕ) : Set ℕ) := by
          intro a ha b hb heq
          have ha' := (Finset.mem_Ico.mp ha).2
          have hb' := (Finset.mem_Ico.mp hb).2
          simp only [ha', hb', ↓reduceDIte] at heq
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd heq (ne_of_lt (hCmono ⟨a, ha'⟩ ⟨b, hb'⟩ hlt))
          · rfl
          · exact absurd heq.symm (ne_of_lt (hCmono ⟨b, hb'⟩ ⟨a, ha'⟩ hgt))
        rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
      have hS59_le1 : ∀ τ ∈ S59, #((blkTop s ∩ nonDegEdf.1).filter fun j =>
          nonDegEdf.2 j = τ) ≤ 1 := by
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hτ
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk60 : k < 60 := (Finset.mem_Ico.mp hk).2
        simp only [hk60, ↓reduceDIte]
        have hsub1 : ((blkTop s ∩ nonDegEdf.1).filter fun j =>
            nonDegEdf.2 j = nonDegEdf.2 (.blkC s ⟨k, hk60⟩)) ⊆ {.blkC s ⟨k, hk60⟩} := by
          intro j hj
          rw [Finset.mem_singleton]
          obtain ⟨hjBI, hjSlot⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjB, hjE⟩ := Finset.mem_inter.mp hjBI
          simp only [blkTop, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hjB
          rcases hjB with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
          · rcases lt_trichotomy i.val k with hlt | heq | hgt
            · exact absurd hjSlot (ne_of_lt (hCmono i ⟨k, hk60⟩ hlt))
            · exact congrArg (NonDegJob.blkC s) (Fin.ext heq)
            · exact absurd hjSlot.symm (ne_of_lt (hCmono ⟨k, hk60⟩ i hgt))
          · have hlt := hinv.prec_le (hCall k hk60) hjE (by simp [nonDegPrec])
            omega
          · have hτ0_lt : nonDegEdf.2 (.blkC s ⟨0, by omega⟩) <
                nonDegEdf.2 (.blkC s ⟨k, hk60⟩) :=
              hCmono ⟨0, by omega⟩ ⟨k, hk60⟩ (by dsimp only; omega)
            have hrgV := hinv.slot_range _ hjE
            rw [(hrf_top s).2.2 i, (hdf_top s).2.2 i] at hrgV
            have hrg0 := hinv.slot_range _ (hCall 0 (by omega))
            rw [(hrf_top s).1 ⟨0, by omega⟩, (hdf_top s).1 ⟨0, by omega⟩] at hrg0
            have hpr := hinv.priority (nonDegEdf.2 (.blkC s ⟨0, by omega⟩)) hrg0.1 hrg0.2.1
              (.blkV s i) ((hmem_Jtop _).mpr (Or.inr (Or.inr ⟨s, i, rfl⟩)))
              (Or.inr (by omega)) (by rw [(hrf_top s).2.2 i]; omega)
              (by rw [(hdf_top s).2.2 i]; omega) (fun u hu hprec => by
                rcases (hmem_Jtop u).mp hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                  simp [nonDegPrec] at hprec)
            have hssub : (nonDegEdf.1.filter fun x =>
                nonDegEdf.2 x = nonDegEdf.2 (.blkC s ⟨0, by omega⟩) ∧
                  nonDegDf x ≤ nonDegDf (.blkV s i)) ⊂
                (nonDegEdf.1.filter fun x =>
                  nonDegEdf.2 x = nonDegEdf.2 (.blkC s ⟨0, by omega⟩)) := by
              rw [Finset.ssubset_iff_of_subset (fun x hx => by
                rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)]
              refine ⟨.blkC s ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨hCall 0 (by omega), rfl⟩, ?_⟩
              rw [Finset.mem_filter]
              intro hmem
              have hle := hmem.2.2
              rw [(hdf_top s).1 ⟨0, by omega⟩, (hdf_top s).2.2 i] at hle
              omega
            have hstrict := Finset.card_lt_card hssub
            have hcap := hinv.cap_le (nonDegEdf.2 (.blkC s ⟨0, by omega⟩))
            omega
        exact (Finset.card_le_card hsub1).trans (by simp)
      have hcard_inter : #(blkTop s ∩ nonDegEdf.1) =
          ∑ τ ∈ W, #((blkTop s ∩ nonDegEdf.1).filter fun j => nonDegEdf.2 j = τ) := by
        rw [← Finset.card_biUnion]
        · refine congrArg Finset.card ?_; ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨hjB, hjE⟩
            have hrg := hinv.slot_range j hjE
            have hW : nonDegEdf.2 j ∈ W := by
              simp only [blkTop, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and] at hjB
              rcases hjB with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
              · rw [(hrf_top s).1 i, (hdf_top s).1 i] at hrg
                exact Finset.mem_Ico.mpr ⟨hrg.2.2.1, hrg.2.2.2⟩
              · rw [(hrf_top s).2.1 i, (hdf_top s).2.1 i] at hrg
                exact Finset.mem_Ico.mpr ⟨hrg.2.2.1, hrg.2.2.2⟩
              · rw [(hrf_top s).2.2 i, (hdf_top s).2.2 i] at hrg
                exact Finset.mem_Ico.mpr ⟨hrg.2.2.1, by omega⟩
            exact ⟨nonDegEdf.2 j, hW, ⟨hjB, hjE⟩, rfl⟩
          · rintro ⟨_, _, hj, _⟩; exact hj
        · intro τ₁ _ τ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro j h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hW_le2 : ∀ τ ∈ W, #((blkTop s ∩ nonDegEdf.1).filter fun j =>
          nonDegEdf.2 j = τ) ≤ 2 := by
        intro τ hτ
        have hτ_lt : τ < 32768 := by have := (Finset.mem_Ico.mp hτ).2; omega
        have hb2 := hbusy_eq τ hτ_lt
        have hcap := hinv.cap_le τ
        have hsub : ((blkTop s ∩ nonDegEdf.1).filter fun j => nonDegEdf.2 j = τ) ⊆
            (nonDegEdf.1.filter fun j => nonDegEdf.2 j = τ) :=
          Finset.filter_subset_filter _ Finset.inter_subset_right
        have := Finset.card_le_card hsub
        omega
      have hsum_le : #(blkTop s ∩ nonDegEdf.1) ≤ 957 := by
        rw [hcard_inter, ← Finset.sum_sdiff hS59_sub]
        have h1 : ∑ τ ∈ S59, #((blkTop s ∩ nonDegEdf.1).filter fun j =>
            nonDegEdf.2 j = τ) ≤ 59 := by
          calc _ ≤ ∑ _τ ∈ S59, 1 := Finset.sum_le_sum hS59_le1
            _ = #S59 := by simp
            _ = 59 := hS59_card
        have h2 : ∑ τ ∈ W \ S59, #((blkTop s ∩ nonDegEdf.1).filter fun j =>
            nonDegEdf.2 j = τ) ≤ 898 := by
          have hcW : #(W \ S59) = 449 := by
            rw [Finset.card_sdiff_of_subset hS59_sub, hS59_card]
            dsimp only [W]; rw [Nat.card_Ico]; omega
          calc _ ≤ ∑ _τ ∈ W \ S59, 2 :=
                Finset.sum_le_sum fun τ hτ => hW_le2 τ (Finset.mem_sdiff.mp hτ).1
            _ = #(W \ S59) * 2 := by simp
            _ = 898 := by rw [hcW]
        omega
      have hsdiff : #(blkTop s \ nonDegEdf.1) = #(blkTop s) - #(blkTop s ∩ nonDegEdf.1) := by
        have h := Finset.card_sdiff_add_card_inter (blkTop s) nonDegEdf.1
        omega
      rw [hsdiff, hblk_card s]
      omega
    · have hU_disc : (Finset.univ : Finset (Fin 508)).image (NonDegJob.blkU s) ⊆
          blkTop s \ nonDegEdf.1 := by
        intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        refine Finset.mem_sdiff.mpr ⟨?_, fun hjE => ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
        · rcases hinv.pred_done _ ((hmem_Jtop _).mpr (Or.inl ⟨s, ⟨59, by omega⟩, rfl⟩))
              _ hjE (by simp [nonDegPrec]) with ⟨hm, _⟩ | hd
          · exact hC59 hm
          · have hrg := (hinv.slot_range _ hjE).2.2.2
            rw [(hdf_top s).1 ⟨59, by omega⟩] at hd
            rw [(hdf_top s).2.1 i] at hrg
            omega
      have hU_card : #((Finset.univ : Finset (Fin 508)).image (NonDegJob.blkU s)) = 508 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
        simp
      have := Finset.card_le_card hU_disc
      omega
  have hdisc_tot : 3776 ≤ #(nonDegJtop \ nonDegEdf.1) := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 64)) : Set (Fin 64))
        (fun s => blkTop s \ nonDegEdf.1) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j h1 h2
      have h1' := (Finset.mem_sdiff.mp h1).1
      have h2' := (Finset.mem_sdiff.mp h2).1
      simp only [blkTop, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1' h2'
      rcases h1' with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
        rcases h2' with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> cases h <;> exact hne rfl
    have hsub_all : (Finset.univ.biUnion fun s : Fin 64 => blkTop s \ nonDegEdf.1) ⊆
        nonDegJtop \ nonDegEdf.1 := by
      intro j hj
      obtain ⟨s, _, hjs⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨hjB, hjN⟩ := Finset.mem_sdiff.mp hjs
      exact Finset.mem_sdiff.mpr ⟨hblk_sub s hjB, hjN⟩
    calc 3776 = ∑ _s : Fin 64, 59 := by simp
      _ ≤ ∑ s : Fin 64, #(blkTop s \ nonDegEdf.1) := Finset.sum_le_sum fun s _ => hblk_disc s
      _ = #(Finset.univ.biUnion fun s : Fin 64 => blkTop s \ nonDegEdf.1) :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ #(nonDegJtop \ nonDegEdf.1) := Finset.card_le_card hsub_all
  exact ⟨hJtop_lit0, hlit1_empty, hmem_Jtop, hnondeg, hinv, hbusy_eq, hrf_top, hdf_top, hdisc_tot⟩

end Papers.arxiv_2501_09091
