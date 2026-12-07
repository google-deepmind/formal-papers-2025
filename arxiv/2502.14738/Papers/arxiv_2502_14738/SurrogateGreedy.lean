module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Shreyas Sundaram, Mahsa
   Ghasemi, "Robust Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2502.14738 (v2), https://arxiv.org/abs/2502.14738. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.Resilient
public import Papers.arxiv_2502_14738.SurrogateCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Submodular Greedy Selection and Approximation Guarantees for M-RMPIS

This module formalizes Section 4.2 of Jayanth Bhargav, Shreyas Sundaram, and Mahsa Ghasemi,
*"Robust Information Selection for Hypothesis Testing with Misclassification Penalties"*,
`arXiv:2502.14738v2`:

* Algorithm 2 (`\label{algorithm:alg2}`, `main.tex:553–578`): explicit two-while-loop trajectories
  `(A₁, R₁, A₂, R₂)` (`IsAlg2Stage1Trace`, `IsAlg2Stage2Trace`, `IsMrmpisAlg2Run`), equivalence
  with `Optimization.IsResilientGreedyRun`, and canonical output `mrmpisRobustGreedySet`.
* Theorem 3 (`\label{thm:surr_opt}`, `main.tex:658–666`): worst-case approximation guarantees
  (`thm_surr_opt`, `thm_surr_opt_mrmpisRobustGreedySet`, `thm_surr_opt_worstCase`), raw-fraction
  positive-curvature form (`thm_surr_opt_pos_curv`), and repaired closed-form corollary
  (`thm_surr_opt_repaired_curv`).
* Note on `h(K, A)` (`main.tex:658, 668–669`) and Remark 3 (`\label{remark:robust_submod}`,
  `main.tex:670–673`): bounds/monotonicity of `Optimization.resilientBalanceFactor`, counterexample
  refuting the unshifted `2 / (K + 2)` minimum and strict-decrease claims
  (`counterexample_resilientBalanceFactor_note`), unit-curvature specialization
  (`remark_robust_submod_curv_one`), oblivious-greedy comparison with `γ = 1`
  (`remark_robust_submod_alg1_on_mrmpis`), and concrete `Fin 3` witness
  (`exists_nontrivial_mrmpis_robust_greedy_guarantee`).

## Formalization Notes Summary

Section 4.2 (`main.tex:668`) states that `h(K, A) = max (1 / (1 + A)) (1 / (K - A))` attains
minimum `2 / (K + 2)` at `A = K / 2`, decreases on `0 ≤ A ≤ K / 2`, and increases on
`K / 2 + 1 ≤ A < K`. Because `(1 + A) + (K - A) = K + 1`, the sharp lower bound is `2 / (K + 1)`
(`two_div_add_two_lt_resilientBalanceFactor`), and `counterexample_resilientBalanceFactor_note`
verifies `(K, A) = (4, 2)` (`2 / (4 + 2) = 1 / 3 < 1 / 2 = h(4, 2)`), `h(4, 1) = 1 / 2 = h(4, 2)`,
and odd-`K` behavior at `K = 5` (`h(5, 2) = 1 / 3 < 1 / 2 = h(5, 3)`).

All declarations rely exclusively on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_14738

open scoped BigOperators

/-! ### 1. Algorithm 2: Two-While-Loop Semantics and Equivalence -/

section Algorithm2

variable {ι : Type*} [DecidableEq ι]

private lemma sdiff_nonempty_of_card_lt {U S : Finset ι} (h : S.card < U.card) :
    (U \ S).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega

private noncomputable def extendGreedySeq (score : ι → ℝ) (U : Finset ι) (m : ℕ)
    (pref : ℕ → Finset ι) : ℕ → Finset ι
  | 0 => ∅
  | t + 1 => if t < m then pref (t + 1)
    else greedyPoolStep (fun y _ ↦ score y)
      (U \ extendGreedySeq score U m pref t) (extendGreedySeq score U m pref t)

private lemma extendGreedySeq_spec (score : ι → ℝ) {U : Finset ι} {m : ℕ} {pref : ℕ → Finset ι}
    (h0 : pref 0 = ∅) (hmono_p : ∀ t < m, pref t ⊆ pref (t + 1))
    (hsub_p : ∀ t ≤ m, pref t ⊆ U ∧ (pref t).card = t) :
    let R := extendGreedySeq score U m pref
    (∀ t ≤ m, R t = pref t) ∧ Monotone R ∧ (∀ t, R t ⊆ U) ∧
      (∀ t ≤ U.card, (R t).card = t) ∧ R U.card = U ∧
      (∀ t, m ≤ t → t < U.card → ∃ x ∈ U \ R t,
        R (t + 1) = insert x (R t) ∧ ∀ y ∈ U \ R t, score y ≤ score x) := by
  dsimp only; set R := extendGreedySeq score U m pref
  have heq_p : ∀ t ≤ m, R t = pref t := fun t ht ↦ by
    induction t with
    | zero => exact h0.symm
    | succ s _ =>
      dsimp only [R]; rw [extendGreedySeq]
      exact ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_of_succ_le ht)).elim
  have hmono : Monotone R := monotone_nat_of_le_succ fun t ↦ by
    by_cases htm : t < m
    · rw [heq_p t htm.le, heq_p (t + 1) (Nat.succ_le_of_lt htm)]; exact hmono_p t htm
    · dsimp only [R]; rw [extendGreedySeq, ite_eq_right_iff.mpr fun h ↦ (htm h).elim]
      exact subset_greedyPoolStep _ _ _
  have hsub : ∀ t, R t ⊆ U := fun t ↦ by
    induction t with
    | zero => exact Finset.empty_subset U
    | succ s ih =>
      by_cases hs : s < m
      · rw [heq_p (s + 1) (Nat.succ_le_of_lt hs)]; exact (hsub_p (s + 1) (Nat.succ_le_of_lt hs)).1
      · dsimp only [R]; rw [extendGreedySeq, ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
        by_cases hne : (U \ R s).Nonempty
        · obtain ⟨x, hx, heq, _⟩ :=
            exists_mem_greedyPoolStep (score := fun y _ ↦ score y) (S := R s) hne
          rw [heq]; exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1, ih⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, greedyPoolStep_of_empty]; exact ih
  have hcard : ∀ t ≤ U.card, (R t).card = t := fun t ht ↦ by
    induction t with
    | zero => rfl
    | succ s ih =>
      have hs : s < U.card := Nat.lt_of_succ_le ht
      by_cases hsm : s < m
      · rw [heq_p (s + 1) (Nat.succ_le_of_lt hsm)]; exact (hsub_p (s + 1) (Nat.succ_le_of_lt hsm)).2
      · have hcs := ih hs.le
        obtain ⟨x, hx, heq, _⟩ := exists_mem_greedyPoolStep (score := fun y _ ↦ score y) (S := R s)
          (sdiff_nonempty_of_card_lt (U := U) (S := R s) (by omega))
        dsimp only [R]; rw [extendGreedySeq, ite_eq_right_iff.mpr fun h ↦ (hsm h).elim, heq,
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, hcs]
  refine ⟨heq_p, hmono, hsub, hcard,
    Finset.eq_of_subset_of_card_le (hsub U.card) (hcard U.card le_rfl).ge, fun t hmt htU ↦ ?_⟩
  have hct := hcard t htU.le
  obtain ⟨x, hx, heq, hmax⟩ := exists_mem_greedyPoolStep (score := fun y _ ↦ score y) (S := R t)
    (sdiff_nonempty_of_card_lt (U := U) (S := R t) (by omega))
  refine ⟨x, hx, ?_, hmax⟩
  dsimp only [R]; rw [extendGreedySeq, ite_eq_right_iff.mpr fun h ↦ (by omega), heq]

private def IsPoolLoopTrace (score : ℕ → ι → ℝ) (U : Finset ι) (B : ℕ)
    (A_seq R_seq : ℕ → Finset ι) (A_out : Finset ι) : Prop :=
  A_seq 0 = ∅ ∧ R_seq 0 = ∅ ∧
    (∀ t, (R_seq t = U ∧ A_seq (t + 1) = A_seq t ∧ R_seq (t + 1) = R_seq t) ∨
      (R_seq t ≠ U ∧ ∃ x ∈ U \ R_seq t, (∀ y ∈ U \ R_seq t, score t y ≤ score t x) ∧
        A_seq (t + 1) = (if (insert x (A_seq t)).card ≤ B then insert x (A_seq t) else A_seq t) ∧
        R_seq (t + 1) = insert x (R_seq t))) ∧
    R_seq U.card = U ∧ A_out = A_seq U.card

private lemma IsPoolLoopTrace.r_mono {score : ℕ → ι → ℝ} {U A_out : Finset ι} {B : ℕ}
    {A_seq R_seq : ℕ → Finset ι} (htr : IsPoolLoopTrace score U B A_seq R_seq A_out) :
    Monotone R_seq :=
  monotone_nat_of_le_succ fun t ↦ by
    rcases htr.2.2.1 t with ⟨_, _, hR⟩ | ⟨_, _, _, _, _, hR⟩ <;> simp [hR]

private lemma IsPoolLoopTrace.subset_invariants {score : ℕ → ι → ℝ} {U A_out : Finset ι} {B : ℕ}
    {A_seq R_seq : ℕ → Finset ι} (htr : IsPoolLoopTrace score U B A_seq R_seq A_out) (t : ℕ) :
    A_seq t ⊆ R_seq t ∧ R_seq t ⊆ U := by
  induction t with
  | zero => rw [htr.1, htr.2.1]; exact ⟨Finset.Subset.rfl, Finset.empty_subset U⟩
  | succ s ih =>
    rcases htr.2.2.1 s with ⟨_, hA, hR⟩ | ⟨_, x, hx, _, hA, hR⟩
    · rw [hA, hR]; exact ih
    · rw [hR, hA]; refine ⟨?_, Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1, ih.2⟩⟩
      split_ifs
      · exact Finset.insert_subset_insert x ih.1
      · exact ih.1.trans (Finset.subset_insert x (R_seq s))

private lemma IsPoolLoopTrace.r_card {score : ℕ → ι → ℝ} {U A_out : Finset ι} {B : ℕ}
    {A_seq R_seq : ℕ → Finset ι} (htr : IsPoolLoopTrace score U B A_seq R_seq A_out) :
    ∀ t ≤ U.card, (R_seq t).card = t := fun t ht ↦ by
  induction t with
  | zero => rw [htr.2.1]; simp
  | succ s ih =>
    have hs : s < U.card := Nat.lt_of_succ_le ht
    have hcs := ih hs.le
    rcases htr.2.2.1 s with ⟨hR, _, _⟩ | ⟨_, x, hx, _, _, hR⟩
    · exfalso; rw [hR] at hcs; omega
    · rw [hR, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, hcs]

private lemma IsPoolLoopTrace.a_eq_r_of_le_min {score : ℕ → ι → ℝ} {U A_out : Finset ι} {B : ℕ}
    {A_seq R_seq : ℕ → Finset ι} (htr : IsPoolLoopTrace score U B A_seq R_seq A_out)
    {t : ℕ} (ht : t ≤ min B U.card) : A_seq t = R_seq t ∧ (A_seq t).card = t := by
  induction t with
  | zero => rw [htr.1, htr.2.1]; simp
  | succ s ih =>
    have hsB : s < B := Nat.lt_of_succ_le (ht.trans (min_le_left B U.card))
    have hsU : s < U.card := Nat.lt_of_succ_le (ht.trans (min_le_right B U.card))
    obtain ⟨heq_s, hcard_s⟩ := ih (le_min hsB.le hsU.le)
    rcases htr.2.2.1 s with ⟨hR, _, _⟩ | ⟨_, x, hx, _, hA, hR⟩
    · exfalso; have hc := htr.r_card s hsU.le; rw [hR] at hc; omega
    · have hins : (insert x (A_seq s)).card = s + 1 := by
        rw [Finset.card_insert_of_notMem (heq_s ▸ (Finset.mem_sdiff.mp hx).2), hcard_s]
      have hA_eq : A_seq (s + 1) = insert x (A_seq s) := by
        rw [hA, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
      exact ⟨by rw [hA_eq, hR, heq_s], by rw [hA_eq, hins]⟩

private lemma IsPoolLoopTrace.a_eq_of_min_le {score : ℕ → ι → ℝ} {U A_out : Finset ι} {B : ℕ}
    {A_seq R_seq : ℕ → Finset ι} (htr : IsPoolLoopTrace score U B A_seq R_seq A_out) :
    ∀ {t : ℕ}, min B U.card ≤ t → A_seq t = A_seq (min B U.card) := by
  set r := min B U.card
  have hadd : ∀ d, A_seq (r + d) = A_seq r := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      set s := r + d; change A_seq (s + 1) = A_seq r
      rcases htr.2.2.1 s with ⟨_, hA, _⟩ | ⟨hRne, x, hx, _, hA, _⟩
      · exact hA.trans ih
      · by_cases hUB : U.card ≤ B
        · exfalso; exact hRne (Finset.Subset.antisymm (htr.subset_invariants s).2
            (htr.2.2.2.1 ▸ htr.r_mono (by omega)))
        · obtain ⟨heq_r, hcard_r⟩ := htr.a_eq_r_of_le_min le_rfl
          have hsub_r : A_seq s ⊆ R_seq s := by
            rw [ih, heq_r]; exact htr.r_mono (Nat.le_add_right _ d)
          have hnot_le : ¬ (insert x (A_seq s)).card ≤ B := by
            rw [Finset.card_insert_of_notMem fun hm ↦ (Finset.mem_sdiff.mp hx).2 (hsub_r hm),
              ih, hcard_r]; omega
          rw [hA, ite_eq_right_iff.mpr fun h ↦ (hnot_le h).elim, ih]
  intro t ht; rw [← Nat.add_sub_of_le ht]; exact hadd (t - r)

private lemma exists_poolLoopTrace (score : ℕ → ι → ℝ) (U : Finset ι) (B : ℕ)
    (A_seq : ℕ → Finset ι) (A_out : Finset ι) (h0 : A_seq 0 = ∅)
    (hstep : ∀ t < min B U.card, ∃ x ∈ U \ A_seq t,
      A_seq (t + 1) = insert x (A_seq t) ∧ ∀ y ∈ U \ A_seq t, score t y ≤ score t x)
    (hconst : ∀ t, min B U.card ≤ t → A_seq t = A_out ∧ ∀ y, score t y = score (min B U.card) y) :
    ∃ R_seq : ℕ → Finset ι, IsPoolLoopTrace score U B A_seq R_seq A_out := by
  set r := min B U.card
  have hpref : ∀ t ≤ r, A_seq t ⊆ U ∧ (A_seq t).card = t := fun t ht ↦ by
    induction t with
    | zero => rw [h0]; simp
    | succ s ih =>
      have hs : s < r := Nat.lt_of_succ_le ht
      obtain ⟨x, hx, hins, _⟩ := hstep s hs; rw [hins]
      exact ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1, (ih hs.le).1⟩,
        by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, (ih hs.le).2]⟩
  have hmono_p : ∀ t < r, A_seq t ⊆ A_seq (t + 1) := fun t ht ↦ by
    obtain ⟨x, _, hins, _⟩ := hstep t ht; rw [hins]; exact Finset.subset_insert x (A_seq t)
  obtain ⟨hR_eq, hR_mono, hR_sub, hR_card, hRU, hR_step⟩ :=
    extendGreedySeq_spec (score r) h0 hmono_p hpref
  set R_seq := extendGreedySeq (score r) U r A_seq
  refine ⟨R_seq, h0, rfl, fun t ↦ ?_, hRU, ((hconst U.card (min_le_right B U.card)).1).symm⟩
  by_cases htU : U.card ≤ t
  · have hRt : R_seq t = U := Finset.Subset.antisymm (hR_sub t) (hRU ▸ hR_mono htU)
    have hRt1 : R_seq (t + 1) = U :=
      Finset.Subset.antisymm (hR_sub (t + 1)) (hRU ▸ hR_mono (Nat.le_succ_of_le htU))
    have hrt : r ≤ t := (min_le_right B U.card).trans htU
    exact Or.inl ⟨hRt, (hconst (t + 1) (Nat.le_succ_of_le hrt)).1.trans (hconst t hrt).1.symm,
      hRt1.trans hRt.symm⟩
  · have ht_lt : t < U.card := Nat.lt_of_not_ge htU
    have hct := hR_card t ht_lt.le
    refine Or.inr ⟨fun heq ↦ by rw [heq] at hct; omega, ?_⟩
    by_cases htr : t < r
    · obtain ⟨x, hx, hins, hxmax⟩ := hstep t htr
      have hRt : R_seq t = A_seq t := hR_eq t htr.le
      have hRt1 : R_seq (t + 1) = A_seq (t + 1) := hR_eq (t + 1) (Nat.succ_le_of_lt htr)
      have hleB : (insert x (A_seq t)).card ≤ B := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, (hpref t htr.le).2]
        have : t < B := htr.trans_le (min_le_left B U.card); omega
      exact ⟨x, hRt ▸ hx, fun y hy ↦ hxmax y (hRt.symm ▸ hy),
        by rw [hins, ite_eq_left_iff.mpr fun h ↦ (h hleB).elim], hRt1.trans (hRt ▸ hins)⟩
    · have hrt : r ≤ t := Nat.le_of_not_lt htr
      obtain ⟨x, hx, hR_succ, hxmax⟩ := hR_step t hrt ht_lt
      obtain ⟨hAt, hsc_t⟩ := hconst t hrt
      have hAt1 : A_seq (t + 1) = A_out := (hconst (t + 1) (Nat.le_succ_of_le hrt)).1
      have hA_sub_R : A_out ⊆ R_seq t := by
        rw [← (hconst r le_rfl).1, ← hR_eq r le_rfl]; exact hR_mono hrt
      have hnot_le : ¬ (insert x A_out).card ≤ B := by
        rw [Finset.card_insert_of_notMem fun hm ↦ (Finset.mem_sdiff.mp hx).2 (hA_sub_R hm),
          ← (hconst r le_rfl).1, (hpref r le_rfl).2]; omega
      exact ⟨x, hx, fun y hy ↦ by rw [hsc_t y, hsc_t x]; exact hxmax y hy,
        by rw [hAt1, hAt, ite_eq_right_iff.mpr fun h ↦ (hnot_le h).elim], hR_succ⟩

/-- Relational state-trajectory predicate for the first while-loop of the robust greedy M-RMPIS
algorithm over ground pool `D` with attack budget `A`. -/
def IsAlg2Stage1Trace (Γ : Finset ι → ℝ) (D : Finset ι) (A : ℕ)
    (A₁_seq R₁_seq : ℕ → Finset ι) (A₁ : Finset ι) : Prop :=
  A₁_seq 0 = ∅ ∧ R₁_seq 0 = ∅ ∧
    (∀ t, (R₁_seq t = D ∧ A₁_seq (t + 1) = A₁_seq t ∧ R₁_seq (t + 1) = R₁_seq t) ∨
      (R₁_seq t ≠ D ∧ ∃ x ∈ D \ R₁_seq t, (∀ y ∈ D \ R₁_seq t, Γ {y} ≤ Γ {x}) ∧
        A₁_seq (t + 1) =
          (if (insert x (A₁_seq t)).card ≤ A then insert x (A₁_seq t) else A₁_seq t) ∧
        R₁_seq (t + 1) = insert x (R₁_seq t))) ∧
    R₁_seq D.card = D ∧ A₁ = A₁_seq D.card

theorem isAlg2Stage1Trace_def (Γ : Finset ι → ℝ) (D : Finset ι) (A : ℕ)
    (A₁_seq R₁_seq : ℕ → Finset ι) (A₁ : Finset ι) :
    IsAlg2Stage1Trace Γ D A A₁_seq R₁_seq A₁ =
      (A₁_seq 0 = ∅ ∧ R₁_seq 0 = ∅ ∧
        (∀ t, (R₁_seq t = D ∧ A₁_seq (t + 1) = A₁_seq t ∧ R₁_seq (t + 1) = R₁_seq t) ∨
          (R₁_seq t ≠ D ∧ ∃ x ∈ D \ R₁_seq t, (∀ y ∈ D \ R₁_seq t, Γ {y} ≤ Γ {x}) ∧
            A₁_seq (t + 1) =
              (if (insert x (A₁_seq t)).card ≤ A then insert x (A₁_seq t) else A₁_seq t) ∧
            R₁_seq (t + 1) = insert x (R₁_seq t))) ∧
        R₁_seq D.card = D ∧ A₁ = A₁_seq D.card) := by rfl

@[simp, grind =]
theorem isAlg2Stage1Trace_iff {Γ : Finset ι → ℝ} {D A₁ : Finset ι} {A : ℕ}
    {A₁_seq R₁_seq : ℕ → Finset ι} :
    IsAlg2Stage1Trace Γ D A A₁_seq R₁_seq A₁ ↔
      A₁_seq 0 = ∅ ∧ R₁_seq 0 = ∅ ∧
        (∀ t, (R₁_seq t = D ∧ A₁_seq (t + 1) = A₁_seq t ∧ R₁_seq (t + 1) = R₁_seq t) ∨
          (R₁_seq t ≠ D ∧ ∃ x ∈ D \ R₁_seq t, (∀ y ∈ D \ R₁_seq t, Γ {y} ≤ Γ {x}) ∧
            A₁_seq (t + 1) =
              (if (insert x (A₁_seq t)).card ≤ A then insert x (A₁_seq t) else A₁_seq t) ∧
            R₁_seq (t + 1) = insert x (R₁_seq t))) ∧
        R₁_seq D.card = D ∧ A₁ = A₁_seq D.card := by rfl

private lemma isAlg2Stage1Trace_iff_poolLoop {Γ : Finset ι → ℝ} {D A₁ : Finset ι} {A : ℕ}
    {A₁_seq R₁_seq : ℕ → Finset ι} :
    IsAlg2Stage1Trace Γ D A A₁_seq R₁_seq A₁ ↔
      IsPoolLoopTrace (fun _ y ↦ Γ {y}) D A A₁_seq R₁_seq A₁ := by rfl

/-- At every step `t`, `A₁_seq t ⊆ R₁_seq t` and `R₁_seq t ⊆ D`. -/
theorem IsAlg2Stage1Trace.subset_invariants {Γ : Finset ι → ℝ} {D A₁ : Finset ι} {A : ℕ}
    {A₁_seq R₁_seq : ℕ → Finset ι} (htrace : IsAlg2Stage1Trace Γ D A A₁_seq R₁_seq A₁) (t : ℕ) :
    A₁_seq t ⊆ R₁_seq t ∧ R₁_seq t ⊆ D :=
  (isAlg2Stage1Trace_iff_poolLoop.mp htrace).subset_invariants t

/-- For `t ≤ min A D.card`, `A₁_seq t = R₁_seq t` and `(A₁_seq t).card = t`. -/
theorem IsAlg2Stage1Trace.a1_eq_r1_of_le_min {Γ : Finset ι → ℝ} {D A₁ : Finset ι} {A : ℕ}
    {A₁_seq R₁_seq : ℕ → Finset ι} (htrace : IsAlg2Stage1Trace Γ D A A₁_seq R₁_seq A₁)
    {t : ℕ} (ht : t ≤ min A D.card) : A₁_seq t = R₁_seq t ∧ (A₁_seq t).card = t :=
  (isAlg2Stage1Trace_iff_poolLoop.mp htrace).a_eq_r_of_le_min ht

/-- From step `min A D.card` onward, `A₁_seq` stays constant at `A₁_seq (min A D.card)`. -/
theorem IsAlg2Stage1Trace.a1_eq_of_min_le {Γ : Finset ι → ℝ} {D A₁ : Finset ι} {A : ℕ}
    {A₁_seq R₁_seq : ℕ → Finset ι} (htrace : IsAlg2Stage1Trace Γ D A A₁_seq R₁_seq A₁)
    {t : ℕ} (ht : min A D.card ≤ t) : A₁_seq t = A₁_seq (min A D.card) :=
  (isAlg2Stage1Trace_iff_poolLoop.mp htrace).a_eq_of_min_le ht

/-- Upon termination of the first while-loop, `A₁` is a top-`A` singleton subset of `D`. -/
theorem IsAlg2Stage1Trace.isTopSingletonSet {Γ : Finset ι → ℝ} {D A₁ : Finset ι} {A : ℕ}
    {A₁_seq R₁_seq : ℕ → Finset ι} (htrace : IsAlg2Stage1Trace Γ D A A₁_seq R₁_seq A₁) :
    Optimization.IsTopSingletonSet (fun y ↦ Γ {y}) D A A₁ := by
  have hp := isAlg2Stage1Trace_iff_poolLoop.mp htrace
  have htop : ∀ t ≤ D.card, ∀ u ∈ R₁_seq t, ∀ y ∈ D \ R₁_seq t, Γ {y} ≤ Γ {u} := fun t ht ↦ by
    induction t with
    | zero => rw [hp.2.1]; simp
    | succ s ih =>
      have hs : s < D.card := Nat.lt_of_succ_le ht
      rcases hp.2.2.1 s with ⟨hRD, _, _⟩ | ⟨_, x, hx, hxmax, _, hR⟩
      · exfalso; have hc := hp.r_card s hs.le; rw [hRD] at hc; omega
      · intro u hu y hy
        have hy_old : y ∈ D \ R₁_seq s := by
          rcases Finset.mem_sdiff.mp hy with ⟨hyD, hy_new⟩
          rw [hR, Finset.mem_insert, not_or] at hy_new
          exact Finset.mem_sdiff.mpr ⟨hyD, hy_new.2⟩
        rw [hR, Finset.mem_insert] at hu
        rcases hu with rfl | hu_old
        · exact hxmax y hy_old
        · exact (hxmax y hy_old).trans (ih hs.le u hu_old x hx)
  have hA₁_eq : A₁ = R₁_seq (min A D.card) := by
    rw [hp.2.2.2.2, htrace.a1_eq_of_min_le (min_le_right A D.card),
      (htrace.a1_eq_r1_of_le_min le_rfl).1]
  rw [Optimization.isTopSingletonSet_iff, hA₁_eq]
  exact ⟨(htrace.subset_invariants _).2, hp.r_card _ (min_le_right A D.card),
    htop _ (min_le_right A D.card)⟩

/-- Every `Optimization.IsTopSingletonSet (fun y ↦ Γ {y}) D A A₁` is realized by an explicit
`IsAlg2Stage1Trace`. -/
theorem exists_alg2Stage1Trace_of_isTopSingletonSet {Γ : Finset ι → ℝ} {D A₁ : Finset ι} {A : ℕ}
    (htop : Optimization.IsTopSingletonSet (fun y ↦ Γ {y}) D A A₁) :
    ∃ A₁_seq R₁_seq : ℕ → Finset ι, IsAlg2Stage1Trace Γ D A A₁_seq R₁_seq A₁ := by
  rcases Optimization.isTopSingletonSet_iff.mp htop with ⟨hA₁D, hA₁card, hA₁max⟩
  obtain ⟨_, _, _, _, hP_end, hP_step⟩ :=
    extendGreedySeq_spec (fun y ↦ Γ {y}) (U := A₁) (m := 0) (pref := fun _ ↦ ∅) rfl
      (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (by simp)
  set P := extendGreedySeq (fun y ↦ Γ {y}) A₁ 0 (fun _ ↦ ∅)
  let A₁_seq : ℕ → Finset ι := fun t ↦ if t ≤ A₁.card then P t else A₁
  obtain ⟨R₁_seq, hpool⟩ := exists_poolLoopTrace (fun _ y ↦ Γ {y}) D A A₁_seq A₁ rfl
    (fun t ht ↦ by
      have htA : t < A₁.card := hA₁card ▸ ht
      obtain ⟨x, hx, hP_succ, hxmax⟩ := hP_step t (Nat.zero_le t) htA
      have hAt : A₁_seq t = P t := ite_eq_left_iff.mpr fun h ↦ (h htA.le).elim
      have hAt1 : A₁_seq (t + 1) = P (t + 1) :=
        ite_eq_left_iff.mpr fun h ↦ (h (Nat.succ_le_of_lt htA)).elim
      refine ⟨x, hAt ▸ Finset.mem_sdiff.mpr ⟨hA₁D (Finset.mem_sdiff.mp hx).1,
        (Finset.mem_sdiff.mp hx).2⟩, hAt1.trans (hAt ▸ hP_succ), fun y hy ↦ ?_⟩
      by_cases hyA : y ∈ A₁
      · exact hxmax y (Finset.mem_sdiff.mpr ⟨hyA, hAt ▸ (Finset.mem_sdiff.mp hy).2⟩)
      · exact hA₁max x (Finset.mem_sdiff.mp hx).1 y
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, hyA⟩))
    (fun t ht ↦ ⟨by
      dsimp only [A₁_seq]; split_ifs with hle
      · rw [le_antisymm hle (hA₁card ▸ ht)]; exact hP_end
      · rfl, fun _ ↦ rfl⟩)
  exact ⟨A₁_seq, R₁_seq, isAlg2Stage1Trace_iff_poolLoop.mpr hpool⟩

/-- Relational state-trajectory predicate for the second while-loop of the robust greedy M-RMPIS
algorithm over `D \ A₁` with total selection budget `K`. -/
def IsAlg2Stage2Trace (Γ : Finset ι → ℝ) (D A₁ : Finset ι) (K : ℕ)
    (A₂_seq R₂_seq : ℕ → Finset ι) (A₂ : Finset ι) : Prop :=
  A₂_seq 0 = ∅ ∧ R₂_seq 0 = ∅ ∧
    (∀ t, (R₂_seq t = D \ A₁ ∧ A₂_seq (t + 1) = A₂_seq t ∧ R₂_seq (t + 1) = R₂_seq t) ∨
      (R₂_seq t ≠ D \ A₁ ∧ ∃ x ∈ D \ (A₁ ∪ R₂_seq t),
        (∀ y ∈ D \ (A₁ ∪ R₂_seq t), Γ (insert y (A₂_seq t)) ≤ Γ (insert x (A₂_seq t))) ∧
        A₂_seq (t + 1) =
          (if (A₁ ∪ A₂_seq t ∪ {x}).card ≤ K then insert x (A₂_seq t) else A₂_seq t) ∧
        R₂_seq (t + 1) = insert x (R₂_seq t))) ∧
    R₂_seq (D \ A₁).card = D \ A₁ ∧ A₂ = A₂_seq (D \ A₁).card

theorem isAlg2Stage2Trace_def (Γ : Finset ι → ℝ) (D A₁ : Finset ι) (K : ℕ)
    (A₂_seq R₂_seq : ℕ → Finset ι) (A₂ : Finset ι) :
    IsAlg2Stage2Trace Γ D A₁ K A₂_seq R₂_seq A₂ =
      (A₂_seq 0 = ∅ ∧ R₂_seq 0 = ∅ ∧
        (∀ t, (R₂_seq t = D \ A₁ ∧ A₂_seq (t + 1) = A₂_seq t ∧ R₂_seq (t + 1) = R₂_seq t) ∨
          (R₂_seq t ≠ D \ A₁ ∧ ∃ x ∈ D \ (A₁ ∪ R₂_seq t),
            (∀ y ∈ D \ (A₁ ∪ R₂_seq t), Γ (insert y (A₂_seq t)) ≤ Γ (insert x (A₂_seq t))) ∧
            A₂_seq (t + 1) =
              (if (A₁ ∪ A₂_seq t ∪ {x}).card ≤ K then insert x (A₂_seq t) else A₂_seq t) ∧
            R₂_seq (t + 1) = insert x (R₂_seq t))) ∧
        R₂_seq (D \ A₁).card = D \ A₁ ∧ A₂ = A₂_seq (D \ A₁).card) := by rfl

@[simp, grind =]
theorem isAlg2Stage2Trace_iff {Γ : Finset ι → ℝ} {D A₁ A₂ : Finset ι} {K : ℕ}
    {A₂_seq R₂_seq : ℕ → Finset ι} :
    IsAlg2Stage2Trace Γ D A₁ K A₂_seq R₂_seq A₂ ↔
      A₂_seq 0 = ∅ ∧ R₂_seq 0 = ∅ ∧
        (∀ t, (R₂_seq t = D \ A₁ ∧ A₂_seq (t + 1) = A₂_seq t ∧ R₂_seq (t + 1) = R₂_seq t) ∨
          (R₂_seq t ≠ D \ A₁ ∧ ∃ x ∈ D \ (A₁ ∪ R₂_seq t),
            (∀ y ∈ D \ (A₁ ∪ R₂_seq t), Γ (insert y (A₂_seq t)) ≤ Γ (insert x (A₂_seq t))) ∧
            A₂_seq (t + 1) =
              (if (A₁ ∪ A₂_seq t ∪ {x}).card ≤ K then insert x (A₂_seq t) else A₂_seq t) ∧
            R₂_seq (t + 1) = insert x (R₂_seq t))) ∧
        R₂_seq (D \ A₁).card = D \ A₁ ∧ A₂ = A₂_seq (D \ A₁).card := by rfl

private lemma stage2_guard_iff {D A₁ A₂_cur R₂_cur : Finset ι} {K : ℕ} {x : ι}
    (hsub : A₂_cur ⊆ D \ A₁) (hx : x ∈ (D \ A₁) \ R₂_cur) :
    ((A₁ ∪ A₂_cur ∪ {x}).card ≤ K) ↔ ((insert x A₂_cur).card ≤ K - A₁.card) := by
  have hxA₁ : x ∉ A₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
  have hdisj : Disjoint A₁ (insert x A₂_cur) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    rcases Finset.mem_insert.mp hz2 with rfl | hz2'
    · exact hxA₁ hz1
    · exact (Finset.mem_sdiff.mp (hsub hz2')).2 hz1
  have hu : A₁ ∪ A₂_cur ∪ {x} = A₁ ∪ insert x A₂_cur := by
    rw [Finset.union_assoc, Finset.union_comm A₂_cur {x}, Finset.singleton_union]
  have hpos : 1 ≤ (insert x A₂_cur).card :=
    Finset.one_le_card.mpr (Finset.insert_nonempty x A₂_cur)
  rw [hu, Finset.card_union_of_disjoint hdisj]; omega

private lemma isAlg2Stage2Trace_iff_poolLoop {Γ : Finset ι → ℝ} {D A₁ A₂ : Finset ι} {K : ℕ}
    {A₂_seq R₂_seq : ℕ → Finset ι} :
    IsAlg2Stage2Trace Γ D A₁ K A₂_seq R₂_seq A₂ ↔
      IsPoolLoopTrace (fun t y ↦ Γ (insert y (A₂_seq t))) (D \ A₁) (K - A₁.card)
        A₂_seq R₂_seq A₂ := by
  have hsdiff : ∀ S : Finset ι, D \ (A₁ ∪ S) = (D \ A₁) \ S := fun S ↦ by ext y; simp [and_assoc]
  constructor
  · intro htr
    rcases isAlg2Stage2Trace_iff.mp htr with ⟨hA0, hR0, hsteps, hRend, hAout⟩
    have hinv : ∀ t, A₂_seq t ⊆ D \ A₁ := fun t ↦ by
      induction t with
      | zero => rw [hA0]; exact Finset.empty_subset _
      | succ s ih =>
        rcases hsteps s with ⟨_, hA, _⟩ | ⟨_, x, hx, _, hA, _⟩
        · rwa [hA]
        · rw [hA]; split_ifs
          · exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp (hsdiff _ ▸ hx)).1, ih⟩
          · exact ih
    refine ⟨hA0, hR0, fun t ↦ ?_, hRend, hAout⟩
    rcases hsteps t with hdone | ⟨hne, x, hx, hxmax, hA, hR⟩
    · exact Or.inl hdone
    · have hx' : x ∈ (D \ A₁) \ R₂_seq t := hsdiff _ ▸ hx
      exact Or.inr ⟨hne, x, hx', fun y hy ↦ hxmax y ((hsdiff _).symm ▸ hy),
        hA.trans (if_congr (stage2_guard_iff (hinv t) hx') rfl rfl), hR⟩
  · intro hpool
    refine isAlg2Stage2Trace_iff.mpr ⟨hpool.1, hpool.2.1, fun t ↦ ?_, hpool.2.2.2.1, hpool.2.2.2.2⟩
    rcases hpool.2.2.1 t with hdone | ⟨hne, x, hx, hxmax, hA, hR⟩
    · exact Or.inl hdone
    · have hsub_t := (hpool.subset_invariants t).1.trans (hpool.subset_invariants t).2
      exact Or.inr ⟨hne, x, (hsdiff _).symm ▸ hx, fun y hy ↦ hxmax y (hsdiff _ ▸ hy),
        hA.trans (if_congr (stage2_guard_iff hsub_t hx).symm rfl rfl), hR⟩

private lemma greedyCandidates_cardCap_empty {U S : Finset ι} {B : ℕ}
    (hcard : S.card = min B U.card) :
    greedyCandidates U {T : Finset ι | T ⊆ U ∧ T.card ≤ B} S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
  rcases mem_greedyCandidates_iff.mp hy with ⟨_, hy_not, hy_sub, hy_card⟩
  have hins : (insert y S).card = min B U.card + 1 := by
    rw [Finset.card_insert_of_notMem hy_not, hcard]
  have := hins ▸ hy_card; have := hins ▸ Finset.card_le_card hy_sub; omega

private lemma greedyCandidates_cardCap_eq {U S : Finset ι} {B : ℕ}
    (hsub : S ⊆ U) (hcard : S.card < B) :
    greedyCandidates U {T : Finset ι | T ⊆ U ∧ T.card ≤ B} S = U \ S := by
  ext y
  rw [mem_greedyCandidates_iff, Finset.mem_sdiff]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hyU, hy_not⟩ ↦
    ⟨hyU, hy_not, Finset.insert_subset_iff.mpr ⟨hyU, hsub⟩, ?_⟩⟩
  rw [Finset.card_insert_of_notMem hy_not]; omega

/-- At every step `t` of the second while-loop, `A₂_seq t ⊆ R₂_seq t` and `R₂_seq t ⊆ D \ A₁`. -/
theorem IsAlg2Stage2Trace.subset_invariants {Γ : Finset ι → ℝ} {D A₁ A₂ : Finset ι} {K : ℕ}
    {A₂_seq R₂_seq : ℕ → Finset ι} (htrace : IsAlg2Stage2Trace Γ D A₁ K A₂_seq R₂_seq A₂)
    (t : ℕ) : A₂_seq t ⊆ R₂_seq t ∧ R₂_seq t ⊆ D \ A₁ :=
  (isAlg2Stage2Trace_iff_poolLoop.mp htrace).subset_invariants t

/-- For `t ≤ min (K - A₁.card) (D \ A₁).card`, `A₂_seq t = R₂_seq t` and `(A₂_seq t).card = t`. -/
theorem IsAlg2Stage2Trace.a2_eq_r2_of_le_min {Γ : Finset ι → ℝ} {D A₁ A₂ : Finset ι} {K : ℕ}
    {A₂_seq R₂_seq : ℕ → Finset ι} (htrace : IsAlg2Stage2Trace Γ D A₁ K A₂_seq R₂_seq A₂)
    {t : ℕ} (ht : t ≤ min (K - A₁.card) (D \ A₁).card) :
    A₂_seq t = R₂_seq t ∧ (A₂_seq t).card = t :=
  (isAlg2Stage2Trace_iff_poolLoop.mp htrace).a_eq_r_of_le_min ht

/-- From step `min (K - A₁.card) (D \ A₁).card` onward, `A₂_seq` stays constant at `A₂`. -/
theorem IsAlg2Stage2Trace.a2_eq_of_min_le {Γ : Finset ι → ℝ} {D A₁ A₂ : Finset ι} {K : ℕ}
    {A₂_seq R₂_seq : ℕ → Finset ι} (htrace : IsAlg2Stage2Trace Γ D A₁ K A₂_seq R₂_seq A₂) :
    ∀ {t : ℕ}, min (K - A₁.card) (D \ A₁).card ≤ t → A₂_seq t = A₂ := by
  have hp := isAlg2Stage2Trace_iff_poolLoop.mp htrace; intro t ht
  exact (hp.a_eq_of_min_le ht).trans
    ((hp.a_eq_of_min_le (min_le_right _ _)).symm.trans hp.2.2.2.2.symm)

/-- Every `IsAlg2Stage2Trace` induces a constrained greedy trajectory `IsGreedyFamilyRun` on
`D \ A₁` with cardinality cap `K - A₁.card`. -/
theorem IsAlg2Stage2Trace.isGreedyFamilyRun {Γ : Finset ι → ℝ} {D A₁ A₂ : Finset ι} {K : ℕ}
    {A₂_seq R₂_seq : ℕ → Finset ι} (htrace : IsAlg2Stage2Trace Γ D A₁ K A₂_seq R₂_seq A₂) :
    IsGreedyFamilyRun Γ (D \ A₁)
      {S : Finset ι | S ⊆ D \ A₁ ∧ S.card ≤ K - A₁.card} A₂_seq A₂ := by
  have hp := isAlg2Stage2Trace_iff_poolLoop.mp htrace
  set r := min (K - A₁.card) (D \ A₁).card
  have hcand_r := greedyCandidates_cardCap_empty (U := D \ A₁) (B := K - A₁.card)
    (htrace.a2_eq_r2_of_le_min le_rfl).2
  have hA₂_eq_r : A₂ = A₂_seq r := (htrace.a2_eq_of_min_le le_rfl).symm
  rw [isGreedyFamilyRun_iff]; refine ⟨hp.1, fun t ↦ ?_, r, hcand_r, hA₂_eq_r⟩
  by_cases htr : r ≤ t
  · have ht1 : A₂_seq t = A₂_seq r := (htrace.a2_eq_of_min_le htr).trans hA₂_eq_r
    have ht2 : A₂_seq (t + 1) = A₂_seq r :=
      (htrace.a2_eq_of_min_le (Nat.le_succ_of_le htr)).trans hA₂_eq_r
    exact isGreedyFamilyStep_iff.mpr (Or.inl ⟨ht1 ▸ hcand_r, ht2.trans ht1.symm⟩)
  · have ht_lt : t < r := Nat.lt_of_not_ge htr
    have htD : t < (D \ A₁).card := ht_lt.trans_le (min_le_right _ _)
    obtain ⟨heq_t, hcard_t⟩ := htrace.a2_eq_r2_of_le_min ht_lt.le
    obtain ⟨heq_t1, _⟩ := htrace.a2_eq_r2_of_le_min (Nat.succ_le_of_lt ht_lt)
    rcases hp.2.2.1 t with ⟨hR, _, _⟩ | ⟨_, x, hx, hxmax, _, hR⟩
    · exfalso; have hc := hp.r_card t htD.le; rw [hR] at hc; omega
    · have hcand_eq : greedyCandidates (D \ A₁)
          {S : Finset ι | S ⊆ D \ A₁ ∧ S.card ≤ K - A₁.card} (A₂_seq t) = (D \ A₁) \ R₂_seq t := by
        rw [greedyCandidates_cardCap_eq
          ((htrace.subset_invariants t).1.trans (htrace.subset_invariants t).2)
          (by rw [hcard_t]; exact ht_lt.trans_le (min_le_left _ _)), heq_t]
      refine isGreedyFamilyStep_iff.mpr (Or.inr ⟨x, hcand_eq.symm ▸ hx,
        by rw [heq_t1, hR, heq_t], fun y hy ↦ ?_⟩)
      rw [marginalReturn_def, marginalReturn_def]
      exact sub_le_sub_right (hxmax y (hcand_eq ▸ hy)) _

/-- Every constrained greedy trajectory `IsGreedyFamilyRun` on `D \ A₁` with cardinality cap
`K - A₁.card` extends to an explicit `IsAlg2Stage2Trace`. -/
theorem exists_alg2Stage2Trace_of_isGreedyFamilyRun {Γ : Finset ι → ℝ} {D A₁ A₂ : Finset ι}
    {K : ℕ} {seq₂ : ℕ → Finset ι}
    (hrun : IsGreedyFamilyRun Γ (D \ A₁)
      {S : Finset ι | S ⊆ D \ A₁ ∧ S.card ≤ K - A₁.card} seq₂ A₂) :
    ∃ R₂_seq : ℕ → Finset ι, IsAlg2Stage2Trace Γ D A₁ K seq₂ R₂_seq A₂ := by
  set r := min (K - A₁.card) (D \ A₁).card
  obtain ⟨hpref, hA₂_eq⟩ := Optimization.IsGreedyFamilyRun.card_prefix_and_out_eq hrun
  rcases isGreedyFamilyRun_iff.mp hrun with ⟨hseq0, hsteps, _⟩
  have hcand_r := greedyCandidates_cardCap_empty (U := D \ A₁) (B := K - A₁.card) (hpref r le_rfl).1
  have hseq_const : ∀ t, r ≤ t → seq₂ t = A₂ := by
    have hadd : ∀ d, seq₂ (r + d) = seq₂ r := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih =>
        rcases isGreedyFamilyStep_iff.mp (hsteps (r + d)) with ⟨_, heq⟩ | ⟨m, hm, _⟩
        · exact heq.trans ih
        · rw [ih, hcand_r] at hm; exact False.elim (Finset.notMem_empty m hm)
    intro t ht; rw [hA₂_eq, ← Nat.add_sub_of_le ht]; exact hadd (t - r)
  obtain ⟨R₂_seq, hpool⟩ := exists_poolLoopTrace (fun t y ↦ Γ (insert y (seq₂ t))) (D \ A₁)
    (K - A₁.card) seq₂ A₂ hseq0
    (fun t htr ↦ by
      rcases isGreedyFamilyStep_iff.mp (hsteps t) with ⟨hemp, _⟩ | ⟨x, hx, hins, hxmax⟩
      · exact False.elim (((hpref t htr.le).2 htr).ne_empty hemp)
      · have hcand_eq := greedyCandidates_cardCap_eq (hrun.seq_subset t)
          (by rw [(hpref t htr.le).1]; exact htr.trans_le (min_le_left _ _))
        refine ⟨x, hcand_eq ▸ hx, hins, fun y hy ↦ ?_⟩
        have hmr := hxmax y (hcand_eq.symm ▸ hy)
        rw [marginalReturn_def, marginalReturn_def] at hmr; linarith)
    (fun t hrt ↦ ⟨hseq_const t hrt, fun y ↦ by rw [hseq_const t hrt, hA₂_eq]⟩)
  exact ⟨R₂_seq, isAlg2Stage2Trace_iff_poolLoop.mpr hpool⟩

section MrmpisAlg2

variable {Θ : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]

/-- Complete two-while-loop execution trace for the robust greedy M-RMPIS algorithm. -/
def IsMrmpisAlg2Run (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι)
    (A₁ A₂ I : Finset ι) : Prop :=
  IsAlg2Stage1Trace (mrmpisObjective M Xi) D A A₁_seq R₁_seq A₁ ∧
    IsAlg2Stage2Trace (mrmpisObjective M Xi) D A₁ K A₂_seq R₂_seq A₂ ∧ I = A₁ ∪ A₂

theorem isMrmpisAlg2Run_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι)
    (A₁ A₂ I : Finset ι) :
    IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I =
      (IsAlg2Stage1Trace (mrmpisObjective M Xi) D A A₁_seq R₁_seq A₁ ∧
        IsAlg2Stage2Trace (mrmpisObjective M Xi) D A₁ K A₂_seq R₂_seq A₂ ∧ I = A₁ ∪ A₂) := by rfl

@[simp, grind =]
theorem isMrmpisAlg2Run_iff {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ}
    {D A₁ A₂ I : Finset ι} {K A : ℕ} {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι} :
    IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I ↔
      IsAlg2Stage1Trace (mrmpisObjective M Xi) D A A₁_seq R₁_seq A₁ ∧
        IsAlg2Stage2Trace (mrmpisObjective M Xi) D A₁ K A₂_seq R₂_seq A₂ ∧ I = A₁ ∪ A₂ := by rfl

/-- Every `IsMrmpisAlg2Run` induces `Optimization.IsResilientGreedyRun (mrmpisObjective M Xi)`. -/
theorem IsMrmpisAlg2Run.isResilientGreedyRun {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ}
    {D A₁ A₂ I : Finset ι} {K A : ℕ} {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι}
    (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I) :
    Optimization.IsResilientGreedyRun (mrmpisObjective M Xi) D K A A₁ A₂_seq A₂ I := by
  rcases isMrmpisAlg2Run_iff.mp hrun with ⟨h1, h2, h3⟩
  exact Optimization.isResilientGreedyRun_iff.mpr ⟨h1.isTopSingletonSet, h2.isGreedyFamilyRun, h3⟩

/-- The output `I` of any `IsMrmpisAlg2Run` is contained in `D`. -/
theorem IsMrmpisAlg2Run.subset {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ}
    {D A₁ A₂ I : Finset ι} {K A : ℕ} {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι}
    (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I) : I ⊆ D :=
  hrun.isResilientGreedyRun.subset

/-- When `A ≤ K`, the output `I` of any `IsMrmpisAlg2Run` has cardinality at most `K`. -/
theorem IsMrmpisAlg2Run.card_le {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ}
    {D A₁ A₂ I : Finset ι} {K A : ℕ} {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι}
    (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I) (hAK : A ≤ K) :
    I.card ≤ K := hrun.isResilientGreedyRun.card_le hAK

/-- When `A ≤ K ≤ D.card`, the output `I` of any `IsMrmpisAlg2Run` has exact cardinality `K`. -/
theorem IsMrmpisAlg2Run.card_eq {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ}
    {D A₁ A₂ I : Finset ι} {K A : ℕ} {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι}
    (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I)
    (hAK : A ≤ K) (hKD : K ≤ D.card) : I.card = K :=
  hrun.isResilientGreedyRun.card_eq hAK hKD

/-- Every `Optimization.IsResilientGreedyRun` on `mrmpisObjective M Xi` extends to an
`IsMrmpisAlg2Run` trajectory. -/
theorem exists_isMrmpisAlg2Run_of_isResilientGreedyRun {M : ObservationModel Θ ι O}
    {Xi : Matrix Θ Θ ℝ} {D A₁ A₂ I : Finset ι} {K A : ℕ} {A₂_seq : ℕ → Finset ι}
    (hrun : Optimization.IsResilientGreedyRun (mrmpisObjective M Xi) D K A A₁ A₂_seq A₂ I) :
    ∃ A₁_seq R₁_seq R₂_seq : ℕ → Finset ι,
      IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I := by
  rcases Optimization.isResilientGreedyRun_iff.mp hrun with ⟨htop, hgreedy, hI⟩
  obtain ⟨A₁_seq, R₁_seq, htr1⟩ := exists_alg2Stage1Trace_of_isTopSingletonSet htop
  obtain ⟨R₂_seq, htr2⟩ := exists_alg2Stage2Trace_of_isGreedyFamilyRun hgreedy
  exact ⟨A₁_seq, R₁_seq, R₂_seq, isMrmpisAlg2Run_iff.mpr ⟨htr1, htr2, hI⟩⟩

/-- Canonical selected source subset returned by the robust greedy M-RMPIS algorithm. -/
noncomputable def mrmpisRobustGreedySet (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (D : Finset ι) (K A : ℕ) : Finset ι :=
  Optimization.resilientGreedySet (mrmpisObjective M Xi) D K A

theorem mrmpisRobustGreedySet_def (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (D : Finset ι) (K A : ℕ) :
    mrmpisRobustGreedySet M Xi D K A =
      Optimization.resilientGreedySet (mrmpisObjective M Xi) D K A := by rfl

/-- `mrmpisRobustGreedySet` is realized by an explicit two-while-loop `IsMrmpisAlg2Run`. -/
theorem exists_isMrmpisAlg2Run_mrmpisRobustGreedySet (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (D : Finset ι) (K A : ℕ) :
    ∃ (A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι) (A₁ A₂ : Finset ι),
      IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂
        (mrmpisRobustGreedySet M Xi D K A) := by
  rw [mrmpisRobustGreedySet_def]
  obtain ⟨A₁_seq, R₁_seq, R₂_seq, hrun⟩ := exists_isMrmpisAlg2Run_of_isResilientGreedyRun
    (Optimization.resilientGreedySet_isResilientGreedyRun (mrmpisObjective M Xi) D K A)
  exact ⟨A₁_seq, R₁_seq, _, R₂_seq, _, _, hrun⟩

/-- `mrmpisRobustGreedySet M Xi D K A` is contained in `D`. -/
theorem mrmpisRobustGreedySet_subset (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (D : Finset ι) (K A : ℕ) : mrmpisRobustGreedySet M Xi D K A ⊆ D := by
  rw [mrmpisRobustGreedySet_def]
  exact Optimization.resilientGreedySet_subset (mrmpisObjective M Xi) D K A

/-- When `A ≤ K`, `mrmpisRobustGreedySet M Xi D K A` has cardinality at most `K`. -/
theorem card_mrmpisRobustGreedySet_le (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (D : Finset ι) {K A : ℕ} (hAK : A ≤ K) :
    (mrmpisRobustGreedySet M Xi D K A).card ≤ K := by
  rw [mrmpisRobustGreedySet_def]
  exact Optimization.card_resilientGreedySet_le (mrmpisObjective M Xi) D hAK

/-- When `A ≤ K ≤ D.card`, `mrmpisRobustGreedySet M Xi D K A` has exact cardinality `K`. -/
theorem card_mrmpisRobustGreedySet_eq (M : ObservationModel Θ ι O)
    (Xi : Matrix Θ Θ ℝ) (D : Finset ι) {K A : ℕ} (hAK : A ≤ K) (hKD : K ≤ D.card) :
    (mrmpisRobustGreedySet M Xi D K A).card = K := by
  rw [mrmpisRobustGreedySet_def]
  exact (Optimization.resilientGreedySet_isResilientGreedyRun (mrmpisObjective M Xi) D K A).card_eq
    hAK hKD

end MrmpisAlg2

end Algorithm2

/-! ### 2. Theorem 3: Robust Greedy Guarantee for M-RMPIS -/

section SurrogateGuarantee

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι]
  [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]

/-- Two-stage resilient greedy worst-case approximation guarantee for M-RMPIS (`A < K`). -/
theorem thm_surr_opt (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    {D : Finset ι} {K A : ℕ} (hAK : A < K) {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι}
    {A₁ A₂ I : Finset ι} (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I)
    {I' I_star I'_star : Finset ι} (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      mrmpisObjective M Xi (I_star \ I'_star) ≤ mrmpisObjective M Xi (I_star \ B)) :
    Optimization.resilientGreedyFactor
        (Optimization.submodularCurvature (mrmpisObjective M Xi) D) K A *
      mrmpisObjective M Xi (I_star \ I'_star) ≤ mrmpisObjective M Xi (I \ I') :=
  hrun.isResilientGreedyRun.approx (mrmpisObjective_empty M hXi)
    (fun _ _ hsub ↦ mrmpisObjective_mono M hXi hsub) (mrmpisObjective_submodular M hXi) hAK
    hI'sub hI'card hIstar_sub hIstar_card hI'star_min

/-- Specialization of `thm_surr_opt` to `mrmpisRobustGreedySet M Xi D K A`. -/
theorem thm_surr_opt_mrmpisRobustGreedySet (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) {D : Finset ι} {K A : ℕ} (hAK : A < K)
    {I' I_star I'_star : Finset ι} (hI'sub : I' ⊆ mrmpisRobustGreedySet M Xi D K A)
    (hI'card : I'.card ≤ A) (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      mrmpisObjective M Xi (I_star \ I'_star) ≤ mrmpisObjective M Xi (I_star \ B)) :
    Optimization.resilientGreedyFactor
        (Optimization.submodularCurvature (mrmpisObjective M Xi) D) K A *
      mrmpisObjective M Xi (I_star \ I'_star) ≤
      mrmpisObjective M Xi (mrmpisRobustGreedySet M Xi D K A \ I') := by
  obtain ⟨_, _, _, _, _, _, hrun⟩ := exists_isMrmpisAlg2Run_mrmpisRobustGreedySet M Xi D K A
  exact thm_surr_opt M hXi hAK hrun hI'sub hI'card hIstar_sub hIstar_card hI'star_min

omit [∀ i, DiscreteMeasurableSpace (O i)] in
/-- Every finite M-RMPIS instance admits a global max-min optimizer in `budgetSubsets K D`. -/
theorem exists_isMrmpisMaxMinOpt (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) : ∃ I_star : Finset ι, IsMrmpisMaxMinOpt M Xi D K A I_star := by
  obtain ⟨I_star, hmem, hsup⟩ := Finset.exists_mem_eq_sup' (budgetSubsets_nonempty K D)
    (fun J ↦ worstCaseMrmpisUtility M Xi A J)
  refine ⟨I_star, (isMrmpisMaxMinOpt_iff M Xi D K A I_star).mpr ⟨hmem, fun J hJ ↦ ?_⟩⟩
  rw [← hsup]; exact Finset.le_sup' (fun S ↦ worstCaseMrmpisUtility M Xi A S) hJ

/-- Formulation of `thm_surr_opt` directly on `worstCaseMrmpisUtility`. -/
theorem thm_surr_opt_worstCase (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) {D : Finset ι} {K A : ℕ} (hAK : A < K)
    {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι} {A₁ A₂ I : Finset ι}
    (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I)
    {I_star : Finset ι} (hIstar : I_star ∈ budgetSubsets K D) :
    Optimization.resilientGreedyFactor
        (Optimization.submodularCurvature (mrmpisObjective M Xi) D) K A *
      worstCaseMrmpisUtility M Xi A I_star ≤ worstCaseMrmpisUtility M Xi A I := by
  rcases mem_budgetSubsets_iff.mp hIstar with ⟨hIstar_sub, hIstar_card⟩
  obtain ⟨I'_star, _, hI'star_eq⟩ := Finset.exists_mem_eq_inf' (attackSubsets_nonempty A I_star)
    (fun B ↦ mrmpisObjective M Xi (I_star \ B))
  rw [worstCaseMrmpisUtility_apply, hI'star_eq, worstCaseMrmpisUtility_apply, Finset.le_inf'_iff]
  intro I' hI'; rcases mem_attackSubsets_iff.mp hI' with ⟨hI'sub, hI'card⟩
  refine thm_surr_opt M hXi hAK hrun hI'sub hI'card hIstar_sub hIstar_card fun B hBsub hBcard ↦ ?_
  rw [← hI'star_eq]; exact Finset.inf'_le (fun S ↦ mrmpisObjective M Xi (I_star \ S))
    (mem_attackSubsets_iff.mpr ⟨hBsub, hBcard⟩)

/-- Positive-curvature division form of the M-RMPIS approximation guarantee (`0 < c_Γ`). -/
theorem thm_surr_opt_pos_curv (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) {D : Finset ι} {K A : ℕ} (hAK : A < K)
    (hc_pos : 0 < Optimization.submodularCurvature (mrmpisObjective M Xi) D)
    {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι} {A₁ A₂ I : Finset ι}
    (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I)
    {I' I_star I'_star : Finset ι} (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      mrmpisObjective M Xi (I_star \ I'_star) ≤ mrmpisObjective M Xi (I_star \ B)) :
    let c_Γ := Optimization.submodularCurvature (mrmpisObjective M Xi) D
    ((max (1 - c_Γ) (Optimization.resilientBalanceFactor K A)) / c_Γ) *
        (1 - Real.exp (-c_Γ)) * mrmpisObjective M Xi (I_star \ I'_star) ≤
      mrmpisObjective M Xi (I \ I') := by
  dsimp only; rw [← Optimization.resilientGreedyFactor_eq_div hc_pos.ne' K A]
  exact thm_surr_opt M hXi hAK hrun hI'sub hI'card hIstar_sub hIstar_card hI'star_min

/-- End-to-end closed-form M-RMPIS guarantee composing `thm_surr_opt`,
`Optimization.resilientGreedyFactor_anti`, and `repairedClassCurvBound`. -/
theorem thm_surr_opt_repaired_curv [Nonempty Θ] (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) {D : Finset ι} {K A : ℕ} (hAK : A < K)
    {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι} {A₁ A₂ I : Finset ι}
    (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I)
    {I' I_star I'_star : Finset ι} (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      mrmpisObjective M Xi (I_star \ I'_star) ≤ mrmpisObjective M Xi (I_star \ B)) :
    let c_bound :=
      Finset.univ.sup' Finset.univ_nonempty (fun θ_p ↦ repairedClassCurvBound M Xi D θ_p)
    Optimization.resilientGreedyFactor c_bound K A * mrmpisObjective M Xi (I_star \ I'_star) ≤
      mrmpisObjective M Xi (I \ I') ∧
      (HasUniquePenalties Xi →
        (∀ θ_p : Θ, ¬ ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
          surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i})) →
        c_bound < 1) := by
  dsimp only
  have hfac_le := Optimization.resilientGreedyFactor_anti
    (submodularCurvature_mrmpisObjective_nonneg M hXi D)
    (submodularCurvature_mrmpisObjective_le_sup_repairedClassCurvBound M hXi D) K A
  refine ⟨(mul_le_mul_of_nonneg_right hfac_le (mrmpisObjective_nonneg M hXi _)).trans
    (thm_surr_opt M hXi hAK hrun hI'sub hI'card hIstar_sub hIstar_card hI'star_min), ?_⟩
  intro huniq hnonred; rw [Finset.sup'_lt_iff]; intro θ_p _
  exact (repairedClassCurvBound_lt_one_iff M hXi huniq D θ_p).mpr (hnonred θ_p)

end SurrogateGuarantee

/-! ### 3. Properties of the Budget-Balancing Factor `h(K, A)` (`main.tex:658, 668–669`) -/

section BalanceFactorProperties

/-- `resilientBalanceFactor K A` is strictly positive, nonzero, and at most `1` for `A < K`. -/
theorem resilientBalanceFactor_bounds {K A : ℕ} (hAK : A < K) :
    0 < Optimization.resilientBalanceFactor K A ∧
      Optimization.resilientBalanceFactor K A ≠ 0 ∧
      Optimization.resilientBalanceFactor K A ≤ 1 :=
  ⟨Optimization.resilientBalanceFactor_pos K A, (Optimization.resilientBalanceFactor_pos K A).ne',
    Optimization.resilientBalanceFactor_le_one hAK⟩

/-- Boundary attainment `resilientBalanceFactor K 0 = 1` for `0 < K`. -/
theorem resilientBalanceFactor_zero {K : ℕ} (hK : 0 < K) :
    Optimization.resilientBalanceFactor K 0 = 1 := by
  apply le_antisymm (Optimization.resilientBalanceFactor_le_one hK)
  rw [Optimization.resilientBalanceFactor_def]; exact le_trans (by norm_num) (le_max_left _ _)

/-- Boundary attainment `resilientBalanceFactor K (K - 1) = 1` for `0 < K`. -/
theorem resilientBalanceFactor_sub_one {K : ℕ} (hK : 0 < K) :
    Optimization.resilientBalanceFactor K (K - 1) = 1 := by
  have hAK : K - 1 < K := by omega
  have hsub : K - (K - 1) = 1 := by omega
  apply le_antisymm (Optimization.resilientBalanceFactor_le_one hAK)
  rw [Optimization.resilientBalanceFactor_def, hsub]
  exact le_trans (by norm_num) (le_max_right _ _)

/-- Strict lower-bound comparison `2 / (K + 2) < 2 / (K + 1) ≤ resilientBalanceFactor K A`. -/
theorem two_div_add_two_lt_resilientBalanceFactor {K A : ℕ} (hAK : A < K) :
    2 / ((K : ℝ) + 2) < 2 / ((K : ℝ) + 1) ∧
      2 / ((K : ℝ) + 1) ≤ Optimization.resilientBalanceFactor K A :=
  ⟨div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith),
    Optimization.two_div_le_resilientBalanceFactor hAK⟩

/-- When `2 * A + 1 ≤ K`, `resilientBalanceFactor K A = 1 / (1 + A)`. -/
theorem resilientBalanceFactor_eq_left_of_two_mul_add_one_le {K A : ℕ} (hK : 2 * A + 1 ≤ K) :
    Optimization.resilientBalanceFactor K A = 1 / (1 + (A : ℝ)) := by
  rw [Optimization.resilientBalanceFactor_def, max_eq_left_iff]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 1 + A ≤ K - A))

/-- When `K ≤ 2 * A + 1` and `A < K`, `resilientBalanceFactor K A = 1 / (K - A)`. -/
theorem resilientBalanceFactor_eq_right_of_le_two_mul_add_one {K A : ℕ}
    (hK : K ≤ 2 * A + 1) (hAK : A < K) :
    Optimization.resilientBalanceFactor K A = 1 / ((K - A : ℕ) : ℝ) := by
  rw [Optimization.resilientBalanceFactor_def, max_eq_right_iff]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
    (by exact_mod_cast (by omega : K - A ≤ 1 + A))

/-- `resilientBalanceFactor K A` is non-increasing on `0 ≤ A₁ ≤ A₂` with `2 * A₂ + 1 ≤ K`. -/
theorem resilientBalanceFactor_anti_of_two_mul_add_one_le {K A₁ A₂ : ℕ}
    (hA : A₁ ≤ A₂) (hK : 2 * A₂ + 1 ≤ K) :
    Optimization.resilientBalanceFactor K A₂ ≤ Optimization.resilientBalanceFactor K A₁ := by
  rw [resilientBalanceFactor_eq_left_of_two_mul_add_one_le hK,
    resilientBalanceFactor_eq_left_of_two_mul_add_one_le (by omega)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hA])

/-- `resilientBalanceFactor K A` is non-increasing on `0 ≤ A₁ ≤ A₂ ≤ K / 2` (`A₂ < K`). -/
theorem resilientBalanceFactor_anti_of_two_mul_le {K A₁ A₂ : ℕ}
    (hA : A₁ ≤ A₂) (hK : 2 * A₂ ≤ K) (hAK : A₂ < K) :
    Optimization.resilientBalanceFactor K A₂ ≤ Optimization.resilientBalanceFactor K A₁ := by
  by_cases hodd : 2 * A₂ + 1 ≤ K
  · exact resilientBalanceFactor_anti_of_two_mul_add_one_le hA hodd
  · by_cases heq : A₁ = A₂
    · rw [heq]
    · rw [resilientBalanceFactor_eq_right_of_le_two_mul_add_one (by omega) hAK,
        resilientBalanceFactor_eq_left_of_two_mul_add_one_le (by omega)]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : 1 + A₁ ≤ K - A₂))

/-- `resilientBalanceFactor K A` is non-decreasing on `(K - 1) / 2 ≤ A₁ ≤ A₂ < K`. -/
theorem resilientBalanceFactor_mono_of_le_two_mul_add_one {K A₁ A₂ : ℕ}
    (hK : K ≤ 2 * A₁ + 1) (hA : A₁ ≤ A₂) (hAK : A₂ < K) :
    Optimization.resilientBalanceFactor K A₁ ≤ Optimization.resilientBalanceFactor K A₂ := by
  rw [resilientBalanceFactor_eq_right_of_le_two_mul_add_one hK (lt_of_le_of_lt hA hAK),
    resilientBalanceFactor_eq_right_of_le_two_mul_add_one (by omega) hAK]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
    (by exact_mod_cast (by omega : K - A₂ ≤ K - A₁))

/-- Finite counterexamples to the compiled Note on `h(K, A)` (`main.tex:668`): at `(K, A) = (4, 2)`
we have `2 / (4 + 2) < h(4, 2)` (showing `2 / (K + 2)` is never attained, and `2 / (K + 1)` is the
sharp minimum over `A < K`), `h(4, 1) = h(4, 2)` refutes strict decrease on `0 ≤ A ≤ K / 2`, and
at odd `K = 5` the increase already begins at `(5 - 1) / 2 = 2` (`h(5, 2) < h(5, 3)`). -/
theorem counterexample_resilientBalanceFactor_note :
    (0 < (4 : ℕ) ∧ (2 : ℕ) < 4 ∧
      2 / ((4 : ℝ) + 2) < Optimization.resilientBalanceFactor 4 2 ∧
      Optimization.resilientBalanceFactor 4 2 = 1 / 2) ∧
      ((1 : ℕ) < 2 ∧ 2 * (2 : ℕ) ≤ 4 ∧
        Optimization.resilientBalanceFactor 4 1 = Optimization.resilientBalanceFactor 4 2) ∧
      ((2 : ℕ) < 3 ∧ (3 : ℕ) < 5 ∧ (5 : ℕ) ≤ 2 * 2 + 1 ∧
        Optimization.resilientBalanceFactor 5 2 < Optimization.resilientBalanceFactor 5 3) := by
  have h42 : Optimization.resilientBalanceFactor 4 2 = 1 / 2 := by
    rw [Optimization.resilientBalanceFactor_def]; norm_num
  have h41 : Optimization.resilientBalanceFactor 4 1 = 1 / 2 := by
    rw [Optimization.resilientBalanceFactor_def]; norm_num
  have h52 : Optimization.resilientBalanceFactor 5 2 = 1 / 3 := by
    rw [Optimization.resilientBalanceFactor_def]; norm_num
  have h53 : Optimization.resilientBalanceFactor 5 3 = 1 / 2 := by
    rw [Optimization.resilientBalanceFactor_def]; norm_num
  refine ⟨⟨by omega, by omega, by rw [h42]; norm_num, h42⟩,
    ⟨by omega, by omega, by rw [h41, h42]⟩,
    ⟨by omega, by omega, by omega, by rw [h52, h53]; norm_num⟩⟩

end BalanceFactorProperties

/-! ### 4. Remark 3: Unit Curvature and Oblivious Comparison -/

section Remark3

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι]
  [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]

/-- At unit curvature `c = 1`, `resilientGreedyFactor 1 K A = h(K, A) * (1 - exp (-1))`. -/
theorem resilientGreedyFactor_one (K A : ℕ) :
    Optimization.resilientGreedyFactor 1 K A =
      Optimization.resilientBalanceFactor K A * (1 - Real.exp (-1)) := by
  rw [Optimization.resilientGreedyFactor_eq_div one_ne_zero K A, sub_self,
    max_eq_right (Optimization.resilientBalanceFactor_pos K A).le, div_one]

/-- Unit-curvature specialization `c_Γ = 1` of the M-RMPIS worst-case guarantee (`A < K`). -/
theorem remark_robust_submod_curv_one (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) {D : Finset ι} {K A : ℕ} (hAK : A < K)
    (hc1 : Optimization.submodularCurvature (mrmpisObjective M Xi) D = 1)
    {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset ι} {A₁ A₂ I : Finset ι}
    (hrun : IsMrmpisAlg2Run M Xi D K A A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I)
    {I' I_star I'_star : Finset ι} (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      mrmpisObjective M Xi (I_star \ I'_star) ≤ mrmpisObjective M Xi (I_star \ B)) :
    Optimization.resilientBalanceFactor K A * (1 - Real.exp (-1)) *
        mrmpisObjective M Xi (I_star \ I'_star) ≤ mrmpisObjective M Xi (I \ I') := by
  rw [← resilientGreedyFactor_one K A, ← hc1]
  exact thm_surr_opt M hXi hAK hrun hI'sub hI'card hIstar_sub hIstar_card hI'star_min

/-- Applying `obliviousGreedySet` with `Nat.ceil (β * A)` to M-RMPIS yields `γ = 1` and the
corresponding `obliviousGreedyFactor` worst-case bound at `γ = 1`. -/
theorem remark_robust_submod_alg1_on_mrmpis [Fintype ι] (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) {D : Finset ι} {K A : ℕ} {β : ℝ}
    (hAK : A < K) (hβ : 1 ≤ β) (hceil : Nat.ceil (β * (A : ℝ)) ≤ K)
    {I' I_star I'_star : Finset ι}
    (hI'sub : I' ⊆
      Optimization.obliviousGreedySet (mrmpisObjective M Xi) D K (Nat.ceil (β * (A : ℝ))))
    (hI'card : I'.card ≤ A) (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      mrmpisObjective M Xi (I_star \ I'_star) ≤ mrmpisObjective M Xi (I_star \ B)) :
    submodularityRatio (mrmpisObjective M Xi) D (K - A) = 1 ∧
      Optimization.obliviousGreedyFactor 1
          (Optimization.bipartiteSubadditivityRatio (mrmpisObjective M Xi) D)
          (Optimization.invGenCurvature (mrmpisObjective M Xi) D)
          (Optimization.superadditivityRatio (mrmpisObjective M Xi) D)
          β K A (Nat.ceil (β * (A : ℝ))) *
        mrmpisObjective M Xi (I_star \ I'_star) ≤
      mrmpisObjective M Xi
        (Optimization.obliviousGreedySet (mrmpisObjective M Xi) D K
          (Nat.ceil (β * (A : ℝ))) \ I') := by
  have hmono : Monotone (mrmpisObjective M Xi) := fun _ _ hsub ↦ mrmpisObjective_mono M hXi hsub
  have hγ : submodularityRatio (mrmpisObjective M Xi) D (K - A) = 1 :=
    hmono.submodularityRatio_eq_one_of_isSubmodular (mrmpisObjective_submodular M hXi) D (by omega)
  refine ⟨hγ, ?_⟩; rw [← hγ]
  exact Optimization.obliviousGreedySet_approx_of_ceil hmono (mrmpisObjective_empty M hXi).ge
    hAK hβ hceil hI'sub hI'card hIstar_sub hIstar_card hI'star_min

end Remark3

/-! ### 5. Concrete Intended-Domain M-RMPIS Witness (`Θ = Fin 3`, `ι = Fin 3`, `K = 2, A = 1`) -/

section ConcreteWitness

private noncomputable def witPenaltyMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 1 / 3 | 0, 2 => 2 / 3
    | 1, 0 => 2 / 3 | 1, 1 => 0 | 1, 2 => 1 / 3
    | 2, 0 => 1 / 3 | 2, 1 => 2 / 3 | 2, 2 => 0

private lemma witPenaltyMatrix_props :
    IsPenaltyMatrix witPenaltyMatrix ∧ HasUniquePenalties witPenaltyMatrix := by
  refine ⟨(isPenaltyMatrix_iff witPenaltyMatrix).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
    (hasUniquePenalties_iff witPenaltyMatrix).mpr fun p i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [witPenaltyMatrix]
  · fin_cases i <;> norm_num [witPenaltyMatrix, Fin.sum_univ_three]
  · fin_cases i <;> simp [witPenaltyMatrix]
  · fin_cases p <;> fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | norm_num [witPenaltyMatrix]

private noncomputable def witObsModel :
    ObservationModel (Fin 3) (Fin 3) (fun _ ↦ Fin 2) where
  lik i θ o :=
    if i = 0 then if θ = 0 then (if o = 0 then 1 / 4 else 3 / 4) else 1 / 2
    else if i = 1 then if θ = 1 then (if o = 0 then 1 / 4 else 3 / 4) else 1 / 2 else 1 / 2
  lik_pos i θ o := by fin_cases i <;> fin_cases θ <;> fin_cases o <;> norm_num
  sum_lik_eq_one i θ := by fin_cases i <;> fin_cases θ <;> simp [Fin.sum_univ_two] <;> norm_num

private lemma wit_mrmpis_values :
    mrmpisObjective witObsModel witPenaltyMatrix {0} = 2 ∧
      mrmpisObjective witObsModel witPenaltyMatrix {1} = 2 ∧
      mrmpisObjective witObsModel witPenaltyMatrix {2} = 0 ∧
      mrmpisObjective witObsModel witPenaltyMatrix {0, 1} = 3 ∧
      mrmpisObjective witObsModel witPenaltyMatrix {0, 2} = 2 ∧
      mrmpisObjective witObsModel witPenaltyMatrix {1, 2} = 2 ∧
      mrmpisObjective witObsModel witPenaltyMatrix Finset.univ = 3 := by
  have hs0 : witObsModel.obsEquivSet 0 {0} = {0} ∧ witObsModel.obsEquivSet 1 {0} = {1, 2} ∧
      witObsModel.obsEquivSet 2 {0} = {1, 2} := by
    refine ⟨?_, ?_, ?_⟩
    all_goals ext θ; rw [witObsModel.mem_obsEquivSet_singleton_iff]
    all_goals fin_cases θ <;> simp [witObsModel, Fin.forall_fin_two]
  have hs1 : witObsModel.obsEquivSet 0 {1} = {0, 2} ∧ witObsModel.obsEquivSet 1 {1} = {1} ∧
      witObsModel.obsEquivSet 2 {1} = {0, 2} := by
    refine ⟨?_, ?_, ?_⟩
    all_goals ext θ; rw [witObsModel.mem_obsEquivSet_singleton_iff]
    all_goals fin_cases θ <;> simp [witObsModel, Fin.forall_fin_two]
  have hs2 : ∀ θ_p : Fin 3, witObsModel.obsEquivSet θ_p {2} = Finset.univ := fun θ_p ↦ by
    ext θ; rw [witObsModel.mem_obsEquivSet_singleton_iff]; simp [witObsModel]
  have hΓ_ins2 : ∀ S : Finset (Fin 3), mrmpisObjective witObsModel witPenaltyMatrix (insert 2 S) =
      mrmpisObjective witObsModel witPenaltyMatrix S := fun S ↦ by
    have hins : ∀ θ_p, witObsModel.obsEquivSet θ_p (insert 2 S) = witObsModel.obsEquivSet θ_p S :=
      fun θ_p ↦ by rw [witObsModel.obsEquivSet_insert, hs2, Finset.univ_inter]
    simp only [mrmpisObjective_apply, surrogateClassUtility_apply, totalPenalty_apply, hins]
  have h0 : mrmpisObjective witObsModel witPenaltyMatrix {0} = 2 := by
    simp only [mrmpisObjective_apply, Fin.sum_univ_three, surrogateClassUtility_apply,
      totalPenalty_apply, hs0.1, hs0.2.1, hs0.2.2]; norm_num [witPenaltyMatrix]
  have h1 : mrmpisObjective witObsModel witPenaltyMatrix {1} = 2 := by
    simp only [mrmpisObjective_apply, Fin.sum_univ_three, surrogateClassUtility_apply,
      totalPenalty_apply, hs1.1, hs1.2.1, hs1.2.2]; norm_num [witPenaltyMatrix]
  have h2 : mrmpisObjective witObsModel witPenaltyMatrix {2} = 0 :=
    (by decide : ({2} : Finset (Fin 3)) = insert 2 ∅) ▸
      (hΓ_ins2 ∅).trans (mrmpisObjective_empty witObsModel witPenaltyMatrix_props.1)
  have h01_u : ({0, 1} : Finset (Fin 3)) = {0} ∪ {1} := by decide
  have hu01 : witObsModel.obsEquivSet 0 {0, 1} = {0} ∧ witObsModel.obsEquivSet 1 {0, 1} = {1} ∧
      witObsModel.obsEquivSet 2 {0, 1} = {2} :=
    ⟨by rw [h01_u, witObsModel.obsEquivSet_union, hs0.1, hs1.1]; decide,
      by rw [h01_u, witObsModel.obsEquivSet_union, hs0.2.1, hs1.2.1]; decide,
      by rw [h01_u, witObsModel.obsEquivSet_union, hs0.2.2, hs1.2.2]; decide⟩
  have h01_val : mrmpisObjective witObsModel witPenaltyMatrix {0, 1} = 3 := by
    simp only [mrmpisObjective_apply, Fin.sum_univ_three, surrogateClassUtility_apply,
      totalPenalty_apply, hu01.1, hu01.2.1, hu01.2.2]; norm_num [witPenaltyMatrix]
  exact ⟨h0, h1, h2, h01_val,
    (by decide : ({0, 2} : Finset (Fin 3)) = insert 2 {0}) ▸ (hΓ_ins2 {0}).trans h0,
    (by decide : ({1, 2} : Finset (Fin 3)) = insert 2 {1}) ▸ (hΓ_ins2 {1}).trans h1,
    (by decide : (Finset.univ : Finset (Fin 3)) = insert 2 {0, 1}) ▸ (hΓ_ins2 {0, 1}).trans h01_val⟩

private lemma wit_curv_eq_half :
    Optimization.submodularCurvature
      (mrmpisObjective witObsModel witPenaltyMatrix) Finset.univ = 1 / 2 := by
  rcases wit_mrmpis_values with ⟨h0, h1, h2, _, h02, h12, huniv⟩
  let Γ := mrmpisObjective witObsModel witPenaltyMatrix
  have hmr0 := marginalReturn_empty_of_map_empty
    (mrmpisObjective_empty witObsModel witPenaltyMatrix_props.1)
  have hact : Optimization.activeCurvatureElems Γ Finset.univ = ({0, 1} : Finset (Fin 3)) := by
    ext e; rw [Optimization.mem_activeCurvatureElems_iff, hmr0]
    fin_cases e
    · dsimp only [Fin.zero_eta]; rw [Finset.mem_insert, eq_self, true_or, iff_true, h0]; norm_num
    · dsimp only [Fin.mk_one]; rw [h1]; exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, by norm_num⟩⟩
    · dsimp only [Fin.reduceFinMk]; rw [h2]; exact ⟨fun h ↦ (h.2 rfl).elim, by decide⟩
  have hne : (Optimization.activeCurvatureElems Γ Finset.univ).Nonempty := by rw [hact]; decide
  rw [Optimization.submodularCurvature_def]; dsimp only [Γ] at hne; simp only [hne, ↓reduceDIte]
  have hs0 : (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} := by decide
  have hs1 : (Finset.univ : Finset (Fin 3)) \ {1} = {0, 2} := by decide
  have hinf : (Optimization.activeCurvatureElems Γ Finset.univ).inf' hne
      (fun e ↦ (Γ Finset.univ - Γ (Finset.univ \ {e})) / marginalReturn Γ e ∅) = 1 / 2 := by
    apply le_antisymm
    · refine (Finset.inf'_le
        (fun e ↦ (Γ Finset.univ - Γ (Finset.univ \ {e})) / marginalReturn Γ e ∅)
        (by rw [hact]; decide : (0 : Fin 3) ∈ _)).trans ?_
      dsimp only [Γ]; rw [hmr0, hs0, huniv, h12, h0]; norm_num
    · rw [Finset.le_inf'_iff]; intro e he; rw [hact] at he
      rcases Finset.mem_insert.mp he with rfl | he1
      · dsimp only [Γ]; rw [hmr0, hs0, huniv, h12, h0]; norm_num
      · rw [Finset.mem_singleton.mp he1]; dsimp only [Γ]; rw [hmr0, hs1, huniv, h02, h1]; norm_num
  rw [hinf]; norm_num

private lemma wit_alg2_output_eq {A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset (Fin 3)}
    {A₁ A₂ I : Finset (Fin 3)}
    (hrun : IsMrmpisAlg2Run witObsModel witPenaltyMatrix Finset.univ 2 1
      A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I) : I = ({0, 1} : Finset (Fin 3)) := by
  rcases wit_mrmpis_values with ⟨h0, h1, h2, _, _, _, _⟩
  have hmr0 := marginalReturn_empty_of_map_empty
    (mrmpisObjective_empty witObsModel witPenaltyMatrix_props.1)
  rcases Optimization.isResilientGreedyRun_iff.mp hrun.isResilientGreedyRun with
    ⟨htop, hgreedy, hI⟩
  rcases Optimization.isTopSingletonSet_iff.mp htop with ⟨_, hA₁_card, hA₁_max⟩
  have hcard1 : A₁.card = 1 := by simpa using hA₁_card
  have h2_not_A₁ : (2 : Fin 3) ∉ A₁ := fun h2A₁ ↦ by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1; rw [ha] at h2A₁ hA₁_max
    have ha2 : a = 2 := (Finset.mem_singleton.mp h2A₁).symm; subst ha2
    linarith [hA₁_max 2 (Finset.mem_singleton_self 2) 0 (by decide)]
  obtain ⟨hpref, hA₂_eq⟩ := Optimization.IsGreedyFamilyRun.card_prefix_and_out_eq hgreedy
  have hmin1 : min (2 - A₁.card) ((Finset.univ : Finset (Fin 3)) \ A₁).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A₁), hcard1]; decide
  rw [hmin1] at hpref hA₂_eq
  rcases isGreedyFamilyRun_iff.mp hgreedy with ⟨hseq0, hsteps, _⟩
  rcases isGreedyFamilyStep_iff.mp (hsteps 0) with ⟨hemp, _⟩ | ⟨x, _, hins, hxmax⟩
  · exact False.elim (((hpref 0 (by omega)).2 (by omega)).ne_empty hemp)
  · have hA₂_singleton : A₂ = {x} := hA₂_eq.trans (hins.trans (hseq0 ▸ rfl))
    have h2_not_A₂ : (2 : Fin 3) ∉ A₂ := by
      rw [hA₂_singleton, Finset.mem_singleton]; rintro rfl
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1; fin_cases a
      · have hle := hxmax 1 (by
          rw [mem_greedyCandidates_iff, hseq0, hcard1, ha]; exact ⟨by decide, by decide, by decide⟩)
        rw [hseq0, hmr0, hmr0, h1, h2] at hle; linarith
      · have hle := hxmax 0 (by
          rw [mem_greedyCandidates_iff, hseq0, hcard1, ha]; exact ⟨by decide, by decide, by decide⟩)
        rw [hseq0, hmr0, hmr0, h0, h2] at hle; linarith
      · exact h2_not_A₁ (ha ▸ Finset.mem_singleton_self 2)
    have hI_sub : I ⊆ ({0, 1} : Finset (Fin 3)) := fun z hz ↦ by
      rw [hI, Finset.mem_union] at hz
      fin_cases z <;> [decide; decide; exact False.elim (hz.elim h2_not_A₁ h2_not_A₂)]
    exact Finset.eq_of_subset_of_card_le hI_sub
      (by rw [hrun.card_eq (by omega) (by decide)]; decide)

/-- Genuine 3-hypothesis, 3-sensor M-RMPIS instance (`K = 2, A = 1`) satisfying `IsPenaltyMatrix`
and `HasUniquePenalties` with `c_Γ = 1 / 2` (`0 < c_Γ < 1`), strictly positive
`resilientGreedyFactor`, and exact global max-min optimality of `mrmpisRobustGreedySet`. -/
theorem exists_nontrivial_mrmpis_robust_greedy_guarantee :
    ∃ (M : ObservationModel (Fin 3) (Fin 3) (fun _ ↦ Fin 2))
      (Xi : Matrix (Fin 3) (Fin 3) ℝ)
      (A₁_seq R₁_seq A₂_seq R₂_seq : ℕ → Finset (Fin 3)) (A₁ A₂ : Finset (Fin 3)),
      let D : Finset (Fin 3) := Finset.univ
      let I := mrmpisRobustGreedySet M Xi D 2 1
      let c_Γ := Optimization.submodularCurvature (mrmpisObjective M Xi) D
      IsPenaltyMatrix Xi ∧ HasUniquePenalties Xi ∧
      IsMrmpisAlg2Run M Xi D 2 1 A₁_seq R₁_seq A₂_seq R₂_seq A₁ A₂ I ∧
      c_Γ = 1 / 2 ∧ 0 < c_Γ ∧ c_Γ < 1 ∧ 0 < Optimization.resilientGreedyFactor c_Γ 2 1 ∧
      I = ({0, 1} : Finset (Fin 3)) ∧ I.card = 2 ∧
      IsMrmpisMaxMinOpt M Xi D 2 1 I ∧ worstCaseMrmpisUtility M Xi 1 I = 2 ∧
      ∀ I' ⊆ I, I'.card ≤ 1 →
        Optimization.resilientGreedyFactor c_Γ 2 1 * worstCaseMrmpisUtility M Xi 1 I ≤
          mrmpisObjective M Xi (I \ I') := by
  rcases wit_mrmpis_values with ⟨h0, h1, h2, h01, _, h12, _⟩
  obtain ⟨A₁_seq, R₁_seq, A₂_seq, R₂_seq, A₁, A₂, hrun⟩ :=
    exists_isMrmpisAlg2Run_mrmpisRobustGreedySet witObsModel witPenaltyMatrix Finset.univ 2 1
  have hI_eq : mrmpisRobustGreedySet witObsModel witPenaltyMatrix Finset.univ 2 1 =
      ({0, 1} : Finset (Fin 3)) := wit_alg2_output_eq hrun
  have hfac_pos : 0 < Optimization.resilientGreedyFactor (1 / 2 : ℝ) 2 1 := by
    rw [Optimization.resilientGreedyFactor_eq_div (by norm_num) 2 1]
    have hbal : 0 < max (1 - (1 / 2 : ℝ)) (Optimization.resilientBalanceFactor 2 1) :=
      lt_of_lt_of_le (Optimization.resilientBalanceFactor_pos 2 1) (le_max_right _ _)
    have hexp : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) < 0)]
    positivity
  have hwc_01 : worstCaseMrmpisUtility witObsModel witPenaltyMatrix 1 {0, 1} = 2 := by
    rw [worstCaseMrmpisUtility_apply]
    have hatt01 : attackSubsets 1 ({0, 1} : Finset (Fin 3)) = {∅, {0}, {1}} := by
      ext B; rw [mem_attackSubsets_iff]; revert B; decide
    apply le_antisymm
    · refine (Finset.inf'_le (fun I' ↦ mrmpisObjective witObsModel witPenaltyMatrix ({0, 1} \ I'))
        (by rw [mem_attackSubsets_iff]; decide : ({0} : Finset (Fin 3)) ∈ _)).trans_eq ?_
      rw [(by decide : ({0, 1} : Finset (Fin 3)) \ {0} = {1}), h1]
    · rw [Finset.le_inf'_iff]; intro B hB; rw [hatt01] at hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · rw [Finset.sdiff_empty, h01]; norm_num
      · rcases Finset.mem_insert.mp hB with rfl | hB
        · rw [(by decide : ({0, 1} : Finset (Fin 3)) \ {0} = {1}), h1]
        · rw [Finset.mem_singleton.mp hB,
            (by decide : ({0, 1} : Finset (Fin 3)) \ {1} = {0}), h0]
  have hopt_01 : IsMrmpisMaxMinOpt witObsModel witPenaltyMatrix Finset.univ 2 1 {0, 1} := by
    rw [isMrmpisMaxMinOpt_iff, hwc_01]
    refine ⟨by rw [mem_budgetSubsets_iff]; decide, fun J _ ↦ ?_⟩
    rw [worstCaseMrmpisUtility_apply]
    let B : Finset (Fin 3) := if (0 : Fin 3) ∈ J then {0} else J ∩ {1}
    have hB_mem : B ∈ attackSubsets 1 J := by
      rw [mem_attackSubsets_iff]; dsimp only [B]; split_ifs with h0J
      · exact ⟨Finset.singleton_subset_iff.mpr h0J, by decide⟩
      · exact ⟨Finset.inter_subset_left,
          (Finset.card_le_card Finset.inter_subset_right).trans (by decide)⟩
    refine (Finset.inf'_le (fun S ↦ mrmpisObjective witObsModel witPenaltyMatrix (J \ S))
      hB_mem).trans ?_
    dsimp only [B]; split_ifs with h0J
    · refine (mrmpisObjective_mono witObsModel witPenaltyMatrix_props.1 fun z hz ↦ ?_).trans_eq h12
      fin_cases z <;>
        [exact False.elim ((Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton_self 0)); decide;
          decide]
    · refine (mrmpisObjective_mono witObsModel witPenaltyMatrix_props.1 fun z hz ↦ ?_).trans
        (by rw [h2]; norm_num)
      rcases Finset.mem_sdiff.mp hz with ⟨hzJ, hzI⟩
      fin_cases z
      · exact False.elim (h0J hzJ)
      · exact False.elim (hzI (Finset.mem_inter.mpr ⟨hzJ, Finset.mem_singleton_self 1⟩))
      · decide
  refine ⟨witObsModel, witPenaltyMatrix, A₁_seq, R₁_seq, A₂_seq, R₂_seq, A₁, A₂,
    witPenaltyMatrix_props.1, witPenaltyMatrix_props.2, hrun,
    wit_curv_eq_half, by rw [wit_curv_eq_half]; norm_num, by rw [wit_curv_eq_half]; norm_num,
    by rw [wit_curv_eq_half]; exact hfac_pos, hI_eq, by rw [hI_eq]; decide,
    by rw [hI_eq]; exact hopt_01, by rw [hI_eq]; exact hwc_01, fun I' hI'sub hI'card ↦ ?_⟩
  have hmem_I : mrmpisRobustGreedySet witObsModel witPenaltyMatrix Finset.univ 2 1 ∈
      budgetSubsets 2 Finset.univ := by rw [mem_budgetSubsets_iff, hI_eq]; decide
  refine (thm_surr_opt_worstCase witObsModel witPenaltyMatrix_props.1
    (by omega : 1 < 2) hrun hmem_I).trans ?_
  rw [worstCaseMrmpisUtility_apply]
  exact Finset.inf'_le
    (fun S ↦ mrmpisObjective witObsModel witPenaltyMatrix
      (mrmpisRobustGreedySet witObsModel witPenaltyMatrix Finset.univ 2 1 \ S))
    (mem_attackSubsets_iff.mpr ⟨hI'sub, hI'card⟩)

end ConcreteWitness

end Papers.arxiv_2502_14738
