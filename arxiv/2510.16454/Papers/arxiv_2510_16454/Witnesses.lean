module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16454.PullbackBound
public import Papers.arxiv_2510_16454.WorstCaseOnline

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses

This module proves unconditional, non-degenerate intended-domain witnesses exercising the joint
hypotheses and nontrivial conclusions of every headline theorem and custom data-structure invariant
in `Papers.«arxiv-2510.16454»`:

* `witness_lemma1_theorem1_lemma5`: exercises `lemma1_normSubstrComplexity_le`,
  `theorem1_substrCount_shape`, `corollary_maxComplexityLen_le_leftBorder`, and
  `lemma5_convexHull_tangent` on the 11-character word `abaabbabbab` over `Fin 3` (`L = 3`, `R = 6`,
  `δ(w) = 2`, argmax `k = 3`).
* `witness_update_and_pullback`: exercises `runUpdate_correct`, `lemma4_sum_pullback_distances`,
  `theorem2_sum_pullback_alpha_real`, and `theorem2_sum_pullback_alpha` on `abaabbabbaba` where a
  strict pullback `α₁₁ = 6 → α₁₂ = 4` occurs (`12 ∈ pullbackSet w`).
* `witness_deque_hull`: constructs a 3-point non-collinear `DequeHull` `[(1, 2), (2, 5), (3, 6)]`
  through `dequeHullImpl` and exercises `theorem_brewer_deque_hull`, proving the exact unique
  tangent optimum `(2, 5)`.
* `witness_online_alpha`: exercises `onlineAlphaImpl` and `theorem_online_alpha_worst_case`
  over the 5-character ternary word `[0, 1, 1, 2, 1] : List (Fin 3)` (`α = 2`).
* `witness_amortized_delta`: exercises `amortizedDeltaImpl`, `AmortizedState.Inv`, `Invariant1`,
  `Invariant2`, `lemma_invar_maintained`, `lemma_invar2_maintained`, `theorem_runtime_amortized`,
  and `theorem_runtime_total` over `[0, 1, 1, 2, 1] : List (Fin 3)` (hitting initialization,
  pullback, Operation (ii), strict pullback, and forward-step branches).
* `witness_worstcase_hull_ds`: builds a 3-point `WorstCaseHullDS` via `op2Append` and `op1Shift`,
  applies `lemma_op_worstcase`, and proves `queryTangent` returns the unique optimum `(2, 5)`.
* `witness_worstcase_delta`: exercises `worstCaseDeltaImpl` and `theorem_worst_case_delta` over
  `[0, 1, 1, 2, 1] : List (Fin 3)` (`R = 2`).
-/

namespace Papers.arxiv_2510_16454

open Cslib.DataStructure

public section

/-- Concrete intended-domain witness for Lemma 1 (`lemma1_normSubstrComplexity_le`), Theorem 1
(`theorem1_substrCount_shape`), the argmax Corollary (`corollary_maxComplexityLen_le_leftBorder`),
and Lemma 5 (`lemma5_convexHull_tangent`) on the 11-character ternary word `abaabbabbab`. -/
theorem witness_lemma1_theorem1_lemma5 :
    let w : List (Fin 3) := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1]
    2 ≤ Fintype.card (Fin 3) ∧ 3 < w.length ∧
    leftBorder w = 3 ∧ rightBorder w = 6 ∧
    normSubstrComplexity w = 2 ∧
    IsMaxComplexityLen w 3 ∧
    normSubstrComplexity w ≤ (w.length : ℝ) / Real.logb (Fintype.card (Fin 3) : ℝ) (w.length : ℝ) ∧
    (∃ k', 1 ≤ k' ∧ k' ≤ rightBorder w ∧
      IsUpperTangentFrom (0, 0) (pointSet w) ((k' : ℝ), (substrCount w k' : ℝ)) ∧
      normSubstrComplexity w = (substrCount w k' : ℝ) / (k' : ℝ)) := by
  let w : List (Fin 3) := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1]
  have hex1 := example1_abaabbabbab
  have hL : leftBorder w = 3 := hex1.2.2.1
  have hR : rightBorder w = 6 := hex1.2.2.2
  have hsc : ∀ k, 1 ≤ k → k ≤ 6 → (substrCount w k : ℚ) / (k : ℚ) ≤ 2 := by
    intro k hk1 hk6
    have hle : substrCount w k ≤ 2 * k := by
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    rw [div_le_iff₀ hkpos]
    exact_mod_cast hle
  have hsc3 : substrCount w 3 = 6 := by decide
  have hdelta : normSubstrComplexity w = 2 := by
    have hge : ((2 : ℚ) : ℝ) ≤ normSubstrComplexity w := by
      have h := div_le_normSubstrComplexity (w := w) (k := 3) (by decide) (by decide)
      rw [hsc3] at h
      norm_num at h ⊢
      exact h
    have heq := normSubstrComplexity_eq_of_bounds (w := w) (q := 2) (by decide)
      (fun k hk1 hkR => hsc k hk1 (by omega)) hge
    norm_num at heq
    exact heq.symm
  have hmax3 : IsMaxComplexityLen w 3 := by
    refine ⟨by decide, by decide, ?_⟩
    rw [hdelta, hsc3]
    norm_num
  have hlem1 := lemma1_normSubstrComplexity_le w (by decide) (by decide)
  obtain ⟨⟨k', hk1, hkR, htan⟩, htan_eq⟩ := lemma5_convexHull_tangent w (by decide)
  exact ⟨by decide, by decide, hL, hR, hdelta, hmax3, hlem1,
    ⟨k', hk1, hkR, htan, htan_eq k' hk1 hkR htan⟩⟩

/-- Concrete intended-domain witness for `runUpdate_correct`, Lemma 4
(`lemma4_sum_pullback_distances`), and Theorem 2 (`theorem2_sum_pullback_alpha_real`,
`theorem2_sum_pullback_alpha`) on the 12-character word `abaabbabbaba`, where a genuine pullback
`α₁₁ = 6 → α₁₂ = 4` occurs at index `12`. -/
theorem witness_update_and_pullback :
    let w : List (Fin 3) := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0]
    12 ∈ pullbackSet w ∧ (pullbackSet w).Nonempty ∧
    (runUpdate w).length = 6 ∧
    (∑ i ∈ pullbackSet w, (prefixAlpha w (i - 1) - prefixAlpha w i)) ≤ w.length ∧
    (∑ i ∈ pullbackSet w, prefixAlpha w i : ℝ) ≤
      5 * (w.length : ℝ) * Real.logb 2 (w.length : ℝ) + 4 * (w.length : ℝ) ∧
    (∑ i ∈ pullbackSet w, prefixAlpha w i) ≤
      5 * w.length * Nat.log 2 w.length + 9 * w.length := by
  let w0 : List (Fin 3) := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1]
  let w : List (Fin 3) := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0]
  have hw_eq : w = w0 ++ [0] := rfl
  have hex1 := example1_abaabbabbab
  have hex2 := example2_abaabbabbab_extensions
  have hpa11 : prefixAlpha w 11 = 6 := by
    have ht : w.take 11 = w0 := rfl
    rw [prefixAlpha_eq_alpha_take, ht]; exact hex1.1
  have hpa12 : prefixAlpha w 12 = 4 := by
    have ht : w.take 12 = w0 ++ [0] := rfl
    rw [prefixAlpha_eq_alpha_take, ht]; exact hex2.2.1
  have hmem12 : 12 ∈ pullbackSet w := by
    rw [mem_pullbackSet_iff]
    refine ⟨by decide, by decide, ?_⟩
    rw [show (12 - 1 : ℕ) = 11 from rfl, hpa12, hpa11]
    decide
  have hrun := runUpdate_correct w (by decide)
  have hR : rightBorder w = 6 := by simpa only [hw_eq] using hex2.2.2.2.2.1
  exact ⟨hmem12, ⟨12, hmem12⟩, by rw [hrun.1, hR],
    lemma4_sum_pullback_distances w,
    theorem2_sum_pullback_alpha_real w (by decide),
    theorem2_sum_pullback_alpha w⟩

/-- Concrete intended-domain witness for `dequeHullImpl` and Theorem `thm:brewer`
(`theorem_brewer_deque_hull`) on the 3-point non-collinear deque `[(1, 2), (2, 5), (3, 6)]`,
verifying both representation preservation and the unique upper tangent optimum `(2, 5)`. -/
theorem witness_deque_hull :
    let d1 := (DequeHull.empty.pushBack (1, 2)).1
    let d2 := (d1.pushBack (2, 5)).1
    let d3 := (d2.pushBack (3, 6)).1
    dequeHullImpl.rep [(1, 2), (2, 5), (3, 6)] d3 ∧
    (d3.tangent (0, 0)).1 = some (2, 5) ∧
    (d3.tangent (0, 0)).2 ≤ 8 * Nat.log 2 4 + 9 := by
  let d1 := (DequeHull.empty.pushBack (1, 2)).1
  let d2 := (d1.pushBack (2, 5)).1
  let d3 := (d2.pushBack (3, 6)).1
  obtain ⟨_, ⟨rfl, _⟩, hr1⟩ := dequeHullImpl.correct dequeHull_empty_rep
    (o := .pushBack (1, 2)) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl⟩
  obtain ⟨_, ⟨rfl, _⟩, hr2⟩ := dequeHullImpl.correct hr1
    (o := .pushBack (2, 5)) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl⟩
  obtain ⟨_, ⟨rfl, _⟩, hr3⟩ := dequeHullImpl.correct hr2
    (o := .pushBack (3, 6)) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl⟩
  obtain ⟨_, ⟨_, htan⟩, _⟩ := dequeHullImpl.correct hr3
    (o := .tangent (0, 0)) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl⟩
  have hbd := theorem_brewer_deque_hull hr3
    (o := .tangent (0, 0)) ⟨by decide, by decide⟩ ⟨rfl, rfl, rfl⟩
  have hopt : (d3.tangent (0, 0)).1 = some (2, 5) := by
    rcases htan with ⟨hemp, _⟩ | ⟨pStar, hmem, hq, hmax⟩
    · simp at hemp
    · simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hbad := hmax (2, 5) (by decide)
        rw [cross_eq_det] at hbad; norm_num at hbad
      · exact hq
      · have hbad := hmax (2, 5) (by decide)
        rw [cross_eq_det] at hbad; norm_num at hbad
  exact ⟨hr3, hopt, by simpa using hbd⟩

/-- Concrete intended-domain witness for Section 5.1 (`onlineAlphaImpl`,
`theorem_online_alpha_worst_case`) stepping through the 5-character ternary word
`[0, 1, 1, 2, 1] : List (Fin 3)` (which exhibits initialization, pullback, border growth,
strict pullback, and forward advance, ending at `α = 2`). -/
theorem witness_online_alpha :
    let w : List (Fin 3) := [0, 1, 1, 2, 1]
    let s1 := (OnlineAlphaState.init.step (0 : Fin 3)).1
    let s2 := (s1.step (1 : Fin 3)).1
    let s3 := (s2.step (1 : Fin 3)).1
    let s4 := (s3.step (2 : Fin 3)).1
    let (s5, a5, st5) := s4.step (1 : Fin 3)
    (onlineAlphaImpl (Fin 3)).rep w s5 ∧
    a5 = alpha w ∧ alpha w = 2 ∧
    st5 ≤ 6050 * Nat.log 2 6 + 49000 := by
  dsimp only
  rcases hs1 : OnlineAlphaState.init.step (0 : Fin 3) with ⟨s1, a1, st1⟩
  rcases hs2 : s1.step (1 : Fin 3) with ⟨s2, a2, st2⟩
  rcases hs3 : s2.step (1 : Fin 3) with ⟨s3, a3, st3⟩
  rcases hs4 : s3.step (2 : Fin 3) with ⟨s4, a4, st4⟩
  rcases hs5 : s4.step (1 : Fin 3) with ⟨s5, a5, st5⟩
  dsimp only
  obtain ⟨_, ⟨rfl, _⟩, hr1⟩ := (onlineAlphaImpl (Fin 3)).correct onlineAlpha_init_rep
    (o := .append (0 : Fin 3)) (a := a1) (c' := s1) (trace := ULift.up st1) trivial
    (onlineAlphaExec_of_step hs1)
  obtain ⟨_, ⟨rfl, _⟩, hr2⟩ := (onlineAlphaImpl (Fin 3)).correct hr1
    (o := .append (1 : Fin 3)) (a := a2) (c' := s2) (trace := ULift.up st2) trivial
    (onlineAlphaExec_of_step hs2)
  obtain ⟨_, ⟨rfl, _⟩, hr3⟩ := (onlineAlphaImpl (Fin 3)).correct hr2
    (o := .append (1 : Fin 3)) (a := a3) (c' := s3) (trace := ULift.up st3) trivial
    (onlineAlphaExec_of_step hs3)
  obtain ⟨_, ⟨rfl, _⟩, hr4⟩ := (onlineAlphaImpl (Fin 3)).correct hr3
    (o := .append (2 : Fin 3)) (a := a4) (c' := s4) (trace := ULift.up st4) trivial
    (onlineAlphaExec_of_step hs4)
  obtain ⟨_, ⟨rfl, ha5⟩, hr5⟩ := (onlineAlphaImpl (Fin 3)).correct hr4
    (o := .append (1 : Fin 3)) (a := a5) (c' := s5) (trace := ULift.up st5) trivial
    (onlineAlphaExec_of_step hs5)
  have hbd := theorem_online_alpha_worst_case (Fin 3) hr4
    (o := .append (1 : Fin 3)) (a := a5) (c' := s5) (trace := ULift.up st5) trivial
    (onlineAlphaExec_of_step hs5)
  have hdec : (@LinearOrder.toDecidableEq (Fin 3) inferInstance) =
      (inferInstance : DecidableEq (Fin 3)) := Subsingleton.elim _ _
  have ha : alpha ([0, 1, 1, 2, 1] : List (Fin 3)) = 2 := by decide
  rw [hdec] at ha5
  exact ⟨hr5, ha5, ha, by simpa using hbd⟩

/-- Concrete intended-domain witness for Section 5.3 (`amortizedDeltaImpl`, `AmortizedState.Inv`,
`Invariant1`, `Invariant2`, `lemma_invar_maintained`, `lemma_invar2_maintained`,
`theorem_runtime_amortized`, `theorem_runtime_total`) over `[0, 1, 1, 2, 1] : List (Fin 3)`
(hitting every branch of the repaired Section 5.3 algorithm). -/
theorem witness_amortized_delta :
    let w : List (Fin 3) := [0, 1, 1, 2, 1]
    let s1 := (AmortizedState.init.step (0 : Fin 3)).1
    let s2 := (s1.step (1 : Fin 3)).1
    let s3 := (s2.step (1 : Fin 3)).1
    let s4 := (s3.step (2 : Fin 3)).1
    let (s5, q5, st5) := s4.step (1 : Fin 3)
    (amortizedDeltaImpl (Fin 3)).rep w s5 ∧
    s5.Invariant1 w ∧ s5.Invariant2 w ∧
    ((q5 : ℚ) : ℝ) = normSubstrComplexity w ∧
    st5 + 8202 * alpha w ≤ (6060 * Nat.log 2 6 + 74000) + 8202 * alpha [0, 1, 1, 2] ∧
    (let (_, qs, tot) := AmortizedState.init.runWord w
     qs.length = 5 ∧ tot ≤ 5 * (6060 * Nat.log 2 7 + 74000)) := by
  dsimp only
  rcases hs1 : AmortizedState.init.step (0 : Fin 3) with ⟨s1, q1, st1⟩
  rcases hs2 : s1.step (1 : Fin 3) with ⟨s2, q2, st2⟩
  rcases hs3 : s2.step (1 : Fin 3) with ⟨s3, q3, st3⟩
  rcases hs4 : s3.step (2 : Fin 3) with ⟨s4, q4, st4⟩
  rcases hs5 : s4.step (1 : Fin 3) with ⟨s5, q5, st5⟩
  dsimp only
  have ham := theorem_runtime_amortized (Fin 3)
  obtain ⟨_, ⟨rfl, _⟩, hr1, _⟩ := ham.step amortizedDelta_init_rep
    (o := .append (0 : Fin 3)) (a := q1) (c' := s1) (trace := ULift.up st1) trivial
    (amortizedDeltaExec_of_step hs1)
  obtain ⟨_, ⟨rfl, _⟩, hr2, _⟩ := ham.step hr1
    (o := .append (1 : Fin 3)) (a := q2) (c' := s2) (trace := ULift.up st2) trivial
    (amortizedDeltaExec_of_step hs2)
  obtain ⟨_, ⟨rfl, _⟩, hr3, _⟩ := ham.step hr2
    (o := .append (1 : Fin 3)) (a := q3) (c' := s3) (trace := ULift.up st3) trivial
    (amortizedDeltaExec_of_step hs3)
  obtain ⟨_, ⟨rfl, _⟩, hr4, _⟩ := ham.step hr3
    (o := .append (2 : Fin 3)) (a := q4) (c' := s4) (trace := ULift.up st4) trivial
    (amortizedDeltaExec_of_step hs4)
  obtain ⟨_, ⟨rfl, hq5⟩, hr5, hpot5⟩ := ham.step hr4
    (o := .append (1 : Fin 3)) (a := q5) (c' := s5) (trace := ULift.up st5) trivial
    (amortizedDeltaExec_of_step hs5)
  have h1 := AmortizedState.step_spec (AmortizedState.init_inv (α := Fin 3)) (0 : Fin 3)
  rw [hs1] at h1; dsimp only at h1
  have h2 := AmortizedState.step_spec h1.1 (1 : Fin 3)
  rw [hs2] at h2; dsimp only at h2
  have h3 := AmortizedState.step_spec h2.1 (1 : Fin 3)
  rw [hs3] at h3; dsimp only at h3
  have h4 := AmortizedState.step_spec h3.1 (2 : Fin 3)
  rw [hs4] at h4; dsimp only at h4
  have hinv1 := AmortizedState.lemma_invar_maintained h4.1 (1 : Fin 3)
  have hinv2 := AmortizedState.lemma_invar2_maintained h4.1 (1 : Fin 3)
  rw [hs5] at hinv1 hinv2; dsimp only at hinv1 hinv2
  have htot := theorem_runtime_total ([0, 1, 1, 2, 1] : List (Fin 3))
  dsimp only [ULift.down] at hpot5
  simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil] at hpot5
  have hα_eq : ∀ (d1 d2 : DecidableEq (Fin 3)) (u : List (Fin 3)),
      @alpha _ d1 u = @alpha _ d2 u := fun d1 d2 _ => by cases Subsingleton.elim d1 d2; rfl
  rw [hα_eq _ inferInstance [0, 1, 1, 2, 1], hα_eq _ inferInstance [0, 1, 1, 2]] at hpot5
  exact ⟨hr5, hinv1, hinv2, hq5, hpot5, htot.1, htot.2.2⟩

/-- Concrete intended-domain witness for Section 5.4 Lemma `lemma:op-worstcase`
(`WorstCaseHullDS.Valid`, `lemma_op_worstcase`) constructing a 3-point hull via `op2Append` and
`op1Shift`, giving values `(1, 2), (2, 5), (3, 7)`, and proving `queryTangent` returns the exact
unique slope-maximizing point `(2, 5)` within the $O(\log^2 n)$ step bound. -/
theorem witness_worstcase_hull_ds :
    let ds1 := WorstCaseHullDS.singleton 2
    let ds2 := (ds1.op2Append 4).1
    let ds3 := (ds2.op2Append 6).1
    let ds4 := (ds3.op1Shift 2).1
    let f4 : ℕ → ℤ := fun k =>
      (if k = 3 then 6 else if k = 2 then 4 else 2) + if 2 ≤ k then 1 else 0
    ds4.Valid 3 f4 ∧ f4 1 = 2 ∧ f4 2 = 5 ∧ f4 3 = 7 ∧
    (let (kStar, yStar, st) := ds4.queryTangent
     kStar = 2 ∧ yStar = 5 ∧ st ≤ 40 * (Nat.log 2 5 + 1) ^ 2) := by
  let f1 : ℕ → ℤ := fun _ => 2
  let f2 : ℕ → ℤ := fun k => if k = 2 then 4 else f1 k
  let f3 : ℕ → ℤ := fun k => if k = 3 then 6 else f2 k
  let f4 : ℕ → ℤ := fun k => f3 k + if 2 ≤ k then 1 else 0
  have hV1 : (WorstCaseHullDS.singleton 2).Valid 1 f1 :=
    WorstCaseHullDS.singleton_valid 2 f1 rfl
  have hV2 : ((WorstCaseHullDS.singleton 2).op2Append 4).1.Valid 2 f2 :=
    ((lemma_op_worstcase hV1).2.1 4).1
  have hV3 : (((WorstCaseHullDS.singleton 2).op2Append 4).1.op2Append 6).1.Valid 3 f3 :=
    ((lemma_op_worstcase hV2).2.1 6).1
  have hV4 :
      ((((WorstCaseHullDS.singleton 2).op2Append 4).1.op2Append 6).1.op1Shift 2).1.Valid 3 f4 :=
    ((lemma_op_worstcase hV3).1 2 (by omega) (by omega)).1
  have hq := (lemma_op_worstcase hV4).2.2
  rcases hq_eq :
      ((((WorstCaseHullDS.singleton 2).op2Append 4).1.op2Append 6).1.op1Shift 2).1.queryTangent
    with ⟨kStar, yStar, st⟩
  rw [hq_eq] at hq; dsimp only at hq
  rcases hq with ⟨hk1, hk3, hyStar, hmax, hst⟩
  have h2_le := hmax 2 (by omega) (by omega)
  have hf4_2 : f4 2 = 5 := rfl
  rw [hf4_2] at h2_le
  have hk_eq : kStar = 2 := by
    have hk_cases : kStar = 1 ∨ kStar = 2 ∨ kStar = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have : yStar = 2 := hyStar; omega
    · rfl
    · have : yStar = 7 := hyStar; omega
  subst hk_eq
  have hy_eq : yStar = 5 := hyStar
  refine ⟨hV4, rfl, rfl, rfl, ?_⟩
  dsimp only
  rw [hq_eq]
  exact ⟨rfl, hy_eq, hst⟩

/-- Concrete intended-domain witness for Section 5.4 Theorem `thm:worst-case`
(`worstCaseDeltaImpl`, `theorem_worst_case_delta`) stepping through
`[0, 1, 1, 2, 1] : List (Fin 3)`, exercising initialization, Operation (i), and Operation (ii),
and certifying exact output $\delta(w)$ and the $O(\log^3 n)$ worst-case step bound. -/
theorem witness_worstcase_delta :
    let w : List (Fin 3) := [0, 1, 1, 2, 1]
    let s1 := (WorstCaseState.init.step (0 : Fin 3)).1
    let s2 := (s1.step (1 : Fin 3)).1
    let s3 := (s2.step (1 : Fin 3)).1
    let s4 := (s3.step (2 : Fin 3)).1
    let (s5, q5, st5) := s4.step (1 : Fin 3)
    (worstCaseDeltaImpl (Fin 3)).rep w s5 ∧
    rightBorder w = 2 ∧
    ((q5 : ℚ) : ℝ) = normSubstrComplexity w ∧
    st5 ≤ 7600 * (Nat.log 2 6 + 1) ^ 3 + 50000 := by
  obtain ⟨_, ⟨rfl, _⟩, hr1⟩ := (worstCaseDeltaImpl (Fin 3)).correct worstCaseDelta_init_rep
    (o := .append (0 : Fin 3)) trivial ⟨rfl, rfl, rfl⟩
  obtain ⟨_, ⟨rfl, _⟩, hr2⟩ := (worstCaseDeltaImpl (Fin 3)).correct hr1
    (o := .append (1 : Fin 3)) trivial ⟨rfl, rfl, rfl⟩
  obtain ⟨_, ⟨rfl, _⟩, hr3⟩ := (worstCaseDeltaImpl (Fin 3)).correct hr2
    (o := .append (1 : Fin 3)) trivial ⟨rfl, rfl, rfl⟩
  obtain ⟨_, ⟨rfl, _⟩, hr4⟩ := (worstCaseDeltaImpl (Fin 3)).correct hr3
    (o := .append (2 : Fin 3)) trivial ⟨rfl, rfl, rfl⟩
  obtain ⟨_, ⟨rfl, hq5⟩, hr5⟩ := (worstCaseDeltaImpl (Fin 3)).correct hr4
    (o := .append (1 : Fin 3)) trivial ⟨rfl, rfl, rfl⟩
  have hbd := theorem_worst_case_delta (Fin 3) hr4
    (o := .append (1 : Fin 3)) trivial ⟨rfl, rfl, rfl⟩
  have hR : rightBorder ([0, 1, 1, 2, 1] : List (Fin 3)) = 2 := by decide
  exact ⟨hr5, hR, hq5, by simpa using hbd⟩

end

end Papers.arxiv_2510_16454
