module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.Defs
import Papers.arxiv_2510_19315.LTLPolyPrimitives
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# LTL Subformula Indexing and Small-Model Properties

This module establishes the structural token/subformula correspondence for `LTLFormula` together
with the small-model bounds used across the complexity and succinctness theorems of
`arXiv:2510.19315v3`:
1. **Polish subtree indexing** (`LTLFormula.subformulas`, `subEnd`, `subformulas_tokens_prefix`,
   `subEnd_eq_add_nodeCount`, `subformulas_tok_and_children`).
2. **Exponential small-model property** (`ltl_shortest_word_le_two_pow`): every `LTLRecognizer`
   recognizing a non-empty language accepts a word of length at most `2 ^ R.formula.nodeCount`.
3. **Linear small-model property for `P`-only and `F`-only fragments** (`pastLTL_shortest_word_le`,
   `futureLTL_shortest_word_le`): every `P`-only or `F`-only `LTLRecognizer` recognizing a
   non-empty language accepts a word of length at most `R.formula.nodeCount + 1`.
-/

public section

namespace Papers.arxiv_2510_19315

/-! ### Pre-order Subformula Enumeration and Polish Subtree End-Index -/

/-- Pre-order list of all subformulas of an `LTLFormula`, aligned 1:1 with `LTLFormula.tokens`. -/
@[expose] def LTLFormula.subformulas : LTLFormula ℕ → List (LTLFormula ℕ)
  | .top => [.top]
  | .bot => [.bot]
  | .atom a => [.atom a]
  | .neg φ => .neg φ :: φ.subformulas
  | .and φ ψ => .and φ ψ :: (φ.subformulas ++ ψ.subformulas)
  | .or φ ψ => .or φ ψ :: (φ.subformulas ++ ψ.subformulas)
  | .since φ ψ => .since φ ψ :: (φ.subformulas ++ ψ.subformulas)
  | .untilOp φ ψ => .untilOp φ ψ :: (φ.subformulas ++ ψ.subformulas)

/-- Subformula list of `⊤`. -/
@[simp] theorem LTLFormula.subformulas_top : (LTLFormula.top : LTLFormula ℕ).subformulas = [.top] :=
  rfl

/-- Subformula list of `⊥`. -/
@[simp] theorem LTLFormula.subformulas_bot : (LTLFormula.bot : LTLFormula ℕ).subformulas = [.bot] :=
  rfl

/-- Subformula list of an atomic formula. -/
@[simp] theorem LTLFormula.subformulas_atom (a : ℕ) :
    (LTLFormula.atom a).subformulas = [.atom a] := rfl

/-- Subformula list of a negation. -/
@[simp] theorem LTLFormula.subformulas_neg (φ : LTLFormula ℕ) :
    φ.neg.subformulas = φ.neg :: φ.subformulas := rfl

/-- Subformula list of a conjunction. -/
@[simp] theorem LTLFormula.subformulas_and (φ ψ : LTLFormula ℕ) :
    (φ.and ψ).subformulas = (φ.and ψ) :: (φ.subformulas ++ ψ.subformulas) := rfl

/-- Subformula list of a disjunction. -/
@[simp] theorem LTLFormula.subformulas_or (φ ψ : LTLFormula ℕ) :
    (φ.or ψ).subformulas = (φ.or ψ) :: (φ.subformulas ++ ψ.subformulas) := rfl

/-- Subformula list of a strict `Since` formula. -/
@[simp] theorem LTLFormula.subformulas_since (φ ψ : LTLFormula ℕ) :
    (φ.since ψ).subformulas = (φ.since ψ) :: (φ.subformulas ++ ψ.subformulas) := rfl

/-- Subformula list of a strict `Until` formula. -/
@[simp] theorem LTLFormula.subformulas_untilOp (φ ψ : LTLFormula ℕ) :
    (φ.untilOp ψ).subformulas = (φ.untilOp ψ) :: (φ.subformulas ++ ψ.subformulas) := rfl

theorem LTLFormula.length_subformulas (φ : LTLFormula ℕ) :
    φ.subformulas.length = φ.nodeCount := by
  induction φ <;> simp [subformulas, nodeCount, *]

theorem LTLFormula.head_subformulas (φ : LTLFormula ℕ) :
    φ.subformulas[0]'(by rw [length_subformulas]; exact φ.nodeCount_pos) = φ := by
  cases φ <;> rfl

theorem LTLFormula.self_mem_subformulas (φ : LTLFormula ℕ) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

/-- Single step of computing the end index of a Polish prefix subformula starting at index `i`. -/
@[expose] def subEndStep (st : ℕ × ℕ) (tok : LTLFormula.Kind × ℕ) : ℕ × ℕ :=
  if st.2 = 0 then st
  else
    let nextNeed := match tok.1 with
      | .top | .bot | .atom => st.2 - 1
      | .neg => st.2
      | .and | .or | .since | .untilOp => st.2 + 1
    (st.1 + 1, nextNeed)

/-- Once the open-arity counter reaches `0`, `subEndStep` leaves the state unchanged. -/
@[simp] theorem subEndStep_zero (pos : ℕ) (tok : LTLFormula.Kind × ℕ) :
    subEndStep (pos, 0) tok = (pos, 0) := rfl

/-- Explicit transition of `subEndStep` when the open-arity counter is positive. -/
theorem subEndStep_of_ne_zero {st : ℕ × ℕ} (h : st.2 ≠ 0) (tok : LTLFormula.Kind × ℕ) :
    subEndStep st tok =
      (st.1 + 1, match tok.1 with
        | .top | .bot | .atom => st.2 - 1
        | .neg => st.2
        | .and | .or | .since | .untilOp => st.2 + 1) := by
  simp [subEndStep, h]

/-- Each `subEndStep` advances the index component by at most `1`. -/
theorem subEndStep_fst_le (st : ℕ × ℕ) (tok : LTLFormula.Kind × ℕ) :
    (subEndStep st tok).1 ≤ st.1 + 1 := by
  unfold subEndStep
  by_cases h : st.2 = 0
  · simp [h]
  · simp [h]

/-- Each `subEndStep` increases the open-arity counter by at most `1`. -/
theorem subEndStep_snd_le (st : ℕ × ℕ) (tok : LTLFormula.Kind × ℕ) :
    (subEndStep st tok).2 ≤ st.2 + 1 := by
  unfold subEndStep
  by_cases h : st.2 = 0
  · simp [h]
  · simp only [h, ↓reduceIte]; cases tok.1 <;> simp <;> omega

/-- End index (exclusive) of the Polish subformula starting at index `i` in `toks`. -/
@[expose] def subEnd (toks : List (LTLFormula.Kind × ℕ)) (i : ℕ) : ℕ :=
  (toks.zipIdx.foldl (fun (st : ℕ × ℕ) (p : (LTLFormula.Kind × ℕ) × ℕ) ↦
    if p.2 < i then st else subEndStep st p.1) (i, 1)).1

private theorem foldl_subEndStep_zero (xs : List (LTLFormula.Kind × ℕ)) (pos : ℕ) :
    xs.foldl subEndStep (pos, 0) = (pos, 0) := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp [subEndStep, ih]

private theorem foldl_subEndStep_tokens (φ : LTLFormula ℕ) (rest : List (LTLFormula.Kind × ℕ))
    (pos need : ℕ) (hn : 0 < need) :
    (φ.tokens ++ rest).foldl subEndStep (pos, need) =
      rest.foldl subEndStep (pos + φ.nodeCount, need - 1) := by
  induction φ generalizing rest pos need with
  | top | bot | atom _ =>
    have hne : need ≠ 0 := Nat.ne_of_gt hn
    simp [subEndStep, hne]
  | neg α ih =>
    have hne : need ≠ 0 := Nat.ne_of_gt hn
    simp only [LTLFormula.tokens_neg, LTLFormula.nodeCount_neg, List.cons_append, List.foldl_cons,
      subEndStep, hne, ↓reduceIte]
    rw [ih rest (pos + 1) need hn]
    congr 2; omega
  | and α β ihα ihβ | or α β ihα ihβ | since α β ihα ihβ | untilOp α β ihα ihβ =>
    have hne : need ≠ 0 := Nat.ne_of_gt hn
    suffices h : (α.tokens ++ (β.tokens ++ rest)).foldl subEndStep (pos + 1, need + 1) =
        rest.foldl subEndStep (pos + (α.nodeCount + β.nodeCount + 1), need - 1) by
      simpa [-List.foldl_append, List.append_assoc, subEndStep, hne] using h
    rw [ihα (β.tokens ++ rest) (pos + 1) (need + 1) (Nat.succ_pos _)]
    simp only [Nat.add_sub_cancel]
    rw [ihβ rest (pos + 1 + α.nodeCount) need hn]
    congr 2; omega

private theorem subEnd_eq_drop_foldl (toks : List (LTLFormula.Kind × ℕ)) (i : ℕ) :
    subEnd toks i = ((toks.drop i).foldl subEndStep (i, 1)).1 := by
  unfold subEnd
  congr 1
  have hgen : ∀ (xs : List (LTLFormula.Kind × ℕ)) (off : ℕ) (st : ℕ × ℕ),
      (xs.zipIdx off).foldl (fun s p ↦ if p.2 < i then s else subEndStep s p.1) st =
        (xs.drop (i - off)).foldl subEndStep st := by
    intro xs
    induction xs with
    | nil => intro off st; simp
    | cons x xs ih =>
      intro off st
      simp only [List.zipIdx_cons, List.foldl_cons]
      by_cases h : off < i
      · simp only [h, ↓reduceIte]
        rw [ih (off + 1) st]
        have hsub : i - off = (i - (off + 1)) + 1 := by omega
        rw [hsub, List.drop_succ_cons]
      · simp only [h, ↓reduceIte]
        rw [ih (off + 1) (subEndStep st x)]
        have hsub1 : i - off = 0 := by omega
        have hsub2 : i - (off + 1) = 0 := by omega
        simp [hsub1, hsub2]
  simpa using hgen toks 0 (i, 1)

/-- Each pre-order index `i < φ.nodeCount` begins a contiguous slice of `φ.tokens` and
`φ.subformulas` equal to the tokens and subformulas of `φ.subformulas[i]`. -/
theorem subformulas_tokens_prefix (φ : LTLFormula ℕ) (i : ℕ) (hi : i < φ.nodeCount) :
    let ψ := φ.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi)
    i + ψ.nodeCount ≤ φ.nodeCount ∧
    (φ.tokens.drop i).take ψ.nodeCount = ψ.tokens ∧
    (φ.subformulas.drop i).take ψ.nodeCount = ψ.subformulas := by
  induction φ generalizing i with
  | top | bot | atom _ =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [LTLFormula.subformulas]
  | neg α ih =>
    cases i with
    | zero =>
      simp [LTLFormula.subformulas, LTLFormula.length_tokens, LTLFormula.length_subformulas]
    | succ i =>
      have hi' : i < α.nodeCount := by simp at hi; omega
      obtain ⟨h1, h2, h3⟩ := ih i hi'
      refine ⟨?_, ?_, ?_⟩
      · simp only [LTLFormula.subformulas, List.getElem_cons_succ, LTLFormula.nodeCount_neg]; omega
      · simpa [LTLFormula.subformulas, List.drop_succ_cons] using h2
      · simpa [LTLFormula.subformulas, List.drop_succ_cons] using h3
  | and α β ihα ihβ | or α β ihα ihβ | since α β ihα ihβ | untilOp α β ihα ihβ =>
    cases i with
    | zero =>
      simp [LTLFormula.subformulas, LTLFormula.length_tokens, LTLFormula.length_subformulas]
    | succ i =>
      have hi' : i < α.nodeCount + β.nodeCount := by simp at hi; omega
      by_cases hα : i < α.nodeCount
      · obtain ⟨h1, h2, h3⟩ := ihα i hα
        have hψ : ((α.subformulas ++ β.subformulas)[i]'(by
            rw [List.length_append, LTLFormula.length_subformulas, LTLFormula.length_subformulas]
            exact hi')) =
            α.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hα) :=
          List.getElem_append_left (by rw [LTLFormula.length_subformulas]; exact hα)
        set ψ := α.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hα)
        have hdropT : ((α.tokens ++ β.tokens).drop i).take ψ.nodeCount =
            (α.tokens.drop i).take ψ.nodeCount := by
          rw [List.drop_append_of_le_length (by rw [LTLFormula.length_tokens]; omega),
            List.take_append_of_le_length
              (by rw [List.length_drop, LTLFormula.length_tokens]; omega)]
        have hdropS : ((α.subformulas ++ β.subformulas).drop i).take ψ.nodeCount =
            (α.subformulas.drop i).take ψ.nodeCount := by
          rw [List.drop_append_of_le_length (by rw [LTLFormula.length_subformulas]; omega),
            List.take_append_of_le_length
              (by rw [List.length_drop, LTLFormula.length_subformulas]; omega)]
        refine ⟨?_, ?_, ?_⟩
        · simp [LTLFormula.subformulas, hψ]; omega
        · simp only [LTLFormula.subformulas, List.getElem_cons_succ, hψ]
          rw [show (LTLFormula.tokens _).drop (i + 1) = (α.tokens ++ β.tokens).drop i by simp]
          exact hdropT.trans h2
        · simp only [LTLFormula.subformulas, List.getElem_cons_succ, hψ, List.drop_succ_cons]
          exact hdropS.trans h3
      · have hβ : i - α.nodeCount < β.nodeCount := by omega
        obtain ⟨h1, h2, h3⟩ := ihβ (i - α.nodeCount) hβ
        have hψ : ((α.subformulas ++ β.subformulas)[i]'(by
            rw [List.length_append, LTLFormula.length_subformulas, LTLFormula.length_subformulas]
            exact hi')) =
            β.subformulas[i - α.nodeCount]'(by rw [LTLFormula.length_subformulas]; exact hβ) := by
          rw [List.getElem_append_right (by rw [LTLFormula.length_subformulas]; omega)]
          simp [LTLFormula.length_subformulas]
        set ψ := β.subformulas[i - α.nodeCount]'(by rw [LTLFormula.length_subformulas]; exact hβ)
        have hdropT : (α.tokens ++ β.tokens).drop i = β.tokens.drop (i - α.nodeCount) := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [LTLFormula.length_tokens]; omega),
            List.nil_append, LTLFormula.length_tokens]
        have hdropS : (α.subformulas ++ β.subformulas).drop i =
            β.subformulas.drop (i - α.nodeCount) := by
          rw [List.drop_append,
            List.drop_eq_nil_of_le (by rw [LTLFormula.length_subformulas]; omega),
            List.nil_append, LTLFormula.length_subformulas]
        refine ⟨?_, ?_, ?_⟩
        · simp [LTLFormula.subformulas, hψ]; omega
        · simp only [LTLFormula.subformulas, List.getElem_cons_succ, hψ]
          rw [show (LTLFormula.tokens _).drop (i + 1) = (α.tokens ++ β.tokens).drop i by simp,
            hdropT]
          exact h2
        · simp only [LTLFormula.subformulas, List.getElem_cons_succ, hψ, List.drop_succ_cons]
          rw [hdropS]; exact h3

/-- `subEnd φ.tokens i` equals `i + (φ.subformulas[i]).nodeCount`. -/
theorem subEnd_eq_add_nodeCount (φ : LTLFormula ℕ) (i : ℕ) (hi : i < φ.nodeCount) :
    let ψ := φ.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi)
    subEnd φ.tokens i = i + ψ.nodeCount := by
  intro ψ
  obtain ⟨_, htok, _⟩ := subformulas_tokens_prefix φ i hi
  rw [subEnd_eq_drop_foldl]
  have hsplit : φ.tokens.drop i = ψ.tokens ++ (φ.tokens.drop i).drop ψ.nodeCount := by
    rw [← htok, List.take_append_drop]
  rw [hsplit, foldl_subEndStep_tokens ψ _ i 1 Nat.one_pos]
  simp [foldl_subEndStep_zero]

/-- Token and child-index specification for every node `i < φ.nodeCount` of `φ.subformulas`. -/
theorem subformulas_tok_and_children (φ : LTLFormula ℕ) (i : ℕ) (hi : i < φ.nodeCount) :
    let ψ := φ.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi)
    let tok := φ.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi)
    (match ψ with
      | .top => tok = (.top, 0)
      | .bot => tok = (.bot, 0)
      | .atom a => tok = (.atom, a)
      | .neg α =>
        tok = (.neg, 0) ∧ ∃ h1 : i + 1 < φ.nodeCount,
          φ.subformulas[i + 1]'(by rw [LTLFormula.length_subformulas]; exact h1) = α
      | .and α β =>
        tok = (.and, 0) ∧ ∃ h1 : i + 1 < φ.nodeCount,
          φ.subformulas[i + 1]'(by rw [LTLFormula.length_subformulas]; exact h1) = α ∧
          let r := subEnd φ.tokens (i + 1)
          ∃ hr : r < φ.nodeCount,
            φ.subformulas[r]'(by rw [LTLFormula.length_subformulas]; exact hr) = β
      | .or α β =>
        tok = (.or, 0) ∧ ∃ h1 : i + 1 < φ.nodeCount,
          φ.subformulas[i + 1]'(by rw [LTLFormula.length_subformulas]; exact h1) = α ∧
          let r := subEnd φ.tokens (i + 1)
          ∃ hr : r < φ.nodeCount,
            φ.subformulas[r]'(by rw [LTLFormula.length_subformulas]; exact hr) = β
      | .since α β =>
        tok = (.since, 0) ∧ ∃ h1 : i + 1 < φ.nodeCount,
          φ.subformulas[i + 1]'(by rw [LTLFormula.length_subformulas]; exact h1) = α ∧
          let r := subEnd φ.tokens (i + 1)
          ∃ hr : r < φ.nodeCount,
            φ.subformulas[r]'(by rw [LTLFormula.length_subformulas]; exact hr) = β
      | .untilOp α β =>
        tok = (.untilOp, 0) ∧ ∃ h1 : i + 1 < φ.nodeCount,
          φ.subformulas[i + 1]'(by rw [LTLFormula.length_subformulas]; exact h1) = α ∧
          let r := subEnd φ.tokens (i + 1)
          ∃ hr : r < φ.nodeCount,
            φ.subformulas[r]'(by rw [LTLFormula.length_subformulas]; exact hr) = β) := by
  obtain ⟨hle, htok, hsub⟩ := subformulas_tokens_prefix φ i hi
  have hgetTok : ∀ (ψ : LTLFormula ℕ),
      (φ.tokens.drop i).take ψ.nodeCount = ψ.tokens →
      φ.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi) =
        ψ.tokens[0]'(by rw [LTLFormula.length_tokens]; exact ψ.nodeCount_pos) := fun ψ ht ↦ by
    have h0 := congrArg (fun l ↦ l[0]?) ht
    rw [List.getElem?_take_of_lt ψ.nodeCount_pos, List.getElem?_drop, Nat.add_zero,
      List.getElem?_eq_getElem (by rw [LTLFormula.length_tokens]; exact hi),
      List.getElem?_eq_getElem (by rw [LTLFormula.length_tokens]; exact ψ.nodeCount_pos)] at h0
    exact Option.some.inj h0
  have hgetSub : ∀ (ψ : LTLFormula ℕ) (hle' : i + ψ.nodeCount ≤ φ.nodeCount)
      (k : ℕ) (hk : k < ψ.nodeCount),
      (φ.subformulas.drop i).take ψ.nodeCount = ψ.subformulas →
      φ.subformulas[i + k]'(by rw [LTLFormula.length_subformulas]; omega) =
        ψ.subformulas[k]'(by rw [LTLFormula.length_subformulas]; exact hk) :=
    fun ψ hle' k hk hs ↦ by
      have hk' := congrArg (fun l ↦ l[k]?) hs
      rw [List.getElem?_take_of_lt hk, List.getElem?_drop,
        List.getElem?_eq_getElem (by rw [LTLFormula.length_subformulas]; omega),
        List.getElem?_eq_getElem (by rw [LTLFormula.length_subformulas]; exact hk)] at hk'
      exact Option.some.inj hk'
  generalize hψ : φ.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) = ψ
    at hle htok hsub
  cases ψ with
  | top | bot | atom a => exact hgetTok _ htok
  | neg α =>
    have h1 : i + 1 < φ.nodeCount := by
      simp at hle; have := α.nodeCount_pos; omega
    refine ⟨hgetTok _ htok, h1, ?_⟩
    have := hgetSub (.neg α) hle 1
      (by simp only [LTLFormula.nodeCount_neg]; have := α.nodeCount_pos; omega) hsub
    simpa [LTLFormula.subformulas, α.head_subformulas] using this
  | and α β | or α β | since α β | untilOp α β =>
    have h1 : i + 1 < φ.nodeCount := by
      simp at hle
      have := α.nodeCount_pos; have := β.nodeCount_pos; omega
    have hα_at : φ.subformulas[i + 1]'(by rw [LTLFormula.length_subformulas]; exact h1) = α := by
      have := hgetSub _ hle 1 (by simp; have := α.nodeCount_pos; omega) hsub
      simpa [LTLFormula.subformulas, List.getElem_append_left
        (by rw [LTLFormula.length_subformulas]; exact α.nodeCount_pos),
        α.head_subformulas] using this
    have hr_eq : subEnd φ.tokens (i + 1) = i + 1 + α.nodeCount := by
      have := subEnd_eq_add_nodeCount φ (i + 1) h1
      simpa [hα_at] using this
    have hr : subEnd φ.tokens (i + 1) < φ.nodeCount := by
      rw [hr_eq]; simp at hle; have := β.nodeCount_pos; omega
    refine ⟨hgetTok _ htok, h1, hα_at, hr, ?_⟩
    have hβ_at := hgetSub _ hle (α.nodeCount + 1)
      (by simp; have := β.nodeCount_pos; omega) hsub
    have hβ_rhs : (α.subformulas ++ β.subformulas)[α.nodeCount]'(by
        rw [List.length_append, LTLFormula.length_subformulas, LTLFormula.length_subformulas]
        have := β.nodeCount_pos; omega) = β := by
      rw [List.getElem_append_right (by rw [LTLFormula.length_subformulas])]
      simp [LTLFormula.length_subformulas, β.head_subformulas]
    have hidxEq : i + (α.nodeCount + 1) = subEnd φ.tokens (i + 1) := by rw [hr_eq]; omega
    simp only [LTLFormula.subformulas, List.getElem_cons_succ] at hβ_at
    simpa [hidxEq, hβ_rhs] using hβ_at

/-! ### Exponential Small-Model Property for General LTL -/

private theorem ltl_excise_eval {w : List ℕ} {p q : ℕ} (hpq : p < q) (hq : q < w.length)
    (ψ : LTLFormula ℕ)
    (heq : ∀ χ ∈ ψ.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩) :
    let w' := w.take p ++ w.drop q
    ∀ i : Fin w'.length,
      ψ.eval w' i = ψ.eval w
        ⟨if i.val < p then i.val else i.val + (q - p), by
          have hiLt := i.isLt
          have hw' : w'.length = w.length - (q - p) := by
            simp [w', List.length_take_of_le (hpq.trans hq).le]; omega
          split_ifs <;> omega⟩ := by
  intro w'
  have hw' : w'.length = w.length - (q - p) := by
    simp [w', List.length_take_of_le (hpq.trans hq).le]; omega
  have hletter : ∀ i : Fin w'.length,
      w'[i] = w[(⟨if i.val < p then i.val else i.val + (q - p), by
        have := i.isLt; split_ifs <;> omega⟩ : Fin w.length)] :=
    fun i ↦ by
      by_cases hip : i.val < p
      · have htp : i.val < (w.take p).length := by
          rw [List.length_take_of_le (hpq.trans hq).le]; exact hip
        simp only [w', Fin.getElem_fin, hip, ↓reduceIte]
        rw [List.getElem_append_left htp, List.getElem_take]
      · have htp : (w.take p).length ≤ i.val := by
          rw [List.length_take_of_le (hpq.trans hq).le]; omega
        simp only [w', Fin.getElem_fin, hip, ↓reduceIte]
        rw [List.getElem_append_right htp, List.getElem_drop]
        congr 1; rw [List.length_take_of_le (hpq.trans hq).le]; omega
  have hp_lt' : p < w'.length := by omega
  induction ψ with
  | top | bot => intro _; rfl
  | atom a => intro i; simp [LTLFormula.eval_atom, hletter i]
  | neg α ih =>
    intro i
    have hα : ∀ χ ∈ α.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ hχ)
    simp [LTLFormula.eval_neg, ih hα i]
  | and α β ihα ihβ =>
    intro i
    have hα : ∀ χ ∈ α.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ (List.mem_append_left _ hχ))
    have hβ : ∀ χ ∈ β.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ (List.mem_append_right _ hχ))
    simp [LTLFormula.eval_and, ihα hα i, ihβ hβ i]
  | or α β ihα ihβ =>
    intro i
    have hα : ∀ χ ∈ α.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ (List.mem_append_left _ hχ))
    have hβ : ∀ χ ∈ β.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ (List.mem_append_right _ hχ))
    simp [LTLFormula.eval_or, ihα hα i, ihβ hβ i]
  | since α β ihα ihβ =>
    have hαmem : ∀ χ ∈ α.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ (List.mem_append_left _ hχ))
    have hβmem : ∀ χ ∈ β.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ (List.mem_append_right _ hχ))
    have hα := ihα hαmem
    have hβ := ihβ hβmem
    have hself : (α.since β).eval w ⟨p, hpq.trans hq⟩ = (α.since β).eval w ⟨q, hq⟩ :=
      heq (α.since β) List.mem_cons_self
    have hp_eval : (α.since β).eval w' ⟨p, hp_lt'⟩ = (α.since β).eval w ⟨q, hq⟩ := by
      rw [← hself]
      apply Bool.eq_iff_iff.mpr
      simp only [LTLFormula.eval_since_eq_true]
      constructor
      · rintro ⟨j, hjp, hβj, hmid⟩
        refine ⟨⟨j.val, hjp.trans (hpq.trans hq)⟩, hjp, ?_, fun k hjk hkp ↦ ?_⟩
        · have := hβ j; simp only [hjp, ↓reduceIte] at this; rwa [← this]
        · have hk' : k.val < w'.length := by omega
          have := hα ⟨k.val, hk'⟩; simp only [hkp, ↓reduceIte] at this
          rw [← this]; exact hmid ⟨k.val, hk'⟩ hjk hkp
      · rintro ⟨j, hjp, hβj, hmid⟩
        have hj' : j.val < w'.length := by omega
        refine ⟨⟨j.val, hj'⟩, hjp, ?_, fun k hjk hkp ↦ ?_⟩
        · have := hβ ⟨j.val, hj'⟩; simp only [hjp, ↓reduceIte] at this; rwa [this]
        · have := hα k; simp only [hkp, ↓reduceIte] at this
          rw [this]; exact hmid ⟨k.val, hkp.trans (hpq.trans hq)⟩ hjk hkp
    intro i
    have hiLt := i.isLt
    apply Bool.eq_iff_iff.mpr
    by_cases hip : i.val < p
    · simp only [LTLFormula.eval_since_eq_true, hip, ↓reduceIte]
      constructor
      · rintro ⟨j, hji, hβj, hmid⟩
        have hjp : j.val < p := hji.trans hip
        refine ⟨⟨j.val, hjp.trans (hpq.trans hq)⟩, hji, ?_, fun k hjk hki ↦ ?_⟩
        · have := hβ j; simp only [hjp, ↓reduceIte] at this; rwa [← this]
        · have hkp : k.val < p := hki.trans hip
          have hk' : k.val < w'.length := by omega
          have := hα ⟨k.val, hk'⟩; simp only [hkp, ↓reduceIte] at this
          rw [← this]; exact hmid ⟨k.val, hk'⟩ hjk hki
      · rintro ⟨j, hji, hβj, hmid⟩
        have hjp : j.val < p := hji.trans hip
        have hj' : j.val < w'.length := by omega
        refine ⟨⟨j.val, hj'⟩, hji, ?_, fun k hjk hki ↦ ?_⟩
        · have := hβ ⟨j.val, hj'⟩; simp only [hjp, ↓reduceIte] at this; rwa [this]
        · have hkp : k.val < p := hki.trans hip
          have := hα k; simp only [hkp, ↓reduceIte] at this
          rw [this]; exact hmid ⟨k.val, hkp.trans (hpq.trans hq)⟩ hjk hki
    · by_cases hpeq : i.val = p
      · have hi_eq : i = ⟨p, hp_lt'⟩ := Fin.ext hpeq
        have hidx_eq :
            (⟨if i.val < p then i.val else i.val + (q - p),
              by split_ifs; omega⟩ : Fin w.length) =
            ⟨q, hq⟩ := Fin.ext (by simp [hpeq]; omega)
        rw [hidx_eq, hi_eq, hp_eval]
      · have hpi : p < i.val := by omega
        simp only [LTLFormula.eval_since_eq_true, hip, ↓reduceIte]
        constructor
        · rintro ⟨j, hji, hβj, hmid⟩
          have hjLt := j.isLt
          by_cases hjp : j.val < p
          · have hs_p : (α.since β).eval w' ⟨p, hp_lt'⟩ = true := by
              rw [LTLFormula.eval_since_eq_true]
              exact ⟨j, hjp, hβj, fun k hjk hkp ↦ hmid k hjk (hkp.trans hpi)⟩
            rw [hp_eval, LTLFormula.eval_since_eq_true] at hs_p
            obtain ⟨j₀, hj₀q, hβj₀, hmid₀⟩ := hs_p
            dsimp only at hj₀q
            refine ⟨j₀, by omega, hβj₀, fun k hjk hki ↦ ?_⟩
            have hkLt := k.isLt
            by_cases hkq : k.val < q
            · exact hmid₀ k hjk hkq
            · have hk' : k.val - (q - p) < w'.length := by omega
              have hgep : ¬(k.val - (q - p) < p) := by omega
              have := hα ⟨k.val - (q - p), hk'⟩
              simp only [hgep, ↓reduceIte] at this
              have hkEq : (⟨k.val - (q - p) + (q - p), by omega⟩ : Fin w.length) = k :=
                Fin.ext (by dsimp only; omega)
              rw [hkEq] at this; rw [← this]
              exact hmid ⟨k.val - (q - p), hk'⟩ (by dsimp only; omega) (by dsimp only; omega)
          · refine ⟨⟨j.val + (q - p), by omega⟩, by dsimp only; omega, ?_, fun k hjk hki ↦ ?_⟩
            · have := hβ j; simp only [hjp, ↓reduceIte] at this; rwa [← this]
            · dsimp only at hjk hki
              have hkLt := k.isLt
              have hk' : k.val - (q - p) < w'.length := by omega
              have hgep : ¬(k.val - (q - p) < p) := by omega
              have := hα ⟨k.val - (q - p), hk'⟩
              simp only [hgep, ↓reduceIte] at this
              have hkEq : (⟨k.val - (q - p) + (q - p), by omega⟩ : Fin w.length) = k :=
                Fin.ext (by dsimp only; omega)
              rw [hkEq] at this; rw [← this]
              exact hmid ⟨k.val - (q - p), hk'⟩ (by dsimp only; omega) (by dsimp only; omega)
        · rintro ⟨j, hji, hβj, hmid⟩
          have hjLt := j.isLt
          by_cases hjq : j.val < q
          · have hs_q : (α.since β).eval w ⟨q, hq⟩ = true := by
              rw [LTLFormula.eval_since_eq_true]
              exact ⟨j, hjq, hβj, fun k hjk hkq ↦ hmid k hjk (by dsimp only at hkq ⊢; omega)⟩
            rw [← hp_eval, LTLFormula.eval_since_eq_true] at hs_q
            obtain ⟨j₀, hj₀p, hβj₀, hmid₀⟩ := hs_q
            dsimp only at hj₀p
            refine ⟨j₀, hj₀p.trans hpi, hβj₀, fun k hjk hki ↦ ?_⟩
            have hkLt := k.isLt
            by_cases hkp : k.val < p
            · exact hmid₀ k hjk hkp
            · have := hα k; simp only [hkp, ↓reduceIte] at this; rw [this]
              exact hmid ⟨k.val + (q - p), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          · have hj' : j.val - (q - p) < w'.length := by omega
            have hgep : ¬(j.val - (q - p) < p) := by omega
            refine ⟨⟨j.val - (q - p), hj'⟩, by dsimp only; omega, ?_, fun k hjk hki ↦ ?_⟩
            · have := hβ ⟨j.val - (q - p), hj'⟩
              simp only [hgep, ↓reduceIte] at this
              have hjEq : (⟨j.val - (q - p) + (q - p), by omega⟩ : Fin w.length) = j :=
                Fin.ext (by dsimp only; omega)
              rw [hjEq] at this; rwa [this]
            · dsimp only at hjk
              have hkLt := k.isLt
              have hkp : ¬(k.val < p) := by omega
              have := hα k; simp only [hkp, ↓reduceIte] at this; rw [this]
              exact hmid ⟨k.val + (q - p), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  | untilOp α β ihα ihβ =>
    have hαmem : ∀ χ ∈ α.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ (List.mem_append_left _ hχ))
    have hβmem : ∀ χ ∈ β.subformulas, χ.eval w ⟨p, hpq.trans hq⟩ = χ.eval w ⟨q, hq⟩ :=
      fun χ hχ ↦ heq χ (List.mem_cons_of_mem _ (List.mem_append_right _ hχ))
    have hα := ihα hαmem
    have hβ := ihβ hβmem
    have hself : (α.untilOp β).eval w ⟨p, hpq.trans hq⟩ = (α.untilOp β).eval w ⟨q, hq⟩ :=
      heq (α.untilOp β) List.mem_cons_self
    have hα_pq : α.eval w ⟨p, hpq.trans hq⟩ = α.eval w ⟨q, hq⟩ :=
      hαmem α α.self_mem_subformulas
    have hβ_pq : β.eval w ⟨p, hpq.trans hq⟩ = β.eval w ⟨q, hq⟩ :=
      hβmem β β.self_mem_subformulas
    have hge_eval : ∀ i : Fin w'.length, ¬(i.val < p) →
        (α.untilOp β).eval w' i = (α.untilOp β).eval w
          ⟨i.val + (q - p), by have := i.isLt; omega⟩ := fun i hip ↦ by
      have hiLt := i.isLt
      apply Bool.eq_iff_iff.mpr
      simp only [LTLFormula.eval_untilOp_eq_true]
      constructor
      · rintro ⟨j, hij, hβj, hmid⟩
        have hjLt := j.isLt
        have hjp : ¬(j.val < p) := by omega
        refine ⟨⟨j.val + (q - p), by omega⟩, by dsimp only; omega, ?_, fun k hik hkj ↦ ?_⟩
        · have := hβ j; simp only [hjp, ↓reduceIte] at this; rwa [← this]
        · dsimp only at hik hkj
          have hkLt := k.isLt
          have hk' : k.val - (q - p) < w'.length := by omega
          have hkp : ¬(k.val - (q - p) < p) := by omega
          have := hα ⟨k.val - (q - p), hk'⟩
          simp only [hkp, ↓reduceIte] at this
          have hkEq : (⟨k.val - (q - p) + (q - p), by omega⟩ : Fin w.length) = k :=
            Fin.ext (by dsimp only; omega)
          rw [hkEq] at this; rw [← this]
          exact hmid ⟨k.val - (q - p), hk'⟩ (by dsimp only; omega) (by dsimp only; omega)
      · rintro ⟨j, hij, hβj, hmid⟩
        have hjLt := j.isLt
        have hj' : j.val - (q - p) < w'.length := by omega
        have hjp : ¬(j.val - (q - p) < p) := by omega
        refine ⟨⟨j.val - (q - p), hj'⟩, by dsimp only; omega, ?_, fun k hik hkj ↦ ?_⟩
        · have := hβ ⟨j.val - (q - p), hj'⟩
          simp only [hjp, ↓reduceIte] at this
          have hjEq : (⟨j.val - (q - p) + (q - p), by omega⟩ : Fin w.length) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hjEq] at this; rwa [this]
        · dsimp only at hkj
          have hkLt := k.isLt
          have hkp : ¬(k.val < p) := by omega
          have := hα k; simp only [hkp, ↓reduceIte] at this; rw [this]
          exact hmid ⟨k.val + (q - p), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hp_eval : (α.untilOp β).eval w' ⟨p, hp_lt'⟩ = (α.untilOp β).eval w ⟨p, hpq.trans hq⟩ := by
      rw [hge_eval ⟨p, hp_lt'⟩ (Nat.lt_irrefl p), hself]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hα_p : α.eval w' ⟨p, hp_lt'⟩ = α.eval w ⟨p, hpq.trans hq⟩ := by
      have := hα ⟨p, hp_lt'⟩; simp only [Nat.lt_irrefl, ↓reduceIte] at this
      rw [this, hα_pq]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hβ_p : β.eval w' ⟨p, hp_lt'⟩ = β.eval w ⟨p, hpq.trans hq⟩ := by
      have := hβ ⟨p, hp_lt'⟩; simp only [Nat.lt_irrefl, ↓reduceIte] at this
      rw [this, hβ_pq]; congr 1; exact Fin.ext (by dsimp only; omega)
    intro i
    have hiLt := i.isLt
    by_cases hip : i.val < p
    · apply Bool.eq_iff_iff.mpr
      simp only [LTLFormula.eval_untilOp_eq_true, hip, ↓reduceIte]
      constructor
      · rintro ⟨j, hij, hβj, hmid⟩
        have hjLt := j.isLt
        rcases lt_trichotomy j.val p with hjp | hjp | hjp
        · refine ⟨⟨j.val, hjp.trans (hpq.trans hq)⟩, hij, ?_, fun k hik hkj ↦ ?_⟩
          · have := hβ j; simp only [hjp, ↓reduceIte] at this; rwa [← this]
          · have hkp : k.val < p := hkj.trans hjp
            have hk' : k.val < w'.length := by omega
            have := hα ⟨k.val, hk'⟩; simp only [hkp, ↓reduceIte] at this
            rw [← this]; exact hmid ⟨k.val, hk'⟩ hik hkj
        · refine ⟨⟨p, hpq.trans hq⟩, hip, ?_, fun k hik hkp ↦ ?_⟩
          · have hjEq : j = ⟨p, hp_lt'⟩ := Fin.ext hjp
            rw [← hβ_p, ← hjEq]; exact hβj
          · dsimp only at hkp
            have hk' : k.val < w'.length := by omega
            have := hα ⟨k.val, hk'⟩; simp only [hkp, ↓reduceIte] at this
            rw [← this]; exact hmid ⟨k.val, hk'⟩ hik (by dsimp only; omega)
        · have hu_p : (α.untilOp β).eval w' ⟨p, hp_lt'⟩ = true := by
            rw [LTLFormula.eval_untilOp_eq_true]
            exact ⟨j, hjp, hβj, fun k hpk hkj ↦ hmid k (hip.trans hpk) hkj⟩
          rw [hp_eval, LTLFormula.eval_untilOp_eq_true] at hu_p
          obtain ⟨j₀, hpj₀, hβj₀, hmid₀⟩ := hu_p
          refine ⟨j₀, hip.trans hpj₀, hβj₀, fun k hik hkj₀ ↦ ?_⟩
          rcases lt_trichotomy k.val p with hkp | hkp | hkp
          · have hk' : k.val < w'.length := by omega
            have := hα ⟨k.val, hk'⟩; simp only [hkp, ↓reduceIte] at this
            rw [← this]; exact hmid ⟨k.val, hk'⟩ hik (hkp.trans hjp)
          · have hkEq : k = ⟨p, hpq.trans hq⟩ := Fin.ext hkp
            rw [hkEq, ← hα_p]; exact hmid ⟨p, hp_lt'⟩ hip hjp
          · exact hmid₀ k hkp hkj₀
      · rintro ⟨j, hij, hβj, hmid⟩
        have hjLt := j.isLt
        rcases lt_trichotomy j.val p with hjp | hjp | hjp
        · have hj' : j.val < w'.length := by omega
          refine ⟨⟨j.val, hj'⟩, hij, ?_, fun k hik hkj ↦ ?_⟩
          · have := hβ ⟨j.val, hj'⟩; simp only [hjp, ↓reduceIte] at this; rwa [this]
          · have hkp : k.val < p := hkj.trans hjp
            have := hα k; simp only [hkp, ↓reduceIte] at this
            rw [this]; exact hmid ⟨k.val, hkp.trans (hpq.trans hq)⟩ hik hkj
        · refine ⟨⟨p, hp_lt'⟩, hip, ?_, fun k hik hkp ↦ ?_⟩
          · have hjEq : j = ⟨p, hpq.trans hq⟩ := Fin.ext hjp
            rw [hβ_p, ← hjEq]; exact hβj
          · dsimp only at hkp
            have := hα k; simp only [hkp, ↓reduceIte] at this
            rw [this]; exact hmid ⟨k.val, hkp.trans (hpq.trans hq)⟩ hik (by dsimp only; omega)
        · have hu_p : (α.untilOp β).eval w ⟨p, hpq.trans hq⟩ = true := by
            rw [LTLFormula.eval_untilOp_eq_true]
            exact ⟨j, hjp, hβj, fun k hpk hkj ↦ hmid k (hip.trans hpk) hkj⟩
          rw [← hp_eval, LTLFormula.eval_untilOp_eq_true] at hu_p
          obtain ⟨j₀, hpj₀, hβj₀, hmid₀⟩ := hu_p
          refine ⟨j₀, hip.trans hpj₀, hβj₀, fun k hik hkj₀ ↦ ?_⟩
          rcases lt_trichotomy k.val p with hkp | hkp | hkp
          · have := hα k; simp only [hkp, ↓reduceIte] at this
            rw [this]; exact hmid ⟨k.val, hkp.trans (hpq.trans hq)⟩ hik (hkp.trans hjp)
          · have hkEq : k = ⟨p, hp_lt'⟩ := Fin.ext hkp
            rw [hkEq, hα_p]; exact hmid ⟨p, hpq.trans hq⟩ hip hjp
          · exact hmid₀ k hkp hkj₀
    · simp only [hip, ↓reduceIte]
      exact hge_eval i hip

/-- Every `LTLRecognizer` recognizing a non-empty language accepts a word of length at most
`2 ^ R.formula.nodeCount`. -/
theorem ltl_shortest_word_le_two_pow (R : LTLRecognizer) (h : R.language.Nonempty) :
    ∃ w ∈ R.language, w.length ≤ 2 ^ R.formula.nodeCount := by
  obtain ⟨w, hw⟩ := h
  suffices hmain : ∀ n (w : List (Fin R.alphSize)), w.length = n → w ∈ R.language →
      ∃ w' ∈ R.language, w'.length ≤ 2 ^ R.formula.nodeCount from hmain w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    by_cases hle : n ≤ 2 ^ R.formula.nodeCount
    · exact ⟨w, hw, hlen ▸ hle⟩
    · obtain ⟨hpos, heval⟩ := hw
      let state : Fin w.length → (Fin R.formula.nodeCount → Bool) := fun i k ↦
        (R.formula.subformulas[k.val]'(by rw [LTLFormula.length_subformulas]; exact k.isLt)).eval
          (w.map Fin.val) (i.cast (List.length_map _).symm)
      have hcard : Fintype.card (Fin R.formula.nodeCount → Bool) < Fintype.card (Fin w.length) := by
        simp [Fintype.card_fin, hlen]; omega
      obtain ⟨i₁, i₂, hne, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt state hcard
      have hor : i₁.val < i₂.val ∨ i₂.val < i₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
      wlog hpq : i₁.val < i₂.val generalizing i₁ i₂
      · exact this i₂ i₁ hne.symm hst.symm hor.symm (hor.resolve_left hpq)
      have hi2Lt := i₂.isLt
      have hmap_len : (w.map Fin.val).length = w.length := List.length_map _
      have heq_sub : ∀ χ ∈ R.formula.subformulas,
          χ.eval (w.map Fin.val) ⟨i₁.val, hmap_len.symm ▸ i₁.isLt⟩ =
          χ.eval (w.map Fin.val) ⟨i₂.val, hmap_len.symm ▸ i₂.isLt⟩ := by
        intro χ hχ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hχ
        have hk' : k < R.formula.nodeCount := by rwa [LTLFormula.length_subformulas] at hk
        exact congrFun hst ⟨k, hk'⟩
      let w' : List (Fin R.alphSize) := w.take i₁.val ++ w.drop i₂.val
      have hw'_len : w'.length = w.length - (i₂.val - i₁.val) := by
        simp [w', List.length_take_of_le (hpq.trans hi2Lt).le]; omega
      have hw'_pos : 0 < w'.length := by omega
      have hw'_lt : w'.length < n := by omega
      have hmap_eq : w'.map Fin.val =
          (w.map Fin.val).take i₁.val ++ (w.map Fin.val).drop i₂.val := by
        simp [w', List.map_append, List.map_take, List.map_drop]
      have hexc := ltl_excise_eval (w := w.map Fin.val) (p := i₁.val) (q := i₂.val)
        hpq (hmap_len.symm ▸ hi2Lt) R.formula heq_sub
      have hw'_mem : w' ∈ R.language := by
        refine ⟨hw'_pos, ?_⟩
        have hpos_eval : ∀ (j : Fin w'.length),
            R.formula.eval (w'.map Fin.val) (j.cast (List.length_map _).symm) =
            R.formula.eval (w.map Fin.val)
              ⟨if j.val < i₁.val then j.val else j.val + (i₂.val - i₁.val), by
                have := j.isLt; split_ifs <;> omega⟩ := by
          intro j
          have hjLt := j.isLt
          have h := hexc ⟨j.val, by simp; omega⟩
          have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
              a.val = b.val → R.formula.eval l₁ a = R.formula.eval l₂ b := by
            rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
          exact (hcongr hmap_eq _ _ rfl).trans h
        rw [hpos_eval (R.outputPos.index w'.length hw'_pos)]
        cases hOp : R.outputPos with
        | first =>
          simp only [hOp, OutputPos.index_first] at heval ⊢
          by_cases h0 : 0 < i₁.val
          · simp only [h0, ↓reduceIte]; exact heval
          · have hi1 : i₁.val = 0 := by omega
            simp only [h0, ↓reduceIte]
            have hself := heq_sub R.formula R.formula.self_mem_subformulas
            have heq1 : (⟨i₁.val, hmap_len.symm ▸ i₁.isLt⟩ : Fin (w.map Fin.val).length) =
                (⟨0, hpos⟩ : Fin w.length).cast (List.length_map _).symm := Fin.ext hi1
            have heq2 : (⟨0 + (i₂.val - i₁.val), by rw [hmap_len]; omega⟩ :
                Fin (w.map Fin.val).length) =
                ⟨i₂.val, hmap_len.symm ▸ hi2Lt⟩ := Fin.ext (by simp; omega)
            rw [heq2, ← hself, heq1]; exact heval
        | last =>
          simp only [hOp, OutputPos.index_last] at heval ⊢
          have hnot : ¬(w'.length - 1 < i₁.val) := by omega
          simp only [hnot, ↓reduceIte]
          have heqLast : (⟨w'.length - 1 + (i₂.val - i₁.val), by rw [hmap_len]; omega⟩ :
              Fin (w.map Fin.val).length) =
              (⟨w.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin w.length).cast
                (List.length_map _).symm := Fin.ext (by simp; omega)
          rw [heqLast]; exact heval
      exact ih w'.length hw'_lt w' rfl hw'_mem

/-! ### Linear Small-Model Property for `P`-only and `F`-only LTL (Sistla–Clarke 1985) -/

private theorem past_subword_eval {w : List ℕ} {pos : List (Fin w.length)}
    (hmono : ∀ s t : Fin pos.length,
      s.val < t.val → (pos[s.val]'s.isLt).val < (pos[t.val]'t.isLt).val)
    (ψ : LTLFormula ℕ) (hpast : ψ.IsPastOnly)
    (hwit : ∀ α : LTLFormula ℕ, (LTLFormula.since .top α) ∈ ψ.subformulas →
      (∃ j : Fin w.length, α.eval w j = true) →
      ∃ j ∈ pos, α.eval w j = true ∧ ∀ k : Fin w.length, α.eval w k = true → j.val ≤ k.val) :
    ∀ t : Fin pos.length,
      ψ.eval (pos.map fun j ↦ w[j]) (t.cast (List.length_map _).symm) =
        ψ.eval w (pos[t.val]'t.isLt) := by
  have hlt_iff : ∀ s t : Fin pos.length,
      (pos[s.val]'s.isLt).val < (pos[t.val]'t.isLt).val ↔ s.val < t.val := fun s t ↦ by
    constructor
    · intro hlt
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hts
      · have hseq : s = t := Fin.ext heq.symm; subst hseq; omega
      · have := hmono t s hts; omega
    · exact hmono s t
  induction ψ with
  | top | bot => intro _; rfl
  | atom a =>
    intro t
    simp [LTLFormula.eval_atom]
  | neg α ih =>
    intro t
    have hα := ih hpast (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ hγ)) t
    rw [LTLFormula.eval_neg, LTLFormula.eval_neg, hα]
  | and α β ihα ihβ =>
    intro t
    have hα := ihα hpast.1
      (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ (List.mem_append_left _ hγ))) t
    have hβ := ihβ hpast.2
      (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ (List.mem_append_right _ hγ))) t
    rw [LTLFormula.eval_and, LTLFormula.eval_and, hα, hβ]
  | or α β ihα ihβ =>
    intro t
    have hα := ihα hpast.1
      (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ (List.mem_append_left _ hγ))) t
    have hβ := ihβ hpast.2
      (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ (List.mem_append_right _ hγ))) t
    rw [LTLFormula.eval_or, LTLFormula.eval_or, hα, hβ]
  | untilOp _ _ => exact False.elim hpast
  | since γ α _ ihα =>
    obtain ⟨rfl, hαp⟩ := hpast
    have hα := ihα hαp (fun δ hδ ↦ hwit δ (List.mem_cons_of_mem _ (List.mem_append_right _ hδ)))
    intro t
    apply Bool.eq_iff_iff.mpr
    change (α.past.eval (pos.map fun j ↦ w[j]) (t.cast (List.length_map _).symm) = true) ↔
      (α.past.eval w (pos[t.val]'t.isLt) = true)
    simp only [LTLFormula.eval_past_eq_true]
    constructor
    · rintro ⟨s, hst, hαs⟩
      let s' : Fin pos.length := s.cast (List.length_map _)
      refine ⟨pos[s'.val]'s'.isLt, hmono s' t hst, ?_⟩
      simpa [s'] using (hα s').symm.trans hαs
    · rintro ⟨j, hjt, hαj⟩
      obtain ⟨j₀, hj₀mem, hαj₀, hmin⟩ := hwit α List.mem_cons_self ⟨j, hαj⟩
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hj₀mem
      have hst : s < t.val := (hlt_iff ⟨s, hs⟩ t).mp ((hmin j hαj).trans_lt hjt)
      refine ⟨(⟨s, hs⟩ : Fin pos.length).cast (List.length_map _).symm, hst, ?_⟩
      exact (hα ⟨s, hs⟩).trans hαj₀

private theorem future_subword_eval {w : List ℕ} {pos : List (Fin w.length)}
    (hmono : ∀ s t : Fin pos.length,
      s.val < t.val → (pos[s.val]'s.isLt).val < (pos[t.val]'t.isLt).val)
    (ψ : LTLFormula ℕ) (hfut : ψ.IsFutureOnly)
    (hwit : ∀ α : LTLFormula ℕ, (LTLFormula.untilOp .top α) ∈ ψ.subformulas →
      (∃ j : Fin w.length, α.eval w j = true) →
      ∃ j ∈ pos, α.eval w j = true ∧ ∀ k : Fin w.length, α.eval w k = true → k.val ≤ j.val) :
    ∀ t : Fin pos.length,
      ψ.eval (pos.map fun j ↦ w[j]) (t.cast (List.length_map _).symm) =
        ψ.eval w (pos[t.val]'t.isLt) := by
  have hlt_iff : ∀ s t : Fin pos.length,
      (pos[s.val]'s.isLt).val < (pos[t.val]'t.isLt).val ↔ s.val < t.val := fun s t ↦ by
    constructor
    · intro hlt
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hts
      · have hseq : s = t := Fin.ext heq.symm; subst hseq; omega
      · have := hmono t s hts; omega
    · exact hmono s t
  induction ψ with
  | top | bot => intro _; rfl
  | atom a => intro t; simp [LTLFormula.eval_atom]
  | neg α ih =>
    intro t
    have hα := ih hfut (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ hγ)) t
    rw [LTLFormula.eval_neg, LTLFormula.eval_neg, hα]
  | and α β ihα ihβ =>
    intro t
    have hα := ihα hfut.1
      (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ (List.mem_append_left _ hγ))) t
    have hβ := ihβ hfut.2
      (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ (List.mem_append_right _ hγ))) t
    rw [LTLFormula.eval_and, LTLFormula.eval_and, hα, hβ]
  | or α β ihα ihβ =>
    intro t
    have hα := ihα hfut.1
      (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ (List.mem_append_left _ hγ))) t
    have hβ := ihβ hfut.2
      (fun γ hγ ↦ hwit γ (List.mem_cons_of_mem _ (List.mem_append_right _ hγ))) t
    rw [LTLFormula.eval_or, LTLFormula.eval_or, hα, hβ]
  | since _ _ => exact False.elim hfut
  | untilOp γ α _ ihα =>
    obtain ⟨rfl, hαf⟩ := hfut
    have hα := ihα hαf (fun δ hδ ↦ hwit δ (List.mem_cons_of_mem _ (List.mem_append_right _ hδ)))
    intro t
    apply Bool.eq_iff_iff.mpr
    change (α.future.eval (pos.map fun j ↦ w[j]) (t.cast (List.length_map _).symm) = true) ↔
      (α.future.eval w (pos[t.val]'t.isLt) = true)
    simp only [LTLFormula.eval_future_eq_true]
    constructor
    · rintro ⟨s, hts, hαs⟩
      let s' : Fin pos.length := s.cast (List.length_map _)
      refine ⟨pos[s'.val]'s'.isLt, hmono t s' hts, ?_⟩
      simpa [s'] using (hα s').symm.trans hαs
    · rintro ⟨j, htj, hαj⟩
      obtain ⟨j₀, hj₀mem, hαj₀, hmax⟩ := hwit α List.mem_cons_self ⟨j, hαj⟩
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hj₀mem
      have hts : t.val < s := (hlt_iff t ⟨s, hs⟩).mp (htj.trans_le (hmax j hαj))
      refine ⟨(⟨s, hs⟩ : Fin pos.length).cast (List.length_map _).symm, hts, ?_⟩
      exact (hα ⟨s, hs⟩).trans hαj₀

private theorem filter_finRange_strictMono {n : ℕ} (p : Fin n → Bool) :
    let pos := (List.finRange n).filter p
    ∀ s t : Fin pos.length, s.val < t.val → (pos[s.val]'s.isLt).val < (pos[t.val]'t.isLt).val := by
  intro pos
  have hpw : pos.Pairwise (fun a b : Fin n ↦ a.val < b.val) := by
    refine List.Pairwise.filter p ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  intro s t hst
  exact (List.pairwise_iff_getElem.mp hpw) s.val t.val s.isLt t.isLt hst

private theorem length_filter_finRange_le_of_subset {n : ℕ} (S : List (Fin n)) :
    ((List.finRange n).filter fun x ↦ decide (x ∈ S)).length ≤ S.length := by
  have hsub : ((List.finRange n).filter fun x ↦ decide (x ∈ S)) ⊆ S := by
    intro x hx; exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  have hnd : ((List.finRange n).filter fun x ↦ decide (x ∈ S)).Nodup :=
    (List.nodup_finRange n).filter _
  exact List.Subperm.length_le (List.subperm_of_subset hnd hsub)

/-- Linear small-model property for `P`-only LTL: every `P`-only `LTLRecognizer` recognizing a
non-empty language accepts a word of length at most `R.formula.nodeCount + 1`. -/
theorem pastLTL_shortest_word_le (R : LTLRecognizer) (hpast : R.formula.IsPastOnly)
    (h : R.language.Nonempty) :
    ∃ w ∈ R.language, w.length ≤ R.formula.nodeCount + 1 := by
  obtain ⟨w, hw_pos, hw_eval⟩ := h
  let i₀ : Fin w.length := R.outputPos.index w.length hw_pos
  let firstWit (ψ : LTLFormula ℕ) : Option (Fin w.length) :=
    match ψ with
    | .since .top α =>
      ((List.finRange w.length).filter fun j ↦
        α.eval (w.map Fin.val) (j.cast (List.length_map _).symm)).head?
    | _ => none
  let S : List (Fin w.length) := i₀ :: R.formula.subformulas.filterMap firstWit
  let pos : List (Fin w.length) := (List.finRange w.length).filter fun j ↦ decide (j ∈ S)
  have hi₀_mem : i₀ ∈ pos :=
    List.mem_filter.mpr ⟨List.mem_finRange i₀, decide_eq_true List.mem_cons_self⟩
  have hpos_ne : 0 < pos.length := List.length_pos_of_mem hi₀_mem
  have hpos_le : pos.length ≤ R.formula.nodeCount + 1 := by
    have h1 := length_filter_finRange_le_of_subset S
    have h2 : S.length ≤ R.formula.subformulas.length + 1 := by
      simp only [S, List.length_cons]
      exact Nat.succ_le_succ (List.length_filterMap_le _ _)
    rw [LTLFormula.length_subformulas] at h2
    exact h1.trans h2
  have hmono := filter_finRange_strictMono (fun j : Fin w.length ↦ decide (j ∈ S))
  let w' : List (Fin R.alphSize) := pos.map fun j ↦ w[j]
  have hw'_len : w'.length = pos.length := List.length_map _
  have hw'_map :
      w'.map Fin.val = pos.map fun j ↦ (w.map Fin.val)[j.cast (List.length_map _).symm] := by
    simp [w', List.map_map, Function.comp_def]
  have hwit : ∀ α : LTLFormula ℕ, (LTLFormula.since .top α) ∈ R.formula.subformulas →
      (∃ j : Fin (w.map Fin.val).length, α.eval (w.map Fin.val) j = true) →
      ∃ j ∈ pos.map (Fin.cast (List.length_map _).symm),
        α.eval (w.map Fin.val) j = true ∧
        ∀ k : Fin (w.map Fin.val).length, α.eval (w.map Fin.val) k = true → j.val ≤ k.val := by
    intro α hmem ⟨j, hj⟩
    set L := (List.finRange w.length).filter fun r ↦
      α.eval (w.map Fin.val) (r.cast (List.length_map _).symm)
    have hne : L ≠ [] := by
      intro hnil
      have hmemL : j.cast (List.length_map _) ∈ L :=
        List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hj⟩
      simp [hnil] at hmemL
    cases hL : L with
    | nil => exact absurd hL hne
    | cons j₀ js =>
      have hj₀_L : j₀ ∈ L := by rw [hL]; exact List.mem_cons_self
      have hj₀_eval : α.eval (w.map Fin.val) (j₀.cast (List.length_map _).symm) = true :=
        (List.mem_filter.mp hj₀_L).2
      have hj₀_S : j₀ ∈ S := List.mem_cons_of_mem _ (List.mem_filterMap.mpr
        ⟨.since .top α, hmem, by change L.head? = some j₀; rw [hL]; rfl⟩)
      have hj₀_pos : j₀ ∈ pos := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hj₀_S⟩
      refine ⟨j₀.cast (List.length_map _).symm, List.mem_map.mpr ⟨j₀, hj₀_pos, rfl⟩, hj₀_eval,
        fun k hk ↦ ?_⟩
      have hkL : k.cast (List.length_map _) ∈ L :=
        List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hk⟩
      rw [hL] at hkL
      rcases List.mem_cons.mp hkL with heq | hmem_js
      · simp [← heq]
      · have hpw : L.Pairwise (fun a b : Fin w.length ↦ a.val < b.val) := by
          refine List.Pairwise.filter _ ?_
          rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
        rw [hL, List.pairwise_cons] at hpw
        exact (hpw.1 _ hmem_js).le
  let hlenM : (w.map Fin.val).length = w.length := List.length_map _
  let posCast : List (Fin (w.map Fin.val).length) := pos.map (Fin.cast hlenM.symm)
  have hpos_cast_mono : ∀ s t : Fin posCast.length,
      s.val < t.val →
      (posCast[s.val]'s.isLt).val < (posCast[t.val]'t.isLt).val := fun s t hst ↦ by
    have hs : s.val < pos.length := by simpa [posCast] using s.isLt
    have ht : t.val < pos.length := by simpa [posCast] using t.isLt
    simpa [posCast] using hmono ⟨s.val, hs⟩ ⟨t.val, ht⟩ hst
  have hev := past_subword_eval (w := w.map Fin.val)
    (pos := posCast) hpos_cast_mono R.formula hpast hwit
  have hmapEq : posCast.map (fun j ↦ (w.map Fin.val)[j]) = w'.map Fin.val := by
    rw [hw'_map]; simp [posCast, List.map_map]
  refine ⟨w', ⟨hw'_len.symm ▸ hpos_ne, ?_⟩, hw'_len.symm ▸ hpos_le⟩
  have hidx_eq : pos[(R.outputPos.index pos.length hpos_ne).val]'
      (R.outputPos.index pos.length hpos_ne).isLt = i₀ := by
    cases hOp : R.outputPos with
    | first =>
      have hi₀0 : i₀.val = 0 := by simp [i₀, hOp]
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hi₀_mem
      have h0le : (pos[0]'hpos_ne).val ≤ 0 := by
        by_cases hk0 : k = 0
        · subst hk0; rw [hkeq, hi₀0]
        · have := hmono ⟨0, hpos_ne⟩ ⟨k, hk⟩ (by dsimp only; omega)
          rw [hkeq, hi₀0] at this; omega
      exact Fin.ext (by simp [hi₀0]; omega)
    | last =>
      have hi₀L : i₀.val = w.length - 1 := by simp [i₀, hOp]
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hi₀_mem
      have hLast : w.length - 1 ≤ (pos[pos.length - 1]'(Nat.sub_lt hpos_ne Nat.one_pos)).val := by
        by_cases hkL : k = pos.length - 1
        · subst hkL; rw [hkeq, hi₀L]
        · have := hmono ⟨k, hk⟩ ⟨pos.length - 1, Nat.sub_lt hpos_ne Nat.one_pos⟩
            (by dsimp only; omega)
          rw [hkeq, hi₀L] at this; omega
      have hlt := (pos[pos.length - 1]'(Nat.sub_lt hpos_ne Nat.one_pos)).isLt
      exact Fin.ext (by simp [hi₀L]; omega)
  have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
      a.val = b.val → R.formula.eval l₁ a = R.formula.eval l₂ b := by
    rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
  let tIdx : Fin posCast.length :=
    ⟨(R.outputPos.index w'.length (hw'_len.symm ▸ hpos_ne)).val, by
      simp [posCast, ← hw'_len]⟩
  have hstep1 := hcongr hmapEq.symm
    ((R.outputPos.index w'.length (hw'_len.symm ▸ hpos_ne)).cast (List.length_map _).symm)
    (tIdx.cast (List.length_map _).symm) rfl
  rw [hstep1, hev tIdx]
  have hfinEq : (posCast[tIdx.val]'tIdx.isLt) = i₀.cast hlenM.symm := by
    apply Fin.ext
    have hidxVal : (R.outputPos.index w'.length (hw'_len.symm ▸ hpos_ne)).val =
        (R.outputPos.index pos.length hpos_ne).val := by
      cases R.outputPos <;> simp [hw'_len]
    simpa [posCast, tIdx, hidxVal] using congrArg Fin.val hidx_eq
  rw [hfinEq]; exact hw_eval

/-- Linear small-model property for `F`-only LTL: every `F`-only `LTLRecognizer` recognizing a
non-empty language accepts a word of length at most `R.formula.nodeCount + 1`. -/
theorem futureLTL_shortest_word_le (R : LTLRecognizer) (hfut : R.formula.IsFutureOnly)
    (h : R.language.Nonempty) :
    ∃ w ∈ R.language, w.length ≤ R.formula.nodeCount + 1 := by
  obtain ⟨w, hw_pos, hw_eval⟩ := h
  let i₀ : Fin w.length := R.outputPos.index w.length hw_pos
  let lastWit (ψ : LTLFormula ℕ) : Option (Fin w.length) :=
    match ψ with
    | .untilOp .top α =>
      ((List.finRange w.length).filter fun j ↦
        α.eval (w.map Fin.val) (j.cast (List.length_map _).symm)).getLast?
    | _ => none
  let S : List (Fin w.length) := i₀ :: R.formula.subformulas.filterMap lastWit
  let pos : List (Fin w.length) := (List.finRange w.length).filter fun j ↦ decide (j ∈ S)
  have hi₀_mem : i₀ ∈ pos :=
    List.mem_filter.mpr ⟨List.mem_finRange i₀, decide_eq_true List.mem_cons_self⟩
  have hpos_ne : 0 < pos.length := List.length_pos_of_mem hi₀_mem
  have hpos_le : pos.length ≤ R.formula.nodeCount + 1 := by
    have h1 := length_filter_finRange_le_of_subset S
    have h2 : S.length ≤ R.formula.subformulas.length + 1 := by
      simp only [S, List.length_cons]
      exact Nat.succ_le_succ (List.length_filterMap_le _ _)
    rw [LTLFormula.length_subformulas] at h2
    exact h1.trans h2
  have hmono := filter_finRange_strictMono (fun j : Fin w.length ↦ decide (j ∈ S))
  let w' : List (Fin R.alphSize) := pos.map fun j ↦ w[j]
  have hw'_len : w'.length = pos.length := List.length_map _
  have hw'_map :
      w'.map Fin.val = pos.map fun j ↦ (w.map Fin.val)[j.cast (List.length_map _).symm] := by
    simp [w', List.map_map, Function.comp_def]
  have hwit : ∀ α : LTLFormula ℕ, (LTLFormula.untilOp .top α) ∈ R.formula.subformulas →
      (∃ j : Fin (w.map Fin.val).length, α.eval (w.map Fin.val) j = true) →
      ∃ j ∈ pos.map (Fin.cast (List.length_map _).symm),
        α.eval (w.map Fin.val) j = true ∧
        ∀ k : Fin (w.map Fin.val).length, α.eval (w.map Fin.val) k = true → k.val ≤ j.val := by
    intro α hmem ⟨j, hj⟩
    set L := (List.finRange w.length).filter fun r ↦
      α.eval (w.map Fin.val) (r.cast (List.length_map _).symm)
    have hne : L ≠ [] := by
      intro hnil
      have hmemL : j.cast (List.length_map _) ∈ L :=
        List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hj⟩
      simp [hnil] at hmemL
    let j₀ := L.getLast hne
    have hj₀_L : j₀ ∈ L := List.getLast_mem hne
    have hj₀_eval : α.eval (w.map Fin.val) (j₀.cast (List.length_map _).symm) = true :=
      (List.mem_filter.mp hj₀_L).2
    have hj₀_S : j₀ ∈ S := List.mem_cons_of_mem _ (List.mem_filterMap.mpr
      ⟨.untilOp .top α, hmem, by simp [lastWit, L, j₀]⟩)
    have hj₀_pos : j₀ ∈ pos := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hj₀_S⟩
    refine ⟨j₀.cast (List.length_map _).symm, List.mem_map.mpr ⟨j₀, hj₀_pos, rfl⟩, hj₀_eval,
      fun k hk ↦ ?_⟩
    have hkL : k.cast (List.length_map _) ∈ L :=
      List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hk⟩
    obtain ⟨idx, hidx, hkeq⟩ := List.getElem_of_mem hkL
    have hpw : L.Pairwise (fun a b : Fin w.length ↦ a.val < b.val) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
    have hj₀_eq : j₀ = L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) :=
      List.getLast_eq_getElem hne
    by_cases hlast : idx = L.length - 1
    · subst hlast
      have : k.cast (List.length_map _) = j₀ := hkeq.symm.trans hj₀_eq.symm
      simp [← this]
    · have hlt := (List.pairwise_iff_getElem.mp hpw) idx (L.length - 1) hidx
        (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) (by omega)
      rw [hkeq, ← hj₀_eq] at hlt
      exact hlt.le
  let hlenM : (w.map Fin.val).length = w.length := List.length_map _
  let posCast : List (Fin (w.map Fin.val).length) := pos.map (Fin.cast hlenM.symm)
  have hpos_cast_mono : ∀ s t : Fin posCast.length,
      s.val < t.val →
      (posCast[s.val]'s.isLt).val < (posCast[t.val]'t.isLt).val := fun s t hst ↦ by
    have hs : s.val < pos.length := by simpa [posCast] using s.isLt
    have ht : t.val < pos.length := by simpa [posCast] using t.isLt
    simpa [posCast] using hmono ⟨s.val, hs⟩ ⟨t.val, ht⟩ hst
  have hev := future_subword_eval (w := w.map Fin.val)
    (pos := posCast) hpos_cast_mono R.formula hfut hwit
  have hmapEq : posCast.map (fun j ↦ (w.map Fin.val)[j]) = w'.map Fin.val := by
    rw [hw'_map]; simp [posCast, List.map_map]
  refine ⟨w', ⟨hw'_len.symm ▸ hpos_ne, ?_⟩, hw'_len.symm ▸ hpos_le⟩
  have hidx_eq : pos[(R.outputPos.index pos.length hpos_ne).val]'
      (R.outputPos.index pos.length hpos_ne).isLt = i₀ := by
    cases hOp : R.outputPos with
    | first =>
      have hi₀0 : i₀.val = 0 := by simp [i₀, hOp]
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hi₀_mem
      have h0le : (pos[0]'hpos_ne).val ≤ 0 := by
        by_cases hk0 : k = 0
        · subst hk0; rw [hkeq, hi₀0]
        · have := hmono ⟨0, hpos_ne⟩ ⟨k, hk⟩ (by dsimp only; omega)
          rw [hkeq, hi₀0] at this; omega
      exact Fin.ext (by simp [hi₀0]; omega)
    | last =>
      have hi₀L : i₀.val = w.length - 1 := by simp [i₀, hOp]
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hi₀_mem
      have hLast : w.length - 1 ≤ (pos[pos.length - 1]'(Nat.sub_lt hpos_ne Nat.one_pos)).val := by
        by_cases hkL : k = pos.length - 1
        · subst hkL; rw [hkeq, hi₀L]
        · have := hmono ⟨k, hk⟩ ⟨pos.length - 1, Nat.sub_lt hpos_ne Nat.one_pos⟩
            (by dsimp only; omega)
          rw [hkeq, hi₀L] at this; omega
      have hlt := (pos[pos.length - 1]'(Nat.sub_lt hpos_ne Nat.one_pos)).isLt
      exact Fin.ext (by simp [hi₀L]; omega)
  have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
      a.val = b.val → R.formula.eval l₁ a = R.formula.eval l₂ b := by
    rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
  let tIdx : Fin posCast.length :=
    ⟨(R.outputPos.index w'.length (hw'_len.symm ▸ hpos_ne)).val, by
      simp [posCast, ← hw'_len]⟩
  have hstep1 := hcongr hmapEq.symm
    ((R.outputPos.index w'.length (hw'_len.symm ▸ hpos_ne)).cast (List.length_map _).symm)
    (tIdx.cast (List.length_map _).symm) rfl
  rw [hstep1, hev tIdx]
  have hfinEq : (posCast[tIdx.val]'tIdx.isLt) = i₀.cast hlenM.symm := by
    apply Fin.ext
    have hidxVal : (R.outputPos.index w'.length (hw'_len.symm ▸ hpos_ne)).val =
        (R.outputPos.index pos.length hpos_ne).val := by
      cases R.outputPos <;> simp [hw'_len]
    simpa [posCast, tIdx, hidxVal] using congrArg Fin.val hidx_eq
  rw [hfinEq]; exact hw_eval

end Papers.arxiv_2510_19315
