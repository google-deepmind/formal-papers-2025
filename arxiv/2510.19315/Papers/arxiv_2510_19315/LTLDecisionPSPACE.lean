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

public import Papers.arxiv_2510_19315.LTLSmallModel
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.arxiv_2510_19315.UHATToLTLPoly
import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith

/-!
# PSPACE Decision Procedure for LTL Non-Emptiness

This module proves `ltlNonEmpty_mem_PSPACE`: `LTLNonEmpty ∈ Cslib.Complexity.PSPACE encLTL`
(Sistla & Clarke 1985; Section 4 of `arXiv:2510.19315v3`), via a polynomial-time Hintikka transition
relation over `R.formula.tokens` and Savitch's algorithm
(`Cslib.Reachability.computableInO_savitch`).
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Cslib.Reachability Turing Turing.MultiTapeTM

/-! ### Hintikka Transition Graph on `(m + 2)`-Bit States -/

/-- Local consistency check on a candidate Hintikka state bitstring `u` of length `m + 2`
(leading tag `[false, true]`, followed by truth bits for each subformula in `R.formula.tokens`). -/
@[expose] def ltlIsLocal (R : LTLRecognizer) (u : List Bool) : Bool :=
  let toks := R.formula.tokens
  let m := toks.length
  decide (0 < R.alphSize) &&
    decide (u.length = m + 2) && !u.getD 0 false && u.getD 1 false &&
    ((List.range R.alphSize).any fun a ↦
      toks.zipIdx.all fun q ↦
        !decide (q.1.1 = .atom) ||
          decide (u.getD (q.2 + 2) false = decide (a = min (R.alphSize + 1) q.1.2))) &&
    (toks.zipIdx.all fun q ↦
      let bi := u.getD (q.2 + 2) false
      let bl := u.getD (q.2 + 3) false
      let br := u.getD (subEnd toks (q.2 + 1) + 2) false
      match q.1.1 with
      | .top => bi
      | .bot => !bi
      | .atom => true
      | .neg => decide (bi = !bl)
      | .and => decide (bi = (bl && br))
      | .or => decide (bi = (bl || br))
      | .since => true
      | .untilOp => true)

/-- Initial-position Hintikka constraints (position `0` of the word). -/
@[expose] def ltlIsInit (R : LTLRecognizer) (u : List Bool) : Bool :=
  let toks := R.formula.tokens
  (match R.outputPos with | .first => u.getD 2 false | .last => true) &&
    (toks.zipIdx.all fun q ↦ !decide (q.1.1 = .since) || !u.getD (q.2 + 2) false)

/-- Final-position Hintikka constraints (last position of the word). -/
@[expose] def ltlIsFinal (R : LTLRecognizer) (u : List Bool) : Bool :=
  let toks := R.formula.tokens
  (match R.outputPos with | .first => true | .last => u.getD 2 false) &&
    (toks.zipIdx.all fun q ↦ !decide (q.1.1 = .untilOp) || !u.getD (q.2 + 2) false)

/-- Adjacent-position Hintikka transition constraints for `since` and `untilOp`. -/
@[expose] def ltlIsStep (R : LTLRecognizer) (u v : List Bool) : Bool :=
  let toks := R.formula.tokens
  toks.zipIdx.all fun q ↦
    let r := subEnd toks (q.2 + 1)
    match q.1.1 with
    | .since =>
      decide (v.getD (q.2 + 2) false =
        (u.getD (r + 2) false || (u.getD (q.2 + 3) false && u.getD (q.2 + 2) false)))
    | .untilOp =>
      decide (u.getD (q.2 + 2) false =
        (v.getD (r + 2) false || (v.getD (q.2 + 3) false && v.getD (q.2 + 2) false)))
    | _ => true

/-- Directed edge predicate on `(m + 2)`-bit vertices for Savitch reachability deciding
`LTLNonEmpty`. -/
@[expose] def ltlEdge (R : LTLRecognizer) (u v : List Bool) : Bool :=
  let w := R.formula.tokens.length + 2
  let isSrc := decide (u.length = w) && u.all (!·)
  let isDst := decide (v.length = w) && v.all id
  (isSrc && ltlIsLocal R v && ltlIsInit R v) ||
  (ltlIsLocal R u && ltlIsLocal R v && ltlIsStep R u v) ||
  (ltlIsLocal R u && ltlIsFinal R u && isDst)

private theorem list_getLastD_eq_getElem {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa using ih (List.cons_ne_nil y ys)

private theorem relatesWithinSteps_mono {α : Type*} {r : α → α → Prop} {a b : α} {m n : ℕ}
    (h : Relation.RelatesWithinSteps r a b m) (hmn : m ≤ n) :
    Relation.RelatesWithinSteps r a b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact h
  | succ k ih => exact Relation.RelatesWithinSteps.succ_iff.mpr ⟨b, ih, Relation.ReflGen.refl⟩

private theorem ltlEdge_savitch_iff (R : LTLRecognizer) :
    let w := R.formula.tokens.length + 2
    savitch (ltlEdge R) w w (List.replicate w false) (List.replicate w true) = true ↔
      R ∈ LTLNonEmpty := by
  intro w
  set m := R.formula.tokens.length
  have hm_eq : m = R.formula.nodeCount := LTLFormula.length_tokens R.formula
  have hm_pos : 0 < m := hm_eq ▸ R.formula.nodeCount_pos
  have hw_pos : 2 < w := by omega
  have hsrc_len : (List.replicate w false).length = w := List.length_replicate
  have hdst_len : (List.replicate w true).length = w := List.length_replicate
  rw [savitch_iff hsrc_len hdst_len]
  set rel : List Bool → List Bool → Prop :=
    fun a b ↦ a.length = w ∧ b.length = w ∧ ltlEdge R a b = true
  have hnot_local_src : ltlIsLocal R (List.replicate w false) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [ltlIsLocal, Bool.and_eq_true] at h
    have h1 : (List.replicate w false).getD 1 false = true := h.1.1.2
    rw [getD_eq_getElem _ _ (by simp; omega)] at h1; simp at h1
  have hnot_local_dst : ltlIsLocal R (List.replicate w true) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [ltlIsLocal, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h0 : (List.replicate w true).getD 0 false = false := h.1.1.1.2
    rw [getD_eq_getElem _ _ (by simp; omega)] at h0; simp at h0
  have hnot_src_of_local : ∀ u, ltlIsLocal R u = true → u.all (!·) = false := fun u hu ↦ by
    rw [Bool.eq_false_iff]; intro hall
    simp only [ltlIsLocal, Bool.and_eq_true, decide_eq_true_eq] at hu
    have h1 : u.getD 1 false = true := hu.1.1.2
    have hlen_u : u.length = m + 2 := hu.1.1.1.1.2
    rw [getD_eq_getElem _ _ (by omega)] at h1
    have := List.all_eq_true.mp hall (u[1]'(by omega)) (List.getElem_mem _)
    simp [h1] at this
  have hdst_of_all : ∀ x, x.length = w → x.all id = true → x = List.replicate w true := by
    intro x hx hall
    apply List.ext_getElem (by simp [hx])
    intro i h1 _
    simp only [List.getElem_replicate]
    exact List.all_eq_true.mp hall (x[i]'h1) (List.getElem_mem h1)
  constructor
  · intro hsteps
    have hrt : Relation.ReflTransGen rel (List.replicate w false) (List.replicate w true) :=
      Relation.RelatesWithinSteps.reflTransGen hsteps
    have hpath : ∃ states : List (List Bool), states ≠ [] ∧
        (∀ s ∈ states, ltlIsLocal R s = true) ∧
        ltlIsInit R (states.headD []) = true ∧
        ltlIsFinal R (states.getLastD []) = true ∧
        (∀ j (hj : j + 1 < states.length),
          ltlIsStep R (states[j]'(by omega)) (states[j + 1]'hj) = true) := by
      have hinv : ∀ y, Relation.ReflTransGen rel (List.replicate w false) y →
          y = List.replicate w false ∨
          (ltlIsLocal R y = true ∧ ∃ states : List (List Bool), states ≠ [] ∧
            states.getLastD [] = y ∧ (∀ s ∈ states, ltlIsLocal R s = true) ∧
            ltlIsInit R (states.headD []) = true ∧
            (∀ j (hj : j + 1 < states.length),
              ltlIsStep R (states[j]'(by omega)) (states[j + 1]'hj) = true)) ∨
          (y = List.replicate w true ∧ ∃ states : List (List Bool), states ≠ [] ∧
            (∀ s ∈ states, ltlIsLocal R s = true) ∧
            ltlIsInit R (states.headD []) = true ∧
            ltlIsFinal R (states.getLastD []) = true ∧
            (∀ j (hj : j + 1 < states.length),
              ltlIsStep R (states[j]'(by omega)) (states[j + 1]'hj) = true)) := by
        intro y hy
        induction hy with
        | refl => exact Or.inl rfl
        | @tail a b _ hstep ih =>
          rcases hstep with ⟨_, hb_len, hedge⟩
          rcases ih with rfl | ⟨ha_loc, states, hne, hlast, hall, hinit, hst⟩ | ⟨rfl, _⟩
          · simp only [ltlEdge, hnot_local_src, Bool.false_and, Bool.or_false,
              Bool.and_eq_true, decide_eq_true_eq] at hedge
            exact Or.inr (Or.inl ⟨hedge.1.2, [b], by simp, by simp, by simp [hedge.1.2],
              by simp [hedge.2], fun j hj ↦ by simp at hj⟩)
          · have hns := hnot_src_of_local a ha_loc
            simp only [ltlEdge, hns, Bool.and_false, Bool.false_and, Bool.false_or,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hedge
            rcases hedge with ⟨⟨_, hb_loc⟩, hstep_ab⟩ | ⟨⟨_, ha_fin⟩, ⟨_, hb_all⟩⟩
            · refine Or.inr (Or.inl ⟨hb_loc, states ++ [b], by simp, by simp, ?_, ?_, ?_⟩)
              · intro s hs
                rcases List.mem_append.mp hs with hs | hs
                · exact hall s hs
                · rw [List.mem_singleton.mp hs]; exact hb_loc
              · cases states with
                | nil => exact absurd rfl hne
                | cons s ss => simpa using hinit
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hj' : j + 1 < states.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left hj']
                  exact hst j hj'
                · have hjeq : j = states.length - 1 := by omega
                  have hpos : 0 < states.length := List.length_pos_of_ne_nil hne
                  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  have hlast_eq : states[j]'(by omega) = a := by
                    have hgd := list_getLastD_eq_getElem states [] hne
                    rw [hlast] at hgd; simpa [hjeq] using hgd.symm
                  have hidx0 : j + 1 - states.length = 0 := by omega
                  simp [hlast_eq, hidx0, hstep_ab]
            · exact Or.inr (Or.inr ⟨hdst_of_all b hb_len hb_all, states, hne, hall, hinit,
                hlast.symm ▸ ha_fin, hst⟩)
          · exfalso
            have hnot_src : (List.replicate w true).all (!·) = false := by
              rw [Bool.eq_false_iff]; intro h
              have := List.all_eq_true.mp h true (List.mem_replicate.mpr ⟨by omega, rfl⟩)
              simp at this
            simp [ltlEdge, hnot_src, hnot_local_dst] at hedge
      rcases hinv _ hrt with heq | ⟨hloc, _⟩ | ⟨_, hres⟩
      · exfalso
        have h0 := congrArg (fun l ↦ l.getD 0 false) heq
        rw [getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem _ _ (by simp; omega)] at h0
        simp at h0
      · exact absurd hloc (by simp [hnot_local_dst])
      · exact hres
    obtain ⟨states, hne, hall, hinit, hfin, hsteps_ok⟩ := hpath
    have hlen_pos : 0 < states.length := List.length_pos_of_ne_nil hne
    have halph_pos : 0 < R.alphSize := by
      have h0 := hall (states[0]'hlen_pos) (List.getElem_mem hlen_pos)
      simp only [ltlIsLocal, Bool.and_eq_true, decide_eq_true_eq] at h0
      exact h0.1.1.1.1.1
    have hex_letter : ∀ t : Fin states.length, ∃ a : Fin R.alphSize,
        ∀ i (hi : i < R.formula.nodeCount),
          (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi)).1 = .atom →
          (states[t.val]'t.isLt).getD (i + 2) false =
            decide (a.val =
              (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi)).2) := by
      intro t
      have hloc := hall (states[t.val]'t.isLt) (List.getElem_mem t.isLt)
      simp only [ltlIsLocal, Bool.and_eq_true, List.any_eq_true, List.mem_range,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at hloc
      obtain ⟨a, ha, hatoms⟩ := hloc.1.2
      refine ⟨⟨a, ha⟩, fun i hi hat ↦ ?_⟩
      have hmem : (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi), i) ∈
          R.formula.tokens.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [LTLFormula.length_tokens, hi], by simp⟩
      have hres := (hatoms _ hmem).resolve_left (not_not.mpr hat)
      have hmin : (a = min (R.alphSize + 1)
          (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi)).2) ↔
          (a = (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi)).2) := by omega
      rwa [decide_eq_decide.mpr hmin] at hres
    classical
    let wWord : List (Fin R.alphSize) := (List.finRange states.length).map fun t ↦
      Classical.choose (hex_letter t)
    have hwWord_len : wWord.length = states.length := by simp [wWord]
    have hmapWord_len : (wWord.map Fin.val).length = states.length := by simp [hwWord_len]
    have hletter_spec : ∀ (t : Fin states.length) (i : ℕ) (hi : i < R.formula.nodeCount),
        (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi)).1 = .atom →
        (states[t.val]'t.isLt).getD (i + 2) false =
          decide ((wWord.map Fin.val)[t.val]'(by simp [hwWord_len]) =
            (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi)).2) := by
      intro t i hi hat
      simpa [wWord] using Classical.choose_spec (hex_letter t) i hi hat
    have heval_match : ∀ (sz : ℕ) (i : ℕ) (hi : i < R.formula.nodeCount),
        (R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi)).nodeCount
          ≤ sz →
        ∀ t : Fin states.length,
          (R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi)).eval
            (wWord.map Fin.val) (t.cast hmapWord_len.symm) =
          (states[t.val]'t.isLt).getD (i + 2) false := by
      intro sz
      induction sz with
      | zero =>
        intro i hi hle
        exfalso
        have := (R.formula.subformulas[i]'(by
          rw [LTLFormula.length_subformulas]; exact hi)).nodeCount_pos
        omega
      | succ sz ih =>
        intro i hi hsz
        have hch := subformulas_tok_and_children R.formula i hi
        have hmem_zi : (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi), i) ∈
            R.formula.tokens.zipIdx := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp [LTLFormula.length_tokens, hi], by simp⟩
        have hlocAt : ∀ t : Fin states.length,
            let s := states[t.val]'t.isLt
            let bi := s.getD (i + 2) false
            let bl := s.getD (i + 3) false
            let br := s.getD (subEnd R.formula.tokens (i + 1) + 2) false
            (match (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi)).1 with
              | .top => bi
              | .bot => !bi
              | .atom => true
              | .neg => decide (bi = !bl)
              | .and => decide (bi = (bl && br))
              | .or => decide (bi = (bl || br))
              | .since => true
              | .untilOp => true) = true := fun t ↦ by
          have hloc := hall (states[t.val]'t.isLt) (List.getElem_mem t.isLt)
          simp only [ltlIsLocal, Bool.and_eq_true, List.all_eq_true] at hloc
          exact hloc.2 _ hmem_zi
        cases hψ : R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) with
        | top =>
          intro t; rw [hψ] at hch
          have hl := hlocAt t; simp only [hch] at hl; exact hl.symm
        | bot =>
          intro t; rw [hψ] at hch
          have hl := hlocAt t; simp only [hch, Bool.not_eq_true'] at hl; exact hl.symm
        | atom a =>
          intro t; rw [hψ] at hch
          have hl := hletter_spec t i hi (by rw [hch])
          simp only [hch] at hl
          exact hl.symm
        | neg α =>
          intro t; rw [hψ] at hch hsz
          obtain ⟨htok, h1, hα⟩ := hch
          have hαsz : α.nodeCount ≤ sz := by simp at hsz; omega
          have ih1 := ih (i + 1) h1 (hα.symm ▸ hαsz) t
          rw [hα] at ih1
          have hl := hlocAt t; simp only [htok, decide_eq_true_eq] at hl
          simp only [LTLFormula.eval_neg, ih1, hl]
        | and α β =>
          intro t; rw [hψ] at hch hsz
          obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
          have hαsz : α.nodeCount ≤ sz := by simp at hsz; omega
          have hβsz : β.nodeCount ≤ sz := by simp at hsz; omega
          have ih1 := ih (i + 1) h1 (hα.symm ▸ hαsz) t; rw [hα] at ih1
          have ih2 := ih (subEnd R.formula.tokens (i + 1)) hr (hβ.symm ▸ hβsz) t; rw [hβ] at ih2
          have hl := hlocAt t; simp only [htok, decide_eq_true_eq] at hl
          simp only [LTLFormula.eval_and, ih1, ih2, hl]
        | or α β =>
          intro t; rw [hψ] at hch hsz
          obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
          have hαsz : α.nodeCount ≤ sz := by simp at hsz; omega
          have hβsz : β.nodeCount ≤ sz := by simp at hsz; omega
          have ih1 := ih (i + 1) h1 (hα.symm ▸ hαsz) t; rw [hα] at ih1
          have ih2 := ih (subEnd R.formula.tokens (i + 1)) hr (hβ.symm ▸ hβsz) t; rw [hβ] at ih2
          have hl := hlocAt t; simp only [htok, decide_eq_true_eq] at hl
          simp only [LTLFormula.eval_or, ih1, ih2, hl]
        | since α β =>
          rw [hψ] at hch hsz
          obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
          have hαsz : α.nodeCount ≤ sz := by simp at hsz; omega
          have hβsz : β.nodeCount ≤ sz := by simp at hsz; omega
          have ih1 : ∀ t : Fin states.length,
              α.eval (wWord.map Fin.val) (t.cast hmapWord_len.symm) =
                (states[t.val]'t.isLt).getD (i + 3) false := fun t ↦ by
            have := ih (i + 1) h1 (hα.symm ▸ hαsz) t; rwa [hα] at this
          have ih2 : ∀ t : Fin states.length,
              β.eval (wWord.map Fin.val) (t.cast hmapWord_len.symm) =
                (states[t.val]'t.isLt).getD
                  (subEnd R.formula.tokens (i + 1) + 2) false := fun t ↦ by
            have := ih (subEnd R.formula.tokens (i + 1)) hr (hβ.symm ▸ hβsz) t; rwa [hβ] at this
          intro t
          obtain ⟨tv, htv⟩ := t
          induction tv with
          | zero =>
            have h0 : (states[0]'htv).getD (i + 2) false = false := by
              have hhd : states.headD [] = states[0]'htv := by
                cases states with | nil => exact absurd rfl hne | cons _ _ => rfl
              rw [hhd] at hinit
              simp only [ltlIsInit, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                Bool.not_eq_true', decide_eq_false_iff_not] at hinit
              exact (hinit.2 _ hmem_zi).resolve_left (not_not.mpr (by rw [htok]))
            rw [h0, Bool.eq_false_iff, ne_eq, LTLFormula.eval_since_eq_true]
            rintro ⟨j, hj, _⟩; simp at hj
          | succ k ihk =>
            have hk_lt : k < states.length := Nat.lt_of_succ_lt htv
            have hst_k := hsteps_ok k htv
            simp only [ltlIsStep, List.all_eq_true] at hst_k
            have hstep_i := hst_k _ hmem_zi
            simp only [htok, decide_eq_true_eq] at hstep_i
            rw [hstep_i, ← ih2 ⟨k, hk_lt⟩, ← ih1 ⟨k, hk_lt⟩, ← ihk hk_lt]
            apply Bool.eq_iff_iff.mpr
            simp only [LTLFormula.eval_since_eq_true, Bool.or_eq_true, Bool.and_eq_true]
            constructor
            · rintro ⟨j, hj, hβj, hmid⟩
              have hj' : j.val < k + 1 := hj
              by_cases hjk : j.val = k
              · left
                have hfin : j = (⟨k, hk_lt⟩ : Fin states.length).cast hmapWord_len.symm :=
                  Fin.ext hjk
                rwa [← hfin]
              · right
                have hjk' : j.val < k := by omega
                refine ⟨hmid ((⟨k, hk_lt⟩ : Fin states.length).cast hmapWord_len.symm)
                    hjk' (Nat.lt_succ_self k),
                  j, hjk', hβj, fun r hjr hrk ↦ hmid r hjr (hrk.trans (Nat.lt_succ_self k))⟩
            · rintro (hβk | ⟨hαk, j, hjk, hβj, hmid⟩)
              · exact ⟨(⟨k, hk_lt⟩ : Fin states.length).cast hmapWord_len.symm,
                  Nat.lt_succ_self k, hβk, fun r hr1 hr2 ↦ by simp at hr1 hr2; omega⟩
              · have hjk' : j.val < k := hjk
                refine ⟨j, hjk'.trans (Nat.lt_succ_self k), hβj, fun r hjr hrk ↦ ?_⟩
                have hrk' : r.val < k + 1 := hrk
                by_cases hr_eq : r.val = k
                · have hfin : r = (⟨k, hk_lt⟩ : Fin states.length).cast hmapWord_len.symm :=
                    Fin.ext hr_eq
                  rwa [hfin]
                · exact hmid r hjr (by dsimp only [Fin.lt_def, Fin.val_cast]; omega)
        | untilOp α β =>
          rw [hψ] at hch hsz
          obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
          have hαsz : α.nodeCount ≤ sz := by simp at hsz; omega
          have hβsz : β.nodeCount ≤ sz := by simp at hsz; omega
          have ih1 : ∀ t : Fin states.length,
              α.eval (wWord.map Fin.val) (t.cast hmapWord_len.symm) =
                (states[t.val]'t.isLt).getD (i + 3) false := fun t ↦ by
            have := ih (i + 1) h1 (hα.symm ▸ hαsz) t; rwa [hα] at this
          have ih2 : ∀ t : Fin states.length,
              β.eval (wWord.map Fin.val) (t.cast hmapWord_len.symm) =
                (states[t.val]'t.isLt).getD
                  (subEnd R.formula.tokens (i + 1) + 2) false := fun t ↦ by
            have := ih (subEnd R.formula.tokens (i + 1)) hr (hβ.symm ▸ hβsz) t; rwa [hβ] at this
          have hlast_get : states.getLastD [] =
              states[states.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) :=
            list_getLastD_eq_getElem states [] hne
          have hdown : ∀ (d : ℕ) (tv : ℕ) (htv : tv < states.length),
              states.length - 1 - tv = d →
              (α.untilOp β).eval (wWord.map Fin.val)
                ((⟨tv, htv⟩ : Fin states.length).cast hmapWord_len.symm) =
              (states[tv]'htv).getD (i + 2) false := by
            intro d
            induction d with
            | zero =>
              intro tv htv hd
              have hlast_idx : tv = states.length - 1 := by omega
              have hf0 : (states[tv]'htv).getD (i + 2) false = false := by
                have hf := hfin
                rw [hlast_get] at hf
                simp only [ltlIsFinal, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                  Bool.not_eq_true', decide_eq_false_iff_not] at hf
                have hres := (hf.2 _ hmem_zi).resolve_left (not_not.mpr (by rw [htok]))
                simpa [hlast_idx] using hres
              rw [hf0, Bool.eq_false_iff, ne_eq, LTLFormula.eval_untilOp_eq_true]
              rintro ⟨j, hj, _⟩; have hjLt := j.isLt; simp [hmapWord_len] at hjLt hj; omega
            | succ d ihd =>
              intro tv htv hd
              have htv1 : tv + 1 < states.length := by omega
              have hst_t := hsteps_ok tv htv1
              simp only [ltlIsStep, List.all_eq_true] at hst_t
              have hstep_i := hst_t _ hmem_zi
              simp only [htok, decide_eq_true_eq] at hstep_i
              rw [hstep_i, ← ih2 ⟨tv + 1, htv1⟩, ← ih1 ⟨tv + 1, htv1⟩,
                ← ihd (tv + 1) htv1 (by omega)]
              apply Bool.eq_iff_iff.mpr
              simp only [LTLFormula.eval_untilOp_eq_true, Bool.or_eq_true, Bool.and_eq_true]
              constructor
              · rintro ⟨j, hj, hβj, hmid⟩
                have hj' : tv < j.val := hj
                by_cases hjt : j.val = tv + 1
                · left
                  have hfinJ : j = (⟨tv + 1, htv1⟩ : Fin states.length).cast hmapWord_len.symm :=
                    Fin.ext hjt
                  rwa [← hfinJ]
                · right
                  have hjt' : tv + 1 < j.val := by omega
                  refine ⟨hmid ((⟨tv + 1, htv1⟩ : Fin states.length).cast hmapWord_len.symm)
                      (Nat.lt_succ_self tv) hjt',
                    j, hjt', hβj, fun r htr hrj ↦ hmid r ((Nat.lt_succ_self tv).trans htr) hrj⟩
              · rintro (hβ1 | ⟨hα1, j, htj, hβj, hmid⟩)
                · exact ⟨(⟨tv + 1, htv1⟩ : Fin states.length).cast hmapWord_len.symm,
                    Nat.lt_succ_self tv, hβ1, fun r hr1 hr2 ↦ by simp at hr1 hr2; omega⟩
                · have htj' : tv + 1 < j.val := htj
                  refine ⟨j, (Nat.lt_succ_self tv).trans htj', hβj, fun r htr hrj ↦ ?_⟩
                  have htr' : tv < r.val := htr
                  by_cases hr_eq : r.val = tv + 1
                  · have hfinR : r = (⟨tv + 1, htv1⟩ : Fin states.length).cast hmapWord_len.symm :=
                      Fin.ext hr_eq
                    rwa [hfinR]
                  · exact hmid r (by dsimp only [Fin.lt_def, Fin.val_cast]; omega) hrj
          intro t
          exact hdown (states.length - 1 - t.val) t.val t.isLt rfl
    refine ⟨halph_pos, wWord, hwWord_len.symm ▸ hlen_pos, ?_⟩
    have h0 := heval_match R.formula.nodeCount 0 R.formula.nodeCount_pos
      (by rw [R.formula.head_subformulas])
    simp only [R.formula.head_subformulas] at h0
    have hlast_get : states.getLastD [] =
        states[states.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) :=
      list_getLastD_eq_getElem states [] hne
    cases hOp : R.outputPos with
    | first =>
      have hhd : states.headD [] = states[0]'hlen_pos := by
        cases states with | nil => exact absurd rfl hne | cons _ _ => rfl
      rw [hhd] at hinit
      simp only [ltlIsInit, hOp, Bool.and_eq_true] at hinit
      have hEval0 := h0 ⟨0, hlen_pos⟩
      have hEqIdx : (⟨0, hwWord_len.symm ▸ hlen_pos⟩ : Fin wWord.length).cast
          (List.length_map _).symm = (⟨0, hlen_pos⟩ : Fin states.length).cast hmapWord_len.symm :=
        Fin.ext rfl
      simp only [OutputPos.index_first]
      rw [hEqIdx, hEval0]; exact hinit.1
    | last =>
      have hlast_idx : states.length - 1 < states.length := Nat.sub_lt hlen_pos Nat.one_pos
      rw [hlast_get] at hfin
      simp only [ltlIsFinal, hOp, Bool.and_eq_true] at hfin
      have hEvalL := h0 ⟨states.length - 1, hlast_idx⟩
      have hEqIdx : (⟨wWord.length - 1, Nat.sub_lt (hwWord_len.symm ▸ hlen_pos) Nat.one_pos⟩ :
          Fin wWord.length).cast (List.length_map _).symm =
          (⟨states.length - 1, hlast_idx⟩ : Fin states.length).cast hmapWord_len.symm :=
        Fin.ext (by simp [hwWord_len])
      simp only [OutputPos.index_last]
      rw [hEqIdx, hEvalL]; exact hfin.1
  · -- Completeness: a shortest accepting word `wWord` of length `≤ 2 ^ m` gives a path of
    -- length `wWord.length + 1 ≤ 2 ^ w` from `src` to `dst`.
    rintro ⟨halph_pos, hne_lang⟩
    obtain ⟨wWord, ⟨hw_pos, hw_eval⟩, hw_le⟩ := ltl_shortest_word_le_two_pow R hne_lang
    let st (t : Fin wWord.length) : List Bool :=
      false :: true :: (R.formula.subformulas.map fun ψ ↦
        ψ.eval (wWord.map Fin.val) (t.cast (List.length_map _).symm))
    have hst_len : ∀ t, (st t).length = w := fun t ↦ by
      simp [st, w, LTLFormula.length_subformulas, LTLFormula.length_tokens]
    have hst_get : ∀ (t : Fin wWord.length) (i : ℕ) (hi : i < R.formula.nodeCount),
        (st t).getD (i + 2) false =
          (R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi)).eval
            (wWord.map Fin.val) (t.cast (List.length_map _).symm) := fun t i hi ↦ by
      rw [getD_eq_getElem _ _ (by rw [hst_len]; omega)]
      simp [st]
    have hst_local : ∀ t, ltlIsLocal R (st t) = true := fun t ↦ by
      simp only [ltlIsLocal, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.mem_range, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        decide_eq_false_iff_not]
      refine ⟨⟨⟨⟨⟨halph_pos, hst_len t⟩, by simp [st]⟩, by simp [st]⟩, ?_⟩, ?_⟩
      · refine ⟨(wWord[t.val]'t.isLt).val, (wWord[t.val]'t.isLt).isLt, fun q hq ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hi' : i < R.formula.nodeCount := by
          simp only [List.length_zipIdx, LTLFormula.length_tokens] at hi; exact hi
        simp only [List.getElem_zipIdx, zero_add]
        by_cases hat : (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi')).1 = .atom
        · right
          rw [hst_get t i hi']
          have hch := subformulas_tok_and_children R.formula i hi'
          cases hψ : R.formula.subformulas[i]'(by
              rw [LTLFormula.length_subformulas]; exact hi') with
          | atom a =>
            rw [hψ] at hch
            have ha_min : ((wWord[t.val]'t.isLt).val = min (R.alphSize + 1) a) ↔
                ((wWord[t.val]'t.isLt).val = a) := by
              have := (wWord[t.val]'t.isLt).isLt; omega
            simp [hch, LTLFormula.eval_atom, decide_eq_decide.mpr ha_min]
          | top | bot | neg _ | and _ _ | or _ _ | since _ _ | untilOp _ _ =>
            rw [hψ] at hch
            simp [hch] at hat
        · exact Or.inl hat
      · intro q hq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hi' : i < R.formula.nodeCount := by
          simp only [List.length_zipIdx, LTLFormula.length_tokens] at hi; exact hi
        simp only [List.getElem_zipIdx, zero_add]
        have hch := subformulas_tok_and_children R.formula i hi'
        cases hψ : R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi') with
        | top =>
          rw [hψ] at hch
          simp only [hch, hst_get t i hi', hψ, LTLFormula.eval_top]
        | bot =>
          rw [hψ] at hch
          simp only [hch, hst_get t i hi', hψ, LTLFormula.eval_bot, Bool.not_false]
        | atom a => rw [hψ] at hch; simp [hch]
        | neg α =>
          rw [hψ] at hch; obtain ⟨htok, h1, hα⟩ := hch
          simp only [htok, decide_eq_true_eq, hst_get t i hi', hst_get t (i + 1) h1, hψ, hα,
            LTLFormula.eval_neg]
        | and α β =>
          rw [hψ] at hch; obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
          simp only [htok, decide_eq_true_eq, hst_get t i hi', hst_get t (i + 1) h1,
            hst_get t (subEnd R.formula.tokens (i + 1)) hr, hψ, hα, hβ, LTLFormula.eval_and]
        | or α β =>
          rw [hψ] at hch; obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
          simp only [htok, decide_eq_true_eq, hst_get t i hi', hst_get t (i + 1) h1,
            hst_get t (subEnd R.formula.tokens (i + 1)) hr, hψ, hα, hβ, LTLFormula.eval_or]
        | since α β => rw [hψ] at hch; simp [hch.1]
        | untilOp α β => rw [hψ] at hch; simp [hch.1]
    have hst_init : ltlIsInit R (st ⟨0, hw_pos⟩) = true := by
      simp only [ltlIsInit, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨?_, fun q hq ↦ ?_⟩
      · cases hOp : R.outputPos with
        | last => rfl
        | first =>
          rw [hst_get ⟨0, hw_pos⟩ 0 R.formula.nodeCount_pos, R.formula.head_subformulas]
          simpa [hOp] using hw_eval
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hi' : i < R.formula.nodeCount := by
          simp only [List.length_zipIdx, LTLFormula.length_tokens] at hi; exact hi
        simp only [List.getElem_zipIdx, zero_add]
        by_cases hs : (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi')).1 = .since
        · right
          rw [hst_get ⟨0, hw_pos⟩ i hi']
          have hch := subformulas_tok_and_children R.formula i hi'
          cases hψ : R.formula.subformulas[i]'(by
              rw [LTLFormula.length_subformulas]; exact hi') with
          | since α β =>
            rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_since_eq_true]
            rintro ⟨j, hj, _⟩; simp at hj
          | top | bot | atom _ | neg _ | and _ _ | or _ _ | untilOp _ _ =>
            rw [hψ] at hch
            simp [hch] at hs
        · exact Or.inl hs
    have hst_final :
        ltlIsFinal R (st ⟨wWord.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩) = true := by
      simp only [ltlIsFinal, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨?_, fun q hq ↦ ?_⟩
      · cases hOp : R.outputPos with
        | first => rfl
        | last =>
          rw [hst_get ⟨wWord.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩ 0 R.formula.nodeCount_pos,
            R.formula.head_subformulas]
          simpa [hOp] using hw_eval
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hi' : i < R.formula.nodeCount := by
          simp only [List.length_zipIdx, LTLFormula.length_tokens] at hi; exact hi
        simp only [List.getElem_zipIdx, zero_add]
        by_cases hu :
            (R.formula.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi')).1 = .untilOp
        · right
          rw [hst_get ⟨wWord.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩ i hi']
          have hch := subformulas_tok_and_children R.formula i hi'
          cases hψ : R.formula.subformulas[i]'(by
              rw [LTLFormula.length_subformulas]; exact hi') with
          | untilOp α β =>
            rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_untilOp_eq_true]
            rintro ⟨j, hj, _⟩; have hjLt := j.isLt; simp at hjLt hj; omega
          | top | bot | atom _ | neg _ | and _ _ | or _ _ | since _ _ =>
            rw [hψ] at hch
            simp [hch] at hu
        · exact Or.inl hu
    have hst_step : ∀ (k : ℕ) (hk : k + 1 < wWord.length),
        ltlIsStep R (st ⟨k, Nat.lt_of_succ_lt hk⟩) (st ⟨k + 1, hk⟩) = true := by
      intro k hk
      simp only [ltlIsStep, List.all_eq_true]
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have hi' : i < R.formula.nodeCount := by
        simp only [List.length_zipIdx, LTLFormula.length_tokens] at hi; exact hi
      simp only [List.getElem_zipIdx, zero_add]
      have hch := subformulas_tok_and_children R.formula i hi'
      cases hψ : R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi') with
      | top | bot | atom _ => rw [hψ] at hch; simp [hch]
      | neg _ | and _ _ | or _ _ => rw [hψ] at hch; simp [hch.1]
      | since α β =>
        rw [hψ] at hch; obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
        simp only [htok, decide_eq_true_eq,
          hst_get ⟨k + 1, hk⟩ i hi', hst_get ⟨k, Nat.lt_of_succ_lt hk⟩ i hi',
          hst_get ⟨k, Nat.lt_of_succ_lt hk⟩ (i + 1) h1,
          hst_get ⟨k, Nat.lt_of_succ_lt hk⟩ (subEnd R.formula.tokens (i + 1)) hr, hψ, hα, hβ]
        apply Bool.eq_iff_iff.mpr
        simp only [LTLFormula.eval_since_eq_true, Bool.or_eq_true, Bool.and_eq_true]
        constructor
        · rintro ⟨j, hj, hβj, hmid⟩
          have hj' : j.val < k + 1 := hj
          by_cases hjk : j.val = k
          · left
            have hfinJ : j = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin wWord.length).cast
                (List.length_map _).symm := Fin.ext hjk
            rwa [← hfinJ]
          · right
            have hjk' : j.val < k := by omega
            refine ⟨hmid ((⟨k, Nat.lt_of_succ_lt hk⟩ : Fin wWord.length).cast
                (List.length_map _).symm) hjk' (Nat.lt_succ_self k),
              j, hjk', hβj, fun r hjr hrk ↦ hmid r hjr (hrk.trans (Nat.lt_succ_self k))⟩
        · rintro (hβk | ⟨hαk, j, hjk, hβj, hmid⟩)
          · exact ⟨(⟨k, Nat.lt_of_succ_lt hk⟩ : Fin wWord.length).cast (List.length_map _).symm,
              Nat.lt_succ_self k, hβk, fun r hr1 hr2 ↦ by simp at hr1 hr2; omega⟩
          · have hjk' : j.val < k := hjk
            refine ⟨j, hjk'.trans (Nat.lt_succ_self k), hβj, fun r hjr hrk ↦ ?_⟩
            have hrk' : r.val < k + 1 := hrk
            by_cases hr_eq : r.val = k
            · have hfinR : r = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin wWord.length).cast
                  (List.length_map _).symm := Fin.ext hr_eq
              rwa [hfinR]
            · exact hmid r hjr (by dsimp only [Fin.lt_def, Fin.val_cast]; omega)
      | untilOp α β =>
        rw [hψ] at hch; obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
        simp only [htok, decide_eq_true_eq,
          hst_get ⟨k, Nat.lt_of_succ_lt hk⟩ i hi', hst_get ⟨k + 1, hk⟩ i hi',
          hst_get ⟨k + 1, hk⟩ (i + 1) h1,
          hst_get ⟨k + 1, hk⟩ (subEnd R.formula.tokens (i + 1)) hr, hψ, hα, hβ]
        apply Bool.eq_iff_iff.mpr
        simp only [LTLFormula.eval_untilOp_eq_true, Bool.or_eq_true, Bool.and_eq_true]
        constructor
        · rintro ⟨j, hj, hβj, hmid⟩
          have hj' : k < j.val := hj
          by_cases hjk : j.val = k + 1
          · left
            have hfinJ : j = (⟨k + 1, hk⟩ : Fin wWord.length).cast (List.length_map _).symm :=
              Fin.ext hjk
            rwa [← hfinJ]
          · right
            have hjk' : k + 1 < j.val := by omega
            refine ⟨hmid ((⟨k + 1, hk⟩ : Fin wWord.length).cast (List.length_map _).symm)
                (Nat.lt_succ_self k) hjk',
              j, hjk', hβj, fun r hkr hrj ↦ hmid r ((Nat.lt_succ_self k).trans hkr) hrj⟩
        · rintro (hβ1 | ⟨hα1, j, hkj, hβj, hmid⟩)
          · exact ⟨(⟨k + 1, hk⟩ : Fin wWord.length).cast (List.length_map _).symm,
              Nat.lt_succ_self k, hβ1, fun r hr1 hr2 ↦ by simp at hr1 hr2; omega⟩
          · have hkj' : k + 1 < j.val := hkj
            refine ⟨j, (Nat.lt_succ_self k).trans hkj', hβj, fun r hkr hrj ↦ ?_⟩
            have hkr' : k < r.val := hkr
            by_cases hr_eq : r.val = k + 1
            · have hfinR : r = (⟨k + 1, hk⟩ : Fin wWord.length).cast (List.length_map _).symm :=
                Fin.ext hr_eq
              rwa [hfinR]
            · exact hmid r (by dsimp only [Fin.lt_def, Fin.val_cast]; omega) hrj
    have hreach : ∀ (k : ℕ) (hk : k < wWord.length),
        Relation.RelatesWithinSteps rel (List.replicate w false) (st ⟨k, hk⟩) (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine Relation.RelatesWithinSteps.one_iff.mpr (Relation.ReflGen.single ?_)
        refine ⟨hsrc_len, hst_len _, ?_⟩
        simp [ltlEdge, w, hst_local, hst_init]
      | succ k ih =>
        intro hk
        refine Relation.RelatesWithinSteps.succ_iff.mpr
          ⟨st ⟨k, Nat.lt_of_succ_lt hk⟩, ih (Nat.lt_of_succ_lt hk), Relation.ReflGen.single ?_⟩
        refine ⟨hst_len _, hst_len _, ?_⟩
        simp [ltlEdge, hst_local, hst_step k hk]
    have hfull : Relation.RelatesWithinSteps rel
        (List.replicate w false) (List.replicate w true) (wWord.length + 1) := by
      have h1 := hreach (wWord.length - 1) (Nat.sub_lt hw_pos Nat.one_pos)
      rw [Nat.sub_add_cancel hw_pos] at h1
      refine Relation.RelatesWithinSteps.succ_iff.mpr
        ⟨st ⟨wWord.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩, h1, Relation.ReflGen.single ?_⟩
      refine ⟨hst_len _, hdst_len, ?_⟩
      simp [ltlEdge, w, hst_local, hst_final]
    have hsteps_le : wWord.length + 1 ≤ 2 ^ w := by
      have h2m : 2 ^ R.formula.nodeCount + 1 ≤ 2 ^ (m + 2) := by
        rw [← hm_eq, Nat.pow_add]
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      exact (Nat.succ_le_succ hw_le).trans h2m
    exact relatesWithinSteps_mono hfull hsteps_le

/-! ### Polynomial-Time Edge Test and `PSPACE` Membership -/

/-- Projection of `LTLRecognizer` to its tuple `(alphSize, (outputPos, formula))` in polytime. -/
theorem polyTime_ltl_unpack :
    ComputableInPolyTime (fun R : LTLRecognizer ↦ (R.alphSize, (R.outputPos, R.formula)))
      encLTL (encPair encUnary (encPair encOutputPos encLTLFormula)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encLTL_apply]

/-- Projection of `LTLRecognizer` to its Polish token list in polytime. -/
theorem polyTime_ltl_tokens :
    ComputableInPolyTime (fun R : LTLRecognizer ↦ R.formula.tokens)
      encLTL (encList encLTLToken) :=
  polyTime_ltl_unpack.snd'.snd'.of_enc_eq fun _ ↦ rfl

/-- `subEnd` is computable in polynomial time. -/
theorem polyTime_subEnd :
    ComputableInPolyTime (fun p : List (LTLFormula.Kind × ℕ) × ℕ ↦ subEnd p.1 p.2)
      (encPair (encList encLTLToken) encUnary) encUnary := by
  have hid := ComputableInPolyTime.id' (encIn := encPair (encList encLTLToken) encUnary)
  have hzi := pt_comp (ComputableInPolyTime.zipIdx encLTLToken) hid.fst' fun _ ↦ rfl
  have hinit := hid.snd'.prod (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × ℕ)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        if q.2.2 < q.1.1 then q.1.2 else subEndStep q.1.2 q.2.1)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encLTLToken encUnary))
      (encPair encUnary encUnary) := by
    have hq := ComputableInPolyTime.id'
      (encIn := encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encLTLToken encUnary))
    have hi := hq.fst'.fst'
    have hst := hq.fst'.snd'
    have hpos := hst.fst'
    have hneed := hst.snd'
    have hkind : ComputableInPolyTime
        (fun q : (ℕ × (ℕ × ℕ)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦ q.2.1.1.toNat)
        (encPair (encPair encUnary (encPair encUnary encUnary))
          (encPair encLTLToken encUnary)) encUnary :=
      hq.snd'.fst'.fst'.of_enc_eq fun _ ↦ rfl
    have hpos1 := pt_comp ComputableInPolyTime.unary_add
      (hpos.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
    have hneed_sub := pt_comp ComputableInPolyTime.unary_sub
      (hneed.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
    have hneed_add := pt_comp ComputableInPolyTime.unary_add
      (hneed.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
    have hnextNeed :=
      ComputableInPolyTime.ite' (pt_lt hkind (ComputableInPolyTime.const 3)) hneed_sub
      (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 5)) hneed hneed_add)
    have hdo := ComputableInPolyTime.ite' (pt_eq hneed (ComputableInPolyTime.const 0))
      hst (hpos1.prod hnextNeed)
    exact (ComputableInPolyTime.ite' (pt_lt hq.snd'.snd' hi) hst hdo).of_enc_eq fun q ↦ by
      congr 1
      by_cases hlt : q.2.2 < q.1.1
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : q.1.2.2 = 0
        · have hq' : q.1.2 = (q.1.2.1, 0) := Prod.ext rfl h0
          simp only [h0, decide_true, ↓reduceIte]
          rw [hq', subEndStep_zero]
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, subEndStep_of_ne_zero h0]
          cases q.2.1.1 <;> simp
  have hfold : ComputableInPolyTime
      (fun p : List (LTLFormula.Kind × ℕ) × ℕ ↦
        p.1.zipIdx.foldl (fun (st : ℕ × ℕ) (q : (LTLFormula.Kind × ℕ) × ℕ) ↦
          if q.2 < p.2 then st else subEndStep st q.1) (p.2, 1))
      (encPair (encList encLTLToken) encUnary) (encPair encUnary encUnary) := by
    refine ComputableInPolyTime.foldlWith
      (par := fun p : List (LTLFormula.Kind × ℕ) × ℕ ↦ p.2)
      (list := fun p : List (LTLFormula.Kind × ℕ) × ℕ ↦ p.1.zipIdx)
      (init := fun p : List (LTLFormula.Kind × ℕ) × ℕ ↦ (p.2, 1))
      (step := fun (i : ℕ) (st : ℕ × ℕ) (q : (LTLFormula.Kind × ℕ) × ℕ) ↦
        if q.2 < i then st else subEndStep st q.1)
      hid.snd' hzi hinit hstep
      (B := fun p : List (LTLFormula.Kind × ℕ) × ℕ ↦ 3 * (p.1.length + p.2 + 2))
      (PolyBounded.of_forall_le 6 1 fun p ↦ by
        have hlen : p.1.length ≤ (encList encLTLToken p.1).length :=
          length_le_length_encList _ _
        simp only [pow_one, length_encPair, encUnary_apply, List.length_replicate]
        omega)
      fun p k _ ↦ ?_
    have hbound : ∀ (l : List ((LTLFormula.Kind × ℕ) × ℕ)) (st : ℕ × ℕ),
        (l.foldl (fun s q ↦ if q.2 < p.2 then s else subEndStep s q.1) st).1 ≤ st.1 + l.length ∧
        (l.foldl (fun s q ↦ if q.2 < p.2 then s else subEndStep s q.1) st).2 ≤ st.2 + l.length := by
      intro l
      induction l with
      | nil => intro st; simp
      | cons x xs ih =>
        intro st
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (if x.2 < p.2 then st else subEndStep st x.1)
        have hstep_le : (if x.2 < p.2 then st else subEndStep st x.1).1 ≤ st.1 + 1 ∧
            (if x.2 < p.2 then st else subEndStep st x.1).2 ≤ st.2 + 1 := by
          split_ifs
          · omega
          · exact ⟨subEndStep_fst_le st x.1, subEndStep_snd_le st x.1⟩
        omega
    have hb := hbound (p.1.zipIdx.take k) (p.2, 1)
    have htl : (p.1.zipIdx.take k).length ≤ p.1.length := by simp
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  exact hfold.fst'.of_enc_eq fun _ ↦ rfl

private theorem polyTime_ltlTok_kind :
    ComputableInPolyTime
      (fun x : (LTLRecognizer × List Bool) × ((LTLFormula.Kind × ℕ) × ℕ) ↦ x.2.1.1.toNat)
      (encPair (encPair encLTL encBits) (encPair encLTLToken encUnary)) encUnary := by
  have hx := ComputableInPolyTime.id'
    (encIn := encPair (encPair encLTL encBits) (encPair encLTLToken encUnary))
  exact hx.snd'.fst'.fst'.of_enc_eq fun _ ↦ rfl

private theorem polyTime_ltlTok_bit (off : ℕ) :
    ComputableInPolyTime
      (fun x : (LTLRecognizer × List Bool) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        x.1.2.getD (x.2.2 + off) false)
      (encPair (encPair encLTL encBits) (encPair encLTLToken encUnary)) encBool := by
  have hx := ComputableInPolyTime.id'
    (encIn := encPair (encPair encLTL encBits) (encPair encLTLToken encUnary))
  have hioff := pt_comp ComputableInPolyTime.unary_add
    (hx.snd'.snd'.prod (ComputableInPolyTime.const off)) fun _ ↦ rfl
  exact ComputableInPolyTime.bitsGetDWithInput hx.fst'.snd' hioff false

private theorem polyTime_ltlTok_forbidKind (k : ℕ) :
    ComputableInPolyTime
      (fun p : LTLRecognizer × List Bool ↦
        p.1.formula.tokens.zipIdx.all fun q ↦
          !decide (q.1.1.toNat = k) || !p.2.getD (q.2 + 2) false)
      (encPair encLTL encBits) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encLTL encBits)
  have hzi := pt_comp (ComputableInPolyTime.zipIdx encLTLToken)
    (pt_comp polyTime_ltl_tokens hid.fst' fun _ ↦ rfl) fun _ ↦ rfl
  have htest := pt_comp
    (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      fun b : Bool × Bool ↦ !b.1 || !b.2)
    ((pt_eq polyTime_ltlTok_kind (ComputableInPolyTime.const k)).prod (polyTime_ltlTok_bit 2))
    fun _ ↦ rfl
  exact ComputableInPolyTime.allWithInput
    (test := fun (p : LTLRecognizer × List Bool) (q : (LTLFormula.Kind × ℕ) × ℕ) ↦
      !decide (q.1.1.toNat = k) || !p.2.getD (q.2 + 2) false)
    hzi htest

private theorem polyTime_ltlIsLocal :
    ComputableInPolyTime (fun q : LTLRecognizer × List Bool ↦ ltlIsLocal q.1 q.2)
      (encPair encLTL encBits) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encLTL encBits)
  have hR := hid.fst'
  have hu := hid.snd'
  have halph := pt_comp polyTime_ltl_unpack.fst' hR fun _ ↦ rfl
  have htoks := pt_comp polyTime_ltl_tokens hR fun _ ↦ rfl
  have hm := pt_comp (ComputableInPolyTime.length_list encLTLToken) htoks fun _ ↦ rfl
  have hw := pt_comp ComputableInPolyTime.unary_add (hm.prod (ComputableInPolyTime.const 2))
    fun _ ↦ rfl
  have h1 := pt_lt (ComputableInPolyTime.const 0) halph
  have h2 := pt_eq (ComputableInPolyTime.length_bits_comp hu) hw
  have h3 := pt_comp ComputableInPolyTime.bool_not
    (ComputableInPolyTime.bitsGetDWithInput hu (ComputableInPolyTime.const 0) false) fun _ ↦ rfl
  have h4 := ComputableInPolyTime.bitsGetDWithInput hu (ComputableInPolyTime.const 1) false
  have hrng := pt_comp ComputableInPolyTime.range halph fun _ ↦ rfl
  have hatomCheck : ComputableInPolyTime
      (fun p : (LTLRecognizer × List Bool) × ℕ ↦
        p.1.1.formula.tokens.zipIdx.all fun q ↦
          !decide (q.1.1 = .atom) ||
            decide (p.1.2.getD (q.2 + 2) false = decide (p.2 = min (p.1.1.alphSize + 1) q.1.2)))
      (encPair (encPair encLTL encBits) encUnary) encBool := by
    have hp := ComputableInPolyTime.id' (encIn := encPair (encPair encLTL encBits) encUnary)
    have hzi := pt_comp (ComputableInPolyTime.zipIdx encLTLToken)
      (pt_comp polyTime_ltl_tokens hp.fst'.fst' fun _ ↦ rfl) fun _ ↦ rfl
    have hq := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair encLTL encBits) encUnary)
        (encPair encLTLToken encUnary))
    have hkind : ComputableInPolyTime
        (fun x : ((LTLRecognizer × List Bool) × ℕ) × ((LTLFormula.Kind × ℕ) × ℕ) ↦ x.2.1.1.toNat)
        (encPair (encPair (encPair encLTL encBits) encUnary)
          (encPair encLTLToken encUnary)) encUnary :=
      hq.snd'.fst'.fst'.of_enc_eq fun _ ↦ rfl
    have hisAt := pt_eq hkind (ComputableInPolyTime.const 2)
    have hidx2 := pt_comp ComputableInPolyTime.unary_add
      (hq.snd'.snd'.prod (ComputableInPolyTime.const 2)) fun _ ↦ rfl
    have hbit := ComputableInPolyTime.bitsGetDWithInput hq.fst'.fst'.snd' hidx2 false
    have halph1 := pt_comp ComputableInPolyTime.unary_add
      ((pt_comp polyTime_ltl_unpack.fst' hq.fst'.fst'.fst' fun _ ↦ rfl).prod
        (ComputableInPolyTime.const 1)) fun _ ↦ rfl
    have hmin := ComputableInPolyTime.binary_min_unary' halph1 hq.snd'.fst'.snd'
    have haeq := pt_eq hq.fst'.snd' hmin
    have htest := pt_comp
      (ComputableInPolyTime.of_finite
        (encIn := encPair encBool (encPair encBool encBool)) (encOut := encBool)
        fun x : Bool × Bool × Bool ↦ !x.1 || decide (x.2.1 = x.2.2))
      (hisAt.prod (hbit.prod haeq)) fun _ ↦ rfl
    exact (ComputableInPolyTime.allWithInput
      (test := fun (p : (LTLRecognizer × List Bool) × ℕ) (q : (LTLFormula.Kind × ℕ) × ℕ) ↦
        !decide (q.1.1.toNat = 2) ||
          decide (p.1.2.getD (q.2 + 2) false = decide (p.2 = min (p.1.1.alphSize + 1) q.1.2)))
      hzi htest).of_enc_eq fun p ↦ by
        congr 1; congr 1; funext q
        have : (q.1.1.toNat = 2) ↔ (q.1.1 = .atom) := by cases q.1.1 <;> decide
        rw [decide_eq_decide.mpr this]
  have h5 := ComputableInPolyTime.anyWithInput
    (test := fun (p : LTLRecognizer × List Bool) (a : ℕ) ↦
      p.1.formula.tokens.zipIdx.all fun q ↦
        !decide (q.1.1 = .atom) ||
          decide (p.2.getD (q.2 + 2) false = decide (a = min (p.1.alphSize + 1) q.1.2)))
    hrng hatomCheck
  have hzi := pt_comp (ComputableInPolyTime.zipIdx encLTLToken) htoks fun _ ↦ rfl
  have hpropTest : ComputableInPolyTime
      (fun x : (LTLRecognizer × List Bool) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        let bi := x.1.2.getD (x.2.2 + 2) false
        let bl := x.1.2.getD (x.2.2 + 3) false
        let br := x.1.2.getD (subEnd x.1.1.formula.tokens (x.2.2 + 1) + 2) false
        match x.2.1.1 with
        | .top => bi | .bot => !bi | .atom => true | .neg => decide (bi = !bl)
        | .and => decide (bi = (bl && br)) | .or => decide (bi = (bl || br))
        | .since => true | .untilOp => true)
      (encPair (encPair encLTL encBits) (encPair encLTLToken encUnary)) encBool := by
    have hx := ComputableInPolyTime.id'
      (encIn := encPair (encPair encLTL encBits) (encPair encLTLToken encUnary))
    have hkind := polyTime_ltlTok_kind
    have hi1 := pt_comp ComputableInPolyTime.unary_add
      (hx.snd'.snd'.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
    have htoksX := pt_comp polyTime_ltl_tokens hx.fst'.fst' fun _ ↦ rfl
    have hr2 := pt_comp ComputableInPolyTime.unary_add
      ((pt_comp polyTime_subEnd (htoksX.prod hi1) fun _ ↦ rfl).prod
        (ComputableInPolyTime.const 2)) fun _ ↦ rfl
    have hbi := polyTime_ltlTok_bit 2
    have hbl := polyTime_ltlTok_bit 3
    have hbr := ComputableInPolyTime.bitsGetDWithInput hx.fst'.snd' hr2 false
    have htri := hbi.prod (hbl.prod hbr)
    have hbot := pt_comp
      (ComputableInPolyTime.of_finite (encIn := encPair encBool (encPair encBool encBool))
        (encOut := encBool) fun b : Bool × Bool × Bool ↦ !b.1) htri fun _ ↦ rfl
    have hneg := pt_comp
      (ComputableInPolyTime.of_finite (encIn := encPair encBool (encPair encBool encBool))
        (encOut := encBool) fun b : Bool × Bool × Bool ↦ decide (b.1 = !b.2.1)) htri fun _ ↦ rfl
    have hand := pt_comp
      (ComputableInPolyTime.of_finite (encIn := encPair encBool (encPair encBool encBool))
        (encOut := encBool) fun b : Bool × Bool × Bool ↦ decide (b.1 = (b.2.1 && b.2.2)))
      htri fun _ ↦ rfl
    have hor := pt_comp
      (ComputableInPolyTime.of_finite (encIn := encPair encBool (encPair encBool encBool))
        (encOut := encBool) fun b : Bool × Bool × Bool ↦ decide (b.1 = (b.2.1 || b.2.2)))
      htri fun _ ↦ rfl
    have hcomb :=
      ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 0)) hbi
      (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 1)) hbot
      (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 3)) hand
      (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 4)) hor
      (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 5)) hneg
        (ComputableInPolyTime.const true)))))
    exact hcomb.of_enc_eq fun x ↦ by
      congr 1; cases x.2.1.1 <;> simp
  have h6 := ComputableInPolyTime.allWithInput
    (test := fun (p : LTLRecognizer × List Bool) (q : (LTLFormula.Kind × ℕ) × ℕ) ↦
      let bi := p.2.getD (q.2 + 2) false
      let bl := p.2.getD (q.2 + 3) false
      let br := p.2.getD (subEnd p.1.formula.tokens (q.2 + 1) + 2) false
      match q.1.1 with
      | .top => bi | .bot => !bi | .atom => true | .neg => decide (bi = !bl)
      | .and => decide (bi = (bl && br)) | .or => decide (bi = (bl || br))
      | .since => true | .untilOp => true)
    hzi hpropTest
  exact (pt_and (pt_and (pt_and (pt_and (pt_and h1 h2) h3) h4) h5) h6).of_enc_eq fun _ ↦ rfl

private theorem polyTime_ltlIsInit :
    ComputableInPolyTime (fun q : LTLRecognizer × List Bool ↦ ltlIsInit q.1 q.2)
      (encPair encLTL encBits) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encLTL encBits)
  have hpos := pt_comp polyTime_ltl_unpack.snd'.fst' hid.fst' fun _ ↦ rfl
  have hb2 := ComputableInPolyTime.bitsGetDWithInput hid.snd' (ComputableInPolyTime.const 2) false
  have h1 := ComputableInPolyTime.ite' (pt_eq hpos (ComputableInPolyTime.const OutputPos.first))
    hb2 (ComputableInPolyTime.const true)
  exact (pt_and h1 (polyTime_ltlTok_forbidKind 6)).of_enc_eq fun q ↦ by
    congr 1; unfold ltlIsInit; dsimp only; congr 1
    · cases q.1.outputPos <;> rfl
    · congr 1; funext p
      have : (p.1.1.toNat = 6) ↔ (p.1.1 = .since) := by cases p.1.1 <;> decide
      rw [decide_eq_decide.mpr this]

private theorem polyTime_ltlIsFinal :
    ComputableInPolyTime (fun q : LTLRecognizer × List Bool ↦ ltlIsFinal q.1 q.2)
      (encPair encLTL encBits) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encLTL encBits)
  have hpos := pt_comp polyTime_ltl_unpack.snd'.fst' hid.fst' fun _ ↦ rfl
  have hb2 := ComputableInPolyTime.bitsGetDWithInput hid.snd' (ComputableInPolyTime.const 2) false
  have h1 := ComputableInPolyTime.ite' (pt_eq hpos (ComputableInPolyTime.const OutputPos.last))
    hb2 (ComputableInPolyTime.const true)
  exact (pt_and h1 (polyTime_ltlTok_forbidKind 7)).of_enc_eq fun q ↦ by
    congr 1; unfold ltlIsFinal; dsimp only; congr 1
    · cases q.1.outputPos <;> rfl
    · congr 1; funext p
      have : (p.1.1.toNat = 7) ↔ (p.1.1 = .untilOp) := by cases p.1.1 <;> decide
      rw [decide_eq_decide.mpr this]

private theorem polyTime_ltlIsStep :
    ComputableInPolyTime (fun q : LTLRecognizer × List Bool × List Bool ↦ ltlIsStep q.1 q.2.1 q.2.2)
      (encEdgeArgs encLTL) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encEdgeArgs encLTL)
  have hzi := pt_comp (ComputableInPolyTime.zipIdx encLTLToken)
    (pt_comp polyTime_ltl_tokens hid.fst' fun _ ↦ rfl) fun _ ↦ rfl
  have hx := ComputableInPolyTime.id'
    (encIn := encPair (encEdgeArgs encLTL) (encPair encLTLToken encUnary))
  have hkind : ComputableInPolyTime
      (fun x : (LTLRecognizer × List Bool × List Bool) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        x.2.1.1.toNat)
      (encPair (encEdgeArgs encLTL) (encPair encLTLToken encUnary)) encUnary :=
    hx.snd'.fst'.fst'.of_enc_eq fun _ ↦ rfl
  have hi1 := pt_comp ComputableInPolyTime.unary_add
    (hx.snd'.snd'.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have hi2 := pt_comp ComputableInPolyTime.unary_add
    (hx.snd'.snd'.prod (ComputableInPolyTime.const 2)) fun _ ↦ rfl
  have hi3 := pt_comp ComputableInPolyTime.unary_add
    (hx.snd'.snd'.prod (ComputableInPolyTime.const 3)) fun _ ↦ rfl
  have htoksX := pt_comp polyTime_ltl_tokens hx.fst'.fst' fun _ ↦ rfl
  have hr2 := pt_comp ComputableInPolyTime.unary_add
    ((pt_comp polyTime_subEnd (htoksX.prod hi1) fun _ ↦ rfl).prod
      (ComputableInPolyTime.const 2)) fun _ ↦ rfl
  have hu := hx.fst'.snd'.fst'
  have hv := hx.fst'.snd'.snd'
  have hui := ComputableInPolyTime.bitsGetDWithInput hu hi2 false
  have hul := ComputableInPolyTime.bitsGetDWithInput hu hi3 false
  have hur := ComputableInPolyTime.bitsGetDWithInput hu hr2 false
  have hvi := ComputableInPolyTime.bitsGetDWithInput hv hi2 false
  have hvl := ComputableInPolyTime.bitsGetDWithInput hv hi3 false
  have hvr := ComputableInPolyTime.bitsGetDWithInput hv hr2 false
  have hS := pt_comp
    (ComputableInPolyTime.of_finite
      (encIn := encPair encBool (encPair encBool (encPair encBool encBool))) (encOut := encBool)
      fun b : Bool × Bool × Bool × Bool ↦ decide (b.1 = (b.2.1 || (b.2.2.1 && b.2.2.2))))
    (hvi.prod (hur.prod (hul.prod hui))) fun _ ↦ rfl
  have hU := pt_comp
    (ComputableInPolyTime.of_finite
      (encIn := encPair encBool (encPair encBool (encPair encBool encBool))) (encOut := encBool)
      fun b : Bool × Bool × Bool × Bool ↦ decide (b.1 = (b.2.1 || (b.2.2.1 && b.2.2.2))))
    (hui.prod (hvr.prod (hvl.prod hvi))) fun _ ↦ rfl
  have htest :=
    ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 6)) hS
    (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 7)) hU
      (ComputableInPolyTime.const true))
  exact (ComputableInPolyTime.allWithInput
    (test := fun (q : LTLRecognizer × List Bool × List Bool) (p : (LTLFormula.Kind × ℕ) × ℕ) ↦
      let r := subEnd q.1.formula.tokens (p.2 + 1)
      if decide (p.1.1.toNat = 6) = true then
        decide (q.2.2.getD (p.2 + 2) false =
          (q.2.1.getD (r + 2) false || (q.2.1.getD (p.2 + 3) false && q.2.1.getD (p.2 + 2) false)))
      else if decide (p.1.1.toNat = 7) = true then
        decide (q.2.1.getD (p.2 + 2) false =
          (q.2.2.getD (r + 2) false || (q.2.2.getD (p.2 + 3) false && q.2.2.getD (p.2 + 2) false)))
      else true)
    hzi htest).of_enc_eq fun q ↦ by
      congr 1; unfold ltlIsStep; dsimp only; congr 1; funext p
      cases p.1.1 <;> simp

private theorem polyTime_ltlEdge :
    ComputableInPolyTime (fun q : LTLRecognizer × List Bool × List Bool ↦ ltlEdge q.1 q.2.1 q.2.2)
      (encEdgeArgs encLTL) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encEdgeArgs encLTL)
  have hR := hid.fst'
  have hu := hid.snd'.fst'
  have hv := hid.snd'.snd'
  have hm := pt_comp (ComputableInPolyTime.length_list encLTLToken)
    (pt_comp polyTime_ltl_tokens hR fun _ ↦ rfl) fun _ ↦ rfl
  have hw := pt_comp ComputableInPolyTime.unary_add (hm.prod (ComputableInPolyTime.const 2))
    fun _ ↦ rfl
  have hisSrc := pt_and (pt_eq (ComputableInPolyTime.length_bits_comp hu) hw)
    (ComputableInPolyTime.bitsAllWithInput (test := fun _ b ↦ !b) hu
      (pt_comp ComputableInPolyTime.bool_not
        (ComputableInPolyTime.snd (encEdgeArgs encLTL) encBool) fun _ ↦ rfl))
  have hisDst := pt_and (pt_eq (ComputableInPolyTime.length_bits_comp hv) hw)
    (ComputableInPolyTime.bitsAllWithInput (test := fun _ b ↦ b) hv
      (ComputableInPolyTime.snd (encEdgeArgs encLTL) encBool))
  have hlocU := pt_comp polyTime_ltlIsLocal (hR.prod hu) fun _ ↦ rfl
  have hlocV := pt_comp polyTime_ltlIsLocal (hR.prod hv) fun _ ↦ rfl
  have hinitV := pt_comp polyTime_ltlIsInit (hR.prod hv) fun _ ↦ rfl
  have hfinU := pt_comp polyTime_ltlIsFinal (hR.prod hu) fun _ ↦ rfl
  have hor := fun {f g : LTLRecognizer × List Bool × List Bool → Bool}
      (hf : ComputableInPolyTime f (encEdgeArgs encLTL) encBool)
      (hg : ComputableInPolyTime g (encEdgeArgs encLTL) encBool) ↦
    pt_comp (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      fun b : Bool × Bool ↦ b.1 || b.2) (hf.prod hg) fun _ ↦ rfl
  exact (hor (hor (pt_and (pt_and hisSrc hlocV) hinitV)
      (pt_and (pt_and hlocU hlocV) polyTime_ltlIsStep))
    (pt_and (pt_and hlocU hfinU) hisDst)).of_enc_eq fun _ ↦ rfl

/-- Non-emptiness of LTL recognizers is in `PSPACE` (Sistla & Clarke 1985; Section 4 of
`arXiv:2510.19315v3`). -/
theorem ltlNonEmpty_mem_PSPACE : LTLNonEmpty ∈ Cslib.Complexity.PSPACE encLTL := by
  let mkArgs (R : LTLRecognizer) : LTLRecognizer × ℕ × ℕ × List Bool × List Bool :=
    let w := R.formula.tokens.length + 2
    (R, w, w, List.replicate w false, List.replicate w true)
  have hmkArgs : ComputableInPolyTime mkArgs encLTL (encArgs encLTL) := by
    unfold mkArgs encArgs
    have hm := pt_comp (ComputableInPolyTime.length_list encLTLToken) polyTime_ltl_tokens
      fun _ ↦ rfl
    have hw := pt_comp ComputableInPolyTime.unary_add (hm.prod (ComputableInPolyTime.const 2))
      fun _ ↦ rfl
    have hsrc := pt_comp (ComputableInPolyTime.bitsReplicate false) hw fun _ ↦ rfl
    have hdst := pt_comp (ComputableInPolyTime.bitsReplicate true) hw fun _ ↦ rfl
    exact (ComputableInPolyTime.id' (encIn := encLTL)).prod
      (hw.prod (hw.prod (hsrc.prod hdst)))
  obtain ⟨Tin, Sin, -, hSin, hinO⟩ := hmkArgs.exists_computableInO
  obtain ⟨Te, Se, -, hSe, hedgeO⟩ := polyTime_ltlEdge.exists_computableInO
  obtain ⟨cin, din, hcin⟩ := hSin.exists_le
  obtain ⟨cs, ds, hcs⟩ := hSe.exists_le
  have hsav := computableInO_savitch hedgeO hinO
    (fun _ ↦ List.length_replicate) (fun _ ↦ List.length_replicate)
  have hset : LTLNonEmpty =
      { R | savitch (ltlEdge R) (R.formula.tokens.length + 2) (R.formula.tokens.length + 2)
        (List.replicate (R.formula.tokens.length + 2) false)
        (List.replicate (R.formula.tokens.length + 2) true) = true } := by
    ext R; exact (ltlEdge_savitch_iff R).symm
  rw [hset, mem_PSPACE_iff_exists_mem_DSPACE]
  let C : ℕ := cin + cs * 11 ^ ds + 20
  let k : ℕ := din + ds + 4
  refine ⟨k, ?_⟩
  have hS_bound : ∀ R : LTLRecognizer,
      Sin R +
        (R.formula.tokens.length + 2 + 1) *
          ((R.formula.tokens.length + 2) + (R.formula.tokens.length + 2) + 1) +
        (encLTL R).length +
        edgeMax Se R (R.formula.tokens.length + 2) ≤
      C * ((encLTL R).length + 1) ^ k := by
    intro R
    set L := (encLTL R).length
    have hmL : R.formula.tokens.length ≤ L := by
      rw [LTLFormula.length_tokens]; exact nodeCount_le_ltlSize R
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hSin_le : Sin R ≤ cin * (L + 1) ^ din := hcin R
    have hSin_le' : Sin R ≤ cin * (L + 1) ^ k :=
      hSin_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega)))
    have hquad : (R.formula.tokens.length + 2 + 1) *
        ((R.formula.tokens.length + 2) + (R.formula.tokens.length + 2) + 1) ≤
        15 * (L + 1) ^ 2 := by nlinarith
    have hquad' : (R.formula.tokens.length + 2 + 1) *
        ((R.formula.tokens.length + 2) + (R.formula.tokens.length + 2) + 1) ≤
        15 * (L + 1) ^ k :=
      hquad.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega)))
    have hL_le' : L ≤ (L + 1) ^ k :=
      (Nat.le_succ L).trans (Nat.le_self_pow (by omega) (L + 1))
    have hedge_le : edgeMax Se R (R.formula.tokens.length + 2) ≤
        cs * (11 * (L + 1)) ^ ds := by
      refine listMax_le fun u hu ↦ listMax_le fun v hv ↦ ?_
      refine (hcs _).trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left ?_ ds))
      simp only [encEdgeArgs, length_encPair, encBits_apply,
        Cslib.BitString.mem_enumList.mp hu, Cslib.BitString.mem_enumList.mp hv]
      omega
    have h11ds : cs * (11 * (L + 1)) ^ ds ≤ cs * 11 ^ ds * (L + 1) ^ k := by
      rw [mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega))
    have hsum : Sin R +
        (R.formula.tokens.length + 2 + 1) *
          ((R.formula.tokens.length + 2) + (R.formula.tokens.length + 2) + 1) +
        L + edgeMax Se R (R.formula.tokens.length + 2) ≤
        (cin + 15 + 1 + cs * 11 ^ ds) * (L + 1) ^ k := by
      have := hedge_le.trans h11ds
      nlinarith
    exact hsum.trans (Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
  refine DSPACE_mono_of_le_mul_add (C := C * 2 ^ k) (fun n ↦ ?_)
    (setOf_mem_DSPACE_of_computableInO (s := fun n ↦ C * (n + 1) ^ k) hsav hS_bound)
  cases n with
  | zero =>
    simp only [zero_add, one_pow, mul_one, zero_pow (by omega : k ≠ 0), mul_zero, zero_add]
    exact Nat.le_mul_of_pos_right C (Nat.two_pow_pos k)
  | succ n =>
    have h2 : (n + 1 + 1) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) k
    calc C * (n + 1 + 1) ^ k ≤ C * (2 ^ k * (n + 1) ^ k) := Nat.mul_le_mul_left C h2
      _ = C * 2 ^ k * (n + 1) ^ k := (mul_assoc C (2 ^ k) _).symm
      _ ≤ C * 2 ^ k * (n + 1) ^ k + C * 2 ^ k := Nat.le_add_right _ _

end Papers.arxiv_2510_19315
