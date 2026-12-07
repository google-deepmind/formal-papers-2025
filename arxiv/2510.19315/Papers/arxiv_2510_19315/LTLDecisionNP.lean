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

public import Papers.arxiv_2510_19315.LTLDecisionPSPACE
public import CslibFrontier.Computability.Complexity.Classes.NP
import Papers.arxiv_2510_19315.UHATToLTLPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith

/-!
# NP Decision Procedures for `P`-only and `F`-only LTL Fragments

This module proves the NP upper bounds of Sistla & Clarke (1985) used in Corollary 13 of
`arXiv:2510.19315v3`:
- `pastLTLNonEmpty_mem_NP`: `PastLTLNonEmpty ∈ Cslib.Complexity.NP encLTL`.
- `futureLTLNonEmpty_mem_NP`: `FutureLTLNonEmpty ∈ Cslib.Complexity.NP encLTL`.

Each verifier decodes a candidate word of length `1 ≤ n ≤ R.formula.nodeCount + 1` from a
fixed-layout witness prefix (insensitive to trailing padding bits, enabling `IsVerifier.of_padding`)
and evaluates all subformulas in a single bottom-up pass over `R.formula.tokens.zipIdx.reverse`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Decidable `P`-only and `F`-only Syntactic Checks via Tokens -/

/-- Decidable check on Polish tokens characterizing `LTLFormula.IsPastOnly`. -/
@[expose] def isPastOnlyTokens (toks : List (LTLFormula.Kind × ℕ)) : Bool :=
  toks.zipIdx.all fun q ↦
    !decide (q.1.1 = .untilOp) &&
      (!decide (q.1.1 = .since) || decide ((toks.getD (q.2 + 1) (.bot, 0)).1 = .top))

/-- Decidable check on Polish tokens characterizing `LTLFormula.IsFutureOnly`. -/
@[expose] def isFutureOnlyTokens (toks : List (LTLFormula.Kind × ℕ)) : Bool :=
  toks.zipIdx.all fun q ↦
    !decide (q.1.1 = .since) &&
      (!decide (q.1.1 = .untilOp) || decide ((toks.getD (q.2 + 1) (.bot, 0)).1 = .top))

private theorem isPastOnly_iff_all_subformulas (φ : LTLFormula ℕ) :
    φ.IsPastOnly ↔ ∀ ψ ∈ φ.subformulas, match ψ with
      | .untilOp _ _ => False
      | .since α _ => α = .top
      | _ => True := by
  induction φ with
  | top | bot | atom _ => simp
  | neg α ih => simp [ih]
  | and α β ihα ihβ | or α β ihα ihβ =>
    simp only [LTLFormula.isPastOnly_and, LTLFormula.isPastOnly_or, LTLFormula.subformulas_and,
      LTLFormula.subformulas_or, List.mem_cons, List.mem_append, forall_eq_or_imp, true_and,
      ihα, ihβ]
    exact ⟨fun ⟨h1, h2⟩ ψ h ↦ h.elim (h1 ψ) (h2 ψ),
      fun h ↦ ⟨fun ψ h1 ↦ h ψ (Or.inl h1), fun ψ h2 ↦ h ψ (Or.inr h2)⟩⟩
  | since α β ihα ihβ =>
    simp only [LTLFormula.isPastOnly_since, LTLFormula.subformulas_since, List.mem_cons,
      List.mem_append, forall_eq_or_imp, ihβ]
    constructor
    · rintro ⟨rfl, hβ⟩
      refine ⟨rfl, fun ψ h ↦ h.elim ?_ (hβ ψ)⟩
      intro hα; simp only [LTLFormula.subformulas_top, List.mem_singleton] at hα; rw [hα]; trivial
    · rintro ⟨rfl, hall⟩
      exact ⟨rfl, fun ψ h ↦ hall ψ (Or.inr h)⟩
  | untilOp α β _ _ =>
    simp

private theorem isFutureOnly_iff_all_subformulas (φ : LTLFormula ℕ) :
    φ.IsFutureOnly ↔ ∀ ψ ∈ φ.subformulas, match ψ with
      | .since _ _ => False
      | .untilOp α _ => α = .top
      | _ => True := by
  induction φ with
  | top | bot | atom _ => simp
  | neg α ih => simp [ih]
  | and α β ihα ihβ | or α β ihα ihβ =>
    simp only [LTLFormula.isFutureOnly_and, LTLFormula.isFutureOnly_or, LTLFormula.subformulas_and,
      LTLFormula.subformulas_or, List.mem_cons, List.mem_append, forall_eq_or_imp, true_and,
      ihα, ihβ]
    exact ⟨fun ⟨h1, h2⟩ ψ h ↦ h.elim (h1 ψ) (h2 ψ),
      fun h ↦ ⟨fun ψ h1 ↦ h ψ (Or.inl h1), fun ψ h2 ↦ h ψ (Or.inr h2)⟩⟩
  | since α β _ _ =>
    simp
  | untilOp α β ihα ihβ =>
    simp only [LTLFormula.isFutureOnly_untilOp, LTLFormula.subformulas_untilOp, List.mem_cons,
      List.mem_append, forall_eq_or_imp, ihβ]
    constructor
    · rintro ⟨rfl, hβ⟩
      refine ⟨rfl, fun ψ h ↦ h.elim ?_ (hβ ψ)⟩
      intro hα; simp only [LTLFormula.subformulas_top, List.mem_singleton] at hα; rw [hα]; trivial
    · rintro ⟨rfl, hall⟩
      exact ⟨rfl, fun ψ h ↦ hall ψ (Or.inr h)⟩

theorem isPastOnlyTokens_eq_true (φ : LTLFormula ℕ) :
    isPastOnlyTokens φ.tokens = true ↔ φ.IsPastOnly := by
  rw [isPastOnly_iff_all_subformulas]
  simp only [isPastOnlyTokens, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h ψ hψ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hψ
    have hi' : i < φ.nodeCount := by rwa [LTLFormula.length_subformulas] at hi
    have hmem : (φ.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi'), i) ∈
        φ.tokens.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp [LTLFormula.length_tokens, hi'], by simp⟩
    have hi_ok := h _ hmem
    have hch := subformulas_tok_and_children φ i hi'
    cases hψ' : φ.subformulas[i]'hi with
    | top | bot | atom _ | neg _ | and _ _ | or _ _ => trivial
    | untilOp α β =>
      rw [hψ'] at hch; exact hi_ok.1 (by rw [hch.1])
    | since α β =>
      rw [hψ'] at hch
      obtain ⟨htok, h1, hα, _, _⟩ := hch
      have htop := hi_ok.2.resolve_left (not_not.mpr (by rw [htok]))
      dsimp only at htop
      rw [getD_eq_getElem φ.tokens (.bot, 0) (by rw [LTLFormula.length_tokens]; exact h1)] at htop
      have hch1 := subformulas_tok_and_children φ (i + 1) h1
      rw [hα] at hch1
      cases α with
      | top => rfl
      | bot | atom _ => simp [hch1] at htop
      | neg _ | and _ _ | or _ _ | since _ _ | untilOp _ _ => simp [hch1.1] at htop
  · intro hall q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi' : i < φ.nodeCount := by
      simp only [List.length_zipIdx, LTLFormula.length_tokens] at hi; exact hi
    simp only [List.getElem_zipIdx, zero_add]
    have hch := subformulas_tok_and_children φ i hi'
    have hmem := hall (φ.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi'))
      (List.getElem_mem _)
    cases hψ' : φ.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi') with
    | top | bot | atom _ =>
      rw [hψ'] at hch; simp [hch]
    | neg _ | and _ _ | or _ _ =>
      rw [hψ'] at hch; simp [hch.1]
    | untilOp α β =>
      rw [hψ'] at hmem; exact False.elim hmem
    | since α β =>
      rw [hψ'] at hmem hch
      subst hmem
      obtain ⟨htok, h1, hα, _, _⟩ := hch
      refine ⟨by simp [htok], Or.inr ?_⟩
      rw [getD_eq_getElem _ _ (by rw [LTLFormula.length_tokens]; exact h1)]
      have hch1 := subformulas_tok_and_children φ (i + 1) h1
      rw [hα] at hch1; simp [hch1]

theorem isFutureOnlyTokens_eq_true (φ : LTLFormula ℕ) :
    isFutureOnlyTokens φ.tokens = true ↔ φ.IsFutureOnly := by
  rw [isFutureOnly_iff_all_subformulas]
  simp only [isFutureOnlyTokens, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h ψ hψ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hψ
    have hi' : i < φ.nodeCount := by rwa [LTLFormula.length_subformulas] at hi
    have hmem : (φ.tokens[i]'(by rw [LTLFormula.length_tokens]; exact hi'), i) ∈
        φ.tokens.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp [LTLFormula.length_tokens, hi'], by simp⟩
    have hi_ok := h _ hmem
    have hch := subformulas_tok_and_children φ i hi'
    cases hψ' : φ.subformulas[i]'hi with
    | top | bot | atom _ | neg _ | and _ _ | or _ _ => trivial
    | since α β =>
      rw [hψ'] at hch; exact hi_ok.1 (by rw [hch.1])
    | untilOp α β =>
      rw [hψ'] at hch
      obtain ⟨htok, h1, hα, _, _⟩ := hch
      have htop := hi_ok.2.resolve_left (not_not.mpr (by rw [htok]))
      dsimp only at htop
      rw [getD_eq_getElem φ.tokens (.bot, 0) (by rw [LTLFormula.length_tokens]; exact h1)] at htop
      have hch1 := subformulas_tok_and_children φ (i + 1) h1
      rw [hα] at hch1
      cases α with
      | top => rfl
      | bot | atom _ => simp [hch1] at htop
      | neg _ | and _ _ | or _ _ | since _ _ | untilOp _ _ => simp [hch1.1] at htop
  · intro hall q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi' : i < φ.nodeCount := by
      simp only [List.length_zipIdx, LTLFormula.length_tokens] at hi; exact hi
    simp only [List.getElem_zipIdx, zero_add]
    have hch := subformulas_tok_and_children φ i hi'
    have hmem := hall (φ.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi'))
      (List.getElem_mem _)
    cases hψ' : φ.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi') with
    | top | bot | atom _ =>
      rw [hψ'] at hch; simp [hch]
    | neg _ | and _ _ | or _ _ =>
      rw [hψ'] at hch; simp [hch.1]
    | since α β =>
      rw [hψ'] at hmem; exact False.elim hmem
    | untilOp α β =>
      rw [hψ'] at hmem hch
      subst hmem
      obtain ⟨htok, h1, hα, _, _⟩ := hch
      refine ⟨by simp [htok], Or.inr ?_⟩
      rw [getD_eq_getElem _ _ (by rw [LTLFormula.length_tokens]; exact h1)]
      have hch1 := subformulas_tok_and_children φ (i + 1) h1
      rw [hα] at hch1; simp [hch1]

/-! ### Fixed-Layout Witness Decoding and Bottom-Up Token Evaluator -/

/-- Decoded witness word length `n ≤ m + 1` from the first `m + 1` bits of witness `u`. -/
@[expose] def decodeWordLen (R : LTLRecognizer) (u : List Bool) : ℕ :=
  ((List.range (R.formula.tokens.length + 1)).filter fun i ↦ u.getD i false).length

/-- Decoded witness word over `ℕ` (all letters `< R.alphSize` when `0 < R.alphSize`) from
witness bitstring `u`, ignoring trailing padding bits past `(m + 1) * (R.alphSize + 1)`. -/
@[expose] def decodeWord (R : LTLRecognizer) (u : List Bool) : List ℕ :=
  let L := R.formula.tokens.length + 1
  let A := R.alphSize
  (List.range (decodeWordLen R u)).map fun t ↦
    ((List.range A).filter fun a ↦ u.getD (L + t * A + a) false).headD 0

/-- Encode a word `w : List (Fin R.alphSize)` of length `≤ m + 1` into a bitstring of length
`(m + 1) + (m + 1) * R.alphSize`. -/
@[expose] def encodeWordWitness (R : LTLRecognizer) (w : List (Fin R.alphSize)) : List Bool :=
  let L := R.formula.tokens.length + 1
  let A := R.alphSize
  (List.range L).map (fun i ↦ decide (i < w.length)) ++
    (List.range L).flatMap fun t ↦
      (List.range A).map fun a ↦
        match w[t]? with
        | some c => decide (c.val = a)
        | none => false

private theorem length_encodeWordWitness (R : LTLRecognizer) (w : List (Fin R.alphSize)) :
    (encodeWordWitness R w).length = (R.formula.tokens.length + 1) * (R.alphSize + 1) := by
  unfold encodeWordWitness
  rw [List.length_append, List.length_map, List.length_range, List.length_flatMap]
  have hmap : ((List.range (R.formula.tokens.length + 1)).map fun t ↦
      ((List.range R.alphSize).map fun a ↦
        match w[t]? with | some c => decide (c.val = a) | none => false).length) =
      List.replicate (R.formula.tokens.length + 1) R.alphSize := by
    apply List.ext_getElem (by simp)
    intro i h1 _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

private theorem decodeWord_encodeWordWitness_pad (R : LTLRecognizer)
    (w : List (Fin R.alphSize)) (hw : w.length ≤ R.formula.tokens.length + 1) (k : ℕ) :
    decodeWord R (encodeWordWitness R w ++ List.replicate k false) = w.map Fin.val := by
  let L := R.formula.tokens.length + 1
  let A := R.alphSize
  let u := encodeWordWitness R w ++ List.replicate k false
  have hget_prefix : ∀ i < L, u.getD i false = decide (i < w.length) := fun i hi ↦ by
    have hlen1 : ((List.range L).map (fun i ↦ decide (i < w.length))).length = L := by simp
    rw [getD_eq_getElem _ _ (by simp [u, encodeWordWitness]; omega)]
    simp only [u, encodeWordWitness, List.append_assoc]
    rw [List.getElem_append_left (by simp; dsimp only [L] at hi; omega)]
    simp
  have hlen_dec : decodeWordLen R u = w.length := by
    unfold decodeWordLen
    have hflt : (List.range L).filter (fun i ↦ u.getD i false) = List.range w.length := by
      have h1 : (List.range L).filter (fun i ↦ u.getD i false) =
          (List.range L).filter (fun i ↦ decide (i < w.length)) :=
        List.filter_congr fun i hi ↦ hget_prefix i (List.mem_range.mp hi)
      rw [h1]
      have hsplit : List.range L =
          List.range w.length ++ (List.range (L - w.length)).map (w.length + ·) := by
        have hEq : L = w.length + (L - w.length) := by dsimp only [L]; omega
        conv_lhs => rw [hEq, List.range_add]
      rw [hsplit, List.filter_append]
      have hl : (List.range w.length).filter (fun i ↦ decide (i < w.length)) =
          List.range w.length := by
        rw [List.filter_eq_self]; intro i hi; simp [List.mem_range.mp hi]
      have hr : ((List.range (L - w.length)).map (w.length + ·)).filter
          (fun i ↦ decide (i < w.length)) = [] := by
        rw [List.filter_eq_nil_iff]; intro i hi
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; simp
      rw [hl, hr, List.append_nil]
    change ((List.range L).filter fun i ↦ u.getD i false).length = w.length
    rw [hflt, List.length_range]
  have hget_body : ∀ (t : ℕ) (ht : t < w.length) (a : ℕ) (ha : a < A),
      u.getD (L + t * A + a) false = decide ((w[t]'ht).val = a) := fun t ht a ha ↦ by
    have htL : t < L := by dsimp only [L]; omega
    have hlt_enc : L + t * A + a < (encodeWordWitness R w).length := by
      rw [length_encodeWordWitness]; dsimp only [L, A]; nlinarith
    rw [getD_eq_getElem _ _ (by simp [u]; omega)]
    simp only [u]
    rw [List.getElem_append_left hlt_enc]
    simp only [encodeWordWitness]
    have hlen1 : ((List.range (R.formula.tokens.length + 1)).map
        (fun i ↦ decide (i < w.length))).length = L := by simp [L]
    rw [List.getElem_append_right (by rw [hlen1]; omega)]
    have hsub : L + t * A + a - L = t * A + a := by omega
    simp only [hlen1, hsub]
    have hflat_get : ∀ (n : ℕ) (f : ℕ → List Bool) (hf : ∀ r < n, (f r).length = A)
        (t : ℕ) (ht : t < n) (a : ℕ) (ha : a < A),
        ((List.range n).flatMap f)[t * A + a]'(by
          rw [List.length_flatMap]
          have : ((List.range n).map fun r ↦ (f r).length) = List.replicate n A := by
            apply List.ext_getElem (by simp); intro r hr _; simp [hf r (by simpa using hr)]
          rw [this, List.sum_replicate, smul_eq_mul]; nlinarith) =
          (f t)[a]'(by rw [hf t ht]; exact ha) := by
      intro n
      induction n with
      | zero => intro _ _ t ht; omega
      | succ n ihn =>
        intro f hf t ht a ha
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hlen_l : ((List.range n).flatMap f).length = n * A := by
          rw [List.length_flatMap]
          have : ((List.range n).map fun r ↦ (f r).length) = List.replicate n A := by
            apply List.ext_getElem (by simp); intro r hr _
            simp [hf r (Nat.lt_succ_of_lt (by simpa using hr))]
          rw [this, List.sum_replicate, smul_eq_mul]
        by_cases htn : t < n
        · have hlt_l : t * A + a < ((List.range n).flatMap f).length := by rw [hlen_l]; nlinarith
          rw [List.getElem_append_left hlt_l]
          exact ihn f (fun r hr ↦ hf r (Nat.lt_succ_of_lt hr)) t htn a ha
        · have hteq : t = n := by omega
          subst hteq
          rw [List.getElem_append_right (by rw [hlen_l]; omega)]
          simp [hlen_l]
    have hres := hflat_get L (fun t ↦ (List.range A).map fun a ↦
        match w[t]? with | some c => decide (c.val = a) | none => false)
      (fun _ _ ↦ by simp) t htL a ha
    rw [hres]
    simp [List.getElem?_eq_getElem ht]
  change (List.range (decodeWordLen R u)).map (fun t ↦
      ((List.range A).filter fun a ↦ u.getD (L + t * A + a) false).headD 0) = w.map Fin.val
  rw [hlen_dec]
  apply List.ext_getElem (by simp)
  intro t h1 h2
  have ht : t < w.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  have hflt : (List.range A).filter (fun a ↦ u.getD (L + t * A + a) false) = [(w[t]'ht).val] := by
    have h1' : (List.range A).filter (fun a ↦ u.getD (L + t * A + a) false) =
        (List.range A).filter (fun a ↦ decide ((w[t]'ht).val = a)) :=
      List.filter_congr fun a ha ↦ hget_body t ht a (List.mem_range.mp ha)
    rw [h1']
    have hc : (w[t]'ht).val < A := (w[t]'ht).isLt
    have hsplit : List.range A = List.range (w[t]'ht).val ++ (w[t]'ht).val ::
        (List.range (A - (w[t]'ht).val - 1)).map ((w[t]'ht).val + 1 + ·) := by
      have hA1 : A = (w[t]'ht).val + (1 + (A - (w[t]'ht).val - 1)) := by omega
      conv_lhs => rw [hA1, List.range_add, List.range_add, List.range_one]
      simp [List.map_map, Function.comp_def, Nat.add_assoc]
    rw [hsplit, List.filter_append, List.filter_cons]
    have hL0 : (List.range (w[t]'ht).val).filter (fun a ↦ decide ((w[t]'ht).val = a)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha; simp [Nat.ne_of_gt (List.mem_range.mp ha)]
    have hR0 : ((List.range (A - (w[t]'ht).val - 1)).map ((w[t]'ht).val + 1 + ·)).filter
        (fun a ↦ decide ((w[t]'ht).val = a)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp; omega
    simp [hL0, hR0]
  rw [hflt]; rfl

/-- Single bottom-up evaluation step for a `P`-only or `F`-only formula token at index `q.2`,
prepending its truth vector over `w` to the already-evaluated suffix table `acc`. -/
@[expose] def evalPFStep (par : (List (LTLFormula.Kind × ℕ) × ℕ) × List ℕ)
    (acc : List (List Bool)) (q : (LTLFormula.Kind × ℕ) × ℕ) : List (List Bool) :=
  let toks := par.1.1
  let A := par.1.2
  let w := par.2
  let n := w.length
  let rowL := acc.getD 0 []
  let offR := subEnd toks (q.2 + 1) - (q.2 + 1)
  let rowR := acc.getD offR []
  let row : List Bool := match q.1.1 with
    | .top => List.replicate n true
    | .bot => List.replicate n false
    | .atom => w.map fun a ↦ decide (a = min (A + 1) q.1.2)
    | .neg => rowL.map (!·)
    | .and => List.zipWith (· && ·) rowL rowR
    | .or => List.zipWith (· || ·) rowL rowR
    | .since => (List.range n).map fun t ↦ (List.range t).any fun j ↦ rowR.getD j false
    | .untilOp => (List.range n).map fun t ↦
        (List.range n).any fun j ↦ decide (t < j) && rowR.getD j false
  row :: acc

/-- Bottom-up table evaluating all subformulas of a `P`-only or `F`-only formula on `w`. -/
@[expose] def evalPFTable (R : LTLRecognizer) (w : List ℕ) : List (List Bool) :=
  R.formula.tokens.zipIdx.reverse.foldl (evalPFStep ((R.formula.tokens, R.alphSize), w)) []

/-- Polynomial-time NP verifier for `PastLTLNonEmpty`. -/
@[expose] def pastLTLVerifier (p : LTLRecognizer × List Bool) : Bool :=
  let R := p.1
  let u := p.2
  let w := decodeWord R u
  let tbl := evalPFTable R w
  let row0 := tbl.getD 0 []
  decide (0 < R.alphSize) && isPastOnlyTokens R.formula.tokens &&
    decide (0 < w.length) &&
    match R.outputPos with
    | .first => row0.getD 0 false
    | .last => row0.getD (w.length - 1) false

/-- Polynomial-time NP verifier for `FutureLTLNonEmpty`. -/
@[expose] def futureLTLVerifier (p : LTLRecognizer × List Bool) : Bool :=
  let R := p.1
  let u := p.2
  let w := decodeWord R u
  let tbl := evalPFTable R w
  let row0 := tbl.getD 0 []
  decide (0 < R.alphSize) && isFutureOnlyTokens R.formula.tokens &&
    decide (0 < w.length) &&
    match R.outputPos with
    | .first => row0.getD 0 false
    | .last => row0.getD (w.length - 1) false

private theorem evalPFTable_correct (R : LTLRecognizer) (w : List ℕ)
    (hwA : ∀ a ∈ w, a < R.alphSize)
    (hpf : R.formula.IsPastOnly ∨ R.formula.IsFutureOnly) :
    (evalPFTable R w).length = R.formula.nodeCount ∧
    ∀ i (hi : i < R.formula.nodeCount),
      ((evalPFTable R w).getD i []).length = w.length ∧
      ∀ t : Fin w.length,
        ((evalPFTable R w).getD i []).getD t.val false =
          (R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi)).eval
            w t := by
  set toks := R.formula.tokens
  set m := R.formula.nodeCount
  have hm : toks.length = m := LTLFormula.length_tokens R.formula
  have hrev_len : toks.zipIdx.reverse.length = m := by simp [hm]
  have hrev_get : ∀ (k : ℕ) (hk : k < m),
      (toks.zipIdx.reverse)[k]'(by rw [hrev_len]; exact hk) =
        (toks[m - 1 - k]'(by rw [hm]; omega), m - 1 - k) := fun k hk ↦ by
    rw [List.getElem_reverse]
    simp only [List.length_zipIdx, hm, List.getElem_zipIdx, zero_add]
  have hpf_sub : ∀ i (hi : i < m),
      match R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) with
      | .since α _ => α = .top
      | .untilOp α _ => α = .top
      | _ => True := by
    intro i hi
    rcases hpf with hp | hf
    · have := (isPastOnly_iff_all_subformulas R.formula).mp hp
        (R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi))
        (List.getElem_mem _)
      cases hψ : R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) <;>
        simp_all
    · have := (isFutureOnly_iff_all_subformulas R.formula).mp hf
        (R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi))
        (List.getElem_mem _)
      cases hψ : R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) <;>
        simp_all
  have hInv : ∀ (k : ℕ) (hk : k ≤ m),
      let acc := (toks.zipIdx.reverse.take k).foldl (evalPFStep ((toks, R.alphSize), w)) []
      acc.length = k ∧
      ∀ (off : ℕ) (hoff : off < k),
        let idx := m - k + off
        have hidx : idx < m := by omega
        (acc.getD off []).length = w.length ∧
        ∀ t : Fin w.length,
          (acc.getD off []).getD t.val false =
            (R.formula.subformulas[idx]'(by rw [LTLFormula.length_subformulas]; exact hidx)).eval
              w t := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨hlenPrev, hPrev⟩ := ih (by omega)
      have hlt : k < toks.zipIdx.reverse.length := by rw [hrev_len]; omega
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (toks.zipIdx.reverse.take k).foldl (evalPFStep ((toks, R.alphSize), w)) []
      have hq : (toks.zipIdx.reverse)[k]'hlt = (toks[m - 1 - k]'(by rw [hm]; omega), m - 1 - k) :=
        hrev_get k (by omega)
      rw [hq]
      set i := m - 1 - k
      have hi : i < m := by omega
      have hidx_eq : ∀ off, m - (k + 1) + off = i + off := fun off ↦ by omega
      have hPrev' : ∀ (j : ℕ) (hj1 : i < j) (hj2 : j < m),
          (acc.getD (j - (i + 1)) []).length = w.length ∧
          ∀ t : Fin w.length,
            (acc.getD (j - (i + 1)) []).getD t.val false =
              (R.formula.subformulas[j]'(by rw [LTLFormula.length_subformulas]; exact hj2)).eval
                w t := fun j hj1 hj2 ↦ by
        have hoff : j - (i + 1) < k := by omega
        have heq : m - k + (j - (i + 1)) = j := by omega
        have h := hPrev (j - (i + 1)) hoff
        simpa [heq] using h
      have hRow :
          let step := evalPFStep ((toks, R.alphSize), w) acc (toks[i]'(by rw [hm]; omega), i)
          step.length = k + 1 ∧
          (step.getD 0 []).length = w.length ∧
          ∀ t : Fin w.length,
            (step.getD 0 []).getD t.val false =
              (R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi)).eval
                w t := by
        have hch := subformulas_tok_and_children R.formula i hi
        have hpf_i := hpf_sub i hi
        unfold evalPFStep
        dsimp only [toks]
        refine ⟨by simp [hlenPrev], ?_, ?_⟩
        · cases hψ : R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) with
          | top | bot => rw [hψ] at hch; simp [hch]
          | atom a => rw [hψ] at hch; simp [hch]
          | neg α =>
            rw [hψ] at hch; obtain ⟨htok, h1, _⟩ := hch
            have hL := (hPrev' (i + 1) (by omega) h1).1
            rw [Nat.sub_self] at hL
            simp only [htok, List.getD_cons_zero, List.length_map, hL]
          | and α β | or α β =>
            rw [hψ] at hch; obtain ⟨htok, h1, _, hr, _⟩ := hch
            have hL := (hPrev' (i + 1) (by omega) h1).1
            rw [Nat.sub_self] at hL
            have hr_gt : i < subEnd toks (i + 1) := by
              have := subEnd_eq_add_nodeCount R.formula (i + 1) h1
              have hpos := (R.formula.subformulas[i + 1]'(by
                rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos
              rw [this]; omega
            have hR := (hPrev' (subEnd toks (i + 1)) hr_gt hr).1
            dsimp only [toks] at hR
            simp only [htok, List.getD_cons_zero, List.length_zipWith, hL, hR, min_self]
          | since α β | untilOp α β =>
            rw [hψ] at hch; simp [hch.1]
        · intro t
          cases hψ : R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) with
          | top =>
            rw [hψ] at hch; simp only [hch, List.getD_cons_zero]
            rw [getD_eq_getElem _ _ (by simp [t.isLt])]; simp
          | bot =>
            rw [hψ] at hch; simp only [hch, List.getD_cons_zero]
            rw [getD_eq_getElem _ _ (by simp [t.isLt])]; simp
          | atom a =>
            rw [hψ] at hch; simp only [hch, List.getD_cons_zero]
            rw [getD_eq_getElem _ _ (by simp [t.isLt])]
            simp only [List.getElem_map, LTLFormula.eval_atom, Fin.getElem_fin]
            have haA : w[t.val] < R.alphSize := hwA _ (List.getElem_mem t.isLt)
            exact decide_eq_decide.mpr (by omega)
          | neg α =>
            rw [hψ] at hch; obtain ⟨htok, h1, hα⟩ := hch
            obtain ⟨hLlen, hLeval⟩ := hPrev' (i + 1) (by omega) h1
            rw [Nat.sub_self] at hLlen
            simp only [htok, List.getD_cons_zero]
            rw [getD_eq_getElem _ _ (by rw [List.length_map, hLlen]; exact t.isLt)]
            simp only [List.getElem_map, LTLFormula.eval_neg]
            have hL' := hLeval t
            rw [Nat.sub_self] at hL'
            rw [getD_eq_getElem _ _ (by rw [hLlen]; exact t.isLt)] at hL'
            simpa [hα] using congrArg (!·) hL'
          | and α β =>
            rw [hψ] at hch; obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
            obtain ⟨hLlen, hLeval⟩ := hPrev' (i + 1) (by omega) h1
            rw [Nat.sub_self] at hLlen
            have hr_gt : i < subEnd toks (i + 1) := by
              have := subEnd_eq_add_nodeCount R.formula (i + 1) h1
              have hpos := (R.formula.subformulas[i + 1]'(by
                rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos
              rw [this]; omega
            obtain ⟨hRlen, hReval⟩ := hPrev' (subEnd toks (i + 1)) hr_gt hr
            dsimp only [toks] at hRlen hReval
            simp only [htok, List.getD_cons_zero]
            rw [getD_eq_getElem _ _
              (by rw [List.length_zipWith, hLlen, hRlen, min_self]; exact t.isLt)]
            simp only [List.getElem_zipWith, LTLFormula.eval_and]
            have hL' := hLeval t
            have hR' := hReval t
            rw [Nat.sub_self] at hL'
            rw [getD_eq_getElem _ _ (by rw [hLlen]; exact t.isLt)] at hL'
            rw [getD_eq_getElem _ _ (by rw [hRlen]; exact t.isLt)] at hR'
            rw [hL', hR', hα, hβ]
          | or α β =>
            rw [hψ] at hch; obtain ⟨htok, h1, hα, hr, hβ⟩ := hch
            obtain ⟨hLlen, hLeval⟩ := hPrev' (i + 1) (by omega) h1
            rw [Nat.sub_self] at hLlen
            have hr_gt : i < subEnd toks (i + 1) := by
              have := subEnd_eq_add_nodeCount R.formula (i + 1) h1
              have hpos := (R.formula.subformulas[i + 1]'(by
                rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos
              rw [this]; omega
            obtain ⟨hRlen, hReval⟩ := hPrev' (subEnd toks (i + 1)) hr_gt hr
            dsimp only [toks] at hRlen hReval
            simp only [htok, List.getD_cons_zero]
            rw [getD_eq_getElem _ _
              (by rw [List.length_zipWith, hLlen, hRlen, min_self]; exact t.isLt)]
            simp only [List.getElem_zipWith, LTLFormula.eval_or]
            have hL' := hLeval t
            have hR' := hReval t
            rw [Nat.sub_self] at hL'
            rw [getD_eq_getElem _ _ (by rw [hLlen]; exact t.isLt)] at hL'
            rw [getD_eq_getElem _ _ (by rw [hRlen]; exact t.isLt)] at hR'
            rw [hL', hR', hα, hβ]
          | since α β =>
            rw [hψ] at hch hpf_i; subst hpf_i
            obtain ⟨htok, h1, _, hr, hβ⟩ := hch
            have hr_gt : i < subEnd toks (i + 1) := by
              have := subEnd_eq_add_nodeCount R.formula (i + 1) h1
              have hpos := (R.formula.subformulas[i + 1]'(by
                rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos
              rw [this]; omega
            obtain ⟨_, hReval⟩ := hPrev' (subEnd toks (i + 1)) hr_gt hr
            simp only [htok, List.getD_cons_zero]
            rw [getD_eq_getElem _ _ (by simp [t.isLt])]
            simp only [List.getElem_map, List.getElem_range]
            apply Bool.eq_iff_iff.mpr
            change ((List.range t.val).any fun j ↦
                (acc.getD (subEnd toks (i + 1) - (i + 1)) []).getD j false) = true ↔
              β.past.eval w t = true
            simp only [List.any_eq_true, List.mem_range, LTLFormula.eval_past_eq_true]
            constructor
            · rintro ⟨j, hjt, hjok⟩
              have hjw : j < w.length := hjt.trans t.isLt
              refine ⟨⟨j, hjw⟩, hjt, ?_⟩
              have := hReval ⟨j, hjw⟩; rw [hβ] at this; exact this.symm.trans hjok
            · rintro ⟨j, hjt, hβj⟩
              refine ⟨j.val, hjt, ?_⟩
              have := hReval j; rw [hβ] at this; exact this.trans hβj
          | untilOp α β =>
            rw [hψ] at hch hpf_i; subst hpf_i
            obtain ⟨htok, h1, _, hr, hβ⟩ := hch
            have hr_gt : i < subEnd toks (i + 1) := by
              have := subEnd_eq_add_nodeCount R.formula (i + 1) h1
              have hpos := (R.formula.subformulas[i + 1]'(by
                rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos
              rw [this]; omega
            obtain ⟨_, hReval⟩ := hPrev' (subEnd toks (i + 1)) hr_gt hr
            simp only [htok, List.getD_cons_zero]
            rw [getD_eq_getElem _ _ (by simp [t.isLt])]
            simp only [List.getElem_map, List.getElem_range]
            apply Bool.eq_iff_iff.mpr
            change ((List.range w.length).any fun j ↦
                decide (t.val < j) &&
                  (acc.getD (subEnd toks (i + 1) - (i + 1)) []).getD j false) = true ↔
              β.future.eval w t = true
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
              LTLFormula.eval_future_eq_true]
            constructor
            · rintro ⟨j, hjw, htj, hjok⟩
              refine ⟨⟨j, hjw⟩, htj, ?_⟩
              have := hReval ⟨j, hjw⟩; rw [hβ] at this; exact this.symm.trans hjok
            · rintro ⟨j, htj, hβj⟩
              refine ⟨j.val, j.isLt, htj, ?_⟩
              have := hReval j; rw [hβ] at this; exact this.trans hβj
      refine ⟨hRow.1, fun off hoff ↦ ?_⟩
      cases off with
      | zero =>
        simpa [i, show m - (k + 1) + 0 = m - 1 - k by omega] using hRow.2
      | succ off =>
        have hsucc : (evalPFStep ((toks, R.alphSize), w) acc (toks[i]'(by rw [hm]; omega), i)).getD
            (off + 1) [] = acc.getD off [] := by
          unfold evalPFStep; simp
        rw [hsucc]
        have heq : m - (k + 1) + (off + 1) = m - k + off := by omega
        simpa [heq] using hPrev off (by omega)
  have hFull := hInv m le_rfl
  have htake : toks.zipIdx.reverse.take m = toks.zipIdx.reverse :=
    List.take_of_length_le hrev_len.le
  simp only [htake] at hFull
  simpa [evalPFTable, toks, m] using hFull

/-! ### Polynomial-Time Verifiers and `NP` Membership -/

private theorem polyTime_isPastOnlyTokens :
    ComputableInPolyTime isPastOnlyTokens (encList encLTLToken) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encList encLTLToken)
  have hzi := pt_comp (ComputableInPolyTime.zipIdx encLTLToken) hid fun _ ↦ rfl
  have hx := ComputableInPolyTime.id'
    (encIn := encPair (encList encLTLToken) (encPair encLTLToken encUnary))
  have hkind : ComputableInPolyTime
      (fun x : List (LTLFormula.Kind × ℕ) × ((LTLFormula.Kind × ℕ) × ℕ) ↦ x.2.1.1.toNat)
      (encPair (encList encLTLToken) (encPair encLTLToken encUnary)) encUnary :=
    hx.snd'.fst'.fst'.of_enc_eq fun _ ↦ rfl
  have hi1 := pt_comp ComputableInPolyTime.unary_add
    (hx.snd'.snd'.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have hnext := ComputableInPolyTime.listGetDWithInput hx.fst' hi1 (LTLFormula.Kind.bot, 0)
  have hnextKind : ComputableInPolyTime
      (fun x : List (LTLFormula.Kind × ℕ) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        (x.1.getD (x.2.2 + 1) (.bot, 0)).1.toNat)
      (encPair (encList encLTLToken) (encPair encLTLToken encUnary)) encUnary :=
    hnext.fst'.of_enc_eq fun _ ↦ rfl
  have htest := pt_comp
    (ComputableInPolyTime.of_finite
      (encIn := encPair encBool (encPair encBool encBool)) (encOut := encBool)
      fun b : Bool × Bool × Bool ↦ !b.1 && (!b.2.1 || b.2.2))
    ((pt_eq hkind (ComputableInPolyTime.const 7)).prod
      ((pt_eq hkind (ComputableInPolyTime.const 6)).prod
        (pt_eq hnextKind (ComputableInPolyTime.const 0)))) fun _ ↦ rfl
  exact (ComputableInPolyTime.allWithInput
    (test := fun (toks : List (LTLFormula.Kind × ℕ)) (q : (LTLFormula.Kind × ℕ) × ℕ) ↦
      !decide (q.1.1.toNat = 7) &&
        (!decide (q.1.1.toNat = 6) || decide ((toks.getD (q.2 + 1) (.bot, 0)).1.toNat = 0)))
    hzi htest).of_enc_eq fun toks ↦ by
      congr 1; unfold isPastOnlyTokens; congr 1; funext q
      have h1 : (q.1.1.toNat = 7) ↔ (q.1.1 = .untilOp) := by cases q.1.1 <;> decide
      have h2 : (q.1.1.toNat = 6) ↔ (q.1.1 = .since) := by cases q.1.1 <;> decide
      have h3 : ((toks.getD (q.2 + 1) (.bot, 0)).1.toNat = 0) ↔
          ((toks.getD (q.2 + 1) (.bot, 0)).1 = .top) := by
        cases (toks.getD (q.2 + 1) (.bot, 0)).1 <;> decide
      rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2, decide_eq_decide.mpr h3]

private theorem polyTime_isFutureOnlyTokens :
    ComputableInPolyTime isFutureOnlyTokens (encList encLTLToken) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encList encLTLToken)
  have hzi := pt_comp (ComputableInPolyTime.zipIdx encLTLToken) hid fun _ ↦ rfl
  have hx := ComputableInPolyTime.id'
    (encIn := encPair (encList encLTLToken) (encPair encLTLToken encUnary))
  have hkind : ComputableInPolyTime
      (fun x : List (LTLFormula.Kind × ℕ) × ((LTLFormula.Kind × ℕ) × ℕ) ↦ x.2.1.1.toNat)
      (encPair (encList encLTLToken) (encPair encLTLToken encUnary)) encUnary :=
    hx.snd'.fst'.fst'.of_enc_eq fun _ ↦ rfl
  have hi1 := pt_comp ComputableInPolyTime.unary_add
    (hx.snd'.snd'.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have hnext := ComputableInPolyTime.listGetDWithInput hx.fst' hi1 (LTLFormula.Kind.bot, 0)
  have hnextKind : ComputableInPolyTime
      (fun x : List (LTLFormula.Kind × ℕ) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        (x.1.getD (x.2.2 + 1) (.bot, 0)).1.toNat)
      (encPair (encList encLTLToken) (encPair encLTLToken encUnary)) encUnary :=
    hnext.fst'.of_enc_eq fun _ ↦ rfl
  have htest := pt_comp
    (ComputableInPolyTime.of_finite
      (encIn := encPair encBool (encPair encBool encBool)) (encOut := encBool)
      fun b : Bool × Bool × Bool ↦ !b.1 && (!b.2.1 || b.2.2))
    ((pt_eq hkind (ComputableInPolyTime.const 6)).prod
      ((pt_eq hkind (ComputableInPolyTime.const 7)).prod
        (pt_eq hnextKind (ComputableInPolyTime.const 0)))) fun _ ↦ rfl
  exact (ComputableInPolyTime.allWithInput
    (test := fun (toks : List (LTLFormula.Kind × ℕ)) (q : (LTLFormula.Kind × ℕ) × ℕ) ↦
      !decide (q.1.1.toNat = 6) &&
        (!decide (q.1.1.toNat = 7) || decide ((toks.getD (q.2 + 1) (.bot, 0)).1.toNat = 0)))
    hzi htest).of_enc_eq fun toks ↦ by
      congr 1; unfold isFutureOnlyTokens; congr 1; funext q
      have h1 : (q.1.1.toNat = 6) ↔ (q.1.1 = .since) := by cases q.1.1 <;> decide
      have h2 : (q.1.1.toNat = 7) ↔ (q.1.1 = .untilOp) := by cases q.1.1 <;> decide
      have h3 : ((toks.getD (q.2 + 1) (.bot, 0)).1.toNat = 0) ↔
          ((toks.getD (q.2 + 1) (.bot, 0)).1 = .top) := by
        cases (toks.getD (q.2 + 1) (.bot, 0)).1 <;> decide
      rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2, decide_eq_decide.mpr h3]

private theorem polyTime_decodeWord :
    ComputableInPolyTime (fun p : LTLRecognizer × List Bool ↦ decodeWord p.1 p.2)
      (encPair encLTL encBits) (encList encUnary) := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encLTL encBits)
  have hm := pt_comp (ComputableInPolyTime.length_list encLTLToken)
    (pt_comp polyTime_ltl_tokens hid.fst' fun _ ↦ rfl) fun _ ↦ rfl
  have hL := pt_comp ComputableInPolyTime.unary_add (hm.prod (ComputableInPolyTime.const 1))
    fun _ ↦ rfl
  have hrngL := pt_comp ComputableInPolyTime.range hL fun _ ↦ rfl
  have hbitL := ComputableInPolyTime.bitsGetDWithInput
    (ComputableInPolyTime.fst (encPair encLTL encBits) encUnary |>.snd')
    (ComputableInPolyTime.snd (encPair encLTL encBits) encUnary) false
  have hlen := pt_comp (ComputableInPolyTime.length_list encUnary)
    (ComputableInPolyTime.filterWithInput
      (test := fun (p : LTLRecognizer × List Bool) (i : ℕ) ↦ p.2.getD i false)
      hrngL hbitL) fun _ ↦ rfl
  have hrngN := pt_comp ComputableInPolyTime.range hlen fun _ ↦ rfl
  have ht := ComputableInPolyTime.id' (encIn := encPair (encPair encLTL encBits) encUnary)
  have hAt := pt_comp polyTime_ltl_unpack.fst' ht.fst'.fst' fun _ ↦ rfl
  have hrngA := pt_comp ComputableInPolyTime.range hAt fun _ ↦ rfl
  have ha := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encLTL encBits) encUnary) encUnary)
  have hLa := pt_comp hL ha.fst'.fst' fun _ ↦ rfl
  have hAa := pt_comp polyTime_ltl_unpack.fst' ha.fst'.fst'.fst' fun _ ↦ rfl
  have hta := pt_comp ComputableInPolyTime.unary_mul (ha.fst'.snd'.prod hAa) fun _ ↦ rfl
  have hoff := pt_comp ComputableInPolyTime.unary_add
    ((pt_comp ComputableInPolyTime.unary_add (hLa.prod hta) fun _ ↦ rfl).prod ha.snd') fun _ ↦ rfl
  have hbitA := ComputableInPolyTime.bitsGetDWithInput ha.fst'.fst'.snd' hoff false
  have hfltA := ComputableInPolyTime.filterWithInput
    (test := fun (x : (LTLRecognizer × List Bool) × ℕ) (a : ℕ) ↦
      x.1.2.getD (x.1.1.formula.tokens.length + 1 + x.2 * x.1.1.alphSize + a) false)
    hrngA hbitA
  have hletter := ComputableInPolyTime.listGetDWithInput hfltA (ComputableInPolyTime.const 0) 0
  exact (ComputableInPolyTime.mapWithInput
    (f := fun (p : LTLRecognizer × List Bool) (t : ℕ) ↦
      ((List.range p.1.alphSize).filter fun a ↦
        p.2.getD (p.1.formula.tokens.length + 1 + t * p.1.alphSize + a) false).getD 0 0)
    hrngN hletter).of_enc_eq fun p ↦ by
      congr 1; unfold decodeWord; dsimp only; congr 1; funext t
      cases ((List.range p.1.alphSize).filter fun a ↦
        p.2.getD (p.1.formula.tokens.length + 1 + t * p.1.alphSize + a) false) <;> rfl

private theorem list_zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ)
    (l₁ : List α) (l₂ : List β) :
    List.zipWith f l₁ l₂ = (l₁.zip l₂).map fun p ↦ f p.1 p.2 := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    cases l₂ with
    | nil => simp
    | cons b bs => simp [ih bs]

private abbrev PFPar := (List (LTLFormula.Kind × ℕ) × ℕ) × List ℕ
private abbrev encPFPar : PFPar ↪ List Bool :=
  encPair (encPair (encList encLTLToken) encUnary) (encList encUnary)

private theorem polyTime_evalPFStep :
    ComputableInPolyTime
      (fun q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        evalPFStep q.1.1 q.1.2 q.2)
      (encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary))
      (encList encBits) := by
  have hid := ComputableInPolyTime.id'
    (encIn := encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary))
  have htoks := hid.fst'.fst'.fst'.fst'
  have hA := hid.fst'.fst'.fst'.snd'
  have hw := hid.fst'.fst'.snd'
  have hacc := hid.fst'.snd'
  have hkind : ComputableInPolyTime
      (fun q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦ q.2.1.1.toNat)
      (encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary)) encUnary :=
    hid.snd'.fst'.fst'.of_enc_eq fun _ ↦ rfl
  have hc := hid.snd'.fst'.snd'
  have hi := hid.snd'.snd'
  have hn := pt_comp (ComputableInPolyTime.length_list encUnary) hw fun _ ↦ rfl
  have hi1 := pt_comp ComputableInPolyTime.unary_add (hi.prod (ComputableInPolyTime.const 1))
    fun _ ↦ rfl
  have hr := pt_comp polyTime_subEnd (htoks.prod hi1) fun _ ↦ rfl
  have hoffR := pt_comp ComputableInPolyTime.unary_sub (hr.prod hi1) fun _ ↦ rfl
  have hrowL := ComputableInPolyTime.listGetDWithInput hacc (ComputableInPolyTime.const 0)
    ([] : List Bool)
  have hrowR := ComputableInPolyTime.listGetDWithInput hacc hoffR ([] : List Bool)
  -- `.top` and `.bot`
  have htop := pt_comp (ComputableInPolyTime.bitsReplicate true) hn fun _ ↦ rfl
  have hbot := pt_comp (ComputableInPolyTime.bitsReplicate false) hn fun _ ↦ rfl
  -- `.atom c`
  have hatom : ComputableInPolyTime
      (fun q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        q.1.1.2.map fun a ↦ decide (a = min (q.1.1.1.2 + 1) q.2.1.2))
      (encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary)) encBits := by
    have hq := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair encPFPar (encList encBits))
        (encPair encLTLToken encUnary)) encUnary)
    have hA1 := pt_comp ComputableInPolyTime.unary_add
      ((pt_comp hA hq.fst' fun _ ↦ rfl).prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
    have hmin := ComputableInPolyTime.binary_min_unary' hA1 (pt_comp hc hq.fst' fun _ ↦ rfl)
    have hbit := pt_eq hq.snd' hmin
    exact pt_comp ComputableInPolyTime.listToBits
      (ComputableInPolyTime.mapWithInput
        (f := fun (q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ)) (a : ℕ) ↦
          decide (a = min (q.1.1.1.2 + 1) q.2.1.2)) hw hbit) fun _ ↦ rfl
  -- `.neg`
  have hneg : ComputableInPolyTime
      (fun q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        (q.1.2.getD 0 []).map (!·))
      (encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary)) encBits := by
    have hLlist := pt_comp ComputableInPolyTime.bitsToList hrowL fun _ ↦ rfl
    exact pt_comp ComputableInPolyTime.listToBits
      (ComputableInPolyTime.mapWithInput
        (f := fun (_ : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ)) (b : Bool) ↦ !b)
        hLlist (pt_comp ComputableInPolyTime.bool_not (ComputableInPolyTime.snd _ _) fun _ ↦ rfl))
      fun _ ↦ rfl
  -- `.and` and `.or`
  have hzipLR := pt_comp (ComputableInPolyTime.zip encBool encBool)
    ((pt_comp ComputableInPolyTime.bitsToList hrowL fun _ ↦ rfl).prod
      (pt_comp ComputableInPolyTime.bitsToList hrowR fun _ ↦ rfl)) fun _ ↦ rfl
  have hand : ComputableInPolyTime
      (fun q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        List.zipWith (· && ·) (q.1.2.getD 0 [])
          (q.1.2.getD (subEnd q.1.1.1.1 (q.2.2 + 1) - (q.2.2 + 1)) []))
      (encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary)) encBits := by
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (_ : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ)) (b : Bool × Bool) ↦
        b.1 && b.2) hzipLR
      (pt_comp (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
        (encOut := encBool) fun b : Bool × Bool ↦ b.1 && b.2)
        (ComputableInPolyTime.snd _ _) fun _ ↦ rfl)
    exact (pt_comp ComputableInPolyTime.listToBits hmap fun _ ↦ rfl).of_enc_eq fun q ↦ by
      congr 1; exact list_zipWith_eq_map_zip (· && ·) _ _
  have hor : ComputableInPolyTime
      (fun q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        List.zipWith (· || ·) (q.1.2.getD 0 [])
          (q.1.2.getD (subEnd q.1.1.1.1 (q.2.2 + 1) - (q.2.2 + 1)) []))
      (encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary)) encBits := by
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (_ : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ)) (b : Bool × Bool) ↦
        b.1 || b.2) hzipLR
      (pt_comp (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
        (encOut := encBool) fun b : Bool × Bool ↦ b.1 || b.2)
        (ComputableInPolyTime.snd _ _) fun _ ↦ rfl)
    exact (pt_comp ComputableInPolyTime.listToBits hmap fun _ ↦ rfl).of_enc_eq fun q ↦ by
      congr 1; exact list_zipWith_eq_map_zip (· || ·) _ _
  -- `.since` (for `P`-only: `(List.range n).map fun t ↦ (List.range t).any ...`)
  have hrngN := pt_comp ComputableInPolyTime.range hn fun _ ↦ rfl
  have hsince : ComputableInPolyTime
      (fun q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        (List.range q.1.1.2.length).map fun t ↦
          (List.range t).any fun j ↦
            (q.1.2.getD (subEnd q.1.1.1.1 (q.2.2 + 1) - (q.2.2 + 1)) []).getD j false)
      (encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary)) encBits := by
    have ht := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair encPFPar (encList encBits))
        (encPair encLTLToken encUnary)) encUnary)
    have hrngT := pt_comp ComputableInPolyTime.range ht.snd' fun _ ↦ rfl
    have hj := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair (encPair encPFPar (encList encBits))
        (encPair encLTLToken encUnary)) encUnary) encUnary)
    have hbit := ComputableInPolyTime.bitsGetDWithInput
      (pt_comp hrowR hj.fst'.fst' fun _ ↦ rfl) hj.snd' false
    have hany := ComputableInPolyTime.anyWithInput
      (test := fun (x : ((PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ)) × ℕ) (j : ℕ) ↦
        (x.1.1.2.getD (subEnd x.1.1.1.1.1 (x.1.2.2 + 1) - (x.1.2.2 + 1)) []).getD j false)
      hrngT hbit
    exact pt_comp ComputableInPolyTime.listToBits
      (ComputableInPolyTime.mapWithInput
        (f := fun (q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ)) (t : ℕ) ↦
          (List.range t).any fun j ↦
            (q.1.2.getD (subEnd q.1.1.1.1 (q.2.2 + 1) - (q.2.2 + 1)) []).getD j false)
        hrngN hany) fun _ ↦ rfl
  -- `.untilOp` (for `F`-only)
  have huntil : ComputableInPolyTime
      (fun q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        (List.range q.1.1.2.length).map fun t ↦
          (List.range q.1.1.2.length).any fun j ↦
            decide (t < j) &&
              (q.1.2.getD (subEnd q.1.1.1.1 (q.2.2 + 1) - (q.2.2 + 1)) []).getD j false)
      (encPair (encPair encPFPar (encList encBits)) (encPair encLTLToken encUnary)) encBits := by
    have ht := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair encPFPar (encList encBits))
        (encPair encLTLToken encUnary)) encUnary)
    have hrngN' := pt_comp hrngN ht.fst' fun _ ↦ rfl
    have hj := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair (encPair encPFPar (encList encBits))
        (encPair encLTLToken encUnary)) encUnary) encUnary)
    have hlt := pt_lt hj.fst'.snd' hj.snd'
    have hbit := ComputableInPolyTime.bitsGetDWithInput
      (pt_comp hrowR hj.fst'.fst' fun _ ↦ rfl) hj.snd' false
    have hany := ComputableInPolyTime.anyWithInput
      (test := fun (x : ((PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ)) × ℕ) (j : ℕ) ↦
        decide (x.2 < j) &&
          (x.1.1.2.getD (subEnd x.1.1.1.1.1 (x.1.2.2 + 1) - (x.1.2.2 + 1)) []).getD j false)
      hrngN' (pt_and hlt hbit)
    exact pt_comp ComputableInPolyTime.listToBits
      (ComputableInPolyTime.mapWithInput
        (f := fun (q : (PFPar × List (List Bool)) × ((LTLFormula.Kind × ℕ) × ℕ)) (t : ℕ) ↦
          (List.range q.1.1.2.length).any fun j ↦
            decide (t < j) &&
              (q.1.2.getD (subEnd q.1.1.1.1 (q.2.2 + 1) - (q.2.2 + 1)) []).getD j false)
        hrngN hany) fun _ ↦ rfl
  have hrow :=
    ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 0)) htop
    (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 1)) hbot
    (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 2)) hatom
    (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 3)) hand
    (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 4)) hor
    (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 5)) hneg
    (ComputableInPolyTime.ite' (pt_eq hkind (ComputableInPolyTime.const 6)) hsince huntil))))))
  exact (pt_comp (ComputableInPolyTime.cons encBits) (hrow.prod hacc) fun _ ↦ rfl).of_enc_eq
    fun q ↦ by
      congr 1; unfold evalPFStep; dsimp only; cases q.2.1.1 <;> simp

private theorem polyTime_evalPFTable :
    ComputableInPolyTime (fun p : LTLRecognizer × List ℕ ↦ evalPFTable p.1 p.2)
      (encPair encLTL (encList encUnary)) (encList encBits) := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encLTL (encList encUnary))
  have htoks := pt_comp polyTime_ltl_tokens hid.fst' fun _ ↦ rfl
  have hA := pt_comp polyTime_ltl_unpack.fst' hid.fst' fun _ ↦ rfl
  have hpar := (htoks.prod hA).prod hid.snd'
  have hrev := pt_comp (ComputableInPolyTime.listReverse (encPair encLTLToken encUnary))
    (pt_comp (ComputableInPolyTime.zipIdx encLTLToken) htoks fun _ ↦ rfl) fun _ ↦ rfl
  refine ComputableInPolyTime.foldlWith
    (par := fun p : LTLRecognizer × List ℕ ↦ ((p.1.formula.tokens, p.1.alphSize), p.2))
    (list := fun p : LTLRecognizer × List ℕ ↦ p.1.formula.tokens.zipIdx.reverse)
    (init := fun _ ↦ ([] : List (List Bool)))
    (step := evalPFStep)
    hpar hrev (ComputableInPolyTime.const ([] : List (List Bool))) polyTime_evalPFStep
    (B := fun p : LTLRecognizer × List ℕ ↦
      p.1.formula.tokens.length * (2 * p.2.length + 1))
    (PolyBounded.of_forall_le 4 2 fun p ↦ by
      have hm : p.1.formula.tokens.length ≤ (encLTL p.1).length := by
        rw [LTLFormula.length_tokens]; exact nodeCount_le_ltlSize p.1
      have hw : p.2.length ≤ (encList encUnary p.2).length := length_le_length_encList _ _
      simp only [length_encPair]
      nlinarith)
    fun p k _ ↦ ?_
  have hrows : ∀ (l : List ((LTLFormula.Kind × ℕ) × ℕ)) (acc : List (List Bool)),
      (∀ r ∈ acc, r.length ≤ p.2.length) →
      (l.foldl (evalPFStep ((p.1.formula.tokens, p.1.alphSize), p.2)) acc).length =
        acc.length + l.length ∧
      ∀ r ∈ l.foldl (evalPFStep ((p.1.formula.tokens, p.1.alphSize), p.2)) acc,
        r.length ≤ p.2.length := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨by simp, hacc⟩
    | cons q qs ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.length_cons]
      have hrow_len : ∀ r ∈ evalPFStep ((p.1.formula.tokens, p.1.alphSize), p.2) acc q,
          r.length ≤ p.2.length := by
        intro r hr
        unfold evalPFStep at hr
        dsimp only at hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · cases q.1.1 with
          | top | bot | atom | since | untilOp => simp
          | neg =>
            simp only [List.length_map]
            by_cases h0 : 0 < acc.length
            · rw [getD_eq_getElem _ _ h0]; exact hacc _ (List.getElem_mem h0)
            · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h0)]
          | and | or =>
            simp only [List.length_zipWith]
            by_cases h0 : 0 < acc.length
            · rw [getD_eq_getElem _ _ h0]
              exact (Nat.min_le_left _ _).trans (hacc _ (List.getElem_mem h0))
            · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h0)]
        · exact hacc r hmem
      have h1 := ih _ hrow_len
      exact ⟨by rw [h1.1]; simp [evalPFStep]; omega, h1.2⟩
  obtain ⟨hlen, hmem⟩ := hrows (p.1.formula.tokens.zipIdx.reverse.take k) [] (by simp)
  have hEnc := length_encList_le encBits _ (b := p.2.length) fun r hr ↦ by
    simpa [encBits_apply] using hmem r hr
  exact hEnc.trans (Nat.mul_le_mul_right _ (by simp [hlen]))

private theorem polyTime_pfVerifier (isPast : Bool) :
    ComputableInPolyTime (fun p : LTLRecognizer × List Bool ↦
      if isPast then pastLTLVerifier p else futureLTLVerifier p)
      (encPair encLTL encBits) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encLTL encBits)
  have halph := pt_comp polyTime_ltl_unpack.fst' hid.fst' fun _ ↦ rfl
  have hpos := pt_comp polyTime_ltl_unpack.snd'.fst' hid.fst' fun _ ↦ rfl
  have htoks := pt_comp polyTime_ltl_tokens hid.fst' fun _ ↦ rfl
  have hw := polyTime_decodeWord
  have htbl := pt_comp polyTime_evalPFTable (hid.fst'.prod hw) fun _ ↦ rfl
  have hrow0 := ComputableInPolyTime.listGetDWithInput htbl (ComputableInPolyTime.const 0)
    ([] : List Bool)
  have hwlen := pt_comp (ComputableInPolyTime.length_list encUnary) hw fun _ ↦ rfl
  have hwlast := pt_comp ComputableInPolyTime.unary_sub
    (hwlen.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have h1 := pt_lt (ComputableInPolyTime.const 0) halph
  have h3 := pt_lt (ComputableInPolyTime.const 0) hwlen
  have hb0 := ComputableInPolyTime.bitsGetDWithInput hrow0 (ComputableInPolyTime.const 0) false
  have hbL := ComputableInPolyTime.bitsGetDWithInput hrow0 hwlast false
  have h4 := ComputableInPolyTime.ite' (pt_eq hpos (ComputableInPolyTime.const OutputPos.first))
    hb0 hbL
  cases isPast with
  | true =>
    have h2 := pt_comp polyTime_isPastOnlyTokens htoks fun _ ↦ rfl
    exact (pt_and (pt_and (pt_and h1 h2) h3) h4).of_enc_eq fun p ↦ by
      congr 1; unfold pastLTLVerifier; dsimp only; cases p.1.outputPos <;> rfl
  | false =>
    have h2 := pt_comp polyTime_isFutureOnlyTokens htoks fun _ ↦ rfl
    exact (pt_and (pt_and (pt_and h1 h2) h3) h4).of_enc_eq fun p ↦ by
      congr 1; unfold futureLTLVerifier; dsimp only; cases p.1.outputPos <;> rfl

private theorem alphSize_le_ltlSize (R : LTLRecognizer) : R.alphSize ≤ ltlSize R := by
  change R.alphSize ≤ (encPair encUnary (encPair encOutputPos encLTLFormula)
    (R.alphSize, (R.outputPos, R.formula))).length
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- Non-emptiness of `P`-only LTL recognizers is in `NP` (Sistla & Clarke 1985; used in
Corollary 13 of `arXiv:2510.19315v3`). -/
theorem pastLTLNonEmpty_mem_NP : PastLTLNonEmpty ∈ Cslib.Complexity.NP encLTL := by
  rw [mem_NP]
  refine ⟨(Polynomial.X + 1) ^ 2, pastLTLVerifier, polyTime_pfVerifier true, ?_⟩
  refine IsVerifier.of_padding (fun R u _ hV ↦ ?_) (fun R hR ↦ ?_)
  · simp only [pastLTLVerifier, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨halph, hpastTok⟩, hlen_pos⟩, hbit⟩ := hV
    have hpast : R.formula.IsPastOnly := (isPastOnlyTokens_eq_true R.formula).mp hpastTok
    set w := decodeWord R u
    have hwA : ∀ a ∈ w, a < R.alphSize := by
      intro a ha
      simp only [w, decodeWord, List.mem_map] at ha
      obtain ⟨t, _, rfl⟩ := ha
      cases hflt : (List.range R.alphSize).filter
          (fun c ↦ u.getD (R.formula.tokens.length + 1 + t * R.alphSize + c) false) with
      | nil => simpa using halph
      | cons c cs =>
        have hc : c ∈ (List.range R.alphSize).filter
            (fun c ↦ u.getD (R.formula.tokens.length + 1 + t * R.alphSize + c) false) := by
          rw [hflt]; exact List.mem_cons_self
        exact List.mem_range.mp (List.mem_filter.mp hc).1
    have hfinW : ∃ wFin : List (Fin R.alphSize), wFin.map Fin.val = w := by
      refine ⟨(List.finRange w.length).map fun i ↦
        ⟨w[i.val]'i.isLt, hwA _ (List.getElem_mem _)⟩, ?_⟩
      apply List.ext_getElem (by simp)
      intro i h1 _; simp
    obtain ⟨wFin, hwFin⟩ := hfinW
    have hwFin_len : wFin.length = w.length := by rw [← List.length_map Fin.val, hwFin]
    have htbl := evalPFTable_correct R w hwA (Or.inl hpast)
    have h0 := (htbl.2 0 R.formula.nodeCount_pos).2
    simp only [R.formula.head_subformulas] at h0
    refine ⟨halph, hpast, wFin, hwFin_len.symm ▸ hlen_pos, ?_⟩
    have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
        a.val = b.val → R.formula.eval l₁ a = R.formula.eval l₂ b := by
      rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
    cases hOp : R.outputPos with
    | first =>
      simp only [hOp] at hbit
      rw [hcongr hwFin _ ⟨0, hlen_pos⟩ (by simp)]
      exact (h0 ⟨0, hlen_pos⟩).symm.trans hbit
    | last =>
      simp only [hOp] at hbit
      have hlast : w.length - 1 < w.length := Nat.sub_lt hlen_pos Nat.one_pos
      rw [hcongr hwFin _ ⟨w.length - 1, hlast⟩ (by simp [hwFin_len])]
      exact (h0 ⟨w.length - 1, hlast⟩).symm.trans hbit
  · obtain ⟨halph, hpast, hne⟩ := hR
    obtain ⟨w, ⟨hw_pos, hw_eval⟩, hw_le⟩ := pastLTL_shortest_word_le R hpast hne
    refine ⟨encodeWordWitness R w, ?_, fun k ↦ ?_⟩
    · rw [length_encodeWordWitness, LTLFormula.length_tokens]
      have hm := nodeCount_le_ltlSize R
      have hA := alphSize_le_ltlSize R
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      change (R.formula.nodeCount + 1) * (R.alphSize + 1) ≤ (ltlSize R + 1) ^ 2
      nlinarith
    · simp only [pastLTLVerifier, Bool.and_eq_true, decide_eq_true_eq]
      rw [decodeWord_encodeWordWitness_pad R w (by rw [LTLFormula.length_tokens]; exact hw_le) k]
      have hwA : ∀ a ∈ w.map Fin.val, a < R.alphSize := by
        intro a ha; obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha; exact c.isLt
      have htbl := evalPFTable_correct R (w.map Fin.val) hwA (Or.inl hpast)
      have h0 := (htbl.2 0 R.formula.nodeCount_pos).2
      simp only [R.formula.head_subformulas] at h0
      refine ⟨⟨⟨halph, (isPastOnlyTokens_eq_true R.formula).mpr hpast⟩, by simpa using hw_pos⟩, ?_⟩
      cases hOp : R.outputPos with
      | first =>
        have h := h0 ((R.outputPos.index w.length hw_pos).cast (List.length_map _).symm)
        simpa [hOp] using h.trans hw_eval
      | last =>
        have h := h0 ((R.outputPos.index w.length hw_pos).cast (List.length_map _).symm)
        simpa [hOp] using h.trans hw_eval

/-- Non-emptiness of `F`-only LTL recognizers is in `NP` (Sistla & Clarke 1985; used in
Corollary 13 of `arXiv:2510.19315v3`). -/
theorem futureLTLNonEmpty_mem_NP : FutureLTLNonEmpty ∈ Cslib.Complexity.NP encLTL := by
  rw [mem_NP]
  refine ⟨(Polynomial.X + 1) ^ 2, futureLTLVerifier, polyTime_pfVerifier false, ?_⟩
  refine IsVerifier.of_padding (fun R u _ hV ↦ ?_) (fun R hR ↦ ?_)
  · simp only [futureLTLVerifier, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨halph, hfutTok⟩, hlen_pos⟩, hbit⟩ := hV
    have hfut : R.formula.IsFutureOnly := (isFutureOnlyTokens_eq_true R.formula).mp hfutTok
    set w := decodeWord R u
    have hwA : ∀ a ∈ w, a < R.alphSize := by
      intro a ha
      simp only [w, decodeWord, List.mem_map] at ha
      obtain ⟨t, _, rfl⟩ := ha
      cases hflt : (List.range R.alphSize).filter
          (fun c ↦ u.getD (R.formula.tokens.length + 1 + t * R.alphSize + c) false) with
      | nil => simpa using halph
      | cons c cs =>
        have hc : c ∈ (List.range R.alphSize).filter
            (fun c ↦ u.getD (R.formula.tokens.length + 1 + t * R.alphSize + c) false) := by
          rw [hflt]; exact List.mem_cons_self
        exact List.mem_range.mp (List.mem_filter.mp hc).1
    have hfinW : ∃ wFin : List (Fin R.alphSize), wFin.map Fin.val = w := by
      refine ⟨(List.finRange w.length).map fun i ↦
        ⟨w[i.val]'i.isLt, hwA _ (List.getElem_mem _)⟩, ?_⟩
      apply List.ext_getElem (by simp)
      intro i h1 _; simp
    obtain ⟨wFin, hwFin⟩ := hfinW
    have hwFin_len : wFin.length = w.length := by rw [← List.length_map Fin.val, hwFin]
    have htbl := evalPFTable_correct R w hwA (Or.inr hfut)
    have h0 := (htbl.2 0 R.formula.nodeCount_pos).2
    simp only [R.formula.head_subformulas] at h0
    refine ⟨halph, hfut, wFin, hwFin_len.symm ▸ hlen_pos, ?_⟩
    have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
        a.val = b.val → R.formula.eval l₁ a = R.formula.eval l₂ b := by
      rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
    cases hOp : R.outputPos with
    | first =>
      simp only [hOp] at hbit
      rw [hcongr hwFin _ ⟨0, hlen_pos⟩ (by simp)]
      exact (h0 ⟨0, hlen_pos⟩).symm.trans hbit
    | last =>
      simp only [hOp] at hbit
      have hlast : w.length - 1 < w.length := Nat.sub_lt hlen_pos Nat.one_pos
      rw [hcongr hwFin _ ⟨w.length - 1, hlast⟩ (by simp [hwFin_len])]
      exact (h0 ⟨w.length - 1, hlast⟩).symm.trans hbit
  · obtain ⟨halph, hfut, hne⟩ := hR
    obtain ⟨w, ⟨hw_pos, hw_eval⟩, hw_le⟩ := futureLTL_shortest_word_le R hfut hne
    refine ⟨encodeWordWitness R w, ?_, fun k ↦ ?_⟩
    · rw [length_encodeWordWitness, LTLFormula.length_tokens]
      have hm := nodeCount_le_ltlSize R
      have hA := alphSize_le_ltlSize R
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      change (R.formula.nodeCount + 1) * (R.alphSize + 1) ≤ (ltlSize R + 1) ^ 2
      nlinarith
    · simp only [futureLTLVerifier, Bool.and_eq_true, decide_eq_true_eq]
      rw [decodeWord_encodeWordWitness_pad R w (by rw [LTLFormula.length_tokens]; exact hw_le) k]
      have hwA : ∀ a ∈ w.map Fin.val, a < R.alphSize := by
        intro a ha; obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha; exact c.isLt
      have htbl := evalPFTable_correct R (w.map Fin.val) hwA (Or.inr hfut)
      have h0 := (htbl.2 0 R.formula.nodeCount_pos).2
      simp only [R.formula.head_subformulas] at h0
      refine ⟨⟨⟨halph, (isFutureOnlyTokens_eq_true R.formula).mpr hfut⟩, by simpa using hw_pos⟩, ?_⟩
      cases hOp : R.outputPos with
      | first =>
        have h := h0 ((R.outputPos.index w.length hw_pos).cast (List.length_map _).symm)
        simpa [hOp] using h.trans hw_eval
      | last =>
        have h := h0 ((R.outputPos.index w.length hw_pos).cast (List.length_map _).symm)
        simpa [hOp] using h.trans hw_eval

end Papers.arxiv_2510_19315
