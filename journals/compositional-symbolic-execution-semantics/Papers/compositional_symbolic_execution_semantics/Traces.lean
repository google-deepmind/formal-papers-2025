module

/- Source paper attribution (adapted work):
Erik Voogd, Åsmund Aqissiaq Arild Kløvstad, Einar Broch Johnsen and Andrzej Wąsowski,
“Compositional symbolic execution semantics”, https://doi.org/10.1016/j.tcs.2025.115263.
Copyright © 2025 the authors. The article and Åsmund Kløvstad's accompanying Rocq development
(https://doi.org/10.5281/zenodo.14698419) are licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/) and provided without warranties.
This AI-assisted Lean 4 adaptation translates the development and documents discrepancies.
No endorsement by the original authors is implied. See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_semantics.Syntax
public import Papers.compositional_symbolic_execution_semantics.Utils

public section

namespace Papers.compositional_symbolic_execution_semantics

open Trace Trc Bexpr

/-- The final valuation of a trace, or `none` if an assertion fails. -/
@[expose] def denotFun : Trc → Valuation → Option Valuation
  | TSkip,v => some v
  | TAsgn x e,v => some (update v x (Aeval v e))
  | TAsrt b,v => bif Beval v b then some v else none
  | TSeq p q,v => optionBind (denotFun p v) (denotFun q)

/-- Compute the substitution and path condition of a trace in terms of its input. -/
@[expose] def traceDenotS : Trc → sub × Bexpr
  | TSkip => (idSub,BTrue)
  | TAsgn x e => (update idSub x e,BTrue)
  | TAsrt b => (idSub,b)
  | TSeq p q =>
    let (s,a) := traceDenotS p
    let (t,b) := traceDenotS q
    (composeSubs s t, BAnd a (Bapply s b))

/-- The expressions for the final variable values in terms of the initial values. -/
@[expose] def Sub (t : Trc) := (traceDenotS t).1
/-- The condition on the initial valuation under which all assertions in `t` succeed. -/
@[expose] def PC (t : Trc) := (traceDenotS t).2

/-- Inductive rules for the substitution computed by a trace. -/
inductive Sub_spec : Trc → sub → Prop where
  | Sub_spec_empty : Sub_spec TSkip idSub
  | Sub_spec_asrt (b) : Sub_spec (TAsrt b) idSub
  | Sub_spec_asgn (x e) : Sub_spec (TAsgn x e) (update idSub x e)
  | Sub_spec_seq (p q s t) : Sub_spec p s → Sub_spec q t → Sub_spec (TSeq p q) (composeSubs s t)

theorem Sub_spec_correct (t : Trc) (s : sub) : Sub t = s ↔ Sub_spec t s := by
  constructor
  · rintro rfl
    induction t with
    | TSeq p q i j => exact .Sub_spec_seq p q _ _ i j
    | _ => constructor
  · intro h
    induction h with
    | Sub_spec_seq p q s t _ _ i j => rw [← i,← j]; rfl
    | _ => rfl

theorem Sub_unit_l (t : Trc) : Sub (TSeq TSkip t) = Sub t := compose_subs_id _
theorem Sub_unit_r (t : Trc) : Sub (TSeq t TSkip) = Sub t := rfl

/-- Inductive rules for the path condition, accounting for earlier assignments. -/
inductive PC_spec : Trc → Bexpr → Prop where
  | PC_spec_empty : PC_spec TSkip BTrue
  | PC_spec_asrt (b) : PC_spec (TAsrt b) b
  | PC_spec_asgn (x e) : PC_spec (TAsgn x e) BTrue
  | PC_spec_seq (p q a b) : PC_spec p a → PC_spec q b →
    PC_spec (TSeq p q) (BAnd a (Bapply (Sub p) b))

theorem PC_spec_correct (t : Trc) (b : Bexpr) : PC t = b ↔ PC_spec t b := by
  constructor
  · rintro rfl
    induction t with
    | TSeq p q i j => exact .PC_spec_seq p q _ _ i j
    | _ => constructor
  · intro h
    induction h with
    | PC_spec_seq p q a b _ _ i j => rw [← i,← j]; rfl
    | _ => rfl

theorem not_none_monotone (v : Valuation) (p q : Trc) (h : denotFun (TSeq p q) v ≠ none) :
    denotFun p v ≠ none := by intro e; apply h; rw [denotFun,e]; rfl
theorem not_none_monotone' (v w : Valuation) (p q : Trc)
    (h : denotFun (TSeq p q) v ≠ none) (e : denotFun p v = some w) :
    denotFun q w ≠ none := by rw [denotFun,e] at h; exact h

theorem trace_sub_correct (t : Trc) (v : Valuation) (h : denotFun t v ≠ none) :
    denotFun t v = some (denotSub (Sub t) v) := by
  induction t generalizing v with
  | TSkip => rfl
  | TAsgn x e => exact congrArg some (asgn_sound' v x e).symm
  | TAsrt b => cases e : Beval v b <;> simp [denotFun,e,Sub,traceDenotS,denot_id_sub] at h ⊢
  | TSeq p q i j =>
    have a := i v (not_none_monotone _ _ _ h)
    have c := j _ (not_none_monotone' _ _ _ _ h a)
    rw [denotFun,a]
    change denotFun q _ = some (denotSub (composeSubs (Sub p) (Sub q)) v)
    rw [compose_sub_spec]; exact c

theorem trace_correspondence_aux (t : Trc) (v : Valuation) :
    denotFun t v ≠ none ↔ Beval v (PC t) = true := by
  induction t generalizing v with
  | TSkip | TAsgn => simp [denotFun,PC,traceDenotS,Beval]
  | TAsrt b => cases e : Beval v b <;> simp [denotFun,PC,traceDenotS,e]
  | TSeq p q i j =>
    change _ ↔ Beval v (BAnd (PC p) (Bapply (Sub p) (PC q))) = true
    rw [Beval,Bool.and_eq_true,← comp_subB,← i,← j]
    constructor
    · intro h
      have k := not_none_monotone _ _ _ h
      exact ⟨k,not_none_monotone' _ _ _ _ h (trace_sub_correct _ _ k)⟩
    · rintro ⟨h,k⟩
      rw [denotFun,trace_sub_correct _ _ h]; exact k

theorem trace_correspondence (t : Trc) (v w : Valuation) :
    denotFun t v = some w ↔ Beval v (PC t) = true ∧ denotSub (Sub t) v = w := by
  rw [← trace_correspondence_aux]
  constructor
  · intro h
    have k : denotFun t v ≠ none := by rw [h]; simp
    exact ⟨k,Option.some.inj ((trace_sub_correct _ _ k).symm.trans h)⟩
  · rintro ⟨k,rfl⟩; exact trace_sub_correct _ _ k

theorem trace_correspondence_none (t : Trc) (v : Valuation) :
    denotFun t v = none ↔ Beval v (PC t) = false := by
  simpa using not_congr (trace_correspondence_aux t v)

end Papers.compositional_symbolic_execution_semantics
