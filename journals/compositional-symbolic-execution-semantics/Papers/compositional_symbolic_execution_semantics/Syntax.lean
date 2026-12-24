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

public import Papers.compositional_symbolic_execution_semantics.Expr

public section

namespace Papers.compositional_symbolic_execution_semantics

namespace Trace
/-- Straight-line traces built from skip, assignments, assertions and sequencing. -/
inductive Trc where
  | TSkip
  | TAsgn (x : string) (e : Aexpr)
  | TAsrt (b : Bexpr)
  | TSeq (t1 t2 : Trc)
end Trace

namespace NonDet
/-- Nondeterministic programs that extend traces with choice and finite iteration. -/
inductive Prg where
  | PSkip
  | PAsgn (x : string) (e : Aexpr)
  | PAsrt (b : Bexpr)
  | PSeq (p1 p2 : Prg)
  | PChoice (p1 p2 : Prg)
  | PStar (p : Prg)

/-- Associativity of sequencing as equality of syntax trees, refuted in `Gap.lean`. -/
@[expose] def prgAssoc : Prop := ∀ p q r, Prg.PSeq p (.PSeq q r) = .PSeq (.PSeq p q) r
end NonDet
open NonDet
/-- Statements of the deterministic While language with conditionals and loops. -/
inductive Stmt where
  | Skip
  | Asgn (x : string) (e : Aexpr)
  | Seq (s1 s2 : Stmt)
  | If (b : Bexpr) (s1 s2 : Stmt)
  | While (b : Bexpr) (s : Stmt)

/-- Translate a While statement into a program using guarded choice and iteration. -/
@[expose] def encode : Stmt → Prg
  | .Skip => .PSkip
  | .Asgn x e => .PAsgn x e
  | .Seq s t => .PSeq (encode s) (encode t)
  | .If b s t => .PChoice (.PSeq (.PAsrt b) (encode s)) (.PSeq (.PAsrt (.BNot b)) (encode t))
  | .While b s => .PSeq (.PStar (.PSeq (.PAsrt b) (encode s))) (.PAsrt (.BNot b))

end Papers.compositional_symbolic_execution_semantics
