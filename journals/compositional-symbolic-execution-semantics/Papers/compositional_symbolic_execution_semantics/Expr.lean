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


public section

namespace Papers.compositional_symbolic_execution_semantics

/-- Variable names as byte strings, corresponding to strings in Rocq. -/
abbrev string := List UInt8

/-- Arithmetic expressions built from natural numbers, variables and addition. -/
inductive Aexpr where
  | AConst (n : Nat)
  | AVar (x : string)
  | APlus (a1 a2 : Aexpr)

/-- Boolean formulas with truth constants, negation, conjunction, implication and `≤`. -/
inductive Bexpr where
  | BTrue
  | BFalse
  | BNot (b : Bexpr)
  | BAnd (b1 b2 : Bexpr)
  | BImpl (b1 b2 : Bexpr)
  | BLeq (a1 a2 : Aexpr)

instance : Coe string Aexpr := ⟨Aexpr.AVar⟩
instance : Coe Nat Aexpr := ⟨Aexpr.AConst⟩
-- The authors declare this as an axiom. Its uses take it as an explicit premise.
/-- Associativity of conjunction as equality of syntax trees, refuted in `Gap.lean`. -/
@[expose] def bAndAssoc : Prop := ∀ a b c, Bexpr.BAnd a (.BAnd b c) = .BAnd (.BAnd a b) c
end Papers.compositional_symbolic_execution_semantics
