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

public import Papers.compositional_symbolic_execution_semantics.Operational

public section

namespace Papers.compositional_symbolic_execution_semantics

open NonDet NonDet.Prg Bexpr Aexpr

/-- The syntax of programs distinguishes the two associations of three skips. -/
theorem noPrg : ¬ prgAssoc := by
  intro h
  have e := h PSkip PSkip PSkip
  cases e

/-- The syntax of Boolean expressions distinguishes the two associations of three truths. -/
theorem noBAnd : ¬ bAndAssoc := by
  intro h
  have e := h BTrue BTrue BTrue
  cases e

/-- Initial substitution mapping the one-byte variable x to zero. -/
@[expose] def initX : sub := update idSub [120] (AConst 0)
/-- Result of assigning the constant one to x under the initial substitution. -/
@[expose] def endX : sub := update initX [120] (AConst 1)

/-- In Proposition 2 the printed composition order fails for the single assignment x := 1. -/
theorem prop2Test :
    multiSstep ((PAsgn [120] (AConst 1),initX),BTrue) ((PSkip,endX),BTrue) ∧
    ∀ u : sub, endX ≠ composeSubs u initX := by
  constructor
  · exact .tail (.Asgn_step _ _ _ _) .refl
  · intro u he
    have bad := congrFun he [120]
    change AConst 1 = AConst 0 at bad
    cases bad

end Papers.compositional_symbolic_execution_semantics
