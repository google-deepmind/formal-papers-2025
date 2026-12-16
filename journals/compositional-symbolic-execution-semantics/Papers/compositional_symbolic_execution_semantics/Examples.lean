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
public import Papers.compositional_symbolic_execution_semantics.ProgramDL

public section

namespace Papers.compositional_symbolic_execution_semantics

open Aexpr Bexpr NonDet.Prg Trace.Trc ProgramDL

/-- For `x := 1`, Theorems 1–3 agree on a run that changes `x` from zero to one.
`1 ≤ x` is initially false, yet both preconditions in Theorems 5–6 hold for this goal. -/
theorem assignmentWitness :
    let x : string := [120]
    let v : Valuation := emptyMap 0
    let w := update v x 1
    let t := TAsgn x (AConst 1)
    let p := PAsgn x (AConst 1)
    let b := BLeq (AConst 1) (AVar x)
    v x = 0 ∧ w x = 1 ∧
    denotFun t v = some w ∧ Beval v (PC t) = true ∧ denotSub (Sub t) v = w ∧
    denotFunNondet p v w ∧ (∃ s a, denotS p (s, a) ∧ Beval v a = true ∧ denotSub s v = w) ∧
    multiSstep ((p, idSub), BTrue) ((PSkip, Sub t), PC t) ∧ In' (denotS p) (Sub t, PC t) ∧
    Beval v b = false ∧ bigConjunction (denotS p) b v ∧ bigDisjunction (denotS p) b v := by
  intro x v w t p b
  have hTrace : denotFun t v = some w := rfl
  obtain ⟨ok, result⟩ := (trace_correspondence t v w).mp hTrace
  have hBranch : denotS p (Sub t, PC t) := ⟨t, rfl, rfl, rfl⟩
  have hRun := SE_correct p v (Sub t) (PC t) hBranch ok
  rw [result] at hRun
  have hStep : multiSstep ((p, idSub), BTrue) ((PSkip, Sub t), PC t) :=
    .tail (.Asgn_step x (AConst 1) idSub BTrue) .refl
  refine ⟨rfl, rfl, hTrace, ok, result, hRun, SE_complete p v w hRun, hStep,
    soundness p (Sub t) (PC t) hStep, rfl, ?_, ?_⟩
  · rw [← box_weakest_precond]
    intro u hu
    change u = w at hu
    subst u
    exact (DLeval_embed b w).mpr rfl
  · rw [← diamond_weakest_precond, DLeval_diamond]
    exact ⟨w, hRun, (DLeval_embed b w).mpr rfl⟩

end Papers.compositional_symbolic_execution_semantics
