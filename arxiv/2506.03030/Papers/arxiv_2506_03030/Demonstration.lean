module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bártek, Ahmed Bhayat, Robin
   Coutelier, Márton Hajdu, Matthias Hetzenberger, Petra Hozzová, Laura Kovács, Jakob Rath,
   Michael Rawson, Giles Reger, Martin Suda, Johannes Schoisswohl, Andrei Voronkov, "The Vampire
   Diary", arXiv:2506.03030, https://arxiv.org/abs/2506.03030. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Demonstration: Arithmetic, Structural Induction, and Refutation Proof

This module formalizes the motivating demonstration in Section 3 (Figures 2 and 3,
`main.tex:370-471`) and the accompanying structural-induction CNF Skolemization and binary
resolution derivation in Section 4.2 (`main.tex:499-522`) of *The Vampire Diary*
(`arXiv:2506.03030`).

## Main definitions

* `fig3Clause1`–`fig3Clause18`: Exact clausal formulas corresponding to lines 1–18 of Vampire's
  refutation proof in Figure 3 (`main.tex:402-456`).

## Main results

* `motivating_conjecture` and `motivating_conjecture_standard`: The sum of two lists of real
  numbers equals the sum of their concatenation (`main.tex:371, 386`), both for arbitrary
  axiomatized functions (`Fig. 2`) and for canonical `List.sum` and `List.append`.
* `list_structural_induction_axiom`, `list_induction_cnf_skolem`,
  `not_list_induction_cnf_skolem_of_isEmpty`, `list_induction_binary_resolution`,
  `list_induction_binary_resolution_of_base`, and
  `not_list_induction_binary_resolution_of_isEmpty`: Structural induction for lists, its CNF
  Skolemization under non-empty sorts, sharpness of `[Nonempty α]`, and binary resolution with
  the negated goal clause (`main.tex:513-520`).
* `fig3_step6_7_induction`–`fig3_step19_alasca_norm`, `fig3_refutation`, and
  `motivating_conjecture_via_fig3_refutation`: Faithful step-by-step verification of all 19 steps
  of Vampire's refutation in Figure 3 (`main.tex:402-457`).
* `fig3_prop_resolution_clauses6_7` and `fig3_prop_resolution_clauses13_14`: Propositional
  resolution skeleton of steps 6, 7, 13, and 14 formalized on `Cslib.Logic.PL.CNF.Derives`.
-/

public section

namespace Papers.arxiv_2506_03030

open Cslib.Logic.PL

section MotivatingExample

/-- Any polymorphic list concatenation operation satisfying the two defining equations in
Figure 2 (`main.tex:383-384`) coincides with canonical `List.append`. -/
theorem concat_eq_append.{u} (concat : ∀ {α : Type u}, List α → List α → List α)
    (hNil : ∀ {α : Type u} (ys : List α), concat [] ys = ys)
    (hCons : ∀ {α : Type u} (x : α) (xs ys : List α),
      concat (x :: xs) ys = x :: concat xs ys)
    {α : Type u} (xs ys : List α) : concat xs ys = xs ++ ys := by
  induction xs with
  | nil => exact hNil ys
  | cons x xs ih =>
    rw [hCons x xs ys, ih]
    rfl

/-- Any function `sum : List ℝ → ℝ` satisfying the two defining equations in Figure 2
(`main.tex:381-382`) coincides with canonical `List.sum`. -/
theorem sum_eq_list_sum (sum : List ℝ → ℝ)
    (hNil : sum [] = 0)
    (hCons : ∀ (x : ℝ) (xs : List ℝ), sum (x :: xs) = x + sum xs)
    (xs : List ℝ) : sum xs = xs.sum := by
  induction xs with
  | nil => exact hNil
  | cons x xs ih =>
    rw [hCons x xs, ih, List.sum_cons]

/-- Motivating proposition of Section 3 / Figure 2 (`main.tex:371, 378-391`): for any
uninterpreted `sum : List ℝ → ℝ` and polymorphic `concat` satisfying the four axioms of Figure 2,
the sum of two lists of real numbers equals the sum of their concatenation. -/
theorem motivating_conjecture (sum : List ℝ → ℝ)
    (concat : ∀ {α : Type}, List α → List α → List α)
    (hSumNil : sum [] = 0)
    (hSumCons : ∀ (x : ℝ) (xs : List ℝ), sum (x :: xs) = x + sum xs)
    (hCatNil : ∀ {α : Type} (ys : List α), concat [] ys = ys)
    (hCatCons : ∀ {α : Type} (x : α) (xs ys : List α),
      concat (x :: xs) ys = x :: concat xs ys)
    (xs ys : List ℝ) : sum xs + sum ys = sum (concat xs ys) := by
  rw [concat_eq_append concat hCatNil hCatCons,
    sum_eq_list_sum sum hSumNil hSumCons xs,
    sum_eq_list_sum sum hSumNil hSumCons ys,
    sum_eq_list_sum sum hSumNil hSumCons (xs ++ ys),
    List.sum_append]

/-- Canonical instantiation of the motivating proposition (`main.tex:371, 386`) on `List.sum` and
`List.append`. -/
theorem motivating_conjecture_standard (xs ys : List ℝ) :
    xs.sum + ys.sum = (xs ++ ys).sum :=
  (List.sum_append).symm

/-- Non-vacuity witness for Figure 2 (`main.tex:378-391`): canonical `List.sum` and `List.append`
jointly satisfy all four axioms and agree on the non-degenerate lists `[1, 2]` and `[3, 4]`. -/
theorem fig2_axioms_nonvacuity :
    (([] : List ℝ).sum = 0) ∧
    (∀ (x : ℝ) (xs : List ℝ), (x :: xs).sum = x + xs.sum) ∧
    (∀ {α : Type} (ys : List α), ([] ++ ys) = ys) ∧
    (∀ {α : Type} (x : α) (xs ys : List α), ((x :: xs) ++ ys) = x :: (xs ++ ys)) ∧
    (([1, 2] : List ℝ).sum + ([3, 4] : List ℝ).sum = (([1, 2] : List ℝ) ++ [3, 4]).sum ∧
      (([1, 2] : List ℝ) ++ [3, 4]).sum = 10) := by
  refine ⟨List.sum_nil, fun x xs ↦ List.sum_cons, fun _ ↦ List.nil_append _,
    fun _ _ _ ↦ List.cons_append, ?_⟩
  constructor
  · exact motivating_conjecture_standard [1, 2] [3, 4]
  · norm_num

end MotivatingExample

section StructuralInduction

/-- Structural induction axiom schema for lists stated in Section 4.2 (`main.tex:513`):
`L[ε] ∧ ∀ x : α, y : [α], (L[y] → L[x # y]) → ∀ z : [α], L[z]`. -/
theorem list_structural_induction_axiom {α : Type*} (L : List α → Prop) :
    (L [] ∧ ∀ (x : α) (y : List α), L y → L (x :: y)) → ∀ z : List α, L z := by
  rintro ⟨hNil, hCons⟩ z
  induction z with
  | nil => exact hNil
  | cons x xs ih => exact hCons x xs ih

/-- CNF Skolemization of the list structural induction axiom (`main.tex:517`): assuming the sort
`α` is nonempty (standard in many-sorted first-order logic), there exist Skolem constants `σ₃ : α`
and `σ₄ : List α` such that both clauses `¬ L [] ∨ L σ₄ ∨ L z` and `¬ L [] ∨ ¬ L (σ₃ :: σ₄) ∨ L z`
hold for every `z : List α`. -/
theorem list_induction_cnf_skolem {α : Type*} [Nonempty α] (L : List α → Prop) :
    ∃ (σ₃ : α) (σ₄ : List α), ∀ z : List α,
      (¬ L [] ∨ L σ₄ ∨ L z) ∧ (¬ L [] ∨ ¬ L (σ₃ :: σ₄) ∨ L z) := by
  classical
  by_cases hAll : ∀ z : List α, L z
  · obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨a, [], fun z ↦ ⟨Or.inr (Or.inr (hAll z)), Or.inr (Or.inr (hAll z))⟩⟩
  · by_cases hNil : L []
    · have hStep : ¬ ∀ (x : α) (y : List α), L y → L (x :: y) := fun hInd ↦
        hAll (list_structural_induction_axiom L ⟨hNil, hInd⟩)
      push Not at hStep
      obtain ⟨σ₃, σ₄, hL4, hNotL34⟩ := hStep
      exact ⟨σ₃, σ₄, fun _ ↦ ⟨Or.inr (Or.inl hL4), Or.inr (Or.inl hNotL34)⟩⟩
    · obtain ⟨a⟩ := ‹Nonempty α›
      exact ⟨a, [], fun _ ↦ ⟨Or.inl hNil, Or.inl hNil⟩⟩

/-- Sharpness of the non-empty sort assumption in `list_induction_cnf_skolem`: over an empty sort
`α`, no Skolem constant `σ₃ : α` can exist even though the induction axiom holds vacuously. -/
theorem not_list_induction_cnf_skolem_of_isEmpty {α : Type*} [IsEmpty α] (L : List α → Prop) :
    ¬ ∃ (σ₃ : α) (σ₄ : List α), ∀ z : List α,
      (¬ L [] ∨ L σ₄ ∨ L z) ∧ (¬ L [] ∨ ¬ L (σ₃ :: σ₄) ∨ L z) := by
  rintro ⟨σ₃, _, _⟩
  exact IsEmpty.false σ₃

/-- Binary resolution of the Skolemized induction CNF clauses with the negated goal literal
`¬ L σ₁` (`main.tex:519-520`), yielding clauses 7 and 6 (`¬ L [] ∨ L σ₄` and
`¬ L [] ∨ ¬ L (σ₃ :: σ₄)`). Notice `[Nonempty α]` is required in general when `¬ L []`, as shown
by `not_list_induction_binary_resolution_of_isEmpty`; when `L []` holds,
`list_induction_binary_resolution_of_base` removes `[Nonempty α]` because `σ₁` must be a `cons`. -/
theorem list_induction_binary_resolution {α : Type*} [Nonempty α] (L : List α → Prop)
    (σ₁ : List α) (hGoal : ¬ L σ₁) :
    ∃ (σ₃ : α) (σ₄ : List α), (¬ L [] ∨ L σ₄) ∧ (¬ L [] ∨ ¬ L (σ₃ :: σ₄)) := by
  obtain ⟨σ₃, σ₄, hSk⟩ := list_induction_cnf_skolem L
  obtain ⟨h7, h6⟩ := hSk σ₁
  refine ⟨σ₃, σ₄, ?_, ?_⟩
  · rcases h7 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hGoal
  · rcases h6 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hGoal

/-- Base-case version of `list_induction_binary_resolution` without `[Nonempty α]`: whenever `L []`
and `¬ L σ₁` hold, `σ₁` is necessarily a `cons`, inhabiting `α` automatically and yielding Clauses 7
and 6. -/
theorem list_induction_binary_resolution_of_base {α : Type*} (L : List α → Prop)
    (hBase : L []) (σ₁ : List α) (hGoal : ¬ L σ₁) :
    ∃ (σ₃ : α) (σ₄ : List α), (¬ L [] ∨ L σ₄) ∧ (¬ L [] ∨ ¬ L (σ₃ :: σ₄)) := by
  cases σ₁ with
  | nil => exact absurd hBase hGoal
  | cons a _ =>
    have : Nonempty α := ⟨a⟩
    exact list_induction_binary_resolution L (a :: _) hGoal

/-- Sharpness of `[Nonempty α]` in `list_induction_binary_resolution`: over an empty sort `α`, if
`¬ L []` holds then `σ₁ := []` satisfies `¬ L σ₁` while no `σ₃ : α` exists. -/
theorem not_list_induction_binary_resolution_of_isEmpty {α : Type*} [IsEmpty α]
    (L : List α → Prop) (hNotBase : ¬ L []) :
    ∃ (σ₁ : List α), ¬ L σ₁ ∧
      ¬ ∃ (σ₃ : α) (σ₄ : List α), (¬ L [] ∨ L σ₄) ∧ (¬ L [] ∨ ¬ L (σ₃ :: σ₄)) := by
  refine ⟨[], hNotBase, ?_⟩
  rintro ⟨σ₃, _, _⟩
  exact IsEmpty.false σ₃

/-- Propositional induction CNF representing the two Skolemized induction clauses and Clause 5
from Section 4.2 (`main.tex:517-520`) over four atoms (`0 ↦ L[ε]`, `1 ↦ L[σ₄]`,
`2 ↦ L[σ₃ # σ₄]`, `3 ↦ L[σ₁]`). -/
@[nolint defsWithUnderscore, expose]
def fig3InductionPropCNF : CNF (Fin 4) :=
  [[(0, false), (1, true), (3, true)], [(0, false), (2, false), (3, true)], [(3, false)]]

/-- Propositional CNF representing Clause 1 (`L[ε]`) together with Clauses 10 and 12 from
Figure 3 (`main.tex:451-452`). -/
@[nolint defsWithUnderscore, expose]
def fig3SubsumptionPropCNF : CNF (Fin 4) :=
  [[(0, true)], [(0, false), (1, true)], [(0, false), (2, false)]]

/-- Propositional resolution skeleton of Section 4.2 (`main.tex:517-520`) formalized directly in
`Cslib.Logic.PL.CNF.Derives`: resolving the two Skolemized induction clauses with Clause 5
(`[(3, false)]`) derives Clause 7 (`[(0, false), (1, true)]`) and Clause 6
(`[(0, false), (2, false)]`). -/
theorem fig3_prop_resolution_clauses6_7 :
    fig3InductionPropCNF.Derives [(0, false), (1, true)] ∧
    fig3InductionPropCNF.Derives [(0, false), (2, false)] := by
  have hA : fig3InductionPropCNF.Derives [(0, false), (1, true), (3, true)] :=
    CNF.Derives.mem (by simp [fig3InductionPropCNF])
  have hB : fig3InductionPropCNF.Derives [(0, false), (2, false), (3, true)] :=
    CNF.Derives.mem (by simp [fig3InductionPropCNF])
  have h5 : fig3InductionPropCNF.Derives [(3, false)] :=
    CNF.Derives.mem (by simp [fig3InductionPropCNF])
  constructor
  · have h7 : fig3InductionPropCNF.Derives
        (Clause.resolvent [(0, false), (1, true), (3, true)] [(3, false)] 3) :=
      CNF.Derives.resolvent 3 hA h5 (by decide) (by decide)
    have hEq7 :
        Clause.resolvent [(0, false), (1, true), (3, true)] [(3, false)] (3 : Fin 4) =
        [(0, false), (1, true)] := by decide
    rwa [hEq7] at h7
  · have h6 : fig3InductionPropCNF.Derives
        (Clause.resolvent [(0, false), (2, false), (3, true)] [(3, false)] 3) :=
      CNF.Derives.resolvent 3 hB h5 (by decide) (by decide)
    have hEq6 :
        Clause.resolvent [(0, false), (2, false), (3, true)] [(3, false)] (3 : Fin 4) =
        [(0, false), (2, false)] := by decide
    rwa [hEq6] at h6

/-- Propositional resolution skeleton of steps 13 and 14 of Figure 3 (`main.tex:451-452`):
subsumption resolution of Clauses 10 and 12 (`¬ L[ε] ∨ L[σ₄]` and `¬ L[ε] ∨ ¬ L[σ₃ # σ₄]`) with
Clause 1 (`L[ε]`) derives Clauses 13 (`L[σ₄]`) and 14 (`¬ L[σ₃ # σ₄]`) in
`Cslib.Logic.PL.CNF.Derives`. -/
theorem fig3_prop_resolution_clauses13_14 :
    fig3SubsumptionPropCNF.Derives [(1, true)] ∧
    fig3SubsumptionPropCNF.Derives [(2, false)] := by
  have h1 : fig3SubsumptionPropCNF.Derives [(0, true)] :=
    CNF.Derives.mem (by simp [fig3SubsumptionPropCNF])
  have h10 : fig3SubsumptionPropCNF.Derives [(0, false), (1, true)] :=
    CNF.Derives.mem (by simp [fig3SubsumptionPropCNF])
  have h12 : fig3SubsumptionPropCNF.Derives [(0, false), (2, false)] :=
    CNF.Derives.mem (by simp [fig3SubsumptionPropCNF])
  constructor
  · have h13 : fig3SubsumptionPropCNF.Derives
        (Clause.resolvent [(0, true)] [(0, false), (1, true)] 0) :=
      CNF.Derives.resolvent 0 h1 h10 (by decide) (by decide)
    have hEq13 :
        Clause.resolvent [(0, true)] [(0, false), (1, true)] (0 : Fin 4) = [(1, true)] := by
      decide
    rwa [hEq13] at h13
  · have h14 : fig3SubsumptionPropCNF.Derives
        (Clause.resolvent [(0, true)] [(0, false), (2, false)] 0) :=
      CNF.Derives.resolvent 0 h1 h12 (by decide) (by decide)
    have hEq14 :
        Clause.resolvent [(0, true)] [(0, false), (2, false)] (0 : Fin 4) = [(2, false)] := by
      decide
    rwa [hEq14] at h14

end StructuralInduction

section Figure3Refutation

/-- Clause 1 of Figure 3 (`main.tex:402`, assumption 1 CNF): `0 = sum(ε)`. -/
@[nolint defsWithUnderscore, expose]
def fig3Clause1 (sum : List ℝ → ℝ) : Prop :=
  0 = sum []

/-- Clause 2 of Figure 3 (`main.tex:403`, assumption 2 CNF):
`∀ x y, 0 = x + sum(y) - sum(x # y)`. -/
@[nolint defsWithUnderscore, expose]
def fig3Clause2 (sum : List ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (y : List ℝ), 0 = x + sum y - sum (x :: y)

/-- Clause 3 of Figure 3 (`main.tex:404`, assumption 3 CNF): `Λ α. ∀ x, ε ++ x = x`. -/
@[nolint defsWithUnderscore, expose]
def fig3Clause3 (concat : ∀ {α : Type}, List α → List α → List α) : Prop :=
  ∀ {α : Type} (x : List α), concat [] x = x

/-- Clause 4 of Figure 3 (`main.tex:405`, assumption 4 CNF):
`Λ α. ∀ y z x, y # (z ++ x) = (y # z) ++ x`. -/
@[nolint defsWithUnderscore, expose]
def fig3Clause4 (concat : ∀ {α : Type}, List α → List α → List α) : Prop :=
  ∀ {α : Type} (y : α) (z x : List α), y :: concat z x = concat (y :: z) x

/-- Clause 5 of Figure 3 (`main.tex:406`, negated Skolemized conjecture CNF):
`0 ≠ sum(σ₁) + sum(σ₀) - sum(σ₁ ++ σ₀)`. -/
@[nolint defsWithUnderscore, expose]
def fig3Clause5 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ σ₁ : List ℝ) : Prop :=
  0 ≠ sum σ₁ + sum σ₀ - sum (concat σ₁ σ₀)

/-- Clause 6 of Figure 3 (`main.tex:409-414`, structural induction 5). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause6 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ : List ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  (0 ≠ sum (σ₃ :: σ₄) + sum σ₀ - sum (concat (σ₃ :: σ₄) σ₀)) ∨
  (0 ≠ sum [] + sum σ₀ - sum (concat [] σ₀))

/-- Clause 7 of Figure 3 (`main.tex:415-420`, structural induction 5). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause7 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ σ₄ : List ℝ) : Prop :=
  (0 = sum σ₄ + sum σ₀ - sum (concat σ₄ σ₀)) ∨
  (0 ≠ sum [] + sum σ₀ - sum (concat [] σ₀))

/-- Clause 8 of Figure 3 (`main.tex:421-426`, forward demodulation 6, 4). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause8 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ : List ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  (0 ≠ sum σ₀ - sum (σ₃ :: concat σ₄ σ₀) + sum (σ₃ :: σ₄)) ∨
  (0 ≠ sum σ₀ + sum [] - sum (concat [] σ₀))

/-- Clause 9 of Figure 3 (`main.tex:427-432`, forward demodulation 7, 3). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause9 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ σ₄ : List ℝ) : Prop :=
  (0 ≠ sum σ₀ + sum [] - sum σ₀) ∨
  (0 = sum σ₀ - sum (concat σ₄ σ₀) + sum σ₄)

/-- Clause 10 of Figure 3 (`main.tex:433-438`, ALASCA normalization 9). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause10 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ σ₄ : List ℝ) : Prop :=
  (0 ≠ sum []) ∨ (0 = sum σ₀ - sum (concat σ₄ σ₀) + sum σ₄)

/-- Clause 11 of Figure 3 (`main.tex:439-444`, forward demodulation 8, 3). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause11 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ : List ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  (0 ≠ sum σ₀ + sum [] - sum σ₀) ∨
  (0 ≠ sum σ₀ + sum (σ₃ :: σ₄) - sum (σ₃ :: concat σ₄ σ₀))

/-- Clause 12 of Figure 3 (`main.tex:445-450`, ALASCA normalization 11). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause12 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ : List ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  (0 ≠ sum []) ∨ (0 ≠ sum σ₀ + sum (σ₃ :: σ₄) - sum (σ₃ :: concat σ₄ σ₀))

/-- Clause 13 of Figure 3 (`main.tex:451`, subsumption resolution 10, 1). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause13 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ σ₄ : List ℝ) : Prop :=
  0 = sum σ₀ - sum (concat σ₄ σ₀) + sum σ₄

/-- Clause 14 of Figure 3 (`main.tex:452`, subsumption resolution 12, 1). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause14 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ : List ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  0 ≠ sum σ₀ + sum (σ₃ :: σ₄) - sum (σ₃ :: concat σ₄ σ₀)

/-- Clause 15 of Figure 3 (`main.tex:453`, ALASCA superposition 2, 14). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause15 (sum : List ℝ → ℝ) (concat : ∀ {α : Type}, List α → List α → List α)
    (σ₀ : List ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  0 ≠ sum σ₀ + sum (σ₃ :: σ₄) - (σ₃ + sum (concat σ₄ σ₀))

/-- Clause 16 of Figure 3 (`main.tex:454`, ALASCA superposition 13, 15). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause16 (sum : List ℝ → ℝ) (σ₀ : List ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  0 ≠ sum σ₀ - σ₃ + sum (σ₃ :: σ₄) - (sum σ₀ + sum σ₄)

/-- Clause 17 of Figure 3 (`main.tex:455`, ALASCA normalization 16). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause17 (sum : List ℝ → ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  0 ≠ σ₃ - sum (σ₃ :: σ₄) + sum σ₄

/-- Clause 18 of Figure 3 (`main.tex:456`, ALASCA superposition 2, 17). -/
@[nolint defsWithUnderscore, expose]
def fig3Clause18 (sum : List ℝ → ℝ) (σ₃ : ℝ) (σ₄ : List ℝ) : Prop :=
  0 ≠ σ₃ - (σ₃ + sum σ₄) + sum σ₄

/-- CNF translation of Assumption 1 (`main.tex:381, 402`). -/
theorem fig3_cnf_assumption1 {sum : List ℝ → ℝ} (h : sum [] = 0) :
    fig3Clause1 sum :=
  h.symm

/-- CNF translation of Assumption 2 (`main.tex:382, 403`). -/
theorem fig3_cnf_assumption2 {sum : List ℝ → ℝ}
    (h : ∀ (x : ℝ) (xs : List ℝ), sum (x :: xs) = x + sum xs) :
    fig3Clause2 sum := by
  intro x y
  rw [h x y]
  ring

/-- CNF translation of Assumption 3 (`main.tex:383, 404`). -/
theorem fig3_cnf_assumption3 {concat : ∀ {α : Type}, List α → List α → List α}
    (h : ∀ {α : Type} (ys : List α), concat [] ys = ys) :
    fig3Clause3 concat :=
  h

/-- CNF translation of Assumption 4 (`main.tex:384, 405`). -/
theorem fig3_cnf_assumption4 {concat : ∀ {α : Type}, List α → List α → List α}
    (h : ∀ {α : Type} (x : α) (xs ys : List α), concat (x :: xs) ys = x :: concat xs ys) :
    fig3Clause4 concat :=
  fun y z x ↦ (h y z x).symm

/-- CNF translation of the negated conjecture (`main.tex:386, 406`). -/
theorem fig3_cnf_negated_conjecture {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ σ₁ : List ℝ}
    (h : sum σ₁ + sum σ₀ ≠ sum (concat σ₁ σ₀)) :
    fig3Clause5 sum concat σ₀ σ₁ := by
  intro hEq
  exact h (by linarith)

/-- Steps 6–7 of Figure 3 (`main.tex:409-420`, `514-520`, structural induction on Clause 5):
from Clause 5, structural induction with `L[t] := 0 = sum(t) + sum(σ₀) - sum(t ++ σ₀)` yields
Skolem constants `σ₃ : ℝ` and `σ₄ : List ℝ` satisfying Clauses 6 and 7. -/
theorem fig3_step6_7_induction {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ σ₁ : List ℝ}
    (h5 : fig3Clause5 sum concat σ₀ σ₁) :
    ∃ (σ₃ : ℝ) (σ₄ : List ℝ),
      fig3Clause6 sum concat σ₀ σ₃ σ₄ ∧ fig3Clause7 sum concat σ₀ σ₄ := by
  let L : List ℝ → Prop := fun t ↦ 0 = sum t + sum σ₀ - sum (concat t σ₀)
  obtain ⟨σ₃, σ₄, h7, h6⟩ := list_induction_binary_resolution L σ₁ h5
  refine ⟨σ₃, σ₄, ?_, ?_⟩
  · exact h6.symm
  · exact h7.symm

/-- Step 8 of Figure 3 (`main.tex:421-426`, forward demodulation 6, 4). -/
theorem fig3_step8_forward_demod {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ : List ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h6 : fig3Clause6 sum concat σ₀ σ₃ σ₄) (h4 : fig3Clause4 concat) :
    fig3Clause8 sum concat σ₀ σ₃ σ₄ := by
  rcases h6 with hLeft | hRight
  · left
    rw [← h4 σ₃ σ₄ σ₀] at hLeft
    intro hEq
    exact hLeft (by linarith)
  · right
    intro hEq
    exact hRight (by linarith)

/-- Step 9 of Figure 3 (`main.tex:427-432`, forward demodulation 7, 3). -/
theorem fig3_step9_forward_demod {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ σ₄ : List ℝ}
    (h7 : fig3Clause7 sum concat σ₀ σ₄) (h3 : fig3Clause3 concat) :
    fig3Clause9 sum concat σ₀ σ₄ := by
  rcases h7 with hLeft | hRight
  · right
    linarith
  · left
    rw [h3 σ₀] at hRight
    intro hEq
    exact hRight (by linarith)

/-- Step 10 of Figure 3 (`main.tex:433-438`, ALASCA normalization 9). -/
theorem fig3_step10_alasca_norm {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ σ₄ : List ℝ}
    (h9 : fig3Clause9 sum concat σ₀ σ₄) :
    fig3Clause10 sum concat σ₀ σ₄ := by
  rcases h9 with hLeft | hRight
  · left
    intro hEq
    exact hLeft (by linarith)
  · exact Or.inr hRight

/-- Step 11 of Figure 3 (`main.tex:439-444`, forward demodulation 8, 3). -/
theorem fig3_step11_forward_demod {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ : List ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h8 : fig3Clause8 sum concat σ₀ σ₃ σ₄) (h3 : fig3Clause3 concat) :
    fig3Clause11 sum concat σ₀ σ₃ σ₄ := by
  rcases h8 with hLeft | hRight
  · right
    intro hEq
    exact hLeft (by linarith)
  · left
    rwa [h3 σ₀] at hRight

/-- Step 12 of Figure 3 (`main.tex:445-450`, ALASCA normalization 11). -/
theorem fig3_step12_alasca_norm {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ : List ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h11 : fig3Clause11 sum concat σ₀ σ₃ σ₄) :
    fig3Clause12 sum concat σ₀ σ₃ σ₄ := by
  rcases h11 with hLeft | hRight
  · left
    intro hEq
    exact hLeft (by linarith)
  · exact Or.inr hRight

/-- Step 13 of Figure 3 (`main.tex:451`, subsumption resolution 10, 1). -/
theorem fig3_step13_subsumption_res {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ σ₄ : List ℝ}
    (h10 : fig3Clause10 sum concat σ₀ σ₄) (h1 : fig3Clause1 sum) :
    fig3Clause13 sum concat σ₀ σ₄ :=
  h10.resolve_left (not_not.mpr h1)

/-- Step 14 of Figure 3 (`main.tex:452`, subsumption resolution 12, 1). -/
theorem fig3_step14_subsumption_res {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ : List ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h12 : fig3Clause12 sum concat σ₀ σ₃ σ₄) (h1 : fig3Clause1 sum) :
    fig3Clause14 sum concat σ₀ σ₃ σ₄ :=
  h12.resolve_left (not_not.mpr h1)

/-- Step 15 of Figure 3 (`main.tex:453`, ALASCA superposition 2, 14). -/
theorem fig3_step15_alasca_sup {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ : List ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h2 : fig3Clause2 sum) (h14 : fig3Clause14 sum concat σ₀ σ₃ σ₄) :
    fig3Clause15 sum concat σ₀ σ₃ σ₄ := by
  have hInst := h2 σ₃ (concat σ₄ σ₀)
  intro hEq
  exact h14 (by linarith)

/-- Step 16 of Figure 3 (`main.tex:454`, ALASCA superposition 13, 15). -/
theorem fig3_step16_alasca_sup {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ : List ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h13 : fig3Clause13 sum concat σ₀ σ₄) (h15 : fig3Clause15 sum concat σ₀ σ₃ σ₄) :
    fig3Clause16 sum σ₀ σ₃ σ₄ := by
  have hEq13 : 0 = sum σ₀ - sum (concat σ₄ σ₀) + sum σ₄ := h13
  intro hEq
  exact h15 (by linarith)

/-- Step 17 of Figure 3 (`main.tex:455`, ALASCA normalization 16). -/
theorem fig3_step17_alasca_norm {sum : List ℝ → ℝ} {σ₀ : List ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h16 : fig3Clause16 sum σ₀ σ₃ σ₄) :
    fig3Clause17 sum σ₃ σ₄ := by
  intro hEq
  exact h16 (by linarith)

/-- Step 18 of Figure 3 (`main.tex:456`, ALASCA superposition 2, 17). -/
theorem fig3_step18_alasca_sup {sum : List ℝ → ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h2 : fig3Clause2 sum) (h17 : fig3Clause17 sum σ₃ σ₄) :
    fig3Clause18 sum σ₃ σ₄ := by
  have hInst := h2 σ₃ σ₄
  intro hEq
  exact h17 (by linarith)

/-- Step 19 of Figure 3 (`main.tex:457`, ALASCA normalization 18 deriving `□`). -/
theorem fig3_step19_alasca_norm {sum : List ℝ → ℝ} {σ₃ : ℝ} {σ₄ : List ℝ}
    (h18 : fig3Clause18 sum σ₃ σ₄) : False :=
  h18 (by ring)

/-- Complete 19-step refutation proof of Figure 3 (`main.tex:402-457`): composing steps 6–19 in
exact order derives contradiction (`□`) from Clauses 1–5. -/
theorem fig3_refutation {sum : List ℝ → ℝ}
    {concat : ∀ {α : Type}, List α → List α → List α} {σ₀ σ₁ : List ℝ}
    (h1 : fig3Clause1 sum) (h2 : fig3Clause2 sum)
    (h3 : fig3Clause3 concat) (h4 : fig3Clause4 concat)
    (h5 : fig3Clause5 sum concat σ₀ σ₁) : False := by
  obtain ⟨σ₃, σ₄, h6, h7⟩ := fig3_step6_7_induction h5
  have h8 := fig3_step8_forward_demod h6 h4
  have h9 := fig3_step9_forward_demod h7 h3
  have h10 := fig3_step10_alasca_norm h9
  have h11 := fig3_step11_forward_demod h8 h3
  have h12 := fig3_step12_alasca_norm h11
  have h13 := fig3_step13_subsumption_res h10 h1
  have h14 := fig3_step14_subsumption_res h12 h1
  have h15 := fig3_step15_alasca_sup h2 h14
  have h16 := fig3_step16_alasca_sup h13 h15
  have h17 := fig3_step17_alasca_norm h16
  have h18 := fig3_step18_alasca_sup h2 h17
  exact fig3_step19_alasca_norm h18

/-- Refutation proof of the Figure 2 motivating conjecture (`main.tex:386, 402-457`) directly
executing Vampire's 19-step Figure 3 refutation. -/
theorem motivating_conjecture_via_fig3_refutation (sum : List ℝ → ℝ)
    (concat : ∀ {α : Type}, List α → List α → List α)
    (hSumNil : sum [] = 0)
    (hSumCons : ∀ (x : ℝ) (xs : List ℝ), sum (x :: xs) = x + sum xs)
    (hCatNil : ∀ {α : Type} (ys : List α), concat [] ys = ys)
    (hCatCons : ∀ {α : Type} (x : α) (xs ys : List α),
      concat (x :: xs) ys = x :: concat xs ys)
    (xs ys : List ℝ) : sum xs + sum ys = sum (concat xs ys) := by
  by_contra hNe
  exact fig3_refutation
    (fig3_cnf_assumption1 hSumNil)
    (fig3_cnf_assumption2 hSumCons)
    (fig3_cnf_assumption3 hCatNil)
    (fig3_cnf_assumption4 hCatCons)
    (fig3_cnf_negated_conjecture hNe)

/-- Non-vacuity witness for the clausal premises of Figure 3 (`main.tex:402-405`): canonical
`List.sum` and `List.append` jointly satisfy Clauses 1–4. -/
theorem fig3_clauses1_to_4_nonvacuity :
    fig3Clause1 List.sum ∧
    fig3Clause2 List.sum ∧
    fig3Clause3 (fun {α} ↦ (@List.append α)) ∧
    fig3Clause4 (fun {α} ↦ (@List.append α)) :=
  ⟨fig3_cnf_assumption1 List.sum_nil,
   fig3_cnf_assumption2 (fun _ _ ↦ List.sum_cons),
   fig3_cnf_assumption3 (fun _ ↦ List.nil_append _),
   fig3_cnf_assumption4 (fun _ _ _ ↦ List.cons_append)⟩

end Figure3Refutation

end Papers.arxiv_2506_03030

end
