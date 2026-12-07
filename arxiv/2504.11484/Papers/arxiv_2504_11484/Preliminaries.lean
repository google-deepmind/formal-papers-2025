module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lü, "The Coase Theorem and Ideal
   Exchanges", arXiv:2504.11484 (v6), https://arxiv.org/abs/2504.11484v6. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Edgeworth Box Preliminaries and Pareto Optimality

This module formalizes the Edgeworth box preliminaries, indifference curve families, Pareto
optimality, and the two-good Cobb-Douglas benchmark economy from Section 2 of Daniel Lü's
"The Coase Theorem and Ideal Exchanges" (`arXiv:2504.11484v6`), proved in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2504_11484.edgeworthBox`, `Papers.arxiv_2504_11484.agentBBundle`: the
  two-agent, two-good Edgeworth box `[0, qx] × [0, qy]` and the complementary bundle map
  `(qx - p.1, qy - p.2)` for agent `B`.
- `Papers.arxiv_2504_11484.indifferenceCurveA`,
  `Papers.arxiv_2504_11484.indifferenceCurveB`: nonnegative-orthant indifference curve
  families for agents `A` and `B` in Edgeworth-box coordinates.
- `Papers.arxiv_2504_11484.IsEdgeworthParetoOptimal`,
  `Papers.arxiv_2504_11484.isEdgeworthParetoOptimal_iff_isEfficient`: division-free Pareto
  optimality in the Edgeworth box and its equivalence with `Multiobjective.IsEfficient` over
  `OrderDual ℝ`.
- `Papers.arxiv_2504_11484.LiteralEdgeworthParetoRatio`: the literal utility-difference quotient
  condition `(P1)` from Section 2.
- `Papers.arxiv_2504_11484.cobbDouglasU`, `Papers.arxiv_2504_11484.omegaA`,
  `Papers.arxiv_2504_11484.omegaStar`,
  `Papers.arxiv_2504_11484.cobbDouglas_omegaStar_dominates_omegaA`,
  `Papers.arxiv_2504_11484.not_isEdgeworthParetoOptimal_cobbDouglas_omegaA`,
  `Papers.arxiv_2504_11484.isEdgeworthParetoOptimal_cobbDouglas_omegaStar`,
  `Papers.arxiv_2504_11484.not_literalEdgeworthParetoRatio_cobbDouglas_omegaStar`: the Figure 1
  Cobb-Douglas economy (`qx = 8`, `qy = 6`, `u(x, y) = x * y`), showing Pareto dominance of
  `Ω = (4, 3)` over `ω_A = (6, 2)`, Pareto optimality of `Ω`, non-optimality of `ω_A`, and
  failure of the literal ratio condition `(P1)` at `Ω`.

## Source correspondence

Anchored to Section 2 and Figure 1 of
`The_Coase_Theorem_And_Ideal_Exchanges.tex` (`arXiv:2504.11484v6`):

- Edgeworth box `𝔼 = [0, Q_x] × [0, Q_y]` and complementary bundle `(Q_x - x_A, Q_y - y_A)`:
  `edgeworthBox`, `mem_edgeworthBox_iff`, `agentBBundle`, `agentBBundle_apply`,
  `agentBBundle_mem_edgeworthBox_iff`.
- Indifference curve families `(F1)` and Figure 1: `indifferenceCurveA`,
  `mem_indifferenceCurveA_iff`, `indifferenceCurveB`, `mem_indifferenceCurveB_iff`,
  `indifferenceCurveB_eq_preimage`, `agentBBundle_image_edgeworthBox_inter_indifferenceCurveB`.
- Pareto optimality in the Edgeworth box: `IsEdgeworthParetoOptimal`,
  `isEdgeworthParetoOptimal_def`, `isEdgeworthParetoOptimal_iff_isEfficient`, and literal
  quotient formulation `(P1)` in `LiteralEdgeworthParetoRatio`.
- Figure 1 Cobb-Douglas economy (`Q_x = 8`, `Q_y = 6`, `U_A(x, y) = U_B(x, y) = x * y`,
  `ω_A = (6, 2)`, `Ω = (4, 3)`): `cobbDouglasU`, `omegaA`, `omegaStar`,
  `omegaA_mem_edgeworthBox`, `omegaStar_mem_edgeworthBox`,
  `cobbDouglas_omegaStar_dominates_omegaA`, `not_isEdgeworthParetoOptimal_cobbDouglas_omegaA`,
  `isEdgeworthParetoOptimal_cobbDouglas_omegaStar`,
  `not_literalEdgeworthParetoRatio_cobbDouglas_omegaStar`.

## Formalization Notes

- **Section 2, condition `(P1)` (`arXiv:2504.11484v6`)**: The literal formula `(P1)` characterizes
  Pareto optimality at `(x_A, y_A)` by requiring the utility-difference quotient
  `(U_A(x_A', y_A') - U_A(x_A, y_A)) /`
  `(U_B(Q_x - x_A', Q_y - y_A') - U_B(Q_x - x_A, Q_y - y_A)) < 0`
  for all `x_A' ≠ x_A` and `y_A' ≠ y_A`. Even restricting `(x_A', y_A')` to the interior of the
  Edgeworth box, this ratio is positive whenever a move makes both agents strictly worse off,
  and vanishes or divides by zero along indifference curves. In Figure 1's Cobb-Douglas economy
  (`Q_x = 8`, `Q_y = 6`, `U_A(x, y) = U_B(x, y) = x * y`), the allocation `Ω = (4, 3)` is
  genuinely Pareto optimal (`isEdgeworthParetoOptimal_cobbDouglas_omegaStar`), yet at the
  interior allocation `(11 / 2, 2)` both utilities decrease (`11 < 12` and `10 < 12`), yielding a
  ratio of `1 / 2 > 0` (`not_literalEdgeworthParetoRatio_cobbDouglas_omegaStar`). The
  division-free condition `IsEdgeworthParetoOptimal` captures the intended economic notion and
  matches `Multiobjective.IsEfficient` on `OrderDual ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2504_11484

/-! ### Edgeworth box and complementary bundles -/

section EdgeworthBox

/-- The Edgeworth box `[0, qx] × [0, qy] ⊆ ℝ × ℝ` of feasible allocations of two goods with
total quantities `qx` and `qy`. -/
def edgeworthBox (qx qy : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 qx ∧ p.2 ∈ Set.Icc 0 qy}

/-- Definitional equality for `edgeworthBox`. -/
theorem edgeworthBox_def (qx qy : ℝ) :
    edgeworthBox qx qy = {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 qx ∧ p.2 ∈ Set.Icc 0 qy} :=
  rfl

/-- Membership characterization for `edgeworthBox`. -/
@[simp, grind =]
theorem mem_edgeworthBox_iff {qx qy : ℝ} {p : ℝ × ℝ} :
    p ∈ edgeworthBox qx qy ↔ 0 ≤ p.1 ∧ p.1 ≤ qx ∧ 0 ≤ p.2 ∧ p.2 ≤ qy := by
  simp only [edgeworthBox, Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]

/-- The origin `(0, 0)` belongs to `edgeworthBox qx qy` whenever `0 ≤ qx` and `0 ≤ qy`. -/
theorem zero_mem_edgeworthBox {qx qy : ℝ} (hqx : 0 ≤ qx) (hqy : 0 ≤ qy) :
    (0, 0) ∈ edgeworthBox qx qy := by
  simp [hqx, hqy]

/-- The total-endowment point `(qx, qy)` belongs to `edgeworthBox qx qy` whenever `0 ≤ qx` and
`0 ≤ qy`. -/
theorem top_mem_edgeworthBox {qx qy : ℝ} (hqx : 0 ≤ qx) (hqy : 0 ≤ qy) :
    (qx, qy) ∈ edgeworthBox qx qy := by
  simp [hqx, hqy]

/-- Agent `B`'s complementary bundle `(qx - p.1, qy - p.2)` corresponding to agent `A`'s bundle
`p` in an economy with total goods `(qx, qy)`. -/
def agentBBundle (qx qy : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (qx - p.1, qy - p.2)

/-- Definitional equality for `agentBBundle`. -/
theorem agentBBundle_def (qx qy : ℝ) (p : ℝ × ℝ) :
    agentBBundle qx qy p = (qx - p.1, qy - p.2) :=
  rfl

/-- Evaluation lemma for `agentBBundle`. -/
@[simp, grind =]
theorem agentBBundle_apply (qx qy : ℝ) (p : ℝ × ℝ) :
    agentBBundle qx qy p = (qx - p.1, qy - p.2) :=
  rfl

/-- Agent `B`'s bundle lies in the Edgeworth box if and only if agent `A`'s bundle does. -/
theorem agentBBundle_mem_edgeworthBox_iff {qx qy : ℝ} {p : ℝ × ℝ} :
    agentBBundle qx qy p ∈ edgeworthBox qx qy ↔ p ∈ edgeworthBox qx qy := by
  simp only [agentBBundle_apply, mem_edgeworthBox_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Applying `agentBBundle qx qy` twice recovers the original bundle. -/
theorem agentBBundle_involutive (qx qy : ℝ) (p : ℝ × ℝ) :
    agentBBundle qx qy (agentBBundle qx qy p) = p := by
  ext <;> simp

end EdgeworthBox

/-! ### Indifference curves -/

section IndifferenceCurves

/-- Indifference curve of agent `A` at utility level `c` on the nonnegative orthant: the set of
bundles `p = (xA, yA)` with `0 ≤ xA`, `0 ≤ yA`, and `uA p = c`. -/
def indifferenceCurveA (uA : ℝ × ℝ → ℝ) (c : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ uA p = c}

/-- Definitional equality for `indifferenceCurveA`. -/
theorem indifferenceCurveA_def (uA : ℝ × ℝ → ℝ) (c : ℝ) :
    indifferenceCurveA uA c = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ uA p = c} :=
  rfl

/-- Membership characterization for `indifferenceCurveA`. -/
@[simp, grind =]
theorem mem_indifferenceCurveA_iff {uA : ℝ × ℝ → ℝ} {c : ℝ} {p : ℝ × ℝ} :
    p ∈ indifferenceCurveA uA c ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ uA p = c :=
  Iff.rfl

/-- Indifference curve of agent `B` at utility level `c` in Edgeworth-box coordinates: the set of
allocations `p = (xA, yA)` such that agent `B`'s bundle `(qx - xA, qy - yA)` lies in the
nonnegative orthant and attains utility `uB (qx - xA, qy - yA) = c`. -/
def indifferenceCurveB (qx qy : ℝ) (uB : ℝ × ℝ → ℝ) (c : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ qx - p.1 ∧ 0 ≤ qy - p.2 ∧ uB (agentBBundle qx qy p) = c}

/-- Definitional equality for `indifferenceCurveB`. -/
theorem indifferenceCurveB_def (qx qy : ℝ) (uB : ℝ × ℝ → ℝ) (c : ℝ) :
    indifferenceCurveB qx qy uB c =
      {p : ℝ × ℝ | 0 ≤ qx - p.1 ∧ 0 ≤ qy - p.2 ∧ uB (agentBBundle qx qy p) = c} :=
  rfl

/-- Membership characterization for `indifferenceCurveB`. -/
@[simp, grind =]
theorem mem_indifferenceCurveB_iff {qx qy : ℝ} {uB : ℝ × ℝ → ℝ} {c : ℝ} {p : ℝ × ℝ} :
    p ∈ indifferenceCurveB qx qy uB c ↔ p.1 ≤ qx ∧ p.2 ≤ qy ∧ uB (qx - p.1, qy - p.2) = c := by
  simp only [indifferenceCurveB, Set.mem_ofPred_eq, sub_nonneg, agentBBundle_apply]

/-- Agent `B`'s indifference curve in Edgeworth-box coordinates is the preimage of
`indifferenceCurveA uB c` under `agentBBundle qx qy`. -/
theorem indifferenceCurveB_eq_preimage (qx qy : ℝ) (uB : ℝ × ℝ → ℝ) (c : ℝ) :
    indifferenceCurveB qx qy uB c = agentBBundle qx qy ⁻¹' indifferenceCurveA uB c := by
  ext p
  simp

/-- The image of the Edgeworth-box restriction of `indifferenceCurveB` under `agentBBundle qx qy`
consists of the bundles `b = (qx - xA, qy - yA)` in the Edgeworth box with `uB b = c`. -/
theorem agentBBundle_image_edgeworthBox_inter_indifferenceCurveB
    (qx qy : ℝ) (uB : ℝ × ℝ → ℝ) (c : ℝ) :
    agentBBundle qx qy '' (edgeworthBox qx qy ∩ indifferenceCurveB qx qy uB c) =
      {b : ℝ × ℝ | ∃ p ∈ edgeworthBox qx qy, b = agentBBundle qx qy p ∧ uB b = c} := by
  ext b
  simp only [Set.mem_image, Set.mem_inter_iff, mem_indifferenceCurveB_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨hpBox, _, _, huB⟩, rfl⟩
    exact ⟨p, hpBox, rfl, huB⟩
  · rintro ⟨p, hpBox, rfl, huB⟩
    have hle := mem_edgeworthBox_iff.mp hpBox
    exact ⟨p, ⟨hpBox, hle.2.1, hle.2.2.2, huB⟩, rfl⟩

end IndifferenceCurves

/-! ### Pareto optimality in the Edgeworth box -/

section ParetoOptimality

/-- Division-free Pareto optimality of an allocation `p` in the Edgeworth box `[0, qx] × [0, qy]`
for utility functions `uA` and `uB`: `p` lies in the Edgeworth box and no feasible allocation `p'`
strictly increases one agent's utility without strictly decreasing the other agent's utility. -/
def IsEdgeworthParetoOptimal (qx qy : ℝ) (uA uB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  p ∈ edgeworthBox qx qy ∧
    ∀ p' ∈ edgeworthBox qx qy,
      (uA p < uA p' → uB (agentBBundle qx qy p') < uB (agentBBundle qx qy p)) ∧
      (uB (agentBBundle qx qy p) < uB (agentBBundle qx qy p') → uA p' < uA p)

/-- Definitional equality for `IsEdgeworthParetoOptimal`. -/
theorem isEdgeworthParetoOptimal_def (qx qy : ℝ) (uA uB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsEdgeworthParetoOptimal qx qy uA uB p =
      (p ∈ edgeworthBox qx qy ∧
        ∀ p' ∈ edgeworthBox qx qy,
          (uA p < uA p' → uB (agentBBundle qx qy p') < uB (agentBBundle qx qy p)) ∧
          (uB (agentBBundle qx qy p) < uB (agentBBundle qx qy p') → uA p' < uA p)) :=
  rfl

/-- Equivalence between `IsEdgeworthParetoOptimal` and `Multiobjective.IsEfficient` over
`OrderDual ℝ` for the two-agent utility objective `q ↦ ![toDual (uA q), toDual (uB (qx - q.1,
qy - q.2))]`. -/
theorem isEdgeworthParetoOptimal_iff_isEfficient
    (qx qy : ℝ) (uA uB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsEdgeworthParetoOptimal qx qy uA uB p ↔
      Multiobjective.IsEfficient (edgeworthBox qx qy)
        (fun q : ℝ × ℝ ↦
          ![OrderDual.toDual (uA q), OrderDual.toDual (uB (agentBBundle qx qy q))])
        p := by
  rw [isEdgeworthParetoOptimal_def, Multiobjective.isEfficient_iff_forall_lt]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, OrderDual.toDual_le,
    OrderDual.toDual_lt]
  refine and_congr_right fun _ ↦ forall₂_congr fun p' _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hAB, hBA⟩ ⟨hAle, hBle⟩
    exact ⟨fun hAlt ↦ not_lt_of_ge hBle (hAB hAlt), fun hBlt ↦ not_lt_of_ge hAle (hBA hBlt)⟩
  · intro h
    refine ⟨fun hAlt ↦ lt_of_not_ge fun hBle ↦ (h ⟨hAlt.le, hBle⟩).1 hAlt,
      fun hBlt ↦ lt_of_not_ge fun hAle ↦ (h ⟨hAle, hBlt.le⟩).2 hBlt⟩

/-- The literal utility-difference quotient condition for Pareto optimality of `p` under utility
functions `uA` and `uB`, requiring `(uA (x', y') - uA p) / (uB (qx - x', qy - y') - uB (qx - p.1,
qy - p.2)) < 0` for all `x' ≠ p.1` and `y' ≠ p.2`. -/
def LiteralEdgeworthParetoRatio (qx qy : ℝ) (uA uB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ x' y' : ℝ, x' ≠ p.1 → y' ≠ p.2 →
    (uA (x', y') - uA p) / (uB (qx - x', qy - y') - uB (qx - p.1, qy - p.2)) < 0

/-- Definitional equality for `LiteralEdgeworthParetoRatio`. -/
theorem literalEdgeworthParetoRatio_def (qx qy : ℝ) (uA uB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    LiteralEdgeworthParetoRatio qx qy uA uB p =
      (∀ x' y' : ℝ, x' ≠ p.1 → y' ≠ p.2 →
        (uA (x', y') - uA p) / (uB (qx - x', qy - y') - uB (qx - p.1, qy - p.2)) < 0) :=
  rfl

end ParetoOptimality

/-! ### Cobb-Douglas benchmark economy -/

section CobbDouglasBenchmark

/-- Symmetrical Cobb-Douglas utility function `u(x, y) = x * y`. -/
def cobbDouglasU (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2

/-- Definitional equality for `cobbDouglasU`. -/
theorem cobbDouglasU_def (p : ℝ × ℝ) :
    cobbDouglasU p = p.1 * p.2 :=
  rfl

/-- Evaluation lemma for `cobbDouglasU`. -/
@[simp, grind =]
theorem cobbDouglasU_apply (p : ℝ × ℝ) :
    cobbDouglasU p = p.1 * p.2 :=
  rfl

/-- Initial allocation `ω_A = (6, 2)` in the two-good Cobb-Douglas benchmark economy. -/
def omegaA : ℝ × ℝ :=
  (6, 2)

/-- Definitional equality for `omegaA`. -/
theorem omegaA_def : omegaA = (6, 2) :=
  rfl

/-- Pareto-optimal allocation `Ω = (4, 3)` in the two-good Cobb-Douglas benchmark economy. -/
def omegaStar : ℝ × ℝ :=
  (4, 3)

/-- Definitional equality for `omegaStar`. -/
theorem omegaStar_def : omegaStar = (4, 3) :=
  rfl

/-- The initial allocation `omegaA = (6, 2)` lies in the Edgeworth box `[0, 8] × [0, 6]`. -/
theorem omegaA_mem_edgeworthBox :
    omegaA ∈ edgeworthBox 8 6 := by
  simp only [omegaA, mem_edgeworthBox_iff]
  norm_num

/-- The allocation `omegaStar = (4, 3)` lies in the Edgeworth box `[0, 8] × [0, 6]`. -/
theorem omegaStar_mem_edgeworthBox :
    omegaStar ∈ edgeworthBox 8 6 := by
  simp only [omegaStar, mem_edgeworthBox_iff]
  norm_num

/-- In the `[0, 8] × [0, 6]` Cobb-Douglas economy, `omegaStar = (4, 3)` Pareto-dominates
`omegaA = (6, 2)`: agent `A` is indifferent (`12 ≤ 12`) while agent `B` is strictly better off
(`8 < 12`). -/
theorem cobbDouglas_omegaStar_dominates_omegaA :
    cobbDouglasU omegaA ≤ cobbDouglasU omegaStar ∧
      cobbDouglasU (agentBBundle 8 6 omegaA) < cobbDouglasU (agentBBundle 8 6 omegaStar) := by
  simp only [omegaA, omegaStar, cobbDouglasU_apply, agentBBundle_apply]
  norm_num

/-- In the `[0, 8] × [0, 6]` Cobb-Douglas economy, the initial allocation `omegaA = (6, 2)` is not
Pareto optimal. -/
theorem not_isEdgeworthParetoOptimal_cobbDouglas_omegaA :
    ¬ IsEdgeworthParetoOptimal 8 6 cobbDouglasU cobbDouglasU omegaA := by
  intro hopt
  have hdom := cobbDouglas_omegaStar_dominates_omegaA
  have hlt := (hopt.2 omegaStar omegaStar_mem_edgeworthBox).2 hdom.2
  linarith [hdom.1]

/-- In the `[0, 8] × [0, 6]` Cobb-Douglas economy, the allocation `omegaStar = (4, 3)` is Pareto
optimal. -/
theorem isEdgeworthParetoOptimal_cobbDouglas_omegaStar :
    IsEdgeworthParetoOptimal 8 6 cobbDouglasU cobbDouglasU omegaStar := by
  refine ⟨omegaStar_mem_edgeworthBox, fun p' hp' ↦ ?_⟩
  simp only [omegaStar, cobbDouglasU_apply, agentBBundle_apply, mem_edgeworthBox_iff] at hp' ⊢
  rcases hp' with ⟨hx0, hx8, hy0, hy6⟩
  have hsqA : 0 ≤ (3 * p'.1 - 4 * p'.2) ^ 2 := sq_nonneg _
  have hsqB : 0 ≤ (3 * (8 - p'.1) - 4 * (6 - p'.2)) ^ 2 := sq_nonneg _
  constructor
  · intro hA
    have hsA : 24 < 3 * p'.1 + 4 * p'.2 := by nlinarith
    have hsB : 3 * (8 - p'.1) + 4 * (6 - p'.2) < 24 := by linarith
    have hsB0 : 0 ≤ 3 * (8 - p'.1) + 4 * (6 - p'.2) := by linarith
    nlinarith
  · intro hB
    have hsB : 24 < 3 * (8 - p'.1) + 4 * (6 - p'.2) := by nlinarith
    have hsA : 3 * p'.1 + 4 * p'.2 < 24 := by linarith
    have hsA0 : 0 ≤ 3 * p'.1 + 4 * p'.2 := by linarith
    nlinarith

/-- The literal ratio condition fails at `omegaStar = (4, 3)` in the `[0, 8] × [0, 6]`
Cobb-Douglas economy: at `(11 / 2, 2)`, both agents' utilities strictly decrease (`11 < 12` and
`10 < 12`), making the utility-difference quotient equal to `1 / 2 > 0`. -/
theorem not_literalEdgeworthParetoRatio_cobbDouglas_omegaStar :
    ¬ LiteralEdgeworthParetoRatio 8 6 cobbDouglasU cobbDouglasU omegaStar := by
  intro hratio
  have h := hratio (11 / 2) 2 (by simp [omegaStar]; norm_num) (by simp [omegaStar])
  simp only [omegaStar, cobbDouglasU_apply] at h
  norm_num at h

/-- In the `[0, 8] × [0, 6]` Cobb-Douglas economy, `omegaA = (6, 2)` lies on agent `A`'s
indifference curve of utility level `12`. -/
theorem omegaA_mem_indifferenceCurveA :
    omegaA ∈ indifferenceCurveA cobbDouglasU 12 := by
  simp only [omegaA, mem_indifferenceCurveA_iff, cobbDouglasU_apply]
  norm_num

/-- In the `[0, 8] × [0, 6]` Cobb-Douglas economy, `omegaA = (6, 2)` lies on agent `B`'s
indifference curve of utility level `8`. -/
theorem omegaA_mem_indifferenceCurveB :
    omegaA ∈ indifferenceCurveB 8 6 cobbDouglasU 8 := by
  simp only [omegaA, mem_indifferenceCurveB_iff, cobbDouglasU_apply]
  norm_num

/-- In the `[0, 8] × [0, 6]` Cobb-Douglas economy, `omegaStar = (4, 3)` lies on agent `A`'s
indifference curve of utility level `12`. -/
theorem omegaStar_mem_indifferenceCurveA :
    omegaStar ∈ indifferenceCurveA cobbDouglasU 12 := by
  simp only [omegaStar, mem_indifferenceCurveA_iff, cobbDouglasU_apply]
  norm_num

/-- In the `[0, 8] × [0, 6]` Cobb-Douglas economy, `omegaStar = (4, 3)` lies on agent `B`'s
indifference curve of utility level `12`. -/
theorem omegaStar_mem_indifferenceCurveB :
    omegaStar ∈ indifferenceCurveB 8 6 cobbDouglasU 12 := by
  simp only [omegaStar, mem_indifferenceCurveB_iff, cobbDouglasU_apply]
  norm_num

end CobbDouglasBenchmark

end Papers.arxiv_2504_11484
