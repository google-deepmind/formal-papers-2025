module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sezen Ece Kayacık, Beste Basciftci, Albert
   H. Schrotenboer, Iris F. A. Vis, Evrim Ursavas, "Hydrogen Network Expansion Planning
   considering the Chicken-and-egg Dilemma and Market Uncertainty", arXiv:2501.03744 (v2),
   https://arxiv.org/abs/2501.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03744.Reformulations

/-!
# Bounded Location-Based and Capacity-Based Reformulations (Appendices A–B, Theorems 4–5)

This module formalizes Appendices A and B of `arXiv:2501.03744v2` under standard Lean axioms,
building on `Papers.arxiv_2501_03744.Reformulations`:

1. **Bounded location-based moment reformulation (Appendix A, Theorem 4)**:
   - `validBoundedMomentBigM` (`validBoundedMomentBigM_pos`), `IsBoundedMinFeasible`,
     `boundedReformulationObj`, and **Theorem 4** (`bounded_moment_reformulation`).
2. **Capacity-based reformulation (Appendix B, Theorem 5 & bounded variant)**:
   - `IsCapMcCormickFeasible`, `capReformulationObj`, **Theorem 5**
     (`capacity_based_reformulation`), `validBoundedCapBigM`, `IsBoundedCapMinFeasible`, and
     `bounded_capacity_based_reformulation`.

## Main declarations

- `validBoundedMomentBigM`, `validBoundedMomentBigM_pos`, `IsBoundedMinFeasible`,
  `boundedReformulationObj`, `bounded_moment_reformulation`.
- `IsCapMcCormickFeasible`, `capReformulationObj`, `capacity_based_reformulation`,
  `validBoundedCapBigM`, `IsBoundedCapMinFeasible`, `bounded_capacity_based_reformulation`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Appendix A: `(26)` (`boundedLocMoment`), `(28a)`–`(28g)` (`IsBoundedMinFeasible`), and Theorem 4.
- Appendix B: `(30)` (`unboundedCapMoment`), `(31)` (`capReformulationObj`), `(32a)`–`(32d)`
  (`IsCapMcCormickFeasible`), and Theorem 5 / `(33)` (`capacity_based_reformulation`).

## Formalization Notes

See `README.md#formalization-notes` regarding `RangeIdx`, explicit Big-M bounds, and minor
Appendix B typographic repairs in `(32a)`–`(32d)`.
-/

public section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2501_03744

/-! ### 1. Bounded Location-Based Moment Reformulation (Appendix A, Theorem 4) -/

/-- Explicit Big-M bound for binary-linearizing the piecewise-linear bounded location-based moment
products given `(lamL, barB, βbar₁, βbar₂)`. -/
def validBoundedMomentBigM {Supply Demand : Type*} [Fintype Supply] [Fintype Demand] {T : ℕ}
    (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ)
    (βbar₁ βbar₂ : Demand → Fin T → ℝ) : ℝ :=
  (∑ j : Demand, ∑ t : Fin T, (|barB j t| + |βbar₁ j t| + |βbar₂ j t| +
    (|barB j t| + 1) * (|βbar₁ j t| + 1) +
    ∑ i : Supply, |lamL i j| * (1 + |βbar₁ j t| + |βbar₂ j t|))) + 1

/-- Strict positivity of `validBoundedMomentBigM`. -/
theorem validBoundedMomentBigM_pos {Supply Demand : Type*} [Fintype Supply] [Fintype Demand]
    {T : ℕ} (lamL : Supply → Demand → ℝ) (barB βbar₁ βbar₂ : Demand → Fin T → ℝ) :
    0 < validBoundedMomentBigM lamL barB βbar₁ βbar₂ := by
  dsimp [validBoundedMomentBigM]
  have hnn : 0 ≤ ∑ j : Demand, ∑ t : Fin T, (|barB j t| + |βbar₁ j t| + |βbar₂ j t| +
      (|barB j t| + 1) * (|βbar₁ j t| + 1) +
      ∑ i : Supply, |lamL i j| * (1 + |βbar₁ j t| + |βbar₂ j t|)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  linarith

/-- Binary Big-M epigraph/hypograph linearization constraints representing
`Υ₁ j t = min((∑ i, lamL i j * x i t) * β₁ j t, barB j t * β₁ j t)` and upper-bounding `Υ₂ j t`
by `min((∑ i, lamL i j * x i t) * β₂ j t, barB j t * β₂ j t)`. -/
def IsBoundedMinFeasible {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ) (M : ℝ)
    (x : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ)
    (Υ₁ Υ₂ a : Demand → Fin T → ℝ) : Prop :=
  (∀ j t, ∑ i : Supply, lamL i j * x i t ≤ barB j t + M * a j t) ∧
  (∀ j t, barB j t - M * (1 - a j t) ≤ ∑ i : Supply, lamL i j * x i t) ∧
  (∀ j t, ∑ i : Supply, lamL i j * Φ₁ i j t ≤ Υ₁ j t + M * a j t) ∧
  (∀ j t, barB j t * β₁ j t ≤ Υ₁ j t + M * (1 - a j t)) ∧
  (∀ j t, Υ₂ j t ≤ ∑ i : Supply, lamL i j * Φ₂ i j t) ∧
  (∀ j t, Υ₂ j t ≤ barB j t * β₂ j t) ∧
  (∀ j t, 0 ≤ Υ₁ j t ∧ 0 ≤ Υ₂ j t ∧ Optimization.IsBinary (a j t))

lemma isBoundedMinFeasible_def {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ) (M : ℝ)
    (x : Supply → Fin T → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ)
    (Υ₁ Υ₂ a : Demand → Fin T → ℝ) :
    IsBoundedMinFeasible lamL barB M x β₁ β₂ Φ₁ Φ₂ Υ₁ Υ₂ a =
      ((∀ j t, ∑ i : Supply, lamL i j * x i t ≤ barB j t + M * a j t) ∧
      (∀ j t, barB j t - M * (1 - a j t) ≤ ∑ i : Supply, lamL i j * x i t) ∧
      (∀ j t, ∑ i : Supply, lamL i j * Φ₁ i j t ≤ Υ₁ j t + M * a j t) ∧
      (∀ j t, barB j t * β₁ j t ≤ Υ₁ j t + M * (1 - a j t)) ∧
      (∀ j t, Υ₂ j t ≤ ∑ i : Supply, lamL i j * Φ₂ i j t) ∧
      (∀ j t, Υ₂ j t ≤ barB j t * β₂ j t) ∧
      (∀ j t, 0 ≤ Υ₁ j t ∧ 0 ≤ Υ₂ j t ∧ Optimization.IsBinary (a j t))) := by rfl

/-- Linearized objective function for the bounded moment reformulation in terms of auxiliary
variables `Υ₁, Υ₂`. -/
def boundedReformulationObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ Υ₁ Υ₂ : Demand → Fin T → ℝ) : ℝ :=
  firstStageCost P x y + α +
    ∑ t : Fin T, ∑ j : Demand,
      (barMu j t * β₁ j t + barMu j t * Υ₁ j t + P.meanRadius j t * β₁ j t -
        barMu j t * β₂ j t - barMu j t * Υ₂ j t + P.meanRadius j t * β₂ j t)

lemma boundedReformulationObj_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ Υ₁ Υ₂ : Demand → Fin T → ℝ) :
    boundedReformulationObj P barMu x y α β₁ β₂ Υ₁ Υ₂ =
      firstStageCost P x y + α +
        ∑ t : Fin T, ∑ j : Demand,
          (barMu j t * β₁ j t + barMu j t * Υ₁ j t + P.meanRadius j t * β₁ j t -
            barMu j t * β₂ j t - barMu j t * Υ₂ j t + P.meanRadius j t * β₂ j t) := by rfl

private lemma momentDualObj_bounded_le_boundedReformulationObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ)
    (hMu : ∀ j t, 0 ≤ barMu j t)
    {βbar₁ βbar₂ : Demand → Fin T → ℝ} {M : ℝ}
    {x y : Supply → Fin T → ℝ} (hx : ∀ i t, Optimization.IsBinary (x i t))
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ} (hb1 : ∀ j t, 0 ≤ β₁ j t) (hb2 : ∀ j t, 0 ≤ β₂ j t)
    {Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ}
    {Υ₁ Υ₂ a : Demand → Fin T → ℝ}
    (hmc : IsMcCormickFeasible βbar₁ βbar₂ x β₁ β₂ Φ₁ Φ₂)
    (hbm : IsBoundedMinFeasible lamL barB M x β₁ β₂ Φ₁ Φ₂ Υ₁ Υ₂ a) :
    firstStageCost P x y +
        momentDualObjective P (boundedLocMoment barMu lamL barB x) α β₁ β₂ ≤
      boundedReformulationObj P barMu x y α β₁ β₂ Υ₁ Υ₂ := by
  rw [momentDualObjective_def, boundedReformulationObj_def]
  have hsum : ∑ t : Fin T, ∑ j : Demand,
      (β₁ j t * (boundedLocMoment barMu lamL barB x j t + P.meanRadius j t) -
        β₂ j t * (boundedLocMoment barMu lamL barB x j t - P.meanRadius j t)) ≤
      ∑ t : Fin T, ∑ j : Demand,
        (barMu j t * β₁ j t + barMu j t * Υ₁ j t + P.meanRadius j t * β₁ j t -
          barMu j t * β₂ j t - barMu j t * Υ₂ j t + P.meanRadius j t * β₂ j t) := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hphi1 : ∑ i : Supply, lamL i j * Φ₁ i j t =
        (∑ i : Supply, lamL i j * x i t) * β₁ j t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [(isMcCormickFeasible_mul_eq hx hmc i j t).1]; ring
    have hphi2 : ∑ i : Supply, lamL i j * Φ₂ i j t =
        (∑ i : Supply, lamL i j * x i t) * β₂ j t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [(isMcCormickFeasible_mul_eq hx hmc i j t).2]; ring
    have hmin_eq : boundedLocMoment barMu lamL barB x j t =
        barMu j t + barMu j t * min (∑ i : Supply, lamL i j * x i t) (barB j t) := by
      rw [boundedLocMoment_apply, mul_add, mul_one, mul_add, mul_one,
        mul_min_of_nonneg _ _ (hMu j t)]
      exact min_add_add_left _ _ _
    have hΥ₁ : min ((∑ i : Supply, lamL i j * x i t) * β₁ j t) (barB j t * β₁ j t) ≤ Υ₁ j t := by
      rcases hbm.2.2.2.2.2.2 j t with ⟨_, _, ha0 | ha1⟩
      · have h3 := hbm.2.2.1 j t
        rw [ha0, mul_zero, add_zero, hphi1] at h3
        exact (min_le_left _ _).trans h3
      · have h4 := hbm.2.2.2.1 j t
        rw [ha1, sub_self, mul_zero, add_zero] at h4
        exact (min_le_right _ _).trans h4
    have hΥ₂ : Υ₂ j t ≤ min ((∑ i : Supply, lamL i j * x i t) * β₂ j t) (barB j t * β₂ j t) := by
      refine le_min ?_ (hbm.2.2.2.2.2.1 j t)
      rw [← hphi2]; exact hbm.2.2.2.2.1 j t
    have hmin1 : min (∑ i : Supply, lamL i j * x i t) (barB j t) * β₁ j t =
        min ((∑ i : Supply, lamL i j * x i t) * β₁ j t) (barB j t * β₁ j t) :=
      min_mul_of_nonneg _ _ (hb1 j t)
    have hmin2 : min (∑ i : Supply, lamL i j * x i t) (barB j t) * β₂ j t =
        min ((∑ i : Supply, lamL i j * x i t) * β₂ j t) (barB j t * β₂ j t) :=
      min_mul_of_nonneg _ _ (hb2 j t)
    rw [hmin_eq]
    nlinarith [hMu j t, hmin1, hmin2, hΥ₁, hΥ₂]
  linarith

private lemma exists_isBoundedMinFeasible_eq {Supply Demand : Type*} [Fintype Supply]
    [Fintype Demand] {T : ℕ} (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ)
    (hlam : ∀ i j, 0 ≤ lamL i j) (hB : ∀ j t, 0 ≤ barB j t)
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {x : Supply → Fin T → ℝ} (hx : ∀ i t, Optimization.IsBinary (x i t))
    {β₁ β₂ : Demand → Fin T → ℝ}
    (hb1 : ∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ βbar₁ j t)
    (hb2 : ∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ βbar₂ j t) :
    let M : ℝ := validBoundedMomentBigM lamL barB βbar₁ βbar₂
    ∃ Υ₁ Υ₂ a : Demand → Fin T → ℝ,
      IsBoundedMinFeasible lamL barB M x β₁ β₂
        (fun i j t ↦ x i t * β₁ j t) (fun i j t ↦ x i t * β₂ j t) Υ₁ Υ₂ a ∧
      (∀ j t, Υ₁ j t = min ((∑ i : Supply, lamL i j * x i t) * β₁ j t) (barB j t * β₁ j t) ∧
        Υ₂ j t = min ((∑ i : Supply, lamL i j * x i t) * β₂ j t) (barB j t * β₂ j t)) := by
  intro M
  let Υ₁ : Demand → Fin T → ℝ := fun j t ↦
    min ((∑ i : Supply, lamL i j * x i t) * β₁ j t) (barB j t * β₁ j t)
  let Υ₂ : Demand → Fin T → ℝ := fun j t ↦
    min ((∑ i : Supply, lamL i j * x i t) * β₂ j t) (barB j t * β₂ j t)
  let a : Demand → Fin T → ℝ := fun j t ↦
    if barB j t < ∑ i : Supply, lamL i j * x i t then 1 else 0
  have hM_ge : ∀ j t,
      |∑ i : Supply, lamL i j * x i t - barB j t| ≤ M ∧
      |(∑ i : Supply, lamL i j * x i t) * β₁ j t - barB j t * β₁ j t| ≤ M := by
    intro j t
    have hs_nn : 0 ≤ ∑ i : Supply, lamL i j * x i t :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i j) (hx i t).nonneg
    have hs_le : ∑ i : Supply, lamL i j * x i t ≤ ∑ i : Supply, |lamL i j| :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [abs_of_nonneg (hlam i j)]
        exact mul_le_of_le_one_right (hlam i j) (hx i t).le_one
    have hnn_term : ∀ j' : Demand, ∀ t' : Fin T,
        0 ≤ |barB j' t'| + |βbar₁ j' t'| + |βbar₂ j' t'| +
          (|barB j' t'| + 1) * (|βbar₁ j' t'| + 1) +
          ∑ i : Supply, |lamL i j'| * (1 + |βbar₁ j' t'| + |βbar₂ j' t'|) := fun j' t' ↦
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        (mul_nonneg (by linarith [abs_nonneg (barB j' t')])
          (by linarith [abs_nonneg (βbar₁ j' t')])))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
          (by linarith [abs_nonneg (βbar₁ j' t'), abs_nonneg (βbar₂ j' t')]))
    have hterm_bd : |barB j t| + |βbar₁ j t| + |βbar₂ j t| +
          (|barB j t| + 1) * (|βbar₁ j t| + 1) +
          ∑ i : Supply, |lamL i j| * (1 + |βbar₁ j t| + |βbar₂ j t|) ≤
        ∑ j' : Demand, ∑ t' : Fin T, (|barB j' t'| + |βbar₁ j' t'| + |βbar₂ j' t'| +
          (|barB j' t'| + 1) * (|βbar₁ j' t'| + 1) +
          ∑ i : Supply, |lamL i j'| * (1 + |βbar₁ j' t'| + |βbar₂ j' t'|)) := by
      have hsub1 := Finset.single_le_sum (f := fun t' : Fin T ↦ |barB j t'| + |βbar₁ j t'| +
          |βbar₂ j t'| + (|barB j t'| + 1) * (|βbar₁ j t'| + 1) +
          ∑ i : Supply, |lamL i j| * (1 + |βbar₁ j t'| + |βbar₂ j t'|))
        (fun t' _ ↦ hnn_term j t') (Finset.mem_univ t)
      have hsub2 := Finset.single_le_sum (f := fun j' : Demand ↦ ∑ t' : Fin T, (|barB j' t'| +
          |βbar₁ j' t'| + |βbar₂ j' t'| + (|barB j' t'| + 1) * (|βbar₁ j' t'| + 1) +
          ∑ i : Supply, |lamL i j'| * (1 + |βbar₁ j' t'| + |βbar₂ j' t'|)))
        (fun j' _ ↦ Finset.sum_nonneg fun t' _ ↦ hnn_term j' t') (Finset.mem_univ j)
      exact hsub1.trans hsub2
    have h1 : |∑ i : Supply, lamL i j * x i t - barB j t| ≤ M := by
      have hmul_sum : ∑ i : Supply, |lamL i j| ≤
          ∑ i : Supply, |lamL i j| * (1 + |βbar₁ j t| + |βbar₂ j t|) :=
        Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (abs_nonneg _)
          (by linarith [abs_nonneg (βbar₁ j t), abs_nonneg (βbar₂ j t)])
      have habs : |∑ i : Supply, lamL i j * x i t - barB j t| ≤
          ∑ i : Supply, lamL i j * x i t + barB j t :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hs_nn, abs_of_nonneg (hB j t)])
      have hrest : 0 ≤ |βbar₁ j t| + |βbar₂ j t| + (|barB j t| + 1) * (|βbar₁ j t| + 1) :=
        add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg (by linarith [abs_nonneg (barB j t)])
            (by linarith [abs_nonneg (βbar₁ j t)]))
      have hle_b := le_abs_self (barB j t)
      dsimp [M, validBoundedMomentBigM]
      linarith
    have h2 : |(∑ i : Supply, lamL i j * x i t) * β₁ j t - barB j t * β₁ j t| ≤ M := by
      have hb1_abs : β₁ j t ≤ |βbar₁ j t| := (hb1 j t).2.trans (le_abs_self _)
      calc |(∑ i : Supply, lamL i j * x i t) * β₁ j t - barB j t * β₁ j t|
          ≤ (∑ i : Supply, lamL i j * x i t) * β₁ j t + barB j t * β₁ j t :=
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg (mul_nonneg hs_nn (hb1 j t).1),
                abs_of_nonneg (mul_nonneg (hB j t) (hb1 j t).1)])
        _ ≤ (∑ i : Supply, |lamL i j|) * |βbar₁ j t| + |barB j t| * |βbar₁ j t| :=
            add_le_add
              (mul_le_mul hs_le hb1_abs (hb1 j t).1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              (mul_le_mul (le_abs_self _) hb1_abs (hb1 j t).1 (abs_nonneg _))
        _ ≤ (∑ i : Supply, |lamL i j| * (1 + |βbar₁ j t| + |βbar₂ j t|)) +
              (|barB j t| + 1) * (|βbar₁ j t| + 1) := by
            refine add_le_add ?_ (by nlinarith [abs_nonneg (barB j t), abs_nonneg (βbar₁ j t)])
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (by linarith [abs_nonneg (βbar₂ j t)]) (abs_nonneg _)
        _ ≤ M := by
            have hrest : 0 ≤ |barB j t| + |βbar₁ j t| + |βbar₂ j t| :=
              add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
            dsimp [M, validBoundedMomentBigM]
            linarith [hterm_bd]
    exact ⟨h1, h2⟩
  refine ⟨Υ₁, Υ₂, a, ⟨fun j t ↦ ?_, fun j t ↦ ?_, fun j t ↦ ?_, fun j t ↦ ?_,
      fun j t ↦ ?_, fun j t ↦ ?_, fun j t ↦ ⟨?_, ?_, ?_⟩⟩, fun j t ↦ ⟨rfl, rfl⟩⟩
  · dsimp [a]; split_ifs with hlt
    · have hbd := (abs_le.mp (hM_ge j t).1).2
      rw [mul_one]; linarith
    · push Not at hlt; rw [mul_zero, add_zero]; exact hlt
  · dsimp [a]; split_ifs with hlt
    · rw [sub_self, mul_zero, sub_zero]; exact hlt.le
    · push Not at hlt
      have hbd := (abs_le.mp (hM_ge j t).1).1
      rw [sub_zero, mul_one]; linarith
  · have hsum_eq : ∑ i : Supply, lamL i j * (x i t * β₁ j t) =
        (∑ i : Supply, lamL i j * x i t) * β₁ j t := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]; dsimp [Υ₁, a]; split_ifs with hlt
    · rw [min_eq_right (mul_le_mul_of_nonneg_right hlt.le (hb1 j t).1), mul_one]
      linarith [(abs_le.mp (hM_ge j t).2).2]
    · push Not at hlt
      rw [min_eq_left (mul_le_mul_of_nonneg_right hlt (hb1 j t).1), mul_zero, add_zero]
  · dsimp [Υ₁, a]; split_ifs with hlt
    · rw [min_eq_right (mul_le_mul_of_nonneg_right hlt.le (hb1 j t).1), sub_self, mul_zero,
        add_zero]
    · push Not at hlt
      rw [min_eq_left (mul_le_mul_of_nonneg_right hlt (hb1 j t).1), sub_zero, mul_one]
      linarith [(abs_le.mp (hM_ge j t).2).1]
  · have hsum_eq : ∑ i : Supply, lamL i j * (x i t * β₂ j t) =
        (∑ i : Supply, lamL i j * x i t) * β₂ j t := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]; exact min_le_left _ _
  · exact min_le_right _ _
  · exact le_min (mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i j) (hx i t).nonneg)
      (hb1 j t).1) (mul_nonneg (hB j t) (hb1 j t).1)
  · exact le_min (mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i j) (hx i t).nonneg)
      (hb2 j t).1) (mul_nonneg (hB j t) (hb2 j t).1)
  · dsimp [a]; split_ifs
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero

private lemma kkt_cut_iff_isMomentDualFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y₀ : Supply → Fin T → ℝ} (hy_nn : ∀ i t, 0 ≤ y₀ i t)
    (hy_cap : ∀ i t, y₀ i t ≤ max 0 (P.capLimit i t))
    {α₀ : ℝ} {β₁₀ β₂₀ : Demand → Fin T → ℝ}
    (hb1 : ∀ j t, 0 ≤ β₁₀ j t) (hb2 : ∀ j t, 0 ≤ β₂₀ j t) :
    (∀ ξ ∈ demandSupport P,
      sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
        IsKKTLinearFeasible P y₀ ξ (validKKTBigM P)
          h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
        val = kktSubproblemVal P ξ h z v} -
        ∑ t : Fin T, ∑ j : Demand, (β₁₀ j t - β₂₀ j t) * ξ j t ≤ α₀) ↔
      IsMomentDualFeasible P y₀ α₀ β₁₀ β₂₀ := by
  rw [isMomentDualFeasible_iff]
  refine ⟨fun h ↦ ⟨hb1, hb2, fun ξ hξ ↦ ?_⟩, fun ⟨_, _, h⟩ ξ hξ ↦ ?_⟩
  · have hk := recourseValue_eq_sSup_kktLinear hP hy_nn hy_cap hξ
    have hle := h ξ hξ; rw [← hk] at hle; linarith
  · have hk := recourseValue_eq_sSup_kktLinear hP hy_nn hy_cap hξ
    have hle := h ξ hξ; rw [← hk]; linarith

/-- Bounded location-based moment reformulation: under nonnegative baseline demand `barMu ≥ 0`,
nonnegative spillover parameters `lamL ≥ 0`, and nonnegative cap bounds `barB ≥ 0`, `(x, y)`
satisfies `IsRobustOptimal` for `boundedLocMoment` if and only if `(x, y)` extends to an optimal
solution of the linearized MILP-cut formulation with `IsBoundedMinFeasible`, `IsMcCormickFeasible`,
and `IsKKTLinearFeasible`. -/
theorem bounded_moment_reformulation {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ)
    (hMu : ∀ j t, 0 ≤ barMu j t) (hlam : ∀ i j, 0 ≤ lamL i j) (hB : ∀ j t, 0 ≤ barB j t)
    (h_ne : ∀ x y, IsFirstStageFeasible P x y →
      (ambiguitySet P (boundedLocMoment barMu lamL barB x)).Nonempty)
    (x y : Supply → Fin T → ℝ) :
    let M : ℝ := validBoundedMomentBigM lamL barB (validBetaBoundFn P) (validBetaBoundFn P)
    IsRobustOptimal P (fun x _ ↦ boundedLocMoment barMu lamL barB x) x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ, ∃ Φ₁ Φ₂ : Supply → Demand → Fin T → ℝ,
      ∃ Υ₁ Υ₂ a : Demand → Fin T → ℝ,
        IsFirstStageFeasible P x y ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
        IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x β₁ β₂ Φ₁ Φ₂ ∧
        IsBoundedMinFeasible lamL barB M x β₁ β₂ Φ₁ Φ₂ Υ₁ Υ₂ a ∧
        (∀ ξ ∈ demandSupport P,
          sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
            IsKKTLinearFeasible P y ξ (validKKTBigM P)
              h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
            val = kktSubproblemVal P ξ h z v} -
            ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t ≤ α) ∧
        ∀ x' y' α' β₁' β₂' Φ₁' Φ₂' Υ₁' Υ₂' a',
          IsFirstStageFeasible P x' y' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validBetaBound P t) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validBetaBound P t) →
          IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) x' β₁' β₂' Φ₁' Φ₂' →
          IsBoundedMinFeasible lamL barB M x' β₁' β₂' Φ₁' Φ₂' Υ₁' Υ₂' a' →
          (∀ ξ ∈ demandSupport P,
            sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
              IsKKTLinearFeasible P y' ξ (validKKTBigM P)
                h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
              val = kktSubproblemVal P ξ h z v} -
              ∑ t : Fin T, ∑ j : Demand, (β₁' j t - β₂' j t) * ξ j t ≤ α') →
          boundedReformulationObj P barMu x y α β₁ β₂ Υ₁ Υ₂ ≤
            boundedReformulationObj P barMu x' y' α' β₁' β₂' Υ₁' Υ₂' := by
  intro M
  have hy_cap_of_feas : ∀ {x₀ y₀ : Supply → Fin T → ℝ}, IsFirstStageFeasible P x₀ y₀ →
      ∀ i t, y₀ i t ≤ max 0 (P.capLimit i t) := fun hfeas i t ↦
    (hfeas.y_le_capLimit hP.capLimit_nonneg i t).trans (le_max_right _ _)
  have hexact_obj : ∀ {x₀ y₀ : Supply → Fin T → ℝ} (hx₀ : ∀ i t, Optimization.IsBinary (x₀ i t))
      {α₀ : ℝ} {β₁₀ β₂₀ : Demand → Fin T → ℝ}
      (hb1₀ : ∀ j t, 0 ≤ β₁₀ j t) (hb2₀ : ∀ j t, 0 ≤ β₂₀ j t)
      {Υ₁₀ Υ₂₀ : Demand → Fin T → ℝ}
      (hmin1 : ∀ j t, Υ₁₀ j t = min ((∑ i : Supply, lamL i j * x₀ i t) * β₁₀ j t)
        (barB j t * β₁₀ j t))
      (hmin2 : ∀ j t, Υ₂₀ j t = min ((∑ i : Supply, lamL i j * x₀ i t) * β₂₀ j t)
        (barB j t * β₂₀ j t)),
      boundedReformulationObj P barMu x₀ y₀ α₀ β₁₀ β₂₀ Υ₁₀ Υ₂₀ =
        firstStageCost P x₀ y₀ +
          momentDualObjective P (boundedLocMoment barMu lamL barB x₀) α₀ β₁₀ β₂₀ := by
    intro x₀ y₀ hx₀ α₀ β₁₀ β₂₀ hb1₀ hb2₀ Υ₁₀ Υ₂₀ hmin1 hmin2
    rw [boundedReformulationObj_def, momentDualObjective_def]
    have hsum : ∑ t : Fin T, ∑ j : Demand,
        (barMu j t * β₁₀ j t + barMu j t * Υ₁₀ j t + P.meanRadius j t * β₁₀ j t -
          barMu j t * β₂₀ j t - barMu j t * Υ₂₀ j t + P.meanRadius j t * β₂₀ j t) =
        ∑ t : Fin T, ∑ j : Demand,
          (β₁₀ j t * (boundedLocMoment barMu lamL barB x₀ j t + P.meanRadius j t) -
            β₂₀ j t * (boundedLocMoment barMu lamL barB x₀ j t - P.meanRadius j t)) := by
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmin1 j t, hmin2 j t, ← min_mul_of_nonneg _ _ (hb1₀ j t),
        ← min_mul_of_nonneg _ _ (hb2₀ j t), boundedLocMoment_apply]
      have hmin_eq : min (barMu j t * (1 + ∑ i : Supply, lamL i j * x₀ i t))
            (barMu j t * (1 + barB j t)) =
          barMu j t + barMu j t * min (∑ i : Supply, lamL i j * x₀ i t) (barB j t) := by
        rw [mul_add, mul_one, mul_add, mul_one, mul_min_of_nonneg _ _ (hMu j t)]
        exact min_add_add_left _ _ _
      rw [hmin_eq]; ring
    rw [hsum]; ring
  rw [monolithic_reformulation_bounded hP (fun x _ ↦ boundedLocMoment barMu lamL barB x) h_ne x y]
  constructor
  · rintro ⟨α, β₁, β₂, hfeas, hdual, hbd, hopt⟩
    rcases isMomentDualFeasible_iff.mp hdual with ⟨hdual1, hdual2, _⟩
    obtain ⟨Υ₁, Υ₂, a, hbm, hmin_eq⟩ := exists_isBoundedMinFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) lamL barB hlam hB
      hfeas.x_isBinary (fun j t ↦ ⟨hdual1 j t, (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).1⟩)
      (fun j t ↦ ⟨hdual2 j t, (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).2⟩)
    have hmc := exists_isMcCormickFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) hfeas.x_isBinary
      hdual1 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).1)
      hdual2 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).2)
    refine ⟨α, β₁, β₂, (fun i j t ↦ x i t * β₁ j t), (fun i j t ↦ x i t * β₂ j t),
      Υ₁, Υ₂, a, hfeas, fun j t ↦ ⟨hdual1 j t, (hbd j t).1⟩,
      fun j t ↦ ⟨hdual2 j t, (hbd j t).2⟩, hmc, hbm,
      (kkt_cut_iff_isMomentDualFeasible hP hfeas.y_nonneg (hy_cap_of_feas hfeas)
        hdual1 hdual2).mpr hdual,
      fun x' y' α' β₁' β₂' Φ₁' Φ₂' Υ₁' Υ₂' a' hfeas' hb1' hb2' hmc' hbm' hcut' ↦ ?_⟩
    have hdual' := (kkt_cut_iff_isMomentDualFeasible hP hfeas'.y_nonneg (hy_cap_of_feas hfeas')
      (fun j t ↦ (hb1' j t).1) (fun j t ↦ (hb2' j t).1)).mp hcut'
    rw [hexact_obj hfeas.x_isBinary hdual1 hdual2
      (fun j t ↦ (hmin_eq j t).1) (fun j t ↦ (hmin_eq j t).2)]
    have hle1 := hopt x' y' α' β₁' β₂' hfeas' hdual'
    have hle2 := momentDualObj_bounded_le_boundedReformulationObj P barMu lamL barB hMu
      (α := α') (y := y') hfeas'.x_isBinary (fun j t ↦ (hb1' j t).1)
      (fun j t ↦ (hb2' j t).1) hmc' hbm'
    linarith
  · rintro ⟨α, β₁, β₂, Φ₁, Φ₂, Υ₁, Υ₂, a, hfeas, hb1, hb2, hmc, hbm, hcut, hopt⟩
    have hdual : IsMomentDualFeasible P y α β₁ β₂ :=
      (kkt_cut_iff_isMomentDualFeasible hP hfeas.y_nonneg (hy_cap_of_feas hfeas)
        (fun j t ↦ (hb1 j t).1) (fun j t ↦ (hb2 j t).1)).mp hcut
    refine ⟨α, β₁, β₂, hfeas, hdual, fun j t ↦ ⟨(hb1 j t).2, (hb2 j t).2⟩,
      fun x' y' α' β₁' β₂' hfeas' hdual' ↦ ?_⟩
    obtain ⟨α_b, β₁_b, β₂_b, hdual_b, hbd_b, heq_b⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas'.y_nonneg (h_ne x' y' hfeas')
    rcases isMomentDualFeasible_iff.mp hdual_b with ⟨hdual_b1, hdual_b2, _⟩
    have hle_b : momentDualObjective P (boundedLocMoment barMu lamL barB x') α_b β₁_b β₂_b ≤
        momentDualObjective P (boundedLocMoment barMu lamL barB x') α' β₁' β₂' := by
      rw [heq_b]
      exact worstCaseExpectedCost_le_momentDualObjective hP hfeas'.y_nonneg
        (h_ne x' y' hfeas') hdual'
    obtain ⟨Υ₁_b, Υ₂_b, a_b, hbm_b, hmin_b⟩ := exists_isBoundedMinFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) lamL barB hlam hB
      hfeas'.x_isBinary
      (fun j t ↦ ⟨hdual_b1 j t, (validBetaBoundFn_apply P j t).symm ▸ (hbd_b j t).1⟩)
      (fun j t ↦ ⟨hdual_b2 j t, (validBetaBoundFn_apply P j t).symm ▸ (hbd_b j t).2⟩)
    have hmc_b := exists_isMcCormickFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) hfeas'.x_isBinary hdual_b1
      (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd_b j t).1)
      hdual_b2 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd_b j t).2)
    have hcut_b := (kkt_cut_iff_isMomentDualFeasible hP hfeas'.y_nonneg (hy_cap_of_feas hfeas')
      hdual_b1 hdual_b2).mpr hdual_b
    have hopt' := hopt x' y' α_b β₁_b β₂_b (fun i j t ↦ x' i t * β₁_b j t)
      (fun i j t ↦ x' i t * β₂_b j t) Υ₁_b Υ₂_b a_b hfeas'
      (fun j t ↦ ⟨hdual_b1 j t, (hbd_b j t).1⟩) (fun j t ↦ ⟨hdual_b2 j t, (hbd_b j t).2⟩)
      hmc_b hbm_b hcut_b
    have hle_cur := momentDualObj_bounded_le_boundedReformulationObj P barMu lamL barB hMu
      (α := α) (y := y) hfeas.x_isBinary (fun j t ↦ (hb1 j t).1)
      (fun j t ↦ (hb2 j t).1) hmc hbm
    rw [hexact_obj hfeas'.x_isBinary hdual_b1 hdual_b2
      (fun j t ↦ (hmin_b j t).1) (fun j t ↦ (hmin_b j t).2)] at hopt'
    linarith

/-! ### 2. Capacity-Based Reformulations (Appendix B, Theorem 5 & Bounded Variant) -/

/-- Exact binary McCormick envelope linearizing `ζ₁ i j t r = e i t r * β₁ j t` and
`ζ₂ i j t r = e i t r * β₂ j t` for capacity-range indicator variables `e`. -/
def IsCapMcCormickFeasible {Supply Demand RangeIdx : Type*} {T : ℕ}
    (βbar₁ βbar₂ : Demand → Fin T → ℝ)
    (e : Supply → Fin T → RangeIdx → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (ζ₁ ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ) : Prop :=
  (∀ i j t r, 0 ≤ ζ₁ i j t r ∧ ζ₁ i j t r ≤ βbar₁ j t * e i t r ∧
    ζ₁ i j t r ≤ β₁ j t ∧ β₁ j t - βbar₁ j t * (1 - e i t r) ≤ ζ₁ i j t r) ∧
  (∀ i j t r, 0 ≤ ζ₂ i j t r ∧ ζ₂ i j t r ≤ βbar₂ j t * e i t r ∧
    ζ₂ i j t r ≤ β₂ j t ∧ β₂ j t - βbar₂ j t * (1 - e i t r) ≤ ζ₂ i j t r)

lemma isCapMcCormickFeasible_def {Supply Demand RangeIdx : Type*} {T : ℕ}
    (βbar₁ βbar₂ : Demand → Fin T → ℝ)
    (e : Supply → Fin T → RangeIdx → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (ζ₁ ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ) :
    IsCapMcCormickFeasible βbar₁ βbar₂ e β₁ β₂ ζ₁ ζ₂ =
      ((∀ i j t r, 0 ≤ ζ₁ i j t r ∧ ζ₁ i j t r ≤ βbar₁ j t * e i t r ∧
        ζ₁ i j t r ≤ β₁ j t ∧ β₁ j t - βbar₁ j t * (1 - e i t r) ≤ ζ₁ i j t r) ∧
      (∀ i j t r, 0 ≤ ζ₂ i j t r ∧ ζ₂ i j t r ≤ βbar₂ j t * e i t r ∧
        ζ₂ i j t r ≤ β₂ j t ∧ β₂ j t - βbar₂ j t * (1 - e i t r) ≤ ζ₂ i j t r)) := by rfl

theorem isCapMcCormickFeasible_mul_eq {Supply Demand RangeIdx : Type*} {T : ℕ}
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {e : Supply → Fin T → RangeIdx → ℝ} (he : ∀ i t r, Optimization.IsBinary (e i t r))
    {β₁ β₂ : Demand → Fin T → ℝ}
    {ζ₁ ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ}
    (hmc : IsCapMcCormickFeasible βbar₁ βbar₂ e β₁ β₂ ζ₁ ζ₂)
    (i : Supply) (j : Demand) (t : Fin T) (r : RangeIdx) :
    ζ₁ i j t r = e i t r * β₁ j t ∧ ζ₂ i j t r = e i t r * β₂ j t := by
  rcases hmc with ⟨h1, h2⟩
  obtain ⟨h1a, h1b, h1c, h1d⟩ := h1 i j t r
  obtain ⟨h2a, h2b, h2c, h2d⟩ := h2 i j t r
  rcases he i t r with he0 | he1
  · rw [he0] at h1b h2b ⊢
    rw [mul_zero] at h1b h2b
    exact ⟨by linarith, by linarith⟩
  · rw [he1] at h1d h2d ⊢
    rw [sub_self, mul_zero, sub_zero] at h1d h2d
    exact ⟨by linarith, by linarith⟩

theorem exists_isCapMcCormickFeasible_eq {Supply Demand RangeIdx : Type*} {T : ℕ}
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {e : Supply → Fin T → RangeIdx → ℝ} (he : ∀ i t r, Optimization.IsBinary (e i t r))
    {β₁ β₂ : Demand → Fin T → ℝ}
    (hβ₁_lo : ∀ j t, 0 ≤ β₁ j t) (hβ₁_hi : ∀ j t, β₁ j t ≤ βbar₁ j t)
    (hβ₂_lo : ∀ j t, 0 ≤ β₂ j t) (hβ₂_hi : ∀ j t, β₂ j t ≤ βbar₂ j t) :
    IsCapMcCormickFeasible βbar₁ βbar₂ e β₁ β₂
      (fun i j t r ↦ e i t r * β₁ j t) (fun i j t r ↦ e i t r * β₂ j t) := by
  refine ⟨fun i j t r ↦ ?_, fun i j t r ↦ ?_⟩ <;> rcases he i t r with he0 | he1
  · simp [he0, hβ₁_lo j t, hβ₁_hi j t]
  · simp [he1, hβ₁_lo j t, hβ₁_hi j t]
  · simp [he0, hβ₂_lo j t, hβ₂_hi j t]
  · simp [he1, hβ₂_lo j t, hβ₂_hi j t]

/-- Linearized objective function for the unbounded capacity-based moment reformulation. -/
def capReformulationObj {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Demand] [Fintype RangeIdx] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (x y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (ζ₁ ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ) : ℝ :=
  firstStageCost P x y + α +
    ∑ t : Fin T, ∑ j : Demand,
      (barMu j t * β₁ j t + barMu j t * ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₁ i j t r +
          P.meanRadius j t * β₁ j t -
        barMu j t * β₂ j t - barMu j t * ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₂ i j t r +
          P.meanRadius j t * β₂ j t)

lemma capReformulationObj_eq_momentDualObjective {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Demand] [Fintype RangeIdx] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    {βbar₁ βbar₂ : Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {e : Supply → Fin T → RangeIdx → ℝ}
    (he : ∀ i t r, Optimization.IsBinary (e i t r))
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ}
    {ζ₁ ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ}
    (hmc : IsCapMcCormickFeasible βbar₁ βbar₂ e β₁ β₂ ζ₁ ζ₂) :
    capReformulationObj P barMu lamC x y α β₁ β₂ ζ₁ ζ₂ =
      firstStageCost P x y +
        momentDualObjective P (unboundedCapMoment barMu lamC e) α β₁ β₂ := by
  dsimp [capReformulationObj]
  rw [momentDualObjective_def]
  have hsum : ∑ t : Fin T, ∑ j : Demand,
      (barMu j t * β₁ j t + barMu j t * ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₁ i j t r +
          P.meanRadius j t * β₁ j t -
        barMu j t * β₂ j t - barMu j t * ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₂ i j t r +
          P.meanRadius j t * β₂ j t) =
      ∑ t : Fin T, ∑ j : Demand,
        (β₁ j t * (unboundedCapMoment barMu lamC e j t + P.meanRadius j t) -
          β₂ j t * (unboundedCapMoment barMu lamC e j t - P.meanRadius j t)) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₁ i j t r =
        (∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r) * β₁ j t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [(isCapMcCormickFeasible_mul_eq he hmc i j t r).1]; ring
    have h2 : ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₂ i j t r =
        (∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r) * β₂ j t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [(isCapMcCormickFeasible_mul_eq he hmc i j t r).2]; ring
    rw [h1, h2, unboundedCapMoment_apply]; ring
  rw [hsum]; ring

/-- Capacity-based continuous reformulation: under `unboundedCapMoment barMu lamC`, capacity-range
indicators `(x, y, e)` satisfy `IsCapRobustOptimal` if and only if they extend to an optimal
solution of the McCormick and Big-M KKT-cut continuous reformulation. -/
theorem capacity_based_reformulation {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Fintype RangeIdx] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (l u : Supply → Fin T → RangeIdx → ℝ) (M : ℝ)
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (h_ne : ∀ x y e, IsCapFirstStageFeasible P l u M x y e →
      (ambiguitySet P (unboundedCapMoment barMu lamC e)).Nonempty)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) :
    IsCapRobustOptimal P l u M (unboundedCapMoment barMu lamC) x y e ↔
      ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ,
      ∃ ζ₁ ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ,
        IsCapFirstStageFeasible P l u M x y e ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
        IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e β₁ β₂ ζ₁ ζ₂ ∧
        (∀ ξ ∈ demandSupport P,
          sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
            IsKKTLinearFeasible P y ξ (validKKTBigM P)
              h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
            val = kktSubproblemVal P ξ h z v} -
            ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t ≤ α) ∧
        ∀ x' y' e' α' β₁' β₂' ζ₁' ζ₂',
          IsCapFirstStageFeasible P l u M x' y' e' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validBetaBound P t) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validBetaBound P t) →
          IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e' β₁' β₂' ζ₁' ζ₂' →
          (∀ ξ ∈ demandSupport P,
            sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
              IsKKTLinearFeasible P y' ξ (validKKTBigM P)
                h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
              val = kktSubproblemVal P ξ h z v} -
              ∑ t : Fin T, ∑ j : Demand, (β₁' j t - β₂' j t) * ξ j t ≤ α') →
          capReformulationObj P barMu lamC x y α β₁ β₂ ζ₁ ζ₂ ≤
            capReformulationObj P barMu lamC x' y' α' β₁' β₂' ζ₁' ζ₂' := by
  have hy_cap_of_feas : ∀ {x₀ y₀ e₀}, IsCapFirstStageFeasible P l u M x₀ y₀ e₀ →
      ∀ i t, y₀ i t ≤ max 0 (P.capLimit i t) := fun hfeas i t ↦
    ((isCapFirstStageFeasible_iff.mp hfeas).1.y_le_capLimit hP.capLimit_nonneg i t).trans
      (le_max_right _ _)
  rw [isCapRobustOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hfeas1 := (isCapFirstStageFeasible_iff.mp hfeas).1
    have hfeas_e := (isCapacityRangeFeasible_iff.mp (isCapFirstStageFeasible_iff.mp hfeas).2).2.2
    obtain ⟨α, β₁, β₂, hdual, hbd, heq⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas1.y_nonneg (h_ne x y e hfeas)
    rcases isMomentDualFeasible_iff.mp hdual with ⟨hdual1, hdual2, _⟩
    have hmc := exists_isCapMcCormickFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) hfeas_e
      hdual1 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).1)
      hdual2 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).2)
    refine ⟨α, β₁, β₂, (fun i j t r ↦ e i t r * β₁ j t), (fun i j t r ↦ e i t r * β₂ j t),
      hfeas, fun j t ↦ ⟨hdual1 j t, (hbd j t).1⟩, fun j t ↦ ⟨hdual2 j t, (hbd j t).2⟩,
      hmc, (kkt_cut_iff_isMomentDualFeasible hP hfeas1.y_nonneg (hy_cap_of_feas hfeas)
        hdual1 hdual2).mpr hdual,
      fun x' y' e' α' β₁' β₂' ζ₁' ζ₂' hfeas' hb1' hb2' hmc' hcut' ↦ ?_⟩
    have hfeas'1 := (isCapFirstStageFeasible_iff.mp hfeas').1
    have hfeas'_e :=
      (isCapacityRangeFeasible_iff.mp (isCapFirstStageFeasible_iff.mp hfeas').2).2.2
    have hdual' := (kkt_cut_iff_isMomentDualFeasible hP hfeas'1.y_nonneg (hy_cap_of_feas hfeas')
      (fun j t ↦ (hb1' j t).1) (fun j t ↦ (hb2' j t).1)).mp hcut'
    have hle' := worstCaseExpectedCost_le_momentDualObjective hP hfeas'1.y_nonneg
      (h_ne x' y' e' hfeas') hdual'
    have hro := hopt x' y' e' hfeas'
    rw [capRobustObjective_apply, capRobustObjective_apply] at hro
    rw [capReformulationObj_eq_momentDualObjective P barMu lamC hfeas_e hmc,
      capReformulationObj_eq_momentDualObjective P barMu lamC hfeas'_e hmc']
    linarith
  · rintro ⟨α, β₁, β₂, ζ₁, ζ₂, hfeas, hb1, hb2, hmc, hcut, hopt⟩
    have hfeas1 := (isCapFirstStageFeasible_iff.mp hfeas).1
    have hfeas_e := (isCapacityRangeFeasible_iff.mp (isCapFirstStageFeasible_iff.mp hfeas).2).2.2
    have hdual : IsMomentDualFeasible P y α β₁ β₂ :=
      (kkt_cut_iff_isMomentDualFeasible hP hfeas1.y_nonneg (hy_cap_of_feas hfeas)
        (fun j t ↦ (hb1 j t).1) (fun j t ↦ (hb2 j t).1)).mp hcut
    refine ⟨hfeas, fun x' y' e' hfeas' ↦ ?_⟩
    have hfeas'1 := (isCapFirstStageFeasible_iff.mp hfeas').1
    have hfeas'_e :=
      (isCapacityRangeFeasible_iff.mp (isCapFirstStageFeasible_iff.mp hfeas').2).2.2
    obtain ⟨α', β₁', β₂', hdual', hbd', heq'⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas'1.y_nonneg
        (h_ne x' y' e' hfeas')
    rcases isMomentDualFeasible_iff.mp hdual' with ⟨hdual'1, hdual'2, _⟩
    have hmc' := exists_isCapMcCormickFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) hfeas'_e
      hdual'1 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd' j t).1)
      hdual'2 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd' j t).2)
    have hcut' := (kkt_cut_iff_isMomentDualFeasible hP hfeas'1.y_nonneg (hy_cap_of_feas hfeas')
      hdual'1 hdual'2).mpr hdual'
    have hopt' := hopt x' y' e' α' β₁' β₂' (fun i j t r ↦ e' i t r * β₁' j t)
      (fun i j t r ↦ e' i t r * β₂' j t) hfeas' (fun j t ↦ ⟨hdual'1 j t, (hbd' j t).1⟩)
      (fun j t ↦ ⟨hdual'2 j t, (hbd' j t).2⟩) hmc' hcut'
    rw [capReformulationObj_eq_momentDualObjective P barMu lamC hfeas_e hmc,
      capReformulationObj_eq_momentDualObjective P barMu lamC hfeas'_e hmc', heq'] at hopt'
    have hle := worstCaseExpectedCost_le_momentDualObjective hP hfeas1.y_nonneg
      (h_ne x y e hfeas) hdual
    rw [capRobustObjective_apply, capRobustObjective_apply]
    linarith

/-- Explicit Big-M bound for binary-linearizing the piecewise-linear bounded capacity-based moment
products. -/
def validBoundedCapBigM {Supply Demand RangeIdx : Type*} [Fintype Supply] [Fintype Demand]
    [Fintype RangeIdx] {T : ℕ}
    (lamC : Supply → Demand → RangeIdx → ℝ) (barB : Demand → Fin T → ℝ)
    (βbar₁ βbar₂ : Demand → Fin T → ℝ) : ℝ :=
  (∑ j : Demand, ∑ t : Fin T, (|barB j t| + |βbar₁ j t| + |βbar₂ j t| +
    (|barB j t| + 1) * (|βbar₁ j t| + 1) +
    ∑ i : Supply, ∑ r : RangeIdx, |lamC i j r| * (1 + |βbar₁ j t| + |βbar₂ j t|))) + 1

/-- Binary Big-M epigraph/hypograph linearization constraints representing the piecewise-linear
bounded capacity-based moment products for capacity-range indicators `e`. -/
def IsBoundedCapMinFeasible {Supply Demand RangeIdx : Type*} [Fintype Supply] [Fintype RangeIdx]
    {T : ℕ} (lamC : Supply → Demand → RangeIdx → ℝ) (barB : Demand → Fin T → ℝ) (M : ℝ)
    (e : Supply → Fin T → RangeIdx → ℝ) (β₁ β₂ : Demand → Fin T → ℝ)
    (ζ₁ ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ)
    (Υ₁ Υ₂ a : Demand → Fin T → ℝ) : Prop :=
  (∀ j t, ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r ≤ barB j t + M * a j t) ∧
  (∀ j t, barB j t - M * (1 - a j t) ≤ ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r) ∧
  (∀ j t, ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₁ i j t r ≤ Υ₁ j t + M * a j t) ∧
  (∀ j t, barB j t * β₁ j t ≤ Υ₁ j t + M * (1 - a j t)) ∧
  (∀ j t, Υ₂ j t ≤ ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₂ i j t r) ∧
  (∀ j t, Υ₂ j t ≤ barB j t * β₂ j t) ∧
  (∀ j t, 0 ≤ Υ₁ j t ∧ 0 ≤ Υ₂ j t ∧ Optimization.IsBinary (a j t))

/-- Bounded capacity-based reformulation: equivalence between `IsCapRobustOptimal` under
`boundedCapMoment barMu lamC barB` and the linearized McCormick, min-epigraph, and Big-M KKT-cut
formulation. -/
theorem bounded_capacity_based_reformulation {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Fintype RangeIdx] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (l u : Supply → Fin T → RangeIdx → ℝ) (M_cap : ℝ)
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (barB : Demand → Fin T → ℝ)
    (hMu : ∀ j t, 0 ≤ barMu j t) (hlam : ∀ i j r, 0 ≤ lamC i j r) (hB : ∀ j t, 0 ≤ barB j t)
    (h_ne : ∀ x y e, IsCapFirstStageFeasible P l u M_cap x y e →
      (ambiguitySet P (boundedCapMoment barMu lamC barB e)).Nonempty)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) :
    let M : ℝ := validBoundedCapBigM lamC barB (validBetaBoundFn P) (validBetaBoundFn P)
    IsCapRobustOptimal P l u M_cap (boundedCapMoment barMu lamC barB) x y e ↔
      ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ,
      ∃ ζ₁ ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ,
      ∃ Υ₁ Υ₂ a : Demand → Fin T → ℝ,
        IsCapFirstStageFeasible P l u M_cap x y e ∧
        (∀ j t, 0 ≤ β₁ j t ∧ β₁ j t ≤ validBetaBound P t) ∧
        (∀ j t, 0 ≤ β₂ j t ∧ β₂ j t ≤ validBetaBound P t) ∧
        IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e β₁ β₂ ζ₁ ζ₂ ∧
        IsBoundedCapMinFeasible lamC barB M e β₁ β₂ ζ₁ ζ₂ Υ₁ Υ₂ a ∧
        (∀ ξ ∈ demandSupport P,
          sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
            IsKKTLinearFeasible P y ξ (validKKTBigM P)
              h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
            val = kktSubproblemVal P ξ h z v} -
            ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t ≤ α) ∧
        ∀ x' y' e' α' β₁' β₂' ζ₁' ζ₂' Υ₁' Υ₂' a',
          IsCapFirstStageFeasible P l u M_cap x' y' e' →
          (∀ j t, 0 ≤ β₁' j t ∧ β₁' j t ≤ validBetaBound P t) →
          (∀ j t, 0 ≤ β₂' j t ∧ β₂' j t ≤ validBetaBound P t) →
          IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e' β₁' β₂' ζ₁' ζ₂' →
          IsBoundedCapMinFeasible lamC barB M e' β₁' β₂' ζ₁' ζ₂' Υ₁' Υ₂' a' →
          (∀ ξ ∈ demandSupport P,
            sSup {val : ℝ | ∃ h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅,
              IsKKTLinearFeasible P y' ξ (validKKTBigM P)
                h z v ν τ η ψ κ₁ κ₂ κ₃ κ₄ κ₅ ∧
              val = kktSubproblemVal P ξ h z v} -
              ∑ t : Fin T, ∑ j : Demand, (β₁' j t - β₂' j t) * ξ j t ≤ α') →
          boundedReformulationObj P barMu x y α β₁ β₂ Υ₁ Υ₂ ≤
            boundedReformulationObj P barMu x' y' α' β₁' β₂' Υ₁' Υ₂' := by
  intro M
  let S' := Supply × RangeIdx
  let lam' : S' → Demand → ℝ := fun p j ↦ lamC p.1 j p.2
  have hlam' : ∀ p j, 0 ≤ lam' p j := fun p j ↦ hlam p.1 j p.2
  let xE : (Supply → Fin T → RangeIdx → ℝ) → (S' → Fin T → ℝ) := fun e₀ p t ↦ e₀ p.1 t p.2
  let ΦE : (Supply → Demand → Fin T → RangeIdx → ℝ) → (S' → Demand → Fin T → ℝ) :=
    fun ζ₀ p j t ↦ ζ₀ p.1 j t p.2
  have hmc_eqv : ∀ {e₀ : Supply → Fin T → RangeIdx → ℝ} {β₁₀ β₂₀ : Demand → Fin T → ℝ}
      {ζ₁₀ ζ₂₀ : Supply → Demand → Fin T → RangeIdx → ℝ},
      IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e₀ β₁₀ β₂₀ ζ₁₀ ζ₂₀ ↔
        IsMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) (xE e₀) β₁₀ β₂₀
          (ΦE ζ₁₀) (ΦE ζ₂₀) := by
    intro e₀ β₁₀ β₂₀ ζ₁₀ ζ₂₀
    rw [isCapMcCormickFeasible_def, isMcCormickFeasible_def]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun p j t ↦ h1 p.1 j t p.2, fun p j t ↦ h2 p.1 j t p.2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j t r ↦ h1 (i, r) j t, fun i j t r ↦ h2 (i, r) j t⟩⟩
  have hbm_eqv : ∀ {e₀ : Supply → Fin T → RangeIdx → ℝ} {β₁₀ β₂₀ : Demand → Fin T → ℝ}
      {ζ₁₀ ζ₂₀ : Supply → Demand → Fin T → RangeIdx → ℝ}
      {Υ₁₀ Υ₂₀ a₀ : Demand → Fin T → ℝ},
      IsBoundedCapMinFeasible lamC barB M e₀ β₁₀ β₂₀ ζ₁₀ ζ₂₀ Υ₁₀ Υ₂₀ a₀ ↔
        IsBoundedMinFeasible lam' barB M (xE e₀) β₁₀ β₂₀ (ΦE ζ₁₀) (ΦE ζ₂₀) Υ₁₀ Υ₂₀ a₀ := by
    intro e₀ β₁₀ β₂₀ ζ₁₀ ζ₂₀ Υ₁₀ Υ₂₀ a₀
    simp only [IsBoundedCapMinFeasible, IsBoundedMinFeasible]
    have hsum_e : ∀ j t, ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e₀ i t r =
        ∑ p : S', lam' p j * xE e₀ p t := fun j t ↦ by
      rw [Fintype.sum_prod_type (f := fun p : S' ↦ lam' p j * xE e₀ p t)]
    have hsum_z1 : ∀ j t, ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₁₀ i j t r =
        ∑ p : S', lam' p j * ΦE ζ₁₀ p j t := fun j t ↦ by
      rw [Fintype.sum_prod_type (f := fun p : S' ↦ lam' p j * ΦE ζ₁₀ p j t)]
    have hsum_z2 : ∀ j t, ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * ζ₂₀ i j t r =
        ∑ p : S', lam' p j * ΦE ζ₂₀ p j t := fun j t ↦ by
      rw [Fintype.sum_prod_type (f := fun p : S' ↦ lam' p j * ΦE ζ₂₀ p j t)]
    simp_rw [hsum_e, hsum_z1, hsum_z2]
  have hM_eq : M = validBoundedMomentBigM lam' barB (validBetaBoundFn P) (validBetaBoundFn P) := by
    dsimp [M, validBoundedCapBigM, validBoundedMomentBigM]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [Fintype.sum_prod_type (f := fun p : S' ↦
      |lam' p j| * (1 + |validBetaBoundFn P j t| + |validBetaBoundFn P j t|))]
  let P' : HydrogenExpansionProgram S' Port Demand T :=
    { setupCost := 0, varCapCost := 0, capLimit := 0, prodCost := 0,
      importCost := P.importCost, transCost := 0, revenue := P.revenue,
      demandLow := P.demandLow, demandHigh := P.demandHigh, meanRadius := P.meanRadius }
  have hy_cap_of_feas : ∀ {x₀ y₀ e₀}, IsCapFirstStageFeasible P l u M_cap x₀ y₀ e₀ →
      ∀ i t, y₀ i t ≤ max 0 (P.capLimit i t) := fun hfeas i t ↦
    ((isCapFirstStageFeasible_iff.mp hfeas).1.y_le_capLimit hP.capLimit_nonneg i t).trans
      (le_max_right _ _)
  have hexact_obj : ∀ {x₀ y₀ e₀} (he₀ : ∀ i t r, Optimization.IsBinary (e₀ i t r))
      {α₀ : ℝ} {β₁₀ β₂₀ : Demand → Fin T → ℝ}
      (hb1₀ : ∀ j t, 0 ≤ β₁₀ j t) (hb2₀ : ∀ j t, 0 ≤ β₂₀ j t)
      {Υ₁₀ Υ₂₀ : Demand → Fin T → ℝ}
      (hmin1 : ∀ j t, Υ₁₀ j t = min ((∑ p : S', lam' p j * xE e₀ p t) * β₁₀ j t)
        (barB j t * β₁₀ j t))
      (hmin2 : ∀ j t, Υ₂₀ j t = min ((∑ p : S', lam' p j * xE e₀ p t) * β₂₀ j t)
        (barB j t * β₂₀ j t)),
      boundedReformulationObj P barMu x₀ y₀ α₀ β₁₀ β₂₀ Υ₁₀ Υ₂₀ =
        firstStageCost P x₀ y₀ +
          momentDualObjective P (boundedCapMoment barMu lamC barB e₀) α₀ β₁₀ β₂₀ := by
    intro x₀ y₀ e₀ he₀ α₀ β₁₀ β₂₀ hb1₀ hb2₀ Υ₁₀ Υ₂₀ hmin1 hmin2
    rw [boundedReformulationObj_def, momentDualObjective_def]
    have hsum : ∑ t : Fin T, ∑ j : Demand,
        (barMu j t * β₁₀ j t + barMu j t * Υ₁₀ j t + P.meanRadius j t * β₁₀ j t -
          barMu j t * β₂₀ j t - barMu j t * Υ₂₀ j t + P.meanRadius j t * β₂₀ j t) =
        ∑ t : Fin T, ∑ j : Demand,
          (β₁₀ j t * (boundedCapMoment barMu lamC barB e₀ j t + P.meanRadius j t) -
            β₂₀ j t * (boundedCapMoment barMu lamC barB e₀ j t - P.meanRadius j t)) := by
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmin1 j t, hmin2 j t, ← min_mul_of_nonneg _ _ (hb1₀ j t),
        ← min_mul_of_nonneg _ _ (hb2₀ j t), boundedCapMoment_apply]
      have hsum_lam : ∑ p : S', lam' p j * xE e₀ p t =
          ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e₀ i t r := by
        exact Fintype.sum_prod_type _
      rw [hsum_lam]
      have hmin_eq : min (barMu j t * (1 + ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e₀ i t r))
            (barMu j t * (1 + barB j t)) =
          barMu j t + barMu j t * min (∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e₀ i t r)
            (barB j t) := by
        rw [mul_add, mul_one, mul_add, mul_one, mul_min_of_nonneg _ _ (hMu j t)]
        exact min_add_add_left _ _ _
      rw [hmin_eq]; ring
    rw [hsum]; ring
  have hle_obj : ∀ {x₀ y₀ e₀} {α₀ : ℝ} {β₁₀ β₂₀ : Demand → Fin T → ℝ}
      (hb1₀ : ∀ j t, 0 ≤ β₁₀ j t) (hb2₀ : ∀ j t, 0 ≤ β₂₀ j t)
      {ζ₁₀ ζ₂₀ : Supply → Demand → Fin T → RangeIdx → ℝ}
      {Υ₁₀ Υ₂₀ a₀ : Demand → Fin T → ℝ}
      (he₀ : ∀ i t r, Optimization.IsBinary (e₀ i t r))
      (hmc₀ : IsCapMcCormickFeasible (validBetaBoundFn P) (validBetaBoundFn P) e₀ β₁₀ β₂₀ ζ₁₀ ζ₂₀)
      (hbm₀ : IsBoundedCapMinFeasible lamC barB M e₀ β₁₀ β₂₀ ζ₁₀ ζ₂₀ Υ₁₀ Υ₂₀ a₀),
      firstStageCost P x₀ y₀ +
          momentDualObjective P (boundedCapMoment barMu lamC barB e₀) α₀ β₁₀ β₂₀ ≤
        boundedReformulationObj P barMu x₀ y₀ α₀ β₁₀ β₂₀ Υ₁₀ Υ₂₀ := by
    intro x₀ y₀ e₀ α₀ β₁₀ β₂₀ hb1₀ hb2₀ ζ₁₀ ζ₂₀ Υ₁₀ Υ₂₀ a₀ he₀ hmc₀ hbm₀
    have hxE : ∀ p t, Optimization.IsBinary (xE e₀ p t) := fun p t ↦ he₀ p.1 t p.2
    have hbd := momentDualObj_bounded_le_boundedReformulationObj P' barMu lam' barB hMu
      (α := α₀) (y := (0 : S' → Fin T → ℝ)) hxE hb1₀ hb2₀ (hmc_eqv.mp hmc₀)
      (hM_eq ▸ hbm_eqv.mp hbm₀)
    have hmom_eq : ∀ j t, boundedLocMoment barMu lam' barB (xE e₀) j t =
        boundedCapMoment barMu lamC barB e₀ j t := fun j t ↦ by
      rw [boundedLocMoment_apply, boundedCapMoment_apply]
      congr 2
      have hs : ∑ p : S', lam' p j * xE e₀ p t =
          ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e₀ i t r := Fintype.sum_prod_type _
      rw [hs]
    rw [momentDualObjective_def, boundedReformulationObj_def] at hbd ⊢
    have hf0 : firstStageCost P' (xE e₀) (0 : S' → Fin T → ℝ) = 0 := by
      rw [firstStageCost_def]
      simp [P']
    rw [hf0, zero_add] at hbd
    simp_rw [hmom_eq] at hbd
    linarith
  rw [isCapRobustOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hfeas1 := (isCapFirstStageFeasible_iff.mp hfeas).1
    have hfeas_e := (isCapacityRangeFeasible_iff.mp (isCapFirstStageFeasible_iff.mp hfeas).2).2.2
    obtain ⟨α, β₁, β₂, hdual, hbd, heq⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas1.y_nonneg (h_ne x y e hfeas)
    rcases isMomentDualFeasible_iff.mp hdual with ⟨hdual1, hdual2, _⟩
    have hxE : ∀ p t, Optimization.IsBinary (xE e p t) := fun p t ↦ hfeas_e p.1 t p.2
    obtain ⟨Υ₁, Υ₂, a, hbm_e, hmin_e⟩ := exists_isBoundedMinFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) lam' barB hlam' hB
      hxE (fun j t ↦ ⟨hdual1 j t, (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).1⟩)
      (fun j t ↦ ⟨hdual2 j t, (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).2⟩)
    let ζ₁ : Supply → Demand → Fin T → RangeIdx → ℝ := fun i j t r ↦ e i t r * β₁ j t
    let ζ₂ : Supply → Demand → Fin T → RangeIdx → ℝ := fun i j t r ↦ e i t r * β₂ j t
    have hmc := exists_isCapMcCormickFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) hfeas_e
      hdual1 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).1)
      hdual2 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd j t).2)
    have hbm : IsBoundedCapMinFeasible lamC barB M e β₁ β₂ ζ₁ ζ₂ Υ₁ Υ₂ a :=
      hbm_eqv.mpr (hM_eq ▸ hbm_e)
    refine ⟨α, β₁, β₂, ζ₁, ζ₂, Υ₁, Υ₂, a, hfeas,
      fun j t ↦ ⟨hdual1 j t, (hbd j t).1⟩, fun j t ↦ ⟨hdual2 j t, (hbd j t).2⟩,
      hmc, hbm, (kkt_cut_iff_isMomentDualFeasible hP hfeas1.y_nonneg (hy_cap_of_feas hfeas)
        hdual1 hdual2).mpr hdual,
      fun x' y' e' α' β₁' β₂' ζ₁' ζ₂' Υ₁' Υ₂' a' hfeas' hb1' hb2' hmc' hbm' hcut' ↦ ?_⟩
    have hfeas'1 := (isCapFirstStageFeasible_iff.mp hfeas').1
    have hfeas'_e :=
      (isCapacityRangeFeasible_iff.mp (isCapFirstStageFeasible_iff.mp hfeas').2).2.2
    have hdual' := (kkt_cut_iff_isMomentDualFeasible hP hfeas'1.y_nonneg (hy_cap_of_feas hfeas')
      (fun j t ↦ (hb1' j t).1) (fun j t ↦ (hb2' j t).1)).mp hcut'
    have hle' := worstCaseExpectedCost_le_momentDualObjective hP hfeas'1.y_nonneg
      (h_ne x' y' e' hfeas') hdual'
    have hro := hopt x' y' e' hfeas'
    rw [capRobustObjective_apply, capRobustObjective_apply] at hro
    rw [hexact_obj hfeas_e hdual1 hdual2
      (fun j t ↦ (hmin_e j t).1) (fun j t ↦ (hmin_e j t).2)]
    have hbd' := hle_obj (x₀ := x') (y₀ := y') (α₀ := α') (fun j t ↦ (hb1' j t).1)
      (fun j t ↦ (hb2' j t).1) hfeas'_e hmc' hbm'
    linarith
  · rintro ⟨α, β₁, β₂, ζ₁, ζ₂, Υ₁, Υ₂, a, hfeas, hb1, hb2, hmc, hbm, hcut, hopt⟩
    have hfeas1 := (isCapFirstStageFeasible_iff.mp hfeas).1
    have hfeas_e := (isCapacityRangeFeasible_iff.mp (isCapFirstStageFeasible_iff.mp hfeas).2).2.2
    have hdual : IsMomentDualFeasible P y α β₁ β₂ :=
      (kkt_cut_iff_isMomentDualFeasible hP hfeas1.y_nonneg (hy_cap_of_feas hfeas)
        (fun j t ↦ (hb1 j t).1) (fun j t ↦ (hb2 j t).1)).mp hcut
    refine ⟨hfeas, fun x' y' e' hfeas' ↦ ?_⟩
    have hfeas'1 := (isCapFirstStageFeasible_iff.mp hfeas').1
    have hfeas'_e :=
      (isCapacityRangeFeasible_iff.mp (isCapFirstStageFeasible_iff.mp hfeas').2).2.2
    obtain ⟨α', β₁', β₂', hdual', hbd', heq'⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas'1.y_nonneg
        (h_ne x' y' e' hfeas')
    rcases isMomentDualFeasible_iff.mp hdual' with ⟨hdual'1, hdual'2, _⟩
    have hxE' : ∀ p t, Optimization.IsBinary (xE e' p t) := fun p t ↦ hfeas'_e p.1 t p.2
    obtain ⟨Υ₁', Υ₂', a', hbm_e', hmin_e'⟩ := exists_isBoundedMinFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) lam' barB hlam' hB
      hxE' (fun j t ↦ ⟨hdual'1 j t, (validBetaBoundFn_apply P j t).symm ▸ (hbd' j t).1⟩)
      (fun j t ↦ ⟨hdual'2 j t, (validBetaBoundFn_apply P j t).symm ▸ (hbd' j t).2⟩)
    let ζ₁' : Supply → Demand → Fin T → RangeIdx → ℝ := fun i j t r ↦ e' i t r * β₁' j t
    let ζ₂' : Supply → Demand → Fin T → RangeIdx → ℝ := fun i j t r ↦ e' i t r * β₂' j t
    have hmc' := exists_isCapMcCormickFeasible_eq
      (βbar₁ := validBetaBoundFn P) (βbar₂ := validBetaBoundFn P) hfeas'_e
      hdual'1 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd' j t).1)
      hdual'2 (fun j t ↦ (validBetaBoundFn_apply P j t).symm ▸ (hbd' j t).2)
    have hbm' : IsBoundedCapMinFeasible lamC barB M e' β₁' β₂' ζ₁' ζ₂' Υ₁' Υ₂' a' :=
      hbm_eqv.mpr (hM_eq ▸ hbm_e')
    have hcut' := (kkt_cut_iff_isMomentDualFeasible hP hfeas'1.y_nonneg (hy_cap_of_feas hfeas')
      hdual'1 hdual'2).mpr hdual'
    have hopt' := hopt x' y' e' α' β₁' β₂' ζ₁' ζ₂' Υ₁' Υ₂' a' hfeas'
      (fun j t ↦ ⟨hdual'1 j t, (hbd' j t).1⟩) (fun j t ↦ ⟨hdual'2 j t, (hbd' j t).2⟩)
      hmc' hbm' hcut'
    rw [hexact_obj hfeas'_e hdual'1 hdual'2
      (fun j t ↦ (hmin_e' j t).1) (fun j t ↦ (hmin_e' j t).2), heq'] at hopt'
    have hbd_cur := hle_obj (x₀ := x) (y₀ := y) (α₀ := α) (fun j t ↦ (hb1 j t).1)
      (fun j t ↦ (hb2 j t).1) hfeas_e hmc hbm
    have hle := worstCaseExpectedCost_le_momentDualObjective hP hfeas1.y_nonneg
      (h_ne x y e hfeas) hdual
    rw [capRobustObjective_apply, capRobustObjective_apply]
    linarith

end Papers.arxiv_2501_03744
