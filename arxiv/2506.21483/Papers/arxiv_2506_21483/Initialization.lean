module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2506_21483.Conservation
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Stationary/Instationary Initialization and BVP-to-IVP Transfer (`arXiv:2506.21483v1`)

Inner and outer loop stationary initialization algorithms, boundary-value problem relaxation on
`[tpre, 0]`, and transfer to the auxiliary IVP apparatus initial conditions for batch distillation
columns under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_21483.constCtrl`, `Papers.arxiv_2506_21483.effluxCtrl`,
  `Papers.arxiv_2506_21483.constTrajectory`, `Papers.arxiv_2506_21483.nextStageTemp`,
  `Papers.arxiv_2506_21483.InnerLoopStageEqs`, `Papers.arxiv_2506_21483.InnerLoopBubbleSum`:
  constant and infinite-reflux controls, stationary trajectories, and inner-loop recursion
  predicates (`alg:inner-loop`).
* `Papers.arxiv_2506_21483.stationary_unpert_to_inner_loop_repaired`,
  `Papers.arxiv_2506_21483.stationary_unpert_head_ysum_disproof`,
  `Papers.arxiv_2506_21483.inner_loop_to_stationary_unpert`: equivalence between stationary
  infinite-reflux solutions of `SolvesUnpert` and the inner-loop formulas `(1708)-(1725)`, with
  a smooth concrete counterexample proving that `ε ≡ 0` decouples head-stage vapor summation at
  stage `S`.
* `Papers.arxiv_2506_21483.outerLoopPotHoldup`,
  `Papers.arxiv_2506_21483.outerLoopApparatusComp`,
  `Papers.arxiv_2506_21483.outerLoop_apparatus_ic_eq`,
  `Papers.arxiv_2506_21483.outerLoop_stationary_sol_of_feasible`: outer-loop pot holdup,
  apparatus composition, and stationary solution construction (`alg:outer-loop`, `(626)-(632)`).
* `Papers.arxiv_2506_21483.SolvesRelaxedBvp`,
  `Papers.arxiv_2506_21483.auxiliary_ivp_satisfies_apparatus_ic`: relaxed initialization BVP on
  `[tpre, 0]` and exact apparatus initial-condition preservation for the auxiliary IVP.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.4 (`sec:initial-value-problem`,
  `sec:stationary-initialization`, `alg:inner-loop`, `alg:outer-loop`,
  `sec:instationary-initialization`, `sec:solving-the-ivp`, eqs. `(547)-(708)`), and Appendix A.6
  (`app:infinite-reflux-initialization`, `lm:stationary-solution-is-output-of-inner-algo`,
  `prop:output-of-inner-algo-is-stationary-solution`, eqs. `(1708)-(1747)`).

## Formalization notes

* `lm:stationary-solution-is-output-of-inner-algo` (`eq:inner-algo-ysum-and-ydef`, `(1708)`):
  under infinite reflux (`ε ≡ 0`), the head-stage vapor summation `∑_i fvle_i(P_0, T^S, x^S) = 1`
  is decoupled from the auxiliary algebraic equation and need not hold in general
  (`stationary_unpert_head_ysum_disproof`); `stationary_unpert_to_inner_loop_repaired` establishes
  `(1708)` unconditionally for stages `1 ≤ j ≤ S - 1`.
* `alg:outer-loop` (`eq:outer-algo`): the optimization constraint is written `n^1(x^1) ≥ 0` in the
  source, whereas `prop:output-of-inner-algo-is-stationary-solution` assumes `n^1 > 0` so that
  `compMoleRHS` and `auxVal` avoid division by zero; `outerLoop_stationary_sol_of_feasible`
  assumes `0 < n^1`.
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators

/-! ### 1. Inner Loop Algorithm and Stationary Unperturbed Equivalence -/

section InnerLoop

private lemma sum_fin_split_last {C : ℕ} (hC : 1 ≤ C) (f : Fin C → ℝ) :
    (∑ k : Fin C, f k) =
      (∑ k : Fin (C - 1), f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le C 1)⟩) +
        f ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, C = m + 1 := ⟨C - 1, (Nat.sub_add_cancel hC).symm⟩
  rw [Fin.sum_univ_castSucc]; congr 1

private lemma enthVal_last {S C : ℕ} {j : Fin S} (hj0 : 0 < j.val) (hjS : ¬ j.val + 1 < S)
    (laws : ColumnLaws C) (eps Q Tcond : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) :
    enthVal laws eps Q Tcond L V x y T j =
      (1 - eps) * V j * laws.fhl Tcond (y j) - V j * laws.fhv (T j) (y j) -
        L ⟨j.val - 1, by have := j.isLt; omega⟩ * laws.fhl (T j) (x j) +
        V ⟨j.val - 1, by have := j.isLt; omega⟩ *
          laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩)
            (y ⟨j.val - 1, by have := j.isLt; omega⟩) := by
  rw [enthVal_def]
  have hjne : j.val ≠ 0 := Nat.ne_of_gt hj0
  have hprev : j.val - 1 < S - 1 := by have := j.isLt; omega
  simp only [hjne, hjS, hprev, ↓reduceDIte, ite_false]

/-- Constant control inputs `(eps₀, P₀, Q₀, Tcond₀)` (`eq:u-const-u_0`). -/
@[expose] def constCtrl (eps₀ P₀ Q₀ Tcond₀ : ℝ) : ColumnControls :=
  ⟨fun _ ↦ eps₀, fun _ ↦ P₀, fun _ ↦ Q₀, fun _ ↦ Tcond₀⟩
lemma constCtrl_eps (eps₀ P₀ Q₀ Tcond₀ t : ℝ) : (constCtrl eps₀ P₀ Q₀ Tcond₀).eps t = eps₀ := rfl
lemma constCtrl_P (eps₀ P₀ Q₀ Tcond₀ t : ℝ) : (constCtrl eps₀ P₀ Q₀ Tcond₀).P t = P₀ := rfl
lemma constCtrl_Q (eps₀ P₀ Q₀ Tcond₀ t : ℝ) : (constCtrl eps₀ P₀ Q₀ Tcond₀).Q t = Q₀ := rfl
lemma constCtrl_Tcond (eps₀ P₀ Q₀ Tcond₀ t : ℝ) :
    (constCtrl eps₀ P₀ Q₀ Tcond₀).Tcond t = Tcond₀ := rfl

/-- Control inputs with prescribed time-varying efflux `eps` and constant `(P₀, Q₀, Tcond₀)`
(`sec:instationary-initialization`). -/
@[expose] def effluxCtrl (eps : ℝ → ℝ) (P₀ Q₀ Tcond₀ : ℝ) : ColumnControls :=
  ⟨eps, fun _ ↦ P₀, fun _ ↦ Q₀, fun _ ↦ Tcond₀⟩
lemma effluxCtrl_eps (eps : ℝ → ℝ) (P₀ Q₀ Tcond₀ t : ℝ) :
    (effluxCtrl eps P₀ Q₀ Tcond₀).eps t = eps t := rfl
lemma effluxCtrl_P (eps : ℝ → ℝ) (P₀ Q₀ Tcond₀ t : ℝ) :
    (effluxCtrl eps P₀ Q₀ Tcond₀).P t = P₀ := rfl
lemma effluxCtrl_Q (eps : ℝ → ℝ) (P₀ Q₀ Tcond₀ t : ℝ) :
    (effluxCtrl eps P₀ Q₀ Tcond₀).Q t = Q₀ := rfl
lemma effluxCtrl_Tcond (eps : ℝ → ℝ) (P₀ Q₀ Tcond₀ t : ℝ) :
    (effluxCtrl eps P₀ Q₀ Tcond₀).Tcond t = Tcond₀ := rfl

/-- Constant-in-time column trajectory constructed from stationary vectors. -/
@[expose] def constTrajectory {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ)
    (H T : Fin S → ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) : ColumnTrajectory S C :=
  ⟨fun j _ ↦ n j, fun j i _ ↦ x j i, fun j i _ ↦ y j i,
   fun j _ ↦ H j, fun j _ ↦ T j, fun j _ ↦ L j, fun j _ ↦ V j⟩
lemma constTrajectory_n {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) (t : ℝ) :
    (constTrajectory n x y H T L V).n j t = n j := rfl
lemma constTrajectory_x {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) (i : Fin C) (t : ℝ) :
    (constTrajectory n x y H T L V).x j i t = x j i := rfl
lemma constTrajectory_y {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) (i : Fin C) (t : ℝ) :
    (constTrajectory n x y H T L V).y j i t = y j i := rfl
lemma constTrajectory_H {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) (t : ℝ) :
    (constTrajectory n x y H T L V).H j t = H j := rfl
lemma constTrajectory_T {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) (t : ℝ) :
    (constTrajectory n x y H T L V).T j t = T j := rfl
lemma constTrajectory_L {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin (S - 1)) (t : ℝ) :
    (constTrajectory n x y H T L V).L j t = L j := rfl
lemma constTrajectory_V {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) (t : ℝ) :
    (constTrajectory n x y H T L V).V j t = V j := rfl
lemma constTrajectory_xVec {S C : ℕ} (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) (t : ℝ) :
    (constTrajectory n x y H T L V).xVec j t = x j := rfl

/-- Stage temperature `T^{j+1}` with boundary convention `T^{S+1} := Tcond₀`
(`lm:stationary-solution-is-output-of-inner-algo`). -/
@[expose] def nextStageTemp {S : ℕ} (T : Fin S → ℝ) (Tcond₀ : ℝ) (j : Fin S) : ℝ :=
  if h : j.val + 1 < S then T ⟨j.val + 1, h⟩ else Tcond₀
lemma nextStageTemp_def {S : ℕ} (T : Fin S → ℝ) (Tcond₀ : ℝ) (j : Fin S) :
    nextStageTemp T Tcond₀ j = if h : j.val + 1 < S then T ⟨j.val + 1, h⟩ else Tcond₀ := rfl
lemma nextStageTemp_lt {S : ℕ} {T : Fin S → ℝ} {Tcond₀ : ℝ} {j : Fin S} (h : j.val + 1 < S) :
    nextStageTemp T Tcond₀ j = T ⟨j.val + 1, h⟩ := by
  rw [nextStageTemp_def]; simp only [h, ↓reduceDIte]
lemma nextStageTemp_last {S : ℕ} {T : Fin S → ℝ} {Tcond₀ : ℝ} {j : Fin S}
    (h : ¬ j.val + 1 < S) : nextStageTemp T Tcond₀ j = Tcond₀ := by
  rw [nextStageTemp_def]; simp only [h, ↓reduceDIte]
lemma nextStageTemp_head {S : ℕ} (hS : 1 ≤ S) (T : Fin S → ℝ) (Tcond₀ : ℝ) :
    nextStageTemp T Tcond₀ ⟨S - 1, Nat.sub_lt hS Nat.zero_lt_one⟩ = Tcond₀ := by
  rw [nextStageTemp_def]; split_ifs with h
  · exfalso; dsimp only at h; omega
  · rfl

/-- Equilibrium and algebraic defining formulas `(A.49)-(A.52)` of Algorithm 1
(`alg:inner-loop`, `app:infinite-reflux-initialization`) except for the head-stage bubble-point
summation equation at stage `S`. -/
@[expose] def InnerLoopStageEqs {S C : ℕ} (laws : ColumnLaws C) (P₀ Q₀ Tcond₀ : ℝ)
    (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) : Prop :=
  (∀ j i, y j i = laws.fvle i P₀ (T j) (x j)) ∧
  (∀ h0 : 0 < S, V ⟨0, h0⟩ = -Q₀ / (laws.fhl (nextStageTemp T Tcond₀ ⟨0, h0⟩) (y ⟨0, h0⟩) -
    laws.fhv (T ⟨0, h0⟩) (y ⟨0, h0⟩))) ∧
  (∀ (j : Fin S) (hj0 : 0 < j.val), V j = V ⟨j.val - 1, by have := j.isLt; omega⟩ *
    ((laws.fhl (T j) (y ⟨j.val - 1, by have := j.isLt; omega⟩) -
      laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩)
        (y ⟨j.val - 1, by have := j.isLt; omega⟩)) /
      (laws.fhl (nextStageTemp T Tcond₀ j) (y j) - laws.fhv (T j) (y j)))) ∧
  (∀ j : Fin (S - 1), ∀ i, x ⟨j.val + 1, by omega⟩ i = y ⟨j.val, by omega⟩ i) ∧
  (∀ j : Fin (S - 1), L j = V ⟨j.val, by omega⟩) ∧
  (∀ j : Fin (S - 1), n ⟨j.val + 1, by omega⟩ = laws.fhold (L j)) ∧
  (∀ j, H j = n j * laws.fhl (T j) (x j))

/-- Full bubble-point summation condition `∑_i f_{vle,i}(P_0, T^j, x^j) = 1` across all stages
`j ∈ {1, ..., S}` (`eq:inner-algo-ysum-and-ydef`). -/
@[expose] def InnerLoopBubbleSum {S C : ℕ} (laws : ColumnLaws C) (P₀ : ℝ)
    (x : Fin S → Fin C → ℝ) (T : Fin S → ℝ) : Prop :=
  ∀ j, (∑ i : Fin C, laws.fvle i P₀ (T j) (x j)) = 1

lemma innerLoopStageEqs_iff {S C : ℕ} (laws : ColumnLaws C) (P₀ Q₀ Tcond₀ : ℝ)
    (n : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (H T : Fin S → ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) :
    InnerLoopStageEqs laws P₀ Q₀ Tcond₀ n x y H T L V ↔
      (∀ j i, y j i = laws.fvle i P₀ (T j) (x j)) ∧
      (∀ h0 : 0 < S, V ⟨0, h0⟩ = -Q₀ / (laws.fhl (nextStageTemp T Tcond₀ ⟨0, h0⟩) (y ⟨0, h0⟩) -
        laws.fhv (T ⟨0, h0⟩) (y ⟨0, h0⟩))) ∧
      (∀ (j : Fin S) (hj0 : 0 < j.val), V j = V ⟨j.val - 1, by have := j.isLt; omega⟩ *
        ((laws.fhl (T j) (y ⟨j.val - 1, by have := j.isLt; omega⟩) -
          laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩)
            (y ⟨j.val - 1, by have := j.isLt; omega⟩)) /
          (laws.fhl (nextStageTemp T Tcond₀ j) (y j) - laws.fhv (T j) (y j)))) ∧
      (∀ j : Fin (S - 1), ∀ i, x ⟨j.val + 1, by omega⟩ i = y ⟨j.val, by omega⟩ i) ∧
      (∀ j : Fin (S - 1), L j = V ⟨j.val, by omega⟩) ∧
      (∀ j : Fin (S - 1), n ⟨j.val + 1, by omega⟩ = laws.fhold (L j)) ∧
      (∀ j, H j = n j * laws.fhl (T j) (x j)) := Iff.rfl
lemma innerLoopBubbleSum_iff {S C : ℕ} (laws : ColumnLaws C) (P₀ : ℝ)
    (x : Fin S → Fin C → ℝ) (T : Fin S → ℝ) :
    InnerLoopBubbleSum laws P₀ x T ↔
      ∀ j, (∑ i : Fin C, laws.fvle i P₀ (T j) (x j)) = 1 := by rfl

/-- Repaired `lm:stationary-solution-is-output-of-inner-algo`: every constant stationary solution of
`SolvesUnpert` under infinite reflux (`ε ≡ 0`) satisfies all equations `InnerLoopStageEqs` and the
bubble-point summation equation `∑_i f_{vle,i}(P_0, T^j, x^j) = 1` on all stages `j + 1 < S`.
If the head-stage summation holds in addition, `InnerLoopBubbleSum` holds on all stages. -/
theorem stationary_unpert_to_inner_loop_repaired {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C)
    {laws : ColumnLaws C} {P₀ Q₀ Tcond₀ : ℝ}
    {n : Fin S → ℝ} {x y : Fin S → Fin C → ℝ} {H T : Fin S → ℝ}
    {L : Fin (S - 1) → ℝ} {V : Fin S → ℝ}
    {I : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I) (huniq : UniqueDiffWithinAt ℝ I t₀)
    (hsol : SolvesUnpert laws (constCtrl 0 P₀ Q₀ Tcond₀) (constTrajectory n x y H T L V) I)
    (hn : ∀ j, n j ≠ 0) (hV : ∀ j, V j ≠ 0)
    (hden : ∀ j, laws.fhl (nextStageTemp T Tcond₀ j) (y j) - laws.fhv (T j) (y j) ≠ 0) :
    InnerLoopStageEqs laws P₀ Q₀ Tcond₀ n x y H T L V ∧
      ∀ (j : Fin S), j.val + 1 < S → (∑ i : Fin C, laws.fvle i P₀ (T j) (x j)) = 1 := by
  let ctrl := constCtrl 0 P₀ Q₀ Tcond₀; let traj := constTrajectory n x y H T L V
  have htotZero : ∀ j, totMoleVal 0 L V j = 0 := fun j ↦ by
    have h0 : totMoleRHS ctrl traj j t₀ = 0 :=
      huniq.eq_deriv I (hsol.nDeriv j t₀ ht₀) (hasDerivWithinAt_const t₀ I (n j))
    rwa [totMoleRHS_def, constCtrl_eps] at h0
  have hcompZero : ∀ j, ∀ i : Fin (C - 1),
      compNumVal 0 L V x y 0 j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ = 0 := by
    intro j i; let ic : Fin C := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩
    have h0 : compMoleRHS ctrl traj 0 j ic t₀ = 0 :=
      huniq.eq_deriv I (hsol.xDeriv j i t₀ ht₀) (hasDerivWithinAt_const t₀ I (x j ic))
    rw [compMoleRHS_def, constCtrl_eps] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right (hn j)
  have hauxZero : ∀ j, (∑ i : Fin C, compNumVal 0 L V x y 0 j i) = 0 := fun j ↦ by
    have hz := hsol.auxZero j t₀ ht₀
    rw [auxVal_def, constCtrl_eps, div_eq_zero_iff] at hz; exact hz.resolve_right (hn j)
  have hentZero : ∀ j, enthVal laws 0 Q₀ Tcond₀ L V x y T j = 0 := fun j ↦ by
    have h0 : enthRHS laws ctrl traj j t₀ = 0 :=
      huniq.eq_deriv I (hsol.HDeriv j t₀ ht₀) (hasDerivWithinAt_const t₀ I (H j))
    rwa [enthRHS_def, constCtrl_eps, constCtrl_Q, constCtrl_Tcond] at h0
  have hydef : ∀ j i, y j i = laws.fvle i P₀ (T j) (x j) := fun j i ↦ by
    simpa [constTrajectory_y, constCtrl_P, constTrajectory_T, constTrajectory_xVec] using
      hsol.ydef j i t₀ ht₀
  have hxsum_c : ∀ k, (∑ i : Fin C, x k i) = 1 := fun k ↦ by
    simpa [constTrajectory_x] using hsol.xsum k t₀ ht₀
  have hlEqV : ∀ j : Fin (S - 1), L j = V ⟨j.val, by omega⟩ := by
    have hrec : ∀ k (hk : k + 1 < S), L ⟨k, by omega⟩ = V ⟨k, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; have h0 := htotZero ⟨0, by omega⟩; rw [totMoleVal_pot hS] at h0; linarith
      | succ m ih =>
        intro hm; have hj := htotZero ⟨m + 1, by omega⟩
        rw [totMoleVal_mid (Nat.succ_pos m) hm] at hj
        have hLprev : (⟨m + 1 - 1, by omega⟩ : Fin (S - 1)) = ⟨m, by omega⟩ := Fin.ext rfl
        have hVprev : (⟨m + 1 - 1, by omega⟩ : Fin S) = ⟨m, by omega⟩ := Fin.ext rfl
        rw [hLprev, hVprev, ih (by omega)] at hj; linarith
    exact fun j ↦ hrec j.val (by omega)
  have hysumLower : ∀ (j : Fin S), j.val + 1 < S → (∑ i : Fin C, y j i) = 1 := by
    have hrec : ∀ k (hk : k + 1 < S), (∑ i : Fin C, y ⟨k, by omega⟩ i) = 1 := by
      intro k; induction k with
      | zero =>
        intro hk; have hz := hauxZero ⟨0, by omega⟩
        rw [sum_compNumVal_pot hS 0 L V x y 0 (hxsum_c _) (hxsum_c _)] at hz
        simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero] at hz
        have hmul : V ⟨0, by omega⟩ * ((∑ i : Fin C, y ⟨0, by omega⟩ i) - 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hV ⟨0, by omega⟩))
      | succ m ih =>
        intro hm; have hz := hauxZero ⟨m + 1, by omega⟩
        rw [sum_compNumVal_mid (Nat.succ_pos m) hm 0 L V x y 0 (hxsum_c _) (hxsum_c _)] at hz
        simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero] at hz
        have hprev : (⟨m + 1 - 1, by omega⟩ : Fin S) = ⟨m, by omega⟩ := Fin.ext rfl
        rw [hprev, ih (by omega), sub_self] at hz
        have hmul : V ⟨m + 1, by omega⟩ * ((∑ i : Fin C, y ⟨m + 1, by omega⟩ i) - 1) = 0 := by
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hV ⟨m + 1, by omega⟩))
    exact fun j hj ↦ hrec j.val hj
  have hcompAll : ∀ (j : Fin S), j.val + 1 < S → ∀ i : Fin C, compNumVal 0 L V x y 0 j i = 0 := by
    intro j hj i; by_cases hi : i.val < C - 1
    · exact hcompZero j ⟨i.val, hi⟩
    · have hilast : i = ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ := by
        apply Fin.ext; dsimp only [Fin.val_mk]; have := i.isLt; omega
      rw [hilast]
      have hfull := sum_fin_split_last hC (fun k ↦ compNumVal 0 L V x y 0 j k)
      have h1 : (∑ k : Fin (C - 1), compNumVal 0 L V x y 0 j
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le C 1)⟩) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hcompZero j k
      rw [hauxZero j, h1, zero_add] at hfull; exact hfull.symm
  have hxStep : ∀ j : Fin (S - 1), ∀ i, x ⟨j.val + 1, by omega⟩ i = y ⟨j.val, by omega⟩ i := by
    have hrec : ∀ k (hk : k + 1 < S), ∀ i, x ⟨k + 1, hk⟩ i = y ⟨k, by omega⟩ i := by
      intro k; induction k with
      | zero =>
        intro hk i; have hc := hcompAll ⟨0, by omega⟩ (by dsimp only; omega) i
        rw [compNumVal_pot hS] at hc; simp only [Pi.zero_apply, sub_zero] at hc
        rw [hlEqV ⟨0, by omega⟩] at hc
        have hmul : V ⟨0, by omega⟩ * (x ⟨1, by omega⟩ i - y ⟨0, by omega⟩ i) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hV ⟨0, by omega⟩))
      | succ m ih =>
        intro hm i; have hc := hcompAll ⟨m + 1, by omega⟩ hm i
        rw [compNumVal_mid (Nat.succ_pos m) hm] at hc; simp only [Pi.zero_apply, sub_zero] at hc
        have hih : x ⟨m + 1, by omega⟩ i = y ⟨m, by omega⟩ i := ih (by omega) i
        have hprev : (⟨m + 1 - 1, by omega⟩ : Fin S) = ⟨m, by omega⟩ := Fin.ext rfl
        rw [hprev, ← hih, sub_self, mul_zero, add_zero, hlEqV ⟨m + 1, by omega⟩] at hc
        have hmul : V ⟨m + 1, by omega⟩ *
            (x ⟨m + 1 + 1, hm⟩ i - y ⟨m + 1, by omega⟩ i) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hV ⟨m + 1, by omega⟩))
    exact fun j i ↦ hrec j.val (by omega) i
  refine ⟨⟨hydef, ?_, ?_, hxStep, hlEqV, ?_, ?_⟩, ?_⟩
  · intro h0; have he := hentZero ⟨0, h0⟩; rw [enthVal_pot hS, hlEqV ⟨0, by omega⟩] at he
    have hx1 : x ⟨1, by omega⟩ = y ⟨0, by omega⟩ := funext (hxStep ⟨0, by omega⟩); rw [hx1] at he
    have hmul : V ⟨0, h0⟩ * (laws.fhl (T ⟨1, by omega⟩) (y ⟨0, by omega⟩) -
        laws.fhv (T ⟨0, by omega⟩) (y ⟨0, by omega⟩)) = -Q₀ := by linarith
    have hden0 := hden ⟨0, h0⟩; rw [nextStageTemp_lt (by dsimp only; omega)] at hden0 ⊢
    exact eq_div_of_mul_eq hden0 hmul
  · intro j hj0; have he := hentZero j
    have hxprev : x j = y ⟨j.val - 1, by have := j.isLt; omega⟩ := by
      have hjprev : j = ⟨(j.val - 1) + 1, by have := j.isLt; omega⟩ := by
        apply Fin.ext; dsimp only [Fin.val_mk]; omega
      funext i; conv_lhs => rw [hjprev]
      exact hxStep ⟨j.val - 1, by have := j.isLt; omega⟩ i
    have hLprev : L ⟨j.val - 1, by have := j.isLt; omega⟩ =
        V ⟨j.val - 1, by have := j.isLt; omega⟩ := hlEqV ⟨j.val - 1, by have := j.isLt; omega⟩
    by_cases hjs : j.val + 1 < S
    · rw [enthVal_mid hj0 hjs, hlEqV ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩, hLprev, hxprev,
        funext (hxStep ⟨j.val, by omega⟩)] at he
      have hmul : V j * (laws.fhl (T ⟨j.val + 1, hjs⟩) (y j) - laws.fhv (T j) (y j)) =
          V ⟨j.val - 1, by have := j.isLt; omega⟩ *
            (laws.fhl (T j) (y ⟨j.val - 1, by have := j.isLt; omega⟩) -
              laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩)
                (y ⟨j.val - 1, by have := j.isLt; omega⟩)) := by linarith
      have hdenj := hden j; rw [nextStageTemp_lt hjs] at hdenj ⊢
      rw [eq_div_of_mul_eq hdenj hmul, mul_div_assoc]
    · rw [enthVal_last hj0 hjs, sub_zero, one_mul, hLprev, hxprev] at he
      have hmul : V j * (laws.fhl Tcond₀ (y j) - laws.fhv (T j) (y j)) =
          V ⟨j.val - 1, by have := j.isLt; omega⟩ *
            (laws.fhl (T j) (y ⟨j.val - 1, by have := j.isLt; omega⟩) -
              laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩)
                (y ⟨j.val - 1, by have := j.isLt; omega⟩)) := by linarith
      have hdenj := hden j; rw [nextStageTemp_last hjs] at hdenj ⊢
      rw [eq_div_of_mul_eq hdenj hmul, mul_div_assoc]
  · intro j; simpa [constTrajectory_n, constTrajectory_L] using hsol.holdup j t₀ ht₀
  · intro j; simpa [constTrajectory_H, constTrajectory_n, constTrajectory_T, constTrajectory_xVec]
      using hsol.edef j t₀ ht₀
  · intro j hj; simp_rw [← hydef]; exact hysumLower j hj

/-- Counterexample (`lm:stationary-solution-is-output-of-inner-algo`): under infinite reflux
(`ε ≡ 0`), a stationary constant solution of `SolvesUnpert` (`S = 2, C = 2`) with `C^2` and
`LawsC1On` laws, `(P₀, Q₀, Tcond₀) ∈ (0, ∞)³`, `x^j` in the standard simplex, `n^j > 0`,
`V^j > 0`, `L^1 > 0`, `T^j > 0`, and nonvanishing enthalpy denominators need not satisfy `(1708)` at
head stage `j = S`. -/
theorem stationary_unpert_head_ysum_disproof :
    ∃ (laws : ColumnLaws 2) (P₀ Q₀ Tcond₀ : ℝ) (n : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ)
      (H T : Fin 2 → ℝ) (L : Fin 1 → ℝ) (V : Fin 2 → ℝ),
      LawsC1On laws Set.univ Set.univ Set.univ Set.univ ∧
      (∀ i, ContDiffOn ℝ 2 (fun q : ℝ × ℝ × (Fin 2 → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) Set.univ) ∧
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ laws.fhl q.1 q.2) Set.univ ∧
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ laws.fhv q.1 q.2) Set.univ ∧
      ContDiffOn ℝ 2 laws.fhold Set.univ ∧
      0 < P₀ ∧ 0 < Q₀ ∧ 0 < Tcond₀ ∧
      (∀ j, x j ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j, 0 < T j) ∧ (∀ j, 0 < L j) ∧
      SolvesUnpert laws (constCtrl 0 P₀ Q₀ Tcond₀) (constTrajectory n x y H T L V) Set.univ ∧
      (∀ j, 0 < n j) ∧ (∀ j, 0 < V j) ∧
      (∀ j, laws.fhl (nextStageTemp T Tcond₀ j) (y j) - laws.fhv (T j) (y j) ≠ 0) ∧
      (∑ i : Fin 2, laws.fvle i P₀ (T ⟨1, by decide⟩) (x ⟨1, by decide⟩)) ≠ 1 := by
  let laws : ColumnLaws 2 :=
    ⟨fun i _ T _ ↦ if i.val = 0 then T else 0, fun T _ ↦ T, fun T _ ↦ T + 2, fun L ↦ L⟩
  let P₀ : ℝ := 1; let Q₀ : ℝ := 1; let Tcond₀ : ℝ := 1; let n : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i.val = 0 then 1 else 0
  let y : Fin 2 → Fin 2 → ℝ := fun j i ↦ if i.val = 0 then (if j.val = 0 then 1 else 2) else 0
  let H : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 2
  let T : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 2
  let L : Fin 1 → ℝ := fun _ ↦ 1; let V : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 1 / 3
  have hfvleC2 : ∀ i, ContDiffOn ℝ 2
      (fun q : ℝ × ℝ × (Fin 2 → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) Set.univ := fun i ↦ by
    fin_cases i
    · exact (contDiff_fst.comp contDiff_snd :
        ContDiff ℝ 2 (fun q : ℝ × ℝ × (Fin 2 → ℝ) ↦ q.2.1)).contDiffOn
    · exact (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ × ℝ × (Fin 2 → ℝ) ↦ (0 : ℝ))).contDiffOn
  have hfhlC2 : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ laws.fhl q.1 q.2) Set.univ :=
    (contDiff_fst : ContDiff ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ q.1)).contDiffOn
  have hfhvC2 : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ laws.fhv q.1 q.2) Set.univ :=
    ((contDiff_fst : ContDiff ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ q.1)).add
      (contDiff_const (c := (2 : ℝ)))).contDiffOn
  have hfholdC2 : ContDiffOn ℝ 2 laws.fhold Set.univ := contDiffOn_id
  refine ⟨laws, P₀, Q₀, Tcond₀, n, x, y, H, T, L, V,
    ?_, hfvleC2, hfhlC2, hfhvC2, hfholdC2,
    by norm_num [P₀], by norm_num [Q₀], by norm_num [Tcond₀], ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [lawsC1On_iff]
    refine ⟨isOpen_univ, isOpen_univ, isOpen_univ, isOpen_univ,
      fun i ↦ (hfvleC2 i).of_le (by norm_num),
      hfhlC2.of_le (by norm_num), hfhvC2.of_le (by norm_num), hfholdC2.of_le (by norm_num)⟩
  · intro _; rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩; rw [Fin.sum_univ_two]; norm_num [x]
  · intro j; fin_cases j <;> norm_num [T]
  · intro _; norm_num [L]
  · refine
      { nDeriv := fun j t _ ↦ ?_, xDeriv := fun j i t _ ↦ ?_, HDeriv := fun j t _ ↦ ?_
        xsum := fun j _ _ ↦ by
          rw [Fin.sum_univ_two, constTrajectory_x, constTrajectory_x]; norm_num [x]
        ydef := fun j i _ _ ↦ by
          simp only [constCtrl_P, constTrajectory_y, constTrajectory_T, constTrajectory_xVec]
          fin_cases j <;> fin_cases i <;> norm_num [laws, y, T]
        edef := fun j _ _ ↦ by
          rw [constTrajectory_H, constTrajectory_n, constTrajectory_T, constTrajectory_xVec]
          fin_cases j <;> norm_num [laws, H, n, T]
        holdup := fun j _ _ ↦ by rw [constTrajectory_n, constTrajectory_L]
        auxZero := fun j t _ ↦ ?_ }
    · have hzero : totMoleRHS (constCtrl 0 P₀ Q₀ Tcond₀)
          (constTrajectory n x y H T L V) j t = 0 := by
        simp only [totMoleRHS_def, constCtrl_eps, constTrajectory_L, constTrajectory_V]
        fin_cases j <;> [rw [totMoleVal_pot (by decide)]; rw [totMoleVal_head (by decide)]] <;>
          norm_num [L, V]
      rw [hzero]; exact hasDerivWithinAt_const t Set.univ _
    · have hzero : compMoleRHS (constCtrl 0 P₀ Q₀ Tcond₀)
          (constTrajectory n x y H T L V) 0 j ⟨i.val, by omega⟩ t = 0 := by
        simp only [compMoleRHS_def, constCtrl_eps, constTrajectory_L, constTrajectory_V,
          constTrajectory_x, constTrajectory_y, constTrajectory_n]
        fin_cases j <;> fin_cases i <;>
          [rw [compNumVal_pot (S := 2) (by decide)]; rw [compNumVal_head (S := 2) (by decide)]] <;>
          norm_num [x, y, L, V, n]
      rw [hzero]; exact hasDerivWithinAt_const t Set.univ _
    · have hzero : enthRHS laws (constCtrl 0 P₀ Q₀ Tcond₀)
          (constTrajectory n x y H T L V) j t = 0 := by
        simp only [enthRHS_def, constCtrl_eps, constCtrl_Q, constCtrl_Tcond, constTrajectory_L,
          constTrajectory_V, constTrajectory_x, constTrajectory_y, constTrajectory_T]
        fin_cases j <;> [rw [enthVal_pot (by decide)]; rw [enthVal_head (by decide)]] <;>
          norm_num [laws, Q₀, Tcond₀, T, L, V]
      rw [hzero]; exact hasDerivWithinAt_const t Set.univ _
    · simp only [auxVal_def, Fin.sum_univ_two, constCtrl_eps, constTrajectory_L, constTrajectory_V,
        constTrajectory_x, constTrajectory_y, constTrajectory_n]
      fin_cases j <;>
        [simp only [compNumVal_pot (S := 2) (by decide)];
          simp only [compNumVal_head (S := 2) (by decide)]] <;>
        norm_num [x, y, L, V, n]
  · intro j; norm_num [n]
  · intro j; fin_cases j <;> norm_num [V]
  · intro j; fin_cases j
    · rw [nextStageTemp_lt (by decide)]; norm_num [laws, T]
    · rw [nextStageTemp_head (by decide)]; norm_num [laws, T, Tcond₀]
  · rw [Fin.sum_univ_two]; norm_num [laws, T, x]

/-- Direct proof of `prop:output-of-inner-algo-is-stationary-solution` without invoking the
finite-efflux `SolvesBasic ↔ SolvesModBasic` equivalence: any vectors satisfying
`InnerLoopStageEqs`, `InnerLoopBubbleSum`, `x^0` in the standard simplex, `Q₀ > 0`, `n₀ > 0`,
`∀ L ≠ 0, fhold L ≠ 0`, and nonvanishing enthalpy denominators determine a constant stationary
solution of `SolvesUnpert` under infinite reflux (`ε ≡ 0`) on any set `I`. Note
`(P₀, Tcond₀) ∈ (0, ∞)²` is only needed for thermodynamic submodel evaluations rather than the
general column-law algebra. -/
theorem inner_loop_to_stationary_unpert {S C : ℕ} (hS : 2 ≤ S)
    {laws : ColumnLaws C} {P₀ Q₀ Tcond₀ : ℝ}
    {n : Fin S → ℝ} {x y : Fin S → Fin C → ℝ} {H T : Fin S → ℝ}
    {L : Fin (S - 1) → ℝ} {V : Fin S → ℝ}
    (hx0 : x ⟨0, by omega⟩ ∈
      Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ)))
    (hQ : 0 < Q₀) (hn0 : 0 < n ⟨0, by omega⟩) (hfhold : ∀ l, l ≠ 0 → laws.fhold l ≠ 0)
    (heqs : InnerLoopStageEqs laws P₀ Q₀ Tcond₀ n x y H T L V)
    (hbub : InnerLoopBubbleSum laws P₀ x T)
    (hden : ∀ j, laws.fhl (nextStageTemp T Tcond₀ j) (y j) - laws.fhv (T j) (y j) ≠ 0)
    (I : Set ℝ) :
    SolvesUnpert laws (constCtrl 0 P₀ Q₀ Tcond₀) (constTrajectory n x y H T L V) I := by
  rcases heqs with ⟨hydef, hv0, hvSucc, hxStep, hlEqV, hholdup, hHdef⟩
  have hysum : ∀ j, (∑ i : Fin C, y j i) = 1 := fun j ↦ by simp_rw [hydef]; exact hbub j
  have hxsum : ∀ j, (∑ i : Fin C, x j i) = 1 := by
    have hrec : ∀ k (hk : k < S), (∑ i : Fin C, x ⟨k, hk⟩ i) = 1 := fun k ↦ by
      induction k with
      | zero => intro _; exact (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx0).2
      | succ m _ =>
        intro hm; simp_rw [hxStep ⟨m, by omega⟩]; exact hysum ⟨m, by omega⟩
    exact fun j ↦ hrec j.val j.isLt
  have hVne : ∀ j, V j ≠ 0 := by
    have hrec : ∀ k (hk : k < S), V ⟨k, hk⟩ ≠ 0 := fun k ↦ by
      induction k with
      | zero => intro hk; rw [hv0 hk]; exact div_ne_zero (neg_ne_zero.mpr hQ.ne') (hden ⟨0, hk⟩)
      | succ m ih =>
        intro hm; rw [hvSucc ⟨m + 1, hm⟩ (Nat.succ_pos m)]
        refine mul_ne_zero (ih (by omega)) (div_ne_zero ?_ (hden ⟨m + 1, hm⟩))
        have hprev := hden ⟨m, by omega⟩
        rwa [nextStageTemp_lt (by dsimp only; omega)] at hprev
    exact fun j ↦ hrec j.val j.isLt
  have hnNe : ∀ j, n j ≠ 0 := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact hn0.ne'
    · rw [show j = ⟨(j.val - 1) + 1, by have := j.isLt; omega⟩ from Fin.ext (by dsimp; omega),
        hholdup ⟨j.val - 1, by have := j.isLt; omega⟩]
      exact hfhold _ (by rw [hlEqV]; exact hVne _)
  have htotZero : ∀ j, totMoleVal 0 L V j = 0 := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, totMoleVal_pot hS, hlEqV ⟨0, by omega⟩,
        sub_self]
    · by_cases hjs : j.val + 1 < S
      · rw [totMoleVal_mid hjpos hjs, hlEqV ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩,
          hlEqV ⟨j.val - 1, by have := j.isLt; omega⟩]; ring
      · rw [show j = ⟨S - 1, by omega⟩ from Fin.ext (by dsimp; have := j.isLt; omega),
          totMoleVal_head hS, hlEqV ⟨S - 2, by omega⟩]; ring
  have hcompZero : ∀ j i, compNumVal 0 L V x y 0 j i = 0 := fun j i ↦ by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, compNumVal_pot hS, hlEqV ⟨0, by omega⟩,
        hxStep ⟨0, by omega⟩ i]; simp only [Pi.zero_apply]; ring
    · by_cases hjs : j.val + 1 < S
      · rw [compNumVal_mid hjpos hjs, hlEqV ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩]
        have hstep1 := hxStep ⟨j.val, by omega⟩ i
        have hstep2 := hxStep ⟨j.val - 1, by have := j.isLt; omega⟩ i
        rw [show (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin S) = j from
          Fin.ext (by dsimp; omega)] at hstep2
        simp only [Pi.zero_apply]; rw [hstep1, hstep2]; ring
      · rw [show j = ⟨S - 1, by omega⟩ from Fin.ext (by dsimp; have := j.isLt; omega),
          compNumVal_head hS]
        have hstep2 := hxStep ⟨S - 2, by omega⟩ i
        rw [show (⟨S - 2 + 1, by omega⟩ : Fin S) = ⟨S - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hstep2
        simp only [Pi.zero_apply]; rw [hstep2]; ring
  have hentZero : ∀ j, enthVal laws 0 Q₀ Tcond₀ L V x y T j = 0 := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, enthVal_pot hS, hlEqV ⟨0, by omega⟩]
      have hx1 : x ⟨1, by omega⟩ = y ⟨0, by omega⟩ := funext (hxStep ⟨0, by omega⟩)
      have hv := hv0 (by omega : 0 < S); have hden0 := hden ⟨0, by omega⟩
      rw [nextStageTemp_lt (by dsimp only; omega)] at hv hden0
      have hmul := (eq_div_iff hden0).mp hv; rw [hx1]; linarith
    · have hxprev : x j = y ⟨j.val - 1, by have := j.isLt; omega⟩ := funext fun i ↦ by
        have hstep := hxStep ⟨j.val - 1, by have := j.isLt; omega⟩ i
        rwa [show (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin S) = j from
          Fin.ext (by dsimp; omega)] at hstep
      have hv := hvSucc j hjpos; have hdenj := hden j
      by_cases hjs : j.val + 1 < S
      · rw [enthVal_mid hjpos hjs, hlEqV ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩,
          hlEqV ⟨j.val - 1, by have := j.isLt; omega⟩, funext (hxStep ⟨j.val, by omega⟩), hxprev]
        rw [nextStageTemp_lt hjs] at hv hdenj; rw [mul_div_assoc'] at hv
        have hmul := (eq_div_iff hdenj).mp hv; linarith
      · rw [enthVal_last hjpos hjs, sub_zero, one_mul,
          hlEqV ⟨j.val - 1, by have := j.isLt; omega⟩, hxprev]
        rw [nextStageTemp_last hjs] at hv hdenj; rw [mul_div_assoc'] at hv
        have hmul := (eq_div_iff hdenj).mp hv; linarith
  exact
    { nDeriv := fun j t _ ↦ by
        simp_rw [totMoleRHS_def, constCtrl_eps, constTrajectory_L, constTrajectory_V, htotZero j]
        exact hasDerivWithinAt_const t I (n j)
      xDeriv := fun j i t _ ↦ by
        simp_rw [compMoleRHS_def, constCtrl_eps, constTrajectory_L, constTrajectory_V,
          constTrajectory_x, constTrajectory_y, constTrajectory_n, hcompZero j _, zero_div]
        exact hasDerivWithinAt_const t I _
      HDeriv := fun j t _ ↦ by
        simp_rw [enthRHS_def, constCtrl_eps, constCtrl_Q, constCtrl_Tcond, constTrajectory_L,
          constTrajectory_V, constTrajectory_x, constTrajectory_y, constTrajectory_T, hentZero j]
        exact hasDerivWithinAt_const t I (H j)
      xsum := fun j _ _ ↦ hxsum j, ydef := fun j i _ _ ↦ hydef j i
      edef := fun j _ _ ↦ hHdef j, holdup := fun j _ _ ↦ hholdup j
      auxZero := fun j _ _ ↦ by
        simp_rw [auxVal_def, constCtrl_eps, constTrajectory_L, constTrajectory_V,
          constTrajectory_x, constTrajectory_y, hcompZero j _, Finset.sum_const_zero, zero_div] }

end InnerLoop

/-! ### 2. Outer Loop, Relaxed BVP, and Auxiliary IVP Apparatus Transfer -/

section OuterLoopAndBvp

/-- Pot holdup computed in Algorithm 2 (`eq:n^1-and-xapp-as-functions-of-x^1`):
`n^1(x^1) = n^{app,0} - ∑_{j=2}^S n^j(x^1)`. -/
@[expose] def outerLoopPotHoldup {S : ℕ} (nappInit : ℝ) (nTail : Fin (S - 1) → ℝ) : ℝ :=
  nappInit - ∑ j : Fin (S - 1), nTail j

lemma outerLoopPotHoldup_def {S : ℕ} (nappInit : ℝ) (nTail : Fin (S - 1) → ℝ) :
    outerLoopPotHoldup nappInit nTail = nappInit - ∑ j : Fin (S - 1), nTail j := rfl

/-- Apparatus composition computed in Algorithm 2 (`eq:n^1-and-xapp-as-functions-of-x^1`). -/
@[expose] noncomputable def outerLoopApparatusComp {S C : ℕ} (nappInit n1 : ℝ) (x1 : Fin C → ℝ)
    (nTail : Fin (S - 1) → ℝ) (xTail : Fin (S - 1) → Fin C → ℝ) : Fin C → ℝ :=
  fun i ↦ (n1 * x1 i + ∑ j : Fin (S - 1), nTail j * xTail j i) / nappInit

lemma outerLoopApparatusComp_def {S C : ℕ} (nappInit n1 : ℝ) (x1 : Fin C → ℝ)
    (nTail : Fin (S - 1) → ℝ) (xTail : Fin (S - 1) → Fin C → ℝ) :
    outerLoopApparatusComp nappInit n1 x1 nTail xTail =
      fun i ↦ (n1 * x1 i + ∑ j : Fin (S - 1), nTail j * xTail j i) / nappInit := rfl
@[simp, grind =] lemma outerLoopApparatusComp_apply {S C : ℕ} (nappInit n1 : ℝ) (x1 : Fin C → ℝ)
    (nTail : Fin (S - 1) → ℝ) (xTail : Fin (S - 1) → Fin C → ℝ) (i : Fin C) :
    outerLoopApparatusComp nappInit n1 x1 nTail xTail i =
      (n1 * x1 i + ∑ j : Fin (S - 1), nTail j * xTail j i) / nappInit := rfl

/-- When the pot holdup is assigned via `outerLoopPotHoldup`, the trajectory's apparatus holdup
and apparatus composition equal `nappInit` and `outerLoopApparatusComp`, respectively. -/
theorem outerLoop_apparatus_ic_eq {S C : ℕ} (hS : 1 ≤ S)
    {traj : ColumnTrajectory S C} {t nappInit : ℝ}
    (hn0 : traj.n ⟨0, hS⟩ t =
      outerLoopPotHoldup nappInit (fun j : Fin (S - 1) ↦ traj.n ⟨j.val + 1, by omega⟩ t)) :
    apparatusHoldup traj t = nappInit ∧
      apparatusComp traj t = outerLoopApparatusComp nappInit (traj.n ⟨0, hS⟩ t)
        (traj.xVec ⟨0, hS⟩ t) (fun j : Fin (S - 1) ↦ traj.n ⟨j.val + 1, by omega⟩ t)
        (fun j : Fin (S - 1) ↦ traj.xVec ⟨j.val + 1, by omega⟩ t) := by
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 1 := ⟨S - 1, (Nat.sub_add_cancel hS).symm⟩
  have hnapp : apparatusHoldup traj t = nappInit := by
    rw [apparatusHoldup_def, Fin.sum_univ_succ, show (0 : Fin (m + 1)) = ⟨0, hS⟩ from rfl,
      hn0, outerLoopPotHoldup_def, show (∑ j : Fin m, traj.n j.succ t) =
        ∑ j : Fin (m + 1 - 1), traj.n ⟨j.val + 1, by omega⟩ t from rfl]
    ring
  refine ⟨hnapp, ?_⟩; ext i
  rw [apparatusComp_apply, outerLoopApparatusComp_apply, hnapp, Fin.sum_univ_succ]; congr 1

/-- Algorithm 2 (`alg:outer-loop`, `(625)-(632)`): when an inner-loop output `x, y, H, T, L, V`
and tail holdups satisfy `InnerLoopStageEqs`, `InnerLoopBubbleSum`, strict pot feasibility
`0 < n^1` with `n^1 = outerLoopPotHoldup nappInit nTail`, and the apparatus-composition target
`outerLoopApparatusComp ... = xappInit`, the resulting constant trajectory solves the stationary
unperturbed problem `SolvesUnpert` and satisfies `apparatusHoldup = nappInit` and
`apparatusComp = xappInit` at every time `t`. -/
theorem outerLoop_stationary_sol_of_feasible {S C : ℕ} (hS : 2 ≤ S)
    {laws : ColumnLaws C} {P₀ Q₀ Tcond₀ nappInit : ℝ} {xappInit : Fin C → ℝ}
    {n : Fin S → ℝ} {x y : Fin S → Fin C → ℝ} {H T : Fin S → ℝ}
    {L : Fin (S - 1) → ℝ} {V : Fin S → ℝ}
    (hx0 : x ⟨0, by omega⟩ ∈
      Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ)))
    (hQ : 0 < Q₀) (hfhold : ∀ l, l ≠ 0 → laws.fhold l ≠ 0)
    (heqs : InnerLoopStageEqs laws P₀ Q₀ Tcond₀ n x y H T L V)
    (hbub : InnerLoopBubbleSum laws P₀ x T)
    (hden : ∀ j, laws.fhl (nextStageTemp T Tcond₀ j) (y j) - laws.fhv (T j) (y j) ≠ 0)
    (hn0Eq : n ⟨0, by omega⟩ =
      outerLoopPotHoldup nappInit (fun j : Fin (S - 1) ↦ n ⟨j.val + 1, by omega⟩))
    (hFeas : 0 < n ⟨0, by omega⟩)
    (hCompEq : outerLoopApparatusComp nappInit (n ⟨0, by omega⟩) (x ⟨0, by omega⟩)
      (fun j : Fin (S - 1) ↦ n ⟨j.val + 1, by omega⟩)
      (fun j : Fin (S - 1) ↦ x ⟨j.val + 1, by omega⟩) = xappInit)
    (I : Set ℝ) :
    SolvesUnpert laws (constCtrl 0 P₀ Q₀ Tcond₀) (constTrajectory n x y H T L V) I ∧
      ∀ t, apparatusHoldup (constTrajectory n x y H T L V) t = nappInit ∧
        apparatusComp (constTrajectory n x y H T L V) t = xappInit := by
  refine ⟨inner_loop_to_stationary_unpert hS hx0 hQ hFeas hfhold heqs hbub hden I, fun t ↦ ?_⟩
  have hic := outerLoop_apparatus_ic_eq (by omega : 1 ≤ S)
    (traj := constTrajectory n x y H T L V) (t := t) (nappInit := nappInit) hn0Eq
  exact ⟨hic.1, hic.2.trans hCompEq⟩

/-- Solution to the instationary relaxed initialization BVP (`(673)-(680)`): `traj`, slack
variables `slack`, and efflux trajectory `eps` solve `SolvesRelaxed` on `[tpre, 0]` with
constant `(P₀, Q₀, Tcond₀)`, `eps tpre = 0`, `eps 0 = eps₀`, `apparatusHoldup traj 0 = nappInit`,
and `apparatusComp traj 0 = xappInit`. -/
structure SolvesRelaxedBvp {S C : ℕ} (laws : ColumnLaws C)
    (P₀ Q₀ Tcond₀ eps₀ nappInit : ℝ) (xappInit : Fin C → ℝ) (tpre : ℝ)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (eps : ℝ → ℝ) : Prop where
  relaxed : SolvesRelaxed laws (effluxCtrl eps P₀ Q₀ Tcond₀) traj slack (Set.Icc tpre 0)
  epsStart : eps tpre = 0
  epsEnd : eps 0 = eps₀
  holdupEnd : apparatusHoldup traj 0 = nappInit
  compEnd : apparatusComp traj 0 = xappInit

lemma solvesRelaxedBvp_iff {S C : ℕ} (laws : ColumnLaws C) (P₀ Q₀ Tcond₀ eps₀ nappInit : ℝ)
    (xappInit : Fin C → ℝ) (tpre : ℝ) (traj : ColumnTrajectory S C)
    (slack : Fin S → ℝ → ℝ) (eps : ℝ → ℝ) :
    SolvesRelaxedBvp laws P₀ Q₀ Tcond₀ eps₀ nappInit xappInit tpre traj slack eps ↔
      SolvesRelaxed laws (effluxCtrl eps P₀ Q₀ Tcond₀) traj slack (Set.Icc tpre 0) ∧
      eps tpre = 0 ∧ eps 0 = eps₀ ∧
      apparatusHoldup traj 0 = nappInit ∧ apparatusComp traj 0 = xappInit :=
  ⟨fun h ↦ ⟨h.relaxed, h.epsStart, h.epsEnd, h.holdupEnd, h.compEnd⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every solution of the auxiliary perturbed IVP (`(698)-(704)`) whose differential state variables
`(n^j, x_1^j, ..., x_{C-1}^j)` agree with a relaxed BVP solution `trajIn` at `t = 0` satisfies the
original apparatus initial conditions `(558)`. -/
theorem auxiliary_ivp_satisfies_apparatus_ic {S C : ℕ} (hC : 1 ≤ C)
    {laws : ColumnLaws C} {P₀ Q₀ Tcond₀ eps₀ nappInit : ℝ} {xappInit : Fin C → ℝ}
    {tpre : ℝ} (htpre : tpre ≤ 0)
    {ctrl : ColumnControls} {traj trajIn : ColumnTrajectory S C}
    {δ : Fin S → Fin C → ℝ} {I : Set ℝ} {slack : Fin S → ℝ → ℝ} {eps : ℝ → ℝ}
    (hbvp : SolvesRelaxedBvp laws P₀ Q₀ Tcond₀ eps₀ nappInit xappInit tpre trajIn slack eps)
    (hivp : SolvesPerturbed laws ctrl traj δ I) (h0I : (0 : ℝ) ∈ I)
    (hn0 : ∀ j, traj.n j 0 = trajIn.n j 0)
    (hx0 : ∀ (j : Fin S) (i : Fin (C - 1)),
      traj.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ 0 =
        trajIn.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ 0) :
    apparatusHoldup traj 0 = nappInit ∧ apparatusComp traj 0 = xappInit := by
  have h0Bvp : (0 : ℝ) ∈ Set.Icc tpre 0 := ⟨htpre, le_rfl⟩
  have hxAll : ∀ j i, traj.x j i 0 = trajIn.x j i 0 := by
    intro j i; by_cases hi : i.val < C - 1
    · exact hx0 j ⟨i.val, hi⟩
    · rw [show i = ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ from
          Fin.ext (by dsimp; have := i.isLt; omega)]
      have ha := (last_eq_one_sub_sum_iff hC (fun m ↦ traj.x j m 0)).mpr (hivp.xsum j 0 h0I)
      have hb := (last_eq_one_sub_sum_iff hC (fun m ↦ trajIn.x j m 0)).mpr
        (hbvp.relaxed.unpert.xsum j 0 h0Bvp)
      rw [ha, hb]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ hx0 j k
  have hnapp : apparatusHoldup traj 0 = nappInit := by
    rw [← hbvp.holdupEnd, apparatusHoldup_def, apparatusHoldup_def]
    exact Finset.sum_congr rfl fun j _ ↦ hn0 j
  refine ⟨hnapp, ?_⟩; rw [← hbvp.compEnd]; ext i
  rw [apparatusComp_apply, apparatusComp_apply, hnapp, hbvp.holdupEnd]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hn0 j, hxAll j i]

end OuterLoopAndBvp

end Papers.arxiv_2506_21483
