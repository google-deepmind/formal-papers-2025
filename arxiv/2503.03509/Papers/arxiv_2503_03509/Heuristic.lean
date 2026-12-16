/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Roadmap

import Mathlib.Tactic.Linarith

/-!
# Admissibility and Consistency of Eq. (4) Reverse & Forward Transition Heuristics

This module formalizes the transition-graph heuristics from Section 3 (Eq. (4) for PRM\*, and the
analogous cost-to-come heuristic for AIT\*/EIT\*) of
*Sampling-Based Multi-Modal Multi-Robot Multi-Goal Path Planning*
(Hartmann, Heinle, Huang, Coros; `arXiv:2503.03509v3`):

- `revHeuristic` (Eq. (4)):
  `h(q, m) = 0` for terminal modes `m ∈ P.terminalModes`, and otherwise
  `h(q, m) = ⨅ (q_i, m) ∈ T_m, (c(q, q_i) + c_rev(q_i, m))`,
  where `c_rev` is the optimal reverse-search lower bound over the transition graph.
- `revHeuristic_consistent_move`, `revHeuristic_consistent_transition`: exact consistency across
  in-mode edges and zero-cost mode transitions.
- `revHeuristic_admissible`: exact admissibility for every valid multi-modal roadmap path to a
  terminal mode.
- `fwdHeuristic`: the symmetric AIT\*/EIT\* a priori cost-to-come heuristic from `(qStart, mStart)`,
  with exact consistency (`fwdHeuristic_consistent_move`, `fwdHeuristic_consistent_transition`) and
  admissibility (`fwdHeuristic_admissible`).
-/

open scoped ENNReal

namespace Papers.arxiv_2503_03509

public section

section TransitionHeuristics

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Relaxed multi-modal path inside a roadmap vertex set `V` (ignoring obstacle collision checks
and connection-radius bounds, keeping only triangle-inequality in-mode displacements and valid
zero-cost mode transitions). Used to define the exact lower-bound costs `cRev` and `cFwd` on the
transition graph. -/
inductive TransRelaxedPath (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) : Q → M → Q → M → ℝ → Prop
  | refl {q : Q} {m : M} :
      (q, m) ∈ V →
      TransRelaxedPath P cost V q m q m 0
  | move {q₀ q₁ q₂ : Q} {m₀ m : M} {C : ℝ} :
      TransRelaxedPath P cost V q₀ m₀ q₁ m C →
      (q₂, m) ∈ V →
      TransRelaxedPath P cost V q₀ m₀ q₂ m (C + cost.dist q₁ q₂)
  | transition {q₀ q : Q} {m₀ m m' : M} {C : ℝ} :
      TransRelaxedPath P cost V q₀ m₀ q m C →
      (q, m') ∈ V →
      m' ∈ P.nextModes m q →
      TransRelaxedPath P cost V q₀ m₀ q m' C

/-- Every relaxed path has nonnegative total cost. -/
lemma TransRelaxedPath.cost_nonneg {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {V : Finset (Q × M)} {q₁ q₂ : Q} {m₁ m₂ : M} {C : ℝ}
    (h : TransRelaxedPath P cost V q₁ m₁ q₂ m₂ C) : 0 ≤ C := by
  induction h with
  | refl _ => exact le_refl 0
  | move _ _ ih => exact add_nonneg ih (cost.dist_nonneg _ _)
  | transition _ _ _ ih => exact ih

/-- Triangle inequality lower bound along any relaxed path (even across mode transitions, since
transitions leave configuration `q` unchanged). -/
lemma TransRelaxedPath.dist_le_cost {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {V : Finset (Q × M)} {q₁ q₂ : Q} {m₁ m₂ : M} {C : ℝ}
    (h : TransRelaxedPath P cost V q₁ m₁ q₂ m₂ C) : cost.dist q₁ q₂ ≤ C := by
  induction h with
  | refl _ => rw [cost.dist_self]
  | move _ _ ih =>
    exact le_trans (cost.dist_triangle _ _ _) (add_le_add ih le_rfl)
  | transition _ _ _ ih => exact ih

/-- Concatenation of two relaxed paths. -/
lemma TransRelaxedPath.trans {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {V : Finset (Q × M)} {q₁ q₂ q₃ : Q} {m₁ m₂ m₃ : M} {C₁ C₂ : ℝ}
    (h₁ : TransRelaxedPath P cost V q₁ m₁ q₂ m₂ C₁)
    (h₂ : TransRelaxedPath P cost V q₂ m₂ q₃ m₃ C₂) :
    TransRelaxedPath P cost V q₁ m₁ q₃ m₃ (C₁ + C₂) := by
  induction h₂ with
  | refl _ => simpa using h₁
  | move _ hq ih =>
    rw [← add_assoc]
    exact TransRelaxedPath.move (ih h₁) hq
  | transition _ hm'V hm' ih =>
    exact TransRelaxedPath.transition (ih h₁) hm'V hm'

/-- Every collision-free roadmap path is a relaxed path with identical cost. -/
lemma RoadmapPathCost.toTransRelaxed {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {rConn : ℝ} {V : Finset (Q × M)} {q₁ q₂ : Q} {m₁ m₂ : M} {C : ℝ}
    (h : RoadmapPathCost P cost rConn V q₁ m₁ q₂ m₂ C) :
    TransRelaxedPath P cost V q₁ m₁ q₂ m₂ C := by
  induction h with
  | refl hv => exact TransRelaxedPath.refl hv
  | move _ hq _ _ ih => exact TransRelaxedPath.move ih hq
  | transition _ hm'V hm' ih => exact TransRelaxedPath.transition ih hm'V hm'

/-- Optimal reverse-search lower bound `c_rev(q, m)` from `(q, m)` to any terminal mode over the
relaxed transition graph on `V` (Eq. (4) of `arXiv:2503.03509v3`). -/
@[expose] noncomputable def cRev (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) (q : Q) (m : M) : ℝ≥0∞ :=
  ⨅ (qT : Q) (mT : M) (_ : mT ∈ P.terminalModes) (C : ℝ)
    (_ : TransRelaxedPath P cost V q m qT mT C), ENNReal.ofReal C

open Classical in
/-- Eq. (4) heuristic of `arXiv:2503.03509v3`:
`h(q, m) = 0` if `m` is terminal, and otherwise
`h(q, m) = min_i [c(q, q_i^{m,trans}) + c_rev(q_i^{m,trans})]`
over all transition vertices `(q_i, m) ∈ V` in mode `m`. -/
@[expose] noncomputable def revHeuristic (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) (q : Q) (m : M) : ℝ≥0∞ :=
  if m ∈ P.terminalModes then 0
  else
    ⨅ (qTr : Q) (_ : (qTr, m) ∈ V) (_ : (P.nextModes m qTr).Nonempty),
      (ENNReal.ofReal (cost.dist q qTr) + cRev P cost V qTr m)

/-- Terminal modes have zero reverse heuristic value. -/
lemma revHeuristic_terminal (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) {q : Q} {m : M} (hm : m ∈ P.terminalModes) :
    revHeuristic P cost V q m = 0 := by
  unfold revHeuristic
  simp only [hm, ↓reduceIte]

/-- **Consistency of Eq. (4) across any in-mode motion `(q₁, m) → (q₂, m)`**:
`h(q₁, m) ≤ c(q₁, q₂) + h(q₂, m)`. -/
theorem revHeuristic_consistent_move (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) (q₁ q₂ : Q) (m : M) :
    revHeuristic P cost V q₁ m ≤
      ENNReal.ofReal (cost.dist q₁ q₂) + revHeuristic P cost V q₂ m := by
  unfold revHeuristic
  by_cases hm : m ∈ P.terminalModes
  · simp only [hm, ↓reduceIte, add_zero, zero_le]
  · simp only [hm, ↓reduceIte]
    rw [ENNReal.add_iInf]
    apply le_iInf; intro qTr
    rw [ENNReal.add_iInf]
    apply le_iInf; intro hqTrV
    rw [ENNReal.add_iInf]
    apply le_iInf; intro hnext
    calc
      (⨅ (qTr' : Q) (_ : (qTr', m) ∈ V) (_ : (P.nextModes m qTr').Nonempty),
          (ENNReal.ofReal (cost.dist q₁ qTr') + cRev P cost V qTr' m))
          ≤ ENNReal.ofReal (cost.dist q₁ qTr) + cRev P cost V qTr m :=
        iInf₂_le_of_le qTr hqTrV (iInf_le _ hnext)
      _ ≤ ENNReal.ofReal (cost.dist q₁ q₂ + cost.dist q₂ qTr) + cRev P cost V qTr m := by
        gcongr
        exact cost.dist_triangle q₁ q₂ qTr
      _ = ENNReal.ofReal (cost.dist q₁ q₂) +
            (ENNReal.ofReal (cost.dist q₂ qTr) + cRev P cost V qTr m) := by
        rw [ENNReal.ofReal_add (cost.dist_nonneg _ _) (cost.dist_nonneg _ _), add_assoc]

/-- **Consistency of Eq. (4) across any zero-cost mode transition `(q, m) → (q, m')`**:
`h(q, m) ≤ h(q, m')` whenever `(q, m) ∈ V`, `(q, m') ∈ V`, and `m' ∈ P.nextModes m q`. -/
theorem revHeuristic_consistent_transition (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) {q : Q} {m m' : M}
    (hqm : (q, m) ∈ V) (hqm' : (q, m') ∈ V) (hnext : m' ∈ P.nextModes m q) :
    revHeuristic P cost V q m ≤ revHeuristic P cost V q m' := by
  unfold revHeuristic
  by_cases hm : m ∈ P.terminalModes
  · simp only [hm, ↓reduceIte, zero_le]
  · simp only [hm, ↓reduceIte]
    have hself :
        (⨅ (qTr : Q) (_ : (qTr, m) ∈ V) (_ : (P.nextModes m qTr).Nonempty),
          (ENNReal.ofReal (cost.dist q qTr) + cRev P cost V qTr m)) ≤ cRev P cost V q m := by
      calc
        (⨅ (qTr : Q) (_ : (qTr, m) ∈ V) (_ : (P.nextModes m qTr).Nonempty),
            (ENNReal.ofReal (cost.dist q qTr) + cRev P cost V qTr m))
            ≤ ENNReal.ofReal (cost.dist q q) + cRev P cost V q m :=
          iInf₂_le_of_le q hqm (iInf_le _ ⟨m', hnext⟩)
        _ = cRev P cost V q m := by rw [cost.dist_self, ENNReal.ofReal_zero, zero_add]
    refine le_trans hself ?_
    by_cases hm' : m' ∈ P.terminalModes
    · simp only [hm', ↓reduceIte]
      have hpath : TransRelaxedPath P cost V q m q m' 0 :=
        TransRelaxedPath.transition (TransRelaxedPath.refl hqm) hqm' hnext
      calc
        cRev P cost V q m ≤ ENNReal.ofReal 0 :=
          iInf₂_le_of_le q m' (iInf₂_le_of_le hm' 0 (iInf_le _ hpath))
        _ = 0 := ENNReal.ofReal_zero
    · simp only [hm', ↓reduceIte]
      apply le_iInf; intro qTr'
      apply le_iInf; intro hqTr'V
      apply le_iInf; intro _
      unfold cRev
      rw [ENNReal.add_iInf]
      apply le_iInf; intro qT
      rw [ENNReal.add_iInf]
      apply le_iInf; intro mT
      rw [ENNReal.add_iInf]
      apply le_iInf; intro hmT
      rw [ENNReal.add_iInf]
      apply le_iInf; intro C
      rw [ENNReal.add_iInf]
      apply le_iInf; intro hPath
      have hstep : TransRelaxedPath P cost V q m qTr' m' (cost.dist q qTr') := by
        have htr : TransRelaxedPath P cost V q m q m' 0 :=
          TransRelaxedPath.transition (TransRelaxedPath.refl hqm) hqm' hnext
        simpa using TransRelaxedPath.move htr hqTr'V
      have hfull : TransRelaxedPath P cost V q m qT mT (cost.dist q qTr' + C) :=
        hstep.trans hPath
      calc
        (⨅ (qT' : Q) (mT' : M) (_ : mT' ∈ P.terminalModes) (C' : ℝ)
            (_ : TransRelaxedPath P cost V q m qT' mT' C'), ENNReal.ofReal C')
            ≤ ENNReal.ofReal (cost.dist q qTr' + C) :=
          iInf₂_le_of_le qT mT (iInf₂_le_of_le hmT (cost.dist q qTr' + C) (iInf_le _ hfull))
        _ = ENNReal.ofReal (cost.dist q qTr') + ENNReal.ofReal C :=
          ENNReal.ofReal_add (cost.dist_nonneg _ _) hPath.cost_nonneg

/-- **Admissibility of Eq. (4) (`revHeuristic`)**:
For every valid collision-free roadmap path from `(q, m)` to any terminal state `(qT, mT)` of
cost `C`, `revHeuristic P cost V q m ≤ ENNReal.ofReal C`. -/
theorem revHeuristic_admissible {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {rConn : ℝ} {V : Finset (Q × M)} {q qT : Q} {m mT : M} {C : ℝ}
    (hPath : RoadmapPathCost P cost rConn V q m qT mT C)
    (hTerm : mT ∈ P.terminalModes) :
    revHeuristic P cost V q m ≤ ENNReal.ofReal C := by
  -- Prove the general telescoping inequality `h(q₁, m₁) ≤ ofReal C + h(q₂, m₂)`.
  have htele : ∀ {q₁ q₂ : Q} {m₁ m₂ : M} {C' : ℝ},
      RoadmapPathCost P cost rConn V q₁ m₁ q₂ m₂ C' →
      revHeuristic P cost V q₁ m₁ ≤ ENNReal.ofReal C' + revHeuristic P cost V q₂ m₂ ∧
      (q₂, m₂) ∈ V := by
    intro q₁ q₂ m₁ m₂ C' hP
    induction hP with
    | refl hv =>
      exact ⟨by simp, hv⟩
    | move hP' hq₂' _ _ ih =>
      refine ⟨?_, hq₂'⟩
      have hC''_nn := hP'.toTransRelaxed.cost_nonneg
      rw [ENNReal.ofReal_add hC''_nn (cost.dist_nonneg _ _), add_assoc]
      exact le_trans ih.1
        (add_le_add le_rfl (revHeuristic_consistent_move P cost V _ _ _))
    | transition _ hm''V hnext ih =>
      refine ⟨?_, hm''V⟩
      exact le_trans ih.1
        (add_le_add le_rfl (revHeuristic_consistent_transition P cost V ih.2 hm''V hnext))
  have h := (htele hPath).1
  rw [revHeuristic_terminal P cost V hTerm, add_zero] at h
  exact h

/-- Optimal forward-search lower bound `c_fwd(q, m)` from `(P.qStart, P.mStart)` to `(q, m)` over
the relaxed transition graph on `V` (Section 3, AIT\*/EIT\* cost-to-come heuristic). -/
@[expose] noncomputable def cFwd (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) (q : Q) (m : M) : ℝ≥0∞ :=
  ⨅ (C : ℝ) (_ : TransRelaxedPath P cost V P.qStart P.mStart q m C), ENNReal.ofReal C

open Classical in
/-- AIT\*/EIT\* a priori cost-to-come heuristic (Section 3 of `arXiv:2503.03509v3`, analogous to
Eq. (4)): `c(qStart, q)` in `P.mStart`, and otherwise
`min_i [c_fwd(q_i, m) + c(q_i, q)]` over all incoming transition vertices `(q_i, m) ∈ V`. -/
@[expose] noncomputable def fwdHeuristic (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) (q : Q) (m : M) : ℝ≥0∞ :=
  if m = P.mStart then ENNReal.ofReal (cost.dist P.qStart q)
  else
    ⨅ (qTr : Q) (_ : (qTr, m) ∈ V) (_ : ∃ mPrev, (qTr, mPrev) ∈ V ∧ m ∈ P.nextModes mPrev qTr),
      (cFwd P cost V qTr m + ENNReal.ofReal (cost.dist qTr q))

/-- The start state has zero forward cost-to-come heuristic. -/
lemma fwdHeuristic_start (P : MRMGProblem Q M) (cost : CostSeminorm Q) (V : Finset (Q × M)) :
    fwdHeuristic P cost V P.qStart P.mStart = 0 := by
  unfold fwdHeuristic
  simp [cost.dist_self]

/-- **Consistency of the AIT\*/EIT\* forward heuristic across any in-mode motion**:
`g_hat(q₂, m) ≤ g_hat(q₁, m) + c(q₁, q₂)`. -/
theorem fwdHeuristic_consistent_move (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) (q₁ q₂ : Q) (m : M) :
    fwdHeuristic P cost V q₂ m ≤
      fwdHeuristic P cost V q₁ m + ENNReal.ofReal (cost.dist q₁ q₂) := by
  unfold fwdHeuristic
  by_cases hm : m = P.mStart
  · simp only [hm, ↓reduceIte]
    calc
      ENNReal.ofReal (cost.dist P.qStart q₂)
          ≤ ENNReal.ofReal (cost.dist P.qStart q₁ + cost.dist q₁ q₂) :=
        ENNReal.ofReal_le_ofReal (cost.dist_triangle P.qStart q₁ q₂)
      _ = ENNReal.ofReal (cost.dist P.qStart q₁) + ENNReal.ofReal (cost.dist q₁ q₂) :=
        ENNReal.ofReal_add (cost.dist_nonneg _ _) (cost.dist_nonneg _ _)
  · simp only [hm, ↓reduceIte]
    rw [ENNReal.iInf_add]
    apply le_iInf; intro qTr
    rw [ENNReal.iInf_add]
    apply le_iInf; intro hqTrV
    rw [ENNReal.iInf_add]
    apply le_iInf; intro hprev
    calc
      (⨅ (qTr' : Q) (_ : (qTr', m) ∈ V)
          (_ : ∃ mPrev, (qTr', mPrev) ∈ V ∧ m ∈ P.nextModes mPrev qTr'),
          (cFwd P cost V qTr' m + ENNReal.ofReal (cost.dist qTr' q₂)))
          ≤ cFwd P cost V qTr m + ENNReal.ofReal (cost.dist qTr q₂) :=
        iInf₂_le_of_le qTr hqTrV (iInf_le _ hprev)
      _ ≤ cFwd P cost V qTr m + ENNReal.ofReal (cost.dist qTr q₁ + cost.dist q₁ q₂) := by
        gcongr; exact cost.dist_triangle qTr q₁ q₂
      _ = cFwd P cost V qTr m + ENNReal.ofReal (cost.dist qTr q₁) +
            ENNReal.ofReal (cost.dist q₁ q₂) := by
        rw [ENNReal.ofReal_add (cost.dist_nonneg _ _) (cost.dist_nonneg _ _), add_assoc]

/-- **Consistency of the AIT\*/EIT\* forward heuristic across any zero-cost transition
`(q, m) → (q, m')`**: `g_hat(q, m') ≤ g_hat(q, m)` whenever `(P.qStart, P.mStart) ∈ V`,
`(q, m) ∈ V`, `(q, m') ∈ V`, and `m' ∈ P.nextModes m q`. -/
theorem fwdHeuristic_consistent_transition (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (V : Finset (Q × M)) (hStartV : (P.qStart, P.mStart) ∈ V) {q : Q} {m m' : M}
    (hqm : (q, m) ∈ V) (hqm' : (q, m') ∈ V) (hnext : m' ∈ P.nextModes m q) :
    fwdHeuristic P cost V q m' ≤ fwdHeuristic P cost V q m := by
  unfold fwdHeuristic
  by_cases hm' : m' = P.mStart
  · simp only [hm', ↓reduceIte]
    by_cases hm : m = P.mStart
    · simp only [hm, ↓reduceIte, le_refl]
    · simp only [hm, ↓reduceIte]
      apply le_iInf; intro qTr
      apply le_iInf; intro _
      apply le_iInf; intro _
      unfold cFwd
      rw [ENNReal.iInf_add]
      apply le_iInf; intro C
      rw [ENNReal.iInf_add]
      apply le_iInf; intro hP
      calc
        ENNReal.ofReal (cost.dist P.qStart q)
            ≤ ENNReal.ofReal (cost.dist P.qStart qTr + cost.dist qTr q) :=
          ENNReal.ofReal_le_ofReal (cost.dist_triangle P.qStart qTr q)
        _ = ENNReal.ofReal (cost.dist P.qStart qTr) + ENNReal.ofReal (cost.dist qTr q) :=
          ENNReal.ofReal_add (cost.dist_nonneg _ _) (cost.dist_nonneg _ _)
        _ ≤ ENNReal.ofReal C + ENNReal.ofReal (cost.dist qTr q) := by
          gcongr; exact hP.dist_le_cost
  · simp only [hm', ↓reduceIte]
    have hself :
        (⨅ (qTr : Q) (_ : (qTr, m') ∈ V)
            (_ : ∃ mPrev, (qTr, mPrev) ∈ V ∧ m' ∈ P.nextModes mPrev qTr),
            (cFwd P cost V qTr m' + ENNReal.ofReal (cost.dist qTr q))) ≤ cFwd P cost V q m' := by
      calc
        (⨅ (qTr : Q) (_ : (qTr, m') ∈ V)
            (_ : ∃ mPrev, (qTr, mPrev) ∈ V ∧ m' ∈ P.nextModes mPrev qTr),
            (cFwd P cost V qTr m' + ENNReal.ofReal (cost.dist qTr q)))
            ≤ cFwd P cost V q m' + ENNReal.ofReal (cost.dist q q) :=
          iInf₂_le_of_le q hqm' (iInf_le _ ⟨m, hqm, hnext⟩)
        _ = cFwd P cost V q m' := by rw [cost.dist_self, ENNReal.ofReal_zero, add_zero]
    refine le_trans hself ?_
    by_cases hm : m = P.mStart
    · simp only [hm, ↓reduceIte]
      subst hm
      have hmove : TransRelaxedPath P cost V P.qStart P.mStart q P.mStart (cost.dist P.qStart q) :=
        by simpa using TransRelaxedPath.move (TransRelaxedPath.refl hStartV) hqm
      have hfull : TransRelaxedPath P cost V P.qStart P.mStart q m' (cost.dist P.qStart q) :=
        TransRelaxedPath.transition hmove hqm' hnext
      exact iInf₂_le (cost.dist P.qStart q) hfull
    · simp only [hm, ↓reduceIte]
      apply le_iInf; intro qTr
      apply le_iInf; intro hqTrV
      apply le_iInf; intro _
      unfold cFwd
      rw [ENNReal.iInf_add]
      apply le_iInf; intro C
      rw [ENNReal.iInf_add]
      apply le_iInf; intro hP
      have hfull : TransRelaxedPath P cost V P.qStart P.mStart q m' (C + cost.dist qTr q) :=
        TransRelaxedPath.transition (TransRelaxedPath.move hP hqm) hqm' hnext
      calc
        (⨅ (C' : ℝ) (_ : TransRelaxedPath P cost V P.qStart P.mStart q m' C'), ENNReal.ofReal C')
            ≤ ENNReal.ofReal (C + cost.dist qTr q) := iInf₂_le _ hfull
        _ = ENNReal.ofReal C + ENNReal.ofReal (cost.dist qTr q) :=
          ENNReal.ofReal_add hP.cost_nonneg (cost.dist_nonneg _ _)

/-- **Admissibility of the AIT\*/EIT\* forward cost-to-come heuristic (`fwdHeuristic`)**:
For every valid collision-free roadmap path from `(P.qStart, P.mStart)` to `(q, m)` of cost `C`,
`fwdHeuristic P cost V q m ≤ ENNReal.ofReal C`. -/
theorem fwdHeuristic_admissible {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {rConn : ℝ} {V : Finset (Q × M)} {q : Q} {m : M} {C : ℝ}
    (hPath : RoadmapPathCost P cost rConn V P.qStart P.mStart q m C) :
    fwdHeuristic P cost V q m ≤ ENNReal.ofReal C := by
  have haux : ∀ {q₀ q' : Q} {m₀ m' : M} {C' : ℝ},
      RoadmapPathCost P cost rConn V q₀ m₀ q' m' C' →
      q₀ = P.qStart → m₀ = P.mStart →
      fwdHeuristic P cost V q' m' ≤ ENNReal.ofReal C' ∧
      (P.qStart, P.mStart) ∈ V ∧ (q', m') ∈ V := by
    intro q₀ q' m₀ m' C' hP
    induction hP with
    | refl hv =>
      rintro rfl rfl
      exact ⟨by rw [fwdHeuristic_start]; exact zero_le, hv, hv⟩
    | move hP' hq₂ _ _ ih =>
      intro hq₀ hm₀
      have hih := ih hq₀ hm₀
      refine ⟨?_, hih.2.1, hq₂⟩
      have hC'_nn := hP'.toTransRelaxed.cost_nonneg
      rw [ENNReal.ofReal_add hC'_nn (cost.dist_nonneg _ _)]
      exact le_trans (fwdHeuristic_consistent_move P cost V _ _ _)
        (add_le_add hih.1 le_rfl)
    | transition _ hm''V hnext ih =>
      intro hq₀ hm₀
      have hih := ih hq₀ hm₀
      refine ⟨?_, hih.2.1, hm''V⟩
      have htr := fwdHeuristic_consistent_transition P cost V hih.2.1 hih.2.2 hm''V hnext
      exact le_trans htr hih.1
  exact (haux hPath rfl rfl).1

end TransitionHeuristics

end

end Papers.arxiv_2503_03509
