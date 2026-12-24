/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.RRTStar
public import Papers.arxiv_2503_03509.Probability

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Modal Roadmap (PRM / AIT* / EIT*) Definitions and Markov Operator

This module defines the multi-modal geometric roadmap shared by PRM*, AIT*, and EIT* in Section 3
(*Considerations for Multi-Modal, Multi-Goal Planners* and *Proof sketches*) of
*Sampling-Based Multi-Modal Multi-Robot Multi-Goal Path Planning*
(Hartmann, Heinle, Huang, Coros; `arXiv:2503.03509v3`):

- `RoadmapPath` and `RoadmapPathCost`: valid collision-free multi-modal paths inside a sampled
  roadmap vertex set `V` of connection radius `rConn > 0`, with soundness (`toValidPath`,
  `toValidPathCost`).
- `prmStep`, `ValidPRMState`, `stepOpPRM`, `PRMMilestoneChain`, and
  `tendsto_one_of_prmMilestoneChain`.
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace Papers.arxiv_2503_03509

public section

section RoadmapPaths

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Valid collision-free multi-modal path inside a finite vertex set `V` using in-mode edges of
norm length at most `rConn` and zero-cost mode transitions in `P.nextModes`. -/
inductive RoadmapPath (P : MRMGProblem Q M) (rConn : ℝ) (V : Finset (Q × M)) : Q → M → Prop
  | start : (P.qStart, P.mStart) ∈ V → RoadmapPath P rConn V P.qStart P.mStart
  | move {q₁ q₂ : Q} {m : M} :
      RoadmapPath P rConn V q₁ m →
      (q₂, m) ∈ V →
      ‖q₂ - q₁‖ ≤ rConn →
      SegmentFree (P.free m) q₁ q₂ →
      RoadmapPath P rConn V q₂ m
  | transition {q : Q} {m m' : M} :
      RoadmapPath P rConn V q m →
      (q, m') ∈ V →
      m' ∈ P.nextModes m q →
      RoadmapPath P rConn V q m'

/-- Every roadmap path is a genuine `ValidPath`. -/
lemma RoadmapPath.toValidPath {P : MRMGProblem Q M} {rConn : ℝ} {V : Finset (Q × M)}
    {q : Q} {m : M} (h : RoadmapPath P rConn V q m) : ValidPath P q m := by
  induction h with
  | start _ => exact ValidPath.start
  | move _ _ _ hseg ih => exact ValidPath.move ih hseg
  | transition _ _ hm' ih => exact ValidPath.transition ih hm'

/-- Monotonicity of `RoadmapPath` under enlarging the vertex set `V`. -/
lemma RoadmapPath.mono {P : MRMGProblem Q M} {rConn : ℝ} {V₁ V₂ : Finset (Q × M)}
    (hV : V₁ ⊆ V₂) {q : Q} {m : M} (h : RoadmapPath P rConn V₁ q m) :
    RoadmapPath P rConn V₂ q m := by
  induction h with
  | start hs => exact RoadmapPath.start (hV hs)
  | move _ hq₂ hlen hseg ih => exact RoadmapPath.move ih (hV hq₂) hlen hseg
  | transition _ hm'V hm' ih => exact RoadmapPath.transition ih (hV hm'V) hm'

/-- Valid collision-free multi-modal path inside a roadmap vertex set `V` from `(q₁, m₁)` to
`(q₂, m₂)` carrying its exact cumulative cost `C` under `cost`. -/
inductive RoadmapPathCost (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (rConn : ℝ) (V : Finset (Q × M)) : Q → M → Q → M → ℝ → Prop
  | refl {q : Q} {m : M} :
      (q, m) ∈ V →
      RoadmapPathCost P cost rConn V q m q m 0
  | move {q₀ q₁ q₂ : Q} {m₀ m : M} {C : ℝ} :
      RoadmapPathCost P cost rConn V q₀ m₀ q₁ m C →
      (q₂, m) ∈ V →
      ‖q₂ - q₁‖ ≤ rConn →
      SegmentFree (P.free m) q₁ q₂ →
      RoadmapPathCost P cost rConn V q₀ m₀ q₂ m (C + cost.dist q₁ q₂)
  | transition {q₀ q : Q} {m₀ m m' : M} {C : ℝ} :
      RoadmapPathCost P cost rConn V q₀ m₀ q m C →
      (q, m') ∈ V →
      m' ∈ P.nextModes m q →
      RoadmapPathCost P cost rConn V q₀ m₀ q m' C

/-- Extending any `ValidPathCost` along a `RoadmapPathCost` preserves validity with additive
cost. -/
lemma RoadmapPathCost.appendValidPathCost {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {rConn : ℝ} {V : Finset (Q × M)} {q₀ q : Q} {m₀ m : M} {C₀ C : ℝ}
    (h₀ : ValidPathCost P cost q₀ m₀ C₀)
    (h : RoadmapPathCost P cost rConn V q₀ m₀ q m C) :
    ValidPathCost P cost q m (C₀ + C) := by
  induction h with
  | refl _ => simpa using h₀
  | move _ _ _ hseg ih =>
    rw [← add_assoc]
    exact ValidPathCost.move (ih h₀) hseg
  | transition _ _ hm' ih =>
    exact ValidPathCost.transition (ih h₀) hm'

/-- Every roadmap path from `(P.qStart, P.mStart)` with cost `C` is a genuine `ValidPathCost`. -/
lemma RoadmapPathCost.toValidPathCost {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {rConn : ℝ} {V : Finset (Q × M)} {q : Q} {m : M} {C : ℝ}
    (h : RoadmapPathCost P cost rConn V P.qStart P.mStart q m C) :
    ValidPathCost P cost q m C := by
  simpa using h.appendValidPathCost ValidPathCost.start

/-- Monotonicity of `RoadmapPathCost` under enlarging the vertex set `V`. -/
lemma RoadmapPathCost.mono {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {rConn : ℝ} {V₁ V₂ : Finset (Q × M)} (hV : V₁ ⊆ V₂)
    {q₁ q₂ : Q} {m₁ m₂ : M} {C : ℝ}
    (h : RoadmapPathCost P cost rConn V₁ q₁ m₁ q₂ m₂ C) :
    RoadmapPathCost P cost rConn V₂ q₁ m₁ q₂ m₂ C := by
  induction h with
  | refl hv => exact RoadmapPathCost.refl (hV hv)
  | move _ hq₂ hlen hseg ih => exact RoadmapPathCost.move ih (hV hq₂) hlen hseg
  | transition _ hm'V hm' ih => exact RoadmapPathCost.transition ih (hV hm'V) hm'

/-- Predicate stating that the roadmap `s` contains a valid path from start to a terminal mode. -/
@[expose] def roadmapSolved (P : MRMGProblem Q M) (rConn : ℝ) (s : RRTState Q M) : Prop :=
  ∃ q m, m ∈ P.terminalModes ∧ RoadmapPath P rConn s.nodes q m

/-- Soundness of `roadmapSolved`. -/
theorem roadmapSolved_sound {P : MRMGProblem Q M} {rConn : ℝ} {s : RRTState Q M}
    (hsol : roadmapSolved P rConn s) :
    ∃ q m, m ∈ P.terminalModes ∧ ValidPath P q m := by
  rcases hsol with ⟨q, m, hTerm, hPath⟩
  exact ⟨q, m, hTerm, hPath.toValidPath⟩

/-- Predicate stating that the roadmap `s` contains a valid path from start to a terminal mode of
cost at most `budget`. -/
@[expose] def roadmapSolvedWithin (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (rConn budget : ℝ) (s : RRTState Q M) : Prop :=
  ∃ q m C, m ∈ P.terminalModes ∧ C ≤ budget ∧
    RoadmapPathCost P cost rConn s.nodes P.qStart P.mStart q m C

/-- Soundness of `roadmapSolvedWithin`. -/
theorem roadmapSolvedWithin_sound {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {rConn budget : ℝ} {s : RRTState Q M}
    (hsol : roadmapSolvedWithin P cost rConn budget s) :
    ∃ q m C, m ∈ P.terminalModes ∧ C ≤ budget ∧ ValidPathCost P cost q m C := by
  rcases hsol with ⟨q, m, C, hTerm, hC, hPath⟩
  exact ⟨q, m, C, hTerm, hC, hPath.toValidPathCost⟩

end RoadmapPaths

section PRMStep

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Bookkeeping invariant maintained by `prmStep`. -/
structure ValidPRMState (P : MRMGProblem Q M) (s : RRTState Q M) : Prop where
  /-- The start vertex `(P.qStart, P.mStart)` is always in `s.nodes`. -/
  hStartMem : (P.qStart, P.mStart) ∈ s.nodes
  /-- The reached mode set is nonempty. -/
  hReachedNonempty : s.reached.Nonempty
  /-- The frontier is a subset of the reached modes. -/
  hFrontierSub : s.frontier ⊆ s.reached
  /-- The most recently added mode is in `s.reached`. -/
  hLastMem : s.lastAdded ∈ s.reached

/-- The initial state satisfies `ValidPRMState`. -/
lemma validPRMState_init (P : MRMGProblem Q M) : ValidPRMState P (initState P) where
  hStartMem := Finset.mem_singleton_self _
  hReachedNonempty := Finset.singleton_nonempty P.mStart
  hFrontierSub := Finset.Subset.refl _
  hLastMem := Finset.mem_singleton_self _

private lemma sum_ite_const_div_prm [DecidableEq M]
    {A B : Finset M} (hAB : A ⊆ B) (hA : A.Nonempty) (c : ℝ≥0∞) :
    ∑ m ∈ B, (if m ∈ A then c / (A.card : ℝ≥0∞) else 0) = c := by
  rw [← Finset.sum_filter]
  have hfilt : B.filter (fun m => m ∈ A) = A := by
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hAB h, h⟩⟩
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hpos : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [ENNReal.mul_div_cancel hpos (ENNReal.natCast_ne_top _)]

/-- `modeWeight` sums to `1` on any `ValidPRMState`. -/
lemma sum_modeWeight_prm [DecidableEq M] {P : MRMGProblem Q M} (params : RRTParams)
    {s : RRTState Q M} (hs : ValidPRMState P s) :
    ∑ m ∈ s.reached, modeWeight params s m = 1 := by
  unfold modeWeight modeWeightRaw
  dsimp only
  by_cases hF : s.frontier.Nonempty
  · simp only [hF, ↓reduceIte]
    by_cases hE : (s.reached \ s.frontier).Nonempty
    · simp only [hE, ↓reduceIte, Finset.sum_add_distrib]
      rw [sum_ite_const_div_prm hs.hFrontierSub hF, Finset.sum_ite_eq' s.reached s.lastAdded]
      simp only [hs.hLastMem, ↓reduceIte]
      rw [sum_ite_const_div_prm Finset.sdiff_subset hE]
      have h1 : 0 ≤ params.p * (1 - params.ε) :=
        mul_nonneg params.hp_pos.le (sub_nonneg.mpr params.hε_lt_one.le)
      have h2 : 0 ≤ params.p * params.ε := mul_nonneg params.hp_pos.le params.hε_nonneg
      have h3 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp_lt_one.le
      rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (by linarith) h3]
      have hsum : params.p * (1 - params.ε) + params.p * params.ε + (1 - params.p) = 1 := by ring
      rw [hsum, ENNReal.ofReal_one]
    · simp only [hE, ↓reduceIte, Finset.sum_add_distrib]
      rw [sum_ite_const_div_prm hs.hFrontierSub hF, Finset.sum_ite_eq' s.reached s.lastAdded]
      simp only [hs.hLastMem, ↓reduceIte]
      have h1 : 0 ≤ 1 - params.ε := sub_nonneg.mpr params.hε_lt_one.le
      rw [← ENNReal.ofReal_add h1 params.hε_nonneg]
      have hsum : 1 - params.ε + params.ε = 1 := by ring
      rw [hsum, ENNReal.ofReal_one]
  · simp only [hF, ↓reduceIte]
    rw [sum_ite_const_div_prm (Finset.Subset.refl s.reached) hs.hReachedNonempty]

/-- Uniform lower bound on `modeWeight` for any `ValidPRMState`. -/
lemma modeWeight_ge_prm [DecidableEq M] {P : MRMGProblem Q M} (params : RRTParams)
    {s : RRTState Q M} (hs : ValidPRMState P s) {m : M} (hm : m ∈ s.reached) :
    ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞) ≤ modeWeight params s m := by
  unfold modeWeight modeWeightRaw
  dsimp only
  by_cases hF : s.frontier.Nonempty
  · simp only [hF, ↓reduceIte]
    by_cases hE : (s.reached \ s.frontier).Nonempty
    · simp only [hE, ↓reduceIte]
      by_cases hmF : m ∈ s.frontier
      · have hcard : (s.frontier.card : ℝ≥0∞) ≤ (s.reached.card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card hs.hFrontierSub
        have hnum : ENNReal.ofReal params.modeAlpha ≤
            ENNReal.ofReal (params.p * (1 - params.ε)) :=
          ENNReal.ofReal_le_ofReal (min_le_left _ _)
        calc
          ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞)
              ≤ ENNReal.ofReal (params.p * (1 - params.ε)) / (s.frontier.card : ℝ≥0∞) :=
            ENNReal.div_le_div hnum hcard
          _ = (if m ∈ s.frontier then
                ENNReal.ofReal (params.p * (1 - params.ε)) / (s.frontier.card : ℝ≥0∞)
              else 0) := by simp only [hmF, ↓reduceIte]
          _ ≤ _ := le_trans le_self_add le_self_add
      · have hmE : m ∈ s.reached \ s.frontier := Finset.mem_sdiff.mpr ⟨hm, hmF⟩
        have hcard : ((s.reached \ s.frontier).card : ℝ≥0∞) ≤ (s.reached.card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have hnum : ENNReal.ofReal params.modeAlpha ≤ ENNReal.ofReal (1 - params.p) :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
        calc
          ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞)
              ≤ ENNReal.ofReal (1 - params.p) / ((s.reached \ s.frontier).card : ℝ≥0∞) :=
            ENNReal.div_le_div hnum hcard
          _ = (if m ∈ s.reached \ s.frontier then
                ENNReal.ofReal (1 - params.p) / ((s.reached \ s.frontier).card : ℝ≥0∞)
              else 0) := by simp only [hmE, ↓reduceIte]
          _ ≤ _ := le_add_self
    · simp only [hE, ↓reduceIte]
      have hmF : m ∈ s.frontier := by
        by_contra hnot
        exact hE ⟨m, Finset.mem_sdiff.mpr ⟨hm, hnot⟩⟩
      have hcard : (s.frontier.card : ℝ≥0∞) ≤ (s.reached.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_le_card hs.hFrontierSub
      have hnum : ENNReal.ofReal params.modeAlpha ≤ ENNReal.ofReal (1 - params.ε) :=
        ENNReal.ofReal_le_ofReal params.modeAlpha_le_one_sub_eps
      calc
        ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞)
            ≤ ENNReal.ofReal (1 - params.ε) / (s.frontier.card : ℝ≥0∞) :=
          ENNReal.div_le_div hnum hcard
        _ = (if m ∈ s.frontier then
              ENNReal.ofReal (1 - params.ε) / (s.frontier.card : ℝ≥0∞) else 0) := by
          simp only [hmF, ↓reduceIte]
        _ ≤ _ := le_self_add
  · simp only [hF, hm, ↓reduceIte]
    have hnum : ENNReal.ofReal params.modeAlpha ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal params.modeAlpha_le_one
    exact ENNReal.div_le_div_right hnum _

variable [DecidableEq Q] [DecidableEq M]

open Classical in
/-- One deterministic multi-modal roadmap (PRM) sampling step given sampled mode `m` and
configuration `qRand`: if `qRand ∈ P.free m`, inserts `(qRand, m)` and all transition copies
`(qRand, m')` for `m' ∈ P.nextModes m qRand` into `s.nodes`, and updates `reached`, `frontier`,
and `lastAdded`. -/
@[expose] noncomputable def prmStep (P : MRMGProblem Q M) (s : RRTState Q M) (m : M) (qRand : Q) :
    RRTState Q M :=
  if _hFree : qRand ∈ P.free m then
    let next := P.nextModes m qRand
    let transNodes : Finset (Q × M) := next.image (fun m' => (qRand, m'))
    let newlyAdded := next \ s.reached
    { nodes := insert (qRand, m) s.nodes ∪ transNodes
      reached := s.reached ∪ next
      frontier := (if next.Nonempty then s.frontier.erase m else s.frontier) ∪ newlyAdded
      lastAdded := if hNew : newlyAdded.Nonempty then hNew.choose else s.lastAdded }
  else s

/-- `prmStep` only adds vertices to `s.nodes`. -/
lemma nodes_subset_prmStep (P : MRMGProblem Q M) (s : RRTState Q M) (m : M) (qRand : Q) :
    s.nodes ⊆ (prmStep P s m qRand).nodes := by
  unfold prmStep
  by_cases hFree : qRand ∈ P.free m
  · simp only [hFree, ↓reduceDIte]
    exact Finset.Subset.trans (Finset.subset_insert _ _) Finset.subset_union_left
  · simp only [hFree, ↓reduceDIte, Finset.Subset.refl]

/-- `prmStep` only adds modes to `s.reached`. -/
lemma reached_subset_prmStep (P : MRMGProblem Q M) (s : RRTState Q M) (m : M) (qRand : Q) :
    s.reached ⊆ (prmStep P s m qRand).reached := by
  unfold prmStep
  by_cases hFree : qRand ∈ P.free m
  · simp only [hFree, ↓reduceDIte]
    exact Finset.subset_union_left
  · simp only [hFree, ↓reduceDIte, Finset.Subset.refl]

/-- Each `prmStep` increases `s.reached.card` by at most `P.maxBranching`. -/
lemma reached_card_prmStep (P : MRMGProblem Q M) (s : RRTState Q M) (m : M) (qRand : Q) :
    (prmStep P s m qRand).reached.card ≤ s.reached.card + P.maxBranching := by
  unfold prmStep
  by_cases hFree : qRand ∈ P.free m
  · simp only [hFree, ↓reduceDIte]
    calc
      (s.reached ∪ P.nextModes m qRand).card
          ≤ s.reached.card + (P.nextModes m qRand).card := Finset.card_union_le _ _
      _ ≤ s.reached.card + P.maxBranching := Nat.add_le_add_left (P.hBranching _ _) _
  · simp only [hFree, ↓reduceDIte]
    exact Nat.le_add_right _ _

/-- `prmStep` preserves `ValidPRMState`. -/
lemma validPRMState_prmStep {P : MRMGProblem Q M} {s : RRTState Q M} (m : M) (qRand : Q)
    (hs : ValidPRMState P s) : ValidPRMState P (prmStep P s m qRand) := by
  unfold prmStep
  by_cases hFree : qRand ∈ P.free m
  · simp only [hFree, ↓reduceDIte]
    refine
      { hStartMem := Finset.mem_union_left _ (Finset.mem_insert_of_mem hs.hStartMem)
        hReachedNonempty := hs.hReachedNonempty.mono Finset.subset_union_left
        hFrontierSub := ?_
        hLastMem := ?_ }
    · intro m' hm'
      simp only [Finset.mem_union] at hm'
      rcases hm' with hmF | hmNew
      · apply Finset.mem_union_left
        split_ifs at hmF
        · exact hs.hFrontierSub (Finset.mem_of_mem_erase hmF)
        · exact hs.hFrontierSub hmF
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hmNew).1
    · dsimp only
      split_ifs with hNew
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hNew.choose_spec).1
      · exact Finset.mem_union_left _ hs.hLastMem
  · simp only [hFree, ↓reduceDIte]
    exact hs

/-- A collision-free sample `q ∈ P.free m` is inserted into `nodes` by `prmStep`. -/
lemma prmStep_mem_nodes_of_free {P : MRMGProblem Q M} {s : RRTState Q M} {m : M} {q : Q}
    (hq : q ∈ P.free m) : (q, m) ∈ (prmStep P s m q).nodes := by
  unfold prmStep
  simp only [hq, ↓reduceDIte]
  exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)

/-- A collision-free transition sample `q ∈ P.free m` with `m' ∈ P.nextModes m q` inserts
`(q, m')` into `nodes` and `m'` into `reached`. -/
lemma prmStep_mem_transition_of_free {P : MRMGProblem Q M} {s : RRTState Q M} {m m' : M} {q : Q}
    (hq : q ∈ P.free m) (hm' : m' ∈ P.nextModes m q) :
    (q, m') ∈ (prmStep P s m q).nodes ∧ m' ∈ (prmStep P s m q).reached := by
  unfold prmStep
  simp only [hq, ↓reduceDIte]
  exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m', hm', rfl⟩),
    Finset.mem_union_right _ hm'⟩

end PRMStep

section PRMMarkovOperator

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace Q] [DecidableEq Q] [DecidableEq M]

/-- Indicator of `roadmapSolved P rConn`. -/
@[expose] noncomputable def roadmapSolvedInd (P : MRMGProblem Q M) (rConn : ℝ) :
    RRTState Q M → ℝ≥0∞ :=
  stateInd (roadmapSolved P rConn)

/-- Indicator of `roadmapSolvedWithin P cost rConn budget`. -/
@[expose] noncomputable def roadmapSolvedWithinInd (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (rConn budget : ℝ) : RRTState Q M → ℝ≥0∞ :=
  stateInd (roadmapSolvedWithin P cost rConn budget)

/-- One-step Markov expectation operator of Multi-Modal PRM. -/
@[expose] noncomputable def stepOpPRM (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    (f : RRTState Q M → ℝ≥0∞) (s : RRTState Q M) : ℝ≥0∞ :=
  ∑ m ∈ s.reached, modeWeight params s m *
    (ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (prmStep P s m q) ∂μQ +
     ENNReal.ofReal params.pTrans * ∫⁻ q, f (prmStep P s m q) ∂(ν m))

lemma stepOpPRM_mono_valid (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {f g : RRTState Q M → ℝ≥0∞} {s : RRTState Q M}
    (hs : ValidPRMState P s) (hfg : ∀ s', ValidPRMState P s' → f s' ≤ g s') :
    stepOpPRM P params μQ ν f s ≤ stepOpPRM P params μQ ν g s := by
  unfold stepOpPRM
  apply Finset.sum_le_sum
  intro m _
  gcongr
  · exact hfg _ (validPRMState_prmStep m _ hs)
  · exact hfg _ (validPRMState_prmStep m _ hs)

lemma stepOpPRM_const (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (c : ℝ≥0∞) {s : RRTState Q M} (hs : ValidPRMState P s) :
    stepOpPRM P params μQ ν (fun _ => c) s = c := by
  unfold stepOpPRM
  have h1 : ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr params.hpTrans_lt_one.le) params.hpTrans_pos.le]
    have : 1 - params.pTrans + params.pTrans = 1 := by ring
    rw [this, ENNReal.ofReal_one]
  have hinner : ∀ m : M,
      ENNReal.ofReal (1 - params.pTrans) * (∫⁻ _q, c ∂μQ) +
      ENNReal.ofReal params.pTrans * (∫⁻ _q, c ∂(ν m)) = c := by
    intro m
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← add_mul, h1, one_mul]
  simp_rw [hinner]
  rw [← Finset.sum_mul, sum_modeWeight_prm params hs, one_mul]

lemma stepOpPRM_iter_le_one (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {f : RRTState Q M → ℝ≥0∞} (hf : ∀ s, f s ≤ 1) :
    ∀ n s, ValidPRMState P s → (stepOpPRM P params μQ ν)^[n] f s ≤ 1 := by
  intro n
  induction n with
  | zero => intro s _; exact hf s
  | succ n ih =>
    intro s hs
    simp only [Function.iterate_succ_apply']
    calc
      stepOpPRM P params μQ ν ((stepOpPRM P params μQ ν)^[n] f) s
          ≤ stepOpPRM P params μQ ν (fun _ => 1) s :=
        stepOpPRM_mono_valid P params μQ ν hs (fun s' hs' => ih s' hs')
      _ = 1 := stepOpPRM_const P params μQ ν 1 hs

lemma stepOpPRM_const_mul (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : RRTState Q M → ℝ≥0∞) (s : RRTState Q M) :
    stepOpPRM P params μQ ν (fun s' => c * f s') s = c * stepOpPRM P params μQ ν f s := by
  unfold stepOpPRM
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [lintegral_const_mul' c _ hc, lintegral_const_mul' c _ hc]
  ring

lemma stepOpPRM_iter_const_mul (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : RRTState Q M → ℝ≥0∞) :
    ∀ n s, (stepOpPRM P params μQ ν)^[n] (fun s' => c * f s') s =
      c * (stepOpPRM P params μQ ν)^[n] f s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    simp only [Function.iterate_succ_apply']
    have hfun : (stepOpPRM P params μQ ν)^[n] (fun s' => c * f s') =
        fun s' => c * (stepOpPRM P params μQ ν)^[n] f s' := funext ih
    rw [hfun, stepOpPRM_const_mul P params μQ ν hc]

lemma stepOpPRM_iter_mono_nat (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {A : RRTState Q M → Prop}
    (hA : ∀ s m q, A s → A (prmStep P s m q)) :
    ∀ n₁ n₂, n₁ ≤ n₂ → ∀ s, ValidPRMState P s →
      (stepOpPRM P params μQ ν)^[n₁] (stateInd A) s ≤
      (stepOpPRM P params μQ ν)^[n₂] (stateInd A) s := by
  have h1step : ∀ s, ValidPRMState P s →
      stateInd A s ≤ stepOpPRM P params μQ ν (stateInd A) s := by
    intro s hs
    by_cases hAs : A s
    · simp only [stateInd, hAs, ↓reduceIte]
      have hge : ∀ m q, (1 : ℝ≥0∞) ≤ stateInd A (prmStep P s m q) := by
        intro m q; simp only [stateInd, hA s m q hAs, ↓reduceIte, le_refl]
      calc
        (1 : ℝ≥0∞) = stepOpPRM P params μQ ν (fun _ => 1) s :=
          (stepOpPRM_const P params μQ ν 1 hs).symm
        _ ≤ stepOpPRM P params μQ ν (stateInd A) s := by
          unfold stepOpPRM
          apply Finset.sum_le_sum
          intro m _
          gcongr
          · exact hge m _
          · exact hge m _
    · simp only [stateInd, hAs, ↓reduceIte, zero_le]
  have hsucc : ∀ n s, ValidPRMState P s →
      (stepOpPRM P params μQ ν)^[n] (stateInd A) s ≤
      (stepOpPRM P params μQ ν)^[n + 1] (stateInd A) s := by
    intro n
    induction n with
    | zero => intro s hs; exact h1step s hs
    | succ n ih =>
      intro s hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact stepOpPRM_mono_valid P params μQ ν hs (fun s' hs' => ih s' hs')
  intro n₁ n₂ hle
  induction hle with
  | refl => intro s _; exact le_refl _
  | @step m _ ih => intro s hs; exact le_trans (ih s hs) (hsucc m s hs)

private lemma stepOpPRM_milestone_step (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {s : RRTState Q M} (hs : ValidPRMState P s)
    {C : ℕ} (hC : s.reached.card ≤ C)
    {f : RRTState Q M → ℝ≥0∞} {a b : ℝ≥0∞} (hab : a ≤ b)
    (hbase : ∀ m ∈ s.reached, ∀ q : Q, a ≤ f (prmStep P s m q))
    {mStar : M} (hmStar : mStar ∈ s.reached)
    {E : Set Q} (hE : MeasurableSet E)
    (hadv : ∀ q ∈ E, b ≤ f (prmStep P s mStar q))
    {pGood : ℝ} (_hpGood : 0 ≤ pGood)
    (hprob : ENNReal.ofReal pGood ≤ ENNReal.ofReal (1 - params.pTrans) * μQ E ∨
             ENNReal.ofReal pGood ≤ ENNReal.ofReal params.pTrans * ν mStar E) :
    a + ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) * (b - a) ≤
      stepOpPRM P params μQ ν f s := by
  have h1p : ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr params.hpTrans_lt_one.le) params.hpTrans_pos.le]
    have : 1 - params.pTrans + params.pTrans = 1 := by ring
    rw [this, ENNReal.ofReal_one]
  have hint_base : ∀ (m : M) (_ : m ∈ s.reached) (μ : Measure Q) [IsProbabilityMeasure μ],
      a ≤ ∫⁻ q, f (prmStep P s m q) ∂μ := by
    intro m hm μ _
    calc
      a = ∫⁻ _q, a ∂μ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ q, f (prmStep P s m q) ∂μ := lintegral_mono (hbase m hm)
  have hint_adv : ∀ (μ : Measure Q) [IsProbabilityMeasure μ],
      a + (b - a) * μ E ≤ ∫⁻ q, f (prmStep P s mStar q) ∂μ := by
    intro μ _
    have hpt : ∀ q : Q, a + E.indicator (fun _ => b - a) q ≤ f (prmStep P s mStar q) := by
      intro q
      by_cases hq : q ∈ E
      · rw [Set.indicator_of_mem hq, add_tsub_cancel_of_le hab]; exact hadv q hq
      · rw [Set.indicator_of_notMem hq, add_zero]; exact hbase mStar hmStar q
    calc
      a + (b - a) * μ E
          = (∫⁻ _q, a ∂μ) + ∫⁻ q, E.indicator (fun _ => b - a) q ∂μ := by
        rw [lintegral_const, measure_univ, mul_one, lintegral_indicator hE, setLIntegral_const]
      _ = ∫⁻ q, (a + E.indicator (fun _ => b - a) q) ∂μ :=
        (lintegral_add_left measurable_const _).symm
      _ ≤ ∫⁻ q, f (prmStep P s mStar q) ∂μ := lintegral_mono hpt
  have hmode_base : ∀ m ∈ s.reached,
      a ≤ ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (prmStep P s m q) ∂μQ +
          ENNReal.ofReal params.pTrans * ∫⁻ q, f (prmStep P s m q) ∂(ν m) := by
    intro m hm
    calc
      a = ENNReal.ofReal (1 - params.pTrans) * a + ENNReal.ofReal params.pTrans * a := by
        rw [← add_mul, h1p, one_mul]
      _ ≤ _ := by
        gcongr
        · exact hint_base m hm μQ
        · exact hint_base m hm (ν m)
  have hmode_adv :
      a + ENNReal.ofReal pGood * (b - a) ≤
        ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (prmStep P s mStar q) ∂μQ +
        ENNReal.ofReal params.pTrans * ∫⁻ q, f (prmStep P s mStar q) ∂(ν mStar) := by
    rcases hprob with hprobQ | hprobNu
    · calc
        a + ENNReal.ofReal pGood * (b - a)
            ≤ a + (ENNReal.ofReal (1 - params.pTrans) * μQ E) * (b - a) := by gcongr
        _ = ENNReal.ofReal (1 - params.pTrans) * (a + (b - a) * μQ E) +
            ENNReal.ofReal params.pTrans * a := by
          have hA : (ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans) * a = a :=
            by rw [h1p, one_mul]
          calc
            a + (ENNReal.ofReal (1 - params.pTrans) * μQ E) * (b - a)
                = (ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans) * a +
                  ENNReal.ofReal (1 - params.pTrans) * ((b - a) * μQ E) := by rw [hA]; ring
            _ = _ := by ring
        _ ≤ _ := by
          gcongr
          · exact hint_adv μQ
          · exact hint_base mStar hmStar (ν mStar)
    · calc
        a + ENNReal.ofReal pGood * (b - a)
            ≤ a + (ENNReal.ofReal params.pTrans * ν mStar E) * (b - a) := by gcongr
        _ = ENNReal.ofReal (1 - params.pTrans) * a +
            ENNReal.ofReal params.pTrans * (a + (b - a) * ν mStar E) := by
          have hA : (ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans) * a = a :=
            by rw [h1p, one_mul]
          calc
            a + (ENNReal.ofReal params.pTrans * ν mStar E) * (b - a)
                = (ENNReal.ofReal (1 - params.pTrans) + ENNReal.ofReal params.pTrans) * a +
                  ENNReal.ofReal params.pTrans * ((b - a) * ν mStar E) := by rw [hA]; ring
            _ = _ := by ring
        _ ≤ _ := by
          gcongr
          · exact hint_base mStar hmStar μQ
          · exact hint_adv (ν mStar)
  have hw : ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) ≤
      modeWeight params s mStar * ENNReal.ofReal pGood := by
    have hcard_le : (s.reached.card : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by exact_mod_cast hC
    have hCpos : (0 : ℝ) < (C : ℝ) := by
      have : 0 < C := lt_of_lt_of_le hs.hReachedNonempty.card_pos hC
      exact Nat.cast_pos.mpr this
    have hmul_div :
        ENNReal.ofReal (params.modeAlpha * pGood / (C : ℝ)) =
        (ENNReal.ofReal params.modeAlpha / (C : ℝ≥0∞)) * ENNReal.ofReal pGood := by
      rw [ENNReal.ofReal_div_of_pos hCpos, ENNReal.ofReal_mul params.modeAlpha_pos.le,
        ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    calc
      ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ)))
          ≤ ENNReal.ofReal (params.modeAlpha * pGood / (C : ℝ)) :=
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = (ENNReal.ofReal params.modeAlpha / (C : ℝ≥0∞)) * ENNReal.ofReal pGood := hmul_div
      _ ≤ (ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞)) * ENNReal.ofReal pGood := by
        gcongr
      _ ≤ modeWeight params s mStar * ENNReal.ofReal pGood := by
        gcongr
        exact modeWeight_ge_prm params hs hmStar
  unfold stepOpPRM
  rw [← Finset.add_sum_erase _ _ hmStar]
  have hrest :
      (∑ m ∈ s.reached.erase mStar, modeWeight params s m) * a ≤
        ∑ m ∈ s.reached.erase mStar, modeWeight params s m *
          (ENNReal.ofReal (1 - params.pTrans) * ∫⁻ q, f (prmStep P s m q) ∂μQ +
           ENNReal.ofReal params.pTrans * ∫⁻ q, f (prmStep P s m q) ∂(ν m)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m hm
    have := hmode_base m (Finset.mem_of_mem_erase hm)
    gcongr
  have hsum_w :
      modeWeight params s mStar + ∑ m ∈ s.reached.erase mStar, modeWeight params s m = 1 := by
    rw [Finset.add_sum_erase _ _ hmStar]
    exact sum_modeWeight_prm params hs
  calc
    a + ENNReal.ofReal (min 1 (params.modeAlpha * pGood / (C : ℝ))) * (b - a)
        ≤ a + (modeWeight params s mStar * ENNReal.ofReal pGood) * (b - a) := by gcongr
    _ = (modeWeight params s mStar + ∑ m ∈ s.reached.erase mStar, modeWeight params s m) * a +
        modeWeight params s mStar * (ENNReal.ofReal pGood * (b - a)) := by
      rw [hsum_w, one_mul, mul_assoc]
    _ = modeWeight params s mStar * (a + ENNReal.ofReal pGood * (b - a)) +
        (∑ m ∈ s.reached.erase mStar, modeWeight params s m) * a := by ring
    _ ≤ _ := by gcongr

/-- Abstract milestone chain for Multi-Modal PRM targeting a monotone goal predicate `target`. -/
structure PRMMilestoneChain (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q) (target : Set (RRTState Q M)) where
  /-- Number of milestone transitions. -/
  L : ℕ
  /-- Milestone sets of roadmap states indexed by `Fin (L + 1)`. -/
  reach : Fin (L + 1) → Set (RRTState Q M)
  /-- Uniform per-step advancement probability lower bound (given the right mode is sampled). -/
  pGood : ℝ
  /-- Positivity of `pGood`. -/
  hpGood : 0 < pGood
  /-- The initial roadmap state satisfies milestone `0`. -/
  hInit : initState P ∈ reach 0
  /-- Each milestone set is preserved by `prmStep`. -/
  hMono : ∀ (j : Fin (L + 1)) (s : RRTState Q M) (m : M) (q : Q),
    ValidPRMState P s → s ∈ reach j → prmStep P s m q ∈ reach j
  /-- The target set is preserved by `prmStep`. -/
  hTargetMono : ∀ (s : RRTState Q M) (m : M) (q : Q), s ∈ target → prmStep P s m q ∈ target
  /-- Reaching the final milestone implies membership in `target`. -/
  hEnd : ∀ s : RRTState Q M, ValidPRMState P s → s ∈ reach (Fin.last L) → s ∈ target
  /-- Every state in milestone `j` can advance to `j + 1` with probability at least `pGood`. -/
  hStep : ∀ (j : Fin L) (s : RRTState Q M), ValidPRMState P s → s ∈ reach j.castSucc →
    ∃ m ∈ s.reached, ∃ E : Set Q, MeasurableSet E ∧
      (∀ q ∈ E, prmStep P s m q ∈ reach j.succ) ∧
      (ENNReal.ofReal pGood ≤ ENNReal.ofReal (1 - params.pTrans) * μQ E ∨
       ENNReal.ofReal pGood ≤ ENNReal.ofReal params.pTrans * ν m E)

private lemma single_prm_block_bound (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {target : Set (RRTState Q M)} (mc : PRMMilestoneChain P params μQ ν target) (j : Fin mc.L) :
    ∀ (k C : ℕ) (s : RRTState Q M),
      ValidPRMState P s →
      s ∈ mc.reach j.castSucc →
      s.reached.card ≤ C →
      ENNReal.ofReal (1 - ∏ i ∈ Finset.range k,
          (1 - min 1 (params.modeAlpha * mc.pGood / ((C + P.maxBranching * i : ℕ) : ℝ)))) ≤
        (stepOpPRM P params μQ ν)^[k]
          (stateInd (fun s' => s' ∈ mc.reach j.succ ∧
            s'.reached.card ≤ C + P.maxBranching * k)) s := by
  intro k
  induction k with
  | zero => intro C s _ _ _; simp
  | succ k ih =>
    intro C s hs hj hC
    simp only [Function.iterate_succ_apply']
    let q : ℕ → ℝ := fun i =>
      min 1 (params.modeAlpha * mc.pGood / ((C + P.maxBranching * i : ℕ) : ℝ))
    have hq0 : ∀ i, 0 ≤ q i := by
      intro i; apply le_min zero_le_one
      exact div_nonneg (mul_nonneg params.modeAlpha_pos.le mc.hpGood.le) (Nat.cast_nonneg _)
    have hq1 : ∀ i, q i ≤ 1 := fun i => min_le_left _ _
    let tailProd : ℝ := ∏ i ∈ Finset.range k, (1 - q (i + 1))
    have htail_nonneg : 0 ≤ tailProd :=
      Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hq1 (i + 1)))
    have htail_le_one : tailProd ≤ 1 := by
      dsimp only [tailProd]; clear ih htail_nonneg
      induction k with
      | zero => simp
      | succ t iht =>
        rw [Finset.prod_range_succ]
        have hpos : 0 ≤ ∏ i ∈ Finset.range t, (1 - q (i + 1)) :=
          Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hq1 (i + 1)))
        nlinarith [hq0 (t + 1), hq1 (t + 1)]
    let blkTarget : RRTState Q M → Prop :=
      fun s' => s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ C + P.maxBranching * (k + 1)
    let f : RRTState Q M → ℝ≥0∞ := (stepOpPRM P params μQ ν)^[k] (stateInd blkTarget)
    have hC_shift : ∀ i, C + P.maxBranching + P.maxBranching * i =
        C + P.maxBranching * (i + 1) := by intro i; ring
    have htarget_eq : (fun s' : RRTState Q M =>
        s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ (C + P.maxBranching) + P.maxBranching * k) =
        blkTarget := by ext s'; simp [blkTarget, hC_shift k]
    have hbase : ∀ m ∈ s.reached, ∀ qRand : Q,
        ENNReal.ofReal (1 - tailProd) ≤ f (prmStep P s m qRand) := by
      intro m _ qRand
      have hs₁ := validPRMState_prmStep m qRand hs
      have hj₁ := mc.hMono j.castSucc s m qRand hs hj
      have hC₁ : (prmStep P s m qRand).reached.card ≤ C + P.maxBranching :=
        le_trans (reached_card_prmStep P s m qRand) (Nat.add_le_add_right hC _)
      have hih := ih (C + P.maxBranching) (prmStep P s m qRand) hs₁ hj₁ hC₁
      rw [htarget_eq] at hih
      have hprod_eq :
          (∏ i ∈ Finset.range k,
            (1 - min 1 (params.modeAlpha * mc.pGood /
              (((C + P.maxBranching) + P.maxBranching * i : ℕ) : ℝ)))) = tailProd := by
        apply Finset.prod_congr rfl; intro i _; simp only [q, hC_shift i]
      rw [hprod_eq] at hih; exact hih
    have hstay_one : ∀ (s₁ : RRTState Q M), ValidPRMState P s₁ →
        s₁ ∈ mc.reach j.succ → s₁.reached.card ≤ C + P.maxBranching → (1 : ℝ≥0∞) ≤ f s₁ := by
      have hconst : ∀ (t D : ℕ) (u : RRTState Q M), ValidPRMState P u →
          u ∈ mc.reach j.succ → u.reached.card ≤ D →
          (1 : ℝ≥0∞) ≤ (stepOpPRM P params μQ ν)^[t]
            (stateInd (fun s' => s' ∈ mc.reach j.succ ∧
              s'.reached.card ≤ D + P.maxBranching * t)) u := by
        intro t
        induction t with
        | zero =>
          intro D u _ hu hD
          simp only [Function.iterate_zero_apply, stateInd, mul_zero, add_zero, hu, hD, and_self,
            ↓reduceIte, le_refl]
        | succ t iht =>
          intro D u hu hju hD
          simp only [Function.iterate_succ_apply']
          have hEq : (fun s' : RRTState Q M =>
              s' ∈ mc.reach j.succ ∧
              s'.reached.card ≤ (D + P.maxBranching) + P.maxBranching * t) =
              (fun s' : RRTState Q M =>
              s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ D + P.maxBranching * (t + 1)) := by
            have hadd : D + P.maxBranching + P.maxBranching * t =
                D + P.maxBranching * (t + 1) := by ring
            ext s'; simp [hadd]
          have hstep_all : ∀ (m : M) (qRand : Q),
              (1 : ℝ≥0∞) ≤ (stepOpPRM P params μQ ν)^[t]
                (stateInd (fun s' => s' ∈ mc.reach j.succ ∧
                  s'.reached.card ≤ D + P.maxBranching * (t + 1)))
                (prmStep P u m qRand) := by
            intro m qRand
            have hstep := iht (D + P.maxBranching) (prmStep P u m qRand)
              (validPRMState_prmStep m qRand hu)
              (mc.hMono j.succ u m qRand hu hju)
              (le_trans (reached_card_prmStep P u m qRand) (Nat.add_le_add_right hD _))
            rw [hEq] at hstep; exact hstep
          calc
            (1 : ℝ≥0∞) = stepOpPRM P params μQ ν (fun _ => 1) u :=
              (stepOpPRM_const P params μQ ν 1 hu).symm
            _ ≤ _ := by
              unfold stepOpPRM
              apply Finset.sum_le_sum
              intro m _; gcongr
              · exact hstep_all m _
              · exact hstep_all m _
      intro s₁ hs₁ hj₁ hC₁
      have h := hconst k (C + P.maxBranching) s₁ hs₁ hj₁ hC₁
      rw [htarget_eq] at h; exact h
    rcases mc.hStep j s hs hj with ⟨mStar, hmStar, E, hE, hEadv, hprob⟩
    have hadv : ∀ qRand ∈ E, (1 : ℝ≥0∞) ≤ f (prmStep P s mStar qRand) := by
      intro qRand hqE
      exact hstay_one (prmStep P s mStar qRand) (validPRMState_prmStep mStar qRand hs)
        (hEadv qRand hqE)
        (le_trans (reached_card_prmStep P s mStar qRand) (Nat.add_le_add_right hC _))
    have hab : ENNReal.ofReal (1 - tailProd) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hstep := stepOpPRM_milestone_step P params μQ ν hs hC hab hbase hmStar hE hadv
      mc.hpGood.le hprob
    have hprod_split : ∏ i ∈ Finset.range (k + 1), (1 - q i) = (1 - q 0) * tailProd := by
      rw [Finset.prod_range_succ']; ring
    have hlhs :
        ENNReal.ofReal (1 - ∏ i ∈ Finset.range (k + 1), (1 - q i)) =
        ENNReal.ofReal (1 - tailProd) +
          ENNReal.ofReal (min 1 (params.modeAlpha * mc.pGood / (C : ℝ))) *
            (1 - ENNReal.ofReal (1 - tailProd)) := by
      have hq0_eq : q 0 = min 1 (params.modeAlpha * mc.pGood / (C : ℝ)) := by simp [q]
      rw [hprod_split, hq0_eq]
      have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - tailProd) = ENNReal.ofReal tailProd := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr htail_le_one)]
        congr 1; ring
      rw [hsub]
      have hq0_nonneg : 0 ≤ min 1 (params.modeAlpha * mc.pGood / (C : ℝ)) := by
        rw [← hq0_eq]; exact hq0 0
      rw [← ENNReal.ofReal_mul hq0_nonneg,
        ← ENNReal.ofReal_add (sub_nonneg.mpr htail_le_one)
          (mul_nonneg hq0_nonneg htail_nonneg)]
      congr 1; ring
    rw [← hlhs] at hstep; exact hstep

/-- Main abstract convergence theorem for any `PRMMilestoneChain`. -/
theorem tendsto_one_of_prmMilestoneChain (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    {target : Set (RRTState Q M)} (mc : PRMMilestoneChain P params μQ ν target) :
    Tendsto (fun n => (stepOpPRM P params μQ ν)^[n]
        (stateInd (fun s => s ∈ target)) (initState P))
      atTop (nhds 1) := by
  have hback : ∀ (rem : ℕ) (_hrem : rem ≤ mc.L) (C : ℕ) (_hC1 : 1 ≤ C)
      {ε : ℝ} (_hε : 0 < ε),
      ∃ N : ℕ, ∀ s : RRTState Q M, ValidPRMState P s →
        s ∈ mc.reach ⟨mc.L - rem, by omega⟩ → s.reached.card ≤ C →
        ENNReal.ofReal (1 - ε) ≤
          (stepOpPRM P params μQ ν)^[N] (stateInd (fun u => u ∈ target)) s := by
    intro rem
    induction rem with
    | zero =>
      intro _ C _ ε hε
      refine ⟨0, fun s hs hreach _ => ?_⟩
      simp only [Function.iterate_zero_apply, Nat.sub_zero] at hreach ⊢
      have hsol := mc.hEnd s hs hreach
      simp only [stateInd, hsol, ↓reduceIte]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    | succ rem ih =>
      intro hrem C hC1 ε hε
      let j : Fin mc.L := ⟨mc.L - (rem + 1), by omega⟩
      have hj_cast : j.castSucc = ⟨mc.L - (rem + 1), by omega⟩ := rfl
      have hj_succ : j.succ = ⟨mc.L - rem, by omega⟩ := by ext; simp [j]; omega
      have hc_pos : 0 < params.modeAlpha * mc.pGood := mul_pos params.modeAlpha_pos mc.hpGood
      obtain ⟨k, hk⟩ := exists_block_prod_le hc_pos (half_pos hε) C P.maxBranching hC1
      obtain ⟨N₂, hN₂⟩ := ih (by omega) (C + P.maxBranching * k) (by omega) (half_pos hε)
      refine ⟨k + N₂, fun s hs hreach hC => ?_⟩
      rw [Function.iterate_add_apply]
      have hpoint : ∀ s' : RRTState Q M, ValidPRMState P s' →
          ENNReal.ofReal (1 - ε / 2) *
            stateInd (fun u => u ∈ mc.reach j.succ ∧
              u.reached.card ≤ C + P.maxBranching * k) s' ≤
          (stepOpPRM P params μQ ν)^[N₂] (stateInd (fun u => u ∈ target)) s' := by
        intro s' hs'
        by_cases hgood : s' ∈ mc.reach j.succ ∧ s'.reached.card ≤ C + P.maxBranching * k
        · simp only [stateInd, hgood.1, hgood.2, and_self, ↓reduceIte, mul_one]
          rw [hj_succ] at hgood
          exact hN₂ s' hs' hgood.1 hgood.2
        · simp only [stateInd, hgood, ↓reduceIte, mul_zero, zero_le]
      have hprop : ∀ (t : ℕ) (u : RRTState Q M), ValidPRMState P u →
          (stepOpPRM P params μQ ν)^[t]
            (fun s' => ENNReal.ofReal (1 - ε / 2) *
              stateInd (fun v => v ∈ mc.reach j.succ ∧
                v.reached.card ≤ C + P.maxBranching * k) s') u ≤
          (stepOpPRM P params μQ ν)^[t]
            ((stepOpPRM P params μQ ν)^[N₂] (stateInd (fun v => v ∈ target))) u := by
        intro t
        induction t with
        | zero => intro u hu; exact hpoint u hu
        | succ t iht =>
          intro u hu
          simp only [Function.iterate_succ_apply']
          exact stepOpPRM_mono_valid P params μQ ν hu (fun v hv => iht v hv)
      have h1 := hprop k s hs
      rw [stepOpPRM_iter_const_mul P params μQ ν ENNReal.ofReal_ne_top] at h1
      have hblock := single_prm_block_bound P params μQ ν mc j k C s hs (by rwa [hj_cast]) hC
      have hblock' : ENNReal.ofReal (1 - ε / 2) ≤
          (stepOpPRM P params μQ ν)^[k]
            (stateInd (fun v => v ∈ mc.reach j.succ ∧
              v.reached.card ≤ C + P.maxBranching * k)) s :=
        le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hblock
      have hcomb : ENNReal.ofReal (1 - ε) ≤
          ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) := by
        by_cases hle : ε / 2 ≤ 1
        · rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hle)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
        · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact bot_le
      have hmul_block :
          ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) ≤
            ENNReal.ofReal (1 - ε / 2) *
              (stepOpPRM P params μQ ν)^[k]
                (stateInd (fun v => v ∈ mc.reach j.succ ∧
                  v.reached.card ≤ C + P.maxBranching * k)) s := by gcongr
      exact le_trans hcomb (le_trans hmul_block h1)
  have hle1 : ∀ n, (stepOpPRM P params μQ ν)^[n]
      (stateInd (fun u => u ∈ target)) (initState P) ≤ 1 := by
    intro n
    apply stepOpPRM_iter_le_one P params μQ ν _ n (initState P) (validPRMState_init P)
    intro s; unfold stateInd; split_ifs <;> simp
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
    have ha_real_lt : a.toReal < 1 := by
      have := ENNReal.toReal_strict_mono ENNReal.one_ne_top ha; simpa using this
    let ε : ℝ := (1 - a.toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := hback mc.L (le_refl _) 1 (le_refl _) hε
    have hinit_reach : initState P ∈ mc.reach ⟨mc.L - mc.L, by omega⟩ := by
      have h0 : (⟨mc.L - mc.L, by omega⟩ : Fin (mc.L + 1)) = 0 := by ext; simp
      rw [h0]; exact mc.hInit
    have hinit_card : (initState P).reached.card ≤ 1 := by simp [initState]
    have hN_bound := hN (initState P) (validPRMState_init P) hinit_reach hinit_card
    have ha_lt : a < ENNReal.ofReal (1 - ε) := by
      have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [ε]; linarith)).mpr (by dsimp [ε]; linarith)
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hmono := stepOpPRM_iter_mono_nat P params μQ ν mc.hTargetMono
      N n hn (initState P) (validPRMState_init P)
    exact lt_of_lt_of_le ha_lt (le_trans hN_bound hmono)
  · intro b hb
    rw [eventually_atTop]
    exact ⟨0, fun n _ => lt_of_le_of_lt (hle1 n) hb⟩

end PRMMarkovOperator

end

end Papers.arxiv_2503_03509
