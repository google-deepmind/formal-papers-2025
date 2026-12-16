/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Card

/-!
# Multi-Modal Multi-Robot Multi-Goal (MRMG) Path Planning Problem

This module formalizes the problem setting from Section 2 of
*Sampling-Based Multi-Modal Multi-Robot Multi-Goal Path Planning*
(Hartmann, Heinle, Huang, Coros; `arXiv:2503.03509v3`).

We work over an arbitrary real normed vector space `Q` (which instantiates directly to the paper's
composite robot configuration space `∀ r : Fin N, Qr r` equipped with the maximum of per-robot
distances, Eq. (1) and Section 3) and an arbitrary mode type `M` (supporting both finite discrete
mode sets and continuous mode parameterizations `S × Q_o`).
-/

namespace Papers.arxiv_2503_03509

public section

/-- A straight-line segment between `q₁` and `q₂` lies inside `free`. -/
@[expose] def SegmentFree {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (free : Set Q) (q₁ q₂ : Q) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • q₁ + t • q₂ ∈ free

/-- A multi-modal, multi-robot, multi-goal path planning problem
(Section 2 of `arXiv:2503.03509v3`).

- `free m` is the collision-free configuration space `Q_free(m)` in mode `m`.
- `qStart`, `mStart` are the initial composite configuration and start mode.
- `terminalModes` is the set of terminal modes (all tasks completed).
- `nextModes m q` is the finite set of successor modes reachable by a zero-cost transition at
  configuration `q` in mode `m` (induced by the oracle `O(m)` and task goal constraints). It is
  empty if `q` does not satisfy any task's goal constraints in mode `m`.
- `maxBranching` bounds the number of successor modes spawned by a single transition `(m, q)`.
-/
structure MRMGProblem (Q M : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  /-- Collision-free robot configuration space `Q_free(m)` in each mode `m`. -/
  free : M → Set Q
  /-- Initial composite robot configuration `q_start`. -/
  qStart : Q
  /-- Initial operational mode `m_start`. -/
  mStart : M
  /-- The initial configuration is collision-free in the initial mode. -/
  hStartFree : qStart ∈ free mStart
  /-- Set of terminal modes in which all tasks are completed. -/
  terminalModes : Set M
  /-- Finite set of successor modes reachable via a transition at `(m, q)`. -/
  nextModes : M → Q → Finset M
  /-- Uniform upper bound on the branching factor of a single transition `(m, q)`. -/
  maxBranching : ℕ
  /-- Every single transition spawns at most `maxBranching` successor modes. -/
  hBranching : ∀ m q, (nextModes m q).card ≤ maxBranching

/-- Inductive characterization of a valid collision-free multi-modal path from
`(P.qStart, P.mStart)` to `(q, m)` using piecewise-linear in-mode motions and
zero-cost mode transitions at configurations satisfying the task goal constraints. -/
inductive ValidPath {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (P : MRMGProblem Q M) : Q → M → Prop
  | start : ValidPath P P.qStart P.mStart
  | move {q₁ q₂ : Q} {m : M} :
      ValidPath P q₁ m →
      SegmentFree (P.free m) q₁ q₂ →
      ValidPath P q₂ m
  | transition {q : Q} {m m' : M} :
      ValidPath P q m →
      m' ∈ P.nextModes m q →
      ValidPath P q m'

/-- A constant segment at a collision-free point is collision-free. -/
lemma segmentFree_refl {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {free : Set Q} {q : Q} (hq : q ∈ free) : SegmentFree free q q := by
  intro t _ _
  have h : (1 - t) • q + t • q = q := by
    rw [← add_smul]
    simp
  rw [h]
  exact hq

end

end Papers.arxiv_2503_03509
