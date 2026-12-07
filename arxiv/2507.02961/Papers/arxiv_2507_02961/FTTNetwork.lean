module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuesong Zhou, Taehooie Kim, Mostafa Ameli,
   Henan Zhu, Yudai Honma, Ram M. Pendyala, "Flow-Through Tensors: A Unified Computational Graph
   Architecture for Multi-Layer Transportation Network Optimization", arXiv:2507.02961v2,
   https://arxiv.org/abs/2507.02961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Walk
public import TauCeti.Combinatorics.Network.Excess
public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flow-Through-Tensor Transportation Network Formulation

This module formalizes the static Flow-Through-Tensor (FTT) transportation network formulation
from Sections 2.1–2.5 and Appendix A of Xuesong Zhou, Taehooie Kim, Mostafa Ameli, Henan Zhu,
Yudai Honma, and Ram M. Pendyala, *"Flow-Through Tensors: A Unified Computational Graph
Architecture for Multi-Layer Transportation Network Optimization"* (`arXiv:2507.02961`), under
standard Lean axioms.

## Main declarations

* `TrafficNetwork`, `TrafficNetwork.allArrows`, `TrafficNetwork.canonical`: directed networks on
  an explicit arrow family `Q : V → V → Type*` with OD pairs `ι`, simple directed paths indexed by
  `P`, and monitored links indexed by `L` embedded injectively into the arrows of `Q`.
* `TrafficNetwork.pathLinkMatrix`, `IsODPathProb`, `odPathIncidence`, `uniformODPathProb`,
  `uniformODPathProb_mem_Ioo_of_two_paths`: the path-to-link incidence matrix `A_{P,L}`, the
  OD-to-path choice probability predicate `B_{OD,P}`, the OD-to-path incidence matrix `B^I_{OD,P}`,
  and strict interiority `(0, 1)` of uniform probabilities under multiple paths.
* `fttPathFlow`, `fttLinkFlow`, `bprTravelTime`, `bprLinkTimes`, `fttPathTime`, `fttODTime`,
  `fttForwardBackward`: the five forward-backward FTT operators and the BPR link performance
  function, with positivity, monotonicity, OD flow conservation, bilinear cost conservation, and
  the weighted-average OD travel-time identity.
* `inducedSimplePathFlow`, `commodityArcFlow`, `fttLinkFlow_eq_totalArcFlow_linkToArrow`,
  `fttLinkFlow_allArrows_eq_totalArcFlow`, `fttLinkFlow_canonical_eq_totalArcFlow`,
  `fttPathTime_allArrows_eq_walkCost`, `nodeFlowConservation_pathFlowToArc`,
  `nodeFlowConservation_commodityArcFlow`, `exists_pathFlow_of_linkBasedConservation`: exact
  bridges to `TauCeti.pathFlowToArc`, `TauCeti.totalArcFlow`, `TauCeti.walkCost`, and node-level
  flow conservation via `TauCeti.excessAt_pathFlowToArc`.
* `exampleNetwork`, `exampleA`, `exampleB`, `exampleNetwork_pathLinkMatrix_eq`,
  `exampleB_isODPathProb`, `example_fttPathFlow`, `example_fttLinkFlow`, `example_fttPathTime`,
  `example_fttODTime`, `example_scalarProduct_ne_demand`,
  `sum_pathsForOD_exampleB_mul_exampleFP_ne_demand`: the 6-vertex worked example with 4 OD pairs,
  5 simple paths, and 3 monitored links.

## Source correspondence

* Section 2.1 and Appendix A (sets `O`, `D`, `OD`, `P`, `P_{(o,d)}`, `L`, and the six core
  variables `f_{od}`, `t_{od}`, `f_p`, `t_p`, `f_\ell`, `t_\ell`): `TrafficNetwork`,
  `TrafficNetwork.pathsForOD`, and the vector spaces `ι → ℝ`, `P → ℝ`, `L → ℝ`.
* Section 2.2 (two mapping matrices `A_{P,L}` and `B_{OD,P}`): `TrafficNetwork.pathLinkMatrix`,
  `IsODPathProb`, `IsODPathProb.eq_one_of_unique`, `uniformODPathProb`, and
  `uniformODPathProb_mem_Ioo_of_two_paths`.
* Section 2.3 (path-based formulation, BPR function, OD travel time): `bprTravelTime`,
  `sum_fttPathFlow_eq_of_isODPathProb`, and `odTravelTime_weighted_avg_eq_fttODTime`.
* Section 2.4 (link-based node flow conservation and aggregate link flows):
  `nodeFlowConservation_pathFlowToArc`, `nodeFlowConservation_commodityArcFlow`,
  `totalArcFlow_commodityArcFlow_eq_fttLinkFlow`, and `exists_pathFlow_of_linkBasedConservation`.
* Section 2.5 (FTT forward-backward equations and illustrative 6-node example, Tables 2–4):
  `fttPathFlow`, `fttLinkFlow`, `fttPathTime`, `fttODTime`, `fttForwardBackward`,
  `exampleNetwork`, `exampleNetwork_pathLinkMatrix_eq`, `exampleB_isODPathProb`,
  `example_fttPathFlow`, `example_fttLinkFlow`, `example_fttPathTime`, `example_fttODTime`,
  `example_scalarProduct_ne_demand`, and `sum_pathsForOD_exampleB_mul_exampleFP_ne_demand`.
-/

@[expose] public section

namespace Papers.arxiv_2507_02961

open Finset Matrix

/-! ### Section 2.1 and Appendix A: Directed Transportation Network Carrier -/

section TrafficNetwork

/-- A directed transportation network over an explicit arrow family `Q : V → V → Type*`,
with origin-destination (OD) pairs `ι`, simple directed paths indexed by `P`, and monitored links
indexed by `L` embedded injectively into the arrows of `Q`. -/
structure TrafficNetwork (V : Type*) (Q : V → V → Type*) (ι P L : Type*) where
  /-- Origin vertex of each OD pair. -/
  s : ι → V
  /-- Destination vertex of each OD pair. -/
  t : ι → V
  /-- OD pair served by each path index. -/
  odOf : P → ι
  /-- Directed walk in `Q` realizing each path from its origin to its destination. -/
  walkOf : ∀ p : P, TauCeti.ArrowWalk Q (s (odOf p)) (t (odOf p))
  /-- Every indexed path visits no vertex twice. -/
  isPath : ∀ p : P, (walkOf p).IsPath
  /-- Injection sending each monitored link index to a directed arrow of `Q`. -/
  linkToArrow : L → Σ u v, Q u v
  /-- Distinct monitored link indices correspond to distinct arrows of `Q`. -/
  linkToArrow_injective : Function.Injective linkToArrow

namespace TrafficNetwork

variable {V : Type*} {Q : V → V → Type*} {ι P L : Type*}

/-- The simple directed path in `TauCeti.SimplePath` associated with path index `p`. -/
def simplePath (N : TrafficNetwork V Q ι P L) (p : P) :
    TauCeti.SimplePath Q (N.s (N.odOf p)) (N.t (N.odOf p)) :=
  ⟨N.walkOf p, N.isPath p⟩

theorem simplePath_def (N : TrafficNetwork V Q ι P L) (p : P) :
    N.simplePath p = ⟨N.walkOf p, N.isPath p⟩ := rfl

@[simp, grind =]
theorem simplePath_val (N : TrafficNetwork V Q ι P L) (p : P) :
    (N.simplePath p).1 = N.walkOf p := rfl

/-- The finite set `P_{(o,d)}` of all path indices serving OD pair `k`. -/
def pathsForOD (N : TrafficNetwork V Q ι P L) [Fintype P] [DecidableEq ι] (k : ι) : Finset P :=
  Finset.univ.filter (fun p ↦ N.odOf p = k)

theorem pathsForOD_def (N : TrafficNetwork V Q ι P L) [Fintype P] [DecidableEq ι] (k : ι) :
    N.pathsForOD k = Finset.univ.filter (fun p ↦ N.odOf p = k) := rfl

@[simp, grind =]
theorem mem_pathsForOD (N : TrafficNetwork V Q ι P L) [Fintype P] [DecidableEq ι] {k : ι}
    {p : P} : p ∈ N.pathsForOD k ↔ N.odOf p = k := by
  simp [pathsForOD_def]

/-- Dependent pair `(odOf p, simplePath p)` identifying each indexed path with an element of
`Σ k : ι, TauCeti.SimplePath Q (N.s k) (N.t k)`. -/
def sigmaSimplePath (N : TrafficNetwork V Q ι P L) (p : P) :
    Σ k : ι, TauCeti.SimplePath Q (N.s k) (N.t k) :=
  ⟨N.odOf p, N.simplePath p⟩

theorem sigmaSimplePath_def (N : TrafficNetwork V Q ι P L) (p : P) :
    N.sigmaSimplePath p = ⟨N.odOf p, N.simplePath p⟩ := rfl

@[simp, grind =]
theorem sigmaSimplePath_fst (N : TrafficNetwork V Q ι P L) (p : P) :
    (N.sigmaSimplePath p).1 = N.odOf p := rfl

@[simp, grind =]
theorem sigmaSimplePath_snd (N : TrafficNetwork V Q ι P L) (p : P) :
    (N.sigmaSimplePath p).2 = N.simplePath p := rfl

/-- Specialization of `TrafficNetwork` in which every directed arrow of `Q` is monitored
(`L = Σ u v, Q u v` and `linkToArrow = id`). -/
def allArrows (s t : ι → V) (odOf : P → ι)
    (walkOf : ∀ p : P, TauCeti.ArrowWalk Q (s (odOf p)) (t (odOf p)))
    (isPath : ∀ p : P, (walkOf p).IsPath) :
    TrafficNetwork V Q ι P (Σ u v, Q u v) where
  s := s
  t := t
  odOf := odOf
  walkOf := walkOf
  isPath := isPath
  linkToArrow := id
  linkToArrow_injective := Function.injective_id

@[simp, grind =]
theorem allArrows_s (s t : ι → V) (odOf : P → ι)
    (walkOf : ∀ p : P, TauCeti.ArrowWalk Q (s (odOf p)) (t (odOf p)))
    (isPath : ∀ p : P, (walkOf p).IsPath) :
    (allArrows s t odOf walkOf isPath).s = s := rfl

@[simp, grind =]
theorem allArrows_t (s t : ι → V) (odOf : P → ι)
    (walkOf : ∀ p : P, TauCeti.ArrowWalk Q (s (odOf p)) (t (odOf p)))
    (isPath : ∀ p : P, (walkOf p).IsPath) :
    (allArrows s t odOf walkOf isPath).t = t := rfl

@[simp, grind =]
theorem allArrows_odOf (s t : ι → V) (odOf : P → ι)
    (walkOf : ∀ p : P, TauCeti.ArrowWalk Q (s (odOf p)) (t (odOf p)))
    (isPath : ∀ p : P, (walkOf p).IsPath) :
    (allArrows s t odOf walkOf isPath).odOf = odOf := rfl

@[simp, grind =]
theorem allArrows_walkOf (s t : ι → V) (odOf : P → ι)
    (walkOf : ∀ p : P, TauCeti.ArrowWalk Q (s (odOf p)) (t (odOf p)))
    (isPath : ∀ p : P, (walkOf p).IsPath) (p : P) :
    (allArrows s t odOf walkOf isPath).walkOf p = walkOf p := rfl

@[simp, grind =]
theorem allArrows_linkToArrow (s t : ι → V) (odOf : P → ι)
    (walkOf : ∀ p : P, TauCeti.ArrowWalk Q (s (odOf p)) (t (odOf p)))
    (isPath : ∀ p : P, (walkOf p).IsPath) :
    (allArrows s t odOf walkOf isPath).linkToArrow = id := rfl

/-- Canonical full-path, full-arrow network where `P = Σ k : ι, TauCeti.SimplePath Q (s k) (t k)`
and `L = Σ u v, Q u v`. -/
def canonical (s t : ι → V) :
    TrafficNetwork V Q ι (Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) (Σ u v, Q u v) :=
  allArrows s t Sigma.fst (fun p ↦ p.2.1) (fun p ↦ p.2.2)

@[simp, grind =]
theorem canonical_s (s t : ι → V) : (canonical (Q := Q) s t).s = s := rfl

@[simp, grind =]
theorem canonical_t (s t : ι → V) : (canonical (Q := Q) s t).t = t := rfl

@[simp, grind =]
theorem canonical_odOf (s t : ι → V) : (canonical (Q := Q) s t).odOf = Sigma.fst := rfl

@[simp, grind =]
theorem canonical_walkOf (s t : ι → V) (p : Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) :
    (canonical (Q := Q) s t).walkOf p = p.2.1 := rfl

@[simp, grind =]
theorem canonical_linkToArrow (s t : ι → V) :
    (canonical (Q := Q) s t).linkToArrow = id := rfl

@[simp, grind =]
theorem canonical_sigmaSimplePath (s t : ι → V)
    (p : Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) :
    (canonical (Q := Q) s t).sigmaSimplePath p = p := rfl

end TrafficNetwork

end TrafficNetwork

/-! ### Section 2.2: Path-to-Link Incidence and OD-to-Path Probability Matrices -/

section MappingMatrices

/-- Path-to-link incidence matrix `A_{P,L}`: entry `(p, ℓ)` equals `1` if the monitored arrow
`N.linkToArrow ℓ` lies on path `p`, and `0` otherwise. -/
def TrafficNetwork.pathLinkMatrix {V : Type*} {Q : V → V → Type*} {ι P L : Type*}
    [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (N : TrafficNetwork V Q ι P L) : Matrix P L ℝ :=
  Matrix.of fun p ℓ ↦ if N.linkToArrow ℓ ∈ (N.walkOf p).arrows then 1 else 0

theorem TrafficNetwork.pathLinkMatrix_def {V : Type*} {Q : V → V → Type*} {ι P L : Type*}
    [DecidableEq V] [∀ u v, DecidableEq (Q u v)] (N : TrafficNetwork V Q ι P L) :
    N.pathLinkMatrix =
      Matrix.of fun p ℓ ↦ if N.linkToArrow ℓ ∈ (N.walkOf p).arrows then 1 else 0 := rfl

@[simp, grind =]
theorem TrafficNetwork.pathLinkMatrix_apply {V : Type*} {Q : V → V → Type*} {ι P L : Type*}
    [DecidableEq V] [∀ u v, DecidableEq (Q u v)] (N : TrafficNetwork V Q ι P L) (p : P) (ℓ : L) :
    N.pathLinkMatrix p ℓ = if N.linkToArrow ℓ ∈ (N.walkOf p).arrows then 1 else 0 := rfl

/-- Entry `(p, ℓ)` of `pathLinkMatrix` equals `1` when `N.linkToArrow ℓ` is traversed by `p`. -/
theorem TrafficNetwork.pathLinkMatrix_eq_one_of_mem {V : Type*} {Q : V → V → Type*}
    {ι P L : Type*} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (N : TrafficNetwork V Q ι P L) {p : P} {ℓ : L}
    (hmem : N.linkToArrow ℓ ∈ (N.walkOf p).arrows) : N.pathLinkMatrix p ℓ = 1 := by
  simp [hmem]

/-- Entry `(p, ℓ)` of `pathLinkMatrix` equals `0` when `N.linkToArrow ℓ` is not on `p`. -/
theorem TrafficNetwork.pathLinkMatrix_eq_zero_of_notMem {V : Type*} {Q : V → V → Type*}
    {ι P L : Type*} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (N : TrafficNetwork V Q ι P L) {p : P} {ℓ : L}
    (hmem : N.linkToArrow ℓ ∉ (N.walkOf p).arrows) : N.pathLinkMatrix p ℓ = 0 := by
  simp [hmem]

/-- Every entry of `pathLinkMatrix` is either `0` or `1`. -/
theorem TrafficNetwork.pathLinkMatrix_eq_zero_or_one {V : Type*} {Q : V → V → Type*}
    {ι P L : Type*} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (N : TrafficNetwork V Q ι P L) (p : P) (ℓ : L) :
    N.pathLinkMatrix p ℓ = 0 ∨ N.pathLinkMatrix p ℓ = 1 := by
  rw [TrafficNetwork.pathLinkMatrix_apply]
  split_ifs <;> simp

/-- Every entry of `pathLinkMatrix` is nonnegative. -/
theorem TrafficNetwork.pathLinkMatrix_nonneg {V : Type*} {Q : V → V → Type*}
    {ι P L : Type*} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (N : TrafficNetwork V Q ι P L) (p : P) (ℓ : L) : 0 ≤ N.pathLinkMatrix p ℓ := by
  rcases N.pathLinkMatrix_eq_zero_or_one p ℓ with h | h
  · rw [h]
  · rw [h]; norm_num

/-- Every entry of `pathLinkMatrix` is at most `1`. -/
theorem TrafficNetwork.pathLinkMatrix_le_one {V : Type*} {Q : V → V → Type*}
    {ι P L : Type*} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (N : TrafficNetwork V Q ι P L) (p : P) (ℓ : L) : N.pathLinkMatrix p ℓ ≤ 1 := by
  rcases N.pathLinkMatrix_eq_zero_or_one p ℓ with h | h
  · rw [h]; norm_num
  · rw [h]

/-- Predicate characterizing valid OD-to-path probability matrices `B_{OD,P}` relative to the
path-to-OD map `odOf : P → ι`: entries are nonnegative, vanish when `p` does not serve OD pair
`k`, and sum to `1` across all paths serving each active OD pair. -/
structure IsODPathProb {ι P : Type*} [Fintype P] [DecidableEq ι]
    (odOf : P → ι) (B : Matrix ι P ℝ) : Prop where
  /-- Choice probabilities are nonnegative. -/
  nonneg : ∀ k p, 0 ≤ B k p
  /-- Paths not serving OD pair `k` receive zero probability for `k`. -/
  eq_zero_of_ne : ∀ k p, odOf p ≠ k → B k p = 0
  /-- Choice probabilities over all paths serving each active OD pair sum to `1`. -/
  sum_eq_one : ∀ k, (∃ p : P, odOf p = k) →
    ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), B k p = 1

theorem isODPathProb_iff {ι P : Type*} [Fintype P] [DecidableEq ι]
    (odOf : P → ι) (B : Matrix ι P ℝ) :
    IsODPathProb odOf B ↔
      (∀ k p, 0 ≤ B k p) ∧
      (∀ k p, odOf p ≠ k → B k p = 0) ∧
      (∀ k, (∃ p : P, odOf p = k) →
        ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), B k p = 1) :=
  ⟨fun h ↦ ⟨h.nonneg, h.eq_zero_of_ne, h.sum_eq_one⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsODPathProb

variable {ι P : Type*} [Fintype P] [DecidableEq ι] {odOf : P → ι} {B : Matrix ι P ℝ}

/-- Every entry of an OD-to-path probability matrix is at most `1`. -/
theorem le_one (hB : IsODPathProb odOf B) (k : ι) (p : P) : B k p ≤ 1 := by
  by_cases hp : odOf p = k
  · have hmem : p ∈ Finset.univ.filter (fun q ↦ odOf q = k) := by simp [hp]
    calc
      B k p ≤ ∑ q ∈ Finset.univ.filter (fun q ↦ odOf q = k), B k q :=
        Finset.single_le_sum (fun q _ ↦ hB.nonneg k q) hmem
      _ = 1 := hB.sum_eq_one k ⟨p, hp⟩
  · rw [hB.eq_zero_of_ne k p hp]
    norm_num

/-- Every entry of an OD-to-path probability matrix lies in `[0, 1]`. -/
theorem mem_Icc (hB : IsODPathProb odOf B) (k : ι) (p : P) : B k p ∈ Set.Icc 0 1 :=
  ⟨hB.nonneg k p, hB.le_one k p⟩

/-- Over any active OD pair `k`, the full row sum of `B` equals `1`. -/
theorem sum_univ_eq_one (hB : IsODPathProb odOf B) {k : ι} (hk : ∃ p : P, odOf p = k) :
    ∑ p : P, B k p = 1 := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun p ↦ odOf p = k) Finset.univ)]
  · exact hB.sum_eq_one k hk
  · intro p _ hp
    exact hB.eq_zero_of_ne k p (by simpa using hp)

/-- Unique-path specialization: if `p` is the unique path serving OD pair `k`, then
`B k p = 1`. -/
theorem eq_one_of_unique (hB : IsODPathProb odOf B) {k : ι} {p : P} (hp : odOf p = k)
    (huniq : ∀ q : P, odOf q = k → q = p) : B k p = 1 := by
  have hfilt : Finset.univ.filter (fun q ↦ odOf q = k) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq q, fun hq ↦ hq ▸ hp⟩
  have hsum := hB.sum_eq_one k ⟨p, hp⟩
  rwa [hfilt, Finset.sum_singleton] at hsum

/-- If no path serves OD pair `k`, then row `k` of `B` vanishes identically. -/
theorem eq_zero_of_no_path (hB : IsODPathProb odOf B) {k : ι} (hk : ¬ ∃ p : P, odOf p = k)
    (p : P) : B k p = 0 :=
  hB.eq_zero_of_ne k p (fun hp ↦ hk ⟨p, hp⟩)

end IsODPathProb

/-- Uniform OD-to-path probability matrix assigning equal weight `1 / |P_k|` to each path serving
OD pair `k`. -/
noncomputable def uniformODPathProb {ι P : Type*} [Fintype P] [DecidableEq ι]
    (odOf : P → ι) : Matrix ι P ℝ :=
  Matrix.of fun k p ↦
    if odOf p = k then (1 : ℝ) / (Finset.univ.filter (fun q ↦ odOf q = k)).card else 0

theorem uniformODPathProb_def {ι P : Type*} [Fintype P] [DecidableEq ι] (odOf : P → ι) :
    uniformODPathProb odOf =
      Matrix.of fun k p ↦
        if odOf p = k then (1 : ℝ) / (Finset.univ.filter (fun q ↦ odOf q = k)).card else 0 := rfl

@[simp, grind =]
theorem uniformODPathProb_apply {ι P : Type*} [Fintype P] [DecidableEq ι]
    (odOf : P → ι) (k : ι) (p : P) :
    uniformODPathProb odOf k p =
      if odOf p = k then (1 : ℝ) / (Finset.univ.filter (fun q ↦ odOf q = k)).card else 0 := rfl

/-- The uniform OD-to-path probability matrix always satisfies `IsODPathProb`. -/
theorem isODPathProb_uniform {ι P : Type*} [Fintype P] [DecidableEq ι] (odOf : P → ι) :
    IsODPathProb odOf (uniformODPathProb odOf) where
  nonneg k p := by
    rw [uniformODPathProb_apply]
    split_ifs <;> positivity
  eq_zero_of_ne k p hp := by
    simp [hp]
  sum_eq_one k hk := by
    obtain ⟨p₀, hp₀⟩ := hk
    have hpos : (Finset.univ.filter (fun q ↦ odOf q = k)).card ≠ 0 := by
      rw [Finset.card_ne_zero]
      exact ⟨p₀, by simp [hp₀]⟩
    have hsum :
        ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), uniformODPathProb odOf k p =
          ∑ _p ∈ Finset.univ.filter (fun p ↦ odOf p = k),
            (1 : ℝ) / (Finset.univ.filter (fun q ↦ odOf q = k)).card := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [uniformODPathProb_apply, hp, ↓reduceIte]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    simp [hpos]

/-- When at least two distinct paths `p ≠ q` serve OD pair `k`, the uniform choice probability
assigned to `p` lies strictly in `(0, 1)`. -/
theorem uniformODPathProb_mem_Ioo_of_two_paths {ι P : Type*} [Fintype P] [DecidableEq ι]
    (odOf : P → ι) {k : ι} {p q : P} (hp : odOf p = k) (hq : odOf q = k) (hne : p ≠ q) :
    uniformODPathProb odOf k p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem_p : p ∈ Finset.univ.filter (fun r ↦ odOf r = k) := by simp [hp]
  have hmem_q : q ∈ Finset.univ.filter (fun r ↦ odOf r = k) := by simp [hq]
  have hcard_gt : 1 < (Finset.univ.filter (fun r ↦ odOf r = k)).card :=
    Finset.one_lt_card.mpr ⟨p, hmem_p, q, hmem_q, hne⟩
  have hcard_real : (1 : ℝ) < (Finset.univ.filter (fun r ↦ odOf r = k)).card := by
    exact_mod_cast hcard_gt
  have hpos : (0 : ℝ) < (Finset.univ.filter (fun r ↦ odOf r = k)).card := by linarith
  rw [uniformODPathProb_apply]
  simp only [hp, ↓reduceIte]
  exact ⟨div_pos zero_lt_one hpos, (div_lt_one hpos).mpr hcard_real⟩

/-- OD-to-path incidence matrix `B^I_{OD,P}`: entry `(k, p)` is `1` if path `p` serves OD pair
`k`, and `0` otherwise. -/
def odPathIncidence {ι P : Type*} [DecidableEq ι] (odOf : P → ι) : Matrix ι P ℝ :=
  Matrix.of fun k p ↦ if odOf p = k then 1 else 0

theorem odPathIncidence_def {ι P : Type*} [DecidableEq ι] (odOf : P → ι) :
    odPathIncidence odOf = Matrix.of fun k p ↦ if odOf p = k then 1 else 0 := rfl

@[simp, grind =]
theorem odPathIncidence_apply {ι P : Type*} [DecidableEq ι] (odOf : P → ι) (k : ι) (p : P) :
    odPathIncidence odOf k p = if odOf p = k then 1 else 0 := rfl

/-- Multiplying `odPathIncidence` by path flows sums the flows over paths serving each OD pair. -/
theorem odPathIncidence_mulVec_apply {ι P : Type*} [Fintype P] [DecidableEq ι]
    (odOf : P → ι) (fP : P → ℝ) (k : ι) :
    (odPathIncidence odOf *ᵥ fP) k = ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), fP p := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]

end MappingMatrices

/-! ### Section 2.3 and 2.5: Forward-Backward FTT Equations and BPR Link Performance -/

section FTTPropagation

/-- Forward OD-to-path flow propagation `f_P = B_{OD,P}ᵀ f_{OD}`. -/
def fttPathFlow {ι P : Type*} [Fintype ι] (B : Matrix ι P ℝ) (fOD : ι → ℝ) : P → ℝ :=
  Bᵀ *ᵥ fOD

theorem fttPathFlow_def {ι P : Type*} [Fintype ι] (B : Matrix ι P ℝ) (fOD : ι → ℝ) :
    fttPathFlow B fOD = Bᵀ *ᵥ fOD := rfl

@[simp, grind =]
theorem fttPathFlow_apply {ι P : Type*} [Fintype ι] (B : Matrix ι P ℝ) (fOD : ι → ℝ) (p : P) :
    fttPathFlow B fOD p = ∑ k : ι, B k p * fOD k := rfl

/-- Forward path-to-link flow propagation `f_L = A_{P,L}ᵀ f_P`. -/
def fttLinkFlow {P L : Type*} [Fintype P] (A : Matrix P L ℝ) (fP : P → ℝ) : L → ℝ :=
  Aᵀ *ᵥ fP

theorem fttLinkFlow_def {P L : Type*} [Fintype P] (A : Matrix P L ℝ) (fP : P → ℝ) :
    fttLinkFlow A fP = Aᵀ *ᵥ fP := rfl

@[simp, grind =]
theorem fttLinkFlow_apply {P L : Type*} [Fintype P] (A : Matrix P L ℝ) (fP : P → ℝ) (ℓ : L) :
    fttLinkFlow A fP ℓ = ∑ p : P, A p ℓ * fP p := rfl

/-- Bureau of Public Roads (BPR) link travel-time function
`bprTravelTime t₀ α β C f = t₀ * (1 + α * (f / C) ^ β)`. -/
noncomputable def bprTravelTime (t₀ α β C f : ℝ) : ℝ :=
  t₀ * (1 + α * (f / C) ^ β)

theorem bprTravelTime_def (t₀ α β C f : ℝ) :
    bprTravelTime t₀ α β C f = t₀ * (1 + α * (f / C) ^ β) := rfl

/-- Vectorized BPR link travel times across all links `ℓ : L`. -/
noncomputable def bprLinkTimes {L : Type*} (t₀ C : L → ℝ) (α β : ℝ) (fL : L → ℝ) : L → ℝ :=
  fun ℓ ↦ bprTravelTime (t₀ ℓ) α β (C ℓ) (fL ℓ)

theorem bprLinkTimes_def {L : Type*} (t₀ C : L → ℝ) (α β : ℝ) (fL : L → ℝ) :
    bprLinkTimes t₀ C α β fL = fun ℓ ↦ bprTravelTime (t₀ ℓ) α β (C ℓ) (fL ℓ) := rfl

@[simp, grind =]
theorem bprLinkTimes_apply {L : Type*} (t₀ C : L → ℝ) (α β : ℝ) (fL : L → ℝ) (ℓ : L) :
    bprLinkTimes t₀ C α β fL ℓ = bprTravelTime (t₀ ℓ) α β (C ℓ) (fL ℓ) := rfl

/-- Backward link-to-path travel time propagation `t_P = A_{P,L} t_L`. -/
def fttPathTime {P L : Type*} [Fintype L] (A : Matrix P L ℝ) (tL : L → ℝ) : P → ℝ :=
  A *ᵥ tL

theorem fttPathTime_def {P L : Type*} [Fintype L] (A : Matrix P L ℝ) (tL : L → ℝ) :
    fttPathTime A tL = A *ᵥ tL := rfl

@[simp, grind =]
theorem fttPathTime_apply {P L : Type*} [Fintype L] (A : Matrix P L ℝ) (tL : L → ℝ) (p : P) :
    fttPathTime A tL p = ∑ ℓ : L, A p ℓ * tL ℓ := rfl

/-- Backward path-to-OD travel time propagation `t_{OD} = B_{OD,P} t_P`. -/
def fttODTime {ι P : Type*} [Fintype P] (B : Matrix ι P ℝ) (tP : P → ℝ) : ι → ℝ :=
  B *ᵥ tP

theorem fttODTime_def {ι P : Type*} [Fintype P] (B : Matrix ι P ℝ) (tP : P → ℝ) :
    fttODTime B tP = B *ᵥ tP := rfl

@[simp, grind =]
theorem fttODTime_apply {ι P : Type*} [Fintype P] (B : Matrix ι P ℝ) (tP : P → ℝ) (k : ι) :
    fttODTime B tP k = ∑ p : P, B k p * tP p := rfl

/-- Composite FTT forward-backward propagation map
`f_{OD} ↦ f_P ↦ f_L ↦ φ(f_L) ↦ t_P ↦ t_{OD}`. -/
def fttForwardBackward {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (B : Matrix ι P ℝ) (φ : (L → ℝ) → (L → ℝ)) (fOD : ι → ℝ) : ι → ℝ :=
  fttODTime B (fttPathTime A (φ (fttLinkFlow A (fttPathFlow B fOD))))

theorem fttForwardBackward_def {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (B : Matrix ι P ℝ) (φ : (L → ℝ) → (L → ℝ)) (fOD : ι → ℝ) :
    fttForwardBackward A B φ fOD =
      fttODTime B (fttPathTime A (φ (fttLinkFlow A (fttPathFlow B fOD)))) := rfl

/-- Under `IsODPathProb` (or any matrix vanishing off `odOf p`), the FTT path flow on path `p`
simplifies to `B (odOf p) p * fOD (odOf p)`. -/
theorem fttPathFlow_apply_of_isODPathProb {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq ι]
    {odOf : P → ι} {B : Matrix ι P ℝ} (hB : IsODPathProb odOf B) (fOD : ι → ℝ) (p : P) :
    fttPathFlow B fOD p = B (odOf p) p * fOD (odOf p) := by
  rw [fttPathFlow_apply]
  exact Fintype.sum_eq_single (odOf p) fun k hk ↦ by
    rw [hB.eq_zero_of_ne k p (Ne.symm hk), zero_mul]

/-- **OD Flow Conservation.** For any `B` satisfying `IsODPathProb odOf B`, the FTT path flows
over all paths serving an active OD pair `k` sum to `fOD k`. -/
theorem sum_fttPathFlow_eq_of_isODPathProb {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq ι]
    {odOf : P → ι} {B : Matrix ι P ℝ} (hB : IsODPathProb odOf B) (fOD : ι → ℝ)
    {k : ι} (hk : ∃ p : P, odOf p = k) :
    ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), fttPathFlow B fOD p = fOD k := by
  calc
    ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), fttPathFlow B fOD p
        = ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), B k p * fOD k := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [fttPathFlow_apply_of_isODPathProb hB fOD p, hp]
    _ = (∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), B k p) * fOD k := by
          rw [Finset.sum_mul]
    _ = fOD k := by
          rw [hB.sum_eq_one k hk, one_mul]

/-- Matrix form of OD conservation when every OD pair has at least one path:
`odPathIncidence odOf *ᵥ fttPathFlow B fOD = fOD`. -/
theorem odPathIncidence_mulVec_fttPathFlow {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq ι]
    {odOf : P → ι} {B : Matrix ι P ℝ} (hB : IsODPathProb odOf B)
    (hact : ∀ k : ι, ∃ p : P, odOf p = k) (fOD : ι → ℝ) :
    odPathIncidence odOf *ᵥ fttPathFlow B fOD = fOD := by
  ext k
  rw [odPathIncidence_mulVec_apply, sum_fttPathFlow_eq_of_isODPathProb hB fOD (hact k)]

/-- Nonnegative matrix and vector inputs preserve nonnegativity under `fttPathFlow`. -/
theorem fttPathFlow_nonneg {ι P : Type*} [Fintype ι] {B : Matrix ι P ℝ} {fOD : ι → ℝ}
    (hB : ∀ k p, 0 ≤ B k p) (hf : ∀ k, 0 ≤ fOD k) (p : P) :
    0 ≤ fttPathFlow B fOD p :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB k p) (hf k)

/-- Nonnegative matrix and vector inputs preserve nonnegativity under `fttLinkFlow`. -/
theorem fttLinkFlow_nonneg {P L : Type*} [Fintype P] {A : Matrix P L ℝ} {fP : P → ℝ}
    (hA : ∀ p ℓ, 0 ≤ A p ℓ) (hf : ∀ p, 0 ≤ fP p) (ℓ : L) :
    0 ≤ fttLinkFlow A fP ℓ :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (hA p ℓ) (hf p)

/-- Nonnegative matrix and vector inputs preserve nonnegativity under `fttPathTime`. -/
theorem fttPathTime_nonneg {P L : Type*} [Fintype L] {A : Matrix P L ℝ} {tL : L → ℝ}
    (hA : ∀ p ℓ, 0 ≤ A p ℓ) (ht : ∀ ℓ, 0 ≤ tL ℓ) (p : P) :
    0 ≤ fttPathTime A tL p :=
  Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hA p ℓ) (ht ℓ)

/-- Nonnegative matrix and vector inputs preserve nonnegativity under `fttODTime`. -/
theorem fttODTime_nonneg {ι P : Type*} [Fintype P] {B : Matrix ι P ℝ} {tP : P → ℝ}
    (hB : ∀ k p, 0 ≤ B k p) (ht : ∀ p, 0 ≤ tP p) (k : ι) :
    0 ≤ fttODTime B tP k :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (hB k p) (ht p)

/-- At zero link flow and positive congestion sensitivity `β > 0`, the BPR travel time equals
the free-flow travel time `t₀`. -/
theorem bprTravelTime_zero_flow {t₀ α β C : ℝ} (hβ : 0 < β) :
    bprTravelTime t₀ α β C 0 = t₀ := by
  rw [bprTravelTime_def, zero_div, Real.zero_rpow hβ.ne', mul_zero, add_zero, mul_one]

/-- At link flow equal to positive capacity `C ≠ 0`, the BPR travel time equals
`t₀ * (1 + α)`. -/
theorem bprTravelTime_at_capacity {t₀ α β C : ℝ} (hC : C ≠ 0) :
    bprTravelTime t₀ α β C C = t₀ * (1 + α) := by
  rw [bprTravelTime_def, div_self hC, Real.one_rpow, mul_one]

/-- Under nonnegative parameters (`0 ≤ t₀`, `0 ≤ α`, `0 < C`, `0 ≤ f`), the BPR travel time is
at least the free-flow travel time `t₀`. -/
theorem bprTravelTime_ge_freeFlow {t₀ α β C f : ℝ} (ht₀ : 0 ≤ t₀) (hα : 0 ≤ α)
    (hC : 0 < C) (hf : 0 ≤ f) : t₀ ≤ bprTravelTime t₀ α β C f := by
  rw [bprTravelTime_def]
  have hrpow : 0 ≤ (f / C) ^ β := Real.rpow_nonneg (div_nonneg hf hC.le) β
  have hfac : 1 ≤ 1 + α * (f / C) ^ β := le_add_of_nonneg_right (mul_nonneg hα hrpow)
  calc
    t₀ = t₀ * 1 := (mul_one t₀).symm
    _ ≤ t₀ * (1 + α * (f / C) ^ β) := mul_le_mul_of_nonneg_left hfac ht₀

/-- Nonnegativity of BPR travel time under `0 ≤ t₀`, `0 ≤ α`, `0 < C`, and `0 ≤ f`. -/
theorem bprTravelTime_nonneg {t₀ α β C f : ℝ} (ht₀ : 0 ≤ t₀) (hα : 0 ≤ α)
    (hC : 0 < C) (hf : 0 ≤ f) : 0 ≤ bprTravelTime t₀ α β C f :=
  ht₀.trans (bprTravelTime_ge_freeFlow ht₀ hα hC hf)

/-- Strict positivity of BPR travel time under `0 < t₀`, `0 ≤ α`, `0 < C`, and `0 ≤ f`. -/
theorem bprTravelTime_pos {t₀ α β C f : ℝ} (ht₀ : 0 < t₀) (hα : 0 ≤ α)
    (hC : 0 < C) (hf : 0 ≤ f) : 0 < bprTravelTime t₀ α β C f :=
  lt_of_lt_of_le ht₀ (bprTravelTime_ge_freeFlow ht₀.le hα hC hf)

/-- Monotonicity of BPR travel time in link flow `f ≥ 0` under `0 ≤ t₀`, `0 ≤ α`, `0 < β`, and
`0 < C`. -/
theorem bprTravelTime_mono {t₀ α β C f₁ f₂ : ℝ} (ht₀ : 0 ≤ t₀) (hα : 0 ≤ α)
    (hβ : 0 < β) (hC : 0 < C) (hf₁ : 0 ≤ f₁) (hle : f₁ ≤ f₂) :
    bprTravelTime t₀ α β C f₁ ≤ bprTravelTime t₀ α β C f₂ := by
  rw [bprTravelTime_def, bprTravelTime_def]
  have hdiv : f₁ / C ≤ f₂ / C := div_le_div_of_nonneg_right hle hC.le
  have hrpow : (f₁ / C) ^ β ≤ (f₂ / C) ^ β :=
    Real.rpow_le_rpow (div_nonneg hf₁ hC.le) hdiv hβ.le
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hrpow hα) 1) ht₀

/-- Strict monotonicity of BPR travel time in link flow `f ≥ 0` under `0 < t₀`, `0 < α`, `0 < β`,
and `0 < C`. -/
theorem bprTravelTime_strictMono {t₀ α β C f₁ f₂ : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α)
    (hβ : 0 < β) (hC : 0 < C) (hf₁ : 0 ≤ f₁) (hlt : f₁ < f₂) :
    bprTravelTime t₀ α β C f₁ < bprTravelTime t₀ α β C f₂ := by
  rw [bprTravelTime_def, bprTravelTime_def]
  have hdiv : f₁ / C < f₂ / C := div_lt_div_of_pos_right hlt hC
  have hrpow : (f₁ / C) ^ β < (f₂ / C) ^ β :=
    Real.rpow_lt_rpow (div_nonneg hf₁ hC.le) hdiv hβ
  have hfac : 1 + α * (f₁ / C) ^ β < 1 + α * (f₂ / C) ^ β :=
    add_lt_add_right (mul_lt_mul_of_pos_left hrpow hα) 1
  exact mul_lt_mul_of_pos_left hfac ht₀

/-- **OD Travel-Time Identity.** When `fP = fttPathFlow B fOD`, `IsODPathProb odOf B`, and
`fOD k ≠ 0`, the flow-weighted path-time average `(∑_{p ∈ P_k} f_p t_p) / f_{od}` equals the
backward FTT OD travel time `(B *ᵥ t_P)_k`. -/
theorem odTravelTime_weighted_avg_eq_fttODTime {ι P : Type*} [Fintype ι] [Fintype P]
    [DecidableEq ι] {odOf : P → ι} {B : Matrix ι P ℝ} (hB : IsODPathProb odOf B)
    (fOD : ι → ℝ) (tP : P → ℝ) {k : ι} (hk : fOD k ≠ 0) :
    (∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), fttPathFlow B fOD p * tP p) / fOD k =
      fttODTime B tP k := by
  have hnum : ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), fttPathFlow B fOD p * tP p =
      fOD k * ∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), B k p * tP p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [fttPathFlow_apply_of_isODPathProb hB fOD p, hp]
    ring
  rw [hnum, mul_div_cancel_left₀ _ hk, fttODTime_apply]
  refine Finset.sum_subset (Finset.filter_subset (fun p ↦ odOf p = k) Finset.univ) ?_
  intro p _ hp
  rw [hB.eq_zero_of_ne k p (by simpa using hp), zero_mul]

/-- Positive-demand variant of `odTravelTime_weighted_avg_eq_fttODTime` stated for explicit `fP`
satisfying `fP = fttPathFlow B fOD` and `0 < fOD k`. -/
theorem odTravelTime_weighted_avg_eq_fttODTime_of_pos {ι P : Type*} [Fintype ι] [Fintype P]
    [DecidableEq ι] {odOf : P → ι} {B : Matrix ι P ℝ} (hB : IsODPathProb odOf B)
    (fOD : ι → ℝ) (fP : P → ℝ) (hfP : fP = fttPathFlow B fOD) (tP : P → ℝ) {k : ι}
    (hk : 0 < fOD k) :
    (∑ p ∈ Finset.univ.filter (fun p ↦ odOf p = k), fP p * tP p) / fOD k =
      fttODTime B tP k := by
  subst hfP
  exact odTravelTime_weighted_avg_eq_fttODTime hB fOD tP hk.ne'

/-- Bilinear conservation between path flows/times and link flows/times:
`f_L ⬝ᵥ t_L = f_P ⬝ᵥ t_P`. -/
theorem dotProduct_fttLinkFlow {P L : Type*} [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (fP : P → ℝ) (tL : L → ℝ) :
    fttLinkFlow A fP ⬝ᵥ tL = fP ⬝ᵥ fttPathTime A tL := by
  rw [fttLinkFlow_def, fttPathTime_def, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Bilinear conservation between OD flows/times and path flows/times:
`f_P ⬝ᵥ t_P = f_{OD} ⬝ᵥ t_{OD}`. -/
theorem dotProduct_fttPathFlow {ι P : Type*} [Fintype ι] [Fintype P]
    (B : Matrix ι P ℝ) (fOD : ι → ℝ) (tP : P → ℝ) :
    fttPathFlow B fOD ⬝ᵥ tP = fOD ⬝ᵥ fttODTime B tP := by
  rw [fttPathFlow_def, fttODTime_def, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- End-to-end bilinear travel-cost conservation across OD, path, and link layers:
`f_{OD} ⬝ᵥ t_{OD} = f_L ⬝ᵥ t_L`. -/
theorem dotProduct_fttForwardBackward {ι P L : Type*} [Fintype ι] [Fintype P] [Fintype L]
    (A : Matrix P L ℝ) (B : Matrix ι P ℝ) (φ : (L → ℝ) → (L → ℝ)) (fOD : ι → ℝ) :
    fOD ⬝ᵥ fttForwardBackward A B φ fOD =
      fttLinkFlow A (fttPathFlow B fOD) ⬝ᵥ φ (fttLinkFlow A (fttPathFlow B fOD)) := by
  rw [fttForwardBackward_def, ← dotProduct_fttPathFlow, ← dotProduct_fttLinkFlow]

end FTTPropagation

/-! ### Section 2.4 and Network Bridges: Equivalence with `TauCeti` Multi-Commodity Flows -/

section TauCetiBridge

variable {V : Type*} {Q : V → V → Type*} {ι P L : Type*}

/-- Projection of an indexed path flow `fP : P → ℝ` onto the canonical simple-path space
`∀ k, TauCeti.SimplePath Q (N.s k) (N.t k) → ℝ` by summing `fP p` over all path indices `p`
realizing `(k, q)`. -/
noncomputable def inducedSimplePathFlow [Fintype P] [DecidableEq ι]
    (N : TrafficNetwork V Q ι P L) (fP : P → ℝ)
    (k : ι) (q : TauCeti.SimplePath Q (N.s k) (N.t k)) : ℝ := by
  classical
  exact ∑ p : P, if N.sigmaSimplePath p = ⟨k, q⟩ then fP p else 0

theorem inducedSimplePathFlow_def [Fintype P] [DecidableEq ι]
    (N : TrafficNetwork V Q ι P L) (fP : P → ℝ)
    (k : ι) (q : TauCeti.SimplePath Q (N.s k) (N.t k)) :
    inducedSimplePathFlow N fP k q =
      (by classical
        exact ∑ p : P, if N.sigmaSimplePath p = ⟨k, q⟩ then fP p else 0) := rfl

/-- Nonnegative path flows project to nonnegative `SimplePath` flows. -/
theorem inducedSimplePathFlow_nonneg [Fintype P] [DecidableEq ι]
    (N : TrafficNetwork V Q ι P L) {fP : P → ℝ} {k : ι}
    (hf : ∀ p : P, N.odOf p = k → 0 ≤ fP p)
    (q : TauCeti.SimplePath Q (N.s k) (N.t k)) :
    0 ≤ inducedSimplePathFlow N fP k q := by
  classical
  rw [inducedSimplePathFlow_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs with hp
  · exact hf p (congrArg Sigma.fst hp)
  · exact le_rfl

/-- When `N.sigmaSimplePath` is injective, `inducedSimplePathFlow` recovers `fP p` on every
indexed path `p`. -/
theorem inducedSimplePathFlow_apply_of_injective [Fintype P] [DecidableEq ι]
    (N : TrafficNetwork V Q ι P L) (hinj : Function.Injective N.sigmaSimplePath)
    (fP : P → ℝ) (p : P) :
    inducedSimplePathFlow N fP (N.odOf p) (N.simplePath p) = fP p := by
  classical
  rw [inducedSimplePathFlow_def]
  refine (Fintype.sum_eq_single p fun p' hp' ↦ ?_).trans ?_
  · split_ifs with h
    · exact absurd (hinj h) hp'
    · rfl
  · simp [TrafficNetwork.sigmaSimplePath_def]

/-- On `TrafficNetwork.canonical s t`, `inducedSimplePathFlow` reduces definitionally to
`fP ⟨k, q⟩`. -/
@[simp, grind =]
theorem inducedSimplePathFlow_canonical [Fintype ι] (s t : ι → V)
    [∀ k, Fintype (TauCeti.SimplePath Q (s k) (t k))] [DecidableEq ι]
    (fP : (Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) → ℝ)
    (k : ι) (q : TauCeti.SimplePath Q (s k) (t k)) :
    inducedSimplePathFlow (TrafficNetwork.canonical (Q := Q) s t) fP k q = fP ⟨k, q⟩ := by
  classical
  rw [inducedSimplePathFlow_def (TrafficNetwork.canonical (Q := Q) s t) fP k q]
  refine (Fintype.sum_eq_single ⟨k, q⟩ fun p hp ↦ ?_).trans ?_
  · split_ifs with h
    · exact absurd (by simpa [TrafficNetwork.canonical_sigmaSimplePath] using h) hp
    · rfl
  · simp [TrafficNetwork.canonical_sigmaSimplePath]

/-- Commodity-level arc flow on the explicit arrow family `Q` induced by path flows `fP`, built via
`TauCeti.pathFlowToArc`. -/
noncomputable def commodityArcFlow [Finite V] [∀ u v, Finite (Q u v)] [Fintype P]
    [DecidableEq ι] (N : TrafficNetwork V Q ι P L) (fP : P → ℝ) (k : ι) :
    TauCeti.Assignment Q ℝ :=
  TauCeti.pathFlowToArc (inducedSimplePathFlow N fP) k

theorem commodityArcFlow_def [Finite V] [∀ u v, Finite (Q u v)] [Fintype P] [DecidableEq ι]
    (N : TrafficNetwork V Q ι P L) (fP : P → ℝ) (k : ι) :
    commodityArcFlow N fP k = TauCeti.pathFlowToArc (inducedSimplePathFlow N fP) k := rfl

/-- Nonnegative path flows for OD pair `k` induce a nonnegative commodity arc flow. -/
theorem commodityArcFlow_nonneg [Finite V] [∀ u v, Finite (Q u v)] [Fintype P] [DecidableEq ι]
    (N : TrafficNetwork V Q ι P L) {fP : P → ℝ} {k : ι}
    (hf : ∀ p : P, N.odOf p = k → 0 ≤ fP p) :
    0 ≤ commodityArcFlow N fP k := by
  intro u v e
  rw [commodityArcFlow_def, TauCeti.pathFlowToArc_apply]
  exact Finset.sum_nonneg fun q _ ↦
    TauCeti.walkAssignment_nonneg q.1 (inducedSimplePathFlow_nonneg N hf q) u v e

private lemma sigmaSimplePath_eq_iff {V : Type*} {Q : V → V → Type*} {ι P L : Type*}
    (N : TrafficNetwork V Q ι P L) {k : ι} {p : P} (hp : N.odOf p = k)
    (q : TauCeti.SimplePath Q (N.s k) (N.t k)) :
    N.sigmaSimplePath p = ⟨k, q⟩ ↔ q = (hp ▸ N.simplePath p) := by
  subst hp
  simp [TrafficNetwork.sigmaSimplePath_def, eq_comm]

private lemma simplePath_transport_arrows {V : Type*} {Q : V → V → Type*} {ι P L : Type*}
    (N : TrafficNetwork V Q ι P L) {k : ι} {p : P} (hp : N.odOf p = k) :
    (hp ▸ N.simplePath p).1.arrows = (N.walkOf p).arrows := by
  subst hp
  rfl

/-- Pointwise formula for `commodityArcFlow N fP k` on any arrow `e : Q u v`: it equals the sum
of `fP p` over paths `p ∈ N.pathsForOD k` traversing `e`. -/
theorem commodityArcFlow_apply_eq_sum_filter [Finite V] [∀ u v, Finite (Q u v)] [Fintype P]
    [DecidableEq ι] (N : TrafficNetwork V Q ι P L) (fP : P → ℝ) (k : ι) {u v : V}
    (e : Q u v) :
    commodityArcFlow N fP k e =
      (by classical
        exact ∑ p ∈ (N.pathsForOD k).filter (fun p ↦ ⟨u, v, e⟩ ∈ (N.walkOf p).arrows),
          fP p) := by
  classical
  let _ : Fintype (TauCeti.SimplePath Q (N.s k) (N.t k)) := Fintype.ofFinite _
  rw [commodityArcFlow_def, TauCeti.pathFlowToArc_apply_eq_sum_filter]
  have huniv : TauCeti.simplePathFinset Q (N.s k) (N.t k) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun q ↦ TauCeti.mem_simplePathFinset q
  rw [huniv]
  simp only [Finset.sum_filter, inducedSimplePathFlow_def]
  have hpush :
      (∑ q : TauCeti.SimplePath Q (N.s k) (N.t k),
        if ⟨u, v, e⟩ ∈ q.1.arrows then
          ∑ p : P, if N.sigmaSimplePath p = ⟨k, q⟩ then fP p else 0
        else 0) =
      ∑ q : TauCeti.SimplePath Q (N.s k) (N.t k), ∑ p : P,
        if N.sigmaSimplePath p = ⟨k, q⟩ then
          if ⟨u, v, e⟩ ∈ q.1.arrows then fP p else 0
        else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases he : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ q.1.arrows
    · simp only [he, ↓reduceIte]
    · simp only [he, ↓reduceIte, ite_self, Finset.sum_const_zero]
  rw [hpush, Finset.sum_comm, TrafficNetwork.pathsForOD_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : N.odOf p = k
  · let q₀ : TauCeti.SimplePath Q (N.s k) (N.t k) := hp ▸ N.simplePath p
    have hinner :
        (∑ q : TauCeti.SimplePath Q (N.s k) (N.t k),
          if N.sigmaSimplePath p = ⟨k, q⟩ then
            if ⟨u, v, e⟩ ∈ q.1.arrows then fP p else 0
          else 0) =
        if ⟨u, v, e⟩ ∈ (N.walkOf p).arrows then fP p else 0 := by
      refine (Fintype.sum_eq_single q₀ fun q hq ↦ ?_).trans ?_
      · by_cases h : N.sigmaSimplePath p = ⟨k, q⟩
        · exact absurd ((sigmaSimplePath_eq_iff N hp q).mp h) hq
        · simp [h]
      · simp [q₀, sigmaSimplePath_eq_iff N hp q₀, simplePath_transport_arrows N hp]
    rw [hinner]
    simp [hp]
  · have hzero :
        (∑ q : TauCeti.SimplePath Q (N.s k) (N.t k),
          if N.sigmaSimplePath p = ⟨k, q⟩ then
            if ⟨u, v, e⟩ ∈ q.1.arrows then fP p else 0
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases h : N.sigmaSimplePath p = ⟨k, q⟩
      · exact absurd (congrArg Sigma.fst h) hp
      · simp [h]
    rw [hzero]
    simp [hp]

/-- Summing `inducedSimplePathFlow N fP k q` over all simple paths from `N.s k` to `N.t k`
recovers the total indexed path flow `∑ p ∈ N.pathsForOD k, fP p`. -/
theorem sum_inducedSimplePathFlow_eq [Finite V] [∀ u v, Finite (Q u v)] [Fintype P]
    [DecidableEq ι] (N : TrafficNetwork V Q ι P L) (fP : P → ℝ) (k : ι) :
    ∑ q ∈ TauCeti.simplePathFinset Q (N.s k) (N.t k), inducedSimplePathFlow N fP k q =
      ∑ p ∈ N.pathsForOD k, fP p := by
  classical
  let _ : Fintype (TauCeti.SimplePath Q (N.s k) (N.t k)) := Fintype.ofFinite _
  have huniv : TauCeti.simplePathFinset Q (N.s k) (N.t k) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun q ↦ TauCeti.mem_simplePathFinset q
  rw [huniv]
  simp only [inducedSimplePathFlow_def]
  rw [Finset.sum_comm, TrafficNetwork.pathsForOD_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : N.odOf p = k
  · let q₀ : TauCeti.SimplePath Q (N.s k) (N.t k) := hp ▸ N.simplePath p
    simp only [hp, ↓reduceIte]
    refine (Fintype.sum_eq_single q₀ fun q hq ↦ ?_).trans ?_
    · split_ifs with h
      · exact absurd ((sigmaSimplePath_eq_iff N hp q).mp h) hq
      · rfl
    · simp [q₀, sigmaSimplePath_eq_iff N hp q₀]
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    split_ifs with h
    · exact absurd (congrArg Sigma.fst h) hp
    · rfl

/-- General link-flow bridge: for any monitored link index `ℓ : L`, `fttLinkFlow` matches
`TauCeti.totalArcFlow (TauCeti.pathFlowToArc (inducedSimplePathFlow N fP))` on the underlying
arrow `N.linkToArrow ℓ`. -/
theorem fttLinkFlow_eq_totalArcFlow_linkToArrow [Finite V] [DecidableEq V]
    [∀ u v, Finite (Q u v)] [∀ u v, DecidableEq (Q u v)]
    [Fintype ι] [DecidableEq ι] [Fintype P]
    (N : TrafficNetwork V Q ι P L) (fP : P → ℝ) (ℓ : L) :
    fttLinkFlow N.pathLinkMatrix fP ℓ =
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc (inducedSimplePathFlow N fP))
        (N.linkToArrow ℓ).2.2 := by
  classical
  rw [TauCeti.totalArcFlow_apply]
  have hcomm :
      (∑ k : ι, TauCeti.pathFlowToArc (inducedSimplePathFlow N fP) k (N.linkToArrow ℓ).2.2) =
        ∑ k : ι, ∑ p ∈ (N.pathsForOD k).filter
          (fun p ↦ N.linkToArrow ℓ ∈ (N.walkOf p).arrows), fP p := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases N.linkToArrow ℓ with ⟨u, v, e⟩
    dsimp only
    convert (commodityArcFlow_apply_eq_sum_filter N fP k e) using 1
    · rw [commodityArcFlow_def]
    · congr 1
      ext p
      simp
  rw [hcomm]
  have hpart :
      (∑ k : ι, ∑ p ∈ (N.pathsForOD k).filter
          (fun p ↦ N.linkToArrow ℓ ∈ (N.walkOf p).arrows), fP p) =
        ∑ p ∈ Finset.univ.filter (fun p ↦ N.linkToArrow ℓ ∈ (N.walkOf p).arrows), fP p := by
    rw [Finset.sum_filter,
      ← Finset.sum_fiberwise Finset.univ N.odOf
        (fun p ↦ if N.linkToArrow ℓ ∈ (N.walkOf p).arrows then fP p else 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_filter, TrafficNetwork.pathsForOD_def]
  rw [hpart, Finset.sum_filter, fttLinkFlow_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [TrafficNetwork.pathLinkMatrix_apply]
  split_ifs <;> simp

/-- All-arrows link-flow equivalence: when `L = Σ u v, Q u v` and `N.linkToArrow = id`,
`fttLinkFlow` agrees on every arrow `e : Q u v` with `TauCeti.totalArcFlow` of
`TauCeti.pathFlowToArc (inducedSimplePathFlow N fP)`. -/
theorem fttLinkFlow_allArrows_eq_totalArcFlow [Finite V] [DecidableEq V]
    [∀ u v, Finite (Q u v)] [∀ u v, DecidableEq (Q u v)]
    [Fintype ι] [DecidableEq ι] [Fintype P]
    (N : TrafficNetwork V Q ι P (Σ u v, Q u v)) (hL : N.linkToArrow = id)
    (fP : P → ℝ) {u v : V} (e : Q u v) :
    fttLinkFlow N.pathLinkMatrix fP ⟨u, v, e⟩ =
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc (inducedSimplePathFlow N fP)) e := by
  have h := fttLinkFlow_eq_totalArcFlow_linkToArrow N fP ⟨u, v, e⟩
  rw [hL] at h
  exact h

/-- Link-flow equivalence under any injective path embedding `N.sigmaSimplePath`: for any
`SimplePath` flow `x` matching `fP` on indexed paths and vanishing off `N.sigmaSimplePath`,
`fttLinkFlow` equals `TauCeti.totalArcFlow (TauCeti.pathFlowToArc x)`. -/
theorem fttLinkFlow_allArrows_eq_totalArcFlow_of_injective [Finite V] [DecidableEq V]
    [∀ u v, Finite (Q u v)] [∀ u v, DecidableEq (Q u v)]
    [Fintype ι] [Fintype P]
    (N : TrafficNetwork V Q ι P (Σ u v, Q u v)) (hL : N.linkToArrow = id)
    (hinj : Function.Injective N.sigmaSimplePath) (fP : P → ℝ)
    (x : ∀ k, TauCeti.SimplePath Q (N.s k) (N.t k) → ℝ)
    (hx_mem : ∀ p : P, x (N.odOf p) (N.simplePath p) = fP p)
    (hx_zero : ∀ k q, (∀ p : P, N.sigmaSimplePath p ≠ ⟨k, q⟩) → x k q = 0)
    {u v : V} (e : Q u v) :
    fttLinkFlow N.pathLinkMatrix fP ⟨u, v, e⟩ =
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc x) e := by
  classical
  have hind : inducedSimplePathFlow N fP = x := by
    funext k q
    by_cases hex : ∃ p : P, N.sigmaSimplePath p = ⟨k, q⟩
    · obtain ⟨p, hp⟩ := hex
      have hp1 : N.odOf p = k := congrArg Sigma.fst hp
      subst hp1
      have hp2 : q = N.simplePath p := ((sigmaSimplePath_eq_iff N rfl q).mp hp)
      subst hp2
      rw [inducedSimplePathFlow_apply_of_injective N hinj fP p, hx_mem p]
    · push Not at hex
      rw [inducedSimplePathFlow_def]
      refine (Finset.sum_eq_zero fun p _ ↦ ?_).trans (hx_zero k q hex).symm
      split_ifs with h
      · exact absurd h (hex p)
      · rfl
  rw [← hind]
  exact fttLinkFlow_allArrows_eq_totalArcFlow N hL fP e

/-- Canonical link-flow equivalence on `TrafficNetwork.canonical s t`: when
`P = Σ k, TauCeti.SimplePath Q (s k) (t k)` and `L = Σ u v, Q u v`, `fttLinkFlow` equals
`TauCeti.totalArcFlow (TauCeti.pathFlowToArc (fun k q ↦ fP ⟨k, q⟩))`. -/
theorem fttLinkFlow_canonical_eq_totalArcFlow [Finite V] [DecidableEq V]
    [∀ u v, Finite (Q u v)] [∀ u v, DecidableEq (Q u v)] [Fintype ι]
    (s t : ι → V) [∀ k, Fintype (TauCeti.SimplePath Q (s k) (t k))]
    (fP : (Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) → ℝ) {u v : V} (e : Q u v) :
    fttLinkFlow (TrafficNetwork.canonical (Q := Q) s t).pathLinkMatrix fP ⟨u, v, e⟩ =
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc (fun k q ↦ fP ⟨k, q⟩)) e := by
  classical
  have h := fttLinkFlow_allArrows_eq_totalArcFlow
    (TrafficNetwork.canonical (Q := Q) s t) rfl fP e
  have hind : inducedSimplePathFlow (TrafficNetwork.canonical (Q := Q) s t) fP =
      fun k q ↦ fP ⟨k, q⟩ := by
    funext k q
    exact inducedSimplePathFlow_canonical s t fP k q
  rwa [hind] at h

private lemma sum_toFinset_eq_map_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ {l : List α}, l.Nodup → ∑ a ∈ l.toFinset, f a = (l.map f).sum
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1), List.map_cons,
      List.sum_cons, sum_toFinset_eq_map_sum f h.2]

/-- When all arrows of path `p` are monitored links (`a ∈ Set.range N.linkToArrow`) and `tL` agrees
with an arrow cost `c : TauCeti.Assignment Q ℝ`, `fttPathTime` equals `TauCeti.walkCost`. -/
theorem fttPathTime_eq_walkCost_of_subset_range [DecidableEq V]
    [∀ u v, DecidableEq (Q u v)] [Fintype L]
    (N : TrafficNetwork V Q ι P L) (c : TauCeti.Assignment Q ℝ) (tL : L → ℝ)
    (htL : ∀ ℓ : L, tL ℓ = c (N.linkToArrow ℓ).2.2) (p : P)
    (hcov : ∀ a ∈ (N.walkOf p).arrows, a ∈ Set.range N.linkToArrow) :
    fttPathTime N.pathLinkMatrix tL p = TauCeti.walkCost c (N.walkOf p) := by
  classical
  have hnodup : (N.walkOf p).arrows.Nodup := (N.isPath p).nodup_arrows
  rw [fttPathTime_apply, TauCeti.walkCost_def]
  have hLHS : (∑ ℓ : L, N.pathLinkMatrix p ℓ * tL ℓ) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ N.linkToArrow ℓ ∈ (N.walkOf p).arrows),
        c (N.linkToArrow ℓ).2.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [TrafficNetwork.pathLinkMatrix_apply, htL ℓ]
    split_ifs <;> simp
  rw [hLHS]
  have himg : Finset.image N.linkToArrow
      (Finset.univ.filter (fun ℓ ↦ N.linkToArrow ℓ ∈ (N.walkOf p).arrows)) =
      (N.walkOf p).arrows.toFinset := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact hℓ
    · intro ha
      obtain ⟨ℓ, rfl⟩ := hcov a ha
      exact ⟨ℓ, ha, rfl⟩
  have hsum_img :
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ N.linkToArrow ℓ ∈ (N.walkOf p).arrows),
        c (N.linkToArrow ℓ).2.2) =
      ∑ a ∈ (N.walkOf p).arrows.toFinset, c a.2.2 := by
    rw [← himg, Finset.sum_image]
    intro ℓ₁ _ ℓ₂ _ h
    exact N.linkToArrow_injective h
  rw [hsum_img]
  exact sum_toFinset_eq_map_sum (fun a ↦ c a.2.2) hnodup

/-- All-arrows path-time equivalence: when `L = Σ u v, Q u v` and `N.linkToArrow = id`,
`fttPathTime` equals `TauCeti.walkCost` for every path `p : P`. -/
theorem fttPathTime_allArrows_eq_walkCost [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (N : TrafficNetwork V Q ι P (Σ u v, Q u v)) (hL : N.linkToArrow = id)
    (tL : (Σ u v, Q u v) → ℝ) (p : P) :
    fttPathTime N.pathLinkMatrix tL p =
      TauCeti.walkCost (fun _ _ e ↦ tL ⟨_, _, e⟩) (N.walkOf p) := by
  refine fttPathTime_eq_walkCost_of_subset_range N (fun _ _ e ↦ tL ⟨_, _, e⟩) tL
    (fun ℓ ↦ by rw [hL]; rfl) p (fun a _ ↦ ⟨a, by rw [hL]; rfl⟩)

/-- Canonical path-time equivalence on `TrafficNetwork.canonical s t`. -/
theorem fttPathTime_canonical_eq_walkCost [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (s t : ι → V) (tL : (Σ u v, Q u v) → ℝ)
    (p : Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) :
    fttPathTime (TrafficNetwork.canonical (Q := Q) s t).pathLinkMatrix tL p =
      TauCeti.walkCost (fun _ _ e ↦ tL ⟨_, _, e⟩) p.2.1 :=
  fttPathTime_allArrows_eq_walkCost (TrafficNetwork.canonical (Q := Q) s t) rfl tL p

/-- **Link-Based Node Flow Conservation (Simple-Path Form).**
Derived from `TauCeti.excessAt_pathFlowToArc`, any commodity simple-path flow `x` realizing
demand `fOD k` between distinct origin `s k` and destination `t k` induces a commodity arc flow
`f_k = TauCeti.pathFlowToArc x k` whose net outflow minus inflow equals `fOD k` at `s k`,
`-fOD k` at `t k`, and `0` at every intermediate vertex. -/
theorem nodeFlowConservation_pathFlowToArc [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {s t : ι → V}
    (x : ∀ k, TauCeti.SimplePath Q (s k) (t k) → ℝ) (fOD : ι → ℝ) {k : ι}
    (hconserve : ∑ q ∈ TauCeti.simplePathFinset Q (s k) (t k), x k q = fOD k)
    (hst : s k ≠ t k) (v : V) :
    TauCeti.outflowAt (TauCeti.pathFlowToArc x k) v -
        TauCeti.inflowAt (TauCeti.pathFlowToArc x k) v =
      if v = s k then fOD k else if v = t k then -fOD k else 0 := by
  have hex : TauCeti.excessAt (TauCeti.pathFlowToArc x k) v =
      (if v = t k then fOD k else 0) - (if v = s k then fOD k else 0) := by
    rw [TauCeti.excessAt_pathFlowToArc, hconserve]
  rw [TauCeti.excessAt_eq_inflowAt_sub_outflowAt] at hex
  have hneg : TauCeti.outflowAt (TauCeti.pathFlowToArc x k) v -
      TauCeti.inflowAt (TauCeti.pathFlowToArc x k) v =
      -((if v = t k then fOD k else 0) - (if v = s k then fOD k else 0)) := by
    linarith
  rw [hneg]
  by_cases hvs : v = s k
  · subst hvs
    simp [hst]
  · by_cases hvt : v = t k
    · subst hvt
      simp [hst.symm]
    · simp [hvs, hvt]

/-- **Link-Based Node Flow Conservation (Indexed-Path Form).**
For nonnegative path flows `fP` on `N` satisfying `∑_{p ∈ P_k} f_p = f_{od}` with distinct
origin and destination `N.s k ≠ N.t k`, the induced commodity arc flow `commodityArcFlow N fP k`
is nonnegative and satisfies node flow conservation at every vertex `v`. -/
theorem nodeFlowConservation_commodityArcFlow [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [Fintype P] [DecidableEq ι]
    (N : TrafficNetwork V Q ι P L) (fP : P → ℝ) (fOD : ι → ℝ) {k : ι}
    (hnonneg : ∀ p : P, N.odOf p = k → 0 ≤ fP p)
    (hconserve : ∑ p ∈ N.pathsForOD k, fP p = fOD k)
    (hst : N.s k ≠ N.t k) (v : V) :
    0 ≤ commodityArcFlow N fP k ∧
      TauCeti.outflowAt (commodityArcFlow N fP k) v -
          TauCeti.inflowAt (commodityArcFlow N fP k) v =
        if v = N.s k then fOD k else if v = N.t k then -fOD k else 0 := by
  refine ⟨commodityArcFlow_nonneg N hnonneg, ?_⟩
  rw [commodityArcFlow_def]
  exact nodeFlowConservation_pathFlowToArc (inducedSimplePathFlow N fP) fOD
    ((sum_inducedSimplePathFlow_eq N fP k).trans hconserve) hst v

/-- Link-based node flow conservation specialized to FTT path flows `fP = fttPathFlow B fOD`
under `IsODPathProb N.odOf B` and nonnegative OD demand `0 ≤ fOD k`. -/
theorem nodeFlowConservation_fttPathFlow [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [Fintype ι] [DecidableEq ι] [Fintype P]
    (N : TrafficNetwork V Q ι P L) {B : Matrix ι P ℝ} (hB : IsODPathProb N.odOf B)
    (fOD : ι → ℝ) {k : ι} (hfOD : 0 ≤ fOD k) (hact : ∃ p : P, N.odOf p = k)
    (hst : N.s k ≠ N.t k) (v : V) :
    0 ≤ commodityArcFlow N (fttPathFlow B fOD) k ∧
      TauCeti.outflowAt (commodityArcFlow N (fttPathFlow B fOD) k) v -
          TauCeti.inflowAt (commodityArcFlow N (fttPathFlow B fOD) k) v =
        if v = N.s k then fOD k else if v = N.t k then -fOD k else 0 := by
  refine nodeFlowConservation_commodityArcFlow N (fttPathFlow B fOD) fOD ?_ ?_ hst v
  · intro p hp
    rw [fttPathFlow_apply_of_isODPathProb hB fOD p, hp]
    exact mul_nonneg (hp ▸ hB.nonneg k p) hfOD
  · rw [TrafficNetwork.pathsForOD_def]
    exact sum_fttPathFlow_eq_of_isODPathProb hB fOD hact

/-- Summing `commodityArcFlow N fP k` over all OD pairs `k` yields the aggregate FTT link flow
vector when `L = Σ u v, Q u v` and `N.linkToArrow = id`. -/
theorem totalArcFlow_commodityArcFlow_eq_fttLinkFlow [Finite V] [DecidableEq V]
    [∀ u v, Finite (Q u v)] [∀ u v, DecidableEq (Q u v)]
    [Fintype ι] [DecidableEq ι] [Fintype P]
    (N : TrafficNetwork V Q ι P (Σ u v, Q u v)) (hL : N.linkToArrow = id)
    (fP : P → ℝ) {u v : V} (e : Q u v) :
    TauCeti.totalArcFlow (commodityArcFlow N fP) e =
      fttLinkFlow N.pathLinkMatrix fP ⟨u, v, e⟩ :=
  (fttLinkFlow_allArrows_eq_totalArcFlow N hL fP e).symm

/-- **Converse Arc-to-Path Decomposition.** Any nonnegative multi-commodity arc flow `f`
satisfying link-based node flow conservation for nonnegative OD demands `fOD k ≥ 0` admits a
nonnegative simple-path flow realizing every OD demand `fOD k`, bounded arrowwise by `f`, and
leaving a circulation residual. -/
theorem exists_pathFlow_of_linkBasedConservation [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {s t : ι → V} {fOD : ι → ℝ} {f : ι → TauCeti.Assignment Q ℝ}
    (hf : ∀ k, 0 ≤ f k) (hfOD : ∀ k, 0 ≤ fOD k)
    (hcons : ∀ k v,
      TauCeti.outflowAt (f k) v - TauCeti.inflowAt (f k) v =
        if v = s k then fOD k else if v = t k then -fOD k else 0) :
    ∃ x : ∀ k, TauCeti.SimplePath Q (s k) (t k) → ℝ,
      (∀ k q, 0 ≤ x k q) ∧
      (∀ k, ∑ q ∈ TauCeti.simplePathFinset Q (s k) (t k), x k q = fOD k) ∧
      (∀ k, TauCeti.pathFlowToArc x k ≤ f k) ∧
      (∀ k, TauCeti.IsCirculation (f k - TauCeti.pathFlowToArc x k)) := by
  refine TauCeti.exists_pathFlow_of_arcFlow hf hfOD fun k v ↦ ?_
  rw [TauCeti.excessAt_eq_inflowAt_sub_outflowAt]
  have hk := hcons k v
  by_cases hst : s k = t k
  · have hsum0 : ∑ w : V, (TauCeti.outflowAt (f k) w - TauCeti.inflowAt (f k) w) = 0 := by
      simp_rw [← neg_sub (TauCeti.inflowAt (f k) _), ← TauCeti.excessAt_eq_inflowAt_sub_outflowAt,
        Finset.sum_neg_distrib, TauCeti.sum_excessAt, neg_zero]
    have hsum_eq : ∑ w : V, (TauCeti.outflowAt (f k) w - TauCeti.inflowAt (f k) w) = fOD k := by
      have hterm : ∀ w : V, TauCeti.outflowAt (f k) w - TauCeti.inflowAt (f k) w =
          if w = t k then fOD k else 0 := fun w ↦ by
        rw [hcons k w, hst]
        by_cases hw : w = t k <;> simp [hw]
      simp [hterm]
    have hf0 : fOD k = 0 := (hsum0.symm.trans hsum_eq).symm
    by_cases hvs : v = s k
    · subst hvs
      simp [hf0] at hk ⊢
      linarith
    · simp [hst, hf0] at hk ⊢
      linarith
  · by_cases hvs : v = s k
    · subst hvs
      simp only [↓reduceIte, hst] at hk ⊢
      linarith
    · by_cases hvt : v = t k
      · subst hvt
        simp only [hvs, ↓reduceIte] at hk ⊢
        linarith
      · simp only [hvs, hvt, ↓reduceIte] at hk ⊢
        linarith

end TauCetiBridge

/-! ### Section 2.5 Worked Example (Tables 2–4, `main.tex` lines 481–644) -/

section WorkedExample

/-- Directed edges of the 6-vertex transportation network (nodes 1..6 indexed as `0..5 : Fin 6`):
`0→4` (link a), `1→4`, `4→5` (link b), `5→2`, `5→3`, and `1→3` (link c). -/
abbrev exampleHom (u v : Fin 6) : Type :=
  PLift ((u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
    (u = 5 ∧ v = 2) ∨ (u = 5 ∧ v = 3) ∨ (u = 1 ∧ v = 3))

/-- Origins of the four OD pairs `(1,3), (1,4), (2,3), (2,4)` in `Fin 6`. -/
def exampleS : Fin 4 → Fin 6 := ![0, 0, 1, 1]

/-- Destinations of the four OD pairs `(1,3), (1,4), (2,3), (2,4)` in `Fin 6`. -/
def exampleT : Fin 4 → Fin 6 := ![2, 3, 2, 3]

/-- OD-pair index served by each of the five paths `p₁, ..., p₅`. -/
def exampleODOf : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]

/-- Directed walks realizing `p₁: 1-5-6-3`, `p₂: 1-5-6-4`, `p₃: 2-5-6-3`, `p₄: 2-5-6-4`, and
`p₅: 2-4` in `Fin 6`. -/
def exampleWalk :
    ∀ p : Fin 5, TauCeti.ArrowWalk exampleHom (exampleS (exampleODOf p)) (exampleT (exampleODOf p))
  | ⟨0, _⟩ =>
    (((TauCeti.ArrowWalk.nil 0).cons (x := 4) ⟨by decide⟩).cons (x := 5) ⟨by decide⟩).cons
      (x := 2) ⟨by decide⟩
  | ⟨1, _⟩ =>
    (((TauCeti.ArrowWalk.nil 0).cons (x := 4) ⟨by decide⟩).cons (x := 5) ⟨by decide⟩).cons
      (x := 3) ⟨by decide⟩
  | ⟨2, _⟩ =>
    (((TauCeti.ArrowWalk.nil 1).cons (x := 4) ⟨by decide⟩).cons (x := 5) ⟨by decide⟩).cons
      (x := 2) ⟨by decide⟩
  | ⟨3, _⟩ =>
    (((TauCeti.ArrowWalk.nil 1).cons (x := 4) ⟨by decide⟩).cons (x := 5) ⟨by decide⟩).cons
      (x := 3) ⟨by decide⟩
  | ⟨4, _⟩ => (TauCeti.ArrowWalk.nil 1).cons (x := 3) ⟨by decide⟩

/-- Every walk in `exampleWalk` visits no vertex twice (`IsPath`). -/
theorem exampleWalk_isPath (p : Fin 5) : (exampleWalk p).IsPath := by
  fin_cases p <;>
    simp [exampleWalk, exampleS, exampleT, exampleODOf, TauCeti.ArrowWalk.isPath_def]

/-- Injection sending the three monitored links `a (0→4)`, `b (4→5)`, `c (1→3)` into
`Σ u v, exampleHom u v`. -/
def exampleLinkToArrow : Fin 3 → Σ u v, exampleHom u v
  | ⟨0, _⟩ => ⟨0, 4, ⟨by decide⟩⟩
  | ⟨1, _⟩ => ⟨4, 5, ⟨by decide⟩⟩
  | ⟨2, _⟩ => ⟨1, 3, ⟨by decide⟩⟩

/-- Distinct monitored link indices in `exampleLinkToArrow` represent distinct arrows. -/
theorem exampleLinkToArrow_injective : Function.Injective exampleLinkToArrow := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [exampleLinkToArrow]

/-- The worked-example 6-vertex directed network with 4 OD pairs, 5 paths, and 3 monitored
links. -/
def exampleNetwork : TrafficNetwork (Fin 6) exampleHom (Fin 4) (Fin 5) (Fin 3) where
  s := exampleS
  t := exampleT
  odOf := exampleODOf
  walkOf := exampleWalk
  isPath := exampleWalk_isPath
  linkToArrow := exampleLinkToArrow
  linkToArrow_injective := exampleLinkToArrow_injective

/-- Path-to-link incidence matrix `A_{P,L}` in the worked example. -/
def exampleA : Matrix (Fin 5) (Fin 3) ℝ :=
  ![![1, 1, 0],
    ![1, 1, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![0, 0, 1]]

/-- `exampleNetwork.pathLinkMatrix` coincides entrywise with `exampleA`. -/
theorem exampleNetwork_pathLinkMatrix_eq : exampleNetwork.pathLinkMatrix = exampleA := by
  ext p ℓ
  rw [TrafficNetwork.pathLinkMatrix_apply]
  fin_cases p <;> fin_cases ℓ <;>
    simp [exampleNetwork, exampleWalk, exampleS, exampleT, exampleODOf, exampleLinkToArrow,
      exampleA]

/-- OD-to-path probability matrix `B_{OD,P}` in the worked example. -/
def exampleB : Matrix (Fin 4) (Fin 5) ℝ :=
  ![![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 0.3, 0.7]]

/-- The worked-example probability matrix `exampleB` satisfies `IsODPathProb`. -/
theorem exampleB_isODPathProb : IsODPathProb exampleNetwork.odOf exampleB where
  nonneg k p := by
    fin_cases k <;> fin_cases p <;> simp [exampleB] <;> norm_num
  eq_zero_of_ne k p hp := by
    fin_cases k <;> fin_cases p <;> simp [exampleNetwork, exampleODOf, exampleB] at hp ⊢
  sum_eq_one k _ := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    fin_cases k <;> simp [exampleNetwork, exampleODOf, exampleB]; norm_num

/-- Worked-example OD demands `(4000, 1000, 2000, 2000)`. -/
def exampleFOD : Fin 4 → ℝ := ![4000, 1000, 2000, 2000]

/-- Worked-example path flows `(4000, 1000, 2000, 600, 1400)`. -/
def exampleFP : Fin 5 → ℝ := ![4000, 1000, 2000, 600, 1400]

/-- Worked-example link flows `(5000, 7600, 1400)`. -/
def exampleFL : Fin 3 → ℝ := ![5000, 7600, 1400]

/-- Worked-example link travel times `(15, 18, 10)`. -/
def exampleTL : Fin 3 → ℝ := ![15, 18, 10]

/-- Worked-example path travel times `(33, 33, 18, 18, 10)`. -/
def exampleTP : Fin 5 → ℝ := ![33, 33, 18, 18, 10]

/-- Worked-example OD travel times `(33, 33, 18, 12.4)`. -/
def exampleTOD : Fin 4 → ℝ := ![33, 33, 18, 12.4]

theorem exampleODOf_def : exampleODOf = ![0, 1, 2, 3, 3] := rfl

theorem exampleNetwork_odOf : exampleNetwork.odOf = exampleODOf := rfl

theorem exampleA_def :
    exampleA =
      ![![1, 1, 0],
        ![1, 1, 0],
        ![0, 1, 0],
        ![0, 1, 0],
        ![0, 0, 1]] := rfl

theorem exampleB_def :
    exampleB =
      ![![1, 0, 0, 0, 0],
        ![0, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, 0.3, 0.7]] := rfl

theorem exampleFOD_def : exampleFOD = ![4000, 1000, 2000, 2000] := rfl

theorem exampleFP_def : exampleFP = ![4000, 1000, 2000, 600, 1400] := rfl

theorem exampleFL_def : exampleFL = ![5000, 7600, 1400] := rfl

theorem exampleTL_def : exampleTL = ![15, 18, 10] := rfl

theorem exampleTP_def : exampleTP = ![33, 33, 18, 18, 10] := rfl

theorem exampleTOD_def : exampleTOD = ![33, 33, 18, 12.4] := rfl

/-- Verification of forward OD-to-path flow propagation in the worked example. -/
theorem example_fttPathFlow :
    fttPathFlow exampleB exampleFOD = ![4000, 1000, 2000, 600, 1400] := by
  ext p
  rw [fttPathFlow_apply, Fin.sum_univ_four]
  fin_cases p <;> simp [exampleB, exampleFOD] <;> norm_num

/-- Verification of forward path-to-link flow propagation in the worked example. -/
theorem example_fttLinkFlow :
    fttLinkFlow exampleA exampleFP = ![5000, 7600, 1400] := by
  ext ℓ
  rw [fttLinkFlow_apply, Fin.sum_univ_five]
  fin_cases ℓ <;> simp [exampleA, exampleFP] <;> norm_num

/-- Verification of backward link-to-path travel-time propagation in the worked example. -/
theorem example_fttPathTime :
    fttPathTime exampleA ![15, 18, 10] = ![33, 33, 18, 18, 10] := by
  ext p
  rw [fttPathTime_apply, Fin.sum_univ_three]
  fin_cases p <;> simp [exampleA] <;> norm_num

/-- Verification of backward path-to-OD travel-time propagation in the worked example. -/
theorem example_fttODTime :
    fttODTime exampleB ![33, 33, 18, 18, 10] = ![33, 33, 18, 12.4] := by
  ext k
  rw [fttODTime_apply, Fin.sum_univ_five]
  fin_cases k <;> simp [exampleB]; norm_num

/-- End-to-end verification of the FTT forward-backward pipeline on the worked example when the
monitored link performance function evaluates `(5000, 7600, 1400)` to `(15, 18, 10)`. -/
theorem example_fttForwardBackward (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hφ : φ exampleFL = exampleTL) :
    fttForwardBackward exampleNetwork.pathLinkMatrix exampleB φ exampleFOD = exampleTOD := by
  rw [fttForwardBackward_def, exampleNetwork_pathLinkMatrix_eq, example_fttPathFlow]
  have hfl : fttLinkFlow exampleA ![4000, 1000, 2000, 600, 1400] = exampleFL := example_fttLinkFlow
  rw [hfl, hφ]
  have hpt : fttPathTime exampleA exampleTL = exampleTP := example_fttPathTime
  rw [hpt]
  exact example_fttODTime

/-- Weighted-average OD travel-time identity evaluated on the worked example. -/
theorem example_odTravelTime_identity (k : Fin 4) :
    (∑ p ∈ exampleNetwork.pathsForOD k, exampleFP p * exampleTP p) / exampleFOD k =
      exampleTOD k := by
  have hk0 : exampleFOD k ≠ 0 := by fin_cases k <;> simp [exampleFOD]
  have hid := odTravelTime_weighted_avg_eq_fttODTime exampleB_isODPathProb exampleFOD exampleTP hk0
  have hfp : fttPathFlow exampleB exampleFOD = exampleFP := example_fttPathFlow
  have htod : fttODTime exampleB exampleTP = exampleTOD := example_fttODTime
  rw [hfp, htod] at hid
  rw [TrafficNetwork.pathsForOD_def]
  exact hid

/-- Link-based node flow conservation instantiated on the worked example's commodity arc flows
for every OD pair `k : Fin 4` and vertex `v : Fin 6`. -/
theorem example_nodeFlowConservation (k : Fin 4) (v : Fin 6) :
    0 ≤ commodityArcFlow exampleNetwork exampleFP k ∧
      TauCeti.outflowAt (commodityArcFlow exampleNetwork exampleFP k) v -
          TauCeti.inflowAt (commodityArcFlow exampleNetwork exampleFP k) v =
        if v = exampleNetwork.s k then exampleFOD k
        else if v = exampleNetwork.t k then -exampleFOD k else 0 := by
  have hfOD : 0 ≤ exampleFOD k := by fin_cases k <;> simp [exampleFOD]
  have hact : ∃ p : Fin 5, exampleNetwork.odOf p = k := by
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hst : exampleNetwork.s k ≠ exampleNetwork.t k := by
    fin_cases k <;> decide
  have hfp : exampleFP = fttPathFlow exampleB exampleFOD := example_fttPathFlow.symm
  rw [hfp]
  exact nodeFlowConservation_fttPathFlow exampleNetwork exampleB_isODPathProb exampleFOD hfOD hact
    hst v

/-- Counterexample on the worked network showing that `b_{od,p} f_p = f_{od}` fails at OD pair
`(2,4)` and path `p₄`, where `0.3 * 600 = 180 ≠ 2000`. -/
theorem example_scalarProduct_ne_demand : exampleB 3 3 * exampleFP 3 ≠ exampleFOD 3 := by
  simp [exampleB, exampleFP, exampleFOD]
  norm_num

/-- Counterexample on the worked network showing that summing `b_{od,p} f_p` over all paths
serving OD pair `(2,4)` fails to equal `f_{od}`, since
`0.3 * 600 + 0.7 * 1400 = 1160 ≠ 2000`. -/
theorem sum_pathsForOD_exampleB_mul_exampleFP_ne_demand :
    ∑ p ∈ exampleNetwork.pathsForOD 3, exampleB 3 p * exampleFP p ≠ exampleFOD 3 := by
  rw [TrafficNetwork.pathsForOD_def, Finset.sum_filter, Fin.sum_univ_five]
  simp [exampleNetwork, exampleODOf, exampleB, exampleFP, exampleFOD]
  norm_num

end WorkedExample

end Papers.arxiv_2507_02961
