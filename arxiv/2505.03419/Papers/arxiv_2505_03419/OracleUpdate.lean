module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Awofeso, Patrick Greaves, Oded
   Lachish, Felix Reidl, "A practical algorithm for 2-admissibility", arXiv:2505.03419 (v2),
   https://arxiv.org/abs/2505.03419. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03419.MeasuresAndErrata
public import Papers.arxiv_2505_03419.Augmenting

/-!
# Oracle Initialisation, Update Procedure, and Invariant Maintenance

This module formalizes the Oracle initialisation, candidate-extraction operation, four-loop
`Update` procedure, work-accounting functionals, and invariant-preservation theorems for
`arXiv:2505.03419v2` (*A practical algorithm for 2-admissibility*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_03419.initOracle`, `Papers.arxiv_2505_03419.returnVertex`
- `Papers.arxiv_2505_03419.updateLoop1`, `Papers.arxiv_2505_03419.updateLoop2`,
  `Papers.arxiv_2505_03419.updateLoop3`, `Papers.arxiv_2505_03419.updateLoop4`,
  `Papers.arxiv_2505_03419.oracleUpdate`
- `Papers.arxiv_2505_03419.updateOwnWork`, `Papers.arxiv_2505_03419.updateAugmentingTargets`,
  `Papers.arxiv_2505_03419.updateAugmentingWork`, `Papers.arxiv_2505_03419.updateTotalWork`
- `Papers.arxiv_2505_03419.claim_unchanged_matching_maximal`,
  `Papers.arxiv_2505_03419.claim_mem_rightVerts_of_mem_matching`,
  `Papers.arxiv_2505_03419.claim_down_by_one`
- `Papers.arxiv_2505_03419.lemma_update_init`, `Papers.arxiv_2505_03419.lemma_update_step`
- `Papers.arxiv_2505_03419.right_nL_le_step`, `Papers.arxiv_2505_03419.updateOwnWork_le`,
  `Papers.arxiv_2505_03419.augmentingCalledInUpdate_spec`

## Source correspondence

- Subsection *The Oracle* (`main.tex` lines 699–706): `initOracle` and `returnVertex`.
- Algorithm `Update` (`\label{alg:Update}`, `main.tex` lines 727–783): `updateLoop1`–`updateLoop4`,
  `updateCheck2`, `loop3Outer`, `updateCheck`, `augmentingCalledInUpdate`, and `oracleUpdate`.
- Lemma 6 (`\label{lemma:Update}`, `main.tex` lines 791–874) and internal claims (`main.tex`
  lines 809–811, 830–833, `\label{claim:down-by-one}` lines 853–855): `lemma_update_init`,
  `claim_unchanged_matching_maximal`, `claim_mem_rightVerts_of_mem_matching`, `claim_down_by_one`,
  and `lemma_update_step`.
- Step-level work and call invariants for Lemmas 7–9 (`main.tex` lines 935–981, 1031–1078):
  `updateOwnWork`, `updateAugmentingTargets`, `updateAugmentingWork`, `updateTotalWork`,
  `right_nL_le_step`, `updateOwnWork_le`, and `augmentingCalledInUpdate_spec`.
-/

public section

namespace Papers.arxiv_2505_03419

open SimpleGraph Finset

/-! ### 1. Oracle Initialisation and Vertex Extraction -/

section InitAndReturn
section InitDefs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)

/-- Initialises the Oracle state on graph `G` with parameter `p`: `L = univ`, `R = ∅`,
`candidates` consists of vertices of degree at most `p`, `nL` caches `G.neighborFinset`, and
`nR` and `matching` are everywhere empty. -/
def initOracle : OracleState V :=
  { L := Finset.univ, R := ∅, candidates := Finset.univ.filter fun v ↦ G.degree v ≤ p,
    nL := fun v ↦ G.neighborFinset v, nR := fun _ ↦ ∅, matching := fun _ ↦ ∅ }

theorem initOracle_def : initOracle G p =
    { L := Finset.univ, R := ∅, candidates := Finset.univ.filter fun v ↦ G.degree v ≤ p,
      nL := fun v ↦ G.neighborFinset v, nR := fun _ ↦ ∅, matching := fun _ ↦ ∅ } := by rfl
@[simp] theorem initOracle_L : (initOracle G p).L = Finset.univ := by rfl
@[simp] theorem initOracle_R : (initOracle G p).R = ∅ := by rfl
@[simp] theorem initOracle_candidates :
    (initOracle G p).candidates = Finset.univ.filter fun v ↦ G.degree v ≤ p := by rfl
@[simp] theorem initOracle_nL (w : V) : (initOracle G p).nL w = G.neighborFinset w := by rfl
@[simp] theorem initOracle_nR (w : V) : (initOracle G p).nR w = ∅ := by rfl
@[simp] theorem initOracle_matching (w : V) : (initOracle G p).matching w = ∅ := by rfl
end InitDefs

/-- Returns `some v` for a chosen vertex `v ∈ st.candidates` if `st.candidates` is nonempty,
and `none` otherwise. -/
noncomputable def returnVertex {V : Type*} (st : OracleState V) : Option V :=
  if h : st.candidates.Nonempty then some (Classical.choose h) else none

theorem returnVertex_def {V : Type*} (st : OracleState V) : returnVertex st =
    if h : st.candidates.Nonempty then some (Classical.choose h) else none := by rfl

@[simp] theorem returnVertex_eq_none_iff {V : Type*} {st : OracleState V} :
    returnVertex st = none ↔ st.candidates = ∅ := by
  rw [returnVertex_def]; by_cases h : st.candidates.Nonempty
  · simp [h, h.ne_empty]
  · rw [not_nonempty_iff_eq_empty] at h; simp [h]

@[simp] theorem returnVertex_isSome_iff {V : Type*} {st : OracleState V} :
    (returnVertex st).isSome ↔ st.candidates.Nonempty := by
  rw [Option.isSome_iff_ne_none, nonempty_iff_ne_empty, ne_eq, ne_eq, returnVertex_eq_none_iff]

/-- Any vertex returned by `returnVertex` belongs to `st.candidates`. -/
theorem returnVertex_mem_candidates {V : Type*} {st : OracleState V} {v : V}
    (h : returnVertex st = some v) : v ∈ st.candidates := by
  rw [returnVertex_def] at h; by_cases hne : st.candidates.Nonempty
  · simp only [hne, ↓reduceDIte, Option.some.injEq] at h; exact h ▸ Classical.choose_spec hne
  · simp [hne] at h
end InitAndReturn

/-! ### 2. Algorithm `Update`: Four-Stage State Transitions -/

section UpdateAlgorithm
variable {V : Type*} [Fintype V] [DecidableEq V]

section ExplicitUpdateDefs
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- First loop of `Update`: moves `v` from `L` to `R`, erases `v` from `candidates`, and updates
the cached left and right neighborhoods of every neighbor of `v`. -/
def updateLoop1 (st : OracleState V) (v : V) : OracleState V :=
  { L := st.L.erase v, R := insert v st.R, candidates := st.candidates.erase v,
    nL := fun u ↦ if u ∈ G.neighborFinset v then (st.nL u).erase v else st.nL u,
    nR := fun u ↦ if u ∈ G.neighborFinset v then insert v (st.nR u) else st.nR u,
    matching := st.matching }

theorem updateLoop1_def (st : OracleState V) (v : V) : updateLoop1 G st v =
    { L := st.L.erase v, R := insert v st.R, candidates := st.candidates.erase v,
      nL := fun u ↦ if u ∈ G.neighborFinset v then (st.nL u).erase v else st.nL u,
      nR := fun u ↦ if u ∈ G.neighborFinset v then insert v (st.nR u) else st.nR u,
      matching := st.matching } := by rfl

/-- Second loop of `Update`: for each `u` in the updated left neighborhood of `v`, inserts at most
one new matching pair `(v, w)` with `w` chosen outside `(matching u).leftVerts ∪ nL u ∪ {u}`. -/
noncomputable def updateLoop2 (st : OracleState V) (v : V) : OracleState V :=
  let st1 := updateLoop1 G st v
  { st1 with matching := fun u ↦ if u ∈ st1.nL v then
      let elig := st1.nL v \ ((st1.matching u).leftVerts ∪ st1.nL u ∪ {u})
      if h : elig.Nonempty then (st1.matching u).insertPair v (Classical.choose h)
      else st1.matching u else st1.matching u }

theorem updateLoop2_def (st : OracleState V) (v : V) : updateLoop2 G st v =
    let st1 := updateLoop1 G st v
    { st1 with matching := fun u ↦ if u ∈ st1.nL v then
        let elig := st1.nL v \ ((st1.matching u).leftVerts ∪ st1.nL u ∪ {u})
        if h : elig.Nonempty then (st1.matching u).insertPair v (Classical.choose h)
        else st1.matching u else st1.matching u } := by rfl

/-- Vertices added to `Check` during the second loop of `Update`. -/
def updateCheck2 (st : OracleState V) (v : V) : Finset V := (updateLoop1 G st v).nL v
theorem updateCheck2_def (st : OracleState V) (v : V) :
    updateCheck2 G st v = (updateLoop1 G st v).nL v := by rfl

/-- Outer iteration domain `((matching v).rightVerts.biUnion nL).erase v` of Loop 3. -/
noncomputable def loop3Outer (st : OracleState V) (v : V) : Finset V :=
  ((((updateLoop2 G st v).matching v).rightVerts).biUnion
    fun x ↦ (updateLoop2 G st v).nL x).erase v

theorem loop3Outer_def (st : OracleState V) (v : V) : loop3Outer G st v =
    ((((updateLoop2 G st v).matching v).rightVerts).biUnion
      fun x ↦ (updateLoop2 G st v).nL x).erase v := by rfl

/-- Third loop of `Update`: for each `u ∈ loop3Outer G st v` whose matching uses `v` on the left,
erases `(z, v)` and restores maximality at `z` when an eligible partner in `nL z` exists. -/
noncomputable def updateLoop3 (st : OracleState V) (v : V) : OracleState V :=
  let st2 := updateLoop2 G st v
  { st2 with matching := fun u ↦
      if hu : u ∈ loop3Outer G st v ∧ v ∈ (st2.matching u).leftVerts then
        let z := Classical.choose (BipartiteMatching.mem_leftVerts_iff.mp hu.2)
        let Mu' := (st2.matching u).eraseLeft v
        let elig := st2.nL z \ (st2.nL u ∪ (st2.matching u).leftVerts ∪ {u})
        if h : elig.Nonempty then Mu'.insertPair z (Classical.choose h) else Mu'
      else st2.matching u }

theorem updateLoop3_def (st : OracleState V) (v : V) : updateLoop3 G st v =
    let st2 := updateLoop2 G st v
    { st2 with matching := fun u ↦
        if hu : u ∈ loop3Outer G st v ∧ v ∈ (st2.matching u).leftVerts then
          let z := Classical.choose (BipartiteMatching.mem_leftVerts_iff.mp hu.2)
          let Mu' := (st2.matching u).eraseLeft v
          let elig := st2.nL z \ (st2.nL u ∪ (st2.matching u).leftVerts ∪ {u})
          if h : elig.Nonempty then Mu'.insertPair z (Classical.choose h) else Mu'
        else st2.matching u } := by rfl

/-- Combined set `Check` of vertices inspected in the fourth loop of `Update`. -/
noncomputable def updateCheck (st : OracleState V) (v : V) : Finset V :=
  updateCheck2 G st v ∪
    (loop3Outer G st v).filter fun u ↦ v ∈ ((updateLoop2 G st v).matching u).leftVerts

theorem updateCheck_def (st : OracleState V) (v : V) : updateCheck G st v =
    updateCheck2 G st v ∪
      (loop3Outer G st v).filter fun u ↦ v ∈ ((updateLoop2 G st v).matching u).leftVerts := by rfl

/-- Predicate recording whether the fourth loop of `Update` invokes `augmenting` on vertex `u`. -/
def augmentingCalledInUpdate (p : ℕ) (st : OracleState V) (v u : V) : Prop :=
  let st3 := updateLoop3 G st v
  u ∈ updateCheck G st v ∧ (st3.matching u).size + #(st3.nL u) = p ∧ u ∉ st3.candidates

theorem augmentingCalledInUpdate_def (p : ℕ) (st : OracleState V) (v u : V) :
    augmentingCalledInUpdate G p st v u = (u ∈ updateCheck G st v ∧
      ((updateLoop3 G st v).matching u).size + #((updateLoop3 G st v).nL u) = p ∧
      u ∉ (updateLoop3 G st v).candidates) := by rfl

noncomputable instance instDecidableAugmentingCalledInUpdate (p : ℕ) (st : OracleState V)
    (v u : V) : Decidable (augmentingCalledInUpdate G p st v u) := by
  rw [augmentingCalledInUpdate_def]; infer_instance

/-- Finite set of vertices `u ∈ updateCheck G st v` on which `augmenting` is invoked. -/
noncomputable def updateAugmentingTargets (p : ℕ) (st : OracleState V) (v : V) : Finset V :=
  (updateCheck G st v).filter fun u ↦
    ((updateLoop3 G st v).matching u).size + #((updateLoop3 G st v).nL u) = p ∧
      u ∉ (updateLoop3 G st v).candidates

theorem updateAugmentingTargets_def (p : ℕ) (st : OracleState V) (v : V) :
    updateAugmentingTargets G p st v = (updateCheck G st v).filter fun u ↦
      ((updateLoop3 G st v).matching u).size + #((updateLoop3 G st v).nL u) = p ∧
      u ∉ (updateLoop3 G st v).candidates := by rfl

/-- Fourth loop of `Update`: invokes `augmenting` on every target `u`, updating `matching u` and
inserting `u` into `candidates` when `augmenting` returns `false`. -/
noncomputable def updateLoop4 (p : ℕ) (st : OracleState V) (v : V) : OracleState V :=
  let st3 := updateLoop3 G st v
  { st3 with
    candidates := st3.candidates ∪ (updateAugmentingTargets G p st v).filter fun u ↦
      (augmenting G st3.L u (st3.matching u)).1 = false
    matching := fun u ↦ if augmentingCalledInUpdate G p st v u then
      (augmenting G st3.L u (st3.matching u)).2 else st3.matching u }

theorem updateLoop4_def (p : ℕ) (st : OracleState V) (v : V) : updateLoop4 G p st v =
    let st3 := updateLoop3 G st v
    { st3 with
      candidates := st3.candidates ∪ (updateAugmentingTargets G p st v).filter fun u ↦
        (augmenting G st3.L u (st3.matching u)).1 = false
      matching := fun u ↦ if augmentingCalledInUpdate G p st v u then
        (augmenting G st3.L u (st3.matching u)).2 else st3.matching u } := by rfl

/-- Full `Update` transition moving `v` from `L` to `R`: runs Loops 1–4 and clears `matching v`. -/
noncomputable def oracleUpdate (p : ℕ) (st : OracleState V) (v : V) : OracleState V :=
  let st4 := updateLoop4 G p st v
  { st4 with matching := Function.update st4.matching v ∅ }

theorem oracleUpdate_def (p : ℕ) (st : OracleState V) (v : V) : oracleUpdate G p st v =
    let st4 := updateLoop4 G p st v
    { st4 with matching := Function.update st4.matching v ∅ } := by rfl
end ExplicitUpdateDefs

section ImplicitUpdateAPI
variable {G : SimpleGraph V} [DecidableRel G.Adj]

section ProjSimp
variable (p : ℕ) (st : OracleState V) (v u : V)
@[simp] theorem updateLoop1_L : (updateLoop1 G st v).L = st.L.erase v := by rfl
@[simp] theorem updateLoop1_R : (updateLoop1 G st v).R = insert v st.R := by rfl
@[simp] theorem updateLoop1_candidates :
    (updateLoop1 G st v).candidates = st.candidates.erase v := by rfl
theorem updateLoop1_nL : (updateLoop1 G st v).nL u =
    if u ∈ G.neighborFinset v then (st.nL u).erase v else st.nL u := by rfl
theorem updateLoop1_nR : (updateLoop1 G st v).nR u =
    if u ∈ G.neighborFinset v then insert v (st.nR u) else st.nR u := by rfl
@[simp] theorem updateLoop1_matching : (updateLoop1 G st v).matching u = st.matching u := by rfl
@[simp] theorem updateLoop2_L : (updateLoop2 G st v).L = st.L.erase v := by rfl
@[simp] theorem updateLoop2_R : (updateLoop2 G st v).R = insert v st.R := by rfl
@[simp] theorem updateLoop2_candidates :
    (updateLoop2 G st v).candidates = st.candidates.erase v := by rfl
@[simp] theorem updateLoop2_nL : (updateLoop2 G st v).nL u = (updateLoop1 G st v).nL u := by rfl
@[simp] theorem updateLoop2_nR : (updateLoop2 G st v).nR u = (updateLoop1 G st v).nR u := by rfl
@[simp] theorem updateLoop3_L : (updateLoop3 G st v).L = st.L.erase v := by rfl
@[simp] theorem updateLoop3_R : (updateLoop3 G st v).R = insert v st.R := by rfl
@[simp] theorem updateLoop3_candidates :
    (updateLoop3 G st v).candidates = st.candidates.erase v := by rfl
@[simp] theorem updateLoop3_nL : (updateLoop3 G st v).nL u = (updateLoop1 G st v).nL u := by rfl
@[simp] theorem updateLoop3_nR : (updateLoop3 G st v).nR u = (updateLoop1 G st v).nR u := by rfl
@[simp] theorem updateLoop4_L : (updateLoop4 G p st v).L = st.L.erase v := by rfl
@[simp] theorem updateLoop4_R : (updateLoop4 G p st v).R = insert v st.R := by rfl
@[simp] theorem updateLoop4_nL : (updateLoop4 G p st v).nL u = (updateLoop1 G st v).nL u := by rfl
@[simp] theorem updateLoop4_nR : (updateLoop4 G p st v).nR u = (updateLoop1 G st v).nR u := by rfl
theorem updateLoop4_matching : (updateLoop4 G p st v).matching u =
    if augmentingCalledInUpdate G p st v u then
      (augmenting G (st.L.erase v) u ((updateLoop3 G st v).matching u)).2
    else (updateLoop3 G st v).matching u := by rfl
@[simp] theorem oracleUpdate_L : (oracleUpdate G p st v).L = st.L.erase v := by rfl
@[simp] theorem oracleUpdate_R : (oracleUpdate G p st v).R = insert v st.R := by rfl
@[simp] theorem oracleUpdate_nL :
    (oracleUpdate G p st v).nL u = (updateLoop1 G st v).nL u := by rfl
@[simp] theorem oracleUpdate_nR :
    (oracleUpdate G p st v).nR u = (updateLoop1 G st v).nR u := by rfl
@[simp] theorem oracleUpdate_candidates :
    (oracleUpdate G p st v).candidates = (updateLoop4 G p st v).candidates := by rfl
@[simp] theorem oracleUpdate_matching_self : (oracleUpdate G p st v).matching v = ∅ := by
  simp [oracleUpdate_def]
end ProjSimp

theorem updateLoop2_matching_of_notMem {st : OracleState V} {v u : V}
    (h : u ∉ (updateLoop1 G st v).nL v) : (updateLoop2 G st v).matching u = st.matching u := by
  rw [updateLoop2_def]; exact ite_eq_right_iff.mpr fun hm ↦ (h hm).elim
@[simp] theorem mem_updateCheck2_iff {st : OracleState V} {v u : V} :
    u ∈ updateCheck2 G st v ↔ u ∈ (updateLoop1 G st v).nL v := Iff.rfl
@[simp] theorem mem_loop3Outer_iff {st : OracleState V} {v u : V} :
    u ∈ loop3Outer G st v ↔ u ≠ v ∧
      ∃ x ∈ ((updateLoop2 G st v).matching v).rightVerts, u ∈ (updateLoop2 G st v).nL x := by
  simp [loop3Outer_def]
theorem updateLoop3_matching_of_not {st : OracleState V} {v u : V}
    (h : ¬ (u ∈ loop3Outer G st v ∧ v ∈ ((updateLoop2 G st v).matching u).leftVerts)) :
    (updateLoop3 G st v).matching u = (updateLoop2 G st v).matching u := by
  rw [updateLoop3_def]; exact dite_eq_right_of_eq_false (eq_false h)
@[simp] theorem mem_updateCheck_iff {st : OracleState V} {v u : V} :
    u ∈ updateCheck G st v ↔ u ∈ updateCheck2 G st v ∨
      (u ∈ loop3Outer G st v ∧ v ∈ ((updateLoop2 G st v).matching u).leftVerts) := by
  simp [updateCheck_def]
@[simp, grind =] theorem augmentingCalledInUpdate_iff {p : ℕ} {st : OracleState V} {v u : V} :
    augmentingCalledInUpdate G p st v u ↔ u ∈ updateCheck G st v ∧
      ((updateLoop3 G st v).matching u).size + #((updateLoop3 G st v).nL u) = p ∧
      u ∉ (updateLoop3 G st v).candidates := Iff.rfl
@[simp, grind =] theorem mem_updateAugmentingTargets_iff {p : ℕ} {st : OracleState V} {v u : V} :
    u ∈ updateAugmentingTargets G p st v ↔ augmentingCalledInUpdate G p st v u := by
  simp [updateAugmentingTargets_def, augmentingCalledInUpdate_iff]
@[simp] theorem mem_updateLoop4_candidates_iff {p : ℕ} {st : OracleState V} {v u : V} :
    u ∈ (updateLoop4 G p st v).candidates ↔ u ∈ st.candidates.erase v ∨
      (augmentingCalledInUpdate G p st v u ∧
        (augmenting G (st.L.erase v) u ((updateLoop3 G st v).matching u)).1 = false) := by
  simp [updateLoop4_def]
theorem updateLoop4_matching_of_pos {p : ℕ} {st : OracleState V} {v u : V}
    (h : augmentingCalledInUpdate G p st v u) : (updateLoop4 G p st v).matching u =
      (augmenting G (st.L.erase v) u ((updateLoop3 G st v).matching u)).2 := by
  rw [updateLoop4_matching]; exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
theorem updateLoop4_matching_of_neg {p : ℕ} {st : OracleState V} {v u : V}
    (h : ¬ augmentingCalledInUpdate G p st v u) :
    (updateLoop4 G p st v).matching u = (updateLoop3 G st v).matching u := by
  rw [updateLoop4_matching]; exact ite_eq_right_iff.mpr fun hp ↦ (h hp).elim
theorem oracleUpdate_matching_of_ne (p : ℕ) (st : OracleState V) {v u : V} (hne : u ≠ v) :
    (oracleUpdate G p st v).matching u = (updateLoop4 G p st v).matching u := by
  simp [oracleUpdate_def, hne]
end ImplicitUpdateAPI
end UpdateAlgorithm

/-! ### 3. Work and Call Cost Accounting for `Update` -/

section WorkDefs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Loop-iteration work performed directly by `Update` (excluding work inside `augmenting`). -/
noncomputable def updateOwnWork (_p : ℕ) (st : OracleState V) (v : V) : ℕ :=
  G.degree v + #((updateLoop1 G st v).nL v) * #((updateLoop1 G st v).nL v) +
    (∑ u ∈ loop3Outer G st v, (1 + if hv : v ∈ ((updateLoop2 G st v).matching u).leftVerts then
      #((updateLoop2 G st v).nL (Classical.choose (BipartiteMatching.mem_leftVerts_iff.mp hv)))
      else 0)) + #(updateCheck G st v)

theorem updateOwnWork_def (p : ℕ) (st : OracleState V) (v : V) : updateOwnWork G p st v =
    G.degree v + #((updateLoop1 G st v).nL v) * #((updateLoop1 G st v).nL v) +
      (∑ u ∈ loop3Outer G st v, (1 + if hv : v ∈ ((updateLoop2 G st v).matching u).leftVerts then
        #((updateLoop2 G st v).nL (Classical.choose (BipartiteMatching.mem_leftVerts_iff.mp hv)))
        else 0)) + #(updateCheck G st v) := by rfl

/-- Total work spent inside `augmenting` calls made during a single invocation of `Update`. -/
noncomputable def updateAugmentingWork (p : ℕ) (st : OracleState V) (v : V) : ℕ :=
  ∑ u ∈ updateAugmentingTargets G p st v,
    augmentingWork G (updateLoop3 G st v).L u ((updateLoop3 G st v).matching u)

theorem updateAugmentingWork_def (p : ℕ) (st : OracleState V) (v : V) :
    updateAugmentingWork G p st v = ∑ u ∈ updateAugmentingTargets G p st v,
      augmentingWork G (updateLoop3 G st v).L u ((updateLoop3 G st v).matching u) := by rfl

/-- Combined work of a single `Update` step, summing `updateOwnWork` and `updateAugmentingWork`. -/
noncomputable def updateTotalWork (p : ℕ) (st : OracleState V) (v : V) : ℕ :=
  updateOwnWork G p st v + updateAugmentingWork G p st v

theorem updateTotalWork_def (p : ℕ) (st : OracleState V) (v : V) :
    updateTotalWork G p st v = updateOwnWork G p st v + updateAugmentingWork G p st v := by rfl
end WorkDefs

/-! ### 4. Structural Claims and Correctness of `Update` -/

section Correctness

private theorem pathPackingNumber_two_univ_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.pathPackingNumber 2 (Set.univ : Set V) u = G.degree u := by
  classical
  have hmax : IsMaximumMatching G (rightNeighbors G (Finset.univ : Finset V) u)
      (twoStepLeft G (Finset.univ : Finset V) u) ∅ := by
    rw [isMaximumMatching_iff]; refine ⟨isValidMatching_empty _ _ _, fun M' hM' ↦ ?_⟩
    have hsub := hM'.rightVerts_subset; rw [rightNeighbors_univ, subset_empty] at hsub
    rw [← hM'.card_rightVerts, hsub, card_empty, BipartiteMatching.size_empty]
  have heq := pathPackingNumber_two_eq_of_isMaximumMatching G hmax
  rwa [coe_univ, leftNeighbors_univ, BipartiteMatching.size_empty, add_zero,
    card_neighborFinset_eq_degree] at heq

private theorem mem_pairs_of_eq {V : Type*} {M₁ M₂ : BipartiteMatching V} (h : M₁ = M₂)
    {q : V × V} (hq : q ∈ M₁.pairs) : q ∈ M₂.pairs := h ▸ hq

/-- All three Oracle data-structure conditions hold immediately after `initOracle G p`. -/
theorem lemma_update_init {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℕ) : OracleConditionsHold G p (initOracle G p) := by
  rw [oracleConditionsHold_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [oracleCond1_iff]; intro u; simp [pathPackingNumber_two_univ_eq_degree G u]
  · rw [oracleCond2_iff]; refine ⟨disjoint_empty_right _, union_empty _, fun w ↦ ?_⟩
    simp [leftNeighbors_univ, rightNeighbors_univ]
  · rw [oracleCond3_iff]; refine ⟨fun w _ ↦ ⟨?_, ?_⟩, fun w hw ↦ (hw (mem_univ w)).elim⟩
    · simp only [initOracle_L, initOracle_matching, rightNeighbors_univ, twoStepLeft_univ,
        isMaximalMatching_empty_iff, notMem_empty, IsEmpty.forall_iff, implies_true]
    · intro hnot; simp only [initOracle_candidates, mem_filter, mem_univ, true_and, not_le] at hnot
      simp only [initOracle_L, leftNeighbors_univ, card_neighborFinset_eq_degree,
        initOracle_matching, BipartiteMatching.size_empty, add_zero]; omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Loop 1 preserves `OracleCond2` whenever `v ∈ st.L`. -/
theorem oracleCond2_updateLoop1 {st : OracleState V} {v : V}
    (h2 : OracleCond2 G st) (hvL : v ∈ st.L) : OracleCond2 G (updateLoop1 G st v) := by
  rcases oracleCond2_iff.mp h2 with ⟨hdisj, hunion, hneigh⟩
  rw [oracleCond2_iff]; refine ⟨?_, ?_, fun u ↦ ?_⟩
  · rw [updateLoop1_L, updateLoop1_R, disjoint_insert_right]
    exact ⟨notMem_erase v st.L, hdisj.mono_left (erase_subset v st.L)⟩
  · rw [updateLoop1_L, updateLoop1_R, union_insert, ← insert_union, insert_erase hvL]; exact hunion
  · rw [updateLoop1_nL, updateLoop1_nR, (hneigh u).1, (hneigh u).2]
    by_cases hadj : u ∈ G.neighborFinset v
    · have huv := ((mem_neighborFinset G v u).mp hadj).symm
      simp [hadj, leftNeighbors_erase, rightNeighbors_erase_of_adj st.L huv]
    · have hnuv : ¬ G.Adj u v := fun h ↦ hadj ((mem_neighborFinset G v u).mpr h.symm)
      simp [hadj, leftNeighbors_erase_of_not_adj st.L hnuv,
        rightNeighbors_erase_of_not_adj st.L hnuv]

private theorem nL_updateLoop1_eq {st : OracleState V} {v : V}
    (h2 : OracleCond2 G st) (hvL : v ∈ st.L) (u : V) :
    (updateLoop1 G st v).nL u = leftNeighbors G (st.L.erase v) u :=
  ((oracleCond2_iff.mp (oracleCond2_updateLoop1 h2 hvL)).2.2 u).1

private theorem nR_updateLoop1_eq {st : OracleState V} {v : V}
    (h2 : OracleCond2 G st) (hvL : v ∈ st.L) (u : V) :
    (updateLoop1 G st v).nR u = rightNeighbors G (st.L.erase v) u :=
  ((oracleCond2_iff.mp (oracleCond2_updateLoop1 h2 hvL)).2.2 u).2

private theorem nL_updateLoop1_self {st : OracleState V} {v : V}
    (h2 : OracleCond2 G st) (hvL : v ∈ st.L) :
    (updateLoop1 G st v).nL v = leftNeighbors G st.L v := by
  rw [nL_updateLoop1_eq h2 hvL v, leftNeighbors_erase,
    erase_eq_of_notMem (notMem_leftNeighbors_self G st.L v)]

private theorem matching_updateLoop2_self {st : OracleState V} {v : V}
    (h2 : OracleCond2 G st) (hvL : v ∈ st.L) :
    (updateLoop2 G st v).matching v = st.matching v :=
  updateLoop2_matching_of_notMem (by rw [nL_updateLoop1_self h2 hvL]
                                     exact notMem_leftNeighbors_self G st.L v)

private theorem matching_updateLoop3_self {st : OracleState V} {v : V}
    (h2 : OracleCond2 G st) (hvL : v ∈ st.L) :
    (updateLoop3 G st v).matching v = st.matching v := by
  rw [updateLoop3_matching_of_not (by simp), matching_updateLoop2_self h2 hvL]

private theorem matching_updateLoop3_of_notMem {st : OracleState V} {v w : V}
    (hw1 : w ∉ (updateLoop1 G st v).nL v) (hw2 : v ∉ (st.matching w).leftVerts) :
    (updateLoop3 G st v).matching w = st.matching w := by
  have hst2 := updateLoop2_matching_of_notMem hw1
  rw [updateLoop3_matching_of_not (fun h ↦ hw2 (hst2 ▸ h.2)), hst2]

private theorem updateCheck_subset_erase {st : OracleState V} {v : V}
    (h2 : OracleCond2 G st) (hvL : v ∈ st.L) : updateCheck G st v ⊆ st.L.erase v := by
  intro u hu; rcases mem_updateCheck_iff.mp hu with hu2 | ⟨hu3, _⟩
  · rw [mem_updateCheck2_iff, nL_updateLoop1_eq h2 hvL v] at hu2
    exact leftNeighbors_subset_L G (st.L.erase v) v hu2
  · rcases mem_loop3Outer_iff.mp hu3 with ⟨_, x, _, hux⟩
    rw [updateLoop2_nL, nL_updateLoop1_eq h2 hvL x] at hux
    exact leftNeighbors_subset_L G (st.L.erase v) x hux

private theorem twoStepLeft_subset_erase_of_adj (L : Finset V) {u v : V} (huv : G.Adj u v) :
    twoStepLeft G L u ⊆ twoStepLeft G (L.erase v) u := by
  intro b hb; rcases mem_twoStepLeft_iff.mp hb with ⟨hbL, hnb, hbu, z, hzL, huz, hzb⟩
  exact mem_twoStepLeft_iff.mpr ⟨mem_erase.mpr ⟨fun h ↦ hnb (h ▸ huv), hbL⟩, hnb, hbu, z,
    fun hz' ↦ hzL (mem_of_mem_erase hz'), huz, hzb⟩

private theorem twoStepLeft_erase_of_not_adj (L : Finset V) {u v : V} (hnuv : ¬ G.Adj u v) :
    twoStepLeft G (L.erase v) u = (twoStepLeft G L u).erase v := by
  ext b; rw [mem_erase, mem_twoStepLeft_iff, mem_twoStepLeft_iff]
  refine ⟨fun ⟨hbL', hnb, hbu, z, hz', huz, hzb⟩ ↦ ?_,
    fun ⟨hbv, hbL, hnb, hbu, z, hzL, huz, hzb⟩ ↦ ?_⟩
  · rcases mem_erase.mp hbL' with ⟨hbv, hbL⟩
    exact ⟨hbv, hbL, hnb, hbu, z,
      fun hzL ↦ hz' (mem_erase.mpr ⟨fun h ↦ hnuv (h ▸ huz), hzL⟩), huz, hzb⟩
  · exact ⟨mem_erase.mpr ⟨hbv, hbL⟩, hnb, hbu, z, fun hz' ↦ hzL (mem_of_mem_erase hz'), huz, hzb⟩

/-- For any `u ∈ st.L.erase v` with `v ∉ (st.matching u).verts ∪ leftNeighbors G st.L u`,
`st.matching u` remains maximal between `rightNeighbors G (st.L.erase v) u` and
`twoStepLeft G (st.L.erase v) u`, and `oracleUpdate` leaves `matching u` unchanged. -/
theorem claim_unchanged_matching_maximal {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates)
    (hu : u ∈ st.L.erase v) (hv_not : v ∉ (st.matching u).verts ∪ leftNeighbors G st.L u) :
    IsMaximalMatching G (rightNeighbors G (st.L.erase v) u)
      (twoStepLeft G (st.L.erase v) u) (st.matching u) ∧
      (oracleUpdate G p st v).matching u = st.matching u := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  rcases mem_erase.mp hu with ⟨huv_ne, huL⟩
  have hv_nverts : v ∉ (st.matching u).verts := fun h ↦ hv_not (mem_union_left _ h)
  have hnuv : ¬ G.Adj u v := fun hadj ↦
    hv_not (mem_union_right _ (mem_leftNeighbors_iff.mpr ⟨hadj, hvL⟩))
  rcases isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 u huL).1) with ⟨hvalid_old, hcov_old⟩
  have hmax_new : IsMaximalMatching G (rightNeighbors G (st.L.erase v) u)
      (twoStepLeft G (st.L.erase v) u) (st.matching u) := by
    rw [rightNeighbors_erase_of_not_adj st.L hnuv, twoStepLeft_erase_of_not_adj st.L hnuv,
      isMaximalMatching_iff]
    refine ⟨?_, fun a ha b hb hadj ↦ hcov_old a ha b (mem_of_mem_erase hb) hadj⟩
    rw [isValidMatching_iff] at hvalid_old ⊢; refine ⟨fun q hq ↦ ?_, hvalid_old.2.1, hvalid_old.2.2⟩
    rcases hvalid_old.1 q hq with ⟨hq1, hq2, hqadj⟩
    exact ⟨hq1, mem_erase.mpr ⟨fun heq ↦ hv_nverts (BipartiteMatching.mem_verts_iff.mpr
      (Or.inr (BipartiteMatching.mem_leftVerts_iff.mpr ⟨q.1, heq ▸ hq⟩))), hq2⟩, hqadj⟩
  have hu_nnLv : u ∉ (updateLoop1 G st v).nL v := by
    rw [nL_updateLoop1_self h2 hvL, mem_leftNeighbors_iff]; exact fun ⟨hvu, _⟩ ↦ hnuv hvu.symm
  have hv_nl : v ∉ (st.matching u).leftVerts := fun h ↦
    hv_nverts (BipartiteMatching.mem_verts_iff.mpr (Or.inr h))
  have hst2 := updateLoop2_matching_of_notMem hu_nnLv
  have hu_nchk : u ∉ updateCheck G st v := by
    rw [mem_updateCheck_iff]; exact fun h ↦ h.elim hu_nnLv fun h2' ↦ hv_nl (hst2 ▸ h2'.2)
  exact ⟨hmax_new, by rw [oracleUpdate_matching_of_ne p st huv_ne,
    updateLoop4_matching_of_neg (fun hc ↦ hu_nchk hc.1),
    matching_updateLoop3_of_notMem hu_nnLv hv_nl]⟩

/-- If `u ∈ st.L.erase v` and `v ∈ (st.matching u).verts`, then `v ∈ (st.matching u).leftVerts`
and there exists `x ∈ (st.matching v).rightVerts` with `u ∈ leftNeighbors G (st.L.erase v) x`,
so `u ∈ loop3Outer G st v`. -/
theorem claim_mem_rightVerts_of_mem_matching {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates)
    (hu : u ∈ st.L.erase v) (hvm : v ∈ (st.matching u).verts) :
    v ∈ (st.matching u).leftVerts ∧
      (∃ x ∈ (st.matching v).rightVerts, u ∈ leftNeighbors G (st.L.erase v) x) ∧
      u ∈ loop3Outer G st v := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  rcases mem_erase.mp hu with ⟨huv_ne, huL⟩
  have hvalid_u := (isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 u huL).1)).1
  have hv_left : v ∈ (st.matching u).leftVerts :=
    (BipartiteMatching.mem_verts_iff.mp hvm).resolve_left fun hvr ↦
      (mem_rightNeighbors_iff.mp (hvalid_u.rightVerts_subset hvr)).2 hvL
  have hu_t2v := (mem_twoStepLeft_comm huL hvL).mpr (hvalid_u.leftVerts_subset hv_left)
  rcases isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 v hvL).1) with ⟨hvalid_v, hcov_v⟩
  have hex : ∃ x ∈ (st.matching v).rightVerts, u ∈ leftNeighbors G (st.L.erase v) x := by
    by_cases hu_lv : u ∈ (st.matching v).leftVerts
    · rcases BipartiteMatching.mem_leftVerts_iff.mp hu_lv with ⟨x, hxu⟩
      exact ⟨x, BipartiteMatching.mem_rightVerts_iff.mpr ⟨u, hxu⟩,
        mem_leftNeighbors_iff.mpr ⟨hvalid_v.adj hxu, hu⟩⟩
    · rcases (mem_twoStepLeft_iff_exists_rightNeighbors.mp hu_t2v).2.2.2 with ⟨x, hxR, hux⟩
      have hx_adj := (mem_leftNeighbors_iff.mp hux).1
      exact ⟨x, (hcov_v x hxR u hu_t2v hx_adj).resolve_right hu_lv,
        mem_leftNeighbors_iff.mpr ⟨hx_adj, hu⟩⟩
  refine ⟨hv_left, hex, ?_⟩; rw [mem_loop3Outer_iff, matching_updateLoop2_self h2 hvL]
  rcases hex with ⟨x, hxr, hux⟩
  exact ⟨huv_ne, x, hxr, by rwa [updateLoop2_nL, nL_updateLoop1_eq h2 hvL x]⟩

private theorem loop2_maximal_and_size {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates)
    (hu : u ∈ st.L.erase v) (hu_nLv : u ∈ (updateLoop1 G st v).nL v) :
    IsMaximalMatching G (rightNeighbors G (st.L.erase v) u)
      (twoStepLeft G (st.L.erase v) u) ((updateLoop2 G st v).matching u) ∧
      (st.matching u).size ≤ ((updateLoop2 G st v).matching u).size ∧
      ((updateLoop3 G st v).matching u) = ((updateLoop2 G st v).matching u) := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  have hadj_uv : G.Adj u v := by
    have hvu := hu_nLv; rw [nL_updateLoop1_self h2 hvL, mem_leftNeighbors_iff] at hvu
    exact hvu.1.symm
  rcases isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 u (mem_of_mem_erase hu)).1) with
    ⟨hvalid_old, hcov_old⟩
  have hvalid_base : IsValidMatching G (rightNeighbors G (st.L.erase v) u)
      (twoStepLeft G (st.L.erase v) u) (st.matching u) :=
    hvalid_old.mono (by rw [rightNeighbors_erase_of_adj st.L hadj_uv]; exact subset_insert v _)
      (twoStepLeft_subset_erase_of_adj st.L hadj_uv)
  have hv_not_right : v ∉ (st.matching u).rightVerts := fun hvr ↦
    (mem_rightNeighbors_iff.mp (hvalid_old.rightVerts_subset hvr)).2 hvL
  have hcov_ne : ∀ a ∈ rightNeighbors G (st.L.erase v) u,
      ∀ b ∈ twoStepLeft G (st.L.erase v) u, a ≠ v → G.Adj a b →
        a ∈ (st.matching u).rightVerts ∨ b ∈ (st.matching u).leftVerts := by
    intro a ha b hb hav hadj_ab; rw [rightNeighbors_erase_of_adj st.L hadj_uv, mem_insert] at ha
    have haR := ha.resolve_left hav; rcases mem_twoStepLeft_iff.mp hb with ⟨hbL', hnb, hbu, _⟩
    exact hcov_old a haR b (mem_twoStepLeft_iff.mpr ⟨mem_of_mem_erase hbL', hnb, hbu, a,
      (mem_rightNeighbors_iff.mp haR).2, (mem_rightNeighbors_iff.mp haR).1, hadj_ab⟩) hadj_ab
  let st1 := updateLoop1 G st v
  let elig := st1.nL v \ ((st1.matching u).leftVerts ∪ st1.nL u ∪ {u})
  have helig_iff : ∀ w, w ∈ elig ↔
      w ∈ twoStepLeft G (st.L.erase v) u ∧ G.Adj v w ∧ w ∉ (st.matching u).leftVerts := by
    intro w; simp only [elig, st1, mem_sdiff, mem_union, mem_singleton, updateLoop1_matching,
      nL_updateLoop1_eq h2 hvL v, nL_updateLoop1_eq h2 hvL u, mem_leftNeighbors_iff]
    refine ⟨fun ⟨⟨hvw, hwL'⟩, hnot⟩ ↦ ⟨mem_twoStepLeft_iff.mpr ⟨hwL',
      fun h ↦ hnot (Or.inl (Or.inr ⟨h, hwL'⟩)), fun h ↦ hnot (Or.inr h),
      v, notMem_erase v st.L, hadj_uv, hvw⟩, hvw, fun h ↦ hnot (Or.inl (Or.inl h))⟩,
      fun ⟨hw_t2, hvw, hw_nl⟩ ↦ ?_⟩
    rcases mem_twoStepLeft_iff.mp hw_t2 with ⟨hwL', hnuw, hwu, _⟩
    exact ⟨⟨hvw, hwL'⟩, fun h ↦ h.elim (fun h1' ↦ h1'.elim hw_nl fun h2' ↦ hnuw h2'.1) hwu⟩
  have hmax2_and_sz : IsMaximalMatching G (rightNeighbors G (st.L.erase v) u)
      (twoStepLeft G (st.L.erase v) u) ((updateLoop2 G st v).matching u) ∧
      (st.matching u).size ≤ ((updateLoop2 G st v).matching u).size := by
    have hmatch_eq : (updateLoop2 G st v).matching u =
        if h : elig.Nonempty then (st.matching u).insertPair v (Classical.choose h)
        else st.matching u := by
      rw [updateLoop2_def]; dsimp only; exact ite_eq_left_iff.mpr fun hn ↦ (hn hu_nLv).elim
    rw [hmatch_eq]; by_cases hne : elig.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      rcases (helig_iff _).mp (Classical.choose_spec hne) with ⟨hw_t2, hvw, hw_nl⟩
      have hvalid_ins := hvalid_base.insertPair
        (disjoint_rightNeighbors_twoStepLeft G (st.L.erase v) u)
        (mem_rightNeighbors_iff.mpr ⟨hadj_uv, notMem_erase v st.L⟩) hw_t2 hvw hv_not_right hw_nl
      have hnot_pair : (v, Classical.choose hne) ∉ (st.matching u).pairs := fun hp ↦
        hv_not_right (BipartiteMatching.mem_rightVerts_iff.mpr ⟨_, hp⟩)
      refine ⟨isMaximalMatching_iff.mpr ⟨hvalid_ins, fun a ha b hb hadj_ab ↦ ?_⟩, ?_⟩
      · rw [BipartiteMatching.rightVerts_insertPair, BipartiteMatching.leftVerts_insertPair]
        exact if hav : a = v then Or.inl (mem_insert.mpr (Or.inl hav))
          else (hcov_ne a ha b hb hav hadj_ab).imp mem_insert_of_mem mem_insert_of_mem
      · rw [BipartiteMatching.size_insertPair_of_notMem hnot_pair]; omega
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      refine ⟨isMaximalMatching_iff.mpr ⟨hvalid_base, fun a ha b hb hadj_ab ↦ ?_⟩, le_rfl⟩
      by_cases hav : a = v
      · subst hav; by_contra hnot_or; push Not at hnot_or
        exact hne ⟨b, (helig_iff b).mpr ⟨hb, hadj_ab, hnot_or.2⟩⟩
      · exact hcov_ne a ha b hb hav hadj_ab
  have hv_not_l2 : v ∉ ((updateLoop2 G st v).matching u).leftVerts := fun hvl ↦
    notMem_erase v st.L (twoStepLeft_subset_L G (st.L.erase v) u
      ((isMaximalMatching_iff.mp hmax2_and_sz.1).1.leftVerts_subset hvl))
  exact ⟨hmax2_and_sz.1, hmax2_and_sz.2, updateLoop3_matching_of_not fun h ↦ hv_not_l2 h.2⟩

private theorem loop3_maximal_and_size {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates)
    (hu : u ∈ st.L.erase v) (hvm : v ∈ (st.matching u).verts) :
    IsMaximalMatching G (rightNeighbors G (st.L.erase v) u)
      (twoStepLeft G (st.L.erase v) u) ((updateLoop3 G st v).matching u) ∧
      (st.matching u).size ≤ ((updateLoop3 G st v).matching u).size + 1 := by
  rcases claim_mem_rightVerts_of_mem_matching hcond hv hu hvm with ⟨hv_left, _, hu_outer⟩
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  rcases isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 u (mem_of_mem_erase hu)).1) with
    ⟨hvalid_old, hcov_old⟩
  have hnuv : ¬ G.Adj u v := (mem_twoStepLeft_iff.mp (hvalid_old.leftVerts_subset hv_left)).2.1
  have hu_nnLv : u ∉ (updateLoop1 G st v).nL v := by
    rw [nL_updateLoop1_self h2 hvL, mem_leftNeighbors_iff]; exact fun ⟨hvu, _⟩ ↦ hnuv hvu.symm
  have hst2 := updateLoop2_matching_of_notMem hu_nnLv
  have hu_cond : u ∈ loop3Outer G st v ∧ v ∈ ((updateLoop2 G st v).matching u).leftVerts :=
    ⟨hu_outer, hst2 ▸ hv_left⟩
  let z := Classical.choose (BipartiteMatching.mem_leftVerts_iff.mp hu_cond.2)
  have hzv_pair : (z, v) ∈ (st.matching u).pairs :=
    mem_pairs_of_eq hst2 (Classical.choose_spec (BipartiteMatching.mem_leftVerts_iff.mp hu_cond.2))
  have hr_eq := rightNeighbors_erase_of_not_adj st.L hnuv
  have ht_eq := twoStepLeft_erase_of_not_adj st.L hnuv
  let Mu' := (st.matching u).eraseLeft v
  have hvalid_er : IsValidMatching G (rightNeighbors G (st.L.erase v) u)
      (twoStepLeft G (st.L.erase v) u) Mu' := by
    rw [hr_eq, ht_eq, isValidMatching_iff]
    have hve := isValidMatching_iff.mp (hvalid_old.eraseLeft v)
    refine ⟨fun q hq ↦ ?_, hve.2.1, hve.2.2⟩
    rcases hve.1 q hq with ⟨hq1, hq2, hqadj⟩
    exact ⟨hq1, mem_erase.mpr ⟨(BipartiteMatching.mem_pairs_eraseLeft_iff.mp hq).2, hq2⟩, hqadj⟩
  have hrv_er : Mu'.rightVerts = (st.matching u).rightVerts.erase z :=
    hvalid_old.rightVerts_eraseLeft_of_mem hzv_pair
  have hlv_er : Mu'.leftVerts = (st.matching u).leftVerts.erase v :=
    BipartiteMatching.leftVerts_eraseLeft _ _
  have hsz_er : Mu'.size + 1 = (st.matching u).size := hvalid_old.size_eraseLeft_add_one hv_left
  have hz_rN : z ∈ rightNeighbors G (st.L.erase v) u := hr_eq ▸ hvalid_old.fst_mem hzv_pair
  have hz_nrv : z ∉ Mu'.rightVerts := hrv_er ▸ notMem_erase z _
  have hcov_nez : ∀ a ∈ rightNeighbors G (st.L.erase v) u,
      ∀ b ∈ twoStepLeft G (st.L.erase v) u, a ≠ z → G.Adj a b →
        a ∈ Mu'.rightVerts ∨ b ∈ Mu'.leftVerts := by
    intro a ha b hb haz hadj_ab; rw [hr_eq] at ha; rw [ht_eq, mem_erase] at hb
    exact (hcov_old a ha b hb.2 hadj_ab).imp (fun har ↦ hrv_er ▸ mem_erase.mpr ⟨haz, har⟩)
      (fun hbl ↦ hlv_er ▸ mem_erase.mpr ⟨hb.1, hbl⟩)
  let st2 := updateLoop2 G st v
  let elig := st2.nL z \ (st2.nL u ∪ (st2.matching u).leftVerts ∪ {u})
  have helig_iff : ∀ y, y ∈ elig ↔
      y ∈ twoStepLeft G (st.L.erase v) u ∧ G.Adj z y ∧ y ∉ Mu'.leftVerts := by
    intro y; simp only [elig, st2, hst2, updateLoop2_nL, nL_updateLoop1_eq h2 hvL z,
      nL_updateLoop1_eq h2 hvL u, mem_sdiff, mem_union, mem_singleton, mem_leftNeighbors_iff]
    refine ⟨fun ⟨⟨hzy, hyL'⟩, hnot⟩ ↦ ?_, fun ⟨hy_t2, hzy, hy_nl⟩ ↦ ?_⟩
    · rcases mem_rightNeighbors_iff.mp hz_rN with ⟨huz, hz_notL'⟩
      exact ⟨mem_twoStepLeft_iff.mpr ⟨hyL', fun h ↦ hnot (Or.inl (Or.inl ⟨h, hyL'⟩)),
        fun h ↦ hnot (Or.inr h), z, hz_notL', huz, hzy⟩, hzy,
        hlv_er ▸ fun h ↦ hnot (Or.inl (Or.inr (mem_of_mem_erase h)))⟩
    · rcases mem_twoStepLeft_iff.mp hy_t2 with ⟨hyL', hnu_y, hyu, _⟩
      exact ⟨⟨hzy, hyL'⟩, fun h ↦ h.elim (fun h1' ↦ h1'.elim (fun h2' ↦ hnu_y h2'.1) fun hyl ↦
        hy_nl (hlv_er ▸ mem_erase.mpr ⟨(mem_erase.mp hyL').1, hyl⟩)) hyu⟩
  have hmatch3 : (updateLoop3 G st v).matching u =
      if h : elig.Nonempty then Mu'.insertPair z (Classical.choose h) else Mu' := by
    rw [updateLoop3_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hu_cond)]
    change (if h : elig.Nonempty then ((st2.matching u).eraseLeft v).insertPair z
      (Classical.choose h) else (st2.matching u).eraseLeft v) = _
    simp only [st2, hst2]; rfl
  rw [hmatch3]; by_cases hne : elig.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hne)]
    rcases (helig_iff _).mp (Classical.choose_spec hne) with ⟨hy_t2, hzy, hy_nl⟩
    have hvalid_ins := hvalid_er.insertPair
      (disjoint_rightNeighbors_twoStepLeft G (st.L.erase v) u) hz_rN hy_t2 hzy hz_nrv hy_nl
    have hnot_pair : (z, Classical.choose hne) ∉ Mu'.pairs := fun hp ↦
      hz_nrv (BipartiteMatching.mem_rightVerts_iff.mpr ⟨_, hp⟩)
    refine ⟨isMaximalMatching_iff.mpr ⟨hvalid_ins, fun a ha b hb hadj_ab ↦ ?_⟩, ?_⟩
    · rw [BipartiteMatching.rightVerts_insertPair, BipartiteMatching.leftVerts_insertPair]
      exact if haz : a = z then Or.inl (mem_insert.mpr (Or.inl haz))
        else (hcov_nez a ha b hb haz hadj_ab).imp mem_insert_of_mem mem_insert_of_mem
    · rw [BipartiteMatching.size_insertPair_of_notMem hnot_pair]; omega
  · rw [dite_eq_right_of_eq_false (eq_false hne)]
    refine ⟨isMaximalMatching_iff.mpr ⟨hvalid_er, fun a ha b hb hadj_ab ↦ ?_⟩, by omega⟩
    by_cases haz : a = z
    · subst haz; by_contra hnot_or; push Not at hnot_or
      exact hne ⟨b, (helig_iff b).mpr ⟨hb, hadj_ab, hnot_or.2⟩⟩
    · exact hcov_nez a ha b hb haz hadj_ab

private theorem loop3_maximal_all {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates) (hu : u ∈ st.L.erase v) :
    IsMaximalMatching G (rightNeighbors G (st.L.erase v) u)
      (twoStepLeft G (st.L.erase v) u) ((updateLoop3 G st v).matching u) := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, _⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  by_cases hu_nLv : u ∈ (updateLoop1 G st v).nL v
  · rcases loop2_maximal_and_size hcond hv hu hu_nLv with ⟨hmax2, _, hst3⟩; rwa [hst3]
  · by_cases hvm : v ∈ (st.matching u).verts
    · exact (loop3_maximal_and_size hcond hv hu hvm).1
    · have hv_nnL : v ∉ leftNeighbors G st.L u := fun hv_in ↦ hu_nLv
        (by rw [nL_updateLoop1_self h2 hvL, mem_leftNeighbors_iff]
            exact ⟨(mem_leftNeighbors_iff.mp hv_in).1.symm, mem_of_mem_erase hu⟩)
      have hmax1 := (claim_unchanged_matching_maximal hcond hv hu (by simp [hvm, hv_nnL])).1
      rwa [matching_updateLoop3_of_notMem hu_nLv fun h ↦
        hvm (BipartiteMatching.mem_verts_iff.mpr (Or.inr h))]

/-- Across Loops 1–3 of `Update`, the sum `#(leftNeighbors G L u) + (matching u).size` decreases
by at most `1` for every `u ∈ st.L.erase v`. -/
theorem claim_down_by_one {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates) (hu : u ∈ st.L.erase v) :
    #(leftNeighbors G st.L u) + (st.matching u).size ≤
      #(leftNeighbors G (st.L.erase v) u) + ((updateLoop3 G st v).matching u).size + 1 := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, _⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  by_cases hu_nLv : u ∈ (updateLoop1 G st v).nL v
  · rcases loop2_maximal_and_size hcond hv hu hu_nLv with ⟨_, hsz2, hst3⟩
    have hadj_uv : G.Adj u v := by
      rw [nL_updateLoop1_self h2 hvL, mem_leftNeighbors_iff] at hu_nLv; exact hu_nLv.1.symm
    have hcard : #(leftNeighbors G (st.L.erase v) u) + 1 = #(leftNeighbors G st.L u) := by
      rw [leftNeighbors_erase]; exact card_erase_add_one (mem_leftNeighbors_iff.mpr ⟨hadj_uv, hvL⟩)
    rw [hst3]; omega
  · have hnuv : ¬ G.Adj u v := fun hadj_uv ↦ hu_nLv
      (by rw [nL_updateLoop1_self h2 hvL, mem_leftNeighbors_iff]
          exact ⟨hadj_uv.symm, mem_of_mem_erase hu⟩)
    rw [leftNeighbors_erase_of_not_adj st.L hnuv]
    by_cases hvm : v ∈ (st.matching u).verts
    · have hsz3 := (loop3_maximal_and_size hcond hv hu hvm).2; omega
    · rw [matching_updateLoop3_of_notMem hu_nLv fun h ↦
        hvm (BipartiteMatching.mem_verts_iff.mpr (Or.inr h))]; omega

/-- Subtracted form of `claim_down_by_one`. -/
theorem claim_down_by_one_sub {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates) (hu : u ∈ st.L.erase v) :
    #(leftNeighbors G st.L u) + (st.matching u).size - 1 ≤
      #(leftNeighbors G (st.L.erase v) u) + ((updateLoop3 G st v).matching u).size := by
  have h := claim_down_by_one hcond hv hu; omega

private theorem augmentingCalled_of_sum_eq_p {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates) (hu : u ∈ st.L.erase v)
    (huc : u ∉ st.candidates)
    (heq_p : #(leftNeighbors G (st.L.erase v) u) + ((updateLoop3 G st v).matching u).size = p) :
    augmentingCalledInUpdate G p st v u := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  have hlow_old := ((oracleCond3_iff.mp h3).1 u (mem_of_mem_erase hu)).2 huc
  have huchk : u ∈ updateCheck G st v := by
    by_contra hnchk
    have hu_nnLv : u ∉ (updateLoop1 G st v).nL v := fun h ↦
      hnchk (mem_updateCheck_iff.mpr (Or.inl h))
    have hnuv : ¬ G.Adj u v := fun hadj ↦ hu_nnLv
      (by rw [nL_updateLoop1_self h2 hvL, mem_leftNeighbors_iff]
          exact ⟨hadj.symm, mem_of_mem_erase hu⟩)
    have hv_not_verts : v ∉ (st.matching u).verts := fun hvm ↦ by
      rcases claim_mem_rightVerts_of_mem_matching hcond hv hu hvm with ⟨hvl, _, hu_out⟩
      exact hnchk (mem_updateCheck_iff.mpr
        (Or.inr ⟨hu_out, (updateLoop2_matching_of_notMem hu_nnLv) ▸ hvl⟩))
    rw [leftNeighbors_erase_of_not_adj st.L hnuv, matching_updateLoop3_of_notMem hu_nnLv fun h ↦
      hv_not_verts (BipartiteMatching.mem_verts_iff.mpr (Or.inr h))] at heq_p
    omega
  rw [augmentingCalledInUpdate_iff, updateLoop3_nL, nL_updateLoop1_eq h2 hvL u,
    updateLoop3_candidates, mem_erase]
  exact ⟨huchk, by omega, fun h ↦ huc h.2⟩

/-- `oracleUpdate` maintains all three Oracle data-structure conditions whenever invoked on a
candidate vertex `v ∈ st.candidates`. -/
theorem lemma_update_step {p : ℕ} {st : OracleState V} {v : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates) :
    OracleConditionsHold G p (oracleUpdate G p st v) := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  have h2' : OracleCond2 G (oracleUpdate G p st v) := by
    rcases oracleCond2_iff.mp (oracleCond2_updateLoop1 h2 hvL) with ⟨hd, hu, hn⟩
    exact oracleCond2_iff.mpr ⟨hd, hu, hn⟩
  have hcand_sub : (oracleUpdate G p st v).candidates ⊆ st.L.erase v := by
    intro u hu; rw [oracleUpdate_candidates, mem_updateLoop4_candidates_iff] at hu
    rcases hu with hu0 | ⟨hcall, _⟩
    · exact mem_erase.mpr ⟨(mem_erase.mp hu0).1, h1.candidates_subset_L (mem_of_mem_erase hu0)⟩
    · exact updateCheck_subset_erase h2 hvL hcall.1
  have h3' : OracleCond3 G p (oracleUpdate G p st v) := by
    rw [oracleCond3_iff]; refine ⟨fun u huL' ↦ ?_, fun w hw ↦ ?_⟩
    · rw [oracleUpdate_L] at huL'; rcases mem_erase.mp huL' with ⟨huv_ne, huL⟩
      have hmax3 := loop3_maximal_all hcond hv huL'
      rw [oracleUpdate_L, oracleUpdate_matching_of_ne p st huv_ne]
      refine ⟨?_, fun hnot_cand4 ↦ ?_⟩
      · by_cases hcall : augmentingCalledInUpdate G p st v u
        · rw [updateLoop4_matching_of_pos hcall]
          cases hres : (augmenting G (st.L.erase v) u ((updateLoop3 G st v).matching u)).1
          · rw [(lemma_augmenting hmax3).1.2 hres]; exact hmax3
          · exact ((lemma_augmenting hmax3).2.2 hres).1
        · rwa [updateLoop4_matching_of_neg hcall]
      · rw [oracleUpdate_candidates, mem_updateLoop4_candidates_iff] at hnot_cand4
        have hu_ncand : u ∉ st.candidates := fun huc ↦
          hnot_cand4 (Or.inl (mem_erase.mpr ⟨huv_ne, huc⟩))
        have hlow_old := ((oracleCond3_iff.mp h3).1 u huL).2 hu_ncand
        have hdown := claim_down_by_one hcond hv huL'
        by_cases hgt : p + 1 ≤ #(leftNeighbors G (st.L.erase v) u) +
            ((updateLoop3 G st v).matching u).size
        · have hncall : ¬ augmentingCalledInUpdate G p st v u := fun hc ↦ by
            have hsum := hc.2.1; rw [updateLoop3_nL, nL_updateLoop1_eq h2 hvL u] at hsum; omega
          rwa [updateLoop4_matching_of_neg hncall]
        · have hcall := augmentingCalled_of_sum_eq_p hcond hv huL' hu_ncand (by omega)
          rw [updateLoop4_matching_of_pos hcall]
          cases hres : (augmenting G (st.L.erase v) u ((updateLoop3 G st v).matching u)).1
          · exact (hnot_cand4 (Or.inr ⟨hcall, hres⟩)).elim
          · have hsz4 := (((lemma_augmenting hmax3).2.2 hres).2).1; omega
    · rw [oracleUpdate_L] at hw; by_cases hwv : w = v
      · subst hwv; exact oracleUpdate_matching_self p st w
      · have hw_notL : w ∉ st.L := fun hwL ↦ hw (mem_erase.mpr ⟨hwv, hwL⟩)
        have hw_nchk : w ∉ updateCheck G st v := fun h ↦ hw (updateCheck_subset_erase h2 hvL h)
        have hw_nnLv : w ∉ (updateLoop1 G st v).nL v := fun h ↦
          hw_nchk (mem_updateCheck_iff.mpr (Or.inl h))
        have hm0 := (oracleCond3_iff.mp h3).2 w hw_notL
        rw [oracleUpdate_matching_of_ne p st hwv,
          updateLoop4_matching_of_neg (fun hc ↦ hw_nchk hc.1),
          matching_updateLoop3_of_notMem hw_nnLv (by simp [hm0]), hm0]
  have h1' : OracleCond1 G p (oracleUpdate G p st v) := by
    rw [oracleCond1_iff]; intro u; refine ⟨fun huc4 ↦ ?_, fun ⟨huL', hpp'⟩ ↦ ?_⟩
    · have huL' : u ∈ st.L.erase v := hcand_sub huc4
      rw [oracleUpdate_L]; refine ⟨huL', ?_⟩
      rw [oracleUpdate_candidates, mem_updateLoop4_candidates_iff] at huc4
      rcases huc4 with hu0 | ⟨hcall, hfalse⟩
      · exact (lemma_cand_stays_cand G (erase_subset v st.L) (mem_of_mem_erase huL')).trans
          (((oracleCond1_iff.mp h1 u).mp (mem_of_mem_erase hu0)).2)
      · have hMax := (lemma_augmenting (loop3_maximal_all hcond hv huL')).1.1.mp hfalse
        have hsum := hcall.2.1; rw [updateLoop3_nL, nL_updateLoop1_eq h2 hvL u] at hsum
        rw [pathPackingNumber_two_eq_of_isMaximumMatching G hMax]; omega
    · rw [oracleUpdate_L] at huL' hpp'; rcases mem_erase.mp huL' with ⟨huv_ne, huL⟩
      rw [oracleUpdate_candidates, mem_updateLoop4_candidates_iff]
      by_cases huc : u ∈ st.candidates
      · exact Or.inl (mem_erase.mpr ⟨huv_ne, huc⟩)
      · right
        have hlow_old := ((oracleCond3_iff.mp h3).1 u huL).2 huc
        have hdown := claim_down_by_one hcond hv huL'
        have hmax3 := loop3_maximal_all hcond hv huL'
        have hle_pp := le_pathPackingNumber_two_of_isValidMatching G
          (isMaximalMatching_iff.mp hmax3).1
        have hcall := augmentingCalled_of_sum_eq_p hcond hv huL' huc (by omega)
        refine ⟨hcall, ?_⟩; by_contra hnot_false
        have htrue :
            (augmenting G (st.L.erase v) u ((updateLoop3 G st v).matching u)).1 = true := by
          cases h : (augmenting G (st.L.erase v) u ((updateLoop3 G st v).matching u)).1
          · exact (hnot_false h).elim
          · rfl
        rcases (lemma_augmenting hmax3).2.2 htrue with ⟨hmax4, hsz4, _⟩
        have hle_pp4 := le_pathPackingNumber_two_of_isValidMatching G
          (isMaximalMatching_iff.mp hmax4).1
        omega
  exact oracleConditionsHold_iff.mpr ⟨h1', h2', h3'⟩
end Correctness

/-! ### 5. Step Invariants for Runtime, Call-Frequency, and Space Bounds -/

section StepInvariants
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Under `OracleConditionsHold`, every vertex in `(oracleUpdate G p st v).R` has left-degree at
most `p` whenever the same bound held on `st.R`. -/
theorem right_nL_le_step {p : ℕ} {st : OracleState V} {v : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates)
    (hR : ∀ x ∈ st.R, #(st.nL x) ≤ p) :
    ∀ x ∈ (oracleUpdate G p st v).R, #((oracleUpdate G p st v).nL x) ≤ p := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  intro x hx; rw [oracleUpdate_R, mem_insert] at hx; rw [oracleUpdate_nL, nL_updateLoop1_eq h2 hvL]
  rcases hx with rfl | hxR
  · have hpp := ((oracleCond1_iff.mp h1 x).mp hv).2
    have hle := le_pathPackingNumber_two_of_isValidMatching G
      (isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 x hvL).1)).1
    have hmono := card_le_card (leftNeighbors_mono G (erase_subset x st.L) x); omega
  · have hx_old := hR x hxR; rw [((oracleCond2_iff.mp h2).2.2 x).1] at hx_old
    exact (card_le_card (leftNeighbors_mono G (erase_subset v st.L) x)).trans hx_old

/-- Each `Update` step performs at most `G.degree v + 5 * p ^ 3` units of direct loop work outside
calls to `augmenting`. -/
theorem updateOwnWork_le {p : ℕ} {st : OracleState V} {v : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates)
    (hR : ∀ x ∈ st.R, #(st.nL x) ≤ p) : updateOwnWork G p st v ≤ G.degree v + 5 * p ^ 3 := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  have hvalid_v := (isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 v hvL).1)).1
  have hsum_v : #(leftNeighbors G st.L v) + (st.matching v).size ≤ p :=
    (le_pathPackingNumber_two_of_isValidMatching G hvalid_v).trans
      (((oracleCond1_iff.mp h1 v).mp hv).2)
  have hnLv_le : #((updateLoop1 G st v).nL v) ≤ p := by rw [nL_updateLoop1_self h2 hvL]; omega
  have hrv_card : #(((updateLoop2 G st v).matching v).rightVerts) ≤ p := by
    rw [matching_updateLoop2_self h2 hvL, hvalid_v.card_rightVerts]; omega
  have hmem_R : ∀ x, x ∉ st.L → x ∈ st.R := fun x hxL ↦
    (mem_union.mp ((oracleCond2_iff.mp h2).2.1 ▸ mem_univ x)).resolve_left hxL
  have hnL_R_le : ∀ x ∈ st.R, #((updateLoop2 G st v).nL x) ≤ p := fun x hxR ↦ by
    rw [updateLoop2_nL, nL_updateLoop1_eq h2 hvL x]
    have hx_old := hR x hxR; rw [((oracleCond2_iff.mp h2).2.2 x).1] at hx_old
    exact (card_le_card (leftNeighbors_mono G (erase_subset v st.L) x)).trans hx_old
  have houter_le : #(loop3Outer G st v) ≤ p ^ 2 := by
    rw [loop3Outer_def]
    calc _ ≤ #((((updateLoop2 G st v).matching v).rightVerts).biUnion
          fun x ↦ (updateLoop2 G st v).nL x) := card_erase_le
      _ ≤ ∑ x ∈ ((updateLoop2 G st v).matching v).rightVerts,
          #((updateLoop2 G st v).nL x) := card_biUnion_le
      _ ≤ ∑ _x ∈ ((updateLoop2 G st v).matching v).rightVerts, p :=
          sum_le_sum fun x hx ↦ hnL_R_le x (hmem_R x (by
            rw [matching_updateLoop2_self h2 hvL] at hx
            exact (mem_rightNeighbors_iff.mp (hvalid_v.rightVerts_subset hx)).2))
      _ = #(((updateLoop2 G st v).matching v).rightVerts) * p := by simp
      _ ≤ p * p := Nat.mul_le_mul_right p hrv_card
      _ = p ^ 2 := by ring
  have hloop3_sum_le : (∑ u ∈ loop3Outer G st v,
      (1 + if hv' : v ∈ ((updateLoop2 G st v).matching u).leftVerts then
        #((updateLoop2 G st v).nL (Classical.choose (BipartiteMatching.mem_leftVerts_iff.mp hv')))
        else 0)) ≤ p ^ 2 * (1 + p) := by
    calc _ ≤ ∑ _u ∈ loop3Outer G st v, (1 + p) := sum_le_sum fun u hu_out ↦ by
          have huL' : u ∈ st.L.erase v := by
            rcases mem_loop3Outer_iff.mp hu_out with ⟨_, x, _, hux⟩
            rw [updateLoop2_nL, nL_updateLoop1_eq h2 hvL x] at hux
            exact leftNeighbors_subset_L G (st.L.erase v) x hux
          by_cases hv' : v ∈ ((updateLoop2 G st v).matching u).leftVerts
          · rw [dite_eq_left_of_eq_true (eq_true hv')]
            have hu_nnLv : u ∉ (updateLoop1 G st v).nL v := fun hu_in ↦ by
              rcases loop2_maximal_and_size hcond hv huL' hu_in with ⟨hmax2, _, _⟩
              exact notMem_erase v st.L (twoStepLeft_subset_L G (st.L.erase v) u
                ((isMaximalMatching_iff.mp hmax2).1.leftVerts_subset hv'))
            have hzv := mem_pairs_of_eq (updateLoop2_matching_of_notMem hu_nnLv)
              (Classical.choose_spec (BipartiteMatching.mem_leftVerts_iff.mp hv'))
            have hvalid_u := (isMaximalMatching_iff.mp
              (((oracleCond3_iff.mp h3).1 u (mem_of_mem_erase huL')).1)).1
            exact Nat.add_le_add_left (hnL_R_le _ (hmem_R _
              (mem_rightNeighbors_iff.mp (hvalid_u.fst_mem hzv)).2)) 1
          · rw [dite_eq_right_of_eq_false (eq_false hv')]; omega
      _ = #(loop3Outer G st v) * (1 + p) := by simp
      _ ≤ p ^ 2 * (1 + p) := Nat.mul_le_mul_right (1 + p) houter_le
  have hchk_le : #(updateCheck G st v) ≤ p + p ^ 2 := by
    rw [updateCheck_def]; exact (card_union_le _ _).trans
      ((Nat.add_le_add_left (card_filter_le _ _) _).trans (Nat.add_le_add hnLv_le houter_le))
  have hloop2_le : #((updateLoop1 G st v).nL v) * #((updateLoop1 G st v).nL v) ≤ p ^ 2 := by
    calc _ ≤ p * p := Nat.mul_le_mul hnLv_le hnLv_le
      _ = p ^ 2 := by ring
  have hpoly : p ^ 2 + p ^ 2 * (1 + p) + (p + p ^ 2) ≤ 5 * p ^ 3 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · nlinarith [Nat.pow_le_pow_left hp 2, Nat.pow_le_pow_left hp 3]
  rw [updateOwnWork_def]
  calc _ ≤ G.degree v + p ^ 2 + p ^ 2 * (1 + p) + (p + p ^ 2) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hloop2_le _) hloop3_sum_le) hchk_le
    _ = G.degree v + (p ^ 2 + p ^ 2 * (1 + p) + (p + p ^ 2)) := by omega
    _ ≤ G.degree v + 5 * p ^ 3 := Nat.add_le_add_left hpoly _

/-- Preconditions and structural trigger characterization whenever `Update` calls `augmenting` on
vertex `u`. -/
theorem augmentingCalledInUpdate_spec {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates)
    (hu_tgt : u ∈ updateAugmentingTargets G p st v) :
    u ∈ st.L.erase v ∧ u ∉ st.candidates ∧
      #(leftNeighbors G st.L u) + (st.matching u).size = p + 1 ∧
      #((updateLoop3 G st v).nL u) + ((updateLoop3 G st v).matching u).size = p ∧
      IsMaximalMatching G (rightNeighbors G (st.L.erase v) u)
        (twoStepLeft G (st.L.erase v) u) ((updateLoop3 G st v).matching u) ∧
      (G.Adj v u ∨ v ∈ twoStepLeft G st.L u) := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  rcases augmentingCalledInUpdate_iff.mp (mem_updateAugmentingTargets_iff.mp hu_tgt) with
    ⟨huchk, hsum3, hncand3⟩
  have huL' : u ∈ st.L.erase v := updateCheck_subset_erase h2 hvL huchk
  rcases mem_erase.mp huL' with ⟨huv_ne, huL⟩
  have hu_ncand : u ∉ st.candidates := fun huc ↦
    hncand3 (by rw [updateLoop3_candidates]; exact mem_erase.mpr ⟨huv_ne, huc⟩)
  have hlow_old := ((oracleCond3_iff.mp h3).1 u huL).2 hu_ncand
  have hdown := claim_down_by_one hcond hv huL'
  have hsum3_nL : #(leftNeighbors G (st.L.erase v) u) +
      ((updateLoop3 G st v).matching u).size = p := by
    rw [updateLoop3_nL, nL_updateLoop1_eq h2 hvL u] at hsum3; omega
  have htrig : G.Adj v u ∨ v ∈ twoStepLeft G st.L u := by
    by_cases hu_nLv : u ∈ (updateLoop1 G st v).nL v
    · rw [nL_updateLoop1_self h2 hvL, mem_leftNeighbors_iff] at hu_nLv; exact Or.inl hu_nLv.1
    · rcases mem_updateCheck_iff.mp huchk with hu2 | ⟨_, hvl2⟩
      · exact (hu_nLv hu2).elim
      · rw [updateLoop2_matching_of_notMem hu_nLv] at hvl2
        exact Or.inr
          ((isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 u huL).1)).1.leftVerts_subset hvl2)
  exact ⟨huL', hu_ncand, by omega, by omega, loop3_maximal_all hcond hv huL', htrig⟩

/-- Per-call work bound for every `augmenting` call issued during `Update`: under the `R`-side
left-degree bound, `augmentingWork` on `u` is at most `G.degree u * p + 4 * p ^ 2`. -/
theorem augmentingWork_le_of_mem_targets {p : ℕ} {st : OracleState V} {v u : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates)
    (hR : ∀ x ∈ st.R, #(st.nL x) ≤ p) (hu_tgt : u ∈ updateAugmentingTargets G p st v) :
    augmentingWork G (updateLoop3 G st v).L u ((updateLoop3 G st v).matching u) ≤
      G.degree u * p + 4 * p ^ 2 := by
  rcases augmentingCalledInUpdate_spec hcond hv hu_tgt with ⟨_, _, _, hsum3, hmax3, _⟩
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, _⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  have hvalid3 := (isMaximalMatching_iff.mp hmax3).1
  have hR' := right_nL_le_step hcond hv hR
  rw [updateLoop3_L]; refine augmentingWork_le hvalid3 (by omega) fun x hx ↦ ?_
  have hx_notL' := (mem_rightNeighbors_iff.mp (hvalid3.rightVerts_subset hx)).2
  have hx_univ : x ∈ st.L.erase v ∪ insert v st.R := by
    have h2' := (oracleCond2_iff.mp (oracleCond2_updateLoop1 h2 hvL)).2.1
    rw [updateLoop1_L, updateLoop1_R] at h2'; exact h2' ▸ mem_univ x
  have hle := hR' x ((mem_union.mp hx_univ).resolve_left hx_notL')
  rwa [oracleUpdate_nL, nL_updateLoop1_eq h2 hvL x] at hle

/-- At parameter `p = 0`, any candidate vertex `v` popped under the `R`-side zero left-degree
invariant has `G.degree v = 0`, zero direct update work, and no `augmenting` targets. -/
theorem update_zero_spec {st : OracleState V} {v : V}
    (hcond : OracleConditionsHold G 0 st) (hv : v ∈ st.candidates)
    (hR : ∀ x ∈ st.R, #(st.nL x) ≤ 0) :
    G.degree v = 0 ∧ updateOwnWork G 0 st v = 0 ∧ updateAugmentingTargets G 0 st v = ∅ := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  have hsum_v := (le_pathPackingNumber_two_of_isValidMatching G
    (isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 v hvL).1)).1).trans
    (((oracleCond1_iff.mp h1 v).mp hv).2)
  have hrNv_zero : #(rightNeighbors G st.L v) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx
    rcases mem_rightNeighbors_iff.mp hx with ⟨hadj_vx, hx_notL⟩
    have hx_nL := hR x ((mem_union.mp ((oracleCond2_iff.mp h2).2.1 ▸ mem_univ x)).resolve_left
      hx_notL)
    rw [((oracleCond2_iff.mp h2).2.2 x).1, Nat.le_zero, card_eq_zero] at hx_nL
    have hv_in : v ∈ leftNeighbors G st.L x := mem_leftNeighbors_iff.mpr ⟨hadj_vx.symm, hvL⟩
    rw [hx_nL] at hv_in; exact notMem_empty v hv_in
  have hdeg_zero : G.degree v = 0 := by
    have hcard := card_leftNeighbors_add_card_rightNeighbors G st.L v; omega
  have hwork_le := updateOwnWork_le hcond hv hR
  have hwork_zero : updateOwnWork G 0 st v = 0 := by rw [hdeg_zero] at hwork_le; omega
  have hchk_zero : #(updateCheck G st v) = 0 := by rw [updateOwnWork_def] at hwork_zero; omega
  refine ⟨hdeg_zero, hwork_zero, eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_⟩
  have huchk := (augmentingCalledInUpdate_iff.mp (mem_updateAugmentingTargets_iff.mp hu)).1
  rw [card_eq_zero.mp hchk_zero] at huchk; exact notMem_empty u huchk

/-- Under `OracleConditionsHold`, every maintained matching `st.matching w` has size at most
`G.degree w`, and `#(st.nL w) + #(st.nR w) = G.degree w`. -/
theorem size_matching_and_neighborhoods_of_oracleConditionsHold {p : ℕ} {st : OracleState V}
    (hcond : OracleConditionsHold G p st) (w : V) :
    #(st.nL w) + #(st.nR w) = G.degree w ∧ (st.matching w).size ≤ G.degree w := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨_, h2, h3⟩
  rcases (oracleCond2_iff.mp h2).2.2 w with ⟨hnL, hnR⟩
  refine ⟨by rw [hnL, hnR, card_leftNeighbors_add_card_rightNeighbors], ?_⟩
  by_cases hwL : w ∈ st.L
  · have hvalid := (isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3).1 w hwL).1)).1
    have hle : (st.matching w).size ≤ #(rightNeighbors G st.L w) := by
      rw [← hvalid.card_rightVerts]; exact card_le_card hvalid.rightVerts_subset
    have hcard := card_leftNeighbors_add_card_rightNeighbors G st.L w; omega
  · rw [(oracleCond3_iff.mp h3).2 w hwL, BipartiteMatching.size_empty]; exact Nat.zero_le _

/-- At the intermediate state `updateLoop3 G st v` where Loop 4 runs `augmenting`, cached
neighborhoods still partition `G.neighborFinset w` and every matching has size at most
`G.degree w`. -/
theorem size_matching_and_neighborhoods_updateLoop3 {p : ℕ} {st : OracleState V} {v : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates) (w : V) :
    #((updateLoop3 G st v).nL w) + #((updateLoop3 G st v).nR w) = G.degree w ∧
      ((updateLoop3 G st v).matching w).size ≤ G.degree w := by
  rcases oracleConditionsHold_iff.mp hcond with ⟨h1, h2, h3⟩
  have hvL : v ∈ st.L := h1.candidates_subset_L hv
  refine ⟨by rw [updateLoop3_nL, updateLoop3_nR, nL_updateLoop1_eq h2 hvL w,
      nR_updateLoop1_eq h2 hvL w, card_leftNeighbors_add_card_rightNeighbors], ?_⟩
  by_cases hwL' : w ∈ st.L.erase v
  · have hvalid3 := (isMaximalMatching_iff.mp (loop3_maximal_all hcond hv hwL')).1
    have hle : ((updateLoop3 G st v).matching w).size ≤
        #(rightNeighbors G (st.L.erase v) w) := by
      rw [← hvalid3.card_rightVerts]; exact card_le_card hvalid3.rightVerts_subset
    have hcard := card_leftNeighbors_add_card_rightNeighbors G (st.L.erase v) w; omega
  · by_cases hwv : w = v
    · subst hwv; rw [matching_updateLoop3_self h2 hvL]
      exact (size_matching_and_neighborhoods_of_oracleConditionsHold hcond w).2
    · have hw_notL : w ∉ st.L := fun hwL ↦ hwL' (mem_erase.mpr ⟨hwv, hwL⟩)
      have hw_nnLv : w ∉ (updateLoop1 G st v).nL v := fun hw_in ↦ by
        rw [nL_updateLoop1_eq h2 hvL v] at hw_in
        exact hwL' (leftNeighbors_subset_L G (st.L.erase v) v hw_in)
      have hm0 := (oracleCond3_iff.mp h3).2 w hw_notL
      rw [matching_updateLoop3_of_notMem hw_nnLv (by simp [hm0]), hm0, BipartiteMatching.size_empty]
      exact Nat.zero_le _
end StepInvariants

end Papers.arxiv_2505_03419
