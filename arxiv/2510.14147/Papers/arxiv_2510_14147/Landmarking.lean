module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Raulet, Dmitriy Morozov, Aydin
   Buluc, Katherine Yelick, "Distributed-Memory Parallel Algorithms for Fixed-Radius Near
   Neighbor Graph Construction", arXiv:2510.14147, https://arxiv.org/abs/2510.14147. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
public import CslibFrontier.Algorithms.Lean.Scheduling.LPT
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2510_14147.Defs
public import Papers.arxiv_2510_14147.Systolic
public import Papers.arxiv_2510_14147.VertexSplit

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum

/-!
# Landmarking Distributed Near-Neighbor Graph Construction, Lemma 1, and Algorithms 5 & 6

Formalization of Section 4.4–4.5, **Lemma 1** (`ghostlemma`, `main.tex:488-502`), Algorithm 5
(`alg:inside`, `main.tex:376-416`), Graham's `4/3`-approximate multiway number partitioning load
balancing (`main.tex:484`, recalling `CslibFrontier.Algorithms.Lean.Scheduling.LPT`), Algorithm 6
(`alg:landmark_coll`, `main.tex:417-460, 507-509`), and Ring Ghost Queries (`landmark-ring`,
`main.tex:510-511`) of `arXiv:2510.14147`, under standard Lean axioms.

## Main definitions

- `ghostPoints`: the set `G^ε_i = {p ∈ P \ V_i : d(p, c_i) ≤ d(p, C) + 2ε}` (`main.tex:504`).
- `localVoronoiSection`, `coalescedVoronoiCell`, `assignedCenters`, `intraCellProcEdges`:
  Voronoi coalescing and intra-cell querying (Algorithm 5, `alg:inside`).
- `voronoiCellWeights`, `voronoiLptAssignment`: Graham LPT multiway number partitioning of
  Voronoi cell sizes across `N` processors (`main.tex:484`, via `CslibFrontier`).
- `repQueryCenters`, `sentGhostSection`, `coalescedGhostPoints`, `collectiveGhostProcEdges`:
  collective ghost querying via the replication tree `T_rep = T(C)` (Algorithm 6,
  `alg:landmark_coll`).
- `assignedCenterPoints`, `ringGhostProcEdges`: ring ghost querying using assigned centers
  `C^(j)` rather than the literal initial-chunk centers `C ∩ P^(j)` of `main.tex:511`.

## Main results

- `ghost_lemma` (**Lemma 1**, `main.tex:488-502`): if `p ∈ V_j` has an `ε`-neighbor `q ∈ V_i`,
  then `d(p, c_i) ≤ d(p, c_j) + 2ε` (plus `ghost_lemma_infDist` and `ghost_cellRadius_bound`).
- `mem_ghostPoints_of_interCell_neighbor`: every inter-cell `ε`-neighbor of `V_i` lies in `G^ε_i`.
- `coalescedVoronoiCell_eq`, `intraCell_exact`: exactness of Algorithm 5.
- `voronoiLptAssignment_makespan_le`, `voronoiLptAssignment_four_thirds`: `(4/3 - 1/(3N))` and
  `4/3` makespan approximation bounds for Voronoi cell load balancing (`main.tex:484`).
- `counterexample_lpt_not_four_thirds_maxMinusMin`: concrete 5-cell, 2-processor witness showing
  that Graham's LPT rule does not achieve a `4/3`-approximation for the max-minus-min load
  difference described in prose at `main.tex:484` (where the optimum is `0` while LPT yields `2`).
- `coalescedGhostPoints_eq_ghostPoints`, `landmarkColl_exact`, `landmarkColl_disjoint`:
  exact, duplicate-free recovery of `epsilonEdgeSet P ε` by Algorithms 5 and 6 (`landmark-coll`).
- `landmarkRing_exact`: exact recovery of `epsilonEdgeSet P ε` by Algorithm 5 + Ring Ghost
  Queries using assigned-center trees `T(C^(j))`.
- `counterexample_ringGhost_initialCenters_incomplete`: concrete 2-processor witness showing that
  querying `T(C ∩ P^(j))` literally as written at `main.tex:511` misses inter-cell `ε`-neighbors
  when a center assigned to processor `j` did not initially start in `P^(j)`.
-/

public section

namespace Papers.arxiv_2510_14147

/-! ### Lemma 1 (`ghostlemma`, `main.tex:488-502`) and Ghost Point Sets -/

section GhostLemma

variable {X : Type*} [PseudoMetricSpace X]

/-- **Lemma 1** (`ghostlemma`, `main.tex:488-502`): if `p ∈ V_j` has an `ε`-neighbor `q ∈ V_i` in
a Voronoi partition `V` induced by centers `c`, then `d(p, c_i) ≤ d(p, c_j) + 2ε`. (The proof
does not require `i ≠ j` and holds in any pseudometric space.) -/
theorem ghost_lemma {P : Finset X} {m : ℕ} {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) {i j : Fin m} {p q : X} {ε : ℝ}
    (hq : q ∈ V i) (hd : dist p q ≤ ε) :
    dist p (c i) ≤ dist p (c j) + 2 * ε := by
  have hqi : dist q (c i) ≤ dist q (c j) := hV.nearest i q hq j
  calc
    dist p (c i) ≤ dist p q + dist q (c i) := dist_triangle p q (c i)
    _ ≤ dist p q + dist q (c j) := add_le_add le_rfl hqi
    _ ≤ dist p q + (dist q p + dist p (c j)) := add_le_add le_rfl (dist_triangle q p (c j))
    _ = dist p (c j) + 2 * dist p q := by rw [dist_comm q p]; ring
    _ ≤ dist p (c j) + 2 * ε := by linarith

/-- Corollary of Lemma 1 in terms of `d(p, C) = Metric.infDist p (Set.range c)`
(`main.tex:504`). -/
theorem ghost_lemma_infDist {P : Finset X} {m : ℕ} {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) {i j : Fin m} {p q : X} {ε : ℝ}
    (hp : p ∈ V j) (hq : q ∈ V i) (hd : dist p q ≤ ε) :
    dist p (c i) ≤ Metric.infDist p (Set.range c) + 2 * ε := by
  rw [← hV.dist_eq_infDist hp]
  exact ghost_lemma hV hq hd

/-- Cell-radius necessary condition illustrated in Figure 1 (`main.tex:519`): if `p` has an
`ε`-neighbor `q ∈ V_i`, then `d(p, c_i) ≤ r_i + ε` where `r_i = voronoiCellRadius (V i) (c i)`. -/
theorem ghost_cellRadius_bound {V : Finset X} {c_i p q : X} {ε : ℝ}
    (hq : q ∈ V) (hd : dist p q ≤ ε) :
    dist p c_i ≤ voronoiCellRadius V c_i + ε := by
  calc
    dist p c_i ≤ dist p q + dist q c_i := dist_triangle p q c_i
    _ ≤ ε + voronoiCellRadius V c_i := add_le_add hd (dist_le_voronoiCellRadius hq)
    _ = voronoiCellRadius V c_i + ε := add_comm _ _

/-- The set `G^ε_i = {p ∈ P \ V_i : d(p, c_i) ≤ d(p, C) + 2ε}` of `ε`-ghost points for Voronoi
cell `V_i` (`main.tex:504`). -/
noncomputable def ghostPoints (P : Finset X) {m : ℕ} (c : Fin m → X) (V : Fin m → Finset X)
    (ε : ℝ) (i : Fin m) : Finset X := by
  classical
  exact (P \ V i).filter fun p ↦ dist p (c i) ≤ Metric.infDist p (Set.range c) + 2 * ε

/-- Membership characterization for `ghostPoints`. -/
lemma mem_ghostPoints_iff {P : Finset X} {m : ℕ} {c : Fin m → X} {V : Fin m → Finset X}
    {ε : ℝ} {i : Fin m} {p : X} :
    p ∈ ghostPoints P c V ε i ↔
      p ∈ P ∧ p ∉ V i ∧ dist p (c i) ≤ Metric.infDist p (Set.range c) + 2 * ε := by
  classical
  simp [ghostPoints, and_assoc]

/-- Completeness of `ghostPoints` via Lemma 1: any point `p ∈ P \ V_i` having an `ε`-neighbor
`q ∈ V_i` belongs to `G^ε_i`. -/
theorem mem_ghostPoints_of_interCell_neighbor {P : Finset X} {m : ℕ} {c : Fin m → X}
    {V : Fin m → Finset X} (hV : IsVoronoiPartition P c V) {i : Fin m} {p q : X} {ε : ℝ}
    (hpP : p ∈ P) (hpNot : p ∉ V i) (hq : q ∈ V i) (hd : dist p q ≤ ε) :
    p ∈ ghostPoints P c V ε i := by
  obtain ⟨j, hpj⟩ := hV.cover p hpP
  exact mem_ghostPoints_iff.mpr ⟨hpP, hpNot, ghost_lemma_infDist hV hpj hq hd⟩

end GhostLemma

/-! ### Multiway Number Partitioning Load Balancing via `CslibFrontier` (`main.tex:484`) -/

section LoadBalancing

variable {X : Type*}

/-- Rational job weights `w_i = |V_i|` for multiway number partitioning of Voronoi cell sizes
across `N` processors (`main.tex:484`). -/
def voronoiCellWeights {m : ℕ} (V : Fin m → Finset X) : Fin m → ℚ :=
  fun i ↦ ((V i).card : ℚ)

/-- Graham's LPT assignment `f : Fin m → Fin N` of Voronoi cells to processors, directly reusing
`Cslib.Algorithms.Lean.Scheduling.lptSchedule` (`main.tex:484`). -/
noncomputable def voronoiLptAssignment {m : ℕ} (N : ℕ) [NeZero N] (V : Fin m → Finset X) :
    Fin m → Fin N :=
  Cslib.Algorithms.Lean.Scheduling.lptSchedule (m := N) (voronoiCellWeights V)

/-- Graham's sharp `(4/3 - 1/(3N))`-approximation bound for Voronoi cell load balancing
(`main.tex:484`), directly recalling `Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule_le`. -/
theorem voronoiLptAssignment_makespan_le {m : ℕ} (N : ℕ) [NeZero N] (V : Fin m → Finset X) :
    Cslib.Algorithms.Lean.Scheduling.makespan (voronoiCellWeights V)
        (voronoiLptAssignment N V) ≤
      (4 / 3 - 1 / (3 * (N : ℚ))) *
        Cslib.Algorithms.Lean.Scheduling.optMakespan N (voronoiCellWeights V) :=
  Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule_le (voronoiCellWeights V)
    fun i ↦ Nat.cast_nonneg (V i).card

/-- The `4/3`-approximation makespan bound cited at `main.tex:484`. -/
theorem voronoiLptAssignment_four_thirds {m : ℕ} (N : ℕ) [NeZero N] (V : Fin m → Finset X) :
    Cslib.Algorithms.Lean.Scheduling.makespan (voronoiCellWeights V)
        (voronoiLptAssignment N V) ≤
      (4 / 3 : ℚ) * Cslib.Algorithms.Lean.Scheduling.optMakespan N (voronoiCellWeights V) := by
  have hsharp := voronoiLptAssignment_makespan_le N V
  have hoptNonneg : 0 ≤ Cslib.Algorithms.Lean.Scheduling.optMakespan N (voronoiCellWeights V) := by
    obtain ⟨σ, hσ⟩ := Cslib.Algorithms.Lean.Scheduling.exists_makespan_eq_optMakespan
      (m := N) (voronoiCellWeights V)
    rw [← hσ]
    have h0 : 0 ≤
        Cslib.Algorithms.Lean.Scheduling.load (voronoiCellWeights V) σ ⟨0, NeZero.pos N⟩ := by
      rw [Cslib.Algorithms.Lean.Scheduling.load_def]
      exact Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (V i).card
    exact h0.trans (Cslib.Algorithms.Lean.Scheduling.load_le_makespan _ _ _)
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcoeff : (4 / 3 - 1 / (3 * (N : ℚ))) ≤ (4 / 3 : ℚ) := by
    have hterm : (0 : ℚ) ≤ 1 / (3 * (N : ℚ)) := by positivity
    linarith
  exact hsharp.trans (mul_le_mul_of_nonneg_right hcoeff hoptNonneg)

/-- Concrete 5-cell, 2-processor witness showing that Graham's LPT rule (`voronoiLptAssignment`,
`main.tex:484`) does not achieve a `4/3`-approximation for the max-minus-min load difference stated
in the prose: for disjoint cells of sizes `3, 3, 2, 2, 2`, the balanced partition `{3, 3}` vs.
`{2, 2, 2}` has `maxLoad - minLoad = 0`, whereas `voronoiLptAssignment 2 V` produces processor loads
`7` and `5` (`maxLoad - minLoad = 2 > 0`). -/
theorem counterexample_lpt_not_four_thirds_maxMinusMin :
    let V : Fin 5 → Finset ℝ := ![{0, 1, 2}, {3, 4, 5}, {6, 7}, {8, 9}, {10, 11}]
    let w := voronoiCellWeights V
    let f := voronoiLptAssignment 2 V
    let maxMinusMin (σ : Fin 5 → Fin 2) : ℚ :=
      Finset.univ.sup' Finset.univ_nonempty (Cslib.Algorithms.Lean.Scheduling.load w σ) -
        Finset.univ.inf' Finset.univ_nonempty (Cslib.Algorithms.Lean.Scheduling.load w σ)
    (Pairwise fun i j ↦ Disjoint (V i) (V j)) ∧
    ∃ σ : Fin 5 → Fin 2, maxMinusMin σ = 0 ∧ (4 / 3 : ℚ) * maxMinusMin σ < maxMinusMin f := by
  intro V w f maxMinusMin
  have hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢
  have hw : w = ![3, 3, 2, 2, 2] := by
    ext i
    fin_cases i <;> simp [w, voronoiCellWeights, V]
  let e : Equiv.Perm (Fin 5) := Cslib.Algorithms.Lean.Scheduling.lptOrder w
  let w' : Fin 5 → ℚ := w ∘ e
  have hw'Anti : Antitone w' := Cslib.Algorithms.Lean.Scheduling.antitone_comp_lptOrder w
  have hw'Vals : ∀ i : Fin 5, w' i = 3 ∨ w' i = 2 := by
    have hmem : ∀ j : Fin 5, w j = 3 ∨ w j = 2 := by
      intro j
      fin_cases j <;> simp [hw]
    intro i
    exact hmem (e i)
  have hw'Sum : w' 0 + w' 1 + w' 2 + w' 3 + w' 4 = 12 := by
    have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    have hsum : ∑ i : Fin 5, w' i = ∑ i : Fin 5, w i := by
      simpa [w', Function.comp_def] using Equiv.sum_comp e w
    have hwSum : ∑ i : Fin 5, w i = 12 := by
      rw [huniv]
      simp [hw]
      norm_num
    have hw'Fin : ∑ i : Fin 5, w' i = w' 0 + w' 1 + w' 2 + w' 3 + w' 4 := by
      rw [huniv]
      simp [add_assoc]
    linarith
  have h1 : w' 1 = 3 := by
    rcases hw'Vals 1 with h | h
    · exact h
    · have h2 : w' 2 ≤ 2 := h ▸ hw'Anti (by decide : (1 : Fin 5) ≤ 2)
      have h3 : w' 3 ≤ 2 := h ▸ hw'Anti (by decide : (1 : Fin 5) ≤ 3)
      have h4 : w' 4 ≤ 2 := h ▸ hw'Anti (by decide : (1 : Fin 5) ≤ 4)
      have h0 : w' 0 ≤ 3 := by rcases hw'Vals 0 with h0' | h0' <;> linarith
      linarith
  have h0 : w' 0 = 3 := by
    have hge : 3 ≤ w' 0 := h1 ▸ hw'Anti (by decide : (0 : Fin 5) ≤ 1)
    rcases hw'Vals 0 with h | h <;> linarith
  have h2 : w' 2 = 2 := by
    rcases hw'Vals 2 with h | h
    · have h3 : 2 ≤ w' 3 := by rcases hw'Vals 3 with h3' | h3' <;> linarith
      have h4 : 2 ≤ w' 4 := by rcases hw'Vals 4 with h4' | h4' <;> linarith
      linarith
    · exact h
  have h3 : w' 3 = 2 := by
    have hle : w' 3 ≤ 2 := h2 ▸ hw'Anti (by decide : (2 : Fin 5) ≤ 3)
    rcases hw'Vals 3 with h | h <;> linarith
  have h4 : w' 4 = 2 := by
    have hle : w' 4 ≤ 2 := h2 ▸ hw'Anti (by decide : (2 : Fin 5) ≤ 4)
    rcases hw'Vals 4 with h | h <;> linarith
  let ls : Fin 5 → Fin 2 := Cslib.Algorithms.Lean.Scheduling.listSchedule (m := 2) w'
  have hls : Cslib.Algorithms.Lean.Scheduling.IsListSchedule w' ls :=
    Cslib.Algorithms.Lean.Scheduling.isListSchedule_listSchedule w'
  have hloadF : ∀ i : Fin 2, Cslib.Algorithms.Lean.Scheduling.load w f i =
      Cslib.Algorithms.Lean.Scheduling.load w' ls i := by
    intro i
    have hcomp := Cslib.Algorithms.Lean.Scheduling.load_comp_perm w f e i
    have hfEq : f ∘ e = ls := by
      funext x
      change (Cslib.Algorithms.Lean.Scheduling.lptSchedule (m := 2) w) (e x) = ls x
      rw [Cslib.Algorithms.Lean.Scheduling.lptSchedule_def]
      simp [w', ls, e]
    rw [← hcomp, hfEq]
  have hp1 : ∀ i : Fin 2,
      Cslib.Algorithms.Lean.Scheduling.prefixLoad w' ls 1 i = if ls 0 = i then 3 else 0 := by
    intro i
    have hs := Cslib.Algorithms.Lean.Scheduling.prefixLoad_succ w' ls 0 i
    simp only [Fin.val_zero, zero_add, Cslib.Algorithms.Lean.Scheduling.prefixLoad_zero, h0] at hs
    exact hs
  have hls1 : ls 1 ≠ ls 0 := by
    intro heq
    have hle := hls.prefixLoad_le 1 (1 - ls 0)
    simp only [Fin.val_one] at hle
    rw [hp1, hp1, heq] at hle
    have hne : ls 0 ≠ 1 - ls 0 := by
      rcases (by omega : (ls 0).val = 0 ∨ (ls 0).val = 1) with hz | ho
      · rw [show ls 0 = 0 from Fin.ext hz]; decide
      · rw [show ls 0 = 1 from Fin.ext ho]; decide
    simp [hne] at hle
    norm_num at hle
  have hp2 : ∀ i : Fin 2, Cslib.Algorithms.Lean.Scheduling.prefixLoad w' ls 2 i = 3 := by
    intro i
    have hs := Cslib.Algorithms.Lean.Scheduling.prefixLoad_succ w' ls 1 i
    simp only [Fin.val_one, show (1 : ℕ) + 1 = 2 from rfl] at hs
    rw [hs, hp1, h1]
    rcases (by omega : (ls 0).val = 0 ∨ (ls 0).val = 1) with hz | ho
    · have h0eq : ls 0 = 0 := Fin.ext hz
      have h1eq : ls 1 = 1 := by
        rcases (by omega : (ls 1).val = 0 ∨ (ls 1).val = 1) with hz1 | ho1
        · exact (hls1 ((Fin.ext hz1).trans h0eq.symm)).elim
        · exact Fin.ext ho1
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hiz | hio
      · have hi : i = 0 := Fin.ext hiz; subst hi; simp [h0eq, h1eq]
      · have hi : i = 1 := Fin.ext hio; subst hi; simp [h0eq, h1eq]
    · have h0eq : ls 0 = 1 := Fin.ext ho
      have h1eq : ls 1 = 0 := by
        rcases (by omega : (ls 1).val = 0 ∨ (ls 1).val = 1) with hz1 | ho1
        · exact Fin.ext hz1
        · exact (hls1 ((Fin.ext ho1).trans h0eq.symm)).elim
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hiz | hio
      · have hi : i = 0 := Fin.ext hiz; subst hi; simp [h0eq, h1eq]
      · have hi : i = 1 := Fin.ext hio; subst hi; simp [h0eq, h1eq]
  have hp3 : ∀ i : Fin 2,
      Cslib.Algorithms.Lean.Scheduling.prefixLoad w' ls 3 i = 3 + if ls 2 = i then 2 else 0 := by
    intro i
    have hs := Cslib.Algorithms.Lean.Scheduling.prefixLoad_succ w' ls 2 i
    simp only [Fin.val_two, show (2 : ℕ) + 1 = 3 from rfl] at hs
    rw [hs, hp2, h2]
  have hls3 : ls 3 ≠ ls 2 := by
    intro heq
    have hle := hls.prefixLoad_le 3 (1 - ls 2)
    have h3val : (3 : Fin 5).val = 3 := rfl
    rw [h3val, hp3, hp3, heq] at hle
    have hne : ls 2 ≠ 1 - ls 2 := by
      rcases (by omega : (ls 2).val = 0 ∨ (ls 2).val = 1) with hz | ho
      · rw [show ls 2 = 0 from Fin.ext hz]; decide
      · rw [show ls 2 = 1 from Fin.ext ho]; decide
    simp [hne] at hle
    norm_num at hle
  have hp4 : ∀ i : Fin 2, Cslib.Algorithms.Lean.Scheduling.prefixLoad w' ls 4 i = 5 := by
    intro i
    have hs := Cslib.Algorithms.Lean.Scheduling.prefixLoad_succ w' ls 3 i
    have h3val : (3 : Fin 5).val = 3 := rfl
    rw [h3val] at hs
    change Cslib.Algorithms.Lean.Scheduling.prefixLoad w' ls 4 i = _ at hs
    rw [hs, hp3, h3]
    rcases (by omega : (ls 2).val = 0 ∨ (ls 2).val = 1) with hz | ho
    · have h2eq : ls 2 = 0 := Fin.ext hz
      have h3eq : ls 3 = 1 := by
        rcases (by omega : (ls 3).val = 0 ∨ (ls 3).val = 1) with hz3 | ho3
        · exact (hls3 ((Fin.ext hz3).trans h2eq.symm)).elim
        · exact Fin.ext ho3
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hiz | hio
      · have hi : i = 0 := Fin.ext hiz; subst hi; simp [h2eq, h3eq]; norm_num
      · have hi : i = 1 := Fin.ext hio; subst hi; simp [h2eq, h3eq]; norm_num
    · have h2eq : ls 2 = 1 := Fin.ext ho
      have h3eq : ls 3 = 0 := by
        rcases (by omega : (ls 3).val = 0 ∨ (ls 3).val = 1) with hz3 | ho3
        · exact Fin.ext hz3
        · exact (hls3 ((Fin.ext ho3).trans h2eq.symm)).elim
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hiz | hio
      · have hi : i = 0 := Fin.ext hiz; subst hi; simp [h2eq, h3eq]; norm_num
      · have hi : i = 1 := Fin.ext hio; subst hi; simp [h2eq, h3eq]; norm_num
  have hloadCases :
      (Cslib.Algorithms.Lean.Scheduling.load w f 0 = 7 ∧
        Cslib.Algorithms.Lean.Scheduling.load w f 1 = 5) ∨
      (Cslib.Algorithms.Lean.Scheduling.load w f 0 = 5 ∧
        Cslib.Algorithms.Lean.Scheduling.load w f 1 = 7) := by
    have h5 : ∀ i : Fin 2,
        Cslib.Algorithms.Lean.Scheduling.load w f i = 5 + if ls 4 = i then 2 else 0 := by
      intro i
      rw [hloadF i, ← Cslib.Algorithms.Lean.Scheduling.prefixLoad_of_le w' ls (le_refl 5) i]
      have hs := Cslib.Algorithms.Lean.Scheduling.prefixLoad_succ w' ls 4 i
      have h4val : (4 : Fin 5).val = 4 := rfl
      rw [h4val] at hs
      change Cslib.Algorithms.Lean.Scheduling.prefixLoad w' ls 5 i = _ at hs
      rw [hs, hp4, h4]
    rcases (by omega : (ls 4).val = 0 ∨ (ls 4).val = 1) with h4z | h4o
    · have h4eq : ls 4 = 0 := Fin.ext h4z
      left
      simp [h5, h4eq]; norm_num
    · have h4eq : ls 4 = 1 := Fin.ext h4o
      right
      simp [h5, h4eq]; norm_num
  have hfSpread : maxMinusMin f = 2 := by
    rcases hloadCases with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩
    · have hSup : Finset.univ.sup' Finset.univ_nonempty
          (Cslib.Algorithms.Lean.Scheduling.load w f) = 7 := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro i _
          rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
          · rw [show i = 0 from Fin.ext hi, hf0]
          · rw [show i = 1 from Fin.ext hi, hf1]; norm_num
        · rw [← hf0]
          exact Finset.le_sup' (Cslib.Algorithms.Lean.Scheduling.load w f) (Finset.mem_univ 0)
      have hInf : Finset.univ.inf' Finset.univ_nonempty
          (Cslib.Algorithms.Lean.Scheduling.load w f) = 5 := by
        apply le_antisymm
        · rw [← hf1]
          exact Finset.inf'_le (Cslib.Algorithms.Lean.Scheduling.load w f) (Finset.mem_univ 1)
        · rw [Finset.le_inf'_iff]
          intro i _
          rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
          · rw [show i = 0 from Fin.ext hi, hf0]; norm_num
          · rw [show i = 1 from Fin.ext hi, hf1]
      dsimp only [maxMinusMin]
      rw [hSup, hInf]
      norm_num
    · have hSup : Finset.univ.sup' Finset.univ_nonempty
          (Cslib.Algorithms.Lean.Scheduling.load w f) = 7 := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro i _
          rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
          · rw [show i = 0 from Fin.ext hi, hf0]; norm_num
          · rw [show i = 1 from Fin.ext hi, hf1]
        · rw [← hf1]
          exact Finset.le_sup' (Cslib.Algorithms.Lean.Scheduling.load w f) (Finset.mem_univ 1)
      have hInf : Finset.univ.inf' Finset.univ_nonempty
          (Cslib.Algorithms.Lean.Scheduling.load w f) = 5 := by
        apply le_antisymm
        · rw [← hf0]
          exact Finset.inf'_le (Cslib.Algorithms.Lean.Scheduling.load w f) (Finset.mem_univ 0)
        · rw [Finset.le_inf'_iff]
          intro i _
          rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
          · rw [show i = 0 from Fin.ext hi, hf0]
          · rw [show i = 1 from Fin.ext hi, hf1]; norm_num
      dsimp only [maxMinusMin]
      rw [hSup, hInf]
      norm_num
  let σ : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]
  have hσ0 : Cslib.Algorithms.Lean.Scheduling.load w σ 0 = 6 := by
    have hfilt : Finset.univ.filter (fun j : Fin 5 ↦ σ j = 0) = {0, 1} := by decide
    rw [Cslib.Algorithms.Lean.Scheduling.load_def, hfilt]
    simp [hw]
    norm_num
  have hσ1 : Cslib.Algorithms.Lean.Scheduling.load w σ 1 = 6 := by
    have hfilt : Finset.univ.filter (fun j : Fin 5 ↦ σ j = 1) = {2, 3, 4} := by decide
    rw [Cslib.Algorithms.Lean.Scheduling.load_def, hfilt]
    simp [hw]
    norm_num
  have hσSup :
      Finset.univ.sup' Finset.univ_nonempty (Cslib.Algorithms.Lean.Scheduling.load w σ) = 6 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
      · rw [show i = 0 from Fin.ext hi, hσ0]
      · rw [show i = 1 from Fin.ext hi, hσ1]
    · rw [← hσ0]
      exact Finset.le_sup' (Cslib.Algorithms.Lean.Scheduling.load w σ) (Finset.mem_univ 0)
  have hσInf :
      Finset.univ.inf' Finset.univ_nonempty (Cslib.Algorithms.Lean.Scheduling.load w σ) = 6 := by
    apply le_antisymm
    · rw [← hσ0]
      exact Finset.inf'_le (Cslib.Algorithms.Lean.Scheduling.load w σ) (Finset.mem_univ 0)
    · rw [Finset.le_inf'_iff]
      intro i _
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
      · rw [show i = 0 from Fin.ext hi, hσ0]
      · rw [show i = 1 from Fin.ext hi, hσ1]
  refine ⟨hdisj, σ, ?_, ?_⟩
  · dsimp only [maxMinusMin]
    rw [hσSup, hσInf]
    norm_num
  · rw [hfSpread]
    dsimp only [maxMinusMin]
    rw [hσSup, hσInf]
    norm_num

end LoadBalancing

/-! ### Algorithms 5 & 6 (`landmark-coll`) and Ring Ghost Queries (`landmark-ring`) -/

section LandmarkingAlgorithms

variable {X : Type*} [MetricSpace X]

/-- Local Voronoi cell section `V^(k)_i = V_i ∩ P^(k)` held by processor `k` (`main.tex:474`). -/
noncomputable def localVoronoiSection {N m : ℕ} (chunks : Fin N → Finset X)
    (V : Fin m → Finset X) (i : Fin m) (k : Fin N) : Finset X := by
  classical exact V i ∩ chunks k

/-- Coalesced Voronoi cell `Ṽ_i = ⋃_{k=0}^{N-1} V^(k)_i` assembled in Algorithm 5
(`alg:inside`, `main.tex:409`). -/
noncomputable def coalescedVoronoiCell {N m : ℕ} (chunks : Fin N → Finset X)
    (V : Fin m → Finset X) (i : Fin m) : Finset X := by
  classical exact Finset.univ.biUnion fun k : Fin N ↦ localVoronoiSection chunks V i k

omit [MetricSpace X] in
/-- Exactness of Voronoi cell coalescing (`main.tex:409`): for any processor partition of `P` and
cell `V_i ⊆ P`, `Ṽ_i = V_i`. -/
theorem coalescedVoronoiCell_eq {P : Finset X} {N m : ℕ} {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {V : Fin m → Finset X}
    (hsub : ∀ i, V i ⊆ P) (i : Fin m) :
    coalescedVoronoiCell chunks V i = V i := by
  classical
  ext p
  simp only [coalescedVoronoiCell, localVoronoiSection, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_inter]
  constructor
  · rintro ⟨_, hpV, _⟩
    exact hpV
  · intro hpV
    obtain ⟨k, hpk⟩ := hPart.cover p (hsub i hpV)
    exact ⟨k, hpV, hpk⟩

/-- Voronoi center indices `C^(j) = f⁻¹(j)` assigned to processor `j` (`main.tex:391`). -/
def assignedCenters {N m : ℕ} (f : Fin m → Fin N) (j : Fin N) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ f i = j

/-- Intra-cell `ε`-neighbors computed by processor `j` in Algorithm 5 (`alg:inside`,
`main.tex:393, 408-414`): for each assigned cell `i ∈ f⁻¹(j)`, queries every `p ∈ Ṽ_i` against
the local cover tree `cellTrees i`. -/
def intraCellProcEdges {N m : ℕ} (chunks : Fin N → Finset X) (V : Fin m → Finset X)
    (f : Fin m → Fin N) (cellTrees : Fin m → Option (RadiusTree X)) (ε : ℝ)
    (j : Fin N) : Set (X × X) :=
  {pq | ∃ i ∈ assignedCenters f j,
    pq.2 ∈ coalescedVoronoiCell chunks V i ∧ pq.1 ∈ queryLocalTree (cellTrees i) pq.2 ε}

/-- Exactness of Algorithm 5 (`alg:inside`, `main.tex:376-416`): across all processors `j`, the
intra-cell phase computes exactly all same-cell `ε`-neighbor pairs. -/
theorem intraCell_exact {P : Finset X} {N m : ℕ} {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) (f : Fin m → Fin N)
    {cellTrees : Fin m → Option (RadiusTree X)}
    (hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i)) (ε : ℝ) :
    (⋃ j : Fin N, intraCellProcEdges chunks V f cellTrees ε j) =
      {pq | ∃ i : Fin m, pq.1 ∈ V i ∧ pq.2 ∈ V i ∧ dist pq.1 pq.2 ≤ ε} := by
  ext ⟨p, q⟩
  simp only [Set.mem_iUnion, intraCellProcEdges, assignedCenters, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, i, _, hqCoal, hpQuery⟩
    rw [coalescedVoronoiCell_eq hPart hV.subset i] at hqCoal
    rw [queryLocalTree_eq_ballIn (hTrees i), coalescedVoronoiCell_eq hPart hV.subset i,
      mem_ballIn_iff] at hpQuery
    exact ⟨i, hpQuery.1, hqCoal, by simpa [dist_comm] using hpQuery.2⟩
  · rintro ⟨i, hpV, hqV, hdpq⟩
    refine ⟨f i, i, rfl, ?_, ?_⟩
    · rwa [coalescedVoronoiCell_eq hPart hV.subset i]
    · rw [queryLocalTree_eq_ballIn (hTrees i), coalescedVoronoiCell_eq hPart hV.subset i,
        mem_ballIn_iff]
      exact ⟨hpV, by simpa [dist_comm] using hdpq⟩

/-- Replication-tree query `G(p) = B(p, d(p, C) + 2ε) ∩ C` in Algorithm 6
(`alg:landmark_coll`, `main.tex:435`). -/
noncomputable def repQueryCenters {m : ℕ} (repTree : Option (RadiusTree X))
    (c : Fin m → X) (ε : ℝ) (p : X) : Finset X :=
  queryLocalTree repTree p (Metric.infDist p (Set.range c) + 2 * ε)

/-- Points in processor `k`'s initial chunk `P^(k)` identified as `ε`-ghosts for cell `i` via
`repTree` (`main.tex:434-448`). -/
noncomputable def sentGhostSection {N m : ℕ} (chunks : Fin N → Finset X) (c : Fin m → X)
    (V : Fin m → Finset X) (repTree : Option (RadiusTree X)) (ε : ℝ)
    (i : Fin m) (k : Fin N) : Finset X := by
  classical
  exact (chunks k).filter fun p ↦ p ∉ V i ∧ c i ∈ repQueryCenters repTree c ε p

/-- Coalesced ghost set `G^ε_i` assembled on processor `f(i)` in Algorithm 6
(`alg:landmark_coll`, `main.tex:453`). -/
noncomputable def coalescedGhostPoints {N m : ℕ} (chunks : Fin N → Finset X) (c : Fin m → X)
    (V : Fin m → Finset X) (repTree : Option (RadiusTree X)) (ε : ℝ) (i : Fin m) : Finset X := by
  classical
  exact Finset.univ.biUnion fun k : Fin N ↦ sentGhostSection chunks c V repTree ε i k

/-- Exactness of collective ghost-point coalescing (`main.tex:433-453`): when `repTree` is a valid
cover tree on `C = {c_1, …, c_m}`, the coalesced ghost set equals `G^ε_i`. -/
theorem coalescedGhostPoints_eq_ghostPoints {P : Finset X} {N m : ℕ}
    {chunks : Fin N → Finset X} (hPart : IsProcessorPartition P chunks)
    {c : Fin m → X} {V : Fin m → Finset X} {repTree : Option (RadiusTree X)}
    (hRep : IsValidLocalTree repTree (by classical exact Finset.univ.image c))
    (ε : ℝ) (i : Fin m) :
    coalescedGhostPoints chunks c V repTree ε i = ghostPoints P c V ε i := by
  classical
  ext p
  simp only [coalescedGhostPoints, sentGhostSection, repQueryCenters, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_filter, queryLocalTree_eq_ballIn hRep, mem_ballIn_iff,
    Finset.mem_image, mem_ghostPoints_iff]
  constructor
  · rintro ⟨k, hpk, hpNotV, ⟨_, hdist⟩⟩
    exact ⟨hPart.subset k hpk, hpNotV, hdist⟩
  · rintro ⟨hpP, hpNotV, hdist⟩
    obtain ⟨k, hpk⟩ := hPart.cover p hpP
    exact ⟨k, hpk, hpNotV, ⟨⟨i, rfl⟩, hdist⟩⟩

/-- Inter-cell `ε`-neighbors computed by processor `j` in Algorithm 6 (`alg:landmark_coll`,
`main.tex:431, 452-457`): for each assigned cell `i ∈ f⁻¹(j)`, queries every ghost point
`p ∈ G^ε_i` against `cellTrees i` to find `(q, p) ∈ Ṽ_i × G^ε_i` with `d(q, p) ≤ ε`. -/
def collectiveGhostProcEdges {N m : ℕ} (chunks : Fin N → Finset X) (c : Fin m → X)
    (V : Fin m → Finset X) (f : Fin m → Fin N) (repTree : Option (RadiusTree X))
    (cellTrees : Fin m → Option (RadiusTree X)) (ε : ℝ) (j : Fin N) : Set (X × X) :=
  {qp | ∃ i ∈ assignedCenters f j,
    qp.2 ∈ coalescedGhostPoints chunks c V repTree ε i ∧
    qp.1 ∈ queryLocalTree (cellTrees i) qp.2 ε}

/-- **End-to-End Exactness of `landmark-coll`** (Algorithms 5 and 6, `main.tex:376-460, 469-509`):
the union of intra-cell edges from Algorithm 5 and collective ghost edges from Algorithm 6 across
all processors recovers the exact full `ε`-near neighbor graph `epsilonEdgeSet P ε`. -/
theorem landmarkColl_exact {P : Finset X} {N m : ℕ} {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) (f : Fin m → Fin N)
    {repTree : Option (RadiusTree X)}
    (hRep : IsValidLocalTree repTree (by classical exact Finset.univ.image c))
    {cellTrees : Fin m → Option (RadiusTree X)}
    (hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i)) (ε : ℝ) :
    (⋃ j : Fin N, intraCellProcEdges chunks V f cellTrees ε j) ∪
      (⋃ j : Fin N, collectiveGhostProcEdges chunks c V f repTree cellTrees ε j) =
      epsilonEdgeSet P ε := by
  ext ⟨q, p⟩
  rw [Set.mem_union, intraCell_exact hPart hV f hTrees ε]
  simp only [Set.mem_iUnion, collectiveGhostProcEdges, assignedCenters, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    coalescedGhostPoints_eq_ghostPoints hPart hRep ε,
    queryLocalTree_eq_ballIn (hTrees _), coalescedVoronoiCell_eq hPart hV.subset,
    mem_ballIn_iff, mem_ghostPoints_iff, mem_epsilonEdgeSet_iff]
  constructor
  · rintro (⟨i, hqV, hpV, hqp⟩ | ⟨_, i, _, ⟨hpP, _, _⟩, hqV, hpq⟩)
    · exact ⟨hV.subset i hqV, hV.subset i hpV, hqp⟩
    · exact ⟨hV.subset i hqV, hpP, by simpa [dist_comm] using hpq⟩
  · rintro ⟨hqP, hpP, hqp⟩
    obtain ⟨i, hqi⟩ := hV.cover q hqP
    by_cases hpi : p ∈ V i
    · exact Or.inl ⟨i, hqi, hpi, hqp⟩
    · refine Or.inr ⟨f i, i, rfl, ?_, hqi, by simpa [dist_comm] using hqp⟩
      have hghost := mem_ghostPoints_of_interCell_neighbor hV hpP hpi hqi
        (by simpa [dist_comm] using hqp)
      exact mem_ghostPoints_iff.mp hghost

/-- Intra-cell edges (Algorithm 5) and collective ghost edges (Algorithm 6) are pairwise disjoint:
every edge `(q, p) ∈ epsilonEdgeSet P ε` is reported in exactly one phase. -/
theorem landmarkColl_disjoint {P : Finset X} {N m : ℕ} {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) (f : Fin m → Fin N)
    {repTree : Option (RadiusTree X)}
    (hRep : IsValidLocalTree repTree (by classical exact Finset.univ.image c))
    {cellTrees : Fin m → Option (RadiusTree X)}
    (hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i)) (ε : ℝ) :
    Disjoint (⋃ j : Fin N, intraCellProcEdges chunks V f cellTrees ε j)
      (⋃ j : Fin N, collectiveGhostProcEdges chunks c V f repTree cellTrees ε j) := by
  rw [Set.disjoint_left]
  rintro ⟨q, p⟩ hIntra hGhost
  rw [intraCell_exact hPart hV f hTrees ε] at hIntra
  obtain ⟨i, hqi, hpi, _⟩ := hIntra
  simp only [Set.mem_iUnion, collectiveGhostProcEdges, assignedCenters, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    coalescedGhostPoints_eq_ghostPoints hPart hRep ε,
    queryLocalTree_eq_ballIn (hTrees _), coalescedVoronoiCell_eq hPart hV.subset,
    mem_ballIn_iff, mem_ghostPoints_iff] at hGhost
  obtain ⟨_, l, _, ⟨_, hpNotVl, _⟩, hql, _⟩ := hGhost
  have hil : i = l := by
    by_contra hne
    exact Finset.disjoint_left.mp (hV.disjoint hne) hqi hql
  subst hil
  exact hpNotVl hpi

/-- Set of Voronoi center points `{c_i : f(i) = j}` assigned to processor `j`
(`C^(j)` at `main.tex:391`). -/
noncomputable def assignedCenterPoints {N m : ℕ} (c : Fin m → X) (f : Fin m → Fin N)
    (j : Fin N) : Finset X := by
  classical exact (assignedCenters f j).image c

/-- Inter-cell `ε`-neighbors computed by processor `j` in Ring Ghost Queries (`landmark-ring`,
`main.tex:510-511`, repaired to query against the assigned-center tree `T(C^(j))` over all `N`
ring shifts). -/
def ringGhostProcEdges {N m : ℕ} (hN : 0 < N) (chunks : Fin N → Finset X) (c : Fin m → X)
    (V : Fin m → Finset X) (f : Fin m → Fin N)
    (centerTrees : Fin N → Option (RadiusTree X))
    (cellTrees : Fin m → Option (RadiusTree X)) (ε : ℝ) (j : Fin N) : Set (X × X) :=
  ⋃ step ∈ Finset.range N,
    {qp | qp.2 ∈ ringState hN chunks step j ∧
      ∃ i ∈ assignedCenters f j,
        qp.2 ∉ V i ∧
        c i ∈ queryLocalTree (centerTrees j) qp.2 (Metric.infDist qp.2 (Set.range c) + 2 * ε) ∧
        qp.1 ∈ queryLocalTree (cellTrees i) qp.2 ε}

/-- **End-to-End Exactness of `landmark-ring`** (`main.tex:510-511`, repaired to use assigned
centers `C^(j)`): combining Algorithm 5 and Ring Ghost Queries over `N` shifts recovers the exact
full `ε`-near neighbor graph `epsilonEdgeSet P ε`. -/
theorem landmarkRing_exact {P : Finset X} {N m : ℕ} (hN : 0 < N) {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) (f : Fin m → Fin N)
    {centerTrees : Fin N → Option (RadiusTree X)}
    (hCenters : ∀ j, IsValidLocalTree (centerTrees j) (assignedCenterPoints c f j))
    {cellTrees : Fin m → Option (RadiusTree X)}
    (hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i)) (ε : ℝ) :
    (⋃ j : Fin N, intraCellProcEdges chunks V f cellTrees ε j) ∪
      (⋃ j : Fin N, ringGhostProcEdges hN chunks c V f centerTrees cellTrees ε j) =
      epsilonEdgeSet P ε := by
  classical
  ext ⟨q, p⟩
  rw [Set.mem_union, intraCell_exact hPart hV f hTrees ε]
  simp only [Set.mem_iUnion, ringGhostProcEdges, Finset.mem_range, Set.mem_ofPred_eq,
    ringState_eq_chunk hN chunks, queryLocalTree_eq_ballIn (hCenters _),
    queryLocalTree_eq_ballIn (hTrees _), coalescedVoronoiCell_eq hPart hV.subset,
    mem_ballIn_iff, assignedCenterPoints, assignedCenters, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_epsilonEdgeSet_iff]
  constructor
  · rintro (⟨i, hqV, hpV, hqp⟩ | ⟨_, _, _, hpChunk, i, _, _, _, hqV, hpq⟩)
    · exact ⟨hV.subset i hqV, hV.subset i hpV, hqp⟩
    · exact ⟨hV.subset i hqV, hPart.subset _ hpChunk, by simpa [dist_comm] using hpq⟩
  · rintro ⟨hqP, hpP, hqp⟩
    obtain ⟨i, hqi⟩ := hV.cover q hqP
    by_cases hpi : p ∈ V i
    · exact Or.inl ⟨i, hqi, hpi, hqp⟩
    · obtain ⟨k, hpk⟩ := hPart.cover p hpP
      let j : Fin N := f i
      let step : ℕ := (k.val + N - j.val) % N
      have hstepLt : step < N := Nat.mod_lt _ hN
      have hidx : ringChunkIdx N hN step j = k := ringChunkIdx_sub_add hN j k
      have hghost := mem_ghostPoints_of_interCell_neighbor hV hpP hpi hqi
        (by simpa [dist_comm] using hqp)
      have hdist := (mem_ghostPoints_iff.mp hghost).2.2
      exact Or.inr ⟨j, step, hstepLt, by rwa [hidx], i, rfl, hpi, ⟨⟨i, rfl, rfl⟩, hdist⟩, hqi,
        by simpa [dist_comm] using hqp⟩

/-- Concrete 2-processor witness of the center-set discrepancy at `main.tex:511`: using the literal
initial-chunk intersection `C ∩ P^(j)` instead of assigned centers `C^(j)` to build processor
`j`'s local center tree causes `landmark-ring` to miss the inter-cell `ε`-neighbor `(2, 3)`. -/
theorem counterexample_ringGhost_initialCenters_incomplete :
    let P : Finset ℝ := {0, 1, 2, 3}
    let chunks : Fin 2 → Finset ℝ := ![{0, 1}, {2, 3}]
    let c : Fin 2 → ℝ := ![2, 3]
    let V : Fin 2 → Finset ℝ := voronoiCell P c
    let f : Fin 2 → Fin 2 := id
    let initCenterTrees : Fin 2 → Option (RadiusTree ℝ) := fun j ↦
      buildLocalTree (Finset.univ.image c ∩ chunks j) 1 le_rfl
    let cellTrees : Fin 2 → Option (RadiusTree ℝ) := fun i ↦
      buildLocalTree (coalescedVoronoiCell chunks V i) 1 le_rfl
    IsProcessorPartition P chunks ∧
    IsVoronoiPartition P c V ∧
    ((2 : ℝ), (3 : ℝ)) ∈ epsilonEdgeSet P 1 ∧
    ((2 : ℝ), (3 : ℝ)) ∉ (⋃ j : Fin 2, intraCellProcEdges chunks V f cellTrees 1 j) ∪
      (⋃ j : Fin 2, ringGhostProcEdges (by decide : 0 < 2) chunks c V f initCenterTrees
        cellTrees 1 j) := by
  intro P chunks c V f initCenterTrees cellTrees
  have hPart : IsProcessorPartition P chunks := {
    subset := by
      intro j
      fin_cases j <;> simp [P, chunks, Finset.subset_iff]
    disjoint := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [chunks] at hij ⊢
    cover := by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp [chunks]⟩
      · exact ⟨0, by simp [chunks]⟩
      · exact ⟨1, by simp [chunks]⟩
      · exact ⟨1, by simp [chunks]⟩
  }
  have hV : IsVoronoiPartition P c V := isVoronoiPartition_voronoiCell P (by decide) c
  have hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i) :=
    fun i ↦ buildLocalTree_isValid _ 1 le_rfl
  have hInitTrees : ∀ j, IsValidLocalTree (initCenterTrees j) (Finset.univ.image c ∩ chunks j) :=
    fun j ↦ buildLocalTree_isValid _ 1 le_rfl
  have h2V0 : (2 : ℝ) ∈ V 0 := by
    refine mem_voronoiCell_iff.mpr ⟨by simp [P], fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> norm_num [c, Real.dist_eq]
    · exact (Nat.not_lt_zero j.val hj).elim
  have h3V1 : (3 : ℝ) ∈ V 1 := by
    refine mem_voronoiCell_iff.mpr ⟨by simp [P], fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> norm_num [c, Real.dist_eq]
    · have hj0 : j = 0 := by ext; omega
      subst hj0
      norm_num [c, Real.dist_eq]
  have h3NotV0 : (3 : ℝ) ∉ V 0 := Finset.disjoint_right.mp (hV.disjoint (by decide)) h3V1
  have h2NotV1 : (2 : ℝ) ∉ V 1 := Finset.disjoint_left.mp (hV.disjoint (by decide)) h2V0
  refine ⟨hPart, hV, ?_, ?_⟩
  · refine mem_epsilonEdgeSet_iff.mpr ⟨by simp [P], by simp [P], ?_⟩
    norm_num [Real.dist_eq]
  · rintro (hIntra | hGhost)
    · rw [intraCell_exact hPart hV f hTrees 1] at hIntra
      obtain ⟨i, h2i, h3i, _⟩ := hIntra
      fin_cases i
      · exact h3NotV0 h3i
      · exact h2NotV1 h2i
    · simp only [Set.mem_iUnion, ringGhostProcEdges, Finset.mem_range, Set.mem_ofPred_eq,
        queryLocalTree_eq_ballIn (hInitTrees _), queryLocalTree_eq_ballIn (hTrees _),
        coalescedVoronoiCell_eq hPart hV.subset, mem_ballIn_iff, assignedCenters,
        Finset.mem_filter, Finset.mem_univ, true_and, f, id_eq] at hGhost
      obtain ⟨j, _, _, _, i, hij, _, ⟨hmemInter, _⟩, h2i, _⟩ := hGhost
      subst hij
      fin_cases i
      · have h2Chunk0 : (2 : ℝ) ∈ chunks 0 := (Finset.mem_inter.mp hmemInter).2
        simp [chunks] at h2Chunk0
      · exact h2NotV1 h2i

end LandmarkingAlgorithms

attribute [nolint defsWithUnderscore]
  ghostPoints voronoiCellWeights voronoiLptAssignment coalescedVoronoiCell localVoronoiSection
  intraCellProcEdges repQueryCenters sentGhostSection coalescedGhostPoints
  collectiveGhostProcEdges assignedCenters assignedCenterPoints ringGhostProcEdges

end Papers.arxiv_2510_14147
