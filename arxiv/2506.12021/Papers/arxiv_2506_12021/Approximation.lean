module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Colli, "Monitoring graph edges via
   shortest paths: computational complexity and approximation algorithms", arXiv:2506.12021,
   https://arxiv.org/abs/2506.12021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12021.Verifier
public import CslibFrontier.Computability.Complexity.Problems.SetCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists

/-!
# Polynomial-Time `O(√(|V| ln |V|))`-Approximation Algorithm (`arXiv:2506.12021`, §6)

Formalizes **Algorithm `MEG-apx`** (`main.tex:506-530`) and **Theorem 6.1**
(`\label{minimizationGraph}`, `main.tex:532-585`) of Giordano Colli, *Monitoring graph edges via
shortest paths: computational complexity and approximation algorithms* (`arXiv:2506.12021`).

We first implement an executable polynomial-time unweighted greedy Set Cover algorithm
`greedySetCover : SetSystem → List ℕ` and prove it agrees identically with
`SetSystem.greedyIndices.map Fin.val`, certifying polynomial-time computability of the
`(1 + ln |U|)`-approximation algorithm for `minSetCover`.

We then build the edge-monitoring Set Cover instance `megSetSystem G` whose universe is the set of
undirected edges of `G` and whose candidate sets are the edges monitored by each unordered vertex
pair `{u, v}`. Running `greedySetCover` and collecting the endpoints of all chosen pairs yields
`megApx G`, which runs in polynomial time, produces a valid MEG-set of `G`, and satisfies the
explicit bound `|megApx G| ≤ 2 * √(|V(G)| * ln |V(G)|) * OPT_MEG(G)` on every finite graph `G`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2506_12021.greedySetCover`: polynomial-time unweighted greedy Set Cover.
* `Papers.arxiv_2506_12021.megSetSystem`: Set Cover instance of edge monitoring (`main.tex:510`).
* `Papers.arxiv_2506_12021.megApx`: **Algorithm `MEG-apx`** (`main.tex:506-530`).

## Main results

* `Papers.arxiv_2506_12021.greedySetCover_eq_greedyIndices`,
  `Papers.arxiv_2506_12021.computableInPolyTime_greedySetCover`,
  `Papers.arxiv_2506_12021.minSetCover_isApprox_greedySetCover`: poly-time greedy Set Cover.
* `Papers.arxiv_2506_12021.computableInPolyTime_megApx`,
  `Papers.arxiv_2506_12021.megApx_feasible`,
  `Papers.arxiv_2506_12021.megApx_card_bound`,
  `Papers.arxiv_2506_12021.megApx_isApprox`: **Theorem 6.1**.
-/

public section

namespace Papers.arxiv_2506_12021

open PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Unweighted Greedy Set Cover -/

/-- Deduplicate a list of natural numbers preserving first occurrence order. -/
def dedupNat (l : List ℕ) : List ℕ :=
  selectDistinct l (List.replicate l.length true)

private theorem mem_dedupNat {l : List ℕ} {x : ℕ} : x ∈ dedupNat l ↔ x ∈ l :=
  mem_selectDistinct_replicate

private theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup :=
  nodup_selectDistinct _ _

private theorem length_dedupNat (l : List ℕ) : (dedupNat l).length = l.toFinset.card :=
  length_selectDistinct_replicate l

private theorem toFinset_dedupNat (l : List ℕ) : (dedupNat l).toFinset = l.toFinset := by
  ext x; simp [mem_dedupNat]

private theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  unfold dedupNat
  fun_prop

/-- Number of elements of `R` covered by `A`. When `R` is `Nodup`, equals
`(A.toFinset ∩ R.toFinset).card`. -/
def coverGain (R A : List ℕ) : ℕ :=
  (R.filter fun u => decide (u ∈ A)).length

private theorem coverGain_eq_card_inter {R A : List ℕ} (hR : R.Nodup) :
    coverGain R A = (A.toFinset ∩ R.toFinset).card := by
  unfold coverGain
  rw [← List.toFinset_card_of_nodup (hR.filter _)]
  congr 1
  ext u
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter, and_comm]

/-- Scan `List.range S.sets.length` to pick the earliest index maximizing `coverGain R (S.sets[i])`,
returning `(bestIdx, bestGain)` (with `bestGain = 0` iff no set hits `R`). -/
def bestGreedyPair (S : SetSystem) (R : List ℕ) : ℕ × ℕ :=
  (List.range S.sets.length).foldl
    (fun acc i =>
      let g := coverGain R (S.sets.getD i [])
      if acc.2 < g then (i, g) else acc)
    (0, 0)

/-- One round of executable unweighted greedy Set Cover on state `(R, chosenRev)`. -/
def greedyStep (S : SetSystem) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let bp := bestGreedyPair S st.1
  if bp.2 = 0 then st
  else (st.1.filter fun u => !decide (u ∈ S.sets.getD bp.1 []), bp.1 :: st.2)

/-- Executable polynomial-time unweighted greedy Set Cover matching `SetSystem.greedyIndices`. -/
def greedySetCover (S : SetSystem) : List ℕ :=
  let R₀ := dedupNat S.ground
  ((greedyStep S)^[R₀.length] (R₀, [])).2.reverse

private theorem bestGreedyPair_foldl_props (S : SetSystem) (R : List ℕ) (n : ℕ) :
    let res := (List.range n).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)
    (∀ i < n, coverGain R (S.sets.getD i []) ≤ res.2) ∧
      (res.2 = 0 ↔ ∀ i < n, coverGain R (S.sets.getD i []) = 0) ∧
      (0 < res.2 →
        res.1 < n ∧ res.2 = coverGain R (S.sets.getD res.1 []) ∧
          ∀ j < res.1, coverGain R (S.sets.getD j []) < res.2) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    exact ⟨fun _ h => by omega, ⟨fun _ _ h => by omega, fun _ => trivial⟩, fun h => by omega⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hmax, hzero, hpos⟩ := ih
    set acc := (List.range n).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)
    dsimp only
    split_ifs with hlt
    · refine ⟨fun i hi => ?_, ?_, fun _ => ⟨Nat.lt_succ_self n, rfl, fun j hj => ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hin | rfl
        · exact (hmax i hin).trans hlt.le
        · exact le_rfl
      · constructor
        · intro h0; omega
        · intro hall; exact hall n (Nat.lt_succ_self n)
      · exact (hmax j hj).trans_lt hlt
    · have hle : coverGain R (S.sets.getD n []) ≤ acc.2 := not_lt.1 hlt
      refine ⟨fun i hi => ?_, ?_, fun hp => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hin | rfl
        · exact hmax i hin
        · exact hle
      · constructor
        · intro h0 i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hin | rfl
          · exact hzero.1 h0 i hin
          · omega
        · intro hall
          exact hzero.2 fun i hin => hall i (Nat.lt_succ_of_lt hin)
      · obtain ⟨h1, h2, h3⟩ := hpos hp
        exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

private theorem idxOf_lt_of_pairwise_lt {α : Type*} [LinearOrder α] {l : List α}
    (hp : l.Pairwise (· < ·)) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) :
    l.idxOf a < l.idxOf b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.1 ha with rfl | hax
    · rcases List.mem_cons.1 hb with rfl | hbx
      · exact absurd hab (lt_irrefl _)
      · have hne : a ≠ b := ne_of_lt hab
        simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
    · rcases List.mem_cons.1 hb with rfl | hbx
      · exact absurd (hp.1 a hax) (not_lt_of_gt hab)
      · have hne1 : x ≠ a := ne_of_lt (hp.1 a hax)
        have hne2 : x ≠ b := ne_of_lt (hp.1 b hbx)
        simp only [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2]
        exact Nat.succ_lt_succ (ih hp.2 hax hbx)

private theorem pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

/-- `bestGreedyPair S R` agrees identically with `Cslib.Algorithms.Lean.SetCover.bestSet` for unit
weights on `List.finRange S.sets.length`. -/
private theorem bestGreedyPair_spec_bestSet (S : SetSystem) {R : List ℕ} (hR : R.Nodup) :
    let bp := bestGreedyPair S R
    let bs := Cslib.Algorithms.Lean.SetCover.bestSet
      (fun i : Fin S.sets.length => S.sets[i].toFinset)
      (fun _ => (1 : ℝ)) (List.finRange S.sets.length) R.toFinset
    (bp.2 = 0 ↔ bs = none) ∧
      ∀ (i : Fin S.sets.length), bs = some i → bp.1 = i.1 ∧ 0 < bp.2 := by
  dsimp only [bestGreedyPair]
  obtain ⟨hmax, hzero, hpos⟩ := bestGreedyPair_foldl_props S R S.sets.length
  set bp := (List.range S.sets.length).foldl
    (fun acc i =>
      let g := coverGain R (S.sets.getD i [])
      if acc.2 < g then (i, g) else acc)
    (0, 0)
  have hgain (i : Fin S.sets.length) :
      coverGain R (S.sets.getD i.1 []) = (S.sets[i].toFinset ∩ R.toFinset).card := by
    rw [List.getD_eq_getElem _ _ i.isLt, coverGain_eq_card_inter hR, Fin.getElem_fin]
  have hnone : bp.2 = 0 ↔
      Cslib.Algorithms.Lean.SetCover.bestSet
        (fun i : Fin S.sets.length => S.sets[i].toFinset)
        (fun _ => (1 : ℝ)) (List.finRange S.sets.length) R.toFinset = none := by
    rw [Cslib.Algorithms.Lean.SetCover.bestSet_eq_none_iff, hzero]
    constructor
    · intro h j _
      rw [← Finset.card_eq_zero, ← hgain j]
      exact h j.1 j.isLt
    · intro h i hi
      rw [hgain ⟨i, hi⟩, h ⟨i, hi⟩ (List.mem_finRange _), Finset.card_empty]
  refine ⟨hnone, fun i hbs => ?_⟩
  have hbp_pos : 0 < bp.2 := by
    by_contra h0
    have heq0 : bp.2 = 0 := by omega
    rw [hnone.1 heq0] at hbs
    cases hbs
  obtain ⟨hbp_lt, hbp_gain, hbp_first⟩ := hpos hbp_pos
  obtain ⟨_, hi_ne, hi_min⟩ := Cslib.Algorithms.Lean.SetCover.bestSet_spec hbs
  have hi_pos : 0 < coverGain R (S.sets.getD i.1 []) := by
    rw [hgain i]
    exact hi_ne.card_pos
  have hbp_ne : ((S.sets[bp.1]'hbp_lt).toFinset ∩ R.toFinset).Nonempty := by
    rw [← Finset.card_pos, ← Fin.getElem_fin (i := ⟨bp.1, hbp_lt⟩), ← hgain ⟨bp.1, hbp_lt⟩,
      ← hbp_gain]
    exact hbp_pos
  have hcost_le := hi_min ⟨bp.1, hbp_lt⟩ (List.mem_finRange _) hbp_ne
  simp only [Cslib.Algorithms.Lean.SetCover.costPerUncovered, ← hgain] at hcost_le
  have hbp_le_i : bp.2 ≤ coverGain R (S.sets.getD i.1 []) := by
    rw [hbp_gain]
    have h1 : (0 : ℝ) < coverGain R (S.sets.getD i.1 []) := by exact_mod_cast hi_pos
    have h2 : (0 : ℝ) < coverGain R (S.sets.getD bp.1 []) := by
      rw [← hbp_gain]; exact_mod_cast hbp_pos
    have hreal : (coverGain R (S.sets.getD bp.1 []) : ℝ) ≤ coverGain R (S.sets.getD i.1 []) :=
      (one_div_le_one_div h1 h2).1 hcost_le
    exact_mod_cast hreal
  have hi_le_bp : coverGain R (S.sets.getD i.1 []) ≤ bp.2 := hmax i.1 i.isLt
  have hgain_eq : coverGain R (S.sets.getD i.1 []) = bp.2 := le_antisymm hi_le_bp hbp_le_i
  have hbp_le_idx : bp.1 ≤ i.1 := by
    by_contra hlt
    push Not at hlt
    have := hbp_first i.1 hlt
    omega
  have hi_le_idx : i.1 ≤ bp.1 := by
    by_contra hlt
    push Not at hlt
    let L := (List.finRange S.sets.length).filter fun j =>
      decide (S.sets[j].toFinset ∩ R.toFinset).Nonempty
    have hpair : L.Pairwise (· < ·) := (pairwise_lt_finRange S.sets.length).filter _
    have hmem_bp : (⟨bp.1, hbp_lt⟩ : Fin S.sets.length) ∈ L := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hbp_ne
    have hmem_i : i ∈ L := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hi_ne
    have hidx_lt : L.idxOf ⟨bp.1, hbp_lt⟩ < L.idxOf i :=
      idxOf_lt_of_pairwise_lt hpair hmem_bp hmem_i hlt
    have harg := (List.argmin_eq_some_iff.1 hbs).2.2 ⟨bp.1, hbp_lt⟩ hmem_bp
    have hcost_eq :
        Cslib.Algorithms.Lean.SetCover.costPerUncovered
          (fun j : Fin S.sets.length => S.sets[j].toFinset) (fun _ => (1 : ℝ)) R.toFinset
          ⟨bp.1, hbp_lt⟩ ≤
        Cslib.Algorithms.Lean.SetCover.costPerUncovered
          (fun j : Fin S.sets.length => S.sets[j].toFinset) (fun _ => (1 : ℝ)) R.toFinset i := by
      simp only [Cslib.Algorithms.Lean.SetCover.costPerUncovered, ← hgain, hgain_eq, ← hbp_gain]
      exact le_rfl
    have hidx_le : L.idxOf i ≤ L.idxOf ⟨bp.1, hbp_lt⟩ := harg hcost_eq
    omega
  exact ⟨le_antisymm hbp_le_idx hi_le_idx, hbp_pos⟩

private theorem greedyStep_iterate_eq_greedyLoop (S : SetSystem) (k : ℕ) :
    ∀ (R acc : List ℕ), R.Nodup →
      (((greedyStep S)^[k] (R, acc)).2.reverse =
        acc.reverse ++
          (Cslib.Algorithms.Lean.SetCover.greedyLoop
            (fun i : Fin S.sets.length => S.sets[i].toFinset) (fun _ => (1 : ℝ))
            (List.finRange S.sets.length) k R.toFinset).map Fin.val) := by
  induction k with
  | zero =>
    intro R acc _
    simp [Cslib.Algorithms.Lean.SetCover.greedyLoop]
  | succ k ih =>
    intro R acc hR
    rw [Function.iterate_succ_apply]
    unfold Cslib.Algorithms.Lean.SetCover.greedyLoop
    obtain ⟨hnone, hsome⟩ := bestGreedyPair_spec_bestSet S hR
    cases hbs : Cslib.Algorithms.Lean.SetCover.bestSet
        (fun i : Fin S.sets.length => S.sets[i].toFinset) (fun _ => (1 : ℝ))
        (List.finRange S.sets.length) R.toFinset with
    | none =>
      have h0 : (bestGreedyPair S R).2 = 0 := hnone.2 hbs
      have hstep0 : greedyStep S (R, acc) = (R, acc) := by
        simp [greedyStep, h0]
      rw [hstep0]
      simp only [List.map_nil, List.append_nil]
      have hfix : ∀ m : ℕ, (greedyStep S)^[m] (R, acc) = (R, acc) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply', ihm, hstep0]
      rw [hfix k]
    | some i =>
      obtain ⟨hidx, hpos⟩ := hsome i hbs
      have hne0 : (bestGreedyPair S R).2 ≠ 0 := by omega
      let R' := R.filter fun u => !decide (u ∈ S.sets.getD i.1 [])
      have hstep1 : greedyStep S (R, acc) = (R', i.1 :: acc) := by
        simp [greedyStep, hne0, hidx, R']
      rw [hstep1]
      have hR'_nodup : R'.Nodup := hR.filter _
      have hR'_finset : R'.toFinset = R.toFinset \ S.sets[i].toFinset := by
        ext u
        simp only [R', List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not, Finset.mem_sdiff, List.getD_eq_getElem _ _ i.isLt,
          Fin.getElem_fin]
      rw [ih R' (i.1 :: acc) hR'_nodup, hR'_finset]
      simp [List.reverse_cons]

/-- **`greedySetCover S` equals `S.greedyIndices.map Fin.val`** identically on every `SetSystem`. -/
theorem greedySetCover_eq_greedyIndices (S : SetSystem) :
    greedySetCover S = S.greedyIndices.map Fin.val := by
  unfold greedySetCover SetSystem.greedyIndices Cslib.Algorithms.Lean.SetCover.greedy
  dsimp only
  have hlen : (dedupNat S.ground).length = S.ground.toFinset.card := length_dedupNat S.ground
  have h := greedyStep_iterate_eq_greedyLoop S (dedupNat S.ground).length
    (dedupNat S.ground) [] (nodup_dedupNat S.ground)
  rw [toFinset_dedupNat, hlen] at h
  rw [hlen]
  simpa using h

/-- `greedySetCover` returns a valid cover list on every coverable `SetSystem`. -/
theorem greedySetCover_isCoverList {S : SetSystem} (hS : S.Coverable) :
    S.isCoverList (greedySetCover S) = true := by
  rw [greedySetCover_eq_greedyIndices, SetSystem.isCoverList_eq_true_iff]
  refine ⟨fun i hi => ?_, fun u hu => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact j.isLt
  · obtain ⟨j, hj, huj⟩ := S.greedyIndices_isCover hS u hu
    exact ⟨j.1, List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩, j.isLt, huj⟩

/-- `greedySetCover` achieves the `(1 + Real.log |U|)` approximation ratio on `minSetCover`. -/
theorem greedySetCover_length_le_one_add_log {S : SetSystem} (hS : S.Coverable) :
    ((greedySetCover S).length : ℝ) ≤ (1 + Real.log S.ground.toFinset.card) * S.optCoverSize := by
  rw [greedySetCover_eq_greedyIndices, List.length_map]
  exact S.greedyIndices_length_le_one_add_log hS

/-! ### Polynomial-Time Computability of `greedySetCover` -/

private theorem computableInPolyTime_coverGain :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => coverGain p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encUnary := by
  unfold coverGain
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => p.1.filter fun u => decide (u ∈ p.2))
      (encPair (encList encNat) (encList encNat)) (encList encNat) :=
    filterWithInput (fst _ _)
      (decide_mem ((snd (encList encNat) (encList encNat)).comp' (fst _ _)) (snd _ _))
  exact (length_list encNat).comp' hfilt

private theorem bestGreedyPair_foldl_fst_le (S : SetSystem) (R : List ℕ) (m : ℕ) :
    ((List.range m).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)).1 ≤ m := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    split_ifs
    · exact Nat.le_succ m
    · exact ihm.trans (Nat.le_succ m)

private theorem bestGreedyPair_foldl_bound (S : SetSystem) (R : List ℕ) (k : ℕ)
    (hk : k ≤ S.sets.length) :
    let acc := ((List.range S.sets.length).take k).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)
    acc.1 ≤ S.sets.length ∧ acc.2 ≤ R.length := by
  have htake : (List.range S.sets.length).take k = List.range k := by
    rw [List.take_range, Nat.min_eq_left hk]
  rw [htake]
  obtain ⟨_, _, hpos⟩ := bestGreedyPair_foldl_props S R k
  have h1 : ((List.range k).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)).1 ≤ S.sets.length := (bestGreedyPair_foldl_fst_le S R k).trans hk
  have h2 : ((List.range k).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)).2 ≤ R.length := by
    set acc := (List.range k).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)
    rcases Nat.eq_zero_or_pos acc.2 with h0 | hp
    · omega
    · obtain ⟨_, heq, _⟩ := hpos hp
      rw [heq]
      exact List.length_filter_le _ _
  exact ⟨h1, h2⟩

private theorem computableInPolyTime_bestGreedyPair :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => bestGreedyPair p.1 p.2)
      (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary) := by
  unfold bestGreedyPair
  have hlist : ComputableInPolyTime
      (fun p : SetSystem × List ℕ => List.range p.1.sets.length)
      (encPair encSetSystem (encList encNat)) (encList encUnary) := by fun_prop
  have hsets : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.sets)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      encNatSetList := by fun_prop
  have hR : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      (encList encNat) := by fun_prop
  have hi : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      encUnary := by fun_prop
  have hacc : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      (encPair encUnary encUnary) := by fun_prop
  have hacc2 : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      encUnary := by fun_prop
  have hAi : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.sets.getD q.2 [])
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      (encList encNat) :=
    listGetDWithInput hsets hi []
  have hg : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ =>
        coverGain q.1.1.2 (q.1.1.1.sets.getD q.2 []))
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      encUnary :=
    computableInPolyTime_coverGain.comp' (hR.prod hAi)
  have hstep : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ =>
        let g := coverGain q.1.1.2 (q.1.1.1.sets.getD q.2 [])
        if q.1.2.2 < g then (q.2, g) else q.1.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      (encPair encUnary encUnary) :=
    ite_decide (unary_lt' hacc2 hg) (hi.prod hg) hacc
  have hB : PolyBounded
      (fun p : SetSystem × List ℕ => (encPair encSetSystem (encList encNat) p).length)
      (fun p : SetSystem × List ℕ => 2 * (p.1.sets.length + p.2.length) + 10) := by
    have h1 : PolyBounded
        (fun p : SetSystem × List ℕ => (encPair encSetSystem (encList encNat) p).length)
        (fun p => (encUnary p.1.sets.length).length) :=
      (by fun_prop : ComputableInPolyTime (fun p : SetSystem × List ℕ => p.1.sets.length)
        (encPair encSetSystem (encList encNat)) encUnary).polyBounded_length
    have h2 : PolyBounded
        (fun p : SetSystem × List ℕ => (encPair encSetSystem (encList encNat) p).length)
        (fun p => (encUnary p.2.length).length) :=
      (by fun_prop : ComputableInPolyTime (fun p : SetSystem × List ℕ => p.2.length)
        (encPair encSetSystem (encList encNat)) encUnary).polyBounded_length
    exact (((PolyBounded.const 2).mul (h1.add h2)).add (PolyBounded.const 10)).mono fun p => by
      simp only [encUnary_apply, List.length_replicate]
      omega
  exact foldlWith (par := fun p => p) id' hlist (const (0, 0)) hstep hB fun p i hi_le => by
    rw [List.length_range] at hi_le
    obtain ⟨h1, h2⟩ := bestGreedyPair_foldl_bound p.1 p.2 i hi_le
    dsimp only at h1 h2 ⊢
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega

private def greedyStepCore (st : List ℕ × List ℕ) (bp : ℕ × ℕ) (A : List ℕ) : List ℕ × List ℕ :=
  if bp.2 = 0 then st else (st.1.filter fun u => !decide (u ∈ A), bp.1 :: st.2)

private theorem computableInPolyTime_greedyStepCore :
    ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => greedyStepCore q.1 q.2.1 q.2.2)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encPair (encList encNat) (encList encUnary)) := by
  unfold greedyStepCore
  have hst : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.1)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encPair (encList encNat) (encList encUnary)) := fst _ _
  have hR : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.1.1)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encNat) := (fst _ _).comp' hst
  have hch : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.1.2)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encUnary) := (snd _ _).comp' hst
  have hbp : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.2.1)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encPair encUnary encUnary) := (fst _ _).comp' (snd _ _)
  have hA : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.2.2)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encNat) := (snd _ _).comp' (snd _ _)
  have hcond : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => decide (q.2.1.2 = 0))
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat))) encBool :=
    decide_eq' hbp.snd' (const 0)
  have hR' : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) =>
        q.1.1.filter fun u => !decide (u ∈ q.2.2))
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encNat) :=
    filterWithInput (test := fun q u => !decide (u ∈ q.2.2)) hR
      (bool_not.comp' (decide_mem (hA.comp' (fst _ _)) (snd _ _)))
  have hch' : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.2.1.1 :: q.1.2)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encUnary) :=
    cons' hbp.fst' hch
  have hres := ite_decide (condition := fun q => q.2.1.2 = 0) hcond hst (hR'.prod hch')
  exact hres

private theorem computableInPolyTime_greedyStep :
    ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => greedyStep p.1 p.2)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary)))
      (encPair (encList encNat) (encList encUnary)) := by
  have heq : (fun p : SetSystem × (List ℕ × List ℕ) => greedyStep p.1 p.2) =
      (fun p : SetSystem × (List ℕ × List ℕ) =>
        greedyStepCore p.2 (bestGreedyPair p.1 p.2.1)
          (p.1.sets.getD (bestGreedyPair p.1 p.2.1).1 [])) := by
    funext p; rfl
  rw [heq]
  have hS : ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => p.1)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary))) encSetSystem :=
    fst _ _
  have hst : ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => p.2)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary)))
      (encPair (encList encNat) (encList encUnary)) := snd _ _
  have hR : ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => p.2.1)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary))) (encList encNat) :=
    (fst _ _).comp' hst
  have hsets : ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => p.1.sets)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary))) encNatSetList :=
    computableInPolyTime_setSystemSets.comp' hS
  have hbp := computableInPolyTime_bestGreedyPair.comp' (hS.prod hR)
  have hA : ComputableInPolyTime
      (fun p : SetSystem × (List ℕ × List ℕ) => p.1.sets.getD (bestGreedyPair p.1 p.2.1).1 [])
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary))) (encList encNat) :=
    listGetDWithInput hsets hbp.fst' []
  have hres := computableInPolyTime_greedyStepCore.comp' (hst.prod (hbp.prod hA))
  exact hres

private theorem greedyStep_iterate_inv (S : SetSystem) (R₀ : List ℕ) (k : ℕ) :
    let st := (greedyStep S)^[k] (R₀, [])
    List.Sublist st.1 R₀ ∧ st.2.length ≤ k ∧ ∀ i ∈ st.2, i ≤ S.sets.length := by
  induction k with
  | zero => exact ⟨List.Sublist.refl _, le_rfl, fun _ h => by cases h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hsub, hlen, hmem⟩ := ih
    set st := (greedyStep S)^[k] (R₀, [])
    dsimp only [greedyStep]
    split_ifs with h0
    · exact ⟨hsub, hlen.trans (Nat.le_succ k), hmem⟩
    · have hbp1 : (bestGreedyPair S st.1).1 ≤ S.sets.length :=
        bestGreedyPair_foldl_fst_le S st.1 S.sets.length
      refine ⟨(List.filter_sublist).trans hsub, by simp; omega, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi'
      · exact hbp1
      · exact hmem i hi'

/-- **`greedySetCover` is computable in polynomial time** (unary output list `encList encUnary`
and hence binary `encList encNat`). -/
@[fun_prop]
theorem computableInPolyTime_greedySetCover_unary :
    ComputableInPolyTime greedySetCover encSetSystem (encList encUnary) := by
  unfold greedySetCover
  have hR0 : ComputableInPolyTime (fun S : SetSystem => dedupNat S.ground)
      encSetSystem (encList encNat) :=
    computableInPolyTime_dedupNat.comp' computableInPolyTime_setSystemGround
  have hcount : ComputableInPolyTime (fun S : SetSystem => (dedupNat S.ground).length)
      encSetSystem encUnary :=
    (length_list encNat).comp' hR0
  have hinit : ComputableInPolyTime (fun S : SetSystem => (dedupNat S.ground, ([] : List ℕ)))
      encSetSystem (encPair (encList encNat) (encList encUnary)) :=
    hR0.prod (const [])
  have hB : PolyBounded (fun S : SetSystem => (encSetSystem S).length)
      (fun S : SetSystem =>
        2 * (encList encNat (dedupNat S.ground)).length + 1 +
          ((dedupNat S.ground).length * (2 * S.sets.length + 2) + 2)) := by
    have h1 := hR0.polyBounded_length
    have h2 : PolyBounded (fun S : SetSystem => (encSetSystem S).length)
        (fun S => (encUnary (dedupNat S.ground).length).length) := hcount.polyBounded_length
    have h3 : PolyBounded (fun S : SetSystem => (encSetSystem S).length)
        (fun S => (encUnary S.sets.length).length) :=
      ((length_list (encList encNat)).comp' computableInPolyTime_setSystemSets).polyBounded_length
    exact (((PolyBounded.const 2).mul h1).add (PolyBounded.const 1) |>.add
      ((h2.mul (((PolyBounded.const 2).mul h3).add (PolyBounded.const 2))).add
        (PolyBounded.const 2))).mono fun S => by
        simp only [encUnary_apply, List.length_replicate]
        nlinarith
  have hiter : ComputableInPolyTime
      (fun S : SetSystem => (greedyStep S)^[(dedupNat S.ground).length] (dedupNat S.ground, []))
      encSetSystem (encPair (encList encNat) (encList encUnary)) :=
    iterateWith id' hcount hinit computableInPolyTime_greedyStep hB fun S i hi => by
      obtain ⟨hsub, hlen, hmem⟩ := greedyStep_iterate_inv S (dedupNat S.ground) i
      set st := (greedyStep S)^[i] (dedupNat S.ground, [])
      have hst1 : (encList encNat st.1).length ≤ (encList encNat (dedupNat S.ground)).length :=
        length_encList_sublist encNat hsub
      have hst2 : (encList encUnary st.2).length ≤
          (dedupNat S.ground).length * (2 * S.sets.length + 2) + 2 := by
        have hbound_el : ∀ x ∈ st.2, (encUnary x).length ≤ S.sets.length := fun x hx => by
          simp only [encUnary_apply, List.length_replicate]
          exact hmem x hx
        have hlen_le : (encList encUnary st.2).length ≤
            st.2.length * (2 * S.sets.length + 2) + 1 :=
          (length_encList_le encUnary st.2 hbound_el).trans (by
            have : st.2.length * (2 * S.sets.length + 1) ≤
                st.2.length * (2 * S.sets.length + 2) := Nat.mul_le_mul_left _ (by omega)
            omega)
        have hmul : st.2.length * (2 * S.sets.length + 2) ≤
            (dedupNat S.ground).length * (2 * S.sets.length + 2) :=
          Nat.mul_le_mul_right _ (hlen.trans hi)
        omega
      simp only [length_encPair]
      omega
  exact (listReverse encUnary).comp' ((snd (encList encNat) (encList encUnary)).comp' hiter)

/-- **`greedySetCover` is computable in polynomial time** with binary index output
`encList encNat`. -/
@[fun_prop]
theorem computableInPolyTime_greedySetCover :
    ComputableInPolyTime greedySetCover encSetSystem (encList encNat) := by
  have h : ComputableInPolyTime
      (fun S : SetSystem => (greedySetCover S).map fun n => n) encSetSystem (encList encNat) :=
    mapWithInput computableInPolyTime_greedySetCover_unary
      (unary_to_binary.comp' (snd encSetSystem encUnary))
  convert h using 1
  funext S
  simp

/-- **`greedySetCover` is a polynomial-time `(1 + ln |U|)`-approximation algorithm for
`minSetCover`**. -/
theorem minSetCover_isApprox_greedySetCover :
    minSetCover.IsApprox (fun S => 1 + Real.log S.ground.toFinset.card) greedySetCover := by
  intro S hS
  refine ⟨greedySetCover_isCoverList hS, ?_⟩
  simpa [minSetCover] using greedySetCover_length_le_one_add_log hS

/-! ### Edge-Monitoring Set Cover Reduction & Algorithm `MEG-apx` (`main.tex:506-530`) -/

/-- Canonical list of index pairs `(i, j)` with `i < j < n` representing edges of `G.induced`. -/
def megEdgePairs (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      if i < j ∧ G.adjBool (V.getD i 0) (V.getD j 0) = true then [(i, j)] else []

/-- Canonical list of unordered index pairs `(a, b)` with `a < b < n`. -/
def megVertexPairs (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  (List.range n).flatMap fun a =>
    (List.range n).flatMap fun b =>
      if a < b then [(a, b)] else []

/-- Edge-monitoring Set Cover instance for `G` (`main.tex:510`): ground elements `i * n + j`
encode undirected edges `(i, j)` (`i < j`), and candidate sets correspond to vertex pairs
`(a, b) ∈ megVertexPairs G`. -/
def megSetSystem (G : Cslib.Complexity.Graph) : SetSystem :=
  let V := G.distinctVertices
  let n := V.length
  let E := megEdgePairs G
  let U := E.map fun e => e.1 * n + e.2
  let sets := (megVertexPairs G).map fun p =>
    (E.filter fun e =>
      edgeMonitoredBool G (V.getD p.1 0) (V.getD p.2 0) (V.getD e.1 0) (V.getD e.2 0)).map
      fun e => e.1 * n + e.2
  ⟨U, sets⟩

/-- **Algorithm `MEG-apx`** (`main.tex:506-530`): construct `megSetSystem G`, solve Set Cover via
`greedySetCover`, and return the deduplicated list of endpoints of all chosen vertex pairs. -/
def megApx (G : Cslib.Complexity.Graph) : List ℕ :=
  let V := G.distinctVertices
  let pairs := megVertexPairs G
  let I := greedySetCover (megSetSystem G)
  dedupNat <| I.flatMap fun idx =>
    let p := pairs.getD idx (0, 0)
    [V.getD p.1 0, V.getD p.2 0]

private theorem mem_megEdgePairs_iff {G : Cslib.Complexity.Graph} {i j : ℕ} :
    (i, j) ∈ megEdgePairs G ↔
      i < G.distinctVertices.length ∧ j < G.distinctVertices.length ∧ i < j ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  simp only [megEdgePairs, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hmem⟩
    split_ifs at hmem with hcond
    · rw [List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      exact ⟨ha, hb, hcond.1, (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).1 hcond.2⟩
    · cases hmem
  · rintro ⟨hi, hj, hij, hadj⟩
    refine ⟨i, hi, j, hj, ?_⟩
    rw [ite_eq_left ⟨hij, (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).2 hadj⟩]
    exact List.mem_singleton.2 rfl

private theorem mem_megVertexPairs_iff {G : Cslib.Complexity.Graph} {a b : ℕ} :
    (a, b) ∈ megVertexPairs G ↔
      a < G.distinctVertices.length ∧ b < G.distinctVertices.length ∧ a < b := by
  simp only [megVertexPairs, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, hmem⟩
    split_ifs at hmem with hcond
    · rw [List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      exact ⟨hx, hy, hcond⟩
    · cases hmem
  · rintro ⟨ha, hb, hab⟩
    refine ⟨a, ha, b, hb, ?_⟩
    simp [hab]

private theorem edgeCode_inj {n i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (h : i₁ * n + j₁ = i₂ * n + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hn : 0 < n := by omega
  have h1 : (i₁ * n + j₁) / n = i₁ ∧ (i₁ * n + j₁) % n = j₁ := by
    rw [mul_comm, Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₁]
    exact ⟨by omega, rfl⟩
  have h2 : (i₂ * n + j₂) / n = i₂ ∧ (i₂ * n + j₂) % n = j₂ := by
    rw [mul_comm, Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hj₂, Nat.mod_eq_of_lt hj₂]
    exact ⟨by omega, rfl⟩
  exact ⟨by rw [← h1.1, h, h2.1], by rw [← h1.2, h, h2.2]⟩

private theorem megSetSystem_coverable (G : Cslib.Complexity.Graph) :
    (megSetSystem G).Coverable := by
  refine ⟨Finset.univ, fun u hu => ?_⟩
  simp only [megSetSystem, List.mem_map] at hu
  obtain ⟨⟨i, j⟩, hij_mem, rfl⟩ := hu
  obtain ⟨hi, hj, hij, hadj⟩ := mem_megEdgePairs_iff.1 hij_mem
  have hvp : (i, j) ∈ megVertexPairs G := mem_megVertexPairs_iff.2 ⟨hi, hj, hij⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hvp
  have hidx_len : idx < (megSetSystem G).sets.length := by
    simp only [megSetSystem, List.length_map]
    exact hidx_lt
  refine ⟨⟨idx, hidx_len⟩, Finset.mem_univ _, ?_⟩
  simp only [megSetSystem, Fin.getElem_fin, List.getElem_map, hidx_eq, List.mem_map,
    List.mem_filter]
  refine ⟨(i, j), ⟨hij_mem, ?_⟩, rfl⟩
  rw [edgeMonitoredBool_eq_true_iff]
  have hvi : G.distinctVertices.getD i 0 ∈ G.vertices :=
    G.mem_distinctVertices.1 (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  have hvj : G.distinctVertices.getD j 0 ∈ G.vertices :=
    G.mem_distinctVertices.1 (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  exact ⟨hvi, hvj, hvi, hvj, PaperLib.SimpleGraph.monitorsEdge_adj hadj⟩

private theorem two_mul_optCoverSize_le_megNum_sq (G : Cslib.Complexity.Graph) :
    2 * (megSetSystem G).optCoverSize ≤ megNum G.induced * megNum G.induced := by
  classical
  obtain ⟨M, hM, hMcard⟩ :=
    PaperLib.SimpleGraph.exists_isMonitoringEdgeGeodeticSet_card_eq G.induced
  let eV := G.vertexEquiv
  let Midx : Finset (Fin G.distinctVertices.length) := M.map ⟨eV.symm, eV.symm.injective⟩
  have hMidx_card : Midx.card = M.card := Finset.card_map _
  let C : Finset (Fin (megSetSystem G).sets.length) :=
    Finset.univ.filter fun idx =>
      let p := (megVertexPairs G).getD idx.1 (0, 0)
      ∃ (ha : p.1 < G.distinctVertices.length) (hb : p.2 < G.distinctVertices.length),
        ⟨p.1, ha⟩ ∈ Midx ∧ ⟨p.2, hb⟩ ∈ Midx
  have hC_cov : (megSetSystem G).IsCover C := by
    intro u hu
    simp only [megSetSystem, List.mem_map] at hu
    obtain ⟨⟨i, j⟩, hij_mem, rfl⟩ := hu
    obtain ⟨hi, hj, hij, hadj⟩ := mem_megEdgePairs_iff.1 hij_mem
    have hadj_ind : G.induced.Adj (eV ⟨i, hi⟩) (eV ⟨j, hj⟩) := by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
        Cslib.Complexity.Graph.vertexEquiv_apply]
      exact hadj
    rw [PaperLib.SimpleGraph.isMonitoringEdgeGeodeticSet_iff] at hM
    obtain ⟨x, hxM, y, hyM, hmon⟩ := hM s(eV ⟨i, hi⟩, eV ⟨j, hj⟩) hadj_ind
    let ix : Fin G.distinctVertices.length := eV.symm x
    let iy : Fin G.distinctVertices.length := eV.symm y
    have hixM : ix ∈ Midx := Finset.mem_map.2 ⟨x, Finset.mem_coe.1 hxM, rfl⟩
    have hiyM : iy ∈ Midx := Finset.mem_map.2 ⟨y, Finset.mem_coe.1 hyM, rfl⟩
    have hne : ix ≠ iy := fun h => hmon.ne (eV.symm.injective h)
    have hpair_ex : ∃ a b : Fin G.distinctVertices.length,
        a.1 < b.1 ∧ a ∈ Midx ∧ b ∈ Midx ∧
          MonitorsEdge G.induced (eV a) (eV b) s(eV ⟨i, hi⟩, eV ⟨j, hj⟩) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨ix, iy, hlt, hixM, hiyM, ?_⟩
        simpa [ix, iy] using hmon
      · refine ⟨iy, ix, hgt, hiyM, hixM, ?_⟩
        simpa [ix, iy] using hmon.symm
    obtain ⟨a, b, hab, haM, hbM, hmon'⟩ := hpair_ex
    have hvp : (a.1, b.1) ∈ megVertexPairs G := mem_megVertexPairs_iff.2 ⟨a.isLt, b.isLt, hab⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hvp
    have hidx_len : idx < (megSetSystem G).sets.length := by
      simp only [megSetSystem, List.length_map]; exact hidx_lt
    refine ⟨⟨idx, hidx_len⟩, ?_, ?_⟩
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and,
        List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
      exact ⟨a.isLt, b.isLt, haM, hbM⟩
    · simp only [megSetSystem, Fin.getElem_fin, List.getElem_map, hidx_eq, List.mem_map,
        List.mem_filter]
      refine ⟨(i, j), ⟨hij_mem, ?_⟩, rfl⟩
      rw [edgeMonitoredBool_eq_true_iff]
      have haV : G.distinctVertices.getD a.1 0 ∈ G.vertices := by
        rw [← Cslib.Complexity.Graph.vertexEquiv_apply]; exact (eV a).2
      have hbV : G.distinctVertices.getD b.1 0 ∈ G.vertices := by
        rw [← Cslib.Complexity.Graph.vertexEquiv_apply]; exact (eV b).2
      have hiV : G.distinctVertices.getD i 0 ∈ G.vertices := by
        rw [← Cslib.Complexity.Graph.vertexEquiv_apply (i := ⟨i, hi⟩)]; exact (eV ⟨i, hi⟩).2
      have hjV : G.distinctVertices.getD j 0 ∈ G.vertices := by
        rw [← Cslib.Complexity.Graph.vertexEquiv_apply (i := ⟨j, hj⟩)]; exact (eV ⟨j, hj⟩).2
      refine ⟨haV, hbV, hiV, hjV, ?_⟩
      have hea : (⟨G.distinctVertices.getD a.1 0, haV⟩ : {v // v ∈ G.vertices}) = eV a :=
        Subtype.ext (Cslib.Complexity.Graph.vertexEquiv_apply G a).symm
      have heb : (⟨G.distinctVertices.getD b.1 0, hbV⟩ : {v // v ∈ G.vertices}) = eV b :=
        Subtype.ext (Cslib.Complexity.Graph.vertexEquiv_apply G b).symm
      have hei :
          (⟨G.distinctVertices.getD i 0, hiV⟩ : {v // v ∈ G.vertices}) = eV ⟨i, hi⟩ :=
        Subtype.ext (Cslib.Complexity.Graph.vertexEquiv_apply G ⟨i, hi⟩).symm
      have hej :
          (⟨G.distinctVertices.getD j 0, hjV⟩ : {v // v ∈ G.vertices}) = eV ⟨j, hj⟩ :=
        Subtype.ext (Cslib.Complexity.Graph.vertexEquiv_apply G ⟨j, hj⟩).symm
      rw [hea, heb, hei, hej]
      exact hmon'
  -- `megVertexPairs G` has `Nodup`, so `C` injects into `Midx × Midx` in two disjoint ways.
  have hvp_nodup : (megVertexPairs G).Nodup := by
    unfold megVertexPairs
    refine List.nodup_flatMap.2 ⟨fun a _ => ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun b _ => by split_ifs <;> simp, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro u v hu hv huv
      simp only [List.length_range, List.getElem_range] at hu hv ⊢
      intro p hp1 hp2
      dsimp only at hp1 hp2
      split_ifs at hp1 hp2
      · rw [List.mem_singleton] at hp1 hp2
        have := (Prod.mk.inj (hp1.symm.trans hp2)).2
        omega
      · cases hp2
      · cases hp1
      · cases hp1
    · rw [List.pairwise_iff_getElem]
      intro u v hu hv huv
      simp only [List.length_range, List.getElem_range] at hu hv ⊢
      intro p hp1 hp2
      simp only [List.mem_flatMap, List.mem_range] at hp1 hp2
      obtain ⟨_, _, h1⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      split_ifs at h1 h2
      · rw [List.mem_singleton] at h1 h2
        have := (Prod.mk.inj (h1.symm.trans h2)).1
        omega
      · cases h2
      · cases h1
      · cases h1
  let f₁ : Fin (megSetSystem G).sets.length → ℕ × ℕ := fun idx =>
    (megVertexPairs G).getD idx.1 (0, 0)
  let f₂ : Fin (megSetSystem G).sets.length → ℕ × ℕ := fun idx =>
    let p := (megVertexPairs G).getD idx.1 (0, 0)
    (p.2, p.1)
  have hf₁_inj : Function.Injective f₁ := by
    intro x y hxy
    have hx : x.1 < (megVertexPairs G).length := by
      have := x.isLt; simp only [megSetSystem, List.length_map] at this; exact this
    have hy : y.1 < (megVertexPairs G).length := by
      have := y.isLt; simp only [megSetSystem, List.length_map] at this; exact this
    simp only [f₁, List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at hxy
    exact Fin.ext ((List.Nodup.getElem_inj_iff hvp_nodup).1 hxy)
  have hf₂_inj : Function.Injective f₂ := by
    intro x y hxy
    apply hf₁_inj
    have h1 := (Prod.mk.inj hxy).1
    have h2 := (Prod.mk.inj hxy).2
    exact Prod.ext h2 h1
  let Mnat : Finset ℕ := Midx.image Fin.val
  have hMnat_card : Mnat.card = M.card := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, hMidx_card]
  have hsub1 : C.image f₁ ⊆ Mnat ×ˢ Mnat := by
    intro q hq
    obtain ⟨idx, hidxC, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨ha, hb, haM, hbM⟩ := (Finset.mem_filter.1 hidxC).2
    exact Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨⟨_, ha⟩, haM, rfl⟩, Finset.mem_image.2 ⟨⟨_, hb⟩, hbM, rfl⟩⟩
  have hsub2 : C.image f₂ ⊆ Mnat ×ˢ Mnat := by
    intro q hq
    obtain ⟨idx, hidxC, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨ha, hb, haM, hbM⟩ := (Finset.mem_filter.1 hidxC).2
    exact Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨⟨_, hb⟩, hbM, rfl⟩, Finset.mem_image.2 ⟨⟨_, ha⟩, haM, rfl⟩⟩
  have hdisj : Disjoint (C.image f₁) (C.image f₂) := by
    refine Finset.disjoint_left.2 fun q hq1 hq2 => ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hq1
    obtain ⟨y, _, hxy⟩ := Finset.mem_image.1 hq2
    have hx : x.1 < (megVertexPairs G).length := by
      have := x.isLt; simp only [megSetSystem, List.length_map] at this; exact this
    have hy : y.1 < (megVertexPairs G).length := by
      have := y.isLt; simp only [megSetSystem, List.length_map] at this; exact this
    have hmemx : f₁ x ∈ megVertexPairs G := by
      simp only [f₁, List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    have hmemy : f₁ y ∈ megVertexPairs G := by
      simp only [f₁, List.getD_eq_getElem _ _ hy]; exact List.getElem_mem hy
    have hlt_x : (f₁ x).1 < (f₁ x).2 := (mem_megVertexPairs_iff.1 hmemx).2.2
    have hlt_y : (f₁ y).1 < (f₁ y).2 := (mem_megVertexPairs_iff.1 hmemy).2.2
    have h1 : (f₁ y).2 = (f₁ x).1 := (Prod.mk.inj hxy).1
    have h2 : (f₁ y).1 = (f₁ x).2 := (Prod.mk.inj hxy).2
    omega
  have h2C : 2 * C.card ≤ M.card * M.card := by
    have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁_inj,
      Finset.card_image_of_injective _ hf₂_inj, Finset.card_product, hMnat_card] at hle
    omega
  have hopt := SetSystem.optCoverSize_le hC_cov
  change 2 * (megSetSystem G).optCoverSize ≤
    PaperLib.SimpleGraph.monitoringEdgeGeodeticNum G.induced *
      PaperLib.SimpleGraph.monitoringEdgeGeodeticNum G.induced
  rw [← hMcard]
  omega

/-- **`megApx G` always returns a valid MEG-set of `G`** (on every finite graph `G`, connected or
disconnected). -/
theorem megApx_feasible (G : Cslib.Complexity.Graph) :
    minMEGSet.Feasible G (megApx G) := by
  rw [minMEGSet_feasible_iff]
  have hcov := greedySetCover_isCoverList (megSetSystem_coverable G)
  rw [SetSystem.isCoverList_eq_true_iff] at hcov
  obtain ⟨hbound, hcover⟩ := hcov
  refine ⟨fun v hv => ?_, ?_⟩
  · simp only [megApx, mem_dedupNat, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    obtain ⟨idx, hidxI, hv_eq⟩ := hv
    have hidx_lt : idx < (megVertexPairs G).length := by
      have := hbound idx hidxI
      simp only [megSetSystem, List.length_map] at this
      exact this
    have hpmem : (megVertexPairs G)[idx]'hidx_lt ∈ megVertexPairs G := List.getElem_mem hidx_lt
    obtain ⟨hp1, hp2, _⟩ := mem_megVertexPairs_iff.1 hpmem
    rw [List.getD_eq_getElem _ _ hidx_lt] at hv_eq
    have hp1' : (megVertexPairs G)[idx].1 < G.distinctVertices.length := hp1
    have hp2' : (megVertexPairs G)[idx].2 < G.distinctVertices.length := hp2
    rcases hv_eq with rfl | rfl
    · exact G.mem_distinctVertices.1
        (by rw [List.getD_eq_getElem _ _ hp1']; exact List.getElem_mem hp1')
    · exact G.mem_distinctVertices.1
        (by rw [List.getD_eq_getElem _ _ hp2']; exact List.getElem_mem hp2')
  · rw [isMEGSet_iff]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      let eV := G.vertexEquiv
      let iu := eV.symm u
      let iv := eV.symm v
      have huv_adj : G.induced.Adj u v := he
      have hne : iu ≠ iv := fun h => G.induced.ne_of_adj huv_adj (eV.symm.injective h)
      have heu : G.distinctVertices.getD iu.1 0 = u.1 := by
        rw [← Cslib.Complexity.Graph.vertexEquiv_apply]
        exact congrArg Subtype.val (eV.apply_symm_apply u)
      have hev : G.distinctVertices.getD iv.1 0 = v.1 := by
        rw [← Cslib.Complexity.Graph.vertexEquiv_apply]
        exact congrArg Subtype.val (eV.apply_symm_apply v)
      have hordered : ∃ i j : Fin G.distinctVertices.length,
          i.1 < j.1 ∧ s(u, v) = s(eV i, eV j) ∧
            G.toSimpleGraph.Adj (G.distinctVertices.getD i.1 0)
              (G.distinctVertices.getD j.1 0) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · refine ⟨iu, iv, hlt, ?_, ?_⟩
          · simp [iu, iv]
          · rw [heu, hev]; exact huv_adj
        · refine ⟨iv, iu, hgt, ?_, ?_⟩
          · simp [iu, iv, Sym2.eq_swap]
          · rw [heu, hev]; exact huv_adj.symm
      obtain ⟨i, j, hij, heq_edge, hadj_ij⟩ := hordered
      have hij_mem : (i.1, j.1) ∈ megEdgePairs G :=
        mem_megEdgePairs_iff.2 ⟨i.isLt, j.isLt, hij, hadj_ij⟩
      have hu_ground : i.1 * G.distinctVertices.length + j.1 ∈ (megSetSystem G).ground := by
        simp only [megSetSystem, List.mem_map]
        exact ⟨(i.1, j.1), hij_mem, rfl⟩
      obtain ⟨idx, hidxI, hidx_lt, hmem_set⟩ := hcover _ hu_ground
      have hidx_vp : idx < (megVertexPairs G).length := by
        simp only [megSetSystem, List.length_map] at hidx_lt; exact hidx_lt
      simp only [megSetSystem, List.getElem_map, List.mem_map, List.mem_filter] at hmem_set
      obtain ⟨⟨i', j'⟩, ⟨hij'_mem, hmon_bool⟩, hcode_eq⟩ := hmem_set
      obtain ⟨hi', hj', _, _⟩ := mem_megEdgePairs_iff.1 hij'_mem
      obtain ⟨rfl, rfl⟩ := edgeCode_inj hj' j.isLt hcode_eq
      rw [edgeMonitoredBool_eq_true_iff] at hmon_bool
      obtain ⟨hxV, hyV, huV, hvV, hmon⟩ := hmon_bool
      set p := (megVertexPairs G)[idx]'hidx_vp
      have hx_mem : p.1 < G.distinctVertices.length ∧ p.2 < G.distinctVertices.length := by
        have hpm := mem_megVertexPairs_iff.1 (List.getElem_mem hidx_vp)
        exact ⟨hpm.1, hpm.2.1⟩
      have hmeg_x : G.distinctVertices.getD p.1 0 ∈ megApx G := by
        simp only [megApx, mem_dedupNat, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false]
        exact ⟨idx, hidxI, Or.inl (by rw [List.getD_eq_getElem _ _ hidx_vp])⟩
      have hmeg_y : G.distinctVertices.getD p.2 0 ∈ megApx G := by
        simp only [megApx, mem_dedupNat, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false]
        exact ⟨idx, hidxI, Or.inr (by rw [List.getD_eq_getElem _ _ hidx_vp])⟩
      refine ⟨⟨G.distinctVertices.getD p.1 0, hxV⟩, hmeg_x,
        ⟨G.distinctVertices.getD p.2 0, hyV⟩, hmeg_y, ?_⟩
      rw [heq_edge]
      have hu_eq : (⟨G.distinctVertices.getD i.1 0, huV⟩ : {v // v ∈ G.vertices}) = eV i :=
        Subtype.ext (Cslib.Complexity.Graph.vertexEquiv_apply G i).symm
      have hv_eq : (⟨G.distinctVertices.getD j.1 0, hvV⟩ : {v // v ∈ G.vertices}) = eV j :=
        Subtype.ext (Cslib.Complexity.Graph.vertexEquiv_apply G j).symm
      rwa [← hu_eq, ← hv_eq]

/-- **Theorem 6.1 (`\label{minimizationGraph}`, `main.tex:532-585`), explicit cardinality bound**:
on every finite encoded graph `G` (connected or disconnected),
`|megApx G| ≤ 2 * √(|V(G)| * ln |V(G)|) * megNum G.induced`. -/
theorem megApx_card_bound (G : Cslib.Complexity.Graph) :
    ((megApx G).length : ℝ) ≤
      2 * Real.sqrt (G.vertices.toFinset.card * Real.log G.vertices.toFinset.card) *
        megNum G.induced := by
  set n := G.vertices.toFinset.card
  set k := (megApx G).length
  set m := megNum G.induced
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hground_le : (megSetSystem G).ground.toFinset.card ≤ n * n := by
    have hsub : (megSetSystem G).ground.toFinset ⊆ Finset.range (n * n) := by
      intro x hx
      simp only [megSetSystem, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx
      obtain ⟨hi, hj, _, _⟩ := mem_megEdgePairs_iff.1 hij
      rw [Cslib.Complexity.Graph.length_distinctVertices] at hi hj ⊢
      rw [Finset.mem_range]
      have hmul : i * n + j < (i + 1) * n := by nlinarith
      have hmul2 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      change i * n + j < n * n
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  by_cases hn2 : n < 2
  · -- If `n ≤ 1`, `G` has no edges, so `megApx G = []` and `k = 0`.
    have hempty : megEdgePairs G = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      rintro ⟨i, j⟩ hij
      obtain ⟨hi, hj, hlt, _⟩ := mem_megEdgePairs_iff.1 hij
      rw [Cslib.Complexity.Graph.length_distinctVertices] at hi hj
      omega
    have hground_nil : (megSetSystem G).ground = [] := by
      simp [megSetSystem, hempty]
    have hI_nil : greedySetCover (megSetSystem G) = [] := by
      simp [greedySetCover, hground_nil, dedupNat, selectDistinct]
    have hk0 : k = 0 := by
      simp [k, megApx, hI_nil, dedupNat, selectDistinct]
    rw [hk0, Nat.cast_zero]
    positivity
  · push Not at hn2
    by_cases hU0 : (megSetSystem G).ground.toFinset.card = 0
    · have hground_nil : (megSetSystem G).ground = [] := by
        rw [Finset.card_eq_zero, List.toFinset_eq_empty_iff] at hU0
        exact hU0
      have hI_nil : greedySetCover (megSetSystem G) = [] := by
        simp [greedySetCover, hground_nil, dedupNat, selectDistinct]
      have hk0 : k = 0 := by
        simp [k, megApx, hI_nil, dedupNat, selectDistinct]
      rw [hk0, Nat.cast_zero]
      positivity
    · have hU_pos : (0 : ℝ) < (megSetSystem G).ground.toFinset.card := by
        exact_mod_cast Nat.pos_of_ne_zero hU0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      -- Bound 1: `k ≤ n` since `megApx G` is `Nodup` and a subset of `G.vertices`.
      have hk_le_n : k ≤ n := by
        have hsub : (megApx G).toFinset ⊆ G.vertices.toFinset := fun v hv =>
          List.mem_toFinset.2 ((minMEGSet_feasible_iff.1 (megApx_feasible G)).1 v
            (List.mem_toFinset.1 hv))
        have hnodup_meg : (megApx G).Nodup := nodup_dedupNat _
        change (megApx G).length ≤ n
        rw [← List.toFinset_card_of_nodup hnodup_meg]
        exact Finset.card_le_card hsub
      -- Bound 2: `k ≤ 2 * (greedySetCover (megSetSystem G)).length`.
      have hk_le_2I : k ≤ 2 * (greedySetCover (megSetSystem G)).length := by
        have hlen_dedup : (megApx G).length ≤
            ((greedySetCover (megSetSystem G)).flatMap fun idx =>
              let p := (megVertexPairs G).getD idx (0, 0)
              [G.distinctVertices.getD p.1 0, G.distinctVertices.getD p.2 0]).length := by
          unfold megApx
          rw [length_dedupNat]
          exact List.toFinset_card_le _
        have hflat : ((greedySetCover (megSetSystem G)).flatMap fun idx =>
            let p := (megVertexPairs G).getD idx (0, 0)
            [G.distinctVertices.getD p.1 0, G.distinctVertices.getD p.2 0]).length =
            2 * (greedySetCover (megSetSystem G)).length := by
          rw [List.length_flatMap]
          simp [List.map_const', mul_comm]
        omega
      -- Bound 3: `1 + Real.log |U| ≤ 4 * Real.log n`.
      have hlog_U :
          Real.log ((megSetSystem G).ground.toFinset.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        have hle_real : ((megSetSystem G).ground.toFinset.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
          exact_mod_cast hground_le
        calc
          Real.log ((megSetSystem G).ground.toFinset.card : ℝ)
              ≤ Real.log ((n : ℝ) * (n : ℝ)) := Real.log_le_log hU_pos hle_real
          _ = Real.log (n : ℝ) + Real.log (n : ℝ) := Real.log_mul hn_pos.ne' hn_pos.ne'
          _ = 2 * Real.log (n : ℝ) := by ring
      have hlog2 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hlt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have hle : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2
        linarith
      have h1log : 1 + Real.log ((megSetSystem G).ground.toFinset.card : ℝ) ≤
          4 * Real.log (n : ℝ) := by linarith
      -- Combine greedy bound with `2 * optCoverSize ≤ m^2` to get `k ≤ 4 * (log n) * m^2`.
      have hgreedy := greedySetCover_length_le_one_add_log (megSetSystem_coverable G)
      have hopt2 : (2 * (megSetSystem G).optCoverSize : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        exact_mod_cast two_mul_optCoverSize_le_megNum_sq G
      have hk_le_4log : (k : ℝ) ≤ 4 * Real.log (n : ℝ) * ((m : ℝ) * (m : ℝ)) := by
        have hk_real : (k : ℝ) ≤ 2 * ((greedySetCover (megSetSystem G)).length : ℝ) := by
          exact_mod_cast hk_le_2I
        have hnonneg : 0 ≤ 1 + Real.log ((megSetSystem G).ground.toFinset.card : ℝ) := by
          have : 0 ≤ Real.log ((megSetSystem G).ground.toFinset.card : ℝ) :=
            Real.log_natCast_nonneg _
          linarith
        calc
          (k : ℝ) ≤ 2 * ((1 + Real.log ((megSetSystem G).ground.toFinset.card : ℝ)) *
                ((megSetSystem G).optCoverSize : ℝ)) := by linarith
          _ = (1 + Real.log ((megSetSystem G).ground.toFinset.card : ℝ)) *
                (2 * ((megSetSystem G).optCoverSize : ℝ)) := by ring
          _ ≤ (4 * Real.log (n : ℝ)) * ((m : ℝ) * (m : ℝ)) :=
                mul_le_mul h1log hopt2 (by positivity) (by positivity)
      -- Multiply `k ≤ n` and `k ≤ 4 (log n) m^2` to obtain `k^2 ≤ (2 √(n log n) m)^2`.
      have hk_le_n_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
      have hsq : (k : ℝ) ^ 2 ≤
          (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * (m : ℝ)) ^ 2 := by
        have hsqrt_sq : (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 =
            (n : ℝ) * Real.log (n : ℝ) :=
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hlog_nonneg)
        have hprod : (k : ℝ) * (k : ℝ) ≤
            (n : ℝ) * (4 * Real.log (n : ℝ) * ((m : ℝ) * (m : ℝ))) :=
          mul_le_mul hk_le_n_real hk_le_4log (Nat.cast_nonneg k) (Nat.cast_nonneg n)
        have hrhs : (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * (m : ℝ)) ^ 2 =
            (n : ℝ) * (4 * Real.log (n : ℝ) * ((m : ℝ) * (m : ℝ))) := by
          calc
            (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * (m : ℝ)) ^ 2
                = 4 * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 * ((m : ℝ) * (m : ℝ)) := by ring
            _ = 4 * ((n : ℝ) * Real.log (n : ℝ)) * ((m : ℝ) * (m : ℝ)) := by rw [hsqrt_sq]
            _ = (n : ℝ) * (4 * Real.log (n : ℝ) * ((m : ℝ) * (m : ℝ))) := by ring
        rw [hrhs, sq]
        exact hprod
      exact le_of_sq_le_sq hsq (by positivity)

/-! ### Polynomial-Time Computability of `megApx` and Theorem 6.1 -/

private theorem computableInPolyTime_megEdgePairs :
    ComputableInPolyTime megEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  have hlenG : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp' Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hrange : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    unary_range' hlenG
  have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1)
      (encPair (encPair encGraph encUnary) encUnary) encGraph :=
    (fst _ _).comp' (fst _ _)
  have hV : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp' hG
  have hi : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary :=
    (snd _ _).comp' (fst _ _)
  have hj : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary :=
    snd _ _
  have hvi : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    listGetDWithInput hV hi 0
  have hvj : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    listGetDWithInput hV hj 0
  have hcond : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        decide (q.1.2 < q.2 ∧
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0) = true))
      (encPair (encPair encGraph encUnary) encUnary) encBool := by
    have hlt := unary_lt' hi hj
    have hadj := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG hvi hvj
    convert bool_and' hlt hadj using 1
    funext q
    by_cases h1 : q.1.2 < q.2 <;> cases q.1.1.adjBool _ _ <;> simp [h1]
  have hsingleton : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => [(q.1.2, q.2)])
      (encPair (encPair encGraph encUnary) encUnary)
      (encList (encPair encUnary encUnary)) :=
    cons' (hi.prod hj) (const [])
  have hinner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        if q.1.2 < q.2 ∧
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0) = true
        then [(q.1.2, q.2)] else [])
      (encPair (encPair encGraph encUnary) encUnary)
      (encList (encPair encUnary encUnary)) :=
    ite_decide hcond hsingleton (const [])
  have hrange1 : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ => List.range q.1.distinctVertices.length)
      (encPair encGraph encUnary) (encList encUnary) :=
    hrange.comp' (fst _ _)
  have hmid : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ =>
        (List.range q.1.distinctVertices.length).flatMap fun j =>
          if q.2 < j ∧
              q.1.adjBool (q.1.distinctVertices.getD q.2 0)
                (q.1.distinctVertices.getD j 0) = true
          then [(q.2, j)] else [])
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    flatMapWithInput
      (f := fun (q : Cslib.Complexity.Graph × ℕ) (j : ℕ) =>
        if q.2 < j ∧
            q.1.adjBool (q.1.distinctVertices.getD q.2 0)
              (q.1.distinctVertices.getD j 0) = true
        then [(q.2, j)] else [])
      hrange1 hinner
  exact flatMapWithInput
    (f := fun (G : Cslib.Complexity.Graph) (i : ℕ) =>
      (List.range G.distinctVertices.length).flatMap fun j =>
        if i < j ∧
            G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) = true
        then [(i, j)] else [])
    hrange hmid

private theorem computableInPolyTime_megVertexPairs :
    ComputableInPolyTime megVertexPairs encGraph (encList (encPair encUnary encUnary)) := by
  have hlenG : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp' Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hrange : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    unary_range' hlenG
  have hrange1 : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ => List.range q.1.distinctVertices.length)
      (encPair encGraph encUnary) (encList encUnary) :=
    hrange.comp' (fst _ _)
  have hi : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary :=
    (snd _ _).comp' (fst _ _)
  have hj : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary :=
    snd _ _
  have hsingleton : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => [(q.1.2, q.2)])
      (encPair (encPair encGraph encUnary) encUnary)
      (encList (encPair encUnary encUnary)) :=
    cons' (hi.prod hj) (const [])
  have hinner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => if q.1.2 < q.2 then [(q.1.2, q.2)] else [])
      (encPair (encPair encGraph encUnary) encUnary)
      (encList (encPair encUnary encUnary)) :=
    ite_decide (unary_lt' hi hj) hsingleton (const [])
  have hmid : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ =>
        (List.range q.1.distinctVertices.length).flatMap fun b =>
          if q.2 < b then [(q.2, b)] else [])
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    flatMapWithInput
      (f := fun (q : Cslib.Complexity.Graph × ℕ) (b : ℕ) =>
        if q.2 < b then [(q.2, b)] else [])
      hrange1 hinner
  exact flatMapWithInput
    (f := fun (G : Cslib.Complexity.Graph) (a : ℕ) =>
      (List.range G.distinctVertices.length).flatMap fun b =>
        if a < b then [(a, b)] else [])
    hrange hmid

private theorem computableInPolyTime_megSetSystem :
    ComputableInPolyTime megSetSystem encGraph encSetSystem := by
  unfold megSetSystem
  dsimp only
  have hcode_pair : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => p.2.1 * p.1.distinctVertices.length + p.2.2)
      (encPair encGraph (encPair encUnary encUnary)) encNat := by
    have h1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => p.2.1)
        (encPair encGraph (encPair encUnary encUnary)) encUnary :=
      (fst _ _).comp' (snd _ _)
    have h2 : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => p.1.distinctVertices.length)
        (encPair encGraph (encPair encUnary encUnary)) encUnary :=
      ((length_list encNat).comp'
        Cslib.Complexity.Graph.computableInPolyTime_distinctVertices).comp' (fst _ _)
    have h3 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => p.2.2)
        (encPair encGraph (encPair encUnary encUnary)) encUnary :=
      (snd _ _).comp' (snd _ _)
    exact unary_to_binary.comp' (unary_add' (unary_mul' h1 h2) h3)
  have hU : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (megEdgePairs G).map fun e => e.1 * G.distinctVertices.length + e.2)
      encGraph (encList encNat) :=
    mapWithInput computableInPolyTime_megEdgePairs hcode_pair
  have hG_gpe : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1)
      (encPair (encPair encGraph (encPair encUnary encUnary)) (encPair encUnary encUnary))
      encGraph :=
    (fst _ _).comp' (fst _ _)
  have hV_gpe : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.distinctVertices)
      (encPair (encPair encGraph (encPair encUnary encUnary)) (encPair encUnary encUnary))
      (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp' hG_gpe
  have hp1 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1)
      (encPair (encPair encGraph (encPair encUnary encUnary)) (encPair encUnary encUnary))
      encUnary :=
    (fst _ _).comp' ((snd _ _).comp' (fst _ _))
  have hp2 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2)
      (encPair (encPair encGraph (encPair encUnary encUnary)) (encPair encUnary encUnary))
      encUnary :=
    (snd _ _).comp' ((snd _ _).comp' (fst _ _))
  have he1 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
      (encPair (encPair encGraph (encPair encUnary encUnary)) (encPair encUnary encUnary))
      encUnary :=
    (fst _ _).comp' (snd _ _)
  have he2 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
      (encPair (encPair encGraph (encPair encUnary encUnary)) (encPair encUnary encUnary))
      encUnary :=
    (snd _ _).comp' (snd _ _)
  have hmon : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) =>
        edgeMonitoredBool q.1.1 (q.1.1.distinctVertices.getD q.1.2.1 0)
          (q.1.1.distinctVertices.getD q.1.2.2 0)
          (q.1.1.distinctVertices.getD q.2.1 0)
          (q.1.1.distinctVertices.getD q.2.2 0))
      (encPair (encPair encGraph (encPair encUnary encUnary)) (encPair encUnary encUnary))
      encBool :=
    computableInPolyTime_edgeMonitoredBool_comp hG_gpe
      (listGetDWithInput hV_gpe hp1 0)
      (listGetDWithInput hV_gpe hp2 0)
      (listGetDWithInput hV_gpe he1 0)
      (listGetDWithInput hV_gpe he2 0)
  have hE_gp : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => megEdgePairs p.1)
      (encPair encGraph (encPair encUnary encUnary))
      (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_megEdgePairs.comp' (fst _ _)
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        (megEdgePairs p.1).filter fun e =>
          edgeMonitoredBool p.1 (p.1.distinctVertices.getD p.2.1 0)
            (p.1.distinctVertices.getD p.2.2 0)
            (p.1.distinctVertices.getD e.1 0)
            (p.1.distinctVertices.getD e.2 0))
      (encPair encGraph (encPair encUnary encUnary))
      (encList (encPair encUnary encUnary)) :=
    filterWithInput hE_gp hmon
  have he_gpe : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2)
      (encPair (encPair encGraph (encPair encUnary encUnary)) (encPair encUnary encUnary))
      (encPair encUnary encUnary) :=
    snd _ _
  have hset_i : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        ((megEdgePairs p.1).filter fun e =>
          edgeMonitoredBool p.1 (p.1.distinctVertices.getD p.2.1 0)
            (p.1.distinctVertices.getD p.2.2 0)
            (p.1.distinctVertices.getD e.1 0)
            (p.1.distinctVertices.getD e.2 0)).map fun e =>
          e.1 * p.1.distinctVertices.length + e.2)
      (encPair encGraph (encPair encUnary encUnary)) (encList encNat) :=
    mapWithInput hfilt (hcode_pair.comp' (hG_gpe.prod he_gpe))
  have hsets : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (megVertexPairs G).map fun p =>
          ((megEdgePairs G).filter fun e =>
            edgeMonitoredBool G (G.distinctVertices.getD p.1 0)
              (G.distinctVertices.getD p.2 0)
              (G.distinctVertices.getD e.1 0)
              (G.distinctVertices.getD e.2 0)).map fun e =>
            e.1 * G.distinctVertices.length + e.2)
      encGraph encNatSetList :=
    mapWithInput computableInPolyTime_megVertexPairs hset_i
  exact computableInPolyTime_setSystemMk hU hsets

/-- **Algorithm `MEG-apx` runs in polynomial time** (`main.tex:540-544`). -/
@[fun_prop]
theorem computableInPolyTime_megApx :
    ComputableInPolyTime megApx encGraph (encList encNat) := by
  unfold megApx
  dsimp only
  have hI : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => greedySetCover (megSetSystem G))
      encGraph (encList encUnary) :=
    computableInPolyTime_greedySetCover_unary.comp' computableInPolyTime_megSetSystem
  have hvp_gi : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ => megVertexPairs q.1)
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_megVertexPairs.comp' (fst _ _)
  have hidx_gi : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ => q.2) (encPair encGraph encUnary) encUnary :=
    snd _ _
  have hV_gi : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ => q.1.distinctVertices)
      (encPair encGraph encUnary) (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp' (fst _ _)
  have hp : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ => (megVertexPairs q.1).getD q.2 (0, 0))
      (encPair encGraph encUnary) (encPair encUnary encUnary) :=
    listGetDWithInput hvp_gi hidx_gi (0, 0)
  have hv1 : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ =>
        q.1.distinctVertices.getD ((megVertexPairs q.1).getD q.2 (0, 0)).1 0)
      (encPair encGraph encUnary) encNat :=
    listGetDWithInput hV_gi hp.fst' 0
  have hv2 : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ =>
        q.1.distinctVertices.getD ((megVertexPairs q.1).getD q.2 (0, 0)).2 0)
      (encPair encGraph encUnary) encNat :=
    listGetDWithInput hV_gi hp.snd' 0
  have hpairList : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × ℕ =>
        let p := (megVertexPairs q.1).getD q.2 (0, 0)
        [q.1.distinctVertices.getD p.1 0, q.1.distinctVertices.getD p.2 0])
      (encPair encGraph encUnary) (encList encNat) :=
    cons' hv1 (cons' hv2 (const []))
  have hflat : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (greedySetCover (megSetSystem G)).flatMap fun idx =>
          let p := (megVertexPairs G).getD idx (0, 0)
          [G.distinctVertices.getD p.1 0, G.distinctVertices.getD p.2 0])
      encGraph (encList encNat) :=
    flatMapWithInput
      (f := fun (G : Cslib.Complexity.Graph) (idx : ℕ) =>
        let p := (megVertexPairs G).getD idx (0, 0)
        [G.distinctVertices.getD p.1 0, G.distinctVertices.getD p.2 0])
      hI hpairList
  exact computableInPolyTime_dedupNat.comp' hflat

/-- **Theorem 6.1 (`\label{minimizationGraph}`, `main.tex:532-585`)**: `megApx` is a polynomial-time
`2 * √(|V(G)| * ln |V(G)|)`-approximation algorithm (`O(√(|V(G)| * ln |V(G)|))`) for the MEG-set
optimization problem (`minMEGSet`). -/
theorem megApx_isApprox :
    minMEGSet.IsApprox
      (fun G => 2 * Real.sqrt (G.vertices.toFinset.card * Real.log G.vertices.toFinset.card))
      megApx := by
  intro G _
  refine ⟨megApx_feasible G, ?_⟩
  simpa only [minMEGSet_cost, minMEGSet_opt] using megApx_card_bound G

end Papers.arxiv_2506_12021
