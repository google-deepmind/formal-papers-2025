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

public import Papers.arxiv_2505_03419.OracleUpdate
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Main Greedy Peeling Algorithm, Runtime, Call-Frequency, and Space Bounds

This module formalizes the greedy peeling algorithm `Main`, its Oracle execution trace, cumulative
work and space functionals, amortized runtime and call-frequency bounds, main correctness/complexity
theorem, and concrete graph witnesses for `arXiv:2505.03419v2` (*A practical algorithm for
2-admissibility*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_03419.oraclePeelRun`, `Papers.arxiv_2505_03419.mainTrace`,
  `Papers.arxiv_2505_03419.mainAlgorithm`
- `Papers.arxiv_2505_03419.mainTotalUpdateOwnWork`,
  `Papers.arxiv_2505_03419.mainTotalAugmentingWork`,
  `Papers.arxiv_2505_03419.mainTotalUpdateWork`,
  `Papers.arxiv_2505_03419.mainAugmentingCalls`
- `Papers.arxiv_2505_03419.oracleEdgeMatchingSpace`,
  `Papers.arxiv_2505_03419.oracleFullSpace`,
  `Papers.arxiv_2505_03419.mainPeakEdgeAuxSpace`,
  `Papers.arxiv_2505_03419.mainPeakTotalSpace`
- `Papers.arxiv_2505_03419.lemma_update_runtime`,
  `Papers.arxiv_2505_03419.lemma_augmenting_calls`,
  `Papers.arxiv_2505_03419.lemma_augmenting_runtime`,
  `Papers.arxiv_2505_03419.theorem_main`
- `Papers.arxiv_2505_03419.mainAlgorithm_witness_pathGraph_four`,
  `Papers.arxiv_2505_03419.mainAlgorithm_witness_completeGraph_four`,
  `Papers.arxiv_2505_03419.mainAlgorithm_witness_measuresFigureGraph`

## Source correspondence

- Section 3 (*The theoretical algorithm*, `main.tex` lines 605–619): `oraclePeelRun`, `mainTrace`,
  and `mainAlgorithm`.
- Lemma 7 (`\label{lemma:UpdateRT}`, `main.tex` lines 932–956): `lemma_update_runtime`.
- Lemma 8 (`\label{lemma:AugmentingCalls}`, `main.tex` lines 958–981): `lemma_augmenting_calls`.
- Lemma 9 (`\label{lemma:AugmentingRT}`, `main.tex` lines 1031–1053): `lemma_augmenting_runtime`.
- Theorem 1 (`\label{theorem:main}`, `main.tex` lines 1058–1085): `theorem_main`.
-/

public section

namespace Papers.arxiv_2505_03419

open SimpleGraph Finset

/-! ### 1. Greedy Peeling Execution, Algorithm `Main`, and Resource Functionals -/

section Definitions

/-- Constructs an equivalence `Fin (Fintype.card V) ≃ V` by indexing a duplicate-free list of
length `Fintype.card V`. -/
noncomputable def equivOfNodupCard {V : Type*} [Fintype V] (l : List V)
    (hlen : l.length = Fintype.card V) (hnodup : l.Nodup) : Fin (Fintype.card V) ≃ V :=
  Equiv.ofBijective (fun i : Fin (Fintype.card V) ↦ l.get (i.cast hlen.symm))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hij ↦ Fin.cast_injective hlen.symm ((List.nodup_iff_injective_get.mp hnodup) hij),
        Fintype.card_fin _⟩)

theorem equivOfNodupCard_def {V : Type*} [Fintype V] (l : List V)
    (hlen : l.length = Fintype.card V) (hnodup : l.Nodup) :
    equivOfNodupCard l hlen hnodup =
      Equiv.ofBijective (fun i : Fin (Fintype.card V) ↦ l.get (i.cast hlen.symm))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ hij ↦ Fin.cast_injective hlen.symm
              ((List.nodup_iff_injective_get.mp hnodup) hij),
            Fintype.card_fin _⟩) := by rfl

@[simp] theorem equivOfNodupCard_apply {V : Type*} [Fintype V] (l : List V)
    (hlen : l.length = Fintype.card V) (hnodup : l.Nodup) (i : Fin (Fintype.card V)) :
    equivOfNodupCard l hlen hnodup i = l[i.1]'(by omega) := by rfl

section ExplicitGraphDefs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Runs the greedy Oracle peeling loop from state `st`, recording each transition `(st_t, v_t)`
before invoking `oracleUpdate` and returning `true` iff `L` becomes empty. -/
noncomputable def oraclePeelRun (p : ℕ) (st : OracleState V) :
    List (OracleState V × V) × Bool :=
  if _hL : st.L.Nonempty then
    match returnVertex st with
    | none => ([], false)
    | some v =>
      if _hv : v ∈ st.L then
        ((st, v) :: (oraclePeelRun p (oracleUpdate G p st v)).1,
          (oraclePeelRun p (oracleUpdate G p st v)).2)
      else ([], false)
  else ([], true)
termination_by #st.L
decreasing_by rw [oracleUpdate_L]; exact card_erase_lt_of_mem _hv

theorem oraclePeelRun_def (p : ℕ) (st : OracleState V) :
    oraclePeelRun G p st =
      if _hL : st.L.Nonempty then
        match returnVertex st with
        | none => ([], false)
        | some v =>
          if _hv : v ∈ st.L then
            ((st, v) :: (oraclePeelRun G p (oracleUpdate G p st v)).1,
              (oraclePeelRun G p (oracleUpdate G p st v)).2)
          else ([], false)
      else ([], true) := by
  rw [oraclePeelRun]; cases returnVertex st <;> split_ifs <;> rfl

private lemma oraclePeelRun_mem_L_aux (p : ℕ) :
    ∀ (n : ℕ) (st : OracleState V), #st.L = n →
      ∀ {x : V}, x ∈ (oraclePeelRun G p st).1.map Prod.snd → x ∈ st.L := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro st hcard x hx; rw [oraclePeelRun_def] at hx; split_ifs at hx with hne
    · cases hret : returnVertex st with
      | none => simp [hret] at hx
      | some v =>
        simp only [hret] at hx; split_ifs at hx with hv
        · simp only [List.map_cons, List.mem_cons] at hx; rcases hx with rfl | hx'
          · exact hv
          · have hlt : #(oracleUpdate G p st v).L < n := by
              rw [oracleUpdate_L, ← hcard]; exact card_erase_lt_of_mem hv
            have hmem := ih _ hlt (oracleUpdate G p st v) rfl hx'
            rw [oracleUpdate_L] at hmem; exact mem_of_mem_erase hmem
        · simp at hx
    · simp at hx

/-- Vertices peeled along any `oraclePeelRun` trajectory are pairwise distinct. -/
theorem oraclePeelRun_nodup (p : ℕ) (st : OracleState V) :
    ((oraclePeelRun G p st).1.map Prod.snd).Nodup := by
  suffices ∀ (n : ℕ) (s : OracleState V), #s.L = n →
      ((oraclePeelRun G p s).1.map Prod.snd).Nodup from this #st.L st rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard; rw [oraclePeelRun_def]; split_ifs with hne
    · cases hret : returnVertex s with
      | none => simp
      | some v =>
        simp only []; split_ifs with hv
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hv_in ↦ ?_, ih _ ?_ (oracleUpdate G p s v) rfl⟩
          · have hv_mem := oraclePeelRun_mem_L_aux G p _ (oracleUpdate G p s v) rfl hv_in
            rw [oracleUpdate_L] at hv_mem; exact notMem_erase v s.L hv_mem
          · rw [oracleUpdate_L, ← hcard]; exact card_erase_lt_of_mem hv
        · simp
    · simp

/-- When `oraclePeelRun` succeeds (`snd = true`), the peeled vertices exhaust `st.L`. -/
theorem oraclePeelRun_toFinset_of_true {p : ℕ} {st : OracleState V}
    (htrue : (oraclePeelRun G p st).2 = true) :
    ((oraclePeelRun G p st).1.map Prod.snd).toFinset = st.L := by
  suffices ∀ (n : ℕ) (s : OracleState V), #s.L = n → (oraclePeelRun G p s).2 = true →
      ((oraclePeelRun G p s).1.map Prod.snd).toFinset = s.L from this #st.L st rfl htrue
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hs; rw [oraclePeelRun_def] at hs ⊢; split_ifs at hs ⊢ with hne
    · cases hret : returnVertex s with
      | none => simp [hret] at hs
      | some v =>
        simp only [hret] at hs ⊢; split_ifs at hs ⊢ with hv
        simp only [List.map_cons, List.toFinset_cons]
        have hlt : #(oracleUpdate G p s v).L < n := by
          rw [oracleUpdate_L, ← hcard]; exact card_erase_lt_of_mem hv
        rw [ih _ hlt (oracleUpdate G p s v) rfl hs, oracleUpdate_L, insert_erase hv]
    · rw [not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- When `oraclePeelRun` succeeds (`snd = true`), the trace has length `#st.L`. -/
theorem oraclePeelRun_length_of_true {p : ℕ} {st : OracleState V}
    (htrue : (oraclePeelRun G p st).2 = true) : (oraclePeelRun G p st).1.length = #st.L := by
  have hlen : ((oraclePeelRun G p st).1.map Prod.snd).length = #st.L := by
    rw [← List.toFinset_card_of_nodup (oraclePeelRun_nodup G p st),
      oraclePeelRun_toFinset_of_true G htrue]
  simpa using hlen

/-- Execution trace of `Main` on graph `G` and parameter `p`: empty if `#G.edgeFinset` exceeds
`p * Fintype.card V`, and otherwise the sequence of `(st_t, v_t)` Oracle peeling transitions from
`initOracle G p`. -/
noncomputable def mainTrace (p : ℕ) : List (OracleState V × V) :=
  if #G.edgeFinset ≤ p * Fintype.card V then (oraclePeelRun G p (initOracle G p)).1 else []

theorem mainTrace_def (p : ℕ) : mainTrace G p =
    if #G.edgeFinset ≤ p * Fintype.card V then (oraclePeelRun G p (initOracle G p)).1
    else [] := by rfl

/-- The greedy `Main` algorithm deciding whether `G.admissibility 2 ≤ p`: checks the edge bound
`#G.edgeFinset ≤ p * Fintype.card V`, runs the Oracle peeling loop from right to left, and returns
either `some ord` (reversing `v_{|G|}, ..., v_1` into `v_1, ..., v_{|G|}`) or `none`. -/
noncomputable def mainAlgorithm (p : ℕ) : Option (Fin (Fintype.card V) ≃ V) :=
  if #G.edgeFinset ≤ p * Fintype.card V then
    if h : (oraclePeelRun G p (initOracle G p)).2 = true then
      some (equivOfNodupCard (((oraclePeelRun G p (initOracle G p)).1.map Prod.snd).reverse)
        (by simp [oraclePeelRun_length_of_true G h])
        (List.nodup_reverse.mpr (oraclePeelRun_nodup G p (initOracle G p))))
    else none
  else none

theorem mainAlgorithm_def (p : ℕ) : mainAlgorithm G p =
    if #G.edgeFinset ≤ p * Fintype.card V then
      if h : (oraclePeelRun G p (initOracle G p)).2 = true then
        some (equivOfNodupCard (((oraclePeelRun G p (initOracle G p)).1.map Prod.snd).reverse)
          (by simp [oraclePeelRun_length_of_true G h])
          (List.nodup_reverse.mpr (oraclePeelRun_nodup G p (initOracle G p))))
      else none
    else none := by rfl

/-- Cumulative direct loop work of `Update` (excluding `Augmenting` calls) along `mainTrace`. -/
noncomputable def mainTotalUpdateOwnWork (p : ℕ) : ℕ :=
  ((mainTrace G p).map fun step ↦ updateOwnWork G p step.1 step.2).sum

theorem mainTotalUpdateOwnWork_def (p : ℕ) : mainTotalUpdateOwnWork G p =
    ((mainTrace G p).map fun step ↦ updateOwnWork G p step.1 step.2).sum := by rfl

/-- Cumulative work of all `Augmenting` calls invoked during `mainTrace`. -/
noncomputable def mainTotalAugmentingWork (p : ℕ) : ℕ :=
  ((mainTrace G p).map fun step ↦ updateAugmentingWork G p step.1 step.2).sum

theorem mainTotalAugmentingWork_def (p : ℕ) : mainTotalAugmentingWork G p =
    ((mainTrace G p).map fun step ↦ updateAugmentingWork G p step.1 step.2).sum := by rfl

/-- Total cumulative work of `Update` (including `Augmenting` calls) along `mainTrace`. -/
noncomputable def mainTotalUpdateWork (p : ℕ) : ℕ :=
  ((mainTrace G p).map fun step ↦ updateTotalWork G p step.1 step.2).sum

theorem mainTotalUpdateWork_def (p : ℕ) : mainTotalUpdateWork G p =
    ((mainTrace G p).map fun step ↦ updateTotalWork G p step.1 step.2).sum := by rfl

/-- Number of `Update` steps in `mainTrace` that invoke `Augmenting` on vertex `u`. -/
noncomputable def mainAugmentingCalls (p : ℕ) (u : V) : ℕ :=
  (mainTrace G p).countP fun step ↦ decide (u ∈ updateAugmentingTargets G p step.1 step.2)

theorem mainAugmentingCalls_def (p : ℕ) (u : V) : mainAugmentingCalls G p u =
    (mainTrace G p).countP fun step ↦
      decide (u ∈ updateAugmentingTargets G p step.1 step.2) := by rfl

end ExplicitGraphDefs

/-- Space occupied by the partitioned neighborhood lists `nL`, `nR` and local matchings in an
`OracleState`. -/
def oracleEdgeMatchingSpace {V : Type*} [Fintype V] (st : OracleState V) : ℕ :=
  (∑ w : V, (#(st.nL w) + #(st.nR w))) + ∑ w : V, (st.matching w).size

theorem oracleEdgeMatchingSpace_def {V : Type*} [Fintype V] (st : OracleState V) :
    oracleEdgeMatchingSpace st =
      (∑ w : V, (#(st.nL w) + #(st.nR w))) + ∑ w : V, (st.matching w).size := by rfl

/-- Total space of an `OracleState`, including `#st.candidates` together with neighborhood and
matching structures. -/
def oracleFullSpace {V : Type*} [Fintype V] (st : OracleState V) : ℕ :=
  #st.candidates + oracleEdgeMatchingSpace st

theorem oracleFullSpace_def {V : Type*} [Fintype V] (st : OracleState V) :
    oracleFullSpace st = #st.candidates + oracleEdgeMatchingSpace st := by rfl

section SpaceDefs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Peak auxiliary digraph space over all `Augmenting` calls within a single `Update` step. -/
noncomputable def stepPeakAugmentingAuxSpace (p : ℕ) (st : OracleState V) (v : V) : ℕ :=
  (updateAugmentingTargets G p st v).sup fun u ↦
    augmentingAuxSpace G (updateLoop3 G st v).L u ((updateLoop3 G st v).matching u)

theorem stepPeakAugmentingAuxSpace_def (p : ℕ) (st : OracleState V) (v : V) :
    stepPeakAugmentingAuxSpace G p st v =
      (updateAugmentingTargets G p st v).sup fun u ↦
        augmentingAuxSpace G (updateLoop3 G st v).L u ((updateLoop3 G st v).matching u) := by rfl

/-- Peak of `oracleEdgeMatchingSpace` plus active `augmentingAuxSpace` across a single `Update`
transition `(st, v)`. -/
noncomputable def stepPeakEdgeAuxSpace (p : ℕ) (st : OracleState V) (v : V) : ℕ :=
  max (max (oracleEdgeMatchingSpace st) (oracleEdgeMatchingSpace (oracleUpdate G p st v)))
    (max (oracleEdgeMatchingSpace (updateLoop3 G st v))
      (oracleEdgeMatchingSpace (updateLoop4 G p st v)) + stepPeakAugmentingAuxSpace G p st v)

theorem stepPeakEdgeAuxSpace_def (p : ℕ) (st : OracleState V) (v : V) :
    stepPeakEdgeAuxSpace G p st v =
      max (max (oracleEdgeMatchingSpace st) (oracleEdgeMatchingSpace (oracleUpdate G p st v)))
        (max (oracleEdgeMatchingSpace (updateLoop3 G st v))
          (oracleEdgeMatchingSpace (updateLoop4 G p st v)) +
          stepPeakAugmentingAuxSpace G p st v) := by rfl

/-- Peak of `oracleFullSpace` plus active `augmentingAuxSpace` across a single `Update` transition
`(st, v)`. -/
noncomputable def stepPeakTotalSpace (p : ℕ) (st : OracleState V) (v : V) : ℕ :=
  max (max (oracleFullSpace st) (oracleFullSpace (oracleUpdate G p st v)))
    (max (oracleFullSpace (updateLoop3 G st v))
      (oracleFullSpace (updateLoop4 G p st v)) + stepPeakAugmentingAuxSpace G p st v)

theorem stepPeakTotalSpace_def (p : ℕ) (st : OracleState V) (v : V) :
    stepPeakTotalSpace G p st v =
      max (max (oracleFullSpace st) (oracleFullSpace (oracleUpdate G p st v)))
        (max (oracleFullSpace (updateLoop3 G st v))
          (oracleFullSpace (updateLoop4 G p st v)) + stepPeakAugmentingAuxSpace G p st v) := by rfl

/-- Peak edge-and-matching plus `Augmenting` auxiliary space across the entire execution of
`Main`. -/
noncomputable def mainPeakEdgeAuxSpace (p : ℕ) : ℕ :=
  ((mainTrace G p).map fun step ↦ stepPeakEdgeAuxSpace G p step.1 step.2).foldr max
    (oracleEdgeMatchingSpace (initOracle G p))

theorem mainPeakEdgeAuxSpace_def (p : ℕ) : mainPeakEdgeAuxSpace G p =
    ((mainTrace G p).map fun step ↦ stepPeakEdgeAuxSpace G p step.1 step.2).foldr max
      (oracleEdgeMatchingSpace (initOracle G p)) := by rfl

/-- Peak total space (including `#candidates`) across the entire execution of `Main`. -/
noncomputable def mainPeakTotalSpace (p : ℕ) : ℕ :=
  ((mainTrace G p).map fun step ↦ stepPeakTotalSpace G p step.1 step.2).foldr max
    (oracleFullSpace (initOracle G p))

theorem mainPeakTotalSpace_def (p : ℕ) : mainPeakTotalSpace G p =
    ((mainTrace G p).map fun step ↦ stepPeakTotalSpace G p step.1 step.2).foldr max
      (oracleFullSpace (initOracle G p)) := by rfl

end SpaceDefs
end Definitions

/-! ### 2. Execution Trace Structural & Invariant Lemmas -/

section TraceInvariants

section AbstractTrace
variable {V : Type*} [DecidableEq V]

private lemma trace_L_antitone {tr : List (OracleState V × V)}
    (hstep : ∀ {m : ℕ} (hm : m + 1 < tr.length),
      (tr[m + 1]'hm).1.L = (tr[m]'(by omega)).1.L.erase (tr[m]'(by omega)).2)
    {i j : ℕ} (hij : i ≤ j) (hj : j < tr.length) : (tr[j]'hj).1.L ⊆ (tr[i]'(by omega)).1.L := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Subset.rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | _
    · exact Subset.rfl
    · rw [hstep hj]; exact (erase_subset _ _).trans (ih (by omega) (by omega))

private lemma trace_L_subset_erase_of_lt {tr : List (OracleState V × V)}
    (hstep : ∀ {m : ℕ} (hm : m + 1 < tr.length),
      (tr[m + 1]'hm).1.L = (tr[m]'(by omega)).1.L.erase (tr[m]'(by omega)).2)
    {i j : ℕ} (hij : i < j) (hj : j < tr.length) :
    (tr[j]'hj).1.L ⊆ (tr[i]'(by omega)).1.L.erase (tr[i]'(by omega)).2 := by
  rw [← hstep (by omega : i + 1 < tr.length)]; exact trace_L_antitone hstep (by omega) hj

private lemma trace_exists_step_of_mem_L_sdiff {tr : List (OracleState V × V)}
    (hstep : ∀ {m : ℕ} (hm : m + 1 < tr.length),
      (tr[m + 1]'hm).1.L = (tr[m]'(by omega)).1.L.erase (tr[m]'(by omega)).2)
    {i j : ℕ} (hij : i ≤ j) (hj : j < tr.length) {w : V}
    (hw_in : w ∈ (tr[i]'(by omega)).1.L) (hw_out : w ∉ (tr[j]'hj).1.L) :
    ∃ (k : ℕ) (hk : k < tr.length), i ≤ k ∧ k < j ∧ (tr[k]'hk).2 = w := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact (hw_out hw_in).elim
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | _
    · exact (hw_out hw_in).elim
    · rw [hstep hj] at hw_out
      by_cases hwm : w = (tr[m]'(by omega)).2
      · exact ⟨m, by omega, by omega, by omega, hwm.symm⟩
      · have hw_out' : w ∉ (tr[m]'(by omega)).1.L := fun hmem ↦
          hw_out (mem_erase.mpr ⟨hwm, hmem⟩)
        obtain ⟨k, hk, hik, _, hkw⟩ := ih (by omega) (by omega) hw_in hw_out'
        exact ⟨k, hk, hik, by omega, hkw⟩

end AbstractTrace

section GraphTrace
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma oraclePeelRun_step_invariants {p : ℕ} {st : OracleState V}
    (hcond : OracleConditionsHold G p st) (hR : ∀ x ∈ st.R, #(st.nL x) ≤ p) :
    ∀ step ∈ (oraclePeelRun G p st).1,
      OracleConditionsHold G p step.1 ∧ step.2 ∈ step.1.candidates ∧
        ∀ x ∈ step.1.R, #(step.1.nL x) ≤ p := by
  suffices ∀ (n : ℕ) (s : OracleState V), #s.L = n →
      OracleConditionsHold G p s → (∀ x ∈ s.R, #(s.nL x) ≤ p) →
      ∀ step ∈ (oraclePeelRun G p s).1,
        OracleConditionsHold G p step.1 ∧ step.2 ∈ step.1.candidates ∧
          ∀ x ∈ step.1.R, #(step.1.nL x) ≤ p from this #st.L st rfl hcond hR
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hs hRs; rw [oraclePeelRun_def]; split_ifs with hne
    · cases hret : returnVertex s with
      | none => simp
      | some v =>
        have hv : v ∈ s.candidates := returnVertex_mem_candidates hret
        have hvL : v ∈ s.L := (oracleConditionsHold_iff.mp hs).1.candidates_subset_L hv
        simp only [hvL, ↓reduceDIte, List.mem_cons]; rintro step (rfl | hmem)
        · exact ⟨hs, hv, hRs⟩
        · have hlt : #(oracleUpdate G p s v).L < n := by
            rw [oracleUpdate_L, ← hcard]; exact card_erase_lt_of_mem hvL
          exact ih _ hlt (oracleUpdate G p s v) rfl
            (lemma_update_step hs hv) (right_nL_le_step hs hv hRs) step hmem
    · simp

private lemma oraclePeelRun_chain {p : ℕ} {st : OracleState V} :
    ∀ {i : ℕ} (hi : i + 1 < (oraclePeelRun G p st).1.length),
      ((oraclePeelRun G p st).1[i + 1]'hi).1 =
        oracleUpdate G p ((oraclePeelRun G p st).1[i]'(by omega)).1
          ((oraclePeelRun G p st).1[i]'(by omega)).2 := by
  suffices ∀ (n : ℕ) (s : OracleState V), #s.L = n →
      ∀ {i : ℕ} (hi : i + 1 < (oraclePeelRun G p s).1.length),
        ((oraclePeelRun G p s).1[i + 1]'hi).1 =
          oracleUpdate G p ((oraclePeelRun G p s).1[i]'(by omega)).1
            ((oraclePeelRun G p s).1[i]'(by omega)).2 from fun {_} hi ↦ this #st.L st rfl hi
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard i hi; have hdef := oraclePeelRun_def G p s; split_ifs at hdef with hne
    · cases hret : returnVertex s with
      | none => simp [hret] at hdef; simp [hdef] at hi
      | some v =>
        simp only [hret] at hdef; split_ifs at hdef with hv
        · cases i with
          | zero =>
            have hi' : 0 < (oraclePeelRun G p (oracleUpdate G p s v)).1.length := by
              rw [hdef] at hi; simpa using hi
            have hdef2 := oraclePeelRun_def G p (oracleUpdate G p s v)
            split_ifs at hdef2 with hne2
            · cases hret2 : returnVertex (oracleUpdate G p s v) with
              | none => simp [hret2] at hdef2; simp [hdef2] at hi'
              | some v2 =>
                simp only [hret2] at hdef2; split_ifs at hdef2 with hv2
                · simp [hdef, hdef2]
                · simp [hdef2] at hi'
            · simp [hdef2] at hi'
          | succ j =>
            have hlt : #(oracleUpdate G p s v).L < n := by
              rw [oracleUpdate_L, ← hcard]; exact card_erase_lt_of_mem hv
            have hj : j + 1 < (oraclePeelRun G p (oracleUpdate G p s v)).1.length := by
              rw [hdef] at hi; simpa using hi
            simpa [hdef] using ih _ hlt (oracleUpdate G p s v) rfl hj
        · simp [hdef] at hi
    · simp [hdef] at hi

end GraphTrace

section MainTraceLemmas
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma mainTrace_nodup (p : ℕ) : ((mainTrace G p).map Prod.snd).Nodup := by
  rw [mainTrace_def]; split_ifs
  · exact oraclePeelRun_nodup G p (initOracle G p)
  · simp

private lemma mainTrace_step_invariants (p : ℕ) {step : OracleState V × V}
    (hmem : step ∈ mainTrace G p) :
    OracleConditionsHold G p step.1 ∧ step.2 ∈ step.1.candidates ∧
      ∀ x ∈ step.1.R, #(step.1.nL x) ≤ p := by
  rw [mainTrace_def] at hmem; split_ifs at hmem with hedge
  · exact oraclePeelRun_step_invariants (lemma_update_init G p) (by simp) step hmem
  · simp at hmem

private lemma mainTrace_L_step_eq (p : ℕ) {i : ℕ} (hi : i + 1 < (mainTrace G p).length) :
    ((mainTrace G p)[i + 1]'hi).1.L =
      ((mainTrace G p)[i]'(by omega)).1.L.erase ((mainTrace G p)[i]'(by omega)).2 := by
  have hdef := mainTrace_def G p; split_ifs at hdef with hedge
  · simp only [hdef] at hi ⊢; rw [oraclePeelRun_chain hi, oracleUpdate_L]
  · simp [hdef] at hi

end MainTraceLemmas
end TraceInvariants

/-! ### 3. Direct Update Runtime Bound -/

section UpdateRuntime
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_map_le_of_forall_mem {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma sum_map_add_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x ↦ f x + c).sum = (l.map f).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih]; ring

private lemma sum_map_eq_sum_toFinset_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) (f : α → ℕ) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnodup with ⟨ha, htl⟩
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [sum_insert (List.mem_toFinset.not.mpr ha), ih htl]

/-- Cumulative `Update` work decomposes into direct loop work plus `Augmenting` work, and the
direct loop work across `Main` is bounded by `7 * p ^ 3 * Fintype.card V`. -/
theorem lemma_update_runtime (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    mainTotalUpdateWork G p = mainTotalUpdateOwnWork G p + mainTotalAugmentingWork G p ∧
      mainTotalUpdateOwnWork G p ≤ 7 * p ^ 3 * Fintype.card V := by
  refine ⟨?_, ?_⟩
  · rw [mainTotalUpdateWork_def, mainTotalUpdateOwnWork_def, mainTotalAugmentingWork_def]
    have hfun : (fun step : OracleState V × V ↦ updateTotalWork G p step.1 step.2) =
        fun step ↦ updateOwnWork G p step.1 step.2 + updateAugmentingWork G p step.1 step.2 := by
      funext step; exact updateTotalWork_def G p step.1 step.2
    rw [hfun, List.sum_map_add]
  · rw [mainTotalUpdateOwnWork_def]
    by_cases hedge : #G.edgeFinset ≤ p * Fintype.card V
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · have hzero : ∀ step ∈ mainTrace G 0, updateOwnWork G 0 step.1 step.2 = 0 := fun step hm ↦
          let ⟨hcond, hv, hR⟩ := mainTrace_step_invariants G 0 hm
          (update_zero_spec hcond hv hR).2.1
        have hle0 := sum_map_le_of_forall_mem fun step hmem ↦ (hzero step hmem).le
        have hsum0 : ((mainTrace G 0).map fun _ ↦ 0).sum = 0 := by simp
        rw [hsum0] at hle0; omega
      · have hstep_le : ∀ step ∈ mainTrace G p,
            updateOwnWork G p step.1 step.2 ≤ G.degree step.2 + 5 * p ^ 3 := fun step hm ↦
          let ⟨hcond, hv, hR⟩ := mainTrace_step_invariants G p hm
          updateOwnWork_le hcond hv hR
        have hnodup := mainTrace_nodup G p
        have hlen_le : (mainTrace G p).length ≤ Fintype.card V := by
          have h1 : ((mainTrace G p).map Prod.snd).length ≤ Fintype.card V := by
            rw [← List.toFinset_card_of_nodup hnodup]; exact card_le_univ _
          simpa using h1
        have hdeg_le : ((mainTrace G p).map fun step ↦ G.degree step.2).sum ≤
            2 * #G.edgeFinset := by
          have hmap : ((mainTrace G p).map fun step ↦ G.degree step.2) =
              ((mainTrace G p).map Prod.snd).map (fun v ↦ G.degree v) := by simp [List.map_map]
          rw [hmap, sum_map_eq_sum_toFinset_of_nodup hnodup]
          calc ∑ v ∈ ((mainTrace G p).map Prod.snd).toFinset, G.degree v
              ≤ ∑ v : V, G.degree v := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
        have hp_pow : p ≤ p ^ 3 := by simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ 3)
        calc ((mainTrace G p).map fun step ↦ updateOwnWork G p step.1 step.2).sum
            ≤ ((mainTrace G p).map fun step ↦ G.degree step.2 + 5 * p ^ 3).sum :=
              sum_map_le_of_forall_mem hstep_le
          _ = ((mainTrace G p).map fun step ↦ G.degree step.2).sum +
              (mainTrace G p).length * (5 * p ^ 3) :=
              sum_map_add_const (mainTrace G p) (fun step ↦ G.degree step.2) (5 * p ^ 3)
          _ ≤ 2 * #G.edgeFinset + Fintype.card V * (5 * p ^ 3) :=
              Nat.add_le_add hdeg_le (Nat.mul_le_mul_right _ hlen_le)
          _ ≤ 2 * (p * Fintype.card V) + Fintype.card V * (5 * p ^ 3) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 2 hedge) _
          _ = 2 * p * Fintype.card V + 5 * p ^ 3 * Fintype.card V := by ring
          _ ≤ 2 * p ^ 3 * Fintype.card V + 5 * p ^ 3 * Fintype.card V := by nlinarith [hp_pow]
          _ = 7 * p ^ 3 * Fintype.card V := by ring
    · simp [mainTrace_def, hedge]

end UpdateRuntime

/-! ### 4. Frequency Bound on `Augmenting` Calls per Vertex -/

section AugmentingCalls
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma countP_eq_card_fin_filter {α : Type*} (l : List α) (q : α → Bool) :
    l.countP q = #(Finset.univ.filter fun i : Fin l.length ↦ q l[i.1] = true) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, ih, Fin.univ_succ, cons_eq_insert, filter_insert]
    by_cases hqa : q a = true <;> simp [hqa, filter_map, card_map]

private lemma twoStepLeft_subset_biUnion_of_isMaximalMatching {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : Finset V} {u : V} {M : BipartiteMatching V}
    (hmax : IsMaximalMatching G (rightNeighbors G L u) (twoStepLeft G L u) M) :
    twoStepLeft G L u ⊆ M.rightVerts.biUnion fun x ↦ leftNeighbors G L x := by
  rcases isMaximalMatching_iff.mp hmax with ⟨hvalid, hmax_prop⟩
  intro z hz
  rcases mem_twoStepLeft_iff_exists_rightNeighbors.mp hz with ⟨hzL, _, _, x, hxR, hzx⟩
  rcases hmax_prop x hxR z hz (mem_leftNeighbors_iff.mp hzx).1 with hxM | hzM
  · exact mem_biUnion.mpr ⟨x, hxM, hzx⟩
  · obtain ⟨x', hx'z⟩ := BipartiteMatching.mem_leftVerts_iff.mp hzM
    exact mem_biUnion.mpr ⟨x', BipartiteMatching.mem_rightVerts_iff.mpr ⟨z, hx'z⟩,
      mem_leftNeighbors_iff.mpr ⟨hvalid.adj hx'z, hzL⟩⟩

private lemma countP_augmenting_le_of_trace {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℕ} (hp : 0 < p) (u : V) (tr : List (OracleState V × V))
    (hnodup : (tr.map Prod.snd).Nodup)
    (hinv : ∀ step ∈ tr, OracleConditionsHold G p step.1 ∧ step.2 ∈ step.1.candidates ∧
      ∀ x ∈ step.1.R, #(step.1.nL x) ≤ p)
    (hstep : ∀ {m : ℕ} (hm : m + 1 < tr.length),
      (tr[m + 1]'hm).1.L = (tr[m]'(by omega)).1.L.erase (tr[m]'(by omega)).2) :
    (tr.countP fun step ↦ decide (u ∈ updateAugmentingTargets G p step.1 step.2)) ≤
      5 * p ^ 2 := by
  rw [countP_eq_card_fin_filter]
  obtain ⟨I, hI_def⟩ : ∃ I : Finset (Fin tr.length),
      I = Finset.univ.filter fun t : Fin tr.length ↦
        decide (u ∈ updateAugmentingTargets G p (tr[t.1]).1 (tr[t.1]).2) = true := ⟨_, rfl⟩
  rw [← hI_def]
  by_cases hI : I.Nonempty
  · obtain ⟨t₀, ht₀_mem, ht₀_min⟩ : ∃ t₀ ∈ I, ∀ t ∈ I, t₀ ≤ t :=
      ⟨I.min' hI, min'_mem I hI, fun t ht ↦ min'_le I t ht⟩
    obtain ⟨st₀, v₀, hstv₀⟩ : ∃ st₀ v₀, tr[t₀.1] = (st₀, v₀) :=
      ⟨(tr[t₀.1]).1, (tr[t₀.1]).2, Prod.mk.eta.symm⟩
    have ht₀_tgt : u ∈ updateAugmentingTargets G p st₀ v₀ := by
      have hmem := ht₀_mem; rw [hI_def, mem_filter] at hmem
      have hd := of_decide_eq_true hmem.2; rwa [hstv₀] at hd
    rcases hinv (st₀, v₀) (hstv₀ ▸ List.getElem_mem t₀.isLt) with ⟨hcond₀, hv₀, hR₀⟩
    rcases augmentingCalledInUpdate_spec hcond₀ hv₀ ht₀_tgt with
      ⟨_, _, _, hsum3₀, hmax3₀, _⟩
    rcases oracleConditionsHold_iff.mp hcond₀ with ⟨h1₀, h2₀, _⟩
    have hv₀L : v₀ ∈ st₀.L := h1₀.candidates_subset_L hv₀
    obtain ⟨Lstar, hLstar⟩ : ∃ Lstar : Finset V, Lstar = st₀.L.erase v₀ := ⟨_, rfl⟩
    obtain ⟨Mstar, hMstar⟩ : ∃ Mstar : BipartiteMatching V,
        Mstar = (updateLoop3 G st₀ v₀).matching u := ⟨_, rfl⟩
    rw [← hLstar, ← hMstar] at hmax3₀; rw [← hMstar] at hsum3₀
    have hnL3_eq : (updateLoop3 G st₀ v₀).nL u = leftNeighbors G Lstar u := by
      have h2_1 := oracleCond2_updateLoop1 h2₀ hv₀L
      rw [updateLoop3_nL, ((oracleCond2_iff.mp h2_1).2.2 u).1, updateLoop1_L, ← hLstar]
    have hsum_star : #(leftNeighbors G Lstar u) + Mstar.size = p := by rwa [hnL3_eq] at hsum3₀
    have hnL_star_le : #(leftNeighbors G Lstar u) ≤ p := by omega
    have hM_star_le : Mstar.size ≤ p := by omega
    have hvalid_star := (isMaximalMatching_iff.mp hmax3₀).1
    have hR_after₀ := right_nL_le_step hcond₀ hv₀ hR₀
    have hcond_after₀ := lemma_update_step hcond₀ hv₀
    have hnL_x_star : ∀ x ∈ Mstar.rightVerts, #(leftNeighbors G Lstar x) ≤ p := by
      intro x hx
      have hx_notL : x ∉ Lstar := (mem_rightNeighbors_iff.mp (hvalid_star.rightVerts_subset hx)).2
      have h2_next := (oracleConditionsHold_iff.mp hcond_after₀).2.1
      have hx_R : x ∈ (oracleUpdate G p st₀ v₀).R := by
        have huniv := (oracleCond2_iff.mp h2_next).2.1 ▸ mem_univ x
        rw [oracleUpdate_L, ← hLstar] at huniv; exact (mem_union.mp huniv).resolve_left hx_notL
      have hle := hR_after₀ x hx_R
      rwa [((oracleCond2_iff.mp h2_next).2.2 x).1, oracleUpdate_L, ← hLstar] at hle
    obtain ⟨Ku, hKu_def⟩ : ∃ Ku : Finset (Fin tr.length),
        Ku = Finset.univ.filter fun k : Fin tr.length ↦
          (tr[k.1]).2 ∈ leftNeighbors G Lstar u := ⟨_, rfl⟩
    obtain ⟨A₃, hA₃_def⟩ : ∃ A₃ : Finset V,
        A₃ = Ku.biUnion fun k ↦ leftNeighbors G (tr[k.1]).1.L (tr[k.1]).2 := ⟨_, rfl⟩
    have hA₂_card : #(twoStepLeft G Lstar u) ≤ p ^ 2 := by
      calc #(twoStepLeft G Lstar u)
          ≤ #(Mstar.rightVerts.biUnion fun x ↦ leftNeighbors G Lstar x) :=
            card_le_card (twoStepLeft_subset_biUnion_of_isMaximalMatching hmax3₀)
        _ ≤ ∑ x ∈ Mstar.rightVerts, #(leftNeighbors G Lstar x) := card_biUnion_le
        _ ≤ ∑ _x ∈ Mstar.rightVerts, p := sum_le_sum fun x hx ↦ hnL_x_star x hx
        _ = #Mstar.rightVerts * p := by simp
        _ ≤ p * p := by rw [hvalid_star.card_rightVerts]; exact Nat.mul_le_mul_right p hM_star_le
        _ = p ^ 2 := by ring
    have hinj_snd : Function.Injective (fun k : Fin tr.length ↦ (tr[k.1]).2) := by
      intro k₁ k₂ heq
      have hget : (tr.map Prod.snd).get (k₁.cast (by simp)) =
          (tr.map Prod.snd).get (k₂.cast (by simp)) := by simpa using heq
      exact Fin.cast_injective (by simp) ((List.nodup_iff_injective_get.mp hnodup) hget)
    have hKu_card : #Ku ≤ p := by
      calc #Ku ≤ #(leftNeighbors G Lstar u) := card_le_card_of_injOn
            (fun k : Fin tr.length ↦ (tr[k.1]).2)
            (fun k hk ↦ by rw [mem_coe, hKu_def, mem_filter] at hk; exact mem_coe.mpr hk.2)
            (fun _ _ _ _ h ↦ hinj_snd h)
        _ ≤ p := hnL_star_le
    have hnL_step_le : ∀ k : Fin tr.length, #(leftNeighbors G (tr[k.1]).1.L (tr[k.1]).2) ≤ p := by
      intro k
      rcases hinv (tr[k.1]) (List.getElem_mem k.isLt) with ⟨hcondk, hvk, _⟩
      rcases oracleConditionsHold_iff.mp hcondk with ⟨h1k, _, h3k⟩
      have hvkL : (tr[k.1]).2 ∈ (tr[k.1]).1.L := h1k.candidates_subset_L hvk
      have hpp := ((oracleCond1_iff.mp h1k (tr[k.1]).2).mp hvk).2
      have hle := le_pathPackingNumber_two_of_isValidMatching G
        (isMaximalMatching_iff.mp (((oracleCond3_iff.mp h3k).1 (tr[k.1]).2 hvkL).1)).1
      omega
    have hA₃_card : #A₃ ≤ p ^ 2 := by
      rw [hA₃_def]
      calc #(Ku.biUnion fun k ↦ leftNeighbors G (tr[k.1]).1.L (tr[k.1]).2)
          ≤ ∑ k ∈ Ku, #(leftNeighbors G (tr[k.1]).1.L (tr[k.1]).2) := card_biUnion_le
        _ ≤ ∑ _k ∈ Ku, p := sum_le_sum fun k _ ↦ hnL_step_le k
        _ = #Ku * p := by simp
        _ ≤ p * p := Nat.mul_le_mul_right p hKu_card
        _ = p ^ 2 := by ring
    have hmem_union : ∀ t ∈ I.erase t₀,
        (tr[t.1]).2 ∈ leftNeighbors G Lstar u ∪ twoStepLeft G Lstar u ∪ A₃ := by
      intro t ht; rcases mem_erase.mp ht with ⟨ht_ne, ht_I⟩
      have ht_lt : t₀ < t := lt_of_le_of_ne (ht₀_min t ht_I) ht_ne.symm
      have ht_tgt : u ∈ updateAugmentingTargets G p (tr[t.1]).1 (tr[t.1]).2 := by
        rw [hI_def, mem_filter] at ht_I; exact of_decide_eq_true ht_I.2
      rcases hinv (tr[t.1]) (List.getElem_mem t.isLt) with ⟨hcondt, hvt, _⟩
      have hvtL : (tr[t.1]).2 ∈ (tr[t.1]).1.L :=
        (oracleConditionsHold_iff.mp hcondt).1.candidates_subset_L hvt
      have hL_sub : (tr[t.1]).1.L ⊆ Lstar := by
        have hsub := trace_L_subset_erase_of_lt hstep ht_lt t.isLt
        rwa [hstv₀, ← hLstar] at hsub
      have hvt_star : (tr[t.1]).2 ∈ Lstar := hL_sub hvtL
      rcases augmentingCalledInUpdate_spec hcondt hvt ht_tgt with ⟨_, _, _, _, _, hadj | htwo⟩
      · exact mem_union_left _ (mem_union_left _ (mem_leftNeighbors_iff.mpr ⟨hadj.symm, hvt_star⟩))
      · rcases mem_twoStepLeft_iff.mp htwo with ⟨_, hnadj, hne_u, w, hw_notLt, hadj_uw, hadj_wv⟩
        by_cases hw_star : w ∈ Lstar
        · have ht01 : t₀.1 + 1 < tr.length := by omega
          have hw_in1 : w ∈ (tr[t₀.1 + 1]'ht01).1.L := by
            rw [hstep ht01, hstv₀, ← hLstar]; exact hw_star
          obtain ⟨k, hk, _, _, hkw⟩ := trace_exists_step_of_mem_L_sdiff hstep
            (by omega : t₀.1 + 1 ≤ t.1) t.isLt hw_in1 hw_notLt
          have hk_Ku : (⟨k, hk⟩ : Fin tr.length) ∈ Ku := by
            rw [hKu_def, mem_filter]
            exact ⟨mem_univ _, by rw [hkw]; exact mem_leftNeighbors_iff.mpr ⟨hadj_uw, hw_star⟩⟩
          have hvt_Lk : (tr[t.1]).2 ∈ (tr[k]'hk).1.L :=
            trace_L_antitone hstep (by omega : k ≤ t.1) t.isLt hvtL
          have hvt_nLk : (tr[t.1]).2 ∈ leftNeighbors G (tr[k]'hk).1.L (tr[k]'hk).2 := by
            rw [hkw]; exact mem_leftNeighbors_iff.mpr ⟨hadj_wv, hvt_Lk⟩
          rw [hA₃_def]; exact mem_union_right _ (mem_biUnion.mpr ⟨⟨k, hk⟩, hk_Ku, hvt_nLk⟩)
        · exact mem_union_left _ (mem_union_right _
            (mem_twoStepLeft_iff.mpr ⟨hvt_star, hnadj, hne_u, w, hw_star, hadj_uw, hadj_wv⟩))
    have herase_le : #(I.erase t₀) ≤ p + p ^ 2 + p ^ 2 := by
      calc #(I.erase t₀)
          ≤ #(leftNeighbors G Lstar u ∪ twoStepLeft G Lstar u ∪ A₃) :=
            card_le_card_of_injOn (fun t : Fin tr.length ↦ (tr[t.1]).2)
              hmem_union (fun _ _ _ _ h ↦ hinj_snd h)
        _ ≤ #(leftNeighbors G Lstar u ∪ twoStepLeft G Lstar u) + #A₃ := card_union_le _ _
        _ ≤ #(leftNeighbors G Lstar u) + #(twoStepLeft G Lstar u) + #A₃ :=
            Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ p + p ^ 2 + p ^ 2 := Nat.add_le_add (Nat.add_le_add hnL_star_le hA₂_card) hA₃_card
    have hI_card : #I = #(I.erase t₀) + 1 := (card_erase_add_one ht₀_mem).symm
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp
    have hp2 : p ≤ p ^ 2 := by simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ 2)
    omega
  · rw [not_nonempty_iff_eq_empty] at hI; simp [hI]

/-- Across an entire execution of `Main`, `Update` invokes `Augmenting` on any fixed vertex `u` at
most `5 * p ^ 2` times. -/
theorem lemma_augmenting_calls (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (u : V) :
    mainAugmentingCalls G p u ≤ 5 * p ^ 2 := by
  rw [mainAugmentingCalls_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hnone : (mainTrace G 0).countP (fun step ↦
        decide (u ∈ updateAugmentingTargets G 0 step.1 step.2)) = 0 := by
      rw [List.countP_eq_zero]; intro step hmem
      rcases mainTrace_step_invariants G 0 hmem with ⟨hcond, hv, hR⟩
      simp [(update_zero_spec hcond hv hR).2.2]
    omega
  · exact countP_augmenting_le_of_trace hp u (mainTrace G p) (mainTrace_nodup G p)
      (fun _ hmem ↦ mainTrace_step_invariants G p hmem) (mainTrace_L_step_eq G p)

end AugmentingCalls

/-! ### 5. Total `Augmenting` Runtime Bound -/

section AugmentingRuntime
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_map_finset_sum {α β : Type*} (s : Finset β) (l : List α) (f : α → β → ℕ) :
    (l.map fun x ↦ ∑ b ∈ s, f x b).sum = ∑ b ∈ s, (l.map fun x ↦ f x b).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons]; rw [ih, ← sum_add_distrib]

private lemma sum_map_ite_eq_countP_mul {α : Type*} (l : List α) (q : α → Prop)
    [DecidablePred q] (c : ℕ) :
    (l.map fun x ↦ if q x then c else 0).sum = (l.countP fun x ↦ decide (q x)) * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases hq : q a
    · simp [hq, ih]; ring
    · simp [hq, ih]

/-- Across an entire execution of `Main`, the cumulative work of all `Augmenting` calls is at most
`30 * p ^ 4 * Fintype.card V`. -/
theorem lemma_augmenting_runtime (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    mainTotalAugmentingWork G p ≤ 30 * p ^ 4 * Fintype.card V := by
  rw [mainTotalAugmentingWork_def]
  by_cases hedge : #G.edgeFinset ≤ p * Fintype.card V
  · set tr := mainTrace G p
    have hstep_le : ∀ step ∈ tr, updateAugmentingWork G p step.1 step.2 ≤
        ∑ u : V, if u ∈ updateAugmentingTargets G p step.1 step.2 then
          G.degree u * p + 4 * p ^ 2 else 0 := by
      intro step hmem
      rcases mainTrace_step_invariants G p hmem with ⟨hcond, hv, hR⟩
      rw [updateAugmentingWork_def]
      calc ∑ u ∈ updateAugmentingTargets G p step.1 step.2,
              augmentingWork G (updateLoop3 G step.1 step.2).L u
                ((updateLoop3 G step.1 step.2).matching u)
          ≤ ∑ u ∈ updateAugmentingTargets G p step.1 step.2, (G.degree u * p + 4 * p ^ 2) :=
            sum_le_sum fun u hu ↦ augmentingWork_le_of_mem_targets hcond hv hR hu
        _ = ∑ u : V, if u ∈ updateAugmentingTargets G p step.1 step.2 then
              G.degree u * p + 4 * p ^ 2 else 0 := by rw [← sum_filter]; congr 1; ext u; simp
    calc (tr.map fun step ↦ updateAugmentingWork G p step.1 step.2).sum
        ≤ (tr.map fun step ↦ ∑ u : V, if u ∈ updateAugmentingTargets G p step.1 step.2 then
            G.degree u * p + 4 * p ^ 2 else 0).sum := sum_map_le_of_forall_mem hstep_le
      _ = ∑ u : V, (tr.map fun step ↦ if u ∈ updateAugmentingTargets G p step.1 step.2 then
            G.degree u * p + 4 * p ^ 2 else 0).sum := sum_map_finset_sum Finset.univ tr _
      _ = ∑ u : V, mainAugmentingCalls G p u * (G.degree u * p + 4 * p ^ 2) :=
          sum_congr rfl fun u _ ↦ by rw [sum_map_ite_eq_countP_mul, mainAugmentingCalls_def]
      _ ≤ ∑ u : V, 5 * p ^ 2 * (G.degree u * p + 4 * p ^ 2) :=
          sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (lemma_augmenting_calls G p u)
      _ = 5 * p ^ 3 * (∑ u : V, G.degree u) + 20 * p ^ 4 * Fintype.card V := by
          have hlin : ∀ u : V, 5 * p ^ 2 * (G.degree u * p + 4 * p ^ 2) =
              5 * p ^ 3 * G.degree u + 20 * p ^ 4 := fun u ↦ by ring
          simp_rw [hlin, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring
      _ = 5 * p ^ 3 * (2 * #G.edgeFinset) + 20 * p ^ 4 * Fintype.card V := by
          rw [G.sum_degrees_eq_twice_card_edges]
      _ ≤ 5 * p ^ 3 * (2 * (p * Fintype.card V)) + 20 * p ^ 4 * Fintype.card V :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hedge)) _
      _ = 30 * p ^ 4 * Fintype.card V := by ring
  · simp [mainTrace_def, hedge]

end AugmentingRuntime

/-! ### 6. Correctness, Space Complexity, and Main Theorem -/

section MainTheorem

private lemma admissibility_gt_of_oraclePeelRun_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ} {st : OracleState V}
    (hcond : OracleConditionsHold G p st) (hfalse : (oraclePeelRun G p st).2 = false) :
    p < G.admissibility 2 := by
  suffices ∀ (n : ℕ) (s : OracleState V), #s.L = n →
      OracleConditionsHold G p s → (oraclePeelRun G p s).2 = false →
      p < G.admissibility 2 from this #st.L st rfl hcond hfalse
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hs hf; rw [oraclePeelRun_def] at hf; split_ifs at hf with hne
    cases hret : returnVertex s with
    | none =>
      have hempty : s.candidates = ∅ := returnVertex_eq_none_iff.mp hret
      by_contra hnot
      obtain ⟨u, huL, hpp⟩ := (lemma_r_admissibility G 2 p).mp (not_lt.mp hnot) s.L hne
      have huc : u ∈ s.candidates :=
        (oracleCond1_iff.mp (oracleConditionsHold_iff.mp hs).1 u).mpr ⟨huL, hpp⟩
      rw [hempty] at huc; exact notMem_empty u huc
    | some v =>
      have hv : v ∈ s.candidates := returnVertex_mem_candidates hret
      have hvL : v ∈ s.L := (oracleConditionsHold_iff.mp hs).1.candidates_subset_L hv
      simp only [hret, hvL, ↓reduceDIte] at hf
      have hlt : #(oracleUpdate G p s v).L < n := by
        rw [oracleUpdate_L, ← hcard]; exact card_erase_lt_of_mem hvL
      exact ih _ hlt (oracleUpdate G p s v) rfl (lemma_update_step hs hv) hf

private lemma foldr_max_le_of_forall {l : List ℕ} {init b : ℕ} (hinit : init ≤ b)
    (hl : ∀ x ∈ l, x ≤ b) : l.foldr max init ≤ b := by
  induction l with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨hl a List.mem_cons_self, ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)⟩

private lemma oracleEdgeMatchingSpace_le_of_degree_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {st : OracleState V}
    (hdeg : ∀ w : V, #(st.nL w) + #(st.nR w) = G.degree w ∧ (st.matching w).size ≤ G.degree w) :
    oracleEdgeMatchingSpace st ≤ 4 * #G.edgeFinset := by
  rw [oracleEdgeMatchingSpace_def]
  have h1 : (∑ w : V, (#(st.nL w) + #(st.nR w))) = 2 * #G.edgeFinset := by
    simp_rw [(hdeg _).1]; exact G.sum_degrees_eq_twice_card_edges
  have h2 : (∑ w : V, (st.matching w).size) ≤ 2 * #G.edgeFinset := by
    calc ∑ w : V, (st.matching w).size ≤ ∑ w : V, G.degree w := sum_le_sum fun w _ ↦ (hdeg w).2
      _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  omega

private lemma oracleFullSpace_le_card_add {V : Type*} [Fintype V] (st : OracleState V) :
    oracleFullSpace st ≤ Fintype.card V + oracleEdgeMatchingSpace st := by
  classical rw [oracleFullSpace_def]; exact Nat.add_le_add_right (card_le_univ st.candidates) _

private lemma size_matching_and_neighborhoods_updateLoop4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ} {st : OracleState V} {v : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates) (w : V) :
    #((updateLoop4 G p st v).nL w) + #((updateLoop4 G p st v).nR w) = G.degree w ∧
      ((updateLoop4 G p st v).matching w).size ≤ G.degree w := by
  have hnext := size_matching_and_neighborhoods_of_oracleConditionsHold
    (lemma_update_step hcond hv) w
  refine ⟨by simpa [updateLoop4_nL, updateLoop4_nR, oracleUpdate_nL, oracleUpdate_nR] using
    hnext.1, ?_⟩
  by_cases hwv : w = v
  · subst hwv
    have hnot : ¬ augmentingCalledInUpdate G p st w w := fun hcall ↦
      notMem_erase w st.L (augmentingCalledInUpdate_spec hcond hv
        (mem_updateAugmentingTargets_iff.mpr hcall)).1
    rw [updateLoop4_matching_of_neg hnot]
    exact (size_matching_and_neighborhoods_updateLoop3 hcond hv w).2
  · rw [← oracleUpdate_matching_of_ne p st hwv]; exact hnext.2

private lemma stepPeakAugmentingAuxSpace_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ} {st : OracleState V} {v : V}
    (hcond : OracleConditionsHold G p st) (hv : v ∈ st.candidates) :
    stepPeakAugmentingAuxSpace G p st v ≤ 3 * p ^ 2 := by
  rw [stepPeakAugmentingAuxSpace_def]; refine Finset.sup_le fun u hu ↦ ?_
  rcases augmentingCalledInUpdate_spec hcond hv hu with ⟨_, _, _, hsum3, hmax3, _⟩
  rw [updateLoop3_L]
  exact augmentingAuxSpace_le_three_mul_sq (isMaximalMatching_iff.mp hmax3).1 (by omega)

section PublicMainTheorems
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)

/-- Every vertex ordering returned by `mainAlgorithm G p` is a valid `(2, p)`-admissibility
ordering of `G`. -/
theorem isAdmissibilityOrdering_of_mainAlgorithm_eq_some
    {ord : Fin (Fintype.card V) ≃ V} (hmain : mainAlgorithm G p = some ord) :
    G.IsAdmissibilityOrdering 2 p ord := by
  rw [mainAlgorithm_def] at hmain; split_ifs at hmain with hedge htrue
  obtain rfl : equivOfNodupCard
      (((oraclePeelRun G p (initOracle G p)).1.map Prod.snd).reverse)
      (by simp [oraclePeelRun_length_of_true G htrue])
      (List.nodup_reverse.mpr (oraclePeelRun_nodup G p (initOracle G p))) = ord :=
    Option.some.inj hmain
  have htr_eq : mainTrace G p = (oraclePeelRun G p (initOracle G p)).1 :=
    by simp [mainTrace_def, hedge]
  have hlen : (mainTrace G p).length = Fintype.card V := by
    rw [htr_eq, oraclePeelRun_length_of_true G htrue, initOracle_L, card_univ]
  set e := equivOfNodupCard (((oraclePeelRun G p (initOracle G p)).1.map Prod.snd).reverse)
    (by simp [oraclePeelRun_length_of_true G htrue])
    (List.nodup_reverse.mpr (oraclePeelRun_nodup G p (initOracle G p)))
  have he_apply : ∀ j : Fin (Fintype.card V),
      e j = ((mainTrace G p)[Fintype.card V - 1 - j.1]'(by omega)).2 := fun j ↦ by
    rw [equivOfNodupCard_apply]
    simp only [← htr_eq, List.getElem_reverse, List.length_map, hlen, List.getElem_map]
  rw [isAdmissibilityOrdering_iff]; intro i
  let k : ℕ := Fintype.card V - 1 - i.1
  have hk_lt : k < (mainTrace G p).length := by omega
  have hsub : {v : V | e.symm v < i} ⊆ (((mainTrace G p)[k]'hk_lt).1.L : Set V) := by
    intro v hv
    obtain ⟨j, hj_lt, rfl⟩ : ∃ j < i, e j = v := ⟨e.symm v, hv, e.apply_symm_apply v⟩
    let m : ℕ := Fintype.card V - 1 - j.1
    have hm_lt : m < (mainTrace G p).length := by omega
    rcases mainTrace_step_invariants G p (List.getElem_mem hm_lt) with ⟨hcondm, hvm, _⟩
    have hmem_m : e j ∈ ((mainTrace G p)[m]'hm_lt).1.L := by
      rw [he_apply j]; exact (oracleConditionsHold_iff.mp hcondm).1.candidates_subset_L hvm
    exact trace_L_antitone (mainTrace_L_step_eq G p) (by omega : k ≤ m) hm_lt hmem_m
  rcases mainTrace_step_invariants G p (List.getElem_mem hk_lt) with ⟨hcondk, hvk, _⟩
  have hpp_k : G.pathPackingNumber 2 (((mainTrace G p)[k]'hk_lt).1.L : Set V)
      ((mainTrace G p)[k]'hk_lt).2 ≤ p :=
    (((oracleCond1_iff.mp (oracleConditionsHold_iff.mp hcondk).1 _).mp hvk)).2
  rw [he_apply i]
  exact (G.pathPackingNumber_mono_set 2 (Finset.finite_toSet _) hsub _).trans hpp_k

/-- `mainAlgorithm G p` returns `none` if and only if `p < G.admissibility 2`. -/
theorem mainAlgorithm_eq_none_iff : mainAlgorithm G p = none ↔ p < G.admissibility 2 := by
  refine ⟨fun hnone ↦ ?_, fun hlt ↦ ?_⟩
  · rw [mainAlgorithm_def] at hnone; split_ifs at hnone with hedge htrue
    · exact admissibility_gt_of_oraclePeelRun_false (lemma_update_init G p)
        (Bool.eq_false_iff.mpr htrue)
    · exact admissibility_gt_of_edgeFinset_gt G (by omega : 1 ≤ 2) (not_le.mp hedge)
  · cases h : mainAlgorithm G p with
    | none => rfl
    | some ord =>
      have hord := isAdmissibilityOrdering_of_mainAlgorithm_eq_some G p h
      have := admissibility_le_iff.mpr (isAdmissible_iff.mpr ⟨Fintype.card V, ord, hord⟩)
      omega

/-- `G.admissibility 2 ≤ p` holds if and only if `mainAlgorithm G p` returns `some ord` for a
`(2, p)`-admissibility ordering `ord`. -/
theorem admissibility_two_le_iff_mainAlgorithm :
    G.admissibility 2 ≤ p ↔
      ∃ ord, mainAlgorithm G p = some ord ∧ G.IsAdmissibilityOrdering 2 p ord := by
  refine ⟨fun hle ↦ ?_, fun ⟨ord, _, hord⟩ ↦
    admissibility_le_iff.mpr (isAdmissible_iff.mpr ⟨Fintype.card V, ord, hord⟩)⟩
  cases h : mainAlgorithm G p with
  | none => have := (mainAlgorithm_eq_none_iff G p).mp h; omega
  | some ord => exact ⟨ord, rfl, isAdmissibilityOrdering_of_mainAlgorithm_eq_some G p h⟩

/-- Peak edge-and-matching plus `Augmenting` auxiliary space of `Main` is bounded by
`4 * #G.edgeFinset + 3 * p ^ 2`. -/
theorem mainPeakEdgeAuxSpace_le : mainPeakEdgeAuxSpace G p ≤ 4 * #G.edgeFinset + 3 * p ^ 2 := by
  rw [mainPeakEdgeAuxSpace_def]; refine foldr_max_le_of_forall ?_ ?_
  · exact (oracleEdgeMatchingSpace_le_of_degree_bounds
      (size_matching_and_neighborhoods_of_oracleConditionsHold (lemma_update_init G p))).trans
      (Nat.le_add_right _ _)
  · intro x hx; rcases List.mem_map.mp hx with ⟨step, hmem, rfl⟩
    rcases mainTrace_step_invariants G p hmem with ⟨hcond, hv, _⟩
    have hst := oracleEdgeMatchingSpace_le_of_degree_bounds
      (size_matching_and_neighborhoods_of_oracleConditionsHold hcond)
    have hupd := oracleEdgeMatchingSpace_le_of_degree_bounds
      (size_matching_and_neighborhoods_of_oracleConditionsHold (lemma_update_step hcond hv))
    have h3 := oracleEdgeMatchingSpace_le_of_degree_bounds
      (size_matching_and_neighborhoods_updateLoop3 hcond hv)
    have h4 := oracleEdgeMatchingSpace_le_of_degree_bounds
      (size_matching_and_neighborhoods_updateLoop4 hcond hv)
    have haux := stepPeakAugmentingAuxSpace_le hcond hv
    rw [stepPeakEdgeAuxSpace_def]; omega

/-- Peak total space of `Main` (including `#candidates`) is bounded by
`Fintype.card V + 4 * #G.edgeFinset + 3 * p ^ 2`. -/
theorem mainPeakTotalSpace_le :
    mainPeakTotalSpace G p ≤ Fintype.card V + 4 * #G.edgeFinset + 3 * p ^ 2 := by
  have hle : mainPeakTotalSpace G p ≤ Fintype.card V + mainPeakEdgeAuxSpace G p := by
    rw [mainPeakTotalSpace_def, mainPeakEdgeAuxSpace_def]
    induction mainTrace G p with
    | nil => exact oracleFullSpace_le_card_add _
    | cons step tl ih =>
      simp only [List.map_cons, List.foldr_cons]
      have hstep : stepPeakTotalSpace G p step.1 step.2 ≤
          Fintype.card V + stepPeakEdgeAuxSpace G p step.1 step.2 := by
        rw [stepPeakTotalSpace_def, stepPeakEdgeAuxSpace_def]
        have := oracleFullSpace_le_card_add step.1
        have := oracleFullSpace_le_card_add (oracleUpdate G p step.1 step.2)
        have := oracleFullSpace_le_card_add (updateLoop3 G step.1 step.2)
        have := oracleFullSpace_le_card_add (updateLoop4 G p step.1 step.2)
        omega
      omega
  have hedge := mainPeakEdgeAuxSpace_le G p
  omega

/-- When `G` has no isolated vertices (`G.support = Set.univ`), `mainPeakTotalSpace G p` is
bounded by `6 * #G.edgeFinset + 3 * p ^ 2`. -/
theorem mainPeakTotalSpace_le_of_support_eq_univ (hsupp : G.support = Set.univ) :
    mainPeakTotalSpace G p ≤ 6 * #G.edgeFinset + 3 * p ^ 2 := by
  have hcard_le : Fintype.card V ≤ 2 * #G.edgeFinset := by
    calc Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, G.degree v := sum_le_sum fun v _ ↦ by
          rcases (mem_support G).mp (hsupp ▸ Set.mem_univ v) with ⟨w, hadj⟩
          exact card_pos.mpr ⟨w, by simpa using hadj⟩
      _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have htot := mainPeakTotalSpace_le G p
  omega

/-- Total `Update` work (including all `Augmenting` calls) across `Main` is bounded by
`37 * p ^ 4 * Fintype.card V`. -/
theorem mainTotalUpdateWork_le : mainTotalUpdateWork G p ≤ 37 * p ^ 4 * Fintype.card V := by
  rcases lemma_update_runtime G p with ⟨heq, hown⟩
  have haug := lemma_augmenting_runtime G p; rw [heq]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp at hown haug ⊢; omega
  · have hp_pow : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by omega : 3 ≤ 4)
    nlinarith

/-- Complete correctness, $O(p^4 |V|)$ runtime, and $O(|E| + p^2)$ space theorem for `Main` on
every finite simple graph `G` and parameter `p : ℕ`. -/
theorem theorem_main :
    (mainAlgorithm G p = none ↔ p < G.admissibility 2) ∧
    (G.admissibility 2 ≤ p ↔
      ∃ ord, mainAlgorithm G p = some ord ∧ G.IsAdmissibilityOrdering 2 p ord) ∧
    (∀ ord, mainAlgorithm G p = some ord → G.IsAdmissibilityOrdering 2 p ord) ∧
    mainTotalUpdateWork G p ≤ 37 * p ^ 4 * Fintype.card V ∧
    mainPeakEdgeAuxSpace G p ≤ 4 * #G.edgeFinset + 3 * p ^ 2 ∧
    mainPeakTotalSpace G p ≤ Fintype.card V + 4 * #G.edgeFinset + 3 * p ^ 2 ∧
    (G.support = Set.univ → mainPeakTotalSpace G p ≤ 6 * #G.edgeFinset + 3 * p ^ 2) :=
  ⟨mainAlgorithm_eq_none_iff G p, admissibility_two_le_iff_mainAlgorithm G p,
    fun _ ↦ isAdmissibilityOrdering_of_mainAlgorithm_eq_some G p,
    mainTotalUpdateWork_le G p, mainPeakEdgeAuxSpace_le G p, mainPeakTotalSpace_le G p,
    mainPeakTotalSpace_le_of_support_eq_univ G p⟩

end PublicMainTheorems
end MainTheorem

/-! ### 7. Concrete Graph Witnesses -/

section Witnesses

private lemma pathPackingNumber_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (X : Set V) (v : V) :
    G.pathPackingNumber r X v ≤ G.degree v := by
  classical
  refine G.pathPackingNumber_le_of_forall r X v (G.degree v) fun P hP ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun p : G.RootedWalk v ↦ p.walk.getVert 1)
    (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
  · have hadj := p.walk.adj_getVert_succ (isPathPacking_iff.mp hP |>.1 p hp).2.1
    rw [Walk.getVert_zero] at hadj; simpa using hadj
  · by_contra hpq
    rcases isPathPacking_iff.mp hP with ⟨hmem, hdisj⟩
    have hadj := p.walk.adj_getVert_succ (hmem p hp).2.1
    rw [Walk.getVert_zero] at hadj
    have hq_mem : p.walk.getVert 1 ∈ q.walk.support := by
      have h := q.walk.getVert_mem_support 1; dsimp at heq; rwa [← heq] at h
    exact hadj.ne' (hdisj hp hq hpq _ (p.walk.getVert_mem_support 1) hq_mem)

/-- Non-vacuity witness on `pathGraph 4` ($P_4$, $\mathrm{adm}_2 = 1$): `mainAlgorithm` returns an
ordering at `p = 1` and `none` at `p = 0`. -/
theorem mainAlgorithm_witness_pathGraph_four :
    (mainAlgorithm (pathGraph 4) 1).isSome ∧ mainAlgorithm (pathGraph 4) 0 = none := by
  have hadm := admissibility_witness_pathGraph_four.2.1
  refine ⟨?_, (mainAlgorithm_eq_none_iff (pathGraph 4) 0).mpr (by omega)⟩
  obtain ⟨ord, hsome, _⟩ :=
    (admissibility_two_le_iff_mainAlgorithm (pathGraph 4) 1).mp (by omega)
  simp [hsome]

/-- Non-vacuity witness on `completeGraph (Fin 4)` ($K_4$, $\mathrm{adm}_2 = 3$): `mainAlgorithm`
returns an ordering at `p = 3` and `none` at `p = 2`. -/
theorem mainAlgorithm_witness_completeGraph_four :
    (mainAlgorithm (completeGraph (Fin 4)) 3).isSome ∧
      mainAlgorithm (completeGraph (Fin 4)) 2 = none := by
  have hadm := admissibility_witness_completeGraph_four.2.1
  refine ⟨?_, (mainAlgorithm_eq_none_iff (completeGraph (Fin 4)) 2).mpr (by omega)⟩
  obtain ⟨ord, hsome, _⟩ :=
    (admissibility_two_le_iff_mainAlgorithm (completeGraph (Fin 4)) 3).mp (by omega)
  simp [hsome]

/-- Non-vacuity witness on `measuresFigureGraph`: `mainAlgorithm` returns an ordering at `p = 2`
and `none` at `p = 0`. -/
theorem mainAlgorithm_witness_measuresFigureGraph :
    (mainAlgorithm measuresFigureGraph 2).isSome ∧ mainAlgorithm measuresFigureGraph 0 = none := by
  have hgt0 : 0 < measuresFigureGraph.admissibility 2 := by
    rw [measuresFigureGraph_def]
    refine admissibility_gt_of_edgeFinset_gt _ (p := 0) (r := 2) (by omega) ?_
    rw [zero_mul, card_pos]; exact ⟨s(0, 3), mem_edgeFinset.mpr (by decide)⟩
  have hle2 : measuresFigureGraph.admissibility 2 ≤ 2 := by
    rw [measuresFigureGraph_def, admissibility_le_iff, isAdmissible_iff]
    refine ⟨6, Equiv.swap (0 : Fin 6) 5, isAdmissibilityOrdering_iff.mpr fun i ↦ ?_⟩
    fin_cases i <;> dsimp only
    · simp only [Fin.zero_eta]
      have hempty : {v : Fin 6 | (Equiv.swap (0 : Fin 6) 5).symm v < 0} = ∅ := by ext v; simp
      rw [hempty, pathPackingNumber_empty]; omega
    all_goals refine (pathPackingNumber_le_degree _ 2 _ _).trans (by decide)
  refine ⟨?_, (mainAlgorithm_eq_none_iff measuresFigureGraph 0).mpr hgt0⟩
  obtain ⟨ord, hsome, _⟩ :=
    (admissibility_two_le_iff_mainAlgorithm measuresFigureGraph 2).mp hle2
  simp [hsome]

end Witnesses

end Papers.arxiv_2505_03419
