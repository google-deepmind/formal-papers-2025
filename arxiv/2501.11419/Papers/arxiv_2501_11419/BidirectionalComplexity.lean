module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Padraig Corcoran, Rhyd Lewis, "An Analysis
   of the Correctness and Computational Complexity of Path Planning in Payment Channel
   Networks", arXiv:2501.11419, https://arxiv.org/abs/2501.11419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11419.Complexity
import CslibFrontier.Algorithms.WordRAM.Dijkstra.ListEncode
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of Partial Bidirectional Dijkstra (Section 6, Algorithm 2)

Formalizes the computational complexity of **Algorithm 2** (`alg:dijkstra_alg_bi`, Section 6 of
`arXiv:2501.11419`, `main.tex:309, 356`) over `ComplexityCore`'s `predSpec` (priority queue,
distance map `c`, adjacency lists `G^T`, and predecessor map `p`) and framed word-RAM
`FibonacciHeap` + `Dictionary.Memory`:

- Operational client `alg2Client` with early source-edge detection (`checkSourceEdge`), updating
  both `c(s) := c(v)` and `p(s) := v` on early termination (`main.tex:344`).
- Exact correctness (`alg2Client_correct`) and weighted operation-count bound
  (`sum_rate_alg2Client_le`, `rateBoundAlg2`).
- **Section 6 complexity**: `alg2_complexity_bigO` (`O(|E| + |V| log |V|)` via `CostHoare` and
  `Asymptotics.IsBigO`) and concrete linked Fibonacci-heap + predecessor-array memory bound
  `alg2_fibonacci_memory_complexity`.
- Joint non-vacuity witness `complexity_nonvacuity` inhabiting `LNListInstance`, `alg1Client`,
  and `alg2Client` on a non-degenerate 4-vertex network.
-/

public section

namespace Papers.arxiv_2501_11419

open TauCeti
open Cslib.DataStructure Cslib.DataStructure.PriorityQueue Cslib.DataStructure.Memory
open Cslib.WordRAM

/-! ## Operational Client for Algorithm 2 -/

section Alg2Client

variable {n K V : ℕ}

/-- Scan the first `k` outgoing arcs of `u` to test whether `(u, goal)` appears with sufficient
balance `depart + du ≤ balance u goal` (Algorithm 2 line 8, `main.tex:343`). -/
@[expose] def checkSourceLoop (balance : Fin n → Fin n → ℕ) (depart : ℕ) (goal u : Fin n)
    (du : ℕ) : ℕ → (predSpec n K V).Client Bool
  | 0 => pure false
  | k + 1 => do
    let (v, _) ← pEdge u k
    if v = goal ∧ depart + du ≤ balance u goal then pure true
    else checkSourceLoop balance depart goal u du k

/-- Test whether `u` has a feasible outgoing arc to `goal` in `G^T`. -/
@[expose] def checkSourceEdge (balance : Fin n → Fin n → ℕ) (depart : ℕ) (goal u : Fin n)
    (du : ℕ) : (predSpec n K V).Client Bool := do
  let d ← pDegree u
  checkSourceLoop balance depart goal u du d

/-- Main loop of **Algorithm 2** (`alg:dijkstra_alg_bi`, `main.tex:330-354`): checks for a feasible
arc `(u, goal)` before relaxing `u`'s neighbors; if found, sets `c(goal) := du` and
`p(goal) := u`, and terminates. -/
@[expose] def alg2Loop (fee : Fin n → Fin n → ℕ → ℕ) (balance : Fin n → Fin n → ℕ) (depart : ℕ)
    (goal : Fin n) : ℕ → (predSpec n K V).Client Unit
  | 0 => pure ()
  | k + 1 => do
    match ← pQueue .extractMin with
    | none => pure ()
    | some (u, du) =>
      if u = goal then pure ()
      else
        if ← checkSourceEdge balance depart goal u du then
          pSetDist goal du
          pSetPred goal u
        else
          lnScan fee balance depart u du
          alg2Loop fee balance depart goal k

/-- **Algorithm 2** (`alg:dijkstra_alg_bi`, `main.tex:330-354`) as a verified client of `predSpec`,
maintaining both distance map `c` and predecessor map `p`. -/
@[expose] def alg2Client (L : LNListInstance) : (predSpec L.n K V).Client Unit := do
  pSetDist L.start 0
  pQueue (.insert L.start 0)
  alg2Loop L.fee L.balance L.depart L.goal L.n

end Alg2Client

/-! ## Potential-function proof for Algorithm 2 -/

section Alg2Proofs

variable {n K V : ℕ} (rate : PredOpKind → ℕ) {pU pQ : ℕ}

private def edgeRate2 (pU pQ : ℕ) : ℕ :=
  2 * rate .graph + 2 * rate .distance + rate .pred + rate .decreaseKey + (rate .insert + pQ - pU)

private theorem checkSourceLoop_run (balance : Fin n → Fin n → ℕ) (depart : ℕ) (goal u : Fin n)
    (du : ℕ) (s : (predSpec n K V).State) :
    ∀ (k : ℕ) (hk : k ≤ (s.1.2.2 u).length),
      let (r, s', hist) :=
        (predSpec n K V).runClient s (checkSourceLoop balance depart goal u du k)
      s' = s ∧
        (predSpec n K V).ValidHistory s hist ∧
        opWeight rate hist ≤ k * rate .graph ∧
        (r = true ↔ ∃ j : ℕ, ∃ hj : j < k,
          ((s.1.2.2 u)[j]'(Nat.lt_of_lt_of_le hj hk)).1 = goal ∧
            depart + du ≤ balance u goal) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨rfl, trivial, by rw [opWeight_nil]; exact Nat.zero_le _, ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨j, hj, _⟩; omega
  | succ k ih =>
    intro hk
    have hlt : k < (s.1.2.2 u).length := hk
    have hstep_adj : AdjacencyList.step s.1.2.2 (.edge u k) =
        (s.1.2.2, (s.1.2.2 u)[k]'hlt) := AdjacencyList.step_edge _ _ hlt
    rw [checkSourceLoop, spec_runClient_edge_bind]
    simp only [hstep_adj]
    by_cases hcond : ((s.1.2.2 u)[k]'hlt).1 = goal ∧ depart + du ≤ balance u goal
    · simp only [eq_true hcond, ↓reduceIte]
      refine ⟨rfl, ⟨hlt, trivial⟩, ?_, ?_⟩
      · have hnil : ((predSpec n K V).runClient s (pure true)).2.2 = [] := rfl
        rw [hnil, opWeight_cons, opWeight_nil, predKind_graph, add_zero, add_one_mul]
        exact Nat.le_add_left _ _
      · exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, hcond⟩, fun _ => rfl⟩
    · simp only [eq_false hcond, ↓reduceIte]
      obtain ⟨hs', hval, hw, hiff⟩ := ih (Nat.le_of_lt hlt)
      refine ⟨hs', ⟨hlt, hval⟩, ?_, ?_⟩
      · rw [opWeight_cons, predKind_graph, add_one_mul]
        omega
      · constructor
        · intro h
          obtain ⟨j, hj, hres⟩ := hiff.mp h
          exact ⟨j, Nat.lt_succ_of_lt hj, hres⟩
        · rintro ⟨j, hj, hjg, hbal⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · exact hiff.mpr ⟨j, hj', hjg, hbal⟩
          · exact absurd ⟨hjg, hbal⟩ hcond

private theorem checkSourceEdge_run (balance : Fin n → Fin n → ℕ) (depart : ℕ) (goal u : Fin n)
    (du : ℕ) (s : (predSpec n K V).State) :
    (predSpec n K V).clientState s (checkSourceEdge balance depart goal u du) = s ∧
      (predSpec n K V).ValidHistory s
        ((predSpec n K V).clientHistory s (checkSourceEdge balance depart goal u du)) ∧
      opWeight rate ((predSpec n K V).clientHistory s
          (checkSourceEdge balance depart goal u du)) ≤
        rate .graph + (s.1.2.2 u).length * rate .graph ∧
      ((predSpec n K V).clientResult s (checkSourceEdge balance depart goal u du) = true ↔
        (∃ b, (goal, b) ∈ s.1.2.2 u) ∧ depart + du ≤ balance u goal) := by
  have hcl := checkSourceLoop_run rate balance depart goal u du s (s.1.2.2 u).length le_rfl
  rcases hrun : (predSpec n K V).runClient s
      (checkSourceLoop balance depart goal u du (s.1.2.2 u).length) with ⟨r, s', hist⟩
  rw [hrun] at hcl
  obtain ⟨hs'_eq, hval, hw, hiff⟩ := hcl
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientHistory,
    StateTransitionSpec.clientResult, checkSourceEdge, spec_runClient_degree_bind, hrun]
  refine ⟨hs'_eq, ⟨trivial, hval⟩, ?_, hiff.trans ?_⟩
  · rw [opWeight_cons, predKind_graph]; omega
  · constructor
    · rintro ⟨j, hj, hjg, hbal⟩
      exact ⟨⟨((s.1.2.2 u)[j]'hj).2, by rw [← hjg]; exact List.getElem_mem hj⟩, hbal⟩
    · rintro ⟨⟨b, hmem⟩, hbal⟩
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨j, hj, by rw [heq], hbal⟩

private theorem alg2Loop_runs (L : LNListInstance) {Wmax : ℕ}
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee)
    (hzero : ∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0)
    (hW : ∀ u v b x c, (v, b) ∈ L.adj u → L.toBarrierTDN.travelTime u v x = some c → c ≤ Wmax)
    (hK : L.n * Wmax ≤ K) (hV : L.n * Wmax < V) (k : ℕ) :
    ∀ (S : Finset (Fin L.n)) (dm pm : Dictionary.State L.n),
      GoodTDN L.toBarrierTDN Wmax S dm pm → L.goal ∉ S →
      (S = ∅ ∨ L.start ∈ S) →
      (∀ w ∈ S, ∀ dw, dm w = some dw → L.toBarrierTDN.toTDN.graph.Adj w L.goal →
        ¬ (L.depart + dw ≤ L.balance w L.goal)) →
      L.n - S.card ≤ k →
      ∃ s', L.toBarrierTDN.HasGoalDist (K := K) (V := V) s' ∧
        TDNRuns rate pU pQ ((syncQ S dm, dm, L.adj), pm)
          (alg2Loop (K := K) (V := V) L.fee L.balance L.depart L.goal k) s'
          (k * (rate .extractMin + 2 * rate .graph - pQ) + (pQ - 2 * rate .graph) +
            (∑ v ∈ Sᶜ, (L.adj v).length) * edgeRate2 rate pU pQ +
            rate .distance + rate .pred) := by
  have hconsExt : IsConsistentExtFee L.toBarrierTDN.toTDN.graph L.toBarrierTDN.toTDN.travelTime :=
    L.toBarrierTDN_isConsistent hcons
  have hscan_eq : lnScan (K := K) (V := V) L.fee L.balance L.depart =
      tdnScan (K := K) (V := V) L.toBarrierTDN.travelTime L.depart :=
    lnScan_eq_tdnScan L
  induction k with
  | zero =>
    intro S dm pm _ hgoal _ _ hk
    have hcard : S.card ≤ L.n := by simpa using Finset.card_le_univ S
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
    exact absurd (hSu ▸ Finset.mem_univ L.goal) hgoal
  | succ k ih =>
    intro S dm pm hgood hgoal hstart hno_early hk
    rw [alg2Loop]
    rcases hf : IndexedMinPQ.findMin (syncQ S dm) with _ | ⟨u, du⟩
    · have hq : ∀ v, syncQ S dm v = none := fun v =>
        IndexedMinPQ.notMem_dom_iff.mp
          (IndexedMinPQ.findMin_eq_none_iff.mp hf ▸ Finset.notMem_empty v)
      have hnone : ∀ v ∉ S, dm v = none := fun v hv => by
        simpa [syncQ_apply, hv] using hq v
      have hdist : L.toBarrierTDN.HasGoalDist (K := K) (V := V)
          ((IndexedMinPQ.empty L.n, dm, L.adj), pm) := by
        refine ⟨rfl, Or.inl ⟨hnone L.goal hgoal, fun q => ?_⟩⟩
        obtain ⟨x, hx, hxq⟩ := hgood.cut hconsExt q hgoal
        rw [tentativeDist_of_none (hnone x hx), WithTop.add_top] at hxq
        exact WithTop.top_le_iff.mp hxq
      refine ⟨((IndexedMinPQ.empty L.n, dm, L.adj), pm), hdist,
        TDNRuns.lift_bind rate (b := 0) (.inl (.inl .extractMin)) trivial ?_ ?_⟩
      · simp only [IndexedMinPQ.step, hf]
        exact funext hq ▸ TDNRuns.pure rate _
      · simp only [IndexedMinPQ.step, hf, add_one_mul]
        rw [predKind_extractMin]
        omega
    · obtain ⟨huS, hdu, hmin, hset, hbound, hgood'⟩ := hgood.visit hconsExt hW hK hV hf
      have hsync : Function.update (syncQ S dm) u none = syncQ (insert u S) dm := by
        funext v
        rcases eq_or_ne v u with rfl | hv <;> simp [syncQ_apply, *]
      have hcard : (IndexedMinPQ.dom (syncQ (insert u S) dm)).card + 1 =
          (IndexedMinPQ.dom (syncQ S dm)).card := by
        rw [← hsync, IndexedMinPQ.dom_erase_update]
        exact Finset.card_erase_add_one (IndexedMinPQ.findMin_mem_dom hf)
      have hstart' : insert u S = ∅ ∨ L.start ∈ insert u S := by
        rcases hstart with rfl | hs
        · have hus : u = L.start := by
            by_contra hne
            obtain ⟨u₀, _, _, _, _, hu₀S, _⟩ := hgood.parent_spec.choose_spec.2 u du hne hdu
            exact Finset.notMem_empty u₀ hu₀S
          exact Or.inr (hus ▸ Finset.mem_insert_self _ _)
        · exact Or.inr (Finset.mem_insert_of_mem hs)
      by_cases hug : u = L.goal
      · subst hug
        obtain ⟨q, hrec, hpath, _, hq⟩ := hgood.reconstruct hdu
        have hdist : L.toBarrierTDN.HasGoalDist (K := K) (V := V)
            ((syncQ (insert L.goal S) dm, dm, L.adj), pm) := by
          refine ⟨rfl, Or.inr ⟨du, hdu, q, hrec, hpath, hq, ?_⟩⟩
          rw [isMinTimeTDNPath_iff]
          intro q'
          change tdnArrivalTime L.toBarrierTDN.toTDN q (L.depart : WithTop ℕ) ≤
            tdnArrivalTime L.toBarrierTDN.toTDN q' (L.depart : WithTop ℕ)
          rw [hq, Nat.cast_add, ← tentativeDist_of_some hdu]
          exact hgood.min_unsettled_optimal hconsExt huS hmin q'
        refine ⟨((syncQ (insert L.goal S) dm, dm, L.adj), pm), hdist,
          TDNRuns.lift_bind rate (b := 0) (.inl (.inl .extractMin)) trivial ?_ ?_⟩
        · simp only [IndexedMinPQ.step, hf, ↓reduceIte]
          rw [hsync]
          exact TDNRuns.pure rate _
        · simp only [IndexedMinPQ.step, hf, add_one_mul]
          rw [hsync, predKind_extractMin]
          simp only [tdnPot_eq, ← hcard, Nat.mul_succ]
          omega
      · set st₁ : (predSpec L.n K V).State := ((syncQ (insert u S) dm, dm, L.adj), pm)
        obtain ⟨hcs_st, hcs_val, hcs_w, hcs_res⟩ :=
          checkSourceEdge_run rate L.balance L.depart L.goal u du st₁
        have hdu_lt_V : du < V := by
          have hcardS : S.card < L.n := by
            have hss : S ⊂ Finset.univ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
                huS (heq ▸ Finset.mem_univ u)⟩
            simpa using Finset.card_lt_card hss
          have h1 : du ≤ S.card * Wmax := hgood.bound u du hdu
          have h2 : S.card * Wmax ≤ L.n * Wmax := Nat.mul_le_mul_right Wmax hcardS.le
          omega
        rcases hres : (predSpec L.n K V).clientResult st₁
            (checkSourceEdge L.balance L.depart L.goal u du) with _ | _
        · have hno_u : L.toBarrierTDN.toTDN.graph.Adj u L.goal →
              ¬ (L.depart + du ≤ L.balance u L.goal) := by
            intro hadj hbal
            have htrue := hcs_res.mpr ⟨hadj, hbal⟩
            rw [hres] at htrue
            cases htrue
          set scanSt := tdnScanPredMap L.toBarrierTDN.travelTime L.depart u du (L.adj u) (dm, pm)
          have hno_early' : ∀ w ∈ insert u S, ∀ dw,
              scanSt.1 w = some dw →
              L.toBarrierTDN.toTDN.graph.Adj w L.goal → ¬ (L.depart + dw ≤ L.balance w L.goal) := by
            intro w hw dw hdw hadj
            have hdw_scan : tdnScanMap L.toBarrierTDN.travelTime L.depart u du (L.adj u) dm w =
                some dw := by
              rwa [← tdnScanPredMap_fst L.toBarrierTDN.travelTime L.depart u du (L.adj u) dm pm]
            have hdw_old : dm w = some dw := by
              rcases Finset.mem_insert.mp hw with hwu | hwS
              · rw [hwu] at hdw_scan ⊢
                have := tdnScanMap_of_le L.toBarrierTDN.travelTime L.depart u du (L.adj u) hdu
                  (fun c _ => Nat.le_add_right du c)
                rw [this] at hdw_scan
                exact hdu.trans hdw_scan
              · obtain ⟨dw₀, hdw₀⟩ := Option.ne_none_iff_exists'.mp (hgood.reached w hwS)
                have hle : tentativeDist dm w ≤ tentativeDist dm u :=
                  hgood.settled_le_unsettled w hwS u huS
                rw [tentativeDist_of_some hdw₀, tentativeDist_of_some hdu, Nat.cast_le] at hle
                have := tdnScanMap_of_le L.toBarrierTDN.travelTime L.depart u du (L.adj u) hdw₀
                  (fun c _ => hle.trans (Nat.le_add_right du c))
                rw [this] at hdw_scan
                exact hdw₀.trans hdw_scan
            rcases Finset.mem_insert.mp hw with hwu | hwS
            · subst hwu
              have : dw = du := Option.some.inj (hdw_old.symm.trans hdu)
              subst this
              exact hno_u hadj
            · exact hno_early w hwS dw hdw_old hadj
          obtain ⟨s', hs', hrest⟩ := ih (insert u S) scanSt.1 scanSt.2 hgood'
            (by simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hug, hgoal⟩)
            hstart' hno_early' (by rw [Finset.card_insert_of_notMem huS]; omega)
          have hscan_r := tdnScan_runs rate L.toBarrierTDN.travelTime L.depart (insert u S) dm pm
            L.adj u du hset hbound (pU := pU) (pQ := pQ)
          have hcont : TDNRuns rate pU pQ st₁
              (checkSourceEdge L.balance L.depart L.goal u du >>= fun b =>
                if b = true then do
                  pSetDist L.goal du
                  pSetPred L.goal u
                else do
                  lnScan L.fee L.balance L.depart u du
                  alg2Loop L.fee L.balance L.depart L.goal k)
              s'
              (2 * rate .graph + (L.adj u).length * edgeRate2 rate pU pQ +
                (k * (rate .extractMin + 2 * rate .graph - pQ) + (pQ - 2 * rate .graph) +
                  (∑ v ∈ (insert u S)ᶜ, (L.adj v).length) * edgeRate2 rate pU pQ +
                  rate .distance + rate .pred)) := by
            have hbody := hscan_r.bind rate hrest
            obtain ⟨hv_b, hs_b, hw_b⟩ := hbody
            have hhist_eq : (predSpec L.n K V).clientHistory st₁
                (checkSourceEdge L.balance L.depart L.goal u du >>= fun b =>
                  if b = true then do
                    pSetDist L.goal du
                    pSetPred L.goal u
                  else do
                    lnScan L.fee L.balance L.depart u du
                    alg2Loop L.fee L.balance L.depart L.goal k) =
                (predSpec L.n K V).clientHistory st₁
                  (checkSourceEdge L.balance L.depart L.goal u du) ++
                (predSpec L.n K V).clientHistory st₁
                  (do tdnScan L.toBarrierTDN.travelTime L.depart u du
                      alg2Loop L.fee L.balance L.depart L.goal k) := by
              simp only [StateTransitionSpec.clientHistory, spec_runClient_bind, hcs_st, hres,
                Bool.false_eq_true, ↓reduceIte, hscan_eq]
            refine ⟨?_, ?_, ?_⟩
            · rw [hhist_eq, StateTransitionSpec.validHistory_append,
                StateTransitionSpec.run_runClient, hcs_st]
              exact ⟨hcs_val, hv_b⟩
            · rw [StateTransitionSpec.clientState_bind, hcs_st, hres]
              simp only [Bool.false_eq_true, ↓reduceIte, hscan_eq]
              exact hs_b
            · rw [hhist_eq, opWeight_append]
              have hw1 : opWeight rate ((predSpec L.n K V).clientHistory st₁
                  (checkSourceEdge L.balance L.depart L.goal u du)) ≤
                  rate .graph + (L.adj u).length * rate .graph := hcs_w
              have hw2 : opWeight rate ((predSpec L.n K V).clientHistory st₁
                  (do tdnScan L.toBarrierTDN.travelTime L.depart u du
                      alg2Loop L.fee L.balance L.depart L.goal k)) +
                  tdnPot (K := K) (V := V) pU pQ s' ≤
                  rate .graph + (L.adj u).length * tdnEdgeRate rate pU pQ +
                    (k * (rate .extractMin + 2 * rate .graph - pQ) + (pQ - 2 * rate .graph) +
                      (∑ v ∈ (insert u S)ᶜ, (L.adj v).length) * edgeRate2 rate pU pQ +
                      rate .distance + rate .pred) + tdnPot pU pQ st₁ := hw_b
              have hedg : (L.adj u).length * rate .graph +
                  (L.adj u).length * tdnEdgeRate rate pU pQ =
                  (L.adj u).length * edgeRate2 rate pU pQ := by
                simp only [tdnEdgeRate_eq, edgeRate2]; ring
              omega
          refine ⟨s', hs', TDNRuns.lift_bind rate (.inl (.inl .extractMin)) trivial
            (by
              simp only [IndexedMinPQ.step, hf, ite_eq_right hug]
              rw [hsync]
              exact hcont) ?_⟩
          · have hsum : (∑ v ∈ Sᶜ, (L.adj v).length) * edgeRate2 rate pU pQ =
                (L.adj u).length * edgeRate2 rate pU pQ +
                  (∑ v ∈ (insert u S)ᶜ, (L.adj v).length) * edgeRate2 rate pU pQ := by
              rw [← add_mul, Finset.compl_insert,
                Finset.add_sum_erase Sᶜ (fun v => (L.adj v).length) (Finset.mem_compl.mpr huS)]
            simp only [IndexedMinPQ.step, hf]
            rw [hsync, hsum, add_one_mul, predKind_extractMin]
            simp only [tdnPot_eq, ← hcard, Nat.mul_succ]
            omega
        · have hearly : L.toBarrierTDN.toTDN.graph.Adj u L.goal ∧
              L.depart + du ≤ L.balance u L.goal := hcs_res.mp hres
          set pm' : Dictionary.State L.n := Function.update pm L.goal (some u.val)
          set st₂ : (predSpec L.n K V).State :=
            ((syncQ (insert u S) dm, Function.update dm L.goal (some du), L.adj), pm')
          have hgoal_ne_start : L.goal ≠ L.start := by
            intro hgs
            rcases hstart with rfl | hs
            · have hus : u = L.start := by
                by_contra hne
                obtain ⟨u₀, _, _, _, _, hu₀S, _⟩ := hgood.parent_spec.choose_spec.2 u du hne hdu
                exact Finset.notMem_empty u₀ hu₀S
              exact hug (hus.trans hgs.symm)
            · exact hgoal (hgs ▸ hs)
          have hopt_goal : ∀ q' : ArrowWalk L.toBarrierTDN.toTDN.graph.AdjHom L.start L.goal,
              ((L.depart + du : ℕ) : WithTop ℕ) ≤
                tdnArrivalTime L.toBarrierTDN.toTDN q' (L.depart : WithTop ℕ) := by
            suffices ∀ (g : Fin L.n)
                (q' : ArrowWalk L.toBarrierTDN.toTDN.graph.AdjHom L.start g),
                g = L.goal → ((L.depart + du : ℕ) : WithTop ℕ) ≤
                  tdnArrivalTime L.toBarrierTDN.toTDN q' (L.depart : WithTop ℕ) from
              fun q' => this L.goal q' rfl
            intro g q' hg
            cases q' with
            | nil =>
              have hle0 : tentativeDist dm u ≤ tentativeDist dm L.start :=
                hmin L.start (hg ▸ hgoal)
              rw [tentativeDist_of_some hdu, tentativeDist_of_some hgood.source_zero,
                Nat.cast_le] at hle0
              have hdu0 : du = 0 := Nat.eq_zero_of_le_zero hle0
              change ((L.depart + du : ℕ) : WithTop ℕ) ≤
                tdnArrivalTime L.toBarrierTDN.toTDN (ArrowWalk.nil L.start)
                  (L.depart : WithTop ℕ)
              rw [tdnArrivalTime_nil, hdu0, add_zero]
            | @cons w _ q₀' e' =>
              subst hg
              change ((L.depart + du : ℕ) : WithTop ℕ) ≤
                tdnArrivalTime L.toBarrierTDN.toTDN (ArrowWalk.cons q₀' e')
                  (L.depart : WithTop ℕ)
              rw [tdnArrivalTime_cons]
              by_cases hw : w ∈ S
              · obtain ⟨dw, hdw⟩ := Option.ne_none_iff_exists'.mp (hgood.reached w hw)
                have hnot_bal := hno_early w hw dw hdw e'.down
                have hlb := hgood.lower_bound w hw q₀'
                rw [tentativeDist_of_some hdw] at hlb
                cases hq0 : tdnArrivalTime L.toBarrierTDN.toTDN q₀' (L.depart : WithTop ℕ) with
                | top => rw [extArcStep_top]; exact le_top
                | coe y =>
                  rw [hq0] at hlb
                  have hle_y : L.depart + dw ≤ y := by
                    rw [← Nat.cast_add, ← WithTop.coe_natCast, WithTop.coe_le_coe] at hlb
                    exact hlb
                  have hnot_y : ¬ (y ≤ L.balance w L.goal) := fun hy => hnot_bal (hle_y.trans hy)
                  rw [extArcStep_coe]
                  have htrav : L.toBarrierTDN.toTDN.travelTime w L.goal y = ⊤ := by
                    simp [hnot_y]
                  rw [htrav, WithTop.add_top]
                  exact le_top
              · obtain ⟨x, hx, hxq⟩ := hgood.cut hconsExt q₀' hw
                have hle_x : ((L.depart + du : ℕ) : WithTop ℕ) ≤
                    (L.depart : WithTop ℕ) + tentativeDist dm x := by
                  rw [Nat.cast_add, ← tentativeDist_of_some hdu]
                  exact (withTop_add_le_add_iff_left L.depart _ _).mpr (hmin x hx)
                have hmono := le_tdnArrivalTime L.toBarrierTDN.toTDN ((ArrowWalk.nil w).cons e')
                  (tdnArrivalTime L.toBarrierTDN.toTDN q₀' (L.depart : WithTop ℕ))
                simp only [tdnArrivalTime_cons, tdnArrivalTime_nil] at hmono
                exact hle_x.trans (hxq.trans hmono)
          have hcard2 : S.card + 2 ≤ L.n := by
            have hsub : insert u (insert L.goal S) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [huS, hug]),
              Finset.card_insert_of_notMem hgoal, Finset.card_fin] at hle
            omega
          obtain ⟨qu, hqu_rec', hqu_path, hqu_verts, hqu_arr⟩ :=
            hgood.reconstruct_of_fuel_congr (pm' := pm') (fuel := L.n - 2) (by omega) hdu
              (fun w hw => predMap_update_ne pm (v := L.goal) (fun heq => hgoal (heq ▸ hw)) _)
              (predMap_update_ne pm (v := L.goal) hug _)
          rw [show (L.n - 2) + 1 = L.n - 1 by omega] at hqu_rec'
          have hgoal_rec : reconstructWalk L.toBarrierTDN.toTDN.graph (predMap pm') L.start
              L.n L.goal = some (qu.cons ⟨hearly.1⟩) := by
            have hn_eq : (L.n - 1) + 1 = L.n := by omega
            rw [← hn_eq, reconstructWalk_succ_of_ne L.toBarrierTDN.toTDN.graph (predMap pm')
              L.start (L.n - 1) hgoal_ne_start (predMap_update_some pm L.goal u) hearly.1,
              hqu_rec']
            rfl
          have hgoal_path : (ArrowWalk.cons qu ⟨hearly.1⟩).IsPath := by
            rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
              List.nodup_append]
            refine ⟨(ArrowWalk.isPath_def _).mp hqu_path, List.nodup_singleton L.goal, ?_⟩
            intro x hx g hg heq
            rw [List.mem_singleton] at hg
            subst hg; subst heq
            rcases hqu_verts L.goal hx with hgu | hgS
            · exact hug hgu.symm
            · exact hgoal hgS
          have hdist : L.toBarrierTDN.HasGoalDist (K := K) (V := V) st₂ := by
            have harr_s : tdnArrivalTime L.toBarrierTDN.toTDN (ArrowWalk.cons qu ⟨hearly.1⟩)
                (L.depart : WithTop ℕ) = ((L.depart + du : ℕ) : WithTop ℕ) := by
              rw [tdnArrivalTime_cons, hqu_arr]
              have hcoe : ((L.depart + du : ℕ) : WithTop ℕ) = WithTop.some (L.depart + du) := rfl
              have htrav : L.toBarrierTDN.toTDN.travelTime u L.goal (L.depart + du) =
                  (0 : WithTop ℕ) := by
                simp [hearly.2, hzero u (L.depart + du) hearly.1]
              rw [hcoe, extArcStep_coe, htrav, ← hcoe, add_zero]
            refine ⟨rfl, Or.inr ⟨du, by simp [st₂], ArrowWalk.cons qu ⟨hearly.1⟩,
              hgoal_rec, hgoal_path, harr_s, ?_⟩⟩
            rw [isMinTimeTDNPath_iff]
            intro q'
            change tdnArrivalTime L.toBarrierTDN.toTDN (ArrowWalk.cons qu ⟨hearly.1⟩)
                (L.depart : WithTop ℕ) ≤
              tdnArrivalTime L.toBarrierTDN.toTDN q' (L.depart : WithTop ℕ)
            rw [harr_s]
            exact hopt_goal q'
          have hset_valid : (predSpec L.n K V).valid st₁
              (.inl (.inr (.inl (.insert L.goal du)))) := by
            refine ⟨?_, hdu_lt_V⟩
            rcases hdm_g : dm L.goal with _ | dg
            · exact Or.inl (dict_card_dom_lt hdm_g)
            · exact Or.inr (by simp [st₁, hdm_g])
          have hpred_valid : (predSpec L.n K V).valid
              ((predSpec L.n K V).stepFn st₁ (.inl (.inr (.inl (.insert L.goal du))))).1
              (.inr (.insert L.goal u.val)) := by
            refine ⟨?_, u.isLt⟩
            rcases hpm_g : pm L.goal with _ | pg
            · exact Or.inl (dict_card_dom_lt hpm_g)
            · exact Or.inr (by simp [st₁, hpm_g])
          have hcont : TDNRuns rate pU pQ st₁
              (checkSourceEdge L.balance L.depart L.goal u du >>= fun b =>
                if b = true then do
                  pSetDist L.goal du
                  pSetPred L.goal u
                else do
                  lnScan L.fee L.balance L.depart u du
                  alg2Loop L.fee L.balance L.depart L.goal k)
              st₂
              (rate .graph + (L.adj u).length * rate .graph + rate .distance + rate .pred) := by
            have hhist_eq : (predSpec L.n K V).clientHistory st₁
                (checkSourceEdge L.balance L.depart L.goal u du >>= fun b =>
                  if b = true then do
                    pSetDist L.goal du
                    pSetPred L.goal u
                  else do
                    lnScan L.fee L.balance L.depart u du
                    alg2Loop L.fee L.balance L.depart L.goal k) =
                (predSpec L.n K V).clientHistory st₁
                  (checkSourceEdge L.balance L.depart L.goal u du) ++
                [.inl (.inr (.inl (.insert L.goal du))), .inr (.insert L.goal u.val)] := by
              simp only [StateTransitionSpec.clientHistory, spec_runClient_bind, hcs_st, hres,
                ↓reduceIte, spec_runClient_setDist, spec_runClient_setPred, List.cons_append,
                List.nil_append]
            refine ⟨?_, ?_, ?_⟩
            · rw [hhist_eq, StateTransitionSpec.validHistory_append,
                StateTransitionSpec.run_runClient, hcs_st]
              exact ⟨hcs_val, ⟨hset_valid, hpred_valid, trivial⟩⟩
            · simp only [StateTransitionSpec.clientState, spec_runClient_bind, hcs_st, hres,
                ↓reduceIte, spec_runClient_setDist, spec_runClient_setPred]
              rfl
            · rw [hhist_eq, opWeight_append, opWeight_cons, opWeight_cons, opWeight_nil]
              have hw1 : opWeight rate ((predSpec L.n K V).clientHistory st₁
                  (checkSourceEdge L.balance L.depart L.goal u du)) ≤
                  rate .graph + (L.adj u).length * rate .graph := hcs_w
              have hpot_le : tdnPot (K := K) (V := V) pU pQ st₂ ≤ tdnPot pU pQ st₁ := by
                simp only [st₂, st₁, tdnPot_eq]
                exact Nat.add_le_add_right
                  (Nat.mul_le_mul_left pU (unreachedCount_update_le dm L.goal du)) _
              rw [predKind_distance, predKind_pred]
              omega
          refine ⟨st₂, hdist, TDNRuns.lift_bind rate (.inl (.inl .extractMin)) trivial
            (by
              simp only [IndexedMinPQ.step, hf, ite_eq_right hug]
              rw [hsync]
              exact hcont) ?_⟩
          · have hsum : (L.adj u).length * rate .graph ≤
                (∑ v ∈ Sᶜ, (L.adj v).length) * edgeRate2 rate pU pQ := by
              have hle1 : (L.adj u).length ≤ ∑ v ∈ Sᶜ, (L.adj v).length :=
                Finset.single_le_sum (f := fun v => (L.adj v).length) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_compl.mpr huS)
              have hle2 : rate .graph ≤ edgeRate2 rate pU pQ := by
                simp only [edgeRate2]; omega
              exact Nat.mul_le_mul hle1 hle2
            simp only [IndexedMinPQ.step, hf]
            rw [hsync, add_one_mul, predKind_extractMin]
            simp only [tdnPot_eq, ← hcard, Nat.mul_succ]
            omega

private theorem alg2Client_runs (L : LNListInstance) {Wmax : ℕ}
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee)
    (hzero : ∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0)
    (hW : ∀ u v b x c, (v, b) ∈ L.adj u → L.toBarrierTDN.travelTime u v x = some c → c ≤ Wmax)
    (hK : L.n * Wmax ≤ K) (hV : L.n * Wmax < V) :
    ∃ s', L.toBarrierTDN.HasGoalDist (K := K) (V := V) s' ∧
      TDNRuns rate pU pQ (L.toBarrierTDN.predInit (K := K) (V := V))
        (alg2Client (K := K) (V := V) L) s'
        (rate .distance + (rate .insert + pQ - pU) +
          (L.n * (rate .extractMin + 2 * rate .graph - pQ) + (pQ - 2 * rate .graph) +
            L.m * edgeRate2 rate pU pQ + rate .distance + rate .pred)) := by
  have hn : 0 < L.n := L.start.pos
  set dm₀ := Function.update (Dictionary.empty L.n) L.start (some 0) with hdm₀
  obtain ⟨s', hs', hv, hst, hw⟩ :=
    alg2Loop_runs rate L hcons hzero hW hK hV L.n ∅ dm₀ (Dictionary.empty L.n)
      (GoodTDN.init L.toBarrierTDN Wmax) (Finset.notMem_empty _) (Or.inl rfl)
      (fun _ hw => absurd hw (Finset.notMem_empty _)) (by simp)
  refine ⟨s', hs', ?_⟩
  have hq₀ : Function.update (IndexedMinPQ.empty L.n) L.start (some 0) = syncQ ∅ dm₀ := by
    funext v
    rcases eq_or_ne v L.start with rfl | hv' <;>
      simp [syncQ_apply, dm₀, IndexedMinPQ.empty, Dictionary.empty, *]
  have hrun : (predSpec L.n K V).runClient (L.toBarrierTDN.predInit (K := K) (V := V))
        (alg2Client L) =
      ((predSpec L.n K V).clientResult ((syncQ ∅ dm₀, dm₀, L.adj), Dictionary.empty L.n)
          (alg2Loop L.fee L.balance L.depart L.goal L.n),
        (predSpec L.n K V).clientState ((syncQ ∅ dm₀, dm₀, L.adj), Dictionary.empty L.n)
          (alg2Loop L.fee L.balance L.depart L.goal L.n),
        [.inl (.inr (.inl (.insert L.start 0))), .inl (.inl (.insert L.start 0))] ++
          (predSpec L.n K V).clientHistory ((syncQ ∅ dm₀, dm₀, L.adj), Dictionary.empty L.n)
            (alg2Loop L.fee L.balance L.depart L.goal L.n)) := by
    rw [TDNListInstance.predInit_eq_tuple]
    simp only [alg2Client, spec_runClient_setDist_bind]
    rw [spec_runClient_insert_bind, ← hdm₀, hq₀]
    rfl
  have hunr : unreachedCount dm₀ + 1 = unreachedCount (Dictionary.empty L.n) :=
    unreachedCount_update_of_none rfl 0
  have hsum : ∑ v ∈ (∅ : Finset (Fin L.n))ᶜ, (L.adj v).length = L.m := by
    simp [L.m_eq_sum]
  refine TDNRuns.of_runClient rate (hrun.trans (by rw [hst])) ?_ ?_
  · rw [TDNListInstance.predInit_eq_tuple]
    simp only [List.cons_append, List.nil_append, StateTransitionSpec.validHistory_cons]
    refine ⟨⟨Or.inl ?_, by omega⟩, ⟨rfl, Nat.zero_le K⟩, ?_⟩
    · simp [Dictionary.dom, Dictionary.empty, hn]
    · simpa only [StateTransitionSpec.stepFn, IndexedMinPQ.step, hq₀] using hv
  · have hpot₀ : tdnPot pU pQ (L.toBarrierTDN.predInit (K := K) (V := V)) =
        pU * (unreachedCount dm₀ + 1) := by
      rw [TDNListInstance.predInit_eq_tuple]
      simp only [tdnPot_eq, IndexedMinPQ.dom_empty, Finset.card_empty, mul_zero, add_zero, ← hunr]
    have hpot₁ : tdnPot (K := K) (V := V) pU pQ
        ((syncQ ∅ dm₀, dm₀, L.adj), Dictionary.empty L.n) = pU * unreachedCount dm₀ + pQ := by
      simp [tdnPot_eq, ← hq₀, IndexedMinPQ.dom_insert, IndexedMinPQ.dom_empty]
    simp only [opWeight_append rate, opWeight_cons rate, opWeight_nil rate, hpot₀, Nat.mul_succ]
    rw [predKind_distance, predKind_insert]
    rw [hsum, hpot₁] at hw
    omega

end Alg2Proofs

/-! ## Headline Bidirectional Complexity Theorems and Non-Vacuity Witness -/

section BidirectionalComplexityPublic

/-- Weighted operation-count bound for **Algorithm 2** (`alg:dijkstra_alg_bi`) over `predSpec`. -/
@[expose] def rateBoundAlg2 (rate : PredOpKind → ℕ) (n m : ℕ) : ℕ :=
  min (n * rate .insert + n * rate .extractMin + m * rate .decreaseKey +
      (2 * m + 2) * rate .distance + (2 * n + 2 * m) * rate .graph + (m + 1) * rate .pred)
    ((m + 1) * rate .insert + (m + 2) * rate .extractMin + m * rate .decreaseKey +
      (2 * m + 2) * rate .distance + (4 * m + 2) * rate .graph + (m + 1) * rate .pred)

/-- Priority-queue budget for **Algorithm 2** (`alg:dijkstra_alg_bi`) over `predSpec`. -/
@[expose] def budgetAlg2 (cI cE cD n m : ℕ) : ℕ :=
  min (n * cI + n * cE + m * cD + (2 * n + 5 * m + 3))
    ((m + 1) * cI + (m + 2) * cE + m * cD + (7 * m + 5))

/-- Correctness of the operational `alg2Client` on any consistent zero-fee-at-source LN,
certifying both the distance table `c` and predecessor-reconstructed simple path from `p`. -/
theorem alg2Client_correct {K V : ℕ} (L : LNListInstance)
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee)
    (hzero : ∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0)
    (hK : L.n * L.maxFeasibleFee ≤ K) (hV : L.n * L.maxFeasibleFee < V) :
    (predSpec L.n K V).ValidHistory L.toBarrierTDN.predInit
        ((predSpec L.n K V).clientHistory L.toBarrierTDN.predInit (alg2Client L)) ∧
      L.toBarrierTDN.HasGoalDist
        ((predSpec L.n K V).clientState L.toBarrierTDN.predInit (alg2Client L)) := by
  have hW : ∀ u v b x c, (v, b) ∈ L.adj u → L.toBarrierTDN.travelTime u v x = some c →
      c ≤ L.maxFeasibleFee :=
    fun _ _ _ _ _ hmem ht => L.toBarrierTDN_travelTime_le hmem ht
  obtain ⟨s', hs', hv, hst, _⟩ :=
    alg2Client_runs (fun _ => 0) (pU := 0) (pQ := 0) L hcons hzero hW hK hV
  exact ⟨hv, hst ▸ hs'⟩

/-- Weighted operation-count bound for **Algorithm 2** (`alg:dijkstra_alg_bi`). -/
theorem sum_rate_alg2Client_le {K V : ℕ} (L : LNListInstance)
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee)
    (hzero : ∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0)
    (hK : L.n * L.maxFeasibleFee ≤ K) (hV : L.n * L.maxFeasibleFee < V) (rate : PredOpKind → ℕ) :
    (((predSpec L.n K V).clientHistory L.toBarrierTDN.predInit (alg2Client L)).map
        fun o => rate (predKind o)).sum ≤ rateBoundAlg2 rate L.n L.m := by
  have hW : ∀ u v b x c, (v, b) ∈ L.adj u → L.toBarrierTDN.travelTime u v x = some c →
      c ≤ L.maxFeasibleFee :=
    fun _ _ _ _ _ hmem ht => L.toBarrierTDN_travelTime_le hmem ht
  change opWeight rate _ ≤ _
  refine le_min ?_ ?_
  · obtain ⟨s', _, _, _, hw⟩ :=
      alg2Client_runs rate (pU := rate .insert) (pQ := 0) L hcons hzero hW hK hV
    have hpot : tdnPot (rate .insert) 0 (L.toBarrierTDN.predInit (K := K) (V := V)) =
        rate .insert * L.n := by
      rw [TDNListInstance.predInit_eq_tuple]
      simp [tdnPot_eq, unreachedCount_empty, IndexedMinPQ.dom_empty]
    simp only [hpot, edgeRate2, Nat.add_zero, Nat.sub_self, Nat.sub_zero, Nat.zero_sub] at hw
    nlinarith [Nat.zero_le (tdnPot (K := K) (V := V) (rate .insert) 0 s')]
  · obtain ⟨s', _, _, _, hw⟩ :=
      alg2Client_runs rate (pU := 0) (pQ := rate .extractMin + 2 * rate .graph) L hcons hzero
        hW hK hV
    have hpot : tdnPot 0 (rate .extractMin + 2 * rate .graph)
        (L.toBarrierTDN.predInit (K := K) (V := V)) = 0 := by
      rw [TDNListInstance.predInit_eq_tuple]
      simp [tdnPot_eq, IndexedMinPQ.dom_empty]
    simp only [hpot, edgeRate2, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, mul_zero,
      Nat.add_zero, Nat.zero_add] at hw
    nlinarith [Nat.zero_le (tdnPot (K := K) (V := V) 0 (rate .extractMin + 2 * rate .graph) s')]

/-- Total cost bound for **Algorithm 2** under any operation charge function. -/
theorem totalCost_alg2Client_le {K V : ℕ} (L : LNListInstance)
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee)
    (hzero : ∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0)
    (hK : L.n * L.maxFeasibleFee ≤ K) (hV : L.n * L.maxFeasibleFee < V)
    (cost : (predSpec L.n K V).State → (predSpec L.n K V).Op → ℕ) (rate : PredOpKind → ℕ)
    (hcost : ∀ s o, predKind o ≠ .inspect → cost s o ≤ rate (predKind o)) :
    (predSpec L.n K V).totalCost cost L.toBarrierTDN.predInit
        ((predSpec L.n K V).clientHistory L.toBarrierTDN.predInit (alg2Client L)) ≤
      rateBoundAlg2 rate L.n L.m := by
  refine ((predSpec L.n K V).totalCost_le_sum_map cost (fun o => rate (predKind o)) fun s o ho =>
    hcost s o fun hk => ?_).trans (sum_rate_alg2Client_le L hcons hzero hK hV rate)
  have h := sum_rate_alg2Client_le L hcons hzero hK hV fun k' => if k' = .inspect then 1 else 0
  have hzero_count : ((predSpec L.n K V).clientHistory L.toBarrierTDN.predInit
      (alg2Client L)).countP (predKind · = .inspect) = 0 := by
    have h1 : ((predSpec L.n K V).clientHistory L.toBarrierTDN.predInit (alg2Client L)).countP
        (predKind · = .inspect) ≤ 0 := by
      simpa [List.sum_map_ite, List.map_const', List.sum_replicate, ← List.countP_eq_length_filter,
        rateBoundAlg2] using h
    omega
  exact (List.countP_eq_zero.mp hzero_count) o ho (by simpa using hk)

/-- **Section 6 bidirectional complexity** (`main.tex:309, 356`):
**Algorithm 2** on zero-fee-at-source LNs (including distance array `c` and predecessor array `p`)
maintains worst-case time complexity `O(|E| + |V| log |V|)` with a Fibonacci heap while strictly
reducing explored vertices on hub-and-spoke networks (see `alg2_steps_le_alg1_steps` and
`hubSpoke_alg2_fewer_steps`). -/
theorem alg2_complexity_bigO (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p => (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) => ((m : ℝ) + (n : ℝ) * (Nat.log 2 n : ℝ))) ∧
      ∀ (L : LNListInstance) (K V : ℕ),
        IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee →
        (∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0) →
        L.n * L.maxFeasibleFee ≤ K → L.n * L.maxFeasibleFee < V →
        ∀ pqCharge : IndexedMinPQ.State L.n → IndexedMinPQ.Op L.n → ℕ,
          (∀ q v k, pqCharge q (.insert v k) ≤ C) →
          (∀ q, pqCharge q .extractMin ≤ C * (Nat.log 2 L.n + 1)) →
          (∀ q v k, pqCharge q (.decreaseKey v k) ≤ C) →
          (predSpec L.n K V).CostHoare (predCharge pqCharge) (· = L.toBarrierTDN.predInit)
            (alg2Client L) (fun _ => L.toBarrierTDN.HasGoalDist) (fun _ => f (L.n, L.m)) := by
  let c (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
  refine ⟨fun (n, m) => budgetAlg2 C (c n) C n m, ?_, ?_,
    fun L K V hcons hzero hK hV pqCharge hI hE hD => ?_⟩
  · rintro ⟨n, m⟩ ⟨n', m'⟩ ⟨hn, hm⟩
    have hc : c n ≤ c n' :=
      Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.log_mono_right hn) 1)
    unfold budgetAlg2
    exact min_le_min (by gcongr) (by gcongr)
  · refine Asymptotics.IsBigO.of_bound ((5 * C + 12 : ℕ) : ℝ) (Filter.eventually_comap.mpr ?_)
    filter_upwards [Filter.eventually_ge_atTop 2] with _ hb ⟨n, m⟩ rfl
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hb)
    have hC : C ≤ C * Nat.log 2 n := Nat.le_mul_of_pos_right C hL
    have hbud : budgetAlg2 C (c n) C n m ≤ (5 * C + 12) * (m + n * Nat.log 2 n) := by
      refine (min_le_left _ _).trans ?_
      simp only [c]
      generalize Nat.log 2 n = L at hL hC ⊢
      nlinarith [Nat.mul_le_mul_left n hC, Nat.le_mul_of_pos_right n hL]
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hbud
  · rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
    refine ⟨fun _ hs₀ => hs₀ ▸ alg2Client_correct L hcons hzero hK hV, ?_⟩
    rintro _ rfl
    let rate : PredOpKind → ℕ
      | .insert => C
      | .extractMin => c L.n
      | .decreaseKey => C
      | .inspect => 0
      | .distance => 1
      | .graph => 1
      | .pred => 1
    refine (totalCost_alg2Client_le L hcons hzero hK hV _ rate fun s o ho => ?_).trans
      (le_of_eq ?_)
    · rcases o with ((_ | _ | _ | _ | _) | (_ | _)) | (_ | _)
      exacts [absurd rfl ho, absurd rfl ho, hI s.1.1 _ _, hD s.1.1 _ _, hE s.1.1,
        le_rfl, le_rfl, le_rfl, le_rfl]
    · simp only [rateBoundAlg2, budgetAlg2, rate]
      congr 1 <;> ring

/-- Concrete verified **Fibonacci-heap** word-RAM memory complexity of **Algorithm 2** (§6),
including both distance array `c` and predecessor array `p`: total memory cost is at most
`410 * (|E| + min |V| (|E| + 1) * (⌊log₂ |V|⌋ + 1))`. -/
theorem alg2_fibonacci_memory_complexity (L : LNListInstance) {w : ℕ}
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee)
    (hzero : ∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0)
    (hfit : Fits w (8 * (L.n + L.m + 2) * (L.maxFeasibleFee + 2))) :
    let G := L.toBarrierTDN.toListInstance
    let s₀ := Memory.State.init G.encode
    let f := s₀.frontier
    let K := L.n * L.maxFeasibleFee
    let base := f + L.n
    let predBase := base + (9 * L.n + 5)
    let s₁ : Memory.State := ⟨s₀.mem, predBase + L.n⟩
    let prog := link (predMethods L.n K (K + 1) w base ⟨f, L.n⟩ ⟨predBase, L.n⟩
      (Cslib.Algorithms.Lean.Dijkstra.Memory.inputGraph L.n L.m))
      (alg2Client (K := K) (V := K + 1) L)
    let s_final := (Memory.spec w).clientState s₁ prog
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
      (Memory.spec w).totalCost Memory.charge s₁ ((Memory.spec w).clientHistory s₁ prog) ≤
        410 * (L.m + min L.n (L.m + 1) * (Nat.log 2 L.n + 1)) ∧
      L.toBarrierTDN.HasGoalDist (K := K) (V := K + 1)
        ((IndexedMinPQ.empty L.n, Dictionary.Memory.abs ⟨f, L.n⟩ s_final, L.adj),
          Dictionary.Memory.abs ⟨predBase, L.n⟩ s_final) := by
  intro G s₀ f K base predBase s₁ prog s_final
  obtain ⟨hvalid, hpost⟩ := alg2Client_correct (K := K) (V := K + 1) L hcons hzero le_rfl (by omega)
  obtain ⟨hvE, hcost_le, hgoal⟩ := predFramed_memory_run L.toBarrierTDN hfit (alg2Client L)
    hvalid hpost
  have hcost' := totalCost_alg2Client_le (K := K) (V := K + 1) L hcons hzero le_rfl (by omega)
    (predOpCharge L.n K (K + 1)) (fibOpRate L.n) opCharge_le_fibOpRate
  have hbud : rateBoundAlg2 (fibOpRate L.n) L.n L.m ≤
      410 * (L.m + min L.n (L.m + 1) * (Nat.log 2 L.n + 1)) := by
    have hL : 1 ≤ Nat.log 2 L.n + 1 := by omega
    have hn0 : 0 < L.n := L.start.pos
    obtain ⟨hI, hE, hD, hDist, hG, hP⟩ := fibOpRate_vals L.n
    by_cases h : L.n ≤ L.m + 1
    · rw [Nat.min_eq_left h]
      refine (min_le_left _ _).trans ?_
      rw [hI, hE, hD, hDist, hG, hP]
      nlinarith only [hn0, hL]
    · rw [Nat.min_eq_right (by omega)]
      refine (min_le_right _ _).trans ?_
      rw [hI, hE, hD, hDist, hG, hP]
      nlinarith only [h, hL]
  exact ⟨hvE, (hcost_le.trans hcost').trans hbud, hgoal⟩

/-- Non-degenerate 4-vertex `LNListInstance` witness jointly inhabiting `alg1Client_correct`,
`alg2Client_correct`, `alg1_fibonacci_memory_complexity`, and `alg2_fibonacci_memory_complexity`. -/
theorem complexity_nonvacuity :
    ∃ (L : LNListInstance),
      L.n = 4 ∧ L.m = 4 ∧ L.start ≠ L.goal ∧ 0 < L.depart ∧
      IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee ∧
      (∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0) ∧
      L.toBarrierTDN.HasGoalDist
        ((predSpec L.n (L.n * L.maxFeasibleFee) (L.n * L.maxFeasibleFee + 1)).clientState
          L.toBarrierTDN.predInit (alg1Client L)) ∧
      L.toBarrierTDN.HasGoalDist
        ((predSpec L.n (L.n * L.maxFeasibleFee) (L.n * L.maxFeasibleFee + 1)).clientState
          L.toBarrierTDN.predInit (alg2Client L)) := by
  let L : LNListInstance :=
    { n := 4
      adj := fun u =>
        if u = 0 then [(1, 100), (2, 100)]
        else if u = 1 then [(3, 100)]
        else if u = 2 then [(3, 100)]
        else []
      fee := fun u v x =>
        if v = 3 then 0
        else if u = 0 ∧ v = 1 then 2 + x / 10
        else 5 + x / 5
      balance := fun _ _ => 100
      start := 0
      goal := 3
      depart := 10 }
  have hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee := by
    rw [isConsistentFee_iff]
    intro u v _ a a' haa'
    dsimp only [L]
    split_ifs <;> omega
  have hzero : ∀ u x, L.toBarrierTDN.toTDN.graph.Adj u L.goal → L.fee u L.goal x = 0 := by
    intro u x _; simp [L]
  have hm : L.m = 4 := by decide
  have h1 : L.toBarrierTDN.HasGoalDist
      ((predSpec L.n (L.n * L.maxFeasibleFee) (L.n * L.maxFeasibleFee + 1)).clientState
        L.toBarrierTDN.predInit (alg1Client L)) := by
    rw [alg1Client_eq_alg1PrimeClient]
    exact (alg1PrimeClient_correct L.toBarrierTDN (L.toBarrierTDN_isConsistent hcons)
      (fun _ _ _ _ _ hmem ht => L.toBarrierTDN_travelTime_le hmem ht)
      le_rfl (Nat.lt_succ_self _)).2
  have h2 : L.toBarrierTDN.HasGoalDist
      ((predSpec L.n (L.n * L.maxFeasibleFee) (L.n * L.maxFeasibleFee + 1)).clientState
        L.toBarrierTDN.predInit (alg2Client L)) :=
    (alg2Client_correct (K := L.n * L.maxFeasibleFee) (V := L.n * L.maxFeasibleFee + 1)
      L hcons hzero le_rfl (Nat.lt_succ_self _)).2
  exact ⟨L, rfl, hm, by decide, by decide, hcons, hzero, h1, h2⟩

end BidirectionalComplexityPublic

attribute [nolint defsWithUnderscore] checkSourceLoop checkSourceEdge alg2Loop alg2Client
  rateBoundAlg2 budgetAlg2

end Papers.arxiv_2501_11419
