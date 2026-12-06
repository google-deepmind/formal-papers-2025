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

public import Papers.arxiv_2501_11419.ComplexityCore
import CslibFrontier.Algorithms.WordRAM.Dijkstra.ListEncode
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of Algorithms 1' and 1 (Lemma 6 and Theorem 8)

Formalizes the unidirectional computational complexity results of Sections 4–5 of `arXiv:2501.11419`
over `ComplexityCore`'s `predSpec` (priority queue, distance map `c`, adjacency lists `G^T`, and
predecessor map `p`), `CostHoare`, `Asymptotics.IsBigO`, and framed word-RAM `FibonacciHeap` +
`Dictionary.Memory`:

- Operational `predSpec` clients of **Algorithm 1'** (`alg1PrimeClient`) and **Algorithm 1**
  (`alg1Client`), maintaining both `c` and `p`, with exact client identity
  `alg1Client_eq_alg1PrimeClient`.
- **Lemma 6** (`thm:unidirectional_complexity`, `main.tex:249-256`): `alg1Prime_complexity_bigO`
  and concrete linked Fibonacci-heap + predecessor-array memory bound
  `alg1Prime_fibonacci_memory_complexity`.
- **Theorem 8** (`main.tex:265-270`): `alg1_complexity_bigO` and
  `alg1_fibonacci_memory_complexity`.
-/

public section

namespace Papers.arxiv_2501_11419

open TauCeti
open Cslib.DataStructure Cslib.DataStructure.PriorityQueue Cslib.DataStructure.Memory
open Cslib.WordRAM
open Cslib.Algorithms.Dijkstra (ListInstance)
open Cslib.Algorithms.Lean.Dijkstra (spec)
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci (framed opCharge)

/-! ## Operational `predSpec` Clients: Algorithms 1' and 1 -/

section UnidirectionalClients

variable {n K V : ℕ}

/-- Main priority-queue loop of **Algorithm 1'** with early termination when `u = goal`. -/
@[expose] def tdnLoop (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ) (goal : Fin n) :
    ℕ → (predSpec n K V).Client Unit
  | 0 => pure ()
  | k + 1 => do
    match ← pQueue .extractMin with
    | none => pure ()
    | some (u, du) =>
      if u = goal then pure ()
      else
        tdnScan travelTime depart u du
        tdnLoop travelTime depart goal k

/-- **Algorithm 1'** (Definition 2, `main.tex:238-240`) as a verified client of `predSpec`,
maintaining both tentative distances `c` and predecessors `p`. -/
@[expose] def alg1PrimeClient (T : TDNListInstance) : (predSpec T.n K V).Client Unit := do
  pSetDist T.start 0
  pQueue (.insert T.start 0)
  tdnLoop T.travelTime T.depart T.goal T.n

/-- Relax the `i`-th outgoing arc from `u` at tentative cost `du` in **Algorithm 1**
(`alg:dijkstra_alg`, `main.tex:168-189`), performing the `O(1)` balance check
`depart + du ≤ balance u v` explicitly and updating both `c(v)` and `p(v)`. -/
@[expose] def lnRelaxEdge (fee : Fin n → Fin n → ℕ → ℕ) (balance : Fin n → Fin n → ℕ) (depart : ℕ)
    (u : Fin n) (du i : ℕ) : (predSpec n K V).Client Unit := do
  let (v, _) ← pEdge u i
  if depart + du ≤ balance u v then
    let c := fee u v (depart + du)
    match ← pGetDist v with
    | none =>
      pSetDist v (du + c)
      pSetPred v u
      pQueue (.insert v (du + c))
    | some dv =>
      if du + c < dv then
        pSetDist v (du + c)
        pSetPred v u
        pQueue (.decreaseKey v (du + c))
  else
    pure ()

/-- Relax all outgoing arcs of `u` in **Algorithm 1**. -/
@[expose] def lnScan (fee : Fin n → Fin n → ℕ → ℕ) (balance : Fin n → Fin n → ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) : (predSpec n K V).Client Unit := do
  let d ← pDegree u
  (List.range d).forM (lnRelaxEdge fee balance depart u du)

/-- Main priority-queue loop of **Algorithm 1**. -/
@[expose] def lnLoop (fee : Fin n → Fin n → ℕ → ℕ) (balance : Fin n → Fin n → ℕ) (depart : ℕ)
    (goal : Fin n) : ℕ → (predSpec n K V).Client Unit
  | 0 => pure ()
  | k + 1 => do
    match ← pQueue .extractMin with
    | none => pure ()
    | some (u, du) =>
      if u = goal then pure ()
      else
        lnScan fee balance depart u du
        lnLoop fee balance depart goal k

/-- **Algorithm 1** (`alg:dijkstra_alg`, `main.tex:168-189`) as a verified client of `predSpec`,
maintaining both tentative distances `c` and predecessors `p`. -/
@[expose] def alg1Client (L : LNListInstance) : (predSpec L.n K V).Client Unit := do
  pSetDist L.start 0
  pQueue (.insert L.start 0)
  lnLoop L.fee L.balance L.depart L.goal L.n

/-- Exact operational identity between `lnScan` and `tdnScan` on `L.toBarrierTDN`. -/
theorem lnScan_eq_tdnScan (L : LNListInstance) :
    lnScan (K := K) (V := V) L.fee L.balance L.depart =
      tdnScan (K := K) (V := V) L.toBarrierTDN.travelTime L.depart := by
  have hrelax : lnRelaxEdge (K := K) (V := V) L.fee L.balance L.depart =
      tdnRelaxEdge (K := K) (V := V) L.toBarrierTDN.travelTime L.depart := by
    funext u du i
    unfold lnRelaxEdge
    rw [tdnRelaxEdge_eq]
    congr 1; funext ⟨v, _⟩
    by_cases h : L.depart + du ≤ L.balance u v <;> simp [h]; rfl
  funext u du
  unfold lnScan
  rw [tdnScan_eq, hrelax]

/-- Exact operational client identity between **Algorithm 1** on `L` and **Algorithm 1'** on
`L.toBarrierTDN` (`main.tex:265-270`). -/
theorem alg1Client_eq_alg1PrimeClient (L : LNListInstance) :
    alg1Client (K := K) (V := V) L = alg1PrimeClient (K := K) (V := V) L.toBarrierTDN := by
  have hloop : ∀ k, lnLoop (K := K) (V := V) L.fee L.balance L.depart L.goal k =
      tdnLoop (K := K) (V := V) L.toBarrierTDN.travelTime L.depart L.goal k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [lnLoop, tdnLoop]
      congr 1; funext res
      cases res with
      | none => rfl
      | some ud =>
        dsimp only
        split_ifs with h
        · rfl
        · rw [lnScan_eq_tdnScan, ih]
  unfold alg1Client alg1PrimeClient
  simp only [hloop]

end UnidirectionalClients

/-! ## Potential-Function Analysis of `tdnLoop` and `alg1PrimeClient` -/

section UnidirectionalRuns

variable {n K V : ℕ} (rate : PredOpKind → ℕ) {pU pQ : ℕ}

private theorem tdnLoop_runs (T : TDNListInstance) {Wmax : ℕ}
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) (k : ℕ) :
    ∀ (S : Finset (Fin T.n)) (dm pm : Dictionary.State T.n),
      GoodTDN T Wmax S dm pm → T.goal ∉ S → T.n - S.card ≤ k →
      ∃ s', T.HasGoalDist (K := K) (V := V) s' ∧
        TDNRuns rate pU pQ ((syncQ S dm, dm, T.adj), pm)
          (tdnLoop (K := K) (V := V) T.travelTime T.depart T.goal k) s'
          (k * (rate .extractMin + rate .graph - pQ) + (pQ - rate .graph) +
            (∑ v ∈ Sᶜ, (T.adj v).length) * tdnEdgeRate rate pU pQ) := by
  induction k with
  | zero =>
    intro S dm pm _ hgoal hk
    have hcard : S.card ≤ T.n := by simpa using Finset.card_le_univ S
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
    exact absurd (hSu ▸ Finset.mem_univ T.goal) hgoal
  | succ k ih =>
    intro S dm pm hgood hgoal hk
    rw [tdnLoop]
    rcases hf : IndexedMinPQ.findMin (syncQ S dm) with _ | ⟨u, du⟩
    · have hq : ∀ v, syncQ S dm v = none := fun v =>
        IndexedMinPQ.notMem_dom_iff.mp
          (IndexedMinPQ.findMin_eq_none_iff.mp hf ▸ Finset.notMem_empty v)
      have hnone : ∀ v ∉ S, dm v = none := fun v hv => by simpa [syncQ_apply, hv] using hq v
      have hdist : T.HasGoalDist (K := K) (V := V)
          ((IndexedMinPQ.empty T.n, dm, T.adj), pm) := by
        refine ⟨rfl, Or.inl ⟨hnone T.goal hgoal, fun q => ?_⟩⟩
        obtain ⟨x, hx, hxq⟩ := hgood.cut hcons q hgoal
        rw [tentativeDist_of_none (hnone x hx), WithTop.add_top] at hxq
        exact WithTop.top_le_iff.mp hxq
      refine ⟨((IndexedMinPQ.empty T.n, dm, T.adj), pm), hdist,
        TDNRuns.lift_bind rate (b := 0) (.inl (.inl .extractMin)) trivial ?_ ?_⟩
      · simp only [IndexedMinPQ.step, hf]
        exact funext hq ▸ TDNRuns.pure rate _
      · simp only [IndexedMinPQ.step, hf, add_one_mul]
        rw [predKind_extractMin]
        omega
    · obtain ⟨huS, hdu, hmin, hset, hbound, hgood'⟩ := hgood.visit hcons hW hK hV hf
      have hsync : Function.update (syncQ S dm) u none = syncQ (insert u S) dm := by
        funext v
        rcases eq_or_ne v u with rfl | hv <;> simp [syncQ_apply, *]
      have hcard : (IndexedMinPQ.dom (syncQ (insert u S) dm)).card + 1 =
          (IndexedMinPQ.dom (syncQ S dm)).card := by
        rw [← hsync, IndexedMinPQ.dom_erase_update]
        exact Finset.card_erase_add_one (IndexedMinPQ.findMin_mem_dom hf)
      by_cases hug : u = T.goal
      · subst hug
        obtain ⟨q, hrec, hpath, _, hq⟩ := hgood.reconstruct hdu
        have hdist : T.HasGoalDist (K := K) (V := V)
            ((syncQ (insert T.goal S) dm, dm, T.adj), pm) := by
          refine ⟨rfl, Or.inr ⟨du, hdu, q, hrec, hpath, hq, ?_⟩⟩
          rw [isMinTimeTDNPath_iff]
          intro q'
          change tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) ≤
            tdnArrivalTime T.toTDN q' (T.depart : WithTop ℕ)
          rw [hq, Nat.cast_add, ← tentativeDist_of_some hdu]
          exact hgood.min_unsettled_optimal hcons huS hmin q'
        refine ⟨((syncQ (insert T.goal S) dm, dm, T.adj), pm), hdist,
          TDNRuns.lift_bind rate (b := 0) (.inl (.inl .extractMin)) trivial ?_ ?_⟩
        · simp only [IndexedMinPQ.step, hf, ↓reduceIte]
          rw [hsync]
          exact TDNRuns.pure rate _
        · simp only [IndexedMinPQ.step, hf, add_one_mul]
          rw [hsync, predKind_extractMin]
          simp only [tdnPot_eq, ← hcard, Nat.mul_succ]
          omega
      · set st' := tdnScanPredMap T.travelTime T.depart u du (T.adj u) (dm, pm)
        obtain ⟨s', hs', hrest⟩ := ih (insert u S) st'.1 st'.2 hgood'
          (by simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hug, hgoal⟩)
          (by rw [Finset.card_insert_of_notMem huS]; omega)
        refine ⟨s', hs', ?_⟩
        refine TDNRuns.lift_bind rate (.inl (.inl .extractMin)) trivial
          (b := rate .graph + (T.adj u).length * tdnEdgeRate rate pU pQ +
            (k * (rate .extractMin + rate .graph - pQ) + (pQ - rate .graph) +
              (∑ v ∈ (insert u S)ᶜ, (T.adj v).length) * tdnEdgeRate rate pU pQ)) ?_ ?_
        · simp only [IndexedMinPQ.step, hf, ite_eq_right hug]
          rw [hsync]
          exact (tdnScan_runs rate T.travelTime T.depart (insert u S) dm pm T.adj u du hset
            hbound).bind rate hrest
        · have hsum : (∑ v ∈ Sᶜ, (T.adj v).length) * tdnEdgeRate rate pU pQ =
              (T.adj u).length * tdnEdgeRate rate pU pQ +
                (∑ v ∈ (insert u S)ᶜ, (T.adj v).length) * tdnEdgeRate rate pU pQ := by
            rw [← add_mul, Finset.compl_insert,
              Finset.add_sum_erase Sᶜ (fun v => (T.adj v).length) (Finset.mem_compl.mpr huS)]
          simp only [IndexedMinPQ.step, hf]
          rw [hsync, hsum, add_one_mul, predKind_extractMin]
          simp only [tdnPot_eq, ← hcard, Nat.mul_succ]
          omega

private theorem alg1PrimeClient_runs (T : TDNListInstance) {Wmax : ℕ}
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) :
    ∃ s', T.HasGoalDist (K := K) (V := V) s' ∧
      TDNRuns rate pU pQ (T.predInit (K := K) (V := V)) (alg1PrimeClient (K := K) (V := V) T) s'
        (rate .distance + (rate .insert + pQ - pU) +
          (T.n * (rate .extractMin + rate .graph - pQ) + (pQ - rate .graph) +
            T.m * tdnEdgeRate rate pU pQ)) := by
  have hn : 0 < T.n := T.start.pos
  set dm₀ := Function.update (Dictionary.empty T.n) T.start (some 0) with hdm₀
  obtain ⟨s', hs', hv, hst, hw⟩ :=
    tdnLoop_runs rate T hcons hW hK hV T.n ∅ dm₀ (Dictionary.empty T.n) (GoodTDN.init T Wmax)
      (Finset.notMem_empty _) (by simp)
  refine ⟨s', hs', ?_⟩
  have hq₀ : Function.update (IndexedMinPQ.empty T.n) T.start (some 0) = syncQ ∅ dm₀ := by
    funext v
    rcases eq_or_ne v T.start with rfl | hv' <;>
      simp [syncQ_apply, dm₀, IndexedMinPQ.empty, Dictionary.empty, *]
  have hrun : (predSpec T.n K V).runClient (T.predInit (K := K) (V := V))
        (alg1PrimeClient T) =
      ((predSpec T.n K V).clientResult ((syncQ ∅ dm₀, dm₀, T.adj), Dictionary.empty T.n)
          (tdnLoop T.travelTime T.depart T.goal T.n),
        (predSpec T.n K V).clientState ((syncQ ∅ dm₀, dm₀, T.adj), Dictionary.empty T.n)
          (tdnLoop T.travelTime T.depart T.goal T.n),
        [.inl (.inr (.inl (.insert T.start 0))), .inl (.inl (.insert T.start 0))] ++
          (predSpec T.n K V).clientHistory ((syncQ ∅ dm₀, dm₀, T.adj), Dictionary.empty T.n)
            (tdnLoop T.travelTime T.depart T.goal T.n)) := by
    rw [TDNListInstance.predInit_eq_tuple]
    simp only [alg1PrimeClient, spec_runClient_setDist_bind]
    rw [spec_runClient_insert_bind, ← hdm₀, hq₀]
    rfl
  have hunr : unreachedCount dm₀ + 1 = unreachedCount (Dictionary.empty T.n) :=
    unreachedCount_update_of_none rfl 0
  have hsum : ∑ v ∈ (∅ : Finset (Fin T.n))ᶜ, (T.adj v).length = T.m := by
    simp [TDNListInstance.m_eq_sum]
  refine TDNRuns.of_runClient rate (hrun.trans (by rw [hst])) ?_ ?_
  · rw [TDNListInstance.predInit_eq_tuple]
    simp only [List.cons_append, List.nil_append, StateTransitionSpec.validHistory_cons]
    refine ⟨⟨Or.inl ?_, by omega⟩, ⟨rfl, Nat.zero_le K⟩, ?_⟩
    · simp [Dictionary.dom, Dictionary.empty, hn]
    · simpa only [StateTransitionSpec.stepFn, IndexedMinPQ.step, hq₀] using hv
  · have hpot₀ : tdnPot pU pQ (T.predInit (K := K) (V := V)) =
        pU * (unreachedCount dm₀ + 1) := by
      rw [TDNListInstance.predInit_eq_tuple]
      simp only [tdnPot_eq, IndexedMinPQ.dom_empty, Finset.card_empty, mul_zero, add_zero, ← hunr]
    have hpot₁ : tdnPot (K := K) (V := V) pU pQ
        ((syncQ ∅ dm₀, dm₀, T.adj), Dictionary.empty T.n) = pU * unreachedCount dm₀ + pQ := by
      simp [tdnPot_eq, ← hq₀, IndexedMinPQ.dom_insert, IndexedMinPQ.dom_empty]
    simp only [opWeight_append rate, opWeight_cons rate, opWeight_nil rate, hpot₀, Nat.mul_succ]
    rw [predKind_distance, predKind_insert]
    rw [hsum, hpot₁] at hw
    omega

end UnidirectionalRuns

/-! ## Headline Unidirectional Complexity Theorems: Lemma 6 and Theorem 8 -/

section UnidirectionalComplexity

/-- Correctness of the operational `alg1PrimeClient` on any consistent `TDNListInstance`,
certifying both the distance table `c` and predecessor-reconstructed simple path from `p`. -/
theorem alg1PrimeClient_correct {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) :
    (predSpec T.n K V).ValidHistory T.predInit
        ((predSpec T.n K V).clientHistory T.predInit (alg1PrimeClient T)) ∧
      T.HasGoalDist ((predSpec T.n K V).clientState T.predInit (alg1PrimeClient T)) := by
  obtain ⟨s', hs', hv, hst, _⟩ :=
    alg1PrimeClient_runs (fun _ => 0) (pU := 0) (pQ := 0) T hcons hW hK hV
  exact ⟨hv, hst ▸ hs'⟩

/-- Weighted operation-count bound for **Algorithm 1'**: matches `predRateBound`. -/
theorem sum_rate_alg1PrimeClient_le {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) (rate : PredOpKind → ℕ) :
    (((predSpec T.n K V).clientHistory T.predInit (alg1PrimeClient T)).map
        fun o => rate (predKind o)).sum ≤ predRateBound rate T.n T.m := by
  change opWeight rate _ ≤ _
  refine le_min ?_ ?_
  · obtain ⟨s', _, _, _, hw⟩ :=
      alg1PrimeClient_runs rate (pU := rate .insert) (pQ := 0) T hcons hW hK hV
    have hpot : tdnPot (rate .insert) 0 (T.predInit (K := K) (V := V)) =
        rate .insert * T.n := by
      rw [TDNListInstance.predInit_eq_tuple]
      simp [tdnPot_eq, unreachedCount_empty, IndexedMinPQ.dom_empty]
    simp only [hpot, tdnEdgeRate_eq, Nat.add_zero, Nat.sub_self, Nat.sub_zero, Nat.zero_sub] at hw
    nlinarith [Nat.zero_le (tdnPot (K := K) (V := V) (rate .insert) 0 s')]
  · obtain ⟨s', _, _, _, hw⟩ :=
      alg1PrimeClient_runs rate (pU := 0) (pQ := rate .extractMin + rate .graph) T hcons hW hK hV
    have hpot : tdnPot 0 (rate .extractMin + rate .graph)
        (T.predInit (K := K) (V := V)) = 0 := by
      rw [TDNListInstance.predInit_eq_tuple]
      simp [tdnPot_eq, IndexedMinPQ.dom_empty]
    simp only [hpot, tdnEdgeRate_eq, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, mul_zero,
      Nat.add_zero, Nat.zero_add] at hw
    nlinarith [Nat.zero_le (tdnPot (K := K) (V := V) 0 (rate .extractMin + rate .graph) s')]

/-- Per-kind operation-count bound for **Algorithm 1'**: at most `min n (m + 1)` inserts,
`min n (m + 2)` extract-mins, `m` decrease-keys, `0` inspects, `2 m + 1` distance queries,
`min (n + m) (2 m + 1)` graph queries, and `m` predecessor updates. -/
theorem countP_kind_alg1PrimeClient_le {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) (k : PredOpKind) :
    ((predSpec T.n K V).clientHistory T.predInit (alg1PrimeClient T)).countP (predKind · = k) ≤
      predMaxCount T.n T.m k := by
  have h := sum_rate_alg1PrimeClient_le T hcons hW hK hV fun k' => if k' = k then 1 else 0
  simp only [List.sum_map_ite, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    List.map_const', mul_zero, add_zero, ← List.countP_eq_length_filter] at h
  cases k <;> simpa [predRateBound_eq] using h

/-- Total cost bound for **Algorithm 1'** under any operation charge function. -/
theorem totalCost_alg1PrimeClient_le {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V)
    (cost : (predSpec T.n K V).State → (predSpec T.n K V).Op → ℕ) (rate : PredOpKind → ℕ)
    (hcost : ∀ s o, predKind o ≠ .inspect → cost s o ≤ rate (predKind o)) :
    (predSpec T.n K V).totalCost cost T.predInit
        ((predSpec T.n K V).clientHistory T.predInit (alg1PrimeClient T)) ≤
      predRateBound rate T.n T.m := by
  refine ((predSpec T.n K V).totalCost_le_sum_map cost (fun o => rate (predKind o)) fun s o ho =>
    hcost s o fun hk => ?_).trans (sum_rate_alg1PrimeClient_le T hcons hW hK hV rate)
  have h := countP_kind_alg1PrimeClient_le T hcons hW hK hV .inspect
  simp only [predMaxCount_inspect, Nat.le_zero, List.countP_eq_zero, decide_eq_true_eq] at h
  exact h o ho hk

/-- `CostHoare` specification for **Algorithm 1'** against any priority-queue charge model. -/
theorem costHoare_alg1PrimeClient {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V)
    (pqCharge : IndexedMinPQ.State T.n → IndexedMinPQ.Op T.n → ℕ) {cI cE cD : ℕ}
    (hI : ∀ q v k, pqCharge q (.insert v k) ≤ cI)
    (hE : ∀ q, pqCharge q .extractMin ≤ cE)
    (hD : ∀ q v k, pqCharge q (.decreaseKey v k) ≤ cD) :
    (predSpec T.n K V).CostHoare (predCharge pqCharge) (· = T.predInit) (alg1PrimeClient T)
      (fun _ => T.HasGoalDist) (fun _ => predBudget cI cE cD T.n T.m) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  refine ⟨fun _ hs₀ => hs₀ ▸ alg1PrimeClient_correct T hcons hW hK hV, ?_⟩
  rintro _ rfl
  let rate : PredOpKind → ℕ
    | .insert => cI
    | .extractMin => cE
    | .decreaseKey => cD
    | .inspect => 0
    | .distance => 1
    | .graph => 1
    | .pred => 1
  refine (totalCost_alg1PrimeClient_le T hcons hW hK hV _ rate fun s o ho => ?_).trans
    (le_of_eq ?_)
  · rcases o with ((_ | _ | _ | _ | _) | (_ | _)) | (_ | _)
    exacts [absurd rfl ho, absurd rfl ho, hI s.1.1 _ _, hD s.1.1 _ _, hE s.1.1,
      le_rfl, le_rfl, le_rfl, le_rfl]
  · simp only [predRateBound_eq, predBudget_eq, rate]
    congr 1 <;> ring

private theorem isBigO_budget_linearithmic (C : ℕ) :
    let c (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
    (fun ((n, m) : ℕ × ℕ) => (predBudget C (c n) C n m : ℝ))
      =O[Filter.comap Prod.fst Filter.atTop]
      (fun ((n, m) : ℕ × ℕ) => ((m : ℝ) + (n : ℝ) * (Nat.log 2 n : ℝ))) := by
  intro c
  refine Asymptotics.IsBigO.of_bound ((5 * C + 7 : ℕ) : ℝ) (Filter.eventually_comap.mpr ?_)
  filter_upwards [Filter.eventually_ge_atTop 2] with _ hb ⟨n, m⟩ rfl
  have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hb)
  have hC : C ≤ C * Nat.log 2 n := Nat.le_mul_of_pos_right C hL
  have hbud : predBudget C (c n) C n m ≤ (5 * C + 7) * (m + n * Nat.log 2 n) := by
    refine (min_le_left _ _).trans ?_
    simp only [c]
    generalize Nat.log 2 n = L at hL hC ⊢
    nlinarith [Nat.mul_le_mul_left n hC, Nat.le_mul_of_pos_right n hL]
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hbud

/-- **Lemma 6** (`thm:unidirectional_complexity`, `main.tex:249-256`):
With Fibonacci-heap-style priority-queue charges (`O(1)` amortized insert and decrease-key,
`O(log |V|)` amortized extract-min), **Algorithm 1'** for computing a lowest-fee path in any
consistent TDN / barrier-fee LN (including both distance `c` and predecessor `p`) has time
complexity `O(|E| + |V| log |V|)`. -/
theorem alg1Prime_complexity_bigO (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p => (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) => ((m : ℝ) + (n : ℝ) * (Nat.log 2 n : ℝ))) ∧
      ∀ (T : TDNListInstance) (K V Wmax : ℕ),
        IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime →
        (∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax) →
        T.n * Wmax ≤ K → T.n * Wmax < V →
        ∀ pqCharge : IndexedMinPQ.State T.n → IndexedMinPQ.Op T.n → ℕ,
          (∀ q v k, pqCharge q (.insert v k) ≤ C) →
          (∀ q, pqCharge q .extractMin ≤ C * (Nat.log 2 T.n + 1)) →
          (∀ q v k, pqCharge q (.decreaseKey v k) ≤ C) →
          (predSpec T.n K V).CostHoare (predCharge pqCharge) (· = T.predInit)
            (alg1PrimeClient T) (fun _ => T.HasGoalDist) (fun _ => f (T.n, T.m)) := by
  let c (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
  refine ⟨fun (n, m) => predBudget C (c n) C n m, ?_, isBigO_budget_linearithmic C,
    fun T K V Wmax hcons hW hK hV pqCharge hI hE hD =>
      costHoare_alg1PrimeClient T hcons hW hK hV pqCharge hI hE hD⟩
  rintro ⟨n, m⟩ ⟨n', m'⟩ ⟨hn, hm⟩
  exact predBudget_mono le_rfl
    (Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.log_mono_right hn) 1)) le_rfl hn hm

/-- **Theorem 8** (`main.tex:265-270`):
**Algorithm 1** for computing a lowest-fee path (distances `c` and predecessors `p`) in any
consistent LN `L` has time complexity `O(|E| + |V| log |V|)`, proved directly from Lemma 6 via the
exact equivalence `alg1Client L = alg1PrimeClient L.toBarrierTDN`. -/
theorem alg1_complexity_bigO (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p => (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) => ((m : ℝ) + (n : ℝ) * (Nat.log 2 n : ℝ))) ∧
      ∀ (L : LNListInstance) (K V : ℕ),
        IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee →
        L.n * L.maxFeasibleFee ≤ K → L.n * L.maxFeasibleFee < V →
        ∀ pqCharge : IndexedMinPQ.State L.n → IndexedMinPQ.Op L.n → ℕ,
          (∀ q v k, pqCharge q (.insert v k) ≤ C) →
          (∀ q, pqCharge q .extractMin ≤ C * (Nat.log 2 L.n + 1)) →
          (∀ q v k, pqCharge q (.decreaseKey v k) ≤ C) →
          (predSpec L.n K V).CostHoare (predCharge pqCharge) (· = L.toBarrierTDN.predInit)
            (alg1Client L) (fun _ => L.toBarrierTDN.HasGoalDist) (fun _ => f (L.n, L.m)) := by
  obtain ⟨f, hmono, hbigO, hspec⟩ := alg1Prime_complexity_bigO C
  refine ⟨f, hmono, hbigO, fun L K V hcons hK hV pqCharge hI hE hD => ?_⟩
  rw [alg1Client_eq_alg1PrimeClient]
  refine hspec L.toBarrierTDN K V L.maxFeasibleFee (L.toBarrierTDN_isConsistent hcons)
    (fun _ _ _ _ _ hmem ht => L.toBarrierTDN_travelTime_le hmem ht) hK hV pqCharge hI hE hD

/-! ### Linked Fibonacci-heap and predecessor-array complexity (Lemma 6 & Theorem 8) -/

/-- Amortized operation charge upper bounds for `CslibFrontier`'s verified Fibonacci heap,
distance table, adjacency lists, and predecessor table. -/
@[expose] def fibOpRate (n : ℕ) : PredOpKind → ℕ
  | .insert => 43
  | .extractMin => 92 * (Nat.log 2 n + 1)
  | .decreaseKey => 104
  | .inspect => 0
  | .distance => 1
  | .graph => 3
  | .pred => 1

/-- Operation-by-operation values of `fibOpRate n`. -/
theorem fibOpRate_vals (n : ℕ) :
    fibOpRate n .insert = 43 ∧ fibOpRate n .extractMin = 92 * (Nat.log 2 n + 1) ∧
      fibOpRate n .decreaseKey = 104 ∧ fibOpRate n .distance = 1 ∧
      fibOpRate n .graph = 3 ∧ fibOpRate n .pred = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Linked memory methods implementing `predSpec n K V` over `Memory.spec w`: Fibonacci heap
at `base`, distance table at `Tdist`, adjacency lists at `A`, and predecessor table at `Tpred`. -/
@[expose] def predMethods (n K V w base : ℕ) (Tdist Tpred : Block)
    (A : AdjacencyList.Memory.Layout) : Methods (predSpec n K V) (Memory.spec w) :=
  Methods.prod
    (Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.methods n K V w base Tdist A)
    (Dictionary.Memory.ops Tpred)

/-- Composite amortized operation charge for `predMethods`. -/
@[expose] def predOpCharge (n K V : ℕ) :
    (predSpec n K V).State → (predSpec n K V).Op → ℕ :=
  productCharge (opCharge n K V) (fun _ _ => 1)

/-- Every non-inspect operation of `predOpCharge` is bounded by `fibOpRate n`. -/
theorem opCharge_le_fibOpRate {n K V : ℕ} (s : (predSpec n K V).State)
    (o : (predSpec n K V).Op) (ho : predKind o ≠ .inspect) :
    predOpCharge n K V s o ≤ fibOpRate n (predKind o) := by
  rcases o with o | o
  · rcases o with (_ | _ | _ | _ | _) | ((_ | _) | (_ | _))
    · exact absurd rfl ho
    · exact absurd rfl ho
    · exact le_rfl
    · exact le_rfl
    · exact Nat.mul_le_mul_left 92 (Nat.add_le_add_right
        (Nat.log_mono_right ((Finset.card_le_card (Finset.subset_univ _)).trans (by simp))) 1)
    all_goals exact le_rfl
  · exact le_rfl

private theorem fibRateBound_le (n m : ℕ) (hn : 0 < n) :
    predRateBound (fibOpRate n) n m ≤ 400 * (m + min n (m + 1) * (Nat.log 2 n + 1)) := by
  have hL : 1 ≤ Nat.log 2 n + 1 := by omega
  by_cases h : n ≤ m + 1
  · rw [Nat.min_eq_left h]
    refine (min_le_left _ _).trans ?_
    dsimp only [fibOpRate]
    nlinarith only [hn, hL]
  · rw [Nat.min_eq_right (by omega)]
    refine (min_le_right _ _).trans ?_
    dsimp only [fibOpRate]
    nlinarith only [h, hL]

/-- Shared setup lemma linking `CslibFrontier`'s Fibonacci heap, distance table `⟨f, n⟩`,
adjacency lists, and predecessor table `⟨f + n + (9 * n + 5), n⟩` for any `TDNListInstance`
client on `predSpec`. -/
theorem predFramed_memory_run (T : TDNListInstance) {w Wmax : ℕ}
    (hfit : Fits w (8 * (T.n + T.m + 2) * (Wmax + 2)))
    (client : (predSpec T.n (T.n * Wmax) (T.n * Wmax + 1)).Client Unit)
    (hvalid : (predSpec T.n (T.n * Wmax) (T.n * Wmax + 1)).ValidHistory T.predInit
      ((predSpec T.n (T.n * Wmax) (T.n * Wmax + 1)).clientHistory T.predInit client))
    (hpost : T.HasGoalDist ((predSpec T.n (T.n * Wmax) (T.n * Wmax + 1)).clientState
      T.predInit client)) :
    let G := T.toListInstance
    let s₀ := Memory.State.init G.encode
    let f := s₀.frontier
    let K := T.n * Wmax
    let base := f + T.n
    let predBase := base + (9 * T.n + 5)
    let s₁ : Memory.State := ⟨s₀.mem, predBase + T.n⟩
    let prog := link (predMethods T.n K (K + 1) w base ⟨f, T.n⟩ ⟨predBase, T.n⟩
      (Cslib.Algorithms.Lean.Dijkstra.Memory.inputGraph T.n T.m)) client
    let s_final := (Memory.spec w).clientState s₁ prog
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
      (Memory.spec w).totalCost Memory.charge s₁ ((Memory.spec w).clientHistory s₁ prog) ≤
        (predSpec T.n K (K + 1)).totalCost (predOpCharge T.n K (K + 1)) T.predInit
          ((predSpec T.n K (K + 1)).clientHistory T.predInit client) ∧
      T.HasGoalDist (K := K) (V := K + 1)
        ((IndexedMinPQ.empty T.n, Dictionary.Memory.abs ⟨f, T.n⟩ s_final, T.adj),
          Dictionary.Memory.abs ⟨predBase, T.n⟩ s_final) := by
  intro G s₀ f K base predBase s₁ prog s_final
  have hf : s₀.frontier = T.n + 2 * T.m + 4 :=
    Cslib.Algorithms.Lean.Dijkstra.Memory.frontier_init G
  have hmid : Fits w predBase := hfit.of_le <| by
    dsimp only [predBase, base, f]; rw [hf]; nlinarith only
  have hend : Fits w (predBase + T.n) := hfit.of_le <| by
    dsimp only [predBase, base, f]; rw [hf]; nlinarith only
  have hn : Fits w T.n := hfit.of_le <| by nlinarith only
  have hK1 : Fits w (K + 1) := hfit.of_le (by dsimp only [K]; nlinarith only)
  have hK : Fits w K := hK1.of_le (by omega)
  have hTdist : Dictionary.Memory.Valid ⟨f, T.n⟩ w T.n (K + 1) := ⟨rfl, hK1⟩
  have hTpred : Dictionary.Memory.Valid ⟨predBase, T.n⟩ w T.n T.n := ⟨rfl, hn⟩
  have hA : (Cslib.Algorithms.Lean.Dijkstra.Memory.inputGraph T.n T.m).Valid T.n := ⟨rfl⟩
  let Mfib := framed hn hK base hTdist hA T.adj
  let Mpred := Dictionary.Memory.framed (n_max := T.n) hTpred
  let M := Mfib.prod Mpred
  let s_mid : Memory.State := ⟨s₀.mem, predBase⟩
  obtain ⟨hinv_fib, habs_fib⟩ :=
    Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.inv_input G hn hK hTdist hA hmid
  change Mfib.inv s_mid at hinv_fib
  change Mfib.abs s_mid = T.init at habs_fib
  have hz : ZeroAbove s₀ := zeroAbove_init _
  have hz_mid : ZeroAbove s_mid := fun a ha =>
    hz a (by dsimp only [s_mid, predBase, base] at ha ⊢; omega)
  obtain ⟨hinv_pred, habs_pred⟩ := Dictionary.Memory.inv_alloc (U := T.n) hz_mid
  change Mpred.inv s₁ at hinv_pred
  change Mpred.abs s₁ = Dictionary.empty T.n at habs_pred
  have hdisj : Disjoint (Mfib.footprint s_mid) (Mpred.footprint s₁) := by
    rw [Finset.disjoint_left]
    intro a ha_fib ha_pred
    have h1 : a < predBase := Mfib.lt_frontier hinv_fib ha_fib
    have h2 : a ∈ (⟨predBase, T.n⟩ : Block).footprint := by
      simpa [Mpred, Dictionary.Memory.framed_footprint] using ha_pred
    rw [Block.mem_footprint] at h2
    have h3 : predBase ≤ a := h2.1
    omega
  have hroom : Fits w (s₁.frontier + (Mfib.room s_mid + Mpred.room s₁)) := by
    have h1 : Mfib.room s_mid = 0 := by
      change (FibonacciHeap.framed hn hK base).room s_mid +
        ((Dictionary.Memory.framed hTdist).room s_mid +
          (AdjacencyList.Memory.framed T.adj hA).room s_mid) = 0
      rw [FibonacciHeap.framed_room]
      rfl
    have h2 : Mpred.room s₁ = 0 := rfl
    simpa [s₁, h1, h2] using hend
  obtain ⟨hinv, habs, _, _⟩ :=
    Memory.Framed.prod_of_fresh (M₁ := Mfib) (M₂ := Mpred) (s := s_mid) (s' := s₁) hinv_fib
      (fun _ _ => rfl) (by dsimp only [s_mid, s₁]; omega) hinv_pred hdisj hroom
  have habs_eq : M.abs s₁ = T.predInit := by
    rw [habs, habs_fib, habs_pred]
  rw [← habs_eq] at hvalid
  obtain ⟨hvE, hinv', habs', _⟩ := M.simulates_client client hinv hvalid
  have hΦ₁ : Mfib.Local (fun s =>
      (FibonacciHeap.potential T.n ((FibonacciHeap.layout T.n base).abs s) + 0) + (0 + 0)) :=
    Memory.Framed.Local.add
      (Memory.Framed.Local.prod_left (FibonacciHeap.potential_local hn hK base))
      (Memory.Framed.Local.add (Memory.Framed.Local.const _ 0) (Memory.Framed.Local.const _ 0))
  have hΦ₂ : Mpred.Local (fun _ => 0) := Memory.Framed.Local.const _ 0
  have hamort := Memory.Framed.amortized_prod
    (Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.amortized (base := base)
      hn hK hTdist hA T.adj)
    (Dictionary.Memory.amortized (n_max := T.n) hTpred) hΦ₁ hΦ₂
  have hcost := hamort.client client hinv hvalid
  have hp : (FibonacciHeap.potential T.n ((FibonacciHeap.layout T.n base).abs s₁) + 0) +
      (0 + 0) + 0 = 0 := by
    change 24 * (s₀.mem (base + 9 * T.n + 2) + 2 * s₀.mem (base + 9 * T.n + 3)) +
      0 + (0 + 0) + 0 = 0
    rw [hz _ (by dsimp only [base, f]; omega), hz _ (by dsimp only [base, f]; omega)]
  have hcost_le :
      (Memory.spec w).totalCost Memory.charge s₁ ((Memory.spec w).clientHistory s₁ prog) ≤
      (predSpec T.n K (K + 1)).totalCost (predOpCharge T.n K (K + 1)) T.predInit
        ((predSpec T.n K (K + 1)).clientHistory T.predInit client) := by
    have h2 : (Memory.spec w).totalCost Memory.charge s₁ ((Memory.spec w).clientHistory s₁ prog) +
        ((FibonacciHeap.potential T.n ((FibonacciHeap.layout T.n base).abs
          ((Memory.spec w).clientState s₁ prog)) + 0) + (0 + 0) + 0) ≤
        (predSpec T.n K (K + 1)).totalCost (predOpCharge T.n K (K + 1)) (M.abs s₁)
          ((predSpec T.n K (K + 1)).clientHistory (M.abs s₁) client) +
        ((FibonacciHeap.potential T.n ((FibonacciHeap.layout T.n base).abs s₁) + 0) +
          (0 + 0) + 0) := hcost
    rw [hp, Nat.add_zero] at h2
    have h3 : (predSpec T.n K (K + 1)).totalCost (predOpCharge T.n K (K + 1)) (M.abs s₁)
          ((predSpec T.n K (K + 1)).clientHistory (M.abs s₁) client) =
        (predSpec T.n K (K + 1)).totalCost (predOpCharge T.n K (K + 1)) T.predInit
          ((predSpec T.n K (K + 1)).clientHistory T.predInit client) := by
      rw [habs_eq]
    exact (Nat.le_add_right _ _).trans (h2.trans h3.le)
  have hpost' : T.HasGoalDist (M.abs s_final) := by
    change T.HasGoalDist (M.abs ((Memory.spec w).clientState s₁ (link M.methods client)))
    rw [habs', habs_eq]
    exact hpost
  have hadj_abs : (M.abs s_final).1.2.2 = T.adj := hpost'.1
  have hdist_abs : (M.abs s_final).1.2.1 = Dictionary.Memory.abs ⟨f, T.n⟩ s_final := rfl
  have hpred_abs : (M.abs s_final).2 = Dictionary.Memory.abs ⟨predBase, T.n⟩ s_final := rfl
  have hgoal_abs : T.HasGoalDist (K := K) (V := K + 1)
      ((IndexedMinPQ.empty T.n, Dictionary.Memory.abs ⟨f, T.n⟩ s_final, T.adj),
        Dictionary.Memory.abs ⟨predBase, T.n⟩ s_final) := by
    rcases hpost' with ⟨_, hcase⟩
    refine ⟨rfl, ?_⟩
    simpa [hdist_abs, hpred_abs] using hcase
  exact ⟨hvE, hcost_le, hgoal_abs⟩

/-- Concrete verified **Fibonacci-heap** word-RAM memory complexity of **Algorithm 1'** (Lemma 6):
linking `alg1PrimeClient T` to `CslibFrontier`'s framed Fibonacci heap, distance table `c`,
adjacency list, and predecessor table `p` produces a valid memory trace that computes both the
exact optimal distance and predecessor-reconstructed simple path with total memory cost at most
`400 * (|E| + min |V| (|E| + 1) * (⌊log₂ |V|⌋ + 1))`. -/
theorem alg1Prime_fibonacci_memory_complexity (T : TDNListInstance) {w Wmax : ℕ}
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hfit : Fits w (8 * (T.n + T.m + 2) * (Wmax + 2))) :
    let G := T.toListInstance
    let s₀ := Memory.State.init G.encode
    let f := s₀.frontier
    let K := T.n * Wmax
    let base := f + T.n
    let predBase := base + (9 * T.n + 5)
    let s₁ : Memory.State := ⟨s₀.mem, predBase + T.n⟩
    let prog := link (predMethods T.n K (K + 1) w base ⟨f, T.n⟩ ⟨predBase, T.n⟩
      (Cslib.Algorithms.Lean.Dijkstra.Memory.inputGraph T.n T.m))
      (alg1PrimeClient (K := K) (V := K + 1) T)
    let s_final := (Memory.spec w).clientState s₁ prog
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
      (Memory.spec w).totalCost Memory.charge s₁ ((Memory.spec w).clientHistory s₁ prog) ≤
        400 * (T.m + min T.n (T.m + 1) * (Nat.log 2 T.n + 1)) ∧
      T.HasGoalDist (K := K) (V := K + 1)
        ((IndexedMinPQ.empty T.n, Dictionary.Memory.abs ⟨f, T.n⟩ s_final, T.adj),
          Dictionary.Memory.abs ⟨predBase, T.n⟩ s_final) := by
  intro G s₀ f K base predBase s₁ prog s_final
  obtain ⟨hvalid, hpost⟩ :=
    alg1PrimeClient_correct (K := K) (V := K + 1) T hcons hW le_rfl (by omega)
  obtain ⟨hvE, hcost_le, hgoal⟩ :=
    predFramed_memory_run T hfit (alg1PrimeClient T) hvalid hpost
  have hcost' := totalCost_alg1PrimeClient_le (K := K) (V := K + 1) T hcons hW le_rfl (by omega)
    (predOpCharge T.n K (K + 1)) (fibOpRate T.n) opCharge_le_fibOpRate
  exact ⟨hvE, (hcost_le.trans hcost').trans (fibRateBound_le T.n T.m T.start.pos), hgoal⟩

/-- Concrete verified **Fibonacci-heap** word-RAM memory complexity of **Algorithm 1**
(**Theorem 8**, `main.tex:265-270`), including both distance array `c` and predecessor array `p`. -/
theorem alg1_fibonacci_memory_complexity (L : LNListInstance) {w : ℕ}
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee)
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
      (alg1Client (K := K) (V := K + 1) L)
    let s_final := (Memory.spec w).clientState s₁ prog
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
      (Memory.spec w).totalCost Memory.charge s₁ ((Memory.spec w).clientHistory s₁ prog) ≤
        400 * (L.m + min L.n (L.m + 1) * (Nat.log 2 L.n + 1)) ∧
      L.toBarrierTDN.HasGoalDist (K := K) (V := K + 1)
        ((IndexedMinPQ.empty L.n, Dictionary.Memory.abs ⟨f, L.n⟩ s_final, L.adj),
          Dictionary.Memory.abs ⟨predBase, L.n⟩ s_final) := by
  dsimp only
  rw [alg1Client_eq_alg1PrimeClient]
  exact alg1Prime_fibonacci_memory_complexity L.toBarrierTDN
    (L.toBarrierTDN_isConsistent hcons)
    (fun _ _ _ _ _ hmem ht => L.toBarrierTDN_travelTime_le hmem ht) hfit

end UnidirectionalComplexity

attribute [nolint defsWithUnderscore] tdnLoop alg1PrimeClient lnRelaxEdge lnScan lnLoop
  alg1Client fibOpRate predMethods predOpCharge

end Papers.arxiv_2501_11419
