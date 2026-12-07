module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cassis, Andreas Karrenbauer,
   André Nusser, Paolo Luigi Rinaldi, "Algorithm Engineering of SSSP With Negative Edge
   Weights", arXiv:2502.11999, https://arxiv.org/abs/2502.11999. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11999.Johnson
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith

/-!
# Subroutines and Main Algorithm (`LazyDijkstra`, `FixDAGEdges`, `Decompose`, `RestrictedSSSP`)

Formalization of Algorithms 1–4 and their correctness claims in Sections 2.3 and 3.1 of
*Algorithm Engineering of SSSP With Negative Edge Weights* (`arXiv:2502.11999`,
`main.tex:241-444`), reusing Kosaraju's SCC algorithm `Cslib.Algorithms.Lean.DFS.sccs`
(`main.tex:400`) and `Cslib.Algorithms.Lean.BellmanFord` walk/shortest-path infrastructure.

## Main definitions

* `Papers.arxiv_2502_11999.fixDAGEdges`: Algorithm 2 (`FixDAGEdges`, `main.tex:292-304`).
* `Papers.arxiv_2502_11999.dijkstraPhase`, `lazyDijkstra`: Algorithm 1 (`LazyDijkstra`,
  `main.tex:267-283`) with negative-cycle detection (`main.tex:426-428`).
* `Papers.arxiv_2502_11999.nonnegBallList`, `Papers.arxiv_2502_11999.lightVertices`,
  `Papers.arxiv_2502_11999.lightVerticesList`, `Papers.arxiv_2502_11999.decomposeWithRadii`:
  Algorithm 3 (`Decompose`, `main.tex:323-344`).
* `Papers.arxiv_2502_11999.restrictedSSSP`: Algorithm 4 (`RestrictedSSSP`, `main.tex:346-363`,
  including the generalized base-case threshold of Section 3.1, `main.tex:420`).

## Main results

* `Papers.arxiv_2502_11999.fixDAGEdges_isValidPotential`,
  `fixDAGEdges_sccs_isValidPotential`, `fixDAGEdges_acyclic_isValidPotential`: exact correctness
  of `FixDAGEdges` (Algorithm 2, `main.tex:292-304, 397-400, 514`).
* `Papers.arxiv_2502_11999.lazyDijkstra_eq_none_iff`, `lazyDijkstra_spec`,
  `lazyDijkstra_terminates_in_kappa_rounds`: correctness, valid-potential output even on
  non-restricted graphs (`main.tex:241`), negative-cycle detection (`main.tex:426-428`), and
  `κ(G) + 1`-round termination bound (`main.tex:263, 385`) for `LazyDijkstra` (Algorithm 1).
* `Papers.arxiv_2502_11999.mem_nonnegBallList_iff`, `mem_lightVerticesList_iff`,
  `decomposeWithRadii_spec`: ball/light-vertex equivalence and SCC condensation invariant of
  `Decompose` (Algorithm 3).
* `Papers.arxiv_2502_11999.restrictedSSSP_eq_none_iff`, `restrictedSSSP_spec`: termination via
  the progress rule (`main.tex:355, 372`) and full correctness of `RestrictedSSSP` (Algorithm 4),
  including on non-restricted graphs (`main.tex:241`).
-/

public section

namespace Papers.arxiv_2502_11999

open Cslib.Algorithms.Lean.BellmanFord Cslib.Algorithms.Lean.DFS

universe u

variable {V : Type*}

/-! ### Algorithm 2: `FixDAGEdges` (`main.tex:292-304`) -/

/-- Minimum of `0` and all `φ`-reweighted edge weights emanating from vertices in `vs`
(`main.tex:297`). -/
def minReweighted (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ) : ℤ :=
  vs.foldl (fun acc u => (adj u).foldl (fun acc e => min acc (e.2 + φ u - φ e.1)) acc) 0

private theorem foldl_min_le_init {α : Type*} (f : α → ℤ) :
    ∀ (l : List α) (init : ℤ), l.foldl (fun acc x => min acc (f x)) init ≤ init
  | [], _ => le_rfl
  | _ :: l, _ => (foldl_min_le_init f l _).trans (min_le_left _ _)

private theorem foldl_min_le_of_mem {α : Type*} (f : α → ℤ) :
    ∀ (l : List α) (init : ℤ) {x : α}, x ∈ l → l.foldl (fun acc y => min acc (f y)) init ≤ f x
  | [], _, _, h => by simp at h
  | y :: l, init, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | hx
    · exact (foldl_min_le_init f l _).trans (min_le_right _ _)
    · exact foldl_min_le_of_mem f l _ hx

private theorem foldl_vs_min_le_init (adj : V → List (V × ℤ)) (φ : V → ℤ) :
    ∀ (vs : List V) (init : ℤ),
      vs.foldl (fun acc u => (adj u).foldl (fun acc e => min acc (e.2 + φ u - φ e.1)) acc)
        init ≤ init
  | [], _ => le_rfl
  | u :: vs, init =>
    (foldl_vs_min_le_init adj φ vs _).trans (foldl_min_le_init _ (adj u) init)

private theorem foldl_vs_min_le_edge (adj : V → List (V × ℤ)) (φ : V → ℤ) :
    ∀ (vs : List V) (init : ℤ) {u v : V} {w : ℤ}, u ∈ vs → (v, w) ∈ adj u →
      vs.foldl (fun acc u => (adj u).foldl (fun acc e => min acc (e.2 + φ u - φ e.1)) acc)
        init ≤ w + φ u - φ v
  | [], _, _, _, _, hu, _ => by simp at hu
  | x :: vs, init, u, v, w, hu, he => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact (foldl_vs_min_le_init adj φ vs _).trans
        (foldl_min_le_of_mem (fun e : V × ℤ => e.2 + φ u - φ e.1) (adj u) init he)
    · exact foldl_vs_min_le_edge adj φ vs _ hu' he

/-- `minReweighted adj vs φ ≤ 0`. -/
theorem minReweighted_le_zero (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ) :
    minReweighted adj vs φ ≤ 0 :=
  foldl_vs_min_le_init adj φ vs 0

/-- `minReweighted adj vs φ` lies below every `φ`-reweighted edge emanating from `vs`. -/
theorem minReweighted_le_edge {adj : V → List (V × ℤ)} {vs : List V} {φ : V → ℤ}
    {u v : V} {w : ℤ} (hu : u ∈ vs) (he : (v, w) ∈ adj u) :
    minReweighted adj vs φ ≤ w + φ u - φ v :=
  foldl_vs_min_le_edge adj φ vs 0 hu he

/-- **Algorithm 2 (`FixDAGEdges`, `main.tex:292-304`)**: given topologically sorted SCCs `comps`
and a potential `φ` that is non-negative within each SCC, set
`M := min_{(u, v) ∈ E} {w(u, v) + φ(u) - φ(v), 0} - 1` and shift vertices in component `i` by
`i · M`. -/
def fixDAGEdges [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (comps : List (List V)) (φ : V → ℤ) : V → ℤ :=
  let M : ℤ := minReweighted adj vs φ - 1
  fun v => φ v + ((indexComponents comps v + 1 : ℕ) : ℤ) * M

/-- **Correctness of Algorithm 2 (`FixDAGEdges`, `main.tex:287-304`)**: if `comps` is a
topological SCC condensation of `G` and every intra-SCC edge is non-negative w.r.t. `φ`, then
`fixDAGEdges` returns a valid potential making all intra-SCC edges unchanged and all inter-SCC
edges strictly positive (`≥ 1`). -/
theorem fixDAGEdges_spec [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {comps : List (List V)} {φ : V → ℤ} (hvs : ∀ v, v ∈ vs)
    (hcond : IsSCCCondensation (unweightedAdj adj) comps)
    (hintra : ∀ u v w, (v, w) ∈ adj u →
      StronglyConnected (unweightedAdj adj) u v → 0 ≤ w + φ u - φ v) :
    IsValidPotential adj (fixDAGEdges adj vs comps φ) ∧
      (∀ u v w, (v, w) ∈ adj u → ¬ StronglyConnected (unweightedAdj adj) u v →
        1 ≤ w + fixDAGEdges adj vs comps φ u - fixDAGEdges adj vs comps φ v) := by
  have hMneg : minReweighted adj vs φ - 1 ≤ -1 := by
    have := minReweighted_le_zero adj vs φ
    omega
  have hinter : ∀ u v w, (v, w) ∈ adj u → ¬ StronglyConnected (unweightedAdj adj) u v →
      1 ≤ w + fixDAGEdges adj vs comps φ u - fixDAGEdges adj vs comps φ v := by
    intro u v w huv hnotsc
    have hedge : Edge (unweightedAdj adj) u v := edge_unweightedAdj_iff.2 ⟨w, huv⟩
    have hlt : indexComponents comps u < indexComponents comps v :=
      hcond.indexComponents_lt_of_edge hedge hnotsc
    have hle : minReweighted adj vs φ ≤ w + φ u - φ v := minReweighted_le_edge (hvs u) huv
    set M : ℤ := minReweighted adj vs φ - 1
    have hdiff : ((indexComponents comps v : ℤ) - (indexComponents comps u : ℤ)) ≥ 1 := by omega
    have hmul : 1 * (-M) ≤ ((indexComponents comps v : ℤ) - (indexComponents comps u : ℤ)) * (-M) :=
      mul_le_mul_of_nonneg_right hdiff (by omega)
    unfold fixDAGEdges
    push_cast
    nlinarith
  refine ⟨?_, hinter⟩
  rw [isValidPotential_iff]
  intro u v w huv
  by_cases hsc : StronglyConnected (unweightedAdj adj) u v
  · have heq : indexComponents comps u = indexComponents comps v :=
      (hcond.indexComponents_eq_iff u v).2 hsc
    unfold fixDAGEdges
    rw [heq]
    have := hintra u v w huv hsc
    linarith
  · have := hinter u v w huv hsc
    omega

/-- Convenience corollary: `fixDAGEdges` produces a valid potential. -/
theorem fixDAGEdges_isValidPotential [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {comps : List (List V)} {φ : V → ℤ} (hvs : ∀ v, v ∈ vs)
    (hcond : IsSCCCondensation (unweightedAdj adj) comps)
    (hintra : ∀ u v w, (v, w) ∈ adj u →
      StronglyConnected (unweightedAdj adj) u v → 0 ≤ w + φ u - φ v) :
    IsValidPotential adj (fixDAGEdges adj vs comps φ) :=
  (fixDAGEdges_spec hvs hcond hintra).1

/-- Composing Kosaraju's algorithm `Cslib.Algorithms.Lean.DFS.sccs` with `FixDAGEdges`
(`main.tex:397-400`). -/
theorem fixDAGEdges_sccs_isValidPotential [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {φ : V → ℤ} (hvs : ∀ v, v ∈ vs)
    (hintra : ∀ u v w, (v, w) ∈ adj u →
      StronglyConnected (unweightedAdj adj) u v → 0 ≤ w + φ u - φ v) :
    IsValidPotential adj (fixDAGEdges adj vs (sccs (unweightedAdj adj) vs) φ) :=
  fixDAGEdges_isValidPotential hvs (isSCCCondensation_sccs hvs) hintra

/-- On any DAG (acyclic graph), Kosaraju SCCs are singletons and `FixDAGEdges` directly yields a
valid potential from the zero potential (`main.tex:514`). -/
theorem fixDAGEdges_acyclic_isValidPotential [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) (hacyc : Relation.Acyclic (Edge (unweightedAdj adj))) :
    IsValidPotential adj (fixDAGEdges adj vs (sccs (unweightedAdj adj) vs) (fun _ => 0)) := by
  refine fixDAGEdges_sccs_isValidPotential hvs fun u v w huv hsc => ?_
  have hcyc : Relation.TransGen (Edge (unweightedAdj adj)) u u :=
    Relation.TransGen.head' (edge_unweightedAdj_iff.2 ⟨w, huv⟩) hsc.2
  exact absurd hcyc (hacyc.irrefl u)

/-! ### Algorithm 1: `LazyDijkstra` (`main.tex:267-283`, `241`, `426-428`) -/

/-- Edges of `G_φ` with non-negative reweighted cost (`main.tex:275`). -/
@[expose] def nonnegEdges (adj : V → List (V × ℤ)) (φ : V → ℤ) : V → List (V × ℤ) :=
  fun u => (reweight adj φ u).filter fun e => decide (0 ≤ e.2)

theorem mem_nonnegEdges_iff {adj : V → List (V × ℤ)} {φ : V → ℤ} {u v : V} {w : ℤ} :
    (v, w) ∈ nonnegEdges adj φ u ↔ (v, w) ∈ reweight adj φ u ∧ 0 ≤ w := by
  simp [nonnegEdges]

/-- Lift a walk in `nonnegEdges adj φ` to a walk in `reweight adj φ` of equal weight. -/
private def liftNonnegEdgeWalk {adj : V → List (V × ℤ)} {φ : V → ℤ} {u : V} :
    {v : V} → Walk (nonnegEdges adj φ) u v → Walk (reweight adj φ) u v
  | _, .nil => .nil
  | _, .cons q e => Walk.snoc (liftNonnegEdgeWalk q) (mem_nonnegEdges_iff.1 e.2).1

private theorem walkWeight_liftNonnegEdgeWalk {adj : V → List (V × ℤ)} {φ : V → ℤ} {u v : V}
    (p : Walk (nonnegEdges adj φ) u v) : walkWeight (liftNonnegEdgeWalk p) = walkWeight p := by
  induction p using Walk.induction with
  | nil => simp [liftNonnegEdgeWalk]
  | snoc q h ih =>
    change walkWeight (Walk.snoc (liftNonnegEdgeWalk q) (mem_nonnegEdges_iff.1 h).1) =
      walkWeight (Walk.snoc q h)
    rw [walkWeight_snoc, walkWeight_snoc, ih]

/-- A walk in `reweight adj φ` with zero negative edges lives in `nonnegEdges adj φ`. -/
private theorem exists_nonnegEdgeWalk_of_zero_neg {adj : V → List (V × ℤ)} {φ : V → ℤ} :
    ∀ {u v : V} (p : Walk (reweight adj φ) u v), negEdgeCount p = 0 →
      ∃ q : Walk (nonnegEdges adj φ) u v, walkWeight q = walkWeight p := by
  intro u v p
  induction p using Walk.induction with
  | nil => intro _; exact ⟨.nil, by simp⟩
  | @snoc b c w q h ih =>
    intro h0
    rw [negEdgeCount_snoc] at h0
    have hwnn : 0 ≤ w := by
      by_contra hneg
      push Not at hneg
      simp [hneg] at h0
    have hq0 : negEdgeCount q = 0 := by
      have hnot : ¬ w < 0 := not_lt.2 hwnn
      simpa [hnot] using h0
    obtain ⟨q', hq'⟩ := ih hq0
    exact ⟨Walk.snoc q' (mem_nonnegEdges_iff.2 ⟨h, hwnn⟩),
      by rw [walkWeight_snoc, walkWeight_snoc, hq']⟩

/-- Relax one integer-valued edge `(u, v, w)` in `d : V → ℤ`. -/
def relaxInt [DecidableEq V] (d : V → ℤ) (u v : V) (w : ℤ) : V → ℤ :=
  if d u + w < d v then Function.update d v (d u + w) else d

theorem relaxInt_le [DecidableEq V] (d : V → ℤ) (u v : V) (w : ℤ) (x : V) :
    relaxInt d u v w x ≤ d x := by
  unfold relaxInt
  split_ifs with h
  · rcases eq_or_ne x v with rfl | hxv
    · simp only [Function.update_self]; omega
    · simp [Function.update_of_ne hxv]
  · exact le_rfl

theorem relaxInt_apply_le [DecidableEq V] (d : V → ℤ) (u v : V) (w : ℤ) :
    relaxInt d u v w v ≤ d u + w := by
  unfold relaxInt
  split_ifs with h
  · simp
  · omega

/-- Relax all outgoing edges of `u` in `adj` on distance array `d : V → ℤ`. -/
def relaxOut [DecidableEq V] (adj : V → List (V × ℤ)) (u : V) (d : V → ℤ) : V → ℤ :=
  (adj u).foldl (fun d e => relaxInt d u e.1 e.2) d

private theorem foldl_relaxOut_le [DecidableEq V] (u : V) :
    ∀ (l : List (V × ℤ)) (d : V → ℤ) (x : V),
      l.foldl (fun d e => relaxInt d u e.1 e.2) d x ≤ d x
  | [], _, _ => le_rfl
  | e :: l, d, x => (foldl_relaxOut_le u l _ x).trans (relaxInt_le d u e.1 e.2 x)

theorem relaxOut_le [DecidableEq V] (adj : V → List (V × ℤ)) (u : V) (d : V → ℤ) (x : V) :
    relaxOut adj u d x ≤ d x :=
  foldl_relaxOut_le u (adj u) d x

private theorem foldl_relaxOut_apply_le [DecidableEq V] (u : V) :
    ∀ (l : List (V × ℤ)) {v : V} {w : ℤ}, (v, w) ∈ l →
      ∀ (d : V → ℤ) (c : ℤ), d u ≤ c →
        l.foldl (fun d e => relaxInt d u e.1 e.2) d v ≤ c + w
  | [], _, _, h, _, _, _ => by simp at h
  | e :: l, v, w, h, d, c, hc => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact (foldl_relaxOut_le u l _ v).trans ((relaxInt_apply_le d u v w).trans (by omega))
    · exact foldl_relaxOut_apply_le u l h' _ c ((relaxInt_le d u e.1 e.2 u).trans hc)

theorem relaxOut_apply_le [DecidableEq V] {adj : V → List (V × ℤ)} {u v : V} {w : ℤ}
    (h : (v, w) ∈ adj u) (d : V → ℤ) : relaxOut adj u d v ≤ d u + w :=
  foldl_relaxOut_apply_le u (adj u) h d (d u) le_rfl

/-- Pick a vertex in a nonempty list `l` minimizing `d`. -/
private def extractMin (d : V → ℤ) : (u : V) → List V → V
  | u, [] => u
  | u, v :: rest => extractMin d (if d v < d u then v else u) rest

private theorem extractMin_mem (d : V → ℤ) :
    ∀ (u : V) (l : List V), extractMin d u l ∈ u :: l
  | u, [] => by simp [extractMin]
  | u, v :: rest => by
    unfold extractMin; split_ifs
    · rcases List.mem_cons.1 (extractMin_mem d v rest) with heq | hr <;>
        [rw [heq]; skip] <;> exact List.mem_cons_of_mem u (by simp [*])
    · rcases List.mem_cons.1 (extractMin_mem d u rest) with heq | hr
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (List.mem_cons_of_mem v hr)

private theorem extractMin_le (d : V → ℤ) :
    ∀ (u : V) (l : List V) {x : V}, x ∈ u :: l → d (extractMin d u l) ≤ d x
  | u, [], x, hx => by simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | u, v :: rest, x, hx => by
    unfold extractMin; split_ifs with hlt
    · rcases List.mem_cons.1 hx with hxu | hx'
      · rw [hxu]; exact (extractMin_le d v rest List.mem_cons_self).trans hlt.le
      · exact extractMin_le d v rest hx'
    · rcases List.mem_cons.1 hx with hxu | hx'
      · rw [hxu]; exact extractMin_le d u rest List.mem_cons_self
      · rcases List.mem_cons.1 hx' with hxv | hr
        · rw [hxv]; exact (extractMin_le d u rest List.mem_cons_self).trans (not_lt.1 hlt)
        · exact extractMin_le d u rest (List.mem_cons_of_mem u hr)

/-- Executable Dijkstra loop settling vertices in `unsettled` in non-decreasing order of `d`
over a non-negative edge list `adjPos` (`main.tex:275`). -/
def dijkstraLoop [DecidableEq V] (adjPos : V → List (V × ℤ)) :
    ℕ → List V → (V → ℤ) → V → ℤ
  | 0, _, d => d
  | _, [], d => d
  | k + 1, x :: rest, d =>
    let u := extractMin d x rest
    let d' := relaxOut adjPos u d
    let remaining := (x :: rest).filter fun y => decide (y ≠ u)
    dijkstraLoop adjPos k remaining d'

/-- Dijkstra phase of `LazyDijkstra` on non-negative edges `adjPos` starting from labels `d`
(`main.tex:275`). -/
def dijkstraPhase [DecidableEq V] (adjPos : V → List (V × ℤ)) (vs : List V) (d : V → ℤ) :
    V → ℤ :=
  dijkstraLoop adjPos vs.length vs d

/-- Soundness invariant relative to initial labels `d₀`: every `d v` is realized by a walk in
`adjPos` starting from some `u₀` with offset `d₀ u₀`. -/
private def DijkstraSound (adjPos : V → List (V × ℤ)) (d₀ d : V → ℤ) : Prop :=
  ∀ v : V, ∃ (u₀ : V) (p : Walk adjPos u₀ v), d v = d₀ u₀ + walkWeight p

private theorem dijkstraSound_refl (adjPos : V → List (V × ℤ)) (d₀ : V → ℤ) :
    DijkstraSound adjPos d₀ d₀ :=
  fun v => ⟨v, .nil, by simp⟩

private theorem dijkstraSound_relaxInt [DecidableEq V] {adjPos : V → List (V × ℤ)}
    {d₀ d : V → ℤ} (hs : DijkstraSound adjPos d₀ d) {u v : V} {w : ℤ} (huv : (v, w) ∈ adjPos u) :
    DijkstraSound adjPos d₀ (relaxInt d u v w) := by
  intro x
  unfold relaxInt
  split_ifs with hlt
  · rcases eq_or_ne x v with rfl | hxv
    · obtain ⟨u₀, p, hp⟩ := hs u
      refine ⟨u₀, Walk.snoc p huv, ?_⟩
      simp only [Function.update_self, walkWeight_snoc, hp, add_assoc]
    · simp only [Function.update_of_ne hxv]
      exact hs x
  · exact hs x

private theorem dijkstraSound_relaxOut [DecidableEq V] {adjPos : V → List (V × ℤ)}
    {d₀ d : V → ℤ} (hs : DijkstraSound adjPos d₀ d) (u : V) :
    DijkstraSound adjPos d₀ (relaxOut adjPos u d) := by
  unfold relaxOut
  exact List.foldlRecOn (motive := DijkstraSound adjPos d₀) (adjPos u) _ hs
    fun _ hb _ he => dijkstraSound_relaxInt hb he

/-- Non-negative walk weight when all edges in `adjPos` have weight `≥ 0`. -/
private theorem walkWeight_nonneg_of_forall {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {u v : V} (p : Walk adjPos u v) :
    0 ≤ walkWeight p := by
  induction p using Walk.induction with
  | nil => simp
  | snoc _ h ih =>
    rw [walkWeight_snoc]
    exact add_nonneg ih (hnn _ _ _ h)

/-- Invariant of `dijkstraLoop` with remaining unsettled list `rem`. -/
private structure DijkstraInv (adjPos : V → List (V × ℤ)) (d₀ : V → ℤ)
    (rem : List V) (d : V → ℤ) : Prop where
  le_init : ∀ x, d x ≤ d₀ x
  sound : DijkstraSound adjPos d₀ d
  settled_opt : ∀ v, v ∉ rem → ∀ u₀ (p : Walk adjPos u₀ v), d v ≤ d₀ u₀ + walkWeight p
  frontier : ∀ a, a ∉ rem → ∀ b w, (b, w) ∈ adjPos a → d b ≤ d a + w
  cut_min : ∀ a, a ∉ rem → ∀ b, b ∈ rem → d a ≤ d b

/-- Key Dijkstra step lemma: for any walk ending in `rem`, its cost from `d₀` is at least `d u`
for any minimum unsettled vertex `u`. -/
private theorem dijkstra_rem_opt {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d₀ d : V → ℤ} {rem : List V}
    (hinv : DijkstraInv adjPos d₀ rem d) {u : V} (hu_min : ∀ x ∈ rem, d u ≤ d x)
    {u₀ y : V} (q : Walk adjPos u₀ y) (hy : y ∈ rem) : d u ≤ d₀ u₀ + walkWeight q := by
  induction q using Walk.induction with
  | nil => rw [walkWeight_nil, add_zero]; exact (hu_min u₀ hy).trans (hinv.le_init u₀)
  | @snoc b c w q' h ih =>
    by_cases hb : b ∈ rem
    · have := hnn b c w h; have := ih hb; rw [walkWeight_snoc]; linarith
    · have := hinv.settled_opt b hb u₀ q'; have := hinv.frontier b hb c w h
      have := hu_min c hy; rw [walkWeight_snoc]; linarith

private theorem dijkstra_min_opt {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d₀ d : V → ℤ} {rem : List V}
    (hinv : DijkstraInv adjPos d₀ rem d) {u : V} (hu_min : ∀ x ∈ rem, d u ≤ d x)
    {u₀ : V} (p : Walk adjPos u₀ u) : d u ≤ d₀ u₀ + walkWeight p :=
  by_cases (dijkstra_rem_opt hnn hinv hu_min p) (fun hnot => hinv.settled_opt u hnot u₀ p)

/-- One step of `dijkstraLoop` preserves `DijkstraInv`. -/
private theorem dijkstraInv_step [DecidableEq V] {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d₀ d : V → ℤ} {x : V} {rest : List V}
    (hinv : DijkstraInv adjPos d₀ (x :: rest) d) :
    let u := extractMin d x rest
    DijkstraInv adjPos d₀ ((x :: rest).filter fun y => decide (y ≠ u)) (relaxOut adjPos u d) := by
  intro u
  have hu_mem : u ∈ x :: rest := extractMin_mem d x rest
  have hu_min : ∀ y ∈ x :: rest, d u ≤ d y := fun y hy => extractMin_le d x rest hy
  have hu_opt : ∀ u₀ (p : Walk adjPos u₀ u), d u ≤ d₀ u₀ + walkWeight p :=
    fun u₀ p => dijkstra_min_opt hnn hinv hu_min p
  have hd'_le : ∀ y, relaxOut adjPos u d y ≤ d y := relaxOut_le adjPos u d
  have hsound' : DijkstraSound adjPos d₀ (relaxOut adjPos u d) :=
    dijkstraSound_relaxOut hinv.sound u
  have hsettled_eq : ∀ v, (v ∉ x :: rest ∨ v = u) → relaxOut adjPos u d v = d v := by
    intro v hv
    refine le_antisymm (hd'_le v) ?_
    obtain ⟨u₀, p, hp⟩ := hsound' v
    rw [hp]
    rcases hv with hnot | rfl
    · exact hinv.settled_opt v hnot u₀ p
    · exact hu_opt u₀ p
  have hge_u : ∀ y ∈ x :: rest, d u ≤ relaxOut adjPos u d y := by
    intro y hy
    obtain ⟨u₀, p, hp⟩ := hsound' y
    rw [hp]
    exact dijkstra_rem_opt hnn hinv hu_min p hy
  refine ⟨fun y => (hd'_le y).trans (hinv.le_init y), hsound', ?_, ?_, ?_⟩
  · intro v hv u₀ p
    simp only [List.mem_filter, decide_eq_true_eq, not_and, not_not] at hv
    by_cases hvrem : v ∈ x :: rest
    · have : v = u := hv hvrem
      subst this; rw [hsettled_eq _ (Or.inr rfl)]; exact hu_opt u₀ p
    · exact (hd'_le v).trans (hinv.settled_opt v hvrem u₀ p)
  · intro a ha b w hab
    simp only [List.mem_filter, decide_eq_true_eq, not_and, not_not] at ha
    by_cases harem : a ∈ x :: rest
    · have : a = u := ha harem
      subst this; rw [hsettled_eq _ (Or.inr rfl)]; exact relaxOut_apply_le hab d
    · rw [hsettled_eq a (Or.inl harem)]; exact (hd'_le b).trans (hinv.frontier a harem b w hab)
  · intro a ha b hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    by_cases harem : a ∈ x :: rest
    · have : a = u := by tauto
      subst this; rw [hsettled_eq _ (Or.inr rfl)]; exact hge_u b hb.1
    · rw [hsettled_eq a (Or.inl harem)]
      exact (hinv.cut_min a harem u hu_mem).trans (hge_u b hb.1)

/-- Filtering out a member strictly decreases list length. -/
private theorem length_filter_ne_lt [DecidableEq V] {u : V} {l : List V} (hu : u ∈ l) :
    (l.filter fun y => decide (y ≠ u)).length < l.length := by
  induction l with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.mem_cons.1 hu with rfl | ht
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · simp only [List.filter_cons, List.length_cons]
      split_ifs
      · exact Nat.succ_lt_succ (ih ht)
      · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem dijkstraLoop_inv [DecidableEq V] {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d₀ : V → ℤ} :
    ∀ (k : ℕ) (rem : List V) (d : V → ℤ),
      rem.length ≤ k → DijkstraInv adjPos d₀ rem d →
      DijkstraInv adjPos d₀ [] (dijkstraLoop adjPos k rem d)
  | 0, [], _, _, hinv => hinv
  | 0, _ :: _, _, hk, _ => by simp at hk
  | _ + 1, [], _, _, hinv => hinv
  | k + 1, x :: rest, d, hk, hinv => by
    unfold dijkstraLoop; dsimp only
    have hlt := length_filter_ne_lt (extractMin_mem d x rest)
    exact dijkstraLoop_inv hnn k _ _ (by omega) (dijkstraInv_step hnn hinv)

/-- **Correctness of `dijkstraPhase`**: on any non-negative edge list `adjPos` and vertex cover
`vs`, `dijkstraPhase adjPos vs d₀` returns distances that are `≤ d₀`, realized by walks in
`adjPos` from `d₀`, and optimal over all walks in `adjPos` (`main.tex:275`). -/
theorem dijkstraPhase_spec [DecidableEq V] {adjPos : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) (d₀ : V → ℤ) :
    let d := dijkstraPhase adjPos vs d₀
    (∀ v, d v ≤ d₀ v) ∧
    (∀ v, ∃ (u₀ : V) (p : Walk adjPos u₀ v), d v = d₀ u₀ + walkWeight p) ∧
    (∀ u₀ v (p : Walk adjPos u₀ v), d v ≤ d₀ u₀ + walkWeight p) := by
  have hinit : DijkstraInv adjPos d₀ vs d₀ :=
    ⟨fun _ => le_rfl, dijkstraSound_refl adjPos d₀,
     fun v hv => absurd (hvs v) hv, fun a ha => absurd (hvs a) ha,
     fun a ha => absurd (hvs a) ha⟩
  have hfin := dijkstraLoop_inv hnn vs.length vs d₀ le_rfl hinit
  exact ⟨hfin.le_init, hfin.sound, fun u₀ v p => hfin.settled_opt v (by simp) u₀ p⟩

/-- One round of Bellman–Ford relaxations from an active vertex list `active` (`main.tex:277`). -/
def bfFromActive [DecidableEq V] (adjφ : V → List (V × ℤ)) (active : List V)
    (d : V → ℤ) : V → ℤ :=
  active.foldl (fun d u => relaxOut adjφ u d) d

theorem bfFromActive_le [DecidableEq V] (adjφ : V → List (V × ℤ)) :
    ∀ (active : List V) (d : V → ℤ) (x : V), bfFromActive adjφ active d x ≤ d x
  | [], _, _ => le_rfl
  | u :: rest, d, x => (bfFromActive_le adjφ rest _ x).trans (relaxOut_le adjφ u d x)

theorem bfFromActive_apply_le [DecidableEq V] {adjφ : V → List (V × ℤ)} {u v : V} {w : ℤ}
    (he : (v, w) ∈ adjφ u) :
    ∀ (active : List V), u ∈ active → ∀ (d : V → ℤ) (c : ℤ), d u ≤ c →
      bfFromActive adjφ active d v ≤ c + w
  | [], hu, _, _, _ => by simp at hu
  | x :: rest, hu, d, c, hc => by
    unfold bfFromActive
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact (bfFromActive_le adjφ rest _ v).trans ((relaxOut_apply_le he d).trans (by omega))
    · exact bfFromActive_apply_le he rest hu' _ c ((relaxOut_le adjφ x d u).trans hc)

/-- Soundness for `LazyDijkstra`: every distance label `d v` is realized by an actual walk in `G`
shifted by `-φ u₀` (equivalently `φ v + d v = walkWeight p`). -/
private def LazySound (adj : V → List (V × ℤ)) (φ d : V → ℤ) : Prop :=
  ∀ v : V, ∃ (u₀ : V) (p : Walk adj u₀ v), φ v + d v = walkWeight p

private theorem lazySound_init (adj : V → List (V × ℤ)) (φ : V → ℤ) :
    LazySound adj φ (fun v => -φ v) :=
  fun v => ⟨v, .nil, by simp⟩

private theorem lazySound_dijkstraPhase [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ d : V → ℤ} (hs : LazySound adj φ d) :
    LazySound adj φ (dijkstraPhase (nonnegEdges adj φ) vs d) := by
  have hnn : ∀ u v w, (v, w) ∈ nonnegEdges adj φ u → 0 ≤ w :=
    fun _ _ _ h => (mem_nonnegEdges_iff.1 h).2
  have hspec := dijkstraPhase_spec hvs hnn d
  intro v
  obtain ⟨u₁, p, hp⟩ := hspec.2.1 v
  obtain ⟨u₀, q₀, hq₀⟩ := hs u₁
  obtain ⟨q₁, _, hq₁⟩ := exists_walk_of_reweight (liftNonnegEdgeWalk p)
  refine ⟨u₀, q₀.comp q₁, ?_⟩
  rw [walkWeight_comp, ← hq₀, hp, ← walkWeight_liftNonnegEdgeWalk p, hq₁]
  linarith

private theorem lazySound_relaxInt [DecidableEq V] {adj : V → List (V × ℤ)} {φ d : V → ℤ}
    (hs : LazySound adj φ d) {u v : V} {w' : ℤ} (huv : (v, w') ∈ reweight adj φ u) :
    LazySound adj φ (relaxInt d u v w') := by
  intro x
  unfold relaxInt
  split_ifs with hlt
  · rcases eq_or_ne x v with rfl | hxv
    · obtain ⟨u₀, p, hp⟩ := hs u
      obtain ⟨w, hw, rfl⟩ := mem_reweight_iff.1 huv
      refine ⟨u₀, Walk.snoc p hw, ?_⟩
      simp only [Function.update_self, walkWeight_snoc, ← hp]; linarith
    · simp only [Function.update_of_ne hxv]; exact hs x
  · exact hs x

private theorem lazySound_bfFromActive [DecidableEq V] {adj : V → List (V × ℤ)} {φ d : V → ℤ}
    (hs : LazySound adj φ d) (active : List V) :
    LazySound adj φ (bfFromActive (reweight adj φ) active d) := by
  unfold bfFromActive
  refine List.foldlRecOn (motive := LazySound adj φ) active _ hs fun _ hb u _ => ?_
  unfold relaxOut
  exact List.foldlRecOn (motive := LazySound adj φ) (reweight adj φ u) _ hb
    fun _ hb' _ he => lazySound_relaxInt hb' he

private theorem dijkstraLoop_le [DecidableEq V] (adjPos : V → List (V × ℤ)) :
    ∀ (k : ℕ) (rem : List V) (d : V → ℤ) (v : V),
      dijkstraLoop adjPos k rem d v ≤ d v
  | 0, _, _, _ => le_rfl
  | _ + 1, [], _, _ => le_rfl
  | k + 1, _ :: _, d, v =>
    (dijkstraLoop_le adjPos k _ _ v).trans (relaxOut_le adjPos _ d v)

private theorem dijkstraPhase_le [DecidableEq V] (adjPos : V → List (V × ℤ)) (vs : List V)
    (d : V → ℤ) (v : V) : dijkstraPhase adjPos vs d v ≤ d v :=
  dijkstraLoop_le adjPos vs.length vs d v

private def impDeficit [DecidableEq V] (vs : List V) (imp : V → ℕ) : ℕ :=
  (vs.dedup.map fun v => vs.length + 1 - imp v).sum

private theorem sum_map_sub_le (n : ℕ) (imp imp' : V → ℕ) :
    ∀ l : List V, (∀ v ∈ l, imp v ≤ imp' v) →
      (l.map fun v => n + 1 - imp' v).sum ≤ (l.map fun v => n + 1 - imp v).sum
  | [], _ => le_rfl
  | a :: rest, h => by
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hr := sum_map_sub_le n imp imp' rest fun v hv => h v (List.mem_cons_of_mem a hv)
    omega

private theorem sum_map_sub_lt (n : ℕ) (imp imp' : V → ℕ) :
    ∀ l : List V, (∀ v ∈ l, imp v ≤ imp' v) → (∀ v ∈ l, imp' v ≤ n) →
      (∃ v₀ ∈ l, imp v₀ < imp' v₀) →
      (l.map fun v => n + 1 - imp' v).sum < (l.map fun v => n + 1 - imp v).sum
  | [], _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | a :: rest, hle, hbd, ⟨v₀, hv₀, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    have ha_le := hle a List.mem_cons_self
    have ha_bd := hbd a List.mem_cons_self
    have hr_le := sum_map_sub_le n imp imp' rest fun v hv => hle v (List.mem_cons_of_mem a hv)
    rcases List.mem_cons.1 hv₀ with rfl | hv₀_rest
    · omega
    · have hr_lt := sum_map_sub_lt n imp imp' rest
        (fun v hv => hle v (List.mem_cons_of_mem a hv))
        (fun v hv => hbd v (List.mem_cons_of_mem a hv)) ⟨v₀, hv₀_rest, hlt⟩
      omega

private theorem impDeficit_lt [DecidableEq V] {vs : List V} {imp imp' : V → ℕ}
    (hle : ∀ v ∈ vs, imp v ≤ imp' v) (hbd : ∀ v ∈ vs, imp' v ≤ vs.length)
    (hex : ∃ v₀ ∈ vs, imp v₀ < imp' v₀) :
    impDeficit vs imp' < impDeficit vs imp := by
  obtain ⟨v₀, hv₀, hlt⟩ := hex
  exact sum_map_sub_lt vs.length imp imp' vs.dedup
    (fun v hv => hle v (List.mem_dedup.1 hv))
    (fun v hv => hbd v (List.mem_dedup.1 hv)) ⟨v₀, List.mem_dedup.2 hv₀, hlt⟩

private def lazyDijkstraStep [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ)
    (imp : V → ℕ) (q : List V) (d : V → ℤ) : (V → ℕ) × List V × (V → ℤ) :=
  let d₁ := dijkstraPhase (nonnegEdges adj φ) vs d
  let active := vs.filter fun u => decide (u ∈ q ∨ d₁ u < d u)
  let d₂ := bfFromActive (reweight adj φ) active d₁
  let q' := vs.filter fun v => decide (d₂ v < d₁ v)
  let imp' := fun v => if d₂ v < d v then imp v + 1 else imp v
  (imp', q', d₂)

private theorem lazyDijkstraStep_imp_bd [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {φ : V → ℤ} {imp : V → ℕ} {q : List V} {d : V → ℤ} {t : ℕ} (himp : ∀ v, imp v ≤ t) :
    ∀ v, (lazyDijkstraStep adj vs φ imp q d).1 v ≤ t + 1 := fun v => by
  dsimp only [lazyDijkstraStep]
  split_ifs <;> have := himp v <;> omega

private theorem lazyDijkstraStep_impDeficit_lt [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} {φ : V → ℤ} {imp : V → ℕ} {q : List V} {d : V → ℤ}
    (hexc : ¬ (vs.any fun v => decide (vs.length < (lazyDijkstraStep adj vs φ imp q d).1 v)) = true)
    (hne : (lazyDijkstraStep adj vs φ imp q d).2.1 ≠ []) :
    impDeficit vs (lazyDijkstraStep adj vs φ imp q d).1 < impDeficit vs imp := by
  obtain ⟨v₀, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  dsimp only [lazyDijkstraStep] at hmem
  obtain ⟨hv₀_vs, hv₀_lt⟩ := List.mem_filter.1 hmem
  have hv₀_lt' : (lazyDijkstraStep adj vs φ imp q d).2.2 v₀ < d v₀ :=
    lt_of_lt_of_le (of_decide_eq_true hv₀_lt) (dijkstraPhase_le _ vs d v₀)
  refine impDeficit_lt (fun v _ => by dsimp only [lazyDijkstraStep]; split_ifs <;> omega)
    (fun v hv => by
      by_contra hgt
      exact hexc (List.any_eq_true.2 ⟨v, hv, decide_eq_true (Nat.lt_of_not_le hgt)⟩))
    ⟨v₀, hv₀_vs, by dsimp only [lazyDijkstraStep] at hv₀_lt' ⊢; split_ifs; omega⟩

/-- Recursive `while Q ≠ ∅` loop of **Algorithm 1 (`LazyDijkstra`, `main.tex:274-280`)** with
per-vertex distance-improvement counter `imp` for negative-cycle detection (`main.tex:426-428`):
if any vertex sees more than `|V|` improvements (`vs.length < imp' v`), returns `none`. -/
def lazyDijkstraLoop [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ)
    (imp : V → ℕ) (q : List V) (d : V → ℤ) : Option (V → ℤ) :=
  match q with
  | [] => some fun v => φ v + d v
  | _ :: _ =>
    let step := lazyDijkstraStep adj vs φ imp q d
    if _h_exc : vs.any fun v => decide (vs.length < step.1 v) then
      none
    else if _hnil : step.2.1 = [] then
      some fun v => φ v + step.2.2 v
    else
      lazyDijkstraLoop adj vs φ step.1 step.2.1 step.2.2
termination_by impDeficit vs imp
decreasing_by
  exact lazyDijkstraStep_impDeficit_lt (by simpa [step] using _h_exc) (by simpa [step] using _hnil)

/-- Bounded-round version of `lazyDijkstraLoop` running at most `fuel` outer iterations, used to
state the `κ(G) + 1`-round termination bound (`main.tex:263, 385`). -/
def lazyDijkstraRounds [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ) :
    ℕ → (V → ℕ) → List V → (V → ℤ) → Option (V → ℤ)
  | _, _, [], d => some fun v => φ v + d v
  | 0, _, _ :: _, _ => none
  | fuel + 1, imp, q, d =>
    let step := lazyDijkstraStep adj vs φ imp q d
    if vs.any fun v => decide (vs.length < step.1 v) then
      none
    else if step.2.1 = [] then
      some fun v => φ v + step.2.2 v
    else
      lazyDijkstraRounds adj vs φ fuel step.1 step.2.1 step.2.2

/-- **Algorithm 1 (`LazyDijkstra`, `main.tex:267-283`)**: initializes `d(v) = -φ(v)` and
`Q = V`, interleaves Dijkstra on non-negative edges w.r.t. `φ` with one Bellman–Ford round from
improved vertices, returning `some (φ + d)` on termination or `none` if any vertex sees more than
`|V|` distance improvements (detecting a negative cycle, `main.tex:426-428`). -/
def lazyDijkstra [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ) :
    Option (V → ℤ) :=
  lazyDijkstraLoop adj vs φ (fun _ => 0) vs (fun v => -φ v)

/-- Loop invariant of `lazyDijkstraLoop` after `t` completed rounds. -/
private structure LazyInv (adj : V → List (V × ℤ)) (φ : V → ℤ) (t : ℕ)
    (q : List V) (d : V → ℤ) : Prop where
  sound : LazySound adj φ d
  le_init : ∀ v, d v ≤ -φ v
  settled : ∀ u, u ∉ q → ∀ v w', (v, w') ∈ reweight adj φ u → d v ≤ d u + w'
  bound_le : ∀ u₀ v (p : Walk (reweight adj φ) u₀ v),
    negEdgeCount p < t → d v ≤ -φ u₀ + walkWeight p
  bound_snoc : ∀ u₀ b v w' (p : Walk (reweight adj φ) u₀ b),
    (v, w') ∈ reweight adj φ b → negEdgeCount p < t → d v ≤ -φ u₀ + walkWeight p + w'

/-- Split a walk with at least one negative edge at its LAST negative edge. -/
private theorem split_at_last_negEdge {adjφ : V → List (V × ℤ)} :
    ∀ {u₀ v : V} (p : Walk adjφ u₀ v), 0 < negEdgeCount p →
      ∃ (b x : V) (w : ℤ) (p₁ : Walk adjφ u₀ b), (x, w) ∈ adjφ b ∧
        ∃ (p₂ : Walk adjφ x v), w < 0 ∧ negEdgeCount p₁ + 1 = negEdgeCount p ∧
        negEdgeCount p₂ = 0 ∧ walkWeight p = walkWeight p₁ + w + walkWeight p₂ := by
  intro u₀ v p
  induction p using Walk.induction with
  | nil => intro h; simp at h
  | @snoc b c w q h ih =>
    intro hpos
    by_cases hneg : w < 0
    · exact ⟨b, c, w, q, h, .nil, hneg, by simp [hneg], rfl, by simp⟩
    · simp only [negEdgeCount_snoc, hneg, ↓reduceIte, Nat.add_zero] at hpos
      obtain ⟨b', x', w', p₁, h', p₂, hneg', hcnt₁, hcnt₂, hwt⟩ := ih hpos
      refine ⟨b', x', w', p₁, h', Walk.snoc p₂ h, hneg', ?_, ?_, ?_⟩
      · simp [hneg, hcnt₁]
      · simp [hneg, hcnt₂]
      · rw [walkWeight_snoc, walkWeight_snoc, hwt]; linarith

private theorem lazyDijkstra_d₁_bound [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ d : V → ℤ} {t : ℕ} {q : List V} (hinv : LazyInv adj φ t q d) :
    ∀ {u₀ v : V} (p : Walk (reweight adj φ) u₀ v),
      negEdgeCount p ≤ t → dijkstraPhase (nonnegEdges adj φ) vs d v ≤ -φ u₀ + walkWeight p := by
  have hnn : ∀ u v w, (v, w) ∈ nonnegEdges adj φ u → 0 ≤ w :=
    fun _ _ _ h => (mem_nonnegEdges_iff.1 h).2
  have hdijk := dijkstraPhase_spec hvs hnn d
  intro u₀ v p hcnt
  by_cases h0 : negEdgeCount p = 0
  · obtain ⟨p', hp'⟩ := exists_nonnegEdgeWalk_of_zero_neg p h0
    calc dijkstraPhase (nonnegEdges adj φ) vs d v ≤ d u₀ + walkWeight p' := hdijk.2.2 u₀ v p'
      _ ≤ -φ u₀ + walkWeight p := by rw [hp']; linarith [hinv.le_init u₀]
  · obtain ⟨b, x, w, p₁, he, p₂, _, hcnt₁, hcnt₂, hwt⟩ :=
      split_at_last_negEdge p (Nat.pos_of_ne_zero h0)
    have hdx := hinv.bound_snoc u₀ b x w p₁ he (by omega)
    obtain ⟨p₂', hp₂'⟩ := exists_nonnegEdgeWalk_of_zero_neg p₂ hcnt₂
    calc dijkstraPhase (nonnegEdges adj φ) vs d v ≤ d x + walkWeight p₂' := hdijk.2.2 x v p₂'
      _ ≤ -φ u₀ + walkWeight p := by rw [hp₂', hwt]; linarith

/-- One iteration of `lazyDijkstraLoop` advances `LazyInv` from `t` to `t + 1`. -/
private theorem lazyInv_step [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ d : V → ℤ} {t : ℕ} {imp : V → ℕ} {q : List V}
    (hinv : LazyInv adj φ t q d) :
    let step := lazyDijkstraStep adj vs φ imp q d
    LazyInv adj φ (t + 1) step.2.1 step.2.2 := by
  dsimp only [lazyDijkstraStep]
  set d₁ := dijkstraPhase (nonnegEdges adj φ) vs d
  set active := vs.filter fun u => decide (u ∈ q ∨ d₁ u < d u)
  set d₂ := bfFromActive (reweight adj φ) active d₁
  have hnn : ∀ u v w, (v, w) ∈ nonnegEdges adj φ u → 0 ≤ w :=
    fun _ _ _ h => (mem_nonnegEdges_iff.1 h).2
  have hd₁_le_d : ∀ v, d₁ v ≤ d v := (dijkstraPhase_spec hvs hnn d).1
  have hd₂_le_d₁ : ∀ v, d₂ v ≤ d₁ v := bfFromActive_le (reweight adj φ) active d₁
  have hrelax_all : ∀ u v w', (v, w') ∈ reweight adj φ u → d₂ v ≤ d₁ u + w' := by
    intro u v w' huv
    by_cases hact : u ∈ active
    · exact bfFromActive_apply_le huv active hact d₁ (d₁ u) le_rfl
    · have hu_not_q : u ∉ q := fun hq =>
        hact (List.mem_filter.2 ⟨hvs u, decide_eq_true (Or.inl hq)⟩)
      have hu_eq : d₁ u = d u := le_antisymm (hd₁_le_d u) (not_lt.1 fun hlt =>
        hact (List.mem_filter.2 ⟨hvs u, decide_eq_true (Or.inr hlt)⟩))
      calc d₂ v ≤ d₁ v := hd₂_le_d₁ v
        _ ≤ d v := hd₁_le_d v
        _ ≤ d u + w' := hinv.settled u hu_not_q v w' huv
        _ = d₁ u + w' := by rw [hu_eq]
  refine ⟨lazySound_bfFromActive (lazySound_dijkstraPhase hvs hinv.sound) active,
    fun v => (hd₂_le_d₁ v).trans ((hd₁_le_d v).trans (hinv.le_init v)), ?_, ?_, ?_⟩
  · intro u hu v w' huv
    have hu_eq : d₂ u = d₁ u := le_antisymm (hd₂_le_d₁ u) (not_lt.1 fun hlt =>
      hu (List.mem_filter.2 ⟨hvs u, decide_eq_true hlt⟩))
    rw [hu_eq]
    exact hrelax_all u v w' huv
  · intro u₀ v p hlt
    exact (hd₂_le_d₁ v).trans (lazyDijkstra_d₁_bound hvs hinv p (Nat.lt_succ_iff.1 hlt))
  · intro u₀ b v w' p huv hlt
    have hb := lazyDijkstra_d₁_bound hvs hinv p (Nat.lt_succ_iff.1 hlt)
    exact (hrelax_all b v w' huv).trans (by linarith)

/-- When `LazyInv` holds with `q = []`, `φ + d` is a valid potential and equals exact
implicit-source shortest distances. -/
private theorem validPotential_of_lazyInv_nil {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ d : V → ℤ} {t : ℕ} (hinv : LazyInv adj φ t [] d) :
    IsValidPotential adj (fun v => φ v + d v) ∧
      ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v)
        (((φ v + d v : ℤ) : WithTop ℤ)) := by
  have hval : IsValidPotential adj (fun v => φ v + d v) := by
    rw [isValidPotential_iff]
    intro u v w huv
    have h := hinv.settled u (by simp) v (w + φ u - φ v) (mem_reweight_iff.2 ⟨w, huv, rfl⟩)
    linarith
  refine ⟨hval, fun v => ⟨?_, ?_⟩⟩
  · right
    obtain ⟨u₀, p, hp⟩ := hinv.sound v
    have h0 : (some u₀, (0 : ℤ)) ∈ superSourceAdj adj vs none :=
      mem_superSourceAdj_none_iff.2 ⟨u₀, hvs u₀, rfl, rfl⟩
    refine ⟨(Walk.snoc .nil h0).comp (liftSuperWalk p), ?_⟩
    simp [walkWeight_comp, walkWeight_snoc, walkWeight_nil, walkWeight_liftSuperWalk, hp]
  · rintro x (rfl | ⟨p, rfl⟩)
    · exact le_top
    · have hnoin : ∀ {z : Option V} (r : Walk (superSourceAdj adj vs) none z),
          z = none → walkWeight r = 0 := by
        intro z r
        induction r using Walk.induction with
        | nil => intro _; simp
        | snoc _ h _ => intro hz; subst hz; exact absurd h (not_mem_superSourceAdj_none _ _)
      have hsuper : ∀ {y : Option V} (q : Walk (superSourceAdj adj vs) none y),
          ∀ v', y = some v' → φ v' + d v' ≤ walkWeight q := by
        intro y q
        induction q using Walk.induction with
        | nil => intro _ h; cases h
        | @snoc b c w q' h ih =>
          intro v' hv'; subst hv'
          cases b with
          | none =>
            obtain ⟨u, _, hu_eq, rfl⟩ := mem_superSourceAdj_none_iff.1 h
            cases hu_eq
            rw [walkWeight_snoc, hnoin q' rfl, zero_add]
            linarith [hinv.le_init v']
          | some u =>
            obtain ⟨v'', hv'', huv⟩ := mem_superSourceAdj_some_iff.1 h
            cases hv''
            have := ih u rfl
            have := isValidPotential_iff.1 hval u v' w huv
            rw [walkWeight_snoc]; linarith
      exact WithTop.coe_le_coe.2 (hsuper p v rfl)

/-- Reweighting by the zero potential preserves the negative-edge count of any walk. -/
private theorem negEdgeCount_reweightWalk_zero {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk adj u v) : negEdgeCount (reweightWalk (fun _ => 0) p) = negEdgeCount p := by
  induction p using Walk.induction with
  | nil => rw [reweightWalk_nil]; rfl
  | snoc r _ ih =>
    rw [reweightWalk_snoc, negEdgeCount_snoc, negEdgeCount_snoc, ih]
    simp

/-- Soundness of `lazyDijkstraLoop`: whenever it returns `some φ'`, `φ'` is a valid potential
and equals the exact implicit-source shortest-path distance. -/
private theorem lazyDijkstraLoop_sound [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ : V → ℤ} :
    ∀ (n t : ℕ) (imp : V → ℕ) (q : List V) (d : V → ℤ),
      impDeficit vs imp ≤ n → LazyInv adj φ t q d →
      ∀ φ', lazyDijkstraLoop adj vs φ imp q d = some φ' →
        IsValidPotential adj φ' ∧
          ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ' v : WithTop ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t imp q d hle hinv φ' h
    cases q with
    | nil =>
      unfold lazyDijkstraLoop at h; cases h
      exact validPotential_of_lazyInv_nil hvs hinv
    | cons x rest =>
      unfold lazyDijkstraLoop at h
      dsimp only at h
      split_ifs at h with hexc hnil
      · cases h
        have hstep := lazyInv_step hvs (imp := imp) hinv
        dsimp only at hstep
        rw [hnil] at hstep
        exact validPotential_of_lazyInv_nil hvs hstep
      · have hstep := lazyInv_step hvs (imp := imp) hinv
        have hlt := lazyDijkstraStep_impDeficit_lt hexc hnil
        exact ih _ (lt_of_lt_of_le hlt hle) (t + 1) _ _ _ le_rfl hstep φ' h

/-- Unified termination/equivalence theorem for `lazyDijkstraRounds` and `lazyDijkstraLoop` given
any round threshold `B ≤ vs.length` at which the next active queue `q'` becomes empty. -/
private theorem lazyDijkstra_bounded_run [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ : V → ℤ} {B : ℕ}
    (hqnil : ∀ t imp q d, LazyInv adj φ t q d → B ≤ t + 1 →
      (lazyDijkstraStep adj vs φ imp q d).2.1 = []) :
    ∀ (fuel t : ℕ) (imp : V → ℕ) (q : List V) (d : V → ℤ),
      LazyInv adj φ t q d → (∀ v, imp v ≤ t) →
      B ≤ t + fuel → (q = [] ∨ t < B ∧ t + fuel ≤ vs.length) →
      ∃ φ', lazyDijkstraRounds adj vs φ fuel imp q d = some φ' ∧
        lazyDijkstraLoop adj vs φ imp q d = some φ'
  | 0, t, _, [], d, _, _, _, _ => ⟨fun v => φ v + d v, rfl, by unfold lazyDijkstraLoop; rfl⟩
  | 0, t, _, _ :: _, _, _, _, hle, hbd => by
    rcases hbd with h | h <;> [cases h; omega]
  | fuel + 1, t, _, [], d, _, _, _, _ =>
    ⟨fun v => φ v + d v, rfl, by unfold lazyDijkstraLoop; rfl⟩
  | fuel + 1, t, imp, x :: rest, d, hinv, himp, hle, hbd => by
    have hbd' : t < B ∧ t + (fuel + 1) ≤ vs.length := by
      rcases hbd with h | h <;> [cases h; exact h]
    let step := lazyDijkstraStep adj vs φ imp (x :: rest) d
    have hstep : LazyInv adj φ (t + 1) step.2.1 step.2.2 := lazyInv_step hvs (imp := imp) hinv
    have himp' : ∀ v, step.1 v ≤ t + 1 :=
      lazyDijkstraStep_imp_bd (vs := vs) (adj := adj) (φ := φ) (q := x :: rest) (d := d) himp
    have hdneq : ¬ (vs.any fun v => decide (vs.length < step.1 v)) = true := by
      intro hex
      obtain ⟨v, _, hv⟩ := List.any_eq_true.1 hex
      have := of_decide_eq_true hv; have := himp' v; omega
    by_cases hlast : B ≤ t + 1
    · have hq'_nil : step.2.1 = [] := hqnil t imp (x :: rest) d hinv hlast
      refine ⟨fun v => φ v + step.2.2 v, ?_, ?_⟩
      · unfold lazyDijkstraRounds; dsimp only
        split_ifs with hpos
        · exact absurd hpos hdneq
        · rfl
      · unfold lazyDijkstraLoop; dsimp only
        split_ifs with hpos
        · exact absurd hpos hdneq
        · rfl
    · obtain ⟨φ', hrounds, hloop⟩ :=
        lazyDijkstra_bounded_run hvs hqnil fuel (t + 1) step.1 step.2.1 step.2.2 hstep himp'
          (by omega)
          (by cases hq' : step.2.1 <;> [exact Or.inl rfl; exact Or.inr ⟨by omega, by omega⟩])
      refine ⟨φ', ?_, ?_⟩
      · unfold lazyDijkstraRounds; dsimp only
        split_ifs with hpos hnil
        · exact absurd hpos hdneq
        · rw [hnil] at hrounds; cases fuel <;> exact hrounds
        · exact hrounds
      · unfold lazyDijkstraLoop; dsimp only
        split_ifs with hpos hnil
        · exact absurd hpos hdneq
        · rw [hnil] at hloop; unfold lazyDijkstraLoop at hloop; exact hloop
        · exact hloop

private theorem lazyDijkstra_q'_nil_at_length [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) (hnoneg : ¬ HasNegCycle adj) {φ : V → ℤ}
    (t : ℕ) (imp : V → ℕ) (q : List V) (d : V → ℤ)
    (hinv : LazyInv adj φ t q d) (ht : vs.length ≤ t + 1) :
    (lazyDijkstraStep adj vs φ imp q d).2.1 = [] := by
  dsimp only [lazyDijkstraStep]
  have hstep := lazyInv_step hvs (imp := imp) hinv
  rw [List.filter_eq_nil_iff]
  intro v _
  simp only [decide_eq_true_eq, not_lt]
  obtain ⟨u₀, p, hp⟩ := hstep.sound v
  dsimp only [lazyDijkstraStep] at hp
  have hnoneg_u₀ : ¬ NegCycleReachable adj u₀ := fun ⟨z, _, c, hc⟩ =>
    hnoneg (hasNegCycle_iff.2 ⟨z, c, hc⟩)
  obtain ⟨p', hp'nd, hp'le⟩ := exists_nodup_walk_le hnoneg_u₀ p
  have hlen_p' : p'.length < vs.length := Walk.length_lt_of_nodup hvs p' hp'nd
  have hneg_lt : negEdgeCount (reweightWalk φ p') ≤ t := by
    have h1 := negEdgeCount_le_length (reweightWalk φ p')
    rw [length_reweightWalk] at h1
    omega
  have hd₁_le := lazyDijkstra_d₁_bound hvs hinv (reweightWalk φ p') hneg_lt
  rw [walkWeight_reweightWalk] at hd₁_le
  linarith

/-- **Correctness of Algorithm 1 (`LazyDijkstra`, `main.tex:241, 267-283`)**: whenever
`lazyDijkstra` returns `some φ'`, `φ'` is a valid potential (even on non-restricted graphs) and
equals the exact implicit-source shortest-path distance. -/
theorem lazyDijkstra_spec [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ φ' : V → ℤ} (h : lazyDijkstra adj vs φ = some φ') :
    IsValidPotential adj φ' ∧
      ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ' v : WithTop ℤ) := by
  have hinit : LazyInv adj φ 0 vs (fun v => -φ v) :=
    ⟨lazySound_init adj φ, fun _ => le_rfl, fun u hu => absurd (hvs u) hu,
     fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  exact lazyDijkstraLoop_sound hvs (impDeficit vs fun _ => 0) 0 (fun _ => 0) vs
    (fun v => -φ v) le_rfl hinit φ' h

/-- **Negative-cycle detection of Algorithm 1 (`LazyDijkstra`, `main.tex:243, 426-428`)**:
`lazyDijkstra adj vs φ` returns `none` if and only if `G` contains a negative cycle. -/
theorem lazyDijkstra_eq_none_iff [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (φ : V → ℤ) :
    lazyDijkstra adj vs φ = none ↔ HasNegCycle adj := by
  have hinit : LazyInv adj φ 0 vs (fun v => -φ v) :=
    ⟨lazySound_init adj φ, fun _ => le_rfl, fun u hu => absurd (hvs u) hu,
     fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  constructor
  · intro hnone
    by_contra hnoneg
    have hq0 : vs = [] ∨ 0 < vs.length ∧ 0 + vs.length ≤ vs.length := by
      cases vs with
      | nil => exact Or.inl rfl
      | cons _ _ => exact Or.inr ⟨Nat.succ_pos _, by omega⟩
    obtain ⟨φ', _, hsome⟩ := lazyDijkstra_bounded_run hvs
      (lazyDijkstra_q'_nil_at_length hvs hnoneg) vs.length 0 (fun _ => 0) vs (fun v => -φ v)
      hinit (fun _ => le_rfl) (by omega) hq0
    unfold lazyDijkstra at hnone
    rw [hnone] at hsome
    cases hsome
  · intro hneg
    cases hres : lazyDijkstra adj vs φ with
    | none => rfl
    | some φ' =>
      have hval := (lazyDijkstra_spec hvs hres).1
      have _ : Fintype V := Fintype.ofList vs hvs
      exact absurd hneg ((exists_validPotential_iff_not_hasNegCycle adj).1 ⟨φ', hval⟩)

/-- **Round bound in terms of `κ(G)` (`main.tex:263, 385`)**: starting from `φ = 0` on a
negative-cycle-free graph, `lazyDijkstra` terminates in at most `κ(G) + 1` outer iterations
(both `lazyDijkstraRounds` with budget `κ(G) + 1` and `lazyDijkstra` return the same valid
potential `some φ'`). -/
theorem lazyDijkstra_terminates_in_kappa_rounds [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) (hnoneg : ¬ HasNegCycle adj) :
    ∃ φ', lazyDijkstraRounds adj vs (fun _ => 0) (kappa adj + 1) (fun _ => 0) vs
        (fun _ => 0) = some φ' ∧
      lazyDijkstra adj vs (fun _ => 0) = some φ' := by
  have _ : Fintype V := Fintype.ofList vs hvs
  have hinit : LazyInv adj (fun _ => 0) 0 vs (fun _ => 0) :=
    ⟨lazySound_init adj (fun _ => 0), fun _ => le_rfl, fun u hu => absurd (hvs u) hu,
     fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  have hqnil : ∀ t imp q d, LazyInv adj (fun _ => 0) t q d → kappa adj + 1 ≤ t + 1 →
      (lazyDijkstraStep adj vs (fun _ => 0) imp q d).2.1 = [] := by
    intro t imp q d hinv ht
    dsimp only [lazyDijkstraStep]
    have hstep := lazyInv_step hvs (imp := imp) hinv
    rw [List.filter_eq_nil_iff]
    intro v _
    simp only [decide_eq_true_eq, not_lt]
    obtain ⟨u₀, p, hp⟩ := hstep.sound v
    have hle0 := hstep.le_init v
    dsimp only [lazyDijkstraStep] at hp hle0
    have hnoneg_u₀ : ¬ NegCycleReachable adj u₀ := fun ⟨z, _, c, hc⟩ =>
      hnoneg (hasNegCycle_iff.2 ⟨z, c, hc⟩)
    obtain ⟨p', hp'nd, hp'le⟩ := exists_nodup_walk_le hnoneg_u₀ p
    have hwp'_le0 : walkWeight p' ≤ 0 := by linarith
    have hkap : negEdgeCount p' ≤ kappa adj := negEdgeCount_le_kappa p' hp'nd hwp'_le0
    have hneg_rw : negEdgeCount (reweightWalk (fun _ => 0) p') = negEdgeCount p' :=
      negEdgeCount_reweightWalk_zero p'
    have hd₁_le := lazyDijkstra_d₁_bound hvs hinv (reweightWalk (fun _ => 0) p') (by omega)
    rw [walkWeight_reweightWalk] at hd₁_le
    linarith
  have hq0 : vs = [] ∨ 0 < kappa adj + 1 ∧ 0 + (kappa adj + 1) ≤ vs.length := by
    cases vs with
    | nil => exact Or.inl rfl
    | cons v₀ _ =>
      have _ : Nonempty V := ⟨v₀⟩
      obtain ⟨_, _, p, hnd, _, _⟩ := exists_simplePath_negEdgeCount_eq_kappa adj
      have hlen := Walk.length_lt_of_nodup hvs p hnd
      have hneg := negEdgeCount_le_length p
      exact Or.inr ⟨Nat.succ_pos _, by omega⟩
  simpa [lazyDijkstra] using lazyDijkstra_bounded_run hvs hqnil (kappa adj + 1) 0
    (fun _ => 0) vs (fun _ => 0) hinit (fun _ => le_rfl) (by omega) hq0

/-! ### Algorithm 3 (`Decompose`) and Algorithm 4 (`RestrictedSSSP`) (`main.tex:323-363`) -/

/-- Remove all cut edges marked by `inCut` from `adj`, yielding `G \ S` (`main.tex:340`). -/
@[expose] def removeCutEdges (adj : V → List (V × ℤ)) (inCut : V → V → ℤ → Bool) :
    V → List (V × ℤ) :=
  fun u => (adj u).filter fun e => !inCut u e.1 e.2

theorem mem_removeCutEdges_iff {adj : V → List (V × ℤ)} {inCut : V → V → ℤ → Bool}
    {u v : V} {w : ℤ} :
    (v, w) ∈ removeCutEdges adj inCut u ↔ (v, w) ∈ adj u ∧ inCut u v w = false := by
  simp [removeCutEdges]

/-- Output of a `Decompose` step (Algorithm 3, `main.tex:341`): a cut-edge predicate `inCut`
defining `S ⊆ E` and topologically sorted SCCs `comps` of `G \ S`. -/
@[ext] structure DecomposeOutput (V : Type*) where
  /-- Predicate identifying cut edges in `S`. -/
  inCut : V → V → ℤ → Bool
  /-- Topologically ordered strongly connected components `C_1, ..., C_ℓ` of `G \ S`. -/
  comps : List (List V)

/-- Computable vertex list of the radius-`r` ball `B^{dir}_{≥ 0}(v, r)` in `G^{dir}_{≥ 0}`
(`main.tex:204`), computed by Dijkstra's algorithm on `nonnegGraph (directedGraph adj vs dir)`. -/
def nonnegBallList [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (dir : Direction) (v : V) (r : ℕ) : List V :=
  let d := dijkstraSSSP (nonnegGraph (directedGraph adj vs dir)) vs v
  vs.filter fun u => decide (d u ≤ (r : WithTop ℤ))

/-- Equivalence between `nonnegBallList` and the mathematical ball `nonnegBall` (`main.tex:204`). -/
theorem mem_nonnegBallList_iff [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ x, x ∈ vs) {dir : Direction} {v u : V} {r : ℕ} :
    u ∈ nonnegBallList adj vs dir v r ↔ u ∈ nonnegBall adj vs dir v (r : ℕ∞) := by
  rw [nonnegBallList, mem_nonnegBall_iff]
  simp only [List.mem_filter, hvs u, true_and, decide_eq_true_eq]
  set g := directedGraph adj vs dir
  set d := dijkstraSSSP (nonnegGraph g) vs v u
  have hsd : IsShortestDist (nonnegGraph g) v u d :=
    dijkstraSSSP_spec hvs (fun _ _ _ h => nonneg_of_mem_nonnegGraph h) v u
  constructor
  · intro hle
    cases hd : d with
    | top => rw [hd] at hle; exact absurd hle (by simp)
    | coe a =>
      have ha : a ≤ (r : ℤ) := WithTop.coe_le_coe.1 (hd ▸ hle)
      rcases hd ▸ hsd.1 with htop | ⟨p, hp⟩
      · exact absurd htop WithTop.coe_ne_top
      · have hwt : walkWeight p = a := WithTop.coe_inj.1 hp
        have hnonneg : 0 ≤ walkWeight p := walkWeight_nonneg_of_nonnegGraph p
        exact (nonnegDist_le_walkWeight p).trans (Nat.cast_le.2 (by omega))
  · intro hle
    have hreach : Nonempty (Walk g v u) :=
      exists_walk_of_nonnegDist_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    obtain ⟨p, hp⟩ := exists_walk_nonnegDist_eq hreach
    rw [← hp, Nat.cast_le] at hle
    have hnonneg : 0 ≤ walkWeight p := walkWeight_nonneg_of_nonnegGraph p
    exact (hsd.2 (Or.inr ⟨p, rfl⟩)).trans (WithTop.coe_le_coe.2 (by omega))

/-- Estimated set of light vertices `L` from a sample list `samples` and radius `r` in opposite
direction `dir.flip`: vertices marked strictly fewer than `3/5` of `k = samples.length` times
(`main.tex:329-334`). -/
noncomputable def lightVertices [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (dir : Direction) (samples : List V) (r : ℕ∞) : Set V :=
  {u : V | 5 * (samples.filter fun v =>
      @decide (u ∈ nonnegBall adj vs dir.flip v r) (Classical.propDecidable _)).length <
      3 * samples.length}

/-- Computable estimated list of light vertices `L` from `samples` and integer radius `r` in
opposite direction `dir.flip` (`main.tex:329-334`). -/
def lightVerticesList [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (dir : Direction) (samples : List V) (r : ℕ) : List V :=
  vs.filter fun u =>
    decide (5 * (samples.filter fun v => decide (u ∈ nonnegBallList adj vs dir.flip v r)).length <
      3 * samples.length)

/-- Equivalence between `lightVerticesList` and `lightVertices` (`main.tex:329-334`). -/
theorem mem_lightVerticesList_iff [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ x, x ∈ vs) {dir : Direction} {samples : List V} {r : ℕ} {u : V} :
    u ∈ lightVerticesList adj vs dir samples r ↔ u ∈ lightVertices adj vs dir samples (r : ℕ∞) := by
  unfold lightVerticesList lightVertices
  simp only [List.mem_filter, hvs u, true_and, decide_eq_true_eq]
  have hfilt : (samples.filter fun v => decide (u ∈ nonnegBallList adj vs dir.flip v r)) =
      (samples.filter fun v =>
        @decide (u ∈ nonnegBall adj vs dir.flip v (r : ℕ∞)) (Classical.propDecidable _)) := by
    congr 1; funext v
    exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; exact mem_nonnegBallList_iff hvs)
  rw [hfilt]; rfl

/-- Induced subgraph adjacency list on `rem : List V` (`G[rem]`, `main.tex:200, 337`). -/
@[expose] def restrictAdj [DecidableEq V] (adj : V → List (V × ℤ)) (rem : List V) :
    V → List (V × ℤ) :=
  fun u => if u ∈ rem then (adj u).filter fun e => decide (e.1 ∈ rem) else []

/-- Boundary edge predicate `∂B` in direction `dir` (`main.tex:205, 337`): edges leaving `b`
in `G^{dir}` (from `b` to outside `b` when `dir = outDir`, or from outside `b` to `b` when
`dir = inDir`). -/
@[expose] def dirBoundaryPred [DecidableEq V] (dir : Direction) (b : List V) :
    V → V → ℤ → Bool :=
  match dir with
  | .outDir => fun u v _ => decide (u ∈ b ∧ v ∉ b)
  | .inDir => fun u v _ => decide (v ∈ b ∧ u ∉ b)

/-- `while there is a v ∈ L do` ball-peeling loop of **Algorithm 3 (`Decompose`,
`main.tex:335-338`)**: picks `v ∈ L`, carves `B = B^{dir}_{≥ 0}(v, r)` in the current graph
`G[rem]`, adds `∂B` (in `G[rem]`) to the cut `inCut`, and removes `B` from both `L` and `G`. -/
def decomposePeelLoop [DecidableEq V] (adj : V → List (V × ℤ)) (dir : Direction)
    (radii : List V → V → ℕ) :
    List V → List V → (V → V → ℤ → Bool) → List V × (V → V → ℤ → Bool)
  | rem, [], inCut => (rem, inCut)
  | rem, v :: rest, inCut =>
    let adjRem := restrictAdj adj rem
    let b := nonnegBallList adjRem rem dir v (radii rem v)
    let inCut' := fun u x w =>
      inCut u x w || (decide (u ∈ rem ∧ x ∈ rem) && dirBoundaryPred dir b u x w)
    let rem' := rem.filter fun x => decide (x ∉ b)
    let light' := rest.filter fun x => decide (x ∉ b)
    decomposePeelLoop adj dir radii rem' light' inCut'
termination_by _ light _ => light.length
decreasing_by
  rw [List.length_cons, Nat.lt_succ_iff, List.length_unattach]
  exact (List.length_filter_le _ _).trans_eq List.length_attach

/-- Single direction pass (`for dir ∈ {in, out}`, `main.tex:328-339`) of Algorithm 3
(`Decompose`): estimates light vertices `L` via `samples dir rem` at radius `⌊κ / 4⌋` in
opposite direction `dir.flip`, then peels balls in direction `dir` via `decomposePeelLoop`. -/
def decomposeDirPass [DecidableEq V] (adj : V → List (V × ℤ)) (κ : ℕ)
    (samples : Direction → List V → List V) (radii : Direction → List V → V → ℕ)
    (dir : Direction) (rem : List V) (inCut : V → V → ℤ → Bool) :
    List V × (V → V → ℤ → Bool) :=
  let adjRem := restrictAdj adj rem
  let light := lightVerticesList adjRem rem dir (samples dir rem) (κ / 4)
  decomposePeelLoop adj dir (radii dir) rem light inCut

/-- **Algorithm 3 (`Decompose`, `main.tex:323-344`)**: executes the two-direction pass
(`inDir` then `outDir`) estimating light vertices via `lightVerticesList` (with radius `⌊κ / 4⌋`)
and peeling balls with radii given by `radii`, collecting boundary edges into `S` and running
Kosaraju's SCC algorithm `sccs` on `G \ S`. -/
def decomposeWithRadii [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (κ : ℕ)
    (samples : Direction → List V → List V) (radii : Direction → List V → V → ℕ) :
    DecomposeOutput V :=
  let (rem₁, inCut₁) := decomposeDirPass adj κ samples radii .inDir vs (fun _ _ _ => false)
  let (_, inCut₂) := decomposeDirPass adj κ samples radii .outDir rem₁ inCut₁
  let adj' := removeCutEdges adj inCut₂
  ⟨inCut₂, sccs (unweightedAdj adj') vs⟩

/-- **Structural invariant of Algorithm 3 (`Decompose`, `main.tex:340-341`)**: for any sample
and radius realization, `decomposeWithRadii` returns a valid topological SCC condensation of
`G \ S`. -/
theorem decomposeWithRadii_spec [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (κ : ℕ)
    (samples : Direction → List V → List V) (radii : Direction → List V → V → ℕ) :
    let out := decomposeWithRadii adj vs κ samples radii
    IsSCCCondensation (unweightedAdj (removeCutEdges adj out.inCut)) out.comps :=
  isSCCCondensation_sccs hvs

/-- Ball-boundary condensation helper: cuts out-boundaries of an explicit list of balls `balls`
and runs Kosaraju's SCC algorithm on `G \ S`. -/
def decomposeFromBalls [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (balls : List (List V)) : DecomposeOutput V :=
  let inCut : V → V → ℤ → Bool :=
    fun u v _ => balls.any fun b => decide (u ∈ b ∧ v ∉ b)
  let adj' := removeCutEdges adj inCut
  ⟨inCut, sccs (unweightedAdj adj') vs⟩

/-- Structural SCC-condensation invariant for `decomposeFromBalls`. -/
theorem decomposeFromBalls_spec [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (balls : List (List V)) :
    let out := decomposeFromBalls adj vs balls
    IsSCCCondensation (unweightedAdj (removeCutEdges adj out.inCut)) out.comps :=
  isSCCCondensation_sccs hvs

/-- A nodup list whose elements all lie in `vs` has length at most `vs.length`. -/
private theorem nodup_length_le_of_subset {c vs : List V}
    (hnd : c.Nodup) (hsub : ∀ v ∈ c, v ∈ vs) : c.length ≤ vs.length :=
  (hnd.subperm hsub).length_le

/-- Every component of a nodup-flattened list is itself nodup. -/
private theorem nodup_of_mem_flatten_nodup {comps : List (List V)}
    (hnd : comps.flatten.Nodup) {c : List V} (hc : c ∈ comps) : c.Nodup := by
  induction comps with
  | nil => simp at hc
  | cons a rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.1 hc with rfl | hrest
    · exact hnd.1
    · exact ih hnd.2.1 hrest

/-- Every component in `comps.attach` stays strictly within `vs.length + κ` under the progress
rule `l:progress` (`main.tex:355`) when `κ > 2`. -/
private theorem progress_measure_lt {c vs : List V} {κ : ℕ}
    (hκ : ¬ κ ≤ 2) (hnd : c.Nodup) (hsub : ∀ v ∈ c, v ∈ vs) :
    let κ' := if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ
    c.attach.length + κ' < vs.length + κ := by
  have hle : c.length ≤ vs.length := nodup_length_le_of_subset hnd hsub
  rw [List.length_attach]
  dsimp only
  split_ifs with hbig <;> omega

/-- Run recursive `RestrictedSSSP` over a list of components `cs`, threading the updated
potential `φ` and aborting with `none` if any component contains a negative cycle
(`main.tex:354-357`). -/
private def runComponents {V : Type u} [DecidableEq V]
    (solveComp : (c : List V) → (hc : c.Nodup) → (φ : V → ℤ) → Option ({v : V // v ∈ c} → ℤ)) :
    (cs : List (List V)) → (hnd : ∀ c ∈ cs, c.Nodup) → (φ : V → ℤ) → Option (V → ℤ)
  | [], _, φ => some φ
  | c :: rest, hnd, φ =>
    match solveComp c (hnd c List.mem_cons_self) φ with
    | none => none
    | some φC =>
      let φ' : V → ℤ := fun v => if hv : v ∈ c then φC ⟨v, hv⟩ else φ v
      runComponents solveComp rest (fun c' hc' => hnd c' (List.mem_cons_of_mem c hc')) φ'

/-- **Algorithm 4 (`RestrictedSSSP`, `main.tex:346-363`, generalized with base-case predicate from
Section 3.1, `main.tex:420`)**:
1. Base case (`κ ≤ 2` or `extraBase vs.length κ`): invoke `LazyDijkstra(G, φ)`.
2. Call `Decompose(G, κ)` (`decomposeWithRadii`) using `drawSamples` and `drawRadius` to obtain
   cut `S` and topological SCCs `C_1, ..., C_ℓ` of `G \ S`.
3. Recurse on each `G[C_i]` with `κ_i = κ / 2` if `|C_i| ≥ (3/4)|G|` else `κ` (`l:progress`).
4. Call `FixDAGEdges(G \ S, C_1, ..., C_ℓ, φ)` to make all edges of `G \ S` non-negative.
5. Call `LazyDijkstra(G, φ)` to make all edges of `G` (including `S`) non-negative or detect a
   negative cycle (`l:lazy_dijkstra_call`). -/
def restrictedSSSP {V : Type u} [DecidableEq V]
    (drawSamples : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → Direction → List W → List W)
    (drawRadius : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → Direction → List W → W → ℕ)
    (extraBase : ℕ → ℕ → Bool := fun _ _ => false)
    (adj : V → List (V × ℤ)) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (φ : V → ℤ) (κ : ℕ) : Option (V → ℤ) :=
  if hbase : κ ≤ 2 ∨ extraBase vs.length κ = true then
    lazyDijkstra adj vs φ
  else
    let out := decomposeWithRadii adj vs κ (drawSamples adj vs κ) (drawRadius adj vs κ)
    let hcond : IsSCCCondensation (unweightedAdj (removeCutEdges adj out.inCut)) out.comps :=
      decomposeWithRadii_spec hvs κ (drawSamples adj vs κ) (drawRadius adj vs κ)
    let hκ : ¬ κ ≤ 2 := fun h => hbase (Or.inl h)
    let solveComp : (c : List V) → (hc : c.Nodup) → (φ : V → ℤ) → Option ({v : V // v ∈ c} → ℤ) :=
      fun c hc φcur =>
        let κ' := if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ
        have _hterm : c.attach.length + κ' < vs.length + κ :=
          progress_measure_lt hκ hc (fun v _ => hvs v)
        restrictedSSSP drawSamples drawRadius extraBase
          (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
          (fun x => φcur x.1) κ'
    match runComponents solveComp out.comps
        (fun c hc => nodup_of_mem_flatten_nodup hcond.nodup_flatten hc) φ with
    | none => none
    | some φ₁ =>
      let adj' := removeCutEdges adj out.inCut
      let φ₂ := fixDAGEdges adj' vs out.comps φ₁
      lazyDijkstra adj vs φ₂
termination_by vs.length + κ
decreasing_by simpa [List.length_attach, κ'] using _hterm

/-- If an induced subgraph `G[C]` contains a negative cycle, then so does `G`. -/
theorem hasNegCycle_of_inducedSubgraph {adj : V → List (V × ℤ)} {C : Set V}
    [DecidablePred (· ∈ C)] (h : HasNegCycle (inducedSubgraph adj C)) :
    HasNegCycle adj := by
  obtain ⟨v, c, hc⟩ := hasNegCycle_iff.1 h
  refine hasNegCycle_iff.2 ⟨v.1, liftInducedWalk c, ?_⟩
  rwa [walkWeight_liftInducedWalk]

/-- Disjointness between head `c` and elements of `rest` from `nodup_flatten`. -/
private theorem disjoint_of_nodup_flatten {c : List V} {rest : List (List V)}
    (hnd : (c :: rest).flatten.Nodup) {c' : List V} (hc' : c' ∈ rest) {v : V}
    (hv : v ∈ c) : v ∉ c' := by
  rw [List.flatten_cons, List.nodup_append] at hnd
  intro hv'
  exact hnd.2.2 v hv v (List.mem_flatten.2 ⟨c', hc', hv'⟩) rfl

/-- Stage-1 invariant of `runComponents`: if every component solver returns a valid potential on
`G[C_i]` (and returns `none` iff `G[C_i]` has a negative cycle), then `runComponents` either
detects a negative cycle in `G` or produces a potential making all edges within every `C_i`
non-negative (`main.tex:354-357`). -/
private theorem runComponents_spec {V : Type u} [DecidableEq V]
    {adj : V → List (V × ℤ)}
    {solveComp : (c : List V) → (hc : c.Nodup) → (φ : V → ℤ) → Option ({v : V // v ∈ c} → ℤ)}
    (hsolve_none : ∀ c hc φ, solveComp c hc φ = none ↔
      HasNegCycle (inducedSubgraph adj {v : V | v ∈ c}))
    (hsolve_some : ∀ c hc φ φC, solveComp c hc φ = some φC →
      IsValidPotential (inducedSubgraph adj {v : V | v ∈ c}) φC) :
    ∀ (cs : List (List V)) (hflat : cs.flatten.Nodup) (φ : V → ℤ),
      (runComponents solveComp cs (fun _ hc => nodup_of_mem_flatten_nodup hflat hc) φ = none ↔
        ∃ c ∈ cs, HasNegCycle (inducedSubgraph adj {v : V | v ∈ c})) ∧
      (∀ φ₁, runComponents solveComp cs (fun _ hc => nodup_of_mem_flatten_nodup hflat hc) φ =
          some φ₁ →
        ∀ c ∈ cs, ∀ u v w, u ∈ c → v ∈ c → (v, w) ∈ adj u → 0 ≤ w + φ₁ u - φ₁ v)
  | [], _, φ => by
    simp [runComponents]
  | c :: rest, hflat, φ => by
    have hnd_c : c.Nodup := nodup_of_mem_flatten_nodup hflat List.mem_cons_self
    have hflat_rest : rest.flatten.Nodup := by
      rw [List.flatten_cons, List.nodup_append] at hflat
      exact hflat.2.1
    cases hres : solveComp c hnd_c φ with
    | none =>
      have hneg_c : HasNegCycle (inducedSubgraph adj {v : V | v ∈ c}) :=
        (hsolve_none c hnd_c φ).1 hres
      constructor
      · simp only [runComponents, hres, true_iff]
        exact ⟨c, List.mem_cons_self, hneg_c⟩
      · intro φ₁ h
        simp [runComponents, hres] at h
    | some φC =>
      have hval_c := hsolve_some c hnd_c φ φC hres
      have hnoneg_c : ¬ HasNegCycle (inducedSubgraph adj {v : V | v ∈ c}) := by
        intro hneg
        have hnone := (hsolve_none c hnd_c φ).2 hneg
        rw [hres] at hnone
        cases hnone
      let φ' : V → ℤ := fun v => if hv : v ∈ c then φC ⟨v, hv⟩ else φ v
      have ih := runComponents_spec hsolve_none hsolve_some rest hflat_rest φ'
      -- Running `runComponents` over `rest` does not modify values on `c` (disjointness).
      have hpres_c : ∀ (ds : List (List V)) (hds : ∀ d ∈ ds, d.Nodup) (ψ : V → ℤ) (ψ' : V → ℤ),
          (∀ d ∈ ds, ∀ v ∈ c, v ∉ d) →
          runComponents solveComp ds hds ψ = some ψ' → ∀ v ∈ c, ψ' v = ψ v := by
        intro ds
        induction ds with
        | nil =>
          intro _ ψ ψ' _ h v _
          simp only [runComponents, Option.some.injEq] at h
          rw [← h]
        | cons d ds' ihds =>
          intro hds ψ ψ' hdisj h v hv
          unfold runComponents at h
          cases hd : solveComp d (hds d List.mem_cons_self) ψ with
          | none => simp [hd] at h
          | some φD =>
            simp only [hd] at h
            have hstep := ihds (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
              (fun x => if hx : x ∈ d then φD ⟨x, hx⟩ else ψ x) ψ'
              (fun d' hd' x hx => hdisj d' (List.mem_cons_of_mem d hd') x hx) h v hv
            have hv_not_d : v ∉ d := hdisj d List.mem_cons_self v hv
            simpa [hv_not_d] using hstep
      constructor
      · simp only [runComponents, hres]
        rw [ih.1]
        constructor
        · rintro ⟨d, hd, hneg⟩
          exact ⟨d, List.mem_cons_of_mem c hd, hneg⟩
        · rintro ⟨d, hd, hneg⟩
          rcases List.mem_cons.1 hd with rfl | hd'
          · exact absurd hneg hnoneg_c
          · exact ⟨d, hd', hneg⟩
      · intro φ₁ h d hd u v w hu hv huv
        simp only [runComponents, hres] at h
        rcases List.mem_cons.1 hd with rfl | hd'
        · have hu_eq := hpres_c rest _ φ' φ₁
            (fun d' hd' x hx => disjoint_of_nodup_flatten hflat hd' hx) h u hu
          have hv_eq := hpres_c rest _ φ' φ₁
            (fun d' hd' x hx => disjoint_of_nodup_flatten hflat hd' hx) h v hv
          rw [hu_eq, hv_eq]
          simp only [φ', hu, hv, ↓reduceDIte]
          exact isValidPotential_iff.1 hval_c ⟨u, hu⟩ ⟨v, hv⟩ w
            (mem_inducedSubgraph_iff.2 huv)
        · exact ih.2 φ₁ h d hd' u v w hu hv huv

/-- **Main correctness & negative-cycle detection theorem for Algorithm 4 (`RestrictedSSSP`,
`main.tex:241-243, 346-363`)**: for any sample/radius realization strategy and optional base-case
threshold, `restrictedSSSP` terminates and:
1. returns `none` iff `G` contains a negative cycle;
2. whenever it returns `some φ'`, `φ'` is a valid potential for `G` equal to the exact
   implicit-source shortest-path distances — even when `G` is not restricted (`main.tex:241`). -/
theorem restrictedSSSP_spec_full {V : Type u} [DecidableEq V]
    (drawSamples : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → Direction → List W → List W)
    (drawRadius : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → Direction → List W → W → ℕ)
    (extraBase : ℕ → ℕ → Bool := fun _ _ => false)
    (adj : V → List (V × ℤ)) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (φ : V → ℤ) (κ : ℕ) :
    (restrictedSSSP drawSamples drawRadius extraBase adj vs hvs φ κ = none ↔ HasNegCycle adj) ∧
    (∀ φ', restrictedSSSP drawSamples drawRadius extraBase adj vs hvs φ κ = some φ' →
      IsValidPotential adj φ' ∧
        ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ' v : WithTop ℤ)) := by
  rw [restrictedSSSP]
  split_ifs with hbase
  · exact ⟨lazyDijkstra_eq_none_iff hvs φ, fun φ' h => lazyDijkstra_spec hvs h⟩
  · set out := decomposeWithRadii adj vs κ (drawSamples adj vs κ) (drawRadius adj vs κ)
    have hcond : IsSCCCondensation (unweightedAdj (removeCutEdges adj out.inCut)) out.comps :=
      decomposeWithRadii_spec hvs κ (drawSamples adj vs κ) (drawRadius adj vs κ)
    have hκ : ¬ κ ≤ 2 := fun h => hbase (Or.inl h)
    let solveComp : (c : List V) → (hc : c.Nodup) → (φ : V → ℤ) → Option ({v : V // v ∈ c} → ℤ) :=
      fun c hc φcur =>
        let κ' := if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ
        restrictedSSSP drawSamples drawRadius extraBase
          (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
          (fun x => φcur x.1) κ'
    have hsolve_none : ∀ c hc φcur, solveComp c hc φcur = none ↔
        HasNegCycle (inducedSubgraph adj {v : V | v ∈ c}) := fun c hc φcur => by
      have _hterm := progress_measure_lt (κ := κ) hκ hc (fun v _ => hvs v)
      exact (restrictedSSSP_spec_full drawSamples drawRadius extraBase
        (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
        (fun x => φcur x.1) (if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ)).1
    have hsolve_some : ∀ c hc φcur φC, solveComp c hc φcur = some φC →
        IsValidPotential (inducedSubgraph adj {v : V | v ∈ c}) φC := fun c hc φcur φC h => by
      have _hterm := progress_measure_lt (κ := κ) hκ hc (fun v _ => hvs v)
      exact ((restrictedSSSP_spec_full drawSamples drawRadius extraBase
        (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
        (fun x => φcur x.1) (if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ)).2 φC h).1
    have hrun := runComponents_spec hsolve_none hsolve_some out.comps hcond.nodup_flatten φ
    cases hrc : runComponents solveComp out.comps
        (fun _ hc => nodup_of_mem_flatten_nodup hcond.nodup_flatten hc) φ with
    | none =>
      obtain ⟨c, _, hneg_c⟩ := hrun.1.1 hrc
      have hneg := hasNegCycle_of_inducedSubgraph hneg_c
      dsimp only
      rw [show runComponents _ out.comps _ φ = none from hrc]
      exact ⟨by simp [hneg], fun φ' h => by cases h⟩
    | some φ₁ =>
      dsimp only
      rw [show runComponents _ out.comps _ φ = some φ₁ from hrc]
      exact ⟨lazyDijkstra_eq_none_iff hvs _, fun φ' h => lazyDijkstra_spec hvs h⟩
termination_by vs.length + κ
decreasing_by all_goals simpa [List.length_attach] using _hterm

/-- Stage-2 invariant of Algorithm 4 (`main.tex:358`): after recursively obtaining valid
potentials on every SCC `C_i` of `G \ S`, `FixDAGEdges` yields a valid potential on all of
`G \ S`. -/
theorem fixDAGEdges_after_recursive_sccs [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) (inCut : V → V → ℤ → Bool) {comps : List (List V)}
    (hcond : IsSCCCondensation (unweightedAdj (removeCutEdges adj inCut)) comps) {φ₁ : V → ℤ}
    (hintra : ∀ c ∈ comps, ∀ u v w, u ∈ c → v ∈ c → (v, w) ∈ adj u → 0 ≤ w + φ₁ u - φ₁ v) :
    IsValidPotential (removeCutEdges adj inCut)
      (fixDAGEdges (removeCutEdges adj inCut) vs comps φ₁) := by
  refine fixDAGEdges_isValidPotential hvs hcond fun u v w huv hsc => ?_
  obtain ⟨c, hc, hu, hv⟩ := (hcond.same_comp_iff u v).2 hsc
  exact hintra c hc u v w hu hv (mem_removeCutEdges_iff.1 huv).1

/-- `restrictedSSSP` returns `none` iff `G` contains a negative cycle (`main.tex:243`). -/
theorem restrictedSSSP_eq_none_iff {V : Type u} [DecidableEq V]
    (drawSamples : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → Direction → List W → List W)
    (drawRadius : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → Direction → List W → W → ℕ)
    (extraBase : ℕ → ℕ → Bool := fun _ _ => false)
    (adj : V → List (V × ℤ)) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (φ : V → ℤ) (κ : ℕ) :
    restrictedSSSP drawSamples drawRadius extraBase adj vs hvs φ κ = none ↔ HasNegCycle adj :=
  (restrictedSSSP_spec_full drawSamples drawRadius extraBase adj vs hvs φ κ).1

/-- Whenever `restrictedSSSP` returns `some φ'`, `φ'` is a valid potential for `G` equal to the
exact implicit-source shortest-path distances (`main.tex:241, 346-363`). -/
theorem restrictedSSSP_spec {V : Type u} [DecidableEq V]
    (drawSamples : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → Direction → List W → List W)
    (drawRadius : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → Direction → List W → W → ℕ)
    (extraBase : ℕ → ℕ → Bool := fun _ _ => false)
    (adj : V → List (V × ℤ)) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (φ : V → ℤ) (κ : ℕ) {φ' : V → ℤ}
    (h : restrictedSSSP drawSamples drawRadius extraBase adj vs hvs φ κ = some φ') :
    IsValidPotential adj φ' ∧
      ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ' v : WithTop ℤ) :=
  (restrictedSSSP_spec_full drawSamples drawRadius extraBase adj vs hvs φ κ).2 φ' h

end Papers.arxiv_2502_11999
