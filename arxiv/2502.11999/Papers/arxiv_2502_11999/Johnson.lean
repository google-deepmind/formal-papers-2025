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

public import Papers.arxiv_2502_11999.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Johnson's Trick, Implicit Super-Source Potentials, and Restricted Graphs

Formalization of Sections 2.1, 2.2, and 2.3 (implicit super-source) of *Algorithm Engineering of
SSSP With Negative Edge Weights* (`arXiv:2502.11999`, `main.tex:209-256`), built directly on
`Cslib.Algorithms.Lean.BellmanFord`.

## Main results

* `Papers.arxiv_2502_11999.reweight_preserves_walk_le`: Johnson's Trick Fact 2
  (`main.tex:217`) — potential reweighting preserves the ordering of walk weights and shortest
  paths.
* `Papers.arxiv_2502_11999.isShortestDist_reweight_iff`, `reconstruct_shortestDist`: Johnson's
  Trick Fact 3 (`main.tex:218`) — reconstructing original shortest-path distances from
  `φ`-reweighted distances.
* `Papers.arxiv_2502_11999.superSourceAdj`, `implicitSourcePotential`,
  `implicitSourcePotential_spec`: shortest-path distances from the implicit super-source form a
  valid potential (`main.tex:253-255`).
* `Papers.arxiv_2502_11999.exists_validPotential_iff_not_hasNegCycle`: Johnson's Trick Fact 1
  (`main.tex:216`) — a valid potential exists iff the graph contains no negative cycle.
* `Papers.arxiv_2502_11999.solveSSSPNeg`, `solveSSSPNeg_spec`: complete SSSP-with-negative-
  weights solver satisfying `IsSSSPNegResult` (`main.tex:209-220`).
* `Papers.arxiv_2502_11999.hasMinCycleMeanGeOne_iff_closedWalk`, `IsRestricted.noNegCycle`:
  equivalence between simple-cycle minimum mean `≥ 1` and closed-walk weight `≥ length`, implying
  every restricted graph is free of negative cycles (`main.tex:224-230`).
-/

public section

namespace Papers.arxiv_2502_11999

open Cslib.Algorithms.Lean.BellmanFord

variable {V : Type*}

/-! ### Johnson's Trick: shortest-path preservation and distance reconstruction -/

/-- Closed walk weights are invariant under potential reweighting. -/
theorem walkWeight_reweightWalk_closed {adj : V → List (V × ℤ)} {u : V}
    (c : Walk adj u u) (φ : V → ℤ) :
    walkWeight (reweightWalk φ c) = walkWeight c := by
  rw [walkWeight_reweightWalk]
  linarith

/-- **Johnson's Trick (Fact 2, `main.tex:217`)**: potential reweighting preserves the weight
comparison between any two walks sharing the same endpoints. -/
theorem reweight_preserves_walk_le {adj : V → List (V × ℤ)} {u v : V} (φ : V → ℤ)
    (p q : Walk adj u v) :
    walkWeight (reweightWalk φ p) ≤ walkWeight (reweightWalk φ q) ↔
      walkWeight p ≤ walkWeight q := by
  rw [walkWeight_reweightWalk, walkWeight_reweightWalk]
  omega

/-- Reweighting by a potential preserves whether a graph contains a negative cycle. -/
theorem hasNegCycle_reweight_iff {adj : V → List (V × ℤ)} (φ : V → ℤ) :
    HasNegCycle (reweight adj φ) ↔ HasNegCycle adj := by
  rw [hasNegCycle_iff, hasNegCycle_iff]
  constructor
  · rintro ⟨v, c, hc⟩
    obtain ⟨q, _, hq⟩ := exists_walk_of_reweight c
    exact ⟨v, q, by linarith⟩
  · rintro ⟨v, c, hc⟩
    exact ⟨v, reweightWalk φ c, by rwa [walkWeight_reweightWalk_closed]⟩

/-- Shift a `WithTop ℤ` distance by an integer offset `δ`, fixing `⊤`. -/
@[expose] def shiftDist (δ : ℤ) : WithTop ℤ → WithTop ℤ
  | ⊤ => ⊤
  | (a : ℤ) => ((a + δ : ℤ) : WithTop ℤ)

@[simp] theorem shiftDist_top (δ : ℤ) : shiftDist δ ⊤ = ⊤ :=
  rfl

@[simp] theorem shiftDist_coe (δ a : ℤ) :
    shiftDist δ (a : WithTop ℤ) = ((a + δ : ℤ) : WithTop ℤ) :=
  rfl

theorem shiftDist_le_iff (δ : ℤ) (x y : WithTop ℤ) :
    shiftDist δ x ≤ shiftDist δ y ↔ x ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe b => simp
  | coe a =>
    cases y with
    | top => simp
    | coe b =>
      simp only [shiftDist_coe, WithTop.coe_le_coe]
      omega

theorem shiftDist_cancel (δ : ℤ) (x : WithTop ℤ) :
    shiftDist (-δ) (shiftDist δ x) = x := by
  cases x with
  | top => rfl
  | coe a =>
    simp only [shiftDist_coe, WithTop.coe_eq_coe]
    omega

/-- **Johnson's Trick (Fact 3, `main.tex:218`)**: `d` is the shortest-path distance from `s` to `v`
in `G` iff `shiftDist (φ s - φ v) d` is the shortest-path distance in the reweighted graph
`G_φ`. -/
theorem isShortestDist_reweight_iff {adj : V → List (V × ℤ)} (φ : V → ℤ) (s v : V)
    (d : WithTop ℤ) :
    IsShortestDist (reweight adj φ) s v (shiftDist (φ s - φ v) d) ↔
      IsShortestDist adj s v d := by
  constructor
  · rintro ⟨hmem, hlb⟩
    refine ⟨?_, ?_⟩
    · rcases hmem with htop | ⟨p, hp⟩
      · left
        cases d with
        | top => rfl
        | coe a => simp at htop
      · right
        obtain ⟨q, _, hqw⟩ := exists_walk_of_reweight p
        refine ⟨q, ?_⟩
        cases d with
        | top => simp at hp
        | coe a =>
          dsimp only at hp
          simp only [shiftDist_coe, WithTop.coe_eq_coe] at hp
          have : walkWeight q = a := by linarith
          simp [this]
    · rintro x (rfl | ⟨p, rfl⟩)
      · exact le_top
      · have hle : shiftDist (φ s - φ v) d ≤
            ((walkWeight (reweightWalk φ p) : ℤ) : WithTop ℤ) :=
          hlb (Or.inr ⟨reweightWalk φ p, rfl⟩)
        rw [walkWeight_reweightWalk] at hle
        have hle' : shiftDist (φ s - φ v) d ≤
            shiftDist (φ s - φ v) ((walkWeight p : ℤ) : WithTop ℤ) := by
          simpa [shiftDist_coe, add_sub_assoc] using hle
        exact (shiftDist_le_iff _ _ _).1 hle'
  · rintro ⟨hmem, hlb⟩
    refine ⟨?_, ?_⟩
    · rcases hmem with htop | ⟨p, hp⟩
      · left
        rw [htop]
        rfl
      · right
        refine ⟨reweightWalk φ p, ?_⟩
        dsimp only at hp ⊢
        rw [walkWeight_reweightWalk, ← hp]
        simp [shiftDist_coe, add_sub_assoc]
    · rintro x (rfl | ⟨p, rfl⟩)
      · exact le_top
      · obtain ⟨q, _, hqw⟩ := exists_walk_of_reweight p
        have hle : d ≤ ((walkWeight q : ℤ) : WithTop ℤ) := hlb (Or.inr ⟨q, rfl⟩)
        have hle' := (shiftDist_le_iff (φ s - φ v) d _).2 hle
        simpa [shiftDist_coe, hqw, add_sub_assoc] using hle'

/-- Explicit distance reconstruction from `φ`-reweighted shortest-path distances (`main.tex:218`):
if `dφ` is the shortest-path distance from `s` to `v` in `G_φ`, then `shiftDist (φ v - φ s) dφ`
is the original shortest-path distance in `G`. -/
theorem reconstruct_shortestDist {adj : V → List (V × ℤ)} (φ : V → ℤ) {s v : V}
    {dφ : WithTop ℤ} (h : IsShortestDist (reweight adj φ) s v dφ) :
    IsShortestDist adj s v (shiftDist (φ v - φ s) dφ) := by
  rw [← isShortestDist_reweight_iff φ s v]
  have hcancel : shiftDist (φ s - φ v) (shiftDist (φ v - φ s) dφ) = dφ := by
    have heq : φ s - φ v = -(φ v - φ s) := by omega
    rw [heq, shiftDist_cancel]
  rwa [hcancel]

/-! ### Implicit super-source and existence of valid potentials (Fact 1) -/

/-- Augment `G` with an explicit super-source `none : Option V` connected by zero-weight edges to
every vertex `some v` for `v ∈ vs` (`main.tex:253-255`). -/
@[expose] def superSourceAdj (adj : V → List (V × ℤ)) (vs : List V) :
    Option V → List (Option V × ℤ)
  | none => vs.map fun v => (some v, 0)
  | some u => (adj u).map fun e => (some e.1, e.2)

/-- Every edge out of `none` in the super-source graph goes to `some v` with weight `0` for
`v ∈ vs`. -/
theorem mem_superSourceAdj_none_iff {adj : V → List (V × ℤ)} {vs : List V}
    {x : Option V} {w : ℤ} :
    (x, w) ∈ superSourceAdj adj vs none ↔ ∃ v ∈ vs, x = some v ∧ w = 0 := by
  simp only [superSourceAdj, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    exact ⟨v, hv, rfl, rfl⟩
  · rintro ⟨v, hv, rfl, rfl⟩
    exact ⟨v, hv, rfl, rfl⟩

/-- No edge in the super-source graph enters `none`. -/
theorem not_mem_superSourceAdj_none {adj : V → List (V × ℤ)} {vs : List V}
    (x : Option V) (w : ℤ) : (none, w) ∉ superSourceAdj adj vs x := by
  cases x with
  | none => simp [superSourceAdj]
  | some u => simp [superSourceAdj]

/-- Every edge out of `some u` in the super-source graph lands at `some v` with an edge of `G`. -/
theorem mem_superSourceAdj_some_iff {adj : V → List (V × ℤ)} {vs : List V}
    {u : V} {x : Option V} {w : ℤ} :
    (x, w) ∈ superSourceAdj adj vs (some u) ↔ ∃ v : V, x = some v ∧ (v, w) ∈ adj u := by
  simp only [superSourceAdj, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v, w'⟩, hv, rfl, rfl⟩
    exact ⟨v, rfl, hv⟩
  · rintro ⟨v, rfl, hv⟩
    exact ⟨(v, w), hv, rfl, rfl⟩

/-- Lift a walk in `G` to a walk in the super-source graph. -/
def liftSuperWalk {adj : V → List (V × ℤ)} {vs : List V} {u : V} :
    {v : V} → Walk adj u v → Walk (superSourceAdj adj vs) (some u) (some v)
  | _, .nil => .nil
  | _, .cons q e =>
    Walk.snoc (liftSuperWalk q) (mem_superSourceAdj_some_iff.2 ⟨_, rfl, e.2⟩)

@[simp] theorem liftSuperWalk_nil {adj : V → List (V × ℤ)} {vs : List V} {u : V} :
    liftSuperWalk (vs := vs) (Quiver.Path.nil : Walk adj u u) = .nil := by
  rfl

@[simp] theorem liftSuperWalk_snoc {adj : V → List (V × ℤ)} {vs : List V} {u v x : V}
    (p : Walk adj u v) {w : ℤ} (h : (x, w) ∈ adj v) :
    liftSuperWalk (vs := vs) (Walk.snoc p h) =
      Walk.snoc (liftSuperWalk (vs := vs) p) (mem_superSourceAdj_some_iff.2 ⟨x, rfl, h⟩) := by
  rfl

@[simp] theorem walkWeight_liftSuperWalk {adj : V → List (V × ℤ)} {vs : List V} {u v : V}
    (p : Walk adj u v) : walkWeight (liftSuperWalk (vs := vs) p) = walkWeight p := by
  induction p using Walk.induction with
  | nil => simp
  | snoc q h ih =>
    rw [liftSuperWalk_snoc, walkWeight_snoc, walkWeight_snoc, ih]

/-- A walk in the super-source graph starting at `some u` stays in `some _` and projects to a walk
in `G` of identical weight. -/
private theorem projectSuperWalk {adj : V → List (V × ℤ)} {vs : List V} {u : V} :
    ∀ {x : Option V} (p : Walk (superSourceAdj adj vs) (some u) x),
      ∃ (v : V), x = some v ∧ ∃ (q : Walk adj u v), walkWeight q = walkWeight p := by
  intro x p
  induction p using Walk.induction with
  | nil => exact ⟨u, rfl, .nil, by simp⟩
  | @snoc b c w p' h ih =>
    obtain ⟨v, rfl, q, hq⟩ := ih
    obtain ⟨v', rfl, hv'⟩ := mem_superSourceAdj_some_iff.1 h
    exact ⟨v', rfl, Walk.snoc q hv', by rw [walkWeight_snoc, walkWeight_snoc, hq]⟩

/-- Any walk from the super-source `none` to `some v` factors as a zero-weight edge `none → some u`
followed by a walk in `G` from `u` to `v` of the same weight. -/
private theorem factorSuperWalk {adj : V → List (V × ℤ)} {vs : List V} :
    ∀ {x : Option V} (p : Walk (superSourceAdj adj vs) none x),
      (x = none ∧ walkWeight p = 0) ∨
        ∃ (u v : V), x = some v ∧ u ∈ vs ∧ ∃ q : Walk adj u v, walkWeight q = walkWeight p := by
  intro x p
  induction p using Walk.induction with
  | nil => exact Or.inl ⟨rfl, by simp⟩
  | @snoc b c w p' h ih =>
    rcases ih with ⟨rfl, h0⟩ | ⟨u, v, rfl, hu, q, hq⟩
    · simp only [superSourceAdj, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨u, hu, rfl, rfl⟩ := h
      exact Or.inr ⟨u, u, rfl, hu, .nil, by rw [walkWeight_snoc, h0]; simp⟩
    · obtain ⟨v', rfl, hv'⟩ := mem_superSourceAdj_some_iff.1 h
      exact Or.inr ⟨u, v', rfl, hu, Walk.snoc q hv', by rw [walkWeight_snoc, walkWeight_snoc, hq]⟩

/-- A negative cycle is reachable from the super-source `none` iff `G` has a negative cycle. -/
theorem negCycleReachable_superSource_iff {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) :
    NegCycleReachable (superSourceAdj adj vs) none ↔ HasNegCycle adj := by
  rw [hasNegCycle_iff]
  constructor
  · rintro ⟨x, ⟨p⟩, c, hc⟩
    cases x with
    | none =>
      rcases factorSuperWalk c with ⟨_, hc0⟩ | ⟨_, _, hne, _⟩
      · omega
      · cases hne
    | some v =>
      obtain ⟨v', hv', q, hq⟩ := projectSuperWalk c
      cases hv'
      exact ⟨v, q, by linarith⟩
  · rintro ⟨v, c, hc⟩
    have h0 : (some v, (0 : ℤ)) ∈ superSourceAdj adj vs none := by
      simp [superSourceAdj, hvs v]
    refine ⟨some v, ⟨Walk.snoc .nil h0⟩, liftSuperWalk c, ?_⟩
    rwa [walkWeight_liftSuperWalk]

/-- The vertex list covering `Option V`. -/
private def superVerts (vs : List V) : List (Option V) :=
  none :: vs.map some

private theorem mem_superVerts {vs : List V} (hvs : ∀ v, v ∈ vs) (x : Option V) :
    x ∈ superVerts vs := by
  cases x with
  | none => simp [superVerts]
  | some v => simp [superVerts, hvs v]

/-- Potential function computed by Bellman–Ford from the implicit super-source (`main.tex:253-255`),
returning `none` iff `G` contains a negative cycle. -/
def implicitSourcePotential [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) :
    Option (V → ℤ) :=
  match bellmanFord (superSourceAdj adj vs) (superVerts vs) none with
  | none => none
  | some d => some fun v => (d (some v)).untopD 0

/-- `implicitSourcePotential` returns `none` iff `G` contains a negative cycle. -/
theorem implicitSourcePotential_eq_none_iff [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) :
    implicitSourcePotential adj vs = none ↔ HasNegCycle adj := by
  unfold implicitSourcePotential
  cases hbf : bellmanFord (superSourceAdj adj vs) (superVerts vs) none with
  | none =>
    simp only [true_iff]
    exact (negCycleReachable_superSource_iff hvs).1
      ((bellmanFord_eq_none_iff (mem_superVerts hvs)).1 hbf)
  | some d =>
    simp only [Option.some_ne_none, false_iff]
    intro hneg
    have hnone := (bellmanFord_eq_none_iff (mem_superVerts hvs)).2
      ((negCycleReachable_superSource_iff hvs).2 hneg)
    rw [hbf] at hnone
    cases hnone

/-- Whenever `implicitSourcePotential` returns `some φ`, `φ` is a valid potential (`main.tex:255`)
and every `φ v` is the exact shortest-path distance from the implicit super-source (`≤ 0`). -/
theorem implicitSourcePotential_spec [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) {φ : V → ℤ}
    (h : implicitSourcePotential adj vs = some φ) :
    IsValidPotential adj φ ∧
      ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ v : WithTop ℤ) := by
  unfold implicitSourcePotential at h
  cases hbf : bellmanFord (superSourceAdj adj vs) (superVerts vs) none with
  | none => simp [hbf] at h
  | some d =>
    simp only [hbf, Option.some.injEq] at h
    subst h
    have hsd : ∀ x, IsShortestDist (superSourceAdj adj vs) none x (d x) :=
      isShortestDist_of_bellmanFord_eq_some (mem_superVerts hvs) hbf
    have hfin : ∀ v : V, d (some v) = (((d (some v)).untopD 0 : ℤ) : WithTop ℤ) := by
      intro v
      have h0 : (some v, (0 : ℤ)) ∈ superSourceAdj adj vs none := by
        simp [superSourceAdj, hvs v]
      have hle : d (some v) ≤ ((0 : ℤ) : WithTop ℤ) := by
        have := (hsd (some v)).2 (Or.inr ⟨Walk.snoc .nil h0, rfl⟩)
        simpa using this
      cases hd : d (some v) with
      | top => simp [hd] at hle
      | coe a => rfl
    refine ⟨?_, fun v => ?_⟩
    · rw [isValidPotential_iff]
      intro u v w huv
      have hsd_u := hsd (some u)
      have hsd_v := hsd (some v)
      rcases hsd_u.1 with htop | ⟨p, hp⟩
      · have hne : d (some u) ≠ ⊤ := by rw [hfin u]; exact WithTop.coe_ne_top
        exact absurd htop hne
      · have hedge : (some v, w) ∈ superSourceAdj adj vs (some u) :=
          mem_superSourceAdj_some_iff.2 ⟨v, rfl, huv⟩
        have hle : d (some v) ≤ ((walkWeight (Walk.snoc p hedge) : ℤ) : WithTop ℤ) :=
          hsd_v.2 (Or.inr ⟨Walk.snoc p hedge, rfl⟩)
        dsimp only at hp
        rw [walkWeight_snoc, WithTop.coe_add, hp, hfin u, hfin v, ← WithTop.coe_add,
          WithTop.coe_le_coe] at hle
        omega
    · dsimp only
      rw [← hfin v]
      exact hsd (some v)

/-- **Johnson's Trick (Fact 1, `main.tex:216`)**: on any finite directed weighted graph `G`, a valid
potential function `φ : V → ℤ` exists if and only if `G` contains no negative cycle. -/
theorem exists_validPotential_iff_not_hasNegCycle [Finite V] (adj : V → List (V × ℤ)) :
    (∃ φ : V → ℤ, IsValidPotential adj φ) ↔ ¬ HasNegCycle adj := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨φ, hφ⟩ hneg
    obtain ⟨v, c, hc⟩ := hasNegCycle_iff.1 hneg
    have hnonneg : ∀ {a b : V} (p : Walk (reweight adj φ) a b), 0 ≤ walkWeight p := by
      intro a b p
      induction p using Walk.induction with
      | nil => simp
      | snoc q h ih =>
        rw [walkWeight_snoc]
        exact add_nonneg ih ((isValidPotential_iff_nonneg_reweight.1 hφ) _ _ _ h)
    have h0 := hnonneg (reweightWalk φ c)
    rw [walkWeight_reweightWalk_closed] at h0
    omega
  · intro hnoneg
    let vs := (Finset.univ : Finset V).toList
    have hvs : ∀ v, v ∈ vs := fun v => Finset.mem_toList.2 (Finset.mem_univ v)
    cases hpot : implicitSourcePotential adj vs with
    | none => exact absurd ((implicitSourcePotential_eq_none_iff hvs).1 hpot) hnoneg
    | some φ => exact ⟨φ, (implicitSourcePotential_spec hvs hpot).1⟩

/-! ### Dijkstra's algorithm on non-negative reweighted graphs (`main.tex:220`) -/

/-- Pick a vertex in a nonempty list `l` minimizing `d : V → WithTop ℤ`. -/
private def extractMinTop (d : V → WithTop ℤ) : (u : V) → List V → V
  | u, [] => u
  | u, v :: rest => extractMinTop d (if d v < d u then v else u) rest

private theorem extractMinTop_mem (d : V → WithTop ℤ) :
    ∀ (u : V) (l : List V), extractMinTop d u l ∈ u :: l
  | u, [] => List.mem_cons_self
  | u, v :: rest => by
    unfold extractMinTop
    split_ifs
    · have h := extractMinTop_mem d v rest
      exact List.mem_cons_of_mem u h
    · have h := extractMinTop_mem d u rest
      rcases List.mem_cons.1 h with h1 | hrest
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (List.mem_cons_of_mem v hrest)

private theorem extractMinTop_le (d : V → WithTop ℤ) :
    ∀ (u : V) (l : List V) {x : V}, x ∈ u :: l → d (extractMinTop d u l) ≤ d x
  | u, [], x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | u, v :: rest, x, hx => by
    unfold extractMinTop
    split_ifs with hlt
    · have hmin : d (extractMinTop d v rest) ≤ d v :=
        extractMinTop_le d v rest List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hrest
      · exact hmin.trans (le_of_lt hlt)
      · exact extractMinTop_le d v rest hrest
    · have hmin : d (extractMinTop d u rest) ≤ d u :=
        extractMinTop_le d u rest List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hrest
      · exact hmin
      · rcases List.mem_cons.1 hrest with rfl | hrest'
        · exact hmin.trans (not_lt.1 hlt)
        · exact extractMinTop_le d u rest (List.mem_cons_of_mem u hrest')

/-- Relax all outgoing edges of `u` in `adjPos` on `d : V → WithTop ℤ`. -/
private def relaxOutTop [DecidableEq V] (adjPos : V → List (V × ℤ)) (u : V)
    (d : V → WithTop ℤ) : V → WithTop ℤ :=
  (adjPos u).foldl (fun d e => relax d u e.1 e.2) d

private theorem foldl_relaxOutTop_le [DecidableEq V] (u : V) :
    ∀ (l : List (V × ℤ)) (d : V → WithTop ℤ) (x : V),
      l.foldl (fun d e => relax d u e.1 e.2) d x ≤ d x
  | [], _, _ => le_rfl
  | e :: rest, d, x =>
    (foldl_relaxOutTop_le u rest (relax d u e.1 e.2) x).trans (relax_le d u e.1 e.2 x)

private theorem relaxOutTop_le [DecidableEq V] (adjPos : V → List (V × ℤ)) (u : V)
    (d : V → WithTop ℤ) (x : V) : relaxOutTop adjPos u d x ≤ d x :=
  foldl_relaxOutTop_le u (adjPos u) d x

private theorem foldl_relaxOutTop_apply_le [DecidableEq V] (u : V) :
    ∀ (l : List (V × ℤ)) (v : V) (w : ℤ), (v, w) ∈ l →
      ∀ (d : V → WithTop ℤ) (c : WithTop ℤ), d u ≤ c →
        l.foldl (fun d e => relax d u e.1 e.2) d v ≤ c + (w : WithTop ℤ)
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | (v', w') :: rest, v, w, h, d, c, hdu => by
    rcases List.mem_cons.1 h with hhead | htail
    · cases hhead
      have h1 : relax d u v' w' v' ≤ d u + (w' : WithTop ℤ) := relax_apply_le d u v' w'
      have h2 : d u + (w' : WithTop ℤ) ≤ c + (w' : WithTop ℤ) := add_le_add_left hdu _
      exact (foldl_relaxOutTop_le u rest (relax d u v' w') v').trans (h1.trans h2)
    · exact foldl_relaxOutTop_apply_le u rest v w htail _ c ((relax_le d u v' w' u).trans hdu)

private theorem relaxOutTop_apply_le [DecidableEq V] {adjPos : V → List (V × ℤ)} {u v : V}
    {w : ℤ} (h : (v, w) ∈ adjPos u) (d : V → WithTop ℤ) :
    relaxOutTop adjPos u d v ≤ d u + (w : WithTop ℤ) :=
  foldl_relaxOutTop_apply_le u (adjPos u) v w h d (d u) le_rfl

/-- Executable Dijkstra loop on non-negative edge list `adjPos` with distances in `WithTop ℤ`
(`main.tex:220`). -/
def dijkstraSSSPLoop [DecidableEq V] (adjPos : V → List (V × ℤ)) :
    ℕ → List V → (V → WithTop ℤ) → V → WithTop ℤ
  | 0, _, d => d
  | _, [], d => d
  | k + 1, x :: rest, d =>
    let u := extractMinTop d x rest
    let d' := relaxOutTop adjPos u d
    let remaining := (x :: rest).filter fun y => decide (y ≠ u)
    dijkstraSSSPLoop adjPos k remaining d'

/-- **Dijkstra's algorithm** from source `s` on a graph `adjPos` with non-negative edge weights
(`main.tex:220`). -/
def dijkstraSSSP [DecidableEq V] (adjPos : V → List (V × ℤ)) (vs : List V) (s : V) :
    V → WithTop ℤ :=
  dijkstraSSSPLoop adjPos vs.length vs (init s)

private def DijkstraTopSound (adjPos : V → List (V × ℤ)) (s : V) (d : V → WithTop ℤ) : Prop :=
  ∀ v (x : ℤ), d v = (x : WithTop ℤ) → ∃ p : Walk adjPos s v, walkWeight p = x

private theorem dijkstraTopSound_init [DecidableEq V] (adjPos : V → List (V × ℤ)) (s : V) :
    DijkstraTopSound adjPos s (init s) := by
  intro v x h
  by_cases hvs : v = s
  · subst hvs
    rw [init_self] at h
    cases WithTop.coe_inj.1 h
    exact ⟨.nil, walkWeight_nil⟩
  · simp [init, hvs] at h

private theorem dijkstraTopSound_relax [DecidableEq V] {adjPos : V → List (V × ℤ)} {s : V}
    {d : V → WithTop ℤ} (hs : DijkstraTopSound adjPos s d) {u v : V} {w : ℤ}
    (huv : (v, w) ∈ adjPos u) : DijkstraTopSound adjPos s (relax d u v w) := by
  intro y x hy
  unfold relax at hy
  split_ifs at hy with hlt
  · rcases eq_or_ne y v with rfl | hyne
    · rw [Function.update_self] at hy
      cases hdu : d u with
      | top => simp [hdu] at hy
      | coe a =>
        rw [hdu, ← WithTop.coe_add, WithTop.coe_inj] at hy
        obtain ⟨p, hp⟩ := hs u a hdu
        refine ⟨Walk.snoc p huv, ?_⟩
        rw [walkWeight_snoc, hp, hy]
    · rw [Function.update_of_ne hyne] at hy
      exact hs y x hy
  · exact hs y x hy

private theorem foldl_dijkstraTopSound_relaxOutTop [DecidableEq V] {adjPos : V → List (V × ℤ)}
    {s u : V} : ∀ (l : List (V × ℤ)), (∀ v w, (v, w) ∈ l → (v, w) ∈ adjPos u) →
      ∀ {d : V → WithTop ℤ}, DijkstraTopSound adjPos s d →
        DijkstraTopSound adjPos s (l.foldl (fun d e => relax d u e.1 e.2) d)
  | [], _, _, hs => hs
  | (v, w) :: rest, hl, _d, hs =>
    foldl_dijkstraTopSound_relaxOutTop rest (fun v' w' h => hl v' w' (List.mem_cons_of_mem _ h))
      (dijkstraTopSound_relax hs (hl v w List.mem_cons_self))

private theorem dijkstraTopSound_relaxOutTop [DecidableEq V] {adjPos : V → List (V × ℤ)} {s : V}
    {d : V → WithTop ℤ} (hs : DijkstraTopSound adjPos s d) (u : V) :
    DijkstraTopSound adjPos s (relaxOutTop adjPos u d) :=
  foldl_dijkstraTopSound_relaxOutTop (adjPos u) (fun _ _ h => h) hs

private structure DijkstraTopInv [DecidableEq V] (adjPos : V → List (V × ℤ)) (s : V)
    (rem : List V) (d : V → WithTop ℤ) : Prop where
  le_init : ∀ x, d x ≤ init s x
  sound : DijkstraTopSound adjPos s d
  settled_opt : ∀ v, v ∉ rem → ∀ (p : Walk adjPos s v),
    d v ≤ ((walkWeight (adj := adjPos) p : ℤ) : WithTop ℤ)
  frontier : ∀ a, a ∉ rem → ∀ b w, (b, w) ∈ adjPos a → d b ≤ d a + (w : WithTop ℤ)
  cut_min : ∀ a, a ∉ rem → ∀ b, b ∈ rem → d a ≤ d b

private theorem dijkstraTop_min_opt [DecidableEq V] {adjPos : V → List (V × ℤ)} {s : V}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d : V → WithTop ℤ} {rem : List V}
    (hinv : DijkstraTopInv adjPos s rem d) {u : V} (hu_min : ∀ x ∈ rem, d u ≤ d x)
    {y : V} (hy : y ∈ rem) (p : Walk adjPos s y) :
    d u ≤ ((walkWeight (adj := adjPos) p : ℤ) : WithTop ℤ) := by
  have aux : ∀ {v : V} (q : Walk adjPos s v), v ∈ rem →
      ∃ a ∈ rem, d a ≤ ((walkWeight (adj := adjPos) q : ℤ) : WithTop ℤ) := by
    intro v q
    induction q using Walk.induction with
    | nil =>
      intro hs
      refine ⟨s, hs, ?_⟩
      simpa [init_self] using hinv.le_init s
    | @snoc b c w q' h ih =>
      intro hc
      have hw0 : (0 : WithTop ℤ) ≤ (w : WithTop ℤ) := WithTop.coe_le_coe.2 (hnn b c w h)
      by_cases hb : b ∈ rem
      · obtain ⟨a, ha, hle⟩ := ih hb
        refine ⟨a, ha, hle.trans ?_⟩
        rw [walkWeight_snoc, WithTop.coe_add]
        exact le_add_of_nonneg_right hw0
      · have hdb := hinv.settled_opt b hb q'
        have hdc := hinv.frontier b hb c w h
        refine ⟨c, hc, hdc.trans ?_⟩
        rw [walkWeight_snoc, WithTop.coe_add]
        exact add_le_add_left hdb _
  obtain ⟨a, ha, hle⟩ := aux p hy
  exact (hu_min a ha).trans hle

private theorem dijkstraTopInv_step [DecidableEq V] {adjPos : V → List (V × ℤ)} {s : V}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d : V → WithTop ℤ} {x : V} {rest : List V}
    (hinv : DijkstraTopInv adjPos s (x :: rest) d) :
    let u := extractMinTop d x rest
    DijkstraTopInv adjPos s ((x :: rest).filter fun y => decide (y ≠ u))
      (relaxOutTop adjPos u d) := by
  intro u
  set d' := relaxOutTop adjPos u d
  have hu_mem : u ∈ x :: rest := extractMinTop_mem d x rest
  have hu_min : ∀ y ∈ x :: rest, d u ≤ d y := fun y hy => extractMinTop_le d x rest hy
  have hu_opt : ∀ (p : Walk adjPos s u),
      d u ≤ ((walkWeight (adj := adjPos) p : ℤ) : WithTop ℤ) :=
    fun p => dijkstraTop_min_opt hnn hinv hu_min hu_mem p
  have hd'_le : ∀ y, d' y ≤ d y := relaxOutTop_le adjPos u d
  have hsound' : DijkstraTopSound adjPos s d' := dijkstraTopSound_relaxOutTop hinv.sound u
  have hsettled_eq : ∀ v, (v ∉ x :: rest ∨ v = u) → d' v = d v := by
    intro v hv
    refine le_antisymm (hd'_le v) ?_
    cases hdv' : d' v with
    | top => exact le_top
    | coe b =>
      obtain ⟨p, hp⟩ := hsound' v b hdv'
      rw [← hp]
      rcases hv with hnot | rfl
      · exact hinv.settled_opt v hnot p
      · exact hu_opt p
  have hge_u : ∀ y ∈ x :: rest, d u ≤ d' y := by
    intro y hy
    cases hdy' : d' y with
    | top => exact le_top
    | coe b =>
      obtain ⟨p, hp⟩ := hsound' y b hdy'
      rw [← hp]
      exact dijkstraTop_min_opt hnn hinv hu_min hy p
  refine ⟨fun y => (hd'_le y).trans (hinv.le_init y), hsound', ?_, ?_, ?_⟩
  · intro v hv p
    simp only [List.mem_filter, decide_eq_true_eq, not_and, not_not] at hv
    by_cases hvrem : v ∈ x :: rest
    · have rfl_v : v = u := hv hvrem
      subst rfl_v
      rw [hsettled_eq u (Or.inr rfl)]
      exact hu_opt p
    · exact (hd'_le v).trans (hinv.settled_opt v hvrem p)
  · intro a ha b w hab
    simp only [List.mem_filter, decide_eq_true_eq, not_and, not_not] at ha
    by_cases harem : a ∈ x :: rest
    · have rfl_a : a = u := ha harem
      subst rfl_a
      rw [hsettled_eq u (Or.inr rfl)]
      exact relaxOutTop_apply_le hab d
    · rw [hsettled_eq a (Or.inl harem)]
      exact (hd'_le b).trans (hinv.frontier a harem b w hab)
  · intro a ha b hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    by_cases harem : a ∈ x :: rest
    · have rfl_a : a = u := by tauto
      subst rfl_a
      rw [hsettled_eq u (Or.inr rfl)]
      exact hge_u b hb.1
    · rw [hsettled_eq a (Or.inl harem)]
      exact (hinv.cut_min a harem u hu_mem).trans (hge_u b hb.1)

private theorem length_filter_ne_lt_top [DecidableEq V] {u : V} {l : List V} (hu : u ∈ l) :
    (l.filter fun y => decide (y ≠ u)).length < l.length := by
  induction l with
  | nil => simp at hu
  | cons a rest ih =>
    rw [List.filter_cons]
    rcases List.mem_cons.1 hu with rfl | hrest
    · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_lt_succ (ih hrest)
      · simp only [List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem dijkstraSSSPLoop_inv [DecidableEq V] {adjPos : V → List (V × ℤ)} {s : V}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) :
    ∀ (k : ℕ) (rem : List V) (d : V → WithTop ℤ),
      rem.length ≤ k → DijkstraTopInv adjPos s rem d →
      DijkstraTopInv adjPos s [] (dijkstraSSSPLoop adjPos k rem d)
  | 0, [], d, _, hinv => hinv
  | 0, x :: rest, _, hlen, _ => by simp at hlen
  | k + 1, [], d, _, hinv => hinv
  | k + 1, x :: rest, d, hlen, hinv => by
    have hstep := dijkstraTopInv_step hnn hinv
    have hlt := length_filter_ne_lt_top (extractMinTop_mem d x rest)
    exact dijkstraSSSPLoop_inv hnn k _ _ (by omega) hstep

/-- **Correctness of `dijkstraSSSP`**: on any non-negative edge list `adjPos` and vertex cover
`vs`, `dijkstraSSSP adjPos vs s` computes exact shortest-path distances from `s`
(`main.tex:220`). -/
theorem dijkstraSSSP_spec [DecidableEq V] {adjPos : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) (s : V) :
    ∀ v : V, IsShortestDist adjPos s v (dijkstraSSSP adjPos vs s v) := by
  have hinit : DijkstraTopInv adjPos s vs (init s) :=
    ⟨fun _ => le_rfl, dijkstraTopSound_init adjPos s,
      fun v hv => absurd (hvs v) hv, fun a ha => absurd (hvs a) ha,
      fun a ha => absurd (hvs a) ha⟩
  have hfin := dijkstraSSSPLoop_inv hnn vs.length vs (init s) le_rfl hinit
  intro v
  refine ⟨?_, ?_⟩
  · cases hdv : dijkstraSSSP adjPos vs s v with
    | top => exact Or.inl rfl
    | coe a =>
      obtain ⟨p, hp⟩ := hfin.sound v a hdv
      exact Or.inr ⟨p, by simp [hp]⟩
  · rintro y (rfl | ⟨p, rfl⟩)
    · exact le_top
    · exact hfin.settled_opt v (by simp) p

/-! ### Complete SSSP with Negative Weights via Johnson's Trick -/

/-- Solve SSSP with Negative Weights (`main.tex:209-220`): compute a valid potential `φ` via the
implicit super-source (detecting any negative cycle), run Dijkstra's algorithm on the non-negative
reweighted graph `G_φ`, and reconstruct original distances via `φ`. -/
def solveSSSPNeg [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (s : V) :
    Option (V → WithTop ℤ) :=
  match implicitSourcePotential adj vs with
  | none => none
  | some φ =>
    let dφ := dijkstraSSSP (reweight adj φ) vs s
    some fun v => shiftDist (φ v - φ s) (dφ v)

/-- `solveSSSPNeg` satisfies the *SSSP with Negative Weights* specification (`main.tex:209-211`). -/
theorem solveSSSPNeg_spec [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (s : V) :
    IsSSSPNegResult adj s (solveSSSPNeg adj vs s) := by
  unfold solveSSSPNeg
  cases hpot : implicitSourcePotential adj vs with
  | none =>
    simp only
    exact isSSSPNegResult_none_iff.2 ((implicitSourcePotential_eq_none_iff hvs).1 hpot)
  | some φ =>
    simp only
    have hspec := implicitSourcePotential_spec hvs hpot
    have hnoneg : ¬ HasNegCycle adj :=
      fun hneg => by
        have hnone := (implicitSourcePotential_eq_none_iff hvs).2 hneg
        rw [hpot] at hnone
        cases hnone
    have hnn : ∀ u v w', (v, w') ∈ reweight adj φ u → 0 ≤ w' :=
      (isValidPotential_iff_nonneg_reweight).1 hspec.1
    refine isSSSPNegResult_some_iff.2 ⟨hnoneg, fun v => ?_⟩
    exact reconstruct_shortestDist φ (dijkstraSSSP_spec hvs hnn s v)

/-! ### Cycle decomposition and restricted graphs (`main.tex:222-230`) -/

/-- Any walk with a repeated vertex splits into a prefix, a nonempty closed subwalk, and a
suffix. -/
private theorem exists_split_of_not_nodup_support {adj : V → List (V × ℤ)} :
    ∀ {u v : V} (p : Walk adj u v), ¬ p.support.Nodup →
      ∃ (x : V) (p₁ : Walk adj u x) (p₂ : Walk adj x x) (p₃ : Walk adj x v),
        0 < p₂.length ∧
        p₁.length + p₂.length + p₃.length = p.length ∧
        walkWeight p₁ + walkWeight p₂ + walkWeight p₃ = walkWeight p := by
  intro u v p
  induction p using Walk.induction with
  | nil =>
    intro h
    exact absurd (List.nodup_singleton u) h
  | @snoc b c w q h ih =>
    intro hnd
    rw [Walk.support_snoc, List.concat_eq_append] at hnd
    by_cases hqnd : q.support.Nodup
    · have hc : c ∈ q.support := by
        by_contra hnc
        refine hnd (hqnd.append (List.nodup_singleton c) fun y hy hyc => ?_)
        simp only [List.mem_singleton] at hyc
        exact hnc (hyc ▸ hy)
      obtain ⟨q₁, q₂, rfl⟩ := Walk.exists_eq_comp_of_mem_support q hc
      refine ⟨c, q₁, Walk.snoc q₂ h, .nil, by simp, ?_, ?_⟩
      · simp only [length_snoc, length_nil_walk, length_comp_walk]
        omega
      · simp [add_assoc]
    · obtain ⟨x, p₁, p₂, p₃, hpos, hlen, hw⟩ := ih hqnd
      refine ⟨x, p₁, p₂, Walk.snoc p₃ h, hpos, ?_, ?_⟩
      · rw [length_snoc, length_snoc]
        omega
      · rw [walkWeight_snoc, walkWeight_snoc]
        linarith

/-- The head of `p.support` is always the starting vertex of `p`. -/
private theorem support_head?_eq {adj : V → List (V × ℤ)} {u v : V} (p : Walk adj u v) :
    p.support.head? = some u := by
  induction p using Walk.induction with
  | nil => rfl
  | snoc q _ ih =>
    rw [Walk.support_snoc, List.concat_eq_append, List.head?_append, ih]
    rfl

/-- Helper: for a nonempty closed walk `c = Walk.snoc p h`, `c.support.tail` is a permutation of
`p.support`. -/
private theorem support_tail_perm_of_snoc {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk adj u v) {w : ℤ} (h : (u, w) ∈ adj v) :
    (Walk.snoc p h).support.tail.Perm p.support := by
  have hhead := support_head?_eq p
  cases hsup : p.support with
  | nil => simp [hsup] at hhead
  | cons a t =>
    rw [hsup] at hhead
    cases hhead
    rw [Walk.support_snoc, List.concat_eq_append, hsup, List.cons_append, List.tail_cons]
    exact List.perm_append_singleton u t

/-- Every walk is either empty (`length = 0`, `walkWeight = 0`) or ends with a `Walk.snoc`. -/
private theorem walk_nil_or_snoc {adj : V → List (V × ℤ)} {u v : V} (p : Walk adj u v) :
    (p.length = 0 ∧ walkWeight p = 0) ∨
      ∃ (b : V) (w : ℤ) (q : Walk adj u b) (h : (v, w) ∈ adj b), p = Walk.snoc q h := by
  induction p using Walk.induction with
  | nil => exact Or.inl ⟨rfl, by simp⟩
  | snoc q h _ => exact Or.inr ⟨_, _, q, h, rfl⟩

/-- If every simple cycle has mean weight at least `1`, then every closed walk `c` satisfies
`w(c) ≥ |c|` (`main.tex:228, 459-462`). -/
theorem closedWalk_weight_ge_length_of_hasMinCycleMeanGeOne {adj : V → List (V × ℤ)}
    (hmean : HasMinCycleMeanGeOne adj) {u : V} (c : Walk adj u u) :
    (c.length : ℤ) ≤ walkWeight c := by
  induction hn : c.length using Nat.strong_induction_on generalizing u c with
  | _ n ih =>
    rcases walk_nil_or_snoc c with ⟨hlen0, hw0⟩ | ⟨b, w, p, h, rfl⟩
    · rw [← hn, hlen0, hw0]
      simp
    · by_cases hnd : p.support.Nodup
      · have htail : (Walk.snoc p h).support.tail.Nodup :=
          (support_tail_perm_of_snoc p h).nodup_iff.2 hnd
        have hpos : 0 < (Walk.snoc p h).length := by simp
        have hsimp : IsSimpleCycle (Walk.snoc p h) := isSimpleCycle_iff.2 ⟨hpos, htail⟩
        have h1 : (1 : ℚ) ≤ cycleMean (Walk.snoc p h) :=
          hasMinCycleMeanGeOne_iff.1 hmean u (Walk.snoc p h) hsimp
        rw [cycleMean_eq] at h1
        have hposQ : (0 : ℚ) < ((Walk.snoc p h).length : ℚ) := Nat.cast_pos.2 hpos
        rw [le_div_iff₀ hposQ, one_mul] at h1
        rw [← hn]
        exact_mod_cast h1
      · obtain ⟨x, p₁, p₂, p₃, hpos₂, hlen, hw⟩ := exists_split_of_not_nodup_support p hnd
        have hlen_c : (Walk.snoc p h).length = p.length + 1 := rfl
        have hlt₂ : p₂.length < n := by omega
        let c₂ : Walk adj u u := p₁.comp (Walk.snoc p₃ h)
        have hlen₂ : c₂.length = p₁.length + p₃.length + 1 := by
          simp only [c₂, length_comp_walk, length_snoc]
          omega
        have hlt_c₂ : c₂.length < n := by omega
        have hw₂ := ih p₂.length hlt₂ p₂ rfl
        have hw_c₂ := ih c₂.length hlt_c₂ c₂ rfl
        have hwc : walkWeight (Walk.snoc p h) = walkWeight p₂ + walkWeight c₂ := by
          simp only [c₂, walkWeight_comp, walkWeight_snoc]
          linarith
        rw [← hn, hlen_c, hwc]
        omega

/-- Equivalence between simple-cycle minimum mean `≥ 1` and the closed-walk inequality
`∀ c, |c| ≤ w(c)`. -/
theorem hasMinCycleMeanGeOne_iff_closedWalk {adj : V → List (V × ℤ)} :
    HasMinCycleMeanGeOne adj ↔ ∀ (u : V) (c : Walk adj u u), (c.length : ℤ) ≤ walkWeight c := by
  constructor
  · intro h u c
    exact closedWalk_weight_ge_length_of_hasMinCycleMeanGeOne h c
  · intro h
    rw [hasMinCycleMeanGeOne_iff]
    intro u c hc
    obtain ⟨hpos, _⟩ := isSimpleCycle_iff.1 hc
    rw [cycleMean_eq]
    have hposQ : (0 : ℚ) < (c.length : ℚ) := Nat.cast_pos.2 hpos
    rw [le_div_iff₀ hposQ, one_mul]
    exact_mod_cast h u c

/-- In a restricted graph, every closed walk `c` has weight at least its length `|c|`. -/
theorem IsRestricted.closedWalk_weight_ge_length {adj : V → List (V × ℤ)}
    (hres : IsRestricted adj) {u : V} (c : Walk adj u u) :
    (c.length : ℤ) ≤ walkWeight c :=
  closedWalk_weight_ge_length_of_hasMinCycleMeanGeOne hres.hasMinCycleMeanGeOne c

/-- Every restricted graph contains no negative cycle (`main.tex:230`). -/
theorem IsRestricted.noNegCycle {adj : V → List (V × ℤ)} (hres : IsRestricted adj) :
    ¬ HasNegCycle adj := by
  intro hneg
  obtain ⟨v, c, hc⟩ := hasNegCycle_iff.1 hneg
  have hge := hres.closedWalk_weight_ge_length c
  omega

end Papers.arxiv_2502_11999
