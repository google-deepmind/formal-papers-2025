module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Anil, Manoj Changat, Tanja Dravec,
   Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh, "On
   the stress transit function", arXiv:2502.09153, https://arxiv.org/abs/2502.09153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09153.Basic
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import PaperLib.Computability.Complexity.Bipartite
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Shortest-Path Counts, Stress-Interval Deciders, and $\mathrm{NP}$ Membership

Formalizes the first half of Section 4 of Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob,
Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, and Rishi Ranjan Singh,
*On the stress transit function* (`arXiv:2502.09153`), under standard Lean axioms:

1. **Shortest-path count characterization**: `geodesicWalks`, `shortestPathCount`, and
   `mem_stressInterval_iff_dist_and_count` ($i \in S(u, v) \iff d_{uv} = d_{ui} + d_{iv} \wedge
   \sigma_{uv} = \sigma_{ui} \cdot \sigma_{iv}$).
2. **Decision languages & polynomial-time stress intervals**: `stressSetLanguage`,
   `bipartiteStressSetLanguage`, `dominatingSetLanguage`, `bipartiteDominatingSetLanguage`,
   `stressIntervalDecider`, `stressIntervalDecider_eq_true_iff`,
   `computableInPolyTime_stressIntervalDecider`, `allStressIntervals`,
   `allStressIntervals_getD_eq_true_iff`, `computableInPolyTime_allStressIntervals`,
   `stressSetLanguage_inNP`, and `bipartiteStressSetLanguage_inNP`.

## Source correspondence

- `main.tex`, Section 4 (`\label{sec4}`): displayed formula on
  line 627 and Theorem 29 (`\label{polynom}`).

## Formalization notes

- **Theorem 29 (complexity model)**: The paper states an $O(n^3)$ word-RAM running time for
  computing all stress intervals via shortest-path counts (or all-pairs shortest paths). Here we
  formalize both single-query membership (`stressIntervalDecider`,
  `computableInPolyTime_stressIntervalDecider`) and the full flattened $n^3$-entry table of all
  stress intervals (`allStressIntervals`, `computableInPolyTime_allStressIntervals`) in
  deterministic polynomial time (`ComputableInPolyTime`) on the `PaperLib` TM2 machine model.
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph

/-! ### 1. Shortest-Path Count Formula for Stress Intervals -/

section ShortestPathCount

variable {V : Type*}

/-- The finite set of all shortest (geodesic) walks from `u` to `v` in a finite simple graph
`G`. -/
noncomputable def geodesicWalks [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset (G.Walk u v) :=
  G.finsetWalkLength (G.dist u v) u v

lemma geodesicWalks_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    geodesicWalks G u v = G.finsetWalkLength (G.dist u v) u v := rfl

@[simp, grind =]
lemma mem_geodesicWalks [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} :
    p ∈ geodesicWalks G u v ↔ p.IsGeodesic :=
  mem_finsetWalkLength_iff

/-- The number $\sigma_{uv}$ of shortest paths between `u` and `v` in a finite graph `G`. -/
noncomputable def shortestPathCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : ℕ :=
  (geodesicWalks G u v).card

lemma shortestPathCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    shortestPathCount G u v = (geodesicWalks G u v).card := rfl

private lemma walk_cons_inv {G : SimpleGraph V} {a i : V} (q : G.Walk a i) (hpos : 0 < q.length) :
    ∃ (b : V) (hadj : G.Adj a b) (q' : G.Walk b i), q = Walk.cons hadj q' := by
  cases q with
  | nil => simp at hpos
  | cons h q' => exact ⟨_, h, q', rfl⟩

private lemma walk_append_inj_of_length_eq {G : SimpleGraph V} {u i v : V}
    {p₁ q₁ : G.Walk u i} {p₂ q₂ : G.Walk i v}
    (hlen : p₁.length = q₁.length) (happ : p₁.append p₂ = q₁.append q₂) :
    p₁ = q₁ ∧ p₂ = q₂ := by
  induction p₁ with
  | nil =>
    cases q₁ with
    | nil => exact ⟨rfl, happ⟩
    | cons _ _ => simp at hlen
  | @cons a b c hadj p₁' ih =>
    obtain ⟨b', hadj', q₁', rfl⟩ := walk_cons_inv q₁ (by simp [← hlen])
    have hb : b = b' := by simpa using congrArg (fun w ↦ w.getVert 1) happ
    subst hb
    simp only [Walk.cons_append, Walk.cons.injEq] at happ
    have happ' : p₁'.append p₂ = q₁'.append q₂ := eq_of_heq happ.2
    simp only [Walk.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨rfl, rfl⟩ := ih hlen happ'
    exact ⟨rfl, rfl⟩

private lemma card_geodesicWalks_filter_mem_support [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v i : V}
    (hdist : G.dist u v = G.dist u i + G.dist i v) :
    ((geodesicWalks G u v).filter fun p ↦ i ∈ p.support).card =
      shortestPathCount G u i * shortestPathCount G i v := by
  rw [shortestPathCount_def, shortestPathCount_def, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun pq _ ↦ pq.1.append pq.2) ?_ ?_ ?_
  · rintro ⟨p₁, p₂⟩ hpq
    rw [Finset.mem_product, mem_geodesicWalks, mem_geodesicWalks] at hpq
    rw [Finset.mem_filter, mem_geodesicWalks]
    refine ⟨?_, ?_⟩
    · change (p₁.append p₂).length = G.dist u v
      rw [Walk.length_append, hpq.1, hpq.2, hdist]
    · rw [Walk.support_append, List.mem_append]
      exact Or.inl (Walk.end_mem_support p₁)
  · rintro ⟨p₁, p₂⟩ hpq ⟨q₁, q₂⟩ hqq happ
    rw [Finset.mem_product, mem_geodesicWalks, mem_geodesicWalks] at hpq hqq
    have hlen : p₁.length = q₁.length := hpq.1.trans hqq.1.symm
    obtain ⟨rfl, rfl⟩ := walk_append_inj_of_length_eq hlen happ
    rfl
  · intro p hp
    rw [Finset.mem_filter, mem_geodesicWalks] at hp
    obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hp.2
    refine ⟨(p₁, p₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [mem_geodesicWalks]; exact hp.1.of_append_left
    · rw [mem_geodesicWalks]; exact hp.1.of_append_right

/-- Shortest-path count characterization of stress intervals: for any finite graph `G` and
vertices `u, v, i`, `i ∈ stressInterval G u v` if and only if `u` and `v` are reachable,
`G.dist u v = G.dist u i + G.dist i v`, and
`shortestPathCount G u v = shortestPathCount G u i * shortestPathCount G i v`. -/
theorem mem_stressInterval_iff_dist_and_count [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v i : V) :
    i ∈ stressInterval G u v ↔
      G.Reachable u v ∧
        G.dist u v = G.dist u i + G.dist i v ∧
        shortestPathCount G u v = shortestPathCount G u i * shortestPathCount G i v := by
  constructor
  · intro hi
    obtain ⟨huv, hall⟩ := mem_stressInterval.mp hi
    have hgeo :=
      mem_geodesicInterval_iff_dist.mp (stressInterval_subset_geodesicInterval G u v hi)
    have hdist : G.dist u v = G.dist u i + G.dist i v := hgeo.2.2.symm
    have hflt : (geodesicWalks G u v).filter (fun p ↦ i ∈ p.support) = geodesicWalks G u v := by
      ext p
      simp only [Finset.mem_filter, mem_geodesicWalks, and_iff_left_iff_imp]
      exact hall p
    refine ⟨huv, hdist, ?_⟩
    rw [shortestPathCount_def, ← hflt, card_geodesicWalks_filter_mem_support G hdist]
  · rintro ⟨huv, hdist, hcnt⟩
    have hcard_eq :
        ((geodesicWalks G u v).filter fun p ↦ i ∈ p.support).card =
          (geodesicWalks G u v).card := by
      rw [card_geodesicWalks_filter_mem_support G hdist, ← shortestPathCount_def, hcnt]
    have hflt : (geodesicWalks G u v).filter (fun p ↦ i ∈ p.support) = geodesicWalks G u v :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
    refine mem_stressInterval.mpr ⟨huv, fun p hp ↦ ?_⟩
    have hp_mem : p ∈ (geodesicWalks G u v).filter fun q ↦ i ∈ q.support := by
      rw [hflt, mem_geodesicWalks]; exact hp
    exact (Finset.mem_filter.mp hp_mem).2

end ShortestPathCount

/-! ### 2. Decision Languages and Polynomial-Time Stress Intervals -/

section LanguagesAndTheorem29

open Computability

/-- Canonical product encoding of `SimpleGraph.FinGraph × ℕ` pairing `SimpleGraph.encodeFinGraph`
with `unaryUnit`. -/
noncomputable abbrev encodeFinGraphNat : SimpleGraph.FinGraph × ℕ → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

/-- Canonical Stress Set decision language over `SimpleGraph.FinGraph × ℕ`: pairs `(⟨n, G⟩, k)`
admitting a stress set `U` of cardinality at most `k`. -/
def stressSetLanguage : Set (SimpleGraph.FinGraph × ℕ) :=
  {p | ∃ U : Finset (Fin p.1.1), IsStressSet p.1.2 (U : Set (Fin p.1.1)) ∧ U.card ≤ p.2}

lemma stressSetLanguage_def :
    stressSetLanguage =
      {p : SimpleGraph.FinGraph × ℕ |
        ∃ U : Finset (Fin p.1.1), IsStressSet p.1.2 (U : Set (Fin p.1.1)) ∧ U.card ≤ p.2} :=
  rfl

@[simp, grind =]
lemma mem_stressSetLanguage_iff {p : SimpleGraph.FinGraph × ℕ} :
    p ∈ stressSetLanguage ↔
      ∃ U : Finset (Fin p.1.1), IsStressSet p.1.2 (U : Set (Fin p.1.1)) ∧ U.card ≤ p.2 :=
  Iff.rfl

/-- Canonical Bipartite Stress Set decision language: pairs `(⟨n, G⟩, k)` where `G` is bipartite
and admits a stress set of cardinality at most `k`. -/
def bipartiteStressSetLanguage : Set (SimpleGraph.FinGraph × ℕ) :=
  {p | p.1.2.IsBipartite ∧ p ∈ stressSetLanguage}

lemma bipartiteStressSetLanguage_def :
    bipartiteStressSetLanguage =
      {p : SimpleGraph.FinGraph × ℕ | p.1.2.IsBipartite ∧ p ∈ stressSetLanguage} := rfl

@[simp, grind =]
lemma mem_bipartiteStressSetLanguage_iff {p : SimpleGraph.FinGraph × ℕ} :
    p ∈ bipartiteStressSetLanguage ↔ p.1.2.IsBipartite ∧ p ∈ stressSetLanguage := Iff.rfl

/-- Canonical Dominating Set decision language over `SimpleGraph.FinGraph × ℕ`: pairs
`(⟨n, G⟩, k)` admitting a dominating set `D` of cardinality at most `k`. -/
def dominatingSetLanguage : Set (SimpleGraph.FinGraph × ℕ) :=
  {p | ∃ D : Finset (Fin p.1.1), p.1.2.IsDominatingSet (D : Set (Fin p.1.1)) ∧ D.card ≤ p.2}

lemma dominatingSetLanguage_def :
    dominatingSetLanguage =
      {p : SimpleGraph.FinGraph × ℕ |
        ∃ D : Finset (Fin p.1.1), p.1.2.IsDominatingSet (D : Set (Fin p.1.1)) ∧ D.card ≤ p.2} :=
  rfl

@[simp, grind =]
lemma mem_dominatingSetLanguage_iff {p : SimpleGraph.FinGraph × ℕ} :
    p ∈ dominatingSetLanguage ↔
      ∃ D : Finset (Fin p.1.1), p.1.2.IsDominatingSet (D : Set (Fin p.1.1)) ∧ D.card ≤ p.2 :=
  Iff.rfl

/-- Canonical Bipartite Dominating Set decision language: pairs `(⟨n, G⟩, k)` where `G` is
bipartite and admits a dominating set of cardinality at most `k`. -/
def bipartiteDominatingSetLanguage : Set (SimpleGraph.FinGraph × ℕ) :=
  {p | p.1.2.IsBipartite ∧ p ∈ dominatingSetLanguage}

lemma bipartiteDominatingSetLanguage_def :
    bipartiteDominatingSetLanguage =
      {p : SimpleGraph.FinGraph × ℕ | p.1.2.IsBipartite ∧ p ∈ dominatingSetLanguage} := rfl

@[simp, grind =]
lemma mem_bipartiteDominatingSetLanguage_iff {p : SimpleGraph.FinGraph × ℕ} :
    p ∈ bipartiteDominatingSetLanguage ↔ p.1.2.IsBipartite ∧ p ∈ dominatingSetLanguage := Iff.rfl

/-- Canonical product encoding for stress-interval membership queries `(I, u, v, x)`. -/
noncomputable def encodeStressIntervalQuery :
    SimpleGraph.FinGraph × ℕ × ℕ × ℕ → List (Bool ⊕ (Unit ⊕ (Unit ⊕ Unit))) :=
  encodeProdList SimpleGraph.encodeFinGraph
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))

lemma encodeStressIntervalQuery_def (q : SimpleGraph.FinGraph × ℕ × ℕ × ℕ) :
    encodeStressIntervalQuery q =
      encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)) q := rfl

/-- Initial boolean reachability vector of length `I.1` marking `src` when `src ≠ forbid`. -/
def bfsInit (I : SimpleGraph.FinGraph) (src forbid : ℕ) : List Bool :=
  (List.range I.1).map fun w ↦ decide (w = src) && !decide (w = forbid)

/-- Single BFS neighbor-relaxation step avoiding `forbid`. -/
noncomputable def bfsStep (p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) : List Bool :=
  let I := p.1.1.1
  let forbid := p.1.1.2
  let st := p.2
  (List.range I.1).map fun w ↦
    !decide (w = forbid) &&
      (st.getD w false ||
        (List.range I.1).any fun z ↦
          st.getD z false && (SimpleGraph.encodeFinGraph I).getD (z * I.1 + w) false)

/-- Bounded-step BFS reachability array from `src` avoiding `forbid` after `steps` iterations. -/
noncomputable def bfsReach (I : SimpleGraph.FinGraph) (src forbid steps : ℕ) : List Bool :=
  iterUnary bfsStep (fun q : SimpleGraph.FinGraph × ℕ ↦ bfsInit q.1 src q.2) (I, forbid) steps

private lemma length_bfsReach (I : SimpleGraph.FinGraph) (src forbid steps : ℕ) :
    (bfsReach I src forbid steps).length = I.1 := by
  cases steps with
  | zero => simp [bfsReach, bfsInit]
  | succ k => simp [bfsReach, bfsStep]

private lemma getElem?_flatMap_const_cx {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_cx hf as k j hj

private lemma adjBit_eq_true_iff_cx (I : SimpleGraph.FinGraph) {u v : ℕ} (hu : u < I.1)
    (hv : v < I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = true ↔
      I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const_cx (m := I.1) (fun _ ↦ by simp) _ u v hv]
  simp [hu, hv]

private lemma bfsReach_getD_eq_true_iff (I : SimpleGraph.FinGraph) {src dst : ℕ}
    (hsrc : src < I.1) (hdst : dst < I.1) (forbid steps : ℕ) :
    (bfsReach I src forbid steps).getD dst false = true ↔
      ∃ p : I.2.Walk ⟨src, hsrc⟩ ⟨dst, hdst⟩,
        p.length ≤ steps ∧ ∀ z ∈ p.support, z.1 ≠ forbid := by
  induction steps generalizing dst hdst with
  | zero =>
    have hget : (bfsReach I src forbid 0).getD dst false =
        (decide (dst = src) && !decide (dst = forbid)) := by
      dsimp only [bfsReach, bfsInit]
      rw [iterUnary_zero, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdst]
      rfl
    rw [hget]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨rfl, hne⟩
      refine ⟨Walk.nil, le_rfl, fun z hz ↦ ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact hne
    · rintro ⟨p, hlen, hsupp⟩
      have hlen0 : p.length = 0 := Nat.eq_zero_of_le_zero hlen
      have heq : (⟨src, hsrc⟩ : Fin I.1) = ⟨dst, hdst⟩ := Walk.eq_of_length_eq_zero hlen0
      have hdsteq : dst = src := (congrArg Fin.val heq).symm
      subst hdsteq
      exact ⟨rfl, hsupp ⟨dst, hdst⟩ (Walk.start_mem_support p)⟩
  | succ k ih =>
    have hget : (bfsReach I src forbid (k + 1)).getD dst false =
        (!decide (dst = forbid) &&
          ((bfsReach I src forbid k).getD dst false ||
            (List.range I.1).any fun z ↦
              (bfsReach I src forbid k).getD z false &&
                (SimpleGraph.encodeFinGraph I).getD (z * I.1 + dst) false)) := by
      rw [bfsReach, iterUnary_succ, bfsStep, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hdst]
      rfl
    rw [hget]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
      List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨hne, hprev | ⟨z, hz, hreachz, hadj⟩⟩
      · obtain ⟨p, hlen, hsupp⟩ := (ih hdst).mp hprev
        exact ⟨p, hlen.trans (Nat.le_succ k), hsupp⟩
      · obtain ⟨q, hlen, hsupp⟩ := (ih hz).mp hreachz
        have hadjG : I.2.Adj ⟨z, hz⟩ ⟨dst, hdst⟩ := (adjBit_eq_true_iff_cx I hz hdst).mp hadj
        refine ⟨q.concat hadjG, ?_, ?_⟩
        · rw [Walk.length_concat]; omega
        · intro w hw
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hsupp w hw
          · exact hne
    · rintro ⟨p, hlen, hsupp⟩
      refine ⟨hsupp ⟨dst, hdst⟩ (Walk.end_mem_support p), ?_⟩
      cases p using Walk.concatRec with
      | Hnil =>
        left
        exact (ih hsrc).mpr ⟨Walk.nil, Nat.zero_le k, hsupp⟩
      | @Hconcat _ z _ q hadj =>
        right
        rw [Walk.length_concat] at hlen
        refine ⟨z.1, z.2, (ih z.2).mpr ⟨q, by omega, fun w hw ↦ hsupp w ?_⟩,
          (adjBit_eq_true_iff_cx I z.2 hdst).mpr hadj⟩
        rw [Walk.support_concat, List.mem_append]
        exact Or.inl hw

/-- Deterministic polynomial-time decider for stress-interval membership
`x ∈ stressInterval I.2 u v`. For `u, v, x < I.1`, returns `true` iff there is a step bound
`d < I.1` at which `v` is reachable from `u` in `≤ d` steps in `I.2` but not in `I.2 - {x}`. -/
noncomputable def stressIntervalDecider (q : SimpleGraph.FinGraph × ℕ × ℕ × ℕ) : Bool :=
  let I := q.1
  let u := q.2.1
  let v := q.2.2.1
  let x := q.2.2.2
  decide (u < I.1) && decide (v < I.1) && decide (x < I.1) &&
    (List.range I.1).any fun d ↦
      (bfsReach I u I.1 d).getD v false && !((bfsReach I u x d).getD v false)

lemma stressIntervalDecider_def (q : SimpleGraph.FinGraph × ℕ × ℕ × ℕ) :
    stressIntervalDecider q =
      (let I := q.1
       let u := q.2.1
       let v := q.2.2.1
       let x := q.2.2.2
       decide (u < I.1) && decide (v < I.1) && decide (x < I.1) &&
         (List.range I.1).any fun d ↦
           (bfsReach I u I.1 d).getD v false && !((bfsReach I u x d).getD v false)) := rfl

/-- Exact correctness of `stressIntervalDecider` against `stressInterval`. -/
theorem stressIntervalDecider_eq_true_iff (I : SimpleGraph.FinGraph) (u v x : ℕ) :
    stressIntervalDecider (I, u, v, x) = true ↔
      ∃ (hu : u < I.1) (hv : v < I.1) (hx : x < I.1),
        (⟨x, hx⟩ : Fin I.1) ∈ stressInterval I.2 ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [stressIntervalDecider_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨hu, hv⟩, hx⟩, d, _, hall, havoid⟩
    refine ⟨hu, hv, hx, mem_stressInterval.mpr ⟨?_, fun p hp ↦ ?_⟩⟩
    · obtain ⟨q, _, _⟩ := (bfsReach_getD_eq_true_iff I hu hv I.1 d).mp hall
      exact ⟨q⟩
    · obtain ⟨q, hqd, _⟩ := (bfsReach_getD_eq_true_iff I hu hv I.1 d).mp hall
      have hp_le : p.length ≤ d := hp.le.trans ((dist_le q).trans hqd)
      by_contra hnot
      have havoid_true : (bfsReach I u x d).getD v false = true :=
        (bfsReach_getD_eq_true_iff I hu hv x d).mpr
          ⟨p, hp_le, fun z hz hzx ↦ hnot ((Fin.ext hzx : z = ⟨x, hx⟩) ▸ hz)⟩
      exact Bool.noConfusion (havoid.symm.trans havoid_true)
  · rintro ⟨hu, hv, hx, hmem⟩
    obtain ⟨huv, hall⟩ := mem_stressInterval.mp hmem
    obtain ⟨p₀, hp₀⟩ := huv.exists_walk_length_eq_dist
    have hnodup : p₀.support.Nodup := (Walk.IsGeodesic.isPath hp₀).support_nodup
    have hlen_lt : p₀.length < I.1 := by
      have hcard : p₀.support.length ≤ Fintype.card (Fin I.1) := hnodup.length_le_card
      rw [Walk.length_support, Fintype.card_fin] at hcard
      omega
    refine ⟨⟨⟨hu, hv⟩, hx⟩, p₀.length, hlen_lt, ?_, ?_⟩
    · exact (bfsReach_getD_eq_true_iff I hu hv I.1 p₀.length).mpr
        ⟨p₀, le_rfl, fun z _ ↦ Nat.ne_of_lt z.2⟩
    · cases h : (bfsReach I u x p₀.length).getD v false
      · rfl
      · obtain ⟨q, hq_le, hq_avoid⟩ := (bfsReach_getD_eq_true_iff I hu hv x p₀.length).mp h
        have hq_geo : q.IsGeodesic :=
          Nat.le_antisymm (hq_le.trans hp₀.le) (dist_le q)
        exact absurd rfl (hq_avoid ⟨x, hx⟩ (hall q hq_geo))

section PolyTimeHelpers

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma c_fst [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma c_snd [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma c_const [Finite αΓ] {β βΓ : Type} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma c_add {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma c_mul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma c_lt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma c_le {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma c_eq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma c_getD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma c_numVertices :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma c_graphBits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma c_bfsStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) bfsStep := by
  let enc0 := encodeProdList
    (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
    (id : List Bool → List Bool)
  let encW := encodeProdList enc0 unaryUnit
  let encZ := encodeProdList encW unaryUnit
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool ↦ p.1.1.1) :=
    c_fst.comp (c_fst.comp c_fst)
  have hn0 := hI0.comp c_numVertices
  have hIW : ComputableInPolyTime encW SimpleGraph.encodeFinGraph
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.1.1.1.1) := c_fst.comp hI0
  have hnW : ComputableInPolyTime encW unaryUnit
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.1.1.1.1.1) := c_fst.comp hn0
  have hforbW : ComputableInPolyTime encW unaryUnit
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.1.1.1.2) :=
    c_fst.comp (c_fst.comp (c_fst.comp c_snd))
  have hstW : ComputableInPolyTime encW (id : List Bool → List Bool)
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.1.2) := c_fst.comp c_snd
  have hwW : ComputableInPolyTime encW unaryUnit
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.2) := c_snd
  have hbitsZ : ComputableInPolyTime encZ (id : List Bool → List Bool)
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph r.1.1.1.1.1) := (c_fst.comp hIW).comp c_graphBits
  have hnZ : ComputableInPolyTime encZ unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1.1.1) :=
    c_fst.comp hnW
  have hstZ : ComputableInPolyTime encZ (id : List Bool → List Bool)
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    c_fst.comp hstW
  have hwZ : ComputableInPolyTime encZ unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.2) := c_fst.comp hwW
  have hzZ : ComputableInPolyTime encZ unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ r.2) := c_snd
  have hadjZ := c_getD hbitsZ (c_add (c_mul hzZ hnZ) hwZ)
  have hexZ := hnW.exists_lt ((c_getD hstZ hzZ).and hadjZ)
  exact hn0.build_bool_list ((c_eq hwW hforbW).not.and ((c_getD hstW hwW).or hexZ))

private lemma c_bfsReach [Finite αΓ] {fI : α → SimpleGraph.FinGraph}
    {fsrc fforb fsteps : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hsrc : ComputableInPolyTime ea unaryUnit fsrc)
    (hforb : ComputableInPolyTime ea unaryUnit fforb)
    (hsteps : ComputableInPolyTime ea unaryUnit fsteps) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ bfsReach (fI x) (fsrc x) (fforb x) (fsteps x)) := by
  let encW := encodeProdList ea unaryUnit
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ bfsInit (fI x) (fsrc x) (fforb x)) := by
    have hn := hI.comp c_numVertices
    have hw : ComputableInPolyTime encW unaryUnit (fun r : α × ℕ ↦ r.2) := c_snd
    exact hn.build_bool_list
      ((c_eq hw (c_fst.comp hsrc)).and (c_eq hw (c_fst.comp hforb)).not)
  have harg : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (encodeProdList
        (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
        (id : List Bool → List Bool))
      (fun p : (α × ℕ) × List Bool ↦ (((fI p.1.1, fforb p.1.1), p.1.2), p.2)) :=
    ((((c_fst.comp c_fst).comp hI).prodMk ((c_fst.comp c_fst).comp hforb)).prodMk
      (c_fst.comp c_snd)).prodMk c_snd
  have hstep' : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : (α × ℕ) × List Bool ↦ bfsStep (((fI p.1.1, fforb p.1.1), p.1.2), p.2)) :=
    harg.comp c_bfsStep
  rcases hI.exists_output_length_poly with ⟨B, hB⟩
  have heq_iter : ∀ x j, iterUnary
      (fun p : (α × ℕ) × List Bool ↦ bfsStep (((fI p.1.1, fforb p.1.1), p.1.2), p.2))
      (fun y ↦ bfsInit (fI y) (fsrc y) (fforb y)) x j = bfsReach (fI x) (fsrc x) (fforb x) j := by
    intro x j
    induction j with
    | zero =>
      rw [iterUnary_zero]
      dsimp only [bfsReach]
      rw [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [bfsReach]
      rw [iterUnary_succ]
  refine (hsteps.iterate_unary hinit hstep' B fun x j _ ↦ ?_).of_eq fun x ↦
    heq_iter x (fsteps x)
  rw [heq_iter, length_bfsReach]
  have hlenI := hB x
  rw [SimpleGraph.length_encodeFinGraph] at hlenI
  have hsq : (fI x).1 ≤ (fI x).1 * (fI x).1 := Nat.le_mul_self (fI x).1
  omega

end PolyTimeHelpers

/-- Polynomial-time computability of stress intervals: `stressIntervalDecider` runs in
deterministic polynomial time under `encodeStressIntervalQuery`. -/
theorem computableInPolyTime_stressIntervalDecider :
    ComputableInPolyTime encodeStressIntervalQuery encodeBool stressIntervalDecider := by
  let enc0 := encodeStressIntervalQuery
  let encD := encodeProdList enc0 unaryUnit
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun q : SimpleGraph.FinGraph × ℕ × ℕ × ℕ ↦ q.1) := c_fst
  have hn0 := hI0.comp c_numVertices
  have hu0 : ComputableInPolyTime enc0 unaryUnit
      (fun q : SimpleGraph.FinGraph × ℕ × ℕ × ℕ ↦ q.2.1) := c_snd.comp c_fst
  have hv0 : ComputableInPolyTime enc0 unaryUnit
      (fun q : SimpleGraph.FinGraph × ℕ × ℕ × ℕ ↦ q.2.2.1) := c_snd.comp (c_snd.comp c_fst)
  have hx0 : ComputableInPolyTime enc0 unaryUnit
      (fun q : SimpleGraph.FinGraph × ℕ × ℕ × ℕ ↦ q.2.2.2) := c_snd.comp (c_snd.comp c_snd)
  have hID : ComputableInPolyTime encD SimpleGraph.encodeFinGraph
      (fun r : (SimpleGraph.FinGraph × ℕ × ℕ × ℕ) × ℕ ↦ r.1.1) := c_fst.comp hI0
  have hnD := hID.comp c_numVertices
  have huD : ComputableInPolyTime encD unaryUnit
      (fun r : (SimpleGraph.FinGraph × ℕ × ℕ × ℕ) × ℕ ↦ r.1.2.1) := c_fst.comp hu0
  have hvD : ComputableInPolyTime encD unaryUnit
      (fun r : (SimpleGraph.FinGraph × ℕ × ℕ × ℕ) × ℕ ↦ r.1.2.2.1) := c_fst.comp hv0
  have hxD : ComputableInPolyTime encD unaryUnit
      (fun r : (SimpleGraph.FinGraph × ℕ × ℕ × ℕ) × ℕ ↦ r.1.2.2.2) := c_fst.comp hx0
  have hdD : ComputableInPolyTime encD unaryUnit
      (fun r : (SimpleGraph.FinGraph × ℕ × ℕ × ℕ) × ℕ ↦ r.2) := c_snd
  have hAll := c_getD (c_bfsReach hID huD hnD hdD) hvD
  have hAvoid := (c_getD (c_bfsReach hID huD hxD hdD) hvD).not
  have hex := hn0.exists_lt (hAll.and hAvoid)
  exact (((c_lt hu0 hn0).and (c_lt hv0 hn0)).and (c_lt hx0 hn0)).and hex

private lemma length_flatMap_range_const {α : Type*} (n k : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = k) :
    ((List.range n).flatMap f).length = n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))]
    simp [hf n (Nat.lt_succ_self n), Nat.succ_mul]

private lemma getElem?_flatMap_range_const {α : Type*} (n k : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = k) {i j : ℕ} (hi : i < n) (hj : j < k) :
    ((List.range n).flatMap f)[i * k + j]? = (f i)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range n).flatMap f).length = n * k :=
      length_flatMap_range_const n k f (fun m hm ↦ hf m (Nat.lt_succ_of_lt hm))
    by_cases hlt : i < n
    · have hidx : i * k + j < ((List.range n).flatMap f).length := by
        rw [hlen]
        calc i * k + j < i * k + k := Nat.add_lt_add_left hj _
          _ = (i + 1) * k := by rw [Nat.succ_mul]
          _ ≤ n * k := Nat.mul_le_mul_right k hlt
      rw [List.getElem?_append_left hidx]
      exact ih (fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)) hlt
    · have hieq : i = n := by omega
      have hge : ((List.range n).flatMap f).length ≤ i * k + j := by
        rw [hlen, hieq]
        exact Nat.le_add_right _ _
      rw [List.getElem?_append_right hge, hlen, hieq]
      simp

/-- Flattened Boolean table of all stress intervals of `I : SimpleGraph.FinGraph`, indexed
lexicographically by `(u, v, x) ∈ {0, ..., I.1 - 1}³`: entry `(u * I.1 + v) * I.1 + x` records
whether `x ∈ S(u, v)`. -/
noncomputable def allStressIntervals (I : SimpleGraph.FinGraph) : List Bool :=
  (List.range I.1).flatMap fun u ↦
    (List.range I.1).flatMap fun v ↦
      (List.range I.1).map fun x ↦
        stressIntervalDecider (I, u, v, x)

lemma allStressIntervals_def (I : SimpleGraph.FinGraph) :
    allStressIntervals I =
      (List.range I.1).flatMap fun u ↦
        (List.range I.1).flatMap fun v ↦
          (List.range I.1).map fun x ↦
            stressIntervalDecider (I, u, v, x) := rfl

lemma length_allStressIntervals (I : SimpleGraph.FinGraph) :
    (allStressIntervals I).length = I.1 * (I.1 * I.1) := by
  unfold allStressIntervals
  refine length_flatMap_range_const I.1 (I.1 * I.1) _ fun u _ ↦ ?_
  refine length_flatMap_range_const I.1 I.1 _ fun v _ ↦ ?_
  simp

/-- Correctness specification for `allStressIntervals`: for all vertices `u, v, x < I.1`, entry
`(u * I.1 + v) * I.1 + x` of `allStressIntervals I` is `true` iff `x ∈ S(u, v)`. -/
theorem allStressIntervals_getD_eq_true_iff (I : SimpleGraph.FinGraph) {u v x : ℕ}
    (hu : u < I.1) (hv : v < I.1) (hx : x < I.1) :
    (allStressIntervals I).getD ((u * I.1 + v) * I.1 + x) false = true ↔
      (⟨x, hx⟩ : Fin I.1) ∈ stressInterval I.2 ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hinner_len : ∀ u', ((List.range I.1).flatMap fun v' ↦
      (List.range I.1).map fun x' ↦ stressIntervalDecider (I, u', v', x')).length =
        I.1 * I.1 := fun u' ↦
    length_flatMap_range_const I.1 I.1 _ fun v' _ ↦ by simp
  have hvx : v * I.1 + x < I.1 * I.1 := by
    calc v * I.1 + x < v * I.1 + I.1 := Nat.add_lt_add_left hx _
      _ = (v + 1) * I.1 := by rw [Nat.succ_mul]
      _ ≤ I.1 * I.1 := Nat.mul_le_mul_right I.1 hv
  have hidx_eq : (u * I.1 + v) * I.1 + x = u * (I.1 * I.1) + (v * I.1 + x) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hget : (allStressIntervals I).getD ((u * I.1 + v) * I.1 + x) false =
      stressIntervalDecider (I, u, v, x) := by
    rw [List.getD_eq_getElem?_getD, hidx_eq, allStressIntervals,
      getElem?_flatMap_range_const I.1 (I.1 * I.1) _ (fun u' _ ↦ hinner_len u') hu hvx,
      getElem?_flatMap_range_const I.1 I.1 _ (fun v' _ ↦ by simp) hv hx]
    simp [hx]
  rw [hget, stressIntervalDecider_eq_true_iff]
  exact ⟨fun ⟨_, _, _, hmem⟩ ↦ hmem, fun hmem ↦ ⟨hu, hv, hx, hmem⟩⟩

/-- **Theorem 29 (all stress intervals in polynomial time)**: `allStressIntervals` computes the
full flattened Boolean table of all stress intervals of `I : SimpleGraph.FinGraph` in deterministic
polynomial time on a TM2 machine (`ComputableInPolyTime`). -/
theorem computableInPolyTime_allStressIntervals :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      allStressIntervals := by
  let encU := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encUV := encodeProdList encU unaryUnit
  let encUVX := encodeProdList encUV unaryUnit
  have hn0 : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.1) := c_numVertices
  have hnU : ComputableInPolyTime encU unaryUnit
      (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1.1) := c_fst.comp c_numVertices
  have hnUV : ComputableInPolyTime encUV unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.1.1.1) := c_fst.comp hnU
  have hIUVX : ComputableInPolyTime encUVX SimpleGraph.encodeFinGraph
      (fun p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ p.1.1.1) :=
    c_fst.comp (c_fst.comp c_fst)
  have huUVX : ComputableInPolyTime encUVX unaryUnit
      (fun p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ p.1.1.2) :=
    c_fst.comp (c_fst.comp c_snd)
  have hvUVX : ComputableInPolyTime encUVX unaryUnit
      (fun p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ p.1.2) :=
    c_fst.comp c_snd
  have hxUVX : ComputableInPolyTime encUVX unaryUnit
      (fun p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ p.2) := c_snd
  have hdec : ComputableInPolyTime encUVX encodeBool
      (fun p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦
        stressIntervalDecider (p.1.1.1, p.1.1.2, p.1.2, p.2)) :=
    (hIUVX.prodMk (huUVX.prodMk (hvUVX.prodMk hxUVX))).comp
      computableInPolyTime_stressIntervalDecider
  exact hn0.build_flatMap_bool (hnU.build_flatMap_bool (hnUV.build_bool_list hdec))

private lemma count_range_finset_filter_cx (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

/-- `stressSetLanguage` belongs to `InNP encodeFinGraphNat`. -/
theorem stressSetLanguage_inNP : InNP encodeFinGraphNat stressSetLanguage := by
  let enc := encodeProdList encodeFinGraphNat (id : List Bool → List Bool)
  let encX := encodeProdList enc unaryUnit
  let encXU := encodeProdList encX unaryUnit
  let encXUV := encodeProdList encXU unaryUnit
  have hI : ComputableInPolyTime enc SimpleGraph.encodeFinGraph
      (fun p : (SimpleGraph.FinGraph × ℕ) × List Bool ↦ p.1.1) := c_fst.comp c_fst
  have hk : ComputableInPolyTime enc unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × List Bool ↦ p.1.2) := c_fst.comp c_snd
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : (SimpleGraph.FinGraph × ℕ) × List Bool ↦ p.2) := c_snd
  have hn := hI.comp c_numVertices
  have hwu : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦ q.1.2.getD q.2 false) :=
    c_getD (c_fst.comp hw) c_snd
  have hcard := c_le (hn.count_lt hwu) hk
  have hIXUV : ComputableInPolyTime encXUV SimpleGraph.encodeFinGraph
      (fun r ↦ r.1.1.1.1.1) := c_fst.comp (c_fst.comp (c_fst.comp hI))
  have hwXUV : ComputableInPolyTime encXUV (id : List Bool → List Bool)
      (fun r ↦ r.1.1.1.2) := c_fst.comp (c_fst.comp (c_fst.comp hw))
  have hxXUV : ComputableInPolyTime encXUV unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    c_fst.comp (c_fst.comp c_snd)
  have huXUV : ComputableInPolyTime encXUV unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.2) :=
    c_fst.comp c_snd
  have hvXUV : ComputableInPolyTime encXUV unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦ r.2) := c_snd
  have hmemU := c_getD hwXUV huXUV
  have hmemV := c_getD hwXUV hvXUV
  have hsi :=
    ((hIXUV.prodMk (huXUV.prodMk (hvXUV.prodMk hxXUV))).comp
      computableInPolyTime_stressIntervalDecider)
  have hnXU : ComputableInPolyTime encXU unaryUnit (fun r ↦ r.1.1.1.1.1) :=
    c_fst.comp (c_fst.comp hn)
  have hnX : ComputableInPolyTime encX unaryUnit (fun r ↦ r.1.1.1.1) := c_fst.comp hn
  have hcov := hn.forall_lt (hnX.exists_lt (hnXU.exists_lt ((hmemU.and hmemV).and hsi)))
  refine inNP_iff.mpr ⟨Polynomial.X, _, hcard.and hcov, fun p ↦ ?_⟩
  simp only [mem_stressSetLanguage_iff, Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨U, hU, hUcard⟩
    let w : List Bool := (List.finRange p.1.1).map fun u ↦ decide (u ∈ U)
    have hw_len : w.length ≤ (encodeFinGraphNat p).length := by
      change w.length ≤ (encodeProdList SimpleGraph.encodeFinGraph unaryUnit p).length
      simp only [w, length_encodeProdList, SimpleGraph.length_encodeFinGraph, length_unaryUnit,
        List.length_map, List.length_finRange]
      have hsq : p.1.1 ≤ p.1.1 * p.1.1 := Nat.le_mul_self p.1.1
      omega
    refine ⟨w, hw_len, ?_, fun x hx ↦ ?_⟩
    · have hcnt_eq : ((List.range p.1.1).filter (fun u ↦ w.getD u false)).length = U.card := by
        have hflt : (List.range p.1.1).filter (fun u ↦ w.getD u false) =
            (List.range p.1.1).filter
              (fun u ↦ if h : u < p.1.1 then decide (⟨u, h⟩ ∈ U) else false) :=
          List.filter_congr fun u hu ↦ by
            have hlt : u < p.1.1 := List.mem_range.mp hu
            simp [w, List.getD_eq_getElem?_getD, hlt]
        rw [hflt, count_range_finset_filter_cx p.1.1 (fun y ↦ decide (y ∈ U))]
        congr 1; ext y; simp
      rw [hcnt_eq]; exact hUcard
    · obtain ⟨u, huU, v, hvU, hxsi⟩ := isStressSet_iff.mp hU ⟨x, hx⟩
      refine ⟨u.1, u.2, v.1, v.2, ?_, ?_⟩
      · constructor
        · simp [w, List.getD_eq_getElem?_getD, u.2, Finset.mem_coe.mp huU]
        · simp [w, List.getD_eq_getElem?_getD, v.2, Finset.mem_coe.mp hvU]
      · exact (stressIntervalDecider_eq_true_iff p.1 u.1 v.1 x).mpr ⟨u.2, v.2, hx, hxsi⟩
  · rintro ⟨w, _, hcard_le, hcov_all⟩
    let U : Finset (Fin p.1.1) := Finset.univ.filter fun u ↦ w.getD u.1 false = true
    have hUcard : U.card ≤ p.2 := by
      have hcnt_eq : ((List.range p.1.1).filter (fun u ↦ w.getD u false)).length = U.card := by
        have hflt : (List.range p.1.1).filter (fun u ↦ w.getD u false) =
            (List.range p.1.1).filter
              (fun u ↦ if h : u < p.1.1 then w.getD (⟨u, h⟩ : Fin p.1.1).1 false else false) :=
          List.filter_congr fun u hu ↦ by simp [List.mem_range.mp hu]
        rw [hflt, count_range_finset_filter_cx p.1.1 (fun y ↦ w.getD y.1 false)]
      exact hcnt_eq ▸ hcard_le
    refine ⟨U, isStressSet_iff.mpr fun x ↦ ?_, hUcard⟩
    obtain ⟨u, hu, v, hv, ⟨hwu, hwv⟩, hsi⟩ := hcov_all x.1 x.2
    obtain ⟨_, _, _, hxsi⟩ := (stressIntervalDecider_eq_true_iff p.1 u v x.1).mp hsi
    exact ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩,
      ⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩, hxsi⟩

/-- `bipartiteStressSetLanguage` belongs to `InNP encodeFinGraphNat`. -/
theorem bipartiteStressSetLanguage_inNP :
    InNP encodeFinGraphNat bipartiteStressSetLanguage := by
  have hbip :
      InP encodeFinGraphNat {p : SimpleGraph.FinGraph × ℕ | p.1.2.IsBipartite} :=
    inP_iff.mpr ⟨fun p ↦ isBipartiteFinGraphDecider p.1,
      fun p ↦ (isBipartiteFinGraphDecider_eq_true_iff p.1).symm,
      (computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit).comp
        computableInPolyTime_isBipartiteFinGraph⟩
  have hinter : bipartiteStressSetLanguage =
      stressSetLanguage ∩ {p : SimpleGraph.FinGraph × ℕ | p.1.2.IsBipartite} := by
    ext p; simp [and_comm]
  rw [hinter]
  exact stressSetLanguage_inNP.inter_inP hbip

end LanguagesAndTheorem29

end Papers.arxiv_2502_09153
