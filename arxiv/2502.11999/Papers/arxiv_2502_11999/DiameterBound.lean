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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Diameter Upper Bound on `κ(G)` (Section 4, Lemma 1)

Formalization of Section 4 (Theoretical Insights) and Section 3.1 (`main.tex:406-410, 446-470`)
of *Algorithm Engineering of SSSP With Negative Edge Weights* (`arXiv:2502.11999`).

## Main results

* `Papers.arxiv_2502_11999.nonnegDiam_ne_top_of_stronglyConnected`: `diam(G_{≥ 0}) < ∞` on any
  finite strongly connected directed weighted graph.
* `Papers.arxiv_2502_11999.kappa_le_card`: `κ(G) ≤ |V|` (`main.tex:448`), and `κ(G) < |V|`
  when `V` is nonempty.
* `Papers.arxiv_2502_11999.kappa_le_totalNegEdges`: `κ(G) ≤ |E^-|` (`main.tex:409`).
* `Papers.arxiv_2502_11999.lemma_diam_ub`, `kappa_le_nonnegDiamNat`: **Lemma 1 (Diameter upper
  bound, `main.tex:450-468`)** — for every finite strongly connected
  restricted graph `G`, `κ(G) ≤ diam(G_{≥ 0})`.
* `Papers.arxiv_2502_11999.kappa_le_min_card_diam`,
  `kappa_le_min_card_diam_negEdges`: combined upper bounds `κ(G) ≤ min{|V|, diam(G_{≥ 0})}` and
  `κ(G) ≤ min{|V|, diam(G_{≥ 0}), |E^-|}` (`main.tex:408-409`).
* `Papers.arxiv_2502_11999.witnessGraph_nonvacuity`: unconditional non-degenerate intended-
  domain witness on `Fin 5` proving joint satisfiability of Lemma 1's hypotheses together with
  strict improvement `κ(G) = 1 ≤ 3 = diam(G_{≥ 0}) < 5 = |V|`.
-/

public section

namespace Papers.arxiv_2502_11999

open Cslib.Algorithms.Lean.BellmanFord Cslib.Algorithms.Lean.DFS

variable {V : Type*}

/-! ### Finiteness of `diam(G_{≥ 0})` and baseline upper bounds on `κ(G)` -/

/-- On a finite strongly connected directed weighted graph, `diam(G_{≥ 0})` is finite. -/
theorem nonnegDiam_ne_top_of_stronglyConnected [Finite V] {adj : V → List (V × ℤ)}
    (hsc : IsStronglyConnected adj) : nonnegDiam adj ≠ ⊤ := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let M : ℕ := Finset.univ.sup fun uv : V × V => (nonnegDist adj uv.1 uv.2).toNat
  have hle : nonnegDiam adj ≤ (M : ℕ∞) := by
    rw [nonnegDiam_le_iff]
    intro u v
    have hfin : nonnegDist adj u v ≠ ⊤ := nonnegDist_ne_top_of_walk (hsc.exists_walk u v)
    rw [← ENat.natCast_toNat hfin]
    exact Nat.cast_le.2 (Finset.le_sup (f := fun uv : V × V => (nonnegDist adj uv.1 uv.2).toNat)
      (Finset.mem_univ (u, v)))
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M) hle

/-- On a finite graph, `κ(G) ≤ |V|` (`main.tex:448`). -/
theorem kappa_le_card [Fintype V] (adj : V → List (V × ℤ)) :
    kappa adj ≤ Fintype.card V := by
  rw [kappa_le_iff]
  intro u v p hnd _
  have hlen : p.length < (Finset.univ : Finset V).toList.length :=
    Walk.length_lt_of_nodup (fun x => Finset.mem_toList.2 (Finset.mem_univ x)) p hnd
  rw [Finset.length_toList, Finset.card_univ] at hlen
  exact (negEdgeCount_le_length p).trans hlen.le

/-- On a finite nonempty graph, `κ(G) < |V|` (since any simple path has at most `|V| - 1`
edges, `main.tex:448`). -/
theorem kappa_lt_card [Fintype V] [Nonempty V] (adj : V → List (V × ℤ)) :
    kappa adj < Fintype.card V := by
  obtain ⟨u, v, p, hnd, _, hkap⟩ := exists_simplePath_negEdgeCount_eq_kappa adj
  have hlen : p.length < (Finset.univ : Finset V).toList.length :=
    Walk.length_lt_of_nodup (fun x => Finset.mem_toList.2 (Finset.mem_univ x)) p hnd
  rw [Finset.length_toList, Finset.card_univ] at hlen
  rw [← hkap]
  exact lt_of_le_of_lt (negEdgeCount_le_length p) hlen

/-- Total number of negative edges in `G` (`main.tex:409`). -/
def totalNegEdges [Fintype V] (adj : V → List (V × ℤ)) : ℕ :=
  ∑ u : V, ((adj u).filter fun e => decide (e.2 < 0)).length

/-- For a simple path `p : u ↝ v`, the negative edges of `p` leave distinct vertices of
`p.support.dropLast`, so `negEdgeCount p` is bounded by the total number of negative edges
leaving vertices in `p.support.dropLast`. -/
private theorem negEdgeCount_le_sum_dropLast {adj : V → List (V × ℤ)} :
    ∀ {u v : V} (p : Walk adj u v), p.support.Nodup →
      negEdgeCount p ≤
        (p.support.dropLast.map fun x =>
          ((adj x).filter fun e => decide (e.2 < 0)).length).sum := by
  intro u v p
  induction p using Walk.induction with
  | nil => intro _; simp
  | @snoc b c w q h ih =>
    intro hnd
    have hsup_eq : (Walk.snoc q h).support.dropLast = q.support := by
      rw [Walk.support_snoc, List.concat_eq_append, List.dropLast_concat]
    have hqnd : q.support.Nodup := by
      rw [Walk.support_snoc, List.concat_eq_append, List.nodup_append] at hnd
      exact hnd.1
    have hih := ih hqnd
    rw [hsup_eq, ← Walk.dropLast_support_append q, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, negEdgeCount_snoc]
    by_cases hw : w < 0
    · have hmem : (c, w) ∈ (adj b).filter fun e => decide (e.2 < 0) :=
        List.mem_filter.2 ⟨h, decide_eq_true hw⟩
      have hpos : 1 ≤ ((adj b).filter fun e => decide (e.2 < 0)).length :=
        List.length_pos_of_mem hmem
      simp only [hw, ↓reduceIte]
      omega
    · simp only [hw, ↓reduceIte, Nat.add_zero]
      omega

/-- On a finite graph, `κ(G)` is at most the total number of negative edges in `G`
(`main.tex:409`). -/
theorem kappa_le_totalNegEdges [Fintype V] (adj : V → List (V × ℤ)) :
    kappa adj ≤ totalNegEdges adj := by
  classical
  rw [kappa_le_iff]
  intro u v p hnd _
  have h1 := negEdgeCount_le_sum_dropLast p hnd
  have hdrop_nd : p.support.dropLast.Nodup := hnd.sublist (List.dropLast_sublist _)
  let f : V → ℕ := fun x => ((adj x).filter fun e => decide (e.2 < 0)).length
  have h2 : (p.support.dropLast.map f).sum ≤ ∑ x : V, f x := by
    rw [← List.sum_toFinset f hdrop_nd]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact h1.trans h2

/-! ### Lemma 1: Diameter upper bound (`lem:diam_ub`, `main.tex:450-468`) -/

/-- Generalized form of **Lemma 1 (`lem:diam_ub`)**: requiring only `HasMinCycleMeanGeOne`
(without `w(e) ≥ -1`) and strong connectivity already implies `κ(G) ≤ diam(G_{≥ 0})`. -/
theorem kappa_le_nonnegDiam_of_minCycleMean [Finite V] {adj : V → List (V × ℤ)}
    (hmean : HasMinCycleMeanGeOne adj) (hsc : IsStronglyConnected adj) :
    (kappa adj : ℕ∞) ≤ nonnegDiam adj := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have h0 : kappa adj = 0 := by
      rw [← Nat.le_zero, kappa_le_iff]
      intro u
      exact isEmptyElim u
    rw [h0]
    exact bot_le
  | inr _ =>
    -- Step 1: pick a simple non-positive path `P : u ↝ v` realizing `κ(G)` (`main.tex:456-457`).
    obtain ⟨u, v, p, _, hwp, hkap⟩ := exists_simplePath_negEdgeCount_eq_kappa adj
    -- Step 2: pick a shortest path `P' : v ↝ u` in `G_{≥ 0}` (`main.tex:458`).
    obtain ⟨p', hp'⟩ := exists_walk_nonnegDist_eq (hsc.exists_walk v u)
    obtain ⟨q', hq'_len, _, hq'_le⟩ := exists_walk_of_nonnegGraph p'
    -- Step 3: apply minimum cycle mean ≥ 1 to the closed walk `P ∘ P'` (`main.tex:459-462`).
    let c : Walk adj u u := p.comp q'
    have hcyc : (c.length : ℤ) ≤ walkWeight c :=
      closedWalk_weight_ge_length_of_hasMinCycleMeanGeOne hmean c
    have hclen : c.length = p.length + q'.length := length_comp_walk p q'
    have hcwt : walkWeight c = walkWeight p + walkWeight q' := walkWeight_comp p q'
    have hneg_le : negEdgeCount p ≤ p.length := negEdgeCount_le_length p
    -- Step 4: combine `w(P', G_{≥ 0}) ≥ w(P', G) ≥ w(P ∘ P', G) ≥ |P| + |P'| ≥ κ(G)` (`L463-467`).
    have hp'_nonneg : 0 ≤ walkWeight p' := walkWeight_nonneg_of_nonnegGraph p'
    have hkap_le_p' : (kappa adj : ℤ) ≤ walkWeight p' := by
      calc (kappa adj : ℤ) = (negEdgeCount p : ℤ) := by rw [hkap]
        _ ≤ (p.length : ℤ) := Int.ofNat_le.2 hneg_le
        _ ≤ (c.length : ℤ) := by rw [hclen]; omega
        _ ≤ walkWeight c := hcyc
        _ = walkWeight p + walkWeight q' := hcwt
        _ ≤ walkWeight q' := by linarith
        _ ≤ walkWeight p' := hq'_le
    have hkap_nat : kappa adj ≤ (walkWeight p').toNat := by omega
    calc (kappa adj : ℕ∞) ≤ ((walkWeight p').toNat : ℕ∞) := Nat.cast_le.2 hkap_nat
      _ = nonnegDist adj v u := hp'
      _ ≤ nonnegDiam adj := nonnegDist_le_nonnegDiam adj v u

/-- **Lemma 1 (Diameter upper bound, `main.tex:450-468`)**:
given a finite restricted graph `G` that consists of a single strongly connected component,
`κ(G) ≤ diam(G_{≥ 0})` (with `diam(G_{≥ 0}) < ∞`). -/
theorem lemma_diam_ub [Finite V] {adj : V → List (V × ℤ)}
    (hres : IsRestricted adj) (hsc : IsStronglyConnected adj) :
    (kappa adj : ℕ∞) ≤ nonnegDiam adj ∧ nonnegDiam adj ≠ ⊤ :=
  ⟨kappa_le_nonnegDiam_of_minCycleMean hres.hasMinCycleMeanGeOne hsc,
   nonnegDiam_ne_top_of_stronglyConnected hsc⟩

/-- Natural-number formulation of **Lemma 1 (`lem:diam_ub`, `main.tex:450-452`)**:
`κ(G) ≤ (diam(G_{≥ 0})).toNat`. -/
theorem kappa_le_nonnegDiamNat [Finite V] {adj : V → List (V × ℤ)}
    (hres : IsRestricted adj) (hsc : IsStronglyConnected adj) :
    kappa adj ≤ (nonnegDiam adj).toNat := by
  obtain ⟨hle, hfin⟩ := lemma_diam_ub hres hsc
  rw [← ENat.natCast_toNat hfin] at hle
  exact Nat.cast_le.1 hle

/-- Combined implementation upper bound (`main.tex:408`): `κ(G) ≤ min{|V|, diam(G_{≥ 0})}` on any
finite strongly connected restricted graph. -/
theorem kappa_le_min_card_diam [Fintype V] {adj : V → List (V × ℤ)}
    (hres : IsRestricted adj) (hsc : IsStronglyConnected adj) :
    kappa adj ≤ min (Fintype.card V) (nonnegDiam adj).toNat :=
  le_min (kappa_le_card adj) (kappa_le_nonnegDiamNat hres hsc)

/-- Three-way upper bound (`main.tex:409`): `κ(G) ≤ min{|V|, diam(G_{≥ 0}), |E^-|}` on any finite
strongly connected restricted graph. -/
theorem kappa_le_min_card_diam_negEdges [Fintype V] {adj : V → List (V × ℤ)}
    (hres : IsRestricted adj) (hsc : IsStronglyConnected adj) :
    kappa adj ≤ min (min (Fintype.card V) (nonnegDiam adj).toNat) (totalNegEdges adj) :=
  le_min (kappa_le_min_card_diam hres hsc) (kappa_le_totalNegEdges adj)

/-! ### Non-degenerate joint-hypothesis witness and strict improvement over `|V|` -/

/-- Edge weight function for a 5-vertex strongly connected restricted graph with a negative edge:
`w(0, 1) = -1`, `w(1, 0) = 3`, and `w(u, v) = 2` for all other distinct `u ≠ v` in `Fin 5`. -/
@[expose] def witnessWeight (u v : Fin 5) : ℤ :=
  if u = 0 ∧ v = 1 then -1
  else if u = 1 ∧ v = 0 then 3
  else 2

/-- Adjacency list of the 5-vertex complete directed graph equipped with `witnessWeight`. -/
@[expose] def witnessGraph : Fin 5 → List (Fin 5 × ℤ) :=
  fun u => ((List.finRange 5).filter fun v => decide (v ≠ u)).map fun v => (v, witnessWeight u v)

private theorem mem_witnessGraph_iff {u v : Fin 5} {w : ℤ} :
    (v, w) ∈ witnessGraph u ↔ v ≠ u ∧ w = witnessWeight u v := by
  simp only [witnessGraph, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hxu, rfl, rfl⟩
    exact ⟨hxu, rfl⟩
  · rintro ⟨hvu, rfl⟩
    exact ⟨v, hvu, rfl, rfl⟩

/-- `witnessGraph` is strongly connected. -/
theorem witnessGraph_isStronglyConnected : IsStronglyConnected witnessGraph := by
  rw [isStronglyConnected_iff]
  intro u v
  constructor
  · by_cases huv : u = v
    · subst huv; exact .refl
    · exact Relation.ReflTransGen.single
        (edge_unweightedAdj_iff.2 ⟨witnessWeight u v, mem_witnessGraph_iff.2 ⟨Ne.symm huv, rfl⟩⟩)
  · by_cases huv : v = u
    · subst huv; exact .refl
    · exact Relation.ReflTransGen.single
        (edge_unweightedAdj_iff.2 ⟨witnessWeight v u, mem_witnessGraph_iff.2 ⟨Ne.symm huv, rfl⟩⟩)

/-- Potential certificate for minimum cycle mean `≥ 1` on `witnessGraph`. -/
private def witnessMeanPot : Fin 5 → ℤ
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1

private theorem witnessMeanPot_edge {u v : Fin 5} {w : ℤ} (h : (v, w) ∈ witnessGraph u) :
    1 ≤ w + witnessMeanPot u - witnessMeanPot v := by
  obtain ⟨hvu, rfl⟩ := mem_witnessGraph_iff.1 h
  have hall : ∀ a b : Fin 5, b ≠ a → 1 ≤ witnessWeight a b + witnessMeanPot a - witnessMeanPot b :=
    by decide
  exact hall u v hvu

/-- `witnessGraph` is restricted (`w(e) ≥ -1` and minimum cycle mean `≥ 1`). -/
theorem witnessGraph_isRestricted : IsRestricted witnessGraph := by
  rw [isRestricted_iff]
  refine ⟨?_, ?_⟩
  · intro u v w h
    obtain ⟨_, rfl⟩ := mem_witnessGraph_iff.1 h
    unfold witnessWeight
    split_ifs <;> omega
  · rw [hasMinCycleMeanGeOne_iff_closedWalk]
    intro u c
    have hwalk : ∀ {a b : Fin 5} (p : Walk witnessGraph a b),
        (p.length : ℤ) ≤ walkWeight p + witnessMeanPot a - witnessMeanPot b := by
      intro a b p
      induction p using Walk.induction with
      | nil => simp
      | @snoc x y w q hq ih =>
        have he := witnessMeanPot_edge hq
        rw [length_snoc, walkWeight_snoc]
        push_cast
        linarith
    have := hwalk c
    linarith

/-- `κ(witnessGraph) = 1`. -/
theorem witnessGraph_kappa : kappa witnessGraph = 1 := by
  refine le_antisymm ?_ ?_
  · have htot : totalNegEdges witnessGraph = 1 := by decide
    exact (kappa_le_totalNegEdges witnessGraph).trans (le_of_eq htot)
  · have h01 : ((1 : Fin 5), (-1 : ℤ)) ∈ witnessGraph 0 :=
      mem_witnessGraph_iff.2 ⟨by decide, by decide⟩
    let p : Walk witnessGraph 0 1 := Walk.snoc .nil h01
    have hnd : p.support.Nodup := by
      simp [p, Walk.support_snoc, Walk.support_nil]
    have hwt : walkWeight p ≤ 0 := by
      simp [p, walkWeight_snoc, walkWeight_nil]
    have hcnt : negEdgeCount p = 1 := by
      simp [p, negEdgeCount_snoc, negEdgeCount_nil]
    rw [← hcnt]
    exact negEdgeCount_le_kappa p hnd hwt

/-- Dual potential certifying `nonnegDist witnessGraph 1 0 ≥ 3`. -/
private def witnessDiamPot : Fin 5 → ℤ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | 3 => 2
  | 4 => 2

private theorem witnessDiamPot_edge {u v : Fin 5} {w' : ℤ}
    (h : (v, w') ∈ nonnegGraph witnessGraph u) :
    0 ≤ w' + witnessDiamPot u - witnessDiamPot v := by
  obtain ⟨w, hwg, rfl⟩ := mem_nonnegGraph_iff.1 h
  obtain ⟨hvu, rfl⟩ := mem_witnessGraph_iff.1 hwg
  have hall : ∀ a b : Fin 5, b ≠ a →
      0 ≤ max (witnessWeight a b) 0 + witnessDiamPot a - witnessDiamPot b := by decide
  exact hall u v hvu

/-- `diam(witnessGraph_{≥ 0}) = 3`. -/
theorem witnessGraph_nonnegDiam : nonnegDiam witnessGraph = 3 := by
  refine le_antisymm ?_ ?_
  · rw [nonnegDiam_le_iff]
    intro u v
    by_cases huv : v = u
    · subst huv
      rw [nonnegDist_self]
      exact bot_le
    · have he : (v, max (witnessWeight u v) 0) ∈ nonnegGraph witnessGraph u :=
        mem_nonnegGraph_iff.2 ⟨witnessWeight u v, mem_witnessGraph_iff.2 ⟨huv, rfl⟩, rfl⟩
      have hle := nonnegDist_le_walkWeight (Walk.snoc (Quiver.Path.nil : Walk _ u u) he)
      have h3 : (walkWeight (Walk.snoc (Quiver.Path.nil : Walk (nonnegGraph witnessGraph) u u)
          he)).toNat ≤ 3 := by
        rw [walkWeight_snoc, walkWeight_nil, zero_add]
        unfold witnessWeight
        split_ifs <;> omega
      exact hle.trans (Nat.cast_le.2 h3)
  · refine le_trans ?_ (nonnegDist_le_nonnegDiam witnessGraph 1 0)
    obtain ⟨p, hp⟩ := exists_walk_nonnegDist_eq (witnessGraph_isStronglyConnected.exists_walk 1 0)
    rw [← hp]
    have hwalk : ∀ {a b : Fin 5} (q : Walk (nonnegGraph witnessGraph) a b),
        0 ≤ walkWeight q + witnessDiamPot a - witnessDiamPot b := by
      intro a b q
      induction q using Walk.induction with
      | nil => simp
      | @snoc x y w' r hr ih =>
        have he := witnessDiamPot_edge hr
        rw [walkWeight_snoc]
        linarith
    have h3 : (3 : ℤ) ≤ walkWeight p := by
      have := hwalk p
      simp only [witnessDiamPot] at this
      linarith
    have h3nat : 3 ≤ (walkWeight p).toNat := by omega
    exact Nat.cast_le.2 h3nat

/-- **Unconditional non-degenerate joint-hypothesis witness for Lemma 1 (`lem:diam_ub`)**:
`witnessGraph` on `Fin 5` is restricted and strongly connected, contains a negative edge,
satisfies `κ(G) = 1 ≤ 3 = diam(G_{≥ 0})`, and strictly improves on `|V| = 5`. -/
theorem witnessGraph_nonvacuity :
    IsRestricted witnessGraph ∧
    IsStronglyConnected witnessGraph ∧
    kappa witnessGraph = 1 ∧
    nonnegDiam witnessGraph = 3 ∧
    (nonnegDiam witnessGraph).toNat < Fintype.card (Fin 5) := by
  refine ⟨witnessGraph_isRestricted, witnessGraph_isStronglyConnected, witnessGraph_kappa,
    witnessGraph_nonnegDiam, ?_⟩
  rw [witnessGraph_nonnegDiam]
  simp

end Papers.arxiv_2502_11999
