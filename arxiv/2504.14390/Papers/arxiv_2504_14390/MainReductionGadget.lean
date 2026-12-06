module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Chaplick, Grzegorz Gutowski, Tomasz
   Krawczyk, "A Note on the Complexity of Defensive Domination", arXiv:2504.14390,
   https://arxiv.org/abs/2504.14390, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14390.Defs

import Mathlib.Data.Nat.Choose.Basic

/-!
# Section 2 Reduction Gadget and Instance Padding (Theorem 1)

Constructs the instance-padding gadget (ensuring `4 ≤ t`, `1 ≤ s < n`, and `t.choose 2 < n + s`)
and the main Section 2 reduction gadget (`defensive_domination.tex:270–373` and Figure 1 in
`figures/reduction.tex`) reducing `CliqueNodeDeletion` simultaneously to
`DefensiveDominatingSet` and `DefensiveDominatingMultiset` in *A Note on the Complexity of
Defensive Domination* (`arXiv:2504.14390`), proved under standard Lean axioms.

## Main definitions

* `padVerts`, `padAdj`: vertex list and adjacency for padding a `CliqueNodeDeletion` instance to
  satisfy `4 ≤ t`, `1 ≤ s < n`, and `t.choose 2 < n + s` (`defensive_domination.tex:274–276`).
* `S2Vert`, `encS2Vert`, `sec2Dir`, `sec2Adj`, `sec2Verts`, `IsSec2VertList`: vertex representation,
  adjacency relation, and vertex-list specification of the Section 2 graph `G'`
  (`defensive_domination.tex:280–298`).
* `sec2DefenseBudget`, `sec2PaperDefenseBudget`: the defense budget `4(n + s) + n t - (t + 1)`
  matching the defender count of `defensive_domination.tex:306, 348`, and the formula
  `4(n + s) + n t - (t - 1)` written at `defensive_domination.tex:281`.

## Main results

* `padCND_iff`: soundness of the `CliqueNodeDeletion` padding step.
* `sec2_fwd`: parametric forward soundness producing a `(n + s)`-defensive dominating set of exact
  cardinality `3(n + s) - (t + 1) + n t + n + |X|` (`defensive_domination.tex:301–340`).
* `sec2_bwd`: backward soundness extracting a `K_t`-hitting set of size at most `s` from any
  `(n + s)`-defensive dominating multiset of size at most `sec2DefenseBudget n s t`
  (`defensive_domination.tex:341–371`).
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Arithmetic and pair-counting helpers -/

/-- Closed formula `m.choose 2 = m * (m - 1) / 2`. -/
private theorem nat_choose_two_eq (m : ℕ) : m.choose 2 = m * (m - 1) / 2 :=
  Nat.choose_two_right m

/-- For `t ≥ 4`, `t + 1 < t.choose 2`. -/
theorem add_one_lt_choose_two {t : ℕ} (ht : 4 ≤ t) : t + 1 < t.choose 2 := by
  rw [Nat.choose_two_right]
  have h1 : 4 * (t - 1) ≤ t * (t - 1) := Nat.mul_le_mul_right (t - 1) ht
  omega

/-- Recurrence `t.choose 2 = (t - 1).choose 2 + (t - 1)` for `1 ≤ t`. -/
theorem choose_two_eq_pred_add {t : ℕ} (ht : 1 ≤ t) :
    t.choose 2 = (t - 1).choose 2 + (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem card_strictPairs_fin {n : ℕ} (S : Finset (Fin n)) :
    ((S ×ˢ S).filter fun p : Fin n × Fin n => p.1.1 < p.2.1).card = S.card.choose 2 := by
  have hbij : ((S ×ˢ S).filter fun p : Fin n × Fin n => p.1.1 < p.2.1).card =
      (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_)
      fun T hT => ?_
    · obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      refine Finset.mem_powersetCard.mpr ⟨fun z hz => ?_,
        Finset.card_pair fun e => Nat.ne_of_lt hlt (congrArg Fin.val e)⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact h1
      · exact (Finset.mem_singleton.mp hz') ▸ h2
    · have hl₁ := (Finset.mem_filter.mp h₁).2
      have hl₂ := (Finset.mem_filter.mp h₂).2
      have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ by simp
      have hn₁ : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
      have hn₂ : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm₁ hm₂ hn₁ hn₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTc
      have ha : a ∈ S := hTS (Finset.mem_insert_self a {b})
      have hb : b ∈ S := hTS (by simp)
      rcases lt_or_gt_of_ne (fun e => hab (Fin.ext e)) with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt⟩,
          Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard]

private theorem nodup_range_flatMap {β : Type*} (n : ℕ) {f : ℕ → List β}
    (hf : ∀ i < n, (f i).Nodup)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ y, y ∈ f i₁ → y ∈ f i₂ → False) :
    ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun i hi => hf i (List.mem_range.mp hi),
    List.nodup_range.imp fun hne y h₁ h₂ => hdisj _ _ hne y h₁ h₂⟩

private theorem nodup_append_tag {l₁ l₂ : List (ℕ × (ℕ × ℕ))} {T : ℕ}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (ht₁ : ∀ u ∈ l₁, u.1 < T) (ht₂ : ∀ v ∈ l₂, v.1 = T) :
    (l₁ ++ l₂).Nodup ∧ ∀ u ∈ l₁ ++ l₂, u.1 < T + 1 :=
  ⟨List.nodup_append.mpr ⟨h₁, h₂, fun u hu v hv e => by
      have := ht₁ u hu; have := ht₂ v hv; rw [e] at *; omega⟩,
    fun u hu => (List.mem_append.mp hu).elim
      (fun h => Nat.lt_succ_of_lt (ht₁ u h)) fun h => by rw [ht₂ u h]; exact Nat.lt_succ_self T⟩

/-! ### 2. Padding `CliqueNodeDeletion` to `4 ≤ t`, `1 ≤ s < n`, `t.choose 2 < n + s` -/

/-- Tagged vertex type `(tag, (a, b))` used by both the padding graph and the Section 2 gadget. -/
@[nolint defsWithUnderscore]
abbrev S2Vert := ℕ × (ℕ × ℕ)

/-- Unary encoding of `S2Vert`. -/
@[nolint defsWithUnderscore]
abbrev encS2Vert : S2Vert ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- Vertex list padding an `n`-vertex `(G, s, t)` instance with `4 - t` completely joined
independent parts of size `s + 1` (raising `t` to `max t 4`) and `(max t 4).choose 2 + 1` isolated
vertices (ensuring `(max t 4).choose 2 < n' + s`). -/
@[expose, nolint defsWithUnderscore]
def padVerts (n s t : ℕ) : List S2Vert :=
  let t' := max t 4
  let ct2 := t' * (t' - 1) / 2
  let v0 : List S2Vert := (List.range n).map fun i => (0, (i, 0))
  let v1 : List S2Vert := (List.range (4 - t)).flatMap fun a =>
    (List.range (s + 1)).map fun j => (1, (a, j))
  let v2 : List S2Vert := (List.range (ct2 + 1)).map fun r => (2, (r, 0))
  (v0 ++ v1) ++ v2

/-- Symmetric irreflexive Boolean adjacency of the padded `CliqueNodeDeletion` graph. -/
@[expose, nolint defsWithUnderscore]
def padAdj (G : Graph) (vs : List ℕ) (u w : S2Vert) : Bool :=
  (decide (u.1 = 0) && decide (w.1 = 0) &&
      G.adjBool (vs.getD u.2.1 0) (vs.getD w.2.1 0)) ||
    (decide (u.1 = 1) && decide (w.1 = 0)) ||
    (decide (u.1 = 0) && decide (w.1 = 1)) ||
    (decide (u.1 = 1) && decide (w.1 = 1) && decide (u.2.1 ≠ w.2.1))

/-- Symmetry of `padAdj`. -/
theorem padAdj_symm (G : Graph) (vs : List ℕ) (u w : S2Vert) :
    padAdj G vs u w = padAdj G vs w u := by
  have hadj : G.adjBool (vs.getD u.2.1 0) (vs.getD w.2.1 0) =
      G.adjBool (vs.getD w.2.1 0) (vs.getD u.2.1 0) :=
    Bool.eq_iff_iff.mpr (by simp only [Graph.adjBool_eq_true_iff, SimpleGraph.adj_comm])
  have hne : decide (u.2.1 ≠ w.2.1) = decide (w.2.1 ≠ u.2.1) :=
    Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (of_decide_eq_true h).symm,
      fun h => decide_eq_true (of_decide_eq_true h).symm⟩
  simp only [padAdj, hadj, hne]
  cases decide (u.1 = 0) <;> cases decide (w.1 = 0) <;>
    cases decide (u.1 = 1) <;> cases decide (w.1 = 1) <;>
    cases G.adjBool (vs.getD w.2.1 0) (vs.getD u.2.1 0) <;>
    cases decide (w.2.1 ≠ u.2.1) <;> rfl

/-- Irreflexivity of `padAdj`. -/
theorem padAdj_irrefl (G : Graph) (vs : List ℕ) (u : S2Vert) :
    padAdj G vs u u = false := by
  have hself : G.adjBool (vs.getD u.2.1 0) (vs.getD u.2.1 0) = false :=
    Bool.eq_false_iff.mpr fun h =>
      G.toSimpleGraph.loopless.irrefl _ ((Graph.adjBool_eq_true_iff _ _ _).mp h)
  simp only [padAdj, hself, Bool.and_false, ne_eq, not_true_eq_false, decide_false, Bool.or_false]
  by_cases h0 : u.1 = 0 <;> simp [h0]

/-- The padded vertex list `padVerts n s t` is duplicate-free. -/
theorem nodup_padVerts (n s t : ℕ) : (padVerts n s t).Nodup := by
  have h0 : ((List.range n).map fun i => ((0, (i, 0)) : S2Vert)).Nodup :=
    List.nodup_range.map fun _ _ h => by simpa using h
  have h1 : ((List.range (4 - t)).flatMap fun a =>
      (List.range (s + 1)).map fun j => ((1, (a, j)) : S2Vert)).Nodup :=
    nodup_range_flatMap (4 - t)
      (fun a _ => List.nodup_range.map fun _ _ h => by simpa using h)
      fun a₁ a₂ hne _ h₁ h₂ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
        exact hne (congrArg (fun z : S2Vert => z.2.1) e).symm
  have h2 : ((List.range (max t 4 * (max t 4 - 1) / 2 + 1)).map
      fun r => ((2, (r, 0)) : S2Vert)).Nodup :=
    List.nodup_range.map fun _ _ h => by simpa using h
  have hs1 := nodup_append_tag (T := 1) h0 h1
    (fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; omega)
    (fun u hu => by
      simp only [List.mem_flatMap, List.mem_map] at hu; obtain ⟨_, _, _, _, rfl⟩ := hu; rfl)
  exact (nodup_append_tag (T := 2) hs1.1 h2 hs1.2
    fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; rfl).1

private theorem mem_padVerts_iff {n s t : ℕ} {u : S2Vert} :
    u ∈ padVerts n s t ↔
      (∃ i < n, u = (0, (i, 0))) ∨
      (∃ a < 4 - t, ∃ j < s + 1, u = (1, (a, j))) ∨
      (∃ r < max t 4 * (max t 4 - 1) / 2 + 1, u = (2, (r, 0))) := by
  simp only [padVerts, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    @eq_comm S2Vert _ u, or_assoc]

/-- Parameter bounds guaranteed after padding with `padVerts n s t`. -/
theorem length_padVerts_bounds {n s t : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    4 ≤ max t 4 ∧ s < (padVerts n s t).length ∧
      (max t 4).choose 2 < (padVerts n s t).length + s := by
  have hlen : n + ((max t 4).choose 2 + 1) ≤ (padVerts n s t).length := by
    simp only [padVerts, List.length_append, List.length_map, List.length_range,
      Nat.choose_two_right]
    omega
  exact ⟨Nat.le_max_right t 4, by omega, by omega⟩

/-- The padded graph `Graph.ofAdj (padVerts n s t) (padAdj G vs)` with budget `s` and forbidden
clique size `max t 4` is in `cliqueNodeDeletion` iff `(G, s, t)` is in `cliqueNodeDeletion`
(`defensive_domination.tex:274–276`). -/
theorem padCND_iff (G : Graph) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    let vs := G.distinctVertices
    let pvs := padVerts vs.length s t
    let PG := Graph.ofAdj pvs (padAdj G vs)
    (⟨G, s, t⟩ : CliqueNodeDeletionInstance) ∈ cliqueNodeDeletion ↔
      (⟨PG, s, max t 4⟩ : CliqueNodeDeletionInstance) ∈ cliqueNodeDeletion := by
  classical
  intro vs pvs PG
  have hvs_nd : vs.Nodup := G.nodup_distinctVertices
  have hpnd : pvs.Nodup := nodup_padVerts vs.length s t
  let RG : _root_.SimpleGraph (Fin pvs.length) :=
    _root_.SimpleGraph.fromRel fun i j => padAdj G vs pvs[i.1] pvs[j.1] = true
  have hadj : ∀ i j : Fin pvs.length, RG.Adj i j ↔ padAdj G vs pvs[i.1] pvs[j.1] = true :=
    fun i j => by
      simp only [RG, SimpleGraph.fromRel_adj]
      rw [padAdj_symm G vs pvs[j.1] pvs[i.1], or_self]
      exact ⟨And.right,
        fun h => ⟨fun e => Bool.false_ne_true (by rwa [e, padAdj_irrefl] at h), h⟩⟩
  let posOf : ∀ u, u ∈ pvs → Fin pvs.length :=
    fun u hu => ⟨pvs.idxOf u, List.idxOf_lt_length_of_mem hu⟩
  have hpos : ∀ u hu, pvs[(posOf u hu).1] = u := fun _ _ => List.getElem_idxOf _
  let emb0 : Fin vs.length → Fin pvs.length := fun i =>
    posOf (0, (i.1, 0)) (mem_padVerts_iff.mpr (.inl ⟨i.1, i.2, rfl⟩))
  have hemb0_val : ∀ i : Fin vs.length, pvs[(emb0 i).1] = (0, (i.1, 0)) :=
    fun _ => List.getElem_idxOf _
  have hemb0_inj : Function.Injective emb0 := fun i₁ i₂ he => Fin.ext (by
    have := congrArg (fun z : Fin pvs.length => pvs[z.1].2.1) he
    simpa [hemb0_val] using this)
  let vOfFin : Fin vs.length → {v // v ∈ G.vertices} := fun i =>
    ⟨vs[i.1], G.mem_distinctVertices.mp (List.getElem_mem i.2)⟩
  have hvOfFin_bij : Function.Bijective vOfFin :=
    ⟨fun i₁ i₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hvs_nd).mp (congrArg Subtype.val he)),
      fun ⟨v, hv⟩ => by
        have hm := G.mem_distinctVertices.mpr hv
        exact ⟨⟨vs.idxOf v, List.idxOf_lt_length_of_mem hm⟩, Subtype.ext (List.getElem_idxOf _)⟩⟩
  let isoP := ofAdjInducedIso pvs (padAdj G vs) (padAdj_symm G vs)
  have ht' : 4 ≤ max t 4 := Nat.le_max_right t 4
  have htd : max t 4 = t + (4 - t) := by omega
  simp only [mem_cliqueNodeDeletion_iff_disjoint, hs, ht, show 1 ≤ max t 4 by omega, true_and]
  constructor
  · rintro ⟨X, hXcard, hno⟩
    let X₀ : Finset (Fin vs.length) := Finset.univ.filter fun i => vOfFin i ∈ X
    have hX₀_card : X₀.card ≤ s := by
      refine (le_of_eq ?_).trans hXcard
      exact Finset.card_bij (fun i _ => vOfFin i)
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => hvOfFin_bij.1 h)
        fun v hv => let ⟨i, hi⟩ := hvOfFin_bij.2 v
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ hv⟩, hi⟩
    let X' : Finset {v // v ∈ PG.vertices} := (X₀.image emb0).map isoP.toEquiv.toEmbedding
    refine ⟨X', by rwa [Finset.card_map, Finset.card_image_of_injective _ hemb0_inj],
      fun Qp hdisj hQp => ?_⟩
    let Q : Finset (Fin pvs.length) := Qp.map isoP.symm.toEquiv.toEmbedding
    have hQcl : RG.IsNClique (max t 4) Q :=
      ⟨fun u hu w hw hne => by
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
        exact isoP.symm.map_adj_iff.mpr (hQp.isClique hu' hw' fun e => hne (by simp [e])),
        by rw [Finset.card_map, hQp.card_eq]⟩
    have hQdisj : Disjoint Q (X₀.image emb0) := Finset.disjoint_left.mpr fun u hu hX' => by
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      exact Finset.disjoint_left.mp hdisj hu'
        (Finset.mem_map.mpr ⟨isoP.symm u', hX', isoP.apply_symm_apply u'⟩)
    -- No tag-2 vertices in Q since |Q| ≥ 4 ≥ 2 and tag-2 vertices are isolated
    have hno2 : ∀ u ∈ Q, pvs[u.1].1 ≠ 2 := fun u hu ht2 => by
      have hcard2 : 1 < Q.card := by rw [hQcl.card_eq]; omega
      obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne hcard2 u
      have ha := (hadj u w).mp (hQcl.isClique hu hw hwu.symm)
      simp [padAdj, ht2] at ha
    let Q0 := Q.filter fun u => pvs[u.1].1 = 0
    let Q1 := Q.filter fun u => pvs[u.1].1 = 1
    have hQsplit : Q.card = Q0.card + Q1.card := by
      have hun : Q = Q0 ∪ Q1 := by
        ext u; simp only [Q0, Q1, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hu => ?_, fun h => h.elim And.left And.left⟩
        have h2 := hno2 u hu
        rcases mem_padVerts_iff.mp (List.getElem_mem u.2) with
          ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, e⟩
        · exact .inl ⟨hu, by rw [e]⟩
        · exact .inr ⟨hu, by rw [e]⟩
        · exact (h2 (by rw [e])).elim
      have hdj : Disjoint Q0 Q1 := Finset.disjoint_left.mpr fun u h0 h1 => by
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
      rw [hun, Finset.card_union_of_disjoint hdj]
    -- Q1 has at most 4 - t vertices (at most one per independent part P_a)
    have hQ1_le : Q1.card ≤ 4 - t := by
      have hmap : ∀ u ∈ Q1, pvs[u.1].2.1 ∈ Finset.range (4 - t) := fun u hu => by
        obtain ⟨_, ht1⟩ := Finset.mem_filter.mp hu
        rcases mem_padVerts_iff.mp (List.getElem_mem u.2) with
          ⟨_, _, e⟩ | ⟨a, ha, _, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at ht1 ⊢ <;> cases ht1
        exact Finset.mem_range.mpr ha
      refine (Finset.card_le_card_of_injOn (fun u : Fin pvs.length => pvs[u.1].2.1)
        (fun u hu => Finset.mem_coe.mpr (hmap u hu)) ?_).trans (by rw [Finset.card_range])
      intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      have ha := (hadj u₁ u₂).mp (hQcl.isClique (Finset.mem_filter.mp hu₁).1
        (Finset.mem_filter.mp hu₂).1 hne)
      have ht1 := (Finset.mem_filter.mp hu₁).2
      have ht2 := (Finset.mem_filter.mp hu₂).2
      simp [padAdj, ht1, ht2, heq] at ha
    have hQ0_ge : t ≤ Q0.card := by have := hQcl.card_eq; omega
    obtain ⟨S, hSQ0, hScard⟩ := Finset.exists_subset_card_eq hQ0_ge
    let idx0 : ∀ u ∈ S, Fin vs.length := fun u hu => by
      refine ⟨pvs[u.1].2.1, ?_⟩
      have ht0 := (Finset.mem_filter.mp (hSQ0 hu)).2
      rcases mem_padVerts_iff.mp (List.getElem_mem u.2) with
        ⟨i, hi, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, e⟩
      · rw [e]; exact hi
      · rw [e] at ht0; cases ht0
      · rw [e] at ht0; cases ht0
    have hidx0_eq : ∀ u (hu : u ∈ S), emb0 (idx0 u hu) = u := fun u hu => by
      have ht0 := (Finset.mem_filter.mp (hSQ0 hu)).2
      rcases mem_padVerts_iff.mp (List.getElem_mem u.2) with
        ⟨i, hi, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, e⟩ <;> (rw [e] at ht0; cases ht0)
      apply Fin.ext; apply (List.Nodup.getElem_inj_iff hpnd).mp
      rw [hemb0_val, e]; simp [idx0, e]
    let K : Finset {v // v ∈ G.vertices} := S.attach.image fun u => vOfFin (idx0 u.1 u.2)
    have hKinj : Set.InjOn (fun u : {u // u ∈ S} => vOfFin (idx0 u.1 u.2)) S.attach :=
      fun u₁ _ u₂ _ he => Subtype.ext (by
        have := congrArg emb0 (hvOfFin_bij.1 he)
        rwa [hidx0_eq u₁.1 u₁.2, hidx0_eq u₂.1 u₂.2] at this)
    have hKdisj : Disjoint K X := Finset.disjoint_left.mpr fun v hv hvX => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      have huQ : u.1 ∈ Q := (Finset.mem_filter.mp (hSQ0 u.2)).1
      refine Finset.disjoint_left.mp hQdisj huQ ?_
      rw [← hidx0_eq u.1 u.2]
      exact Finset.mem_image_of_mem emb0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩)
    refine hno K hKdisj ⟨fun v₁ hv₁ v₂ hv₂ hne => ?_, ?_⟩
    · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hv₂
      have hune : u₁.1 ≠ u₂.1 :=
        fun e => hne (congrArg (fun u : {u // u ∈ S} => vOfFin (idx0 u.1 u.2)) (Subtype.ext e))
      have ha := (hadj u₁.1 u₂.1).mp (hQcl.isClique
        (Finset.mem_filter.mp (hSQ0 u₁.2)).1 (Finset.mem_filter.mp (hSQ0 u₂.2)).1 hune)
      rw [← hidx0_eq u₁.1 u₁.2, ← hidx0_eq u₂.1 u₂.2, hemb0_val, hemb0_val] at ha
      simp only [padAdj, decide_true, Bool.true_and, Nat.zero_ne_one, decide_false, Bool.and_false,
        Bool.false_and, Bool.or_false, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (idx0 u₁.1 u₁.2).2, List.getElem?_eq_getElem (idx0 u₂.1 u₂.2).2,
        Option.getD_some, Graph.adjBool_eq_true_iff] at ha
      exact ha
    · rw [Finset.card_image_of_injOn hKinj, Finset.card_attach, hScard]
  · rintro ⟨Xp, hXp_card, hnop⟩
    let X' : Finset (Fin pvs.length) := Xp.map isoP.symm.toEquiv.toEmbedding
    have hX'_card : X'.card ≤ s := by rwa [Finset.card_map]
    let X₀ : Finset (Fin vs.length) := Finset.univ.filter fun i => emb0 i ∈ X'
    let X : Finset {v // v ∈ G.vertices} := X₀.image vOfFin
    have hXcard : X.card ≤ s := by
      rw [Finset.card_image_of_injective _ hvOfFin_bij.1]
      refine (Finset.card_le_card_of_injOn emb0 (fun i hi => (Finset.mem_filter.mp hi).2)
        fun _ _ _ _ h => hemb0_inj h).trans hX'_card
    refine ⟨X, hXcard, fun K hKdisj hKcl => ?_⟩
    -- Pick one surviving vertex from each independent part P_a (a < 4 - t)
    let mk1 : Fin (4 - t) → Fin (s + 1) → Fin pvs.length := fun a j =>
      posOf (1, (a.1, j.1)) (mem_padVerts_iff.mpr (.inr (.inl ⟨a.1, a.2, j.1, j.2, rfl⟩)))
    have hmk1_val : ∀ a j, pvs[(mk1 a j).1] = (1, (a.1, j.1)) := fun _ _ => List.getElem_idxOf _
    have hex1 : ∀ a : Fin (4 - t), ∃ j : Fin (s + 1), mk1 a j ∉ X' := fun a => by
      by_contra hall; push Not at hall
      have hle : s + 1 ≤ X'.card := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn (s :=
          Finset.univ) (t := X') (mk1 a) (fun j _ => hall j) fun j₁ _ j₂ _ he =>
          Fin.ext (by
            have := congrArg (fun z : Fin pvs.length => pvs[z.1].2.2) he
            simpa [hmk1_val] using this)
      omega
    choose pick1 hpick1 using hex1
    let K₀ : Finset (Fin vs.length) := Finset.univ.filter fun i => vOfFin i ∈ K
    have hK₀_card : K₀.card = t := by
      rw [← hKcl.card_eq]
      exact Finset.card_bij (fun i _ => vOfFin i) (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => hvOfFin_bij.1 h)
        fun v hv => let ⟨i, hi⟩ := hvOfFin_bij.2 v
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ hv⟩, hi⟩
    let Q0 := K₀.image emb0
    let Q1 := (Finset.univ : Finset (Fin (4 - t))).image fun a => mk1 a (pick1 a)
    have hdj01 : Disjoint Q0 Q1 := Finset.disjoint_left.mpr fun u h0 h1 => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨a, _, he⟩ := Finset.mem_image.mp h1
      have := congrArg (fun z : Fin pvs.length => pvs[z.1].1) he
      simp [hemb0_val, hmk1_val] at this
    have hQcard : (Q0 ∪ Q1).card = max t 4 := by
      rw [Finset.card_union_of_disjoint hdj01, Finset.card_image_of_injective _ hemb0_inj,
        hK₀_card, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      · omega
      · intro a₁ a₂ he
        have := congrArg (fun z : Fin pvs.length => pvs[z.1].2.1) he
        exact Fin.ext (by simpa [hmk1_val] using this)
    have hQdisj : Disjoint (Q0 ∪ Q1) X' := Finset.disjoint_left.mpr fun u hu huX' => by
      rcases Finset.mem_union.mp hu with h0 | h1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h0
        exact Finset.disjoint_left.mp hKdisj (Finset.mem_filter.mp hi).2
          (Finset.mem_image_of_mem vOfFin (Finset.mem_filter.mpr ⟨Finset.mem_univ i, huX'⟩))
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
        exact hpick1 a huX'
    have hQcl : RG.IsNClique (max t 4) (Q0 ∪ Q1) := ⟨fun u hu w hw hne => by
      rw [hadj]
      rcases Finset.mem_union.mp hu with hu0 | hu1 <;>
        rcases Finset.mem_union.mp hw with hw0 | hw1
      · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hu0
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hw0
        have hvne : vOfFin i₁ ≠ vOfFin i₂ := fun e => hne (congrArg emb0 (hvOfFin_bij.1 e))
        have hga : G.adjBool vs[i₁.1] vs[i₂.1] = true := (Graph.adjBool_eq_true_iff _ _ _).mpr
          (hKcl.isClique (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 hvne)
        rw [hemb0_val, hemb0_val]; dsimp only [padAdj]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i₁.2,
          List.getElem?_eq_getElem i₂.2, Option.getD_some, hga, decide_true, Bool.true_and,
          Bool.true_or]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu0
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw1
        simp [padAdj, hemb0_val, hmk1_val]
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw0
        simp [padAdj, hemb0_val, hmk1_val]
      · obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hw1
        have hane : a₁.1 ≠ a₂.1 :=
          fun e => hne (congrArg (fun a : Fin (4 - t) => mk1 a (pick1 a)) (Fin.ext e))
        simp [padAdj, hmk1_val, hane], hQcard⟩
    refine hnop ((Q0 ∪ Q1).map isoP.toEquiv.toEmbedding)
      (Finset.disjoint_left.mpr fun v hv hvX => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
        exact Finset.disjoint_left.mp hQdisj hu
          (Finset.mem_map.mpr ⟨isoP u, hvX, isoP.symm_apply_apply u⟩))
      ⟨fun v₁ hv₁ v₂ hv₂ hne => ?_, by rw [Finset.card_map, hQcard]⟩
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hv₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hv₂
    exact isoP.map_adj_iff.mpr (hQcl.isClique hu₁ hu₂ fun e => hne (by simp [e]))

/-! ### 3. The Section 2 reduction gadget `G'` (`defensive_domination.tex:280–298`) -/

/-- Repaired defense budget `ℓ = 4(n + s) + n t - (t + 1)` matching the defender counts in
`defensive_domination.tex:306, 348`. -/
@[expose, nolint defsWithUnderscore]
def sec2DefenseBudget (n s t : ℕ) : ℕ :=
  4 * (n + s) + n * t - (t + 1)

/-- Literal defense-budget expression `4(n + s) + n t - (t - 1)` written at
`defensive_domination.tex:281`. -/
@[expose, nolint defsWithUnderscore]
def sec2PaperDefenseBudget (n s t : ℕ) : ℕ :=
  4 * (n + s) + n * t - (t - 1)

/-- Directed (pre-symmetrized) adjacency predicate of the Section 2 graph `G'`
(`defensive_domination.tex:290–298`, Figure 1):
* tag `0`: `V = {v', v'' | v < n}` (`(0, (v, 0)) = v'`, `(0, (v, 1)) = v''`);
* tag `1`: `E` (`(1, (e, 0))` for `e < es.length`);
* tags `2, 3, 4, 5`: independent sets `I₁, I₂, I₃, I₄`;
* tags `6, 7, 8`: cliques `Q₁, Q₂, Q₄`;
* tag `9`: `I_V = ⋃_{v < n} I_v` (`(9, (v, i))` for `i < t.choose 2`);
* tag `10`: `I'_V = ⋃_{v < n} I'_v` (`(10, (v, i))` for `i < t`). -/
@[expose, nolint defsWithUnderscore]
def sec2Dir (es : List (ℕ × ℕ)) (u w : S2Vert) : Bool :=
  -- Cliques Q_1, Q_2, Q_4
  (decide (u.1 = 6) && decide (w.1 = 6)) ||
  (decide (u.1 = 7) && decide (w.1 = 7)) ||
  (decide (u.1 = 8) && decide (w.1 = 8)) ||
  -- Complete bipartite (I_1, Q_1)
  (decide (u.1 = 2) && decide (w.1 = 6)) ||
  -- Complete bipartite (Q_2, Q_1 ∪ I_2 ∪ E ∪ I_V)
  (decide (u.1 = 7) &&
    (decide (w.1 = 6) || decide (w.1 = 3) || decide (w.1 = 1) || decide (w.1 = 9))) ||
  -- Complete bipartite (V, Q_4 ∪ I_3)
  (decide (u.1 = 0) && (decide (w.1 = 8) || decide (w.1 = 4))) ||
  -- Complete bipartite (Q_4, I_4)
  (decide (u.1 = 8) && decide (w.1 = 5)) ||
  -- Complete bipartite (I_v, I'_v) and ({v', v''}, I_v) for each v
  (decide (u.1 = 9) && decide (w.1 = 10) && decide (u.2.1 = w.2.1)) ||
  (decide (u.1 = 0) && decide (w.1 = 9) && decide (u.2.1 = w.2.1)) ||
  -- Incidence edges between e = (a, b) ∈ E and {a', a'', b', b''} ⊆ V
  (decide (u.1 = 1) && decide (w.1 = 0) &&
    (let p := es.getD u.2.1 (0, 0)
     decide (w.2.1 = p.1) || decide (w.2.1 = p.2)))

/-- Symmetric irreflexive Boolean adjacency of the Section 2 graph `G'`. -/
@[expose, nolint defsWithUnderscore]
def sec2Adj (es : List (ℕ × ℕ)) (u w : S2Vert) : Bool :=
  decide (u ≠ w) && (sec2Dir es u w || sec2Dir es w u)

/-- Symmetry of `sec2Adj`. -/
theorem sec2Adj_symm (es : List (ℕ × ℕ)) (u w : S2Vert) :
    sec2Adj es u w = sec2Adj es w u := by
  simp only [sec2Adj]
  by_cases h : u = w
  · subst h; simp
  · simp [h, Ne.symm h, Bool.or_comm]

/-- Irreflexivity of `sec2Adj`. -/
theorem sec2Adj_irrefl (es : List (ℕ × ℕ)) (u : S2Vert) :
    sec2Adj es u u = false := by
  simp [sec2Adj]

/-- Complete duplicate-free vertex list of the Section 2 gadget `G'` for vertex count `n`,
deletion budget `s`, clique size `t`, edge count `esLen`, and defense budget `ℓ`. -/
@[expose, nolint defsWithUnderscore]
def sec2Verts (n s t esLen ℓ : ℕ) : List S2Vert :=
  let k := n + s
  let ct2 := t * (t - 1) / 2
  let v0 : List S2Vert := (List.range n).flatMap fun v =>
    (List.range 2).map fun c => (0, (v, c))
  let v1 : List S2Vert := (List.range esLen).map fun e => (1, (e, 0))
  let v2 : List S2Vert := (List.range k).map fun i => (2, (i, 0))
  let v3 : List S2Vert := (List.range (k - ct2)).map fun i => (3, (i, 0))
  let v4 : List S2Vert := (List.range (k + ℓ)).map fun i => (4, (i, 0))
  let v5 : List S2Vert := (List.range k).map fun i => (5, (i, 0))
  let v6 : List S2Vert := (List.range k).map fun i => (6, (i, 0))
  let v7 : List S2Vert := (List.range (k - (t + 1))).map fun i => (7, (i, 0))
  let v8 : List S2Vert := (List.range k).map fun i => (8, (i, 0))
  let v9 : List S2Vert := (List.range n).flatMap fun v =>
    (List.range ct2).map fun i => (9, (v, i))
  let v10 : List S2Vert := (List.range n).flatMap fun v =>
    (List.range t).map fun i => (10, (v, i))
  (((((((((v0 ++ v1) ++ v2) ++ v3) ++ v4) ++ v5) ++ v6) ++ v7) ++ v8) ++ v9) ++ v10

/-- Membership and duplicate-freeness specification for `sec2Verts n s t esLen ℓ`. -/
@[expose, nolint defsWithUnderscore]
def IsSec2VertList (n s t esLen ℓ : ℕ) (svs : List S2Vert) : Prop :=
  let k := n + s
  let ct2 := t * (t - 1) / 2
  svs.Nodup ∧ ∀ u : S2Vert, u ∈ svs ↔
    (∃ v < n, ∃ c < 2, u = (0, (v, c))) ∨
    (∃ e < esLen, u = (1, (e, 0))) ∨
    (∃ i < k, u = (2, (i, 0))) ∨
    (∃ i < k - ct2, u = (3, (i, 0))) ∨
    (∃ i < k + ℓ, u = (4, (i, 0))) ∨
    (∃ i < k, u = (5, (i, 0))) ∨
    (∃ i < k, u = (6, (i, 0))) ∨
    (∃ i < k - (t + 1), u = (7, (i, 0))) ∨
    (∃ i < k, u = (8, (i, 0))) ∨
    (∃ v < n, ∃ i < ct2, u = (9, (v, i))) ∨
    (∃ v < n, ∃ i < t, u = (10, (v, i)))

/-- `sec2Verts n s t esLen ℓ` satisfies `IsSec2VertList`. -/
theorem isSec2VertList_sec2Verts (n s t esLen ℓ : ℕ) :
    IsSec2VertList n s t esLen ℓ (sec2Verts n s t esLen ℓ) := by
  refine ⟨?_, fun u => by
    simp only [sec2Verts, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      @eq_comm S2Vert _ u, or_assoc]⟩
  have h1d : ∀ (T m : ℕ), ((List.range m).map fun i => ((T, (i, 0)) : S2Vert)).Nodup ∧
      ∀ u ∈ ((List.range m).map fun i => ((T, (i, 0)) : S2Vert)), u.1 = T :=
    fun T m => ⟨List.nodup_range.map fun _ _ h => by simpa using h,
      fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; rfl⟩
  have h2d : ∀ (T m₁ m₂ : ℕ),
      ((List.range m₁).flatMap fun v =>
        (List.range m₂).map fun i => ((T, (v, i)) : S2Vert)).Nodup ∧
      ∀ u ∈ ((List.range m₁).flatMap fun v =>
        (List.range m₂).map fun i => ((T, (v, i)) : S2Vert)), u.1 = T :=
    fun T m₁ m₂ => ⟨nodup_range_flatMap m₁
      (fun v _ => List.nodup_range.map fun _ _ h => by simpa using h)
      (fun v₁ v₂ hne _ h₁ h₂ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
        exact hne (congrArg (fun z : S2Vert => z.2.1) e).symm),
      fun u hu => by
        simp only [List.mem_flatMap, List.mem_map] at hu; obtain ⟨_, _, _, _, rfl⟩ := hu; rfl⟩
  have s0 : ((List.range n).flatMap fun v =>
        (List.range 2).map fun c => ((0, (v, c)) : S2Vert)).Nodup ∧
      ∀ u ∈ ((List.range n).flatMap fun v =>
        (List.range 2).map fun c => ((0, (v, c)) : S2Vert)), u.1 < 1 :=
    ⟨(h2d 0 n 2).1, fun u hu => by rw [(h2d 0 n 2).2 u hu]; exact Nat.zero_lt_one⟩
  have s1 := nodup_append_tag s0.1 (h1d 1 esLen).1 s0.2 (h1d 1 esLen).2
  have s2 := nodup_append_tag s1.1 (h1d 2 (n + s)).1 s1.2 (h1d 2 (n + s)).2
  have s3 := nodup_append_tag s2.1 (h1d 3 (n + s - t * (t - 1) / 2)).1 s2.2 (h1d 3 _).2
  have s4 := nodup_append_tag s3.1 (h1d 4 (n + s + ℓ)).1 s3.2 (h1d 4 _).2
  have s5 := nodup_append_tag s4.1 (h1d 5 (n + s)).1 s4.2 (h1d 5 _).2
  have s6 := nodup_append_tag s5.1 (h1d 6 (n + s)).1 s5.2 (h1d 6 _).2
  have s7 := nodup_append_tag s6.1 (h1d 7 (n + s - (t + 1))).1 s6.2 (h1d 7 _).2
  have s8 := nodup_append_tag s7.1 (h1d 8 (n + s)).1 s7.2 (h1d 8 _).2
  have s9 := nodup_append_tag s8.1 (h2d 9 n (t * (t - 1) / 2)).1 s8.2 (h2d 9 _ _).2
  exact (nodup_append_tag s9.1 (h2d 10 n t).1 s9.2 (h2d 10 n t).2).1

/-- Specification that `es : List (ℕ × ℕ)` lists the undirected edges of `FG : SimpleGraph (Fin n)`
once each as strictly ordered pairs `(i, j)` with `i < j < n`. -/
@[expose, nolint defsWithUnderscore]
def IsSec2EdgeList {n : ℕ} (FG : _root_.SimpleGraph (Fin n))
    (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ (∀ p ∈ es, p.1 < p.2 ∧ p.2 < n) ∧
    ∀ i j : Fin n, i.1 < j.1 → ((i.1, j.1) ∈ es ↔ FG.Adj i j)

/-- Canonical edge list `canonEdges G vs` of a graph `G` with duplicate-free vertex list `vs`. -/
@[expose, nolint defsWithUnderscore]
def sec2CanonEdges (G : Graph) (vs : List ℕ) : List (ℕ × ℕ) :=
  (List.range vs.length).flatMap fun i =>
    ((List.range vs.length).filter fun j =>
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)

/-- `sec2CanonEdges G vs` satisfies `IsSec2EdgeList` for the pullback of `G.toSimpleGraph` along
`vs`. -/
theorem isSec2EdgeList_sec2CanonEdges (G : Graph) (vs : List ℕ) :
    IsSec2EdgeList (_root_.SimpleGraph.fromRel fun i j : Fin vs.length =>
      G.toSimpleGraph.Adj vs[i.1] vs[j.1]) (sec2CanonEdges G vs) := by
  refine ⟨nodup_range_flatMap vs.length
    (fun i _ => (List.nodup_range.filter _).map fun _ _ h => by simpa using h)
    (fun i₁ i₂ hne _ h₁ h₂ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁; obtain ⟨_, _, e⟩ := List.mem_map.mp h₂
      exact hne (congrArg Prod.fst e).symm),
    fun p hp => ?_, fun i j hij => ?_⟩
  · simp only [sec2CanonEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨a, _, b, ⟨hb, hab, _⟩, rfl⟩ := hp
    exact ⟨hab, hb⟩
  · simp only [sec2CanonEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, _, _, ⟨_, _, hadj⟩, rfl, rfl⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
        List.getElem?_eq_getElem j.2, Option.getD_some, Graph.adjBool_eq_true_iff] at hadj
      exact ⟨fun e => Nat.ne_of_lt hij (congrArg Fin.val e), .inl hadj⟩
    · rintro ⟨_, hadj | hadj⟩
      · refine ⟨i.1, i.2, j.1, ⟨j.2, hij, ?_⟩, rfl, rfl⟩
        simp [List.getD_eq_getElem?_getD, i.2, j.2, Graph.adjBool_eq_true_iff, hadj]
      · refine ⟨i.1, i.2, j.1, ⟨j.2, hij, ?_⟩, rfl, rfl⟩
        simp [List.getD_eq_getElem?_getD, i.2, j.2, Graph.adjBool_eq_true_iff, hadj.symm]

private theorem fin_eq_idxOf_of_getElem {β : Type*} [DecidableEq β] {l : List β}
    (hnd : l.Nodup) {u : Fin l.length} {x : β} (hx : x ∈ l) (he : l[u.1] = x) :
    (⟨l.idxOf x, List.idxOf_lt_length_of_mem hx⟩ : Fin l.length) = u :=
  by
    subst he
    have hi : l.idxOf l[u.1] < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem u.2)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (h := hnd) (hi := hi) (hj := u.2)).mp
      (List.getElem_idxOf hi))

private theorem card_filter_tag1 {n s t esLen ℓ : ℕ} {svs : List S2Vert}
    (hsvs : IsSec2VertList n s t esLen ℓ svs) (T m : ℕ)
    (hm : ∀ i < m, ((T, (i, 0)) : S2Vert) ∈ svs)
    (honly : ∀ u : S2Vert, u ∈ svs → u.1 = T → u.2.1 < m ∧ u.2.2 = 0) :
    ((Finset.univ : Finset (Fin svs.length)).filter fun u => svs[u.1].1 = T).card = m := by
  symm
  rw [← Fintype.card_fin m, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin m) _ => ⟨svs.idxOf (T, (i.1, 0)),
      List.idxOf_lt_length_of_mem (hm i.1 i.2)⟩)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [List.getElem_idxOf]⟩)
    (fun i₁ _ i₂ _ he => Fin.ext (by
      have := congrArg (fun z : Fin svs.length => svs[z.1].2.1) he
      simpa only [List.getElem_idxOf] using this))
    fun u hu => ?_
  have htT := (Finset.mem_filter.mp hu).2
  obtain ⟨hlt, hz⟩ := honly svs[u.1] (List.getElem_mem u.2) htT
  refine ⟨⟨svs[u.1].2.1, hlt⟩, Finset.mem_univ _,
    fin_eq_idxOf_of_getElem hsvs.1 (hm _ hlt) (Prod.ext htT (Prod.ext rfl hz))⟩

private theorem card_filter_tag2 {n s t esLen ℓ : ℕ} {svs : List S2Vert}
    (hsvs : IsSec2VertList n s t esLen ℓ svs) (T v m : ℕ)
    (hm : ∀ i < m, ((T, (v, i)) : S2Vert) ∈ svs)
    (honly : ∀ u : S2Vert, u ∈ svs → u.1 = T → u.2.1 = v → u.2.2 < m) :
    ((Finset.univ : Finset (Fin svs.length)).filter fun u =>
      svs[u.1].1 = T ∧ svs[u.1].2.1 = v).card = m := by
  symm
  rw [← Fintype.card_fin m, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin m) _ => ⟨svs.idxOf (T, (v, i.1)),
      List.idxOf_lt_length_of_mem (hm i.1 i.2)⟩)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [List.getElem_idxOf]; exact ⟨rfl,
      rfl⟩⟩)
    (fun i₁ _ i₂ _ he => Fin.ext (by
      have := congrArg (fun z : Fin svs.length => svs[z.1].2.2) he
      simpa only [List.getElem_idxOf] using this))
    fun u hu => ?_
  obtain ⟨htT, hv⟩ := (Finset.mem_filter.mp hu).2
  have hlt := honly svs[u.1] (List.getElem_mem u.2) htT hv
  refine ⟨⟨svs[u.1].2.2, hlt⟩, Finset.mem_univ _,
    fin_eq_idxOf_of_getElem hsvs.1 (hm _ hlt) (Prod.ext htT (Prod.ext hv rfl))⟩

private theorem tag_props {n s t esLen ℓ : ℕ} {svs : List S2Vert}
    (hsvs : IsSec2VertList n s t esLen ℓ svs) (u : S2Vert) (hu : u ∈ svs) :
    (u.1 = 0 → u.2.1 < n ∧ u.2.2 < 2) ∧
    (u.1 = 1 → u.2.1 < esLen ∧ u.2.2 = 0) ∧
    (u.1 = 2 → u.2.1 < n + s ∧ u.2.2 = 0) ∧
    (u.1 = 3 → u.2.1 < n + s - t * (t - 1) / 2 ∧ u.2.2 = 0) ∧
    (u.1 = 4 → u.2.1 < n + s + ℓ ∧ u.2.2 = 0) ∧
    (u.1 = 5 → u.2.1 < n + s ∧ u.2.2 = 0) ∧
    (u.1 = 6 → u.2.1 < n + s ∧ u.2.2 = 0) ∧
    (u.1 = 7 → u.2.1 < n + s - (t + 1) ∧ u.2.2 = 0) ∧
    (u.1 = 8 → u.2.1 < n + s ∧ u.2.2 = 0) ∧
    (u.1 = 9 → u.2.1 < n ∧ u.2.2 < t * (t - 1) / 2) ∧
    (u.1 = 10 → u.2.1 < n ∧ u.2.2 < t) ∧
    u.1 ≤ 10 := by
  rcases (hsvs.2 u).mp hu with
    ⟨v, hv, c, hc, rfl⟩ | ⟨e, he, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨v, hv, i, hi, rfl⟩ | ⟨v, hv, i, hi, rfl⟩ <;> simp [*]

/-! ### 4. Forward soundness of Section 2 reduction (`defensive_domination.tex:301–340`) -/

/-- **Parametric forward soundness** of the Section 2 gadget (`defensive_domination.tex:301–340`):
given any `K_t`-hitting set `X ⊆ V(G)` with `s ≤ |X|`, setting
`D := Q₁ ∪ Q₂ ∪ Q₄ ∪ I'_V ∪ {v' | v < n} ∪ {v'' | v ∈ X}` yields an `(n + s)`-defensive dominating
set of exact size `3(n + s) - (t + 1) + n t + n + |X|`. When `|X| = s`, this equals
`sec2DefenseBudget n s t = 4(n + s) + n t - (t + 1)`; when `|X| = s + 2` (as on `(K₆, 1, 4)`), this
equals `sec2PaperDefenseBudget n s t = 4(n + s) + n t - (t - 1)`. -/
private theorem card_sec2_defParts {n s t esLen ℓ : ℕ} {svs : List S2Vert}
    (hsvs : IsSec2VertList n s t esLen ℓ svs) :
    ((Finset.univ : Finset (Fin svs.length)).filter fun u => svs[u.1].1 = 6).card = n + s ∧
    ((Finset.univ : Finset (Fin svs.length)).filter fun u => svs[u.1].1 = 7).card =
      n + s - (t + 1) ∧
    ((Finset.univ : Finset (Fin svs.length)).filter fun u => svs[u.1].1 = 8).card = n + s ∧
    (∀ v : Fin n, ((Finset.univ : Finset (Fin svs.length)).filter fun u =>
      svs[u.1].1 = 10 ∧ svs[u.1].2.1 = v.1).card = t) :=
  ⟨card_filter_tag1 hsvs 6 (n + s)
      (fun i hi => (hsvs.2 _).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩))))))))
      fun u hu => (tag_props hsvs u hu).2.2.2.2.2.2.1,
    card_filter_tag1 hsvs 7 (n + s - (t + 1))
      (fun i hi => (hsvs.2 _).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi,
        rfl⟩)))))))))
      fun u hu => (tag_props hsvs u hu).2.2.2.2.2.2.2.1,
    card_filter_tag1 hsvs 8 (n + s)
      (fun i hi => (hsvs.2 _).mpr
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩))))))))))
      fun u hu => (tag_props hsvs u hu).2.2.2.2.2.2.2.2.1,
    fun v => card_filter_tag2 hsvs 10 v.1 t
      (fun i hi => (hsvs.2 _).mpr
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨v.1, v.2, i, hi,
          rfl⟩)))))))))))
      fun u hu ht10 _ => ((tag_props hsvs u hu).2.2.2.2.2.2.2.2.2.2.1 ht10).2⟩

private theorem card_sec2_I2 {n s t esLen ℓ : ℕ} {svs : List S2Vert}
    (hsvs : IsSec2VertList n s t esLen ℓ svs) :
    ((Finset.univ : Finset (Fin svs.length)).filter fun u => svs[u.1].1 = 3).card =
      n + s - t.choose 2 := by
  rw [Nat.choose_two_right]
  exact card_filter_tag1 hsvs 3 (n + s - t * (t - 1) / 2)
    (fun i hi => (hsvs.2 _).mpr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))))
    fun u hu => (tag_props hsvs u hu).2.2.2.1

private theorem sec2_edge_span_bound {n t m : ℕ} {FG : _root_.SimpleGraph (Fin n)}
    {es : List (ℕ × ℕ)} {svs : List S2Vert} (ht : 4 ≤ t) (hE : IsSec2EdgeList FG es)
    (hnd : svs.Nodup) {X : Finset (Fin n)}
    (hno : ∀ Q : Finset (Fin n), Disjoint Q X → ¬ FG.IsNClique t Q)
    {AE : Finset (Fin m)} (f : Fin m → Fin svs.length) (hf : Function.Injective f)
    (he0 : AE.Nonempty)
    (htag1 : ∀ u ∈ AE, svs[(f u).1].1 = 1 ∧ svs[(f u).1].2.1 < es.length ∧ svs[(f u).1].2.2 = 0)
    {k a2 aip : ℕ} (htk : t + 1 < k) (hct : t.choose 2 < k)
    (ha2 : a2 ≤ k - t.choose 2) (hsum : aip + a2 + AE.card ≤ k) :
    ∃ S : Finset (Fin n),
      (∀ v ∈ S, ∃ u ∈ AE, v.1 = (es.getD svs[(f u).1].2.1 (0, 0)).1 ∨
        v.1 = (es.getD svs[(f u).1].2.1 (0, 0)).2) ∧
      (aip + a2 + AE.card ≤ aip + (k - (t + 1)) + S.card ∨
        (∃ w ∈ S, w ∈ X ∧ aip + a2 + AE.card ≤ aip + (k - (t + 1)) + (S.card + 1))) := by
  classical
  have he_lt : ∀ u ∈ AE, svs[(f u).1].2.1 < es.length := fun u hu => (htag1 u hu).2.1
  let ep1 : ∀ u ∈ AE, Fin n := fun u hu =>
    let hp := hE.2.1 (es[svs[(f u).1].2.1]'(he_lt u hu)) (List.getElem_mem (he_lt u hu))
    ⟨(es[svs[(f u).1].2.1]'(he_lt u hu)).1, lt_trans hp.1 hp.2⟩
  let ep2 : ∀ u ∈ AE, Fin n := fun u hu =>
    ⟨(es[svs[(f u).1].2.1]'(he_lt u hu)).2,
      (hE.2.1 (es[svs[(f u).1].2.1]'(he_lt u hu)) (List.getElem_mem (he_lt u hu))).2⟩
  have hep_lt : ∀ u (hu : u ∈ AE), (ep1 u hu).1 < (ep2 u hu).1 := fun u hu =>
    (hE.2.1 (es[svs[(f u).1].2.1]'(he_lt u hu)) (List.getElem_mem (he_lt u hu))).1
  let S : Finset (Fin n) := Finset.univ.filter fun v =>
    ∃ u, ∃ hu : u ∈ AE, v = ep1 u hu ∨ v = ep2 u hu
  have hSmem : ∀ v ∈ S, ∃ u ∈ AE, v.1 = (es.getD svs[(f u).1].2.1 (0, 0)).1 ∨
      v.1 = (es.getD svs[(f u).1].2.1 (0, 0)).2 := fun v hv => by
    obtain ⟨u, hu, hve⟩ := (Finset.mem_filter.mp hv).2
    refine ⟨u, hu, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (he_lt u hu), Option.getD_some]
    exact hve.imp (congrArg Fin.val) (congrArg Fin.val)
  let pairs := (S ×ˢ S).filter fun p : Fin n × Fin n => p.1.1 < p.2.1
  let toPair : {u // u ∈ AE} → Fin n × Fin n := fun u => (ep1 u.1 u.2, ep2 u.1 u.2)
  have htoPair_mem : ∀ u ∈ AE.attach, toPair u ∈ pairs := fun u _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1, u.2, .inl rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1, u.2, .inr rfl⟩⟩, hep_lt u.1 u.2⟩
  have htoPair_inj : Set.InjOn toPair AE.attach := fun u₁ _ u₂ _ he => Subtype.ext (hf (by
    have hl₁ := he_lt u₁.1 u₁.2; have hl₂ := he_lt u₂.1 u₂.2
    have he1 : (es[svs[(f u₁.1).1].2.1]'hl₁).1 = (es[svs[(f u₂.1).1].2.1]'hl₂).1 :=
      congrArg (fun p => p.1.1) he
    have he2 : (es[svs[(f u₁.1).1].2.1]'hl₁).2 = (es[svs[(f u₂.1).1].2.1]'hl₂).2 :=
      congrArg (fun p => p.2.1) he
    have hidx : svs[(f u₁.1).1].2.1 = svs[(f u₂.1).1].2.1 :=
      (List.Nodup.getElem_inj_iff (h := hE.1) (hi := hl₁) (hj := hl₂)).mp (Prod.ext he1 he2)
    obtain ⟨ht₁, _, hz₁⟩ := htag1 u₁.1 u₁.2
    obtain ⟨ht₂, _, hz₂⟩ := htag1 u₂.1 u₂.2
    exact Fin.ext ((List.Nodup.getElem_inj_iff (h := hnd) (hi := (f u₁.1).2) (hj := (f u₂.1).2)).mp
      (Prod.ext (ht₁.trans ht₂.symm) (Prod.ext hidx (hz₁.trans hz₂.symm))))))
  have hAE_le_S : AE.card ≤ S.card.choose 2 := by
    rw [← card_strictPairs_fin S, ← Finset.card_attach (s := AE)]
    exact Finset.card_le_card_of_injOn toPair htoPair_mem htoPair_inj
  have hct_rec : t.choose 2 = (t - 1).choose 2 + (t - 1) := choose_two_eq_pred_add (by omega)
  refine ⟨S, hSmem, ?_⟩
  by_cases hsmall : AE.card ≤ (t - 1).choose 2
  · obtain ⟨e0, he0'⟩ := he0
    have hne : ep1 e0 he0' ≠ ep2 e0 he0' := fun e =>
      Nat.ne_of_lt (hep_lt e0 he0') (congrArg Fin.val e)
    have hS2 : 2 ≤ S.card := by
      rw [← Finset.card_pair hne]
      refine Finset.card_le_card fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, e0, he0', by simpa using hv⟩
    exact .inl (by omega)
  · have hSt : t ≤ S.card := by
      by_contra hlt
      have := hAE_le_S.trans (Nat.choose_le_choose 2 (show S.card ≤ t - 1 by omega))
      omega
    by_cases hmed : AE.card < t.choose 2
    · exact .inl (by omega)
    · by_cases hbigS : t + 1 ≤ S.card
      · exact .inl (by omega)
      · have hSeq : S.card = t := by omega
        have himg_eq : AE.attach.image toPair = pairs :=
          Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr htoPair_mem) (by
            rw [Finset.card_image_of_injOn htoPair_inj, Finset.card_attach,
              card_strictPairs_fin S, hSeq]; omega)
        have hScl : FG.IsNClique t S := ⟨fun v₁ hv₁ v₂ hv₂ hne => by
          have hadj_lt : ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → FG.Adj a b := fun a ha b hb hab => by
            have hm : (a, b) ∈ AE.attach.image toPair :=
              himg_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
            obtain ⟨u, _, he⟩ := Finset.mem_image.mp hm
            have hlu := he_lt u.1 u.2
            have h1 : (es[svs[(f u.1).1].2.1]'hlu).1 = a.1 := congrArg (fun p => p.1.1) he
            have h2 : (es[svs[(f u.1).1].2.1]'hlu).2 = b.1 := congrArg (fun p => p.2.1) he
            refine (hE.2.2 a b hab).mp ?_
            rw [← h1, ← h2]; exact List.getElem_mem hlu
          rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
          · exact hadj_lt v₁ hv₁ v₂ hv₂ hlt
          · exact (hadj_lt v₂ hv₂ v₁ hv₁ hgt).symm, hSeq⟩
        obtain ⟨w, hwS, hwX⟩ := Finset.not_disjoint_iff.mp fun hdj => hno S hdj hScl
        exact .inr ⟨w, hwS, hwX, by omega⟩

private theorem sec2_fwd_case5 {n s t ℓ : ℕ} {FG : _root_.SimpleGraph (Fin n)}
    {es : List (ℕ × ℕ)} {svs : List S2Vert} (ht : 4 ≤ t) (hct : t.choose 2 < n + s)
    (hE : IsSec2EdgeList FG es) (hsvs : IsSec2VertList n s t es.length ℓ svs)
    {X : Finset (Fin n)} (hno : ∀ Q : Finset (Fin n), Disjoint Q X → ¬ FG.IsNClique t Q)
    (SG : _root_.SimpleGraph (Fin svs.length)) (D A : Finset (Fin svs.length))
    (hAk : A.card ≤ n + s)
    (hnbr : ∀ {a d : Fin svs.length}, a ∈ A →
      (d = a ∨ sec2Dir es svs[a.1] svs[d.1] = true ∨ sec2Dir es svs[d.1] svs[a.1] = true) →
      d ∈ closedNbrFinset SG A)
    (mkV : Fin n → ∀ c, c < 2 → Fin svs.length)
    (hmkV : ∀ v c hc, svs[(mkV v c hc).1] = (0, (v.1, c)))
    (hmkV_inj : ∀ c hc, Function.Injective fun v : Fin n => mkV v c hc)
    (hQ2_D : ∀ u : Fin svs.length, svs[u.1].1 = 7 → u ∈ D)
    (hIp_D : ∀ u : Fin svs.length, svs[u.1].1 = 10 → u ∈ D)
    (hVp_D : ∀ v : Fin n, mkV v 0 (by omega) ∈ D)
    (hVpp_D : ∀ v ∈ X, mkV v 1 (by omega) ∈ D)
    (hAtags : ∀ a ∈ A, svs[a.1].1 = 1 ∨ svs[a.1].1 = 3 ∨ svs[a.1].1 = 10) :
    A.card ≤ (D ∩ closedNbrFinset SG A).card := by
  classical
  let k := n + s
  have htk : t + 1 < k := lt_trans (add_one_lt_choose_two ht) hct
  let Q2 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 7
  have hQ2c : Q2.card = k - (t + 1) := (card_sec2_defParts hsvs).2.1
  let AIp := A.filter fun a => svs[a.1].1 = 10
  let A2 := A.filter fun a => svs[a.1].1 = 3
  let AE := A.filter fun a => svs[a.1].1 = 1
  have hAsplit : A.card = AIp.card + A2.card + AE.card := by
    have hun : A = (AIp ∪ A2) ∪ AE := by
      ext a; simp only [AIp, A2, AE, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun ha => ?_, fun h => h.elim (fun h => h.elim And.left And.left) And.left⟩
      rcases hAtags a ha with h1 | h3 | h10
      · exact .inr ⟨ha, h1⟩
      · exact .inl (.inr ⟨ha, h3⟩)
      · exact .inl (.inl ⟨ha, h10⟩)
    have hd1 : Disjoint AIp A2 := Finset.disjoint_left.mpr fun a h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (AIp ∪ A2) AE := Finset.disjoint_left.mpr fun a h1 h2 => by
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
    rw [hun, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hAIp_sub : AIp ⊆ D ∩ closedNbrFinset SG A := fun a ha =>
    Finset.mem_inter.mpr ⟨hIp_D a (Finset.mem_filter.mp ha).2,
      hnbr (Finset.mem_filter.mp ha).1 (.inl rfl)⟩
  have hA2_le : A2.card ≤ k - t.choose 2 := by
    rw [← card_sec2_I2 hsvs]
    exact Finset.card_le_card fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
  rcases AE.eq_empty_or_nonempty with hAE0 | ⟨e0, he0⟩
  · rw [hAE0, Finset.card_empty, add_zero] at hAsplit
    rcases A2.eq_empty_or_nonempty with hA20 | ⟨a2, ha2⟩
    · rw [hAsplit, hA20, Finset.card_empty, add_zero]
      exact Finset.card_le_card hAIp_sub
    · have hQ2_sub : Q2 ⊆ D ∩ closedNbrFinset SG A := fun d hd =>
        Finset.mem_inter.mpr ⟨hQ2_D d (Finset.mem_filter.mp hd).2,
          hnbr (Finset.mem_filter.mp ha2).1 (.inr (.inr (by
            dsimp only [sec2Dir]
            simp [(Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp ha2).2])))⟩
      have hdj : Disjoint AIp Q2 := Finset.disjoint_left.mpr fun u h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have h1 := add_one_lt_choose_two ht
      refine le_trans (by omega : A.card ≤ AIp.card + Q2.card) ?_
      rw [← Finset.card_union_of_disjoint hdj]
      exact Finset.card_le_card (Finset.union_subset hAIp_sub hQ2_sub)
  · have hQ2_sub : Q2 ⊆ D ∩ closedNbrFinset SG A := fun d hd =>
      Finset.mem_inter.mpr ⟨hQ2_D d (Finset.mem_filter.mp hd).2,
        hnbr (Finset.mem_filter.mp he0).1 (.inr (.inr (by
          dsimp only [sec2Dir]
          simp [(Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp he0).2])))⟩
    obtain ⟨S, hSmem, hScase⟩ := sec2_edge_span_bound ht hE hsvs.1 hno id Function.injective_id
      ⟨e0, he0⟩ (fun u hu =>
        let ht1 := (Finset.mem_filter.mp hu).2
        ⟨ht1, (tag_props hsvs _ (List.getElem_mem u.2)).2.1 ht1⟩)
      htk hct hA2_le (hAsplit ▸ hAk)
    have hSV_nbr : ∀ v ∈ S, ∀ c (hc : c < 2), mkV v c hc ∈ closedNbrFinset SG A :=
      fun v hv c hc => by
        obtain ⟨u, hu, hve⟩ := hSmem v hv
        refine hnbr (Finset.mem_filter.mp hu).1 (.inr (.inl ?_))
        have htu := (Finset.mem_filter.mp hu).2
        dsimp only [sec2Dir, id] at hve ⊢
        simp only [htu, hmkV, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        exact .inr hve
    let DV_S : Finset (Fin svs.length) := S.image fun v => mkV v 0 (by omega)
    have hDVS_card : DV_S.card = S.card := Finset.card_image_of_injective _ (hmkV_inj 0 (by omega))
    have hDVS_sub : DV_S ⊆ D ∩ closedNbrFinset SG A := fun d hd => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_inter.mpr ⟨hVp_D v, hSV_nbr v hv 0 (by omega)⟩
    have hDVS_tag0 : ∀ d ∈ DV_S, svs[d.1].1 = 0 := fun d hd => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hd; simp [hmkV]
    have hdj_base : ∀ W : Finset (Fin svs.length), (∀ d ∈ W, svs[d.1].1 = 0) →
        ((AIp ∪ Q2) ∪ W).card = AIp.card + Q2.card + W.card := fun W hW => by
      have hd1 : Disjoint AIp Q2 := Finset.disjoint_left.mpr fun u h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (AIp ∪ Q2) W := Finset.disjoint_left.mpr fun u h1 h2 => by
        have := hW u h2
        rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    rcases hScase with hle | ⟨w, hwS, hwX, hle⟩
    · refine (hAsplit.trans_le (hle.trans_eq ?_)).trans (Finset.card_le_card
        (Finset.union_subset (Finset.union_subset hAIp_sub hQ2_sub) hDVS_sub))
      rw [hdj_base DV_S hDVS_tag0, hQ2c, hDVS_card]
    · let wpp := mkV w 1 (by omega)
      have hwpp_not : wpp ∉ DV_S := fun hm => by
        obtain ⟨v, _, he⟩ := Finset.mem_image.mp hm
        have := congrArg (fun z : Fin svs.length => svs[z.1].2.2) he
        simp [wpp, hmkV] at this
      have hwpp_mem : wpp ∈ D ∩ closedNbrFinset SG A :=
        Finset.mem_inter.mpr ⟨hVpp_D w hwX, hSV_nbr w hwS 1 (by omega)⟩
      refine (hAsplit.trans_le (hle.trans_eq ?_)).trans (Finset.card_le_card
        (Finset.union_subset (Finset.union_subset hAIp_sub hQ2_sub)
          (Finset.insert_subset hwpp_mem hDVS_sub)))
      rw [hdj_base (insert wpp DV_S) fun d hd => (Finset.mem_insert.mp hd).elim
        (fun e => by simp [e, wpp, hmkV]) (hDVS_tag0 d),
        Finset.card_insert_of_notMem hwpp_not, hQ2c, hDVS_card]

theorem sec2_fwd {n s t ℓ : ℕ} {FG : _root_.SimpleGraph (Fin n)} {es : List (ℕ × ℕ)}
    {svs : List S2Vert} (ht : 4 ≤ t) (hct : t.choose 2 < n + s)
    (hE : IsSec2EdgeList FG es) (hsvs : IsSec2VertList n s t es.length ℓ svs)
    {X : Finset (Fin n)} (hsX : s ≤ X.card)
    (hno : ∀ Q : Finset (Fin n), Disjoint Q X → ¬ FG.IsNClique t Q) :
    let SG : _root_.SimpleGraph (Fin svs.length) :=
      _root_.SimpleGraph.fromRel fun u w => sec2Adj es svs[u.1] svs[w.1] = true
    ∃ D : Finset (Fin svs.length),
      D.card = 3 * (n + s) - (t + 1) + n * t + n + X.card ∧
      IsDefensiveDominatingSet SG (n + s) D := by
  classical
  intro SG
  let k := n + s
  have ht1_lt : t + 1 < t.choose 2 := add_one_lt_choose_two ht
  have htk : t + 1 < k := lt_trans ht1_lt hct
  have hct_eq : t.choose 2 = t * (t - 1) / 2 := Nat.choose_two_right t
  have hadj_of_dir : ∀ {u w : Fin svs.length}, u ≠ w →
      (sec2Dir es svs[u.1] svs[w.1] = true ∨ sec2Dir es svs[w.1] svs[u.1] = true) →
      SG.Adj u w := fun {u w} hne hd => by
    simp only [SG, SimpleGraph.fromRel_adj]
    refine ⟨hne, .inl (Bool.and_eq_true_iff.mpr ⟨decide_eq_true fun e =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hsvs.1).mp e)), Bool.or_eq_true_iff.mpr hd⟩)⟩
  have hnbr : ∀ {A : Finset (Fin svs.length)} {a d : Fin svs.length}, a ∈ A →
      (d = a ∨ sec2Dir es svs[a.1] svs[d.1] = true ∨ sec2Dir es svs[d.1] svs[a.1] = true) →
      d ∈ closedNbrFinset SG A := fun {A a d} ha h => by
    refine mem_closedNbrFinset.mpr ⟨a, ha, ?_⟩
    by_cases hda : d = a
    · exact .inl hda
    · exact .inr (hadj_of_dir (Ne.symm hda) (h.resolve_left hda))
  let Q1 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 6
  let Q2 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 7
  let Q4 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 8
  let Ip : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 10
  let Vp : Finset (Fin svs.length) := Finset.univ.filter fun u =>
    svs[u.1].1 = 0 ∧ svs[u.1].2.2 = 0
  let Vpp : Finset (Fin svs.length) := Finset.univ.filter fun u =>
    svs[u.1].1 = 0 ∧ svs[u.1].2.2 = 1 ∧ ∃ v ∈ X, svs[u.1].2.1 = v.1
  let D : Finset (Fin svs.length) := ((((Q1 ∪ Q2) ∪ Q4) ∪ Ip) ∪ Vp) ∪ Vpp
  obtain ⟨hQ1c', hQ2c', hQ4c', hIpv_c⟩ := card_sec2_defParts hsvs
  have hQ1c : Q1.card = k := hQ1c'
  have hQ2c : Q2.card = k - (t + 1) := hQ2c'
  have hQ4c : Q4.card = k := hQ4c'
  have hIpc : Ip.card = n * t := by
    have hun : Ip = Finset.univ.biUnion fun v : Fin n =>
        Finset.univ.filter fun u : Fin svs.length => svs[u.1].1 = 10 ∧ svs[u.1].2.1 = v.1 := by
      ext u; simp only [Ip, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun h => ⟨⟨svs[u.1].2.1,
          ((tag_props hsvs _ (List.getElem_mem u.2)).2.2.2.2.2.2.2.2.2.2.1 h).1⟩, h, rfl⟩,
        fun ⟨_, h, _⟩ => h⟩
    rw [hun, Finset.card_biUnion fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun u h₁ h₂ =>
      hne (Fin.ext ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2))]
    simp [hIpv_c]
  obtain ⟨mkV, hmkV⟩ : ∃ mkV : Fin n → ∀ c, c < 2 → Fin svs.length,
      ∀ v c hc, svs[(mkV v c hc).1] = (0, (v.1, c)) :=
    ⟨fun v c hc => ⟨svs.idxOf (0, (v.1, c)),
      List.idxOf_lt_length_of_mem ((hsvs.2 _).mpr (.inl ⟨v.1, v.2, c, hc, rfl⟩))⟩,
      fun _ _ _ => List.getElem_idxOf _⟩
  have hmkV_inj : ∀ c hc, Function.Injective fun v : Fin n => mkV v c hc := fun c hc v₁ v₂ he =>
    Fin.ext (by
      have := congrArg (fun z : Fin svs.length => svs[z.1].2.1) he
      simpa only [hmkV] using this)
  have hVp_eq : Vp = Finset.univ.image fun v : Fin n => mkV v 0 (by omega) := by
    ext u; simp only [Vp, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨ht0, hc0⟩ => ?_, fun ⟨v, he⟩ => by subst he; simp [hmkV]⟩
    have hvlt := ((tag_props hsvs _ (List.getElem_mem u.2)).1 ht0).1
    have hveq : svs[(mkV ⟨svs[u.1].2.1, hvlt⟩ 0 (by omega)).1] = svs[u.1] := by
      rw [hmkV]; exact Prod.ext ht0.symm (Prod.ext rfl hc0.symm)
    exact ⟨⟨svs[u.1].2.1, hvlt⟩, Fin.ext ((List.Nodup.getElem_inj_iff hsvs.1).mp hveq)⟩
  have hVpp_eq : Vpp = X.image fun v : Fin n => mkV v 1 (by omega) := by
    ext u; simp only [Vpp, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨ht0, hc1, v, hvX, hveq⟩ => ⟨v, hvX,
        Fin.ext ((List.Nodup.getElem_inj_iff (h := hsvs.1)
          (hi := (mkV v 1 (by omega)).2) (hj := u.2)).mp ?_)⟩,
      fun ⟨v, hvX, he⟩ => by subst he; rw [hmkV]; exact ⟨rfl, rfl, v, hvX, rfl⟩⟩
    rw [hmkV]; exact Prod.ext ht0.symm (Prod.ext hveq.symm hc1.symm)
  have hVpc : Vp.card = n := by
    rw [hVp_eq, Finset.card_image_of_injective _ (hmkV_inj 0 (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have hVppc : Vpp.card = X.card := by
    rw [hVpp_eq, Finset.card_image_of_injective _ (hmkV_inj 1 (by omega))]
  have hDcard : D.card = 3 * k - (t + 1) + n * t + n + X.card := by
    have hd1 : Disjoint Q1 Q2 := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (Q1 ∪ Q2) Q4 := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
    have hd3 : Disjoint ((Q1 ∪ Q2) ∪ Q4) Ip := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h2).2
      simp only [Q1, Q2, Q4, Finset.mem_union, Finset.mem_filter] at h1; omega
    have hd4 : Disjoint (((Q1 ∪ Q2) ∪ Q4) ∪ Ip) Vp := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h2).2.1
      simp only [Q1, Q2, Q4, Ip, Finset.mem_union, Finset.mem_filter] at h1; omega
    have hd5 : Disjoint ((((Q1 ∪ Q2) ∪ Q4) ∪ Ip) ∪ Vp) Vpp :=
      Finset.disjoint_left.mpr fun u h1 h2 => by
        obtain ⟨ht0, hc1, _⟩ := (Finset.mem_filter.mp h2).2
        simp only [Q1, Q2, Q4, Ip, Vp, Finset.mem_union, Finset.mem_filter] at h1; omega
    simp only [D, Finset.card_union_of_disjoint hd5, Finset.card_union_of_disjoint hd4,
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hQ1c, hQ2c, hQ4c, hIpc, hVpc, hVppc]
    omega
  have hQ1_D : Q1 ⊆ D := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
  have hQ2_D : Q2 ⊆ D := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
  have hQ4_D : Q4 ⊆ D := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ h)))
  have hIp_D : Ip ⊆ D := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hVp_D : Vp ⊆ D := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hVpp_D : Vpp ⊆ D := fun _ h => Finset.mem_union_right _ h
  refine ⟨D, hDcard, (isDefensiveDominatingSet_iff_hall SG k D).mpr fun A hAk => ?_⟩
  rw [setCount_eq_card_inter]
  -- Case 1: A contains a vertex in I_1 ∪ Q_1 ∪ Q_2 (tag ∈ {2, 6, 7}) → Q_1 ⊆ D ∩ N[A]
  by_cases hc1 : ∃ a ∈ A, svs[a.1].1 = 2 ∨ svs[a.1].1 = 6 ∨ svs[a.1].1 = 7
  · obtain ⟨a, ha, hta⟩ := hc1
    refine hAk.trans (hQ1c ▸ Finset.card_le_card fun d hd =>
      Finset.mem_inter.mpr ⟨hQ1_D hd, hnbr ha ?_⟩)
    by_cases hda : d = a
    · exact .inl hda
    · have htd := (Finset.mem_filter.mp hd).2
      refine .inr (.inl ?_)
      dsimp only [sec2Dir]; rcases hta with h | h | h <;> simp [h, htd]
  -- Case 2: A contains a vertex in V ∪ I_4 ∪ Q_4 (tag ∈ {0, 5, 8}) → Q_4 ⊆ D ∩ N[A]
  by_cases hc2 : ∃ a ∈ A, svs[a.1].1 = 0 ∨ svs[a.1].1 = 5 ∨ svs[a.1].1 = 8
  · obtain ⟨a, ha, hta⟩ := hc2
    refine hAk.trans (hQ4c ▸ Finset.card_le_card fun d hd =>
      Finset.mem_inter.mpr ⟨hQ4_D hd, hnbr ha ?_⟩)
    by_cases hda : d = a
    · exact .inl hda
    · have htd := (Finset.mem_filter.mp hd).2
      dsimp only [sec2Dir]
      rcases hta with h | h | h
      · exact .inr (.inl (by simp [h, htd]))
      · exact .inr (.inr (by simp [h, htd]))
      · exact .inr (.inl (by simp [h, htd]))
  -- Case 3: A contains a vertex in I_3 (tag = 4) → Vp ∪ Vpp ⊆ D ∩ N[A] (size n + |X| ≥ k)
  by_cases hc3 : ∃ a ∈ A, svs[a.1].1 = 4
  · obtain ⟨a, ha, hta⟩ := hc3
    have hdjV : Disjoint Vp Vpp := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2.1; omega
    have hVcard : k ≤ (Vp ∪ Vpp).card := by
      rw [Finset.card_union_of_disjoint hdjV, hVpc, hVppc]; omega
    refine (hAk.trans hVcard).trans (Finset.card_le_card fun d hd => ?_)
    have htd : svs[d.1].1 = 0 := (Finset.mem_union.mp hd).elim
      (fun h => (Finset.mem_filter.mp h).2.1) fun h => (Finset.mem_filter.mp h).2.1
    exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hd).elim (fun h => hVp_D h) fun h => hVpp_D h,
      hnbr ha (.inr (.inr (by dsimp only [sec2Dir]; simp [htd, hta])))⟩
  -- Case 4: A contains a vertex in I_v (tag = 9) → Q_2 ∪ I'_v ∪ {v'} ⊆ D ∩ N[A] (size k)
  by_cases hc4 : ∃ a ∈ A, svs[a.1].1 = 9
  · obtain ⟨a, ha, hta⟩ := hc4
    let v : Fin n := ⟨svs[a.1].2.1,
      ((tag_props hsvs _ (List.getElem_mem a.2)).2.2.2.2.2.2.2.2.2.1 hta).1⟩
    let Ipv := (Finset.univ : Finset (Fin svs.length)).filter fun u =>
      svs[u.1].1 = 10 ∧ svs[u.1].2.1 = v.1
    let vp := mkV v 0 (by omega)
    let W := insert vp (Q2 ∪ Ipv)
    have hdj2p : Disjoint Q2 Ipv := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hvp_not : vp ∉ Q2 ∪ Ipv := fun hm => by
      have h0 : svs[vp.1].1 = 0 := by simp [vp, hmkV]
      rcases Finset.mem_union.mp hm with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2.1; omega
    have hWcard : W.card = k := by
      rw [Finset.card_insert_of_notMem hvp_not, Finset.card_union_of_disjoint hdj2p,
        hQ2c, hIpv_c v]
      omega
    refine hAk.trans (hWcard ▸ Finset.card_le_card fun d hd => ?_)
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · have hvpD : vp ∈ D := hVp_D (by rw [hVp_eq]; exact Finset.mem_image_of_mem _ (by simp))
      refine Finset.mem_inter.mpr ⟨hvpD,
        hnbr ha (.inr (.inr (by dsimp only [sec2Dir]; simp [vp, hmkV, hta, v])))⟩
    · rcases Finset.mem_union.mp hd' with hq2 | hip
      · have htd := (Finset.mem_filter.mp hq2).2
        exact Finset.mem_inter.mpr ⟨hQ2_D hq2,
          hnbr ha (.inr (.inr (by dsimp only [sec2Dir]; simp [htd, hta])))⟩
      · obtain ⟨ht10, hvd⟩ := (Finset.mem_filter.mp hip).2
        exact Finset.mem_inter.mpr ⟨hIp_D (Finset.mem_filter.mpr ⟨Finset.mem_univ d, ht10⟩),
          hnbr ha (.inr (.inl (by dsimp only [sec2Dir]; simp [hta, ht10, hvd, v])))⟩
  exact sec2_fwd_case5 ht hct hE hsvs hno SG D A hAk hnbr mkV hmkV hmkV_inj
    (fun u hu => hQ2_D (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))
    (fun u hu => hIp_D (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))
    (fun v => hVp_D (hVp_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    (fun v hv => hVpp_D (hVpp_eq ▸ Finset.mem_image_of_mem _ hv))
    fun a ha => by
      have := (tag_props hsvs _ (List.getElem_mem a.2)).2.2.2.2.2.2.2.2.2.2.2
      have : ¬ (svs[a.1].1 = 2 ∨ svs[a.1].1 = 6 ∨ svs[a.1].1 = 7) := fun h => hc1 ⟨a, ha, h⟩
      have : ¬ (svs[a.1].1 = 0 ∨ svs[a.1].1 = 5 ∨ svs[a.1].1 = 8) := fun h => hc2 ⟨a, ha, h⟩
      have : svs[a.1].1 ≠ 4 := fun h => hc3 ⟨a, ha, h⟩
      have : svs[a.1].1 ≠ 9 := fun h => hc4 ⟨a, ha, h⟩
      omega

/-! ### 5. Backward soundness of Section 2 reduction (`defensive_domination.tex:341–371`) -/

/-- **Backward soundness** of the Section 2 gadget (`defensive_domination.tex:341–371`): any
`(n + s)`-defensive dominating multiset of size at most `sec2DefenseBudget n s t` yields a deletion
set `X ⊆ V(G)` of size at most `s` leaving `G \ X` free of `K_t`. -/
theorem sec2_bwd {n s t ℓ : ℕ} {FG : _root_.SimpleGraph (Fin n)} {es : List (ℕ × ℕ)}
    {svs : List S2Vert} (ht : 4 ≤ t) (hs : 1 ≤ s) (hct : t.choose 2 < n + s)
    (hE : IsSec2EdgeList FG es) (hsvs : IsSec2VertList n s t es.length ℓ svs)
    (hℓ : ℓ = sec2DefenseBudget n s t) :
    let SG : _root_.SimpleGraph (Fin svs.length) :=
      _root_.SimpleGraph.fromRel fun u w => sec2Adj es svs[u.1] svs[w.1] = true
    (∃ D : Multiset (Fin svs.length),
      D.card ≤ ℓ ∧ IsDefensiveDominatingMultiset SG (n + s) D) →
    ∃ X : Finset (Fin n), X.card ≤ s ∧ ∀ Q : Finset (Fin n), Disjoint Q X → ¬ FG.IsNClique t Q := by
  classical
  rintro SG ⟨D, hDcard, hDdef⟩
  let k := n + s
  have hhall := (isDefensiveDominatingMultiset_iff_hall SG k D).mp hDdef
  have ht1_lt : t + 1 < t.choose 2 := add_one_lt_choose_two ht
  have htk : t + 1 < k := lt_trans ht1_lt hct
  have hct_eq : t.choose 2 = t * (t - 1) / 2 := Nat.choose_two_right t
  have hadj_dir : ∀ {u w : Fin svs.length}, SG.Adj u w →
      sec2Dir es svs[u.1] svs[w.1] = true ∨ sec2Dir es svs[w.1] svs[u.1] = true :=
    fun {u w} h => by
      simp only [SG, SimpleGraph.fromRel_adj] at h
      rcases h.2 with h1 | h1
      · exact Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).2
      · exact (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).2).symm
  have hattack : ∀ (A R : Finset (Fin svs.length)), A.card ≤ k →
      (∀ a ∈ A, ∀ d : Fin svs.length,
        (d = a ∨ sec2Dir es svs[a.1] svs[d.1] = true ∨ sec2Dir es svs[d.1] svs[a.1] = true) →
        d ∈ R) →
      A.card ≤ multisetCount D R := fun A R hAk hsub =>
    (hhall A hAk).trans (multisetCount_mono_right D fun d hd => by
      obtain ⟨a, ha, hda⟩ := mem_closedNbrFinset.mp hd
      exact hsub a ha d (hda.imp id hadj_dir))
  let R1 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 2 ∨ svs[u.1].1 = 6
  let R4 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 5 ∨ svs[u.1].1 = 8
  let RV : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 0
  let R2 : Finset (Fin svs.length) := Finset.univ.filter fun u =>
    svs[u.1].1 = 1 ∨ svs[u.1].1 = 3 ∨ svs[u.1].1 = 7
  let RIV : Finset (Fin svs.length) := Finset.univ.filter fun u =>
    svs[u.1].1 = 9 ∨ svs[u.1].1 = 10
  let Rv : Fin n → Finset (Fin svs.length) := fun v => Finset.univ.filter fun u =>
    (svs[u.1].1 = 9 ∨ svs[u.1].1 = 10) ∧ svs[u.1].2.1 = v.1
  let Vv : Fin n → Finset (Fin svs.length) := fun v => Finset.univ.filter fun u =>
    svs[u.1].1 = 0 ∧ svs[u.1].2.1 = v.1
  -- (1) Attack I_1: k ≤ count_D(R1)
  have hR1 : k ≤ multisetCount D R1 := by
    let I1 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 2
    have hI1c : I1.card = k := card_filter_tag1 hsvs 2 k
      (fun i hi => (hsvs.2 _).mpr (.inr (.inr (.inl ⟨i, hi, rfl⟩))))
      fun u hu => (tag_props hsvs u hu).2.2.1
    rw [← hI1c]
    refine hattack I1 R1 (le_of_eq hI1c) fun a ha d hd =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, ?_⟩
    have hta := (Finset.mem_filter.mp ha).2
    rcases hd with rfl | h | h
    · exact .inl hta
    · exact .inr (by dsimp only [sec2Dir] at h; simpa [hta] using h)
    · dsimp only [sec2Dir] at h; simp [hta] at h
  -- (2) Attack I_4: k ≤ count_D(R4)
  have hR4 : k ≤ multisetCount D R4 := by
    let I4 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 5
    have hI4c : I4.card = k := card_filter_tag1 hsvs 5 k
      (fun i hi => (hsvs.2 _).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))))))
      fun u hu => (tag_props hsvs u hu).2.2.2.2.2.1
    rw [← hI4c]
    refine hattack I4 R4 (le_of_eq hI4c) fun a ha d hd =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, ?_⟩
    have hta := (Finset.mem_filter.mp ha).2
    rcases hd with rfl | h | h
    · exact .inl hta
    · dsimp only [sec2Dir] at h; simp [hta] at h
    · exact .inr (by dsimp only [sec2Dir] at h; simpa [hta] using h)
  -- (3) Attack k undefended vertices of I_3: k ≤ count_D(RV)
  have hRV : k ≤ multisetCount D RV := by
    let I3 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 4
    have hI3c : I3.card = k + ℓ := card_filter_tag1 hsvs 4 (k + ℓ)
      (fun i hi => (hsvs.2 _).mpr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩))))))
      fun u hu => (tag_props hsvs u hu).2.2.2.2.1
    let I3p := I3.filter fun u => D.count u ≠ 0
    let I3z := I3.filter fun u => ¬ D.count u ≠ 0
    have hsplit : I3p.card + I3z.card = k + ℓ :=
      (Finset.card_filter_add_card_filter_not _).trans hI3c
    have hI3p_le : I3p.card ≤ ℓ := by
      have h1 : I3p.card ≤ multisetCount D I3p := by
        rw [multisetCount_eq_sum]
        calc I3p.card = ∑ _u ∈ I3p, 1 := by simp
          _ ≤ ∑ u ∈ I3p, D.count u := Finset.sum_le_sum fun u hu =>
            Nat.pos_of_ne_zero (Finset.mem_filter.mp hu).2
      exact h1.trans ((multisetCount_le_card D I3p).trans hDcard)
    obtain ⟨A3, hA3sub, hA3c⟩ := Finset.exists_subset_card_eq (show k ≤ I3z.card by omega)
    have hdj3 : Disjoint A3 RV := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp (hA3sub h1)).1).2
      have := (Finset.mem_filter.mp h2).2; omega
    have hA3_zero : multisetCount D A3 = 0 :=
      (multisetCount_eq_sum D A3).trans <| Finset.sum_eq_zero fun u hu =>
      not_not.mp (Finset.mem_filter.mp (hA3sub hu)).2
    have hle := hattack A3 (A3 ∪ RV) (le_of_eq hA3c) fun a ha d hd => by
      have hta := (Finset.mem_filter.mp (Finset.mem_filter.mp (hA3sub ha)).1).2
      rcases hd with rfl | h | h
      · exact Finset.mem_union_left _ ha
      · dsimp only [sec2Dir] at h; simp [hta] at h
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ d, ?_⟩)
        dsimp only [sec2Dir] at h; simpa [hta] using h
    rwa [hA3c, multisetCount_union_disjoint D hdj3, hA3_zero, zero_add] at hle
  -- (4) Attack I'_v and I_2 ∪ I_v for each v : Fin n
  let I2 : Finset (Fin svs.length) := Finset.univ.filter fun u => svs[u.1].1 = 3
  have hI2c : I2.card = k - t.choose 2 := by
    rw [hct_eq]
    exact card_filter_tag1 hsvs 3 _
      (fun i hi => (hsvs.2 _).mpr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))))
      fun u hu => (tag_props hsvs u hu).2.2.2.1
  have hI2_nbr : ∀ a ∈ I2, ∀ d : Fin svs.length,
      (d = a ∨ sec2Dir es svs[a.1] svs[d.1] = true ∨ sec2Dir es svs[d.1] svs[a.1] = true) →
      d ∈ R2 := fun a ha d hd => by
    have hta := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ d, ?_⟩
    rcases hd with rfl | h | h
    · exact .inr (.inl hta)
    · dsimp only [sec2Dir] at h; simp [hta] at h
    · exact .inr (.inr (by dsimp only [sec2Dir] at h; simpa [hta] using h))
  have hRv_ge : ∀ v : Fin n, t ≤ multisetCount D (Rv v) := fun v => by
    let Ipv : Finset (Fin svs.length) := Finset.univ.filter fun u =>
      svs[u.1].1 = 10 ∧ svs[u.1].2.1 = v.1
    have hc : Ipv.card = t := card_filter_tag2 hsvs 10 v.1 t
      (fun i hi => (hsvs.2 _).mpr
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨v.1, v.2, i, hi,
          rfl⟩)))))))))))
      fun u hu ht10 _ => ((tag_props hsvs u hu).2.2.2.2.2.2.2.2.2.2.1 ht10).2
    rw [← hc]
    refine hattack Ipv (Rv v) (by omega) fun a ha d hd =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, ?_⟩
    obtain ⟨hta, hva⟩ := (Finset.mem_filter.mp ha).2
    rcases hd with rfl | h | h
    · exact ⟨.inr hta, hva⟩
    · dsimp only [sec2Dir] at h; simp [hta] at h
    · have h' : svs[d.1].1 = 9 ∧ svs[d.1].2.1 = v.1 := by
        dsimp only [sec2Dir] at h; simpa [hta, hva] using h
      exact ⟨.inl h'.1, h'.2⟩
  have hRv_combo : ∀ v : Fin n,
      k ≤ multisetCount D R2 + multisetCount D (Rv v) + multisetCount D (Vv v) := fun v => by
    let Iv : Finset (Fin svs.length) := Finset.univ.filter fun u =>
      svs[u.1].1 = 9 ∧ svs[u.1].2.1 = v.1
    have hIvc : Iv.card = t.choose 2 := by
      rw [hct_eq]
      exact card_filter_tag2 hsvs 9 v.1 _
        (fun i hi => (hsvs.2 _).mpr
          (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v.1, v.2, i, hi,
            rfl⟩)))))))))))
        fun u hu ht9 _ => ((tag_props hsvs u hu).2.2.2.2.2.2.2.2.2.1 ht9).2
    have hdjA : Disjoint I2 Iv := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hAc : (I2 ∪ Iv).card = k := by rw [Finset.card_union_of_disjoint hdjA, hI2c, hIvc]; omega
    have hd1 : Disjoint R2 (Rv v) := Finset.disjoint_left.mpr fun u h1 h2 => by
      simp only [R2, Rv, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (R2 ∪ Rv v) (Vv v) := Finset.disjoint_left.mpr fun u h1 h2 => by
      simp only [R2, Rv, Vv, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [← multisetCount_union_disjoint D hd1, ← multisetCount_union_disjoint D hd2, ← hAc]
    refine hattack (I2 ∪ Iv) ((R2 ∪ Rv v) ∪ Vv v) (le_of_eq hAc) fun a ha d hd => ?_
    rcases Finset.mem_union.mp ha with ha2 | hav
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hI2_nbr a ha2 d hd))
    · obtain ⟨hta, hva⟩ := (Finset.mem_filter.mp hav).2
      rcases hd with rfl | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ d, .inl hta, hva⟩))
      · have h' : svs[d.1].1 = 10 ∧ v.1 = svs[d.1].2.1 := by
          dsimp only [sec2Dir] at h; simpa [hta, hva] using h
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ d, .inr h'.1, h'.2.symm⟩))
      · have h' : svs[d.1].1 = 7 ∨ svs[d.1].1 = 0 ∧ svs[d.1].2.1 = v.1 := by
          dsimp only [sec2Dir] at h; simpa [hta, hva] using h
        rcases h' with h7 | ⟨h0, hvd⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ d, .inr (.inr h7)⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ d, h0, hvd⟩)
  -- (5) Five-region disjoint defender budget sum
  have hRIV_sum : multisetCount D RIV = ∑ v : Fin n, multisetCount D (Rv v) := by
    have hun : RIV = Finset.univ.biUnion Rv := by
      ext u; simp only [RIV, Rv, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
      have hlt : svs[u.1].2.1 < n := h.elim
        (fun h9 => ((tag_props hsvs _ (List.getElem_mem u.2)).2.2.2.2.2.2.2.2.2.1 h9).1)
        fun h10 => ((tag_props hsvs _ (List.getElem_mem u.2)).2.2.2.2.2.2.2.2.2.2.1 h10).1
      exact ⟨⟨svs[u.1].2.1, hlt⟩, h, rfl⟩
    rw [hun, multisetCount_eq_sum, Finset.sum_biUnion fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun u h₁ h₂ =>
        hne (Fin.ext ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2))]
    exact Finset.sum_congr rfl fun v _ => (multisetCount_eq_sum D (Rv v)).symm
  have hRV_sum : multisetCount D RV = ∑ v : Fin n, multisetCount D (Vv v) := by
    have hun : RV = Finset.univ.biUnion Vv := by
      ext u; simp only [RV, Vv, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun h => ⟨⟨svs[u.1].2.1, ((tag_props hsvs _ (List.getElem_mem u.2)).1 h).1⟩, h, rfl⟩,
        fun ⟨_, h, _⟩ => h⟩
    rw [hun, multisetCount_eq_sum, Finset.sum_biUnion fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun u h₁ h₂ =>
        hne (Fin.ext ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2))]
    exact Finset.sum_congr rfl fun v _ => (multisetCount_eq_sum D (Vv v)).symm
  have h5sum : multisetCount D R1 + multisetCount D R4 + multisetCount D RV +
      multisetCount D RIV + multisetCount D R2 ≤ 4 * k + n * t - (t + 1) := by
    have hd1 : Disjoint R1 R4 := Finset.disjoint_left.mpr fun u h1 h2 => by
      simp only [R1, R4, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (R1 ∪ R4) RV := Finset.disjoint_left.mpr fun u h1 h2 => by
      simp only [R1, R4, RV, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd3 : Disjoint ((R1 ∪ R4) ∪ RV) RIV := Finset.disjoint_left.mpr fun u h1 h2 => by
      simp only [R1, R4, RV, RIV, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd4 : Disjoint (((R1 ∪ R4) ∪ RV) ∪ RIV) R2 := Finset.disjoint_left.mpr fun u h1 h2 => by
      simp only [R1, R4, RV, RIV, R2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    calc _ = multisetCount D ((((R1 ∪ R4) ∪ RV) ∪ RIV) ∪ R2) := by
          simp only [multisetCount_union_disjoint D hd4, multisetCount_union_disjoint D hd3,
            multisetCount_union_disjoint D hd2, multisetCount_union_disjoint D hd1]
      _ ≤ D.card := multisetCount_le_card D _
      _ ≤ 4 * k + n * t - (t + 1) := by dsimp only [k]; rw [← sec2DefenseBudget, ← hℓ]; exact hDcard
  have hRIV_ge : n * t ≤ multisetCount D RIV := by
    rw [hRIV_sum]
    simpa [Finset.sum_const, Fintype.card_fin] using
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hRv_ge v
  have hR2_le : multisetCount D R2 ≤ k - (t + 1) := by omega
  let cv : Fin n → ℕ := fun v => multisetCount D (Vv v)
  have hRv_sharp : ∀ v : Fin n, t + (if cv v = 0 then 1 else 0) ≤ multisetCount D (Rv v) :=
    fun v => by
      by_cases hz : cv v = 0
      · have h1 := hRv_combo v; have h0 : multisetCount D (Vv v) = 0 := hz
        rw [h0] at h1; simp only [hz, ↓reduceIte]; omega
      · simpa [hz] using hRv_ge v
  have hVRIV_ge : n * t + n + (∑ v : Fin n, (cv v - 1)) ≤
      multisetCount D RV + multisetCount D RIV := by
    rw [hRV_sum, hRIV_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        t + 1 + (cv v - 1) ≤ cv v + multisetCount D (Rv v) := fun v _ => by
      have := hRv_sharp v; split_ifs at this <;> omega
    calc n * t + n + ∑ v : Fin n, (cv v - 1)
        = ∑ v : Fin n, (t + 1 + (cv v - 1)) := by
          simp [Finset.sum_add_distrib, Finset.sum_const, Fintype.card_fin]; ring
      _ ≤ ∑ v : Fin n, (cv v + multisetCount D (Rv v)) := Finset.sum_le_sum hpt
  have hR2_exc : multisetCount D R2 + (∑ v : Fin n, (cv v - 1)) ≤ k + s - (t + 1) := by omega
  -- Helper ruling out any t-clique Q with multisetCount D R2 + ∑_{v ∈ Q} cv v < k
  have hkill_clique : ∀ Q : Finset (Fin n), FG.IsNClique t Q →
      k ≤ multisetCount D R2 + ∑ v ∈ Q, cv v := fun Q hQcl => by
    let EQ : Finset (Fin svs.length) := Finset.univ.filter fun u =>
      svs[u.1].1 = 1 ∧ ∃ a ∈ Q, ∃ b ∈ Q, a.1 < b.1 ∧ es.getD svs[u.1].2.1 (0, 0) = (a.1, b.1)
    have hEQc : EQ.card = t.choose 2 := by
      rw [← hQcl.card_eq, ← card_strictPairs_fin Q]
      symm
      have hmem_pe : ∀ p ∈ (Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1.1 < p.2.1),
          (p.1.1, p.2.1) ∈ es := fun p hp =>
        (hE.2.2 p.1 p.2 (Finset.mem_filter.mp hp).2).mpr
          (hQcl.isClique (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
            fun e => Nat.ne_of_lt (Finset.mem_filter.mp hp).2 (congrArg Fin.val e))
      have hmem_ps : ∀ p (hp : p ∈ (Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1.1 < p.2.1)),
          ((1, (es.idxOf (p.1.1, p.2.1), 0)) : S2Vert) ∈ svs := fun p hp =>
        (hsvs.2 _).mpr (.inr (.inl ⟨_, List.idxOf_lt_length_of_mem (hmem_pe p hp), rfl⟩))
      refine Finset.card_bij (fun p hp =>
          ⟨svs.idxOf (1, (es.idxOf (p.1.1, p.2.1), 0)),
            List.idxOf_lt_length_of_mem (hmem_ps p hp)⟩)
        (fun p hp => by
          obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
          have hmem_e : (p.1.1, p.2.1) ∈ es := (hE.2.2 p.1 p.2 hlt).mpr
            (hQcl.isClique ha hb fun e => Nat.ne_of_lt hlt (congrArg Fin.val e))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [List.getElem_idxOf]
          refine ⟨rfl, p.1, ha, p.2, hb, hlt, ?_⟩
          simp [List.getD_eq_getElem?_getD, List.idxOf_lt_length_of_mem hmem_e,
            List.getElem_idxOf])
        (fun p₁ h₁ p₂ h₂ he => by
          have hv := congrArg (fun z : Fin svs.length => es.getD svs[z.1].2.1 (0, 0)) he
          simp only [List.getElem_idxOf] at hv
          obtain ⟨hp₁, hlt₁⟩ := Finset.mem_filter.mp h₁
          obtain ⟨hp₂, hlt₂⟩ := Finset.mem_filter.mp h₂
          have hm₁ : (p₁.1.1, p₁.2.1) ∈ es := (hE.2.2 p₁.1 p₁.2 hlt₁).mpr (hQcl.isClique
            (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₁).2
            fun e => Nat.ne_of_lt hlt₁ (congrArg Fin.val e))
          have hm₂ : (p₂.1.1, p₂.2.1) ∈ es := (hE.2.2 p₂.1 p₂.2 hlt₂).mpr (hQcl.isClique
            (Finset.mem_product.mp hp₂).1 (Finset.mem_product.mp hp₂).2
            fun e => Nat.ne_of_lt hlt₂ (congrArg Fin.val e))
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm₁),
            List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm₂),
            Option.getD_some, List.getElem_idxOf, Prod.mk.injEq] at hv
          exact Prod.ext (Fin.ext hv.1) (Fin.ext hv.2))
        fun u hu => by
          obtain ⟨ht1, a, ha, b, hb, hlt, hgd⟩ := (Finset.mem_filter.mp hu).2
          obtain ⟨helt, hz⟩ := (tag_props hsvs _ (List.getElem_mem u.2)).2.1 ht1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem helt,
            Option.getD_some] at hgd
          have hp : (a, b) ∈ (Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1.1 < p.2.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩
          have hidx : svs[u.1].2.1 = es.idxOf (a.1, b.1) := by
            have hji : es.idxOf (a.1, b.1) < es.length := List.idxOf_lt_length_of_mem (hmem_pe _ hp)
            exact (List.Nodup.getElem_inj_iff (h := hE.1) (hi := helt) (hj := hji)).mp
              (hgd.trans (List.getElem_idxOf hji).symm)
          exact ⟨(a, b), hp, fin_eq_idxOf_of_getElem hsvs.1 (hmem_ps _ hp)
            (Prod.ext ht1 (Prod.ext hidx hz))⟩
    have hdjAE : Disjoint I2 EQ := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hAc : (I2 ∪ EQ).card = k := by rw [Finset.card_union_of_disjoint hdjAE, hI2c, hEQc]; omega
    let VQ := Q.biUnion Vv
    have hVQ_sum : multisetCount D VQ = ∑ v ∈ Q, cv v := by
      rw [multisetCount_eq_sum, Finset.sum_biUnion fun v₁ _ v₂ _ hne =>
        Finset.disjoint_left.mpr fun u h₁ h₂ =>
          hne (Fin.ext ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2))]
      exact Finset.sum_congr rfl fun v _ => (multisetCount_eq_sum D (Vv v)).symm
    have hdjRV : Disjoint R2 VQ := Finset.disjoint_left.mpr fun u h1 h2 => by
      obtain ⟨_, _, hv⟩ := Finset.mem_biUnion.mp h2
      simp only [R2, Vv, Finset.mem_filter] at h1 hv; omega
    rw [← hVQ_sum, ← multisetCount_union_disjoint D hdjRV, ← hAc]
    refine hattack (I2 ∪ EQ) (R2 ∪ VQ) (le_of_eq hAc) fun a ha d hd => ?_
    rcases Finset.mem_union.mp ha with ha2 | hae
    · exact Finset.mem_union_left _ (hI2_nbr a ha2 d hd)
    · obtain ⟨ht1, v₁, hv₁, v₂, hv₂, _, hgd⟩ := (Finset.mem_filter.mp hae).2
      rcases hd with rfl | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ d, .inl ht1⟩)
      · have h' : svs[d.1].1 = 0 ∧ (svs[d.1].2.1 = v₁.1 ∨ svs[d.1].2.1 = v₂.1) := by
          dsimp only [sec2Dir] at h; rw [hgd] at h; simpa [ht1] using h
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        rcases h'.2 with h1 | h2
        · exact ⟨v₁, hv₁, Finset.mem_filter.mpr ⟨Finset.mem_univ d, h'.1, h1⟩⟩
        · exact ⟨v₂, hv₂, Finset.mem_filter.mpr ⟨Finset.mem_univ d, h'.1, h2⟩⟩
      · have h' : svs[d.1].1 = 7 := by dsimp only [sec2Dir] at h; simpa [ht1] using h
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ d, .inr (.inr h')⟩)
  -- (6) Extract the hitting set X of cardinality ≤ s from B = {v | 2 ≤ cv v}
  let B : Finset (Fin n) := Finset.univ.filter fun v => 2 ≤ cv v
  by_cases hBs : B.card ≤ s
  · refine ⟨B, hBs, fun Q hdj hQcl => ?_⟩
    have hQsum : ∑ v ∈ Q, cv v ≤ t := by
      calc ∑ v ∈ Q, cv v ≤ ∑ _v ∈ Q, 1 := Finset.sum_le_sum fun v hv => by
            have hnot : v ∉ B := Finset.disjoint_left.mp hdj hv
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
        _ = t := by simp [hQcl.card_eq]
    have := hkill_clique Q hQcl; omega
  · obtain ⟨X, hXB, hXc⟩ := Finset.exists_subset_card_eq (show s ≤ B.card by omega)
    refine ⟨X, le_of_eq hXc, fun Q hdj hQcl => ?_⟩
    have hXsum : s ≤ ∑ v ∈ X, (cv v - 1) := by
      calc s = ∑ _v ∈ X, 1 := by simp [hXc]
        _ ≤ ∑ v ∈ X, (cv v - 1) := Finset.sum_le_sum fun v hv => by
          have := (Finset.mem_filter.mp (hXB hv)).2; omega
    have hQX : (∑ v ∈ Q, (cv v - 1)) + ∑ v ∈ X, (cv v - 1) ≤ ∑ v : Fin n, (cv v - 1) := by
      rw [← Finset.sum_union hdj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hQcv : ∑ v ∈ Q, cv v ≤ t + ∑ v ∈ Q, (cv v - 1) := by
      calc ∑ v ∈ Q, cv v ≤ ∑ v ∈ Q, (1 + (cv v - 1)) := Finset.sum_le_sum fun v _ => by omega
        _ = t + ∑ v ∈ Q, (cv v - 1) := by simp [Finset.sum_add_distrib, hQcl.card_eq]
    have := hkill_clique Q hQcl; omega

/-- Arithmetic formula for `sec2DefenseBudget n s t`. -/
theorem sec2DefenseBudget_eq (n s t : ℕ) :
    sec2DefenseBudget n s t = 4 * (n + s) + n * t - (t + 1) := rfl

end Papers.arxiv_2504_14390
