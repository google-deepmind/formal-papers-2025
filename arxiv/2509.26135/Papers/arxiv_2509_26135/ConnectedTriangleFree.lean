module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Demianowicz, "Progress in the study
   of the (non)existence of genuinely unextendible product bases", arXiv:2509.26135 (v3),
   https://arxiv.org/abs/2509.26135, DOI: https://doi.org/10.1007/s11128-026-05072-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26135.SmallObstructions

/-!
# Moore Girth Bound and Triangle-Free 13-Vertex 4-Regular `A_6` Obstruction

Formalizes the small-order Moore girth bound (Section III.A) and a self-contained proof that every
triangle-free 13-vertex 4-regular graph contains an induced `A_6` (`a6Graph`), Section III.C.2
(`\label{forbidden-induced}`, Table 1) of `GUPB-forbidden-induced-arXiv-v2.tex`
(`arXiv:2509.26135v3`). Main declarations: `fourRegular_card_le_16_has_triangle_or_square`,
`squareGraph_embeds_of_fourRegular_card_le_16_triangleFree`, and
`not_exists_fourRegular_card13_triangleFree_a6Free` (no source discrepancies in this module).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

/-! ### 1. Triangle-Free, Double-Counting, and Embedding Helpers -/

private lemma iffT {P Q : Prop} (hP : P) (hQ : Q) : P ↔ Q := ⟨fun _ ↦ hQ, fun _ ↦ hP⟩
private lemma iffF {P Q : Prop} (hP : ¬ P) (hQ : ¬ Q) : P ↔ Q :=
  ⟨fun h ↦ absurd h hP, fun h ↦ absurd h hQ⟩

private lemma not_adj_triangle {V : Type*} {G : SimpleGraph V} (htri : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  classical
  refine htri {a, b, c} ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact hab | exact hab.symm | exact hac | exact hac.symm |
        exact hbc | exact hbc.symm
  · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]

private lemma sum_inter_card_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  classical
  have hL (a : V) : (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]; congr 1; ext b
    simp only [mem_inter, G.mem_neighborFinset, mem_filter, and_comm]
  have hR (b : V) : (G.neighborFinset b ∩ A).card = ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]; congr 1; ext a
    simp only [mem_inter, G.mem_neighborFinset, mem_filter, and_comm, G.adj_comm]
  rw [sum_congr rfl fun a _ ↦ hL a, sum_congr rfl fun b _ ↦ hR b, sum_comm]

private lemma inter_pair_card {α : Type*} [DecidableEq α] (S : Finset α) {x y : α}
    (hxy : x ≠ y) :
    (S ∩ {x, y}).card = (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  have one (a : α) : (S ∩ {a}).card = if a ∈ S then 1 else 0 := by
    by_cases ha : a ∈ S <;> [simp [ha]; (rw [show S ∩ {a} = ∅ by ext z; simp [ha]]; simp [ha])]
  rw [show S ∩ {x, y} = (S ∩ {x}) ∪ (S ∩ {y}) by ext z; simp [and_or_left],
    card_union_of_disjoint ((disjoint_singleton.mpr hxy).mono
      inter_subset_right inter_subset_right), one x, one y]

private def mkEmbeddingOfLt {n : ℕ} {H : SimpleGraph (Fin n)} {V : Type*} {G : SimpleGraph V}
    (v : Fin n → V)
    (hlt : ∀ a b : Fin n, a < b → v a ≠ v b ∧ (G.Adj (v a) (v b) ↔ H.Adj a b)) : H ↪g G :=
  ⟨⟨v, fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hlt i j h).1
    · rfl
    · exact absurd hij.symm (hlt j i h).1⟩, fun {i j} ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hlt i j h).2
    · simp [SimpleGraph.irrefl]
    · rw [G.adj_comm, H.adj_comm]; exact (hlt j i h).2⟩

private lemma no_a6_six {V : Type*} {G : SimpleGraph V} (hno : IsEmpty (a6Graph ↪g G))
    (v₀ v₁ v₂ v₃ v₄ v₅ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e03 : G.Adj v₀ v₃) (e04 : G.Adj v₀ v₄) (e05 : G.Adj v₀ v₅)
    (e14 : G.Adj v₁ v₄) (e15 : G.Adj v₁ v₅) (e25 : G.Adj v₂ v₅)
    (n01 : ¬ G.Adj v₀ v₁) (n02 : ¬ G.Adj v₀ v₂) (n12 : ¬ G.Adj v₁ v₂)
    (n13 : ¬ G.Adj v₁ v₃) (n23 : ¬ G.Adj v₂ v₃) (n24 : ¬ G.Adj v₂ v₄)
    (n34 : ¬ G.Adj v₃ v₄) (n35 : ¬ G.Adj v₃ v₅) (n45 : ¬ G.Adj v₄ v₅) : False := by
  refine hno.false (mkEmbeddingOfLt ![v₀, v₁, v₂, v₃, v₄, v₅] fun a b hab ↦ ?_)
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) |
      exact ⟨e03.ne, iffT e03 (by decide)⟩ | exact ⟨e04.ne, iffT e04 (by decide)⟩ |
      exact ⟨e05.ne, iffT e05 (by decide)⟩ | exact ⟨e14.ne, iffT e14 (by decide)⟩ |
      exact ⟨e15.ne, iffT e15 (by decide)⟩ | exact ⟨e25.ne, iffT e25 (by decide)⟩ |
      exact ⟨h01, iffF n01 (by decide)⟩ | exact ⟨h02, iffF n02 (by decide)⟩ |
      exact ⟨h12, iffF n12 (by decide)⟩ | exact ⟨h13, iffF n13 (by decide)⟩ |
      exact ⟨h23, iffF n23 (by decide)⟩ | exact ⟨h24, iffF n24 (by decide)⟩ |
      exact ⟨h34, iffF n34 (by decide)⟩ | exact ⟨h35, iffF n35 (by decide)⟩ |
      exact ⟨h45, iffF n45 (by decide)⟩

/-! ### 2. Moore Girth Bound for Triangle-Free 4-Regular Graphs -/

/-- Any nonempty triangle-free 4-regular simple graph on at most `16` vertices contains a 4-cycle
(equivalently, every 13-vertex 4-regular graph has girth at most `4`). -/
theorem fourRegular_card_le_16_has_triangle_or_square {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcard : Fintype.card V ≤ 16)
    (hreg : G.IsRegularOfDegree 4) (htri : G.CliqueFree 3) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  classical
  by_contra hno4
  let v₀ : V := Classical.arbitrary V; let S₁ : Finset V := G.neighborFinset v₀
  let T : V → Finset V := fun u ↦ G.neighborFinset u \ {v₀}
  have hS₁ : S₁.card = 4 := by rw [G.card_neighborFinset_eq_degree, hreg v₀]
  have hT_card : ∀ u ∈ S₁, (T u).card = 3 := fun u hu ↦ by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ((G.mem_neighborFinset u v₀).mpr
      ((G.mem_neighborFinset v₀ u).mp hu).symm)), G.card_neighborFinset_eq_degree,
      hreg u, card_singleton]
  have hdisj_S₁ : ∀ u ∈ S₁, Disjoint S₁ (T u) := fun u hu ↦ disjoint_left.mpr fun w hwS hwT ↦
    not_adj_triangle htri ((G.mem_neighborFinset v₀ u).mp hu)
      ((G.mem_neighborFinset u w).mp (mem_sdiff.mp hwT).1) ((G.mem_neighborFinset v₀ w).mp hwS)
  have hpair_T : (S₁ : Set V).PairwiseDisjoint T := fun u₁ hu₁ u₂ hu₂ hne ↦
    disjoint_left.mpr fun w hw₁ hw₂ ↦ hno4 ⟨v₀, u₁, w, u₂,
      fun h ↦ (mem_sdiff.mp hw₁).2 (mem_singleton.mpr h.symm), hne,
      (G.mem_neighborFinset v₀ u₁).mp hu₁, (G.mem_neighborFinset u₁ w).mp (mem_sdiff.mp hw₁).1,
      ((G.mem_neighborFinset u₂ w).mp (mem_sdiff.mp hw₂).1).symm,
      ((G.mem_neighborFinset v₀ u₂).mp hu₂).symm⟩
  have hv₀_bi : v₀ ∉ S₁.biUnion T := fun h ↦
    let ⟨_, _, hw⟩ := mem_biUnion.mp h; (mem_sdiff.mp hw).2 (mem_singleton_self v₀)
  have hdisj_bi : Disjoint S₁ (S₁.biUnion T) := disjoint_left.mpr fun x hx hbi ↦
    let ⟨u, hu, hxu⟩ := mem_biUnion.mp hbi; disjoint_left.mp (hdisj_S₁ u hu) hx hxu
  have hle : (insert v₀ (S₁ ∪ S₁.biUnion T)).card ≤ Fintype.card V := card_le_univ _
  rw [card_insert_of_notMem (by simp [S₁, G.notMem_neighborFinset_self v₀, hv₀_bi]),
    card_union_of_disjoint hdisj_bi, hS₁, card_biUnion hpair_T, sum_congr rfl hT_card,
    sum_const, hS₁, smul_eq_mul] at hle; omega

/-- Every nonempty triangle-free 4-regular simple graph on at most `16` vertices contains an induced
4-cycle `squareGraph`. -/
theorem squareGraph_embeds_of_fourRegular_card_le_16_triangleFree {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] (hcard : Fintype.card V ≤ 16)
    (hreg : G.IsRegularOfDegree 4) (htri : G.CliqueFree 3) :
    Nonempty (squareGraph ↪g G) := by
  obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ :=
    fourRegular_card_le_16_has_triangle_or_square hcard hreg htri
  have hnac : ¬ G.Adj a c := fun h ↦ not_adj_triangle htri hab hbc h
  have hnbd : ¬ G.Adj b d := fun h ↦ not_adj_triangle htri hbc hcd h
  refine ⟨mkEmbeddingOfLt ![a, b, c, d] fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) |
      exact ⟨hab.ne, iffT hab (by decide)⟩ | exact ⟨hac, iffF hnac (by decide)⟩ |
      exact ⟨hda.symm.ne, iffT hda.symm (by decide)⟩ | exact ⟨hbc.ne, iffT hbc (by decide)⟩ |
      exact ⟨hbd, iffF hnbd (by decide)⟩ | exact ⟨hcd.ne, iffT hcd (by decide)⟩

/-! ### 3. Shortest Odd Cycle and Induced 5-Cycle on 13 Vertices -/

private lemma exists_odd_closed_walk_of_card_odd_fourRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hodd : Odd (Fintype.card V))
    (hreg : G.IsRegularOfDegree 4) : ∃ (v : V) (p : G.Walk v v), Odd p.length := by
  classical
  by_contra hno
  have hev_all : ∀ (v : V) (p : G.Walk v v), Even p.length :=
    fun v p ↦ Nat.not_odd_iff_even.mp fun ho ↦ hno ⟨v, p, ho⟩
  have ⟨c, hc_odd⟩ : ∃ c : G.ConnectedComponent, Odd c.supp.ncard := by
    by_contra hnone
    have hev : Even (∑ c : G.ConnectedComponent, c.supp.ncard) := Finset.sum_induction _ Even
      (fun _ _ ha hb ↦ ha.add hb) Even.zero fun c _ ↦
        Nat.not_odd_iff_even.mp fun ho ↦ hnone ⟨c, ho⟩
    exact Nat.not_even_iff_odd.mpr hodd
      (by rwa [G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card] at hev)
  obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
  let A : Finset V := univ.filter fun v ↦ v ∈ c.supp ∧ ∃ p : G.Walk v₀ v, Even p.length
  let B : Finset V := univ.filter fun v ↦ v ∈ c.supp ∧ ∃ p : G.Walk v₀ v, Odd p.length
  have hcov : c.supp.toFinset = A ∪ B := by
    ext v; simp only [Set.mem_toFinset, mem_union, mem_filter, mem_univ, true_and, A, B]
    refine ⟨fun hv ↦ ?_, by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv⟩
    obtain ⟨p⟩ := ConnectedComponent.eq.mp
      (((c.mem_supp_iff v₀).mp hv₀).trans ((c.mem_supp_iff v).mp hv).symm)
    exact (Nat.even_or_odd p.length).elim
      (fun hp ↦ Or.inl ⟨hv, p, hp⟩) (fun hp ↦ Or.inr ⟨hv, p, hp⟩)
  have hdisj : Disjoint A B := disjoint_left.mpr fun v hvA hvB ↦ by
    obtain ⟨_, _, p, hp⟩ := mem_filter.mp hvA; obtain ⟨_, _, q, hq⟩ := mem_filter.mp hvB
    exact Nat.not_even_iff_odd.mpr (by simpa using Even.add_odd hp hq)
      (hev_all v₀ (p.append q.reverse))
  have hA_sub : ∀ v ∈ A, G.neighborFinset v ⊆ B := fun v hvA w hw ↦ by
    obtain ⟨_, hvc, p, hp⟩ := mem_filter.mp hvA; have hadj := (G.mem_neighborFinset v w).mp hw
    exact mem_filter.mpr ⟨mem_univ w, c.mem_supp_of_adj_mem_supp hvc hadj, p.concat hadj,
      by simpa using Even.add_odd hp odd_one⟩
  have hB_sub : ∀ v ∈ B, G.neighborFinset v ⊆ A := fun v hvB w hw ↦ by
    obtain ⟨_, hvc, p, hp⟩ := mem_filter.mp hvB; have hadj := (G.mem_neighborFinset v w).mp hw
    exact mem_filter.mpr ⟨mem_univ w, c.mem_supp_of_adj_mem_supp hvc hadj, p.concat hadj,
      by simpa using Odd.add_odd hp odd_one⟩
  have hsum (X Y : Finset V) (hXY : ∀ v ∈ X, G.neighborFinset v ⊆ Y) :
      ∑ v ∈ X, (G.neighborFinset v ∩ Y).card = 4 * X.card := by
    rw [sum_congr rfl fun v hv ↦ by rw [inter_eq_left.mpr (hXY v hv),
      G.card_neighborFinset_eq_degree, hreg v], sum_const, smul_eq_mul, mul_comm]
  have hdc := sum_inter_card_eq G A B; rw [hsum A B hA_sub, hsum B A hB_sub] at hdc
  exact Nat.not_even_iff_odd.mpr hc_odd ⟨B.card, by
    rw [← Set.coe_toFinset c.supp, Set.ncard_coe_finset, hcov, card_union_of_disjoint hdisj]; omega⟩

private lemma walk_isCycle_of_min_odd {V : Type*} {G : SimpleGraph V} {v₀ : V} :
    ∀ p : G.Walk v₀ v₀, Odd p.length →
      (∀ (w : V) (q : G.Walk w w), Odd q.length → p.length ≤ q.length) → p.IsCycle
  | .nil, hp_odd, _ => by rw [Walk.length_nil] at hp_odd; exact absurd hp_odd (by decide)
  | .cons hadj (p' : G.Walk _ v₀), hp_odd, hmin => by
    classical
    have h3 : 3 ≤ (Walk.cons hadj p').length := by
      rcases p' with _ | ⟨_, _ | _⟩
      · exact False.elim (G.loopless.irrefl _ hadj)
      · simp only [Walk.length_cons, Walk.length_nil] at hp_odd; exact absurd hp_odd (by decide)
      · simp
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]; refine ⟨?_, h3⟩
    suffices hp' : p'.IsPath by simpa [Walk.tail_cons] using hp'
    by_contra hnp; rw [Walk.isPath_iff_isSubwalk_imp_nil] at hnp; push Not at hnp
    obtain ⟨w, q, ⟨r₁, r₂, hr⟩, hq_nil⟩ := hnp
    have hq_pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hq_nil
    let r : G.Walk v₀ v₀ := Walk.cons hadj (r₁.append r₂)
    have hr_pos : 0 < r.length := by simp [r]
    have hlen : (Walk.cons hadj p').length = r.length + q.length := by
      simp [r, show p'.length = r₁.length + q.length + r₂.length by rw [hr]; simp]; omega
    have hp_odd' : Odd (r.length + q.length) := hlen ▸ hp_odd; rw [Nat.odd_add] at hp_odd'
    rcases Nat.even_or_odd r.length with hr_ev | hr_odd
    · have hqo : Odd q.length := Classical.byContradiction fun hnq ↦
        absurd (hp_odd'.mpr (Nat.not_odd_iff_even.mp hnq)) (Nat.not_odd_iff_even.mpr hr_ev)
      have := hmin w q hqo; omega
    · have := hmin v₀ r hr_odd; omega

private lemma shortest_odd_walk_isCycle {V : Type*} {G : SimpleGraph V}
    (hex : ∃ (v : V) (p : G.Walk v v), Odd p.length) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ Odd p.length ∧
      ∀ (w : V) (q : G.Walk w w), Odd q.length → p.length ≤ q.length := by
  classical
  have hexn : ∃ n : ℕ, ∃ (v : V) (p : G.Walk v v), Odd p.length ∧ p.length = n :=
    let ⟨v, p, hp⟩ := hex; ⟨p.length, v, p, hp, rfl⟩
  obtain ⟨v₀, p, hp_odd, hp_len⟩ := Nat.find_spec hexn
  have hmin : ∀ (w : V) (q : G.Walk w w), Odd q.length → p.length ≤ q.length :=
    fun w q hq ↦ hp_len ▸ Nat.find_min' hexn ⟨w, q, hq, rfl⟩
  exact ⟨v₀, p, walk_isCycle_of_min_odd p hp_odd hmin, hp_odd, hmin⟩

private lemma walk_between_getVert {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (p : G.Walk v₀ v₀) : ∀ (k a : ℕ), a + k ≤ p.length →
    ∃ q : G.Walk (p.getVert a) (p.getVert (a + k)), q.length = k
  | 0, a, _ => ⟨Walk.nil, rfl⟩
  | k + 1, a, h => by
    obtain ⟨q, hq⟩ := walk_between_getVert p k (a + 1) (by omega)
    exact ⟨Walk.cons (p.adj_getVert_succ (by omega)) (q.copy rfl (by ring_nf)), by simp [hq]⟩

private lemma walk_cycle_arc_pair {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (p : G.Walk v₀ v₀) {i j : ℕ} (hij : i < j) (hj : j < p.length) :
    (∃ q₁ : G.Walk (p.getVert i) (p.getVert j), q₁.length = j - i) ∧
      (∃ q₂ : G.Walk (p.getVert j) (p.getVert i), q₂.length = p.length - (j - i)) := by
  obtain ⟨q₁, hq₁⟩ := walk_between_getVert p (j - i) i (by omega)
  obtain ⟨q_end, hq_end⟩ := walk_between_getVert p (p.length - j) j (by omega)
  obtain ⟨q_beg, hq_beg⟩ := walk_between_getVert p i 0 (by omega)
  refine ⟨⟨q₁.copy rfl (congrArg p.getVert (by omega)), by simpa using hq₁⟩,
    ⟨(q_end.copy rfl ((congrArg p.getVert (by omega)).trans (by simp : p.getVert p.length =
      p.getVert 0))).append (q_beg.copy rfl (congrArg p.getVert (by omega))),
      by simp [hq_end, hq_beg]; omega⟩⟩

private lemma shortest_odd_cycle_chordless {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {p : G.Walk v₀ v₀} (hp_odd : Odd p.length)
    (hmin : ∀ (w : V) (q : G.Walk w w), Odd q.length → p.length ≤ q.length)
    {i j : ℕ} (hij : i < j) (hj : j < p.length) (hadj : G.Adj (p.getVert i) (p.getVert j)) :
    j = i + 1 ∨ (i = 0 ∧ j = p.length - 1) := by
  obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := walk_cycle_arc_pair p hij hj
  rcases Nat.even_or_odd (j - i) with hev | hodd
  · have hle := hmin (p.getVert j) (Walk.cons hadj.symm q₁)
      (by rw [Walk.length_cons, hq₁]; exact Even.add_odd hev odd_one)
    rw [Walk.length_cons, hq₁] at hle; right; omega
  · have hev₂ : Even (p.length - (j - i)) := by
      by_contra hno; have hsum_ev := hodd.add_odd (Nat.not_even_iff_odd.mp hno)
      rw [show (j - i) + (p.length - (j - i)) = p.length by omega] at hsum_ev
      exact Nat.not_even_iff_odd.mpr hp_odd hsum_ev
    have hle := hmin (p.getVert i) (Walk.cons hadj q₂)
      (by rw [Walk.length_cons, hq₂]; exact Even.add_odd hev₂ odd_one)
    rw [Walk.length_cons, hq₂] at hle; left; omega

private lemma cycle_vert_index {V : Type*} {G : SimpleGraph V} {v₀ : V} {p : G.Walk v₀ v₀}
    (hp : 0 < p.length) {x : V} (hx : x ∈ p.support) : ∃ i < p.length, p.getVert i = x := by
  rw [Walk.mem_support_iff_exists_getVert] at hx; obtain ⟨i, hi, hle⟩ := hx
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨0, hp, by simpa using hi⟩
  · exact ⟨i, hlt, hi⟩

private lemma shortest_odd_cycle_neighbors_le_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (htri : G.CliqueFree 3) {v₀ : V} {p : G.Walk v₀ v₀}
    (hp_cyc : p.IsCycle) (hp_odd : Odd p.length)
    (hmin : ∀ (w : V) (q : G.Walk w w), Odd q.length → p.length ≤ q.length) (x : V) :
    (G.neighborFinset x ∩ p.support.toFinset).card ≤ 2 := by
  classical
  let γ : Fin p.length → V := fun i ↦ p.getVert i.val
  have hp_pos : 0 < p.length := by have := hp_cyc.three_le_length; omega
  have hγ_inj : Function.Injective γ := fun i j hij ↦ Fin.ext <| hp_cyc.getVert_injOn'
    (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) hij
  let F : Finset (Fin p.length) := univ.filter fun i ↦ G.Adj x (γ i)
  have hsub : G.neighborFinset x ∩ p.support.toFinset ⊆ F.image γ := fun y hy ↦ by
    rcases mem_inter.mp hy with ⟨hyN, hyC⟩
    obtain ⟨i, hi, rfl⟩ := cycle_vert_index hp_pos (List.mem_toFinset.mp hyC)
    exact mem_image.mpr ⟨⟨i, hi⟩,
      mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset x _).mp hyN⟩, rfl⟩
  by_contra hgt
  have h3 : 3 ≤ F.card := by
    have := card_le_card hsub; rw [card_image_of_injective _ hγ_inj] at this; omega
  have hFne : F.Nonempty := card_pos.mp (by omega)
  let a := F.min' hFne; let c := F.max' hFne
  have hF_le : F.card ≤ (F \ {a, c}).card + 2 := by
    have := card_sdiff_add_card_inter F {a, c}
    have := (card_le_card (inter_subset_right : F ∩ {a, c} ⊆ {a, c})).trans
      (card_insert_le a {c})
    simp only [card_singleton] at this; omega
  obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (F \ {a, c}).card)
  obtain ⟨hbF, hbac⟩ := mem_sdiff.mp hb
  have hab : a.val < b.val := lt_of_le_of_ne (F.min'_le b hbF) fun h ↦ hbac (by simp [Fin.ext h])
  have hbc : b.val < c.val := lt_of_le_of_ne (F.le_max' b hbF) fun h ↦ hbac (by simp [Fin.ext h])
  have ha_adj : G.Adj x (p.getVert a.val) := (mem_filter.mp (F.min'_mem hFne)).2
  have hb_adj : G.Adj x (p.getVert b.val) := (mem_filter.mp hbF).2
  have hc_adj : G.Adj x (p.getVert c.val) := (mem_filter.mp (F.max'_mem hFne)).2
  have hnab : b.val - a.val ≥ 2 := by
    by_contra hlt; exact not_adj_triangle htri ha_adj
      ((show b.val = a.val + 1 by omega) ▸ p.adj_getVert_succ (by omega)) hb_adj
  have hnbc : c.val - b.val ≥ 2 := by
    by_contra hlt; exact not_adj_triangle htri hb_adj
      ((show c.val = b.val + 1 by omega) ▸ p.adj_getVert_succ (by omega)) hc_adj
  have hnca : p.length - c.val + a.val ≥ 2 := by
    by_contra hlt; have ha0 : a.val = 0 := by omega
    have hcL : c.val = p.length - 1 := by omega
    have h := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
    rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h
    exact not_adj_triangle htri hc_adj (by simpa [ha0, hcL] using h) ha_adj
  obtain ⟨qab, hqab⟩ := walk_between_getVert p (b.val - a.val) a.val (by omega)
  obtain ⟨qbc, hqbc⟩ := walk_between_getVert p (c.val - b.val) b.val (by omega)
  obtain ⟨_, ⟨qca, hqca⟩⟩ := walk_cycle_arc_pair p (by omega : a.val < c.val) c.isLt
  have hkill : ∀ {u v : V} (q : G.Walk u v), G.Adj x u → G.Adj x v →
      Odd q.length → q.length + 2 < p.length → False := fun q hxu hxv hqo hqlt ↦ by
    let q' : G.Walk x x := Walk.cons hxu (q.append (Walk.cons hxv.symm Walk.nil))
    have hq'len : q'.length = q.length + 2 := by simp [q']
    have hle := hmin x q' (hq'len ▸ Odd.add_even hqo even_two); omega
  rcases Nat.even_or_odd (b.val - a.val) with hab_ev | hab_odd
  · rcases Nat.even_or_odd (c.val - b.val) with hbc_ev | hbc_odd
    · have hca_odd : Odd (p.length - (c.val - a.val)) := by
        by_contra hca_ev; have hev := (hab_ev.add hbc_ev).add (Nat.not_odd_iff_even.mp hca_ev)
        rw [show (b.val - a.val) + (c.val - b.val) + (p.length - (c.val - a.val)) =
          p.length by omega] at hev; exact Nat.not_even_iff_odd.mpr hp_odd hev
      exact hkill qca hc_adj ha_adj (hqca ▸ hca_odd) (by rw [hqca]; omega)
    · exact hkill (qbc.copy rfl (congrArg p.getVert (by omega))) hb_adj hc_adj
        (by simpa [hqbc] using hbc_odd) (by simp [hqbc]; omega)
  · exact hkill (qab.copy rfl (congrArg p.getVert (by omega))) ha_adj hb_adj
      (by simpa [hqab] using hab_odd) (by simp [hqab]; omega)

private lemma exists_induced_c5_of_card13_fourRegular_triangleFree {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 4) (htri : G.CliqueFree 3) :
    ∃ c : Fin 5 → V, Function.Injective c ∧
      ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ (i - j = 1 ∨ j - i = 1) := by
  classical
  obtain ⟨v₀, p, hp_cyc, hp_odd, hmin⟩ := shortest_odd_walk_isCycle
    (exists_odd_closed_walk_of_card_odd_fourRegular (hcard ▸ (by decide : Odd 13)) hreg)
  let L := p.length; let C : Finset V := p.support.toFinset
  have hL3 : 3 ≤ L := hp_cyc.three_le_length
  have hC_img : C = (range L).image p.getVert := by
    ext x; simp only [C, List.mem_toFinset, mem_image, mem_range]
    exact ⟨cycle_vert_index (by omega), fun ⟨i, _, hi⟩ ↦ hi ▸ Walk.getVert_mem_support p i⟩
  have hC_card : C.card = L := by
    rw [hC_img, card_image_of_injOn (fun i hi j hj hij ↦ hp_cyc.getVert_injOn'
      (by simp only [Set.mem_ofPred_eq]; rw [coe_range, Set.mem_Iio] at hi; omega)
      (by simp only [Set.mem_ofPred_eq]; rw [coe_range, Set.mem_Iio] at hj; omega) hij), card_range]
  have hL_ne3 : L ≠ 3 := fun h3 ↦ not_adj_triangle htri
    (p.adj_getVert_succ (by omega : 0 < L)) (p.adj_getVert_succ (by omega : 1 < L))
    ((show p.getVert 3 = p.getVert 0 by rw [← h3, Walk.getVert_length]; simp) ▸
      p.adj_getVert_succ (by omega : 2 < L)).symm
  have hL5 : 5 ≤ L := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hadj_succ (k : ℕ) (hk : k < L) : G.Adj (p.getVert k) (p.getVert ((k + 1) % L)) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with heq | hlt2
    · have heq' : k + 1 = L := heq; rw [heq', Nat.mod_self]; have h := p.adj_getVert_succ hk
      rw [heq', Walk.getVert_length] at h; exact (Walk.getVert_zero p).symm ▸ h
    · rw [Nat.mod_eq_of_lt hlt2]; exact p.adj_getVert_succ hk
  have hdeg_C : ∀ u ∈ C, (G.neighborFinset u ∩ C).card = 2 := fun u hu ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hC_img ▸ hu); rw [mem_range] at hi
    have hle := shortest_odd_cycle_neighbors_le_two htri hp_cyc hp_odd hmin (p.getVert i)
    change (G.neighborFinset (p.getVert i) ∩ C).card ≤ 2 at hle
    let j₁ := (i + 1) % L; let j₂ := if i = 0 then L - 1 else i - 1
    have hj₂_lt : j₂ < L := by dsimp [j₂]; split_ifs <;> omega
    have hj₂_step : (j₂ + 1) % L = i := by
      dsimp [j₂]; split_ifs with hi0 <;> [rw [show L - 1 + 1 = L by omega, Nat.mod_self, hi0];
        rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]]
    have hj_ne : j₁ ≠ j₂ := by
      dsimp [j₁, j₂]; by_cases h1 : i + 1 = L
      · rw [h1, Nat.mod_self]; split_ifs <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
    have hv_ne : p.getVert j₁ ≠ p.getVert j₂ := fun h ↦ hj_ne <| hp_cyc.getVert_injOn'
      (by simp only [Set.mem_ofPred_eq]; have := Nat.mod_lt (i + 1) (by omega : 0 < L); omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h
    have hge : 2 ≤ (G.neighborFinset (p.getVert i) ∩ C).card := by
      rw [← card_pair hv_ne]
      exact card_le_card (insert_subset_iff.mpr
        ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hadj_succ i hi),
           List.mem_toFinset.mpr (Walk.getVert_mem_support p _)⟩,
         singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
           (hj₂_step ▸ (hadj_succ j₂ hj₂_lt).symm),
           List.mem_toFinset.mpr (Walk.getVert_mem_support p _)⟩)⟩)
    omega
  have hsum_L : ∑ u ∈ C, (G.neighborFinset u ∩ Cᶜ).card = 2 * L := by
    have hterm (u : V) (hu : u ∈ C) : (G.neighborFinset u ∩ Cᶜ).card = 2 := by
      have h := card_inter_add_card_sdiff (G.neighborFinset u) C
      rw [G.card_neighborFinset_eq_degree, hreg u, hdeg_C u hu, sdiff_eq_inter_compl] at h; omega
    rw [sum_congr rfl hterm, sum_const, hC_card, smul_eq_mul, mul_comm]
  have hsum_R : ∑ x ∈ Cᶜ, (G.neighborFinset x ∩ C).card ≤ 2 * (13 - L) :=
    (sum_le_sum fun x _ ↦ shortest_odd_cycle_neighbors_le_two htri hp_cyc hp_odd hmin x).trans_eq
      (by rw [sum_const, smul_eq_mul, mul_comm, card_compl, hcard, hC_card])
  have hdc := sum_inter_card_eq G C Cᶜ; rw [hsum_L] at hdc
  have hL_eq5 : L = 5 := by
    obtain ⟨k, hk⟩ := hp_odd; have hle6 : 2 * L ≤ 2 * (13 - L) := hdc ▸ hsum_R; omega
  let c : Fin 5 → V := fun i ↦ p.getVert i.val
  have hc_step : ∀ k : Fin 5, G.Adj (c k) (c (k + 1)) := fun k ↦ by
    fin_cases k <;> try exact p.adj_getVert_succ (by omega)
    change G.Adj (p.getVert 4) (p.getVert 0)
    have h45 := p.adj_getVert_succ (by omega : 4 < p.length)
    rw [show (4 + 1 : ℕ) = p.length by omega, Walk.getVert_length] at h45
    exact (Walk.getVert_zero p).symm ▸ h45
  have hfwd {a b : Fin 5} (hab : a.val < b.val) (hadj : G.Adj (c a) (c b)) :
      a - b = 1 ∨ b - a = 1 := by
    have hres := shortest_odd_cycle_chordless hp_odd hmin hab (by omega) hadj
    rw [show p.length = 5 from hL_eq5] at hres
    rcases hres with hsucc | ⟨ha0, hb4⟩
    · right; apply Fin.ext; simp [Fin.val_sub, hsucc]; omega
    · left; have : a = 0 := Fin.ext ha0; have : b = 4 := Fin.ext hb4; subst_vars; decide
  refine ⟨c, fun i j hij ↦ Fin.ext <| hp_cyc.getVert_injOn'
    (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) hij,
    fun i j ↦ ⟨fun hadj ↦ ?_, fun hdiff ↦ ?_⟩⟩
  · rcases lt_trichotomy i.val j.val with hij | heq | hji
    · exact hfwd hij hadj
    · exact absurd (Fin.ext heq) (hadj.ne.comp (congrArg c))
    · simpa [or_comm] using hfwd hji hadj.symm
  · have hsub1 : ∀ a b : Fin 5, a - b = 1 → a = b + 1 := by decide
    rcases hdiff with h1 | h1 <;> [obtain rfl := hsub1 i j h1; obtain rfl := hsub1 j i h1] <;>
      [exact (hc_step j).symm; exact hc_step i]

/-! ### 4. Partition `W = V \ range c`, True-Twin Lemma, and Elimination of `W₀` -/

private lemma fin5_indep_card_le_two {S : Finset (Fin 5)}
    (hind : ∀ i ∈ S, (i + 1) ∉ S) : S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨T, hTS, hT3⟩ := exists_subset_card_eq (by omega : 3 ≤ S.card)
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := card_eq_three.mp hT3
  have ha : a ∈ S := hTS (hTeq ▸ by simp); have hb : b ∈ S := hTS (hTeq ▸ by simp)
  have hc : c ∈ S := hTS (hTeq ▸ by simp)
  have hfin : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      (x + 1 = y ∨ y + 1 = x ∨ x + 1 = z ∨ z + 1 = x ∨ y + 1 = z ∨ z + 1 = y) := by decide
  rcases hfin a b c hab hac hbc with h | h | h | h | h | h <;>
    first | exact hind a ha (h ▸ hb) | exact hind b hb (h ▸ ha) | exact hind a ha (h ▸ hc) |
      exact hind c hc (h ▸ ha) | exact hind b hb (h ▸ hc) | exact hind c hc (h ▸ hb)

private lemma fin5_indep_two_unique {S : Finset (Fin 5)} (hind : ∀ i ∈ S, (i + 1) ∉ S)
    (hcard : S.card = 2) : ∃! i : Fin 5, S = {i - 1, i + 1} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
  have hfin : ∀ x y : Fin 5, x ≠ y → x + 1 ≠ y → y + 1 ≠ x →
      ∃ i : Fin 5, (x = i - 1 ∧ y = i + 1) ∨ (x = i + 1 ∧ y = i - 1) := by decide
  have huniq : ∀ i j : Fin 5, j - 1 ∈ ({i - 1, i + 1} : Finset (Fin 5)) →
      j + 1 ∈ ({i - 1, i + 1} : Finset (Fin 5)) → j = i := by decide
  obtain ⟨i, hpair⟩ := hfin a b hab
    (fun h ↦ hind a (by simp) (h ▸ by simp)) (fun h ↦ hind b (by simp) (h ▸ by simp))
  have heq : ({a, b} : Finset (Fin 5)) = {i - 1, i + 1} := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; (ext z; simp [or_comm])]
  refine ⟨i, heq, fun j hj ↦ ?_⟩
  dsimp only at hj; rw [heq] at hj; exact huniq i j (hj ▸ by simp) (hj ▸ by simp)

private lemma fin5_c5_adj_pm : ∀ i : Fin 5, (i - (i - 1) = 1 ∨ (i - 1) - i = 1) ∧
    (i - (i + 1) = 1 ∨ (i + 1) - i = 1) ∧ i + 1 ≠ i - 1 ∧
    ((i + 2) - (i - 2) = 1 ∨ (i - 2) - (i + 2) = 1) := by decide

private lemma fin5_c5_eq_pm :
    ∀ i j : Fin 5, (i - j = 1 ∨ j - i = 1) → j = i - 1 ∨ j = i + 1 := by decide

private lemma c5_inter_C {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {c : Fin 5 → V} (hc_adj : ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ (i - j = 1 ∨ j - i = 1))
    (i : Fin 5) : G.neighborFinset (c i) ∩ univ.image c = {c (i - 1), c (i + 1)} := by
  ext z; simp only [mem_inter, G.mem_neighborFinset, mem_image, mem_univ, true_and, mem_insert,
    mem_singleton]
  refine ⟨fun ⟨hadj, ⟨j, hj⟩⟩ ↦ (fin5_c5_eq_pm i j ((hc_adj i j).mp (hj ▸ hadj))).elim
    (fun h ↦ Or.inl (hj ▸ h ▸ rfl)) (fun h ↦ Or.inr (hj ▸ h ▸ rfl)), ?_⟩
  rintro (rfl | rfl) <;> [exact ⟨(hc_adj i (i - 1)).mpr (fin5_c5_adj_pm i).1, ⟨i - 1, rfl⟩⟩;
    exact ⟨(hc_adj i (i + 1)).mpr (fin5_c5_adj_pm i).2.1, ⟨i + 1, rfl⟩⟩]

private abbrev TwinTri (i a b d : Fin 5) : Prop :=
  a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ b ≠ i ∧ d ≠ i ∧ (a - d = 1 ∨ d - a = 1) ∧
  (a - i = 1 ∨ i - a = 1) ∧ (b - i = 1 ∨ i - b = 1) ∧ ¬ (a - b = 1 ∨ b - a = 1) ∧
  ¬ (b - d = 1 ∨ d - b = 1) ∧ ¬ (d - i = 1 ∨ i - d = 1) ∧ (a = i - 1 ∨ a = i + 1) ∧
  (b = i - 1 ∨ b = i + 1) ∧ ¬ (d = i - 1 ∨ d = i + 1) ∧ ¬ (i = i - 1 ∨ i = i + 1)

private lemma fin5_twin_tri : ∀ i : Fin 5,
    TwinTri i (i - 1) (i + 1) (i - 2) ∧ TwinTri i (i + 1) (i - 1) (i + 2) := by decide

private lemma true_twin_of_w2 {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 4) (htri : G.CliqueFree 3) (hnoA6 : IsEmpty (a6Graph ↪g G))
    {c : Fin 5 → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ (i - j = 1 ∨ j - i = 1))
    {w : V} (hwC : ∀ j : Fin 5, w ≠ c j) {i : Fin 5}
    (hw_adj : ∀ j : Fin 5, G.Adj w (c j) ↔ j = i - 1 ∨ j = i + 1) :
    G.neighborFinset w = G.neighborFinset (c i) := by
  refine eq_of_subset_of_card_le ?_ (by simp [G.card_neighborFinset_eq_degree, hreg w, hreg (c i)])
  intro z hz; have hwz := (G.mem_neighborFinset w z).mp hz
  rw [G.mem_neighborFinset]; by_contra hnciz
  have hzC : ∀ j : Fin 5, z ≠ c j := fun j hmem ↦ by
    subst hmem; rcases (hw_adj j).mp hwz with rfl | rfl <;>
      [exact hnciz ((hc_adj i (i - 1)).mpr (fin5_c5_adj_pm i).1);
       exact hnciz ((hc_adj i (i + 1)).mpr (fin5_c5_adj_pm i).2.1)]
  have hkill : ∀ {a b d : Fin 5}, TwinTri i a b d → ¬ G.Adj z (c d) → False := by
    rintro a b d ⟨hab, had, hbd, hbi, hdi, ead, eai, ebi, nab, nbd, ndi, haw, hbw, hdnw, hinw⟩ hzd
    exact no_a6_six hnoA6 (c a) (c b) z (c d) (c i) w
      (hc_inj.ne hab) (hzC a).symm (hzC b).symm (hc_inj.ne hbd) (hzC d) (hzC i)
      (hc_inj.ne hdi) (hwC d).symm (hwC i).symm
      ((hc_adj a d).mpr ead) ((hc_adj a i).mpr eai) ((hw_adj a).mpr haw).symm
      ((hc_adj b i).mpr ebi) ((hw_adj b).mpr hbw).symm hwz.symm (fun h ↦ nab ((hc_adj a b).mp h))
      (fun h ↦ not_adj_triangle htri hwz h.symm ((hw_adj a).mpr haw))
      (fun h ↦ not_adj_triangle htri hwz h.symm ((hw_adj b).mpr hbw))
      (fun h ↦ nbd ((hc_adj b d).mp h)) hzd (fun h ↦ hnciz h.symm)
      (fun h ↦ ndi ((hc_adj d i).mp h)) (fun h ↦ hdnw ((hw_adj d).mp h.symm))
      (fun h ↦ hinw ((hw_adj i).mp h.symm))
  have hc_m2_p2 : G.Adj (c (i + 2)) (c (i - 2)) := (hc_adj _ _).mpr (fin5_c5_adj_pm i).2.2.2
  by_cases hzp2 : G.Adj z (c (i + 2))
  · exact hkill (fin5_twin_tri i).1 fun h ↦ not_adj_triangle htri hzp2 hc_m2_p2 h
  · exact hkill (fin5_twin_tri i).2 hzp2

private lemma w0_empty_of_c5 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 4) (htri : G.CliqueFree 3)
    {C W W₂ W₁ W₀ : Finset V} (hW₁_sub : W₁ ⊆ W) (hCW : Disjoint C W)
    (hW_part : W₂.card + W₁.card + W₀.card = 8) (hsum_W : 2 * W₂.card + W₁.card = 10)
    (hW_cov : ∀ u : V, u ∈ C ∨ u ∈ W₂ ∨ u ∈ W₁ ∨ u ∈ W₀)
    (hW₂_C : ∀ w ∈ W₂, (G.neighborFinset w ∩ C).card = 2)
    (hW₁_C : ∀ z ∈ W₁, (G.neighborFinset z ∩ C).card = 1)
    (hW₀_C : ∀ q ∈ W₀, (G.neighborFinset q ∩ C).card = 0)
    (hno_W₂_W₀ : ∀ w ∈ W₂, ∀ q ∈ W₀, ¬ G.Adj w q) : W₀ = ∅ := by
  by_contra hne; obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hne
  have h10 : Disjoint W₁ W₀ := disjoint_left.mpr fun z h1 h2 ↦
    absurd ((hW₁_C z h1).symm.trans (hW₀_C z h2)) (by decide)
  have hq_sub : G.neighborFinset q ⊆ (W₁ ∪ W₀) \ {q} := fun z hz ↦ by
    have hadj := (G.mem_neighborFinset q z).mp hz
    rcases hW_cov z with h | h | h | h
    · exact absurd ((card_eq_zero.mp (hW₀_C q hq)) ▸ mem_inter.mpr ⟨hz, h⟩) (notMem_empty z)
    · exact absurd hadj.symm (hno_W₂_W₀ z h q hq)
    · exact mem_sdiff.mpr ⟨mem_union_left W₀ h, notMem_singleton.mpr hadj.ne.symm⟩
    · exact mem_sdiff.mpr ⟨mem_union_right W₁ h, notMem_singleton.mpr hadj.ne.symm⟩
  have hq_card : 5 ≤ W₁.card + W₀.card := by
    have hle := card_le_card hq_sub
    rw [G.card_neighborFinset_eq_degree, hreg q, card_sdiff_of_subset
      (singleton_subset_iff.mpr (mem_union_right W₁ hq)), card_union_of_disjoint h10,
      card_singleton] at hle; omega
  have h341 : W₂.card = 3 ∧ W₁.card = 4 ∧ W₀.card = 1 := by
    have : 1 ≤ W₀.card := card_pos.mpr ⟨q, hq⟩; omega
  have hW₀_eq : W₀ = {q} := by
    obtain ⟨q', hq'⟩ := card_eq_one.mp h341.2.2; rw [hq', mem_singleton] at hq; rwa [hq]
  have hq_eq_W₁ : G.neighborFinset q = W₁ := eq_of_subset_of_card_le (fun z hz ↦ by
      have hm := mem_sdiff.mp (hq_sub hz); rw [hW₀_eq, mem_union, mem_singleton] at hm
      exact hm.1.resolve_right hm.2) (by rw [G.card_neighborFinset_eq_degree, hreg q, h341.2.1])
  have hW₁_ind : ∀ x ∈ W₁, ∀ y ∈ W₁, ¬ G.Adj x y := fun x hx y hy hadj ↦
    not_adj_triangle htri ((G.mem_neighborFinset q x).mp (hq_eq_W₁ ▸ hx)) hadj
      ((G.mem_neighborFinset q y).mp (hq_eq_W₁ ▸ hy))
  have hW₁_deg_W₂ : ∀ z ∈ W₁, 2 ≤ (G.neighborFinset z ∩ W₂).card := fun z hz ↦ by
    have hsub : G.neighborFinset z ⊆ (G.neighborFinset z ∩ C) ∪ {q} ∪ (G.neighborFinset z ∩ W₂) :=
      fun y hy ↦ by
        rcases hW_cov y with hyC | hy2 | hy1 | hy0
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hy, hyC⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hy, hy2⟩)
        · exact absurd ((G.mem_neighborFinset z y).mp hy) (hW₁_ind z hz y hy1)
        · rw [hW₀_eq, mem_singleton] at hy0
          exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr hy0))
    have hle := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [G.card_neighborFinset_eq_degree, hreg z, hW₁_C z hz, card_singleton] at hle; omega
  have hW₂_deg_W₁ : ∀ w ∈ W₂, (G.neighborFinset w ∩ W₁).card ≤ 2 := fun w hw ↦ by
    have hle := card_le_card (union_subset inter_subset_left inter_subset_left :
      (G.neighborFinset w ∩ C) ∪ (G.neighborFinset w ∩ W₁) ⊆ G.neighborFinset w)
    rw [card_union_of_disjoint ((hCW.mono_right hW₁_sub).mono inter_subset_right
      inter_subset_right), G.card_neighborFinset_eq_degree, hreg w, hW₂_C w hw] at hle; omega
  have := sum_inter_card_eq G W₁ W₂
  have hsL : 8 ≤ ∑ z ∈ W₁, (G.neighborFinset z ∩ W₂).card := (by
    rw [sum_const, h341.2.1, smul_eq_mul] : 8 = ∑ _ ∈ W₁, 2).trans_le (sum_le_sum hW₁_deg_W₂)
  have hsR := (sum_le_sum hW₂_deg_W₁).trans_eq (by rw [sum_const, h341.1, smul_eq_mul])
  omega

/-! ### 5. Elimination of `(2, 6, 0)` and Main Theorem -/

private lemma fin5_succ_a6 : ∀ i : Fin 5,
    (i ≠ i + 2 ∧ i ≠ i - 1 ∧ i + 2 ≠ i - 1 ∧
     (i - (i - 1) = 1 ∨ (i - 1) - i = 1) ∧ (i - (i + 1) = 1 ∨ (i + 1) - i = 1) ∧
     ((i + 2) - (i + 1) = 1 ∨ (i + 1) - (i + 2) = 1) ∧ i ≠ i + 1 ∧
     ¬ (i - (i + 2) = 1 ∨ (i + 2) - i = 1) ∧ i + 2 ≠ i + 1 ∧ i - 1 ≠ i + 1 ∧
     ¬ ((i + 2) - (i - 1) = 1 ∨ (i - 1) - (i + 2) = 1) ∧ i + 2 ≠ i ∧ i - 1 ≠ i ∧
     ¬ ((i - 1) - (i + 1) = 1 ∨ (i + 1) - (i - 1) = 1) ∧ i + 1 ≠ i) ∧ (i - 1 ≠ i + 1) := by decide

private lemma not_adj_S_succ {V : Type*} {G : SimpleGraph V} (hnoA6 : IsEmpty (a6Graph ↪g G))
    {c : Fin 5 → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ (i - j = 1 ∨ j - i = 1))
    {i : Fin 5} {x y : V} (hxC : ∀ j : Fin 5, G.Adj x (c j) ↔ j = i)
    (hyC : ∀ j : Fin 5, G.Adj y (c j) ↔ j = i + 1) (hxy : G.Adj x y) : False := by
  have hne_c : ∀ {z : V} {m : Fin 5}, (∀ j : Fin 5, G.Adj z (c j) ↔ j = m) →
      ∀ k : Fin 5, c k ≠ z := fun hz k h ↦ (fin5_c5_adj_pm k).2.2.1 <|
    ((hz (k + 1)).mp (h ▸ (hc_adj k (k + 1)).mpr (fin5_c5_adj_pm k).2.1)).trans
      ((hz (k - 1)).mp (h ▸ (hc_adj k (k - 1)).mpr (fin5_c5_adj_pm k).1)).symm
  obtain ⟨⟨h02, _, h23, e03, e05, e25, n01, n02, n12, n13, n23, n24, n34, n35, n45⟩, h35⟩ :=
    fin5_succ_a6 i
  exact no_a6_six hnoA6 (c i) y (c (i + 2)) (c (i - 1)) x (c (i + 1))
    (hne_c hyC i) (hc_inj.ne h02) (hne_c hyC (i + 2)).symm (hne_c hyC (i - 1)).symm
    (hc_inj.ne h23) (hne_c hxC (i + 2)) (hne_c hxC (i - 1)) (hc_inj.ne h35) (hne_c hxC (i + 1)).symm
    ((hc_adj i (i - 1)).mpr e03) ((hxC i).mpr rfl).symm ((hc_adj i (i + 1)).mpr e05)
    hxy.symm ((hyC (i + 1)).mpr rfl) ((hc_adj (i + 2) (i + 1)).mpr e25)
    (fun h ↦ n01 ((hyC i).mp h.symm)) (fun h ↦ n02 ((hc_adj i (i + 2)).mp h))
    (fun h ↦ n12 ((hyC (i + 2)).mp h)) (fun h ↦ n13 ((hyC (i - 1)).mp h))
    (fun h ↦ n23 ((hc_adj (i + 2) (i - 1)).mp h)) (fun h ↦ n24 ((hxC (i + 2)).mp h.symm))
    (fun h ↦ n34 ((hxC (i - 1)).mp h.symm)) (fun h ↦ n35 ((hc_adj (i - 1) (i + 1)).mp h))
    (fun h ↦ n45 ((hxC (i + 1)).mp h))

private def delta5 (p j : Fin 5) : ℕ := if j = p - 1 ∨ j = p + 1 then 1 else 0
private def eps5 (p j : Fin 5) : ℕ := if p = j then 1 else 0
private def sCard5 (p q j : Fin 5) : ℕ := 2 - delta5 p j - delta5 q j

private lemma fin5_pick_sCard : ∀ p q : Fin 5, ∃ j : Fin 5, 0 < sCard5 p q j ∧
    1 + eps5 p j + eps5 q j + sCard5 p q (j - 2) + sCard5 p q (j + 2) < 4 := by decide
private lemma fin5_s_cases : ∀ a b : Fin 5,
    a ≠ b → a ≠ b + 1 → a ≠ b - 1 → a = b - 2 ∨ a = b + 2 := by decide
private lemma fin5_sub_add_one : ∀ a : Fin 5, (a - 1) + 1 = a := by decide

private lemma elim_260 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 4) (htri : G.CliqueFree 3)
    (hnoA6 : IsEmpty (a6Graph ↪g G)) {c : Fin 5 → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ (i - j = 1 ∨ j - i = 1))
    {W₂ W₁ : Finset V} (hC2 : Disjoint (univ.image c) W₂)
    (hC1 : Disjoint (univ.image c) W₁) (h21 : Disjoint W₂ W₁)
    (hcov : univ.image c ∪ W₂ ∪ W₁ = univ) (hW₂_card : W₂.card = 2)
    (hW₁_C : ∀ z ∈ W₁, (G.neighborFinset z ∩ univ.image c).card = 1)
    (hw2_twin : ∀ w ∈ W₂, ∃ i : Fin 5,
      (∀ j : Fin 5, G.Adj w (c j) ↔ j = i - 1 ∨ j = i + 1) ∧
        G.neighborFinset w = G.neighborFinset (c i)) : False := by
  classical
  let S : Fin 5 → Finset V := fun i ↦ W₁.filter fun z ↦ G.Adj z (c i)
  have hz_unique_S : ∀ z ∈ W₁, ∃! i : Fin 5, z ∈ S i := fun z hz ↦ by
    let idx := univ.filter fun j : Fin 5 ↦ G.Adj z (c j)
    have himg : G.neighborFinset z ∩ univ.image c = idx.image c := by
      ext y; simp only [mem_inter, G.mem_neighborFinset, mem_image, mem_univ, true_and, idx]
      exact ⟨fun ⟨hzy, j, hj⟩ ↦ ⟨j, mem_filter.mpr ⟨mem_univ _, hj ▸ hzy⟩, hj⟩,
        fun ⟨j, hjf, hj⟩ ↦ ⟨hj ▸ (mem_filter.mp hjf).2, j, hj⟩⟩
    obtain ⟨i, hi⟩ := card_eq_one.mp
      (by rw [← card_image_of_injective idx hc_inj, ← himg]; exact hW₁_C z hz)
    have hzi : i ∈ idx := hi ▸ mem_singleton_self i
    exact ⟨i, mem_filter.mpr ⟨hz, (mem_filter.mp hzi).2⟩, fun j hj ↦
      mem_singleton.mp (hi ▸ mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2⟩)⟩
  obtain ⟨w₀, w₁, hw₀₁, hW₂_eq⟩ := card_eq_two.mp hW₂_card
  obtain ⟨p₀, hp₀_adj, hp₀_N⟩ := hw2_twin w₀ (hW₂_eq ▸ mem_insert_self w₀ {w₁})
  obtain ⟨p₁, hp₁_adj, hp₁_N⟩ := hw2_twin w₁ (hW₂_eq ▸ mem_insert_of_mem (mem_singleton_self w₁))
  have hS_card : ∀ j : Fin 5, (S j).card = sCard5 p₀ p₁ j := fun j ↦ by
    have hS_eq : S j = G.neighborFinset (c j) ∩ W₁ := by
      ext z; simp only [S, mem_inter, G.mem_neighborFinset, mem_filter, G.adj_comm]; tauto
    have hdeg_sum : (G.neighborFinset (c j) ∩ univ.image c).card +
        (G.neighborFinset (c j) ∩ W₂).card + (S j).card = 4 := by
      rw [hS_eq, ← card_union_of_disjoint (hC2.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, ← card_union_of_disjoint
          ((disjoint_union_left.mpr ⟨hC1, h21⟩).mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, hcov, inter_univ, G.card_neighborFinset_eq_degree, hreg (c j)]
    have hW₂c : (G.neighborFinset (c j) ∩ W₂).card = delta5 p₀ j + delta5 p₁ j := by
      rw [hW₂_eq, inter_pair_card _ hw₀₁]
      simp [G.mem_neighborFinset, G.adj_comm, hp₀_adj j, hp₁_adj j, delta5]
    rw [c5_inter_C hc_adj j, card_pair (hc_inj.ne (fin5_c5_adj_pm j).2.2.1.symm), hW₂c]
      at hdeg_sum
    simp only [sCard5, delta5] at hdeg_sum ⊢; omega
  obtain ⟨j, hj_pos, hj_lt⟩ := fin5_pick_sCard p₀ p₁
  obtain ⟨z, hz⟩ := card_pos.mp (hS_card j ▸ hj_pos)
  have hC_uniq : ∀ {u} {k}, u ∈ W₁ → u ∈ S k → ∀ m : Fin 5, G.Adj u (c m) ↔ m = k :=
    fun {u k} hu hk m ↦ ⟨fun h ↦ (hz_unique_S u hu).unique (mem_filter.mpr ⟨hu, h⟩) hk,
      fun h ↦ h ▸ (mem_filter.mp hk).2⟩
  have hzC : ∀ k : Fin 5, G.Adj z (c k) ↔ k = j := hC_uniq (mem_filter.mp hz).1 hz
  have hz_sub : G.neighborFinset z ⊆
      ({c j} ∪ (G.neighborFinset z ∩ W₂) ∪ S (j - 2) ∪ S (j + 2)) := fun y hy ↦ by
    have hadj := (G.mem_neighborFinset z y).mp hy
    have hyU : y ∈ univ.image c ∪ W₂ ∪ W₁ := hcov ▸ mem_univ y
    simp only [mem_union] at hyU ⊢
    rcases hyU with (hyC | hy2) | hy1
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hyC
      exact Or.inl (Or.inl (Or.inl (mem_singleton.mpr (by rw [(hzC k).mp hadj]))))
    · exact Or.inl (Or.inl (Or.inr (mem_inter.mpr ⟨hy, hy2⟩)))
    · obtain ⟨k, hk, _⟩ := hz_unique_S y hy1
      have hyC_k := hC_uniq hy1 hk
      have hne0 : k ≠ j := fun h ↦
        not_adj_triangle htri ((hzC j).mpr rfl) (G.adj_symm (h ▸ (mem_filter.mp hk).2)) hadj
      have hnep1 : k ≠ j + 1 := fun h ↦
        not_adj_S_succ hnoA6 hc_inj hc_adj hzC (fun m ↦ by simpa [h] using hyC_k m) hadj
      have hnem1 : k ≠ j - 1 := fun h ↦
        not_adj_S_succ hnoA6 hc_inj hc_adj (fun m ↦ by simpa [h] using hyC_k m)
          (fun m ↦ by simpa [fin5_sub_add_one j] using hzC m) hadj.symm
      rcases fin5_s_cases k j hne0 hnep1 hnem1 with rfl | rfl <;>
        [exact Or.inl (Or.inr hk); exact Or.inr hk]
  have hz_W₂_le : (G.neighborFinset z ∩ W₂).card ≤ eps5 p₀ j + eps5 p₁ j := by
    rw [hW₂_eq, inter_pair_card _ hw₀₁]
    have h_le : ∀ (w : V) (p : Fin 5), G.neighborFinset w = G.neighborFinset (c p) →
        (if w ∈ G.neighborFinset z then 1 else 0) ≤ eps5 p j := fun w p hwN ↦ by
      by_cases hw : G.Adj z w
      · have hpj : p = j := (hzC p).mp ((G.mem_neighborFinset (c p) z).mp
          (hwN ▸ (G.mem_neighborFinset w z).mpr hw.symm)).symm
        simp [G.mem_neighborFinset, hw, eps5, hpj]
      · simp [G.mem_neighborFinset, hw]
    exact Nat.add_le_add (h_le w₀ p₀ hp₀_N) (h_le w₁ p₁ hp₁_N)
  have hdeg_le : 4 ≤ 1 + (eps5 p₀ j + eps5 p₁ j) + (S (j - 2)).card + (S (j + 2)).card := by
    have hc := (card_le_card hz_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    rw [G.card_neighborFinset_eq_degree, hreg z, card_singleton] at hc; omega
  rw [hS_card (j - 2), hS_card (j + 2)] at hdeg_le; omega

/-- Every triangle-free 13-vertex 4-regular simple graph contains an induced copy of `A_6`
(`a6Graph`). -/
theorem not_exists_fourRegular_card13_triangleFree_a6Free {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 4) (htri : G.CliqueFree 3) :
    Nonempty (a6Graph ↪g G) := by
  classical
  by_contra hnoA6; rw [not_nonempty_iff] at hnoA6
  obtain ⟨c, hc_inj, hc_adj⟩ := exists_induced_c5_of_card13_fourRegular_triangleFree hcard hreg htri
  let C : Finset V := univ.image c; let W : Finset V := univ \ C
  have hC_card : C.card = 5 := by rw [card_image_of_injective _ hc_inj, card_univ, Fintype.card_fin]
  have hW_card : W.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, hC_card]
  let idxSet : V → Finset (Fin 5) := fun w ↦ univ.filter fun j : Fin 5 ↦ G.Adj w (c j)
  have hnc_eq : ∀ w : V, (G.neighborFinset w ∩ C).card = (idxSet w).card := fun w ↦ by
    rw [← card_image_of_injective _ hc_inj]; congr 1; ext z
    simp only [mem_inter, G.mem_neighborFinset, C, mem_image, mem_univ, true_and, idxSet,
      mem_filter]
    exact ⟨fun ⟨hwz, ⟨j, hj⟩⟩ ↦ ⟨j, hj ▸ hwz, hj⟩, fun ⟨j, hwj, hj⟩ ↦ ⟨hj ▸ hwj, ⟨j, hj⟩⟩⟩
  have hind : ∀ w : V, ∀ i ∈ idxSet w, (i + 1) ∉ idxSet w := fun w i hi hi1 ↦
    not_adj_triangle htri (mem_filter.mp hi).2
      ((hc_adj i (i + 1)).mpr (fin5_c5_adj_pm i).2.1) (mem_filter.mp hi1).2
  have hnc_le : ∀ w : V, (G.neighborFinset w ∩ C).card ≤ 2 := fun w ↦
    (hnc_eq w).symm ▸ fin5_indep_card_le_two (hind w)
  let W₂ := W.filter fun w ↦ (G.neighborFinset w ∩ C).card = 2
  let W₁ := W.filter fun w ↦ (G.neighborFinset w ∩ C).card = 1
  let W₀ := W.filter fun w ↦ (G.neighborFinset w ∩ C).card = 0
  have h12 : Disjoint W₂ W₁ := disjoint_left.mpr fun w h1 h2 ↦ by
    simp only [W₂, W₁, mem_filter] at h1 h2; omega
  have h120 : Disjoint (W₂ ∪ W₁) W₀ := disjoint_left.mpr fun w h1 h2 ↦ by
    simp only [W₂, W₁, W₀, mem_union, mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
  have hW_eq : W = W₂ ∪ W₁ ∪ W₀ := by
    ext w; simp only [W₂, W₁, W₀, mem_union, mem_filter]
    exact ⟨fun hw ↦ by have := hnc_le w; simp only [hw, true_and]; omega,
      by rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw⟩
  have hW_cov : ∀ u : V, u ∈ C ∨ u ∈ W₂ ∨ u ∈ W₁ ∨ u ∈ W₀ := fun u ↦ by
    by_cases huC : u ∈ C
    · exact Or.inl huC
    · have huW : u ∈ W₂ ∪ W₁ ∪ W₀ := hW_eq ▸ mem_sdiff.mpr ⟨mem_univ u, huC⟩
      simp only [mem_union] at huW; tauto
  have hW_part : W₂.card + W₁.card + W₀.card = 8 := by
    rw [← card_union_of_disjoint h12, ← card_union_of_disjoint h120, ← hW_eq, hW_card]
  have hdeg_C_W : ∑ x ∈ C, (G.neighborFinset x ∩ W).card = 10 := by
    have hterm : ∀ x ∈ C, (G.neighborFinset x ∩ W).card = 2 := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      have hpart := card_inter_add_card_sdiff (G.neighborFinset (c i)) C
      rw [G.card_neighborFinset_eq_degree, hreg (c i), c5_inter_C hc_adj i,
        card_pair (hc_inj.ne (fin5_c5_adj_pm i).2.2.1.symm), sdiff_eq_inter_compl,
        show Cᶜ = W from by ext z; simp [W]] at hpart; omega
    rw [sum_congr rfl hterm, sum_const, hC_card, smul_eq_mul]
  have hsum_W : 2 * W₂.card + W₁.card = 10 := by
    have hdc := sum_inter_card_eq G C W
    rw [hdeg_C_W, hW_eq, sum_union h120, sum_union h12] at hdc
    have hsum_k (k : ℕ) (S : Finset V) (hS : ∀ w ∈ S, (G.neighborFinset w ∩ C).card = k) :
        ∑ w ∈ S, (G.neighborFinset w ∩ C).card = k * S.card := by
      rw [sum_congr rfl hS, sum_const, smul_eq_mul, mul_comm]
    rw [hsum_k 2 W₂ fun _ hw ↦ (mem_filter.mp hw).2, hsum_k 1 W₁ fun _ hw ↦ (mem_filter.mp hw).2,
      hsum_k 0 W₀ fun _ hw ↦ (mem_filter.mp hw).2] at hdc; omega
  have hw2_twin : ∀ w ∈ W₂, ∃ i : Fin 5, (∀ j : Fin 5, G.Adj w (c j) ↔ j = i - 1 ∨ j = i + 1) ∧
      G.neighborFinset w = G.neighborFinset (c i) := fun w hw ↦ by
    obtain ⟨i, hi_eq, -⟩ :=
      fin5_indep_two_unique (hind w) (by rw [← hnc_eq w]; exact (mem_filter.mp hw).2)
    have hadj_w : ∀ j : Fin 5, G.Adj w (c j) ↔ j = i - 1 ∨ j = i + 1 := fun j ↦ by
      simpa [idxSet] using show j ∈ idxSet w ↔ j ∈ ({i - 1, i + 1} : Finset (Fin 5)) by
        rw [← hi_eq]
    exact ⟨i, hadj_w, true_twin_of_w2 hreg htri hnoA6 hc_inj hc_adj (fun j (h : w = c j) ↦
      (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ mem_image_of_mem c (mem_univ j))) hadj_w⟩
  have hno_W₂_W₀ : ∀ w ∈ W₂, ∀ q ∈ W₀, ¬ G.Adj w q := fun w hw q hq hadj ↦ by
    obtain ⟨i, -, heqN⟩ := hw2_twin w hw
    exact notMem_empty (c i) ((card_eq_zero.mp (mem_filter.mp hq).2) ▸ mem_inter.mpr
      ⟨(G.mem_neighborFinset q (c i)).mpr ((G.mem_neighborFinset (c i) q).mp
        (heqN ▸ (G.mem_neighborFinset w q).mpr hadj)).symm, mem_image_of_mem c (mem_univ i)⟩)
  have hW₀_empty : W₀ = ∅ := w0_empty_of_c5 hreg htri (filter_subset _ _)
    disjoint_sdiff_self_right hW_part hsum_W hW_cov (fun w hw ↦ (mem_filter.mp hw).2)
    (fun z hz ↦ (mem_filter.mp hz).2) (fun q hq ↦ (mem_filter.mp hq).2) hno_W₂_W₀
  have hW₂_card : W₂.card = 2 := by have h0 : W₀.card = 0 := hW₀_empty ▸ card_empty; omega
  have hcov_univ : C ∪ W₂ ∪ W₁ = univ := by
    rw [union_assoc, show W₂ ∪ W₁ = W by rw [hW_eq, hW₀_empty, union_empty]]
    exact union_sdiff_of_subset (subset_univ C)
  exact elim_260 hreg htri hnoA6 hc_inj hc_adj
    (disjoint_sdiff_self_right.mono_right (filter_subset _ _))
    (disjoint_sdiff_self_right.mono_right (filter_subset _ _)) h12 hcov_univ hW₂_card
    (fun z hz ↦ (mem_filter.mp hz).2) hw2_twin

end Papers.arxiv_2509_26135
