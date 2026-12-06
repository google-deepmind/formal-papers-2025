module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.GirthCycle
import Mathlib.Tactic.Linarith

/-!
# High-girth snakes not contained in a cycle (Appendix C, Lemma 4.10)

This module proves Lemma 4.10 (`appendix: lemma: girth no cycle`) and the cycle-construction and
acyclic-game helper lemmas used in the proof of Theorem 4.9 from Graafsma, Manthey, and Skopalik,
*Playing Snake on a Graph* (`arXiv:2506.21281`):

- `exists_cycle_of_head_adj_tail`, `exists_cycle_of_snake_and_outer_path`,
  `isHamiltonian_of_snake_three_path`: constructing cycles and Hamiltonian cycles from snake walks.
- `not_snakeWinsFrom_singleton_acyclic`: length-1 losing positions in acyclic graphs.
- Lemma 4.10 (`appendix: lemma: girth no cycle`): `girth_no_cycle_unique_move`.
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph

/-! ### Auxiliary lemmas: building cycles from snake paths, non-backtracking chains, and trees -/

/-- Build a simple walk from a nonempty `IsChain G.Adj` list whose vertices are `Nodup`. -/
private def pathOfChain {V : Type*} {G : SimpleGraph V} :
    (l : List V) → (hne : l ≠ []) → l.IsChain G.Adj → G.Walk (l.head hne) (l.getLast hne)
  | [_], _, _ => Walk.nil
  | _ :: y :: t, _, hch =>
    Walk.cons (List.isChain_cons_cons.mp hch).1
      (pathOfChain (y :: t) (List.cons_ne_nil y t) (List.isChain_cons_cons.mp hch).2)

private theorem pathOfChain_support {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []) (hch : l.IsChain G.Adj),
      (pathOfChain l hne hch).support = l
  | [_], _, _ => rfl
  | x :: y :: t, _, hch => by
    change x :: (pathOfChain (y :: t) (List.cons_ne_nil y t)
      (List.isChain_cons_cons.mp hch).2).support = x :: y :: t
    rw [pathOfChain_support]

private theorem pathOfChain_isPath {V : Type*} {G : SimpleGraph V} (l : List V) (hne : l ≠ [])
    (hnd : l.Nodup) (hch : l.IsChain G.Adj) : (pathOfChain l hne hch).IsPath :=
  Walk.IsPath.mk' (by rw [pathOfChain_support]; exact hnd)

private theorem pathOfChain_length {V : Type*} {G : SimpleGraph V} (l : List V) (hne : l ≠ [])
    (hch : l.IsChain G.Adj) : (pathOfChain l hne hch).length + 1 = l.length := by
  have := (pathOfChain l hne hch).length_support
  rw [pathOfChain_support] at this
  exact this.symm

/-- A snake position `S` of length `≥ 3` with `G.Adj S.head S.tail` is contained in a cycle
of length `S.length`. -/
theorem exists_cycle_of_head_adj_tail {V : Type*} {G : SimpleGraph V} {S : SnakePos G}
    (h3 : 3 ≤ S.length) (hadj : G.Adj S.head S.tail) :
    ∃ (c : G.Walk S.head S.head), CycleContainsSnake c S ∧ c.length = S.length := by
  let p₁ : G.Walk S.head S.tail := Walk.cons hadj Walk.nil
  have hp₁ : p₁.IsPath := Walk.IsPath.mk' (by simp [p₁, G.ne_of_adj hadj])
  have hSlen : 2 ≤ S.toWalk.length := by have := S.toWalk_length; omega
  let c : G.Walk S.head S.head := p₁.append S.toWalk.reverse
  have hcyc : c.IsCycle :=
    isCycle_append_reverse_of_internally_disjoint hp₁ S.toWalk_isPath (by simp [p₁]) hSlen
      (fun w hw1 _ ↦ by
        simp only [p₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw1
        exact hw1)
  refine ⟨c, ⟨hcyc, ?_, ?_⟩, ?_⟩
  · intro w hw
    rw [← S.toWalk_support] at hw
    simp only [c, Walk.support_append, List.mem_append]
    by_cases hwt : w = S.tail
    · left; simp [p₁, hwt]
    · right
      have hwrev : w ∈ S.toWalk.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]; exact hw
      cases h : S.toWalk.reverse.support with
      | nil => exact absurd h (Walk.support_ne_nil _)
      | cons a t =>
        have ha : a = S.tail := by
          have := Walk.getVert_eq_support_getElem S.toWalk.reverse (Nat.zero_le _)
          simp [h] at this; exact this.symm
        rw [h, List.mem_cons] at hwrev
        exact hwrev.resolve_left (ha ▸ hwt)
  · intro e he
    simp only [c, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
    exact Or.inr he
  · simp only [c, Walk.length_append, Walk.length_reverse, p₁, Walk.length_cons, Walk.length_nil]
    have := S.toWalk_length; omega

/-- If `S` has length `≥ 2` and there is a simple path `p : G.Walk S.head S.tail` of length `≥ 2`
whose internal vertices are disjoint from `S.verts`, then `S` is contained in a cycle of length
`S.length - 1 + p.length`. -/
theorem exists_cycle_of_snake_and_outer_path {V : Type*} {G : SimpleGraph V}
    {S : SnakePos G} (h2 : 2 ≤ S.length) {p : G.Walk S.head S.tail} (hp : p.IsPath)
    (hp2 : 2 ≤ p.length)
    (hdisj : ∀ w, w ∈ S.verts → w ∈ p.support → w = S.head ∨ w = S.tail) :
    ∃ (c : G.Walk S.head S.head), CycleContainsSnake c S ∧ c.length = S.length - 1 + p.length := by
  have hS1 : 1 ≤ S.toWalk.length := by have := S.toWalk_length; omega
  let c : G.Walk S.head S.head := S.toWalk.append p.reverse
  have hcyc : c.IsCycle :=
    isCycle_append_reverse_of_internally_disjoint S.toWalk_isPath hp hS1 hp2
      (fun w hw1 hw2 ↦ hdisj w (by rwa [← S.toWalk_support]) hw2)
  refine ⟨c, ⟨hcyc, ?_, ?_⟩, ?_⟩
  · intro w hw
    simp only [c, Walk.support_append, List.mem_append]
    exact Or.inl (by rwa [S.toWalk_support])
  · intro e he
    simp only [c, Walk.edges_append, List.mem_append]
    exact Or.inl he
  · simp only [c, Walk.length_append, Walk.length_reverse]
    have := S.toWalk_length; omega

/-- If `S.length = |V| - 3` and `u, v, w` are the three distinct unoccupied vertices forming a
path `S.head — u — v — w — S.tail`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_snake_three_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    {S : SnakePos G} (hSlen : S.length = Fintype.card V - 3) (hcard : 5 ≤ Fintype.card V)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u ∉ S.verts) (hv : v ∉ S.verts) (hw : w ∉ S.verts)
    (h1 : G.Adj S.head u) (h2 : G.Adj u v) (h3 : G.Adj v w) (h4 : G.Adj w S.tail) :
    G.IsHamiltonian := by
  have hht : S.head ≠ S.tail := by
    intro hEq; have := S.head_eq_tail_iff.mp hEq; omega
  have hu_ht : u ≠ S.head ∧ u ≠ S.tail :=
    ⟨fun h ↦ hu (h ▸ S.head_mem), fun h ↦ hu (h ▸ S.tail_mem)⟩
  have hv_ht : v ≠ S.head ∧ v ≠ S.tail :=
    ⟨fun h ↦ hv (h ▸ S.head_mem), fun h ↦ hv (h ▸ S.tail_mem)⟩
  have hw_ht : w ≠ S.head ∧ w ≠ S.tail :=
    ⟨fun h ↦ hw (h ▸ S.head_mem), fun h ↦ hw (h ▸ S.tail_mem)⟩
  let p : G.Walk S.head S.tail := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))
  have hp : p.IsPath := Walk.IsPath.mk' (by
    simp [p, hht, Ne.symm hu_ht.1, Ne.symm hv_ht.1, Ne.symm hw_ht.1,
      hu_ht.2, hv_ht.2, hw_ht.2, huv, huw, hvw])
  obtain ⟨c, ⟨hcyc, _, _⟩, hclen⟩ :=
    exists_cycle_of_snake_and_outer_path (by omega) hp (by simp [p]) (fun x hxS hxp ↦ by
      simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hxp
      rcases hxp with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hxS hu
      · exact absurd hxS hv
      · exact absurd hxS hw
      · exact Or.inr rfl)
  intro _
  refine ⟨S.head, c, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hcyc, by simp [p] at hclen; omega⟩

/-- If `G.egirth > k` and a non-backtracking `G.Adj`-chain `l` lies inside a finite set `A` of
cardinality `≤ k`, then `l.Nodup` (and hence `l.length ≤ k`). -/
private theorem nodup_of_nonbacktracking_chain_subset {V : Type*} {G : SimpleGraph V}
    {A : Finset V} (hgirth : (A.card : ℕ∞) < G.egirth)
    (l : List V) (hch : l.IsChain G.Adj) (hsub : ∀ w ∈ l, w ∈ A)
    (hnb : ∀ (i : ℕ) (hi : i + 2 < l.length), l[i]'(by omega) ≠ l[i + 2]'hi) :
    l.Nodup := by
  classical
  by_contra hnotnd
  -- Pick a repeated pair `(i, j)` (`i < j < l.length`, `l[i] = l[j]`) of minimal span `d = j - i`.
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, ∃ hi : i + d < l.length, l[i]'(by omega) = l[i + d]'hi := by
    have hnot := (List.nodup_iff_injective_getElem (l := l)).not.mp hnotnd
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hEq, hne⟩ := hnot
    have hne' : i ≠ j := fun h ↦ hne (Fin.ext h)
    by_cases hlt : i < j
    · exact ⟨j - i, by omega, i, by omega, by simpa [Nat.add_sub_cancel' (le_of_lt hlt)] using hEq⟩
    · exact ⟨i - j, by omega, j, by omega,
        by simpa [Nat.add_sub_cancel' (by omega : j ≤ i)] using hEq.symm⟩
  let d := Nat.find hex
  obtain ⟨hd_pos, i, hi, hEq⟩ := Nat.find_spec hex
  have hmin : ∀ d' < d, ¬ (0 < d' ∧ ∃ i' : ℕ, ∃ hi' : i' + d' < l.length,
      l[i']'(by omega) = l[i' + d']'hi') := fun d' hd' ↦ Nat.find_min hex hd'
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have hi1 : i + 1 < l.length := h1 ▸ hi
    have hEq1 : l[i]'(by omega) = l[i + 1]'hi1 := by
      have : i + d = i + 1 := by omega
      convert hEq using 2
      exact this.symm
    have hadj := (List.isChain_iff_getElem.mp hch) i hi1
    exact G.ne_of_adj hadj hEq1
  have hd_ne2 : d ≠ 2 := by
    intro h2
    have hi2 : i + 2 < l.length := h2 ▸ hi
    have hEq2 : l[i]'(by omega) = l[i + 2]'hi2 := by
      have : i + d = i + 2 := by omega
      convert hEq using 2
      exact this.symm
    exact hnb i hi2 hEq2
  have hd3 : 3 ≤ d := by omega
  -- Extract the slice `seg = (l.drop i).take d` (length `d`), prove it is `Nodup` and forms a
  -- cycle!
  let seg : List V := (l.drop i).take d
  have hseg_len : seg.length = d := by
    simp only [seg, List.length_take, List.length_drop]; omega
  have hseg_get : ∀ (t : ℕ) (ht : t < seg.length), seg[t]'ht = l[i + t]'(by omega) := by
    intro t ht
    simp only [seg, List.getElem_take, List.getElem_drop]
  have hseg_nd : seg.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hEq_ab
    dsimp at hEq_ab
    rw [hseg_get a ha, hseg_get b hb] at hEq_ab
    ext; dsimp
    by_contra hne
    by_cases hlt : a < b
    · exact hmin (b - a) (by omega) ⟨by omega, i + a, by omega, by
        have : i + a + (b - a) = i + b := by omega
        simpa [this] using hEq_ab⟩
    · exact hmin (a - b) (by omega) ⟨by omega, i + b, by omega, by
        have : i + b + (a - b) = i + a := by omega
        simpa [this] using hEq_ab.symm⟩
  have hseg_ch : seg.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [hseg_get t (by omega), hseg_get (t + 1) ht]
    have := (List.isChain_iff_getElem.mp hch) (i + t) (by omega)
    simpa [Nat.add_assoc] using this
  have hseg_ne : seg ≠ [] := by intro h; rw [h] at hseg_len; simp at hseg_len; omega
  have hhead_seg : seg.head hseg_ne = l[i]'(by omega) := by
    rw [List.head_eq_getElem_zero, hseg_get 0 (by omega)]; congr 1
  have hlast_seg : seg.getLast hseg_ne = l[i + d - 1]'(by omega) := by
    rw [List.getLast_eq_getElem, hseg_get (seg.length - 1) (by omega)]
    congr 1; omega
  have hadj_close : G.Adj (seg.getLast hseg_ne) (seg.head hseg_ne) := by
    rw [hlast_seg, hhead_seg, hEq]
    have := (List.isChain_iff_getElem.mp hch) (i + d - 1) (by omega)
    have hidx : i + d - 1 + 1 = i + d := by omega
    simpa [hidx] using this
  let pSeg := pathOfChain seg hseg_ne hseg_ch
  have hpSeg_len : pSeg.length + 1 = seg.length := pathOfChain_length seg hseg_ne hseg_ch
  let p1 : G.Walk (seg.head hseg_ne) (seg.getLast hseg_ne) := Walk.cons hadj_close.symm Walk.nil
  have hp1 : p1.IsPath := Walk.IsPath.mk' (by simp [p1, G.ne_of_adj hadj_close.symm])
  have hcyc : (p1.append pSeg.reverse).IsCycle :=
    isCycle_append_reverse_of_internally_disjoint hp1
      (pathOfChain_isPath seg hseg_ne hseg_nd hseg_ch)
      (by simp [p1]) (by omega)
      (fun w hw1 _ ↦ by
        simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw1
        exact hw1)
  have hlen_cyc : (p1.append pSeg.reverse).length = d := by
    rw [Walk.length_append, Walk.length_reverse]
    simp only [p1, Walk.length_cons, Walk.length_nil] at *; omega
  have hsubA : seg.toFinset ⊆ A := by
    intro w hw
    rw [List.mem_toFinset] at hw
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw
    rw [hseg_get t ht]
    exact hsub _ (List.getElem_mem _)
  have hd_le_A : d ≤ A.card := by
    have := Finset.card_le_card hsubA
    rwa [List.toFinset_card_of_nodup hseg_nd, hseg_len] at this
  have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
  rw [hlen_cyc] at hlt
  have : A.card < d := by exact_mod_cast hlt
  omega

/-- In an acyclic graph, `Behind G x y w` means `w` is reachable from `y` without touching `x`. -/
private def Behind {V : Type*} (G : SimpleGraph V) (x y w : V) : Prop :=
  ∃ p : G.Walk y w, p.IsPath ∧ x ∉ p.support

/-- In an acyclic graph, a snake of length `≥ 2` can never visit any unoccupied vertex `w` lying
in `Behind G S.head S.verts[1]`. -/
private theorem not_snakeWinsFrom_of_acyclic_behind {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {w : V} :
    ∀ {S : SnakePos G} {a : V},
      SnakeWinsFrom G S a →
      ∀ (h2 : 2 ≤ S.length),
        w ∉ S.verts →
        Behind G S.head (S.verts[1]'(by rw [← SnakePos.verts_length] at h2; omega)) w →
        False := by
  classical
  intro S a hwin
  induction hwin with
  | @win S' _ hlen =>
    intro _ hw _; exact hw (S'.mem_verts_of_length_eq_card hlen w)
  | @eat S' a' ha' hadj _ ih =>
    intro h2 hw hbeh
    have ha_ne_w : a' ≠ w := by
      rintro rfl
      rcases hbeh with ⟨p, hp, hxNot⟩
      have ha_ne_y : a' ≠ S'.verts[1]'(by rw [← SnakePos.verts_length] at h2; omega) := fun h ↦
        ha' (h ▸ List.getElem_mem _)
      have hy_adj : G.Adj S'.head (S'.verts[1]'(by rw [← SnakePos.verts_length] at h2; omega)) := by
        have := (List.isChain_iff_getElem.mp S'.isChain) 0
          (by rw [← SnakePos.verts_length] at h2; omega)
        rwa [← List.head_eq_getElem_zero S'.nonempty] at this
      have hp1 : 1 ≤ p.length := by
        cases p with
        | nil => exact absurd rfl ha_ne_y.symm
        | cons _ _ => simp
      let q : G.Walk S'.head a' := Walk.cons hy_adj p
      have hq : q.IsPath := hp.cons hxNot
      let e1 : G.Walk S'.head a' := Walk.cons hadj Walk.nil
      have he1 : e1.IsPath := Walk.IsPath.mk' (by simp [e1, G.ne_of_adj hadj])
      have hcyc := isCycle_append_reverse_of_internally_disjoint he1 hq (by simp [e1])
        (by simp [q]; omega) (fun z hz1 _ ↦ by
          simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz1; exact hz1)
      exact hacyc _ hcyc
    have hw' : w ∉ (S'.eatStep a' hadj ha').verts := by
      simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]; exact ⟨ha_ne_w.symm, hw⟩
    refine ih w hw' (by simp; omega) hw' ?_
    rcases hbeh with ⟨p, hp, hxNot⟩
    have hy_adj : G.Adj S'.head (S'.verts[1]'(by rw [← SnakePos.verts_length] at h2; omega)) := by
      have := (List.isChain_iff_getElem.mp S'.isChain) 0
        (by rw [← SnakePos.verts_length] at h2; omega)
      rwa [← List.head_eq_getElem_zero S'.nonempty] at this
    have ha_not_p : a' ∉ p.support := by
      intro hm
      let q := p.takeUntil a' hm
      have hq : q.IsPath := hp.takeUntil hm
      have hxNot_q : S'.head ∉ q.support := fun h ↦
        hxNot (Walk.support_takeUntil_subset_support p hm h)
      have ha_ne_y : a' ≠ S'.verts[1]'(by rw [← SnakePos.verts_length] at h2; omega) := fun h ↦
        ha' (h ▸ List.getElem_mem _)
      have hq1 : 1 ≤ q.length := by
        have hq0 : q.length ≠ 0 := fun h0 ↦ ha_ne_y (Walk.eq_of_length_eq_zero h0).symm
        omega
      let q2 : G.Walk S'.head a' := Walk.cons hy_adj q
      have hq2 : q2.IsPath := hq.cons hxNot_q
      let e1 : G.Walk S'.head a' := Walk.cons hadj Walk.nil
      have he1 : e1.IsPath := Walk.IsPath.mk' (by simp [e1, G.ne_of_adj hadj])
      exact hacyc _ (isCycle_append_reverse_of_internally_disjoint he1 hq2 (by simp [e1])
        (by simp [q2]; omega) (fun z hz1 _ ↦ by
          simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz1; exact hz1))
    have hv1 : (S'.eatStep a' hadj ha').verts[1]'(by
        simp; rw [← SnakePos.verts_length] at h2; omega) = S'.head := by
      simp [SnakePos.eatStep_verts, SnakePos.head_eq_getElem_zero]
    rw [hv1]
    refine ⟨Walk.cons hy_adj p, hp.cons hxNot, ?_⟩
    simp only [SnakePos.eatStep_head, Walk.support_cons, List.mem_cons, not_or]
    exact ⟨(G.ne_of_adj hadj).symm, ha_not_p⟩
  | @move S' a' v _ hleg _ ih =>
    intro h2 hw hbeh
    have hv_ne_y : v ≠ S'.verts[1]'(by rw [← SnakePos.verts_length] at h2; omega) := by
      rcases hleg.2 with hnot | ⟨h3, rfl⟩
      · exact fun h ↦ hnot (h ▸ List.getElem_mem _)
      · have hnd := S'.nodup
        intro hEq
        have htail : S'.tail =
            S'.verts[S'.verts.length - 1]'(by rw [← SnakePos.verts_length] at h2; omega) :=
          List.getLast_eq_getElem S'.nonempty
        rw [htail] at hEq
        have := (List.Nodup.getElem_inj_iff hnd).mp hEq
        rw [← SnakePos.verts_length] at h3; omega
    have hy_adj : G.Adj S'.head (S'.verts[1]'(by rw [← SnakePos.verts_length] at h2; omega)) := by
      have := (List.isChain_iff_getElem.mp S'.isChain) 0
        (by rw [← SnakePos.verts_length] at h2; omega)
      rwa [← List.head_eq_getElem_zero S'.nonempty] at this
    rcases hbeh with ⟨p, hp, hxNot⟩
    have hv_not_p : v ∉ p.support := by
      intro hm
      let q := p.takeUntil v hm
      have hq : q.IsPath := hp.takeUntil hm
      have hxNot_q : S'.head ∉ q.support := fun h ↦
        hxNot (Walk.support_takeUntil_subset_support p hm h)
      have hq1 : 1 ≤ q.length := by
        have hq0 : q.length ≠ 0 := fun h0 ↦ hv_ne_y (Walk.eq_of_length_eq_zero h0).symm
        omega
      let q2 : G.Walk S'.head v := Walk.cons hy_adj q
      have hq2 : q2.IsPath := hq.cons hxNot_q
      let e1 : G.Walk S'.head v := Walk.cons hleg.1 Walk.nil
      have he1 : e1.IsPath := Walk.IsPath.mk' (by simp [e1, G.ne_of_adj hleg.1])
      exact hacyc _ (isCycle_append_reverse_of_internally_disjoint he1 hq2 (by simp [e1])
        (by simp [q2]; omega) (fun z hz1 _ ↦ by
          simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz1; exact hz1))
    have hv_ne_w : v ≠ w := fun h ↦ hv_not_p (h ▸ p.end_mem_support)
    have hw' : w ∉ (S'.moveStep v hleg).verts := by
      simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
      exact ⟨hv_ne_w.symm, fun h ↦ hw (List.dropLast_sublist _ |>.subset h)⟩
    refine ih (by simpa using h2) hw' ?_
    have hv1 : (S'.moveStep v hleg).verts[1]'(by
        have := S'.moveStep_length v hleg; rw [← SnakePos.verts_length] at *; omega) = S'.head := by
      simp only [SnakePos.moveStep_verts, List.getElem_cons_succ, List.getElem_dropLast]
      exact (List.head_eq_getElem_zero S'.nonempty).symm
    rw [hv1]
    refine ⟨Walk.cons hy_adj p, hp.cons hxNot, ?_⟩
    simp only [SnakePos.moveStep_head, Walk.support_cons, List.mem_cons, not_or]
    exact ⟨(G.ne_of_adj hleg.1).symm, hv_not_p⟩

/-- In an acyclic graph, a length-1 snake `[u]` with an adjacent vertex `s₁` and apple
`a ∉ {s₁, u}` cannot win! -/
theorem not_snakeWinsFrom_singleton_acyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {s₁ u a : V} (hadj : G.Adj s₁ u) (has₁ : a ≠ s₁) (hau : a ≠ u) :
    ¬ SnakeWinsFrom G (SnakePos.singleton G u) a := by
  classical
  -- Track a simple path `q : G.Walk u T.head` avoiding `a` during length-1 moves!
  have hmain : ∀ {T : SnakePos G} {b : V},
      SnakeWinsFrom G T b →
      T.length = 1 →
      a = b →
      (∃ q : G.Walk u T.head, q.IsPath ∧ a ∉ q.support) →
      False := by
    intro T b hwin
    induction hwin with
    | @win T' b' hlen =>
      intro hT1 hb _
      rcases hb with rfl
      exact hau (by
        have h1 : a ∈ T'.verts := T'.mem_verts_of_length_eq_card hlen a
        have h2 : s₁ ∈ T'.verts := T'.mem_verts_of_length_eq_card hlen s₁
        cases h : T'.verts with
        | nil => exact absurd h T'.nonempty
        | cons x t =>
          cases t with
          | nil =>
            simp only [h, List.mem_singleton] at h1 h2
            exact absurd (h1.trans h2.symm) has₁
          | cons _ _ => rw [← SnakePos.verts_length] at hT1; simp [h] at hT1)
    | @eat T' b' hb' hadj' hnext _ =>
      intro hT1 hb ⟨q, hq, haNot⟩
      rcases hb with rfl
      let T₁ := T'.eatStep a hadj' hb'
      have h2 : 2 ≤ T₁.length := by simp [T₁, hT1]
      have hv1 : T₁.verts[1]'(by rw [← SnakePos.verts_length] at h2; omega) = T'.head := by
        simp [T₁, SnakePos.eatStep_verts, SnakePos.head_eq_getElem_zero]
      by_cases hTu : T'.head = u
      · -- `T₁ = [a, u]`: place next apple on `s₁` (`s₁ ∈ Behind G a u`)!
        have hs₁_not : s₁ ∉ T₁.verts := by
          simp only [T₁, SnakePos.eatStep_verts, List.mem_cons, not_or]
          refine ⟨has₁.symm, ?_⟩
          intro hm
          cases h : T'.verts with
          | nil => exact absurd h T'.nonempty
          | cons x t =>
            cases t with
            | nil =>
              have hx : x = u := (SnakePos.head_eq_of_verts_cons h).symm.trans hTu
              rw [h, hx, List.mem_singleton] at hm
              exact G.ne_of_adj hadj hm
            | cons _ _ => rw [← SnakePos.verts_length] at hT1; simp [h] at hT1
        refine not_snakeWinsFrom_of_acyclic_behind hacyc (hnext s₁ hs₁_not) h2 hs₁_not ?_
        rw [hv1, hTu]
        refine ⟨Walk.cons hadj.symm Walk.nil, Walk.IsPath.mk' (by simp [G.ne_of_adj hadj.symm]), ?_⟩
        simp [has₁, hau]
      · -- `T₁ = [a, T'.head]` with `T'.head ≠ u`: place next apple on `u` (`Behind G a T'.head`)!
        have hu_not : u ∉ T₁.verts := by
          simp only [T₁, SnakePos.eatStep_verts, List.mem_cons, not_or]
          refine ⟨hau.symm, ?_⟩
          intro hm
          cases h : T'.verts with
          | nil => exact absurd h T'.nonempty
          | cons x t =>
            cases t with
            | nil =>
              have hx : x = T'.head := (SnakePos.head_eq_of_verts_cons h).symm
              rw [h, hx, List.mem_singleton] at hm
              exact hTu hm.symm
            | cons _ _ => rw [← SnakePos.verts_length] at hT1; simp [h] at hT1
        refine not_snakeWinsFrom_of_acyclic_behind hacyc (hnext u hu_not) h2 hu_not ?_
        rw [hv1]
        refine ⟨q.reverse, hq.reverse, ?_⟩
        simpa [T₁, Walk.support_reverse] using haNot
    | @move T' b' v hvb hleg _ ih =>
      intro hT1 hb ⟨q, hq, haNot⟩
      rcases hb with rfl
      refine ih (by simpa using hT1) rfl ?_
      let q' : G.Walk u (T'.moveStep v hleg).head := (q.concat hleg.1).bypass
      refine ⟨q', (q.concat hleg.1).bypass_isPath, fun hm ↦ ?_⟩
      have hm' := (q.concat hleg.1).support_bypass_subset_support hm
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hm'
      rcases hm' with hm' | hEq
      · exact haNot hm'
      · exact hvb hEq.symm
  intro hwin
  exact hmain hwin rfl rfl ⟨Walk.nil, Walk.IsPath.nil, by simp [hau]⟩

/-! ### Lemma 4.10 (`appendix: lemma: girth no cycle`) -/

/-- Auxiliary for Lemma 4.10 (`ℓ ≥ 2`): if `SnakeWinsFrom G (S.moveStep u hleg_u) a_u` and
`v ∉ S.verts` is another neighbor of `S.head` (`u ≠ v`), then there exists a simple path from
`S.head` to some `S.verts[i]` (`1 ≤ i ≤ S.length - 2`) whose internal vertices `[p₁, ..., pₘ]`
lie in `Sᶜ` (`p₁ = u`, `m ≥ 1`) with `S.length - 1 - m ≤ i`. -/
private theorem exists_return_path_of_snakeWinsFrom {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : SnakePos G} {k : ℕ} (hk : 2 ≤ k) (hgirth : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    (hSlen : S.length = Fintype.card V - k) (hS2 : 2 ≤ S.length)
    (hnoCyc : ∀ (v₀ : V) (c : G.Walk v₀ v₀), ¬ CycleContainsSnake c S)
    {u v : V} (huv : u ≠ v) (huS : u ∉ S.verts) (hvS : v ∉ S.verts)
    (hleg_u : S.LegalMove u) (hv_adj : G.Adj S.head v)
    {a_u : V} (hwin : SnakeWinsFrom G (S.moveStep u hleg_u) a_u) :
    ∃ (ps : List V) (hps_ne : ps ≠ []) (i : ℕ) (hi : i < S.verts.length),
      ps.Nodup ∧ ps.IsChain G.Adj ∧
      (∀ w ∈ ps, w ∉ S.verts) ∧
      G.Adj S.head (ps.head hps_ne) ∧
      G.Adj (ps.getLast hps_ne) (S.verts[i]'hi) ∧
      ps.head hps_ne = u ∧
      1 ≤ i ∧ i + 1 < S.verts.length ∧ S.length - 1 - ps.length ≤ i := by
  classical
  let Sc : Finset V := Finset.univ \ S.verts.toFinset
  have hSc_card : Sc.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup S.nodup]
    change Fintype.card V - S.length = k
    have := S.length_le_card; omega
  have hgirth_Sc : (Sc.card : ℕ∞) < G.egirth := by
    rw [hSc_card]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : k < 2 * k)) (le_of_lt hgirth)
  -- Helper: a non-backtracking `OutsideTrace` in `Sᶜ` has `vs.Nodup`, `vs.length ≤ k`, and never
  -- hits `v`.
  have htrace_props : ∀ (vs : List V) (r : ℕ) (U : SnakePos G),
      OutsideTrace G {w | w ∈ S.verts} S vs r U →
      ∀ (hne : vs ≠ []),
      vs.getLast hne = u →
      (vs.IsChain G.Adj ∧ (∀ (t : ℕ) (ht : t + 2 < vs.length), vs[t]'(by omega) ≠ vs[t + 2]'ht)) →
      vs.Nodup ∧ vs.length ≤ k ∧ v ∉ vs := by
    intro vs r U htr hne hlast ⟨hch, hnb⟩
    have hsub : ∀ w ∈ vs, w ∈ Sc := fun w hw ↦ by
      simp only [Sc, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
      exact htr.mem_notMem_C w hw
    have hnd := nodup_of_nonbacktracking_chain_subset hgirth_Sc vs hch hsub hnb
    have hle : vs.length ≤ k := by
      have hcard := Finset.card_le_card (show vs.toFinset ⊆ Sc from fun w hw ↦
        hsub w (List.mem_toFinset.mp hw))
      rwa [List.toFinset_card_of_nodup hnd, hSc_card] at hcard
    refine ⟨hnd, hle, fun hv_mem ↦ ?_⟩
    -- If `v ∈ vs`, take prefix of `vs.reverse` from `u` to `v` + edges `S.head — u` and `S.head —
    -- v`!
    have hrev_ch : vs.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hch.imp fun _ _ h ↦ h.symm)
    have hrev_nd : vs.reverse.Nodup := List.nodup_reverse.mpr hnd
    have hrev_ne : vs.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
    have hrev_head : vs.reverse.head hrev_ne = u := by rw [List.head_reverse]; exact hlast
    let pRev := pathOfChain vs.reverse hrev_ne hrev_ch
    have hpRev_path : pRev.IsPath := pathOfChain_isPath vs.reverse hrev_ne hrev_nd hrev_ch
    have hv_sup : v ∈ pRev.support := by
      rw [pathOfChain_support, List.mem_reverse]; exact hv_mem
    let pUV : G.Walk u v := (pRev.takeUntil v hv_sup).copy hrev_head rfl
    have hpUV_path : pUV.IsPath := by simpa [pUV] using hpRev_path.takeUntil hv_sup
    have hpUV_len1 : 1 ≤ pUV.length := by
      cases hp : pUV with
      | nil => exact absurd rfl huv
      | cons _ _ => simp
    have hhead_not : S.head ∉ pUV.support := by
      intro hm
      have hm' : S.head ∈ pRev.support := by
        have hm1 : S.head ∈ (pRev.takeUntil v hv_sup).support := by simpa [pUV] using hm
        exact Walk.support_takeUntil_subset_support pRev hv_sup hm1
      rw [pathOfChain_support, List.mem_reverse] at hm'
      exact htr.mem_notMem_C S.head hm' S.head_mem
    let pLong : G.Walk S.head v := Walk.cons hleg_u.1 pUV
    have hpLong : pLong.IsPath := hpUV_path.cons hhead_not
    let e1 : G.Walk S.head v := Walk.cons hv_adj Walk.nil
    have he1 : e1.IsPath := Walk.IsPath.mk' (by simp [e1, G.ne_of_adj hv_adj])
    have hcyc := isCycle_append_reverse_of_internally_disjoint he1 hpLong (by simp [e1])
      (by simp [pLong]; omega) (fun z hz1 _ ↦ by
        simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz1; exact hz1)
    have hlen_le : (e1.append pLong.reverse).length ≤ k + 1 := by
      rw [Walk.length_append, Walk.length_reverse]
      have h1 : pUV.length ≤ pRev.length := by
        simpa [pUV] using Walk.length_takeUntil_le_length pRev hv_sup
      have h2 : pRev.length + 1 = vs.length := by
        simpa [pRev, List.length_reverse] using pathOfChain_length vs.reverse hrev_ne hrev_ch
      simp only [e1, pLong, Walk.length_cons, Walk.length_nil] at *; omega
    have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
    have hnat : 2 * k < (e1.append pLong.reverse).length := by exact_mod_cast hlt
    omega
  -- Helper: any legal return `ret ∈ S.verts` from a valid `OutsideTrace` yields our desired path!
  have hbuild_ret : ∀ (vs : List V) (r : ℕ) (U : SnakePos G),
      OutsideTrace G {w | w ∈ S.verts} S vs r U →
      (hne : vs ≠ []) →
      vs.getLast hne = u →
      vs.IsChain G.Adj →
      vs.Nodup →
      vs.length ≤ k →
      (∀ ret ∈ S.verts, U.LegalMove ret →
        ∃ (ps : List V) (hps_ne : ps ≠ []) (i : ℕ) (hi : i < S.verts.length),
          ps.Nodup ∧ ps.IsChain G.Adj ∧
          (∀ w ∈ ps, w ∉ S.verts) ∧
          G.Adj S.head (ps.head hps_ne) ∧
          G.Adj (ps.getLast hps_ne) (S.verts[i]'hi) ∧
          ps.head hps_ne = u ∧
          1 ≤ i ∧ i + 1 < S.verts.length ∧ S.length - 1 - ps.length ≤ i) := by
    intro vs r U htr hne hlast hch hnd hlen_k ret hretS hleg
    obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hretS
    have hhead_vs : vs.head hne = U.head := by
      cases htr with
      | nil => exact absurd rfl hne
      | eat _ _ _ _ => rfl
      | move _ _ _ => rfl
    let ps := vs.reverse
    have hps_ne : ps ≠ [] := List.reverse_ne_nil_iff.mpr hne
    have hps_nd : ps.Nodup := List.nodup_reverse.mpr hnd
    have hps_ch : ps.IsChain G.Adj := List.isChain_reverse.mpr (hch.imp fun _ _ h ↦ h.symm)
    have hps_out : ∀ w ∈ ps, w ∉ S.verts := fun w hw ↦
      htr.mem_notMem_C w (List.mem_reverse.mp hw)
    have hps_head : ps.head hps_ne = u := by rw [List.head_reverse]; exact hlast
    have hps_last : ps.getLast hps_ne = U.head := by rw [List.getLast_reverse]; exact hhead_vs
    have hps_len : ps.length = vs.length := List.length_reverse
    -- `i ≥ 1` (cannot return to `S.head` without a short cycle or immediate backtracking!).
    have hi1 : 1 ≤ i := by
      by_contra hi0
      have hi_eq0 : i = 0 := by omega
      subst hi_eq0
      have hret_head : ret = S.head := by
        rw [← hiEq, SnakePos.head_eq_getElem_zero]
      by_cases hm1 : vs.length = 1
      · -- `vs = [u]`, `U.verts[1] = S.head`: cannot legally move to `U.verts[1]` (`U.length ≥ 2`)!
        have hr_le := htr.eats_le_length
        have hUlen : 2 ≤ U.length := by rw [htr.length_eq]; omega
        have hverts := htr.verts_eq_append_take (by omega)
        have htake_ge1 : 1 ≤ (S.verts.take (S.length - (vs.length - r))).length := by
          rw [List.length_take]; change 1 ≤ min _ S.length; omega
        have hret_mem : ret ∈ S.verts.take (S.length - (vs.length - r)) := by
          rw [hret_head, SnakePos.head_eq_getElem_zero]
          have hm0 := List.getElem_mem (show 0 < (S.verts.take (S.length - (vs.length - r))).length
            by omega)
          rwa [List.getElem_take] at hm0
        -- If `U.length = 2`, `ret = S.head ∈ U.verts` is illegal (`LegalMove` needs `3 ≤
        -- U.length`).
        -- If `U.length ≥ 3`, `S.head` is at index `1 < U.length - 1`, so `S.head ∈
        -- U.verts.dropLast`!
        rcases hleg.2 with hnot | ⟨h3, htail⟩
        · exact hnot (by rw [hverts, List.mem_append]; exact Or.inr hret_mem)
        · have htake2 : 2 ≤ (S.verts.take (S.length - (vs.length - r))).length := by
            rw [List.length_take]; change 2 ≤ min _ S.length
            have := htr.length_eq; omega
          have htake_ne : S.verts.take (S.length - (vs.length - r)) ≠ [] := by
            intro h; rw [h] at htake2; simp at htake2
          apply hleg.notMem_dropLast
          rw [hverts, List.dropLast_append_of_ne_nil htake_ne, List.mem_append]
          right
          have h0_dl : 0 < (S.verts.take (S.length - (vs.length - r))).dropLast.length := by
            rw [List.length_dropLast]; omega
          have hm0 := List.getElem_mem h0_dl
          rw [List.getElem_dropLast, List.getElem_take] at hm0
          rwa [hret_head, SnakePos.head_eq_getElem_zero]
      · -- `vs.length ≥ 2`: `(S.head, ps..., S.head)` is a cycle of length `vs.length + 1 ≤ 2k`!
        let pPs := pathOfChain ps hps_ne hps_ch
        have hpPs_path : pPs.IsPath := pathOfChain_isPath ps hps_ne hps_nd hps_ch
        have hpPs_len : pPs.length + 1 = ps.length := pathOfChain_length ps hps_ne hps_ch
        have hhead_not : S.head ∉ pPs.support := by
          rw [pathOfChain_support]; exact fun h ↦ hps_out S.head h S.head_mem
        let pLong : G.Walk S.head U.head :=
          Walk.cons (hps_head ▸ hleg_u.1) (pPs.copy rfl hps_last)
        have hpPs_copy : (pPs.copy rfl hps_last).IsPath := by simpa using hpPs_path
        have hpLong : pLong.IsPath := hpPs_copy.cons (by simpa using hhead_not)
        let e1 : G.Walk S.head U.head := Walk.cons (hret_head ▸ hleg.1).symm Walk.nil
        have he1 : e1.IsPath :=
          Walk.IsPath.mk' (by simp [e1, G.ne_of_adj (hret_head ▸ hleg.1).symm])
        have hcyc := isCycle_append_reverse_of_internally_disjoint he1 hpLong (by simp [e1])
          (by simp [pLong]; omega) (fun z hz1 _ ↦ by
            simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hz1; exact hz1)
        have hlen_cyc : (e1.append pLong.reverse).length = vs.length + 1 := by
          rw [Walk.length_append, Walk.length_reverse]
          simp only [e1, pLong, Walk.length_cons, Walk.length_nil, Walk.length_copy]; omega
        have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
        rw [hlen_cyc] at hlt
        have : 2 * k < vs.length + 1 := by exact_mod_cast hlt
        omega
    -- `i + 1 < S.verts.length` (cannot return to `S.tail`, else cycle containing `S`!).
    have hi_lt : i + 1 < S.verts.length := by
      by_contra hge
      have hi_eq : i = S.verts.length - 1 := by omega
      have hret_tail : ret = S.tail := by
        rw [← hiEq, SnakePos.tail_eq_getElem]; congr 1
      let pPs := pathOfChain ps hps_ne hps_ch
      have hpPs_path := pathOfChain_isPath ps hps_ne hps_nd hps_ch
      have hhead_not : S.head ∉ pPs.support := by
        rw [pathOfChain_support]; exact fun h ↦ hps_out S.head h S.head_mem
      have htail_not : S.tail ∉ pPs.support := by
        rw [pathOfChain_support]; exact fun h ↦ hps_out S.tail h S.tail_mem
      let pMid : G.Walk u S.tail := (pPs.copy hps_head hps_last).concat (hret_tail ▸ hleg.1)
      have hpMid_path : pMid.IsPath := by
        have hp' : (pPs.copy hps_head hps_last).IsPath := by simpa using hpPs_path
        exact hp'.concat (by simpa using htail_not) (hret_tail ▸ hleg.1)
      have hhead_not_mid : S.head ∉ pMid.support := by
        simp only [pMid, Walk.support_concat, List.mem_append, List.mem_singleton,
          Walk.support_copy,
          not_or]
        exact ⟨hhead_not, fun h ↦ by have := S.head_eq_tail_iff.mp h; omega⟩
      let pOut : G.Walk S.head S.tail := Walk.cons hleg_u.1 pMid
      have hpOut_path : pOut.IsPath := hpMid_path.cons hhead_not_mid
      have hdisj : ∀ w, w ∈ S.verts → w ∈ pOut.support → w = S.head ∨ w = S.tail := by
        intro w hwS hwP
        simp only [pOut, pMid, Walk.support_cons, Walk.support_concat, Walk.support_copy,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hwP
        rcases hwP with rfl | hwP | hw_eq
        · exact Or.inl rfl
        · rw [pathOfChain_support] at hwP; exact absurd hwS (hps_out w hwP)
        · exact Or.inr hw_eq
      obtain ⟨c, hCS, _⟩ := exists_cycle_of_snake_and_outer_path hS2 hpOut_path
        (by simp [pOut, pMid]) hdisj
      exact hnoCyc S.head c hCS
    -- Lower bound `S.length - 1 - ps.length ≤ i` via `verts_eq_append_take`.
    have hi_ge : S.length - 1 - ps.length ≤ i := by
      by_cases hlt : vs.length - r < S.length
      · have hverts := htr.verts_eq_append_take hlt
        by_contra hsmall
        push Not at hsmall
        have htake_len : (S.verts.take (S.length - (vs.length - r))).length =
            S.length - (vs.length - r) := by
          rw [List.length_take]; change min _ S.length = _; omega
        have htake_ne : S.verts.take (S.length - (vs.length - r)) ≠ [] := by
          intro h; rw [h] at htake_len; simp at htake_len; omega
        apply hleg.notMem_dropLast
        rw [hverts, List.dropLast_append_of_ne_nil htake_ne, List.mem_append]
        right
        have hi_dl : i < (S.verts.take (S.length - (vs.length - r))).dropLast.length := by
          rw [List.length_dropLast, htake_len]; omega
        have hm := List.getElem_mem hi_dl
        rw [List.getElem_dropLast, List.getElem_take] at hm
        rwa [← hiEq]
      · omega
    exact ⟨ps, hps_ne, i, hi, hps_nd, hps_ch, hps_out, hps_head ▸ hleg_u.1,
      hps_last.symm ▸ (hiEq ▸ hleg.1), hps_head, hi1, hi_lt, hi_ge⟩
  -- Main induction on `SnakeWinsFrom`: follow `OutsideTrace` in `Sᶜ` until first return to
  -- `S.verts`!
  have hind : ∀ {U : SnakePos G} {b : V},
      SnakeWinsFrom G U b →
      ∀ (vs : List V) (r : ℕ) (htr : OutsideTrace G {w | w ∈ S.verts} S vs r U)
        (hne : vs ≠ []),
        vs.getLast hne = u →
        vs.IsChain G.Adj →
        (∀ (t : ℕ) (ht : t + 2 < vs.length), vs[t]'(by omega) ≠ vs[t + 2]'ht) →
        ∃ (ps : List V) (hps_ne : ps ≠ []) (i : ℕ) (hi : i < S.verts.length),
          ps.Nodup ∧ ps.IsChain G.Adj ∧
          (∀ w ∈ ps, w ∉ S.verts) ∧
          G.Adj S.head (ps.head hps_ne) ∧
          G.Adj (ps.getLast hps_ne) (S.verts[i]'hi) ∧
          ps.head hps_ne = u ∧
          1 ≤ i ∧ i + 1 < S.verts.length ∧ S.length - 1 - ps.length ≤ i := by
    intro U b hwin'
    induction hwin' with
    | @win U' _ hlen =>
      intro vs r htr hne hlast hch hnb
      obtain ⟨hnd, hle, hvNot⟩ := htrace_props vs r U' htr hne hlast ⟨hch, hnb⟩
      exfalso
      have hv_mem : v ∈ U'.verts := U'.mem_verts_of_length_eq_card hlen v
      -- Since `U'.verts ⊆ vs ∪ S.verts`, `v ∉ U'.verts`, contradiction!
      have hsub_all : ∀ (vs' : List V) (r' : ℕ) (W : SnakePos G),
          OutsideTrace G {w | w ∈ S.verts} S vs' r' W →
          ∀ x ∈ W.verts, x ∈ vs' ∨ x ∈ S.verts := by
        intro vs' r' W htr'
        induction htr' with
        | nil => intro x hx; exact Or.inr hx
        | eat _ _ _ _ ih' =>
          intro x hx
          simp only [SnakePos.eatStep_verts, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl List.mem_cons_self
          · rcases ih' x hx with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h2
        | move _ _ _ ih' =>
          intro x hx
          simp only [SnakePos.moveStep_verts, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl List.mem_cons_self
          · rcases ih' x (List.dropLast_sublist _ |>.subset hx) with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h2
      rcases hsub_all vs r U' htr v hv_mem with h1 | h2
      · exact hvNot h1
      · exact hvS h2
    | @eat U' b' hb' hadj' _ ih =>
      intro vs r htr hne hlast hch hnb
      obtain ⟨hnd, hle, hvNot⟩ := htrace_props vs r U' htr hne hlast ⟨hch, hnb⟩
      by_cases hbS : b' ∈ S.verts
      · exact hbuild_ret vs r U' htr hne hlast hch hnd hle b' hbS ⟨hadj', Or.inl hb'⟩
      · have hhead_vs : vs.head hne = U'.head := by
          cases htr with
          | nil => exact absurd rfl hne
          | eat _ _ _ _ => rfl
          | move _ _ _ => rfl
        have hch' : (b' :: vs).IsChain G.Adj := by
          cases hvs : vs with
          | nil => exact absurd hvs hne
          | cons y t =>
            rw [List.isChain_cons_cons]
            have hy : y = U'.head := by simpa [hvs] using hhead_vs
            exact ⟨hy ▸ hadj'.symm, hvs ▸ hch⟩
        have hnb' : ∀ (t : ℕ) (ht : t + 2 < (b' :: vs).length),
            (b' :: vs)[t]'(by omega) ≠ (b' :: vs)[t + 2]'ht := by
          intro t ht
          cases t with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            -- `b' ∉ U'.verts`, whereas `vs[1] ∈ U'.verts` (since `vs.length ≥ 2`, `U'.verts[1] =
            -- vs[1]`)!
            intro hEq
            apply hb'
            -- Actually `b' ∉ U'.verts` and `vs[1]` is the second element of `U'.verts`!
            have hU1 : ∀ (vs' : List V) (r' : ℕ) (W : SnakePos G),
                OutsideTrace G {w | w ∈ S.verts} S vs' r' W →
                ∀ h2' : 1 < vs'.length, vs'[1]'h2' ∈ W.verts := by
              intro vs' r' W htr' h2'
              have hU2 : 2 ≤ W.length := by rw [htr'.length_eq]; omega
              cases htr' with
              | nil => simp at h2'
              | @eat vs'' _ W' x htr'' _ _ _ =>
                simp only [List.getElem_cons_succ, SnakePos.eatStep_verts, List.mem_cons]
                right
                have hne'' : vs'' ≠ [] := by intro h; rw [h] at h2'; simp at h2'
                have hhd : vs''.head hne'' = W'.head := by
                  cases htr'' with
                  | nil => exact absurd rfl hne''
                  | eat _ _ _ _ => rfl
                  | move _ _ _ => rfl
                rw [← List.head_eq_getElem_zero hne'', hhd]
                exact W'.head_mem
              | @move vs'' _ W' x htr'' _ _ =>
                simp only [List.getElem_cons_succ, SnakePos.moveStep_verts, List.mem_cons]
                right
                have hne'' : vs'' ≠ [] := by intro h; rw [h] at h2'; simp at h2'
                have hhd : vs''.head hne'' = W'.head := by
                  cases htr'' with
                  | nil => exact absurd rfl hne''
                  | eat _ _ _ _ => rfl
                  | move _ _ _ => rfl
                have hW'2 : 2 ≤ W'.length := by rw [htr''.length_eq]; omega
                have h0_dl : 0 < W'.verts.dropLast.length := by
                  rw [List.length_dropLast]; change 0 < W'.length - 1; omega
                have hm0 := List.getElem_mem h0_dl
                rw [List.getElem_dropLast] at hm0
                rw [← List.head_eq_getElem_zero hne'', hhd, SnakePos.head_eq_getElem_zero]
                exact hm0
            rw [hEq]
            exact hU1 vs r U' htr (by simp only [List.length_cons] at ht; omega)
          | succ t' =>
            simpa using hnb t' (by simp only [List.length_cons] at ht; omega)
        have htr' := htr.eat hbS hadj' hb'
        have hlast' : (b' :: vs).getLast (List.cons_ne_nil _ _) = u := by
          rw [List.getLast_cons hne]; exact hlast
        obtain ⟨_, _, hvNot'⟩ := htrace_props (b' :: vs) (r + 1) _ htr' (List.cons_ne_nil _ _)
          hlast' ⟨hch', hnb'⟩
        have hv_not_eat : v ∉ (U'.eatStep b' hadj' hb').verts := by
          intro hm
          simp only [SnakePos.eatStep_verts, List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact hvNot' List.mem_cons_self
          · -- `v ∉ U'.verts` because `U'.verts ⊆ vs ∪ S.verts`!
            have : ∀ (vs' : List V) (r' : ℕ) (W : SnakePos G),
                OutsideTrace G {w | w ∈ S.verts} S vs' r' W →
                ∀ x ∈ W.verts, x ∈ vs' ∨ x ∈ S.verts := by
              intro vs' r' W htr''
              induction htr'' with
              | nil => intro x hx; exact Or.inr hx
              | eat _ _ _ _ ih'' =>
                intro x hx
                simp only [SnakePos.eatStep_verts, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact Or.inl List.mem_cons_self
                · rcases ih'' x hx with h1 | h2
                  · exact Or.inl (List.mem_cons_of_mem _ h1)
                  · exact Or.inr h2
              | move _ _ _ ih'' =>
                intro x hx
                simp only [SnakePos.moveStep_verts, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact Or.inl List.mem_cons_self
                · rcases ih'' x (List.dropLast_sublist _ |>.subset hx) with h1 | h2
                  · exact Or.inl (List.mem_cons_of_mem _ h1)
                  · exact Or.inr h2
            rcases this vs r U' htr v hm with h1 | h2
            · exact hvNot h1
            · exact hvS h2
        exact ih v hv_not_eat (b' :: vs) (r + 1) htr' (List.cons_ne_nil _ _) hlast' hch' hnb'
    | @move U' b' w _ hleg' _ ih =>
      intro vs r htr hne hlast hch hnb
      obtain ⟨hnd, hle, _⟩ := htrace_props vs r U' htr hne hlast ⟨hch, hnb⟩
      by_cases hwS : w ∈ S.verts
      · exact hbuild_ret vs r U' htr hne hlast hch hnd hle w hwS hleg'
      · have hhead_vs : vs.head hne = U'.head := by
          cases htr with
          | nil => exact absurd rfl hne
          | eat _ _ _ _ => rfl
          | move _ _ _ => rfl
        have hch' : (w :: vs).IsChain G.Adj := by
          cases hvs : vs with
          | nil => exact absurd hvs hne
          | cons y t =>
            rw [List.isChain_cons_cons]
            have hy : y = U'.head := by simpa [hvs] using hhead_vs
            exact ⟨hy ▸ hleg'.1.symm, hvs ▸ hch⟩
        have hnb' : ∀ (t : ℕ) (ht : t + 2 < (w :: vs).length),
            (w :: vs)[t]'(by omega) ≠ (w :: vs)[t + 2]'ht := by
          intro t ht
          cases t with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            -- `w` cannot equal `vs[1] = U'.verts[1]` because `U'.length ≥ 2`!
            intro hEq
            have hU2 : 2 ≤ U'.length := by rw [htr.length_eq]; omega
            have h1_eq : vs[1]'(by simp only [List.length_cons] at ht; omega) =
                U'.verts[1]'(by rw [← SnakePos.verts_length] at hU2; omega) := by
              cases htr with
              | nil => simp at hne
              | @eat vs'' _ W' x htr'' _ _ _ =>
                simp only [List.getElem_cons_succ, SnakePos.eatStep_verts]
                have hne'' : vs'' ≠ [] := by intro h; rw [h] at ht; simp at ht
                have hhd : vs''.head hne'' = W'.head := by
                  cases htr'' with
                  | nil => exact absurd rfl hne''
                  | eat _ _ _ _ => rfl
                  | move _ _ _ => rfl
                rw [← List.head_eq_getElem_zero hne'', hhd, SnakePos.head_eq_getElem_zero]
              | @move vs'' _ W' x htr'' _ _ =>
                simp only [List.getElem_cons_succ, SnakePos.moveStep_verts, List.getElem_dropLast]
                have hne'' : vs'' ≠ [] := by intro h; rw [h] at ht; simp at ht
                have hhd : vs''.head hne'' = W'.head := by
                  cases htr'' with
                  | nil => exact absurd rfl hne''
                  | eat _ _ _ _ => rfl
                  | move _ _ _ => rfl
                rw [← List.head_eq_getElem_zero hne'', hhd, SnakePos.head_eq_getElem_zero]
            rw [h1_eq] at hEq
            rcases hleg'.2 with hnot | ⟨h3, htail⟩
            · exact hnot (hEq ▸ List.getElem_mem _)
            · have htl : U'.tail =
              U'.verts[U'.verts.length - 1]'(by rw [← SnakePos.verts_length] at hU2; omega) :=
                List.getLast_eq_getElem U'.nonempty
              rw [htail, htl] at hEq
              have := (List.Nodup.getElem_inj_iff U'.nodup).mp hEq
              rw [← SnakePos.verts_length] at h3; omega
          | succ t' =>
            simpa using hnb t' (by simp only [List.length_cons] at ht; omega)
        exact ih (w :: vs) r (htr.move hwS hleg') (List.cons_ne_nil _ _)
          (by rw [List.getLast_cons hne]; exact hlast) hch' hnb'
  exact hind hwin [u] 0 (OutsideTrace.nil.move huS hleg_u) (List.cons_ne_nil _ _) rfl
    (List.isChain_singleton u) (fun _ ht ↦ by simp at ht)

/-- **Lemma 4.10 (`appendix: lemma: girth no cycle`)**: if `G.egirth > 2k` (`k ≥ 2`), snake `S`
has length `|V| - k`, and no cycle in `G` contains `S`, then there is at most one legal next
vertex `u` to which the snake can move without guaranteeing a loss (for any unoccupied apple
`a ∉ S.verts` with `a ≠ u`). -/
theorem girth_no_cycle_unique_move {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : SnakePos G} {k : ℕ} (hk : 2 ≤ k) (hgirth : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    (hSlen : S.length = Fintype.card V - k)
    (hnoCyc : ∀ (v₀ : V) (c : G.Walk v₀ v₀), ¬ CycleContainsSnake c S)
    {u v : V} (hleg_u : S.LegalMove u) (hleg_v : S.LegalMove v)
    {a_u a_v : V} (hau_S : a_u ∉ S.verts) (hau_u : a_u ≠ u)
    (hwu : SnakeWinsFrom G (S.moveStep u hleg_u) a_u)
    (hwv : SnakeWinsFrom G (S.moveStep v hleg_v) a_v) :
    u = v := by
  classical
  by_contra huv
  -- Both `u` and `v` must be unoccupied (a type-`γ` move would mean `S` lies on a cycle!).
  have huS : u ∉ S.verts := by
    rcases hleg_u.2 with h | ⟨h3, rfl⟩
    · exact h
    · obtain ⟨c, hCS, _⟩ := exists_cycle_of_head_adj_tail h3 hleg_u.1
      exact absurd hCS (hnoCyc S.head c)
  have hvS : v ∉ S.verts := by
    rcases hleg_v.2 with h | ⟨h3, rfl⟩
    · exact h
    · obtain ⟨c, hCS, _⟩ := exists_cycle_of_head_adj_tail h3 hleg_v.1
      exact absurd hCS (hnoCyc S.head c)
  -- Case 1: `S.length = 1` → `|V| = k + 1 ≤ 2k < G.egirth`, so `G` is acyclic!
  by_cases hS1 : S.length = 1
  · have hacyc : G.IsAcyclic := by
      intro x c hc
      have hlen_le : c.length ≤ Fintype.card V := by
        have hnd := hc.support_nodup
        have hcard := Finset.card_le_univ c.support.tail.toFinset
        rw [List.toFinset_card_of_nodup hnd, List.length_tail, c.length_support] at hcard
        omega
      have hlt := lt_of_lt_of_le hgirth hc.egirth_le_length
      have hnat : 2 * k < c.length := by exact_mod_cast hlt
      omega
    have hmove_single : S.moveStep u hleg_u = SnakePos.singleton G u := by
      apply SnakePos.ext
      cases h : S.verts with
      | nil => exact absurd h S.nonempty
      | cons x t =>
        cases t with
        | nil => simp [SnakePos.moveStep_verts, SnakePos.singleton_verts, h]
        | cons _ _ => rw [← SnakePos.verts_length] at hS1; simp [h] at hS1
    rw [hmove_single] at hwu
    exact not_snakeWinsFrom_singleton_acyclic hacyc hleg_u.1
      (fun h ↦ hau_S (by rw [h]; exact S.head_mem)) hau_u hwu
  -- Case 2: `2 ≤ S.length`. Extract return paths `P_u` and `P_v` to `S.verts[i]` and `S.verts[j]`!
  have hS2 : 2 ≤ S.length := by have := S.length_pos; omega
  obtain ⟨ps, hps_ne, i, hi, hps_nd, hps_ch, hps_out, hps_h, hps_t, hps_u, hi1, hi_lt, hi_ge⟩ :=
    exists_return_path_of_snakeWinsFrom hk hgirth hSlen hS2 hnoCyc huv huS hvS hleg_u hleg_v.1 hwu
  obtain ⟨qs, hqs_ne, j, hj, hqs_nd, hqs_ch, hqs_out, hqs_h, hqs_t, hqs_v, hj1, hj_lt, hj_ge⟩ :=
    exists_return_path_of_snakeWinsFrom hk hgirth hSlen hS2 hnoCyc (Ne.symm huv) hvS huS hleg_v
      hleg_u.1 hwv
  -- `ps` and `qs` are disjoint (otherwise `S.head → ps → x ← qs ← S.head` has a short cycle!).
  have hdisj_pq : ∀ x ∈ ps, x ∉ qs := by
    intro x hxp hxq
    let pP := pathOfChain ps hps_ne hps_ch
    let pQ := pathOfChain qs hqs_ne hqs_ch
    have hpP_path := pathOfChain_isPath ps hps_ne hps_nd hps_ch
    have hpQ_path := pathOfChain_isPath qs hqs_ne hqs_nd hqs_ch
    -- Take the first vertex `y` along `ps` that lies in `qs`!
    have hex_y : ∃ idx : ℕ, ∃ hidx : idx < ps.length, ps[idx]'hidx ∈ qs := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxp
      exact ⟨idx, hidx, hxq⟩
    let idx₀ := Nat.find hex_y
    obtain ⟨hidx₀, hy_q⟩ := Nat.find_spec hex_y
    let y := ps[idx₀]'hidx₀
    have hy_p : y ∈ pP.support := by rw [pathOfChain_support]; exact List.getElem_mem hidx₀
    have hy_q' : y ∈ pQ.support := by rw [pathOfChain_support]; exact hy_q
    let p1 : G.Walk S.head y := Walk.cons hps_h (pP.takeUntil y hy_p)
    let p2 : G.Walk S.head y := Walk.cons hqs_h (pQ.takeUntil y hy_q')
    have hp1 : p1.IsPath := (hpP_path.takeUntil hy_p).cons (fun hm ↦
      hps_out S.head (by rw [← pathOfChain_support ps hps_ne hps_ch]
                         exact Walk.support_takeUntil_subset_support pP hy_p hm) S.head_mem)
    have hp2 : p2.IsPath := (hpQ_path.takeUntil hy_q').cons (fun hm ↦
      hqs_out S.head (by rw [← pathOfChain_support qs hqs_ne hqs_ch]
                         exact Walk.support_takeUntil_subset_support pQ hy_q' hm) S.head_mem)
    -- `p1` and `p2` are internally disjoint by minimality of `idx₀`!
    have hp12_disj : ∀ z, z ∈ p1.support → z ∈ p2.support → z = S.head ∨ z = y := by
      intro z hz1 hz2
      simp only [p1, p2, Walk.support_cons, List.mem_cons] at hz1 hz2
      rcases hz1 with rfl | hz1
      · exact Or.inl rfl
      · rcases hz2 with rfl | hz2
        · exact Or.inl rfl
        · right
          have hz_qs : z ∈ qs := by
            rw [← pathOfChain_support qs hqs_ne hqs_ch]
            exact Walk.support_takeUntil_subset_support pQ hy_q' hz2
          by_contra hzy
          have hmem_p : z ∈ ps := by
            rw [← pathOfChain_support ps hps_ne hps_ch]
            exact Walk.support_takeUntil_subset_support pP hy_p hz1
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem_p
          -- Show `t < idx₀` because `z` occurs strictly before `y` in `pP.takeUntil y`!
          have ht_le : t ≤ idx₀ := by
            by_contra hgt
            push Not at hgt
            have htake_pref : (pP.takeUntil y hy_p).support <+: ps := by
              have happ := congrArg Walk.support (Walk.take_spec pP hy_p)
              rw [Walk.support_append, pathOfChain_support] at happ
              exact ⟨(pP.dropUntil y hy_p).support.tail, happ⟩
            have hlen_tu : (pP.takeUntil y hy_p).support.length ≤ idx₀ + 1 := by
              -- `y = ps[idx₀]` is the last element of `(pP.takeUntil y hy_p).support`!
              have hne_tu := Walk.support_ne_nil (pP.takeUntil y hy_p)
              have hlast_tu : (pP.takeUntil y hy_p).support.getLast hne_tu = y :=
                Walk.getLast_support _
              have hlen_le : (pP.takeUntil y hy_p).support.length ≤ ps.length :=
                htake_pref.length_le
              have hget_last := List.IsPrefix.getElem htake_pref
                (show (pP.takeUntil y hy_p).support.length -
                  1 < (pP.takeUntil y hy_p).support.length
                  by exact Nat.sub_lt (List.length_pos_iff.mpr hne_tu) Nat.one_pos)
              rw [← List.getLast_eq_getElem hne_tu, hlast_tu] at hget_last
              have hEq_idx := (List.Nodup.getElem_inj_iff hps_nd).mp hget_last
              omega
            obtain ⟨m, hm, hmEq⟩ := List.getElem_of_mem hz1
            have hget_m := List.IsPrefix.getElem htake_pref hm
            rw [hmEq] at hget_m
            have hmt := (List.Nodup.getElem_inj_iff hps_nd).mp hget_m
            omega
          have ht_lt : t < idx₀ := lt_of_le_of_ne ht_le (fun h ↦ hzy (by subst h; rfl))
          exact Nat.find_min hex_y ht_lt ⟨ht, hz_qs⟩
    -- Note `p2` has length `≥ 2` OR `p1` has length `≥ 2` (since `u ≠ v`, `y = u` and `y = v` can't
    -- both hold!).
    have hp1_ge1 : 1 ≤ p1.length := by simp [p1]
    have hp2_ge1 : 1 ≤ p2.length := by simp [p2]
    have hnot_both_one : ¬ (p1.length = 1 ∧ p2.length = 1) := by
      rintro ⟨h1, h2⟩
      have hu_eq : u = y := by
        simp only [p1, Walk.length_cons, Nat.add_eq_right] at h1
        exact hps_u.symm.trans (Walk.eq_of_length_eq_zero h1)
      have hv_eq : v = y := by
        simp only [p2, Walk.length_cons, Nat.add_eq_right] at h2
        exact hqs_v.symm.trans (Walk.eq_of_length_eq_zero h2)
      exact huv (hu_eq.trans hv_eq.symm)
    -- Bounding `p1.length + p2.length ≤ k + 1` (distinct vertices in `Sᶜ` plus `S.head`!).
    have hlen_sum : p1.length + p2.length ≤ k + 1 := by
      let s1 := (pP.takeUntil y hy_p).support.toFinset
      let s2 := (pQ.takeUntil y hy_q').support.toFinset
      have hsub1 : s1 ⊆ Finset.univ \ S.verts.toFinset := fun z hz ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
        have hz' := Walk.support_takeUntil_subset_support pP hy_p (List.mem_toFinset.mp hz)
        rw [pathOfChain_support] at hz'
        exact hps_out z hz'
      have hsub2 : s2 ⊆ Finset.univ \ S.verts.toFinset := fun z hz ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
        have hz' := Walk.support_takeUntil_subset_support pQ hy_q' (List.mem_toFinset.mp hz)
        rw [pathOfChain_support] at hz'
        exact hqs_out z hz'
      have hinter : s1 ∩ s2 ⊆ {y} := by
        intro z hz
        rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hz
        rw [Finset.mem_singleton]
        rcases hp12_disj z (by simp [p1, hz.1]) (by simp [p2, hz.2]) with rfl | rfl
        · have hz' := Walk.support_takeUntil_subset_support pP hy_p hz.1
          rw [pathOfChain_support] at hz'
          exact absurd S.head_mem (hps_out S.head hz')
        · rfl
      have hcard_u : (s1 ∪ s2).card ≤ k := by
        have hsub_u : s1 ∪ s2 ⊆ Finset.univ \ S.verts.toFinset := Finset.union_subset hsub1 hsub2
        have hle := Finset.card_le_card hsub_u
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          List.toFinset_card_of_nodup S.nodup] at hle
        change (s1 ∪ s2).card ≤ Fintype.card V - S.length at hle
        have := S.length_le_card; omega
      have hcard_i : (s1 ∩ s2).card ≤ 1 := by
        have := Finset.card_le_card hinter; simpa using this
      have h1_c : s1.card = p1.length := by
        dsimp only [s1, p1]
        rw [List.toFinset_card_of_nodup (hpP_path.takeUntil hy_p).support_nodup,
          Walk.length_support,
          Walk.length_cons]
      have h2_c : s2.card = p2.length := by
        dsimp only [s2, p2]
        rw [List.toFinset_card_of_nodup (hpQ_path.takeUntil hy_q').support_nodup,
          Walk.length_support,
          Walk.length_cons]
      have := Finset.card_union_add_card_inter s1 s2
      omega
    by_cases h2ge2 : 2 ≤ p2.length
    · have hcyc := isCycle_append_reverse_of_internally_disjoint hp1 hp2 hp1_ge1 h2ge2 hp12_disj
      have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
      have hlen_c : (p1.append p2.reverse).length = p1.length + p2.length := by
        rw [Walk.length_append, Walk.length_reverse]
      rw [hlen_c] at hlt
      have : 2 * k < p1.length + p2.length := by exact_mod_cast hlt
      omega
    · have h1ge2 : 2 ≤ p1.length := by omega
      have hcyc := isCycle_append_reverse_of_internally_disjoint hp2 hp1 hp2_ge1 h1ge2
        (fun z h2 h1 ↦ hp12_disj z h1 h2)
      have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
      have hlen_c : (p2.append p1.reverse).length = p2.length + p1.length := by
        rw [Walk.length_append, Walk.length_reverse]
      rw [hlen_c] at hlt
      have : 2 * k < p2.length + p1.length := by exact_mod_cast hlt
      omega
  -- Now `ps` and `qs` are disjoint subsets of `Sᶜ`, so `ps.length + qs.length ≤ k`!
  have hlen_pq : ps.length + qs.length ≤ k := by
    have hdisj_fs : Disjoint ps.toFinset qs.toFinset := by
      rw [Finset.disjoint_left]
      intro x hxp hxq
      exact hdisj_pq x (List.mem_toFinset.mp hxp) (List.mem_toFinset.mp hxq)
    have hsub : ps.toFinset ∪ qs.toFinset ⊆ Finset.univ \ S.verts.toFinset := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact hps_out x (List.mem_toFinset.mp h1)
      · exact hqs_out x (List.mem_toFinset.mp h2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_fs, List.toFinset_card_of_nodup hps_nd,
      List.toFinset_card_of_nodup hqs_nd, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, List.toFinset_card_of_nodup S.nodup] at hle
    change ps.length + qs.length ≤ Fintype.card V - S.length at hle
    have := S.length_le_card; omega
  -- Helper: given `a ≤ b` with `1 ≤ a`, `b + 1 < S.verts.length`, build the cycle of length
  -- `ps'.length + 1 + (b - a) + qs'.length + 1 ≤ 2k`, contradicting `2k < G.egirth`!
  have hcontra_ordered : ∀ (ps' qs' : List V) (a b : ℕ) (ha : a < S.verts.length)
      (hb : b < S.verts.length) (hps'_ne : ps' ≠ []) (hqs'_ne : qs' ≠ []),
      ps'.Nodup → qs'.Nodup → ps'.IsChain G.Adj → qs'.IsChain G.Adj →
      (∀ w ∈ ps', w ∉ S.verts) → (∀ w ∈ qs', w ∉ S.verts) →
      (∀ w ∈ ps', w ∉ qs') →
      G.Adj S.head (ps'.head hps'_ne) → G.Adj (ps'.getLast hps'_ne) (S.verts[a]'ha) →
      G.Adj S.head (qs'.head hqs'_ne) → G.Adj (qs'.getLast hqs'_ne) (S.verts[b]'hb) →
      1 ≤ a → a ≤ b → b + 1 < S.verts.length →
      S.length - 1 - ps'.length ≤ a → ps'.length + qs'.length ≤ k → False := by
    intro ps' qs' a b ha hb hps'_ne hqs'_ne hps'_nd hqs'_nd hps'_ch hqs'_ch
      hps'_out hqs'_out hpq' hph hpt hqh hqt ha1 hab hb_lt ha_ge hsum_k
    -- Segment `seg = (S.verts.drop a).take (b - a + 1)` from `S.verts[a]` to `S.verts[b]`.
    let seg : List V := (S.verts.drop a).take (b - a + 1)
    have hseg_len : seg.length = b - a + 1 := by
      simp only [seg, List.length_take, List.length_drop]; omega
    have hseg_ne : seg ≠ [] := by intro h; rw [h] at hseg_len; simp at hseg_len
    have hseg_get : ∀ (t : ℕ) (ht : t < seg.length), seg[t]'ht = S.verts[a + t]'(by omega) := by
      intro t ht; simp only [seg, List.getElem_take, List.getElem_drop]
    have hseg_nd : seg.Nodup :=
      (S.nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
    have hseg_ch : seg.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro t ht
      rw [hseg_get t (by omega), hseg_get (t + 1) ht]
      have := (List.isChain_iff_getElem.mp S.isChain) (a + t) (by omega)
      simpa [Nat.add_assoc] using this
    have hseg_head : seg.head hseg_ne = S.verts[a]'ha := by
      rw [List.head_eq_getElem_zero, hseg_get 0 (by omega)]; congr 1
    have hseg_last : seg.getLast hseg_ne = S.verts[b]'hb := by
      rw [List.getLast_eq_getElem, hseg_get (seg.length - 1) (by omega)]
      congr 1; omega
    have hseg_sub : ∀ w ∈ seg, w ∈ S.verts := fun w hw ↦
      (List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hw)
    have hhead_not_seg : S.head ∉ seg := by
      intro hm
      obtain ⟨t, ht, htEq⟩ := List.getElem_of_mem hm
      rw [hseg_get t ht, SnakePos.head_eq_getElem_zero] at htEq
      have := (List.Nodup.getElem_inj_iff S.nodup).mp htEq
      omega
    -- Path `p1 : S.head → S.verts[b]` via `ps'` then `seg`; path `p2 : S.head → S.verts[b]` via
    -- `qs'`.
    let pA : G.Walk (ps'.head hps'_ne) (S.verts[a]'ha) :=
      (pathOfChain ps' hps'_ne hps'_ch).concat hpt
    let pSeg : G.Walk (S.verts[a]'ha) (S.verts[b]'hb) :=
      (pathOfChain seg hseg_ne hseg_ch).copy hseg_head hseg_last
    let p1 : G.Walk S.head (S.verts[b]'hb) := Walk.cons hph (pA.append pSeg)
    let p2 : G.Walk S.head (S.verts[b]'hb) :=
      Walk.cons hqh ((pathOfChain qs' hqs'_ne hqs'_ch).concat hqt)
    have hp1_sup : p1.support = S.head :: (ps' ++ seg) := by
      have hsupA : pA.support = ps' ++ [S.verts[a]'ha] := by
        simp [pA, Walk.support_concat, pathOfChain_support]
      have hsupS : pSeg.support = seg := by simp [pSeg, pathOfChain_support]
      have hsup_app : (pA.append pSeg).support = ps' ++ seg := by
        rw [Walk.support_append, hsupA, hsupS]
        have htail_seg : seg = S.verts[a]'ha :: seg.tail := by
          cases h : seg with
          | nil => exact absurd h hseg_ne
          | cons x t =>
            have hx : x = S.verts[a]'ha := by simpa [h] using hseg_head
            subst hx; rfl
        rw [List.append_assoc, List.singleton_append, ← htail_seg]
      simp [p1, hsup_app]
    have hp2_sup : p2.support = S.head :: (qs' ++ [S.verts[b]'hb]) := by
      simp [p2, Walk.support_cons, Walk.support_concat, pathOfChain_support]
    have hp1 : p1.IsPath := Walk.IsPath.mk' (by
      rw [hp1_sup, List.nodup_cons, List.nodup_append]
      refine ⟨fun hm ↦ ?_, hps'_nd, hseg_nd, fun x hxp y hys hEq ↦ ?_⟩
      · rcases List.mem_append.mp hm with h1 | h2
        · exact hps'_out S.head h1 S.head_mem
        · exact hhead_not_seg h2
      · subst hEq; exact hps'_out x hxp (hseg_sub x hys))
    have hp2 : p2.IsPath := Walk.IsPath.mk' (by
      rw [hp2_sup, List.nodup_cons, List.nodup_append]
      refine ⟨fun hm ↦ ?_, hqs'_nd, List.nodup_singleton _, fun x hxq y hy hEq ↦ ?_⟩
      · rcases List.mem_append.mp hm with h1 | h2
        · exact hqs'_out S.head h1 S.head_mem
        · rw [List.mem_singleton] at h2
          rw [SnakePos.head_eq_getElem_zero] at h2
          have := (List.Nodup.getElem_inj_iff S.nodup).mp h2
          omega
      · rw [List.mem_singleton] at hy; subst hEq; subst hy
        exact hqs'_out _ hxq (List.getElem_mem hb))
    have hdisj12 : ∀ z, z ∈ p1.support → z ∈ p2.support → z = S.head ∨ z = S.verts[b]'hb := by
      intro z hz1 hz2
      rw [hp1_sup, List.mem_cons, List.mem_append] at hz1
      rw [hp2_sup, List.mem_cons, List.mem_append, List.mem_singleton] at hz2
      rcases hz1 with rfl | h1 | h1
      · exact Or.inl rfl
      · rcases hz2 with rfl | h2 | rfl
        · exact Or.inl rfl
        · exact absurd h2 (hpq' z h1)
        · exact Or.inr rfl
      · rcases hz2 with rfl | h2 | rfl
        · exact Or.inl rfl
        · exact absurd (hseg_sub z h1) (hqs'_out z h2)
        · exact Or.inr rfl
    have hp1_len : p1.length = ps'.length + (b - a) + 1 := by
      have := p1.length_support
      rw [hp1_sup, List.length_cons, List.length_append, hseg_len] at this; omega
    have hp2_len : p2.length = qs'.length + 1 := by
      have := p2.length_support
      rw [hp2_sup, List.length_cons, List.length_append, List.length_singleton] at this; omega
    have hqs'_pos : 1 ≤ qs'.length := List.length_pos_iff.mpr hqs'_ne
    have hcyc := isCycle_append_reverse_of_internally_disjoint hp1 hp2 (by omega) (by omega) hdisj12
    have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
    have hlen_c : (p1.append p2.reverse).length = ps'.length + qs'.length + 2 + (b - a) := by
      rw [Walk.length_append, Walk.length_reverse, hp1_len, hp2_len]; omega
    rw [hlen_c] at hlt
    have hnat : 2 * k < ps'.length + qs'.length + 2 + (b - a) := by exact_mod_cast hlt
    have hS_verts : S.verts.length = S.length := rfl
    omega
  by_cases hij : i ≤ j
  · exact hcontra_ordered ps qs i j hi hj hps_ne hqs_ne hps_nd hqs_nd hps_ch hqs_ch
      hps_out hqs_out hdisj_pq hps_h hps_t hqs_h hqs_t hi1 hij hj_lt hi_ge hlen_pq
  · exact hcontra_ordered qs ps j i hj hi hqs_ne hps_ne hqs_nd hps_nd hqs_ch hps_ch
      hqs_out hps_out (fun w hwq hwp ↦ hdisj_pq w hwp hwq) hqs_h hqs_t hps_h hps_t
      hj1 (by omega) hi_lt hj_ge (by omega)

end Papers.arxiv_2506_21281
