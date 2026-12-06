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

public import Papers.arxiv_2506_21281.OddBipartite
public import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Tactic.Linarith

/-!
# Cycle-leaving bounds and girth lemmas (Section 4 & Appendix C, Part 1)

This module formalizes the cycle-containment and cycle-excursion machinery of Section 4 and
Appendix C of Graafsma, Manthey, and Skopalik, *Playing Snake on a Graph* (`arXiv:2506.21281`),
using Mathlib's extended girth `SimpleGraph.egirth : ℕ∞`:

- Cycle containment (`CycleContainsSnake`) and cycle-leaving excursions (`OutsideTrace`,
  `CycleExcursion`)
- Lemma 4.2 (`lemma: leave cycle`): `egirth_le_of_leave_cycle_eats`, `egirth_le_of_leave_cycle`
- Corollary 4.3 (`cor: girth visit all`): `visit_all_outside_cycle_of_egirth_gt`
- Observation 4.4 (`obs: visit to win`): `not_snakeWinsFrom_of_never_visits`
- Lemma 4.5 (`lemma: longer cycle lose`): `not_snakeWinsFrom_of_longer_cycle`
- Corollary 4.6 (`cor: longer cycle lose three`): `exists_losing_apple_of_cycle_sub_one_or_two`
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph

/-! ### Cycle containment and cycle-leaving excursions -/

/-- A simple cycle `c` of `G` contains a snake position `S` if the entire path formed by `S`
lies on `c`: every vertex of `S` lies in `c.support` and every edge of `S.toWalk` lies in
`c.edges`. -/
@[expose] def CycleContainsSnake {V : Type*} {G : SimpleGraph V} {v₀ : V} (c : G.Walk v₀ v₀)
    (S : SnakePos G) : Prop :=
  c.IsCycle ∧ (∀ v ∈ S.verts, v ∈ c.support) ∧ (∀ e ∈ S.toWalk.edges, e ∈ c.edges)

/-- A sequence of `m` steps (`eatStep` or `moveStep`) from `S₀` to `S`, staying outside a set
`C`, recording the list `visited` (newest-first) of `m` head positions outside `C` and the
number `eats` of `eatStep`s performed. -/
inductive OutsideTrace {V : Type*} (G : SimpleGraph V) (C : Set V) (S₀ : SnakePos G) :
    List V → ℕ → SnakePos G → Prop
  | nil : OutsideTrace G C S₀ [] 0 S₀
  | eat {vs r S v} (htr : OutsideTrace G C S₀ vs r S) (hvC : v ∉ C)
      (hadj : G.Adj S.head v) (hnot : v ∉ S.verts) :
      OutsideTrace G C S₀ (v :: vs) (r + 1) (S.eatStep v hadj hnot)
  | move {vs r S v} (htr : OutsideTrace G C S₀ vs r S) (hvC : v ∉ C)
      (hleg : S.LegalMove v) :
      OutsideTrace G C S₀ (v :: vs) r (S.moveStep v hleg)

/-- An excursion in which a snake starting at `S₀` leaves `C` for `m = visited.length ≥ 1` steps
(eating `eats` apples while outside `C`) and then makes one legal step back to `retVert ∈ C`. -/
structure CycleExcursion {V : Type*} (G : SimpleGraph V) (C : Set V) (S₀ : SnakePos G) where
  /-- Head vertices visited outside `C`, in reverse chronological order (most recent first). -/
  visited : List V
  /-- Number of eating moves performed while outside `C`. -/
  eats : ℕ
  /-- Snake position immediately before re-entering `C`. -/
  lastPos : SnakePos G
  /-- Valid sequence of steps from `S₀` to `lastPos` outside `C`. -/
  trace : OutsideTrace G C S₀ visited eats lastPos
  /-- At least one vertex outside `C` was visited. -/
  nonempty : visited ≠ []
  /-- Vertex of `C` to which the head returns. -/
  retVert : V
  /-- `retVert` belongs to `C`. -/
  retMem : retVert ∈ C
  /-- Returning from `lastPos` to `retVert` is a legal move. -/
  retLegal : lastPos.LegalMove retVert

/-! ### Cycle indexing and walk-edge helpers -/

private theorem walk_support_getElem_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support[0]'(by rw [Walk.length_support]; omega) = u := by
  have := Walk.getVert_eq_support_getElem p (Nat.zero_le p.length)
  rw [← this]; simp

private theorem two_le_length_of_ne_of_notMem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) (he : s(u, v) ∉ p.edges) : 2 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ y _ _ p' =>
    cases p' with
    | nil => exact absurd (by simp) he
    | cons _ _ => simp

/-- Consecutive entries of a walk's support form an edge in `w.edges`. -/
theorem mem_edges_of_consecutive_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) (hk : k + 1 < w.support.length) :
    s(w.support[k]'(by omega), w.support[k + 1]'hk) ∈ w.edges := by
  induction w generalizing k with
  | nil => simp at hk
  | @cons x y z hxy w' ih =>
    cases k with
    | zero =>
      simp [Walk.support_cons, Walk.edges_cons]
    | succ k' =>
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih k' (by simpa using hk))

/-- Every edge `s(a, b) ∈ w.edges` appears as a consecutive pair in `w.support`. -/
theorem exists_adj_idx_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {a b : V} (he : s(a, b) ∈ w.edges) :
    ∃ i : ℕ, ∃ hi : i + 1 < w.support.length,
      (w.support[i]'(by omega) = a ∧ w.support[i + 1]'hi = b) ∨
      (w.support[i]'(by omega) = b ∧ w.support[i + 1]'hi = a) := by
  induction w with
  | nil => simp at he
  | @cons x y z hxy w' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with hEq | hmem
    · refine ⟨0, by simp [Walk.length_support], ?_⟩
      simp only [Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ,
        walk_support_getElem_zero]
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨i, hi, hpair⟩ := ih hmem
      refine ⟨i + 1, by simpa using hi, ?_⟩
      simpa using hpair

/-- Every edge of `(S.moveStep v hleg).toWalk` is either `s(v, S.head)` or an edge of
`S.toWalk`. -/
theorem mem_edges_moveStep_toWalk {V : Type*} {G : SimpleGraph V} {S : SnakePos G}
    {v : V} (hleg : S.LegalMove v) {e : Sym2 V} (he : e ∈ (S.moveStep v hleg).toWalk.edges) :
    e = s(v, S.head) ∨ e ∈ S.toWalk.edges := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨i, hi, hpair⟩ := exists_adj_idx_of_mem_edges (S.moveStep v hleg).toWalk he
    have hsup : (S.moveStep v hleg).toWalk.support = v :: S.verts.dropLast := by
      rw [SnakePos.toWalk_support]; rfl
    simp only [hsup] at hi hpair
    cases i with
    | zero =>
      left
      have hdl_len : 0 < S.verts.dropLast.length := by simpa using hi
      have h0 : S.verts.dropLast[0]'hdl_len = S.head := by
        rw [List.getElem_dropLast]
        simp [SnakePos.head_eq_getElem_zero]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    | succ i' =>
      right
      have hi'_lt : i' + 1 < S.verts.dropLast.length := by simpa using hi
      have hi'_S : i' + 1 < S.verts.length := by
        have := List.length_dropLast (xs := S.verts); omega
      simp only [List.getElem_cons_succ, List.getElem_dropLast] at hpair
      have hm := mem_edges_of_consecutive_support S.toWalk i'
        (by rw [S.toWalk_support]; exact hi'_S)
      simp only [S.toWalk_support] at hm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hm
      · rwa [Sym2.eq_swap]

/-- Combining two internally disjoint paths `p₁ : G.Walk a b` (length `≥ 1`) and
`p₂ : G.Walk a b` (length `≥ 2`) yields a simple cycle of length `p₁.length + p₂.length`. -/
theorem isCycle_append_reverse_of_internally_disjoint {V : Type*} {G : SimpleGraph V}
    {a b : V} {p₁ p₂ : G.Walk a b} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (h1 : 1 ≤ p₁.length) (h2 : 2 ≤ p₂.length)
    (hdisj : ∀ w, w ∈ p₁.support → w ∈ p₂.support → w = a ∨ w = b) :
    (p₁.append p₂.reverse).IsCycle := by
  have hlen3 : 3 ≤ (p₁.append p₂.reverse).length := by
    rw [Walk.length_append, Walk.length_reverse]; omega
  have hsup_tail_nd : (p₁.append p₂.reverse).support.tail.Nodup := by
    rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil p₁), List.nodup_append]
    refine ⟨hp₁.support_nodup.sublist (List.tail_sublist _), ?_, ?_⟩
    · rw [Walk.support_reverse]
      exact (List.nodup_reverse.mpr hp₂.support_nodup).sublist (List.tail_sublist _)
    · intro x hx1 y hy2 hEq
      subst hEq
      have hx_p1 : x ∈ p₁.support := (List.tail_sublist _).subset hx1
      have hx_p2_rev : x ∈ p₂.reverse.support := (List.tail_sublist _).subset hy2
      have hx_p2 : x ∈ p₂.support := by rwa [Walk.support_reverse, List.mem_reverse] at hx_p2_rev
      rcases hdisj x hx_p1 hx_p2 with rfl | rfl
      · have hhead : p₁.support = x :: p₁.support.tail := by
          cases h : p₁.support with
          | nil => exact absurd h (Walk.support_ne_nil p₁)
          | cons u t =>
            have hu : u = x := by
              have h0 := walk_support_getElem_zero p₁
              simp only [h, List.getElem_cons_zero] at h0; exact h0
            subst hu; rfl
        have hnd1 := hp₁.support_nodup
        rw [hhead, List.nodup_cons] at hnd1
        exact hnd1.1 hx1
      · have hhead : p₂.reverse.support = x :: p₂.reverse.support.tail := by
          cases h : p₂.reverse.support with
          | nil => exact absurd h (Walk.support_ne_nil p₂.reverse)
          | cons u t =>
            have hu : u = x := by
              have h0 := walk_support_getElem_zero p₂.reverse
              simp only [h, List.getElem_cons_zero] at h0; exact h0
            subst hu; rfl
        have hnd2 : p₂.reverse.support.Nodup := by
          rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hp₂.support_nodup
        rw [hhead, List.nodup_cons] at hnd2
        exact hnd2.1 hy2
  have hedges_nd : (p₁.append p₂.reverse).edges.Nodup := by
    rw [Walk.edges_append, Walk.edges_reverse, List.nodup_append]
    refine ⟨hp₁.isTrail.edges_nodup, List.nodup_reverse.mpr hp₂.isTrail.edges_nodup, ?_⟩
    intro e he1 e' he2 hEq
    subst hEq
    rw [List.mem_reverse] at he2
    induction e using Sym2.ind with
    | _ x y =>
      have hx1 : x ∈ p₁.support := Walk.fst_mem_support_of_mem_edges p₁ he1
      have hy1 : y ∈ p₁.support := Walk.snd_mem_support_of_mem_edges p₁ he1
      have hx2 : x ∈ p₂.support := Walk.fst_mem_support_of_mem_edges p₂ he2
      have hy2 : y ∈ p₂.support := Walk.snd_mem_support_of_mem_edges p₂ he2
      have hne_xy : x ≠ y := G.ne_of_adj (p₁.adj_of_mem_edges he1)
      have hxy_ab : s(x, y) = s(a, b) := by
        rcases hdisj x hx1 hx2 with rfl | rfl <;> rcases hdisj y hy1 hy2 with rfl | rfl
        · exact absurd rfl hne_xy
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne_xy
      rw [hxy_ab] at he2
      obtain ⟨i, hi, hpair⟩ := exists_adj_idx_of_mem_edges p₂ he2
      have h0 : p₂.support[0]'(by rw [Walk.length_support]; omega) = a :=
        walk_support_getElem_zero p₂
      have hlast : p₂.support[p₂.length]'(by rw [Walk.length_support]; omega) = b := by
        have := Walk.getVert_eq_support_getElem p₂ (le_refl p₂.length)
        rw [← this]; simp
      have hnd2 := hp₂.support_nodup
      rcases hpair with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
      · have hi0 : i = 0 := (List.Nodup.getElem_inj_iff hnd2).mp (ha'.trans h0.symm)
        have hi1 : i + 1 = p₂.length := (List.Nodup.getElem_inj_iff hnd2).mp (hb'.trans hlast.symm)
        omega
      · have hi0 : i + 1 = 0 := (List.Nodup.getElem_inj_iff hnd2).mp (ha'.trans h0.symm)
        omega
  refine ⟨⟨⟨hedges_nd⟩, ?_⟩, hsup_tail_nd⟩
  intro hnil
  have hl := congrArg Walk.length hnil
  rw [Walk.length_nil] at hl
  omega

/-- Every simple cycle `c : G.Walk v₀ v₀` admits a cyclic bijection `f : Fin c.length → V`
onto `c.support` whose cyclic edges are exactly `c.edges`. -/
theorem isCycle_exists_cyclic_enum {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) :
    ∃ f : Fin c.length → V,
      Function.Injective f ∧
      (∀ w, w ∈ c.support ↔ ∃ i : Fin c.length, f i = w) ∧
      (∀ i : Fin c.length,
        s(f i, f ⟨(i.val + 1) % c.length,
          Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩) ∈ c.edges) ∧
      (∀ i j : Fin c.length, s(f i, f j) ∈ c.edges →
        j.val = (i.val + 1) % c.length ∨ i.val = (j.val + 1) % c.length) := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hsup_len : c.support.length = c.length + 1 := c.length_support
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, hsup_len]; omega
  have hnd : c.support.tail.Nodup := hc.support_nodup
  let f : Fin c.length → V := fun i ↦ c.support.tail[i.val]'(by omega)
  have hfinj : Function.Injective f := fun i j h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hget_tail : ∀ (i : ℕ) (hi : i < c.length),
      c.support.tail[i]'(by omega) = c.support[i + 1]'(by omega) := fun i _ ↦
    List.getElem_tail (by omega)
  have hlast_eq : c.support[c.length]'(by omega) = c.support[0]'(by omega) := by
    have h1 := Walk.getVert_eq_support_getElem c (le_refl c.length)
    have h0 := Walk.getVert_eq_support_getElem c (Nat.zero_le c.length)
    simp only [Walk.getVert_length, Walk.getVert_zero] at h1 h0
    exact h1.symm.trans h0
  have hmem : ∀ w, w ∈ c.support ↔ ∃ i : Fin c.length, f i = w := by
    intro w
    constructor
    · intro hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨⟨c.length - 1, by omega⟩, ?_⟩
        change c.support.tail[c.length - 1]'(by omega) = c.support[0]'(by omega)
        rw [hget_tail (c.length - 1) (by omega)]
        have hidx : c.length - 1 + 1 = c.length := by omega
        simp only [hidx, hlast_eq]
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        change c.support.tail[k - 1]'(by omega) = c.support[k]'hk
        rw [hget_tail (k - 1) (by omega)]
        congr 1; omega
    · rintro ⟨i, rfl⟩
      exact List.mem_of_mem_tail (List.getElem_mem _)
  have hedge_mem : ∀ i : Fin c.length,
      s(f i, f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) ∈ c.edges := by
    intro i
    change s(c.support.tail[i.val]'(by omega),
      c.support.tail[(i.val + 1) % c.length]'(by
        rw [htail_len]; exact Nat.mod_lt _ (by omega))) ∈ c.edges
    rw [hget_tail i.val i.isLt, hget_tail _ (Nat.mod_lt _ (by omega))]
    by_cases hlt : i.val + 1 < c.length
    · simp only [Nat.mod_eq_of_lt hlt]
      exact mem_edges_of_consecutive_support c (i.val + 1) (by omega)
    · have hEq : i.val + 1 = c.length := by omega
      simp only [hEq, Nat.mod_self, hlast_eq]
      exact mem_edges_of_consecutive_support c 0 (by omega)
  have hedges : ∀ i j : Fin c.length, s(f i, f j) ∈ c.edges →
      j.val = (i.val + 1) % c.length ∨ i.val = (j.val + 1) % c.length := by
    intro i j he
    obtain ⟨k, hk, hpair⟩ := exists_adj_idx_of_mem_edges c he
    have hsup_eq_f : ∀ (t : ℕ) (ht : t < c.support.length),
        c.support[t]'ht = f ⟨(t + c.length - 1) % c.length, Nat.mod_lt _ (by omega)⟩ := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        change c.support[0]'ht = c.support.tail[(0 + c.length - 1) % c.length]'(by
          rw [htail_len]; exact Nat.mod_lt _ (by omega))
        have hm : (0 + c.length - 1) % c.length = c.length - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hm]
        rw [hget_tail (c.length - 1) (by omega)]
        have hidx : c.length - 1 + 1 = c.length := by omega
        simp only [hidx, hlast_eq]
      · change c.support[t]'ht = c.support.tail[(t + c.length - 1) % c.length]'(by
          rw [htail_len]; exact Nat.mod_lt _ (by omega))
        have hm : (t + c.length - 1) % c.length = t - 1 := by
          have : t + c.length - 1 = (t - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t - 1 < c.length)]
        simp only [hm]
        rw [hget_tail (t - 1) (by omega)]
        congr 1; omega
    have hk1 := hsup_eq_f k (by omega)
    have hk2 := hsup_eq_f (k + 1) hk
    have hstep_calc : ∀ a b : Fin c.length,
        a.val = (k + c.length - 1) % c.length →
        b.val = (k + 1 + c.length - 1) % c.length →
        b.val = (a.val + 1) % c.length := by
      intro a b ha hb
      rw [ha, hb]
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : (0 + c.length - 1) % c.length = c.length - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : c.length - 1 + 1 = c.length := by omega
        have h3 : 0 + 1 + c.length - 1 = c.length := by omega
        rw [h2, h3, Nat.mod_self]
      · have h1 : (k + c.length - 1) % c.length = k - 1 := by
          have : k + c.length - 1 = (k - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < c.length)]
        have h2 : k + 1 + c.length - 1 = k + c.length := by omega
        rw [h1, h2, Nat.add_mod_right]
        congr 1; omega
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      exact hstep_calc i j (congrArg Fin.val (hfinj (ha.symm.trans hk1)))
        (congrArg Fin.val (hfinj (hb.symm.trans hk2)))
    · right
      exact hstep_calc j i (congrArg Fin.val (hfinj (ha.symm.trans hk1)))
        (congrArg Fin.val (hfinj (hb.symm.trans hk2)))
  exact ⟨f, hfinj, hmem, hedge_mem, hedges⟩

/-- If `CycleContainsSnake c S`, then `S.length ≤ c.length` and `c` admits an oriented cyclic
enumeration `f : Fin c.length → V` with `f 0 = S.head`, consecutive cyclic edges in `c.edges`,
and `S.verts[j] = f ⟨(c.length - j % c.length) % c.length, _⟩` for all `j < S.length`. -/
theorem CycleContainsSnake.exists_oriented_enum {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} {S : SnakePos G} (hCS : CycleContainsSnake c S) :
    S.length ≤ c.length ∧
    ∃ f : Fin c.length → V,
      Function.Injective f ∧
      (∀ w, w ∈ c.support ↔ ∃ i : Fin c.length, f i = w) ∧
      (∀ i : Fin c.length,
        s(f i, f ⟨(i.val + 1) % c.length,
          Nat.mod_lt _ (by have := hCS.1.three_le_length; omega)⟩) ∈ c.edges) ∧
      (∀ (j : ℕ) (hj : j < S.verts.length),
        S.verts[j]'hj =
          f ⟨(c.length - j % c.length) % c.length,
            Nat.mod_lt _ (by have := hCS.1.three_le_length; omega)⟩) := by
  classical
  rcases hCS with ⟨hc, hmem_sup, hmem_edges⟩
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hSpos : 0 < S.verts.length := S.length_pos
  obtain ⟨g, hginj, hgmem, hgedge_mem, hgedges⟩ := isCycle_exists_cyclic_enum hc
  have hSlen_le : S.length ≤ c.length := by
    have hsub : S.verts.toFinset ⊆ Finset.univ.image g := by
      intro w hw
      rw [List.mem_toFinset] at hw
      obtain ⟨i, rfl⟩ := (hgmem w).mp (hmem_sup w hw)
      exact Finset.mem_image_of_mem g (Finset.mem_univ i)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup S.nodup, Finset.card_image_of_injective _ hginj,
      Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hex_idx : ∀ (j : ℕ) (hj : j < S.verts.length), ∃ i : Fin c.length, g i = S.verts[j]'hj :=
    fun j hj ↦ (hgmem _).mp (hmem_sup _ (List.getElem_mem hj))
  have hconsec : ∀ (j : ℕ) (hj : j + 1 < S.verts.length) (i₁ i₂ : Fin c.length),
      g i₁ = S.verts[j]'(by omega) → g i₂ = S.verts[j + 1]'hj →
      i₂.val = (i₁.val + 1) % c.length ∨ i₁.val = (i₂.val + 1) % c.length := by
    intro j hj i₁ i₂ h1 h2
    have he_walk : s(S.verts[j]'(by omega), S.verts[j + 1]'hj) ∈ S.toWalk.edges := by
      have hm := mem_edges_of_consecutive_support S.toWalk j (by rw [S.toWalk_support]; exact hj)
      simpa [S.toWalk_support] using hm
    rw [← h1, ← h2] at he_walk
    exact hgedges i₁ i₂ (hmem_edges _ he_walk)
  obtain ⟨i₀, hi₀⟩ := hex_idx 0 hSpos
  let fwd : Fin c.length → V := fun t ↦ g ⟨(i₀.val + t.val) % c.length, Nat.mod_lt _ (by omega)⟩
  let bwd : Fin c.length → V := fun t ↦
    g ⟨(i₀.val + c.length - t.val) % c.length, Nat.mod_lt _ (by omega)⟩
  have hfwd_inj : Function.Injective fwd := by
    intro a b h
    have hval := congrArg Fin.val (hginj h)
    dsimp at hval
    ext
    have hmoda : (i₀.val + a.val) % c.length =
        if i₀.val + a.val < c.length then i₀.val + a.val else i₀.val + a.val - c.length := by
      split_ifs with ha
      · exact Nat.mod_eq_of_lt ha
      · have hsub : i₀.val + a.val = (i₀.val + a.val - c.length) + c.length := by omega
        conv_lhs => rw [hsub, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    have hmodb : (i₀.val + b.val) % c.length =
        if i₀.val + b.val < c.length then i₀.val + b.val else i₀.val + b.val - c.length := by
      split_ifs with hb
      · exact Nat.mod_eq_of_lt hb
      · have hsub : i₀.val + b.val = (i₀.val + b.val - c.length) + c.length := by omega
        conv_lhs => rw [hsub, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmoda, hmodb] at hval
    split_ifs at hval <;> omega
  have hbwd_inj : Function.Injective bwd := by
    intro a b h
    have hval := congrArg Fin.val (hginj h)
    dsimp at hval
    ext
    have hmoda : (i₀.val + c.length - a.val) % c.length =
        if a.val ≤ i₀.val then i₀.val - a.val else i₀.val + c.length - a.val := by
      split_ifs with ha
      · have hsub : i₀.val + c.length - a.val = (i₀.val - a.val) + c.length := by omega
        conv_lhs => rw [hsub, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · exact Nat.mod_eq_of_lt (by omega)
    have hmodb : (i₀.val + c.length - b.val) % c.length =
        if b.val ≤ i₀.val then i₀.val - b.val else i₀.val + c.length - b.val := by
      split_ifs with hb
      · have hsub : i₀.val + c.length - b.val = (i₀.val - b.val) + c.length := by omega
        conv_lhs => rw [hsub, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmoda, hmodb] at hval
    split_ifs at hval <;> omega
  have hfwd_edge : ∀ t : Fin c.length,
      s(fwd t, fwd ⟨(t.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) ∈ c.edges := by
    intro t
    have hstep := hgedge_mem ⟨(i₀.val + t.val) % c.length, Nat.mod_lt _ (by omega)⟩
    have hEq : ((i₀.val + t.val) % c.length + 1) % c.length =
        (i₀.val + (t.val + 1) % c.length) % c.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [fwd, hEq] using hstep
  have hbwd_edge : ∀ t : Fin c.length,
      s(bwd t, bwd ⟨(t.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) ∈ c.edges := by
    intro t
    let j : Fin c.length :=
      ⟨(i₀.val + c.length - (t.val + 1) % c.length) % c.length, Nat.mod_lt _ (by omega)⟩
    have hstep := hgedge_mem j
    have hEq : (j.val + 1) % c.length = (i₀.val + c.length - t.val) % c.length := by
      dsimp [j]
      by_cases ht1 : t.val + 1 < c.length
      · rw [Nat.mod_eq_of_lt ht1]
        have : i₀.val + c.length - (t.val + 1) + 1 = i₀.val + c.length - t.val := by omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, this]
      · have ht : t.val + 1 = c.length := by omega
        rw [ht, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
        have : i₀.val + c.length - t.val = i₀.val + 1 := by omega
        rw [this]
    rw [Sym2.eq_swap]
    simpa [bwd, j, hEq] using hstep
  have hfwd_mem : ∀ w, w ∈ c.support ↔ ∃ t : Fin c.length, fwd t = w := by
    intro w; rw [hgmem w]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(k.val + c.length - i₀.val) % c.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp [fwd]; congr 1; ext; dsimp
      by_cases hle : i₀.val ≤ k.val
      · have h1 : (k.val + c.length - i₀.val) % c.length = k.val - i₀.val := by
          have : k.val + c.length - i₀.val = (k.val - i₀.val) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : i₀.val + (k.val - i₀.val) = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt k.isLt]
      · have h1 : (k.val + c.length - i₀.val) % c.length = k.val + c.length - i₀.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : i₀.val + (k.val + c.length - i₀.val) = k.val + c.length := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
  have hbwd_mem : ∀ w, w ∈ c.support ↔ ∃ t : Fin c.length, bwd t = w := by
    intro w; rw [hgmem w]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(i₀.val + c.length - k.val) % c.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
      dsimp [bwd]; congr 1; ext; dsimp
      by_cases hle : k.val ≤ i₀.val
      · have h1 : (i₀.val + c.length - k.val) % c.length = i₀.val - k.val := by
          have : i₀.val + c.length - k.val = (i₀.val - k.val) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : i₀.val + c.length - (i₀.val - k.val) = k.val + c.length := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · have h1 : (i₀.val + c.length - k.val) % c.length = i₀.val + c.length - k.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : i₀.val + c.length - (i₀.val + c.length - k.val) = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt k.isLt]
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
  have hforce : ∀ (f : Fin c.length → V), Function.Injective f →
      (∀ i j : Fin c.length, s(f i, f j) ∈ c.edges →
        j.val = (i.val + 1) % c.length ∨ i.val = (j.val + 1) % c.length) →
      (∀ w, w ∈ c.support ↔ ∃ i : Fin c.length, f i = w) →
      f ⟨0, by omega⟩ = S.verts[0]'hSpos →
      (∀ h1 : 1 < S.verts.length, f ⟨c.length - 1, by omega⟩ = S.verts[1]'h1) →
      ∀ (j : ℕ) (hj : j < S.verts.length),
        S.verts[j]'hj = f ⟨(c.length - j % c.length) % c.length, Nat.mod_lt _ (by omega)⟩ := by
    intro f hfinj hfedges hfmem hf0 hf1 j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      match j with
      | 0 =>
        have h0 : (⟨(c.length - 0 % c.length) % c.length, Nat.mod_lt _ (by omega)⟩ :
            Fin c.length) = ⟨0, by omega⟩ := by ext; simp
        rw [h0]; exact hf0.symm
      | 1 =>
        have h1 : (⟨(c.length - 1 % c.length) % c.length, Nat.mod_lt _ (by omega)⟩ :
            Fin c.length) = ⟨c.length - 1, by omega⟩ := by
          ext; dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < c.length), Nat.mod_eq_of_lt (by omega)]
        rw [h1]; exact (hf1 hj).symm
      | m + 2 =>
        have hprev1 := ih (m + 1) (by omega) (by omega)
        have hprev0 := ih m (by omega) (by omega)
        obtain ⟨inext, hinext⟩ := (hfmem _).mp (hmem_sup _ (List.getElem_mem hj))
        have he_edge : s(S.verts[m + 1]'(by omega), S.verts[m + 2]'hj) ∈ c.edges := by
          apply hmem_edges
          have hm := mem_edges_of_consecutive_support S.toWalk (m + 1)
            (by rw [S.toWalk_support]; exact hj)
          simpa [S.toWalk_support] using hm
        rw [hprev1, ← hinext] at he_edge
        have hstep := hfedges _ inext he_edge
        have hm1_lt : m + 1 < c.length := by rw [← SnakePos.verts_length] at hSlen_le; omega
        have hm2_lt : m + 2 < c.length := by rw [← SnakePos.verts_length] at hSlen_le; omega
        have hm_lt : m < c.length := by omega
        have hidx1 : (c.length - (m + 1) % c.length) % c.length = c.length - (m + 1) := by
          rw [Nat.mod_eq_of_lt hm1_lt, Nat.mod_eq_of_lt (by omega)]
        have hidx2 : (c.length - (m + 2) % c.length) % c.length = c.length - (m + 2) := by
          rw [Nat.mod_eq_of_lt hm2_lt, Nat.mod_eq_of_lt (by omega)]
        have hidx0 : (c.length - m % c.length) % c.length =
            (c.length - (m + 1) + 1) % c.length := by
          rw [Nat.mod_eq_of_lt hm_lt]
          by_cases hm0 : m = 0
          · subst hm0; simp [Nat.sub_add_cancel (by omega : 1 ≤ c.length)]
          · rw [Nat.mod_eq_of_lt (by omega)]
            have : c.length - (m + 1) + 1 = c.length - m := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
        rcases hstep with hfwd_step | hbwd_step
        · exfalso
          have hEq_idx :
              inext = ⟨(c.length - m % c.length) % c.length, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp at hfwd_step ⊢; rw [hidx1] at hfwd_step; rw [hidx0]; exact hfwd_step
          have hdup : S.verts[m + 2]'hj = S.verts[m]'(by omega) := by
            rw [← hinext, hEq_idx, ← hprev0]
          have hne := (List.Nodup.getElem_inj_iff S.nodup).mp hdup
          omega
        · have hEq_idx :
              inext = ⟨(c.length - (m + 2) % c.length) % c.length, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp at hbwd_step ⊢; rw [hidx1] at hbwd_step; rw [hidx2]
            have hlt := inext.isLt
            by_cases hin : inext.val + 1 < c.length
            · rw [Nat.mod_eq_of_lt hin] at hbwd_step; omega
            · have : inext.val + 1 = c.length := by omega
              rw [this, Nat.mod_self] at hbwd_step; omega
          rw [← hinext, hEq_idx]
  refine ⟨hSlen_le, ?_⟩
  by_cases h1 : 1 < S.verts.length
  · obtain ⟨i₁, hi₁⟩ := hex_idx 1 h1
    have hstep := hconsec 0 h1 i₀ i₁ hi₀ hi₁
    rcases hstep with hplus | hminus
    · refine ⟨bwd, hbwd_inj, hbwd_mem, hbwd_edge, hforce bwd hbwd_inj ?_ hbwd_mem ?_ ?_⟩
      · intro a b he
        have hstep' := hgedges _ _ he
        dsimp [bwd] at hstep'
        have hcancel : ∀ A B : ℕ, (A + 1) % c.length = (B + 1) % c.length →
            A % c.length = B % c.length := fun A B hAB ↦ by
          have := congrArg (fun z ↦ (z + (c.length - 1)) % c.length) hAB
          have hA : ((A + 1) % c.length + (c.length - 1)) % c.length = A % c.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : A + 1 + (c.length - 1) = A + c.length := by omega
            rw [this, Nat.add_mod_right]
          have hB : ((B + 1) % c.length + (c.length - 1)) % c.length = B % c.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : B + 1 + (c.length - 1) = B + c.length := by omega
            rw [this, Nat.add_mod_right]
          rwa [hA, hB] at this
        have hmod_sub : ∀ x y : Fin c.length,
            (i₀.val + c.length - y.val) % c.length =
              ((i₀.val + c.length - x.val) % c.length + 1) % c.length →
            x.val = (y.val + 1) % c.length := by
          intro x y hEq
          have h1' : ((i₀.val + c.length - x.val) % c.length + 1) % c.length =
              (i₀.val + c.length - x.val + 1) % c.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1'] at hEq
          have h2 : (i₀.val + c.length - (y.val + 1) % c.length) % c.length =
              (i₀.val + c.length - x.val) % c.length := by
            by_cases hy1 : y.val + 1 < c.length
            · rw [Nat.mod_eq_of_lt hy1]
              have hle : i₀.val + c.length - y.val = (i₀.val + c.length - (y.val + 1)) + 1 := by
                omega
              exact hcancel _ _ (by rwa [← hle])
            · have hy : y.val + 1 = c.length := by omega
              rw [hy, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
              have hle : i₀.val + c.length - y.val = i₀.val + 1 := by omega
              have := hcancel i₀.val (i₀.val + c.length - x.val) (by rwa [← hle])
              rwa [Nat.mod_eq_of_lt i₀.isLt] at this
          have hfin : bwd x = bwd ⟨(y.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ := by
            dsimp [bwd]; congr 1; exact Fin.ext h2.symm
          exact congrArg Fin.val (hbwd_inj hfin)
        rcases hstep' with h | h
        · exact Or.inr (hmod_sub a b h)
        · exact Or.inl (hmod_sub b a h)
      · have hEq : (⟨(i₀.val + c.length - 0) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) =
            i₀ := by ext; simp [Nat.mod_eq_of_lt i₀.isLt]
        change g ⟨(i₀.val + c.length - 0) % c.length, _⟩ = S.verts[0]'hSpos
        rw [hEq]; exact hi₀
      · intro _
        have hEq : (⟨(i₀.val + c.length - (c.length - 1)) % c.length,
            Nat.mod_lt _ (by omega)⟩ : Fin c.length) = i₁ := by
          ext; dsimp
          have : i₀.val + c.length - (c.length - 1) = i₀.val + 1 := by omega
          rw [this, hplus]
        change g ⟨(i₀.val + c.length - (c.length - 1)) % c.length, _⟩ = S.verts[1]'h1
        rw [hEq]; exact hi₁
    · refine ⟨fwd, hfwd_inj, hfwd_mem, hfwd_edge, hforce fwd hfwd_inj ?_ hfwd_mem ?_ ?_⟩
      · intro a b he
        have hstep' := hgedges _ _ he
        dsimp [fwd] at hstep'
        have hmod_add : ∀ x y : Fin c.length,
            (i₀.val + y.val) % c.length = ((i₀.val + x.val) % c.length + 1) % c.length →
            y.val = (x.val + 1) % c.length := by
          intro x y hEq
          have h1' : ((i₀.val + x.val) % c.length + 1) % c.length =
              (i₀.val + (x.val + 1) % c.length) % c.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1'] at hEq
          have hfin : fwd y = fwd ⟨(x.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ := by
            dsimp [fwd]; congr 1; exact Fin.ext hEq
          exact congrArg Fin.val (hfwd_inj hfin)
        rcases hstep' with h | h
        · exact Or.inl (hmod_add a b h)
        · exact Or.inr (hmod_add b a h)
      · have hEq : (⟨(i₀.val + 0) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) = i₀ := by
          ext; simp [Nat.mod_eq_of_lt i₀.isLt]
        change g ⟨(i₀.val + 0) % c.length, _⟩ = S.verts[0]'hSpos
        rw [hEq]; exact hi₀
      · intro _
        have hEq :
            (⟨(i₀.val + (c.length - 1)) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) =
              i₁ := by
          ext; dsimp
          have hlt := i₁.isLt
          by_cases hi1 : i₁.val + 1 < c.length
          · rw [Nat.mod_eq_of_lt hi1] at hminus
            have : i₀.val + (c.length - 1) = i₁.val + c.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          · have heq1 : i₁.val + 1 = c.length := by omega
            rw [heq1, Nat.mod_self] at hminus
            rw [hminus, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        change g ⟨(i₀.val + (c.length - 1)) % c.length, _⟩ = S.verts[1]'h1
        rw [hEq]; exact hi₁
  · refine ⟨fwd, hfwd_inj, hfwd_mem, hfwd_edge, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hEq : (⟨(i₀.val + (c.length - 0 % c.length) % c.length) % c.length,
        Nat.mod_lt _ (by omega)⟩ : Fin c.length) = i₀ := by
      ext; simp [Nat.mod_eq_of_lt i₀.isLt]
    change S.verts[0]'hj = g ⟨(i₀.val + (c.length - 0 % c.length) % c.length) % c.length, _⟩
    rw [hEq, hi₀]

/-! ### Properties of `OutsideTrace` -/

theorem OutsideTrace.eats_le_length {V : Type*} {G : SimpleGraph V} {C : Set V}
    {S₀ S : SnakePos G} {vs : List V} {r : ℕ} (h : OutsideTrace G C S₀ vs r S) :
    r ≤ vs.length := by
  induction h with
  | nil => exact le_refl 0
  | eat _ _ _ _ ih => simp; omega
  | move _ _ _ ih => simp; omega

theorem OutsideTrace.length_eq {V : Type*} {G : SimpleGraph V} {C : Set V}
    {S₀ S : SnakePos G} {vs : List V} {r : ℕ} (h : OutsideTrace G C S₀ vs r S) :
    S.length = S₀.length + r := by
  induction h with
  | nil => simp
  | eat _ _ _ _ ih => simp [ih]; omega
  | move _ _ _ ih => simp [ih]

theorem OutsideTrace.mem_notMem_C {V : Type*} {G : SimpleGraph V} {C : Set V}
    {S₀ S : SnakePos G} {vs : List V} {r : ℕ} (h : OutsideTrace G C S₀ vs r S) :
    ∀ w ∈ vs, w ∉ C := by
  induction h with
  | nil => intro _ hm; simp at hm
  | eat _ hvC _ _ ih =>
    intro w hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hvC
    · exact ih w hm
  | move _ hvC _ ih =>
    intro w hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hvC
    · exact ih w hm

theorem OutsideTrace.head_mem_of_ne_nil {V : Type*} {G : SimpleGraph V} {C : Set V}
    {S₀ S : SnakePos G} {vs : List V} {r : ℕ} (h : OutsideTrace G C S₀ vs r S)
    (hne : vs ≠ []) : S.head ∈ vs := by
  cases h with
  | nil => exact absurd rfl hne
  | eat _ _ _ _ => simp
  | move _ _ _ => simp

theorem OutsideTrace.verts_eq_append_take {V : Type*} {G : SimpleGraph V} {C : Set V}
    {S₀ S : SnakePos G} {vs : List V} {r : ℕ} (h : OutsideTrace G C S₀ vs r S) :
    vs.length - r < S₀.length →
    S.verts = vs ++ S₀.verts.take (S₀.length - (vs.length - r)) := by
  induction h with
  | nil => intro _; simp [← SnakePos.verts_length]
  | @eat vs r S v htr _ hadj hnot ih =>
    intro hlt
    have hr := htr.eats_le_length
    have hsub : (v :: vs).length - (r + 1) = vs.length - r := by simp
    rw [hsub] at hlt ⊢
    simp only [SnakePos.eatStep_verts, List.cons_append]
    rw [ih hlt]
  | @move vs r S v htr _ hleg ih =>
    intro hlt
    have hr := htr.eats_le_length
    have hsub : (v :: vs).length - r = (vs.length - r) + 1 := by simp; omega
    rw [hsub] at hlt ⊢
    have hlt' : vs.length - r < S₀.length := by omega
    have hprev := ih hlt'
    simp only [SnakePos.moveStep_verts, hprev, List.cons_append]
    congr 1
    have htake_ne : S₀.verts.take (S₀.length - (vs.length - r)) ≠ [] := by
      intro hemp
      have hl := congrArg List.length hemp
      rw [List.length_take, List.length_nil] at hl
      change min (S₀.length - (vs.length - r)) S₀.length = 0 at hl
      omega
    rw [List.dropLast_append_of_ne_nil htake_ne]
    congr 1
    have hdl : ∀ (l : List V) (k : ℕ), 1 ≤ k → k ≤ l.length →
        (l.take k).dropLast = l.take (k - 1) := by
      intro l k hk1 hkl
      apply List.ext_getElem
      · rw [List.length_dropLast, List.length_take, List.length_take]; omega
      · intro i hi1 hi2
        rw [List.getElem_dropLast, List.getElem_take, List.getElem_take]
    have hS0 : S₀.length = S₀.verts.length := rfl
    rw [hdl S₀.verts (S₀.length - (vs.length - r)) (by omega) (by omega)]
    congr 1

theorem OutsideTrace.exists_walk {V : Type*} {G : SimpleGraph V} {C : Set V}
    {S₀ S : SnakePos G} {vs : List V} {r : ℕ} (h : OutsideTrace G C S₀ vs r S) :
    ∃ p : G.Walk S₀.head S.head,
      p.length = vs.length ∧ ∀ w ∈ p.support, w = S₀.head ∨ w ∈ vs := by
  induction h with
  | nil => exact ⟨Walk.nil, rfl, fun w hw ↦ Or.inl (by simpa using hw)⟩
  | @eat vs r S v _ _ hadj _ ih =>
    obtain ⟨p, hlen, hsup⟩ := ih
    refine ⟨p.concat hadj, by simp [hlen], fun w hw ↦ ?_⟩
    have hw' : w ∈ p.support ∨ w = v := by
      simpa [Walk.support_concat] using hw
    rcases hw' with hw | rfl
    · rcases hsup w hw with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem v hw)
    · exact Or.inr List.mem_cons_self
  | @move vs r S v _ _ hleg ih =>
    obtain ⟨p, hlen, hsup⟩ := ih
    refine ⟨p.concat hleg.1, by simp [hlen], fun w hw ↦ ?_⟩
    have hw' : w ∈ p.support ∨ w = v := by
      simpa [Walk.support_concat] using hw
    rcases hw' with hw | rfl
    · rcases hsup w hw with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem v hw)
    · exact Or.inr List.mem_cons_self

/-! ### Lemma 4.2, Corollary 4.3, Observation 4.4, Lemma 4.5, Corollary 4.6 -/

/-- Auxiliary: build a simple forward path along an injective cyclic enumeration `f` from `f 0`
to `f k` of length `k`. -/
private theorem exists_cycle_arc_path {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (k : ℕ) (hk : k < n) :
    ∃ p : G.Walk (f ⟨0, by omega⟩) (f ⟨k, hk⟩),
      p.IsPath ∧ p.length = k ∧ ∀ w ∈ p.support, ∃ t : Fin n, t.val ≤ k ∧ f t = w := by
  induction k with
  | zero =>
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, fun w hw ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact ⟨⟨0, by omega⟩, le_refl 0, hw.symm⟩
  | succ k' ih =>
    obtain ⟨p', hp', hlen', hsup'⟩ := ih (by omega)
    have hadj_step : G.Adj (f ⟨k', by omega⟩) (f ⟨k' + 1, hk⟩) := by
      have := hfadj ⟨k', by omega⟩
      simpa [Nat.mod_eq_of_lt hk] using this
    have hnot_in : f ⟨k' + 1, hk⟩ ∉ p'.support := by
      intro hm
      obtain ⟨t, htle, htEq⟩ := hsup' _ hm
      have := congrArg Fin.val (hfinj htEq)
      dsimp at this; omega
    refine ⟨p'.concat hadj_step, hp'.concat hnot_in hadj_step, by simp [hlen'], fun w hw ↦ ?_⟩
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · obtain ⟨t, ht, hEq⟩ := hsup' w hw
      exact ⟨t, by omega, hEq⟩
    · exact ⟨⟨k' + 1, hk⟩, le_refl _, rfl⟩

/-- **Unified Lemma 4.2 / Lemma 4.5 (`lemma: leave cycle`)**: if cycle `c` contains snake `S₀`
and the snake leaves `c` for `m = exc.visited.length ≥ 1` steps outside `c` (eating `r = exc.eats`
apples while outside `c`) and returns to `c`, then
`G.egirth ≤ c.length - S₀.length + 2 * m + 2 - r`. -/
theorem egirth_le_of_leave_cycle_eats {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} {S₀ : SnakePos G} (hCS : CycleContainsSnake c S₀)
    (exc : CycleExcursion G {w | w ∈ c.support} S₀) :
    G.egirth ≤ ((c.length - S₀.length + 2 * exc.visited.length + 2 - exc.eats : ℕ) : ℕ∞) := by
  classical
  have h3 : 3 ≤ c.length := hCS.1.three_le_length
  have hm1 : 1 ≤ exc.visited.length := List.length_pos_iff.mpr exc.nonempty
  have hr_le : exc.eats ≤ exc.visited.length := exc.trace.eats_le_length
  obtain ⟨hSlen_le, f, hfinj, hfmem, hfedge, hSverts⟩ := hCS.exists_oriented_enum
  have hfadj : ∀ i : Fin c.length,
      G.Adj (f i) (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) :=
    fun i ↦ c.adj_of_mem_edges (hfedge i)
  by_cases htriv : S₀.length ≤ 2 * exc.visited.length + 2 - exc.eats
  · refine le_trans hCS.1.egirth_le_length ?_
    exact_mod_cast
      (by omega : c.length ≤ c.length - S₀.length + 2 * exc.visited.length + 2 - exc.eats)
  let q : ℕ := exc.visited.length - exc.eats
  have hq_lt : q < S₀.length := by omega
  have hverts_last := exc.trace.verts_eq_append_take hq_lt
  obtain ⟨iRet, hiRet⟩ := (hfmem exc.retVert).mp exc.retMem
  have hnot_dl : exc.retVert ∉ exc.lastPos.verts.dropLast := exc.retLegal.notMem_dropLast
  have hiRet_ne0 : iRet.val ≠ 0 := by
    intro h0
    apply hnot_dl
    have h0' : iRet = ⟨0, by omega⟩ := Fin.ext h0
    have hhead_eq : exc.retVert = S₀.verts[0]'S₀.length_pos := by
      rw [← hiRet, h0', hSverts 0 S₀.length_pos]; congr 1; ext; simp
    rw [hverts_last, hhead_eq]
    have htake_len : 2 ≤ (S₀.verts.take (S₀.length - q)).length := by
      rw [List.length_take]; change 2 ≤ min (S₀.length - q) S₀.length; omega
    have hne : S₀.verts.take (S₀.length - q) ≠ [] := by
      intro h; rw [h] at htake_len; simp at htake_len
    rw [List.dropLast_append_of_ne_nil hne, List.mem_append]
    right
    have h0_lt : 0 < (S₀.verts.take (S₀.length - q)).dropLast.length := by
      rw [List.length_dropLast]; omega
    have hmem0 := List.getElem_mem h0_lt
    rwa [List.getElem_dropLast, List.getElem_take] at hmem0
  have hiRet_le : iRet.val ≤ c.length - S₀.length + q + 1 := by
    by_contra hgt
    push Not at hgt
    apply hnot_dl
    let j : ℕ := c.length - iRet.val
    have hj_lt : j < S₀.length - q - 1 := by omega
    have hj_S0 : j < S₀.verts.length := by rw [← SnakePos.verts_length] at *; omega
    have hret_eq : exc.retVert = S₀.verts[j]'hj_S0 := by
      rw [← hiRet, hSverts j hj_S0]; congr 1; ext; dsimp
      rw [Nat.mod_eq_of_lt (by omega : j < c.length)]
      have : c.length - j = iRet.val := by omega
      rw [this, Nat.mod_eq_of_lt iRet.isLt]
    rw [hverts_last, hret_eq]
    have htake_len : (S₀.verts.take (S₀.length - q)).length = S₀.length - q := by
      rw [List.length_take]; change min (S₀.length - q) S₀.length = S₀.length - q; omega
    have hne : S₀.verts.take (S₀.length - q) ≠ [] := by
      intro h; rw [h] at htake_len; simp at htake_len; omega
    rw [List.dropLast_append_of_ne_nil hne, List.mem_append]
    right
    have hj_dl : j < (S₀.verts.take (S₀.length - q)).dropLast.length := by
      rw [List.length_dropLast, htake_len]; omega
    have hmemj := List.getElem_mem hj_dl
    rwa [List.getElem_dropLast, List.getElem_take] at hmemj
  obtain ⟨pC_raw, hpC_path, hpC_len, hpC_sup⟩ :=
    exists_cycle_arc_path h3 f hfinj hfadj iRet.val iRet.isLt
  have hf0_eq : f ⟨0, by omega⟩ = S₀.head := by
    have h0 := hSverts 0 S₀.length_pos
    have hm0 : (c.length - 0 % c.length) % c.length = 0 := by simp
    simp only [hm0] at h0
    rw [← h0, SnakePos.head_eq_getElem_zero]
    rfl
  let pC : G.Walk S₀.head exc.retVert := pC_raw.copy hf0_eq hiRet
  have hpC_isPath : pC.IsPath := by simpa [pC] using hpC_path
  have hpC_length : pC.length = iRet.val := by simpa [pC] using hpC_len
  have hpC_mem_C : ∀ w ∈ pC.support, w ∈ c.support := by
    intro w hw
    have hw' : w ∈ pC_raw.support := by simpa [pC] using hw
    obtain ⟨t, _, rfl⟩ := hpC_sup w hw'
    exact (hfmem _).mpr ⟨t, rfl⟩
  obtain ⟨pTr, hpTr_len, hpTr_sup⟩ := exc.trace.exists_walk
  let pOutRaw : G.Walk S₀.head exc.retVert := pTr.concat exc.retLegal.1
  let pOut : G.Walk S₀.head exc.retVert := pOutRaw.bypass
  have hpOut_path : pOut.IsPath := pOutRaw.bypass_isPath
  have hpOut_len_le : pOut.length ≤ exc.visited.length + 1 := by
    calc pOut.length ≤ pOutRaw.length := pOutRaw.length_bypass_le_length
      _ = exc.visited.length + 1 := by simp [pOutRaw, hpTr_len]
  have hpOut_sup : ∀ w ∈ pOut.support, w = S₀.head ∨ w = exc.retVert ∨ w ∉ c.support := by
    intro w hw
    have hw' : w ∈ pOutRaw.support := pOutRaw.support_bypass_subset_support hw
    simp only [pOutRaw, Walk.support_concat, List.mem_append, List.mem_singleton] at hw'
    rcases hw' with hw' | rfl
    · rcases hpTr_sup w hw' with rfl | hvis
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (exc.trace.mem_notMem_C w hvis))
    · exact Or.inr (Or.inl rfl)
  have hpOut_len2 : 2 ≤ pOut.length := by
    have hnot_edge : s(S₀.head, exc.retVert) ∉ pOutRaw.edges := by
      intro he
      have hhead_C : S₀.head ∈ c.support := hCS.2.1 S₀.head S₀.head_mem
      have hret_C : exc.retVert ∈ c.support := exc.retMem
      have hpTr_edges : ∀ {u v : V} (p : G.Walk u v),
          (∀ w ∈ p.support, w = S₀.head ∨ w ∉ c.support) →
          ∀ e ∈ p.edges, ∃ x ∈ e, x ∉ c.support := by
        intro u v p hp
        induction p with
        | nil => intro _ hm; simp at hm
        | @cons a b d hab p' ihp =>
          intro e hm
          simp only [Walk.edges_cons, List.mem_cons] at hm
          rcases hm with rfl | hm
          · rcases hp a (by simp) with rfl | haC
            · rcases hp b (by simp) with hbEq | hbC
              · exact absurd hbEq.symm (G.ne_of_adj hab)
              · exact ⟨b, by simp, hbC⟩
            · exact ⟨a, by simp, haC⟩
          · exact ihp (fun w hw ↦ hp w (by simp [hw])) e hm
      have hall_out : ∀ e ∈ pOutRaw.edges, ∃ x ∈ e, x ∉ c.support := by
        intro e he'
        simp only [pOutRaw, Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at he'
        rcases he' with he' | rfl
        · refine hpTr_edges pTr (fun w hw ↦ ?_) e he'
          rcases hpTr_sup w hw with rfl | hvis
          · exact Or.inl rfl
          · exact Or.inr (exc.trace.mem_notMem_C w hvis)
        · have hlast_vis : exc.lastPos.head ∈ exc.visited :=
            exc.trace.head_mem_of_ne_nil exc.nonempty
          exact ⟨exc.lastPos.head, by simp, exc.trace.mem_notMem_C _ hlast_vis⟩
      obtain ⟨x, hx, hxC⟩ := hall_out _ he
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hxC hhead_C
      · exact hxC hret_C
    have hnot_edge' : s(S₀.head, exc.retVert) ∉ pOut.edges := fun he ↦
      hnot_edge (pOutRaw.edges_bypass_subset_edges he)
    have hne_ends : S₀.head ≠ exc.retVert := by
      intro hEq
      have hfin := congrArg Fin.val (hfinj (hf0_eq.trans (hEq.trans hiRet.symm)))
      dsimp at hfin; omega
    exact two_le_length_of_ne_of_notMem_edges pOut hne_ends hnot_edge'
  have hdisj : ∀ w, w ∈ pC.support → w ∈ pOut.support → w = S₀.head ∨ w = exc.retVert := by
    intro w hw1 hw2
    rcases hpOut_sup w hw2 with rfl | rfl | hwC
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (hpC_mem_C w hw1) hwC
  have hcyc : (pC.append pOut.reverse).IsCycle :=
    isCycle_append_reverse_of_internally_disjoint hpC_isPath hpOut_path
      (by rw [hpC_length]; omega) hpOut_len2 hdisj
  refine le_trans hcyc.egirth_le_length ?_
  have hlen_cyc : (pC.append pOut.reverse).length = pC.length + pOut.length := by
    rw [Walk.length_append, Walk.length_reverse]
  rw [hlen_cyc]
  exact_mod_cast (by omega : pC.length + pOut.length ≤
    c.length - S₀.length + 2 * exc.visited.length + 2 - exc.eats)

/-- **Lemma 4.2 (`lemma: leave cycle`)**: if cycle `c` contains snake `S₀` and the head leaves
`c` and returns after visiting `m = exc.visited.length` vertices in `cᶜ`, then
`G.egirth ≤ |c| - S₀.length + 2m + 2`. -/
theorem egirth_le_of_leave_cycle {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} {S₀ : SnakePos G} (hCS : CycleContainsSnake c S₀)
    (exc : CycleExcursion G {w | w ∈ c.support} S₀) :
    G.egirth ≤ ((c.length - S₀.length + 2 * exc.visited.length + 2 : ℕ) : ℕ∞) := by
  refine le_trans (egirth_le_of_leave_cycle_eats hCS exc) ?_
  exact_mod_cast Nat.sub_le _ _

/-- Auxiliary: if `2k < G.egirth`, `k ≥ 2`, `S₀.length = |V| - k`, and `CycleContainsSnake c S₀`,
then `cᶜ` has strictly fewer than `S₀.length` vertices, so every `OutsideTrace` in `cᶜ` visits
distinct vertices and has `vs.length ≤ |V| - c.length`. -/
theorem outsideTrace_nodup_and_le_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} {S₀ S : SnakePos G} {k : ℕ}
    (hk : 2 ≤ k) (hgirth : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    (hSlen : S₀.length = Fintype.card V - k) (hCS : CycleContainsSnake c S₀)
    {vs : List V} {r : ℕ} (htr : OutsideTrace G {w | w ∈ c.support} S₀ vs r S) :
    vs.Nodup ∧ vs.length ≤ Fintype.card V - c.length := by
  classical
  have hc_ge : 2 * k + 1 ≤ c.length := by
    have hlt := lt_of_lt_of_le hgirth hCS.1.egirth_le_length
    exact_mod_cast hlt
  have hCcard : c.support.toFinset.card = c.length := by
    obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
    have hEq : c.support.toFinset = Finset.univ.image f := by ext w; simp [hfmem w]
    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ \ c.support.toFinset).card = Fintype.card V - c.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hCcard]
  have hcompl_lt : Fintype.card V - c.length < S₀.length := by
    have hle := hCS.exists_oriented_enum.1
    have hcle : c.length ≤ Fintype.card V := by rw [← hCcard]; exact Finset.card_le_univ _
    omega
  induction htr with
  | nil => exact ⟨List.nodup_nil, Nat.zero_le _⟩
  | @eat vs r S v htr' hvC hadj hnot ih =>
    obtain ⟨hnd, hle⟩ := ih
    have hr := htr'.eats_le_length
    have hverts := htr'.verts_eq_append_take (by omega)
    have hv_not : v ∉ vs := fun hm ↦ hnot (by rw [hverts, List.mem_append]; exact Or.inl hm)
    have hnd' : (v :: vs).Nodup := List.nodup_cons.mpr ⟨hv_not, hnd⟩
    have hsub : (v :: vs).toFinset ⊆ Finset.univ \ c.support.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hvC
      · exact htr'.mem_notMem_C w hw
    have hcard_le := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd', hcompl_card] at hcard_le
    exact ⟨hnd', hcard_le⟩
  | @move vs r S v htr' hvC hleg ih =>
    obtain ⟨hnd, hle⟩ := ih
    have hr := htr'.eats_le_length
    have hverts := htr'.verts_eq_append_take (by omega)
    have htake_ne : S₀.verts.take (S₀.length - (vs.length - r)) ≠ [] := by
      intro hemp
      have hl := congrArg List.length hemp
      rw [List.length_take, List.length_nil] at hl
      change min (S₀.length - (vs.length - r)) S₀.length = 0 at hl
      omega
    have hv_not : v ∉ vs := fun hm ↦
      hleg.notMem_dropLast (by
        rw [hverts, List.dropLast_append_of_ne_nil htake_ne, List.mem_append]
        exact Or.inl hm)
    have hnd' : (v :: vs).Nodup := List.nodup_cons.mpr ⟨hv_not, hnd⟩
    have hsub : (v :: vs).toFinset ⊆ Finset.univ \ c.support.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hvC
      · exact htr'.mem_notMem_C w hw
    have hcard_le := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd', hcompl_card] at hcard_le
    exact ⟨hnd', hcard_le⟩

/-- **Corollary 4.3 (`cor: girth visit all`)**: if `G.egirth > 2k` (`k ≥ 2`), snake `S₀` has
length `|V| - k` and lies on cycle `c`, and the snake leaves `c` and later returns to `c`, then
it must visit every vertex outside `c` (`w ∉ c.support → w ∈ exc.visited`) before returning. -/
theorem visit_all_outside_cycle_of_egirth_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} {S₀ : SnakePos G} {k : ℕ}
    (hk : 2 ≤ k) (hgirth : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    (hSlen : S₀.length = Fintype.card V - k) (hCS : CycleContainsSnake c S₀)
    (exc : CycleExcursion G {w | w ∈ c.support} S₀) :
    ∀ w : V, w ∉ c.support → w ∈ exc.visited := by
  classical
  have ⟨hnd, hle⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS exc.trace
  have hbound := lt_of_lt_of_le hgirth (egirth_le_of_leave_cycle hCS exc)
  have hbound_nat : 2 * k < c.length - S₀.length + 2 * exc.visited.length + 2 := by
    exact_mod_cast hbound
  have hSlen_le := hCS.exists_oriented_enum.1
  have hCcard : c.support.toFinset.card = c.length := by
    obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
    have hEq : c.support.toFinset = Finset.univ.image f := by ext w; simp [hfmem w]
    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hcle : c.length ≤ Fintype.card V := by rw [← hCcard]; exact Finset.card_le_univ _
  have hvis_eq : exc.visited.length = Fintype.card V - c.length := by omega
  have hsub : exc.visited.toFinset ⊆ Finset.univ \ c.support.toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
    exact exc.trace.mem_notMem_C w hw
  have hcard_eq : exc.visited.toFinset.card = (Finset.univ \ c.support.toFinset).card := by
    rw [List.toFinset_card_of_nodup hnd, hvis_eq,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hCcard]
  have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  intro w hw
  have hm : w ∈ exc.visited.toFinset := by
    rw [hEq]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
    exact hw
  exact List.mem_toFinset.mp hm

/-- **Observation 4.4 (`obs: visit to win`)**: if `w` is unoccupied under an invariant `P` that
is preserved by all legal moves and admits an apple-placement choice after every eat step while
keeping `w ∉ S.verts`, then the snake cannot win from any state satisfying `P`. -/
theorem not_snakeWinsFrom_of_never_visits {V : Type*} [Fintype V] {G : SimpleGraph V}
    (w : V) (P : SnakePos G → V → Prop)
    (hnot_mem : ∀ S a, P S a → w ∉ S.verts)
    (hstep_eat : ∀ S a (ha : a ∉ S.verts) (hadj : G.Adj S.head a), P S a →
      ∃ b ∉ (S.eatStep a hadj ha).verts, P (S.eatStep a hadj ha) b)
    (hstep_move : ∀ S a v (_ : v ≠ a) (hleg : S.LegalMove v), P S a →
      P (S.moveStep v hleg) a)
    {S : SnakePos G} {a : V} (hinit : P S a) : ¬ SnakeWinsFrom G S a := by
  intro hwin
  induction hwin with
  | @win S' a' hlen =>
    exact hnot_mem S' a' hinit (S'.mem_verts_of_length_eq_card hlen w)
  | @eat S' a' ha' hadj _ ih =>
    obtain ⟨b, hb, hPb⟩ := hstep_eat S' a' ha' hadj hinit
    exact ih b hb hPb
  | @move S' a' v hva hleg _ ih =>
    exact ih (hstep_move S' a' v hva hleg hinit)

/-- Auxiliary: if `2k < G.egirth` (`k ≥ 2`), `S.length = |V| - k`, `CycleContainsSnake c S`,
and `S` moves legally to a vertex `v ∈ c.support`, then `S.moveStep v hleg` remains contained
in `c` (no chord can be taken without creating a cycle of length `≤ k + 2 ≤ 2k`). -/
theorem moveStep_mem_cycle_of_egirth_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} {S : SnakePos G} {k : ℕ}
    (hk : 2 ≤ k) (hgirth : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    (hSlen : S.length = Fintype.card V - k) (hCS : CycleContainsSnake c S)
    {v : V} (hvC : v ∈ c.support) (hleg : S.LegalMove v) :
    CycleContainsSnake c (S.moveStep v hleg) := by
  classical
  have h3 : 3 ≤ c.length := hCS.1.three_le_length
  obtain ⟨hSlen_le, f, hfinj, hfmem, hfedge, hSverts⟩ := hCS.exists_oriented_enum
  have hfadj : ∀ i : Fin c.length,
      G.Adj (f i) (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) :=
    fun i ↦ c.adj_of_mem_edges (hfedge i)
  obtain ⟨iV, hiV⟩ := (hfmem v).mp hvC
  have hc_ge : 2 * k + 1 ≤ c.length := by
    have hlt := lt_of_lt_of_le hgirth hCS.1.egirth_le_length; exact_mod_cast hlt
  have hCcard : c.support.toFinset.card = c.length := by
    have hEq : c.support.toFinset = Finset.univ.image f := by ext x; simp [hfmem x]
    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hcle : c.length ≤ Fintype.card V := by rw [← hCcard]; exact Finset.card_le_univ _
  have hnot_dl := hleg.notMem_dropLast
  have hiV_ne0 : iV.val ≠ 0 := by
    intro h0
    apply hnot_dl
    have h0' : iV = ⟨0, by omega⟩ := Fin.ext h0
    have hv_eq : v = S.verts[0]'S.length_pos := by
      rw [← hiV, h0', hSverts 0 S.length_pos]; congr 1; ext; simp
    rw [hv_eq]
    have h0_lt : 0 < S.verts.dropLast.length := by
      rw [List.length_dropLast]; change 0 < S.length - 1; omega
    have hm := List.getElem_mem h0_lt
    rwa [List.getElem_dropLast] at hm
  have hiV_le : iV.val ≤ c.length - S.length + 1 := by
    by_contra hgt
    push Not at hgt
    apply hnot_dl
    let j : ℕ := c.length - iV.val
    have hj_lt : j < S.verts.dropLast.length := by
      rw [List.length_dropLast]; change j < S.length - 1; omega
    have hj_S : j < S.verts.length := by rw [← SnakePos.verts_length] at *; omega
    have hv_eq : v = S.verts[j]'hj_S := by
      rw [← hiV, hSverts j hj_S]; congr 1; ext; dsimp
      rw [Nat.mod_eq_of_lt (by omega : j < c.length)]
      have : c.length - j = iV.val := by omega
      rw [this, Nat.mod_eq_of_lt iV.isLt]
    rw [hv_eq]
    have hm := List.getElem_mem hj_lt
    rwa [List.getElem_dropLast] at hm
  have hf0_eq : f ⟨0, by omega⟩ = S.head := by
    have h0 := hSverts 0 S.length_pos
    have hm0 : (c.length - 0 % c.length) % c.length = 0 := by simp
    simp only [hm0] at h0
    rw [← h0, SnakePos.head_eq_getElem_zero]
    rfl
  have hiV_eq1 : iV.val = 1 := by
    by_contra hne1
    have hiV2 : 2 ≤ iV.val := by omega
    obtain ⟨pC, hpC_path, hpC_len, _⟩ := exists_cycle_arc_path h3 f hfinj hfadj iV.val iV.isLt
    have hadj_chord : G.Adj (f ⟨0, by omega⟩) (f ⟨iV.val, iV.isLt⟩) := by
      rw [hf0_eq]; exact hiV ▸ hleg.1
    let p₁ : G.Walk (f ⟨0, by omega⟩) (f ⟨iV.val, iV.isLt⟩) := Walk.cons hadj_chord Walk.nil
    have hp₁ : p₁.IsPath := Walk.IsPath.mk' (by
      simp [p₁, G.ne_of_adj hadj_chord])
    have hcyc : (p₁.append pC.reverse).IsCycle :=
      isCycle_append_reverse_of_internally_disjoint hp₁ hpC_path (by simp [p₁]) (by omega)
        (fun w hw1 _ ↦ by
          simp only [p₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hw1
          exact hw1)
    have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
    have hlen_c : (p₁.append pC.reverse).length = iV.val + 1 := by
      rw [Walk.length_append, Walk.length_reverse, hpC_len]; simp [p₁]; omega
    rw [hlen_c] at hlt
    have : 2 * k < iV.val + 1 := by exact_mod_cast hlt
    omega
  refine ⟨hCS.1, ?_, ?_⟩
  · intro w hw
    simp only [SnakePos.moveStep_verts, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hvC
    · exact hCS.2.1 w (List.dropLast_sublist _ |>.subset hw)
  · intro e he
    rcases mem_edges_moveStep_toWalk hleg he with rfl | hmem
    · have hf1_eq : f ⟨1, by omega⟩ = v := by
        have hEq : (⟨1, by omega⟩ : Fin c.length) = iV := Fin.ext hiV_eq1.symm
        rw [hEq, hiV]
      have he0 := hfedge ⟨0, by omega⟩
      have hmod1 : (0 + 1) % c.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod1, hf0_eq, hf1_eq] at he0
      rwa [Sym2.eq_swap]
    · exact hCS.2.2 e hmem

/-- Direct induction core for **Lemma 4.5 (`lemma: longer cycle lose`)**. -/
private theorem not_snakeWinsFrom_of_longer_cycle_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} {k : ℕ}
    (hk : 2 ≤ k) (hgirth : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    (hClong : Fintype.card V - k < c.length) :
    ∀ {S : SnakePos G} {a : V},
      SnakeWinsFrom G S a →
      CycleContainsSnake c S →
      S.length = Fintype.card V - k →
      a ∉ c.support →
      False := by
  classical
  intro S a hwin
  induction hwin with
  | @win S' a' hlen => intro _ hSlen _; have := S'.length_pos; omega
  | @eat S' a' ha' hadj hnext _ =>
    intro hCS hSlen haC
    have hCcard : c.support.toFinset.card = c.length := by
      obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
      have hEq : c.support.toFinset = Finset.univ.image f := by ext x; simp [hfmem x]
      rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hcle : c.length ≤ Fintype.card V := by rw [← hCcard]; exact Finset.card_le_univ _
    have hc_ge : 2 * k + 1 ≤ c.length := by
      have hlt := lt_of_lt_of_le hgirth hCS.1.egirth_le_length
      have hnat : 2 * k < c.length := by exact_mod_cast hlt
      omega
    have hlt_card : S'.verts.toFinset.card < c.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup S'.nodup, hCcard]
      change S'.length < c.length; omega
    obtain ⟨w, hwC', hwS'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    have hwC : w ∈ c.support := List.mem_toFinset.mp hwC'
    have hwS : w ∉ S'.verts := fun h ↦ hwS' (List.mem_toFinset.mpr h)
    have htr : OutsideTrace G {x | x ∈ c.support} S' [a'] 1 (S'.eatStep a' hadj ha') :=
      OutsideTrace.nil.eat haC hadj ha'
    have hw_not : w ∉ (S'.eatStep a' hadj ha').verts := by
      simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
      exact ⟨fun hEq ↦ haC (hEq.symm ▸ hwC), hwS⟩
    refine not_snakeWinsFrom_of_never_visits w
      (fun U _ ↦ ∃ vs r, OutsideTrace G {x | x ∈ c.support} S' vs r U ∧ vs ≠ [] ∧ 1 ≤ r)
      ?_ ?_ ?_ ⟨[a'], 1, htr, List.cons_ne_nil _ _, le_refl 1⟩ (hnext w hw_not)
    · rintro U _ ⟨vs, r, htr', _, _⟩ hwU
      have ⟨_, hle_compl⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS htr'
      have hverts := htr'.verts_eq_append_take (by omega)
      rw [hverts, List.mem_append] at hwU
      rcases hwU with h1 | h2
      · exact htr'.mem_notMem_C w h1 hwC
      · exact hwS (List.mem_of_mem_take h2)
    · rintro U b hb hadj' ⟨vs, r, htr', hne', hr1⟩
      by_cases hbC : b ∈ c.support
      · exfalso
        let exc : CycleExcursion G {x | x ∈ c.support} S' :=
          ⟨vs, r, U, htr', hne', b, hbC, ⟨hadj', Or.inl hb⟩⟩
        have hbound := lt_of_lt_of_le hgirth (egirth_le_of_leave_cycle_eats hCS exc)
        have hbound_nat : 2 * k < c.length - S'.length + 2 * vs.length + 2 - r := by
          exact_mod_cast hbound
        have ⟨_, hle_compl⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS htr'
        omega
      · refine ⟨w, ?_, b :: vs, r + 1, htr'.eat hbC hadj' hb, List.cons_ne_nil _ _, by omega⟩
        simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
        refine ⟨fun hEq ↦ hbC (hEq.symm ▸ hwC), ?_⟩
        intro hwU
        have ⟨_, hle_compl⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS htr'
        have hverts := htr'.verts_eq_append_take (by omega)
        rw [hverts, List.mem_append] at hwU
        rcases hwU with h1 | h2
        · exact htr'.mem_notMem_C w h1 hwC
        · exact hwS (List.mem_of_mem_take h2)
    · rintro U b v _ hleg ⟨vs, r, htr', hne', hr1⟩
      by_cases hvC : v ∈ c.support
      · exfalso
        let exc : CycleExcursion G {x | x ∈ c.support} S' :=
          ⟨vs, r, U, htr', hne', v, hvC, hleg⟩
        have hbound := lt_of_lt_of_le hgirth (egirth_le_of_leave_cycle_eats hCS exc)
        have hbound_nat : 2 * k < c.length - S'.length + 2 * vs.length + 2 - r := by
          exact_mod_cast hbound
        have ⟨_, hle_compl⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS htr'
        omega
      · exact ⟨v :: vs, r, htr'.move hvC hleg, List.cons_ne_nil _ _, hr1⟩
  | @move S' a' v hva hleg hnext ih =>
    intro hCS hSlen haC
    by_cases hvC : v ∈ c.support
    · exact ih (moveStep_mem_cycle_of_egirth_gt hk hgirth hSlen hCS hvC hleg)
        (by simpa using hSlen) haC
    · have hCcard : c.support.toFinset.card = c.length := by
        obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
        have hEq : c.support.toFinset = Finset.univ.image f := by ext x; simp [hfmem x]
        rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hcle : c.length ≤ Fintype.card V := by rw [← hCcard]; exact Finset.card_le_univ _
      have hc_ge : 2 * k + 1 ≤ c.length := by
        have hlt := lt_of_lt_of_le hgirth hCS.1.egirth_le_length
        have hnat : 2 * k < c.length := by exact_mod_cast hlt
        omega
      have hlt_card : S'.verts.toFinset.card < c.support.toFinset.card := by
        rw [List.toFinset_card_of_nodup S'.nodup, hCcard]
        change S'.length < c.length; omega
      obtain ⟨w, hwC', hwS'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      have hwC : w ∈ c.support := List.mem_toFinset.mp hwC'
      have hwS : w ∉ S'.verts := fun h ↦ hwS' (List.mem_toFinset.mpr h)
      have htr : OutsideTrace G {x | x ∈ c.support} S' [v] 0 (S'.moveStep v hleg) :=
        OutsideTrace.nil.move hvC hleg
      have ha_not_v : a' ∉ ([v] : List V) := by simp [Ne.symm hva]
      refine not_snakeWinsFrom_of_never_visits w
        (fun U b ↦ ∃ vs r, OutsideTrace G {x | x ∈ c.support} S' vs r U ∧ vs ≠ [] ∧
          (1 ≤ r ∨ (b ∉ c.support ∧ b ∉ vs)))
        ?_ ?_ ?_ ⟨[v], 0, htr, List.cons_ne_nil _ _, Or.inr ⟨haC, ha_not_v⟩⟩ hnext
      · rintro U _ ⟨vs, r, htr', _, _⟩ hwU
        have ⟨_, hle_compl⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS htr'
        have hverts := htr'.verts_eq_append_take (by omega)
        rw [hverts, List.mem_append] at hwU
        rcases hwU with h1 | h2
        · exact htr'.mem_notMem_C w h1 hwC
        · exact hwS (List.mem_of_mem_take h2)
      · rintro U b hb hadj' ⟨vs, r, htr', hne', hco⟩
        by_cases hbC : b ∈ c.support
        · exfalso
          let exc : CycleExcursion G {x | x ∈ c.support} S' :=
            ⟨vs, r, U, htr', hne', b, hbC, ⟨hadj', Or.inl hb⟩⟩
          rcases hco with hr1 | ⟨hbNotC, _⟩
          · have hbound := lt_of_lt_of_le hgirth (egirth_le_of_leave_cycle_eats hCS exc)
            have hbound_nat : 2 * k < c.length - S'.length + 2 * vs.length + 2 - r := by
              exact_mod_cast hbound
            have ⟨_, hle_compl⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS htr'
            omega
          · exact hbNotC hbC
        · refine ⟨w, ?_, b :: vs, r + 1, htr'.eat hbC hadj' hb, List.cons_ne_nil _ _,
            Or.inl (by omega)⟩
          simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
          refine ⟨fun hEq ↦ hbC (hEq.symm ▸ hwC), ?_⟩
          intro hwU
          have ⟨_, hle_compl⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS htr'
          have hverts := htr'.verts_eq_append_take (by omega)
          rw [hverts, List.mem_append] at hwU
          rcases hwU with h1 | h2
          · exact htr'.mem_notMem_C w h1 hwC
          · exact hwS (List.mem_of_mem_take h2)
      · rintro U b u hub hleg' ⟨vs, r, htr', hne', hco⟩
        by_cases huC : u ∈ c.support
        · exfalso
          let exc : CycleExcursion G {x | x ∈ c.support} S' :=
            ⟨vs, r, U, htr', hne', u, huC, hleg'⟩
          rcases hco with hr1 | ⟨hbNotC, hbNotVs⟩
          · have hbound := lt_of_lt_of_le hgirth (egirth_le_of_leave_cycle_eats hCS exc)
            have hbound_nat : 2 * k < c.length - S'.length + 2 * vs.length + 2 - r := by
              exact_mod_cast hbound
            have ⟨_, hle_compl⟩ := outsideTrace_nodup_and_le_compl hk hgirth hSlen hCS htr'
            omega
          · exact hbNotVs (visit_all_outside_cycle_of_egirth_gt hk hgirth hSlen hCS exc b hbNotC)
        · refine ⟨u :: vs, r, htr'.move huC hleg', List.cons_ne_nil _ _, ?_⟩
          rcases hco with hr1 | ⟨hbNotC, hbNotVs⟩
          · exact Or.inl hr1
          · exact Or.inr ⟨hbNotC, fun hm ↦ by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact hub rfl
              · exact hbNotVs hm⟩

/-- **Lemma 4.5 (`lemma: longer cycle lose`)**: if `G.egirth > 2k` (`k ≥ 2`), snake `S₀` has
length `|V| - k`, cycle `c` contains `S₀` with `c.length > S₀.length`, and the apple `a` lies
outside `c` (`a ∉ c.support`), then the snake loses from `(S₀, a)`. -/
theorem not_snakeWinsFrom_of_longer_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} {S₀ : SnakePos G} {k : ℕ}
    (hk : 2 ≤ k) (hgirth : ((2 * k : ℕ) : ℕ∞) < G.egirth)
    (hSlen : S₀.length = Fintype.card V - k) (hCS : CycleContainsSnake c S₀)
    (hClong : S₀.length < c.length) {a : V} (ha : a ∉ c.support) :
    ¬ SnakeWinsFrom G S₀ a :=
  fun hwin ↦ not_snakeWinsFrom_of_longer_cycle_aux hk hgirth (hSlen ▸ hClong) hwin hCS hSlen ha

/-- **Corollary 4.6 (`cor: longer cycle lose three`)**: if `G.egirth > 6`, snake `S` has length
`|V| - 3`, and a cycle `c` of length `|V| - 1` or `|V| - 2` contains `S`, then there exists an
unoccupied vertex `a` from which the snake loses. -/
theorem exists_losing_apple_of_cycle_sub_one_or_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} {S : SnakePos G}
    (hgirth : (6 : ℕ∞) < G.egirth) (hSlen : S.length = Fintype.card V - 3)
    (hCS : CycleContainsSnake c S)
    (hClen : c.length = Fintype.card V - 1 ∨ c.length = Fintype.card V - 2) :
    ∃ a : V, a ∉ S.verts ∧ ¬ SnakeWinsFrom G S a := by
  classical
  have hc_ge : 7 ≤ c.length := by
    have hlt := lt_of_lt_of_le hgirth hCS.1.egirth_le_length
    have hnat : 6 < c.length := by exact_mod_cast hlt
    omega
  have hCcard : c.support.toFinset.card = c.length := by
    obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
    have hEq : c.support.toFinset = Finset.univ.image f := by ext x; simp [hfmem x]
    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hlt : c.support.toFinset.card < (Finset.univ : Finset V).card := by
    rw [hCcard, Finset.card_univ]; omega
  obtain ⟨a, _, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have haC : a ∉ c.support := fun h ↦ haNot (List.mem_toFinset.mpr h)
  refine ⟨a, fun h ↦ haC (hCS.2.1 a h), fun hwin ↦ ?_⟩
  exact not_snakeWinsFrom_of_longer_cycle_aux (k := 3) (by omega)
    (by simpa using hgirth) (by omega) hwin hCS hSlen haC

end Papers.arxiv_2506_21281
