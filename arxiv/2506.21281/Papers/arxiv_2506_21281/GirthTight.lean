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
# Tightness of the girth bound (Section 4 & Appendix C, Part 2)

This module formalizes the tightness construction of Section 4 and Appendix C of Graafsma,
Manthey, and Skopalik, *Playing Snake on a Graph* (`arXiv:2506.21281`):

- Observation 4.13 (`obs: grid two left adjacent`): `snakeWinsFrom_of_cycle_two_left_adjacent`
- The 23-vertex non-Hamiltonian girth-6 snake-winnable graph `girthSixExample` (reconstructing
  Figure `fig: girth: partial grid win` from the exact description in Appendix C)
- `egirth_girthSixExample` / `girth_girthSixExample`: `g(G) = 6`
- Observation 4.12 (`not_isHamiltonian_girthSixExample`): `girthSixExample` is non-Hamiltonian
- Lemma 4.14 (`appendix: lemma: girth 6 winnable`): `snakeWinnable_girthSixExample`
- Tightness corollary: `exists_nonHamiltonian_girth_six_snakeWinnable`
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph

/-! ### Observation 4.13: Winning from a full `(|V| - 2)`-cycle with adjacent unoccupied pair -/

private theorem mod_shift_step' {m : ℕ} (hm : 0 < m) {a b : ℕ} (ha : a < m) (hb : b < m)
    (hne : a ≠ b) :
    (b + m - (a + 1) % m) % m + 1 = (b + m - a) % m := by
  by_cases ha1 : a + 1 < m
  · rw [Nat.mod_eq_of_lt ha1]
    by_cases hba : a < b
    · have h1 : (b + m - (a + 1)) % m = b - (a + 1) := by
        have : b + m - (a + 1) = (b - (a + 1)) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (b + m - a) % m = b - a := by
        have : b + m - a = (b - a) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · have ham : a + 1 = m := by omega
    rw [ham, Nat.mod_self]
    have h1 : (b + m - 0) % m = b := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    have h2 : (b + m - a) % m = b + 1 := by
      have : b + m - a = b + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem eq_of_mod_sub_eq_zero {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h0 : (b + m - a) % m = 0) : a = b := by
  by_cases hle : a ≤ b
  · have h1 : (b + m - a) % m = b - a := by
      have : b + m - a = (b - a) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
    omega

private theorem mem_cycleSnakePos_full {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (headIdx i : Fin m) :
    f i ∈ (cycleSnakePos hm f hinj hadj headIdx m (by omega) (le_refl m)).verts := by
  simp only [cycleSnakePos_verts, List.mem_map, List.mem_range]
  refine ⟨(headIdx.val + m - i.val) % m, Nat.mod_lt _ (by omega), ?_⟩
  congr 1; ext; dsimp
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
  by_cases hle : i.val ≤ headIdx.val
  · have h1 : (headIdx.val + m - i.val) % m = headIdx.val - i.val := by
      have : headIdx.val + m - i.val = (headIdx.val - i.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : headIdx.val + m - (headIdx.val - i.val) = i.val + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have h1 : (headIdx.val + m - i.val) % m = headIdx.val + m - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : headIdx.val + m - (headIdx.val + m - i.val) = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

/-- **Observation 4.13 (`obs: grid two left adjacent`)**: if the snake has length `|V| - 2 ≥ 3`
covering an entire cycle `f : Fin (|V| - 2) → V`, and the two unoccupied vertices `u ≠ v` are
adjacent to each other and each has a neighbor on the cycle, then the snake wins from any
unoccupied apple `a`. -/
theorem snakeWinsFrom_of_cycle_two_left_adjacent {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : 3 ≤ m) (hmcard : m + 2 = Fintype.card V)
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin m) {u v : V} (huv : u ≠ v) (huv_adj : G.Adj u v)
    (hu_not : ∀ i : Fin m, f i ≠ u) (hv_not : ∀ i : Fin m, f i ≠ v)
    {iu iv : Fin m} (hu_nb : G.Adj (f iu) u) (hv_nb : G.Adj (f iv) v)
    {a : V} (ha : a ∉ (cycleSnakePos hm f hinj hadj headIdx m (by omega) (le_refl m)).verts) :
    SnakeWinsFrom G (cycleSnakePos hm f hinj hadj headIdx m (by omega) (le_refl m)) a := by
  classical
  have hcov : ∀ w : V, w = u ∨ w = v ∨ ∃ i : Fin m, f i = w := by
    intro w
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hwu, hwv, hwf⟩
    have hsub : insert w (insert u (insert v (Finset.univ.image f))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    have hv_notImg : v ∉ Finset.univ.image f := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hv_not
    have hu_notImg : u ∉ insert v (Finset.univ.image f) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨huv, hu_not⟩
    have hw_notImg : w ∉ insert u (insert v (Finset.univ.image f)) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨hwu, hwv, hwf⟩
    rw [Finset.card_insert_of_notMem hw_notImg, Finset.card_insert_of_notMem hu_notImg,
      Finset.card_insert_of_notMem hv_notImg, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have ha_uv : a = u ∨ a = v := by
    rcases hcov a with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (mem_cycleSnakePos_full hm f hinj hadj headIdx i) ha
  have hwin_one : ∀ (x y : V) (_ : x ≠ y) (_ : G.Adj x y)
      (_ : ∀ i : Fin m, f i ≠ x) (_ : ∀ i : Fin m, f i ≠ y)
      (_ : ∀ w : V, w = x ∨ w = y ∨ ∃ i : Fin m, f i = w)
      (target : Fin m) (_ : G.Adj (f target) x) (hIdx : Fin m),
      SnakeWinsFrom G (cycleSnakePos hm f hinj hadj hIdx m (by omega) (le_refl m)) x := by
    intro x y _ hxy_adj hx_not _ hcov_xy target ht_adj hIdx
    have hrot : ∀ (d : ℕ) (idx : Fin m), (target.val + m - idx.val) % m = d →
        SnakeWinsFrom G (cycleSnakePos hm f hinj hadj idx m (by omega) (le_refl m)) x := by
      intro d
      induction d with
      | zero =>
        intro idx hd
        have hEq : idx = target := Fin.ext (eq_of_mod_sub_eq_zero idx.isLt target.isLt hd)
        subst hEq
        let S := cycleSnakePos hm f hinj hadj idx m (by omega) (le_refl m)
        have hxS : x ∉ S.verts := by
          simp only [S, cycleSnakePos_verts, List.mem_map, List.mem_range]
          rintro ⟨j, _, hj⟩; exact hx_not _ hj
        have hadj_x : G.Adj S.head x := by rwa [cycleSnakePos_head]
        refine SnakeWinsFrom.eat hxS hadj_x fun a' ha' ↦ ?_
        have ha'_eq : a' = y := by
          rcases hcov_xy a' with rfl | rfl | ⟨i, rfl⟩
          · exact absurd List.mem_cons_self ha'
          · rfl
          · exfalso
            apply ha'
            rw [SnakePos.eatStep_verts, List.mem_cons]
            exact Or.inr (mem_cycleSnakePos_full hm f hinj hadj idx i)
        subst ha'_eq
        have hadj_y : G.Adj (S.eatStep x hadj_x hxS).head a' := by simpa using hxy_adj
        refine SnakeWinsFrom.eat ha' hadj_y fun _ _ ↦ ?_
        exact SnakeWinsFrom.win (by simp [S, cycleSnakePos_length]; omega)
      | succ d' ihd =>
        intro idx hd
        have hne_t : idx.val ≠ target.val := by
          intro hEq
          have : (target.val + m - idx.val) % m = 0 := by
            rw [hEq, Nat.add_sub_cancel_left, Nat.mod_self]
          omega
        let nextIdx : Fin m := ⟨(idx.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        have ⟨_, hleg, hmove⟩ := cycleSnakePos_gamma hm f hinj hadj idx
        refine SnakeWinsFrom.move (hx_not nextIdx) hleg ?_
        rw [hmove hleg]
        refine ihd nextIdx ?_
        have hstep := mod_shift_step' (by omega : 0 < m) idx.isLt target.isLt hne_t
        dsimp [nextIdx]; omega
    exact hrot _ hIdx rfl
  rcases ha_uv with ha_u | ha_v
  · rw [ha_u]
    exact hwin_one u v huv huv_adj hu_not hv_not hcov iu hu_nb headIdx
  · rw [ha_v]
    exact hwin_one v u huv.symm huv_adj.symm hv_not hu_not
      (fun w ↦ by rcases hcov w with h | h | h <;> tauto) iv hv_nb headIdx

/-! ### The 23-vertex non-Hamiltonian girth-6 snake-winnable graph -/

/-- Adjacency list of the 23-vertex girth-6 tightness graph (`fig: girth: partial grid win`):
- `0..6`: top row `u₁..u₇`; `7..13`: bottom row `v₁..v₇`; rungs `0-7, 2-9, 4-11, 6-13`;
- `14,15,16`: dashed path `D₁` connecting `v₄(10) — 14 — 15 — 16 — v₆(12)`;
- `17,18,19`: dashed path `D₂` connecting `u₆(5) — 17 — 18 — 19 — v₂(8)`;
- `20,21,22`: dashed path `D₃` connecting `u₂(1) — 20 — 21 — 22 — u₄(3)`. -/
@[expose] def girthSixNb (i : Fin 23) : List (Fin 23) :=
  match i.val with
  | 0  => [1, 7]
  | 1  => [0, 2, 20]
  | 2  => [1, 3, 9]
  | 3  => [2, 4, 22]
  | 4  => [3, 5, 11]
  | 5  => [4, 6, 17]
  | 6  => [5, 13]
  | 7  => [0, 8]
  | 8  => [7, 9, 19]
  | 9  => [2, 8, 10]
  | 10 => [9, 11, 14]
  | 11 => [4, 10, 12]
  | 12 => [11, 13, 16]
  | 13 => [6, 12]
  | 14 => [10, 15]
  | 15 => [14, 16]
  | 16 => [12, 15]
  | 17 => [5, 18]
  | 18 => [17, 19]
  | 19 => [8, 18]
  | 20 => [1, 21]
  | 21 => [20, 22]
  | 22 => [3, 21]
  | _  => []

/-- The 23-vertex non-Hamiltonian girth-6 snake-winnable graph of Section 4 / Appendix C. -/
@[expose] def girthSixExample : SimpleGraph (Fin 23) where
  Adj u v := v ∈ girthSixNb u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelGirthSixExampleAdj : DecidableRel girthSixExample.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ girthSixNb u))

/-- Every cycle in `girthSixExample` has length at least `6`. -/
private theorem six_le_length_of_isCycle_girthSixExample {v : Fin 23}
    (w : girthSixExample.Walk v v) (hw : w.IsCycle) : 6 ≤ w.length := by
  have hno3 : ∀ a : Fin 23,
      ((girthSixNb a).all fun b ↦ (girthSixNb b).all fun c ↦ !(decide (a ∈ girthSixNb c))) =
        true := by decide
  have hno4 : ∀ a : Fin 23,
      ((girthSixNb a).all fun b ↦ (girthSixNb b).all fun c ↦
        (c == a) || (girthSixNb c).all fun d ↦
          (d == b) || !(decide (a ∈ girthSixNb d))) = true := by decide
  have hno5 : ∀ a : Fin 23,
      ((girthSixNb a).all fun b ↦ (girthSixNb b).all fun c ↦
        (c == a) || (girthSixNb c).all fun d ↦
          (d == b) || (d == a) || (girthSixNb d).all fun e ↦
            (e == c) || (e == b) || !(decide (a ∈ girthSixNb e))) = true := by decide
  have h3 := hw.three_le_length
  by_contra hlt
  push Not at hlt
  have hnd := hw.support_nodup
  cases w with
  | nil => simp at h3
  | @cons _ b _ hab w1 =>
    cases w1 with
    | nil => simp at h3
    | @cons _ c _ hbc w2 =>
      cases w2 with
      | nil => simp at h3
      | @cons _ d _ hcd w3 =>
        cases w3 with
        | nil =>
          have h := hno3 v
          simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact h b hab c hbc hcd
        | @cons _ e _ hde w4 =>
          cases w4 with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
            have h := hno4 v
            simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
              decide_eq_false_iff_not] at h
            rcases h b hab c hbc with hca | h4
            · exact hnd.2.1.2 hca
            · rcases h4 d hcd with hdb | hno
              · exact hnd.1.2.1 hdb.symm
              · exact hno hde
          | @cons _ f _ hef w5 =>
            cases w5 with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
              have h := hno5 v
              simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
                decide_eq_false_iff_not] at h
              rcases h b hab c hbc with hca | h4
              · exact hnd.2.1.2.2 hca
              · rcases h4 d hcd with (hdb | hda) | h5
                · exact hnd.1.2.1 hdb.symm
                · exact hnd.2.2.1.2 hda
                · rcases h5 e hde with (hec | heb) | hno
                  · exact hnd.2.1.2.1 hec.symm
                  · exact hnd.1.2.2.1 heb.symm
                  · exact hno hef
            | cons _ _ => simp only [Walk.length_cons] at hlt; omega

/-- The extended girth of `girthSixExample` equals `6`. -/
theorem egirth_girthSixExample : girthSixExample.egirth = 6 := by
  apply le_antisymm
  · let cyc : girthSixExample.Walk 2 2 :=
      Walk.cons (v := (3 : Fin 23)) (by decide)
        (Walk.cons (v := (4 : Fin 23)) (by decide)
          (Walk.cons (v := (11 : Fin 23)) (by decide)
            (Walk.cons (v := (10 : Fin 23)) (by decide)
              (Walk.cons (v := (9 : Fin 23)) (by decide)
                (Walk.cons (v := (2 : Fin 23)) (by decide) Walk.nil)))))
    have hcyc : cyc.IsCycle := ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩
    exact hcyc.egirth_le_length
  · rw [SimpleGraph.le_egirth]
    intro v w hw
    exact_mod_cast six_le_length_of_isCycle_girthSixExample w hw

/-- The girth of `girthSixExample` equals `6`. -/
theorem girth_girthSixExample : girthSixExample.girth = 6 := by
  simp [SimpleGraph.girth, egirth_girthSixExample]

/-! ### Observation 4.12: `girthSixExample` is non-Hamiltonian -/

/-- Auxiliary: every vertex of a Hamiltonian cycle is incident to exactly two edges of the cycle. -/
private theorem card_incident_edges_isHamiltonianCycle {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsHamiltonianCycle) (u : V) :
    (c.edges.toFinset.filter (fun e ↦ u ∈ e)).card = 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  have h3 : 3 ≤ c.length := hc.isCycle.three_le_length
  obtain ⟨f, hfinj, hfmem, hfedge, hfedges⟩ := isCycle_exists_cyclic_enum hc.isCycle
  have hlen : c.length = Fintype.card V :=
    (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hc).2
  have hu_sup : u ∈ c.support := by
    have hEq : c.support.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      have himg : c.support.toFinset = Finset.univ.image f := by ext x; simp [hfmem x]
      rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin, hlen]
    exact List.mem_toFinset.mp (hEq ▸ Finset.mem_univ u)
  obtain ⟨iu, hfu⟩ := (hfmem u).mp hu_sup
  let ip : Fin c.length := ⟨(iu.val + c.length - 1) % c.length, Nat.mod_lt _ (by omega)⟩
  let inx : Fin c.length := ⟨(iu.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have h1 : s(u, f inx) ∈ c.edges := by rw [← hfu]; exact hfedge iu
  have h2 : s(f ip, u) ∈ c.edges := by
    have he := hfedge ip
    have hmod : (ip.val + 1) % c.length = iu.val := by
      dsimp [ip]
      by_cases hk0 : iu.val = 0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
        have : c.length - 1 + 1 = c.length := by omega
        rw [this, Nat.mod_self]
      · have h1' : (iu.val + c.length - 1) % c.length = iu.val - 1 := by
          have : iu.val + c.length - 1 = (iu.val - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1']
        have : iu.val - 1 + 1 = iu.val := by omega
        rw [this, Nat.mod_eq_of_lt iu.isLt]
    have hEq : (⟨(ip.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) = iu :=
      Fin.ext hmod
    rwa [hEq, hfu] at he
  have hne_pn : f ip ≠ f inx := by
    intro hEq
    have hval := congrArg Fin.val (hfinj hEq)
    dsimp [ip, inx] at hval
    by_cases hk0 : iu.val = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length),
        Nat.mod_eq_of_lt (by omega : 1 < c.length)] at hval
      omega
    · have h1' : (iu.val + c.length - 1) % c.length = iu.val - 1 := by
        have : iu.val + c.length - 1 = (iu.val - 1) + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1'] at hval
      by_cases hkl : iu.val + 1 < c.length
      · rw [Nat.mod_eq_of_lt hkl] at hval; omega
      · have : iu.val + 1 = c.length := by omega
        rw [this, Nat.mod_self] at hval; omega
  have hne_e : s(u, f inx) ≠ s(f ip, u) := by
    intro hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1', _⟩ | ⟨_, h2'⟩
    · exact (G.ne_of_adj (c.adj_of_mem_edges h2)) h1'.symm
    · exact hne_pn h2'.symm
  have hset_eq : c.edges.toFinset.filter (fun e ↦ u ∈ e) = {s(u, f inx), s(f ip, u)} := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hu_e⟩
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ia, rfl⟩ := (hfmem a).mp (Walk.fst_mem_support_of_mem_edges c he)
        obtain ⟨ib, rfl⟩ := (hfmem b).mp (Walk.snd_mem_support_of_mem_edges c he)
        have hstep := hfedges ia ib he
        simp only [Sym2.mem_iff] at hu_e
        have hpred : ∀ x : Fin c.length, iu.val = (x.val + 1) % c.length → x = ip := by
          intro x hval
          ext; dsimp [ip]
          have hxlt := x.isLt
          by_cases hx1 : x.val + 1 < c.length
          · rw [Nat.mod_eq_of_lt hx1] at hval
            have : iu.val + c.length - 1 = x.val + c.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
          · have : x.val + 1 = c.length := by omega
            rw [this, Nat.mod_self] at hval
            rw [hval, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
            omega
        rcases hu_e with hua | hub
        · have hia : ia = iu := hfinj (hua.symm.trans hfu.symm)
          subst hia
          rcases hstep with hb | ha
          · left; rw [hfu, show ib = inx from Fin.ext hb]
          · right; rw [hfu, hpred ib ha, Sym2.eq_swap]
        · have hib : ib = iu := hfinj (hub.symm.trans hfu.symm)
          subst hib
          rcases hstep with hb | ha
          · right; rw [hfu, hpred ia hb]
          · left; rw [hfu, show ia = inx from Fin.ext ha, Sym2.eq_swap]
    · rintro (rfl | rfl)
      · exact ⟨h1, by simp⟩
      · exact ⟨h2, by simp⟩
  rw [hset_eq, Finset.card_pair hne_e]

private theorem mem_edges_of_two_neighbors_isHamiltonianCycle {V : Type*} [Finite V]
    [DecidableEq V] {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsHamiltonianCycle)
    {u x y : V} (hxy : x ≠ y) (hnb : ∀ w, G.Adj u w → w = x ∨ w = y) :
    s(u, x) ∈ c.edges ∧ s(u, y) ∈ c.edges := by
  have hsub : c.edges.toFinset.filter (fun e ↦ u ∈ e) ⊆ {s(u, x), s(u, y)} := by
    intro e he
    simp only [Finset.mem_filter, List.mem_toFinset] at he
    rcases he with ⟨he_mem, hu_e⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hu_e
      have hadj := c.adj_of_mem_edges he_mem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hu_e with rfl | rfl
      · rcases hnb b hadj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hnb a hadj.symm with rfl | rfl
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr Sym2.eq_swap
  have hne : s(u, x) ≠ s(u, y) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h1⟩ | ⟨h1, h2⟩
    · exact hxy h1
    · exact hxy (h2.trans h1)
  have hcard := card_incident_edges_isHamiltonianCycle hc u
  have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard])
  have hx : s(u, x) ∈ c.edges.toFinset.filter (fun e ↦ u ∈ e) := by rw [hEq]; simp
  have hy : s(u, y) ∈ c.edges.toFinset.filter (fun e ↦ u ∈ e) := by rw [hEq]; simp
  exact ⟨List.mem_toFinset.mp (Finset.mem_filter.mp hx).1,
    List.mem_toFinset.mp (Finset.mem_filter.mp hy).1⟩

private theorem notMem_edges_of_two_incident {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsHamiltonianCycle)
    {u x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : s(u, x) ∈ c.edges) (hy : s(u, y) ∈ c.edges) : s(u, z) ∉ c.edges := by
  intro hz
  have hsub : ({s(u, x), s(u, y), s(u, z)} : Finset (Sym2 V)) ⊆
      c.edges.toFinset.filter (fun e ↦ u ∈ e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_filter, List.mem_toFinset]
    rcases he with rfl | rfl | rfl
    · exact ⟨hx, by simp⟩
    · exact ⟨hy, by simp⟩
    · exact ⟨hz, by simp⟩
  have hne : ∀ a b : V, a ≠ b → G.Adj u a → s(u, a) ≠ s(u, b) := by
    intro a b hab hua hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨_, h⟩
    · exact hab h
    · exact (G.ne_of_adj hua) h.symm
  have hcard3 : ({s(u, x), s(u, y), s(u, z)} : Finset (Sym2 V)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hne y z hyz (c.adj_of_mem_edges hy)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne x y hxy (c.adj_of_mem_edges hx), hne x z hxz (c.adj_of_mem_edges hx)⟩
  have hle := Finset.card_le_card hsub
  rw [hcard3, card_incident_edges_isHamiltonianCycle hc u] at hle
  omega

private theorem mem_edges_of_excluded_third_neighbor {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsHamiltonianCycle)
    {u x y z : V} (hxy : x ≠ y)
    (hnb : ∀ w, G.Adj u w → w = x ∨ w = y ∨ w = z) (hz : s(u, z) ∉ c.edges) :
    s(u, x) ∈ c.edges ∧ s(u, y) ∈ c.edges := by
  have hsub : c.edges.toFinset.filter (fun e ↦ u ∈ e) ⊆ {s(u, x), s(u, y)} := by
    intro e he
    simp only [Finset.mem_filter, List.mem_toFinset] at he
    rcases he with ⟨he_mem, hu_e⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hu_e
      have hadj := c.adj_of_mem_edges he_mem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hu_e with rfl | rfl
      · rcases hnb b hadj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd he_mem hz
      · rcases hnb a hadj.symm with rfl | rfl | rfl
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr Sym2.eq_swap
        · exact absurd (by rwa [Sym2.eq_swap] at he_mem) hz
  have hne : s(u, x) ≠ s(u, y) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h1⟩ | ⟨h1, h2⟩
    · exact hxy h1
    · exact hxy (h2.trans h1)
  have hcard := card_incident_edges_isHamiltonianCycle hc u
  have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard])
  have hx : s(u, x) ∈ c.edges.toFinset.filter (fun e ↦ u ∈ e) := by rw [hEq]; simp
  have hy : s(u, y) ∈ c.edges.toFinset.filter (fun e ↦ u ∈ e) := by rw [hEq]; simp
  exact ⟨List.mem_toFinset.mp (Finset.mem_filter.mp hx).1,
    List.mem_toFinset.mp (Finset.mem_filter.mp hy).1⟩

/-- **Observation 4.12**: `girthSixExample` is not Hamiltonian. -/
theorem not_isHamiltonian_girthSixExample : ¬ girthSixExample.IsHamiltonian := by
  intro hham
  obtain ⟨v₀, c, hc⟩ := hham (by decide)
  have h0 : s((0 : Fin 23), 1) ∈ c.edges ∧ s((0 : Fin 23), 7) ∈ c.edges :=
    mem_edges_of_two_neighbors_isHamiltonianCycle hc (by decide) (by decide)
  have h20 : s((20 : Fin 23), 1) ∈ c.edges ∧ s((20 : Fin 23), 21) ∈ c.edges :=
    mem_edges_of_two_neighbors_isHamiltonianCycle hc (by decide) (by decide)
  have h22 : s((22 : Fin 23), 3) ∈ c.edges ∧ s((22 : Fin 23), 21) ∈ c.edges :=
    mem_edges_of_two_neighbors_isHamiltonianCycle hc (by decide) (by decide)
  have h6 : s((6 : Fin 23), 5) ∈ c.edges ∧ s((6 : Fin 23), 13) ∈ c.edges :=
    mem_edges_of_two_neighbors_isHamiltonianCycle hc (by decide) (by decide)
  have h17 : s((17 : Fin 23), 5) ∈ c.edges ∧ s((17 : Fin 23), 18) ∈ c.edges :=
    mem_edges_of_two_neighbors_isHamiltonianCycle hc (by decide) (by decide)
  have hnot12 : s((1 : Fin 23), 2) ∉ c.edges :=
    notMem_edges_of_two_incident hc (u := 1) (x := 0) (y := 20) (z := 2)
      (by decide) (by decide) (by decide)
      (by rw [Sym2.eq_swap]; exact h0.1) (by rw [Sym2.eq_swap]; exact h20.1)
  have hnot54 : s((5 : Fin 23), 4) ∉ c.edges :=
    notMem_edges_of_two_incident hc (u := 5) (x := 6) (y := 17) (z := 4)
      (by decide) (by decide) (by decide)
      (by rw [Sym2.eq_swap]; exact h6.1) (by rw [Sym2.eq_swap]; exact h17.1)
  have h2_3 : s((2 : Fin 23), 3) ∈ c.edges :=
    (mem_edges_of_excluded_third_neighbor hc (u := 2) (x := 3) (y := 9) (z := 1)
      (by decide) (by decide) (by rw [Sym2.eq_swap]; exact hnot12)).1
  have h4_3 : s((4 : Fin 23), 3) ∈ c.edges :=
    (mem_edges_of_excluded_third_neighbor hc (u := 4) (x := 3) (y := 11) (z := 5)
      (by decide) (by decide) (by rw [Sym2.eq_swap]; exact hnot54)).1
  exact notMem_edges_of_two_incident hc (u := 3) (x := 22) (y := 2) (z := 4)
    (by decide) (by decide) (by decide)
    (by rw [Sym2.eq_swap]; exact h22.1) (by rw [Sym2.eq_swap]; exact h2_3)
    (by rw [Sym2.eq_swap]; exact h4_3)

/-! ### Lemma 4.14: `girthSixExample` is snake-winnable -/

private def cycVerts (b : Bool) (i : Fin 21) : Fin 23 :=
  match i.val with
  | 0  => 3
  | 1  => if b then 4 else 2
  | 2  => if b then 11 else 9
  | 3  => 10
  | 4  => 14
  | 5  => 15
  | 6  => 16
  | 7  => 12
  | 8  => 13
  | 9  => 6
  | 10 => 5
  | 11 => 17
  | 12 => 18
  | 13 => 19
  | 14 => 8
  | 15 => 7
  | 16 => 0
  | 17 => 1
  | 18 => 20
  | 19 => 21
  | _  => 22

private def cycC3Verts (i : Fin 21) : Fin 23 :=
  match i.val with
  | 0  => 4
  | 1  => 5
  | 2  => 17
  | 3  => 18
  | 4  => 19
  | 5  => 8
  | 6  => 7
  | 7  => 0
  | 8  => 1
  | 9  => 20
  | 10 => 21
  | 11 => 22
  | 12 => 3
  | 13 => 2
  | 14 => 9
  | 15 => 10
  | 16 => 14
  | 17 => 15
  | 18 => 16
  | 19 => 12
  | _  => 11

private def cycC4Verts (i : Fin 21) : Fin 23 :=
  match i.val with
  | 0  => 2
  | 1  => 1
  | 2  => 20
  | 3  => 21
  | 4  => 22
  | 5  => 3
  | 6  => 4
  | 7  => 11
  | 8  => 10
  | 9  => 14
  | 10 => 15
  | 11 => 16
  | 12 => 12
  | 13 => 13
  | 14 => 6
  | 15 => 5
  | 16 => 17
  | 17 => 18
  | 18 => 19
  | 19 => 8
  | _  => 9

private theorem cyc21_next_notMem (f : Fin 21 → Fin 23) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin 21,
      girthSixExample.Adj (f i) (f ⟨(i.val + 1) % 21, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin 21) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ < 21) :
    f ⟨(headIdx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩ ∉
      (cycleSnakePos (by omega : 3 ≤ 21) f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).verts := by
  simp only [cycleSnakePos_verts, List.mem_map, List.mem_range]
  rintro ⟨j, hj, hEq⟩
  have hfin := congrArg Fin.val (hinj hEq)
  dsimp at hfin
  rw [Nat.mod_eq_of_lt (by omega : j < 21)] at hfin
  omega

private theorem cyc21_moveStep_next (f : Fin 21 → Fin 23) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin 21,
      girthSixExample.Adj (f i) (f ⟨(i.val + 1) % 21, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin 21) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ < 21)
    (hleg : (cycleSnakePos (by omega : 3 ≤ 21) f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).LegalMove
      (f ⟨(headIdx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩)) :
    (cycleSnakePos (by omega : 3 ≤ 21) f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).moveStep
      (f ⟨(headIdx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩) hleg =
      cycleSnakePos (by omega : 3 ≤ 21) f hinj hadj
        ⟨(headIdx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩ ℓ hℓ1 (le_of_lt hℓm) := by
  apply SnakePos.ext
  simp only [SnakePos.moveStep_verts, cycleSnakePos_verts]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0) with ⟨k, hk⟩
  have hdl : (List.range ℓ).dropLast = List.range k := by
    rw [hk, List.range_succ, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]
  have hr : List.range ℓ = 0 :: (List.range k).map Nat.succ := by
    rw [hk, List.range_succ_eq_map]
  rw [← List.map_dropLast, hdl]
  conv_rhs => rw [hr, List.map_cons, List.map_map]
  congr 1
  · congr 1; ext; simp
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    congr 1; ext; dsimp
    rw [Nat.mod_eq_of_lt (by omega : j < 21), Nat.mod_eq_of_lt (by omega : j + 1 < 21)]
    omega

private theorem cyc21_eatStep_next (f : Fin 21 → Fin 23) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin 21,
      girthSixExample.Adj (f i) (f ⟨(i.val + 1) % 21, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin 21) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ < 21)
    (hadj' : girthSixExample.Adj
      (cycleSnakePos (by omega : 3 ≤ 21) f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).head
      (f ⟨(headIdx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩))
    (hnot : f ⟨(headIdx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩ ∉
      (cycleSnakePos (by omega : 3 ≤ 21) f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).verts) :
    (cycleSnakePos (by omega : 3 ≤ 21) f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).eatStep
      (f ⟨(headIdx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩) hadj' hnot =
      cycleSnakePos (by omega : 3 ≤ 21) f hinj hadj
        ⟨(headIdx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩ (ℓ + 1) (by omega) (by omega) := by
  apply SnakePos.ext
  simp only [SnakePos.eatStep_verts, cycleSnakePos_verts]
  have hr : List.range (ℓ + 1) = 0 :: (List.range ℓ).map Nat.succ :=
    List.range_succ_eq_map (n := ℓ)
  conv_rhs => rw [hr, List.map_cons, List.map_map]
  congr 1
  · congr 1; ext; simp
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    congr 1; ext; dsimp
    rw [Nat.mod_eq_of_lt (by omega : j < 21), Nat.mod_eq_of_lt (by omega : j + 1 < 21)]
    omega

/-- **Lemma 4.14 (`appendix: lemma: girth 6 winnable`)**: `girthSixExample` is snake-winnable. -/
theorem snakeWinnable_girthSixExample : SnakeWinnable girthSixExample := by
  have hm : 3 ≤ 21 := by omega
  have hfinj : ∀ b : Bool, Function.Injective (cycVerts b) := fun b ↦ by cases b <;> decide
  have hfadj : ∀ (b : Bool) (i : Fin 21),
      girthSixExample.Adj (cycVerts b i)
        (cycVerts b ⟨(i.val + 1) % 21, Nat.mod_lt _ (by omega)⟩) := fun b ↦ by cases b <;> decide
  have hc3_inj : Function.Injective cycC3Verts := by decide
  have hc3_adj : ∀ i : Fin 21,
      girthSixExample.Adj (cycC3Verts i)
        (cycC3Verts ⟨(i.val + 1) % 21, Nat.mod_lt _ (by omega)⟩) := by decide
  have hc4_inj : Function.Injective cycC4Verts := by decide
  have hc4_adj : ∀ i : Fin 21,
      girthSixExample.Adj (cycC4Verts i)
        (cycC4Verts ⟨(i.val + 1) % 21, Nat.mod_lt _ (by omega)⟩) := by decide
  have hagree : ∀ (b : Bool) (i : Fin 21), i.val ≠ 1 → i.val ≠ 2 →
      cycVerts b i = cycVerts (!b) i := by
    intro b i; cases b <;> fin_cases i <;> decide
  have hoff_false : ∀ a : Fin 23, (∀ i : Fin 21, cycVerts false i ≠ a) → a = 4 ∨ a = 11 := by
    decide
  have hoff_true : ∀ a : Fin 23, (∀ i : Fin 21, cycVerts true i ≠ a) → a = 2 ∨ a = 9 := by
    decide
  have hon_swap : ∀ (b : Bool) (a : Fin 23),
      (∀ i : Fin 21, cycVerts b i ≠ a) → ∃ tgt : Fin 21, cycVerts (!b) tgt = a := by decide
  have hwin21_C : ∀ (b : Bool) (hIdx : Fin 21) (a : Fin 23),
      a ∉ (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx 21
        (by omega) (le_refl 21)).verts →
      SnakeWinsFrom girthSixExample
        (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx 21 (by omega) (le_refl 21)) a := by
    intro b hIdx a ha
    cases b
    · exact snakeWinsFrom_of_cycle_two_left_adjacent hm (by decide) (cycVerts false)
        (hfinj false) (hfadj false) hIdx (u := 4) (v := 11) (by decide) (by decide)
        (by decide) (by decide) (iu := 0) (iv := 3) (by decide) (by decide) ha
    · exact snakeWinsFrom_of_cycle_two_left_adjacent hm (by decide) (cycVerts true)
        (hfinj true) (hfadj true) hIdx (u := 2) (v := 9) (by decide) (by decide)
        (by decide) (by decide) (iu := 0) (iv := 3) (by decide) (by decide) ha
  have hwin21_C3 : ∀ (hIdx : Fin 21) (a : Fin 23),
      a ∉ (cycleSnakePos hm cycC3Verts hc3_inj hc3_adj hIdx 21 (by omega) (le_refl 21)).verts →
      SnakeWinsFrom girthSixExample
        (cycleSnakePos hm cycC3Verts hc3_inj hc3_adj hIdx 21 (by omega) (le_refl 21)) a :=
    fun hIdx _ ha ↦ snakeWinsFrom_of_cycle_two_left_adjacent hm (by decide) cycC3Verts
      hc3_inj hc3_adj hIdx (u := 6) (v := 13) (by decide) (by decide)
      (by decide) (by decide) (iu := 1) (iv := 19) (by decide) (by decide) ha
  have hwin21_C4 : ∀ (hIdx : Fin 21) (a : Fin 23),
      a ∉ (cycleSnakePos hm cycC4Verts hc4_inj hc4_adj hIdx 21 (by omega) (le_refl 21)).verts →
      SnakeWinsFrom girthSixExample
        (cycleSnakePos hm cycC4Verts hc4_inj hc4_adj hIdx 21 (by omega) (le_refl 21)) a :=
    fun hIdx _ ha ↦ snakeWinsFrom_of_cycle_two_left_adjacent hm (by decide) cycC4Verts
      hc4_inj hc4_adj hIdx (u := 0) (v := 7) (by decide) (by decide)
      (by decide) (by decide) (iu := 1) (iv := 19) (by decide) (by decide) ha
  have hrot_off : ∀ (b : Bool) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ < 21)
      (a : Fin 23) (_ : ∀ i : Fin 21, cycVerts b i ≠ a) (tgt : Fin 21),
      SnakeWinsFrom girthSixExample
        (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) tgt ℓ hℓ1 (le_of_lt hℓm)) a →
      ∀ (hIdx : Fin 21),
        SnakeWinsFrom girthSixExample
          (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx ℓ hℓ1 (le_of_lt hℓm)) a := by
    intro b ℓ hℓ1 hℓm a ha_off tgt htgt hIdx
    have hloop : ∀ (d : ℕ) (idx : Fin 21), (tgt.val + 21 - idx.val) % 21 = d →
        SnakeWinsFrom girthSixExample
          (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 (le_of_lt hℓm)) a := by
      intro d
      induction d with
      | zero =>
        intro idx hd
        have hEq : idx = tgt := Fin.ext (eq_of_mod_sub_eq_zero idx.isLt tgt.isLt hd)
        rwa [hEq]
      | succ d' ihd =>
        intro idx hd
        have hne_t : idx.val ≠ tgt.val := by
          intro hEq
          have : (tgt.val + 21 - idx.val) % 21 = 0 := by
            rw [hEq, Nat.add_sub_cancel_left, Nat.mod_self]
          omega
        let nextIdx : Fin 21 := ⟨(idx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩
        have hnot := cyc21_next_notMem (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 hℓm
        have hleg : (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1
            (le_of_lt hℓm)).LegalMove (cycVerts b nextIdx) :=
          ⟨by rw [cycleSnakePos_head]; exact hfadj b idx, Or.inl hnot⟩
        refine SnakeWinsFrom.move (ha_off nextIdx) hleg ?_
        rw [cyc21_moveStep_next (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 hℓm hleg]
        refine ihd nextIdx ?_
        have hstep := mod_shift_step' (by omega : 0 < 21) idx.isLt tgt.isLt hne_t
        dsimp [nextIdx]; omega
    exact hloop _ hIdx rfl
  have hwalk_on : ∀ (b : Bool) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ < 21) (tgt : Fin 21),
      (∀ a' ∉ (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) tgt (ℓ + 1)
          (by omega) (by omega)).verts,
        SnakeWinsFrom girthSixExample
          (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) tgt (ℓ + 1)
            (by omega) (by omega)) a') →
      ∀ (hIdx : Fin 21),
        cycVerts b tgt ∉
          (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx ℓ hℓ1 (le_of_lt hℓm)).verts →
        SnakeWinsFrom girthSixExample
          (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx ℓ hℓ1 (le_of_lt hℓm))
          (cycVerts b tgt) := by
    intro b ℓ hℓ1 hℓm tgt hafter hIdx ha'
    have hloop : ∀ (d : ℕ) (idx : Fin 21), (tgt.val + 21 - idx.val) % 21 = d →
        cycVerts b tgt ∉
          (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 (le_of_lt hℓm)).verts →
        SnakeWinsFrom girthSixExample
          (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 (le_of_lt hℓm))
          (cycVerts b tgt) := by
      intro d
      induction d with
      | zero =>
        intro idx hd ha''
        have hEq : idx = tgt := Fin.ext (eq_of_mod_sub_eq_zero idx.isLt tgt.isLt hd)
        subst hEq
        exfalso
        apply ha''
        have hm' := (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1
          (le_of_lt hℓm)).head_mem
        rwa [cycleSnakePos_head] at hm'
      | succ d' ihd =>
        intro idx hd ha''
        have hne_t : idx.val ≠ tgt.val := by
          intro hEq
          have : (tgt.val + 21 - idx.val) % 21 = 0 := by
            rw [hEq, Nat.add_sub_cancel_left, Nat.mod_self]
          omega
        let nextIdx : Fin 21 := ⟨(idx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩
        have hstep := mod_shift_step' (by omega : 0 < 21) idx.isLt tgt.isLt hne_t
        by_cases hd0 : d' = 0
        · have hnext_eq : nextIdx = tgt :=
            Fin.ext (eq_of_mod_sub_eq_zero nextIdx.isLt tgt.isLt (by dsimp [nextIdx]; omega))
          have hadj_eat : girthSixExample.Adj
              (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 (le_of_lt hℓm)).head
              (cycVerts b tgt) := by
            rw [cycleSnakePos_head, ← hnext_eq]; exact hfadj b idx
          refine SnakeWinsFrom.eat ha'' hadj_eat fun a' ha''' ↦ ?_
          have heat := cyc21_eatStep_next (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 hℓm
            (by rw [cycleSnakePos_head]; exact hfadj b idx)
            (cyc21_next_notMem (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 hℓm)
          have hEq : (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1
              (le_of_lt hℓm)).eatStep (cycVerts b tgt) hadj_eat ha'' =
              cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) tgt (ℓ + 1)
                (by omega) (by omega) := by
            apply SnakePos.ext
            have hv := congrArg SnakePos.verts heat
            simp only [SnakePos.eatStep_verts] at hv ⊢
            have hnext_eq' : (⟨(idx.val + 1) % 21, Nat.mod_lt _ (by omega)⟩ : Fin 21) = tgt :=
              hnext_eq
            rw [← hnext_eq']
            exact hv
          rw [hEq] at ha''' ⊢
          exact hafter a' ha'''
        · have hne_next : nextIdx ≠ tgt := by
            intro hEq
            have : (tgt.val + 21 - nextIdx.val) % 21 = 0 := by
              rw [hEq, Nat.add_sub_cancel_left, Nat.mod_self]
            dsimp [nextIdx] at this; omega
          have hnot := cyc21_next_notMem (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 hℓm
          have hleg : (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1
              (le_of_lt hℓm)).LegalMove (cycVerts b nextIdx) :=
            ⟨by rw [cycleSnakePos_head]; exact hfadj b idx, Or.inl hnot⟩
          refine SnakeWinsFrom.move (fun h ↦ hne_next (hfinj b h)) hleg ?_
          rw [cyc21_moveStep_next (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 hℓm hleg]
          refine ihd nextIdx (by dsimp [nextIdx]; omega) ?_
          intro hmem
          have hsub : (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) nextIdx ℓ hℓ1
              (le_of_lt hℓm)).verts = cycVerts b nextIdx ::
                (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1
                  (le_of_lt hℓm)).verts.dropLast := by
            rw [← cyc21_moveStep_next (cycVerts b) (hfinj b) (hfadj b) idx ℓ hℓ1 hℓm hleg]; rfl
          rw [hsub, List.mem_cons] at hmem
          rcases hmem with hEq | hmem
          · exact hne_next (hfinj b hEq.symm)
          · exact ha'' (List.dropLast_sublist _ |>.subset hmem)
    exact hloop _ hIdx rfl ha'
  -- Explicit 2-step transitions from length 20 to length 21 (`C₁ → C₃, C₂` and `C₂ → C₄, C₁`).
  have hwin20 : ∀ (b : Bool) (hIdx : Fin 21) (a : Fin 23),
      a ∉ (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx 20 (by omega) (by omega)).verts →
      SnakeWinsFrom girthSixExample
        (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx 20 (by omega) (by omega)) a := by
    intro b hIdx a ha
    by_cases hon : ∃ tgt : Fin 21, cycVerts b tgt = a
    · obtain ⟨tgt, rfl⟩ := hon
      exact hwalk_on b 20 (by omega) (by omega) tgt (hwin21_C b tgt) hIdx ha
    · have ha_off : ∀ i : Fin 21, cycVerts b i ≠ a := fun i h ↦ hon ⟨i, h⟩
      cases b
      · rcases hoff_false a ha_off with rfl | rfl
        · refine hrot_off false 20 (by omega) (by omega) 4 ha_off 7 ?_ hIdx
          let S0 := cycleSnakePos hm (cycVerts false) (hfinj false) (hfadj false) 7 20
            (by omega) (by omega)
          have hleg1 : S0.LegalMove 11 :=
            ⟨by rw [cycleSnakePos_head]; decide, Or.inl (by
              change (11 : Fin 23) ∉ List.map (fun j ↦ cycVerts false
                ⟨(7 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)
              decide)⟩
          refine SnakeWinsFrom.move (by decide : (11 : Fin 23) ≠ 4) hleg1 ?_
          have hnot4 : (4 : Fin 23) ∉ (S0.moveStep 11 hleg1).verts := by
            change (4 : Fin 23) ∉ 11 :: (List.map (fun j ↦ cycVerts false
              ⟨(7 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)).dropLast
            decide
          have hadj4 : girthSixExample.Adj (S0.moveStep 11 hleg1).head 4 := by
            rw [SnakePos.moveStep_head]; decide
          refine SnakeWinsFrom.eat hnot4 hadj4 fun a' ha' ↦ ?_
          have hEq : (S0.moveStep 11 hleg1).eatStep 4 hadj4 hnot4 =
              cycleSnakePos hm cycC3Verts hc3_inj hc3_adj 0 21 (by omega) (le_refl 21) := by
            apply SnakePos.ext
            change 4 :: 11 :: (List.map (fun j ↦ cycVerts false
              ⟨(7 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)).dropLast =
              List.map (fun j ↦ cycC3Verts
                ⟨(0 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 21)
            decide
          rw [hEq] at ha' ⊢
          exact hwin21_C3 0 a' ha'
        · refine hrot_off false 20 (by omega) (by omega) 11 ha_off 0 ?_ hIdx
          let S0 := cycleSnakePos hm (cycVerts false) (hfinj false) (hfadj false) 0 20
            (by omega) (by omega)
          have hleg1 : S0.LegalMove 4 :=
            ⟨by rw [cycleSnakePos_head]; decide, Or.inl (by
              change (4 : Fin 23) ∉ List.map (fun j ↦ cycVerts false
                ⟨(0 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)
              decide)⟩
          refine SnakeWinsFrom.move (by decide : (4 : Fin 23) ≠ 11) hleg1 ?_
          have hnot11 : (11 : Fin 23) ∉ (S0.moveStep 4 hleg1).verts := by
            change (11 : Fin 23) ∉ 4 :: (List.map (fun j ↦ cycVerts false
              ⟨(0 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)).dropLast
            decide
          have hadj11 : girthSixExample.Adj (S0.moveStep 4 hleg1).head 11 := by
            rw [SnakePos.moveStep_head]; decide
          refine SnakeWinsFrom.eat hnot11 hadj11 fun a' ha' ↦ ?_
          have hEq : (S0.moveStep 4 hleg1).eatStep 11 hadj11 hnot11 =
              cycleSnakePos hm (cycVerts true) (hfinj true) (hfadj true) 2 21
                (by omega) (le_refl 21) := by
            apply SnakePos.ext
            change 11 :: 4 :: (List.map (fun j ↦ cycVerts false
              ⟨(0 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)).dropLast =
              List.map (fun j ↦ cycVerts true
                ⟨(2 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 21)
            decide
          rw [hEq] at ha' ⊢
          exact hwin21_C true 2 a' ha'
      · rcases hoff_true a ha_off with rfl | rfl
        · refine hrot_off true 20 (by omega) (by omega) 2 ha_off 14 ?_ hIdx
          let S0 := cycleSnakePos hm (cycVerts true) (hfinj true) (hfadj true) 14 20
            (by omega) (by omega)
          have hleg1 : S0.LegalMove 9 :=
            ⟨by rw [cycleSnakePos_head]; decide, Or.inl (by
              change (9 : Fin 23) ∉ List.map (fun j ↦ cycVerts true
                ⟨(14 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)
              decide)⟩
          refine SnakeWinsFrom.move (by decide : (9 : Fin 23) ≠ 2) hleg1 ?_
          have hnot2 : (2 : Fin 23) ∉ (S0.moveStep 9 hleg1).verts := by
            change (2 : Fin 23) ∉ 9 :: (List.map (fun j ↦ cycVerts true
              ⟨(14 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)).dropLast
            decide
          have hadj2 : girthSixExample.Adj (S0.moveStep 9 hleg1).head 2 := by
            rw [SnakePos.moveStep_head]; decide
          refine SnakeWinsFrom.eat hnot2 hadj2 fun a' ha' ↦ ?_
          have hEq : (S0.moveStep 9 hleg1).eatStep 2 hadj2 hnot2 =
              cycleSnakePos hm cycC4Verts hc4_inj hc4_adj 0 21 (by omega) (le_refl 21) := by
            apply SnakePos.ext
            change 2 :: 9 :: (List.map (fun j ↦ cycVerts true
              ⟨(14 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)).dropLast =
              List.map (fun j ↦ cycC4Verts
                ⟨(0 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 21)
            decide
          rw [hEq] at ha' ⊢
          exact hwin21_C4 0 a' ha'
        · refine hrot_off true 20 (by omega) (by omega) 9 ha_off 0 ?_ hIdx
          let S0 := cycleSnakePos hm (cycVerts true) (hfinj true) (hfadj true) 0 20
            (by omega) (by omega)
          have hleg1 : S0.LegalMove 2 :=
            ⟨by rw [cycleSnakePos_head]; decide, Or.inl (by
              change (2 : Fin 23) ∉ List.map (fun j ↦ cycVerts true
                ⟨(0 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)
              decide)⟩
          refine SnakeWinsFrom.move (by decide : (2 : Fin 23) ≠ 9) hleg1 ?_
          have hnot9 : (9 : Fin 23) ∉ (S0.moveStep 2 hleg1).verts := by
            change (9 : Fin 23) ∉ 2 :: (List.map (fun j ↦ cycVerts true
              ⟨(0 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)).dropLast
            decide
          have hadj9 : girthSixExample.Adj (S0.moveStep 2 hleg1).head 9 := by
            rw [SnakePos.moveStep_head]; decide
          refine SnakeWinsFrom.eat hnot9 hadj9 fun a' ha' ↦ ?_
          have hEq : (S0.moveStep 2 hleg1).eatStep 9 hadj9 hnot9 =
              cycleSnakePos hm (cycVerts false) (hfinj false) (hfadj false) 2 21
                (by omega) (le_refl 21) := by
            apply SnakePos.ext
            change 9 :: 2 :: (List.map (fun j ↦ cycVerts true
              ⟨(0 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 20)).dropLast =
              List.map (fun j ↦ cycVerts false
                ⟨(2 + 21 - j % 21) % 21, Nat.mod_lt _ (by omega)⟩) (List.range 21)
            decide
          rw [hEq] at ha' ⊢
          exact hwin21_C false 2 a' ha'
  have hmain : ∀ (rem : ℕ) (b : Bool) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ20 : ℓ ≤ 20),
      20 - ℓ = rem →
      ∀ (hIdx : Fin 21) (a : Fin 23),
        a ∉ (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx ℓ hℓ1 (by omega)).verts →
        SnakeWinsFrom girthSixExample
          (cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) hIdx ℓ hℓ1 (by omega)) a := by
    intro rem
    induction rem with
    | zero =>
      intro b ℓ hℓ1 hℓ20 hrem hIdx a ha
      have hℓeq : ℓ = 20 := by omega
      subst hℓeq
      exact hwin20 b hIdx a ha
    | succ r ih =>
      intro b ℓ hℓ1 hℓ20 hrem hIdx a ha
      have hℓ19 : ℓ ≤ 19 := by omega
      by_cases hon : ∃ tgt : Fin 21, cycVerts b tgt = a
      · obtain ⟨tgt, rfl⟩ := hon
        exact hwalk_on b ℓ hℓ1 (by omega) tgt
          (fun a' ha' ↦ ih b (ℓ + 1) (by omega) (by omega) (by omega) tgt a' ha') hIdx ha
      · have ha_off : ∀ i : Fin 21, cycVerts b i ≠ a := fun i h ↦ hon ⟨i, h⟩
        refine hrot_off b ℓ hℓ1 (by omega) a ha_off 0 ?_ hIdx
        have hswitch : cycleSnakePos hm (cycVerts b) (hfinj b) (hfadj b) 0 ℓ hℓ1 (by omega) =
            cycleSnakePos hm (cycVerts (!b)) (hfinj (!b)) (hfadj (!b)) 0 ℓ hℓ1 (by omega) := by
          apply SnakePos.ext
          simp only [cycleSnakePos_verts]
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          refine hagree b _ ?_ ?_ <;> (dsimp; rw [Nat.mod_eq_of_lt (by omega : j < 21)]; omega)
        rw [hswitch]
        obtain ⟨tgt, rfl⟩ := hon_swap b a ha_off
        have ha_not0 : cycVerts (!b) tgt ∉
            (cycleSnakePos hm (cycVerts (!b)) (hfinj (!b)) (hfadj (!b)) 0 ℓ hℓ1
              (by omega)).verts := by
          rw [← hswitch]
          simp only [cycleSnakePos_verts, List.mem_map, List.mem_range]
          rintro ⟨j, _, hEq⟩
          exact ha_off _ hEq
        exact hwalk_on (!b) ℓ hℓ1 (by omega) tgt
          (fun a' ha' ↦ ih (!b) (ℓ + 1) (by omega) (by omega) (by omega) tgt a' ha') 0 ha_not0
  rw [snakeWinnable_iff_snakeWinsFrom]
  intro a₀ a₁ hne
  have hcov_all : ∀ v : Fin 23, (∃ i : Fin 21, cycVerts false i = v) ∨
      (∃ i : Fin 21, cycVerts true i = v) := by decide
  rcases hcov_all a₀ with ⟨i₀, hi₀⟩ | ⟨i₀, hi₀⟩
  · have hsingle : SnakePos.singleton girthSixExample a₀ =
        cycleSnakePos hm (cycVerts false) (hfinj false) (hfadj false) i₀ 1
          (le_refl 1) (by omega) := by
      rw [cycleSnakePos_one, hi₀]
    rw [hsingle]
    refine hmain 19 false 1 (le_refl 1) (by omega) rfl i₀ a₁ ?_
    rw [← hsingle, SnakePos.singleton_verts, List.mem_singleton]
    exact hne
  · have hsingle : SnakePos.singleton girthSixExample a₀ =
        cycleSnakePos hm (cycVerts true) (hfinj true) (hfadj true) i₀ 1
          (le_refl 1) (by omega) := by
      rw [cycleSnakePos_one, hi₀]
    rw [hsingle]
    refine hmain 19 true 1 (le_refl 1) (by omega) rfl i₀ a₁ ?_
    rw [← hsingle, SnakePos.singleton_verts, List.mem_singleton]
    exact hne

/-- **Tightness of Theorem 4.9**: there exists a finite non-Hamiltonian graph of girth `6`
(`egirth = 6` and `girth = 6`) that is snake-winnable. -/
theorem exists_nonHamiltonian_girth_six_snakeWinnable :
    ∃ G : SimpleGraph (Fin 23), ¬ G.IsHamiltonian ∧ G.egirth = 6 ∧ G.girth = 6 ∧
      SnakeWinnable G :=
  ⟨girthSixExample, not_isHamiltonian_girthSixExample, egirth_girthSixExample,
    girth_girthSixExample, snakeWinnable_girthSixExample⟩

end Papers.arxiv_2506_21281
