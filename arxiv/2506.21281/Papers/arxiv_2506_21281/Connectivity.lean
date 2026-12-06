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

public import Papers.arxiv_2506_21281.ConnectivityWin
import Mathlib.Tactic.Linarith

/-!
# Characterization of snake-winnable graphs with vertex-connectivity 1 (Section 5 & Appendix D)

This module completes the proof of Theorem 5.8 (`thm: 1c`) from Graafsma, Manthey, and Skopalik,
*Playing Snake on a Graph* (`arXiv:2506.21281`):

- Lemma 5.4 (`lemma: too long 1c`): `not_snakeWinsFrom_of_head_in_comp_length_ge`.
- Lemma 5.5 (`lemma: too long apple 1c`): `not_snakeWinsFrom_of_head_apple_in_comp`.
- Lemma 5.6 (`lemma: 1c diff size`): `not_snakeWinnable_of_comp_card_ne`.
- Observation 5.11 (`obs: after beta`): `exists_unocc_adj_tail_after_beta`.
- Lemma 5.12 (`lemma: not comp after beta`): `headGraph_ne_top_after_beta`.
- Corollary 5.13 (`cor: not comp after beta alpha`): `headGraph_ne_top_after_beta_alpha`.
- Definition 5.14 (`circumference`): `circumference`.
- Lemma 5.15 (`lemma: longer than circ`): `exists_losing_apple_of_length_gt_circumference`.
- Lemma 5.7 (`lemma: 1c not comp`): `not_snakeWinnable_of_not_both_complete`.
- Theorem 5.8 (`thm: 1c`): `snakeWinnable_iff_of_vertexConnectivity_one`.
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph

/-! ### Lemmas 5.4, 5.5, and 5.6 -/

/-- Auxiliary: if `S.length < |V|` and `SnakeWinsFrom G S a`, the snake must eventually perform
an eating step on `a`, reaching a winning position of length `S.length + 1` with head `a`. -/
private theorem exists_eat_of_snakeWinsFrom {V : Type*} [Fintype V] {G : SimpleGraph V} :
    ∀ {S : SnakePos G} {a : V},
      SnakeWinsFrom G S a → S.length < Fintype.card V →
      ∃ S₁ : SnakePos G, S₁.length = S.length + 1 ∧ S₁.head = a ∧
        ∀ a' ∉ S₁.verts, SnakeWinsFrom G S₁ a' := by
  intro S a hwin
  induction hwin with
  | win hlen => intro hlt; omega
  | @eat S' a' ha' hadj' hnext _ =>
    intro _
    exact ⟨S'.eatStep a' hadj' ha', by simp, by simp, hnext⟩
  | @move S' a' w _ hleg _ ih =>
    intro hlt
    obtain ⟨S₁, hlen1, hh1, hwin1⟩ := ih (by simpa using hlt)
    exact ⟨S₁, by simpa using hlen1, hh1, hwin1⟩

/-- Length-`L` barrier helper valid for all `1 ≤ L < |V|` (handling `L = 1` via a singleton). -/
private theorem not_snakeWinnable_of_barrier_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    {L : ℕ} (hL : 1 ≤ L) (hLcard : L < Fintype.card V)
    (hbarrier : ∀ S : SnakePos G, S.length = L → ∃ a : V, a ∉ S.verts ∧ ¬ SnakeWinsFrom G S a) :
    ¬ SnakeWinnable G := by
  by_cases hL1 : L = 1
  · subst hL1
    intro hwin
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let a₀ : V := Classical.arbitrary V
    obtain ⟨a₁, ha₁, hnot⟩ := hbarrier (SnakePos.singleton G a₀) (by simp)
    have ha1_ne : a₁ ≠ a₀ := by simpa [SnakePos.singleton_verts] using ha₁
    exact hnot ((snakeWinnable_iff_snakeWinsFrom.mp hwin) a₀ a₁ ha1_ne)
  · exact not_snakeWinnable_of_barrier (by omega) hLcard hbarrier

/-- **Lemma 5.4 (`lemma: too long 1c`)**: let `C₁ ≠ C₂` be two distinct connected components of
`G - v` with `|V(C₁)| = m`. If `S.head ∈ C₁`, `S.length ≥ m + 2`, and some vertex of `C₂` is
unoccupied, then the snake loses from `S` for every apple `a`. -/
theorem not_snakeWinsFrom_of_head_in_comp_length_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (hC : C₁ ≠ C₂) :
    ∀ {S : SnakePos G} {a : V},
      SnakeWinsFrom G S a →
      S.head ∈ compVerts G v C₁ →
      (compFinset G v C₁).card + 2 ≤ S.length →
      (∃ u ∈ compVerts G v C₂, u ∉ S.verts) →
      False := by
  classical
  intro S a hwin
  induction hwin with
  | @win S' _ hlen =>
    intro _ _ ⟨u, _, hu⟩
    exact hu (S'.mem_verts_of_length_eq_card hlen u)
  | @eat S' a' ha' hadj' _ ih =>
    intro hh hlen ⟨u, hu2, huS⟩
    -- Since `|S'| ≥ |C₁| + 2`, `S'` leaves `C₁`, so `v ∈ S'.verts`, hence `a' ≠ v` and `a' ∈ C₁`!
    have hv_in : v ∈ S'.verts := by
      have hlt : (compFinset G v C₁).card < S'.verts.toFinset.card := by
        rw [List.toFinset_card_of_nodup S'.nodup]
        change (compFinset G v C₁).card < S'.length; omega
      obtain ⟨w, hwS, hw1⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact mem_verts_cutVertex_of_leaves_comp hh (List.mem_toFinset.mp hwS)
        (fun h ↦ hw1 (mem_compFinset_iff.mpr h))
    have ha_ne_v : a' ≠ v := fun h ↦ ha' (h ▸ hv_in)
    have ha1 : a' ∈ compVerts G v C₁ := mem_compVerts_of_adj hh hadj' ha_ne_v
    have hu_not1 : u ∉ (S'.eatStep a' hadj' ha').verts := by
      simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
      exact ⟨fun h ↦ compVerts_disjoint hC ha1 (h ▸ hu2), huS⟩
    exact ih u hu_not1 (by simp [ha1]) (by simp; omega) ⟨u, hu2, hu_not1⟩
  | @move S' a' w _ hleg _ ih =>
    intro hh hlen ⟨u, hu2, huS⟩
    have hv_in : v ∈ S'.verts := by
      have hlt : (compFinset G v C₁).card < S'.verts.toFinset.card := by
        rw [List.toFinset_card_of_nodup S'.nodup]
        change (compFinset G v C₁).card < S'.length; omega
      obtain ⟨z, hzS, hz1⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact mem_verts_cutVertex_of_leaves_comp hh (List.mem_toFinset.mp hzS)
        (fun h ↦ hz1 (mem_compFinset_iff.mpr h))
    have hw_ne_v : w ≠ v := by
      intro hwv
      subst w
      rcases hleg.2 with hnot | ⟨_, htail⟩
      · exact hnot hv_in
      · have hdl_sub : S'.verts.dropLast.toFinset ⊆ compFinset G v C₁ := fun x hx ↦
          mem_compFinset_iff.mpr (mem_compVerts_dropLast_of_tail_eq (by omega) hh htail.symm x
            (List.mem_toFinset.mp hx))
        have hle := Finset.card_le_card hdl_sub
        have hnd_dl : S'.verts.dropLast.Nodup := S'.nodup.sublist (List.dropLast_sublist _)
        rw [List.toFinset_card_of_nodup hnd_dl, List.length_dropLast] at hle
        change S'.length - 1 ≤ (compFinset G v C₁).card at hle; omega
    have hw1 : w ∈ compVerts G v C₁ := mem_compVerts_of_adj hh hleg.1 hw_ne_v
    have hu_not1 : u ∉ (S'.moveStep w hleg).verts := by
      simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
      exact ⟨fun h ↦ compVerts_disjoint hC hw1 (h ▸ hu2),
        fun hm ↦ huS ((List.dropLast_sublist _).subset hm)⟩
    exact ih (by simp [hw1]) (by simp; omega) ⟨u, hu2, hu_not1⟩

/-- **Lemma 5.5 (`lemma: too long apple 1c`)**: let `C₁ ≠ C₂` be two distinct connected components
of `G - v` with `|V(C₁)| = m`. If `S.head ∈ C₁`, `S.length ≥ m + 1`, the apple `a ∈ C₁ \ S.verts`,
and some vertex of `C₂` is unoccupied, then the snake loses from `(S, a)`. -/
theorem not_snakeWinsFrom_of_head_apple_in_comp {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (hC : C₁ ≠ C₂) :
    ∀ {S : SnakePos G} {a : V},
      SnakeWinsFrom G S a →
      S.head ∈ compVerts G v C₁ →
      (compFinset G v C₁).card + 1 ≤ S.length →
      a ∈ compVerts G v C₁ → a ∉ S.verts →
      (∃ u ∈ compVerts G v C₂, u ∉ S.verts) →
      False := by
  classical
  intro S a hwin
  induction hwin with
  | @win S' _ hlen =>
    intro _ _ _ haS _
    exact haS (S'.mem_verts_of_length_eq_card hlen _)
  | @eat S' a' ha' hadj' hnext _ =>
    intro _ hlen ha1 _ ⟨u, hu2, huS⟩
    have hu_not1 : u ∉ (S'.eatStep a' hadj' ha').verts := by
      simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
      exact ⟨fun h ↦ compVerts_disjoint hC ha1 (h ▸ hu2), huS⟩
    exact not_snakeWinsFrom_of_head_in_comp_length_ge hC (hnext u hu_not1)
      (by simp [ha1]) (by simp; omega) ⟨u, hu2, hu_not1⟩
  | @move S' a' w hwa hleg _ ih =>
    intro hh hlen ha1 haS ⟨u, hu2, huS⟩
    -- Since `a' ∈ C₁ \ S'.verts`, `|S' ∩ C₁| ≤ |C₁| - 1 < |S'|`, so `v ∈ S'.verts` and `v ≠
    -- S'.tail`!
    have hv_in : v ∈ S'.verts := by
      have hlt : ((compFinset G v C₁).erase a').card < S'.verts.toFinset.card := by
        rw [Finset.card_erase_of_mem (mem_compFinset_iff.mpr ha1),
          List.toFinset_card_of_nodup S'.nodup]
        change (compFinset G v C₁).card - 1 < S'.length; omega
      obtain ⟨z, hzS, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hz1 : z ∉ compVerts G v C₁ := fun hzC ↦
        hz_not (Finset.mem_erase.mpr
          ⟨fun h ↦ haS (h ▸ List.mem_toFinset.mp hzS), mem_compFinset_iff.mpr hzC⟩)
      exact mem_verts_cutVertex_of_leaves_comp hh (List.mem_toFinset.mp hzS) hz1
    have hw_ne_v : w ≠ v := by
      intro hwv
      subst w
      rcases hleg.2 with hnot | ⟨_, htail⟩
      · exact hnot hv_in
      · have hdl_sub : S'.verts.dropLast.toFinset ⊆ (compFinset G v C₁).erase a' := by
          intro x hx
          have hxS : x ∈ S'.verts := (List.dropLast_sublist _).subset (List.mem_toFinset.mp hx)
          exact Finset.mem_erase.mpr ⟨fun h ↦ haS (h ▸ hxS), mem_compFinset_iff.mpr
            (mem_compVerts_dropLast_of_tail_eq (by omega) hh htail.symm x
              (List.mem_toFinset.mp hx))⟩
        have hle := Finset.card_le_card hdl_sub
        have hnd_dl : S'.verts.dropLast.Nodup := S'.nodup.sublist (List.dropLast_sublist _)
        rw [List.toFinset_card_of_nodup hnd_dl, List.length_dropLast,
          Finset.card_erase_of_mem (mem_compFinset_iff.mpr ha1)] at hle
        change S'.length - 1 ≤ (compFinset G v C₁).card - 1 at hle
        have := compFinset_card_pos C₁; omega
    have hw1 : w ∈ compVerts G v C₁ := mem_compVerts_of_adj hh hleg.1 hw_ne_v
    have ha_not1 : a' ∉ (S'.moveStep w hleg).verts := by
      simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
      exact ⟨hwa.symm, fun hm ↦ haS ((List.dropLast_sublist _).subset hm)⟩
    have hu_not1 : u ∉ (S'.moveStep w hleg).verts := by
      simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
      exact ⟨fun h ↦ compVerts_disjoint hC hw1 (h ▸ hu2),
        fun hm ↦ huS ((List.dropLast_sublist _).subset hm)⟩
    exact ih (by simp [hw1]) (by simp; omega) ha1 ha_not1 ⟨u, hu2, hu_not1⟩

/-- Helper: if `S` has head in `D₁`, then `|S ∩ D₂| ≤ S.length - 2` whenever `D₁ ≠ D₂`
(actually `|S ∩ D₂| + 2 ≤ S.length` if `S` meets `D₂`, and `0` otherwise). -/
private theorem card_inter_other_comp_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} {D₁ D₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (hD : D₁ ≠ D₂)
    {S : SnakePos G} (hh : S.head ∈ compVerts G v D₁) :
    (S.verts.toFinset ∩ compFinset G v D₂).card = 0 ∨
      (S.verts.toFinset ∩ compFinset G v D₂).card + 2 ≤ S.length := by
  by_cases h0 : (S.verts.toFinset ∩ compFinset G v D₂).card = 0
  · exact Or.inl h0
  · right
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    rw [Finset.mem_inter, List.mem_toFinset, mem_compFinset_iff] at hw
    have hv_in : v ∈ S.verts :=
      mem_verts_cutVertex_of_leaves_comp hh hw.1 (fun h ↦ compVerts_disjoint hD h hw.2)
    have hsub : ({S.head, v} : Finset V) ⊆ S.verts.toFinset \ compFinset G v D₂ := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr S.head_mem,
          fun h ↦ compVerts_disjoint hD hh (mem_compFinset_iff.mp h)⟩
      · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv_in,
          fun h ↦ (mem_compFinset_iff.mp h).1 rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hh.1] at hle
    have hsum := Finset.card_sdiff_add_card_inter S.verts.toFinset (compFinset G v D₂)
    rw [List.toFinset_card_of_nodup S.nodup] at hsum
    change (S.verts.toFinset \ compFinset G v D₂).card +
      (S.verts.toFinset ∩ compFinset G v D₂).card = S.length at hsum
    omega

/-- Helper: if `G` is connected and some component `C` of `G - v` has size `1`, while `|V| ≥ 3`,
then `G` has a vertex of degree 1 and is not snake-winnable. -/
private theorem not_snakeWinnable_of_comp_card_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {v : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (h1 : (compFinset G v C).card = 1) :
    ¬ SnakeWinnable G := by
  classical
  obtain ⟨x, hx⟩ := compVerts_nonempty C
  have hC_eq : compFinset G v C = {x} := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_singleton]
      by_contra hne
      have hsub : ({x, y} : Finset V) ⊆ compFinset G v C := by
        intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_compFinset_iff.mpr hx
        · exact hy
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne), h1] at hle; omega
    · rw [Finset.card_singleton, h1]
  have hnb : G.neighborFinset x = {v} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hxy
      by_contra hyv
      have hyC : y ∈ compVerts G v C := mem_compVerts_of_adj hx hxy hyv
      have hy_eq : y = x := Finset.mem_singleton.mp (hC_eq ▸ mem_compFinset_iff.mpr hyC)
      exact G.ne_of_adj hxy hy_eq.symm
    · intro hyv
      subst y
      -- Since `G` is connected and `x ≠ v`, the first edge of a walk from `x` to `v` must go to
      -- `v`!
      obtain ⟨p⟩ := hconn x v
      cases p with
      | nil => exact absurd rfl hx.1
      | @cons _ y _ hxy _ =>
        by_cases hyv : y = v
        · exact hyv ▸ hxy
        · have hyC : y ∈ compVerts G v C := mem_compVerts_of_adj hx hxy hyv
          have hy_eq : y = x := Finset.mem_singleton.mp (hC_eq ▸ mem_compFinset_iff.mpr hyC)
          exact absurd hy_eq.symm (G.ne_of_adj hxy)
  have hdeg : G.degree x = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  exact not_snakeWinnable_of_degree_one hcard hdeg

/-- **Lemma 5.6 (`lemma: 1c diff size`)**: let `G` have vertex-connectivity `1` with cut vertex
`v`. If two distinct connected components `C₁, C₂` of `G - v` have different cardinalities, then
`G` is not snake-winnable. -/
theorem not_snakeWinnable_of_comp_card_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hκ : G.vertexConnectivity = 1) {v : V}
    {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (hC : C₁ ≠ C₂)
    (hne : (compFinset G v C₁).card ≠ (compFinset G v C₂).card) :
    ¬ SnakeWinnable G := by
  classical
  have hconn := connected_of_vertexConnectivity_eq_one hκ
  -- Symmetric helper assuming `|C₁| < |C₂|`.
  have hlt_case : ∀ (D₁ D₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent),
      D₁ ≠ D₂ → (compFinset G v D₁).card < (compFinset G v D₂).card → ¬ SnakeWinnable G := by
    intro D₁ D₂ hD hlt
    have hpos1 := compFinset_card_pos D₁
    have hcardV : 1 + (compFinset G v D₁).card + (compFinset G v D₂).card ≤ Fintype.card V := by
      have hdisj : Disjoint (compFinset G v D₁) (compFinset G v D₂) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact compVerts_disjoint hD (mem_compFinset_iff.mp hx1) (mem_compFinset_iff.mp hx2)
      have hv_not : v ∉ compFinset G v D₁ ∪ compFinset G v D₂ := by
        simp only [Finset.mem_union, mem_compFinset_iff, not_or]
        exact ⟨fun h ↦ h.1 rfl, fun h ↦ h.1 rfl⟩
      have hle := Finset.card_le_univ (insert v (compFinset G v D₁ ∪ compFinset G v D₂))
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj] at hle
      omega
    by_cases hm1 : (compFinset G v D₁).card = 1
    · exact not_snakeWinnable_of_comp_card_one hconn (by omega) hm1
    · set m₁ := (compFinset G v D₁).card
      set m₂ := (compFinset G v D₂).card
      have hm1_lt_m2 : m₁ < m₂ := hlt
      have hm1_ge2 : 2 ≤ m₁ := by omega
      have hm1_cardV : 1 + m₁ + m₂ ≤ Fintype.card V := hcardV
      refine not_snakeWinnable_of_barrier_pos (L := m₁ - 1) (by omega) (by omega) ?_
      intro S hSlen
      -- Step 1: some `u₁ ∈ D₁ \ S.verts`; place apple there and grow to `S₁` of length `m₁`.
      have hlt1 : (S.verts.toFinset ∩ compFinset G v D₁).card < (compFinset G v D₁).card := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S.verts.toFinset)
          (s₂ := compFinset G v D₁))
        rw [List.toFinset_card_of_nodup S.nodup] at this
        change (S.verts.toFinset ∩ compFinset G v D₁).card ≤ S.length at this; omega
      obtain ⟨u₁, hu1_in, hu1_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
      have hu1S : u₁ ∉ S.verts := fun hm ↦
        hu1_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hu1_in⟩)
      refine ⟨u₁, hu1S, fun hwin0 ↦ ?_⟩
      obtain ⟨S₁, hS1len, _, hwin1⟩ := exists_eat_of_snakeWinsFrom hwin0 (by omega)
      -- Step 2: `S₁.length = m₁ < m₂ = |D₂|`, so `∃ u₂ ∈ D₂ \ S₁.verts`; grow to `S₂` (length `m₁ +
      -- 1`, head `u₂`).
      have hlt2 : (S₁.verts.toFinset ∩ compFinset G v D₂).card < (compFinset G v D₂).card := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S₁.verts.toFinset)
          (s₂ := compFinset G v D₂))
        rw [List.toFinset_card_of_nodup S₁.nodup] at this
        change (S₁.verts.toFinset ∩ compFinset G v D₂).card ≤ S₁.length at this; omega
      obtain ⟨u₂, hu2_in, hu2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      have hu2S1 : u₂ ∉ S₁.verts := fun hm ↦
        hu2_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hu2_in⟩)
      obtain ⟨S₂, hS2len, hS2h, hwin2⟩ := exists_eat_of_snakeWinsFrom (hwin1 u₂ hu2S1) (by omega)
      -- Step 3: `S₂.head = u₂ ∈ D₂` and `S₂.length = m₁ + 1`, so `|S₂ ∩ D₁| < m₁`; pick `v₁ ∈ D₁ \
      -- S₂.verts`!
      have hlt3 : (S₂.verts.toFinset ∩ compFinset G v D₁).card < (compFinset G v D₁).card := by
        rcases card_inter_other_comp_le hD.symm (hS2h ▸ mem_compFinset_iff.mp hu2_in) with h0 | h2
        · omega
        · omega
      obtain ⟨v₁, hv1_in, hv1_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
      have hv1S2 : v₁ ∉ S₂.verts := fun hm ↦
        hv1_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hv1_in⟩)
      obtain ⟨S₃, hS3len, hS3h, hwin3⟩ := exists_eat_of_snakeWinsFrom (hwin2 v₁ hv1S2) (by omega)
      -- Step 4: `S₃.head = v₁ ∈ D₁`, `S₃.length = m₁ + 2`, and `|S₃ ∩ D₂| < m₂`; pick `w₂ ∈ D₂ \
      -- S₃.verts`!
      have hlt4 : (S₃.verts.toFinset ∩ compFinset G v D₂).card < (compFinset G v D₂).card := by
        rcases card_inter_other_comp_le hD (hS3h ▸ mem_compFinset_iff.mp hv1_in) with h0 | h2
        · omega
        · omega
      obtain ⟨w₂, hw2_in, hw2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt4
      have hw2S3 : w₂ ∉ S₃.verts := fun hm ↦
        hw2_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hw2_in⟩)
      exact not_snakeWinsFrom_of_head_in_comp_length_ge hD (hwin3 w₂ hw2S3)
        (hS3h ▸ mem_compFinset_iff.mp hv1_in) (by omega)
        ⟨w₂, mem_compFinset_iff.mp hw2_in, hw2S3⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case C₁ C₂ hC hlt
  · exact hlt_case C₂ C₁ hC.symm hgt

/-! ### Move types `α, β, γ`, Observation 5.11, Lemma 5.12, Corollary 5.13, and Circumference -/

/-- **Observation 5.11 (`obs: after beta`)**: after a type-`β` move `S.moveStep w hleg`
(`w ∉ S.verts`, `w ≠ a`), the former tail vertex `S.tail` becomes unoccupied, is distinct from the
apple `a ∉ S.verts`, and is adjacent to the new tail `(S.moveStep w hleg).tail`. -/
theorem exists_unocc_adj_tail_after_beta {V : Type*} {G : SimpleGraph V} {S : SnakePos G}
    {a w : V} (ha : a ∉ S.verts) (hleg : S.LegalMove w) (hw : w ∉ S.verts) :
    ∃ u : V, u ∉ (S.moveStep w hleg).verts ∧ u ≠ a ∧ G.Adj (S.moveStep w hleg).tail u := by
  refine ⟨S.tail, S.tail_notMem_moveStep hleg (fun h ↦ hw (h ▸ S.tail_mem)),
    fun h ↦ ha (h ▸ S.tail_mem), ?_⟩
  by_cases h2 : 2 ≤ S.length
  · exact S.moveStep_tail_adj_tail h2 hleg
  · have h1 : S.length = 1 := by have := S.length_pos; omega
    have hht : S.head = S.tail := S.head_eq_tail_iff.mpr h1
    have hmt : (S.moveStep w hleg).tail = w := by
      have hml : (S.moveStep w hleg).length = 1 := by simp [h1]
      rw [← (S.moveStep w hleg).head_eq_tail_iff.mpr hml, SnakePos.moveStep_head]
    rw [hmt, ← hht]
    exact hleg.1.symm

/-- Auxiliary: on a non-Hamiltonian graph with `|V| ≥ 3`, if some unoccupied vertex `u ∉ S.verts`
is adjacent to `S.tail`, then `headGraph G S` cannot be complete. -/
private theorem headGraph_ne_top_of_exists_unocc_adj_tail {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hnonHam : ¬ G.IsHamiltonian)
    {S : SnakePos G} {u : V} (hu : u ∉ S.verts) (hadj : G.Adj S.tail u) :
    headGraph G S ≠ ⊤ := by
  intro hcomp
  have hcomp' := headGraph_eq_top_iff.mp hcomp
  let Rfin : Finset V := (Finset.univ \ S.verts.toFinset).erase u
  let R : List V := Rfin.toList
  have hR_nd : R.Nodup := Finset.nodup_toList Rfin
  have hR_mem : ∀ x : V, x ∈ R ↔ x ∉ S.verts ∧ x ≠ u := by
    intro x
    simp only [R, Rfin, Finset.mem_toList, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
      true_and, List.mem_toFinset, and_comm]
  have hR_len : R.length = Fintype.card V - S.length - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (by simp [hu]),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup S.nodup]
    rfl
  -- Build a simple path `pOut : G.Walk S.head u` through `S.head :: R ++ [u]`.
  let L : List V := S.head :: (R ++ [u])
  have hL_ne : L ≠ [] := List.cons_ne_nil _ _
  have hL_nd : L.Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun hm ↦ ?_, hR_nd, List.nodup_singleton u, fun x hx y hy hEq ↦ ?_⟩
    · rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with h1 | h2
      · exact ((hR_mem S.head).mp h1).1 S.head_mem
      · exact hu (h2 ▸ S.head_mem)
    · rw [List.mem_singleton] at hy; exact ((hR_mem x).mp hx).2 (hEq.trans hy)
  have hL_in_H : ∀ x ∈ L, x ∈ headGraphVerts S := by
    intro x hx
    simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with hxh | hxR | hxu
    · exact Or.inr hxh
    · exact Or.inl ((hR_mem x).mp hxR).1
    · exact Or.inl (hxu ▸ hu)
  have hL_ch : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hne : L[i]'(by omega) ≠ L[i + 1]'hi := by
      intro hEq
      have := (List.Nodup.getElem_inj_iff hL_nd).mp hEq
      omega
    exact hcomp' _ (hL_in_H _ (List.getElem_mem _)) _ (hL_in_H _ (List.getElem_mem _)) hne
  have hL_head : L.head hL_ne = S.head := rfl
  have hL_last : L.getLast hL_ne = u := by
    simp [L]
  have hbuild_path : ∀ (l : List V) (hne : l ≠ []),
      l.IsChain G.Adj → l.Nodup →
      ∃ p : G.Walk (l.head hne) (l.getLast hne), p.IsPath ∧ p.support = l := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x t ih =>
      intro _ hch hnd
      cases t with
      | nil => exact ⟨Walk.nil, Walk.IsPath.nil, rfl⟩
      | cons y t' =>
        rw [List.isChain_cons_cons] at hch
        rw [List.nodup_cons] at hnd
        obtain ⟨p, hp, hsup⟩ := ih (List.cons_ne_nil y t') hch.2 hnd.2
        refine ⟨Walk.cons hch.1 p, hp.cons (by rw [hsup]; exact hnd.1), ?_⟩
        change x :: p.support = x :: y :: t'; rw [hsup]
  obtain ⟨p0, hp0_path, hp0_sup⟩ := hbuild_path L hL_ne hL_ch hL_nd
  let pU : G.Walk S.head u := p0.copy hL_head hL_last
  have hpU_path : pU.IsPath := by simpa [pU] using hp0_path
  have hpU_sup : pU.support = L := by simpa [pU] using hp0_sup
  have hSle : S.length < Fintype.card V := by
    have hsub : insert u S.verts.toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa), List.toFinset_card_of_nodup S.nodup,
      Finset.card_univ] at hle
    change S.length + 1 ≤ Fintype.card V at hle; omega
  have hpU_len : pU.length = Fintype.card V - S.length := by
    have hsup_len := pU.length_support
    rw [hpU_sup] at hsup_len
    simp only [L, List.length_cons, List.length_append, List.length_nil, hR_len] at hsup_len
    omega
  apply hnonHam
  intro _
  by_cases hS1 : S.length = 1
  · -- `S.head = S.tail`, so `pU` + edge `u — S.head` is a Hamiltonian cycle of length `|V|`!
    have hht : S.head = S.tail := S.head_eq_tail_iff.mpr hS1
    let e1 : G.Walk S.head u := Walk.cons (hht ▸ hadj) Walk.nil
    have he1 : e1.IsPath := Walk.IsPath.mk' (by simp [e1, G.ne_of_adj (hht ▸ hadj)])
    have hcyc := isCycle_append_reverse_of_internally_disjoint he1 hpU_path (by simp [e1])
      (by omega) (fun w hw1 _ ↦ by
        simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw1; exact hw1)
    refine ⟨S.head, e1.append pU.reverse, ?_⟩
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    refine ⟨hcyc, ?_⟩
    rw [Walk.length_append, Walk.length_reverse]
    simp only [e1, Walk.length_cons, Walk.length_nil]; omega
  · -- `S.length ≥ 2`: `pU.concat hadj.symm` + `S.toWalk` gives a Hamiltonian cycle of length `|V|`!
    have hS2 : 2 ≤ S.length := by have := S.length_pos; omega
    have htail_not_pU : S.tail ∉ pU.support := by
      rw [hpU_sup]
      simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h ↦ by have := S.head_eq_tail_iff.mp h.symm; omega,
        fun h ↦ ((hR_mem S.tail).mp h).1 S.tail_mem, fun h ↦ hu (by rw [← h]; exact S.tail_mem)⟩
    let pOut : G.Walk S.head S.tail := pU.concat hadj.symm
    have hpOut_path : pOut.IsPath := hpU_path.concat htail_not_pU hadj.symm
    have hdisj : ∀ w, w ∈ S.verts → w ∈ pOut.support → w = S.head ∨ w = S.tail := by
      intro w hwS hwP
      simp only [pOut, Walk.support_concat, hpU_sup, L, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hwP
      rcases hwP with (hwh | hwR | hwu) | hwt
      · exact Or.inl hwh
      · exact absurd hwS ((hR_mem w).mp hwR).1
      · exact absurd (hwu ▸ hwS) hu
      · exact Or.inr hwt
    have hpOut_len : pOut.length = Fintype.card V - S.length + 1 := by
      simp [pOut, hpU_len]
    obtain ⟨c, hCS, hclen⟩ := exists_cycle_of_snake_and_outer_path hS2 hpOut_path
      (by omega) hdisj
    refine ⟨S.head, c, ?_⟩
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    exact ⟨hCS.1, by omega⟩

/-- **Lemma 5.12 (`lemma: not comp after beta`)**: on a non-Hamiltonian graph with `|V| ≥ 3`,
the head graph is never complete immediately after a type-`β` move. -/
theorem headGraph_ne_top_after_beta {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hnonHam : ¬ G.IsHamiltonian)
    {S : SnakePos G} {w : V} (hleg : S.LegalMove w) (hw : w ∉ S.verts) :
    headGraph G (S.moveStep w hleg) ≠ ⊤ := by
  obtain ⟨u, hu, _, hadj⟩ := exists_unocc_adj_tail_after_beta (a := w) hw hleg hw
  exact headGraph_ne_top_of_exists_unocc_adj_tail hcard hnonHam hu hadj

/-- **Corollary 5.13 (`cor: not comp after beta alpha`)**: on a non-Hamiltonian graph with
`|V| ≥ 3`, if the snake makes a type-`β` move followed immediately by a type-`α` (eating) move
on `a ∉ S.verts`, then the head graph after the type-`α` move is still not complete. -/
theorem headGraph_ne_top_after_beta_alpha {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hnonHam : ¬ G.IsHamiltonian)
    {S : SnakePos G} {a w : V} (ha : a ∉ S.verts) (hleg : S.LegalMove w) (hw : w ∉ S.verts)
    (ha' : a ∉ (S.moveStep w hleg).verts) (hadj' : G.Adj (S.moveStep w hleg).head a) :
    headGraph G ((S.moveStep w hleg).eatStep a hadj' ha') ≠ ⊤ := by
  obtain ⟨u, hu, hua, hadj_t⟩ := exists_unocc_adj_tail_after_beta ha hleg hw
  have hu' : u ∉ ((S.moveStep w hleg).eatStep a hadj' ha').verts := by
    simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]; exact ⟨hua, hu⟩
  exact headGraph_ne_top_of_exists_unocc_adj_tail hcard hnonHam hu' (by simpa using hadj_t)

/-- **Definition 5.14**: the circumference `circ(G)` of a graph `G` is the length of the
longest simple cycle in `G` (and `0` if `G` is acyclic or unbounded). -/
noncomputable def circumference {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = n}

/-- Every simple cycle in a finite graph has length at most `circumference G`. -/
theorem length_le_circumference_of_isCycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) : c.length ≤ circumference G := by
  classical
  have := Fintype.ofFinite V
  have hbdd : BddAbove {n : ℕ | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = n} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨u, p, hp, rfl⟩
    have hle := Finset.card_le_univ p.support.tail.toFinset
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support] at hle
    omega
  exact le_csSup hbdd ⟨v, c, hc, rfl⟩

/-- **Lemma 5.15 (`lemma: longer than circ`)**: if the snake has length strictly greater than
`circumference G` and its head graph `headGraph G S` is not complete, then there exists an
unoccupied apple `a ∉ S.verts` from which the snake loses. -/
theorem exists_losing_apple_of_length_gt_circumference {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : SnakePos G}
    (hlong : circumference G < S.length) (hnotcomp : headGraph G S ≠ ⊤) :
    ∃ a : V, a ∉ S.verts ∧ ¬ SnakeWinsFrom G S a := by
  classical
  -- Helper: given `headGraph G T ≠ ⊤`, pick an apple `a ∉ T.verts` non-adjacent to `T.head`
  -- whenever possible!
  have hpick : ∀ T : SnakePos G, headGraph G T ≠ ⊤ →
      ∃ a : V, a ∉ T.verts ∧ (¬ G.Adj T.head a ∨ ∀ u ∉ T.verts, G.Adj T.head u) := by
    intro T hnc
    by_cases hex : ∃ a : V, a ∉ T.verts ∧ ¬ G.Adj T.head a
    · obtain ⟨a, ha, hnadj⟩ := hex; exact ⟨a, ha, Or.inl hnadj⟩
    · push Not at hex
      -- Still must have at least one `a ∉ T.verts`, otherwise `headGraphVerts T = {T.head}` is
      -- complete!
      have hex_u : ∃ a : V, a ∉ T.verts := by
        by_contra hall
        push Not at hall
        apply hnc
        rw [headGraph_eq_top_iff]
        intro x hx y hy hne
        have hx' : x = T.head := hx.resolve_left (fun h ↦ h (hall x))
        have hy' : y = T.head := hy.resolve_left (fun h ↦ h (hall y))
        exact absurd (hx'.trans hy'.symm) hne
      obtain ⟨a, ha⟩ := hex_u
      exact ⟨a, ha, Or.inr hex⟩
  -- Handle `|V| ≤ 2` directly: `headGraph G S ≠ ⊤` forces `S.length = 1` and the unique other
  -- vertex `a ∉ S.verts` is not adjacent to `S.head`, so the snake is immediately stuck!
  by_cases hcard3 : 3 ≤ Fintype.card V
  · have hnonHam : ¬ G.IsHamiltonian := by
      intro hham
      obtain ⟨v₀, c, hc⟩ := hham (by omega)
      have hlen_V : c.length = Fintype.card V :=
        (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hc).2
      have hle_circ := length_le_circumference_of_isCycle hc.isCycle
      have := S.length_le_card
      omega
    -- Two-state losing invariant on `SnakeWinsFrom G T b`!
    have hlose : ∀ {T : SnakePos G} {b : V},
        SnakeWinsFrom G T b →
        circumference G < T.length →
        b ∉ T.verts →
        ((headGraph G T ≠ ⊤ ∧ (¬ G.Adj T.head b ∨ ∀ u ∉ T.verts, G.Adj T.head u)) ∨
          (∃ u : V, u ∉ T.verts ∧ u ≠ b ∧ G.Adj T.tail u)) →
        False := by
      intro T b hwin
      induction hwin with
      | @win T' _ hlen =>
        intro _ hb _
        exact hb (T'.mem_verts_of_length_eq_card hlen _)
      | @eat T' b' hb' hadj' _ ih =>
        intro hTlong _ hstate
        let T₁ := T'.eatStep b' hadj' hb'
        have hT1_long : circumference G < T₁.length := by simp [T₁]; omega
        have hT1_nc : headGraph G T₁ ≠ ⊤ := by
          rcases hstate with ⟨hnc, hopt⟩ | ⟨u, hu, hub, hadj_t⟩
          · have hall : ∀ u ∉ T'.verts, G.Adj T'.head u := hopt.resolve_left (not_not.mpr hadj')
            -- Extract two distinct non-adjacent vertices `x, y ∈ headGraphVerts T'`; neither is
            -- `T'.head`!
            have hnot_all : ¬ ∀ x ∈ headGraphVerts T', ∀ y ∈ headGraphVerts T',
                x ≠ y → G.Adj x y := fun h ↦ hnc (headGraph_eq_top_iff.mpr h)
            push Not at hnot_all
            obtain ⟨x, hx, y, hy, hxy, hnadj⟩ := hnot_all
            have hx_not : x ∉ T'.verts := by
              rcases hx with hx | rfl
              · exact hx
              · rcases hy with hy | rfl
                · exact absurd (hall y hy) hnadj
                · exact absurd rfl hxy
            have hy_not : y ∉ T'.verts := by
              rcases hy with hy | rfl
              · exact hy
              · exact absurd (hall x hx_not).symm hnadj
            have hx1 : x ∈ headGraphVerts T₁ := by
              by_cases hxb : x = b'
              · exact Or.inr (by simp [T₁, hxb])
              · exact Or.inl (by simp [T₁, SnakePos.eatStep_verts, hxb, hx_not])
            have hy1 : y ∈ headGraphVerts T₁ := by
              by_cases hyb : y = b'
              · exact Or.inr (by simp [T₁, hyb])
              · exact Or.inl (by simp [T₁, SnakePos.eatStep_verts, hyb, hy_not])
            intro htop
            exact hnadj (headGraph_eq_top_iff.mp htop x hx1 y hy1 hxy)
          · have hu1 : u ∉ T₁.verts := by
              simp only [T₁, SnakePos.eatStep_verts, List.mem_cons, not_or]; exact ⟨hub, hu⟩
            exact headGraph_ne_top_of_exists_unocc_adj_tail hcard3 hnonHam hu1
              (by simpa [T₁] using hadj_t)
        obtain ⟨a', ha', hopt'⟩ := hpick T₁ hT1_nc
        exact ih a' ha' hT1_long ha' (Or.inl ⟨hT1_nc, hopt'⟩)
      | @move T' b' w hwb hleg _ ih =>
        intro hTlong hb' _
        -- `w` cannot be `T'.tail` (`type-γ`), else `T'` forms a cycle of length `T'.length ≤
        -- circ(G)`!
        have hw_not : w ∉ T'.verts := by
          rcases hleg.2 with h | ⟨h3, rfl⟩
          · exact h
          · obtain ⟨c, hCS, hclen⟩ := exists_cycle_of_head_adj_tail h3 hleg.1
            have := length_le_circumference_of_isCycle hCS.1
            omega
        obtain ⟨u, hu, hub, hadj_t⟩ := exists_unocc_adj_tail_after_beta hb' hleg hw_not
        have hb1 : b' ∉ (T'.moveStep w hleg).verts := by
          simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
          exact ⟨hwb.symm, fun hm ↦ hb' ((List.dropLast_sublist _).subset hm)⟩
        exact ih (by simp; omega) hb1 (Or.inr ⟨u, hu, hub, hadj_t⟩)
    obtain ⟨a, ha, hopt⟩ := hpick S hnotcomp
    exact ⟨a, ha, fun hwin ↦ hlose hwin hlong ha (Or.inl ⟨hnotcomp, hopt⟩)⟩
  · -- `|V| ≤ 2` and `headGraph G S ≠ ⊤`: pick `a ∉ S.verts` non-adjacent to `S.head`, stuck!
    obtain ⟨a, ha, hopt⟩ := hpick S hnotcomp
    have hS1 : S.length = 1 := by
      have hpos := S.length_pos
      have hlt : S.length < Fintype.card V := by
        have hsub : insert a S.verts.toFinset ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simpa), List.toFinset_card_of_nodup S.nodup,
          Finset.card_univ] at hle
        change S.length + 1 ≤ Fintype.card V at hle; omega
      omega
    have hV2 : Fintype.card V = 2 := by
      have hsub : insert a S.verts.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simpa), List.toFinset_card_of_nodup S.nodup,
        Finset.card_univ] at hle
      change S.length + 1 ≤ Fintype.card V at hle; omega
    have hunique : ∀ z : V, z ∉ S.verts → z = a := by
      intro z hz
      by_contra hza
      have hsub : insert z (insert a S.verts.toFinset) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hza, hz]),
        Finset.card_insert_of_notMem (by simpa), List.toFinset_card_of_nodup S.nodup,
        Finset.card_univ] at hle
      change S.length + 1 + 1 ≤ Fintype.card V at hle; omega
    have hnadj : ¬ G.Adj S.head a := by
      rcases hopt with h | hall
      · exact h
      · exfalso; apply hnotcomp; rw [headGraph_eq_top_iff]
        intro x hx y hy hne
        rcases hx with hx | rfl
        · rcases hy with hy | rfl
          · exact absurd ((hunique x hx).trans (hunique y hy).symm) hne
          · exact (hall x hx).symm
        · rcases hy with hy | rfl
          · exact hall y hy
          · exact absurd rfl hne
    refine ⟨a, ha, not_snakeWinsFrom_of_stuck (by omega) ?_⟩
    intro z hz
    rcases hz.2 with hzNot | ⟨h3, _⟩
    · exact hnadj (hunique z hzNot ▸ hz.1)
    · omega

/-! ### Lemma 5.7 (`lemma: 1c not comp`) and Theorem 5.8 (`thm: 1c`) -/

/-- Auxiliary: if every connected component of `G - v` has at most `m` vertices, then
`circumference G ≤ m + 1`. -/
private theorem circumference_le_of_cutVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {m : ℕ} (hbound : ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
      (compFinset G v C).card ≤ m) :
    circumference G ≤ m + 1 := by
  classical
  unfold circumference
  apply csSup_le'
  rintro n ⟨u, c, hc, rfl⟩
  -- Every simple cycle `c` has `c.support.tail \ {v}` lying in a single component of `G - v`!
  by_cases hv : v ∈ c.support
  · let c' := c.rotate v hv
    have hc' : c'.IsCycle := hc.rotate hv
    have hc'_len : c'.length = c.length := Walk.length_rotate c v hv
    -- `c'.support.tail.dropLast` is a nonempty chain avoiding `v`!
    have hsup_len : c'.support.length = c.length + 1 := by rw [c'.length_support, hc'_len]
    have h3 : 3 ≤ c.length := hc.three_le_length
    let mid : List V := c'.support.tail.dropLast
    have hmid_len : mid.length = c.length - 1 := by
      simp only [mid, List.length_dropLast, List.length_tail, hsup_len]; omega
    have hmid_ne : mid ≠ [] := by intro h; rw [h] at hmid_len; simp at hmid_len; omega
    have hmid_nd : mid.Nodup := hc'.support_nodup.sublist (List.dropLast_sublist _)
    have hmid_ch : mid.IsChain G.Adj := by
      have hch_tail : c'.support.tail.IsChain G.Adj := by
        cases h : c'.support with
        | nil => simp
        | cons a t => have := c'.isChain_adj_support; rw [h] at this; exact this.tail
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.getElem_dropLast, List.getElem_dropLast]
      exact (List.isChain_iff_getElem.mp hch_tail) i
        (by simp only [mid, List.length_dropLast] at hi; omega)
    have hv_not_mid : v ∉ mid := by
      intro hmem
      have htail_ne : c'.support.tail ≠ [] := by
        intro h; have hlen := congrArg List.length h
        rw [List.length_tail, hsup_len, List.length_nil] at hlen; omega
      have hlast_tail : c'.support.tail.getLast htail_ne = v := by
        revert htail_ne
        cases h : c'.support with
        | nil => intro _; exact absurd h (Walk.support_ne_nil c')
        | cons a t =>
          intro hne_t
          simp only [List.tail_cons] at hne_t ⊢
          have hlast : (a :: t).getLast (List.cons_ne_nil a t) = v := by
            have := c'.getLast_support
            simpa [h] using this
          rw [List.getLast_cons hne_t] at hlast
          exact hlast
      have hEq := List.dropLast_append_getLast htail_ne
      have hnd := hc'.support_nodup
      rw [← hEq, hlast_tail, List.nodup_append] at hnd
      exact hnd.2.2 v hmem v (List.mem_singleton.mpr rfl) rfl
    have hhd_ne : mid.head hmid_ne ≠ v := fun h ↦ hv_not_mid (h ▸ List.head_mem hmid_ne)
    let C := (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨mid.head hmid_ne, hhd_ne⟩
    have hsub : mid.toFinset ⊆ compFinset G v C := fun x hx ↦
      mem_compFinset_iff.mpr (mem_compVerts_of_chain_notMem mid hmid_ne hmid_ch
        ⟨hhd_ne, rfl⟩ hv_not_mid x (List.mem_toFinset.mp hx))
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hmid_nd, hmid_len] at hle
    have := hbound C; omega
  · have hhd_ne : c.support.head (Walk.support_ne_nil c) ≠ v :=
      fun h ↦ hv (h ▸ List.head_mem _)
    let C := (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨_, hhd_ne⟩
    have hsub : c.support.tail.toFinset ⊆ compFinset G v C := fun x hx ↦
      mem_compFinset_iff.mpr (mem_compVerts_of_chain_notMem c.support (Walk.support_ne_nil c)
        c.isChain_adj_support ⟨hhd_ne, rfl⟩ hv x (List.mem_of_mem_tail (List.mem_toFinset.mp hx)))
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support] at hle
    have := hbound C; omega

/-- **Lemma 5.7 (`lemma: 1c not comp`)**: let `G` have vertex-connectivity `1` with cut vertex
`v`. If `C₁ ≠ C₂` are two distinct connected components of `G - v` and `G₁ + v`, `G₂ + v` are not
both complete, then `G` is not snake-winnable. -/
theorem not_snakeWinnable_of_not_both_complete {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hκ : G.vertexConnectivity = 1) {v : V}
    {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (hC : C₁ ≠ C₂)
    (hnot : ¬ (G.induce (insert v (compVerts G v C₁)) = ⊤ ∧
               G.induce (insert v (compVerts G v C₂)) = ⊤)) :
    ¬ SnakeWinnable G := by
  classical
  let _ : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  have hconn := connected_of_vertexConnectivity_eq_one hκ
  by_cases h3 : 3 ≤ Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent
  · exact not_snakeWinnable_of_three_le_components h3
  rw [Nat.card_eq_fintype_card] at h3
  have htwo : ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent, C = C₁ ∨ C = C₂ := by
    intro C
    by_contra hnot12
    push Not at hnot12
    have hsub : ({C, C₁, C₂} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hnot12.1, hnot12.2]), Finset.card_pair hC,
      Finset.card_univ] at hle
    omega
  by_cases hne : (compFinset G v C₁).card ≠ (compFinset G v C₂).card
  · exact not_snakeWinnable_of_comp_card_ne hκ hC hne
  push Not at hne
  set m := (compFinset G v C₁).card
  have hcard₂ : (compFinset G v C₂).card = m := hne.symm
  have hpos := compFinset_card_pos C₁
  have hcardV : Fintype.card V = 2 * m + 1 := by
    have hdisj : Disjoint (compFinset G v C₁) (compFinset G v C₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact compVerts_disjoint hC (mem_compFinset_iff.mp hx1) (mem_compFinset_iff.mp hx2)
    have hv_not : v ∉ compFinset G v C₁ ∪ compFinset G v C₂ := by
      simp only [Finset.mem_union, mem_compFinset_iff, not_or]
      exact ⟨fun h ↦ h.1 rfl, fun h ↦ h.1 rfl⟩
    have huniv : Finset.univ = insert v (compFinset G v C₁ ∪ compFinset G v C₂) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, mem_compFinset_iff,
        true_iff]
      by_cases hxv : x = v
      · exact Or.inl hxv
      · rcases htwo ((G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hxv⟩) with h1 | h2
        · exact Or.inr (Or.inl ⟨hxv, h1⟩)
        · exact Or.inr (Or.inr ⟨hxv, h2⟩)
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hv_not,
      Finset.card_union_of_disjoint hdisj, hcard₂]; omega
  by_cases hm1 : m = 1
  · exact not_snakeWinnable_of_comp_card_one hconn (by omega) hm1
  have hm2 : 2 ≤ m := by omega
  have hcirc : circumference G ≤ m + 1 := circumference_le_of_cutVertex fun C ↦ by
    rcases htwo C with rfl | rfl <;> omega
  -- WLOG `D₂ + v` is incomplete!
  have hwlog : ∀ (D₁ D₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent),
      D₁ ≠ D₂ → (∀ C, C = D₁ ∨ C = D₂) →
      (compFinset G v D₁).card = m → (compFinset G v D₂).card = m →
      G.induce (insert v (compVerts G v D₂)) ≠ ⊤ → ¬ SnakeWinnable G := by
    intro D₁ D₂ hD htwoD hc1 hc2 hnc2
    have hpartD : ∀ x : V, x = v ∨ x ∈ compVerts G v D₁ ∨ x ∈ compVerts G v D₂ := by
      intro x
      by_cases hxv : x = v
      · exact Or.inl hxv
      · rcases htwoD ((G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hxv⟩) with h1 | h2
        · exact Or.inr (Or.inl ⟨hxv, h1⟩)
        · exact Or.inr (Or.inr ⟨hxv, h2⟩)
    refine not_snakeWinnable_of_barrier_pos (L := m - 1) (by omega) (by omega) ?_
    intro S hSlen
    -- Step 1: pick `u₂ ∈ D₂ \ S.verts`, grow to `S₁` of length `m` with `S₁.head = u₂ ∈ D₂`.
    have hlt1 : (S.verts.toFinset ∩ compFinset G v D₂).card < (compFinset G v D₂).card := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S.verts.toFinset)
        (s₂ := compFinset G v D₂))
      rw [List.toFinset_card_of_nodup S.nodup] at this
      change (S.verts.toFinset ∩ compFinset G v D₂).card ≤ S.length at this; omega
    obtain ⟨u₂, hu2_in, hu2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    have hu2S : u₂ ∉ S.verts := fun hm ↦
      hu2_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hu2_in⟩)
    refine ⟨u₂, hu2S, fun hwin0 ↦ ?_⟩
    obtain ⟨S₁, hS1len, hS1h, hwin1⟩ := exists_eat_of_snakeWinsFrom hwin0 (by omega)
    -- Step 2: `S₁.head = u₂ ∈ D₂`, `S₁.length = m`, so `|S₁ ∩ D₁| ≤ m - 2 < m`; pick `u₁ ∈ D₁ \
    -- S₁.verts`!
    have hlt2 : (S₁.verts.toFinset ∩ compFinset G v D₁).card < (compFinset G v D₁).card := by
      rcases card_inter_other_comp_le hD.symm (hS1h ▸ mem_compFinset_iff.mp hu2_in) with h0 | h2
      · omega
      · omega
    obtain ⟨u₁, hu1_in, hu1_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    have hu1S1 : u₁ ∉ S₁.verts := fun hm ↦
      hu1_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hu1_in⟩)
    obtain ⟨S₂, hS2len, hS2h, hwin2⟩ := exists_eat_of_snakeWinsFrom (hwin1 u₁ hu1S1) (by omega)
    -- `S₂.head = u₁ ∈ D₁`, `S₂.length = m + 1`, and `∃ w₂ ∈ D₂ \ S₂.verts`!
    have hlt_w2 : (S₂.verts.toFinset ∩ compFinset G v D₂).card < (compFinset G v D₂).card := by
      rcases card_inter_other_comp_le hD (hS2h ▸ mem_compFinset_iff.mp hu1_in) with h0 | h2
      · omega
      · omega
    obtain ⟨w₂, hw2_in, hw2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_w2
    have hw2S2 : w₂ ∉ S₂.verts := fun hm ↦
      hw2_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hw2_in⟩)
    -- Case A: some `v₁ ∈ D₁ \ S₂.verts` → contradicts Lemma 5.5!
    by_cases hv1_ex : ∃ v₁ ∈ compVerts G v D₁, v₁ ∉ S₂.verts
    · obtain ⟨v₁, hv1C, hv1S2⟩ := hv1_ex
      exact not_snakeWinsFrom_of_head_apple_in_comp hD (hwin2 v₁ hv1S2)
        (hS2h ▸ mem_compFinset_iff.mp hu1_in) (by omega) hv1C hv1S2
        ⟨w₂, mem_compFinset_iff.mp hw2_in, hw2S2⟩
    · -- Case B: all of `D₁` is occupied by `S₂`, so `S₂.verts = D₁ ∪ {v}`!
      push Not at hv1_ex
      have hS2_eq' : S₂.verts.toFinset = insert v (compFinset G v D₁) := by
        have hv_in2 : v ∈ S₂.verts := by
          have hlt : (compFinset G v D₁).card < S₂.verts.toFinset.card := by
            rw [hc1, List.toFinset_card_of_nodup S₂.nodup]; change m < S₂.length; omega
          obtain ⟨z, hzS, hz1⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact mem_verts_cutVertex_of_leaves_comp (hS2h ▸ mem_compFinset_iff.mp hu1_in)
            (List.mem_toFinset.mp hzS) (fun h ↦ hz1 (mem_compFinset_iff.mpr h))
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rw [Finset.mem_insert, mem_compFinset_iff] at hx
          rw [List.mem_toFinset]
          rcases hx with rfl | hx1
          · exact hv_in2
          · exact hv1_ex x hx1
        · rw [List.toFinset_card_of_nodup S₂.nodup,
            Finset.card_insert_of_notMem (fun h ↦ (mem_compFinset_iff.mp h).1 rfl), hc1]
          change S₂.length ≤ m + 1; omega
      -- Choose apple `a ∈ D₂` non-adjacent to `v` if one exists, else any `a ∈ D₂` (so `G[D₂] ≠
      -- ⊤`)!
      have ha_pick : ∃ a ∈ compVerts G v D₂,
          ¬ G.Adj v a ∨ ∃ x ∈ compVerts G v D₂, ∃ y ∈ compVerts G v D₂, x ≠ y ∧ ¬ G.Adj x y := by
        by_cases hex : ∃ a ∈ compVerts G v D₂, ¬ G.Adj v a
        · obtain ⟨a, ha2, hn⟩ := hex; exact ⟨a, ha2, Or.inl hn⟩
        · push Not at hex
          have hex_xy : ∃ x ∈ compVerts G v D₂, ∃ y ∈ compVerts G v D₂, x ≠ y ∧ ¬ G.Adj x y := by
            by_contra hall
            push Not at hall
            apply hnc2
            ext ⟨x, hx⟩ ⟨y, hy⟩
            simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq, Subtype.mk.injEq]
            refine ⟨fun hadj ↦ G.ne_of_adj hadj, fun hne ↦ ?_⟩
            rcases hx with hx_v | hx2
            · rcases hy with hy_v | hy2
              · exact absurd (hx_v.trans hy_v.symm) hne
              · exact hx_v ▸ hex y hy2
            · rcases hy with hy_v | hy2
              · exact hy_v ▸ (hex x hx2).symm
              · exact hall x hx2 y hy2 hne
          obtain ⟨x, hx2, y, hy2, hxy, hn⟩ := hex_xy
          exact ⟨x, hx2, Or.inr ⟨x, hx2, y, hy2, hxy, hn⟩⟩
      obtain ⟨a, ha2, ha_prop⟩ := ha_pick
      have haS2 : a ∉ S₂.verts := by
        intro hm
        have : a ∈ insert v (compFinset G v D₁) := hS2_eq' ▸ List.mem_toFinset.mpr hm
        rw [Finset.mem_insert, mem_compFinset_iff] at this
        rcases this with h1 | h2
        · exact ha2.1 h1
        · exact compVerts_disjoint hD h2 ha2
      -- Any snake `T` with `T.verts.toFinset = D₁ ∪ {v}` loses against apple `a`!
      have hlose_full : ∀ {T : SnakePos G} {b : V},
          SnakeWinsFrom G T b →
          a = b →
          T.verts.toFinset = insert v (compFinset G v D₁) →
          False := by
        intro T b hwin
        induction hwin with
        | @win T' _ hlen =>
          intro rfl hTeq
          have : a ∈ insert v (compFinset G v D₁) :=
            hTeq ▸ List.mem_toFinset.mpr (T'.mem_verts_of_length_eq_card hlen a)
          rw [Finset.mem_insert, mem_compFinset_iff] at this
          rcases this with h1 | h2
          · exact ha2.1 h1
          · exact compVerts_disjoint hD h2 ha2
        | @eat T' b' hb' hadj' hnext _ =>
          intro rfl hTeq
          have hTlen : T'.length = m + 1 := by
            have := congrArg Finset.card hTeq
            rw [List.toFinset_card_of_nodup T'.nodup,
              Finset.card_insert_of_notMem (fun h ↦ (mem_compFinset_iff.mp h).1 rfl), hc1] at this
            exact this
          -- `T'.head` MUST be `v` (cannot be in `D₁`, since `a ∈ D₂` is not adjacent to `D₁`!).
          have hTh : T'.head = v := by
            have : T'.head ∈ insert v (compFinset G v D₁) :=
              hTeq ▸ List.mem_toFinset.mpr T'.head_mem
            rw [Finset.mem_insert, mem_compFinset_iff] at this
            rcases this with h1 | h2
            · exact h1
            · exact absurd hadj' (not_adj_of_mem_diff_compVerts hD h2 ha2)
          rw [hTh] at hadj'
          rcases ha_prop with hnadj_va | ⟨x, hx2, y, hy2, hxy, hnadj_xy⟩
          · exact hnadj_va hadj'
          · -- `T₁ = T'.eatStep a` has length `m + 2 > circ(G)` and `{x, y} ⊆ headGraphVerts T₁`!
            let T₁ := T'.eatStep a (hTh.symm ▸ hadj') hb'
            have hmemH : ∀ z ∈ compVerts G v D₂, z ∈ headGraphVerts T₁ := by
              intro z hz2
              by_cases hza : z = a
              · exact Or.inr (by simp [T₁, hza])
              · refine Or.inl ?_
                simp only [T₁, SnakePos.eatStep_verts, List.mem_cons, not_or]
                refine ⟨hza, fun hm ↦ ?_⟩
                have : z ∈ insert v (compFinset G v D₁) := hTeq ▸ List.mem_toFinset.mpr hm
                rw [Finset.mem_insert, mem_compFinset_iff] at this
                rcases this with h1 | h2
                · exact hz2.1 h1
                · exact compVerts_disjoint hD h2 hz2
            have hnc1 : headGraph G T₁ ≠ ⊤ := fun htop ↦
              hnadj_xy (headGraph_eq_top_iff.mp htop x (hmemH x hx2) y (hmemH y hy2) hxy)
            obtain ⟨a', ha', hlose'⟩ := exists_losing_apple_of_length_gt_circumference
              (by simp [T₁, hTlen]; omega) hnc1
            exact hlose' (hnext a' ha')
        | @move T' b' w hwb hleg hnext ih =>
          intro rfl hTeq
          have hTlen : T'.length = m + 1 := by
            have := congrArg Finset.card hTeq
            rw [List.toFinset_card_of_nodup T'.nodup,
              Finset.card_insert_of_notMem (fun h ↦ (mem_compFinset_iff.mp h).1 rfl), hc1] at this
            exact this
          rcases hleg.2 with hwNot | ⟨_, rfl⟩
          · -- Type-`β` move to `w ∉ T'.verts`: `w ∈ D₂`, `T'.head = v`, and `T'.tail ∈ D₁` freed!
            have hw2 : w ∈ compVerts G v D₂ := by
              rcases hpartD w with hwv | hw1 | hw2
              · exact absurd
                  (List.mem_toFinset.mp (hwv ▸ hTeq.symm ▸ Finset.mem_insert_self v _)) hwNot
              · exact absurd (List.mem_toFinset.mp
                  (hTeq.symm ▸ Finset.mem_insert_of_mem (mem_compFinset_iff.mpr hw1))) hwNot
              · exact hw2
            have hTh : T'.head = v := by
              have : T'.head ∈ insert v (compFinset G v D₁) :=
                hTeq ▸ List.mem_toFinset.mpr T'.head_mem
              rw [Finset.mem_insert, mem_compFinset_iff] at this
              rcases this with h1 | h2
              · exact h1
              · exact absurd hleg.1 (not_adj_of_mem_diff_compVerts hD h2 hw2)
            have hTtail_in : T'.tail ∈ compVerts G v D₁ := by
              have : T'.tail ∈ insert v (compFinset G v D₁) :=
                hTeq ▸ List.mem_toFinset.mpr T'.tail_mem
              rw [Finset.mem_insert, mem_compFinset_iff] at this
              refine this.resolve_left fun hEq ↦ ?_
              have hht := T'.head_eq_tail_iff.mp (hTh.trans hEq.symm)
              omega
            have htail_not : T'.tail ∉ (T'.moveStep w hleg).verts :=
              T'.tail_notMem_moveStep hleg (fun h ↦ hwNot (h ▸ T'.tail_mem))
            have ha_not1 : a ∉ (T'.moveStep w hleg).verts := by
              simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
              refine ⟨hwb.symm, fun hm ↦ ?_⟩
              have : a ∈ insert v (compFinset G v D₁) :=
                hTeq ▸ List.mem_toFinset.mpr ((List.dropLast_sublist _).subset hm)
              rw [Finset.mem_insert, mem_compFinset_iff] at this
              rcases this with h1 | h2
              · exact ha2.1 h1
              · exact compVerts_disjoint hD h2 ha2
            exact not_snakeWinsFrom_of_head_apple_in_comp hD.symm hnext
              (by simp [hw2]) (by simp [hTlen, hc2]) ha2 ha_not1 ⟨T'.tail, hTtail_in, htail_not⟩
          · -- Type-`γ` move to `T'.tail`: preserves `T.verts.toFinset = D₁ ∪ {v}`!
            have hTeq' : (T'.moveStep T'.tail hleg).verts.toFinset = T'.verts.toFinset := by
              ext z
              simp only [SnakePos.moveStep_verts, List.toFinset_cons, Finset.mem_insert,
                List.mem_toFinset]
              have hEq := List.dropLast_append_getLast T'.nonempty
              constructor
              · rintro (rfl | hz)
                · exact T'.tail_mem
                · exact (List.dropLast_sublist _).subset hz
              · intro hz
                rw [← hEq, List.mem_append, List.mem_singleton] at hz
                exact hz.symm
            exact ih rfl (hTeq'.trans hTeq)
      exact hlose_full (hwin2 a haS2) rfl hS2_eq'
  by_cases h1 : G.induce (insert v (compVerts G v C₁)) = ⊤
  · have h2 : G.induce (insert v (compVerts G v C₂)) ≠ ⊤ := fun h2 ↦ hnot ⟨h1, h2⟩
    exact hwlog C₁ C₂ hC htwo rfl hcard₂ h2
  · exact hwlog C₂ C₁ hC.symm (fun C ↦ (htwo C).symm) hcard₂ rfl h1

/-- **Theorem 5.8 (`thm: 1c`)**: let `G` have vertex-connectivity `1` with cut vertex `v`, and let
`C₁ ≠ C₂` be two distinct connected components of `G - v`. Then `G` is snake-winnable if and only
if `G - v` has exactly two connected components, `|V(C₁)| = |V(C₂)| ≥ 2`, and both `G₁ + v` and
`G₂ + v` are complete. -/
theorem snakeWinnable_iff_of_vertexConnectivity_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hκ : G.vertexConnectivity = 1) {v : V}
    {C₁ C₂ : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} (hC : C₁ ≠ C₂) :
    SnakeWinnable G ↔
      (∀ C, C = C₁ ∨ C = C₂) ∧
      (compFinset G v C₁).card = (compFinset G v C₂).card ∧
      2 ≤ (compFinset G v C₁).card ∧
      G.induce (insert v (compVerts G v C₁)) = ⊤ ∧
      G.induce (insert v (compVerts G v C₂)) = ⊤ := by
  classical
  let _ : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  have hconn := connected_of_vertexConnectivity_eq_one hκ
  constructor
  · intro hwin
    have hnot3 : ¬ 3 ≤ Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent := fun h3 ↦
      not_snakeWinnable_of_three_le_components h3 hwin
    rw [Nat.card_eq_fintype_card] at hnot3
    have htwo : ∀ C, C = C₁ ∨ C = C₂ := by
      intro C
      by_contra hnot12
      push Not at hnot12
      have hle := Finset.card_le_univ ({C, C₁, C₂} : Finset _)
      rw [Finset.card_insert_of_notMem (by simp [hnot12.1, hnot12.2]), Finset.card_pair hC] at hle
      omega
    have heq_card : (compFinset G v C₁).card = (compFinset G v C₂).card := by
      by_contra hne
      exact not_snakeWinnable_of_comp_card_ne hκ hC hne hwin
    have hcardV : 3 ≤ Fintype.card V := by
      obtain ⟨x₁, hx₁⟩ := compVerts_nonempty C₁
      obtain ⟨x₂, hx₂⟩ := compVerts_nonempty C₂
      have hx12 : x₁ ≠ x₂ := fun h ↦ compVerts_disjoint hC hx₁ (h ▸ hx₂)
      have hle := Finset.card_le_univ ({v, x₁, x₂} : Finset V)
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx₁.1, Ne.symm hx₂.1]),
        Finset.card_pair hx12] at hle
      exact hle
    have hge2 : 2 ≤ (compFinset G v C₁).card := by
      have hpos := compFinset_card_pos C₁
      by_contra hlt
      have h1 : (compFinset G v C₁).card = 1 := by omega
      exact not_snakeWinnable_of_comp_card_one hconn hcardV h1 hwin
    have hcomp : G.induce (insert v (compVerts G v C₁)) = ⊤ ∧
        G.induce (insert v (compVerts G v C₂)) = ⊤ := by
      by_contra hnot
      exact not_snakeWinnable_of_not_both_complete hκ hC hnot hwin
    exact ⟨htwo, heq_card, hge2, hcomp.1, hcomp.2⟩
  · rintro ⟨htwo, heq_card, hge2, hcomp₁, hcomp₂⟩
    exact snakeWinnable_of_two_complete_components hC htwo hge2 rfl heq_card.symm hcomp₁ hcomp₂

/-! ### Non-vacuity witness for Section 5: the 5-vertex bowtie graph -/

/-- The 5-vertex bowtie graph (two triangles `{0, 1, 2}` and `{0, 3, 4}` joined at cut vertex `0`),
witnessing Theorem 5.8 (`κ = 1`, two complete components of size `2`, snake-winnable). -/
def bowtieGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val ≤ 2 ∧ v.val ≤ 2 ∧ u ≠ v) ∨ ((u.val = 0 ∨ 3 ≤ u.val) ∧ (v.val = 0 ∨ 3 ≤ v.val) ∧ u ≠ v)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> [exact Or.inl ⟨h2, h1,
    h3.symm⟩; exact Or.inr ⟨h2, h1, h3.symm⟩]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h rfl⟩

/-- The bowtie graph has vertex-connectivity `1` and is snake-winnable. -/
theorem bowtieGraph_witness :
    bowtieGraph.vertexConnectivity = 1 ∧ bowtieGraph.IsCutVertex 0 ∧ SnakeWinnable bowtieGraph := by
  have hconn : bowtieGraph.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 5, bowtieGraph.Reachable x 0 := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Reachable.rfl
      · refine Adj.reachable ?_
        fin_cases x <;> simp [bowtieGraph] at hx ⊢
    exact (h0 u).trans (h0 v).symm
  have hcut : bowtieGraph.IsCutVertex 0 := by
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨1, 3, by decide, by decide, hconn 1 3, fun p ↦ ?_⟩
    by_contra hnot
    have hstay : ∀ {a b : Fin 5} (q : bowtieGraph.Walk a b),
        (0 : Fin 5) ∉ q.support → a.val ∈ ({1, 2} : Finset ℕ) → b.val ∈ ({1, 2} : Finset ℕ) := by
      intro a b q
      induction q with
      | nil => intro _ ha; exact ha
      | @cons x y z hxy q' ih =>
        intro h0 hx
        simp only [Walk.support_cons, List.mem_cons, not_or] at h0
        have hy0 : y ≠ 0 := fun h ↦ h0.2 (h ▸ q'.start_mem_support)
        have hy12 : y.val ∈ ({1, 2} : Finset ℕ) := by
          fin_cases x <;> fin_cases y <;> simp_all [bowtieGraph]
        exact ih h0.2 hy12
    have h3 : (3 : Fin 5).val ∈ ({1, 2} : Finset ℕ) := hstay p hnot (by decide)
    exact absurd h3 (by decide)
  have hκ : bowtieGraph.vertexConnectivity = 1 :=
    (vertexConnectivity_eq_one_iff_exists_isCutVertex (by decide)).mpr ⟨hconn, 0, hcut⟩
  let C₁ : (bowtieGraph.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).ConnectedComponent :=
    (bowtieGraph.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).connectedComponentMk ⟨1, by decide⟩
  let C₂ : (bowtieGraph.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).ConnectedComponent :=
    (bowtieGraph.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).connectedComponentMk ⟨3, by decide⟩
  have hC1_2 : (2 : Fin 5) ∈ compVerts bowtieGraph 0 C₁ :=
    mem_compVerts_of_adj ⟨by decide, rfl⟩ (by simp [bowtieGraph]) (by decide)
  have hC2_4 : (4 : Fin 5) ∈ compVerts bowtieGraph 0 C₂ :=
    mem_compVerts_of_adj ⟨by decide, rfl⟩ (by simp [bowtieGraph]) (by decide)
  have hCne : C₁ ≠ C₂ := by
    intro hEq
    obtain ⟨p⟩ := ConnectedComponent.eq.mp hEq
    have hstay : ∀ {a b : ({(0 : Fin 5)}ᶜ : Set (Fin 5))}
        (q : (bowtieGraph.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).Walk a b),
        a.1.val ∈ ({1, 2} : Finset ℕ) → b.1.val ∈ ({1, 2} : Finset ℕ) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        rcases x with ⟨xv, hx0⟩; rcases y with ⟨yv, hy0⟩
        have hy0' : yv ≠ 0 := hy0
        have hy12 : yv.val ∈ ({1, 2} : Finset ℕ) := by
          fin_cases xv <;> fin_cases yv <;> simp_all [bowtieGraph]
        exact ih hy12
    have h3 : (3 : Fin 5).val ∈ ({1, 2} : Finset ℕ) := hstay p (by decide)
    exact absurd h3 (by decide)
  have htwo : ∀ C, C = C₁ ∨ C = C₂ := by
    intro C
    obtain ⟨⟨x, hx0⟩, rfl⟩ := C.exists_rep
    fin_cases x
    · exact absurd rfl hx0
    · exact Or.inl rfl
    · exact Or.inl hC1_2.2
    · exact Or.inr rfl
    · exact Or.inr hC2_4.2
  have hC1_eq : compFinset bowtieGraph 0 C₁ = {1, 2} := by
    ext x
    rw [mem_compFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x
    · exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ by cases h <;> contradiction⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, rfl⟩⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hC1_2⟩
    · exact ⟨fun h ↦ False.elim (compVerts_disjoint hCne h ⟨by decide, rfl⟩),
        fun h ↦ by cases h <;> contradiction⟩
    · exact ⟨fun h ↦ False.elim (compVerts_disjoint hCne h hC2_4),
        fun h ↦ by cases h <;> contradiction⟩
  have hC2_eq : compFinset bowtieGraph 0 C₂ = {3, 4} := by
    ext x
    rw [mem_compFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x
    · exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ by cases h <;> contradiction⟩
    · exact ⟨fun h ↦ False.elim (compVerts_disjoint hCne ⟨by decide, rfl⟩ h),
        fun h ↦ by cases h <;> contradiction⟩
    · exact ⟨fun h ↦ False.elim (compVerts_disjoint hCne hC1_2 h),
        fun h ↦ by cases h <;> contradiction⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, rfl⟩⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hC2_4⟩
  have hcomp₁ : bowtieGraph.induce (insert 0 (compVerts bowtieGraph 0 C₁)) = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq, Subtype.mk.injEq]
    have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by
      rcases hx with rfl | hx1
      · exact Or.inl rfl
      · right; have := hC1_eq ▸ mem_compFinset_iff.mpr hx1; simpa using this
    have hy' : y = 0 ∨ y = 1 ∨ y = 2 := by
      rcases hy with rfl | hy1
      · exact Or.inl rfl
      · right; have := hC1_eq ▸ mem_compFinset_iff.mpr hy1; simpa using this
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> simp [bowtieGraph]
  have hcomp₂ : bowtieGraph.induce (insert 0 (compVerts bowtieGraph 0 C₂)) = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq, Subtype.mk.injEq]
    have hx' : x = 0 ∨ x = 3 ∨ x = 4 := by
      rcases hx with rfl | hx2
      · exact Or.inl rfl
      · right; have := hC2_eq ▸ mem_compFinset_iff.mpr hx2; simpa using this
    have hy' : y = 0 ∨ y = 3 ∨ y = 4 := by
      rcases hy with rfl | hy2
      · exact Or.inl rfl
      · right; have := hC2_eq ▸ mem_compFinset_iff.mpr hy2; simpa using this
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> simp [bowtieGraph]
  refine ⟨hκ, hcut, (snakeWinnable_iff_of_vertexConnectivity_one hκ hCne).mpr ?_⟩
  refine ⟨htwo, ?_, ?_, hcomp₁, hcomp₂⟩
  · rw [hC1_eq, hC2_eq]; decide
  · rw [hC1_eq]; decide

end Papers.arxiv_2506_21281

