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

public import Papers.arxiv_2506_21281.GirthNoCycle
import Mathlib.Tactic.Linarith

/-!
# The girth upper bound for non-Hamiltonian snake-winnable graphs (Section 4 & Appendix C)

This module completes the proof of Theorem 4.9 (`thm: girth bound`) from Graafsma, Manthey,
and Skopalik, *Playing Snake on a Graph* (`arXiv:2506.21281`):

- Lemma 4.11 (`appendix: lemma: girth two left`): `exists_losing_apple_of_girth_two_left`
- Lemma 4.7 (`lemma: three left no cycle`): `exists_losing_apple_of_three_left_no_cycle`
- Lemma 4.8 (`lemma: girth head to tail`): `exists_losing_apple_of_girth_head_to_tail`
- Theorem 4.9 (`thm: girth bound`): `not_snakeWinnable_of_nonHamiltonian_egirth_gt_six`
  (and the `SimpleGraph.girth` corollary `not_snakeWinnable_of_nonHamiltonian_girth_gt_six`)
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph

/-! ### Lemma 4.11 (`appendix: lemma: girth two left`) -/

/-- **Lemma 4.11 (`appendix: lemma: girth two left`)**: let `G` be a non-Hamiltonian graph with
`G.egirth > 4`. When the snake has length `|V| - 2` and the two unoccupied vertices are not
adjacent, there exists an unoccupied apple `a` from which the snake loses. -/
theorem exists_losing_apple_of_girth_two_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hnonHam : ¬ G.IsHamiltonian) (hgirth : (4 : ℕ∞) < G.egirth)
    {S : SnakePos G} (hSlen : S.length = Fintype.card V - 2)
    {u v : V} (huv : u ≠ v) (hu : u ∉ S.verts) (hv : v ∉ S.verts) (hnadj : ¬ G.Adj u v) :
    ∃ a : V, a ∉ S.verts ∧ ¬ SnakeWinsFrom G S a := by
  classical
  have hV_ge3 : 3 ≤ Fintype.card V := by
    have hsub : insert u (insert v S.verts.toFinset) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [huv, hu]),
      Finset.card_insert_of_notMem (by simp [hv]),
      List.toFinset_card_of_nodup S.nodup, Finset.card_univ] at hle
    have := S.length_pos; rw [← SnakePos.verts_length] at *; omega
  have hcov_uv : ∀ z : V, z ∉ S.verts → z = u ∨ z = v := by
    intro z hz
    by_contra hnot; push Not at hnot
    have hsub : insert z (insert u (insert v S.verts.toFinset)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2, hz]),
      Finset.card_insert_of_notMem (by simp [huv, hu]),
      Finset.card_insert_of_notMem (by simp [hv]),
      List.toFinset_card_of_nodup S.nodup, Finset.card_univ] at hle
    change S.length + 1 + 1 + 1 ≤ Fintype.card V at hle; omega
  -- Case split on whether some cycle contains `S`!
  by_cases hhasCyc : ∃ (v₀ : V) (c : G.Walk v₀ v₀), CycleContainsSnake c S
  · obtain ⟨v₀, c, hCS⟩ := hhasCyc
    have hSlen_le := hCS.exists_oriented_enum.1
    have hCcard : c.support.toFinset.card = c.length := by
      obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
      have hEq : c.support.toFinset = Finset.univ.image f := by ext x; simp [hfmem x]
      rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hcle : c.length ≤ Fintype.card V := by rw [← hCcard]; exact Finset.card_le_univ _
    have hc_ne_V : c.length ≠ Fintype.card V := by
      intro hEq
      apply hnonHam
      intro _
      refine ⟨v₀, c, (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hCS.1, hEq⟩⟩
    by_cases hClong : S.length < c.length
    · -- `c.length = |V| - 1`: one vertex `a ∉ c.support` exists -> loses by Lemma 4.5 (`k = 2`)!
      have hlt : c.support.toFinset.card < (Finset.univ : Finset V).card := by
        rw [hCcard, Finset.card_univ]; omega
      obtain ⟨a, _, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have haC : a ∉ c.support := fun h ↦ haNot (List.mem_toFinset.mpr h)
      exact ⟨a, fun h ↦ haC (hCS.2.1 a h),
        not_snakeWinsFrom_of_longer_cycle (k := 2) (le_refl 2) (by simpa using hgirth)
          hSlen hCS hClong haC⟩
    · -- `c.length = S.length = |V| - 2`: `u, v ∉ c.support`, place apple on `u`!
      have hc_eq : c.length = S.length := by omega
      have hc_verts : ∀ w, w ∈ c.support ↔ w ∈ S.verts := by
        have hsub : S.verts.toFinset ⊆ c.support.toFinset := fun w hw ↦
          List.mem_toFinset.mpr (hCS.2.1 w (List.mem_toFinset.mp hw))
        have hEq := Finset.eq_of_subset_of_card_le hsub (by
          rw [List.toFinset_card_of_nodup S.nodup, hCcard]
          change c.length ≤ S.length; omega)
        intro w; rw [← List.mem_toFinset, ← List.mem_toFinset, hEq]
      have huC : u ∉ c.support := fun h ↦ hu ((hc_verts u).mp h)
      have hvC : v ∉ c.support := fun h ↦ hv ((hc_verts v).mp h)
      refine ⟨u, hu, ?_⟩
      -- While on `c`, snake stays on `c` until it leaves to `u` or `v`, then loses immediately!
      have hlose : ∀ {T : SnakePos G} {a : V},
          SnakeWinsFrom G T a → CycleContainsSnake c T → T.length = Fintype.card V - 2 →
          u = a → False := by
        intro T a hwin
        induction hwin with
        | @win T' _ hlen => intro _ hTlen _; omega
        | @eat T' a' ha' hadj' hnext _ =>
          intro hCT hTlen rfl
          -- `T'` just ate `u`: now `T₁ = T'.eatStep u` has `v` as unique unoccupied vertex!
          -- Wait: `T₁` is in `OutsideTrace [u] 1` from `T'`, and CANNOT move to `v` (`¬Adj u v`)
          -- and CANNOT return to `c` (Cor 4.3 requires visiting `v ∉ c.support` first)!
          have hv_not1 : v ∉ (T'.eatStep u hadj' ha').verts := by
            simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
            exact ⟨huv.symm, fun h ↦ hvC (hCT.2.1 v h)⟩
          refine not_snakeWinsFrom_of_stuck (by simp [hTlen]; omega) ?_ (hnext v hv_not1)
          intro z hz
          by_cases hzC : z ∈ c.support
          · let exc : CycleExcursion G {x | x ∈ c.support} T' :=
              ⟨[u], 1, T'.eatStep u hadj' ha', OutsideTrace.nil.eat huC hadj' ha',
                List.cons_ne_nil _ _, z, hzC, hz⟩
            have hv_in := visit_all_outside_cycle_of_egirth_gt (k := 2) (le_refl 2)
              (by simpa using hgirth) hTlen hCT exc v hvC
            simp [exc] at hv_in; exact huv hv_in.symm
          · have hzS : z ∉ S.verts := fun h ↦ hzC ((hc_verts z).mpr h)
            rcases hcov_uv z hzS with rfl | rfl
            · exact (G.ne_of_adj (by simpa using hz.1 : G.Adj z z)) rfl
            · exact hnadj (by simpa using hz.1)
        | @move T' a' w hwa hleg hnext ih =>
          intro hCT hTlen rfl
          by_cases hwC : w ∈ c.support
          · exact ih (moveStep_mem_cycle_of_egirth_gt (k := 2) (le_refl 2)
              (by simpa using hgirth) hTlen hCT hwC hleg) (by simpa using hTlen) rfl
          · -- `w ∉ c.support`, `w ≠ u` → `w = v`! From `v`, cannot move to `u` (`¬Adj u v`)
            -- and cannot return to `c` (Cor 4.3 requires visiting `u` first)!
            have hwS : w ∉ S.verts := fun h ↦ hwC ((hc_verts w).mpr h)
            have hwv : w = v := (hcov_uv w hwS).resolve_left hwa
            subst w
            refine not_snakeWinsFrom_of_stuck (by simp [hTlen]; omega) ?_ hnext
            intro z hz
            by_cases hzC : z ∈ c.support
            · let exc : CycleExcursion G {x | x ∈ c.support} T' :=
                ⟨[v], 0, T'.moveStep v hleg, OutsideTrace.nil.move hvC hleg,
                  List.cons_ne_nil _ _, z, hzC, hz⟩
              have hu_in := visit_all_outside_cycle_of_egirth_gt (k := 2) (le_refl 2)
                (by simpa using hgirth) hTlen hCT exc u huC
              simp only [exc, List.mem_singleton] at hu_in; exact huv hu_in
            · have hzS : z ∉ S.verts := fun h ↦ hzC ((hc_verts z).mpr h)
              rcases hcov_uv z hzS with hzu | hzv
              · rw [hzu] at hz
                have hvu : G.Adj v u := by simpa using hz.1
                exact hnadj hvu.symm
              · rw [hzv] at hz
                exact (G.ne_of_adj (by simpa using hz.1 : G.Adj v v)) rfl
      exact fun hwin ↦ hlose hwin hCS hSlen rfl
  · -- No cycle contains `S`! By Lemma 4.10, at most one of `u, v` can win via `moveStep`.
    push Not at hhasCyc
    -- Choose `a ∈ {u, v}` so the OTHER vertex `b` loses via `moveStep`!
    have hchoose : ∃ a b : V, a ≠ b ∧ a ∉ S.verts ∧ b ∉ S.verts ∧ ¬ G.Adj a b ∧
        (∀ (hleg : S.LegalMove b), ¬ SnakeWinsFrom G (S.moveStep b hleg) a) := by
      by_cases hu_win : ∃ (hleg : S.LegalMove u), SnakeWinsFrom G (S.moveStep u hleg) v
      · obtain ⟨hleg_u, hwu⟩ := hu_win
        refine ⟨u, v, huv, hu, hv, hnadj, fun hleg_v hwv ↦ huv ?_⟩
        exact girth_no_cycle_unique_move (k := 2) (le_refl 2) (by simpa using hgirth)
          hSlen hhasCyc hleg_u hleg_v hv huv.symm hwu hwv
      · push Not at hu_win
        exact ⟨v, u, huv.symm, hv, hu, fun h ↦ hnadj h.symm, hu_win⟩
    obtain ⟨a, b, hab, haS, hbS, hnab, hb_lose⟩ := hchoose
    refine ⟨a, haS, fun hwin ↦ ?_⟩
    cases hwin with
    | win hlen => omega
    | @eat _ _ ha' hadj' hnext =>
      -- Eating `a` gives `S₁` of length `|V| - 1` with unique unoccupied `b`; stuck!
      have hb_not1 : b ∉ (S.eatStep a hadj' ha').verts := by
        simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]; exact ⟨hab.symm, hbS⟩
      refine not_snakeWinsFrom_of_stuck (by simp [hSlen]; omega) ?_ (hnext b hb_not1)
      intro z hz
      rcases hz.2 with hzNot | ⟨h3, hztail⟩
      · have hzS : z ∉ S.verts := fun h ↦ hzNot (by simp [SnakePos.eatStep_verts, h])
        have hza : z ≠ a := fun h ↦ hzNot (by simp [SnakePos.eatStep_verts, h])
        have hzb : z = b := by
          have : z = u ∨ z = v := hcov_uv z hzS
          have ha_uv : a = u ∨ a = v := hcov_uv a haS
          have hb_uv : b = u ∨ b = v := hcov_uv b hbS
          rcases this with rfl | rfl <;> rcases ha_uv with rfl | rfl <;>
            rcases hb_uv with rfl | rfl <;> simp_all
        subst hzb
        exact hnab (by simpa using hz.1)
      · -- `z = S.tail` and `3 ≤ S.length + 1` (`2 ≤ S.length`): `(S, a)` is a cycle containing `S`!
        have hS2 : 2 ≤ S.length := by simp at h3; omega
        have hzt : z = S.tail := by simpa using hztail
        subst hzt
        have hat : G.Adj a S.tail := by simpa using hz.1
        let pOut : G.Walk S.head S.tail := Walk.cons hadj' (Walk.cons hat Walk.nil)
        have hht : S.head ≠ S.tail := fun h ↦ by have := S.head_eq_tail_iff.mp h; omega
        have ha_ht : a ≠ S.head ∧ a ≠ S.tail :=
          ⟨fun h ↦ haS (h ▸ S.head_mem), fun h ↦ haS (h ▸ S.tail_mem)⟩
        have hpOut : pOut.IsPath := Walk.IsPath.mk' (by
          simp [pOut, hht, Ne.symm ha_ht.1, ha_ht.2])
        obtain ⟨c, hCS, _⟩ := exists_cycle_of_snake_and_outer_path hS2 hpOut (by simp [pOut])
          (fun w hwS hwP ↦ by
            simp only [pOut, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hwP
            rcases hwP with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hwS haS
            · exact Or.inr rfl)
        exact hhasCyc S.head c hCS
    | @move _ _ w hwa hleg hnext =>
      -- `w` cannot be `S.tail` (no cycle contains `S`), so `w = b`, contradicting `hb_lose`!
      have hwS : w ∉ S.verts := by
        rcases hleg.2 with h | ⟨h3, rfl⟩
        · exact h
        · obtain ⟨c, hCS, _⟩ := exists_cycle_of_head_adj_tail h3 hleg.1
          exact absurd hCS (hhasCyc S.head c)
      have hwb : w = b := by
        have hw_uv := hcov_uv w hwS
        have ha_uv := hcov_uv a haS
        have hb_uv := hcov_uv b hbS
        rcases hw_uv with rfl | rfl <;> rcases ha_uv with rfl | rfl <;>
          rcases hb_uv with rfl | rfl <;> simp_all
      subst hwb
      exact hb_lose hleg hnext

/-! ### Shared helper for Lemmas 4.7 and 4.8: 3-vertex complement with no 3-vertex path -/

/-- Auxiliary: if `G.egirth > 6`, snake `S` lies on a cycle `c` of length `|V| - 3 = S.length`,
and `cᶜ = {x, y, z}` has no 3-vertex path (i.e. no vertex of `cᶜ` is adjacent to both others),
then the snake loses for ANY apple `a ∈ cᶜ`. -/
private theorem not_snakeWinsFrom_cycle_three_no_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} {S : SnakePos G}
    (hgirth : (6 : ℕ∞) < G.egirth) (hSlen : S.length = Fintype.card V - 3)
    (hCS : CycleContainsSnake c S) (hClen : c.length = Fintype.card V - 3)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxC : x ∉ c.support) (hyC : y ∉ c.support) (hzC : z ∉ c.support)
    (hnoPath : ∀ p ∈ ({x, y, z} : Finset V), ∀ q ∈ ({x, y, z} : Finset V),
      ∀ r ∈ ({x, y, z} : Finset V), p ≠ q → q ≠ r → p ≠ r → ¬ (G.Adj p q ∧ G.Adj q r))
    {a : V} (haC : a ∉ c.support) :
    ¬ SnakeWinsFrom G S a := by
  classical
  have hV4 : 4 ≤ Fintype.card V := by
    have := S.length_pos; have := S.length_le_card; omega
  have hCcard : c.support.toFinset.card = c.length := by
    obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
    have hEq : c.support.toFinset = Finset.univ.image f := by ext w; simp [hfmem w]
    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hcov_compl : ∀ w : V, w ∉ c.support → w = x ∨ w = y ∨ w = z := by
    intro w hw
    by_contra hnot; push Not at hnot
    have hsub : insert w (insert x (insert y (insert z c.support.toFinset))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2.1, hnot.2.2, hw]),
      Finset.card_insert_of_notMem (by simp [hxy, hxz, hxC]),
      Finset.card_insert_of_notMem (by simp [hyz, hyC]),
      Finset.card_insert_of_notMem (by simp [hzC]), hCcard, Finset.card_univ] at hle
    omega
  -- Once the snake leaves `c` to `p ∈ {x, y, z}`, it can visit at most 2 vertices in `cᶜ`,
  -- cannot return to `c` (Cor 4.3 needs all 3!), and thus loses!
  have hlose_after_one : ∀ (T : SnakePos G) (hCT : CycleContainsSnake c T)
      (hTlen : T.length = Fintype.card V - 3) (p : V) (hpC : p ∉ c.support)
      (r : ℕ) (U : SnakePos G) (b : V),
      OutsideTrace G {w | w ∈ c.support} T [p] r U →
      U.length = Fintype.card V - 3 + r →
      r ≤ 1 →
      ¬ SnakeWinsFrom G U b := by
    intro T hCT hTlen p hpC r U b htr hUlen hr1 hwin
    -- After 1 step outside `c` (`U.head = p`), any legal step in `c` contradicts Cor 4.3,
    -- and any legal step to `q ∈ cᶜ` (`q ≠ p`) leads to `vs = [q, p]`: from `q`, `q` has NO
    -- neighbor in `cᶜ \ {p, q}` (by `hnoPath`) and CANNOT return to `c` (Cor 4.3 needs 3 vertices)!
    have hno_ret_le2 : ∀ (vs : List V) (r' : ℕ) (W : SnakePos G),
        OutsideTrace G {w | w ∈ c.support} T vs r' W → vs ≠ [] → vs.length ≤ 2 →
        ∀ ret ∈ c.support, ¬ W.LegalMove ret := by
      intro vs r' W htr' hne' hle2 ret hretC hleg
      let exc : CycleExcursion G {w | w ∈ c.support} T := ⟨vs, r', W, htr', hne', ret, hretC, hleg⟩
      have hall := visit_all_outside_cycle_of_egirth_gt (k := 3) (by omega) (by simpa using hgirth)
        hTlen hCT exc
      have hsub : ({x, y, z} : Finset V) ⊆ vs.toFinset := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [List.mem_toFinset]
        rcases hw with hw | hw | hw
        · rw [hw]; exact hall x hxC
        · rw [hw]; exact hall y hyC
        · rw [hw]; exact hall z hzC
      have hcard3 : ({x, y, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      have hle := Finset.card_le_card hsub
      have hlen_le := List.toFinset_card_le vs
      omega
    have hstuck2 : ∀ (q : V) (hqC : q ∉ c.support) (hqp : q ≠ p) (r' : ℕ) (W : SnakePos G),
        OutsideTrace G {w | w ∈ c.support} T [q, p] r' W →
        G.Adj p q →
        W.length < Fintype.card V →
        ∀ b', ¬ SnakeWinsFrom G W b' := by
      intro q hqC hqp r' W htr2 hpq hWlt b'
      refine not_snakeWinsFrom_of_stuck hWlt fun w hw ↦ ?_
      by_cases hwC : w ∈ c.support
      · exact hno_ret_le2 [q, p] r' W htr2 (List.cons_ne_nil _ _) (by simp) w hwC hw
      · have hw_head : W.head = q := by
          cases htr2 with
          | eat _ _ _ _ => rfl
          | move _ _ _ => rfl
        have hqw : G.Adj q w := hw_head ▸ hw.1
        have hwp : w ≠ p := by
          intro hEq; subst hEq
          have ⟨hnd, _⟩ := outsideTrace_nodup_and_le_compl (k := 3) (by omega)
            (by simpa using hgirth) hTlen hCT (htr2.move hwC hw)
          simp at hnd
        have hwq : w ≠ q := (G.ne_of_adj hqw).symm
        have hp_in : p ∈ ({x, y, z} : Finset V) := by
          rcases hcov_compl p hpC with rfl | rfl | rfl <;> simp
        have hq_in : q ∈ ({x, y, z} : Finset V) := by
          rcases hcov_compl q hqC with rfl | rfl | rfl <;> simp
        have hw_in : w ∈ ({x, y, z} : Finset V) := by
          rcases hcov_compl w hwC with rfl | rfl | rfl <;> simp
        exact hnoPath p hp_in q hq_in w hw_in hqp.symm hwq.symm hwp.symm ⟨hpq, hqw⟩
    have hUhead : U.head = p := by
      cases htr with
      | eat _ _ _ _ => rfl
      | move _ _ _ => rfl
    cases hwin with
    | win hlen => omega
    | @eat _ _ hb' hadj' hnext =>
      by_cases hbC : b ∈ c.support
      · exact hno_ret_le2 [p] r U htr (List.cons_ne_nil _ _) (by simp) b hbC ⟨hadj', Or.inl hb'⟩
      · have hbp : b ≠ p := (G.ne_of_adj (hUhead ▸ hadj')).symm
        obtain ⟨b', hb''⟩ := (U.eatStep b hadj' hb').exists_notMem_of_length_lt_card
          (by simp [hUlen]; omega)
        exact hstuck2 b hbC hbp (r + 1) _ (htr.eat hbC hadj' hb') (hUhead ▸ hadj')
          (by simp [hUlen]; omega) b' (hnext b' hb'')
    | @move _ _ q _ hleg' hnext =>
      by_cases hqC : q ∈ c.support
      · exact hno_ret_le2 [p] r U htr (List.cons_ne_nil _ _) (by simp) q hqC hleg'
      · have hqp : q ≠ p := (G.ne_of_adj (hUhead ▸ hleg'.1)).symm
        exact hstuck2 q hqC hqp r _ (htr.move hqC hleg') (hUhead ▸ hleg'.1)
          (by simp [hUlen]; omega) b hnext
  -- Induct on `SnakeWinsFrom` while staying on `c`!
  have hind : ∀ {T : SnakePos G} {b : V},
      SnakeWinsFrom G T b → CycleContainsSnake c T → T.length = Fintype.card V - 3 →
      b ∉ c.support → False := by
    intro T b hwin
    induction hwin with
    | @win T' _ hlen => intro _ hTlen _; omega
    | @eat T' b' hb' hadj' hnext _ =>
      intro hCT hTlen hbC
      obtain ⟨b'', hb''⟩ := (T'.eatStep b' hadj' hb').exists_notMem_of_length_lt_card
        (by simp [hTlen]; omega)
      exact hlose_after_one T' hCT hTlen b' hbC 1 _ b'' (OutsideTrace.nil.eat hbC hadj' hb')
        (by simp [hTlen]) (le_refl 1) (hnext b'' hb'')
    | @move T' b' q _ hleg' hnext ih =>
      intro hCT hTlen hbC
      by_cases hqC : q ∈ c.support
      · exact ih (moveStep_mem_cycle_of_egirth_gt (k := 3) (by omega)
          (by simpa using hgirth) hTlen hCT hqC hleg') (by simpa using hTlen) hbC
      · exact hlose_after_one T' hCT hTlen q hqC 0 _ b' (OutsideTrace.nil.move hqC hleg')
          (by simp [hTlen]) (Nat.zero_le 1) hnext
  exact fun hwin ↦ hind hwin hCS hSlen haC

/-- Auxiliary: if `G.egirth > 6` and `x, y, z` are 3 distinct vertices, then either no vertex
among `{x, y, z}` is adjacent to both others, or there is a unique center vertex `b` adjacent
to both `a` and `c` with `¬ G.Adj a c`. -/
private theorem three_vertices_no_triangle {V : Type*} {G : SimpleGraph V}
    (hgirth : (6 : ℕ∞) < G.egirth) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) := by
  rintro ⟨h1, h2, h3⟩
  let p1 : G.Walk x z := Walk.cons h3.symm Walk.nil
  let p2 : G.Walk x z := Walk.cons h1 (Walk.cons h2 Walk.nil)
  have hp1 : p1.IsPath := Walk.IsPath.mk' (by simp [p1, hxz])
  have hp2 : p2.IsPath := Walk.IsPath.mk' (by simp [p2, hxy, hxz, hyz])
  have hcyc := isCycle_append_reverse_of_internally_disjoint hp1 hp2 (by simp [p1]) (by simp [p2])
    (fun w hw1 _ ↦ by
      simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw1; exact hw1)
  have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
  have hlen : (p1.append p2.reverse).length = 3 := by simp [p1, p2]
  rw [hlen] at hlt
  have : (6 : ℕ) < 3 := by exact_mod_cast hlt
  omega

/-! ### Lemma 4.7 (`lemma: three left no cycle`) -/

/-- **Lemma 4.7 (`lemma: three left no cycle`)**: let `G` be a non-Hamiltonian graph with
`G.egirth > 6`. When the snake has length `|V| - 3` and no cycle in `G` contains `S`, there
exists an unoccupied vertex `a` from which the snake loses. -/
theorem exists_losing_apple_of_three_left_no_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hnonHam : ¬ G.IsHamiltonian) (hgirth : (6 : ℕ∞) < G.egirth)
    {S : SnakePos G} (hSlen : S.length = Fintype.card V - 3)
    (hnoCyc : ∀ (v₀ : V) (c : G.Walk v₀ v₀), ¬ CycleContainsSnake c S) :
    ∃ a : V, a ∉ S.verts ∧ ¬ SnakeWinsFrom G S a := by
  classical
  have hSpos : 1 ≤ S.length := S.length_pos
  have hcard_ge4 : 4 ≤ Fintype.card V := by
    have := S.length_le_card; omega
  have hcompl_card : (Finset.univ \ S.verts.toFinset).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup S.nodup]
    change Fintype.card V - S.length = 3; omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hcompl_eq⟩ := Finset.card_eq_three.mp hcompl_card
  have hmem_compl : ∀ w : V, w ∉ S.verts ↔ w = x ∨ w = y ∨ w = z := fun w ↦ by
    have : w ∈ Finset.univ \ S.verts.toFinset ↔ w ∈ ({x, y, z} : Finset V) := by rw [hcompl_eq]
    simpa using this
  have hxS : x ∉ S.verts := (hmem_compl x).mpr (Or.inl rfl)
  have hyS : y ∉ S.verts := (hmem_compl y).mpr (Or.inr (Or.inl rfl))
  have hzS : z ∉ S.verts := (hmem_compl z).mpr (Or.inr (Or.inr rfl))
  have hgirth4 : (4 : ℕ∞) < G.egirth := lt_trans (by decide : (4 : ℕ∞) < 6) hgirth
  -- Helper: eating `a ∉ S.verts` when the other two unoccupied vertices `b ≠ c` are non-adjacent
  -- loses!
  have heat_nonadj_lose : ∀ (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (haS : a ∉ S.verts) (hbS : b ∉ S.verts) (hcS : c ∉ S.verts)
      (hadj : G.Adj S.head a) (hnbc : ¬ G.Adj b c),
      ¬ ∀ a' ∉ (S.eatStep a hadj haS).verts, SnakeWinsFrom G (S.eatStep a hadj haS) a' := by
    intro a b c hab hac hbc haS hbS hcS hadj hnbc hnext
    have hb' : b ∉ (S.eatStep a hadj haS).verts := by
      simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]; exact ⟨hab.symm, hbS⟩
    have hc' : c ∉ (S.eatStep a hadj haS).verts := by
      simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]; exact ⟨hac.symm, hcS⟩
    obtain ⟨a', ha', hlose⟩ := exists_losing_apple_of_girth_two_left hnonHam hgirth4
      (by simp [hSlen]; omega) hbc hb' hc' hnbc
    exact hlose (hnext a' ha')
  -- Check whether ANY unoccupied vertex `u` admits a winning non-eating move from `S`.
  by_cases hex_move : ∃ (u : V) (hleg : S.LegalMove u) (a_u : V),
      a_u ∉ S.verts ∧ a_u ≠ u ∧ SnakeWinsFrom G (S.moveStep u hleg) a_u
  · obtain ⟨u, hleg_u, a_u, hau_S, hau_u, hwu⟩ := hex_move
    have huS : u ∉ S.verts := by
      rcases hleg_u.2 with h | ⟨h3, rfl⟩
      · exact h
      · obtain ⟨c, hCS, _⟩ := exists_cycle_of_head_adj_tail h3 hleg_u.1
        exact absurd hCS (hnoCyc S.head c)
    -- Every OTHER legal move `w ≠ u` loses for every unoccupied apple `a ≠ w` (Lemma 4.10)!
    have hother_lose : ∀ (w : V) (hleg_w : S.LegalMove w) (a_w : V),
        w ≠ u → a_w ∉ S.verts → a_w ≠ w → ¬ SnakeWinsFrom G (S.moveStep w hleg_w) a_w := by
      intro w hleg_w a_w hwu_ne haw_S haw_w hww
      exact hwu_ne (girth_no_cycle_unique_move (k := 3) (by omega) (by simpa using hgirth)
        hSlen hnoCyc hleg_w hleg_u haw_S haw_w hww hwu)
    -- Name the other two unoccupied vertices `v, w` (`Sᶜ = {u, v, w}`).
    have hpair : ∃ v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ v ∉ S.verts ∧ w ∉ S.verts ∧
        ∀ t : V, t ∉ S.verts ↔ t = u ∨ t = v ∨ t = w := by
      rcases (hmem_compl u).mp huS with rfl | rfl | rfl
      · exact ⟨y, z, hxy, hxz, hyz, hyS, hzS, hmem_compl⟩
      · exact ⟨x, z, hxy.symm, hyz, hxz, hxS, hzS, fun t ↦ by rw [hmem_compl]; tauto⟩
      · exact ⟨x, y, hxz.symm, hyz.symm, hxy, hxS, hyS, fun t ↦ by rw [hmem_compl]; tauto⟩
    obtain ⟨v, w, huv, huw, hvw, hvS, hwS, hcov_uvw⟩ := hpair
    -- Subcase A: `¬ G.Adj v w` → place apple on `u`!
    by_cases hvw_adj : G.Adj v w
    · -- Subcase B: `¬ G.Adj u v ∧ ¬ G.Adj u w` → apple on `u` (eating `u` leaves snake stuck)!
      by_cases huv_or_uw : G.Adj u v ∨ G.Adj u w
      · -- Subcase C: WLOG `G.Adj u v` (so `¬ G.Adj u w` since no triangle!). Place apple on `v`!
        have horder : ∃ v' w' : V, u ≠ v' ∧ u ≠ w' ∧ v' ≠ w' ∧ v' ∉ S.verts ∧ w' ∉ S.verts ∧
            G.Adj u v' ∧ G.Adj v' w' ∧ ¬ G.Adj u w' ∧
            ∀ t : V, t ∉ S.verts ↔ t = u ∨ t = v' ∨ t = w' := by
          rcases huv_or_uw with huv_a | huw_a
          · have hnot : ¬ G.Adj u w := fun h ↦
              three_vertices_no_triangle hgirth huv huw hvw ⟨huv_a, hvw_adj, h.symm⟩
            exact ⟨v, w, huv, huw, hvw, hvS, hwS, huv_a, hvw_adj, hnot, hcov_uvw⟩
          · have hnot : ¬ G.Adj u v := fun h ↦
              three_vertices_no_triangle hgirth huw huv hvw.symm ⟨huw_a, hvw_adj.symm, h.symm⟩
            exact ⟨w, v, huw, huv, hvw.symm, hwS, hvS, huw_a, hvw_adj.symm, hnot,
              fun t ↦ by rw [hcov_uvw]; tauto⟩
        obtain ⟨v', w', huv', huw', hv'w', hv'S, hw'S, huv'_a, hvw'_a, hnot_uw', hcov'⟩ := horder
        -- Place the apple on `v'`!
        refine ⟨v', hv'S, fun hwin ↦ ?_⟩
        cases hwin with
        | win hlen => omega
        | @eat _ _ _ hadj_v' _ =>
          -- `S.head ~ u ~ v' ~ S.head` would be a 3-cycle!
          have hh_ne_u : S.head ≠ u := fun h ↦ huS (h ▸ S.head_mem)
          have hh_ne_v' : S.head ≠ v' := fun h ↦ hv'S (h ▸ S.head_mem)
          exact three_vertices_no_triangle hgirth hh_ne_u hh_ne_v' huv'
            ⟨hleg_u.1, huv'_a, hadj_v'.symm⟩
        | @move _ _ t htv' hleg_t hnext =>
          by_cases htu : t = u
          · subst htu
            -- Now snake is at `S₁ = S.moveStep t hleg_t` with head `t`, apple `v'`,
            -- and unoccupied vertices `{v', w', S.tail}`!
            let S₁ := S.moveStep t hleg_t
            have hS₁len : S₁.length = Fintype.card V - 3 := by simpa [S₁] using hSlen
            have htail_not1 : S.tail ∉ S₁.verts :=
              S.tail_notMem_moveStep hleg_t (fun h ↦ huS (h ▸ S.tail_mem))
            have hv'_not1 : v' ∉ S₁.verts := by
              simp only [S₁, SnakePos.moveStep_verts, List.mem_cons, not_or]
              exact ⟨huv'.symm, fun h ↦ hv'S (List.dropLast_sublist _ |>.subset h)⟩
            have hw'_not1 : w' ∉ S₁.verts := by
              simp only [S₁, SnakePos.moveStep_verts, List.mem_cons, not_or]
              exact ⟨huw'.symm, fun h ↦ hw'S (List.dropLast_sublist _ |>.subset h)⟩
            have htail_ne_v' : S.tail ≠ v' := fun h ↦ hv'S (h ▸ S.tail_mem)
            have htail_ne_w' : S.tail ≠ w' := fun h ↦ hw'S (h ▸ S.tail_mem)
            -- `¬ G.Adj w' S.tail` (otherwise `(S, t, v', w')` is a Hamiltonian cycle!).
            have hnot_w't : ¬ G.Adj w' S.tail := by
              intro hw't
              by_cases hV5 : 5 ≤ Fintype.card V
              · exact hnonHam (isHamiltonian_of_snake_three_path hSlen hV5 huv' huw' hv'w'
                  huS hv'S hw'S hleg_t.1 huv'_a hvw'_a hw't)
              · -- `|V| = 4`, so `S.length = 1` (`S.head = S.tail`), 4-cycle `(S.head,t,v',w')`!
                have hS1 : S.length = 1 := by omega
                have hht : S.head = S.tail := S.head_eq_tail_iff.mpr hS1
                let p1 : G.Walk S.head w' := Walk.cons (hht ▸ hw't.symm) Walk.nil
                let p2 : G.Walk S.head w' :=
                  Walk.cons hleg_t.1 (Walk.cons huv'_a (Walk.cons hvw'_a Walk.nil))
                have hp1 : p1.IsPath :=
                  Walk.IsPath.mk' (by simp [p1, G.ne_of_adj (hht ▸ hw't.symm)])
                have hh_ne_t : S.head ≠ t := fun h ↦ huS (h ▸ S.head_mem)
                have hh_ne_v' : S.head ≠ v' := fun h ↦ hv'S (h ▸ S.head_mem)
                have hh_ne_w' : S.head ≠ w' := fun h ↦ hw'S (h ▸ S.head_mem)
                have hp2 : p2.IsPath := Walk.IsPath.mk' (by
                  simp [p2, hh_ne_t, hh_ne_v', hh_ne_w', huv', huw', hv'w'])
                have hcyc := isCycle_append_reverse_of_internally_disjoint hp1 hp2 (by simp [p1])
                  (by simp [p2]) (fun q hq1 _ ↦ by
                    simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hq1; exact hq1)
                have hlt := lt_of_lt_of_le hgirth hcyc.egirth_le_length
                have hlen4 : (p1.append p2.reverse).length = 4 := by simp [p1, p2]
                rw [hlen4] at hlt
                have : (6 : ℕ) < 4 := by exact_mod_cast hlt
                omega
            -- `¬ G.Adj t S.tail`: if `S.length = 1` then `S.head = S.tail` and `(S.head, t)` is
            -- loop? No,
            -- if `S.length = 1`, `S.head = S.tail` and `G.Adj S.head t`, so `S₁ = [t]` IS adjacent
            -- to `S.tail`!
            -- Wait: if `S.length = 1`, `|V| = 4`, so `G` is ACYCLIC (`6 < egirth`, `|V| = 4`), so
            -- `not_snakeWinsFrom_singleton_acyclic` ALREADY killed `hnext` before this!
            by_cases hS1_case : S.length = 1
            · have hacyc : G.IsAcyclic := by
                intro a c hc
                have hle : c.length ≤ Fintype.card V := by
                  have hcard := Finset.card_le_univ c.support.tail.toFinset
                  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
                    c.length_support] at hcard; omega
                have hlt := lt_of_lt_of_le hgirth hc.egirth_le_length
                have : 6 < c.length := by exact_mod_cast hlt
                omega
              have hS₁_single : S₁ = SnakePos.singleton G t := by
                apply SnakePos.ext
                cases h : S.verts with
                | nil => exact absurd h S.nonempty
                | cons a r =>
                  cases r with
                  | nil => simp [S₁, SnakePos.moveStep_verts, SnakePos.singleton_verts, h]
                  | cons _ _ => rw [← SnakePos.verts_length] at hS1_case; simp [h] at hS1_case
              change SnakeWinsFrom G S₁ v' at hnext
              rw [hS₁_single] at hnext
              exact not_snakeWinsFrom_singleton_acyclic hacyc hleg_t.1
                (fun h ↦ hv'S (by rw [h]; exact S.head_mem)) huv'.symm hnext
            have hS2 : 2 ≤ S.length := by omega
            have hnot_t_tail : ¬ G.Adj t S.tail := by
              intro hta
              let pOut : G.Walk S.head S.tail := Walk.cons hleg_t.1 (Walk.cons hta Walk.nil)
              have hht : S.head ≠ S.tail := fun h ↦ by have := S.head_eq_tail_iff.mp h; omega
              have ht_ht : t ≠ S.head ∧ t ≠ S.tail :=
                ⟨fun h ↦ huS (h ▸ S.head_mem), fun h ↦ huS (h ▸ S.tail_mem)⟩
              have hpOut : pOut.IsPath := Walk.IsPath.mk' (by
                simp [pOut, hht, Ne.symm ht_ht.1, ht_ht.2])
              obtain ⟨c, hCS, _⟩ := exists_cycle_of_snake_and_outer_path hS2 hpOut (by simp [pOut])
                (fun q hqS hqP ↦ by
                  simp only [pOut, Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hqP
                  rcases hqP with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hqS huS
                  · exact Or.inr rfl)
              exact hnoCyc S.head c hCS
            -- Inspect the next move from `(S₁, v')`:
            cases hnext with
            | win hlen => dsimp only [S₁] at hS₁len; omega
            | @eat _ _ hv'' hadj_eat hnext2 =>
              -- Eats `v'`: remaining two unoccupied vertices are `w'` and `S.tail`, non-adjacent!
              have hw'2 : w' ∉ (S₁.eatStep v' hadj_eat hv'').verts := by
                simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]; exact ⟨hv'w'.symm,
                  hw'_not1⟩
              have htl2 : S.tail ∉ (S₁.eatStep v' hadj_eat hv'').verts := by
                simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
                exact ⟨htail_ne_v', htail_not1⟩
              obtain ⟨a', ha', hlose⟩ := exists_losing_apple_of_girth_two_left hnonHam hgirth4
                (by simp [hS₁len]; omega) htail_ne_w'.symm hw'2 htl2 hnot_w't
              exact hlose (hnext2 a' ha')
            | @move _ _ q hqv' hleg_q hnext2 =>
              -- Can `q` be unoccupied in `S₁` (`w'` or `S.tail`)? NO (`¬Adj t w'` and `¬Adj t
              -- S.tail`)!
              -- So `q` MUST be `S₁.tail` (`3 ≤ S₁.length`), meaning `S₁` lies on a cycle `C₁` of
              -- length `|V| - 3` whose complement `{v', w', S.tail}` has `S.tail` ISOLATED!
              rcases hleg_q.2 with hqNot | ⟨h3, hqtail⟩
              · have hcov1 : ∀ r : V, r ∉ S₁.verts → r = v' ∨ r = w' ∨ r = S.tail := by
                  intro r hr
                  by_contra hnot; push Not at hnot
                  have hsub : insert r (insert v' (insert w' (insert S.tail S₁.verts.toFinset))) ⊆
                      Finset.univ := Finset.subset_univ _
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2.1, hnot.2.2, hr]),
                    Finset.card_insert_of_notMem (by simp [hv'w', htail_ne_v'.symm, hv'_not1]),
                    Finset.card_insert_of_notMem (by simp [htail_ne_w'.symm, hw'_not1]),
                    Finset.card_insert_of_notMem (by simp [htail_not1]),
                    List.toFinset_card_of_nodup S₁.nodup, Finset.card_univ] at hle
                  change S₁.length + 1 + 1 + 1 + 1 ≤ Fintype.card V at hle; omega
                rcases hcov1 q hqNot with rfl | rfl | rfl
                · exact hqv' rfl
                · exact hnot_uw' (by simpa [S₁] using hleg_q.1)
                · exact hnot_t_tail (by simpa [S₁] using hleg_q.1)
              · -- `q = S₁.tail`, `3 ≤ S₁.length`, `G.Adj t S₁.tail`!
                subst hqtail
                obtain ⟨c1, hCS1, hc1_len⟩ := exists_cycle_of_head_adj_tail h3 hleg_q.1
                have hc1_verts : ∀ r : V, r ∈ c1.support ↔ r ∈ S₁.verts := by
                  have hC1card : c1.support.toFinset.card = c1.length := by
                    obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS1.1
                    have hEq : c1.support.toFinset = Finset.univ.image f := by
                      ext r
                      simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
                      exact hfmem r
                    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ,
                      Fintype.card_fin]
                  have hsub : S₁.verts.toFinset ⊆ c1.support.toFinset := fun r hr ↦
                    List.mem_toFinset.mpr (hCS1.2.1 r (List.mem_toFinset.mp hr))
                  have hEq := Finset.eq_of_subset_of_card_le hsub (by
                    rw [List.toFinset_card_of_nodup S₁.nodup, hC1card, hc1_len]
                    exact le_refl _)
                  intro r; rw [← List.mem_toFinset, ← List.mem_toFinset, hEq]
                -- `¬ G.Adj v' S.tail`, else `(t, v', S.tail, S₁.tail, t)` is a 4-cycle!
                have hnot_v't : ¬ G.Adj v' S.tail := by
                  intro hv't
                  have hS1_tail_adj : G.Adj S₁.tail S.tail := S.moveStep_tail_adj_tail hS2 hleg_t
                  have hhead_ne_tail1 : t ≠ S₁.tail := by
                    have hne := G.ne_of_adj hleg_q.1; simpa [S₁] using hne
                  have ht1_ne_v' : S₁.tail ≠ v' := fun h ↦ hv'_not1 (h ▸ S₁.tail_mem)
                  have ht1_ne_St : S₁.tail ≠ S.tail := G.ne_of_adj hS1_tail_adj
                  have ht_ne_St : t ≠ S.tail := fun h ↦ huS (h ▸ S.tail_mem)
                  let p1 : G.Walk t S.tail := Walk.cons huv'_a (Walk.cons hv't Walk.nil)
                  let p2 : G.Walk t S.tail := Walk.cons (by simpa [S₁] using hleg_q.1)
                    (Walk.cons hS1_tail_adj Walk.nil)
                  have hp1 : p1.IsPath := Walk.IsPath.mk' (by
                    simp [p1, huv', ht_ne_St, htail_ne_v'.symm])
                  have hp2 : p2.IsPath := Walk.IsPath.mk' (by
                    simp [p2, hhead_ne_tail1, ht_ne_St, ht1_ne_St])
                  have hcyc4 := isCycle_append_reverse_of_internally_disjoint hp1 hp2
                    (by simp [p1]) (by simp [p2]) (fun r hr1 hr2 ↦ by
                      simp only [p1, p2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                        List.not_mem_nil, or_false] at hr1 hr2
                      rcases hr1 with rfl | rfl | rfl
                      · exact Or.inl rfl
                      · rcases hr2 with h | h | h
                        · exact Or.inl h
                        · exact absurd h.symm ht1_ne_v'
                        · exact Or.inr h
                      · exact Or.inr rfl)
                  have hlt := lt_of_lt_of_le hgirth hcyc4.egirth_le_length
                  have hlen4 : (p1.append p2.reverse).length = 4 := by simp [p1, p2]
                  rw [hlen4] at hlt
                  have : (6 : ℕ) < 4 := by exact_mod_cast hlt
                  omega
                -- Now `S.tail` is isolated in `{v', w', S.tail}` (no 3-vertex path!), so
                -- `S₁.moveStep S₁.tail` loses by `not_snakeWinsFrom_cycle_three_no_path`!
                have hCS1' : CycleContainsSnake c1 (S₁.moveStep S₁.tail hleg_q) :=
                  moveStep_mem_cycle_of_egirth_gt (k := 3) (by omega) (by simpa using hgirth)
                    hS₁len hCS1 ((hc1_verts S₁.tail).mpr S₁.tail_mem) hleg_q
                exact not_snakeWinsFrom_cycle_three_no_path hgirth (by simpa using hS₁len)
                  hCS1' (by dsimp only [S₁] at hS₁len; omega) hv'w' htail_ne_v'.symm
                  htail_ne_w'.symm
                  (fun h ↦ hv'_not1 ((hc1_verts v').mp h))
                  (fun h ↦ hw'_not1 ((hc1_verts w').mp h))
                  (fun h ↦ htail_not1 ((hc1_verts S.tail).mp h))
                  (by
                    intro p hp q hq r hr hpq hqr hpr ⟨h1, h2⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
                    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
                      rcases hr with rfl | rfl | rfl <;>
                      first | exact hpq rfl | exact hqr rfl | exact hpr rfl
                            | exact hnot_v't h1 | exact hnot_v't h1.symm
                            | exact hnot_v't h2 | exact hnot_v't h2.symm
                            | exact hnot_w't h1.symm
                            | exact hnot_w't h2)
                  (fun h ↦ hv'_not1 ((hc1_verts v').mp h)) hnext2
          · exact hother_lose t hleg_t v' htu hv'S htv'.symm hnext
      · -- Subcase B: `¬ G.Adj u v ∧ ¬ G.Adj u w`: place apple on `u`!
        push Not at huv_or_uw
        refine ⟨u, huS, fun hwin ↦ ?_⟩
        cases hwin with
        | win hlen => omega
        | @eat _ _ hu' hadj_u hnext =>
          -- Eating `u` gives `S₁` of length `|V| - 2` with head `u`: cannot move to `v, w` or
          -- `S.tail`!
          have hv' : v ∉ (S.eatStep u hadj_u hu').verts := by
            simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]; exact ⟨huv.symm, hvS⟩
          refine not_snakeWinsFrom_of_stuck (by simp [hSlen]; omega) ?_ (hnext v hv')
          intro z hz
          rcases hz.2 with hzNot | ⟨h3, hztail⟩
          · have hzS : z ∉ S.verts := fun h ↦ hzNot (by simp [SnakePos.eatStep_verts, h])
            have hzu : z ≠ u := fun h ↦ hzNot (by simp [SnakePos.eatStep_verts, h])
            rcases (hcov_uvw z).mp hzS with rfl | rfl | rfl
            · exact hzu rfl
            · exact huv_or_uw.1 (by simpa using hz.1)
            · exact huv_or_uw.2 (by simpa using hz.1)
          · have hS2 : 2 ≤ S.length := by simp at h3; omega
            have hzt : z = S.tail := by simpa using hztail
            subst hzt
            have hut : G.Adj u S.tail := by simpa using hz.1
            have hht : S.head ≠ S.tail := fun h ↦ by have := S.head_eq_tail_iff.mp h; omega
            have hu_ht : u ≠ S.head ∧ u ≠ S.tail :=
              ⟨fun h ↦ huS (h ▸ S.head_mem), fun h ↦ huS (h ▸ S.tail_mem)⟩
            let pOut : G.Walk S.head S.tail := Walk.cons hadj_u (Walk.cons hut Walk.nil)
            have hpOut : pOut.IsPath := Walk.IsPath.mk' (by
              simp [pOut, hht, Ne.symm hu_ht.1, hu_ht.2])
            obtain ⟨c, hCS, _⟩ := exists_cycle_of_snake_and_outer_path hS2 hpOut (by simp [pOut])
              (fun q hqS hqP ↦ by
                simp only [pOut, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hqP
                rcases hqP with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd hqS huS
                · exact Or.inr rfl)
            exact hnoCyc S.head c hCS
        | @move _ _ t htu hleg_t hnext =>
          exact hother_lose t hleg_t u htu huS htu.symm hnext
    · -- Subcase A: `¬ G.Adj v w` → place apple on `u`!
      refine ⟨u, huS, fun hwin ↦ ?_⟩
      cases hwin with
      | win hlen => omega
      | @eat _ _ hu' hadj_u hnext =>
        exact heat_nonadj_lose u v w huv huw hvw hu' hvS hwS hadj_u hvw_adj hnext
      | @move _ _ t htu hleg_t hnext =>
        exact hother_lose t hleg_t u htu huS htu.symm hnext
  · -- Case 0: NO legal move from `S` wins for any unoccupied apple!
    -- Pick `a ∈ {x, y, z}` whose other two vertices are non-adjacent (exists since no triangle!).
    push Not at hex_move
    have hpick : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∉ S.verts ∧ b ∉ S.verts ∧ c ∉ S.verts ∧
        ¬ G.Adj b c := by
      by_cases h1 : G.Adj y z
      · by_cases h2 : G.Adj x z
        · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, hzS, hxS, hyS,
            fun h3 ↦ three_vertices_no_triangle hgirth hxy hxz hyz ⟨h3, h1, h2.symm⟩⟩
        · exact ⟨y, x, z, hxy.symm, hyz, hxz, hyS, hxS, hzS, h2⟩
      · exact ⟨x, y, z, hxy, hxz, hyz, hxS, hyS, hzS, h1⟩
    obtain ⟨a, b, c, hab, hac, hbc, haS, hbS, hcS, hnbc⟩ := hpick
    refine ⟨a, haS, fun hwin ↦ ?_⟩
    cases hwin with
    | win hlen => omega
    | @eat _ _ ha' hadj_a hnext =>
      exact heat_nonadj_lose a b c hab hac hbc ha' hbS hcS hadj_a hnbc hnext
    | @move _ _ w hwa hleg_w hnext =>
      exact hex_move w hleg_w a haS hwa.symm hnext

/-! ### Lemma 4.8 (`lemma: girth head to tail`) -/

/-- **Lemma 4.8 (`lemma: girth head to tail`)**: let `G` be a non-Hamiltonian graph with
`G.egirth > 6`. When the snake has length `|V| - 3` and lies on a cycle `c` of length `|V| - 3`,
there exists an unoccupied vertex `a` from which the snake loses. -/
theorem exists_losing_apple_of_girth_head_to_tail {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hnonHam : ¬ G.IsHamiltonian) (hgirth : (6 : ℕ∞) < G.egirth)
    {v₀ : V} {c : G.Walk v₀ v₀} {S : SnakePos G}
    (hSlen : S.length = Fintype.card V - 3) (hCS : CycleContainsSnake c S)
    (hClen : c.length = Fintype.card V - 3) :
    ∃ a : V, a ∉ S.verts ∧ ¬ SnakeWinsFrom G S a := by
  classical
  have hc_ge : 7 ≤ c.length := by
    have hlt := lt_of_lt_of_le hgirth hCS.1.egirth_le_length
    have : 6 < c.length := by exact_mod_cast hlt
    omega
  have hCcard : c.support.toFinset.card = c.length := by
    obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
    have hEq : c.support.toFinset = Finset.univ.image f := by ext x; simp [hfmem x]
    rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hc_verts : ∀ w : V, w ∈ c.support ↔ w ∈ S.verts := by
    have hsub : S.verts.toFinset ⊆ c.support.toFinset := fun w hw ↦
      List.mem_toFinset.mpr (hCS.2.1 w (List.mem_toFinset.mp hw))
    have hEq := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup S.nodup, hCcard]
      change c.length ≤ S.length; omega)
    intro w; rw [← List.mem_toFinset, ← List.mem_toFinset, hEq]
  have hcompl_card : (Finset.univ \ c.support.toFinset).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hCcard]; omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hcompl_eq⟩ := Finset.card_eq_three.mp hcompl_card
  have hmem_compl : ∀ w : V, w ∉ c.support ↔ w = x ∨ w = y ∨ w = z := fun w ↦ by
    have : w ∈ Finset.univ \ c.support.toFinset ↔ w ∈ ({x, y, z} : Finset V) := by rw [hcompl_eq]
    simpa using this
  have hxC : x ∉ c.support := (hmem_compl x).mpr (Or.inl rfl)
  have hyC : y ∉ c.support := (hmem_compl y).mpr (Or.inr (Or.inl rfl))
  have hzC : z ∉ c.support := (hmem_compl z).mpr (Or.inr (Or.inr rfl))
  have hgirth4 : (4 : ℕ∞) < G.egirth := lt_trans (by decide : (4 : ℕ∞) < 6) hgirth
  -- Does `{x, y, z}` contain a 3-vertex path `u — a — v`?
  by_cases hhasPath : ∃ p ∈ ({x, y, z} : Finset V), ∃ q ∈ ({x, y, z} : Finset V),
      ∃ r ∈ ({x, y, z} : Finset V), p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ G.Adj p q ∧ G.Adj q r
  · obtain ⟨u, hu_in, a, ha_in, v, hv_in, hua, hav, huv, hu_a, ha_v⟩ := hhasPath
    have hcompl_uav : ∀ w : V, w ∉ c.support ↔ w = u ∨ w = a ∨ w = v := by
      have hset : ({u, a, v} : Finset V) = {x, y, z} := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz,
            Finset.card_insert_of_notMem (by simp [hua, huv]), Finset.card_pair hav]
      intro w
      rw [hmem_compl]
      have : w ∈ ({u, a, v} : Finset V) ↔ w ∈ ({x, y, z} : Finset V) := by rw [hset]
      simpa using this.symm
    have huC : u ∉ c.support := (hcompl_uav u).mpr (Or.inl rfl)
    have haC : a ∉ c.support := (hcompl_uav a).mpr (Or.inr (Or.inl rfl))
    have hvC : v ∉ c.support := (hcompl_uav v).mpr (Or.inr (Or.inr rfl))
    have hnot_uv : ¬ G.Adj u v := fun h ↦
      three_vertices_no_triangle hgirth hua huv hav ⟨hu_a, ha_v, h.symm⟩
    -- Place the apple on the center vertex `a`!
    refine ⟨a, fun h ↦ haC ((hc_verts a).mpr h), ?_⟩
    -- Helper: from any `T` on `c` of length `|V| - 3`, moving to `p ∈ {u, v}` (other `q ∈ {u, v}`)
    -- forces eating `a` next, leaving `{q, T.tail}` non-adjacent → loses by Lemma 4.11!
    have hstep_end_lose : ∀ (T : SnakePos G) (hCT : CycleContainsSnake c T)
        (hTlen : T.length = Fintype.card V - 3)
        (p q : V) (hpC : p ∉ c.support) (hqC : q ∉ c.support)
        (hpa : p ≠ a) (hqa : q ≠ a) (hpq : p ≠ q)
        (hp_a : G.Adj p a) (ha_q : G.Adj a q) (hnpq : ¬ G.Adj p q)
        (hcov_paq : ∀ w, w ∉ c.support ↔ w = p ∨ w = a ∨ w = q)
        (hleg : T.LegalMove p),
        ¬ SnakeWinsFrom G (T.moveStep p hleg) a := by
      intro T hCT hTlen p q hpC hqC hpa hqa hpq hp_a ha_q hnpq hcov_paq hleg hwin
      have hTverts : ∀ w : V, w ∈ c.support ↔ w ∈ T.verts := by
        have hsub : T.verts.toFinset ⊆ c.support.toFinset := fun w hw ↦
          List.mem_toFinset.mpr (hCT.2.1 w (List.mem_toFinset.mp hw))
        have hEq := Finset.eq_of_subset_of_card_le hsub (by
          rw [List.toFinset_card_of_nodup T.nodup, hCcard]
          change c.length ≤ T.length; omega)
        intro w; rw [← List.mem_toFinset, ← List.mem_toFinset, hEq]
      cases hwin with
      | win hlen => simp [hTlen] at hlen; omega
      | @eat _ _ ha' hadj_a hnext =>
        -- After eating `a`, the two unoccupied vertices are `q` and `T.tail`, non-adjacent!
        have hq_not : q ∉ ((T.moveStep p hleg).eatStep a hadj_a ha').verts := by
          simp only [SnakePos.eatStep_verts, SnakePos.moveStep_verts, List.mem_cons, not_or]
          exact ⟨hqa, hpq.symm, fun h ↦ hqC ((hTverts q).mpr (List.dropLast_sublist _ |>.subset h))⟩
        have htl_not : T.tail ∉ ((T.moveStep p hleg).eatStep a hadj_a ha').verts := by
          simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
          refine ⟨fun h ↦ haC (h ▸ (hTverts T.tail).mpr T.tail_mem),
            T.tail_notMem_moveStep hleg (fun h ↦ hpC (h ▸ (hTverts T.tail).mpr T.tail_mem))⟩
        have hq_ne_tl : q ≠ T.tail := fun h ↦ hqC (h ▸ (hTverts T.tail).mpr T.tail_mem)
        have hnot_qtl : ¬ G.Adj q T.tail := fun hqtl ↦
          hnonHam (isHamiltonian_of_snake_three_path hTlen (by omega) hpa hpq hqa.symm
            (fun h ↦ hpC ((hTverts p).mpr h)) (fun h ↦ haC ((hTverts a).mpr h))
            (fun h ↦ hqC ((hTverts q).mpr h)) hleg.1 hp_a ha_q hqtl)
        obtain ⟨b, hb, hlose⟩ := exists_losing_apple_of_girth_two_left hnonHam hgirth4
          (by simp [hTlen]; omega) hq_ne_tl hq_not htl_not hnot_qtl
        exact hlose (hnext b hb)
      | @move _ _ w hwa hleg_w _ =>
        by_cases hwC : w ∈ c.support
        · let exc : CycleExcursion G {r | r ∈ c.support} T :=
            ⟨[p], 0, T.moveStep p hleg, OutsideTrace.nil.move hpC hleg,
              List.cons_ne_nil _ _, w, hwC, hleg_w⟩
          have ha_in := visit_all_outside_cycle_of_egirth_gt (k := 3) (by omega)
            (by simpa using hgirth) hTlen hCT exc a haC
          simp [exc] at ha_in; exact hpa ha_in.symm
        · rcases (hcov_paq w).mp hwC with rfl | rfl | rfl
          · exact (G.ne_of_adj (by simpa using hleg_w.1 : G.Adj w w)) rfl
          · exact hwa rfl
          · exact hnpq (by simpa using hleg_w.1)
    -- Main induction on `SnakeWinsFrom` while staying on `c`!
    have hind : ∀ {T : SnakePos G} {b : V},
        SnakeWinsFrom G T b → CycleContainsSnake c T → T.length = Fintype.card V - 3 →
        a = b → False := by
      intro T b hwin
      induction hwin with
      | @win T' _ hlen => intro _ hTlen _; omega
      | @eat T' b' hb' hadj' hnext _ =>
        intro hCT hTlen rfl
        -- Eating `a` immediately leaves `{u, v}` unoccupied and non-adjacent → loses by Lemma 4.11!
        have hu_not : u ∉ (T'.eatStep a hadj' hb').verts := by
          simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
          exact ⟨hua, fun h ↦ huC (hCT.2.1 u h)⟩
        have hv_not : v ∉ (T'.eatStep a hadj' hb').verts := by
          simp only [SnakePos.eatStep_verts, List.mem_cons, not_or]
          exact ⟨hav.symm, fun h ↦ hvC (hCT.2.1 v h)⟩
        obtain ⟨a', ha', hlose⟩ := exists_losing_apple_of_girth_two_left hnonHam hgirth4
          (by simp [hTlen]; omega) huv hu_not hv_not hnot_uv
        exact hlose (hnext a' ha')
      | @move T' b' w hwa hleg' hnext ih =>
        intro hCT hTlen rfl
        by_cases hwC : w ∈ c.support
        · exact ih (moveStep_mem_cycle_of_egirth_gt (k := 3) (by omega)
            (by simpa using hgirth) hTlen hCT hwC hleg') (by simpa using hTlen) rfl
        · rcases (hcompl_uav w).mp hwC with hw_eq | hw_eq | hw_eq
          · subst w
            exact hstep_end_lose T' hCT hTlen u v huC hvC hua hav.symm huv hu_a ha_v hnot_uv
              hcompl_uav hleg' hnext
          · exact hwa hw_eq
          · subst w
            exact hstep_end_lose T' hCT hTlen v u hvC huC hav.symm hua huv.symm ha_v.symm hu_a.symm
              (fun h ↦ hnot_uv h.symm) (fun t ↦ by rw [hcompl_uav]; tauto) hleg' hnext
    exact fun hwin ↦ hind hwin hCS hSlen rfl
  · -- No 3-vertex path in `cᶜ = {x, y, z}`: ANY apple `x ∈ cᶜ` loses!
    push Not at hhasPath
    refine ⟨x, fun h ↦ hxC ((hc_verts x).mpr h), ?_⟩
    exact not_snakeWinsFrom_cycle_three_no_path hgirth hSlen hCS hClen hxy hxz hyz hxC hyC hzC
      (fun p hp q hq r hr h1 h2 h3 ⟨h4, h5⟩ ↦ hhasPath p hp q hq r hr h1 h2 h3 h4 h5) hxC

/-! ### Theorem 4.9 (`thm: girth bound`) -/

/-- **Theorem 4.9 (`thm: girth bound`)**: every finite non-Hamiltonian graph with `|V| ≥ 3`
and extended girth strictly greater than `6` (`6 < G.egirth`, covering acyclic graphs as well
as graphs with finite girth `≥ 7`) is not snake-winnable. -/
theorem not_snakeWinnable_of_nonHamiltonian_egirth_gt_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hnonHam : ¬ G.IsHamiltonian) (hgirth : (6 : ℕ∞) < G.egirth) :
    ¬ SnakeWinnable G := by
  classical
  by_cases hV7 : 7 ≤ Fintype.card V
  · refine not_snakeWinnable_of_barrier (L := Fintype.card V - 3) (by omega) (by omega) ?_
    intro S hSlen
    by_cases hhasCyc : ∃ (v₀ : V) (c : G.Walk v₀ v₀), CycleContainsSnake c S
    · obtain ⟨v₀, c, hCS⟩ := hhasCyc
      have hSlen_le := hCS.exists_oriented_enum.1
      have hCcard : c.support.toFinset.card = c.length := by
        obtain ⟨f, hfinj, hfmem, _, _⟩ := isCycle_exists_cyclic_enum hCS.1
        have hEq : c.support.toFinset = Finset.univ.image f := by ext x; simp [hfmem x]
        rw [hEq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hcle : c.length ≤ Fintype.card V := by rw [← hCcard]; exact Finset.card_le_univ _
      have hc_ne_V : c.length ≠ Fintype.card V := by
        intro hEq
        apply hnonHam
        intro _
        exact ⟨v₀, c, (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hCS.1, hEq⟩⟩
      have hcases : c.length = Fintype.card V - 3 ∨
          (c.length = Fintype.card V - 1 ∨ c.length = Fintype.card V - 2) := by omega
      rcases hcases with hc3 | hc12
      · exact exists_losing_apple_of_girth_head_to_tail hnonHam hgirth hSlen hCS hc3
      · exact exists_losing_apple_of_cycle_sub_one_or_two hgirth hSlen hCS hc12
    · push Not at hhasCyc
      exact exists_losing_apple_of_three_left_no_cycle hnonHam hgirth hSlen hhasCyc
  · -- `3 ≤ |V| ≤ 6`: `G` is acyclic! No Hamiltonian path (Obs 2.2) or endpoint has deg 1 (Obs 2.5).
    have hacyc : G.IsAcyclic := by
      intro x c hc
      have hle : c.length ≤ Fintype.card V := by
        have hcard' := Finset.card_le_univ c.support.tail.toFinset
        rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
          c.length_support] at hcard'; omega
      have hlt := lt_of_lt_of_le hgirth hc.egirth_le_length
      have : 6 < c.length := by exact_mod_cast hlt
      omega
    by_cases hhamPath : ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian
    · obtain ⟨u, v, p, hp⟩ := hhamPath
      have hplen : p.length = Fintype.card V - 1 := by have := hp.length_eq; omega
      cases p with
      | nil => simp at hplen; omega
      | @cons _ y _ huy p' =>
        -- In an acyclic graph, `u` has degree `1` (its unique neighbor is `y`)!
        have hdeg1 : G.degree u = 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : G.neighborFinset u = {y} := by
            ext z
            rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro huz
              by_contra hzy
              have hz_sup : z ∈ (Walk.cons huy p').support := hp.mem_support z
              simp only [Walk.support_cons, List.mem_cons] at hz_sup
              have hz_p' : z ∈ p'.support := hz_sup.resolve_left (G.ne_of_adj huz).symm
              let q : G.Walk u z := Walk.cons huy (p'.takeUntil z hz_p')
              have hq_path : q.IsPath := by
                have hp_path : (Walk.cons huy p').IsPath := hp.isPath
                have hu_not_p' : u ∉ p'.support := (List.nodup_cons.mp hp_path.support_nodup).1
                have hp'_path : p'.IsPath := hp_path.of_cons
                exact (hp'_path.takeUntil hz_p').cons (fun hm ↦
                  hu_not_p' (Walk.support_takeUntil_subset_support p' hz_p' hm))
              have hq_len2 : 2 ≤ q.length := by
                have h1 : 1 ≤ (p'.takeUntil z hz_p').length := by
                  have hne0 : (p'.takeUntil z hz_p').length ≠ 0 :=
                    fun h0 ↦ hzy (Walk.eq_of_length_eq_zero h0).symm
                  omega
                simp [q]; omega
              let e1 : G.Walk u z := Walk.cons huz Walk.nil
              have he1 : e1.IsPath := Walk.IsPath.mk' (by simp [e1, G.ne_of_adj huz])
              exact hacyc _ (isCycle_append_reverse_of_internally_disjoint he1 hq_path
                (by simp [e1]) hq_len2 (fun w hw1 _ ↦ by
                  simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hw1; exact hw1))
            · rintro rfl; exact huy
          rw [hnb, Finset.card_singleton]
        exact not_snakeWinnable_of_degree_one hcard hdeg1
    · push Not at hhamPath
      exact not_snakeWinnable_of_no_hamPath (by omega) hhamPath

/-- **Theorem 4.9 (`thm: girth bound`, finite-girth form)**: every finite non-Hamiltonian graph
with `SimpleGraph.girth G > 6` is not snake-winnable (requires no extra `|V| ≥ 3` hypothesis
since `girth > 6` already forces `|V| ≥ 7`). -/
theorem not_snakeWinnable_of_nonHamiltonian_girth_gt_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnonHam : ¬ G.IsHamiltonian) (hgirth : 6 < G.girth) :
    ¬ SnakeWinnable G := by
  have hegirth : (6 : ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast hgirth) G.natCast_girth_le_egirth
  have hnotAcyc : ¬ G.IsAcyclic := by
    intro hacyc
    rw [SimpleGraph.girth_eq_zero.mpr hacyc] at hgirth
    omega
  obtain ⟨v₀, c, hc, hceq⟩ := SimpleGraph.exists_girth_eq_length.mpr hnotAcyc
  have hcard : 3 ≤ Fintype.card V := by
    classical
    have hle := Finset.card_le_univ c.support.tail.toFinset
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support] at hle
    omega
  exact not_snakeWinnable_of_nonHamiltonian_egirth_gt_six hcard hnonHam hegirth

end Papers.arxiv_2506_21281
