module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne Goddard, Sonwabile Mafunda, "A Note
   on Distance-Fall Colorings", arXiv:2508.21232v1, https://arxiv.org/abs/2508.21232v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2508_21232.Basic

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Data.ZMod.Basic

/-!
# Distance-(k - 1) Fall k-Colorings of Trees and the Beineke--Henning Bound

Formalization of Theorem 2.2, the Beineke--Henning independent distance-$d$
domination bound, and concrete tree and sharpness witnesses from Section 2 of Goddard and Mafunda,
*A Note on Distance-Fall Colorings* (`arXiv:2508.21232v1`):

1. **Main theorem (Theorem 2.2)**: for every integer $k \ge 2$, every finite tree $T$ of
   order at least $k$ admits a distance-$(k - 1)$ fall $k$-coloring
   (`Papers.arxiv_2508_21232.distFallColorable_pred_of_isTree`).
   - When `T.diam < k`, a bipartite split of the palette `Fin k` onto the two color classes of
     `hT.isBipartite` produces a surjective proper `k`-coloring, which is distance-`(k - 1)` fall
     by bounded diameter.
   - When `k ≤ T.diam`, taking a diametral path $P = (v_0, \dots, v_d)$ and its central bridge edge
     $e = \{v_m, v_{m+1}\}$ ($m = \lfloor d / 2 \rfloor$), coloring each side by distance from the
     near endpoint in `ZMod k` yields a proper `k`-coloring in which every vertex sees all $k$
     colors within distance $k - 1$.
2. **Beineke--Henning bound**: for `1 ≤ d` and any finite tree `T` of order `n ≥ d + 1`,
   `(d + 1) * T.indepDistDomNum d ≤ n`
   (`Papers.arxiv_2508_21232.add_one_mul_indepDistDomNum_le_card_of_isTree`,
   `Papers.arxiv_2508_21232.exists_isIndepDistDominatingSet_card_mul_le_of_isTree`,
   `Papers.arxiv_2508_21232.indepDistDomNum_le_card_div_add_one_of_isTree`).
3. **Tree and sharpness witnesses**: concrete applications on `pathGraph` (including `pathGraph 3`
   and `pathGraph 5`), and sharpness of `k ≤ Fintype.card V` and `d + 1 ≤ Fintype.card V` on
   `pathGraph 1` (`Fin 1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2508_21232`:

- `Papers.arxiv_2508_21232.distFallColorable_pred_of_isTree`
- `Papers.arxiv_2508_21232.add_one_mul_indepDistDomNum_le_card_of_isTree`,
  `Papers.arxiv_2508_21232.exists_isIndepDistDominatingSet_card_mul_le_of_isTree`,
  `Papers.arxiv_2508_21232.indepDistDomNum_le_card_div_add_one_of_isTree`
- `Papers.arxiv_2508_21232.distFallColorable_pred_pathGraph`,
  `Papers.arxiv_2508_21232.distFallColorable_two_three_pathGraph_three`,
  `Papers.arxiv_2508_21232.distFallColorable_two_three_pathGraph_five`,
  `Papers.arxiv_2508_21232.not_distFallColorable_pathGraph_one`,
  `Papers.arxiv_2508_21232.indepDistDomNum_pathGraph_one`,
  `Papers.arxiv_2508_21232.not_add_one_mul_indepDistDomNum_le_card_pathGraph_one`,
  `Papers.arxiv_2508_21232.indepDistDomNumENat_pathGraph_two_zero`

## Source correspondence

Corresponds to Theorem 2.2 and the Beineke--Henning independent distance
domination corollary in Section 2 (and the Abstract) of
`A_Note_on_Distance-Fall_Colorings.tex` (`arXiv:2508.21232v1`).

## Formalization notes

See `README.md#formalization-notes` for the domain bounds in the Beineke--Henning tree
domination bound (the Abstract states $i_d(T) \le n/(d + 1)$ for every tree of order $n$ without
explicitly writing $1 \le d$ and $d + 1 \le n$; formalized with `1 ≤ d` and `d + 1 ≤ Fintype.card V`
and accompanied by counterexamples `not_add_one_mul_indepDistDomNum_le_card_pathGraph_one`
and `Papers.arxiv_2508_21232.indepDistDomNumENat_pathGraph_two_zero`).
-/

public section

namespace Papers.arxiv_2508_21232

open SimpleGraph

/-! ### 1. Distance Metric Helpers Along Tree Geodesics -/

section TreeColoring

variable {V : Type*}

private lemma dist_getVert_le_sub {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba
      simp
    · have hab' : a ≤ b := by omega
      have hadj : G.Adj (p.getVert b) (p.getVert (b + 1)) := p.adj_getVert_succ (by omega)
      have h1 := ih hab' (by omega)
      have h2 : G.dist (p.getVert b) (p.getVert (b + 1)) = 1 := dist_eq_one_iff_adj.mpr hadj
      have htri : G.dist (p.getVert a) (p.getVert (b + 1)) ≤
          G.dist (p.getVert a) (p.getVert b) + G.dist (p.getVert b) (p.getVert (b + 1)) :=
        hG.dist_triangle
      omega

private lemma dist_getVert_eq_sub_of_length_eq_dist {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (p : G.Walk u v) (hlen : p.length = G.dist u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have h1 : G.dist u (p.getVert a) ≤ a := by
    simpa using dist_getVert_le_sub hG p (Nat.zero_le a) (hab.trans hb)
  have h2 : G.dist (p.getVert a) (p.getVert b) ≤ b - a := dist_getVert_le_sub hG p hab hb
  have h3 : G.dist (p.getVert b) v ≤ p.length - b := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub hG p hb le_rfl
  have htri₁ : G.dist u v ≤ G.dist u (p.getVert b) + G.dist (p.getVert b) v := hG.dist_triangle
  have htri₂ : G.dist u (p.getVert b) ≤ G.dist u (p.getVert a) +
      G.dist (p.getVert a) (p.getVert b) := hG.dist_triangle
  omega

private lemma distFallColorable_pred_of_isTree_of_diam_lt [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (hcard : k ≤ Fintype.card V) (hdiam : T.diam < k) :
    DistFallColorable T (k - 1) k := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₂⟩ := hT.isBipartite
  let A : Finset V := Finset.univ.filter fun v : V ↦ c₂ v = 0
  let B : Finset V := Finset.univ.filter fun v : V ↦ c₂ v = 1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    exact (by decide : (0 : Fin 2) ≠ 1) (hvA.symm.trans hvB)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h01 : (c₂ v).val = 0 ∨ (c₂ v).val = 1 := by omega
    rcases h01 with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hAB_sum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hT.connected x y
  have hadj : T.Adj x p.snd := p.adj_snd (Walk.not_nil_of_ne hxy)
  have hc₂_ne : c₂ x ≠ c₂ p.snd := c₂.valid hadj
  have h01_x : c₂ x = 0 ∨ c₂ x = 1 := by
    rcases (by omega : (c₂ x).val = 0 ∨ (c₂ x).val = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have h01_p : c₂ p.snd = 0 ∨ c₂ p.snd = 1 := by
    rcases (by omega : (c₂ p.snd).val = 0 ∨ (c₂ p.snd).val = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hA_pos : 1 ≤ A.card := by
    refine Finset.card_pos.mpr ?_
    rcases h01_x with hx | hx
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    · rcases h01_p with hp | hp
      · exact ⟨p.snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      · exact False.elim (hc₂_ne (hx.trans hp.symm))
  have hB_pos : 1 ≤ B.card := by
    refine Finset.card_pos.mpr ?_
    rcases h01_x with hx | hx
    · rcases h01_p with hp | hp
      · exact False.elim (hc₂_ne (hx.trans hp.symm))
      · exact ⟨p.snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let m : ℕ := min A.card (k - 1)
  have hm_ge1 : 1 ≤ m := le_min hA_pos (by omega)
  have hm_le_A : m ≤ A.card := min_le_left _ _
  have hm_le_k1 : m ≤ k - 1 := min_le_right _ _
  have hkm_ge1 : 1 ≤ k - m := by omega
  have hkm_le_B : k - m ≤ B.card := by
    by_cases hAk : A.card ≤ k - 1
    · have hm_eq : m = A.card := min_eq_left hAk
      rw [hm_eq]
      omega
    · have hm_eq : m = k - 1 := min_eq_right (by omega)
      rw [hm_eq]
      omega
  obtain ⟨SA, hSA_sub, hSA_card⟩ := Finset.exists_subset_card_eq hm_le_A
  obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq hkm_le_B
  let eA : SA ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hSA_card])
  let eB : SB ≃ Fin (k - m) := Fintype.equivFinOfCardEq (by simp [hSB_card])
  let fA : V → Fin m := fun v ↦ if hv : v ∈ SA then eA ⟨v, hv⟩ else ⟨0, by omega⟩
  let fB : V → Fin (k - m) := fun v ↦ if hv : v ∈ SB then eB ⟨v, hv⟩ else ⟨0, by omega⟩
  let col : V → Fin k := fun v ↦
    if c₂ v = 0 then ⟨(fA v).val, by omega⟩ else ⟨m + (fB v).val, by omega⟩
  have hprop : ∀ {u v : V}, T.Adj u v → col u ≠ col v := by
    intro u v huv heq
    have hval : (col u).val = (col v).val := congrArg Fin.val heq
    have hne := c₂.valid huv
    have h01_u : c₂ u = 0 ∨ c₂ u = 1 := by
      rcases (by omega : (c₂ u).val = 0 ∨ (c₂ u).val = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    have h01_v : c₂ v = 0 ∨ c₂ v = 1 := by
      rcases (by omega : (c₂ v).val = 0 ∨ (c₂ v).val = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases h01_u with hcu | hcu <;> rcases h01_v with hcv | hcv
    · exact hne (hcu.trans hcv.symm)
    · simp only [col, hcu, hcv, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Fin.val_mk] at hval
      have h1 : (fA u).val < m := (fA u).isLt
      omega
    · simp only [col, hcu, hcv, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Fin.val_mk] at hval
      have h1 : (fA v).val < m := (fA v).isLt
      omega
    · exact hne (hcu.trans hcv.symm)
  let c : T.Coloring (Fin k) := Coloring.mk col hprop
  have hsurj : Function.Surjective c := by
    intro j
    by_cases hj : j.val < m
    · let a := eA.symm ⟨j.val, hj⟩
      have ha_A : a.1 ∈ A := hSA_sub a.2
      have ha_c₂ : c₂ a.1 = 0 := (Finset.mem_filter.mp ha_A).2
      refine ⟨a.1, Fin.ext ?_⟩
      change (col a.1).val = j.val
      simp only [col, ha_c₂, ↓reduceIte, fA, dite_eq_left a.2]
      have ha_eq : eA ⟨a.1, a.2⟩ = ⟨j.val, hj⟩ := eA.apply_symm_apply ⟨j.val, hj⟩
      exact congrArg Fin.val ha_eq
    · let b := eB.symm ⟨j.val - m, by omega⟩
      have hb_B : b.1 ∈ B := hSB_sub b.2
      have hb_c₂ : c₂ b.1 = 1 := (Finset.mem_filter.mp hb_B).2
      refine ⟨b.1, Fin.ext ?_⟩
      change (col b.1).val = j.val
      simp only [col, hb_c₂, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, fB, dite_eq_left b.2]
      have hb_eq : eB ⟨b.1, b.2⟩ = ⟨j.val - m, by omega⟩ := eB.apply_symm_apply _
      have hb_val : (eB ⟨b.1, b.2⟩).val = j.val - m := congrArg Fin.val hb_eq
      omega
  have hed_ne : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hed_le : T.ediam ≤ ((k - 1 : ℕ) : ℕ∞) := by
    rw [← natCast_diam_eq_ediam_iff.mpr hed_ne]
    exact Nat.cast_le.mpr (by omega)
  exact distFallColorable_iff.mpr ⟨c, IsDistFallColoring.of_ediam_le_of_surjective hed_le hsurj⟩

private noncomputable def diamPathColZ {T : SimpleGraph V} (k m : ℕ) (u w z : V) : ZMod k := by
  classical
  exact if z ∈ T.bridgeReachSet u w then (m : ZMod k) - (T.dist z u : ZMod k)
  else ((m + 1 : ℕ) : ZMod k) + (T.dist z w : ZMod k)

private lemma diamPathColZ_proper {T : SimpleGraph V} (hT : T.IsTree) {k m : ℕ} (hk : 2 ≤ k)
    {u w : V} {a b : V} (hab : T.Adj a b) :
    diamPathColZ (T := T) k m u w a ≠ diamPathColZ (T := T) k m u w b := by
  classical
  have h_neZero : NeZero k := ⟨by omega⟩
  have h_fact : Fact (1 < k) := ⟨hk⟩
  have h1_ne : (1 : ZMod k) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact one_ne_zero hval
  intro heq
  by_cases ha : a ∈ T.bridgeReachSet u w <;> by_cases hb : b ∈ T.bridgeReachSet u w
  · simp only [diamPathColZ, ite_eq_left ha, ite_eq_left hb] at heq
    have hdiff := hT.dist_eq_dist_add_one_of_adj u hab
    rw [dist_comm (u := u) (v := a), dist_comm (u := u) (v := b)] at hdiff
    rcases hdiff with h1 | h1
    · apply h1_ne
      have : (m : ZMod k) - (T.dist b u : ZMod k) -
          ((m : ZMod k) - (T.dist a u : ZMod k)) = 0 := by rw [heq, sub_self]
      rw [h1, Nat.cast_add, Nat.cast_one] at this
      linear_combination this
    · apply h1_ne
      have : (m : ZMod k) - (T.dist a u : ZMod k) -
          ((m : ZMod k) - (T.dist b u : ZMod k)) = 0 := by rw [heq, sub_self]
      rw [h1, Nat.cast_add, Nat.cast_one] at this
      linear_combination this
  · obtain ⟨rfl, rfl⟩ := eq_of_mem_bridgeReachSet_of_notMem_of_adj ha hb hab
    simp only [diamPathColZ, ite_eq_left ha, ite_eq_right hb, dist_self, Nat.cast_zero, sub_zero,
      add_zero, Nat.cast_add, Nat.cast_one] at heq
    exact h1_ne (by linear_combination -heq)
  · obtain ⟨rfl, rfl⟩ := eq_of_mem_bridgeReachSet_of_notMem_of_adj hb ha hab.symm
    simp only [diamPathColZ, ite_eq_right ha, ite_eq_left hb, dist_self, Nat.cast_zero, sub_zero,
      add_zero, Nat.cast_add, Nat.cast_one] at heq
    exact h1_ne (by linear_combination heq)
  · simp only [diamPathColZ, ite_eq_right ha, ite_eq_right hb] at heq
    have hdiff := hT.dist_eq_dist_add_one_of_adj w hab
    rw [dist_comm (u := w) (v := a), dist_comm (u := w) (v := b)] at hdiff
    rcases hdiff with h1 | h1
    · apply h1_ne
      have : ((m + 1 : ℕ) : ZMod k) + (T.dist a w : ZMod k) -
          (((m + 1 : ℕ) : ZMod k) + (T.dist b w : ZMod k)) = 0 := by rw [heq, sub_self]
      rw [h1] at this
      push_cast at this
      linear_combination this
    · apply h1_ne
      have : ((m + 1 : ℕ) : ZMod k) + (T.dist b w : ZMod k) -
          (((m + 1 : ℕ) : ZMod k) + (T.dist a w : ZMod k)) = 0 := by rw [heq, sub_self]
      rw [h1] at this
      push_cast at this
      linear_combination this

private lemma diamPathColZ_isDistGood_left {T : SimpleGraph V} (hT : T.IsTree)
    {k d m : ℕ} (hk : 2 ≤ k) (hle : k ≤ d) (hm_eq : m = d / 2) (hm_lt : m < d)
    {pVert : ℕ → V} (hdist_P : ∀ {a b : ℕ}, a ≤ b → b ≤ d → T.dist (pVert a) (pVert b) = b - a)
    (huw : T.Adj (pVert m) (pVert (m + 1))) (hbr : T.IsBridge s(pVert m, pVert (m + 1)))
    (hpVert_right : ∀ {j : ℕ}, m + 1 ≤ j → j ≤ d →
      pVert j ∈ T.bridgeReachSet (pVert (m + 1)) (pVert m))
    (hcolZ_pVert : ∀ {i : ℕ}, i ≤ d →
      diamPathColZ (T := T) k m (pVert m) (pVert (m + 1)) (pVert i) = (i : ZMod k))
    {z : V} (hz : z ∈ T.bridgeReachSet (pVert m) (pVert (m + 1))) (a : ZMod k) :
    ∃ v₀ : V, diamPathColZ (T := T) k m (pVert m) (pVert (m + 1)) v₀ = a ∧
      T.dist z v₀ ≤ k - 1 := by
  classical
  have h_neZero : NeZero k := ⟨by omega⟩
  let u : V := pVert m
  let w : V := pVert (m + 1)
  let t : ℕ := T.dist z u
  by_cases hlong : k - 1 ≤ t + (d - m)
  · let r : ZMod k := a - ((m : ZMod k) - (t : ZMod k))
    let s : ℕ := r.val
    have hs_lt : s < k := ZMod.val_lt r
    have hs_le : s ≤ k - 1 := by omega
    have hs_cast : (s : ZMod k) = r := ZMod.natCast_zmod_val r
    by_cases hst : s ≤ t
    · let q : T.Walk z u := hT.uniquePath z u
      have hq_len : q.length = t := hT.uniquePath_length_eq_dist z u
      let v₀ : V := q.getVert s
      have hv₀_left : v₀ ∈ T.bridgeReachSet u w :=
        hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath z u)
          hz (T.self_mem_bridgeReachSet u w) (q.getVert_mem_support s)
      have hv₀_dist : T.dist v₀ u = t - s := by
        have h1 := dist_getVert_eq_sub_of_length_eq_dist hT.connected q
          (hT.uniquePath_length_eq_dist z u) hst (hq_len.symm ▸ le_rfl)
        rw [← hq_len, Walk.getVert_length] at h1
        exact h1.trans (by simp [t, hq_len])
      have hzv₀_dist : T.dist z v₀ ≤ s := by
        simpa [v₀] using dist_getVert_le_sub hT.connected q (Nat.zero_le s) (hq_len.symm ▸ hst)
      refine ⟨v₀, ?_, hzv₀_dist.trans hs_le⟩
      have hv₀_left' : v₀ ∈ T.bridgeReachSet (pVert m) (pVert (m + 1)) := hv₀_left
      have hv₀_dist' : T.dist v₀ (pVert m) = t - s := hv₀_dist
      simp only [diamPathColZ, ite_eq_left hv₀_left', hv₀_dist', Nat.cast_sub hst]
      rw [show (m : ZMod k) - ((t : ZMod k) - (s : ZMod k)) =
          ((m : ZMod k) - (t : ZMod k)) + (s : ZMod k) by ring, hs_cast]
      simp [r]
    · let j : ℕ := m + (s - t)
      have hmj : m + 1 ≤ j := by omega
      have hjd : j ≤ d := by omega
      have hj_R := hpVert_right hmj hjd
      have hv₀_dist : T.dist z (pVert j) = s := by
        rw [hbr.dist_eq_add_one_add_of_adj huw hz hj_R]
        change T.dist z u + 1 + T.dist (pVert (m + 1)) (pVert j) = s
        rw [hdist_P hmj hjd]
        change t + 1 + (j - (m + 1)) = s
        omega
      refine ⟨pVert j, ?_, hv₀_dist ▸ hs_le⟩
      rw [hcolZ_pVert hjd, show (j : ZMod k) = (m : ZMod k) + ((s - t : ℕ) : ZMod k) by simp [j]]
      rw [Nat.cast_sub (by omega : t ≤ s),
        show (m : ZMod k) + ((s : ZMod k) - (t : ZMod k)) =
          ((m : ZMod k) - (t : ZMod k)) + (s : ZMod k) by ring, hs_cast]
      simp [r]
  · let start : ℕ := d - (k - 1)
    let r : ZMod k := a - (start : ZMod k)
    let j : ℕ := start + r.val
    have hr_lt : r.val < k := ZMod.val_lt r
    have hjd : j ≤ d := by omega
    have hj_col : diamPathColZ (T := T) k m u w (pVert j) = a := by
      rw [hcolZ_pVert hjd]
      simp only [j, Nat.cast_add, ZMod.natCast_zmod_val, r]
      ring
    have hj_dist : T.dist z (pVert j) ≤ k - 1 := by
      by_cases hjm : j ≤ m
      · have htri : T.dist z (pVert j) ≤ T.dist z u + T.dist u (pVert j) :=
          hT.connected.dist_triangle
        have hduj : T.dist u (pVert j) = m - j := by
          rw [dist_comm, hdist_P hjm hm_lt.le]
        have hm_bounds : 2 * m ≤ d := hm_eq ▸ Nat.mul_div_le d 2
        omega
      · have hmj : m + 1 ≤ j := by omega
        have htri : T.dist z (pVert j) ≤ T.dist z u + (T.dist u w + T.dist w (pVert j)) :=
          hT.connected.dist_triangle.trans (Nat.add_le_add_left hT.connected.dist_triangle _)
        have hduw : T.dist u w = 1 := dist_eq_one_iff_adj.mpr huw
        have hdwj : T.dist w (pVert j) = j - (m + 1) := hdist_P hmj hjd
        omega
    exact ⟨pVert j, hj_col, hj_dist⟩

private lemma diamPathColZ_isDistGood_right {T : SimpleGraph V} (hT : T.IsTree)
    {k d m : ℕ} (hk : 2 ≤ k) (hle : k ≤ d) (hm_eq : m = d / 2) (hm_lt : m < d)
    {pVert : ℕ → V} (hdist_P : ∀ {a b : ℕ}, a ≤ b → b ≤ d → T.dist (pVert a) (pVert b) = b - a)
    (huw : T.Adj (pVert m) (pVert (m + 1))) (hbr : T.IsBridge s(pVert m, pVert (m + 1)))
    (hpVert_left : ∀ {i : ℕ}, i ≤ m → pVert i ∈ T.bridgeReachSet (pVert m) (pVert (m + 1)))
    (hcolZ_pVert : ∀ {i : ℕ}, i ≤ d →
      diamPathColZ (T := T) k m (pVert m) (pVert (m + 1)) (pVert i) = (i : ZMod k))
    {z : V} (hz : z ∉ T.bridgeReachSet (pVert m) (pVert (m + 1))) (a : ZMod k) :
    ∃ v₀ : V, diamPathColZ (T := T) k m (pVert m) (pVert (m + 1)) v₀ = a ∧
      T.dist z v₀ ≤ k - 1 := by
  classical
  have h_neZero : NeZero k := ⟨by omega⟩
  let u : V := pVert m
  let w : V := pVert (m + 1)
  have hbr' : T.IsBridge s(w, u) := by rwa [Sym2.eq_swap]
  have hz_R : z ∈ T.bridgeReachSet w u :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr z).mpr hz
  let t' : ℕ := T.dist z w
  by_cases hlong : k - 1 ≤ t' + (m + 1)
  · let r : ZMod k := ((m + 1 : ℕ) : ZMod k) + (t' : ZMod k) - a
    let s : ℕ := r.val
    have hs_lt : s < k := ZMod.val_lt r
    have hs_le : s ≤ k - 1 := by omega
    have hs_cast : (s : ZMod k) = r := ZMod.natCast_zmod_val r
    by_cases hst : s ≤ t'
    · let q : T.Walk z w := hT.uniquePath z w
      have hq_len : q.length = t' := hT.uniquePath_length_eq_dist z w
      let v₀ : V := q.getVert s
      have hv₀_R : v₀ ∈ T.bridgeReachSet w u :=
        hbr'.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath z w)
          hz_R (T.self_mem_bridgeReachSet w u) (q.getVert_mem_support s)
      have hv₀_notL : v₀ ∉ T.bridgeReachSet u w :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr v₀).mp hv₀_R
      have hv₀_dist : T.dist v₀ w = t' - s := by
        have h1 := dist_getVert_eq_sub_of_length_eq_dist hT.connected q
          (hT.uniquePath_length_eq_dist z w) hst (hq_len.symm ▸ le_rfl)
        rw [← hq_len, Walk.getVert_length] at h1
        exact h1.trans (by simp [t', hq_len])
      have hzv₀_dist : T.dist z v₀ ≤ s := by
        simpa [v₀] using dist_getVert_le_sub hT.connected q (Nat.zero_le s) (hq_len.symm ▸ hst)
      refine ⟨v₀, ?_, hzv₀_dist.trans hs_le⟩
      have hv₀_notL' : v₀ ∉ T.bridgeReachSet (pVert m) (pVert (m + 1)) := hv₀_notL
      have hv₀_dist' : T.dist v₀ (pVert (m + 1)) = t' - s := hv₀_dist
      simp only [diamPathColZ, ite_eq_right hv₀_notL', hv₀_dist', Nat.cast_sub hst]
      rw [show ((m + 1 : ℕ) : ZMod k) + ((t' : ZMod k) - (s : ZMod k)) =
          (((m + 1 : ℕ) : ZMod k) + (t' : ZMod k)) - (s : ZMod k) by ring, hs_cast]
      simp [r]
    · let i : ℕ := (m + 1) - (s - t')
      have him : i ≤ m := by omega
      have hid : i ≤ d := him.trans hm_lt.le
      have hi_L : pVert i ∈ T.bridgeReachSet u w := hpVert_left him
      have hv₀_dist : T.dist z (pVert i) = s := by
        rw [hbr'.dist_eq_add_one_add_of_adj huw.symm hz_R hi_L]
        change T.dist z w + 1 + T.dist (pVert m) (pVert i) = s
        rw [dist_comm (u := pVert m) (v := pVert i), hdist_P him hm_lt.le]
        change t' + 1 + (m - i) = s
        omega
      have hi_cast : (i : ZMod k) =
          ((m + 1 : ℕ) : ZMod k) - ((s - t' : ℕ) : ZMod k) := by
        rw [← Nat.cast_sub (by omega : s - t' ≤ m + 1)]
      refine ⟨pVert i, ?_, hv₀_dist ▸ hs_le⟩
      rw [hcolZ_pVert hid, hi_cast, Nat.cast_sub (by omega : t' ≤ s),
        show ((m + 1 : ℕ) : ZMod k) - ((s : ZMod k) - (t' : ZMod k)) =
          (((m + 1 : ℕ) : ZMod k) + (t' : ZMod k)) - (s : ZMod k) by ring, hs_cast]
      simp [r]
  · let j : ℕ := a.val
    have hj_lt : j < k := ZMod.val_lt a
    have hjd : j ≤ d := by omega
    have hj_col : diamPathColZ (T := T) k m u w (pVert j) = a := by
      rw [hcolZ_pVert hjd]
      exact ZMod.natCast_zmod_val a
    have hj_dist : T.dist z (pVert j) ≤ k - 1 := by
      by_cases hjm : j ≤ m
      · have htri : T.dist z (pVert j) ≤ T.dist z w + (T.dist w u + T.dist u (pVert j)) :=
          hT.connected.dist_triangle.trans (Nat.add_le_add_left hT.connected.dist_triangle _)
        have hdwu : T.dist w u = 1 := dist_eq_one_iff_adj.mpr huw.symm
        have hduj : T.dist u (pVert j) = m - j := by
          rw [dist_comm, hdist_P hjm hm_lt.le]
        omega
      · have hmj : m + 1 ≤ j := by omega
        have htri : T.dist z (pVert j) ≤ T.dist z w + T.dist w (pVert j) :=
          hT.connected.dist_triangle
        have hdwj : T.dist w (pVert j) = j - (m + 1) := hdist_P hmj hjd
        have hm_bounds : d ≤ 2 * m + 1 := by omega
        omega
    exact ⟨pVert j, hj_col, hj_dist⟩

private lemma distFallColorable_pred_of_isTree_of_le_diam {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (hle : k ≤ T.diam) :
    DistFallColorable T (k - 1) k := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨x, y, hxy_dist⟩ := T.exists_dist_eq_diam
  let d : ℕ := T.diam
  let P : T.Walk x y := hT.uniquePath x y
  have hP_len : P.length = d := (hT.uniquePath_length_eq_dist x y).trans hxy_dist
  let pVert : ℕ → V := fun i ↦ P.getVert i
  have hdist_P : ∀ {a b : ℕ}, a ≤ b → b ≤ d → T.dist (pVert a) (pVert b) = b - a :=
    fun hab hb ↦ dist_getVert_eq_sub_of_length_eq_dist hT.connected P
      (hT.uniquePath_length_eq_dist x y) hab (hP_len.symm ▸ hb)
  let m : ℕ := d / 2
  have hm_lt : m < d := Nat.div_lt_self (by omega) (by decide)
  let u : V := pVert m
  let w : V := pVert (m + 1)
  have huw : T.Adj u w := P.adj_getVert_succ (hP_len.symm ▸ hm_lt)
  have hbr : T.IsBridge s(u, w) := hT.isBridge_of_adj huw
  have hpVert_left : ∀ {i : ℕ}, i ≤ m → pVert i ∈ T.bridgeReachSet u w := by
    intro i him
    rw [hT.bridgeReachSet_eq_sector huw.symm, IsTree.mem_sector_iff,
      hT.isAncestor_iff_dist_add_dist_eq, dist_comm (u := w) (v := u),
      dist_eq_one_iff_adj.mpr huw, dist_comm (u := u) (v := pVert i),
      dist_comm (u := w) (v := pVert i),
      hdist_P him hm_lt.le, hdist_P (by omega : i ≤ m + 1) (by omega)]
    omega
  have hpVert_right : ∀ {j : ℕ}, m + 1 ≤ j → j ≤ d → pVert j ∈ T.bridgeReachSet w u := by
    intro j hmj hjd
    rw [hT.bridgeReachSet_eq_sector huw, IsTree.mem_sector_iff,
      hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr huw,
      hdist_P hmj hjd, hdist_P (by omega : m ≤ j) hjd]
    omega
  have hpVert_not_left : ∀ {j : ℕ}, m + 1 ≤ j → j ≤ d → pVert j ∉ T.bridgeReachSet u w :=
    fun hmj hjd ↦ (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr _).mp
      (hpVert_right hmj hjd)
  have h_neZero : NeZero k := ⟨by omega⟩
  have hcolZ_pVert : ∀ {i : ℕ}, i ≤ d →
      diamPathColZ (T := T) k m u w (pVert i) = (i : ZMod k) := by
    intro i hid
    by_cases him : i ≤ m
    · simp only [diamPathColZ, ite_eq_left (hpVert_left him)]
      change (m : ZMod k) - (T.dist (pVert i) (pVert m) : ZMod k) = (i : ZMod k)
      rw [hdist_P him hm_lt.le, Nat.cast_sub him]
      ring
    · have hmj : m + 1 ≤ i := by omega
      simp only [diamPathColZ, ite_eq_right (hpVert_not_left hmj hid)]
      change ((m + 1 : ℕ) : ZMod k) + (T.dist (pVert i) (pVert (m + 1)) : ZMod k) = (i : ZMod k)
      rw [dist_comm (u := pVert i) (v := pVert (m + 1)), hdist_P hmj hid, Nat.cast_sub hmj,
        Nat.cast_add, Nat.cast_one]
      ring
  let cZ : T.Coloring (ZMod k) :=
    Coloring.mk (diamPathColZ (T := T) k m u w) fun hab ↦ diamPathColZ_proper hT hk hab
  have hgoodZ : IsDistFallColoring T (k - 1) cZ := isDistFallColoring_iff.mpr fun z a ↦ by
    suffices h : ∃ v₀ : V,
        diamPathColZ (T := T) k m u w v₀ = a ∧ T.dist z v₀ ≤ k - 1 by
      obtain ⟨v₀, hv₀, hd⟩ := h
      refine ⟨v₀, hv₀, ?_⟩
      rw [← (hT.connected z v₀).coe_dist_eq_edist]
      exact Nat.cast_le.mpr hd
    by_cases hz : z ∈ T.bridgeReachSet u w
    · exact diamPathColZ_isDistGood_left hT hk hle rfl hm_lt hdist_P huw hbr hpVert_right
        hcolZ_pVert hz a
    · exact diamPathColZ_isDistGood_right hT hk hle rfl hm_lt hdist_P huw hbr hpVert_left
        hcolZ_pVert hz a
  exact distFallColorable_iff.mpr ⟨T.recolorOfEquiv (ZMod.finEquiv k).symm.toEquiv cZ,
    (recolorOfEquiv_isDistFallColoring_iff _ cZ).mpr hgoodZ⟩

/-- **Theorem 2.2**: For every integer `k ≥ 2`, every finite tree `T` of order at least
`k` has a distance-`(k - 1)` fall `k`-coloring. -/
theorem distFallColorable_pred_of_isTree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} (hk : 2 ≤ k) (hcard : k ≤ Fintype.card V) : DistFallColorable T (k - 1) k := by
  by_cases hdiam : T.diam < k
  · exact distFallColorable_pred_of_isTree_of_diam_lt hT hk hcard hdiam
  · exact distFallColorable_pred_of_isTree_of_le_diam hT hk (le_of_not_gt hdiam)

end TreeColoring

/-! ### 2. Beineke--Henning Independent Distance-`d` Domination Bound -/

section BeinekeHenning

variable {V : Type*}

/-- **Beineke--Henning bound** (product form): for every `d ≥ 1` and every finite tree `T` of order
`n ≥ d + 1`, `(d + 1) * T.indepDistDomNum d ≤ n`. -/
theorem add_one_mul_indepDistDomNum_le_card_of_isTree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) (hcard : d + 1 ≤ Fintype.card V) :
    (d + 1) * T.indepDistDomNum d ≤ Fintype.card V := by
  have hcol := distFallColorable_pred_of_isTree hT (k := d + 1) (by omega) hcard
  simpa using hcol.mul_indepDistDomNum_le_card

/-- **Beineke--Henning bound** (witness form): for every `d ≥ 1` and every finite tree `T` of order
`n ≥ d + 1`, `T` contains an independent `d`-dominating set `S` with `(d + 1) * S.card ≤ n`. -/
theorem exists_isIndepDistDominatingSet_card_mul_le_of_isTree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) (hcard : d + 1 ≤ Fintype.card V) :
    ∃ S : Finset V, T.IsIndepDistDominatingSet d (S : Set V) ∧
      (d + 1) * S.card ≤ Fintype.card V := by
  have hcol := distFallColorable_pred_of_isTree hT (k := d + 1) (by omega) hcard
  simpa using hcol.exists_isIndepDistDominatingSet_card_mul_le (by omega)

/-- **Beineke--Henning bound** (real-division form): for every `d ≥ 1` and every finite tree `T` of
order `n ≥ d + 1`, `(T.indepDistDomNum d : ℝ) ≤ n / (d + 1)`. -/
theorem indepDistDomNum_le_card_div_add_one_of_isTree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) (hcard : d + 1 ≤ Fintype.card V) :
    (T.indepDistDomNum d : ℝ) ≤ (Fintype.card V : ℝ) / ((d : ℝ) + 1) := by
  have hle : (((d + 1) * T.indepDistDomNum d : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr (add_one_mul_indepDistDomNum_le_card_of_isTree hT hd hcard)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hle
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  exact (le_div_iff₀ hpos).mpr (by linarith)

end BeinekeHenning

/-! ### 3. Concrete Tree and Sharpness Witnesses -/

section Witnesses

/-- Every path `pathGraph n` with `2 ≤ k ≤ n` admits a distance-`(k - 1)` fall `k`-coloring. -/
theorem distFallColorable_pred_pathGraph {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    DistFallColorable (pathGraph n) (k - 1) k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  exact distFallColorable_pred_of_isTree (isTree_pathGraph_add_one n') hk (by simpa using hkn)

/-- Concrete witness with `diam < k` (`diam(P_3) = 2 < 3`): `pathGraph 3` is distance-`2` fall
`3`-colorable. -/
theorem distFallColorable_two_three_pathGraph_three :
    DistFallColorable (pathGraph 3) 2 3 :=
  distFallColorable_pred_pathGraph (n := 3) (k := 3) (by decide) (by decide)

/-- Concrete witness with `k ≤ diam` (`3 ≤ diam(P_5) = 4`): `pathGraph 5` is distance-`2` fall
`3`-colorable. -/
theorem distFallColorable_two_three_pathGraph_five :
    DistFallColorable (pathGraph 5) 2 3 :=
  distFallColorable_pred_pathGraph (n := 5) (k := 3) (by decide) (by decide)

/-- Sharpness of `k ≤ Fintype.card V`: the single-vertex tree `pathGraph 1` admits no
distance-`(k - 1)` fall `k`-coloring for `k ≥ 2`. -/
theorem not_distFallColorable_pathGraph_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ DistFallColorable (pathGraph 1) (k - 1) k := by
  intro h
  obtain ⟨c, hc⟩ := distFallColorable_iff.mp h
  rw [isDistFallColoring_iff] at hc
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ Finset.univ.image c := by
    intro a _
    obtain ⟨u, rfl, _⟩ := hc 0 a
    exact Finset.mem_image_of_mem c (Finset.mem_univ u)
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_fin] at hle
  omega

/-- On the single-vertex tree `pathGraph 1`, `indepDistDomNum d = 1` for every `d : ℕ`. -/
theorem indepDistDomNum_pathGraph_one (d : ℕ) : (pathGraph 1).indepDistDomNum d = 1 := by
  have hdom : (pathGraph 1).IsIndepDistDominatingSet d (({0} : Finset (Fin 1)) : Set (Fin 1)) := by
    simp only [Finset.coe_singleton]
    exact ⟨Set.pairwise_singleton 0 _, fun v ↦ ⟨0, Set.mem_singleton 0, by simp [Fin.eq_zero v]⟩⟩
  have hne_top : (pathGraph 1).indepDistDomNumENat d ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top 1)
      ((indepDistDomNumENat_le_of_isIndepDistDominatingSet hdom).trans_eq (by simp))
  refine le_antisymm ?_ ?_
  · exact (indepDistDomNum_le_of_isIndepDistDominatingSet hdom).trans_eq (Finset.card_singleton 0)
  · obtain ⟨S, hS, hcard⟩ := exists_isIndepDistDominatingSet_card_eq_indepDistDomNum hne_top
    rw [← hcard]
    exact Finset.card_pos.mpr (let ⟨u, hu, _⟩ := hS.isDistDominatingSet 0; ⟨u, hu⟩)

/-- Sharpness of `d + 1 ≤ Fintype.card V` in the Beineke--Henning bound: on `pathGraph 1` for
every `d ≥ 1`, `(d + 1) * (pathGraph 1).indepDistDomNum d > Fintype.card (Fin 1)`. -/
theorem not_add_one_mul_indepDistDomNum_le_card_pathGraph_one {d : ℕ} (hd : 1 ≤ d) :
    ¬ (d + 1) * (pathGraph 1).indepDistDomNum d ≤ Fintype.card (Fin 1) := by
  rw [indepDistDomNum_pathGraph_one d, Fintype.card_fin]
  omega

/-- Sharpness of `1 ≤ d`: on `pathGraph 2`, no independent `0`-dominating set exists, so
`(pathGraph 2).indepDistDomNumENat 0 = ⊤`. -/
theorem indepDistDomNumENat_pathGraph_two_zero :
    (pathGraph 2).indepDistDomNumENat 0 = ⊤ :=
  indepDistDomNumENat_zero_eq_top_of_adj
    ((pathGraph_adj (n := 2) (u := 0) (v := 1)).mpr (Or.inl (by decide)))

end Witnesses

end Papers.arxiv_2508_21232
