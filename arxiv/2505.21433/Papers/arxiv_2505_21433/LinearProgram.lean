module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadym Mallek, Kirill Simonov, "Optimal
   Approximations for the Requirement Cut Problem on Sparse Graph Classes", arXiv:2505.21433,
   https://arxiv.org/abs/2505.21433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21433.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Linear Program Metric Rescaling Claim (Section 4.1)

This module proves the Nagarajan–Ravi Steiner-tree lower bound cited in Section 4.1 of Mallek and
Simonov, *Optimal Approximations for the Requirement Cut Problem on Sparse Graph Classes*
(`arXiv:2505.21433`, `main.tex:408-411`):

- **Claim (Nagarajan–Ravi 2010)** (`main.tex:409-411`): Under the rescaled metric
  `d = min (2 · d*) 1` of any `Relaxed LP` feasible solution `d*`, every `S_i`-Steiner tree in
  the complete graph `⊤` (and in particular in `I.G`) has length at least `r_i - 1`.

It also exports `exists_merged_tree_on_partition`, a reusable tree-gluing lemma for merging
vertex-disjoint block trees across a finite partition, used by both the LP claim and the sharp
repair of Lemma `lem:ILP`. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section TreeDoublingAndNagarajanRavi

variable {V : Type*}

/-- Sum of `d`-distances along consecutive vertices starting at `start` through `xs`. -/
private def listPathDist (d : V → V → ℝ) (start : V) : List V → ℝ
  | [] => 0
  | x :: xs => d start x + listPathDist d x xs

/-- Triangle inequality along a sublist: shortcutting a vertex sequence cannot increase its
`d`-length. -/
private lemma listPathDist_sublist_le {d : V → V → ℝ} (hd : IsBoundedSemiMetric d) :
    ∀ {xs ys : List V}, xs.Sublist ys → ∀ s : V, listPathDist d s xs ≤ listPathDist d s ys := by
  intro xs ys hsub
  induction hsub with
  | slnil => intro _; exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    intro s
    have htri : listPathDist d s l₁ ≤ d s a + listPathDist d a l₁ := by
      cases l₁ with
      | nil =>
        simp only [listPathDist, add_zero]
        exact hd.nonneg s a
      | cons b rest =>
        simp only [listPathDist]
        linarith [hd.triangle s a b]
    calc listPathDist d s l₁
        ≤ d s a + listPathDist d a l₁ := htri
      _ ≤ d s a + listPathDist d a l₂ := by linarith [ih a]
      _ = listPathDist d s (a :: l₂) := rfl
  | @cons_cons l₁ l₂ a _ ih =>
    intro s
    simp only [listPathDist]
    linarith [ih a]

/-- `listPathDist` along a walk's support equals the sum of edge distances along the walk. -/
private lemma listPathDist_walk_support {G : SimpleGraph V} {d : V → V → ℝ}
    (hd : IsBoundedSemiMetric d) {u v : V} (w : G.Walk u v) :
    listPathDist d u w.support.tail = (w.edges.map (sym2Dist d)).sum := by
  induction w with
  | nil => simp [listPathDist]
  | @cons a b c hab p ih =>
    have hsupp : (Walk.cons hab p).support.tail = b :: p.support.tail := by
      cases p with
      | nil => rfl
      | cons _ _ => rfl
    rw [hsupp]
    simp only [listPathDist, Walk.edges_cons, List.map_cons, List.sum_cons, hd.sym2Dist_mk]
    linarith

/-- Sum of consecutive `d`-distances along a nonempty list `L` equals `listPathDist`. -/
private lemma sum_fin_list_eq_listPathDist {W : Type*} (d : W → W → ℝ) :
    ∀ (L : List W) (hL_ne : L ≠ []),
      ∑ i : Fin (L.length - 1), d (L.get ⟨i.1, by omega⟩) (L.get ⟨i.1 + 1, by omega⟩) =
        listPathDist d (L.head hL_ne) L.tail
  | [], hne => (hne rfl).elim
  | [x], _ => by simp [listPathDist]
  | x :: y :: ys, _ => by
    have ih := sum_fin_list_eq_listPathDist d (y :: ys) (List.cons_ne_nil y ys)
    simp only [List.head_cons, List.tail_cons, listPathDist] at ih ⊢
    have hlen : (x :: y :: ys).length = ys.length + 2 := rfl
    have hlen2 : (y :: ys).length = ys.length + 1 := rfl
    have hcast :
        ∑ i : Fin ((x :: y :: ys).length - 1),
            d ((x :: y :: ys).get ⟨i.1, by omega⟩)
              ((x :: y :: ys).get ⟨i.1 + 1, by omega⟩) =
          ∑ i : Fin ((y :: ys).length - 1 + 1),
            d ((x :: y :: ys).get ⟨i.1, by omega⟩)
              ((x :: y :: ys).get ⟨i.1 + 1, by omega⟩) :=
      Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcast, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [← ih]
    rfl

/-- Every finite tree `T` rooted at `r` admits a closed walk from `r` to `r` visiting all
vertices whose total `d`-edge-weight is at most twice the `d`-edge-weight of `T`. -/
private lemma exists_closed_walk_covering_tree :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
      Fintype.card W = n → T.IsTree → ∀ (d : W → W → ℝ), IsBoundedSemiMetric d → ∀ r : W,
      ∃ w : T.Walk r r,
        (∀ v : W, v ∈ w.support) ∧
        (w.edges.map (sym2Dist d)).sum ≤ 2 * ∑ e ∈ T.edgeFinset, sym2Dist d e := by
  intro n
  induction n with
  | zero =>
    intro W _ T _ hcard hT
    exfalso
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | succ m ih =>
    intro W _ T _ hcard hT d hd r
    classical
    by_cases hm : m = 0
    · subst hm
      have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨Walk.nil, fun v ↦ ?_, ?_⟩
      · rw [Subsingleton.elim v r]
        simp
      · simp only [Walk.edges_nil, List.map_nil, List.sum_nil]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ ↦ (hd.sym2Dist_mem_Icc e).1)
    · have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, b, hab, ha_deg, hb_deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ ℓ : W, ℓ ≠ r ∧ T.degree ℓ = 1 := by
        by_cases har : a = r
        · exact ⟨b, fun hbr ↦ hab (har.trans hbr.symm), hb_deg⟩
        · exact ⟨a, har, ha_deg⟩
      obtain ⟨ℓ, hℓr, hℓdeg⟩ := hex_leaf
      obtain ⟨p, hℓp, hℓuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hℓdeg
      have hpℓ : p ≠ ℓ := hℓp.ne.symm
      let W' := ({ℓ}ᶜ : Set W)
      let T' : SimpleGraph W' := T.induce W'
      have hT'_conn : T'.Connected := hT.connected.induce_compl_singleton_of_degree_eq_one hℓdeg
      have hT'_tree : T'.IsTree := ⟨hT'_conn, hT.isAcyclic.induce W'⟩
      have hcard' : Fintype.card W' = m := by
        have := Fintype.card_subtype_compl (fun x : W ↦ x = ℓ)
        simp only [Fintype.card_unique] at this
        have heq : Fintype.card W' = Fintype.card {x : W // ¬x = ℓ} := rfl
        omega
      let d' : W' → W' → ℝ := fun x y ↦ d x.1 y.1
      have hd' : IsBoundedSemiMetric d' :=
        ⟨fun u ↦ hd.self_eq_zero u.1, fun u v ↦ hd.symm u.1 v.1,
         fun u v ↦ hd.nonneg u.1 v.1, fun u v ↦ hd.le_one u.1 v.1,
         fun u v w ↦ hd.triangle u.1 v.1 w.1⟩
      have hr' : r ∈ W' := hℓr.symm
      have hp' : p ∈ W' := hpℓ
      obtain ⟨w', hw'_cov, hw'_wt⟩ := ih T' hcard' hT'_tree d' hd' ⟨r, hr'⟩
      let emb : T' →g T := (SimpleGraph.Embedding.induce W').toHom
      let w0 : T.Walk r r := w'.map emb
      have hw0_supp : w0.support = w'.support.map emb := Walk.support_map emb w'
      have hp_mem : p ∈ w0.support := by
        rw [hw0_supp, List.mem_map]
        exact ⟨⟨p, hp'⟩, hw'_cov ⟨p, hp'⟩, rfl⟩
      let w₁ : T.Walk r p := w0.takeUntil p hp_mem
      let w₂ : T.Walk p r := w0.dropUntil p hp_mem
      let loop : T.Walk p p := Walk.cons hℓp.symm (Walk.cons hℓp Walk.nil)
      let w : T.Walk r r := w₁.append (loop.append w₂)
      have hw_supp_eq : w.support = w₁.support ++ ℓ :: p :: w₂.support.tail := by
        simp [w, loop, Walk.support_append, Walk.support_cons]
      refine ⟨w, ?_, ?_⟩
      · intro v
        rw [hw_supp_eq, List.mem_append, List.mem_cons, List.mem_cons]
        by_cases hvℓ : v = ℓ
        · exact Or.inr (Or.inl hvℓ)
        · have hv0 : v ∈ w0.support := by
            rw [hw0_supp, List.mem_map]
            exact ⟨⟨v, hvℓ⟩, hw'_cov ⟨v, hvℓ⟩, rfl⟩
          have hspec : w₁.append w₂ = w0 := Walk.take_spec w0 hp_mem
          rw [← hspec, Walk.support_append, List.mem_append] at hv0
          rcases hv0 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr h2))
      · have hspec : w₁.append w₂ = w0 := Walk.take_spec w0 hp_mem
        have hw_edges : (w.edges.map (sym2Dist d)).sum =
            (w0.edges.map (sym2Dist d)).sum + 2 * sym2Dist d s(p, ℓ) := by
          have h0 : (w0.edges.map (sym2Dist d)).sum =
              (w₁.edges.map (sym2Dist d)).sum + (w₂.edges.map (sym2Dist d)).sum := by
            rw [← hspec, Walk.edges_append, List.map_append, List.sum_append]
          simp only [w, loop, Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.map_append,
            List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
            Sym2.eq_swap]
          linarith
        have hw0_edges : w0.edges = w'.edges.map (Sym2.map emb) := Walk.edges_map emb w'
        have hw0_eq : (w0.edges.map (sym2Dist d)).sum = (w'.edges.map (sym2Dist d')).sum := by
          rw [hw0_edges, List.map_map]
          congr 1
          apply List.map_congr_left
          intro e _
          induction e using Sym2.ind with
          | _ x y =>
            change sym2Dist d s(x.1, y.1) = sym2Dist d' s(x, y)
            rw [hd.sym2Dist_mk, hd'.sym2Dist_mk]
        have hsum_edges :
            ∑ e ∈ T'.edgeFinset, sym2Dist d' e + sym2Dist d s(p, ℓ) =
              ∑ e ∈ T.edgeFinset, sym2Dist d e := by
          have hinj : Function.Injective (Sym2.map (Subtype.val : W' → W)) :=
            Sym2.map.injective Subtype.val_injective
          have himg : T'.edgeFinset.image (Sym2.map Subtype.val) =
              T.edgeFinset.erase s(p, ℓ) := by
            ext e
            induction e using Sym2.ind with
            | _ x y =>
              simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, Finset.mem_erase,
                SimpleGraph.mem_edgeSet]
              constructor
              · rintro ⟨e', he', heq⟩
                induction e' using Sym2.ind with
                | _ x' y' =>
                  have hx' : x'.1 ≠ ℓ := x'.2
                  have hy' : y'.1 ≠ ℓ := y'.2
                  have hadj : T.Adj x'.1 y'.1 := he'
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · refine ⟨?_, hadj⟩
                    intro hmk
                    rcases Sym2.eq_iff.mp hmk with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hy' h2
                    · exact hx' h1
                  · refine ⟨?_, hadj.symm⟩
                    intro hmk
                    rcases Sym2.eq_iff.mp hmk with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hx' h2
                    · exact hy' h1
              · rintro ⟨hne, hadj⟩
                have hxℓ : x ≠ ℓ := by
                  intro rfl
                  have hyp : y = p := hℓuniq y hadj
                  subst hyp
                  exact hne Sym2.eq_swap
                have hyℓ : y ≠ ℓ := by
                  intro rfl
                  have hxp : x = p := hℓuniq x hadj.symm
                  subst hxp
                  exact hne rfl
                exact ⟨s(⟨x, hxℓ⟩, ⟨y, hyℓ⟩), hadj, rfl⟩
          have hmem_pℓ : s(p, ℓ) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hℓp.symm
          have hsum_img :
              ∑ e ∈ T'.edgeFinset, sym2Dist d' e =
                ∑ e ∈ T'.edgeFinset.image (Sym2.map Subtype.val), sym2Dist d e := by
            rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
            apply Finset.sum_congr rfl
            intro e _
            induction e using Sym2.ind with
            | _ x y =>
              change sym2Dist d' s(x, y) = sym2Dist d s(x.1, y.1)
              rw [hd.sym2Dist_mk, hd'.sym2Dist_mk]
          rw [hsum_img, himg, Finset.sum_erase_add _ _ hmem_pℓ]
        linarith

/-- Given a finite tree `T` on `W`, a bounded semi-metric `d`, and a nonempty subset `S ⊆ W`,
there exists a tree `U` on `S` whose total `d`-edge-weight is at most `2` times the `d`-edge-weight
of `T`. -/
private lemma exists_tree_on_subset_weight_le_two_mul {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {d : W → W → ℝ} (hd : IsBoundedSemiMetric d) {S : Finset W} (hS : S.Nonempty) :
    ∃ U : SimpleGraph S, U.IsTree ∧
      ∑ᶠ e ∈ U.edgeSet, sym2Dist d (Sym2.map Subtype.val e) ≤
        2 * ∑ᶠ e ∈ T.edgeSet, sym2Dist d e := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨r, hrS⟩ := hS
  obtain ⟨w, hw_cov, hw_wt⟩ :=
    exists_closed_walk_covering_tree (Fintype.card W) T rfl hT d hd r
  let L : List W := (w.support.filter (· ∈ S)).dedup
  have hL_sub : L.Sublist w.support := (List.dedup_sublist _).trans List.filter_sublist
  have hL_nodup : L.Nodup := List.nodup_dedup _
  have hL_mem : ∀ x : W, x ∈ L ↔ x ∈ S := by
    intro x
    simp [L, hw_cov x]
  have hL_ne : L ≠ [] := by
    intro hemp
    have : r ∈ L := (hL_mem r).mpr hrS
    simp [hemp] at this
  have hL_pos : 0 < L.length := List.length_pos_iff.mpr hL_ne
  let eFin : Fin L.length ≃ S :=
    Equiv.ofBijective (fun i ↦ ⟨L.get i, (hL_mem _).mp (List.get_mem L i)⟩) ⟨by
      intro i j hij
      exact hL_nodup.get_inj_iff.mp (congrArg Subtype.val hij), by
      intro ⟨x, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem x).mpr hx)
      exact ⟨⟨i, hi⟩, rfl⟩⟩
  let P : SimpleGraph (Fin L.length) := SimpleGraph.pathGraph L.length
  let U : SimpleGraph S := P.map eFin.toEmbedding
  have hP_tree : P.IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  have hiso : P ≃g U := SimpleGraph.Iso.map eFin P
  have hU_tree : U.IsTree := hiso.isTree_iff.mp hP_tree
  refine ⟨U, hU_tree, ?_⟩
  rw [← U.coe_edgeFinset, finsum_mem_coe_finset, ← T.coe_edgeFinset, finsum_mem_coe_finset]
  have hU_sum :
      ∑ e ∈ U.edgeFinset, sym2Dist d (Sym2.map Subtype.val e) =
        ∑ i : Fin (L.length - 1),
          d (L.get ⟨i.1, by omega⟩) (L.get ⟨i.1 + 1, by omega⟩) := by
    have hP_edges : P.edgeFinset =
        Finset.univ.image (fun i : Fin (L.length - 1) ↦
          s((⟨i.1, by omega⟩ : Fin L.length), (⟨i.1 + 1, by omega⟩ : Fin L.length))) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
          Finset.mem_univ, true_and, P, SimpleGraph.pathGraph_adj]
        constructor
        · rintro (h | h)
          · refine ⟨⟨a.1, by omega⟩, ?_⟩
            have ha' : (⟨a.1, by omega⟩ : Fin L.length) = a := Fin.ext rfl
            have hb' : (⟨a.1 + 1, by omega⟩ : Fin L.length) = b := Fin.ext h
            rw [ha', hb']
          · refine ⟨⟨b.1, by omega⟩, ?_⟩
            have hb' : (⟨b.1, by omega⟩ : Fin L.length) = b := Fin.ext rfl
            have ha' : (⟨b.1 + 1, by omega⟩ : Fin L.length) = a := Fin.ext h
            rw [hb', ha', Sym2.eq_swap]
        · rintro ⟨i, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left
            have ha' : i.1 = a.1 := congrArg Fin.val ha
            have hb' : i.1 + 1 = b.1 := congrArg Fin.val hb
            omega
          · right
            have ha' : i.1 = b.1 := congrArg Fin.val ha
            have hb' : i.1 + 1 = a.1 := congrArg Fin.val hb
            omega
    have hU_edges : U.edgeFinset = P.edgeFinset.image (Sym2.map eFin) := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, U, SimpleGraph.edgeSet_map,
        Set.mem_image]
      rfl
    rw [hU_edges, Finset.sum_image (fun a _ b _ h ↦ Sym2.map.injective eFin.injective h),
      hP_edges, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      change sym2Dist d s((eFin ⟨i.1, by omega⟩).1, (eFin ⟨i.1 + 1, by omega⟩).1) = _
      rw [hd.sym2Dist_mk]
      rfl
    · intro i _ j _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (congrArg (Fin.val (n := L.length)) h1)
      · have h1' : i.1 = j.1 + 1 := congrArg (Fin.val (n := L.length)) h1
        have h2' : i.1 + 1 = j.1 := congrArg (Fin.val (n := L.length)) h2
        omega
  have hsum_eq_list := sum_fin_list_eq_listPathDist d L hL_ne
  have hL_dist_le : listPathDist d (L.head hL_ne) L.tail ≤ listPathDist d r w.support.tail := by
    have hcons : L.head hL_ne :: L.tail = L := List.cons_head_tail hL_ne
    have hsub2 : L.Sublist (r :: w.support.tail) := by
      have hw_hd : w.support = r :: w.support.tail := by
        cases w with
        | nil => rfl
        | cons _ _ => rfl
      rwa [← hw_hd]
    have hle := listPathDist_sublist_le hd hsub2 r
    rw [← hcons] at hle
    simp only [listPathDist] at hle
    have hr0 : 0 ≤ d r (L.head hL_ne) := hd.nonneg r (L.head hL_ne)
    have hself : d r r = 0 := hd.self_eq_zero r
    linarith
  rw [hU_sum, hsum_eq_list]
  calc listPathDist d (L.head hL_ne) L.tail
      ≤ listPathDist d r w.support.tail := hL_dist_le
    _ = (w.edges.map (sym2Dist d)).sum := listPathDist_walk_support hd w
    _ ≤ 2 * ∑ e ∈ T.edgeFinset, sym2Dist d e := hw_wt

/-- Merging a finite family of vertex-disjoint trees on partition blocks by connecting one
representative from each block to a fixed root block yields a tree on the union. -/
theorem exists_merged_tree_on_partition {S : Type*} [Finite S] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (blk : S → ι) (i₀ : ι)
    (U : ∀ i : ι, SimpleGraph {s : S // blk s = i}) (hU : ∀ i, (U i).IsTree)
    (rep : ∀ i : ι, {s : S // blk s = i}) :
    ∃ M : SimpleGraph S, M.IsTree ∧
      ∀ (w : Sym2 S → ℝ),
        ∑ᶠ e ∈ M.edgeSet, w e =
          (∑ i : ι, ∑ᶠ e ∈ (U i).edgeSet, w (Sym2.map Subtype.val e)) +
            ∑ i ∈ Finset.univ.erase i₀, w s((rep i₀).1, (rep i).1) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let starEdges : Set (Sym2 S) :=
    {e | ∃ i : ι, i ≠ i₀ ∧ e = s((rep i₀).1, (rep i).1)}
  let blockEdges : Set (Sym2 S) :=
    {e | ∃ (i : ι) (e' : Sym2 {s : S // blk s = i}),
      e' ∈ (U i).edgeSet ∧ e = Sym2.map Subtype.val e'}
  let M : SimpleGraph S := SimpleGraph.fromEdgeSet (blockEdges ∪ starEdges)
  have hrep_ne : ∀ i : ι, i ≠ i₀ → (rep i₀).1 ≠ (rep i).1 := by
    intro i hi heq
    have h1 := (rep i₀).2
    have h2 := (rep i).2
    rw [heq] at h1
    exact hi (h2.symm.trans h1)
  have hM_adj : ∀ x y : S, M.Adj x y ↔
      (∃ (i : ι) (hx : blk x = i) (hy : blk y = i), (U i).Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (∃ i : ι, i ≠ i₀ ∧
        ((x = (rep i₀).1 ∧ y = (rep i).1) ∨ (x = (rep i).1 ∧ y = (rep i₀).1))) := by
    intro x y
    simp only [M, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_ofPred_eq, blockEdges,
      starEdges]
    constructor
    · rintro ⟨⟨i, e', he', heq⟩ | ⟨i, hi, heq⟩, _⟩
      · left
        induction e' using Sym2.ind with
        | _ a b =>
          change s(x, y) = s(a.1, b.1) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨i, a.2, b.2, he'⟩
          · exact ⟨i, b.2, a.2, he'.symm⟩
      · right
        exact ⟨i, hi, Sym2.eq_iff.mp heq⟩
    · rintro (⟨i, hx, hy, hadj⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact ⟨Or.inl ⟨i, s(⟨x, hx⟩, ⟨y, hy⟩), hadj, rfl⟩,
          fun h ↦ hadj.ne (Subtype.ext h)⟩
      · exact ⟨Or.inr ⟨i, hi, rfl⟩, hrep_ne i hi⟩
      · exact ⟨Or.inr ⟨i, hi, Sym2.eq_swap⟩, (hrep_ne i hi).symm⟩
  have hM_conn : M.Connected := by
    have : Nonempty S := ⟨(rep i₀).1⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hreach_rep : ∀ z : S, M.Reachable z (rep (blk z)).1 := by
      intro z
      obtain ⟨p⟩ := (hU (blk z)).connected ⟨z, rfl⟩ (rep (blk z))
      let hom : U (blk z) →g M :=
        ⟨Subtype.val, fun {a b} hab ↦ (hM_adj a.1 b.1).mpr (Or.inl ⟨blk z, a.2, b.2, hab⟩)⟩
      exact (p.map hom).reachable
    have hreach_root : ∀ i : ι, M.Reachable (rep i).1 (rep i₀).1 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; exact Reachable.refl _
      · exact ((hM_adj _ _).mpr (Or.inr ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩)).reachable
    exact ((hreach_rep x).trans (hreach_root (blk x))).trans
      ((hreach_rep y).trans (hreach_root (blk y))).symm
  have hdisj : Disjoint blockEdges starEdges := by
    rw [Set.disjoint_left]
    rintro e ⟨i, e', _, rfl⟩ ⟨j, hj, heq⟩
    induction e' using Sym2.ind with
    | _ a b =>
      change s(a.1, b.1) = s((rep i₀).1, (rep j).1) at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : i₀ = i := by rw [← (rep i₀).2, ← ha, a.2]
        have h2 : j = i := by rw [← (rep j).2, ← hb, b.2]
        exact hj (h2.trans h1.symm)
      · have h1 : j = i := by rw [← (rep j).2, ← ha, a.2]
        have h2 : i₀ = i := by rw [← (rep i₀).2, ← hb, b.2]
        exact hj (h1.trans h2.symm)
  have hM_edgeSet : M.edgeSet = blockEdges ∪ starEdges := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, M, SimpleGraph.fromEdgeSet_adj,
        and_iff_left_iff_imp]
      rintro (⟨i, e', he', heq⟩ | ⟨i, hi, heq⟩)
      · induction e' using Sym2.ind with
        | _ a b =>
          change s(x, y) = s(a.1, b.1) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact fun h ↦ he'.ne (Subtype.ext h)
          · exact fun h ↦ he'.ne (Subtype.ext h.symm)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hrep_ne i hi
        · exact (hrep_ne i hi).symm
  have hsum_any : ∀ w : Sym2 S → ℝ,
      ∑ᶠ e ∈ M.edgeSet, w e =
        (∑ i : ι, ∑ᶠ e ∈ (U i).edgeSet, w (Sym2.map Subtype.val e)) +
          ∑ i ∈ Finset.univ.erase i₀, w s((rep i₀).1, (rep i).1) := by
    intro w
    have hM_fin : M.edgeFinset =
        (Finset.univ.biUnion fun i : ι ↦ (U i).edgeFinset.image (Sym2.map Subtype.val)) ∪
          (Finset.univ.erase i₀).image (fun i : ι ↦ s((rep i₀).1, (rep i).1)) := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, hM_edgeSet]
      simp only [Set.mem_union, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_image, SimpleGraph.mem_edgeFinset, true_and, Finset.mem_erase, blockEdges,
        starEdges, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨i, e', he', rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨i, e', he', rfl⟩
        · exact Or.inr ⟨i, ⟨hi, trivial⟩, rfl⟩
      · rintro (⟨i, e', he', rfl⟩ | ⟨i, ⟨hi, _⟩, rfl⟩)
        · exact Or.inl ⟨i, e', he', rfl⟩
        · exact Or.inr ⟨i, hi, rfl⟩
    rw [← M.coe_edgeFinset, finsum_mem_coe_finset, hM_fin, Finset.sum_union]
    · congr 1
      · rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro i _
          rw [← (U i).coe_edgeFinset, finsum_mem_coe_finset,
            Finset.sum_image (fun a _ b _ h ↦ Sym2.map.injective Subtype.val_injective h)]
        · intro i _ j _ hij
          change Disjoint ((U i).edgeFinset.image (Sym2.map Subtype.val))
            ((U j).edgeFinset.image (Sym2.map Subtype.val))
          rw [Finset.disjoint_left]
          intro e hei hej
          obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hei
          obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp hej
          induction e₁ using Sym2.ind with
          | _ a b =>
            induction e₂ using Sym2.ind with
            | _ c d =>
              change s(c.1, d.1) = s(a.1, b.1) at heq
              rcases Sym2.eq_iff.mp heq with ⟨hca, _⟩ | ⟨hcb, _⟩
              · exact hij (a.2.symm.trans (hca ▸ c.2))
              · exact hij (b.2.symm.trans (hcb ▸ c.2))
      · rw [Finset.sum_image]
        intro i hi j hj heq
        have hj₀ : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (rep i).2.symm.trans (h2 ▸ (rep j).2)
        · exact (hrep_ne j hj₀ h1).elim
    · rw [Finset.disjoint_left]
      intro e he1 he2
      have hb : e ∈ blockEdges := by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he1
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hi
        exact ⟨i, e', SimpleGraph.mem_edgeFinset.mp he', rfl⟩
      have hs : e ∈ starEdges := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he2
        exact ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩
      exact Set.disjoint_left.mp hdisj hb hs
  have hM_card : Nat.card M.edgeSet + 1 = Nat.card S := by
    have hsum1 := hsum_any (fun _ ↦ (1 : ℝ))
    rw [← M.coe_edgeFinset, finsum_mem_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
    have h1 : ∀ i : ι, ∑ᶠ e ∈ (U i).edgeSet, (1 : ℝ) = ((U i).edgeFinset.card : ℝ) := by
      intro i
      rw [← (U i).coe_edgeFinset, finsum_mem_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [h1] at hsum1
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum1
    have hcard_blocks :
        ∑ i : ι, ((U i).edgeFinset.card + 1) = Fintype.card S := by
      have htree_c : ∀ i : ι, (U i).edgeFinset.card + 1 = Fintype.card {s : S // blk s = i} :=
        fun i ↦ (hU i).card_edgeFinset
      simp_rw [htree_c]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨_, s⟩ ↦ s.1
          invFun := fun s ↦ ⟨blk s, ⟨s, rfl⟩⟩
          left_inv := fun ⟨i, ⟨s, hs⟩⟩ ↦ by subst hs; rfl
          right_inv := fun _ ↦ rfl }
    have hι_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hsum_nat : (M.edgeFinset.card : ℝ) + 1 = (Fintype.card S : ℝ) := by
      have hcb_r : ((∑ i : ι, ((U i).edgeFinset.card + 1) : ℕ) : ℝ) = (Fintype.card S : ℝ) := by
        exact_mod_cast hcard_blocks
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_sum] at hcb_r
      have hcast_sub : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
        rw [Nat.cast_sub hι_pos, Nat.cast_one]
      rw [hcast_sub] at hsum1
      linarith
    have hnat : M.edgeFinset.card + 1 = Fintype.card S := by exact_mod_cast hsum_nat
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact hnat
  exact ⟨M, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hM_conn, hM_card⟩, hsum_any⟩

/-- **Claim (Nagarajan–Ravi 2010)** (`main.tex:409-411`): For any `Relaxed LP` feasible solution
`d*`, every `S_i`-Steiner tree `T` in the complete graph `⊤` (and in particular in `I.G`) has
length at least `r_i - 1` under the rescaled metric `d = min (2 · d*) 1`. -/
theorem steinerTree_length_ge_req_sub_one [Finite V] {g : ℕ} {I : RequirementCutInstance V g}
    {d : V → V → ℝ} (hd : IsRelaxedLPFeasible I d) (i : Fin g)
    {T : (⊤ : SimpleGraph V).Subgraph} (hT : IsSteinerTree (⊤ : SimpleGraph V) (I.terminals i) T) :
    ((I.req i - 1 : ℕ) : ℝ) ≤ steinerTreeLength T (sym2Dist (scaledMetric d)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype T.verts := Fintype.ofFinite T.verts
  obtain ⟨hd_met, hd_trees⟩ := (isRelaxedLPFeasible_iff I d).mp hd
  let dT : T.verts → T.verts → ℝ := fun u v ↦ d u.1 v.1
  have hdT : IsBoundedSemiMetric dT :=
    ⟨fun u ↦ hd_met.self_eq_zero u.1, fun u v ↦ hd_met.symm u.1 v.1,
     fun u v ↦ hd_met.nonneg u.1 v.1, fun u v ↦ hd_met.le_one u.1 v.1,
     fun u v w ↦ hd_met.triangle u.1 v.1 w.1⟩
  let heavy : Set (Sym2 T.verts) := {e ∈ T.coe.edgeSet | 1 ≤ 2 * sym2Dist dT e}
  let F : SimpleGraph T.verts := T.coe.deleteEdges heavy
  have hF_acyc : F.IsAcyclic := hT.isTree.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  let blk : I.terminals i → F.ConnectedComponent := fun s ↦
    F.connectedComponentMk ⟨s.1, hT.subset_verts s.2⟩
  let active : Finset F.ConnectedComponent := Finset.univ.image blk
  have hact_ne : active.Nonempty := by
    obtain ⟨s, hs⟩ := I.terminals_nonempty i
    exact ⟨blk ⟨s, hs⟩, Finset.mem_image_of_mem blk (Finset.mem_univ _)⟩
  let blkAct : I.terminals i → active := fun s ↦
    ⟨blk s, Finset.mem_image_of_mem blk (Finset.mem_univ _)⟩
  have hsurj : Function.Surjective blkAct := by
    rintro ⟨c, hc⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨s, rfl⟩
  have hex_blk : ∀ c : active,
      ∃ (U : SimpleGraph {s : I.terminals i // blkAct s = c}),
        U.IsTree ∧
        ∑ᶠ e ∈ U.edgeSet, sym2Dist d (Sym2.map (fun s ↦ s.1.1) e) ≤
          2 * ∑ᶠ e ∈ c.1.toSimpleGraph.edgeSet,
            sym2Dist d (Sym2.map (fun x : c.1.supp ↦ x.1.1) e) := by
    intro c
    let Sc : Finset c.1.supp :=
      Finset.univ.filter fun x : c.1.supp ↦ (x.1 : V) ∈ I.terminals i
    have hSc_ne : Sc.Nonempty := by
      obtain ⟨s, hs⟩ := hsurj c
      have hmem : (⟨s.1, hT.subset_verts s.2⟩ : T.verts) ∈ c.1.supp := by
        change F.connectedComponentMk ⟨s.1, hT.subset_verts s.2⟩ = c.1
        exact congrArg Subtype.val hs
      exact ⟨⟨⟨s.1, hT.subset_verts s.2⟩, hmem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
    let dc : c.1.supp → c.1.supp → ℝ := fun u v ↦ d u.1.1 v.1.1
    have hdc : IsBoundedSemiMetric dc :=
      ⟨fun u ↦ hd_met.self_eq_zero u.1.1, fun u v ↦ hd_met.symm u.1.1 v.1.1,
       fun u v ↦ hd_met.nonneg u.1.1 v.1.1, fun u v ↦ hd_met.le_one u.1.1 v.1.1,
       fun u v w ↦ hd_met.triangle u.1.1 v.1.1 w.1⟩
    obtain ⟨Uc, hUc_tree, hUc_wt⟩ :=
      exists_tree_on_subset_weight_le_two_mul (hF_acyc.isTree_connectedComponent c.1) hdc hSc_ne
    let eqv : Sc ≃ {s : I.terminals i // blkAct s = c} :=
      { toFun := fun ⟨⟨⟨v, hvT⟩, hvc⟩, hvS⟩ ↦
          ⟨⟨v, (Finset.mem_filter.mp hvS).2⟩, Subtype.ext hvc⟩
        invFun := fun ⟨⟨v, hvS⟩, hvc⟩ ↦
          ⟨⟨⟨v, hT.subset_verts hvS⟩, congrArg Subtype.val hvc⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let U : SimpleGraph {s : I.terminals i // blkAct s = c} := Uc.map eqv.toEmbedding
    have hiso : Uc ≃g U := SimpleGraph.Iso.map eqv Uc
    refine ⟨U, hiso.isTree_iff.mp hUc_tree, ?_⟩
    have hU_sum :
        ∑ᶠ e ∈ U.edgeSet, sym2Dist d (Sym2.map (fun s ↦ s.1.1) e) =
          ∑ᶠ e ∈ Uc.edgeSet, sym2Dist dc (Sym2.map Subtype.val e) := by
      rw [← U.coe_edgeFinset, finsum_mem_coe_finset, ← Uc.coe_edgeFinset, finsum_mem_coe_finset]
      have hU_edges : U.edgeFinset = Uc.edgeFinset.image (Sym2.map eqv) := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, U, SimpleGraph.edgeSet_map,
          Set.mem_image]
        rfl
      rw [hU_edges, Finset.sum_image (fun a _ b _ h ↦ Sym2.map.injective eqv.injective h)]
      apply Finset.sum_congr rfl
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        change sym2Dist d s((eqv a).1.1, (eqv b).1.1) = sym2Dist dc s(a.1, b.1)
        rw [hd_met.sym2Dist_mk, hdc.sym2Dist_mk]
        rfl
    have hC_sum :
        ∑ᶠ e ∈ c.1.toSimpleGraph.edgeSet, sym2Dist dc e =
          ∑ᶠ e ∈ c.1.toSimpleGraph.edgeSet,
            sym2Dist d (Sym2.map (fun x : c.1.supp ↦ x.1.1) e) := by
      rw [← c.1.toSimpleGraph.coe_edgeFinset, finsum_mem_coe_finset, finsum_mem_coe_finset]
      apply Finset.sum_congr rfl
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        change sym2Dist dc s(a, b) = sym2Dist d s(a.1.1, b.1.1)
        rw [hd_met.sym2Dist_mk, hdc.sym2Dist_mk]
    rw [hU_sum, ← hC_sum]
    exact hUc_wt
  choose U hU_tree hU_wt using hex_blk
  have hex_rep : ∀ c : active, Nonempty {s : I.terminals i // blkAct s = c} := fun c ↦
    let ⟨s, hs⟩ := hsurj c; ⟨⟨s, hs⟩⟩
  let rep : ∀ c : active, {s : I.terminals i // blkAct s = c} := fun c ↦ (hex_rep c).some
  let c₀ : active := ⟨hact_ne.choose, hact_ne.choose_spec⟩
  obtain ⟨M, hM_tree, hM_sum⟩ := exists_merged_tree_on_partition blkAct c₀ U hU_tree rep
  have hLP : ((I.req i - 1 : ℕ) : ℝ) ≤
      ∑ᶠ e ∈ M.edgeSet, sym2Dist d (Sym2.map Subtype.val e) := hd_trees i M hM_tree
  have hM_eq := hM_sum (fun e ↦ sym2Dist d (Sym2.map Subtype.val e))
  have hstar_le :
      ∑ c ∈ Finset.univ.erase c₀,
          sym2Dist d (Sym2.map Subtype.val s((rep c₀).1, (rep c).1)) ≤
        ((active.card - 1 : ℕ) : ℝ) := by
    calc ∑ c ∈ Finset.univ.erase c₀,
            sym2Dist d (Sym2.map Subtype.val s((rep c₀).1, (rep c).1))
        ≤ ∑ _c ∈ Finset.univ.erase c₀, (1 : ℝ) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          exact (hd_met.sym2Dist_mem_Icc _).2
      _ = ((Finset.univ.erase c₀).card : ℝ) := by simp
      _ = ((active.card - 1 : ℕ) : ℝ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_coe]
  have hact_le_heavy : active.card - 1 ≤ heavy.ncard := by
    have hcomp_le : active.card ≤ Nat.card F.ConnectedComponent := by
      have : Fintype F.ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ active
    have hF_eq : F.edgeSet.ncard + Nat.card F.ConnectedComponent = Nat.card T.verts :=
      hF_acyc.ncard_edgeSet_add_card_connectedComponent
    have hT_eq : T.coe.edgeSet.ncard + 1 = Nat.card T.verts := hT.isTree.ncard_edgeSet_add_one
    have hheavy_sub : heavy ⊆ T.coe.edgeSet := fun _ h ↦ h.1
    have hF_edge : F.edgeSet = T.coe.edgeSet \ heavy := SimpleGraph.edgeSet_deleteEdges heavy
    have hdiff : F.edgeSet.ncard + heavy.ncard = T.coe.edgeSet.ncard := by
      rw [hF_edge]
      exact Set.ncard_sdiff_add_ncard_of_subset hheavy_sub (Set.toFinite _)
    omega
  have hcomp_sum_le :
      ∑ c : active,
          (2 * ∑ᶠ e ∈ c.1.toSimpleGraph.edgeSet,
            sym2Dist d (Sym2.map (fun x : c.1.supp ↦ x.1.1) e)) ≤
        ∑ e ∈ F.edgeFinset, 2 * sym2Dist dT e := by
    rw [← Finset.mul_sum]
    have hinner :
        ∑ c : active,
            ∑ᶠ e ∈ c.1.toSimpleGraph.edgeSet,
              sym2Dist d (Sym2.map (fun x : c.1.supp ↦ x.1.1) e) ≤
          ∑ e ∈ F.edgeFinset, sym2Dist dT e := by
      have hdisj_c : ∀ c₁ c₂ : active, c₁ ≠ c₂ →
          Disjoint (c₁.1.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val))
            (c₂.1.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)) := by
        intro c₁ c₂ hne
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h2
        induction e₁ using Sym2.ind with
        | _ a b =>
          induction e₂ using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) = s(a.1, b.1) at heq
            rcases Sym2.eq_iff.mp heq with ⟨hxa, _⟩ | ⟨hxb, _⟩
            · have ha : F.connectedComponentMk a.1 = c₁.1 := a.2
              have hx : F.connectedComponentMk x.1 = c₂.1 := x.2
              rw [hxa] at hx
              exact hne (Subtype.ext (ha.symm.trans hx))
            · have hb : F.connectedComponentMk b.1 = c₁.1 := b.2
              have hx : F.connectedComponentMk x.1 = c₂.1 := x.2
              rw [hxb] at hx
              exact hne (Subtype.ext (hb.symm.trans hx))
      have hsub_F :
          (Finset.univ.biUnion fun c : active ↦
            c.1.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)) ⊆ F.edgeFinset := by
        intro e he
        obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hc
        induction e' using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he' ⊢
          exact he'
      have hbi_eq :
          ∑ c : active,
              ∑ᶠ e ∈ c.1.toSimpleGraph.edgeSet,
                sym2Dist d (Sym2.map (fun x : c.1.supp ↦ x.1.1) e) =
            ∑ e ∈ Finset.univ.biUnion (fun c : active ↦
              c.1.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)), sym2Dist dT e := by
        rw [Finset.sum_biUnion (fun c₁ _ c₂ _ hne ↦ hdisj_c c₁ c₂ hne)]
        apply Finset.sum_congr rfl
        intro c _
        rw [← c.1.toSimpleGraph.coe_edgeFinset, finsum_mem_coe_finset,
          Finset.sum_image (fun a _ b _ h ↦ Sym2.map.injective Subtype.val_injective h)]
        apply Finset.sum_congr rfl
        intro e _
        induction e using Sym2.ind with
        | _ a b =>
          change sym2Dist d s(a.1.1, b.1.1) = sym2Dist dT s(a.1, b.1)
          rw [hd_met.sym2Dist_mk, hdT.sym2Dist_mk]
      rw [hbi_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_F
        fun e _ _ ↦ (hdT.sym2Dist_mem_Icc e).1
    rw [← Finset.mul_sum]
    linarith
  have hscaled_sum :
      (∑ e ∈ F.edgeFinset, 2 * sym2Dist dT e) + (heavy.ncard : ℝ) =
        steinerTreeLength T (sym2Dist (scaledMetric d)) := by
    rw [steinerTreeLength_eq_sum]
    have hT_map : T.edgeSet.toFinset = T.coe.edgeFinset.image (Sym2.map Subtype.val) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_toFinset, Finset.mem_image, SimpleGraph.mem_edgeFinset]
        constructor
        · intro hxy
          exact ⟨s(⟨x, T.edge_vert hxy⟩, ⟨y, T.edge_vert hxy.symm⟩), hxy, rfl⟩
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : T.Adj a.1 b.1 := he'
            change s(a.1, b.1) = s(x, y) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
    rw [hT_map, Finset.sum_image (fun a _ b _ h ↦ Sym2.map.injective Subtype.val_injective h)]
    have hpart : T.coe.edgeFinset = F.edgeFinset ∪ heavy.toFinset := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, Set.mem_toFinset, F,
        SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, heavy, Set.mem_ofPred_eq]
      tauto
    have hdisj_fh : Disjoint F.edgeFinset heavy.toFinset := by
      rw [Finset.disjoint_left]
      intro e heF heH
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at heF
      exact heF.2 (Set.mem_toFinset.mp heH)
    rw [hpart, Finset.sum_union hdisj_fh]
    congr 1
    · apply Finset.sum_congr rfl
      intro e heF
      have heH : e ∉ heavy := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at heF
        exact heF.2
      have heT : e ∈ T.coe.edgeSet := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at heF
        exact heF.1
      have hlt : 2 * sym2Dist dT e < 1 := by
        by_contra hge
        push Not at hge
        exact heH ⟨heT, hge⟩
      induction e using Sym2.ind with
      | _ a b =>
        change 2 * sym2Dist dT s(a, b) = sym2Dist (scaledMetric d) s(a.1, b.1)
        rw [hdT.sym2Dist_mk] at hlt ⊢
        rw [hd_met.scaledMetric.sym2Dist_mk, scaledMetric_apply]
        exact (min_eq_left hlt.le).symm
    · rw [Set.ncard_eq_toFinset_card']
      symm
      calc ∑ e ∈ heavy.toFinset, sym2Dist (scaledMetric d) (Sym2.map Subtype.val e)
          = ∑ _e ∈ heavy.toFinset, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro e heH
            have hge : 1 ≤ 2 * sym2Dist dT e := (Set.mem_toFinset.mp heH).2
            induction e using Sym2.ind with
            | _ a b =>
              change sym2Dist (scaledMetric d) s(a.1, b.1) = 1
              rw [hd_met.scaledMetric.sym2Dist_mk, scaledMetric_apply]
              rw [hdT.sym2Dist_mk] at hge
              exact min_eq_right hge
        _ = (heavy.toFinset.card : ℝ) := by simp
  have hU_sum_le :
      ∑ c : active,
          ∑ᶠ e ∈ (U c).edgeSet,
            sym2Dist d (Sym2.map Subtype.val (Sym2.map Subtype.val e)) ≤
        ∑ e ∈ F.edgeFinset, 2 * sym2Dist dT e := by
    have hrewrite :
        ∀ c : active,
          ∑ᶠ e ∈ (U c).edgeSet,
            sym2Dist d (Sym2.map Subtype.val (Sym2.map Subtype.val e)) =
          ∑ᶠ e ∈ (U c).edgeSet, sym2Dist d (Sym2.map (fun s ↦ s.1.1) e) := by
      intro c
      rw [← (U c).coe_edgeFinset, finsum_mem_coe_finset, finsum_mem_coe_finset]
      apply Finset.sum_congr rfl
      intro e _
      rw [Sym2.map_map]
      rfl
    simp_rw [hrewrite]
    exact (Finset.sum_le_sum fun c _ ↦ hU_wt c).trans hcomp_sum_le
  have hact_le_r : ((active.card - 1 : ℕ) : ℝ) ≤ (heavy.ncard : ℝ) := by
    exact_mod_cast hact_le_heavy
  linarith

/-- Corollary of `steinerTree_length_ge_req_sub_one` for subgraphs `T : I.G.Subgraph` of the
original graph `I.G`. -/
theorem subgraph_steinerTree_length_ge_req_sub_one [Finite V] {g : ℕ}
    {I : RequirementCutInstance V g} {d : V → V → ℝ} (hd : IsRelaxedLPFeasible I d) (i : Fin g)
    {T : I.G.Subgraph} (hT : IsSteinerTree I.G (I.terminals i) T) :
    ((I.req i - 1 : ℕ) : ℝ) ≤ steinerTreeLength T (sym2Dist (scaledMetric d)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Ttop : (⊤ : SimpleGraph V).Subgraph := T.map (SimpleGraph.Hom.ofLE le_top)
  have hTtop_verts : Ttop.verts = T.verts := by
    ext v; simp [Ttop]
  have hTtop_edges : Ttop.edgeSet = T.edgeSet := by
    simp [Ttop, SimpleGraph.Subgraph.edgeSet_map]
  have hiso : T.coe ≃g Ttop.coe :=
    { toFun := fun v ↦ ⟨v.1, by rw [hTtop_verts]; exact v.2⟩
      invFun := fun v ↦ ⟨v.1, by rw [← hTtop_verts]; exact v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        simp only [Subgraph.coe_adj, Ttop, Subgraph.map_adj, SimpleGraph.Hom.coe_ofLE]
        constructor
        · rintro ⟨x, y, hxy, rfl, rfl⟩; exact hxy
        · intro h; exact ⟨a.1, b.1, h, rfl, rfl⟩ }
  have hTtop : IsSteinerTree (⊤ : SimpleGraph V) (I.terminals i) Ttop :=
    (isSteinerTree_iff _ _ _).mpr ⟨hiso.isTree_iff.mp hT.isTree, hTtop_verts.symm ▸ hT.subset_verts⟩
  have hlen : steinerTreeLength Ttop (sym2Dist (scaledMetric d)) =
      steinerTreeLength T (sym2Dist (scaledMetric d)) := by
    rw [steinerTreeLength_eq_sum, steinerTreeLength_eq_sum]
    congr 1
    ext e
    simp [hTtop_edges]
  rw [← hlen]
  exact steinerTree_length_ge_req_sub_one hd i hTtop

/-- **Counterexample to Claim 1 (`main.tex:409-411`) under the Literal `Relaxed LP`
(`main.tex:399`)**: On the triangle `K₃` (`Fin 3`) with single terminal group `S₀ = {0, 2}`
(`r₀ = 2`), the semi-metric `d*` with `d*(0, 2) = 0` and `d*(0, 1) = d*(1, 2) = 1` satisfies
`IsLiteralRelaxedLPFeasible` (every spanning tree of `G_{S₀}` touches vertex `1` and thus has
length at least `1 = r₀ - 1`), yet the `S₀`-Steiner tree `{s(0, 2)}` in `G` (and in `G_V = ⊤`)
has length `0 < 1 = r₀ - 1` under `scaledMetric d* = min (2 · d*) 1`. -/
theorem literal_relaxedLP_nagarajan_ravi_counterexample :
    ∃ (I : RequirementCutInstance (Fin 3) 1) (d : Fin 3 → Fin 3 → ℝ),
      I.G.Connected ∧
      IsLiteralRelaxedLPFeasible I d ∧
      ∃ T : I.G.Subgraph, IsSteinerTree I.G (I.terminals 0) T ∧
        steinerTreeLength T (sym2Dist (scaledMetric d)) < ((I.req 0 - 1 : ℕ) : ℝ) := by
  classical
  let I : RequirementCutInstance (Fin 3) 1 :=
    { G := ⊤
      cost := fun _ ↦ 1
      cost_nonneg := fun _ ↦ zero_le_one
      terminals := fun _ ↦ {0, 2}
      req := fun _ ↦ 2
      two_le_req := fun _ ↦ le_rfl
      req_le_card := fun _ ↦ by
        rw [Finset.card_pair]
        decide }
  let d : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if u = v then 0 else if u = 1 ∨ v = 1 then 1 else 0
  have hd_met : IsBoundedSemiMetric d :=
    { self_eq_zero := fun u ↦ by simp [d]
      symm := fun u v ↦ by
        dsimp only [d]
        fin_cases u <;> fin_cases v <;> simp
      nonneg := fun u v ↦ by
        dsimp only [d]
        fin_cases u <;> fin_cases v <;> norm_num
      le_one := fun u v ↦ by
        dsimp only [d]
        fin_cases u <;> fin_cases v <;> norm_num
      triangle := fun u v w ↦ by
        dsimp only [d]
        fin_cases u <;> fin_cases v <;> fin_cases w <;> norm_num }
  have hfeas : IsLiteralRelaxedLPFeasible I d := by
    rw [isLiteralRelaxedLPFeasible_iff]
    refine ⟨hd_met, fun i T hT ↦ ?_⟩
    rw [← T.coe_edgeFinset, finsum_mem_coe_finset]
    have ⟨w, h1w⟩ : ∃ w : Fin 3, T.Adj 1 w := by
      obtain ⟨p⟩ := hT.2.connected 1 0
      cases p with
      | cons h _ => exact ⟨_, h⟩
    have hw_ne : w ≠ 1 := h1w.ne.symm
    have he_mem : s((1 : Fin 3), w) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h1w
    have he_val : sym2Dist d s((1 : Fin 3), w) = 1 := by
      rw [hd_met.sym2Dist_mk]
      have h1_ne_w : (1 : Fin 3) ≠ w := hw_ne.symm
      simp [d, h1_ne_w]
    have hsub : ({s((1 : Fin 3), w)} : Finset (Sym2 (Fin 3))) ⊆ T.edgeFinset :=
      Finset.singleton_subset_iff.mpr he_mem
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ ↦ (hd_met.sym2Dist_mem_Icc e).1)
    rw [Finset.sum_singleton, he_val] at hle
    simpa [I] using hle
  let T : I.G.Subgraph :=
    { verts := {0, 2}
      Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      adj_sub := by
        intro u v huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [I]
      edge_vert := by
        intro u v huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      symm := ⟨fun _ _ huv ↦ by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩ }
  have hT_tree : T.coe.IsTree := by
    let φ : SimpleGraph.pathGraph 2 ≃g T.coe :=
      { toFun := fun x ↦ if x = 0 then ⟨0, by simp [T]⟩ else ⟨2, by simp [T]⟩
        invFun := fun x ↦ if x.1 = 0 then 0 else 1
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun x ↦ by
          rcases x with ⟨x, hx⟩
          simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl <;> rfl
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b <;> simp [T, SimpleGraph.pathGraph_adj] }
    exact φ.isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one 1)
  refine ⟨I, d, SimpleGraph.connected_top, hfeas, T, ?_, ?_⟩
  · exact (isSteinerTree_iff _ _ _).mpr ⟨hT_tree, by intro v hv; simpa [I, T] using hv⟩
  · rw [steinerTreeLength_eq_sum]
    have hed : T.edgeSet.toFinset = {s((0 : Fin 3), 2)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Set.mem_toFinset, Subgraph.mem_edgeSet, T, Finset.mem_singleton, Sym2.eq_iff]
    rw [hed, Finset.sum_singleton, hd_met.scaledMetric.sym2Dist_mk]
    simp [scaledMetric_apply, d, I]

end TreeDoublingAndNagarajanRavi

end Papers.arxiv_2505_21433
