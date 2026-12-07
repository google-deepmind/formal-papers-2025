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

public import Papers.arxiv_2509_26135.Defs
public import Papers.arxiv_2509_26135.QuquartObstructions

/-!
# Concrete Octic Graphs and 24-Vertex Disconnected Octic Classification

Formalization of Section IV.B.2 of `arXiv:2509.26135v3` (`d = 4` ququart subsystems):
1. **Concrete octic graphs and tripartite dimension bound**: `graphTypeC11`, `graphL70`, `graphL94`
   (`K_{4,4,4}`), orthogonal subspace dimension bounds, eight-vertex rank-`≤ 2` subsets in every
   `FOR(4)` of `graphL94`, and failure of `HasLocalSpanning 9` on `graphL94 ⊕g graphL94`.
2. **24-vertex disconnected octic `FOR(4)` classification**: A disconnected 8-regular graph `G` on
   24 vertices admits a `FOR(4)` iff `Nonempty (G ≃g (graphL94 ⊕g graphL94))`.

## Source correspondence & errata
* Figures 11–12 and Section IV.B.2 in `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).
* Figure 12 left (line 2107) has a TikZ semicolon before `(v9)--(v11) (v9)--(v12)`; including
  `{8, 10}` and `{8, 11}` gives 8-regular `graphL70`.
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace
open Finset Module

private lemma mem_span_orthogonal_of_forall {d : ℕ} {s : Set (QuditSpace d)} {v : QuditSpace d}
    (h : ∀ u ∈ s, ⟪u, v⟫_ℂ = 0) : v ∈ (Submodule.span ℂ s)ᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun _ hu ↦ Submodule.span_induction
    (fun x hx ↦ h x hx) (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu

private def mkFinEmbedding {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (g : Fin m → Fin n) (hinj : Function.Injective g)
    (hrel : ∀ i j, H.Adj (g i) (g j) ↔ G.Adj i j) : G ↪g H := ⟨⟨g, hinj⟩, hrel _ _⟩

private lemma adj_iff_of_projEq {V : Type*} {G : SimpleGraph V} {d : ℕ} {f : V → QuditSpace d}
    (hf : IsFaithfulOrthogonalRep G d f) {u v : V} (huv : ProjEq (f u) (f v)) (w : V) :
    G.Adj u w ↔ G.Adj v w := by
  simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp (hf.neighborSet_eq_of_projEq huv) w

/-! ### 2. Concrete Octic Graphs from Figures 11–12 and Tripartite Dimension Bound -/

/-- The eleven-vertex 8-regular graph without a five-clique from Figure 11. -/
abbrev graphTypeC11 : SimpleGraph (Fin 11) :=
  mkFinGraph (fun i j ↦ let a := min i.1 j.1; let b := max i.1 j.1
    (a == 0 && [1, 2, 3, 4, 5, 6, 7, 8].contains b) || (a == 1 && [2, 3, 4, 5, 6, 7, 9].contains b)
    || (a == 2 && [3, 4, 5, 8, 9, 10].contains b)
    || ((a == 3 || a == 4 || a == 5) && [6, 7, 8, 9, 10].contains b)
    || ((a == 6 || a == 7) && [8, 9, 10].contains b) || ((a == 8 || a == 9) && b == 10))
    (by decide) (by decide)

/-- The graph `graphTypeC11` is regular of degree `8`. -/
theorem isRegularOfDegree_graphTypeC11 : graphTypeC11.IsRegularOfDegree 8 := fun v ↦ by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; fin_cases v <;> decide

/-- `c4BlowupGraph` embeds as an induced subgraph into `graphTypeC11` on `{0, 1, 2, 3, 8, 9}`. -/
theorem c4BlowupGraph_embeds_graphTypeC11 : Nonempty (c4BlowupGraph ↪g graphTypeC11) :=
  ⟨mkFinEmbedding ![2, 1, 0, 3, 8, 9] (by decide) (by decide)⟩

/-- The eleven-vertex octic graph `graphTypeC11` does not admit a `FOR(4)`. -/
theorem not_hasFOR_graphTypeC11_4 : ¬ HasFOR graphTypeC11 4 :=
  not_hasFOR_of_embedding not_hasFOR_c4BlowupGraph_4 c4BlowupGraph_embeds_graphTypeC11.some

/-- The twelve-vertex 8-regular graph `L_{70}` from Figure 12 (left), including `{8, 10}` and
`{8, 11}`. -/
abbrev graphL70 : SimpleGraph (Fin 12) :=
  mkFinGraph (fun i j ↦ let a := min i.1 j.1; let b := max i.1 j.1
    (a == 0 && [1, 2, 3, 4, 5, 6, 7, 8].contains b) || (a == 1 && [2, 3, 4, 5, 6, 7, 9].contains b)
    || (a == 2 && [3, 4, 5, 6, 10, 11].contains b)
    || ((a == 3 || a == 4 || a == 5 || a == 6) && [7, 8, 9, 10, 11].contains b)
    || ((a == 7 || a == 9) && [10, 11].contains b) || (a == 8 && [9, 10, 11].contains b))
    (by decide) (by decide)

/-- The graph `graphL70` is regular of degree `8`. -/
theorem isRegularOfDegree_graphL70 : graphL70.IsRegularOfDegree 8 := fun v ↦ by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; fin_cases v <;> decide

/-- `e6ChordGraph` embeds as an induced subgraph into `graphL70` on `{0, 1, 2, 3, 8, 9}`. -/
theorem e6ChordGraph_embeds_graphL70 : Nonempty (e6ChordGraph ↪g graphL70) :=
  ⟨mkFinEmbedding ![9, 1, 3, 8, 0, 2] (by decide) (by decide)⟩

/-- The twelve-vertex octic graph `graphL70` does not admit a `FOR(4)`. -/
theorem not_hasFOR_graphL70_4 : ¬ HasFOR graphL70 4 :=
  not_hasFOR_of_embedding not_hasFOR_e6ChordGraph_4 e6ChordGraph_embeds_graphL70.some

/-- Tripartite class assignment on `Fin 12` (`{0, 9, 10, 11}`, `{1, 6, 7, 8}`, `{2, 3, 4, 5}`). -/
def graphL94Part : Fin 12 → Fin 3 := ![0, 1, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0]

/-- The twelve-vertex complete tripartite 8-regular graph `L_{94} ≅ K_{4,4,4}`. -/
def graphL94 : SimpleGraph (Fin 12) :=
  mkFinGraph (fun i j ↦ graphL94Part i != graphL94Part j) (by decide) (by decide)

instance instDecidableRelGraphL94 : DecidableRel graphL94.Adj := by delta graphL94; infer_instance

@[simp]
theorem graphL94_adj (i j : Fin 12) : graphL94.Adj i j ↔ graphL94Part i ≠ graphL94Part j := by
  simp [graphL94]

/-- The complete tripartite graph `graphL94` is regular of degree `8`. -/
theorem isRegularOfDegree_graphL94 : graphL94.IsRegularOfDegree 8 := fun v ↦ by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; fin_cases v <;> decide

/-- The complete tripartite graph `graphL94` admits a `FOR(3)`. -/
theorem hasFOR_graphL94_3 : HasFOR graphL94 3 :=
  ⟨fun i ↦ stdKet (graphL94Part i), fun i j ↦ by
    by_cases h : graphL94Part i = graphL94Part j <;> simp [h]⟩

/-- The complete tripartite graph `graphL94` admits an explicit `FOR(4)`. -/
theorem hasFOR_graphL94_4 : HasFOR graphL94 4 :=
  let f : Fin 12 → QuditSpace 4 :=
    ![ket4 1 0 0 0, ket4 0 1 0 0, ket4 0 0 1 0, ket4 0 0 1 1, ket4 0 0 1 2, ket4 0 0 1 3,
      ket4 0 1 0 0, ket4 0 1 0 0, ket4 0 1 0 0, ket4 1 0 0 0, ket4 1 0 0 0, ket4 1 0 0 0]
  ⟨f, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [f, graphL94Part] <;> norm_num⟩

/-- The disjoint union `graphL94 ⊕g graphL94` admits a `FOR(4)`. -/
theorem hasFOR_graphL94_sum_4 : HasFOR (graphL94 ⊕g graphL94) 4 := by
  let vL : Fin 3 → QuditSpace 4 := ![ket4 1 0 0 0, ket4 0 1 0 0, ket4 0 0 1 0]
  let vR : Fin 3 → QuditSpace 4 := ![ket4 1 1 1 1, ket4 1 1 (-1) (-1), ket4 1 (-1) 1 (-1)]
  refine ⟨Sum.elim (fun i ↦ vL (graphL94Part i)) (fun j ↦ vR (graphL94Part j)), ?_⟩
  rintro (i | i) (j | j) <;>
    simp only [SimpleGraph.sum_adj, Sum.elim_inl, Sum.elim_inr, graphL94_adj] <;>
    generalize graphL94Part i = a, graphL94Part j = b <;>
    fin_cases a <;> fin_cases b <;> simp [vL, vR]

private lemma finrank_sup_le_add {d : ℕ} (U V : Submodule ℂ (QuditSpace d)) :
    Module.finrank ℂ ↥(U ⊔ V) ≤ Module.finrank ℂ U + Module.finrank ℂ V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V; omega

private lemma finrank_sup_eq_add_of_orthogonal {d : ℕ} {U V : Submodule ℂ (QuditSpace d)}
    (horth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℂ = 0) :
    Module.finrank ℂ ↥(U ⊔ V) = Module.finrank ℂ U + Module.finrank ℂ V := by
  have hinf : U ⊓ V = ⊥ := eq_bot_iff.mpr fun x hx ↦
    (inner_self_eq_zero.mp (horth x hx.1 x hx.2)).symm ▸ Submodule.zero_mem ⊥
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V; rwa [hinf, finrank_bot, add_zero] at h

/-- For any finite family of pairwise orthogonal subspaces of `QuditSpace d`, the sum of their
dimensions is at most `d`. -/
theorem sum_finrank_orthogonal_submodules_le {ι : Type*} [Fintype ι] {d : ℕ}
    (W : ι → Submodule ℂ (QuditSpace d))
    (horth : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0) :
    ∑ i : ι, Module.finrank ℂ (W i) ≤ d := by
  classical
  suffices ∀ s : Finset ι, ∑ i ∈ s, Module.finrank ℂ (W i) = Module.finrank ℂ ↥(s.sup W) by
    rw [this Finset.univ]; exact (Submodule.finrank_le _).trans (by simp [finrank_euclideanSpace])
  intro s; induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, ih]
    have hle : s.sup W ≤ (W a)ᗮ := Finset.sup_le fun b hb x hx ↦
      (Submodule.mem_orthogonal (W a) x).mpr fun y hy ↦
        horth a b (fun hEq ↦ ha (hEq ▸ hb)) y hy x hx
    exact (finrank_sup_eq_add_of_orthogonal fun u hu v hv ↦
      (Submodule.mem_orthogonal (W a) v).mp (hle hv) u hu).symm

/-- For any three pairwise orthogonal subspaces of `QuditSpace d`, the sum of their dimensions is
at most `d`. -/
theorem finrank_add_three_orthogonal_le {d : ℕ} (W₁ W₂ W₃ : Submodule ℂ (QuditSpace d))
    (h12 : ∀ u ∈ W₁, ∀ v ∈ W₂, ⟪u, v⟫_ℂ = 0) (h13 : ∀ u ∈ W₁, ∀ v ∈ W₃, ⟪u, v⟫_ℂ = 0)
    (h23 : ∀ u ∈ W₂, ∀ v ∈ W₃, ⟪u, v⟫_ℂ = 0) :
    Module.finrank ℂ W₁ + Module.finrank ℂ W₂ + Module.finrank ℂ W₃ ≤ d := by
  have h := sum_finrank_orthogonal_submodules_le ![W₁, W₂, W₃] fun i j hij u hu v hv ↦
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => absurd rfl hij
    | 0, 1 => h12 u hu v hv | 0, 2 => h13 u hu v hv | 1, 2 => h23 u hu v hv
    | 1, 0 => by rw [← inner_conj_symm, h12 v hv u hu, map_zero]
    | 2, 0 => by rw [← inner_conj_symm, h13 v hv u hu, map_zero]
    | 2, 1 => by rw [← inner_conj_symm, h23 v hv u hu, map_zero]
  rwa [Fin.sum_univ_three] at h

/-- In every `FOR(4)` of `graphL94`, there is an eight-element subset of vertices whose image spans
a subspace of dimension at most `2`. -/
theorem exists_eight_finrank_le_two_of_for4_graphL94 {f : Fin 12 → QuditSpace 4}
    (hf : IsFaithfulOrthogonalRep graphL94 4 f) :
    ∃ S : Finset (Fin 12),
      S.card = 8 ∧ Module.finrank ℂ (Submodule.span ℂ (f '' (S : Set (Fin 12)))) ≤ 2 := by
  let A : Fin 3 → Finset (Fin 12) := fun k ↦ Finset.univ.filter (fun i ↦ graphL94Part i = k)
  let W : Fin 3 → Submodule ℂ (QuditSpace 4) :=
    fun k ↦ Submodule.span ℂ (f '' (A k : Set (Fin 12)))
  have hpos : ∀ k : Fin 3, 1 ≤ Module.finrank ℂ (W k) := fun k ↦ by
    let rep : Fin 3 → Fin 12 := ![0, 1, 2]
    have hle := Submodule.finrank_mono (Submodule.span_le.mpr
      (Set.singleton_subset_iff (s := (W k : Set (QuditSpace 4))).mpr
        (Submodule.subset_span (s := f '' (A k : Set (Fin 12)))
          ⟨rep k, by fin_cases k <;> decide, rfl⟩)))
    rwa [finrank_span_singleton (hf.ne_zero (rep k))] at hle
  have horth : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ∀ u ∈ W k₁, ∀ v ∈ W k₂, ⟪u, v⟫_ℂ = 0 := fun k₁ k₂ hk ↦ by
    have hsub : W k₂ ≤ (W k₁)ᗮ := Submodule.span_le.mpr (by
      rintro _ ⟨j, hj, rfl⟩; refine mem_span_orthogonal_of_forall ?_
      rintro _ ⟨i, hi, rfl⟩
      exact (hf i j).mp (by simp [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, hk]))
    exact fun u hu v hv ↦ (Submodule.mem_orthogonal (W k₁) v).mp (hsub hv) u hu
  have hsum := finrank_add_three_orthogonal_le (W 0) (W 1) (W 2)
    (horth 0 1 (by decide)) (horth 0 2 (by decide)) (horth 1 2 (by decide))
  have hpair : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → Module.finrank ℂ (W k₁) + Module.finrank ℂ (W k₂) ≤ 2 →
      ∃ S : Finset (Fin 12),
        S.card = 8 ∧ Module.finrank ℂ (Submodule.span ℂ (f '' (S : Set (Fin 12)))) ≤ 2 :=
    fun k₁ k₂ hk h2 ↦ ⟨A k₁ ∪ A k₂,
      by fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hk | decide, by
        rw [Finset.coe_union, Set.image_union, Submodule.span_union]
        exact (finrank_sup_le_add (W k₁) (W k₂)).trans h2⟩
  have := hpos 0; have := hpos 1; have := hpos 2
  by_cases h01 : Module.finrank ℂ (W 0) + Module.finrank ℂ (W 1) ≤ 2
  · exact hpair 0 1 (by decide) h01
  · by_cases h02 : Module.finrank ℂ (W 0) + Module.finrank ℂ (W 2) ≤ 2
    · exact hpair 0 2 (by decide) h02
    · exact hpair 1 2 (by decide) (by omega)

/-- No `FOR(4)` of `graphL94 ⊕g graphL94` satisfies `HasLocalSpanning 9`. -/
theorem not_hasLocalSpanning_9_graphL94_sum {f : Fin 12 ⊕ Fin 12 → QuditSpace 4}
    (hf : IsFaithfulOrthogonalRep (graphL94 ⊕g graphL94) 4 f) : ¬ HasLocalSpanning 9 f := by
  intro hspan
  obtain ⟨S₀, hS₀_card, hS₀_dim⟩ := exists_eight_finrank_le_two_of_for4_graphL94
    (hf.comp_embedding SimpleGraph.Embedding.sumInl)
  let inlEmb : Fin 12 ↪ Fin 12 ⊕ Fin 12 := ⟨Sum.inl, Sum.inl_injective⟩
  have htop := hspan (insert (Sum.inr 0) (S₀.map inlEmb)) (by
    rw [Finset.card_insert_of_notMem (by simp [inlEmb]), Finset.card_map, hS₀_card])
  have himg : f '' ((insert (Sum.inr 0) (S₀.map inlEmb) : Finset (Fin 12 ⊕ Fin 12)) :
      Set (Fin 12 ⊕ Fin 12)) = {f (Sum.inr 0)} ∪ (f ∘ Sum.inl) '' (S₀ : Set (Fin 12)) := by
    ext x; simp [inlEmb]
  rw [himg, Submodule.span_union] at htop
  have hle := finrank_sup_le_add (Submodule.span ℂ ({f (Sum.inr 0)} : Set (QuditSpace 4)))
    (Submodule.span ℂ ((f ∘ Sum.inl) '' (S₀ : Set (Fin 12))))
  have := finrank_span_singleton (K := ℂ) (hf.ne_zero (Sum.inr 0))
  have : Module.finrank ℂ (QuditSpace 4) = 4 := by simp
  have : Module.finrank ℂ (Submodule.span ℂ ((f ∘ Sum.inl) '' (S₀ : Set (Fin 12)))) ≤ 2 := hS₀_dim
  rw [htop, finrank_top] at hle; omega

/-! ### 3. Disconnected 24-Vertex Octic `FOR(4)` Classification -/

private def adjFinset {V : Type*} [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj] (x : V) :
    Finset V := Finset.univ.filter (Q.Adj x)

@[simp]
private lemma mem_adjFinset {V : Type*} [Fintype V] {Q : SimpleGraph V} [DecidableRel Q.Adj]
    {x y : V} : y ∈ adjFinset Q x ↔ Q.Adj x y :=
  Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ y, h⟩⟩

private lemma card_adjFinset_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] [DecidableRel G.Adj] (x : V) : (adjFinset G x).card = G.degree x := by
  have hEq : adjFinset G x = G.neighborFinset x := by ext y; simp [adjFinset]
  rw [hEq, G.card_neighborFinset_eq_degree]

private lemma card_adjFinset_eq_8 {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 8) (x : V) : (adjFinset G x).card = 8 := by
  rw [card_adjFinset_eq_degree, hreg x]

private lemma card_inter_ge {V : Type*} [Fintype V] [DecidableEq V] (s t : Finset V) :
    s.card + t.card - Fintype.card V ≤ (s ∩ t).card := by
  have := Finset.card_union_add_card_inter s t; have := Finset.card_le_univ (s ∪ t); omega

private lemma mkFourClique {V : Type*} {H : SimpleGraph V} {a b c d : V}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c)
    (had : H.Adj a d) (hbd : H.Adj b d) (hcd : H.Adj c d) :
    ∀ i j : Fin 4, i ≠ j → H.Adj (![a, b, c, d] i) (![a, b, c, d] j) := fun i j hij ↦
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => absurd rfl hij
  | 0, 1 => hab | 0, 2 => hac | 0, 3 => had | 1, 0 => hab.symm | 1, 2 => hbc | 1, 3 => hbd
  | 2, 0 => hac.symm | 2, 1 => hbc.symm | 2, 3 => hcd
  | 3, 0 => had.symm | 3, 1 => hbd.symm | 3, 2 => hcd.symm

private lemma span_compl_eq_orthogonal {b : Fin 4 → QuditSpace 4}
    (hb0 : ∀ i, b i ≠ 0) (horth : Pairwise fun i j ↦ ⟪b i, b j⟫_ℂ = 0) (S : Finset (Fin 4)) :
    Submodule.span ℂ (b '' ((Sᶜ : Finset (Fin 4)) : Set (Fin 4))) =
      (Submodule.span ℂ (b '' (S : Set (Fin 4))))ᗮ := by
  let W : Finset (Fin 4) → Submodule ℂ (QuditSpace 4) :=
    fun T ↦ Submodule.span ℂ (b '' (T : Set (Fin 4)))
  have hdim : ∀ T : Finset (Fin 4), Module.finrank ℂ (W T) = T.card := fun T ↦ by
    have hli : LinearIndependent ℂ (fun x : T ↦ b x.1) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (fun x ↦ hb0 x.1)
        fun x y hxy ↦ horth (Subtype.coe_ne_coe.mpr hxy)
    have hrng : Set.range (fun x : T ↦ b x.1) = b '' (T : Set (Fin 4)) := by ext; simp
    change Module.finrank ℂ (Submodule.span ℂ (b '' (T : Set (Fin 4)))) = T.card
    rw [← hrng, finrank_span_eq_card hli, Fintype.card_coe]
  apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by
    rintro _ ⟨j, hj, rfl⟩; refine mem_span_orthogonal_of_forall ?_
    rintro _ ⟨i, hi, rfl⟩; exact horth fun hEq ↦ Finset.mem_compl.mp hj (hEq ▸ hi)))
  have hsum := Submodule.finrank_add_finrank_orthogonal (W S)
  have hcompl := Finset.card_add_card_compl S
  have htot : Module.finrank ℂ (QuditSpace 4) = 4 := by simp
  rw [hdim S, htot] at hsum; rw [Fintype.card_fin] at hcompl
  change Module.finrank ℂ (W Sᶜ) = Module.finrank ℂ (W S)ᗮ; rw [hdim Sᶜ]; omega

private def mkPerm4 (i₀ i₃ : Fin 4) (flip : Bool) : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 i₀ * Equiv.swap 3 (Equiv.swap 0 i₀ i₃) * (if flip then Equiv.swap 1 2 else 1)

private lemma perm_of_four_two_one_one {p : Fin 4 → ℕ} (hpos : ∀ i, 1 ≤ p i)
    (hsum : p 0 + p 1 + p 2 + p 3 = 8) {i₀ i₃ : Fin 4} (hne : i₀ ≠ i₃) (h0 : p i₀ = 4)
    (h3 : p i₃ = 1) :
    ∃ σ : Equiv.Perm (Fin 4), p (σ 0) = 4 ∧ p (σ 1) = 2 ∧ p (σ 2) = 1 ∧ p (σ 3) = 1 := by
  have h_0 : ∀ a b : Fin 4, a ≠ b → ∀ fl, mkPerm4 a b fl 0 = a := by decide
  have h_3 : ∀ a b : Fin 4, a ≠ b → ∀ fl, mkPerm4 a b fl 3 = b := by decide
  have h_12 : ∀ a b, mkPerm4 a b true 1 = mkPerm4 a b false 2 ∧
      mkPerm4 a b true 2 = mkPerm4 a b false 1 := by decide
  have hs := Equiv.sum_comp (mkPerm4 i₀ i₃ false) p
  simp only [Fin.sum_univ_four, h_0 i₀ i₃ hne, h0, h_3 i₀ i₃ hne, h3] at hs
  have hp1 := hpos (mkPerm4 i₀ i₃ false 1); have hp2 := hpos (mkPerm4 i₀ i₃ false 2)
  by_cases h1 : p (mkPerm4 i₀ i₃ false 1) = 2
  · exact ⟨mkPerm4 i₀ i₃ false, by rw [h_0 _ _ hne, h0], h1, by omega, by rw [h_3 _ _ hne, h3]⟩
  · exact ⟨mkPerm4 i₀ i₃ true, by rw [h_0 _ _ hne, h0], by rw [(h_12 _ _).1]; omega,
      by rw [(h_12 _ _).2]; omega, by rw [h_3 _ _ hne, h3]⟩

private lemma exists_triangle_of_eightRegular {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] (hreg : H.IsRegularOfDegree 8) (hn : 9 ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ 12) : ∃ v₀ v₁ v₂ : V, H.Adj v₀ v₁ ∧ H.Adj v₀ v₂ ∧ H.Adj v₁ v₂ := by
  classical
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [Finset.card_univ]; omega :
    0 < (Finset.univ : Finset V).card)
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by rw [card_adjFinset_eq_8 hreg v₀]; omega)
  have hS := card_inter_ge (adjFinset H v₀) (adjFinset H v₁)
  rw [card_adjFinset_eq_8 hreg v₀, card_adjFinset_eq_8 hreg v₁] at hS
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < (adjFinset H v₀ ∩ adjFinset H v₁).card)
  exact ⟨v₀, v₁, v₂, mem_adjFinset.mp hv₁,
    mem_adjFinset.mp (Finset.mem_inter.mp hv₂).1, mem_adjFinset.mp (Finset.mem_inter.mp hv₂).2⟩

private lemma not_exists_fourClique_of_eightRegular_for4 {V : Type*} [Fintype V]
    {H : SimpleGraph V} [H.LocallyFinite] (hn_lo : 9 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 12) (hreg : H.IsRegularOfDegree 8) (hFOR : HasFOR H 4)
    (v : Fin 4 → V) (hv : ∀ i j, i ≠ j → H.Adj (v i) (v j)) : False := by
  rcases hFOR with ⟨f, hf⟩; classical
  let b : Fin 4 → QuditSpace 4 := fun i ↦ f (v i)
  have hb0 : ∀ i, b i ≠ 0 := fun i ↦ hf.ne_zero (v i)
  have hb_orth : Pairwise fun i j ↦ ⟪b i, b j⟫_ℂ = 0 :=
    fun i j hij ↦ (hf (v i) (v j)).mp (hv i j hij)
  let P : Fin 4 → Finset V := fun i ↦ Finset.univ.filter (fun x ↦ ProjEq (f x) (b i))
  let U : Finset V := Finset.univ.biUnion P; let R : Finset V := Uᶜ
  let Z : V → Finset (Fin 4) := fun x ↦ Finset.univ.filter (fun i ↦ H.Adj x (v i))
  let r : Fin 4 → ℕ := fun i ↦ (adjFinset H (v i) ∩ R).card
  have hP_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4))) P :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ hf.not_adj_of_projEq
      ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2) (hv i j hij)
  have hU_card : U.card = ∑ i : Fin 4, (P i).card := Finset.card_biUnion hP_disj
  have hUR : U.card + R.card = Fintype.card V := Finset.card_add_card_compl U
  have hP_pos : ∀ i, 1 ≤ (P i).card := fun i ↦
    Finset.card_pos.mpr ⟨v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ProjEq.refl _⟩⟩
  have hP_le : ∀ i, (P i).card ≤ Fintype.card V - 8 := fun i ↦ by
    have hsub : P i ⊆ (adjFinset H (v i))ᶜ := fun x hx ↦ Finset.mem_compl.mpr fun hadj ↦
      hf.not_adj_of_projEq (Finset.mem_filter.mp hx).2 (mem_adjFinset.mp hadj).symm
    have hc := Finset.card_add_card_compl (adjFinset H (v i))
    have := Finset.card_le_card hsub; rw [card_adjFinset_eq_8 hreg (v i)] at hc; omega
  have hmem_orth_Z : ∀ x : V, f x ∈ (Submodule.span ℂ (b '' (Z x : Set (Fin 4))))ᗮ := fun x ↦
    mem_span_orthogonal_of_forall (by
      rintro _ ⟨i, hi, rfl⟩; exact (hf (v i) x).mp (Finset.mem_filter.mp hi).2.symm)
  have hZ_le2 : ∀ z ∈ R, (Z z).card ≤ 2 := fun z hzR ↦ by
    by_contra! hgt
    have hmem := hmem_orth_Z z; rw [← span_compl_eq_orthogonal hb0 hb_orth (Z z)] at hmem
    have hle4 : (Z z).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
    have hc := Finset.card_add_card_compl (Z z); rw [Fintype.card_fin] at hc
    by_cases h4 : (Z z).card = 4
    · rw [Finset.card_eq_zero.mp (by omega : (Z z)ᶜ.card = 0)] at hmem
      simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
      exact hf.ne_zero z hmem
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by omega : (Z z)ᶜ.card = 1)
      rw [hi_eq, Finset.coe_singleton, Set.image_singleton] at hmem
      exact Finset.mem_compl.mp hzR (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, projEq_of_finrank_le_one
          (finrank_span_singleton (hb0 i)).le hmem (Submodule.subset_span rfl)
          (hf.ne_zero z) (hb0 i)⟩⟩)
  have hsplit_deg : ∀ x : V, 8 = (∑ j ∈ Z x, (P j).card) + (adjFinset H x ∩ R).card := fun x ↦ by
    have hinterU : adjFinset H x ∩ U = (Z x).biUnion P := by
      ext y; simp only [Finset.mem_inter, mem_adjFinset, Finset.mem_biUnion, Finset.mem_univ,
        true_and, U, Z, Finset.mem_filter]
      exact ⟨fun ⟨h, j, hj⟩ ↦ ⟨j, ((adj_iff_of_projEq hf (Finset.mem_filter.mp hj).2 x).mp
          h.symm).symm, hj⟩, fun ⟨j, hj, h⟩ ↦
        ⟨((adj_iff_of_projEq hf (Finset.mem_filter.mp h).2 x).mpr hj.symm).symm, j, h⟩⟩
    have hu : (adjFinset H x ∩ U) ∪ (adjFinset H x ∩ R) = adjFinset H x := by
      ext y; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_compl]; tauto
    have hd : Disjoint (adjFinset H x ∩ U) (adjFinset H x ∩ R) := Finset.disjoint_left.mpr
      fun _ h1 h2 ↦ Finset.mem_compl.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
    have hc := congrArg Finset.card hu
    rw [card_adjFinset_eq_8 hreg x, Finset.card_union_of_disjoint hd, hinterU,
      Finset.card_biUnion (hP_disj.subset (Finset.coe_subset.mpr (Finset.subset_univ _)))] at hc
    exact hc.symm
  have hdeg_vi : ∀ i : Fin 4, U.card + r i = 8 + (P i).card := fun i ↦ by
    have hZi : Z (v i) = Finset.univ.erase i := by
      ext j; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h hEq ↦ H.loopless.irrefl (v i) (hEq ▸ h), fun hne ↦ hv i j hne.symm⟩
    have hs := hsplit_deg (v i); rw [hZi] at hs
    have := Finset.sum_erase_add Finset.univ (fun j ↦ (P j).card) (Finset.mem_univ i)
    change 8 = (∑ j ∈ Finset.univ.erase i, (P j).card) + r i at hs; omega
  have hr_sum : ∑ i : Fin 4, r i = ∑ z ∈ R, (Z z).card := by
    have hEq : ∀ i, r i = (R.filter (fun z ↦ H.Adj z (v i))).card := fun i ↦
      congrArg Finset.card (by ext z; simp [mem_adjFinset, H.adj_comm, and_comm])
    simp_rw [hEq, Z, Finset.card_filter]; exact Finset.sum_comm
  have hsum4 : 3 * U.card + ∑ z ∈ R, (Z z).card = 32 := by
    have h4 : ∑ i : Fin 4, (U.card + r i) = ∑ i : Fin 4, (8 + (P i).card) :=
      Finset.sum_congr rfl fun i _ ↦ hdeg_vi i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul, ← hU_card, hr_sum] at h4; omega
  have hZ_sum_le : ∑ z ∈ R, (Z z).card ≤ 2 * R.card := by
    have h := Finset.sum_le_sum hZ_le2; rwa [Finset.sum_const, smul_eq_mul, mul_comm] at h
  have hsub_R : ∀ z ∈ R, adjFinset H z ∩ R ⊆ R.erase z := fun z _ y hy ↦
    Finset.mem_erase.mpr ⟨(mem_adjFinset.mp (Finset.mem_inter.mp hy).1).ne',
      (Finset.mem_inter.mp hy).2⟩
  have hdeg_z_ineq : ∀ z ∈ R, 9 ≤ (∑ i ∈ Z z, (P i).card) + R.card := fun z hzR ↦ by
    have := hsplit_deg z; have := Finset.card_le_card (hsub_R z hzR)
    have := Finset.card_erase_add_one hzR; omega
  have hsumZ_le : ∀ z : V, ∑ i ∈ Z z, (P i).card ≤ (Fintype.card V - 8) * (Z z).card := fun z ↦ by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Z z) ↦ hP_le i
    rwa [Finset.sum_const, smul_eq_mul, mul_comm] at h
  have := hP_le 0; have := hP_le 1; have := hP_le 2; have := hP_le 3
  have hU_sum4 : U.card = (P 0).card + (P 1).card + (P 2).card + (P 3).card := by
    rw [hU_card, Fin.sum_univ_four]
  by_cases hn11 : Fintype.card V ≤ 11
  · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by omega : R.card = 1)
    have hzR : z ∈ R := hz_eq ▸ Finset.mem_singleton_self z
    have := hZ_le2 z hzR; have := hdeg_z_ineq z hzR; have := hsumZ_le z
    have := Nat.mul_le_mul_right (Z z).card (by omega : Fintype.card V - 8 ≤ 3); omega
  · have hn12 : Fintype.card V = 12 := by omega
    by_cases hU9 : 9 ≤ U.card
    · obtain ⟨z, hzR, _⟩ : ∃ z ∈ R, (Z z).card ≤ 1 := by
        by_contra! hall; have h := Finset.sum_le_sum fun z hz ↦ Nat.succ_le_of_lt (hall z hz)
        rw [Finset.sum_const, smul_eq_mul] at h; omega
      have := hdeg_z_ineq z hzR; have := hsumZ_le z; rw [hn12] at this; omega
    · have hU8 : U.card = 8 := by omega
      have hR4 : R.card = 4 := by omega
      have hr_eq : ∀ i, r i = (P i).card := fun i ↦ by have := hdeg_vi i; omega
      have hZ_eq2 : ∀ z ∈ R, (Z z).card = 2 := fun z hzR ↦ by
        by_contra hne; have := lt_of_le_of_ne (hZ_le2 z hzR) hne
        have := Finset.add_sum_erase R (fun w ↦ (Z w).card) hzR
        have h2 := Finset.sum_le_sum fun w (hw : w ∈ R.erase z) ↦
          hZ_le2 w (Finset.mem_erase.mp hw).2
        rw [Finset.sum_const, Finset.card_erase_of_mem hzR, hR4, smul_eq_mul] at h2; omega
      have hexR : ∀ i, 0 < r i → ∃ z ∈ R, H.Adj z (v i) := fun i hi ↦
        let ⟨z, hz⟩ := Finset.card_pos.mp hi
        ⟨z, (Finset.mem_inter.mp hz).2, (mem_adjFinset.mp (Finset.mem_inter.mp hz).1).symm⟩
      have hex1 : ∃ i₃ : Fin 4, (P i₃).card = 1 := by
        by_contra! hall
        have h2 : ∀ i : Fin 4, (P i).card = 2 := fun i ↦ by
          have := hP_pos 0; have := hP_pos 1; have := hP_pos 2; have := hP_pos 3
          have := hall 0; have := hall 1; have := hall 2; have := hall 3
          fin_cases i <;> dsimp at * <;> omega
        obtain ⟨z, hzR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        have : ∑ i ∈ Z z, (P i).card = 4 := by simp [h2, hZ_eq2 z hzR]
        have := hdeg_z_ineq z hzR; omega
      obtain ⟨i₃, hi₃_c⟩ := hex1
      obtain ⟨z₃, hz₃R, hz₃_adj⟩ := hexR i₃ (by rw [hr_eq, hi₃_c]; omega)
      have hi₃Z : i₃ ∈ Z z₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₃, hz₃_adj⟩
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hi₃Z, hZ_eq2 z₃ hz₃R] : ((Z z₃).erase i₃).card = 1)
      have hi₀₃ : i₀ ≠ i₃ := (Finset.mem_erase.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).1
      have hi₀_c : (P i₀).card = 4 := by
        have hZz₃ : Z z₃ = {i₀, i₃} := by rw [← Finset.insert_erase hi₃Z, hi₀_eq, Finset.pair_comm]
        have : ∑ i ∈ Z z₃, (P i).card = (P i₀).card + 1 := by
          rw [hZz₃, Finset.sum_pair hi₀₃, hi₃_c]
        have := hdeg_z_ineq z₃ hz₃R; have := hP_le i₀; omega
      obtain ⟨σ, hσ0, hσ1, hσ2, _⟩ := perm_of_four_two_one_one hP_pos (by omega) hi₀₃ hi₀_c hi₃_c
      have hall_0 : ∀ z ∈ R, σ 0 ∈ Z z := fun z hz ↦ by
        have hEq : adjFinset H (v (σ 0)) ∩ R = R := Finset.eq_of_subset_of_card_le
          Finset.inter_subset_right (show R.card ≤ r (σ 0) by rw [hr_eq, hσ0, hR4])
        rw [← hEq] at hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_adjFinset.mp (Finset.mem_inter.mp hz).1).symm⟩
      have hZ_pair : ∀ (m : Fin 4) (hm : m ≠ 0) (z : V), z ∈ R → H.Adj z (v (σ m)) →
          Z z = {σ 0, σ m} := fun m hm z hzR hadj ↦
        (Finset.eq_of_subset_of_card_le (fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hall_0 z hzR
          · exact Finset.mem_singleton.mp hk' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          (by rw [hZ_eq2 z hzR, Finset.card_pair (σ.injective.ne hm.symm)])).symm
      obtain ⟨z₂, hz₂R, hz₂_adj⟩ := hexR (σ 2) (by rw [hr_eq, hσ2]; omega)
      obtain ⟨z₁, hz₁R, hz₁_adj⟩ := hexR (σ 1) (by rw [hr_eq, hσ1]; omega)
      have hZz₂ := hZ_pair 2 (by decide) z₂ hz₂R hz₂_adj
      have hZz₁ := hZ_pair 1 (by decide) z₁ hz₁R hz₁_adj
      have hz₁₂_ne : z₁ ≠ z₂ := fun hEq ↦ by
        have hm : σ 1 ∈ ({σ 0, σ 2} : Finset (Fin 4)) := hZz₂ ▸ hEq ▸ hZz₁ ▸ by simp
        simp [σ.injective.eq_iff] at hm
      have hadj_z₂₁ : H.Adj z₂ z₁ := by
        have hs := hsplit_deg z₂
        rw [hZz₂, Finset.sum_pair (σ.injective.ne (by decide)), hσ0, hσ2] at hs
        have hEqR := Finset.eq_of_subset_of_card_le (hsub_R z₂ hz₂R)
          (by rw [Finset.card_erase_of_mem hz₂R, hR4]; omega)
        exact mem_adjFinset.mp (Finset.mem_inter.mp (hEqR ▸ Finset.mem_erase.mpr ⟨hz₁₂_ne, hz₁R⟩)).1
      have hcompl_z₂ : (Z z₂)ᶜ = {σ 1, σ 3} := by
        ext k; obtain ⟨m, rfl⟩ := σ.surjective k
        simp only [Finset.mem_compl, hZz₂, Finset.mem_insert, Finset.mem_singleton,
          σ.injective.eq_iff]; fin_cases m <;> decide
      have hmem₂ := hmem_orth_Z z₂
      rw [← span_compl_eq_orthogonal hb0 hb_orth (Z z₂), hcompl_z₂,
        show b '' (({σ 1, σ 3} : Finset (Fin 4)) : Set (Fin 4)) = {b (σ 1), b (σ 3)} by ext; simp]
        at hmem₂
      obtain ⟨c₁, c₃, hc_eq⟩ := Submodule.mem_span_pair.mp hmem₂
      have hc₃_ne : c₃ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul, add_zero] at hc_eq
        exact Finset.mem_compl.mp hz₂R (Finset.mem_biUnion.mpr ⟨σ 1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z₂, c₁,
            fun hc0 ↦ hf.ne_zero z₂ (by rw [← hc_eq, hc0, zero_smul]), hc_eq.symm⟩⟩)
      have horth₂₁ : ⟪f z₂, f z₁⟫_ℂ = 0 := (hf z₂ z₁).mp hadj_z₂₁
      rw [← hc_eq, inner_add_left, inner_smul_left, inner_smul_left,
        (hf (v (σ 1)) z₁).mp hz₁_adj.symm, mul_zero, zero_add, mul_eq_zero,
        starRingEnd_apply, star_eq_zero] at horth₂₁
      have hi₃_in : σ 3 ∈ Z z₁ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((hf (v (σ 3)) z₁).mpr (horth₂₁.resolve_left hc₃_ne)).symm⟩
      rw [hZz₁] at hi₃_in; simp [σ.injective.eq_iff] at hi₃_in

private lemma not_hasFOR4_eightRegular_le_11 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] (hn_lo : 9 ≤ Fintype.card V) (hn_hi : Fintype.card V ≤ 11)
    (hreg : H.IsRegularOfDegree 8) : ¬ HasFOR H 4 := fun hFOR ↦ by
  classical
  obtain ⟨v₀, v₁, v₂, h01, h02, h12⟩ := exists_triangle_of_eightRegular hreg hn_lo (by omega)
  have hS := card_inter_ge (adjFinset H v₀) (adjFinset H v₁)
  have hT := card_inter_ge (adjFinset H v₀ ∩ adjFinset H v₁) (adjFinset H v₂)
  rw [card_adjFinset_eq_8 hreg v₀, card_adjFinset_eq_8 hreg v₁] at hS
  rw [card_adjFinset_eq_8 hreg v₂] at hT
  obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp
    (by omega : 0 < ((adjFinset H v₀ ∩ adjFinset H v₁) ∩ adjFinset H v₂).card)
  obtain ⟨hv₃S, h23⟩ := Finset.mem_inter.mp hv₃
  obtain ⟨h03, h13⟩ := Finset.mem_inter.mp hv₃S; rw [mem_adjFinset] at h03 h13 h23
  exact not_exists_fourClique_of_eightRegular_for4 hn_lo (hn_hi.trans (by omega)) hreg hFOR
    ![v₀, v₁, v₂, v₃] (mkFourClique h01 h02 h12 h03 h13 h23)

/-- No 9-vertex 8-regular graph admits a four-dimensional faithful orthogonal representation. -/
theorem not_hasFOR4_eightRegular_card9 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] (hcard : Fintype.card V = 9) (hreg : H.IsRegularOfDegree 8) :
    ¬ HasFOR H 4 := not_hasFOR4_eightRegular_le_11 (by omega) (by omega) hreg

/-- No 10-vertex 8-regular graph admits a four-dimensional faithful orthogonal representation. -/
theorem not_hasFOR4_eightRegular_card10 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] (hcard : Fintype.card V = 10) (hreg : H.IsRegularOfDegree 8) :
    ¬ HasFOR H 4 := not_hasFOR4_eightRegular_le_11 (by omega) (by omega) hreg

/-- No 11-vertex 8-regular graph admits a four-dimensional faithful orthogonal representation. -/
theorem not_hasFOR4_eightRegular_card11 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] (hcard : Fintype.card V = 11) (hreg : H.IsRegularOfDegree 8) :
    ¬ HasFOR H 4 := not_hasFOR4_eightRegular_le_11 (by omega) (by omega) hreg

/-- Every 12-vertex 8-regular graph admitting a `FOR(4)` is isomorphic to `graphL94`. -/
theorem eightRegular_card12_hasFOR4_iso_graphL94 {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] (hcard : Fintype.card V = 12) (hreg : H.IsRegularOfDegree 8)
    (hFOR : HasFOR H 4) : Nonempty (H ≃g graphL94) := by
  classical
  have hnoK4 : ∀ a b c d : V, H.Adj a b → H.Adj a c → H.Adj b c → H.Adj a d → H.Adj b d →
      ¬ H.Adj c d := fun a b c d hab hac hbc had hbd hcd ↦
    not_exists_fourClique_of_eightRegular_for4 (by omega) (by omega) hreg hFOR ![a, b, c, d]
      (mkFourClique hab hac hbc had hbd hcd)
  have hpart_tri : ∀ a b c : V, H.Adj a b → H.Adj a c → H.Adj b c → (adjFinset H c)ᶜ.card = 4 ∧
      ∀ w ∈ (adjFinset H c)ᶜ, ∀ y, H.Adj w y ↔ y ∉ (adjFinset H c)ᶜ := fun a b c hab hac hbc ↦ by
    have hS := card_inter_ge (adjFinset H a) (adjFinset H b)
    rw [card_adjFinset_eq_8 hreg a, card_adjFinset_eq_8 hreg b, hcard] at hS
    have hS_eq : ∀ w ∈ adjFinset H a ∩ adjFinset H b,
        adjFinset H a ∩ adjFinset H b = (adjFinset H w)ᶜ := fun w hw ↦ by
      obtain ⟨haw, hbw⟩ := Finset.mem_inter.mp hw; rw [mem_adjFinset] at haw hbw
      have hc := Finset.card_add_card_compl (adjFinset H w)
      rw [hcard, card_adjFinset_eq_8 hreg w] at hc
      exact Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_compl.mpr fun hwz ↦
        hnoK4 a b w z hab haw hbw (mem_adjFinset.mp (Finset.mem_inter.mp hz).1)
          (mem_adjFinset.mp (Finset.mem_inter.mp hz).2) (mem_adjFinset.mp hwz)) (by omega)
    have hcS : c ∈ adjFinset H a ∩ adjFinset H b :=
      Finset.mem_inter.mpr ⟨mem_adjFinset.mpr hac, mem_adjFinset.mpr hbc⟩
    have hc := Finset.card_add_card_compl (adjFinset H c)
    rw [hcard, card_adjFinset_eq_8 hreg c] at hc
    refine ⟨by omega, fun w hw y ↦ ?_⟩
    have hEq := (hS_eq w ((hS_eq c hcS).symm ▸ hw)).symm.trans (hS_eq c hcS)
    rw [← hEq, Finset.mem_compl, not_not, mem_adjFinset]
  obtain ⟨v₀, v₁, v₂, h01, h02, h12⟩ := exists_triangle_of_eightRegular hreg (by omega) (by omega)
  let u : Fin 3 → V := ![v₀, v₁, v₂]
  have hu_adj : ∀ i j : Fin 3, i ≠ j → H.Adj (u i) (u j) := fun i j hij ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 2 => absurd rfl hij | 0, 1 => h01 | 0, 2 => h02 | 1, 0 => h01.symm
    | 1, 2 => h12 | 2, 0 => h02.symm | 2, 1 => h12.symm
  let C : Fin 3 → Finset V := fun k ↦ (adjFinset H (u k))ᶜ
  have hC_prop : ∀ k : Fin 3, (C k).card = 4 ∧ ∀ x ∈ C k, ∀ y : V, H.Adj x y ↔ y ∉ C k := by
    intro k; fin_cases k
    · exact hpart_tri v₁ v₂ v₀ h12 h01.symm h02.symm
    · exact hpart_tri v₀ v₂ v₁ h02 h01 h12.symm
    · exact hpart_tri v₀ v₁ v₂ h01 h02 h12
  have hC_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) C :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦
      Finset.mem_compl.mp hxj (mem_adjFinset.mpr (((hC_prop i).2 x hxi (u j)).mpr fun huj ↦
        Finset.mem_compl.mp huj (mem_adjFinset.mpr (hu_adj i j hij))).symm)
  have hunion : Finset.univ.biUnion C = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_univ, hcard, Finset.card_biUnion hC_disj,
      Fin.sum_univ_three, (hC_prop 0).1, (hC_prop 1).1, (hC_prop 2).1])
  let partV : V → Fin 3 := fun x ↦ if x ∈ C 0 then 0 else if x ∈ C 1 then 1 else 2
  have hpart_mem : ∀ (x : V) (k : Fin 3), partV x = k ↔ x ∈ C k := fun x k ↦ by
    obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ x)
    have hxU : x ∈ C 0 ∨ x ∈ C 1 ∨ x ∈ C 2 := by fin_cases m <;> tauto
    have d01 := Finset.disjoint_left.mp (hC_disj (by simp) (by simp) (by decide : (0 : Fin 3) ≠ 1))
    have d02 := Finset.disjoint_left.mp (hC_disj (by simp) (by simp) (by decide : (0 : Fin 3) ≠ 2))
    have d12 := Finset.disjoint_left.mp (hC_disj (by simp) (by simp) (by decide : (1 : Fin 3) ≠ 2))
    have := @d01 x; have := @d02 x; have := @d12 x
    fin_cases k <;> by_cases hx0 : x ∈ C 0 <;> by_cases hx1 : x ∈ C 1 <;>
      simp [partV, hx0, hx1] <;> tauto
  let A : Fin 3 → Finset (Fin 12) := fun k ↦ Finset.univ.filter (fun i ↦ graphL94Part i = k)
  let eqv : ∀ k : Fin 3, C k ≃ A k := fun k ↦ Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, (hC_prop k).1]
    exact (by fin_cases k <;> decide : (A k).card = 4).symm)
  have hmemC : ∀ x : V, x ∈ C (partV x) := fun x ↦ (hpart_mem x (partV x)).mp rfl
  let toF : V → Fin 12 := fun x ↦ (eqv (partV x) ⟨x, hmemC x⟩).1
  have hpart_toF : ∀ x : V, graphL94Part (toF x) = partV x := fun x ↦
    (Finset.mem_filter.mp (eqv (partV x) ⟨x, hmemC x⟩).2).2
  have hinj_toF : Function.Injective toF := fun x y hEq ↦ by
    have hk : partV x = partV y := by rw [← hpart_toF x, hEq, hpart_toF y]
    have hsub : ∀ (kx ky : Fin 3) (mx : x ∈ C kx) (my : y ∈ C ky), kx = ky →
        (eqv kx ⟨x, mx⟩).1 = (eqv ky ⟨y, my⟩).1 → x = y := by
      rintro kx _ mx my rfl h; exact congrArg Subtype.val ((eqv kx).injective (Subtype.ext h))
    exact hsub (partV x) (partV y) (hmemC x) (hmemC y) hk hEq
  refine ⟨{ toEquiv := Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
              ⟨hinj_toF, by simp [hcard]⟩), map_rel_iff' := fun {x y} ↦ ?_ }⟩
  change graphL94.Adj (toF x) (toF y) ↔ H.Adj x y
  rw [graphL94_adj, hpart_toF, hpart_toF, (hC_prop (partV x)).2 x (hmemC x) y,
    ← hpart_mem y (partV x), eq_comm]

/-- Complete classification of 24-vertex disconnected 8-regular graphs admitting a `FOR(4)`: any
such graph is isomorphic to `graphL94 ⊕g graphL94`. -/
theorem disconnected_eightRegular_card24_hasFOR4_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcard : Fintype.card V = 24) (hreg : G.IsRegularOfDegree 8)
    (hdisc : ¬ G.Connected) : HasFOR G 4 ↔ Nonempty (G ≃g (graphL94 ⊕g graphL94)) := by
  refine ⟨fun hFOR ↦ ?_, fun ⟨e⟩ ↦ (HasFOR.congr e).mpr hasFOR_graphL94_sum_4⟩
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnotPre : ¬ G.Preconnected := fun hpre ↦ hdisc ⟨hpre⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hnotPre
  obtain ⟨u₀, v₀, hnotR⟩ := hnotPre
  let A : Finset V := Finset.univ.filter (G.Reachable u₀); let B : Finset V := Aᶜ
  have hu₀A : u₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, SimpleGraph.Reachable.refl u₀⟩
  have hv₀B : v₀ ∈ B := Finset.mem_compl.mpr fun h ↦ hnotR (Finset.mem_filter.mp h).2
  have hclA : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A := fun x hx y hadj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.trans hadj.reachable⟩
  have hclB : ∀ x ∈ B, ∀ y, G.Adj x y → y ∈ B := fun x hx y hadj ↦
    Finset.mem_compl.mpr fun hyA ↦ Finset.mem_compl.mp hx (hclA y hyA x hadj.symm)
  have hFOR_ind : ∀ S : Finset V, HasFOR (G.induce (S : Set V)) 4 := fun S ↦
    let ⟨f, hf⟩ := hFOR; ⟨f ∘ SimpleGraph.Embedding.induce _, hf.comp_embedding _⟩
  have hcl_ge12 : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) →
      12 ≤ S.card ∧ (G.induce (S : Set V)).IsRegularOfDegree 8 := fun S ⟨v, hvS⟩ hcl ↦ by
    have hge9 : 9 ≤ S.card := by
      have hsub : insert v (adjFinset G v) ⊆ S := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hvS
        · exact hcl v hvS y (mem_adjFinset.mp hy')
      have hc : (insert v (adjFinset G v)).card = 9 := by
        rw [Finset.card_insert_of_notMem (by simp), card_adjFinset_eq_8 hreg v]
      exact hc ▸ Finset.card_le_card hsub
    have hSreg : (G.induce (S : Set V)).IsRegularOfDegree 8 := fun ⟨x, hxS⟩ ↦ by
      rw [← card_adjFinset_eq_degree (G.induce (S : Set V)), ← card_adjFinset_eq_8 hreg x]
      exact Finset.card_bij (fun (y : S) _ ↦ y.1)
        (fun y hy ↦ (mem_adjFinset (Q := G)).mpr
          ((mem_adjFinset (Q := G.induce (S : Set V))).mp hy))
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
        (fun y hy ↦ ⟨⟨y, hcl x hxS y (mem_adjFinset.mp hy)⟩,
          (mem_adjFinset (Q := G.induce (S : Set V))).mpr ((mem_adjFinset (Q := G)).mp hy), rfl⟩)
    refine ⟨by_contra fun hlt ↦ not_hasFOR4_eightRegular_le_11
      ((Fintype.card_coe S).trans_ge hge9) ((Fintype.card_coe S).trans_le (by omega))
      hSreg (hFOR_ind S), hSreg⟩
  obtain ⟨hA_ge, hA_reg⟩ := hcl_ge12 A ⟨u₀, hu₀A⟩ hclA
  obtain ⟨hB_ge, hB_reg⟩ := hcl_ge12 B ⟨v₀, hv₀B⟩ hclB
  have hsum : A.card + B.card = 24 := by simp [B, hcard]
  obtain ⟨eA⟩ := eightRegular_card12_hasFOR4_iso_graphL94
    ((Fintype.card_coe A).trans (by omega)) hA_reg (hFOR_ind A)
  obtain ⟨eB⟩ := eightRegular_card12_hasFOR4_iso_graphL94
    ((Fintype.card_coe B).trans (by omega)) hB_reg (hFOR_ind B)
  let splitIso : (G.induce (A : Set V) ⊕g G.induce (B : Set V)) ≃g G :=
    { toEquiv :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun x ↦ if hx : x ∈ A then Sum.inl ⟨x, hx⟩
            else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
          left_inv := by
            rintro (⟨x, hx⟩ | ⟨y, hy⟩)
            · simp [Finset.mem_coe.mp hx]
            · simp [Finset.mem_compl.mp (Finset.mem_coe.mp hy)]
          right_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx] }
      map_rel_iff' := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
        · rfl
        · simp only [SimpleGraph.sum_adj, iff_false]
          exact fun hadj ↦ Finset.mem_compl.mp hy (hclA x hx y hadj)
        · simp only [SimpleGraph.sum_adj, iff_false]
          exact fun hadj ↦ Finset.mem_compl.mp hx (hclA y hy x hadj.symm)
        · rfl }
  exact ⟨splitIso.symm.trans (SimpleGraph.Iso.sumCongr eA eB)⟩

end Papers.arxiv_2509_26135
