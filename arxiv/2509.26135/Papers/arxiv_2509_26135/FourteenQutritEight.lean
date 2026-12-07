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
# Eight-Vertex 4-Regular Graphs and Disconnected 14-Vertex Three-Qutrit Candidate LOGs

Formalization of the eight-vertex 4-regular graphs (`G_{8,1}..G_{8,6}`) and explicit disconnected
14-vertex 4-regular candidates (`D_6 ⊕g G_{8,6}`, `D_{7,a} ⊕g D_{7,a}`) from Section IV.A.1 of
`arXiv:2509.26135v3` under standard Lean axioms:

1. **Eight-vertex 4-regular graphs (`G_{8,1}..G_{8,6}`, Figure 11)**:
   Induced `houseGraph` embeddings into `G_{8,1}..G_{8,5}` (`¬ HasFOR G_{8,i} 3`), explicit
   `FOR(2)` and `FOR(3)` on `G_{8,6} ≅ K_{4,4}`, and the four-identical-vector constraint
   (`graphG8_6_for3_four_projEq`).
2. **Disconnected 14-vertex 4-regular candidates**:
   Explicit `FOR(3)` constructions for `graphD6 ⊕g graphG8_6` and `graphD7a ⊕g graphD7a`, and
   elimination of both via `HasLocalSpanning 6` (`not_hasLocalSpanning_6_D6_sum_G8_6`,
   `not_hasLocalSpanning_6_D7a_sum_D7a`).

## Main declarations

* `Papers.arxiv_2509_26135.graphG8_1` .. `Papers.arxiv_2509_26135.graphG8_6`
* `Papers.arxiv_2509_26135.not_hasFOR_graphG8_1_3` ..
  `Papers.arxiv_2509_26135.not_hasFOR_graphG8_5_3`
* `Papers.arxiv_2509_26135.hasFOR_graphG8_6_2`, `Papers.arxiv_2509_26135.hasFOR_graphG8_6_3`
* `Papers.arxiv_2509_26135.graphG8_6_for3_four_projEq`
* `Papers.arxiv_2509_26135.hasFOR_graphD6_sum_graphG8_6_3`
* `Papers.arxiv_2509_26135.hasFOR_graphD7a_sum_graphD7a_3`
* `Papers.arxiv_2509_26135.not_hasLocalSpanning_6_D6_sum_G8_6`
* `Papers.arxiv_2509_26135.not_hasLocalSpanning_6_D7a_sum_D7a`

## Source correspondence

* Section IV.A.1 and Figure 11 in
  `GUPB-forbidden-induced-arXiv-v2.tex` (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace
open Finset Module SimpleGraph

private def mkFinEmbedding {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (g : Fin m → Fin n) (hinj : Function.Injective g)
    (hrel : ∀ i j, H.Adj (g i) (g j) ↔ G.Adj i j) : G ↪g H := ⟨⟨g, hinj⟩, hrel _ _⟩

private lemma isRegularOfDegree_fin {n r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : ∀ v : Fin n, (univ.filter fun w ↦ G.Adj v w).card = r) : G.IsRegularOfDegree r :=
  fun v ↦ by rw [degree, neighborFinset_eq_filter]; exact h v

private def dotZ (a b : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private lemma inner_ket3_int (a b : ℤ × ℤ × ℤ) :
    ⟪ket3 a.1 a.2.1 a.2.2, ket3 b.1 b.2.1 b.2.2⟫_ℂ = (dotZ a b : ℂ) := by
  rw [inner_ket3]
  have hstar (z : ℤ) : star (z : ℂ) = (z : ℂ) := Complex.conj_ofReal z
  simp only [hstar, dotZ]; push_cast; rfl

private lemma isFOR3_of_intVecs {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n → ℤ × ℤ × ℤ)
    (hcheck : ∀ i j : Fin n, G.Adj i j ↔ dotZ (t i) (t j) = 0) :
    IsFaithfulOrthogonalRep G 3 (fun i ↦ ket3 (t i).1 (t i).2.1 (t i).2.2) := fun i j ↦ by
  rw [hcheck i j, inner_ket3_int, Int.cast_eq_zero]

private lemma isFOR3_sum_intVecs {m n : ℕ} (G₁ : SimpleGraph (Fin m))
    (G₂ : SimpleGraph (Fin n)) (t₁ : Fin m → ℤ × ℤ × ℤ) (t₂ : Fin n → ℤ × ℤ × ℤ)
    (h1 : ∀ i j : Fin m, G₁.Adj i j ↔ dotZ (t₁ i) (t₁ j) = 0)
    (h2 : ∀ i j : Fin n, G₂.Adj i j ↔ dotZ (t₂ i) (t₂ j) = 0)
    (h12 : ∀ (u : Fin m) (v : Fin n), dotZ (t₁ u) (t₂ v) ≠ 0) :
    HasFOR (G₁ ⊕g G₂) 3 := by
  let f₁ := fun i ↦ ket3 (t₁ i).1 (t₁ i).2.1 (t₁ i).2.2
  let f₂ := fun i ↦ ket3 (t₂ i).1 (t₂ i).2.1 (t₂ i).2.2
  refine ⟨Sum.elim f₁ f₂, fun u v ↦ ?_⟩
  rcases u with u | u <;> rcases v with v | v
  · rw [SimpleGraph.sum_adj]; exact isFOR3_of_intVecs G₁ t₁ h1 u v
  · simp only [SimpleGraph.sum_adj, Sum.elim_inl, Sum.elim_inr, f₁, f₂, inner_ket3_int,
      false_iff, Int.cast_eq_zero]; exact h12 u v
  · simp only [SimpleGraph.sum_adj, Sum.elim_inr, Sum.elim_inl, f₁, f₂, inner_ket3_int,
      false_iff, Int.cast_eq_zero]
    rw [show dotZ (t₂ u) (t₁ v) = dotZ (t₁ v) (t₂ u) by simp [dotZ]; ring]; exact h12 v u
  · rw [SimpleGraph.sum_adj]; exact isFOR3_of_intVecs G₂ t₂ h2 u v

private lemma not_hasLocalSpanning_6_of_two_proj_sets {V : Type*} {f : V → QuditSpace 3}
    {S : Finset V} (hS : S.card = 6) {u v : V}
    (hmem : ∀ x ∈ S, ProjEq (f x) (f u) ∨ ProjEq (f x) (f v)) : ¬ HasLocalSpanning 6 f := by
  intro hspan; have htop := hspan S hS
  let g : Fin 2 → QuditSpace 3 := ![f u, f v]; let W := Submodule.span ℂ (Set.range g)
  have hle : Submodule.span ℂ (f '' (S : Set V)) ≤ W := Submodule.span_le.mpr fun _ ⟨x, hx, he⟩ ↦
    he ▸ (hmem x hx).elim
      (fun ⟨c, _, hc⟩ ↦ hc ▸ W.smul_mem c (Submodule.subset_span ⟨0, rfl⟩))
      (fun ⟨c, _, hc⟩ ↦ hc ▸ W.smul_mem c (Submodule.subset_span ⟨1, rfl⟩))
  rw [htop, top_le_iff] at hle
  have hfinW : finrank ℂ W ≤ 2 := by simpa [W, Set.finrank] using finrank_range_le_card g
  rw [hle, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hfinW; omega

private lemma not_hasLocalSpanning_6_two_triples {V : Type*} [DecidableEq V]
    {f : V → QuditSpace 3} {a₀ a₁ a₂ b₀ b₁ b₂ : V}
    (hcard : ({a₀, a₁, a₂, b₀, b₁, b₂} : Finset V).card = 6)
    (ha01 : ProjEq (f a₀) (f a₁)) (ha12 : ProjEq (f a₁) (f a₂))
    (hb01 : ProjEq (f b₀) (f b₁)) (hb12 : ProjEq (f b₁) (f b₂)) : ¬ HasLocalSpanning 6 f :=
  not_hasLocalSpanning_6_of_two_proj_sets hcard (u := a₀) (v := b₀) fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (ProjEq.refl _)
    · exact Or.inl ha01.symm
    · exact Or.inl (ha01.trans ha12).symm
    · exact Or.inr (ProjEq.refl _)
    · exact Or.inr hb01.symm
    · exact Or.inr (hb01.trans hb12).symm

private lemma mem_orth_span_set {d : ℕ} {s : Set (QuditSpace d)} {v : QuditSpace d}
    (h : ∀ u ∈ s, ⟪u, v⟫_ℂ = 0) : v ∈ (Submodule.span ℂ s)ᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun _ hu ↦ Submodule.span_induction (fun x hx ↦ h x hx)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu

/-! ### 1. Eight-Vertex 4-Regular Graphs (`G_{8,1}..G_{8,6}`) and Disconnected 14-Vertex LOGs -/

/-- The 8-vertex 4-regular graph `G_{8,1}` (Figure 11, top-left). -/
abbrev graphG8_1 : SimpleGraph (Fin 8) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(2,6),(3,5),(3,7),
    (4,6),(4,7),(5,6),(5,7),(6,7)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The 8-vertex 4-regular graph `G_{8,2}` (Figure 11, top-middle). -/
abbrev graphG8_2 : SimpleGraph (Fin 8) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),
    (4,6),(4,7),(5,6),(5,7),(6,7)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The 8-vertex 4-regular graph `G_{8,3}` (Figure 11, top-right). -/
abbrev graphG8_3 : SimpleGraph (Fin 8) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,6),(3,5),(3,7),
    (4,6),(4,7),(5,6),(5,7),(6,7)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The 8-vertex 4-regular graph `G_{8,4}` (Figure 11, bottom-left). -/
abbrev graphG8_4 : SimpleGraph (Fin 8) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,6),(3,6),(3,7),
    (4,5),(4,7),(5,6),(5,7),(6,7)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The 8-vertex 4-regular graph `G_{8,5}` (Figure 11, bottom-middle). -/
abbrev graphG8_5 : SimpleGraph (Fin 8) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,6),(2,7),(3,6),(3,7),
    (4,5),(4,6),(4,7),(5,6),(5,7)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The 8-vertex 4-regular complete bipartite graph `G_{8,6} ≅ K_{4,4}` (Figure 11, bottom-right)
with parts `{0, 5, 6, 7}` (`v_1, v_6, v_7, v_8`) and `{1, 2, 3, 4}` (`v_2, v_3, v_4, v_5`). -/
abbrev graphG8_6 : SimpleGraph (Fin 8) :=
  mkFinGraph (fun i j ↦ [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,5),
    (3,6),(3,7),(4,5),(4,6),(4,7)].any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))
      (by decide) (by decide)

/-- The graph `graphG8_1` is 4-regular. -/
theorem isRegularOfDegree_graphG8_1 : graphG8_1.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)
/-- The graph `graphG8_2` is 4-regular. -/
theorem isRegularOfDegree_graphG8_2 : graphG8_2.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)
/-- The graph `graphG8_3` is 4-regular. -/
theorem isRegularOfDegree_graphG8_3 : graphG8_3.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)
/-- The graph `graphG8_4` is 4-regular. -/
theorem isRegularOfDegree_graphG8_4 : graphG8_4.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)
/-- The graph `graphG8_5` is 4-regular. -/
theorem isRegularOfDegree_graphG8_5 : graphG8_5.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)
/-- The graph `graphG8_6` is 4-regular. -/
theorem isRegularOfDegree_graphG8_6 : graphG8_6.IsRegularOfDegree 4 :=
  isRegularOfDegree_fin (by decide)

/-- The house graph `houseGraph` embeds into `graphG8_1`. -/
theorem houseGraph_embeds_graphG8_1 : Nonempty (houseGraph ↪g graphG8_1) :=
  ⟨mkFinEmbedding ![2, 5, 6, 0, 3] (by decide) (by decide)⟩
/-- The house graph `houseGraph` embeds into `graphG8_2`. -/
theorem houseGraph_embeds_graphG8_2 : Nonempty (houseGraph ↪g graphG8_2) :=
  ⟨mkFinEmbedding ![0, 1, 2, 4, 5] (by decide) (by decide)⟩
/-- The house graph `houseGraph` embeds into `graphG8_3`. -/
theorem houseGraph_embeds_graphG8_3 : Nonempty (houseGraph ↪g graphG8_3) :=
  ⟨mkFinEmbedding ![0, 3, 1, 4, 7] (by decide) (by decide)⟩
/-- The house graph `houseGraph` embeds into `graphG8_4`. -/
theorem houseGraph_embeds_graphG8_4 : Nonempty (houseGraph ↪g graphG8_4) :=
  ⟨mkFinEmbedding ![0, 1, 3, 4, 5] (by decide) (by decide)⟩
/-- The house graph `houseGraph` embeds into `graphG8_5`. -/
theorem houseGraph_embeds_graphG8_5 : Nonempty (houseGraph ↪g graphG8_5) :=
  ⟨mkFinEmbedding ![0, 1, 2, 4, 5] (by decide) (by decide)⟩

/-- The graph `graphG8_1` admits no `FOR(3)`. -/
theorem not_hasFOR_graphG8_1_3 : ¬ HasFOR graphG8_1 3 :=
  not_hasFOR_of_embedding not_hasFOR_houseGraph_3 houseGraph_embeds_graphG8_1.some
/-- The graph `graphG8_2` admits no `FOR(3)`. -/
theorem not_hasFOR_graphG8_2_3 : ¬ HasFOR graphG8_2 3 :=
  not_hasFOR_of_embedding not_hasFOR_houseGraph_3 houseGraph_embeds_graphG8_2.some
/-- The graph `graphG8_3` admits no `FOR(3)`. -/
theorem not_hasFOR_graphG8_3_3 : ¬ HasFOR graphG8_3 3 :=
  not_hasFOR_of_embedding not_hasFOR_houseGraph_3 houseGraph_embeds_graphG8_3.some
/-- The graph `graphG8_4` admits no `FOR(3)`. -/
theorem not_hasFOR_graphG8_4_3 : ¬ HasFOR graphG8_4 3 :=
  not_hasFOR_of_embedding not_hasFOR_houseGraph_3 houseGraph_embeds_graphG8_4.some
/-- The graph `graphG8_5` admits no `FOR(3)`. -/
theorem not_hasFOR_graphG8_5_3 : ¬ HasFOR graphG8_5 3 :=
  not_hasFOR_of_embedding not_hasFOR_houseGraph_3 houseGraph_embeds_graphG8_5.some

/-- The graph `graphG8_6` (`K_{4,4}`) admits a two-dimensional `FOR(2)`. -/
theorem hasFOR_graphG8_6_2 : HasFOR graphG8_6 2 := by
  let f : Fin 8 → QuditSpace 2 :=
    ![stdKet 1, stdKet 0, stdKet 0, stdKet 0, stdKet 0, stdKet 1, stdKet 1, stdKet 1]
  refine ⟨f, fun i j ↦ ?_⟩; fin_cases i <;> fin_cases j <;> simp [f, graphG8_6]

/-- The graph `graphG8_6` (`K_{4,4}`) admits a three-dimensional `FOR(3)`. -/
theorem hasFOR_graphG8_6_3 : HasFOR graphG8_6 3 :=
  ⟨_, isFOR3_of_intVecs graphG8_6
    ![(0,1,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (0,1,0), (0,1,0), (0,1,0)] (by decide)⟩

/-- In any `FOR(3)` of `graphG8_6`, either `{1,2,3,4}` or `{0,5,6,7}` are pairwise `ProjEq`. -/
theorem graphG8_6_for3_four_projEq {f : Fin 8 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphG8_6 3 f) :
    (ProjEq (f 1) (f 2) ∧ ProjEq (f 1) (f 3) ∧ ProjEq (f 1) (f 4)) ∨
      (ProjEq (f 0) (f 5) ∧ ProjEq (f 0) (f 6) ∧ ProjEq (f 0) (f 7)) := by
  let W : Submodule ℂ (QuditSpace 3) := Submodule.span ℂ {f 1, f 2, f 3, f 4}
  have horth : ∀ i : Fin 4, ∀ j : Fin 4,
      ⟪f (![1, 2, 3, 4] i), f (![0, 5, 6, 7] j)⟫_ℂ = 0 := fun i j ↦
    (hf _ _).mp (by fin_cases i <;> fin_cases j <;> decide)
  have hW_sub : W ≤ (Submodule.span ℂ {f 0})ᗮ := Submodule.span_le.mpr fun _ hx ↦
    mem_orth_span_set fun _ h0 ↦ (Set.mem_singleton_iff.mp h0) ▸ by
      rcases hx with rfl | rfl | rfl | rfl
      · exact inner_eq_zero_symm.mpr (horth 0 0)
      · exact inner_eq_zero_symm.mpr (horth 1 0)
      · exact inner_eq_zero_symm.mpr (horth 2 0)
      · exact inner_eq_zero_symm.mpr (horth 3 0)
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {f 0})
  have h0_dim : finrank ℂ (Submodule.span ℂ {f 0}) = 1 := finrank_span_singleton (hf.ne_zero 0)
  have hW_le : finrank ℂ W ≤ 2 := by
    have := Submodule.finrank_mono hW_sub
    rw [finrank_euclideanSpace, Fintype.card_fin] at hdim_sum; omega
  rcases le_or_gt (finrank ℂ W) 1 with h1 | h2
  · left
    have hmem (k : Fin 4) : f (![1, 2, 3, 4] k) ∈ W := Submodule.subset_span (by
      fin_cases k <;> simp)
    exact ⟨projEq_of_finrank_le_one h1 (hmem 0) (hmem 1) (hf.ne_zero 1) (hf.ne_zero 2),
      projEq_of_finrank_le_one h1 (hmem 0) (hmem 2) (hf.ne_zero 1) (hf.ne_zero 3),
      projEq_of_finrank_le_one h1 (hmem 0) (hmem 3) (hf.ne_zero 1) (hf.ne_zero 4)⟩
  · have hWo : finrank ℂ Wᗮ ≤ 1 := by
      have hs := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace, Fintype.card_fin] at hs; omega
    have hin (j : Fin 4) : f (![0, 5, 6, 7] j) ∈ Wᗮ := mem_orth_span_set fun _ hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl
      · exact horth 0 j
      · exact horth 1 j
      · exact horth 2 j
      · exact horth 3 j
    right
    exact ⟨projEq_of_finrank_le_one hWo (hin 0) (hin 1) (hf.ne_zero 0) (hf.ne_zero 5),
      projEq_of_finrank_le_one hWo (hin 0) (hin 2) (hf.ne_zero 0) (hf.ne_zero 6),
      projEq_of_finrank_le_one hWo (hin 0) (hin 3) (hf.ne_zero 0) (hf.ne_zero 7)⟩

/-- No `FOR(3)` of `graphD6 ⊕g graphG8_6` satisfies `HasLocalSpanning 6`. -/
theorem not_hasLocalSpanning_6_D6_sum_G8_6 {f : Fin 6 ⊕ Fin 8 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep (graphD6 ⊕g graphG8_6) 3 f) : ¬ HasLocalSpanning 6 f := by
  have h05 := (graphD6_for3_projEq (hf.comp_embedding Embedding.sumInl)).1
  rcases graphG8_6_for3_four_projEq (hf.comp_embedding Embedding.sumInr) with
      ⟨h12, h13, h14⟩ | ⟨h05', h06', h07'⟩
  · refine not_hasLocalSpanning_6_of_two_proj_sets
        (S := {Sum.inl 0, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4}) (by decide)
        (u := Sum.inl 0) (v := Sum.inr 1) fun x hx ↦ ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (ProjEq.refl _)
    · exact Or.inl h05.symm
    · exact Or.inr (ProjEq.refl _)
    · exact Or.inr h12.symm
    · exact Or.inr h13.symm
    · exact Or.inr h14.symm
  · refine not_hasLocalSpanning_6_of_two_proj_sets
        (S := {Sum.inl 0, Sum.inl 5, Sum.inr 0, Sum.inr 5, Sum.inr 6, Sum.inr 7}) (by decide)
        (u := Sum.inl 0) (v := Sum.inr 0) fun x hx ↦ ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (ProjEq.refl _)
    · exact Or.inl h05.symm
    · exact Or.inr (ProjEq.refl _)
    · exact Or.inr h05'.symm
    · exact Or.inr h06'.symm
    · exact Or.inr h07'.symm

/-- No `FOR(3)` of `graphD7a ⊕g graphD7a` satisfies `HasLocalSpanning 6`. -/
theorem not_hasLocalSpanning_6_D7a_sum_D7a {f : Fin 7 ⊕ Fin 7 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep (graphD7a ⊕g graphD7a) 3 f) : ¬ HasLocalSpanning 6 f :=
  let ⟨hL1, hL2⟩ := graphD7a_for3_projEq (hf.comp_embedding Embedding.sumInl)
  let ⟨hR1, hR2⟩ := graphD7a_for3_projEq (hf.comp_embedding Embedding.sumInr)
  not_hasLocalSpanning_6_two_triples
    (a₀ := Sum.inl 2) (a₁ := Sum.inl 3) (a₂ := Sum.inl 4)
    (b₀ := Sum.inr 2) (b₁ := Sum.inr 3) (b₂ := Sum.inr 4) (by decide) hL1 hL2 hR1 hR2

/-- The disjoint union `graphD6 ⊕g graphG8_6` admits a `FOR(3)`. -/
theorem hasFOR_graphD6_sum_graphG8_6_3 : HasFOR (graphD6 ⊕g graphG8_6) 3 :=
  isFOR3_sum_intVecs graphD6 graphG8_6
    ![(1,0,0), (0,1,0), (0,0,1), (0,0,1), (0,1,0), (1,0,0)]
    ![(1,1,1), (1,1,-2), (1,1,-2), (1,1,-2), (1,1,-2), (1,1,1), (1,1,1), (1,1,1)]
    (by decide) (by decide) (by decide)

/-- The disjoint union `graphD7a ⊕g graphD7a` admits a `FOR(3)`. -/
theorem hasFOR_graphD7a_sum_graphD7a_3 : HasFOR (graphD7a ⊕g graphD7a) 3 :=
  isFOR3_sum_intVecs graphD7a graphD7a
    ![(1,0,0), (0,1,0), (0,0,1), (0,0,1), (0,0,1), (1,1,0), (1,-1,0)]
    ![(1,2,1), (-3,-1,5), (11,-8,5), (11,-8,5), (11,-8,5), (-2,1,6), (53,76,5)]
    (by decide) (by decide) (by decide)

end Papers.arxiv_2509_26135
