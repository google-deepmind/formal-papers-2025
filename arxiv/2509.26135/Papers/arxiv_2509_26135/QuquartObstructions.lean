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

/-!
# Ququart Forbidden Induced Subgraphs (Lemmas 4 and 5)

Formalization of Section IV.B.1 of `arXiv:2509.26135v3` (`d = 4` ququart subsystems):
1. **Wheel-type obstructions (Lemma 4)**: `wheel4Graph`, `wheel5Graph`, `e6Graph`,
   `e6ChordGraph`, and `w7DoubleChordGraph`.
2. **Balloon-type obstructions (Lemma 5)**: `balloon5Graph`, `b6LoopGraph`, and
   `c4BlowupGraph`.

## Source correspondence & errata
* Section IV.B, Lemmas 4–5, and Figures 9–10 in
  `GUPB-forbidden-induced-arXiv-v2.tex` (`arXiv:2509.26135v3`).
* Lemma 4(a) (line 1786) writes `$W_4$` while line 1790 and Fig. 9 establish `$W_5$`; `$W_4 \cong
  K_4$` admits `stdKet` without repeated vectors (`exists_for4_wheel4Graph_no_projEq`). Lemma 5(c)
  (line 1893) omits "not" (cf. line 1896, Fig. 10).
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

/-- The four-vertex wheel graph `W_4` (isomorphic to the complete graph `K_4`). -/
abbrev wheel4Graph : SimpleGraph (Fin 4) := ⊤

/-- `wheel4Graph` admits a `FOR(4)` with pairwise projectively distinct vectors. -/
theorem exists_for4_wheel4Graph_no_projEq :
    ∃ f : Fin 4 → QuditSpace 4,
      IsFaithfulOrthogonalRep wheel4Graph 4 f ∧ ∀ i j, i ≠ j → ¬ ProjEq (f i) (f j) :=
  ⟨stdKet, fun i j ↦ by by_cases hij : i = j <;> simp [wheel4Graph, hij],
    fun i _ hij hproj ↦ hproj.not_orthogonal (stdKet_ne_zero i) (by simp [hij])⟩

/-- The five-vertex wheel graph `W_5` with rim `0 - 1 - 4 - 3 - 0` and hub `2`. -/
abbrev wheel5Graph : SimpleGraph (Fin 5) :=
  mkFinGraph (fun i j ↦ i != j && !((i == 0 && j == 4) || (i == 4 && j == 0) ||
    (i == 1 && j == 3) || (i == 3 && j == 1))) (by decide) (by decide)

/-- The five-vertex wheel graph `W_5` admits a faithful orthogonal representation in `ℂ^4`. -/
theorem hasFOR_wheel5Graph_4 : HasFOR wheel5Graph 4 :=
  let f : Fin 5 → QuditSpace 4 :=
    ![ket4 1 0 0 0, ket4 0 1 0 0, ket4 0 0 1 0, ket4 0 1 0 1, ket4 1 0 0 0]
  ⟨f, fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [wheel5Graph, f]⟩

/-- Every `OR(4)` of `wheel5Graph` assigns projectively equal vectors to `{0, 4}` or `{1, 3}`. -/
theorem wheel5Graph_or4_projEq {f : Fin 5 → QuditSpace 4} (hf : IsOrthogonalRep wheel5Graph 4 f) :
    ProjEq (f 0) (f 4) ∨ ProjEq (f 1) (f 3) := by
  rw [or_iff_not_imp_left]; intro h04
  let U : Submodule ℂ (QuditSpace 4) := Submodule.span ℂ {f 0, f 4}
  let W : Submodule ℂ (QuditSpace 4) := Submodule.span ℂ {f 2, f 0, f 4}
  have hU2 : 2 ≤ Module.finrank ℂ U := by_contra fun hlt ↦ h04
    (projEq_of_finrank_le_one (W := U) (Nat.le_of_lt_succ (not_le.mp hlt))
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) (hf.1 0) (hf.1 4))
  have hf2_orth : f 2 ∈ Uᗮ := mem_span_orthogonal_of_forall (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl) <;> exact hf.2 (by decide))
  have hUW : U < W := lt_of_le_of_ne (Submodule.span_mono fun _ hx ↦ Set.mem_insert_of_mem _ hx)
    fun hEq ↦ hf.1 2 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal U (f 2)).mp hf2_orth (f 2)
      (hEq ▸ Submodule.subset_span (Set.mem_insert (f 2) _))))
  have hW_orth_le : Module.finrank ℂ Wᗮ ≤ 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hUW
    have := Submodule.finrank_add_finrank_orthogonal W
    have : Module.finrank ℂ (QuditSpace 4) = 4 := by simp
    omega
  have hmem : ∀ k : Fin 5, wheel5Graph.Adj 2 k → wheel5Graph.Adj 0 k →
      wheel5Graph.Adj 4 k → f k ∈ Wᗮ := fun k h2k h0k h4k ↦ mem_span_orthogonal_of_forall (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl | rfl); exacts [hf.2 h2k, hf.2 h0k, hf.2 h4k])
  exact projEq_of_finrank_le_one hW_orth_le (hmem 1 (by decide) (by decide) (by decide))
    (hmem 3 (by decide) (by decide) (by decide)) (hf.1 1) (hf.1 3)

/-- Every `FOR(4)` of `wheel5Graph` assigns projectively equal vectors to `{0, 4}` or `{1, 3}`. -/
theorem wheel5Graph_for4_projEq {f : Fin 5 → QuditSpace 4}
    (hf : IsFaithfulOrthogonalRep wheel5Graph 4 f) :
    ProjEq (f 0) (f 4) ∨ ProjEq (f 1) (f 3) := wheel5Graph_or4_projEq hf.isOrthogonalRep

/-- The six-vertex envelope graph `E_6` (`wheel5Graph` on `0..4` plus `5` adjacent to `1, 4`). -/
abbrev e6Graph : SimpleGraph (Fin 6) :=
  mkFinGraph (fun i j ↦ if h : i.1 < 5 ∧ j.1 < 5 then
      decide (wheel5Graph.Adj ⟨i.1, h.1⟩ ⟨j.1, h.2⟩)
    else (i == 5 && (j == 1 || j == 4)) || (j == 5 && (i == 1 || i == 4))) (by decide) (by decide)

/-- The six-vertex chorded envelope graph `E_6^|` (`e6Graph` plus edge `{2, 5}`). -/
abbrev e6ChordGraph : SimpleGraph (Fin 6) :=
  mkFinGraph (fun i j ↦ decide (e6Graph.Adj i j) || (i == 2 && j == 5) || (i == 5 && j == 2))
    (by decide) (by decide)

/-- The seven-vertex graph `W_7^{||}` (`wheel5Graph` on `0..4` plus `{0, 5}` and `{3, 6}`). -/
abbrev w7DoubleChordGraph : SimpleGraph (Fin 7) :=
  mkFinGraph (fun i j ↦ if h : i.1 < 5 ∧ j.1 < 5 then
      decide (wheel5Graph.Adj ⟨i.1, h.1⟩ ⟨j.1, h.2⟩)
    else (i == 0 && j == 5) || (i == 5 && j == 0) || (i == 3 && j == 6) || (i == 6 && j == 3))
    (by decide) (by decide)

private lemma not_hasFOR4_of_wheel5_ext {k : ℕ} {G : SimpleGraph (Fin (5 + k))}
    (hemb : ∀ i j : Fin 5, G.Adj (Fin.castAdd k i) (Fin.castAdd k j) ↔ wheel5Graph.Adj i j)
    (w₁ w₂ : Fin (5 + k)) (hw₁ : ¬ (G.Adj (Fin.castAdd k 0) w₁ ↔ G.Adj (Fin.castAdd k 4) w₁))
    (hw₂ : ¬ (G.Adj (Fin.castAdd k 1) w₂ ↔ G.Adj (Fin.castAdd k 3) w₂)) : ¬ HasFOR G 4 := by
  rintro ⟨f, hf⟩
  rcases wheel5Graph_for4_projEq (hf.comp_embedding
    (mkFinEmbedding (Fin.castAdd k) (Fin.castAdd_injective 5 k) hemb)) with h04 | h13
  · exact hw₁ (adj_iff_of_projEq hf h04 w₁)
  · exact hw₂ (adj_iff_of_projEq hf h13 w₂)

/-- The envelope graph `e6Graph` does not admit a `FOR(4)`. -/
theorem not_hasFOR_e6Graph_4 : ¬ HasFOR e6Graph 4 :=
  not_hasFOR4_of_wheel5_ext (k := 1) (by decide) 5 5 (by decide) (by decide)

/-- The chorded envelope graph `e6ChordGraph` does not admit a `FOR(4)`. -/
theorem not_hasFOR_e6ChordGraph_4 : ¬ HasFOR e6ChordGraph 4 :=
  not_hasFOR4_of_wheel5_ext (k := 1) (by decide) 5 5 (by decide) (by decide)

/-- The seven-vertex graph `w7DoubleChordGraph` does not admit a `FOR(4)`. -/
theorem not_hasFOR_w7DoubleChordGraph_4 : ¬ HasFOR w7DoubleChordGraph 4 :=
  not_hasFOR4_of_wheel5_ext (k := 2) (by decide) 5 6 (by decide) (by decide)

/-- The five-vertex balloon graph `B_5` (`K_4` on `0..3` plus `4` adjacent to `0, 2, 3`). -/
abbrev balloon5Graph : SimpleGraph (Fin 5) :=
  mkFinGraph (fun i j ↦ i != j && !((i == 1 && j == 4) || (i == 4 && j == 1)))
    (by decide) (by decide)

/-- The balloon graph `balloon5Graph` admits a faithful orthogonal representation in `ℂ^4`. -/
theorem hasFOR_balloon5Graph_4 : HasFOR balloon5Graph 4 :=
  let f : Fin 5 → QuditSpace 4 := ![stdKet 0, stdKet 1, stdKet 2, stdKet 3, stdKet 1]
  ⟨f, fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [balloon5Graph, f]⟩

/-- Every `FOR(4)` of `balloon5Graph` assigns projectively equal vectors to `{1, 4}` and
projectively distinct vectors to every other distinct pair. -/
theorem balloon5Graph_for4_projEq {f : Fin 5 → QuditSpace 4}
    (hf : IsFaithfulOrthogonalRep balloon5Graph 4 f) :
    ProjEq (f 1) (f 4) ∧
      ∀ i j : Fin 5, i ≠ j → ¬ ((i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)) → ¬ ProjEq (f i) (f j) := by
  refine ⟨?_, fun i j hij hnot hproj ↦ hf.not_adj_of_projEq hproj ?_⟩
  · let idx : Fin 3 → Fin 5 := ![0, 2, 3]
    have hli : LinearIndependent ℂ (fun a : Fin 3 ↦ f (idx a)) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (fun a ↦ hf.ne_zero (idx a))
        fun a b hab ↦ (hf (idx a) (idx b)).mp (by revert a b hab; decide)
    let W : Submodule ℂ (QuditSpace 4) := Submodule.span ℂ (Set.range fun a : Fin 3 ↦ f (idx a))
    have hW_orth : Module.finrank ℂ Wᗮ ≤ 1 := by
      have : Module.finrank ℂ W = 3 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
      have := Submodule.finrank_add_finrank_orthogonal W
      have : Module.finrank ℂ (QuditSpace 4) = 4 := by simp
      omega
    have hmem : ∀ k : Fin 5, (∀ a : Fin 3, balloon5Graph.Adj (idx a) k) → f k ∈ Wᗮ := fun k hk ↦
      mem_span_orthogonal_of_forall (by rintro _ ⟨a, rfl⟩; exact (hf (idx a) k).mp (hk a))
    exact projEq_of_finrank_le_one hW_orth
      (hmem 1 (by decide)) (hmem 4 (by decide)) (hf.ne_zero 1) (hf.ne_zero 4)
  · clear hproj; revert i j hij hnot; decide

/-- The six-vertex graph `B_6^∘` (`balloon5Graph` on `0..4` plus `{4, 5}`). -/
abbrev b6LoopGraph : SimpleGraph (Fin 6) :=
  mkFinGraph (fun i j ↦ if h : i.1 < 5 ∧ j.1 < 5 then
      decide (balloon5Graph.Adj ⟨i.1, h.1⟩ ⟨j.1, h.2⟩)
    else (i == 4 && j == 5) || (i == 5 && j == 4)) (by decide) (by decide)

/-- The six-vertex graph `C_4^{(3)}` (`balloon5Graph` on `0..4` plus `5` adjacent to `0, 1, 3`). -/
abbrev c4BlowupGraph : SimpleGraph (Fin 6) :=
  mkFinGraph (fun i j ↦ i != j && !((i == 1 && j == 4) || (i == 4 && j == 1) ||
    (i == 2 && j == 5) || (i == 5 && j == 2) || (i == 4 && j == 5) || (i == 5 && j == 4)))
    (by decide) (by decide)

/-- The six-vertex graph `b6LoopGraph` (`B_6^∘`) does not admit a `FOR(4)`. -/
theorem not_hasFOR_b6LoopGraph_4 : ¬ HasFOR b6LoopGraph 4 := fun ⟨_, hf⟩ ↦
  absurd (adj_iff_of_projEq hf (balloon5Graph_for4_projEq (hf.comp_embedding
    (mkFinEmbedding (Fin.castAdd 1) (Fin.castAdd_injective 5 1) (by decide)))).1 5) (by decide)

/-- The six-vertex graph `c4BlowupGraph` (`C_4^{(3)}`) does not admit a `FOR(4)` (line 1893 of
`arXiv:2509.26135v3` omits "not", whereas line 1896 and Figure 10 establish non-existence). -/
theorem not_hasFOR_c4BlowupGraph_4 : ¬ HasFOR c4BlowupGraph 4 := fun ⟨_, hf⟩ ↦ by
  have h14 := (balloon5Graph_for4_projEq (hf.comp_embedding
    (mkFinEmbedding ![0, 1, 2, 3, 4] (by decide) (by decide)))).1
  have h25 := (balloon5Graph_for4_projEq (hf.comp_embedding
    (mkFinEmbedding ![0, 2, 1, 3, 5] (by decide) (by decide)))).1
  exact absurd ((hf 4 5).mpr (h25.inner_right_eq_zero_iff.mp
    (h14.inner_left_eq_zero_iff.mp ((hf 1 2).mp (by decide))))) (by decide)

end Papers.arxiv_2509_26135
