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
# Small Obstruction Graphs and Disconnected 13-Vertex Candidate LOGs

Formalization of the small forbidden induced subgraph obstructions and the disconnected 13-vertex
4-regular candidate classification for `arXiv:2509.26135v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_26135.squareGraph`, `Papers.arxiv_2509_26135.diamondGraph`,
  `Papers.arxiv_2509_26135.squareGraph_or3_projEq`,
  `Papers.arxiv_2509_26135.diamondGraph_for3_projEq`,
  `Papers.arxiv_2509_26135.diamondGraph_for3_unique_up_to_unitary`.
* `Papers.arxiv_2509_26135.clique4Graph`, `Papers.arxiv_2509_26135.houseGraph`,
  `Papers.arxiv_2509_26135.kiteGraph`, `Papers.arxiv_2509_26135.a6Graph`,
  `Papers.arxiv_2509_26135.ladder3Graph`, `Papers.arxiv_2509_26135.IsO3Free`,
  `Papers.arxiv_2509_26135.hasFOR3_imp_isO3Free`,
  `Papers.arxiv_2509_26135.not_hasFOR_ladder3Graph_3`,
  `Papers.arxiv_2509_26135.not_hasFOR_graphM10778_3`.
* `Papers.arxiv_2509_26135.graphD6`, `Papers.arxiv_2509_26135.graphD7a`,
  `Papers.arxiv_2509_26135.graphD7b`,
  `Papers.arxiv_2509_26135.disconnected_fourRegular_card13_hasFOR3_iff`,
  `Papers.arxiv_2509_26135.not_hasLocalSpanning_5_D6_sum_D7a`.

## Source correspondence

* Section II.B.3, Lemma 1, Section III.B, Section III.C.1,
  Eq. (4), Lemma 2, and Appendix A, Eq. (10), Lemma 6 in `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace
open Finset Module SimpleGraph

private def mkFinEmbedding {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (g : Fin m → Fin n) (hinj : ∀ i j, g i = g j → i = j)
    (hrel : ∀ i j, H.Adj (g i) (g j) ↔ G.Adj i j) : G ↪g H :=
  { toFun := g, inj' := hinj, map_rel_iff' := fun {i j} ↦ hrel i j }

private lemma false_of_projEq_adj_not_adj {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → QuditSpace d} (hf : IsFaithfulOrthogonalRep G d f) {u v : V}
    (hp : ProjEq (f u) (f v)) (w : V) (huw : G.Adj u w) (hvw : ¬ G.Adj v w) : False := by
  have hm : w ∈ G.neighborSet u := huw; rw [hf.neighborSet_eq_of_projEq hp] at hm; exact hvw hm

private lemma not_projEq_of_inner_ne {d : ℕ} {u v : QuditSpace d} (w : QuditSpace d)
    (hu : ⟪w, u⟫_ℂ = 0) (hv : ⟪w, v⟫_ℂ ≠ 0) : ¬ ProjEq u v :=
  fun hp ↦ hv (hp.inner_right_eq_zero_iff.mp hu)

/-! ### 1. Square and Diamond Graphs -/

/-- The 4-cycle (square) graph on `Fin 4` with edges `{0,1}`, `{1,2}`, `{2,3}`, and `{3,0}`. -/
abbrev squareGraph : SimpleGraph (Fin 4) :=
  mkFinGraph (fun i j ↦ [(0, 1), (1, 2), (2, 3), (3, 0)].any fun p ↦
    (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The diamond graph on `Fin 4` obtained from `squareGraph` by adding the diagonal `{0,2}`. -/
abbrev diamondGraph : SimpleGraph (Fin 4) :=
  mkFinGraph (fun i j ↦ [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)].any fun p ↦
    (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- In every `OR(3)` of `squareGraph`, an opposite vertex pair is projectively equal. -/
theorem squareGraph_or3_projEq {f : Fin 4 → QuditSpace 3} (hf : IsOrthogonalRep squareGraph 3 f) :
    ProjEq (f 0) (f 2) ∨ ProjEq (f 1) (f 3) := by
  rw [or_iff_not_imp_left]; intro h02
  let W := Submodule.span ℂ ({f 0, f 2} : Set (QuditSpace 3))
  have hW_ge : 2 ≤ finrank ℂ W := by
    by_contra hlt; exact h02 (projEq_of_finrank_le_one (W := W) (by omega)
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) (hf.1 0) (hf.1 2))
  have hsum : finrank ℂ W + finrank ℂ Wᗮ = 3 := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using W.finrank_add_finrank_orthogonal
  have horth (k : Fin 4) (h0k : squareGraph.Adj 0 k) (h2k : squareGraph.Adj 2 k) : f k ∈ Wᗮ :=
    (Submodule.mem_orthogonal W (f k)).mpr fun u hu ↦ Submodule.span_induction
      (by rintro x (rfl | rfl) <;> [exact hf.2 h0k; exact hf.2 h2k]) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  exact projEq_of_finrank_le_one (W := Wᗮ) (by omega)
    (horth 1 (by decide) (by decide)) (horth 3 (by decide) (by decide)) (hf.1 1) (hf.1 3)

/-- In every `FOR(3)` of `squareGraph`, an opposite vertex pair is projectively equal. -/
theorem squareGraph_for3_projEq {f : Fin 4 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep squareGraph 3 f) : ProjEq (f 0) (f 2) ∨ ProjEq (f 1) (f 3) :=
  squareGraph_or3_projEq hf.isOrthogonalRep

/-- The diamond graph admits a faithful orthogonal representation in `ℂ^3`. -/
theorem hasFOR_diamondGraph_3 : HasFOR diamondGraph 3 :=
  ⟨![stdKet 0, stdKet 2, stdKet 1, stdKet 2],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diamondGraph]⟩

/-- Every `FOR(3)` of `diamondGraph` equates `{1,3}` projectively and no other distinct pair. -/
theorem diamondGraph_for3_projEq {f : Fin 4 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep diamondGraph 3 f) :
    ProjEq (f 1) (f 3) ∧ ∀ i j : Fin 4, i ≠ j → ¬ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) →
      ¬ ProjEq (f i) (f j) := by
  have hle : ∀ u v : Fin 4, squareGraph.Adj u v → diamondGraph.Adj u v := by decide
  have hadj : ∀ i j : Fin 4, i ≠ j → ¬ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) →
      diamondGraph.Adj i j := by decide
  exact ⟨(squareGraph_or3_projEq ⟨hf.ne_zero, fun u v h ↦ (hf u v).mp (hle u v h)⟩).resolve_left
    (fun h02 ↦ hf.not_adj_of_projEq h02 (by decide : diamondGraph.Adj 0 2)),
    fun i j hij hnot hp ↦ hf.not_adj_of_projEq hp (hadj i j hij hnot)⟩

/-- Every `FOR(3)` of `diamondGraph` is unique up to a unitary on `ℂ^3` and nonzero scalars. -/
theorem diamondGraph_for3_unique_up_to_unitary {f : Fin 4 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep diamondGraph 3 f) :
    ∃ (U : QuditSpace 3 ≃ₗᵢ[ℂ] QuditSpace 3) (c : Fin 4 → ℂ),
      (∀ i, c i ≠ 0) ∧ ∀ i, f i = c i • U (![stdKet 0, stdKet 2, stdKet 1, stdKet 2] i) := by
  rcases (diamondGraph_for3_projEq hf).1.symm with ⟨c₃, hc₃, hf3⟩
  let g : Fin 3 → QuditSpace 3 := ![f 0, f 2, f 1]; let e := fun k ↦ ((‖g k‖ : ℂ)⁻¹) • g k
  have hg_ne (k : Fin 3) : g k ≠ 0 := by fin_cases k <;> exact hf.ne_zero _
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro k l; by_cases hkl : k = l
    · subst hkl
      simp only [ite_true, e, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      have hn : (‖g k‖ : ℂ) ≠ 0 := by simp [hg_ne k]
      rw [inner_self_eq_norm_sq_to_K]; field_simp [hn]; norm_cast
    · have horth : ⟪g k, g l⟫_ℂ = 0 := by
        fin_cases k <;> fin_cases l
        all_goals first | exact absurd rfl hkl | exact (hf _ _).mp (by decide)
      simp [hkl, e, inner_smul_left, inner_smul_right, horth]
  let L : QuditSpace 3 →ₗ[ℂ] QuditSpace 3 :=
    { toFun := fun v ↦ ∑ k : Fin 3, v.ofLp k • e k
      map_add' := fun u v ↦ by simp [add_smul, sum_add_distrib]
      map_smul' := fun c v ↦ by simp [smul_sum, mul_smul] }
  have hL_iso (u v : QuditSpace 3) : ⟪L u, L v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [show L u = ∑ k : Fin 3, u.ofLp k • e k from rfl,
        show L v = ∑ l : Fin 3, v.ofLp l • e l from rfl, sum_inner]
    simp [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he,
      PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  let Li := L.isometryOfInner hL_iso
  let U := LinearIsometryEquiv.ofSurjective Li (LinearMap.injective_iff_surjective.mp Li.injective)
  have hU (k : Fin 3) : U (stdKet k) = e k := by
    change ∑ j : Fin 3, (stdKet k).ofLp j • e j = e k; simp [stdKet_apply]
  have hn (i : Fin 4) : (‖f i‖ : ℂ) ≠ 0 := by simp [hf.ne_zero i]
  refine ⟨U, ![(‖f 0‖ : ℂ), (‖f 1‖ : ℂ), (‖f 2‖ : ℂ), c₃ * (‖f 1‖ : ℂ)],
    fun i ↦ by fin_cases i <;> simp [hf.ne_zero 0, hf.ne_zero 1, hf.ne_zero 2, hc₃], fun i ↦ ?_⟩
  fin_cases i <;> [simp [hU 0, e, g, smul_smul, mul_inv_cancel₀ (hn 0)];
    simp [hU 2, e, g, smul_smul, mul_inv_cancel₀ (hn 1)];
    simp [hU 1, e, g, smul_smul, mul_inv_cancel₀ (hn 2)];
    simp [hU 2, e, g, hf3, smul_smul, mul_assoc, mul_inv_cancel₀ (hn 1)]]

/-- In dimension `d = 4`, `squareGraph` admits a `FOR(4)` with no projectively equal vertices. -/
theorem exists_for4_squareGraph_no_projEq : ∃ f : Fin 4 → QuditSpace 4,
    IsFaithfulOrthogonalRep squareGraph 4 f ∧ ∀ i j, i ≠ j → ¬ ProjEq (f i) (f j) := by
  let f : Fin 4 → QuditSpace 4 := ![ket4 1 0 0 0, ket4 0 1 0 0, ket4 1 0 1 1, ket4 0 1 1 (-1)]
  have hf : IsFaithfulOrthogonalRep squareGraph 4 f :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [f, squareGraph]
  have h02 : ¬ ProjEq (f 0) (f 2) :=
    not_projEq_of_inner_ne (ket4 0 0 1 0) (by simp [f]) (by simp [f])
  have h13 : ¬ ProjEq (f 1) (f 3) :=
    not_projEq_of_inner_ne (ket4 0 0 1 0) (by simp [f]) (by simp [f])
  refine ⟨f, hf, fun i j hij hp ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact hf.not_adj_of_projEq hp (by decide) |
      exact h02 hp | exact h02 hp.symm | exact h13 hp | exact h13 hp.symm

/-- In dimension `d = 4`, `diamondGraph` admits a `FOR(4)` with no projectively equal vertices. -/
theorem exists_for4_diamondGraph_no_projEq : ∃ f : Fin 4 → QuditSpace 4,
    IsFaithfulOrthogonalRep diamondGraph 4 f ∧ ∀ i j, i ≠ j → ¬ ProjEq (f i) (f j) := by
  let f : Fin 4 → QuditSpace 4 := ![ket4 1 0 0 0, ket4 0 0 1 0, ket4 0 1 0 0, ket4 0 0 1 1]
  have hf : IsFaithfulOrthogonalRep diamondGraph 4 f :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [f, diamondGraph]
  have h13 : ¬ ProjEq (f 1) (f 3) :=
    not_projEq_of_inner_ne (ket4 0 0 0 1) (by simp [f]) (by simp [f])
  refine ⟨f, hf, fun i j hij hp ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact hf.not_adj_of_projEq hp (by decide) |
      exact h13 hp | exact h13 hp.symm

/-! ### 2. Forbidden Induced Subgraphs in Dimension Three -/

/-- The complete graph `C_4` on 4 vertices. -/
abbrev clique4Graph : SimpleGraph (Fin 4) := ⊤

/-- The 5-vertex house graph `H_5` on `Fin 5`. -/
abbrev houseGraph : SimpleGraph (Fin 5) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 4)].any fun p ↦
    (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The 5-vertex kite graph `K_5` on `Fin 5`. -/
abbrev kiteGraph : SimpleGraph (Fin 5) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4)].any fun p ↦
    (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The 6-vertex graph `A_6` with edges `{0,3}`, `{0,4}`, `{0,5}`, `{1,4}`, `{1,5}`, `{2,5}`. -/
abbrev a6Graph : SimpleGraph (Fin 6) :=
  mkFinGraph (fun i j ↦ [(0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 5)].any fun p ↦
    (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The 6-vertex 3-ladder graph `L_6` on `Fin 6`. -/
abbrev ladder3Graph : SimpleGraph (Fin 6) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 3), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)].any fun p ↦
    (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- Freedom from induced `clique4Graph`, `houseGraph`, `kiteGraph`, and `a6Graph`. -/
def IsO3Free {V : Type*} (G : SimpleGraph V) : Prop :=
  IsEmpty (clique4Graph ↪g G) ∧ IsEmpty (houseGraph ↪g G) ∧
    IsEmpty (kiteGraph ↪g G) ∧ IsEmpty (a6Graph ↪g G)

@[simp] theorem isO3Free_iff {V : Type*} {G : SimpleGraph V} :
    IsO3Free G ↔ IsEmpty (clique4Graph ↪g G) ∧ IsEmpty (houseGraph ↪g G) ∧
      IsEmpty (kiteGraph ↪g G) ∧ IsEmpty (a6Graph ↪g G) := Iff.rfl

/-- The 4-clique `clique4Graph` admits no three-dimensional orthogonal representation. -/
theorem not_hasOR_clique4Graph_3 : ¬ HasOR clique4Graph 3 := fun ⟨_, hf⟩ ↦ by
  have h := card_clique_le_of_isOrthogonalRep hf (s := univ) (by simp); simp at h

/-- The 4-clique `clique4Graph` admits no three-dimensional faithful orthogonal representation. -/
theorem not_hasFOR_clique4Graph_3 : ¬ HasFOR clique4Graph 3 :=
  fun h ↦ not_hasOR_clique4Graph_3 h.toHasOR

/-- The house graph `houseGraph` admits no three-dimensional faithful orthogonal representation. -/
theorem not_hasFOR_houseGraph_3 : ¬ HasFOR houseGraph 3 := fun ⟨_, hf⟩ ↦ by
  rcases squareGraph_for3_projEq
      (hf.comp_embedding (mkFinEmbedding ![0, 1, 4, 3] (by decide) (by decide))) with h | h <;>
    exact false_of_projEq_adj_not_adj hf h 2 (by decide) (by decide)

/-- The kite graph `kiteGraph` admits no three-dimensional faithful orthogonal representation. -/
theorem not_hasFOR_kiteGraph_3 : ¬ HasFOR kiteGraph 3 := fun ⟨_, hf⟩ ↦
  false_of_projEq_adj_not_adj hf (diamondGraph_for3_projEq
    (hf.comp_embedding (mkFinEmbedding ![0, 2, 1, 3] (by decide) (by decide)))).1
    4 (by decide) (by decide)

/-- The graph `a6Graph` admits no three-dimensional faithful orthogonal representation. -/
theorem not_hasFOR_a6Graph_3 : ¬ HasFOR a6Graph 3 := fun ⟨_, hf⟩ ↦ by
  rcases squareGraph_for3_projEq
      (hf.comp_embedding (mkFinEmbedding ![0, 4, 1, 5] (by decide) (by decide))) with h01 | h45 <;>
    [exact false_of_projEq_adj_not_adj hf h01 3 (by decide) (by decide);
     exact false_of_projEq_adj_not_adj hf h45.symm 2 (by decide) (by decide)]

/-- Every graph admitting a three-dimensional faithful orthogonal representation is `IsO3Free`. -/
theorem hasFOR3_imp_isO3Free {V : Type*} {G : SimpleGraph V} (h : HasFOR G 3) : IsO3Free G :=
  ⟨⟨fun e ↦ not_hasFOR_of_embedding not_hasFOR_clique4Graph_3 e h⟩,
   ⟨fun e ↦ not_hasFOR_of_embedding not_hasFOR_houseGraph_3 e h⟩,
   ⟨fun e ↦ not_hasFOR_of_embedding not_hasFOR_kiteGraph_3 e h⟩,
   ⟨fun e ↦ not_hasFOR_of_embedding not_hasFOR_a6Graph_3 e h⟩⟩

/-- The house graph `houseGraph` admits an unfaithful `OR(3)`. -/
theorem hasOR_houseGraph_3 : HasOR houseGraph 3 :=
  ⟨![stdKet 0, stdKet 1, stdKet 2, stdKet 1, stdKet 0], fun v ↦ by fin_cases v <;> simp,
    fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [houseGraph]⟩

/-- The kite graph `kiteGraph` admits an unfaithful `OR(3)`. -/
theorem hasOR_kiteGraph_3 : HasOR kiteGraph 3 :=
  ⟨![stdKet 0, stdKet 1, stdKet 2, stdKet 2, stdKet 0], fun v ↦ by fin_cases v <;> simp,
    fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [kiteGraph]⟩

/-- The graph `a6Graph` admits an unfaithful `OR(3)`. -/
theorem hasOR_a6Graph_3 : HasOR a6Graph 3 :=
  ⟨![stdKet 0, stdKet 0, stdKet 0, stdKet 1, stdKet 1, stdKet 1], fun v ↦ by fin_cases v <;> simp,
    fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [a6Graph]⟩

/-- The 3-ladder graph `ladder3Graph` admits no `FOR(3)`. -/
theorem not_hasFOR_ladder3Graph_3 : ¬ HasFOR ladder3Graph 3 := fun ⟨_, hf⟩ ↦ by
  rcases squareGraph_for3_projEq
      (hf.comp_embedding (mkFinEmbedding ![0, 1, 2, 3] (by decide) (by decide))) with h02 | h13 <;>
    [exact false_of_projEq_adj_not_adj hf h02 5 (by decide) (by decide);
     exact false_of_projEq_adj_not_adj hf h13.symm 4 (by decide) (by decide)]

/-- The circulant 13-vertex 4-regular graph `M_{10778}` with step set `{±1, ±5}` modulo `13`. -/
abbrev graphM10778 : SimpleGraph (Fin 13) :=
  mkFinGraph (fun i j ↦ let d := i - j; d == 1 || d == 12 || d == 5 || d == 8)
    (by decide) (by decide)

/-- The graph `graphM10778` is 4-regular. -/
theorem isRegularOfDegree_graphM10778 : graphM10778.IsRegularOfDegree 4 := by
  intro v; rw [degree, neighborFinset_eq_filter]; revert v; decide

/-- The graph `graphM10778` is connected. -/
theorem connected_graphM10778 : graphM10778.Connected := by
  have hstep : ∀ k : Fin 13, graphM10778.Adj k (k + 1) := by decide
  have h0 (n : ℕ) : graphM10778.Reachable 0 (n • (1 : Fin 13)) := by
    induction n with
    | zero => simp
    | succ n ih => simpa [succ_nsmul] using ih.trans (hstep (n • (1 : Fin 13))).reachable
  have hval : ∀ u : Fin 13, u.val • (1 : Fin 13) = u := by decide
  exact ⟨fun u v ↦ (hval u ▸ h0 u.val).symm.trans (hval v ▸ h0 v.val)⟩

/-- The 3-ladder graph `ladder3Graph` embeds as an induced subgraph into `graphM10778`. -/
theorem ladder3Graph_embeds_graphM10778 : Nonempty (ladder3Graph ↪g graphM10778) :=
  ⟨mkFinEmbedding ![0, 1, 6, 5, 4, 12] (by decide) (by decide)⟩

/-- The graph `graphM10778` admits no three-dimensional faithful orthogonal representation. -/
theorem not_hasFOR_graphM10778_3 : ¬ HasFOR graphM10778 3 :=
  let ⟨e⟩ := ladder3Graph_embeds_graphM10778; not_hasFOR_of_embedding not_hasFOR_ladder3Graph_3 e

/-! ### 3. Disconnected 13-Vertex 4-Regular Candidate LOGs -/

/-- The unique 6-vertex 4-regular graph `D_6` (missing `{0,5}`, `{1,4}`, `{2,3}`). -/
abbrev graphD6 : SimpleGraph (Fin 6) :=
  mkFinGraph (fun i j ↦ (i != j) && !([(0, 5), (1, 4), (2, 3)].any fun p ↦
    (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))) (by decide) (by decide)

/-- The 7-vertex 4-regular graph `D_{7,a}` whose complement is `{2,3,4}` plus `0-5-1-6-0`. -/
abbrev graphD7a : SimpleGraph (Fin 7) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5),
    (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)].any fun p ↦
      (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- The 7-vertex 4-regular graph `D_{7,b}` whose complement is the 7-cycle `0-5-2-3-4-1-6-0`. -/
abbrev graphD7b : SimpleGraph (Fin 7) :=
  mkFinGraph (fun i j ↦ [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4),
    (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)].any fun p ↦
      (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) (by decide) (by decide)

/-- Every connected component of an `r`-regular finite graph has at least `r + 1` vertices. -/
theorem card_component_ge_succ_of_isRegularOfDegree {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (c : G.ConnectedComponent) : r + 1 ≤ c.supp.ncard := by
  classical
  obtain ⟨v, hv⟩ := c.nonempty_supp; let S : Finset V := insert v (G.neighborFinset v)
  have hsub : (S : Set V) ⊆ c.supp := fun w hw ↦ (mem_insert.mp hw).elim
    (fun h ↦ h ▸ hv) (fun hwn ↦ c.mem_supp_of_adj_mem_supp hv ((G.mem_neighborFinset v w).mp hwn))
  have hcardS : S.card = r + 1 := by
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, hreg v, add_comm]
  exact hcardS ▸ Set.ncard_coe_finset S ▸ Set.ncard_le_ncard hsub (Set.toFinite c.supp)

/-- Every 5-vertex 4-regular simple graph is isomorphic to `⊤ : SimpleGraph (Fin 5)`. -/
theorem fourRegular_card5_iso_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcard : Fintype.card V = 5) (hreg : G.IsRegularOfDegree 4) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 5))) := by
  classical
  refine ⟨⟨Fintype.equivOfCardEq (by simp [hcard]), fun {u v} ↦ ?_⟩⟩
  simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  refine ⟨fun hne ↦ not_not.mp fun hnot ↦ ?_, fun hadj ↦ hadj.ne⟩
  exact ((Gᶜ.degree_eq_zero u).mp (by rw [G.degree_compl u, hcard, hreg u])) v
    ((compl_adj G u v).mpr ⟨hne, hnot⟩)

/-- The 5-clique `⊤ : SimpleGraph (Fin 5)` admits no `FOR(3)`. -/
theorem not_hasFOR_top_fin5_3 : ¬ HasFOR (⊤ : SimpleGraph (Fin 5)) 3 := fun ⟨_, hf⟩ ↦ by
  have h := card_clique_le_of_isOrthogonalRep hf.isOrthogonalRep (s := univ) (by simp); simp at h

private lemma mkIsoFromCompl {n : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : SimpleGraph (Fin n)} (hcard : Fintype.card V = n) (vec : Fin n → V)
    (hinj : Function.Injective vec) (cadj : Fin n → Fin n → Prop)
    (hcompl : ∀ i j, Gᶜ.Adj (vec i) (vec j) ↔ cadj i j)
    (hK : ∀ i j, (i ≠ j ∧ ¬ cadj i j) ↔ K.Adj i j) : Nonempty (G ≃g K) := by
  let e := Equiv.ofBijective vec ((Fintype.bijective_iff_injective_and_card vec).mpr
    ⟨hinj, by simp [hcard]⟩)
  refine ⟨({ toEquiv := e, map_rel_iff' := fun {i j} ↦ ?_ } : K ≃g G).symm⟩
  change G.Adj (vec i) (vec j) ↔ K.Adj i j; rw [← hK i j]; by_cases hij : i = j
  · subst hij; exact ⟨fun h ↦ False.elim (G.loopless.irrefl _ h), fun h ↦ False.elim (h.1 rfl)⟩
  · have hc : Gᶜ.Adj (vec i) (vec j) ↔ vec i ≠ vec j ∧ ¬ G.Adj (vec i) (vec j) := Iff.rfl
    rw [hcompl i j, and_iff_right (hinj.ne hij)] at hc; tauto

private lemma adj_iff_of_degree_eq_two {V : Type*} {H : SimpleGraph V} [H.LocallyFinite]
    (hdeg : ∀ v, H.degree v = 2) {v u w : V} (huw : u ≠ w) (hu : H.Adj v u) (hw : H.Adj v w)
    (z : V) : H.Adj v z ↔ z = u ∨ z = w := by
  classical
  have hsub : ({u, w} : Finset V) ⊆ H.neighborFinset v := fun x hx ↦ (mem_insert.mp hx).elim
    (fun h ↦ h ▸ (H.mem_neighborFinset v u).mpr hu)
    (fun h ↦ (mem_singleton.mp h) ▸ (H.mem_neighborFinset v w).mpr hw)
  have hEq := eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree, hdeg v,
    card_pair huw])
  rw [← H.mem_neighborFinset v z, ← hEq, mem_insert, mem_singleton]

private lemma adj_pair_of_forall_adj_or {V : Type*} {H : SimpleGraph V} [H.LocallyFinite]
    (hdeg : ∀ v, H.degree v = 2) {u y z : V} (hyz : y ≠ z)
    (hsub : ∀ w, H.Adj u w → w = y ∨ w = z) : H.Adj u y ∧ H.Adj u z := by
  classical
  have hfs : H.neighborFinset u ⊆ {y, z} := fun w hw ↦ by
    rcases hsub w ((H.mem_neighborFinset u w).mp hw) with rfl | rfl <;> simp
  have hEq := eq_of_subset_of_card_le hfs (by rw [H.card_neighborFinset_eq_degree, hdeg u,
    card_pair hyz])
  exact ⟨(H.mem_neighborFinset u y).mp (hEq.symm ▸ mem_insert_self y {z}),
    (H.mem_neighborFinset u z).mp (hEq.symm ▸ mem_insert_of_mem (by simp))⟩

private lemma exists_other_neighbor_of_degree_two {V : Type*} {H : SimpleGraph V}
    [H.LocallyFinite] (hdeg : ∀ v, H.degree v = 2) {u v : V} (huv : H.Adj u v) :
    ∃ w : V, w ≠ u ∧ H.Adj v w := by
  classical
  have hsub := singleton_subset_iff.mpr ((H.mem_neighborFinset v u).mpr huv.symm)
  obtain ⟨w, hw⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hsub,
    H.card_neighborFinset_eq_degree, hdeg v, card_singleton] : (H.neighborFinset v \ {u}).card = 1)
  have hm := mem_sdiff.mp (hw ▸ mem_singleton_self w)
  exact ⟨w, by simpa using hm.2, (H.mem_neighborFinset v w).mp hm.1⟩

private lemma neighborFinset_subset_sdiff_of_cycle {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [H.LocallyFinite] (hdeg : ∀ v, H.degree v = 2) (c : Fin (k + 3) → V)
    (hinj : Function.Injective c) (hstep : ∀ i : Fin (k + 3), H.Adj (c i) (c (i + 1))) {u : V}
    (hu : u ∈ univ \ univ.image c) : H.neighborFinset u ⊆ (univ \ univ.image c) \ {u} :=
  fun z hz ↦ by
    have hadj : H.Adj u z := (H.mem_neighborFinset u z).mp hz
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hzS ↦ ?_⟩,
      notMem_singleton.mpr hadj.ne.symm⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp hzS
    have hpm_ne : c (i - 1) ≠ c (i + 1) := hinj.ne fun h ↦ by
      have hval := congrArg Fin.val (show (1 + 1 : Fin (k + 3)) = 0 by
        rw [← sub_eq_zero.mpr h.symm]; abel)
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k + 3)] at hval
    rcases (adj_iff_of_degree_eq_two hdeg hpm_ne (by simpa using (hstep (i - 1)).symm)
      (hstep i) u).mp hadj.symm with rfl | rfl <;>
      exact (mem_sdiff.mp hu).2 (mem_image_of_mem c (mem_univ _))

private lemma not_cycle_of_card_seven {k : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] (hcard : Fintype.card V = 7) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hdeg : ∀ v, H.degree v = 2) (htri : ¬ ∃ a b c : V, H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)
    (c : Fin (k + 3) → V) (hinj : Function.Injective c)
    (hstep : ∀ i : Fin (k + 3), H.Adj (c i) (c (i + 1))) : False := by
  classical
  let R := univ \ univ.image c
  have hR : R.card = 7 - (k + 3) := by
    simp [R, card_sdiff_of_subset (subset_univ _), hcard, card_image_of_injective _ hinj]
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < R.card)
  have hsub₀ := neighborFinset_subset_sdiff_of_cycle hdeg c hinj hstep hu₀
  obtain ⟨u₁, u₂, hu₁₂, hN₀⟩ := card_eq_two.mp (by rw [H.card_neighborFinset_eq_degree, hdeg u₀])
  have hu₁_N : u₁ ∈ H.neighborFinset u₀ := hN₀ ▸ mem_insert_self u₁ {u₂}
  have hu₂_N : u₂ ∈ H.neighborFinset u₀ := hN₀ ▸ mem_insert_of_mem (mem_singleton_self u₂)
  have hu₁_R := (mem_sdiff.mp (hsub₀ hu₁_N)).1; have hu₂_R := (mem_sdiff.mp (hsub₀ hu₂_N)).1
  have hEq₁ := eq_of_subset_of_card_le
    (neighborFinset_subset_sdiff_of_cycle hdeg c hinj hstep hu₁_R) (by
      rw [H.card_neighborFinset_eq_degree, hdeg u₁,
        card_sdiff_of_subset (singleton_subset_iff.mpr hu₁_R), card_singleton, hR]; omega)
  have hu₂_in₁ : u₂ ∈ H.neighborFinset u₁ := by
    rw [hEq₁]; exact mem_sdiff.mpr ⟨hu₂_R, notMem_singleton.mpr hu₁₂.symm⟩
  exact htri ⟨u₀, u₁, u₂, (H.mem_neighborFinset u₀ u₁).mp hu₁_N,
    (H.mem_neighborFinset u₁ u₂).mp hu₂_in₁, (H.mem_neighborFinset u₀ u₂).mp hu₂_N⟩

/-- Every 6-vertex 4-regular simple graph is isomorphic to `graphD6`. -/
theorem fourRegular_card6_iso_graphD6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcard : Fintype.card V = 6) (hreg : G.IsRegularOfDegree 4) :
    Nonempty (G ≃g graphD6) := by
  classical
  let H : SimpleGraph V := Gᶜ
  have hH (v : V) : ∃! w : V, H.Adj v w := by
    rw [← H.degree_eq_one_iff_existsUnique_adj, G.degree_compl v, hcard, hreg v]
  let p : V → V := fun v ↦ (hH v).choose
  have hp_adj (v : V) : H.Adj v (p v) := (hH v).choose_spec.1
  have hp_iff (v w : V) : H.Adj v w ↔ w = p v :=
    ⟨fun h ↦ (hH v).choose_spec.2 w h, fun h ↦ h ▸ hp_adj v⟩
  have hp_inv (v : V) : p (p v) = v := ((hp_iff (p v) v).mp (hp_adj v).symm).symm
  have hp_ne (v : V) : v ≠ p v := (hp_adj v).ne
  have hp_pair (x y : V) : x ≠ y ∧ x ≠ p y → p x ≠ y ∧ p x ≠ p y := fun ⟨h1, h2⟩ ↦
    ⟨fun h ↦ h2 (by rw [← h, hp_inv x]), fun h ↦ h1 (by rw [← hp_inv x, h, hp_inv y])⟩
  obtain ⟨a₀, -⟩ := card_pos.mp (by rw [card_univ, hcard]; omega : 0 < (univ : Finset V).card)
  have hc2 : ({a₀, p a₀} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨a₁, ha₁⟩ := card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard]
                                      omega : 0 < (univ \ ({a₀, p a₀} : Finset V)).card)
  have ha₁_not : a₁ ≠ a₀ ∧ a₁ ≠ p a₀ := by simpa using ha₁
  have hp₁_not := hp_pair a₁ a₀ ha₁_not
  have hc4 : ({a₀, p a₀, a₁, p a₁} : Finset V).card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  obtain ⟨a₂, ha₂⟩ := card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard]
                                      omega : 0 < (univ \ ({a₀, p a₀, a₁, p a₁} : Finset V)).card)
  have ha₂_all : a₂ ≠ a₀ ∧ a₂ ≠ p a₀ ∧ a₂ ≠ a₁ ∧ a₂ ≠ p a₁ := by simpa using ha₂
  have hp₂_not0 := hp_pair a₂ a₀ ⟨ha₂_all.1, ha₂_all.2.1⟩
  have hp₂_not1 := hp_pair a₂ a₁ ha₂_all.2.2
  let vec : Fin 6 → V := ![a₀, a₁, a₂, p a₂, p a₁, p a₀]
  let pt : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]
  have hinj : Function.Injective vec := List.nodup_ofFn.mp (by
    simp [vec, List.ofFn_succ, ha₁_not.1.symm, ha₂_all.1.symm, hp₂_not0.1.symm, hp₁_not.1.symm,
      hp_ne a₀, ha₂_all.2.2.1.symm, hp₂_not1.1.symm, hp_ne a₁, ha₁_not.2, hp_ne a₂, ha₂_all.2.2.2,
      ha₂_all.2.1, hp₂_not1.2, hp₂_not0.2, hp₁_not.2])
  have hpart (i : Fin 6) : p (vec i) = vec (pt i) := by fin_cases i <;> simp [vec, pt, hp_inv]
  refine mkIsoFromCompl hcard vec hinj (fun i j ↦ j = pt i) (fun i j ↦ ?_) (by decide)
  rw [hp_iff, hpart i, hinj.eq_iff]

/-- The graph `graphD6` admits a three-dimensional faithful orthogonal representation. -/
theorem hasFOR_graphD6_3 : HasFOR graphD6 3 :=
  ⟨![stdKet 0, stdKet 1, stdKet 2, stdKet 2, stdKet 1, stdKet 0],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [graphD6]⟩

/-- Every `FOR(3)` of `graphD6` projectively equates `{0,5}`, `{1,4}`, and `{2,3}`. -/
theorem graphD6_for3_projEq {f : Fin 6 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphD6 3 f) :
    ProjEq (f 0) (f 5) ∧ ProjEq (f 1) (f 4) ∧ ProjEq (f 2) (f 3) :=
  ⟨(diamondGraph_for3_projEq (hf.comp_embedding (mkFinEmbedding ![1, 0, 2, 5] (by decide)
      (by decide)))).1,
   (diamondGraph_for3_projEq (hf.comp_embedding (mkFinEmbedding ![0, 1, 2, 4] (by decide)
      (by decide)))).1,
   (diamondGraph_for3_projEq (hf.comp_embedding (mkFinEmbedding ![0, 2, 1, 3] (by decide)
      (by decide)))).1⟩

/-- Every 7-vertex 4-regular simple graph is isomorphic to `graphD7a` or `graphD7b`. -/
theorem fourRegular_card7_iso_D7a_or_D7b {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcard : Fintype.card V = 7) (hreg : G.IsRegularOfDegree 4) :
    Nonempty (G ≃g graphD7a) ∨ Nonempty (G ≃g graphD7b) := by
  classical
  let H : SimpleGraph V := Gᶜ
  have hdeg (v : V) : H.degree v = 2 := by rw [G.degree_compl v, hcard, hreg v]
  have hno_mid {u v w z : V} (hwu : w ≠ u) (huv : H.Adj u v) (hvw : H.Adj v w)
      (hzu : z ≠ u) (hzw : z ≠ w) (hzv : H.Adj z v) : False :=
    ((adj_iff_of_degree_eq_two hdeg hwu.symm huv.symm hvw z).mp hzv.symm).elim hzu hzw
  by_cases htri : ∃ a b c : V, H.Adj a b ∧ H.Adj b c ∧ H.Adj a c
  · left; obtain ⟨a, b, c, hab, hbc, hac⟩ := htri; let cyc3 : Fin 3 → V := ![a, b, c]
    have hcyc3_inj : Function.Injective cyc3 := List.nodup_ofFn.mp
      (by simp [cyc3, List.ofFn_succ, hab.ne, hac.ne, hbc.ne])
    have hcyc3_step (i : Fin 3) : H.Adj (cyc3 i) (cyc3 (i + 1)) := by
      fin_cases i <;> simp [cyc3, hab, hbc, hac.symm]
    let R : Finset V := univ \ univ.image cyc3
    have hR_card : R.card = 4 := by
      simp [R, card_sdiff_of_subset (subset_univ _), hcard, card_image_of_injective _ hcyc3_inj]
    obtain ⟨r₀, hr₀⟩ := card_pos.mp (by omega : 0 < R.card)
    obtain ⟨r₁, r₃, hr₁₃_ne, hnr₀⟩ :=
      card_eq_two.mp (by rw [H.card_neighborFinset_eq_degree, hdeg r₀])
    have hr₀₁_m : r₁ ∈ H.neighborFinset r₀ := hnr₀ ▸ mem_insert_self r₁ {r₃}
    have hr₀₃_m : r₃ ∈ H.neighborFinset r₀ := hnr₀ ▸ mem_insert_of_mem (mem_singleton_self r₃)
    have hr₀₁ := (H.mem_neighborFinset r₀ r₁).mp hr₀₁_m
    have hr₀₃ := (H.mem_neighborFinset r₀ r₃).mp hr₀₃_m
    have hr₁_R := (mem_sdiff.mp
      (neighborFinset_subset_sdiff_of_cycle hdeg cyc3 hcyc3_inj hcyc3_step hr₀ hr₀₁_m)).1
    have hr₃_R := (mem_sdiff.mp
      (neighborFinset_subset_sdiff_of_cycle hdeg cyc3 hcyc3_inj hcyc3_step hr₀ hr₀₃_m)).1
    let S₃ : Finset V := {r₀, r₁, r₃}
    have hS₃_sub : S₃ ⊆ R := fun x hx ↦ by
      simp only [S₃, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hS₃_card : S₃.card = 3 := by
      rw [card_insert_of_notMem (by simp [hr₀₁.ne, hr₀₃.ne]), card_pair hr₁₃_ne]
    obtain ⟨r₂, hr₂_eq⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset hS₃_sub, hR_card, hS₃_card] : (R \ S₃).card = 1)
    have hr₂_mem := mem_sdiff.mp (hr₂_eq ▸ mem_singleton_self r₂); have hr₂_R : r₂ ∈ R := hr₂_mem.1
    have hr₂_not : r₂ ≠ r₀ ∧ r₂ ≠ r₁ ∧ r₂ ≠ r₃ := by simpa [S₃] using hr₂_mem.2
    obtain ⟨hr₂₁, hr₂₃⟩ := adj_pair_of_forall_adj_or hdeg hr₁₃_ne fun z hadj ↦ by
      have hz_R := (mem_sdiff.mp (neighborFinset_subset_sdiff_of_cycle hdeg cyc3
        hcyc3_inj hcyc3_step hr₂_R ((H.mem_neighborFinset r₂ z).mpr hadj))).1
      by_cases hzS : z ∈ S₃
      · simp only [S₃, mem_insert, mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl <;>
          [exact False.elim (hno_mid hr₁₃_ne.symm hr₀₁.symm hr₀₃ hr₂_not.2.1 hr₂_not.2.2 hadj);
           exact Or.inl rfl; exact Or.inr rfl]
      · exact absurd ((mem_singleton.mp (hr₂_eq ▸ mem_sdiff.mpr ⟨hz_R, hzS⟩)) ▸ hadj)
          (H.loopless.irrefl r₂)
    have memR_ne {x : V} (hx : x ∈ R) : x ≠ a ∧ x ≠ b ∧ x ≠ c := by
      have hxT (i : Fin 3) (h : cyc3 i = x) : False :=
        (mem_sdiff.mp hx).2 (h ▸ mem_image_of_mem cyc3 (mem_univ i))
      exact ⟨Ne.symm (hxT 0), Ne.symm (hxT 1), Ne.symm (hxT 2)⟩
    rcases memR_ne hr₀ with ⟨hr₀a, hr₀b, hr₀c⟩; rcases memR_ne hr₁_R with ⟨hr₁a, hr₁b, hr₁c⟩
    rcases memR_ne hr₂_R with ⟨hr₂a, hr₂b, hr₂c⟩; rcases memR_ne hr₃_R with ⟨hr₃a, hr₃b, hr₃c⟩
    let vec : Fin 7 → V := ![r₀, r₂, a, b, c, r₁, r₃]
    let n₁ : Fin 7 → Fin 7 := ![5, 5, 3, 2, 2, 0, 0]
    let n₂ : Fin 7 → Fin 7 := ![6, 6, 4, 4, 3, 1, 1]
    have hinj : Function.Injective vec := List.nodup_ofFn.mp (by
      simp [vec, List.ofFn_succ, hr₂_not.1.symm, hr₀a, hr₀b, hr₀c, hr₀₁.ne, hr₀₃.ne,
        hr₂a, hr₂b, hr₂c, hr₂_not.2.1, hr₂_not.2.2, hab.ne, hac.ne, hr₁a.symm, hr₃a.symm,
        hbc.ne, hr₁b.symm, hr₃b.symm, hr₁c.symm, hr₃c.symm, hr₁₃_ne])
    have hn_adj (i : Fin 7) : H.Adj (vec i) (vec (n₁ i)) ∧ H.Adj (vec i) (vec (n₂ i)) := by
      fin_cases i <;> simp [vec, n₁, n₂, hr₀₁, hr₀₃, hr₂₁, hr₂₃, hab, hac,
        hab.symm, hbc, hac.symm, hbc.symm, hr₀₁.symm, hr₂₁.symm, hr₀₃.symm, hr₂₃.symm]
    refine mkIsoFromCompl hcard vec hinj (fun i j ↦ j = n₁ i ∨ j = n₂ i) (fun i j ↦ ?_) (by decide)
    rw [adj_iff_of_degree_eq_two hdeg (hinj.ne (by revert i; decide)) (hn_adj i).1 (hn_adj i).2,
      hinj.eq_iff, hinj.eq_iff]
  · right
    have hnotri (a b c : V) (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj a c) : False :=
      htri ⟨a, b, c, h1, h2, h3⟩
    obtain ⟨x₀, -⟩ := card_pos.mp (by rw [card_univ, hcard]; omega : 0 < (univ : Finset V).card)
    obtain ⟨x₁, hx₀₁⟩ := (H.degree_pos_iff_exists_adj x₀).mp (by rw [hdeg x₀]; omega)
    obtain ⟨x₂, hx₂₀, hx₁₂⟩ := exists_other_neighbor_of_degree_two hdeg hx₀₁
    obtain ⟨x₃, hx₃₁, hx₂₃⟩ := exists_other_neighbor_of_degree_two hdeg hx₁₂
    obtain ⟨x₄, hx₄₂, hx₃₄⟩ := exists_other_neighbor_of_degree_two hdeg hx₂₃
    have hx₃₀ : x₃ ≠ x₀ := fun h ↦ hnotri x₀ x₁ x₂ hx₀₁ hx₁₂ (h ▸ hx₂₃.symm)
    have hx₄₁ : x₄ ≠ x₁ := fun h ↦ hnotri x₁ x₂ x₃ hx₁₂ hx₂₃ (h ▸ hx₃₄.symm)
    have hx₄₀ : x₄ ≠ x₀ := fun h40 ↦ by
      let cyc4 : Fin 4 → V := ![x₀, x₁, x₂, x₃]
      exact not_cycle_of_card_seven hcard (le_refl 1) (by decide) hdeg htri cyc4
        (List.nodup_ofFn.mp (by simp [cyc4, List.ofFn_succ, hx₀₁.ne, hx₂₀.symm, hx₃₀.symm,
          hx₁₂.ne, hx₃₁.symm, hx₂₃.ne]))
        (fun i ↦ by fin_cases i <;> simp [cyc4, hx₀₁, hx₁₂, hx₂₃, h40 ▸ hx₃₄])
    obtain ⟨x₅, hx₅₃, hx₄₅⟩ := exists_other_neighbor_of_degree_two hdeg hx₃₄
    have hx₅₂ : x₅ ≠ x₂ := fun h ↦ hnotri x₂ x₃ x₄ hx₂₃ hx₃₄ (h ▸ hx₄₅.symm)
    have hx₅₁ : x₅ ≠ x₁ := fun h51 ↦ hno_mid hx₂₀ hx₀₁ hx₁₂ hx₄₀ hx₄₂ (h51 ▸ hx₄₅)
    have hx₅₀ : x₅ ≠ x₀ := fun h50 ↦ by
      let cyc5 : Fin 5 → V := ![x₀, x₁, x₂, x₃, x₄]
      exact not_cycle_of_card_seven hcard (by decide) (le_refl 2) hdeg htri cyc5
        (List.nodup_ofFn.mp (by simp [cyc5, List.ofFn_succ, hx₀₁.ne, hx₂₀.symm, hx₃₀.symm,
          hx₄₀.symm, hx₁₂.ne, hx₃₁.symm, hx₄₁.symm, hx₂₃.ne, hx₄₂.symm, hx₃₄.ne]))
        (fun i ↦ by fin_cases i <;> simp [cyc5, hx₀₁, hx₁₂, hx₂₃, hx₃₄, h50 ▸ hx₄₅])
    let p6 : Fin 6 → V := ![x₀, x₁, x₂, x₃, x₄, x₅]; let C₆ : Finset V := univ.image p6
    have hp6_inj : Function.Injective p6 := List.nodup_ofFn.mp (by
      simp [p6, List.ofFn_succ, hx₀₁.ne, hx₂₀.symm, hx₃₀.symm, hx₄₀.symm, hx₅₀.symm,
        hx₁₂.ne, hx₃₁.symm, hx₄₁.symm, hx₅₁.symm, hx₂₃.ne, hx₄₂.symm, hx₅₂.symm,
        hx₃₄.ne, hx₅₃.symm, hx₄₅.ne])
    obtain ⟨x₆, hx₆_eq⟩ := card_eq_one.mp (by simp [C₆, card_sdiff_of_subset (subset_univ _),
      hcard, card_image_of_injective _ hp6_inj] : (univ \ C₆).card = 1)
    have hx₆_ne (i : Fin 6) : x₆ ≠ p6 i := fun h ↦
      (mem_sdiff.mp (hx₆_eq ▸ mem_singleton_self x₆)).2 (h ▸ mem_image_of_mem p6 (mem_univ i))
    have hx₀₆ : x₀ ≠ x₆ := (hx₆_ne 0).symm; have hx₁₆ : x₁ ≠ x₆ := (hx₆_ne 1).symm
    have hx₂₆ : x₂ ≠ x₆ := (hx₆_ne 2).symm; have hx₃₆ : x₃ ≠ x₆ := (hx₆_ne 3).symm
    have hx₄₆ : x₄ ≠ x₆ := (hx₆_ne 4).symm; have hx₅₆ : x₅ ≠ x₆ := (hx₆_ne 5).symm
    obtain ⟨hx₆₀, hx₆₅⟩ := adj_pair_of_forall_adj_or hdeg hx₅₀.symm fun z hadj ↦ by
      by_cases hzC : z ∈ C₆
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hzC
        fin_cases i <;> [exact Or.inl rfl;
          exact False.elim (hno_mid hx₂₀ hx₀₁ hx₁₂ (hx₆_ne 0) (hx₆_ne 2) hadj);
          exact False.elim (hno_mid hx₃₁ hx₁₂ hx₂₃ (hx₆_ne 1) (hx₆_ne 3) hadj);
          exact False.elim (hno_mid hx₄₂ hx₂₃ hx₃₄ (hx₆_ne 2) (hx₆_ne 4) hadj);
          exact False.elim (hno_mid hx₅₃ hx₃₄ hx₄₅ (hx₆_ne 3) (hx₆_ne 5) hadj);
          exact Or.inr rfl]
      · exact absurd ((mem_singleton.mp (hx₆_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hzC⟩)) ▸ hadj)
          (H.loopless.irrefl x₆)
    let vec : Fin 7 → V := ![x₀, x₅, x₂, x₃, x₄, x₁, x₆]
    let n₁ : Fin 7 → Fin 7 := ![5, 4, 5, 2, 3, 0, 1]
    let n₂ : Fin 7 → Fin 7 := ![6, 6, 3, 4, 1, 2, 0]
    have hinj : Function.Injective vec := List.nodup_ofFn.mp (by
      simp [vec, List.ofFn_succ, hx₅₀.symm, hx₂₀.symm, hx₃₀.symm, hx₄₀.symm, hx₀₁.ne, hx₀₆,
        hx₅₂, hx₅₃, hx₄₅.ne.symm, hx₅₁, hx₅₆, hx₂₃.ne, hx₄₂.symm, hx₁₂.ne.symm, hx₂₆,
        hx₃₄.ne, hx₃₁, hx₃₆, hx₄₁, hx₄₆, hx₁₆])
    have hn_adj (i : Fin 7) : H.Adj (vec i) (vec (n₁ i)) ∧ H.Adj (vec i) (vec (n₂ i)) := by
      fin_cases i <;> simp [vec, n₁, n₂, hx₀₁, hx₆₀.symm, hx₄₅.symm, hx₆₅.symm,
        hx₁₂.symm, hx₂₃, hx₂₃.symm, hx₃₄, hx₃₄.symm, hx₄₅, hx₀₁.symm, hx₁₂, hx₆₅, hx₆₀]
    refine mkIsoFromCompl hcard vec hinj (fun i j ↦ j = n₁ i ∨ j = n₂ i) (fun i j ↦ ?_) (by decide)
    rw [adj_iff_of_degree_eq_two hdeg (hinj.ne (by revert i; decide)) (hn_adj i).1 (hn_adj i).2,
      hinj.eq_iff, hinj.eq_iff]

/-- The graph `graphD7a` admits a three-dimensional faithful orthogonal representation. -/
theorem hasFOR_graphD7a_3 : HasFOR graphD7a 3 :=
  ⟨![ket3 1 0 0, ket3 0 1 0, ket3 0 0 1, ket3 0 0 1, ket3 0 0 1, ket3 1 1 0, ket3 1 (-1) 0],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [graphD7a]⟩

/-- Every `FOR(3)` of `graphD7a` projectively equates vertices `2`, `3`, and `4`. -/
theorem graphD7a_for3_projEq {f : Fin 7 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep graphD7a 3 f) : ProjEq (f 2) (f 3) ∧ ProjEq (f 3) (f 4) :=
  ⟨(diamondGraph_for3_projEq
      (hf.comp_embedding (mkFinEmbedding ![0, 2, 1, 3] (by decide) (by decide)))).1,
   (diamondGraph_for3_projEq
      (hf.comp_embedding (mkFinEmbedding ![0, 3, 1, 4] (by decide) (by decide)))).1⟩

/-- The house graph `houseGraph` embeds as an induced subgraph into `graphD7b`. -/
theorem houseGraph_embeds_graphD7b : Nonempty (houseGraph ↪g graphD7b) :=
  ⟨mkFinEmbedding ![1, 2, 0, 5, 6] (by decide) (by decide)⟩

/-- The graph `graphD7b` admits no three-dimensional faithful orthogonal representation. -/
theorem not_hasFOR_graphD7b_3 : ¬ HasFOR graphD7b 3 :=
  let ⟨e⟩ := houseGraph_embeds_graphD7b; not_hasFOR_of_embedding not_hasFOR_houseGraph_3 e

/-- The 7-vertex 4-regular graphs `graphD7a` and `graphD7b` are non-isomorphic. -/
theorem isEmpty_iso_graphD7a_graphD7b : IsEmpty (graphD7a ≃g graphD7b) :=
  ⟨fun e ↦ not_hasFOR_graphD7b_3 ((HasFOR.congr e).mp hasFOR_graphD7a_3)⟩

/-- The disjoint union `graphD6 ⊕g graphD7a` admits a `FOR(3)`. -/
theorem hasFOR_graphD6_sum_graphD7a_3 : HasFOR (graphD6 ⊕g graphD7a) 3 := by
  let f₁ : Fin 6 → QuditSpace 3 :=
    ![ket3 1 0 0, ket3 0 1 0, ket3 0 0 1, ket3 0 0 1, ket3 0 1 0, ket3 1 0 0]
  let f₂ : Fin 7 → QuditSpace 3 :=
    ![ket3 1 2 2, ket3 2 1 (-2), ket3 2 (-2) 1, ket3 2 (-2) 1, ket3 2 (-2) 1,
      ket3 7 5 (-4), ket3 1 5 8]
  refine ⟨Sum.elim f₁ f₂, ?_⟩; rintro (u | u) (v | v) <;>
    [fin_cases u <;> fin_cases v <;> simp [f₁, graphD6];
     fin_cases u <;> fin_cases v <;> simp [f₁, f₂];
     fin_cases u <;> fin_cases v <;> simp [f₁, f₂];
     fin_cases u <;> fin_cases v <;> simp [f₂, graphD7a] <;> norm_num]

private lemma isRegularOfDegree_component {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (c : G.ConnectedComponent)
    [c.toSimpleGraph.LocallyFinite] : c.toSimpleGraph.IsRegularOfDegree r := by
  classical
  rintro ⟨v, hv⟩; rw [degree, ← hreg v, degree]
  refine card_nbij Subtype.val
    (fun w hw ↦ (G.mem_neighborFinset v w.1).mpr ((c.toSimpleGraph_adj hv w.2).mp
      ((c.toSimpleGraph.mem_neighborFinset ⟨v, hv⟩ w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
  have hadj := (G.mem_neighborFinset v w).mp hw; have hwc := c.mem_supp_of_adj_mem_supp hv hadj
  exact ⟨⟨w, hwc⟩, (c.toSimpleGraph.mem_neighborFinset ⟨v, hv⟩ ⟨w, hwc⟩).mpr
    ((c.toSimpleGraph_adj hv hwc).mpr hadj), rfl⟩

private lemma sum_iso_D6_D7a_of_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (h1 : 5 ≤ Fintype.card V₁) (hle : Fintype.card V₁ ≤ Fintype.card V₂)
    (hsum : Fintype.card V₁ + Fintype.card V₂ = 13) (hr1 : G₁.IsRegularOfDegree 4)
    (hr2 : G₂.IsRegularOfDegree 4) (hFOR : HasFOR (G₁ ⊕g G₂) 3) :
    Nonempty ((G₁ ⊕g G₂) ≃g (graphD6 ⊕g graphD7a)) := by
  rcases hFOR with ⟨g, hg⟩
  have hnot5 : Fintype.card V₁ ≠ 5 := fun h5 ↦
    let ⟨e5⟩ := fourRegular_card5_iso_top h5 hr1
    not_hasFOR_top_fin5_3 ((HasFOR.congr e5).mp
      ⟨g ∘ Embedding.sumInl, hg.comp_embedding Embedding.sumInl⟩)
  obtain ⟨e1⟩ := fourRegular_card6_iso_graphD6 (by omega) hr1
  cases fourRegular_card7_iso_D7a_or_D7b (by omega) hr2 with
  | inl h2 => obtain ⟨e2⟩ := h2; exact ⟨Iso.sumCongr e1 e2⟩
  | inr h2 =>
    obtain ⟨e2⟩ := h2
    exact False.elim (not_hasFOR_graphD7b_3 ((HasFOR.congr e2).mp
      ⟨g ∘ Embedding.sumInr, hg.comp_embedding Embedding.sumInr⟩))

/-- A disconnected 13-vertex 4-regular simple graph admits a three-dimensional faithful orthogonal
representation if and only if it is isomorphic to `graphD6 ⊕g graphD7a`. -/
theorem disconnected_fourRegular_card13_hasFOR3_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcard : Fintype.card V = 13)
    (hreg : G.IsRegularOfDegree 4) (hconn : ¬ G.Connected) :
    HasFOR G 3 ↔ Nonempty (G ≃g (graphD6 ⊕g graphD7a)) := by
  classical
  refine ⟨fun hFOR ↦ ?_, fun ⟨e⟩ ↦ (HasFOR.congr e).mpr hasFOR_graphD6_sum_graphD7a_3⟩
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c₁, c₂, hc12⟩ := not_subsingleton_iff_nontrivial.mp
    (fun hs ↦ hconn ⟨G.subsingleton_connectedComponent_iff.mp hs⟩)
  have hsum_all : ∑ c : G.ConnectedComponent, c.supp.ncard = 13 := by
    rw [G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card, hcard]
  have hge5 := card_component_ge_succ_of_isRegularOfDegree hreg
  have huniv_eq : (univ : Finset G.ConnectedComponent) = {c₁, c₂} := by
    by_contra hne
    obtain ⟨c₃, -, hc₃_not⟩ := exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, Ne.symm hne⟩)
    have hle := sum_le_sum_of_subset (subset_univ ({c₁, c₂, c₃} : Finset G.ConnectedComponent))
      (f := fun c ↦ c.supp.ncard)
    have hc13 : c₁ ≠ c₃ := fun h ↦ hc₃_not (by simp [h])
    have hc23 : c₂ ≠ c₃ := fun h ↦ hc₃_not (by simp [h])
    rw [sum_insert (by simp [hc12, hc13]), sum_pair hc23, hsum_all] at hle
    have := hge5 c₁; have := hge5 c₂; have := hge5 c₃; omega
  have hmem_or (v : V) : v ∈ c₁ ∨ v ∈ c₂ :=
    (mem_insert.mp (huniv_eq ▸ mem_univ (G.connectedComponentMk v))).imp_right mem_singleton.mp
  let eqv : V ≃ c₁ ⊕ c₂ :=
    { toFun := fun v ↦ if h : v ∈ c₁ then Sum.inl ⟨v, h⟩
        else Sum.inr ⟨v, (hmem_or v).resolve_left h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases h : v ∈ c₁ <;> simp [h]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> [simp [hv];
          simp [show v ∉ c₁ from fun h1 ↦ hc12 (ConnectedComponent.eq_of_common_vertex h1 hv)]] }
  let iso_sum : G ≃g (c₁.toSimpleGraph ⊕g c₂.toSimpleGraph) :=
    { toEquiv := eqv, map_rel_iff' := fun {u v} ↦ by
        by_cases hu : u ∈ c₁ <;> by_cases hv : v ∈ c₁
        · simp [eqv, hu, hv, c₁.toSimpleGraph_adj hu hv]
        · simp [eqv, hu, hv, show ¬ G.Adj u v from fun h ↦ hv (c₁.mem_supp_of_adj_mem_supp hu h)]
        · simp [eqv, hu, hv,
            show ¬ G.Adj u v from fun h ↦ hu (c₁.mem_supp_of_adj_mem_supp hv h.symm)]
        · simp [eqv, hu, hv,
            c₂.toSimpleGraph_adj ((hmem_or u).resolve_left hu) ((hmem_or v).resolve_left hv)] }
  have hcard12 : Fintype.card c₁ + Fintype.card c₂ = 13 := by
    simpa [hcard, Fintype.card_sum, eq_comm] using Fintype.card_congr eqv
  have hge (c : G.ConnectedComponent) : 5 ≤ Fintype.card c := by
    simpa [ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card] using hge5 c
  have hr1 := isRegularOfDegree_component hreg c₁; have hr2 := isRegularOfDegree_component hreg c₂
  rcases le_total (Fintype.card c₁) (Fintype.card c₂) with hle | hle
  · obtain ⟨e⟩ := sum_iso_D6_D7a_of_le (hge c₁) hle hcard12 hr1 hr2 ((HasFOR.congr iso_sum).mp hFOR)
    exact ⟨iso_sum.trans e⟩
  · have hswap := iso_sum.trans Iso.sumComm
    obtain ⟨e⟩ := sum_iso_D6_D7a_of_le (hge c₂) hle (by omega) hr2 hr1
      ((HasFOR.congr hswap).mp hFOR)
    exact ⟨hswap.trans e⟩

/-- No `FOR(3)` of `graphD6 ⊕g graphD7a` satisfies `HasLocalSpanning 5`. -/
theorem not_hasLocalSpanning_5_D6_sum_D7a {f : Fin 6 ⊕ Fin 7 → QuditSpace 3}
    (hf : IsFaithfulOrthogonalRep (graphD6 ⊕g graphD7a) 3 f) : ¬ HasLocalSpanning 5 f := by
  intro hspan
  have hf1 : IsFaithfulOrthogonalRep graphD6 3 (fun x ↦ f (Sum.inl x)) :=
    hf.comp_embedding Embedding.sumInl
  have hf2 : IsFaithfulOrthogonalRep graphD7a 3 (fun x ↦ f (Sum.inr x)) :=
    hf.comp_embedding Embedding.sumInr
  rcases (graphD6_for3_projEq hf1).1.symm with ⟨c₁, -, hc₁⟩
  have hp234 := graphD7a_for3_projEq hf2
  rcases hp234.1.symm with ⟨c₂, -, hc₂⟩; rcases (hp234.1.trans hp234.2).symm with ⟨c₃, -, hc₃⟩
  let S : Finset (Fin 6 ⊕ Fin 7) := {Sum.inl 0, Sum.inl 5, Sum.inr 2, Sum.inr 3, Sum.inr 4}
  have htop : Submodule.span ℂ (f '' (S : Set (Fin 6 ⊕ Fin 7))) = ⊤ := hspan S (by decide)
  let g : Fin 2 → QuditSpace 3 := ![f (Sum.inl 0), f (Sum.inr 2)]
  let W := Submodule.span ℂ (Set.range g)
  have hle : Submodule.span ℂ (f '' (S : Set (Fin 6 ⊕ Fin 7))) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
    simp only [S, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> [exact Submodule.subset_span ⟨0, rfl⟩;
      exact hc₁ ▸ W.smul_mem c₁ (Submodule.subset_span ⟨0, rfl⟩);
      exact Submodule.subset_span ⟨1, rfl⟩;
      exact hc₂ ▸ W.smul_mem c₂ (Submodule.subset_span ⟨1, rfl⟩);
      exact hc₃ ▸ W.smul_mem c₃ (Submodule.subset_span ⟨1, rfl⟩)]
  rw [htop, top_le_iff] at hle
  have hfinW : finrank ℂ W ≤ 2 := by simpa [W, Set.finrank] using finrank_range_le_card g
  rw [hle, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hfinW; omega

end Papers.arxiv_2509_26135
