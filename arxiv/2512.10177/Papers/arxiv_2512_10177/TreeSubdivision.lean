module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.MatchingGraphs
public import Papers.arxiv_2512_10177.NearPerfectMatchings
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Edge-Subdivided Trees and Bell Realizability of All Finite Trees

This module formalizes edge-subdivided graphs (`subdivideAllEdges`, `card_subdivideAllEdges`), the
tree subdivision corollary (`bellGraphComplSubdivideAllEdgesIso`, `bellGraphSubdivideFinTree`,
Corollary `cor:tree-subdivision`), and finite-base Bell realizability of all finite trees
(`isBellRealizable_tree`, tree half of Theorem `thm:trees-cycles`). All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Helpers -/

private lemma mem_compl_singleton {V : Type*} {l r : V} (h : l ≠ r) : r ∈ ({l}ᶜ : Set V) :=
  h.symm

private theorem sym2_map_mem_iff {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (v : V) (e : Sym2 V) : f v ∈ e.map f ↔ v ∈ e := by
  induction e using Sym2.ind with | _ x y => simp [hf.eq_iff]

private theorem mem_verts_matching_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (M : Matching G k) (v : V) : v ∈ M.1.verts ↔ ∃ e ∈ M.1.edgeSet, v ∈ e := by
  rw [M.2.1.verts_eq_biUnion_edgeSet, Set.mem_iUnion₂]
  simp only [SetLike.mem_coe, exists_prop]

private theorem mem_verts_matching_congr_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (k : ℕ) (M : Matching G₁ k) (v : V₁) :
    e v ∈ (Matching.congr e k M).1.verts ↔ v ∈ M.1.verts := by
  rw [mem_verts_matching_iff, mem_verts_matching_iff, Matching.edgeSet_congr]
  exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hm⟩ ↦ ⟨f, hf, (sym2_map_mem_iff e.injective v f).mp hm⟩,
    fun ⟨f, hf, hm⟩ ↦ ⟨f.map e, ⟨f, hf, rfl⟩, (sym2_map_mem_iff e.injective v f).mpr hm⟩⟩

private def isoCompl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₁ᶜ ≃g G₂ᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    simp only [compl_adj, RelIso.coe_fn_toEquiv, e.injective.ne_iff, e.map_adj_iff,
      implies_true]

private def pathGraphIsoOfEq {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n := by
  subst h; exact Iso.refl

private def matchingGraphCastIso {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    matchingGraph G k₁ ≃g matchingGraph G k₂ := by
  subst hk; exact Iso.refl

private lemma matchingGraphCastIso_symm_verts {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (N : Matching G k₂) :
    ((matchingGraphCastIso hk).symm N).1.verts = N.1.verts := by
  subst hk; rfl

private def onePointUnionPairCongr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {x₁ : V₁} {x₂ : V₂} {y₁ : W₁} {y₂ : W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (hx₁ : e₁ x₁ = y₁) (hx₂ : e₂ x₂ = y₂) :
    onePointUnionPair G₁ G₂ x₁ x₂ ≃g onePointUnionPair H₁ H₂ y₁ y₂ :=
  let φ₁ := onePointUnionPairIso G₁ G₂ x₁ x₂
  let φ₂ := onePointUnionPairIso H₁ H₂ y₁ y₂
  let toF := onePointUnionPairLift (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂)
    (fun a ↦ gluingInl φ₂ (e₁ a)) (fun b ↦ gluingInr φ₂ (e₂ b))
    (by rw [hx₁, hx₂, gluingInl_onePointUnionPair_basepoint])
  let invF := onePointUnionPairLift (G₁ := H₁) (G₂ := H₂) (x₁ := y₁) (x₂ := y₂)
    (fun a ↦ gluingInl φ₁ (e₁.symm a)) (fun b ↦ gluingInr φ₁ (e₂.symm b))
    (by rw [← hx₁, ← hx₂, e₁.symm_apply_apply, e₂.symm_apply_apply,
      gluingInl_onePointUnionPair_basepoint])
  have hl : ∀ u, invF (toF u) = u := fun u ↦ Quotient.inductionOn u fun p ↦ by
    rcases p with a | b
    · change gluingInl φ₁ (e₁.symm (e₁ a)) = gluingInl φ₁ a; simp
    · change gluingInr φ₁ (e₂.symm (e₂ b)) = gluingInr φ₁ b; simp
  have hr : ∀ v, toF (invF v) = v := fun v ↦ Quotient.inductionOn v fun q ↦ by
    rcases q with a | b
    · change gluingInl φ₂ (e₁ (e₁.symm a)) = gluingInl φ₂ a; simp
    · change gluingInr φ₂ (e₂ (e₂.symm b)) = gluingInr φ₂ b; simp
  { toFun := toF, invFun := invF, left_inv := hl, right_inv := hr
    map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ by
      have hback : (onePointUnionPair G₁ G₂ x₁ x₂).Adj (invF (toF u)) (invF (toF v)) := by
        rcases h with ⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩
        · change gluingInl φ₂ a₁ = toF u at h₁; change gluingInl φ₂ a₂ = toF v at h₂
          rw [← h₁, ← h₂]
          exact (glue_adj_inl_inl φ₁ _ _).mpr (e₁.symm.map_adj_iff.mpr hadj)
        · change gluingInr φ₂ b₁ = toF u at h₁; change gluingInr φ₂ b₂ = toF v at h₂
          rw [← h₁, ← h₂]
          exact (glue_adj_inr_inr φ₁ _ _).mpr (e₂.symm.map_adj_iff.mpr hadj)
      rwa [hl u, hl v] at hback, fun h ↦ by
      rcases h with ⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩
      · exact (glue_adj_inl_inl φ₂ _ _).mpr (e₁.map_adj_iff.mpr hadj)
      · exact (glue_adj_inr_inr φ₂ _ _).mpr (e₂.map_adj_iff.mpr hadj)⟩ }

@[simp]
private lemma onePointUnionPairCongr_symm_inl {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {x₁ : V₁} {x₂ : V₂} {y₁ : W₁} {y₂ : W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (hx₁ : e₁ x₁ = y₁) (hx₂ : e₂ x₂ = y₂) (a : W₁) :
    (onePointUnionPairCongr e₁ e₂ hx₁ hx₂).symm
        (gluingInl (onePointUnionPairIso H₁ H₂ y₁ y₂) a) =
      gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) (e₁.symm a) := rfl

@[simp]
private lemma onePointUnionPairCongr_symm_inr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {x₁ : V₁} {x₂ : V₂} {y₁ : W₁} {y₂ : W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (hx₁ : e₁ x₁ = y₁) (hx₂ : e₂ x₂ = y₂) (b : W₂) :
    (onePointUnionPairCongr e₁ e₂ hx₁ hx₂).symm
        (gluingInr (onePointUnionPairIso H₁ H₂ y₁ y₂) b) =
      gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) (e₂.symm b) := rfl

/-! ### `pathGraph 3` and Edge-Subdivided Graphs (`subdivideAllEdges`) -/

private def path3MatchingZero : Matching (pathGraph 3) 1 :=
  Matching.ofEdgeSet {s(1, 2)}
    (fun e he ↦ by rw [Set.mem_singleton_iff.mp he]; simp [pathGraph_adj])
    (fun _ _ _ h₁ _ h₂ _ ↦ (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm)
    (by simp)

private def path3MatchingTwo : Matching (pathGraph 3) 1 :=
  Matching.ofEdgeSet {s(0, 1)}
    (fun e he ↦ by rw [Set.mem_singleton_iff.mp he]; simp [pathGraph_adj])
    (fun _ _ _ h₁ _ h₂ _ ↦ (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm)
    (by simp)

private lemma edgeSet_path3MatchingZero : path3MatchingZero.1.edgeSet = {s(1, 2)} :=
  Matching.edgeSet_ofEdgeSet _ _ _ _

private lemma edgeSet_path3MatchingTwo : path3MatchingTwo.1.edgeSet = {s(0, 1)} :=
  Matching.edgeSet_ofEdgeSet _ _ _ _

private lemma notMem_verts_path3MatchingZero : (0 : Fin 3) ∉ path3MatchingZero.1.verts := by
  rw [mem_verts_matching_iff]; rintro ⟨e, he, hmem⟩
  rw [edgeSet_path3MatchingZero, Set.mem_singleton_iff] at he
  rw [he, Sym2.mem_iff] at hmem; rcases hmem with h | h <;> simp at h

private lemma notMem_verts_path3MatchingTwo : (2 : Fin 3) ∉ path3MatchingTwo.1.verts := by
  rw [mem_verts_matching_iff]; rintro ⟨e, he, hmem⟩
  rw [edgeSet_path3MatchingTwo, Set.mem_singleton_iff] at he
  rw [he, Sym2.mem_iff] at hmem; rcases hmem with h | h <;> simp at h

private lemma eq_path3MatchingZero_or_two (M : Matching (pathGraph 3) 1) :
    M = path3MatchingZero ∨ M = path3MatchingTwo := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (nearPerfectMatching_ncard_edgeSet (Fintype.card_fin 3) M)
  have hmem : e ∈ (pathGraph 3).edgeSet := M.1.edgeSet_subset (he ▸ Set.mem_singleton e)
  induction e using Sym2.ind with | _ a b =>
  have hadj : (pathGraph 3).Adj a b := hmem
  have hor : s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) := by
    fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj, Sym2.eq_swap]
  rcases hor with heq | heq
  · right; exact Matching.ext_edgeSet (by rw [he, heq, edgeSet_path3MatchingTwo])
  · left; exact Matching.ext_edgeSet (by rw [he, heq, edgeSet_path3MatchingZero])

/-- Vertex `0` is uniquely unmatched in `pathGraph 3`. -/
theorem isUniquelyUnmatched_pathGraph_three_zero : IsUniquelyUnmatched (pathGraph 3) 0 := by
  rw [isUniquelyUnmatched_iff]
  refine ⟨⟨1, by simp⟩, path3MatchingZero, notMem_verts_path3MatchingZero, fun M hM ↦ ?_⟩
  rcases eq_path3MatchingZero_or_two M with rfl | rfl
  · rfl
  · exact False.elim (hM ((mem_verts_matching_iff _ _).mpr ⟨s(0, 1),
      by rw [edgeSet_path3MatchingTwo]; exact Set.mem_singleton _, Sym2.mem_mk_left 0 1⟩))

/-- Vertex `2` is uniquely unmatched in `pathGraph 3`. -/
theorem isUniquelyUnmatched_pathGraph_three_two : IsUniquelyUnmatched (pathGraph 3) 2 := by
  rw [isUniquelyUnmatched_iff]
  refine ⟨⟨1, by simp⟩, path3MatchingTwo, notMem_verts_path3MatchingTwo, fun M hM ↦ ?_⟩
  rcases eq_path3MatchingZero_or_two M with rfl | rfl
  · exact False.elim (hM ((mem_verts_matching_iff _ _).mpr ⟨s(1, 2),
      by rw [edgeSet_path3MatchingZero]; exact Set.mem_singleton _, Sym2.mem_mk_right 1 2⟩))
  · rfl

private noncomputable def matchingGraphPathThreeIso :
    matchingGraph (pathGraph 3) 1 ≃g pathGraph 2 := by
  have hne : path3MatchingZero ≠ path3MatchingTwo := fun h ↦ notMem_verts_path3MatchingZero
    (h ▸ (mem_verts_matching_iff _ _).mpr ⟨s(0, 1),
      by rw [edgeSet_path3MatchingTwo]; exact Set.mem_singleton _, Sym2.mem_mk_left 0 1⟩)
  have hadj : (matchingGraph (pathGraph 3) 1).Adj path3MatchingZero path3MatchingTwo := by
    rw [matchingGraph_adj]
    refine ⟨1, matchingAdjAt_iff_edgeSet.mpr ⟨hne, ?_⟩⟩
    ext e
    simp only [Set.mem_ofPred_eq, edgeSet_path3MatchingZero, edgeSet_path3MatchingTwo,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h, h1⟩ ↦ False.elim (h1 (h ▸ Sym2.mem_mk_left 1 2)),
      fun ⟨h, h1⟩ ↦ False.elim (h1 (h ▸ Sym2.mem_mk_right 0 1))⟩
  let f : Fin 2 → Matching (pathGraph 3) 1 :=
    fun i ↦ if i = 0 then path3MatchingZero else path3MatchingTwo
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j h ↦ ?_, fun M ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [f, hne, hne.symm] at h ⊢
    · rcases eq_path3MatchingZero_or_two M with rfl | rfl
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩
  let eqv := Equiv.ofBijective f hf_bij
  refine { toEquiv := eqv.symm, map_rel_iff' := fun {M₁ M₂} ↦ ?_ }
  obtain ⟨i, rfl⟩ := eqv.surjective M₁; obtain ⟨j, rfl⟩ := eqv.surjective M₂
  rw [eqv.symm_apply_apply, eqv.symm_apply_apply]
  fin_cases i <;> fin_cases j <;> simp only [eqv, Equiv.ofBijective_apply, f]
  · simp
  · simpa [pathGraph_adj] using hadj
  · simpa [pathGraph_adj] using hadj.symm
  · simp

private lemma matchingGraphPathThreeIso_symm_zero :
    matchingGraphPathThreeIso.symm 0 =
      uniqueUnmatchedMatchingOfCard (Fintype.card_fin 3)
        isUniquelyUnmatched_pathGraph_three_zero :=
  eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts _ _ notMem_verts_path3MatchingZero

private lemma matchingGraphPathThreeIso_symm_one_notMem :
    (2 : Fin 3) ∉ (matchingGraphPathThreeIso.symm 1).1.verts :=
  notMem_verts_path3MatchingTwo

/-- The graph obtained from `T : SimpleGraph V` by subdividing every edge once: its vertex type
is `V ⊕ T.edgeSet`, and `Sum.inl u` is adjacent to `Sum.inr e` iff `u ∈ (e : Sym2 V)`. -/
def subdivideAllEdges {V : Type*} (T : SimpleGraph V) : SimpleGraph (V ⊕ T.edgeSet) where
  Adj
    | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl u => u ∈ (e : Sym2 V)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u | e) (v | f) h <;> exact h⟩
  loopless := ⟨by rintro (u | e) h <;> exact h⟩

/-- Unfolded propositional equality for `(subdivideAllEdges T).Adj`. -/
theorem subdivideAllEdges_adj_def {V : Type*} (T : SimpleGraph V) :
    (subdivideAllEdges T).Adj = fun x y ↦ match x, y with
      | .inl u, .inr e => u ∈ (e : Sym2 V)
      | .inr e, .inl u => u ∈ (e : Sym2 V)
      | .inl _, .inl _ => False
      | .inr _, .inr _ => False := by
  rfl

/-- Original vertices of `T` are mutually nonadjacent in `subdivideAllEdges T`. -/
@[simp, grind =]
theorem subdivideAllEdges_adj_inl_inl {V : Type*} (T : SimpleGraph V) (u v : V) :
    (subdivideAllEdges T).Adj (.inl u) (.inl v) ↔ False := Iff.rfl

/-- Subdivision vertices are mutually nonadjacent in `subdivideAllEdges T`. -/
@[simp, grind =]
theorem subdivideAllEdges_adj_inr_inr {V : Type*} (T : SimpleGraph V) (e f : T.edgeSet) :
    (subdivideAllEdges T).Adj (.inr e) (.inr f) ↔ False := Iff.rfl

/-- Adjacency between an original vertex `u` and a subdivision vertex `e`. -/
@[simp, grind =]
theorem subdivideAllEdges_adj_inl_inr {V : Type*} (T : SimpleGraph V) (u : V) (e : T.edgeSet) :
    (subdivideAllEdges T).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) := Iff.rfl

/-- Adjacency between a subdivision vertex `e` and an original vertex `u`. -/
@[simp, grind =]
theorem subdivideAllEdges_adj_inr_inl {V : Type*} (T : SimpleGraph V) (e : T.edgeSet) (u : V) :
    (subdivideAllEdges T).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) := Iff.rfl

/-- Isomorphic graphs have isomorphic edge subdivisions. -/
def subdivideAllEdgesCongr {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) : subdivideAllEdges T₁ ≃g subdivideAllEdges T₂ where
  toEquiv := Equiv.sumCongr e.toEquiv
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f.map e, by
        induction f using Sym2.ind with | _ a b =>
        exact T₂.mem_edgeSet.mpr (e.map_adj_iff.mpr (T₁.mem_edgeSet.mp hf))⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨g.map e.symm, by
        induction g using Sym2.ind with | _ c d =>
        exact T₁.mem_edgeSet.mpr (e.symm.map_adj_iff.mpr (T₂.mem_edgeSet.mp hg))⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by
        change (f.map e).map e.symm = f
        rw [Sym2.map_map]; have h : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
        rw [h]; exact congr_fun Sym2.map_id' f)
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by
        change (g.map e.symm).map e = g
        rw [Sym2.map_map]; have h : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
        rw [h]; exact congr_fun Sym2.map_id' g) }
  map_rel_iff' {x y} := by
    rcases x with u | f <;> rcases y with v | g
    · simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, subdivideAllEdges_adj_inl_inr]
      exact sym2_map_mem_iff e.injective u g.1
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, subdivideAllEdges_adj_inr_inl]
      exact sym2_map_mem_iff e.injective v f.1
    · simp

/-- Every edge-subdivided graph is bipartite and hence triangle-free. -/
theorem cliqueFree_three_subdivideAllEdges {V : Type*} (T : SimpleGraph V) :
    (subdivideAllEdges T).CliqueFree 3 := by
  let c : (subdivideAllEdges T).Coloring (Fin 2) :=
    Coloring.mk (fun | .inl _ => 0 | .inr _ => 1) fun {x y} hadj ↦ by
      rcases x with u | e <;> rcases y with v | f <;> simp at hadj ⊢
  have hcol : (subdivideAllEdges T).Colorable 2 := ⟨c⟩
  exact cliqueFree_of_chromaticNumber_lt (hcol.chromaticNumber_le.trans_lt (by norm_cast))

/-- The vertex cardinality of `subdivideAllEdges T` for a finite tree `T` on `V` is
`2 * |V| - 1`. -/
theorem natCard_subdivideAllEdges {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    Nat.card (V ⊕ T.edgeSet) = 2 * Fintype.card V - 1 := by
  classical
  have hpos := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hcardE : Fintype.card T.edgeSet = T.edgeFinset.card := by
    rw [← Set.toFinset_card]; rfl
  have htree := hT.card_edgeFinset
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, hcardE]; omega

/-- The vertex cardinality of `subdivideAllEdges T` (with a `Fintype` instance) is `2 * |V| - 1`.
-/
theorem card_subdivideAllEdges {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    [Fintype (V ⊕ T.edgeSet)] :
    Fintype.card (V ⊕ T.edgeSet) = 2 * Fintype.card V - 1 := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_subdivideAllEdges T hT

/-- Subdividing every edge of a finite tree produces a tree. -/
theorem isTree_subdivideAllEdges {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) :
    (subdivideAllEdges T).IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hwalk : ∀ {u v : V} (p : T.Walk u v), (subdivideAllEdges T).Reachable (.inl u) (.inl v) :=
    fun p ↦ by
      induction p with
      | nil => exact Reachable.refl _
      | @cons u v w huv q ih =>
        refine Reachable.trans ?_ ih
        exact ⟨Walk.cons (show (subdivideAllEdges T).Adj (.inl u) (.inr ⟨s(u, v), huv⟩)
            from Sym2.mem_mk_left u v)
          (Walk.cons (show (subdivideAllEdges T).Adj (.inr ⟨s(u, v), huv⟩) (.inl v)
            from Sym2.mem_mk_right u v) Walk.nil)⟩
  have hconn : (subdivideAllEdges T).Connected :=
    { preconnected := fun x y ↦ by
        have hreach_inl : ∀ z : V ⊕ T.edgeSet,
            ∃ u : V, (subdivideAllEdges T).Reachable z (.inl u) := fun z ↦ by
          rcases z with u | ⟨e, he⟩
          · exact ⟨u, Reachable.refl _⟩
          · induction e using Sym2.ind with | _ a b =>
            exact ⟨a, ⟨Walk.cons (show (subdivideAllEdges T).Adj (.inr ⟨s(a, b), he⟩) (.inl a)
              from Sym2.mem_mk_left a b) Walk.nil⟩⟩
        obtain ⟨u₁, hu₁⟩ := hreach_inl x; obtain ⟨u₂, hu₂⟩ := hreach_inl y
        exact hu₁.trans ((hwalk (hT.connected u₁ u₂).some).trans hu₂.symm)
      nonempty := ⟨.inl hT.connected.nonempty.some⟩ }
  let _ : Fintype (V ⊕ T.edgeSet) := Fintype.ofFinite _
  let φ : {p : V × T.edgeSet // p.1 ∈ (p.2 : Sym2 V)} → (subdivideAllEdges T).edgeSet :=
    fun ⟨⟨u, e⟩, hu⟩ ↦ ⟨s(.inl u, .inr e), hu⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun ⟨⟨u₁, e₁⟩, _⟩ ⟨⟨u₂, e₂⟩, _⟩ heq ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp heq) with ⟨ha, hb⟩ | ⟨ha, _⟩
      · cases ha; cases hb; rfl
      · cases ha
    · induction f using Sym2.ind with | _ x y =>
      rcases x with u | e <;> rcases y with v | g
      · simp at hf
      · exact ⟨⟨⟨u, g⟩, hf⟩, rfl⟩
      · exact ⟨⟨⟨v, e⟩, hf⟩, Subtype.ext Sym2.eq_swap⟩
      · simp at hf
  have hcard_pair : Fintype.card {p : V × T.edgeSet // p.1 ∈ (p.2 : Sym2 V)} =
      2 * Fintype.card T.edgeSet := by
    let eqv : {p : V × T.edgeSet // p.1 ∈ (p.2 : Sym2 V)} ≃
        Σ e : T.edgeSet, {u : V // u ∈ (e : Sym2 V)} :=
      { toFun := fun ⟨⟨u, e⟩, hu⟩ ↦ ⟨e, ⟨u, hu⟩⟩
        invFun := fun ⟨e, ⟨u, hu⟩⟩ ↦ ⟨⟨u, e⟩, hu⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_sigma]
    have htwo : ∀ e : T.edgeSet, Fintype.card {u : V // u ∈ (e : Sym2 V)} = 2 := fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := (T.mem_edgeSet.mp he).ne
      have heqv : {u : V // u ∈ s(a, b)} ≃ Bool :=
        { toFun := fun ⟨u, _⟩ ↦ decide (u = a)
          invFun := fun c ↦ if c then ⟨a, Sym2.mem_mk_left a b⟩
            else ⟨b, Sym2.mem_mk_right a b⟩
          left_inv := fun ⟨u, hu⟩ ↦ by
            rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp [hab.symm]
          right_inv := fun c ↦ by cases c <;> simp [hab.symm] }
      rw [Fintype.card_congr heqv, Fintype.card_bool]
    simp [htwo, mul_comm]
  have hcardE_sub : Nat.card (subdivideAllEdges T).edgeSet = 2 * Fintype.card T.edgeSet := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.ofBijective φ hφ_bij), hcard_pair]
  have hcardE_T : Fintype.card T.edgeSet = T.edgeFinset.card := by
    rw [← Set.toFinset_card]; rfl
  have hV := natCard_subdivideAllEdges T hT
  have hT_edges := hT.card_edgeFinset
  rw [isTree_iff_connected_and_card]
  exact ⟨hconn, by rw [hcardE_sub, hV, hcardE_T]; omega⟩

/-! ### Leaf-Peeling Decomposition for `cor:tree-subdivision` -/

private lemma exists_unique_adj_of_degree_one {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ l r : V, l ≠ r ∧ T.Adj l r ∧ (∀ w : V, T.Adj l w → w = r) ∧
      (T.induce ({l}ᶜ : Set V)).IsTree := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨r, hlr, hr_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  exact ⟨l, r, hlr.ne, hlr, hr_uniq,
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce {l}ᶜ⟩⟩

private def treeIsoOnePointUnionPathTwo {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    {l r : V} (hlr : l ≠ r) (hadj : T.Adj l r) (huniq : ∀ w : V, T.Adj l w → w = r) :
    T ≃g onePointUnionPair (T.induce ({l}ᶜ : Set V)) (pathGraph 2)
      ⟨r, mem_compl_singleton hlr⟩ 0 :=
  let φ := onePointUnionPairIso (T.induce ({l}ᶜ : Set V)) (pathGraph 2)
    ⟨r, mem_compl_singleton hlr⟩ 0
  let toF : V → GluingVertex φ := fun v ↦
    if hv : v = l then gluingInr φ 1 else gluingInl φ ⟨v, mem_compl_singleton (Ne.symm hv)⟩
  let invF : GluingVertex φ → V :=
    onePointUnionPairLift
      (G₁ := T.induce ({l}ᶜ : Set V)) (G₂ := pathGraph 2)
      (x₁ := ⟨r, mem_compl_singleton hlr⟩) (x₂ := 0)
      Subtype.val (fun i ↦ if i = 0 then r else l) rfl
  { toFun := toF, invFun := invF
    left_inv := fun v ↦ by
      by_cases hv : v = l
      · dsimp only [toF, invF]; simp only [hv, ↓reduceDIte]; rw [onePointUnionPairLift_inr]; simp
      · dsimp only [toF, invF]; simp only [hv, ↓reduceDIte]; rw [onePointUnionPairLift_inl]
    right_inv := fun x ↦ by
      obtain ⟨⟨v, hv⟩, rfl⟩ | ⟨i, rfl⟩ := gluingVertex_eq_inl_or_inr φ x
      · have hv' : v ≠ l := hv
        change toF (invF (gluingInl φ ⟨v, hv⟩)) = gluingInl φ ⟨v, hv⟩
        dsimp only [invF]; rw [onePointUnionPairLift_inl]; dsimp only [toF]
        simp [hv']
      · fin_cases i
        · change toF (invF (gluingInr φ 0)) = gluingInr φ 0
          dsimp only [invF]; rw [onePointUnionPairLift_inr]; dsimp only [toF]
          simp only [↓reduceIte, hlr.symm, ↓reduceDIte]
          exact gluingInl_onePointUnionPair_basepoint _ _ _ _
        · change toF (invF (gluingInr φ 1)) = gluingInr φ 1
          dsimp only [invF]; rw [onePointUnionPairLift_inr]; dsimp only [toF]; simp
    map_rel_iff' := fun {u v} ↦ by
      by_cases hu : u = l <;> by_cases hv : v = l
      · subst hu; subst hv; simp [toF]
      · subst hu
        change (onePointUnionPair _ _ _ _).Adj (toF u) (toF v) ↔ T.Adj u v
        dsimp only [toF, φ]; simp only [↓reduceDIte, hv]
        rw [SimpleGraph.adj_comm, onePointUnionPair_adj_inl_inr_iff]
        simp only [Subtype.ext_iff, pathGraph_adj, Fin.val_zero, Fin.val_one, zero_add,
          one_ne_zero, false_and, or_false]
        exact ⟨fun ⟨hur, _⟩ ↦ hur ▸ hadj, fun hvu ↦ ⟨huniq v hvu, by decide⟩⟩
      · subst hv
        change (onePointUnionPair _ _ _ _).Adj (toF u) (toF v) ↔ T.Adj u v
        dsimp only [toF, φ]; simp only [hu, ↓reduceDIte]
        rw [onePointUnionPair_adj_inl_inr_iff]
        simp only [Subtype.ext_iff, pathGraph_adj, Fin.val_zero, Fin.val_one, zero_add,
          one_ne_zero, false_and, or_false]
        exact ⟨fun ⟨hur, _⟩ ↦ (hur ▸ hadj).symm, fun huv ↦ ⟨huniq u huv.symm, by decide⟩⟩
      · change (onePointUnionPair _ _ _ _).Adj (toF u) (toF v) ↔ T.Adj u v
        dsimp only [toF, φ]; simp only [hu, hv, ↓reduceDIte, glue_adj_inl_inl]; rfl }

private lemma treeIsoOnePointUnionPathTwo_inl_ne {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    {l r : V} (hlr : l ≠ r) (hadj : T.Adj l r) (huniq : ∀ w : V, T.Adj l w → w = r)
    {v : V} (hv : v ≠ l) :
    treeIsoOnePointUnionPathTwo T hlr hadj huniq v =
      gluingInl (onePointUnionPairIso (T.induce ({l}ᶜ : Set V)) (pathGraph 2)
        ⟨r, mem_compl_singleton hlr⟩ 0) ⟨v, mem_compl_singleton (Ne.symm hv)⟩ := by
  change (if h : v = l then _ else _) = _; simp [hv]

private lemma treeIsoOnePointUnionPathTwo_l {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    {l r : V} (hlr : l ≠ r) (hadj : T.Adj l r) (huniq : ∀ w : V, T.Adj l w → w = r) :
    treeIsoOnePointUnionPathTwo T hlr hadj huniq l =
      gluingInr (onePointUnionPairIso (T.induce ({l}ᶜ : Set V)) (pathGraph 2)
        ⟨r, mem_compl_singleton hlr⟩ 0) 1 := by
  change (if h : l = l then _ else _) = _; simp

private def subdivideAllEdgesIsoOnePointUnionPathThree {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) {l r : V} (hlr : l ≠ r) (hadj : T.Adj l r)
    (huniq : ∀ w : V, T.Adj l w → w = r) :
    subdivideAllEdges T ≃g
      onePointUnionPair (subdivideAllEdges (T.induce ({l}ᶜ : Set V))) (pathGraph 3)
        (.inl ⟨r, mem_compl_singleton hlr⟩) 0 :=
  let φ := onePointUnionPairIso (subdivideAllEdges (T.induce ({l}ᶜ : Set V))) (pathGraph 3)
    (.inl ⟨r, mem_compl_singleton hlr⟩) 0
  let e_lr : T.edgeSet := ⟨s(l, r), hadj⟩
  let fV : V → ({l}ᶜ : Set V) := fun x ↦
    if hx : x = l then ⟨r, mem_compl_singleton hlr⟩ else ⟨x, mem_compl_singleton (Ne.symm hx)⟩
  have hfV_ne : ∀ {x : V} (hx : x ≠ l), (fV x).1 = x := fun hx ↦ by simp [fV, hx]
  have hmem_e_lr : ∀ e : T.edgeSet, l ∈ (e : Sym2 V) → e = e_lr := fun ⟨e, he⟩ hl ↦ by
    apply Subtype.ext; change e = s(l, r)
    induction e using Sym2.ind with | _ x y =>
    rcases Sym2.mem_iff.mp hl with rfl | rfl
    · rw [huniq y he]
    · rw [huniq x he.symm, Sym2.eq_swap]
  have he_map_mem : ∀ e : T.edgeSet, l ∉ (e : Sym2 V) →
      e.1.map fV ∈ (T.induce ({l}ᶜ : Set V)).edgeSet := fun ⟨e, he⟩ hnot ↦ by
    induction e using Sym2.ind with | _ x y =>
    have hx : x ≠ l := fun h ↦ hnot (h ▸ Sym2.mem_mk_left x y)
    have hy : y ≠ l := fun h ↦ hnot (h ▸ Sym2.mem_mk_right x y)
    change T.Adj (fV x).1 (fV y).1; rw [hfV_ne hx, hfV_ne hy]; exact he
  let toEdge : ∀ e : T.edgeSet, l ∉ (e : Sym2 V) → (T.induce ({l}ᶜ : Set V)).edgeSet :=
    fun e hnot ↦ ⟨e.1.map fV, he_map_mem e hnot⟩
  let ofEdge : (T.induce ({l}ᶜ : Set V)).edgeSet → T.edgeSet := fun ⟨e', he'⟩ ↦
    ⟨e'.map Subtype.val, by induction e' using Sym2.ind with | _ x y => exact he'⟩
  have hofEdge_notMem : ∀ e' : (T.induce ({l}ᶜ : Set V)).edgeSet, l ∉ (ofEdge e' : Sym2 V) :=
    fun ⟨e', _⟩ hmem ↦ by obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hmem; exact x.2 hx
  have hto_of : ∀ e' : (T.induce ({l}ᶜ : Set V)).edgeSet,
      toEdge (ofEdge e') (hofEdge_notMem e') = e' := fun ⟨e', _⟩ ↦ by
    apply Subtype.ext; dsimp only [toEdge, ofEdge]; rw [Sym2.map_map]
    have hcomp : (fV ∘ Subtype.val) = id := funext fun x ↦ Subtype.ext (hfV_ne x.2)
    rw [hcomp]; exact congr_fun Sym2.map_id' e'
  have hof_to : ∀ (e : T.edgeSet) (hnot : l ∉ (e : Sym2 V)),
      ofEdge (toEdge e hnot) = e := fun ⟨e, _⟩ hnot ↦ by
    apply Subtype.ext; dsimp only [toEdge, ofEdge]
    induction e using Sym2.ind with | _ x y =>
    have hx : x ≠ l := fun h ↦ hnot (h ▸ Sym2.mem_mk_left x y)
    have hy : y ≠ l := fun h ↦ hnot (h ▸ Sym2.mem_mk_right x y)
    simp only [Sym2.map_mk, hfV_ne hx, hfV_ne hy]
  let toF : V ⊕ T.edgeSet → GluingVertex φ
    | .inl v => if hv : v = l then gluingInr φ 2
        else gluingInl φ (.inl ⟨v, mem_compl_singleton (Ne.symm hv)⟩)
    | .inr e => if he : l ∈ (e : Sym2 V) then gluingInr φ 1
        else gluingInl φ (.inr (toEdge e he))
  let invF : GluingVertex φ → V ⊕ T.edgeSet :=
    onePointUnionPairLift
      (G₁ := subdivideAllEdges (T.induce ({l}ᶜ : Set V))) (G₂ := pathGraph 3)
      (x₁ := .inl ⟨r, mem_compl_singleton hlr⟩) (x₂ := 0)
      (fun | .inl v => .inl v.1 | .inr e' => .inr (ofEdge e'))
      (fun i ↦ if i = 0 then .inl r else if i = 1 then .inr e_lr else .inl l) rfl
  have hadj_ui : ∀ (u : V) (f : T.edgeSet),
      (onePointUnionPair (subdivideAllEdges (T.induce ({l}ᶜ : Set V))) (pathGraph 3)
          (.inl ⟨r, mem_compl_singleton hlr⟩) 0).Adj (toF (.inl u)) (toF (.inr f)) ↔
        (subdivideAllEdges T).Adj (.inl u) (.inr f) := fun u f ↦ by
    by_cases hu : u = l <;> by_cases hf : l ∈ (f : Sym2 V)
    · dsimp only [toF, φ]
      simp only [hu, ↓reduceDIte, hf, glue_adj_inr_inr, subdivideAllEdges_adj_inl_inr]
      have h21 : (pathGraph 3).Adj 2 1 := by decide
      simp [h21]
    · dsimp only [toF, φ]
      simp only [hu, ↓reduceDIte, hf, subdivideAllEdges_adj_inl_inr]
      rw [SimpleGraph.adj_comm, iff_false_intro (not_onePointUnionPair_adj_inl_inr
        (subdivideAllEdges (T.induce ({l}ᶜ : Set V))) (pathGraph 3)
        (x₁ := .inl ⟨r, mem_compl_singleton hlr⟩) (x₂ := 0)
        (fun h ↦ by cases h) (by decide))]
    · have hfeq := hmem_e_lr f hf
      have hmem_lr : l ∈ (e_lr : Sym2 V) := Sym2.mem_mk_left l r
      dsimp only [toF, φ]
      simp only [hu, ↓reduceDIte, hfeq, hmem_lr, subdivideAllEdges_adj_inl_inr]
      change (onePointUnionPair (subdivideAllEdges (T.induce ({l}ᶜ : Set V))) (pathGraph 3)
          (Sum.inl ⟨r, mem_compl_singleton hlr⟩) 0).Adj
        (gluingInl (onePointUnionPairIso (subdivideAllEdges (T.induce ({l}ᶜ : Set V)))
          (pathGraph 3) (Sum.inl ⟨r, mem_compl_singleton hlr⟩) 0)
          (Sum.inl ⟨u, mem_compl_singleton (Ne.symm hu)⟩))
        (gluingInr (onePointUnionPairIso (subdivideAllEdges (T.induce ({l}ᶜ : Set V)))
          (pathGraph 3) (Sum.inl ⟨r, mem_compl_singleton hlr⟩) 0) 1) ↔
        u ∈ (e_lr : Sym2 V)
      rw [onePointUnionPair_adj_inl_inr_iff]
      have h01 : (pathGraph 3).Adj 0 1 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [Sum.inl.injEq, Subtype.ext_iff, h01, and_true, e_lr, Sym2.mem_iff, h10,
        false_and, or_false]
      exact ⟨Or.inr, fun h ↦ h.resolve_left hu⟩
    · dsimp only [toF, φ]
      simp only [hu, ↓reduceDIte, hf, glue_adj_inl_inl, subdivideAllEdges_adj_inl_inr]
      obtain ⟨ef, hef⟩ := f
      change l ∉ ef at hf
      change ⟨u, mem_compl_singleton (Ne.symm hu)⟩ ∈ ef.map fV ↔ u ∈ ef
      induction ef using Sym2.ind with | _ a b =>
      have ha : a ≠ l := fun h ↦ hf (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ l := fun h ↦ hf (h ▸ Sym2.mem_mk_right a b)
      simp [Sym2.mem_iff, Subtype.ext_iff, hfV_ne ha, hfV_ne hb]
  have hto_inl_l : toF (.inl l) = gluingInr φ 2 :=
    dite_eq_left_of_eq_true (eq_true rfl)
  have hto_inl_ne : ∀ {v : V} (hv : v ≠ l), toF (.inl v) =
      gluingInl φ (.inl ⟨v, mem_compl_singleton (Ne.symm hv)⟩) := fun hv ↦
    dite_eq_right_of_eq_false (eq_false hv)
  have hto_inr_mem : ∀ {e : T.edgeSet} (he : l ∈ (e : Sym2 V)), toF (.inr e) = gluingInr φ 1 :=
    fun he ↦ dite_eq_left_of_eq_true (eq_true he)
  have hto_inr_nmem : ∀ {e : T.edgeSet} (he : l ∉ (e : Sym2 V)), toF (.inr e) =
      gluingInl φ (.inr (toEdge e he)) := fun he ↦ dite_eq_right_of_eq_false (eq_false he)
  { toFun := toF, invFun := invF
    left_inv := fun x ↦ by
      rcases x with v | e
      · dsimp only [toF, invF]
        by_cases hv : v = l
        · simp only [hv, ↓reduceDIte]; rw [onePointUnionPairLift_inr]; simp
        · simp only [hv, ↓reduceDIte]; rw [onePointUnionPairLift_inl]
      · dsimp only [toF, invF]; by_cases he : l ∈ (e : Sym2 V)
        · simp only [he, ↓reduceDIte]; rw [onePointUnionPairLift_inr]; simp [(hmem_e_lr e he).symm]
        · simp only [he, ↓reduceDIte]; rw [onePointUnionPairLift_inl]; simp [hof_to e he]
    right_inv := fun y ↦ by
      obtain ⟨x', rfl⟩ | ⟨i, rfl⟩ := gluingVertex_eq_inl_or_inr φ y
      · rcases x' with ⟨v, hv⟩ | e'
        · have hv' : v ≠ l := hv
          dsimp only [toF, invF]; rw [onePointUnionPairLift_inl]; simp [hv']
        · dsimp only [toF, invF]; rw [onePointUnionPairLift_inl]
          simp [hofEdge_notMem e', hto_of e']
      · fin_cases i
        · dsimp only [invF]; rw [onePointUnionPairLift_inr]
          change toF (.inl r) = _
          simp only [toF, hlr.symm, ↓reduceDIte]
          exact gluingInl_onePointUnionPair_basepoint _ _ _ _
        · dsimp only [invF]; rw [onePointUnionPairLift_inr]
          change toF (.inr e_lr) = _
          have hmem : l ∈ (e_lr : Sym2 V) := Sym2.mem_mk_left l r
          simp [toF, hmem]
        · dsimp only [toF, invF]; rw [onePointUnionPairLift_inr]; simp
    map_rel_iff' := fun {x y} ↦ by
      change (onePointUnionPair (subdivideAllEdges (T.induce ({l}ᶜ : Set V))) (pathGraph 3)
          (.inl ⟨r, mem_compl_singleton hlr⟩) 0).Adj (toF x) (toF y) ↔
        (subdivideAllEdges T).Adj x y
      rcases x with u | e <;> rcases y with v | f
      · rw [subdivideAllEdges_adj_inl_inl, iff_false]
        by_cases hu : u = l <;> by_cases hv : v = l
        · subst hu; subst hv; rw [hto_inl_l]; exact (SimpleGraph.loopless _).irrefl _
        · subst hu; rw [hto_inl_l, hto_inl_ne hv, SimpleGraph.adj_comm]
          by_cases hvr : v = r
          · subst hvr; dsimp only [φ]; rw [gluingInl_onePointUnionPair_basepoint, glue_adj_inr_inr]
            decide
          · exact not_onePointUnionPair_adj_inl_inr _ (pathGraph 3)
              (fun h ↦ hvr (congr_arg Subtype.val (Sum.inl.inj h))) (by decide)
        · subst hv; rw [hto_inl_ne hu, hto_inl_l]
          by_cases hur : u = r
          · subst hur; dsimp only [φ]; rw [gluingInl_onePointUnionPair_basepoint, glue_adj_inr_inr]
            decide
          · exact not_onePointUnionPair_adj_inl_inr _ (pathGraph 3)
              (fun h ↦ hur (congr_arg Subtype.val (Sum.inl.inj h))) (by decide)
        · rw [hto_inl_ne hu, hto_inl_ne hv, glue_adj_inl_inl]
          exact fun h ↦ h
      · exact hadj_ui u f
      · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := subdivideAllEdges T)]
        exact hadj_ui v e
      · rw [subdivideAllEdges_adj_inr_inr, iff_false]
        by_cases he : l ∈ (e : Sym2 V) <;> by_cases hf : l ∈ (f : Sym2 V)
        · rw [hto_inr_mem he, hto_inr_mem hf]; exact (SimpleGraph.loopless _).irrefl _
        · rw [hto_inr_mem he, hto_inr_nmem hf, SimpleGraph.adj_comm]
          exact not_onePointUnionPair_adj_inl_inr _ (pathGraph 3)
            (fun h ↦ by cases h) (by decide)
        · rw [hto_inr_nmem he, hto_inr_mem hf]
          exact not_onePointUnionPair_adj_inl_inr _ (pathGraph 3)
            (fun h ↦ by cases h) (by decide)
        · rw [hto_inr_nmem he, hto_inr_nmem hf, glue_adj_inl_inl]
          exact fun h ↦ h }

private lemma subdivideAllEdgesIsoOnePointUnionPathThree_inl_ne {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) {l r : V} (hlr : l ≠ r) (hadj : T.Adj l r)
    (huniq : ∀ w : V, T.Adj l w → w = r) {v : V} (hv : v ≠ l) :
    subdivideAllEdgesIsoOnePointUnionPathThree T hlr hadj huniq (.inl v) =
      gluingInl (onePointUnionPairIso (subdivideAllEdges (T.induce ({l}ᶜ : Set V)))
        (pathGraph 3) (.inl ⟨r, mem_compl_singleton hlr⟩) 0)
        (.inl ⟨v, mem_compl_singleton (Ne.symm hv)⟩) := by
  change (if h : v = l then _ else _) = _; simp [hv]

private lemma subdivideAllEdgesIsoOnePointUnionPathThree_inl_l {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) {l r : V} (hlr : l ≠ r) (hadj : T.Adj l r)
    (huniq : ∀ w : V, T.Adj l w → w = r) :
    subdivideAllEdgesIsoOnePointUnionPathThree T hlr hadj huniq (.inl l) =
      gluingInr (onePointUnionPairIso (subdivideAllEdges (T.induce ({l}ᶜ : Set V)))
        (pathGraph 3) (.inl ⟨r, mem_compl_singleton hlr⟩) 0) 2 := by
  change (if h : l = l then _ else _) = _; simp

private lemma exists_matchingGraph_subdivideAllEdges_iso_aux (n : ℕ) (hn : 2 ≤ n) :
    ∀ {V : Type*} [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n → T.IsTree →
      (∀ [Fintype (V ⊕ T.edgeSet)] (v : V), IsUniquelyUnmatched (subdivideAllEdges T) (.inl v)) ∧
      ∃ e : matchingGraph (subdivideAllEdges T) (n - 1) ≃g T,
        ∀ v : V, Sum.inl v ∉ (e.symm v).1.verts := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro V _ T hcard hT
    classical
    have hdeg : ∀ x : V, T.degree x ≤ 2 := fun x ↦ by
      have hsub : T.neighborFinset x ⊆ Finset.univ.erase x := fun y hy ↦
        Finset.mem_erase.mpr ⟨((mem_neighborFinset T x y).mp hy).ne.symm, Finset.mem_univ y⟩
      have hle := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, hcard] at hle
      omega
    obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
    let e2 : T ≃g pathGraph 2 := e.trans (pathGraphIsoOfEq hcard)
    let e01 : (pathGraph 2).edgeSet := ⟨s(0, 1), by simp [pathGraph_adj]⟩
    have he_uniq : ∀ f : (pathGraph 2).edgeSet, f = e01 := fun ⟨f, hf⟩ ↦ by
      apply Subtype.ext; induction f using Sym2.ind with | _ a b =>
      have hadj : (pathGraph 2).Adj a b := hf
      fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj, e01, Sym2.eq_swap]
    let subP2Iso : subdivideAllEdges (pathGraph 2) ≃g pathGraph 3 :=
      { toFun := fun | .inl a => if a = 0 then 0 else 2 | .inr _ => 1
        invFun := fun i ↦ if i = 0 then .inl 0 else if i = 1 then .inr e01 else .inl 1
        left_inv := fun x ↦ by
          rcases x with a | f
          · fin_cases a <;> simp
          · exact congrArg Sum.inr (he_uniq f).symm
        right_inv := fun i ↦ by fin_cases i <;> simp
        map_rel_iff' := fun {x y} ↦ by
          rcases x with a | f <;> rcases y with b | g
          · fin_cases a <;> fin_cases b <;> simp [pathGraph_adj]
          · rw [he_uniq g]; fin_cases a <;> simp [pathGraph_adj, e01]
          · rw [he_uniq f]; fin_cases b <;> simp [pathGraph_adj, e01]
          · rw [he_uniq f, he_uniq g]; simp }
    let eSub : subdivideAllEdges T ≃g pathGraph 3 := (subdivideAllEdgesCongr e2).trans subP2Iso
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have huniq_inl : ∀ [Fintype (V ⊕ T.edgeSet)] (v : V),
        IsUniquelyUnmatched (subdivideAllEdges T) (.inl v) := @fun inst v ↦ by
      let _ := inst
      rw [← isUniquelyUnmatched_congr_iff eSub (.inl v)]
      change IsUniquelyUnmatched (pathGraph 3) (subP2Iso (.inl (e2 v)))
      rcases hfin2 (e2 v) with h0 | h1
      · rw [h0]; exact isUniquelyUnmatched_pathGraph_three_zero
      · rw [h1]; exact isUniquelyUnmatched_pathGraph_three_two
    let iso : matchingGraph (subdivideAllEdges T) (2 - 1) ≃g T :=
      ((matchingGraphCongr eSub 1).trans matchingGraphPathThreeIso).trans e2.symm
    refine ⟨huniq_inl, iso, fun v ↦ ?_⟩
    intro hm
    have hm' : eSub (.inl v) ∈ (matchingGraphCongr eSub 1 (iso.symm v)).1.verts := by
      rw [matchingGraphCongr_apply]
      exact (mem_verts_matching_congr_iff eSub 1 (iso.symm v) (.inl v)).mpr hm
    change eSub (.inl v) ∈ (matchingGraphCongr eSub 1
      ((matchingGraphCongr eSub 1).symm (matchingGraphPathThreeIso.symm (e2 v)))).1.verts at hm'
    rw [(matchingGraphCongr eSub 1).apply_symm_apply] at hm'
    change subP2Iso (.inl (e2 v)) ∈ (matchingGraphPathThreeIso.symm (e2 v)).1.verts at hm'
    rcases hfin2 (e2 v) with h0 | h1
    · rw [h0] at hm'; exact notMem_verts_path3MatchingZero hm'
    · rw [h1] at hm'; exact matchingGraphPathThreeIso_symm_one_notMem hm'
  | succ m hm ih =>
    intro V _ T hcard hT
    classical
    obtain ⟨l, r, hlr, hadj, huniq, hT'⟩ := exists_unique_adj_of_degree_one T hT (by omega)
    let V' := ({l}ᶜ : Set V)
    let T' := T.induce V'
    let r' : V' := ⟨r, mem_compl_singleton hlr⟩
    have hcard_l : Fintype.card {x : V // x = l} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨l, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    have hcard' : Fintype.card V' = m := by
      change Fintype.card {x : V // ¬ x = l} = m
      rw [Fintype.card_subtype_compl, hcard_l, hcard]; omega
    obtain ⟨ih_uniq, e', he'_unmatched⟩ := ih T' hcard' hT'
    let _ : Fintype (V' ⊕ T'.edgeSet) := Fintype.ofFinite _
    have hn_sub' : Fintype.card (V' ⊕ T'.edgeSet) = 2 * (m - 1) + 1 := by
      have hc := card_subdivideAllEdges T' hT'; rw [hcard'] at hc; omega
    have hcard3 : Fintype.card (Fin 3) = 2 * 1 + 1 := by rw [Fintype.card_fin]
    have hv_sub' : IsUniquelyUnmatched (subdivideAllEdges T') (.inl r') := ih_uniq r'
    let iso₁ := matchingGraphOnePointUnionIso (subdivideAllEdges T') (pathGraph 3)
      (.inl r') 0 hn_sub' hv_sub' hcard3 isUniquelyUnmatched_pathGraph_three_zero
    let M_r := uniqueUnmatchedMatchingOfCard hn_sub' hv_sub'
    let M_0 := uniqueUnmatchedMatchingOfCard hcard3 isUniquelyUnmatched_pathGraph_three_zero
    have he'_r : e' M_r = r' := by
      dsimp only [M_r]
      rw [← eq_uniqueUnmatchedMatchingOfCard_of_notMem_verts hn_sub' hv_sub' (he'_unmatched r')]
      exact e'.apply_symm_apply r'
    have he_0 : matchingGraphPathThreeIso M_0 = 0 := by
      dsimp only [M_0]
      rw [← matchingGraphPathThreeIso_symm_zero, matchingGraphPathThreeIso.apply_symm_apply]
    let iso_opu := onePointUnionPairCongr e' matchingGraphPathThreeIso he'_r he_0
    let e_tree := treeIsoOnePointUnionPathTwo T hlr hadj huniq
    let e_sub := subdivideAllEdgesIsoOnePointUnionPathThree T hlr hadj huniq
    have hcast : m + 1 - 1 = m - 1 + 1 := by omega
    let iso_cast := matchingGraphCastIso
      (G := onePointUnionPair (subdivideAllEdges T') (pathGraph 3) (.inl r') 0) hcast
    let iso : matchingGraph (subdivideAllEdges T) (m + 1 - 1) ≃g T :=
      (((matchingGraphCongr e_sub (m + 1 - 1)).trans iso_cast).trans iso₁).trans
        (iso_opu.trans e_tree.symm)
    refine ⟨@fun inst v ↦ ?_, iso, fun v ↦ ?_⟩
    · let _ := inst
      let _ : Fintype (GluingVertex (onePointUnionPairIso (subdivideAllEdges T') (pathGraph 3)
          (.inl r') 0)) := Fintype.ofEquiv _ e_sub.toEquiv
      rw [← isUniquelyUnmatched_congr_iff e_sub (.inl v)]
      by_cases hv : v = l
      · subst hv; rw [subdivideAllEdgesIsoOnePointUnionPathThree_inl_l]
        exact isUniquelyUnmatched_onePointUnionPair_inr hn_sub' hv_sub' hcard3
          isUniquelyUnmatched_pathGraph_three_zero isUniquelyUnmatched_pathGraph_three_two
      · rw [subdivideAllEdgesIsoOnePointUnionPathThree_inl_ne T hlr hadj huniq hv]
        exact isUniquelyUnmatched_onePointUnionPair_inl hn_sub' hv_sub' hcard3
          isUniquelyUnmatched_pathGraph_three_zero (ih_uniq ⟨v, mem_compl_singleton (Ne.symm hv)⟩)
    · intro hm
      have hm' : e_sub (.inl v) ∈ (matchingGraphCongr e_sub (m + 1 - 1) (iso.symm v)).1.verts := by
        rw [matchingGraphCongr_apply]
        exact (mem_verts_matching_congr_iff e_sub (m + 1 - 1) (iso.symm v) (.inl v)).mpr hm
      have hmid : (matchingGraphCongr e_sub (m + 1 - 1)) (iso.symm v) =
          iso_cast.symm (iso₁.symm (iso_opu.symm (e_tree v))) := by
        change (matchingGraphCongr e_sub (m + 1 - 1)) ((matchingGraphCongr e_sub (m + 1 - 1)).symm
          (iso_cast.symm (iso₁.symm (iso_opu.symm (e_tree v))))) = _
        exact (matchingGraphCongr e_sub (m + 1 - 1)).apply_symm_apply _
      rw [hmid, matchingGraphCastIso_symm_verts] at hm'
      by_cases hv : v = l
      · subst hv
        rw [treeIsoOnePointUnionPathTwo_l, onePointUnionPairCongr_symm_inr,
          subdivideAllEdgesIsoOnePointUnionPathThree_inl_l,
          matchingGraphOnePointUnionIso_symm_inr_mem_verts_iff] at hm'
        exact matchingGraphPathThreeIso_symm_one_notMem hm'
      · rw [treeIsoOnePointUnionPathTwo_inl_ne T hlr hadj huniq hv,
          onePointUnionPairCongr_symm_inl,
          subdivideAllEdgesIsoOnePointUnionPathThree_inl_ne T hlr hadj huniq hv,
          matchingGraphOnePointUnionIso_symm_inl_mem_verts_iff] at hm'
        exact he'_unmatched ⟨v, mem_compl_singleton (Ne.symm hv)⟩ hm'

/-- Part of Corollary `cor:tree-subdivision`: in the edge subdivision of a finite tree `T` on at
least `2` vertices, every original vertex `Sum.inl v` is uniquely unmatched. -/
theorem isUniquelyUnmatched_subdivideAllEdges_inl {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) [Fintype (V ⊕ T.edgeSet)] (v : V) :
    IsUniquelyUnmatched (subdivideAllEdges T) (.inl v) :=
  (exists_matchingGraph_subdivideAllEdges_iso_aux (Fintype.card V) hn T rfl hT).1 v

/-- Part of Corollary `cor:tree-subdivision`: for any finite tree `T` on at least `2` vertices, the
near-perfect matching graph of `subdivideAllEdges T` is isomorphic to `T`, sending the matching
with `Sum.inl v` unmatched to `v`. -/
noncomputable def matchingGraphSubdivideAllEdgesIso {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    matchingGraph (subdivideAllEdges T) (Fintype.card V - 1) ≃g T :=
  (exists_matchingGraph_subdivideAllEdges_iso_aux (Fintype.card V) hn T rfl hT).2.choose

/-- The inverse of `matchingGraphSubdivideAllEdgesIso` maps `v : V` to the matching leaving
`Sum.inl v` unmatched. -/
theorem notMem_verts_matchingGraphSubdivideAllEdgesIso_symm {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (v : V) :
    Sum.inl v ∉ ((matchingGraphSubdivideAllEdgesIso T hT hn).symm v).1.verts :=
  (exists_matchingGraph_subdivideAllEdges_iso_aux (Fintype.card V) hn T rfl hT).2.choose_spec v

/-- Corollary `cor:tree-subdivision`: for any finite tree `T` on `n ≥ 2` vertices, the Bell
`n`-coloring graph of the complement of `subdivideAllEdges T` is isomorphic to `T`. -/
noncomputable def bellGraphComplSubdivideAllEdgesIso {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    bellGraph (subdivideAllEdges T)ᶜ (Fintype.card V) ≃g T := by
  classical
  let _ : Fintype (V ⊕ T.edgeSet) := Fintype.ofFinite _
  have hcard : Fintype.card (V ⊕ T.edgeSet) = 2 * Fintype.card V - 1 :=
    card_subdivideAllEdges T hT
  have hk : Fintype.card V - 1 ≤ Fintype.card (V ⊕ T.edgeSet) := by omega
  have heq : Fintype.card (V ⊕ T.edgeSet) - (Fintype.card V - 1) = Fintype.card V := by omega
  let eCast : bellGraph (subdivideAllEdges T)ᶜ (Fintype.card V) ≃g
      bellGraph (subdivideAllEdges T)ᶜ (Fintype.card (V ⊕ T.edgeSet) - (Fintype.card V - 1)) := by
    rw [heq]
  let eMatch := (matchingGraphBellGraphIso (subdivideAllEdges T)
    (cliqueFree_three_subdivideAllEdges T) (Fintype.card V - 1) hk).symm
  exact (eCast.trans eMatch).trans (matchingGraphSubdivideAllEdgesIso T hT hn)

/-- Fin-indexed form of Corollary `cor:tree-subdivision`: for every finite tree `T` on `n ≥ 2`
vertices, there exists a tree `T_s` on `Fin (2 * n - 1)` with `bellGraph T_sᶜ n ≃g T`. -/
theorem bellGraphSubdivideFinTree {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) :
    ∃ T_s : SimpleGraph (Fin (2 * Fintype.card V - 1)),
      T_s.IsTree ∧ Nonempty (bellGraph T_sᶜ (Fintype.card V) ≃g T) := by
  classical
  let _ : Fintype (V ⊕ T.edgeSet) := Fintype.ofFinite _
  let eqv : Fin (2 * Fintype.card V - 1) ≃ V ⊕ T.edgeSet :=
    (Fintype.equivFinOfCardEq (card_subdivideAllEdges T hT)).symm
  let T_s : SimpleGraph (Fin (2 * Fintype.card V - 1)) := (subdivideAllEdges T).comap eqv
  let e : T_s ≃g subdivideAllEdges T := { toEquiv := eqv, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  refine ⟨T_s, e.isTree_iff.mpr (isTree_subdivideAllEdges T hT), ?_⟩
  exact ⟨(bellGraphCongr (isoCompl e) (Fintype.card V)).trans
    (bellGraphComplSubdivideAllEdgesIso T hT hn)⟩

/-! ### Bell Realizability of All Finite Trees (First Half of `thm:trees-cycles`) -/

/-- Tree half of Theorem `thm:trees-cycles`: every finite tree `T` is realizable as a Bell coloring
graph on a finite base graph. -/
theorem isBellRealizable_tree {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) :
    IsBellRealizableFinite T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isBellRealizableFinite_iff]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have hsubV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1.symm)
    let v₀ : V := hT.connected.nonempty.some
    let P₀ : StablePartition (⊥ : SimpleGraph (Fin 1)) 1 :=
      StablePartition.ofColoring (Coloring.mk (fun _ : Fin 1 ↦ (0 : Fin 1)) (by simp))
    have hP_uniq : ∀ P : StablePartition (⊥ : SimpleGraph (Fin 1)) 1, P = P₀ := fun P ↦ by
      refine StablePartition.eq_of_forall_partOf_eq fun i ↦ ?_
      have hi : i = 0 := Subsingleton.elim i 0; subst hi; ext j
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      exact ⟨fun _ ↦ P₀.mem_partOf_self 0, fun _ ↦ P.mem_partOf_self 0⟩
    let eqv : StablePartition (⊥ : SimpleGraph (Fin 1)) 1 ≃ V :=
      { toFun := fun _ ↦ v₀, invFun := fun _ ↦ P₀
        left_inv := fun P ↦ (hP_uniq P).symm, right_inv := fun v ↦ Subsingleton.elim v₀ v }
    have hiso : bellGraph (⊥ : SimpleGraph (Fin 1)) 1 ≃g T :=
      { toEquiv := eqv
        map_rel_iff' := fun {P Q} ↦ by rw [hP_uniq P, hP_uniq Q]; simp }
    exact ⟨1, ⊥, 1, ⟨hiso⟩⟩
  · obtain ⟨T_s, _, ⟨iso⟩⟩ := bellGraphSubdivideFinTree T hT h2
    exact ⟨2 * Fintype.card V - 1, T_sᶜ, Fintype.card V, ⟨iso⟩⟩

end Papers.arxiv_2512_10177
