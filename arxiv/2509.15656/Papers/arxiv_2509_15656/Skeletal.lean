module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.MunnSemilattice
public import Papers.arxiv_2509_15656.PrincipalIdealGraph
public import Papers.arxiv_2509_15656.SkeletalDefs
import Mathlib.Tactic.Abel

/-!
# Structural Theorems on Graph Skeletals and the Quotient $\mathbf{smPiG}_{\mathcal{L}}(S)$

Formalizes the structural results of Section 4 (`\label{sect:skeletal}`, lines 123–199) and
Subsection 4.1 (lines 222–230) of `main.tex` (C S Preenu, R S Indu,
and Sijo George, "On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656), using the definitions from `Papers.arxiv_2509_15656.SkeletalDefs`. Fiber
spectral results (Theorem 4.8 and its degree-eigenvalue discrepancy) are formalized in
`Papers.arxiv_2509_15656.SkeletalSpectrum`.

## Main declarations

- **Complete-graph example (`fig:example`)**: `Papers.arxiv_2509_15656.exampleSkeletalMap`,
  `Papers.arxiv_2509_15656.exampleSkeletalMap_isSkeletalMap`,
  `Papers.arxiv_2509_15656.exampleSkeletalMap_isProperSkeletalMap`,
  `Papers.arxiv_2509_15656.isProperSkeletal_top_fin_two_top_fin_four`.
- **Complete graphs, trees, cycles, and structural theorems**:
  `Papers.arxiv_2509_15656.isSkeletal_induce_singleton_top`,
  `Papers.arxiv_2509_15656.singleton_skeletals_top`,
  `Papers.arxiv_2509_15656.card_singleton_skeletals_top_fin`,
  `Papers.arxiv_2509_15656.isSkeletal_induce_pair_top`,
  `Papers.arxiv_2509_15656.exists_edge_skeletal_top`,
  `Papers.arxiv_2509_15656.complete_of_nontrivial_iff_isSkeletal_top_fin_two`,
  `Papers.arxiv_2509_15656.complete_of_two_lt_iff_isSkeletal_top_fin_two`,
  `Papers.arxiv_2509_15656.tree_isSkeleton_of_two_lt`,
  `Papers.arxiv_2509_15656.tree_isSkeleton_of_three_le`,
  `Papers.arxiv_2509_15656.cycleGraph_isSkeleton_of_three_lt`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.induce_fiber_eq_top`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.exists_induce_iso`,
  `Papers.arxiv_2509_15656.skeletalMap_fiber_complete_and_induce_iso_and_trans`.
- **Skeletal quotient of principal ideal graphs (Subsection 4.1)**:
  `Papers.arxiv_2509_15656.mPiGL_isSkeletalMap_smPiGL`,
  `Papers.arxiv_2509_15656.smPiGL_isSkeletal_mPiGL`,
  `Papers.arxiv_2509_15656.mPiGR_isSkeletalMap_smPiGR`,
  `Papers.arxiv_2509_15656.smPiGR_isSkeletal_mPiGR`,
  `Papers.arxiv_2509_15656.smPiGLInfSemigroupFinFourIsoTop`,
  `Papers.arxiv_2509_15656.not_isSkeleton_smPiGL_infSemigroup_fin_four`,
  `Papers.arxiv_2509_15656.exists_semigroup_not_isSkeleton_smPiGL`,
  `Papers.arxiv_2509_15656.exists_inverseSemigroup_not_isSkeleton_smPiGL`.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`):
  - Example 4.2 (`\label{fig:example}`, lines 123–154): `exampleSkeletalMap`,
    `exampleSkeletalMap_isSkeletalMap`, `exampleSkeletalMap_isProperSkeletalMap`,
    `isProperSkeletal_top_fin_two_top_fin_four`.
  - Remark on single-vertex and edge skeletals of $K_n$ (line 156):
    `isSkeletal_induce_singleton_top`, `singleton_skeletals_top`,
    `card_singleton_skeletals_top_fin`, `isSkeletal_induce_pair_top`, `exists_edge_skeletal_top`.
  - Proposition 4.3 (lines 157–162): `complete_of_nontrivial_iff_isSkeletal_top_fin_two`,
    `complete_of_two_lt_iff_isSkeletal_top_fin_two`.
  - Theorem 4.5 (lines 170–175): `tree_isSkeleton_of_two_lt`, `tree_isSkeleton_of_three_le`.
  - Proposition 4.6 (lines 178–180): `cycleGraph_isSkeleton_of_three_lt`.
  - Theorem 4.7(1)–(3) (`\label{one1,two2,three3}`, lines 183–199):
    `IsSkeletalMap.induce_fiber_eq_top`, `IsSkeletalMap.exists_induce_iso`,
    `skeletalMap_fiber_complete_and_induce_iso_and_trans`.
  - Proposition 4.9 (lines 224–229, repaired statement and counterexample to skeleton claim):
    `mPiGL_isSkeletalMap_smPiGL`, `smPiGL_isSkeletal_mPiGL`,
    `mPiGR_isSkeletalMap_smPiGR`, `smPiGR_isSkeletal_mPiGR`,
    `smPiGLInfSemigroupFinFourIsoTop`, `not_isSkeleton_smPiGL_infSemigroup_fin_four`,
    `exists_semigroup_not_isSkeleton_smPiGL`, `exists_inverseSemigroup_not_isSkeleton_smPiGL`.
-/

public section

namespace Papers.arxiv_2509_15656

open Function SimpleGraph Semigroup

/-! ### 1. Example of a Proper Skeletal ($K_4 \to K_2$) -/

section ExampleSkeletal

/-- Map from `Fin 4` to `Fin 2` collapsing `{0, 1, 2}` to `0` and sending `3` to `1`. -/
def exampleSkeletalMap : Fin 4 → Fin 2 := fun i ↦ if i.val < 3 then 0 else 1

/-- Definitional expansion of `exampleSkeletalMap`. -/
lemma exampleSkeletalMap_def :
    exampleSkeletalMap = fun i : Fin 4 ↦ if i.val < 3 then 0 else 1 := by rfl

@[simp, grind =]
theorem exampleSkeletalMap_apply (i : Fin 4) :
    exampleSkeletalMap i = if i.val < 3 then 0 else 1 := by rfl

/-- `exampleSkeletalMap` is a skeletal map from `K₄` to `K₂`. -/
theorem exampleSkeletalMap_isSkeletalMap :
    IsSkeletalMap (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 2)) exampleSkeletalMap := by
  decide

/-- `exampleSkeletalMap` is a proper skeletal map from `K₄` to `K₂`. -/
theorem exampleSkeletalMap_isProperSkeletalMap :
    IsProperSkeletalMap (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 2))
      exampleSkeletalMap := by
  decide

/-- `K₂` is a proper skeletal of `K₄` witnessed by `exampleSkeletalMap`. -/
theorem isProperSkeletal_top_fin_two_top_fin_four :
    IsProperSkeletal (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4)) :=
  (isProperSkeletal_iff _ _).mpr ⟨exampleSkeletalMap, exampleSkeletalMap_isProperSkeletalMap⟩

/-- `K₄` is not a skeleton. -/
theorem not_isSkeleton_top_fin_four : ¬ IsSkeleton (⊤ : SimpleGraph (Fin 4)) := fun h ↦
  (isSkeleton_iff _).mp h isProperSkeletal_top_fin_two_top_fin_four

end ExampleSkeletal

/-! ### 2. Complete Graphs, Trees, Cycles, and Structural Properties -/

section StructuralProperties

/-- Every single-vertex induced subgraph of a complete graph is a skeletal of that complete graph.
-/
theorem isSkeletal_induce_singleton_top {V : Type*} (v : V) :
    IsSkeletal ((⊤ : SimpleGraph V).induce ({v} : Set V)) (⊤ : SimpleGraph V) := by
  refine (isSkeletal_iff _ _).mpr ⟨fun _ ↦ ⟨v, Set.mem_singleton v⟩,
    (isSkeletalMap_iff _ _ _).mpr ⟨fun y ↦ ⟨v, ?_⟩, fun a b hab ↦ ?_⟩⟩
  · exact Subtype.ext (Set.mem_singleton_iff.mp y.2).symm
  · simp [hab]

/-- A complete graph admits a single-vertex skeletal at every vertex, and distinct vertices yield
distinct singleton vertex sets. -/
theorem singleton_skeletals_top {V : Type*} :
    (∀ v : V, IsSkeletal ((⊤ : SimpleGraph V).induce ({v} : Set V)) (⊤ : SimpleGraph V)) ∧
      ∀ ⦃u v : V⦄, u ≠ v → ({u} : Set V) ≠ {v} :=
  ⟨isSkeletal_induce_singleton_top, fun _ _ huv h ↦ huv (Set.singleton_eq_singleton_iff.mp h)⟩

/-- On `Fin n`, there are `n` distinct singleton subsets `{v}`, each inducing a single-vertex
skeletal of `⊤ : SimpleGraph (Fin n)`. -/
theorem card_singleton_skeletals_top_fin (n : ℕ) :
    (Finset.univ.image (fun v : Fin n ↦ ({v} : Set (Fin n)))).card = n ∧
      ∀ s ∈ Finset.univ.image (fun v : Fin n ↦ ({v} : Set (Fin n))),
        IsSkeletal ((⊤ : SimpleGraph (Fin n)).induce s) (⊤ : SimpleGraph (Fin n)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h),
      Finset.card_fin]
  · rintro s hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    exact isSkeletal_induce_singleton_top v

/-- Every edge `{u, v}` (`u ≠ v`) of a complete graph induces a skeletal of that complete graph. -/
theorem isSkeletal_induce_pair_top {V : Type*} {u v : V} (huv : u ≠ v) :
    IsSkeletal ((⊤ : SimpleGraph V).induce ({u, v} : Set V)) (⊤ : SimpleGraph V) := by
  classical
  let φ : V → ({u, v} : Set V) := fun x ↦
    if x = u then ⟨u, Set.mem_insert u {v}⟩ else ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v)⟩
  refine (isSkeletal_iff _ _).mpr ⟨φ, (isSkeletalMap_iff _ _ _).mpr ⟨fun y ↦ ?_, fun a b hab ↦ ?_⟩⟩
  · rcases y with ⟨y, hy⟩
    rcases Set.mem_insert_iff.mp hy with hxy | hy'
    · exact ⟨u, Subtype.ext (by simp [φ, hxy])⟩
    · exact ⟨v, Subtype.ext (by simp [φ, huv.symm, Set.mem_singleton_iff.mp hy'])⟩
  · simp only [top_adj, induce_adj, ne_eq, Subtype.ext_iff]
    exact ⟨fun _ ↦ eq_or_ne _ _, fun _ ↦ hab⟩

/-- Every complete graph on a nontrivial vertex type has an induced edge skeletal. -/
theorem exists_edge_skeletal_top {V : Type*} [Nontrivial V] :
    ∃ u v : V, u ≠ v ∧
      IsSkeletal ((⊤ : SimpleGraph V).induce ({u, v} : Set V)) (⊤ : SimpleGraph V) :=
  let ⟨u, v, huv⟩ := exists_pair_ne V
  ⟨u, v, huv, isSkeletal_induce_pair_top huv⟩

/-- On any nontrivial vertex type, `G = ⊤` if and only if `K₂` (`⊤ : SimpleGraph (Fin 2)`) is a
skeletal of `G`. -/
theorem complete_of_nontrivial_iff_isSkeletal_top_fin_two {V : Type*} [Nontrivial V]
    (G : SimpleGraph V) :
    G = ⊤ ↔ IsSkeletal (⊤ : SimpleGraph (Fin 2)) G := by
  classical
  constructor
  · rintro rfl
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
    let φ : V → Fin 2 := fun v ↦ if v = x₀ then 0 else 1
    refine (isSkeletal_iff _ _).mpr
      ⟨φ, (isSkeletalMap_iff _ _ _).mpr ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩⟩
    · fin_cases i
      · exact ⟨x₀, by simp [φ]⟩
      · exact ⟨x₁, by simp [φ, hne.symm]⟩
    · simp only [top_adj]
      exact ⟨fun _ ↦ eq_or_ne _ _, fun _ ↦ hab⟩
  · intro h
    obtain ⟨φ, hφ⟩ := (isSkeletal_iff _ _).mp h
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp only [top_adj]
      exact ⟨fun _ ↦ hab, fun _ ↦
        (hφ.adj_iff hab).mpr (by rw [top_adj]; exact eq_or_ne (φ a) (φ b))⟩

/-- A simple graph on a vertex type with `2 < ENat.card V` is complete if and only if `K₂` is a
skeletal of it. -/
theorem complete_of_two_lt_iff_isSkeletal_top_fin_two {V : Type*} (hV : 2 < ENat.card V)
    (G : SimpleGraph V) :
    G = ⊤ ↔ IsSkeletal (⊤ : SimpleGraph (Fin 2)) G := by
  have : Nontrivial V := (ENat.one_lt_card_iff_nontrivial V).mp (lt_trans (by decide) hV)
  exact complete_of_nontrivial_iff_isSkeletal_top_fin_two G

/-- Every tree on a vertex type satisfying `2 < ENat.card V` is a skeleton (true-twin-free). -/
theorem tree_isSkeleton_of_two_lt {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (hV : 2 < ENat.card V) : IsSkeleton G := by
  rw [isSkeleton_iff_forall_not_isTrueTwin]
  intro a b htw
  have h3 : 3 ≤ ENat.card V := Order.succ_le_of_lt hV
  obtain ⟨c, hca, hcb⟩ := ENat.exists_ne_ne_of_three_le h3 a b
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath a c
  have exists_common : ∃ z : V, z ≠ a ∧ z ≠ b ∧ G.Adj a z ∧ G.Adj b z := by
    cases p with
    | nil => exact absurd rfl hca.symm
    | @cons _ w _ hadj p' =>
      by_cases hwb : w = b
      · subst w
        cases p' with
        | nil => exact absurd rfl hcb.symm
        | @cons _ w' _ hadj' p'' =>
          have ha_not : a ∉ (Walk.cons hadj' p'').support := by
            have hnodup := hp.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1
          have hw'_mem : w' ∈ (Walk.cons hadj' p'').support := by simp
          have hw'a : w' ≠ a := fun h ↦ ha_not (h ▸ hw'_mem)
          have hw'b : w' ≠ b := hadj'.ne.symm
          exact ⟨w', hw'a, hw'b, (htw.adj_iff hw'a hw'b).mpr hadj', hadj'⟩
      · have hwa : w ≠ a := hadj.ne.symm
        exact ⟨w, hwa, hwb, hadj, (htw.adj_iff hwa hwb).mp hadj⟩
  obtain ⟨z, hza, hzb, haz, hbz⟩ := exists_common
  have hbr : G.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic htw.adj
  have hadj₁ : (G.deleteEdges {s(a, b)}).Adj a z := by
    refine deleteEdges_adj.mpr ⟨haz, fun he ↦ ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at he
    rcases he with ⟨_, hzb'⟩ | ⟨hab, _⟩
    · exact hzb hzb'
    · exact htw.ne hab
  have hadj₂ : (G.deleteEdges {s(a, b)}).Adj z b := by
    refine deleteEdges_adj.mpr ⟨hbz.symm, fun he ↦ ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at he
    rcases he with ⟨hza', _⟩ | ⟨hzb', _⟩
    · exact hza hza'
    · exact hzb hzb'
  exact isBridge_iff.mp hbr ⟨Walk.cons hadj₁ (Walk.cons hadj₂ .nil)⟩

/-- Finite corollary: every tree on at least `3` vertices is a skeleton. -/
theorem tree_isSkeleton_of_three_le {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (hV : 3 ≤ Fintype.card V) : IsSkeleton G :=
  tree_isSkeleton_of_two_lt hG
    (by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 2 < Fintype.card V))

/-- Every cycle graph `cycleGraph n` with `3 < n` is a skeleton. -/
theorem cycleGraph_isSkeleton_of_three_lt {n : ℕ} (hn : 3 < n) : IsSkeleton (cycleGraph n) := by
  rw [isSkeleton_iff_forall_not_isTrueTwin]
  intro a b htw
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
  have hfin_two_ne_zero : (2 : Fin (m + 4)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < m + 4)]
  have hfin_three_ne_zero : (3 : Fin (m + 4)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 3 < m + 4)]
  have hfin_one_ne_zero : (1 : Fin (m + 4)) ≠ 0 := by simp
  have hfin_two_ne_one : (2 : Fin (m + 4)) ≠ 1 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < m + 4),
      Nat.mod_eq_of_lt (by omega : 1 < m + 4)]
  have aux : ∀ x y : Fin (m + 4), (cycleGraph (m + 4)).IsTrueTwin x y → y - x = 1 → False := by
    intro x y hxy hyx
    have hy_eq : y = x + 1 := by rw [← hyx]; abel
    let z : Fin (m + 4) := x - 1
    have hzx : z ≠ x := by
      intro hz
      have h1 : (1 : Fin (m + 4)) = 0 := by
        calc (1 : Fin (m + 4)) = x - z := by dsimp [z]; abel
          _ = 0 := by rw [hz, sub_self]
      exact hfin_one_ne_zero h1
    have hzy : z ≠ y := by
      intro hz
      have h2 : (2 : Fin (m + 4)) = 0 := by
        calc (2 : Fin (m + 4)) = (x + 1) - (x - 1) := by abel
          _ = y - z := by rw [hy_eq]
          _ = 0 := by rw [hz, sub_self]
      exact hfin_two_ne_zero h2
    have hxz_adj : (cycleGraph (m + 4)).Adj x z := by
      rw [cycleGraph_adj]; left; simp [z]
    have hyz_adj : (cycleGraph (m + 4)).Adj y z := (hxy.adj_iff hzx hzy).mp hxz_adj
    rw [cycleGraph_adj, hy_eq] at hyz_adj
    rcases hyz_adj with h1 | h2
    · have h2eq1 : (2 : Fin (m + 4)) = 1 := by
        calc (2 : Fin (m + 4)) = (x + 1) - (x - 1) := by abel
          _ = 1 := h1
      exact hfin_two_ne_one h2eq1
    · have h3eq0 : (3 : Fin (m + 4)) = 0 := by
        calc (3 : Fin (m + 4)) = 1 - ((x - 1) - (x + 1)) := by abel
          _ = 1 - 1 := by rw [h2]
          _ = 0 := sub_self 1
      exact hfin_three_ne_zero h3eq0
  have hadj : (cycleGraph (m + 4)).Adj a b := htw.adj
  rw [cycleGraph_adj] at hadj
  rcases hadj with hab | hba
  · exact aux b a htw.symm hab
  · exact aux a b htw hba

/-- Concrete sharpness witnesses: `C₄` and `C₅` are skeletons, whereas `C₃` and `K₂` are not. -/
theorem cycleGraph_and_complete_skeleton_witnesses :
    IsSkeleton (cycleGraph 4) ∧ IsSkeleton (cycleGraph 5) ∧
      ¬ IsSkeleton (cycleGraph 3) ∧ ¬ IsSkeleton (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨cycleGraph_isSkeleton_of_three_lt (by omega),
    cycleGraph_isSkeleton_of_three_lt (by omega), ?_, ?_⟩
  · rw [isSkeleton_iff_forall_not_isTrueTwin]
    push Not
    exact ⟨0, 1, isTrueTwin_cycleGraph_three_zero_one⟩
  · rw [isSkeleton_iff_forall_not_isTrueTwin]
    push Not
    exact ⟨0, 1, isTrueTwin_top_iff.mpr (by decide)⟩

/-- Every fiber `φ ⁻¹' {w}` of a skeletal map `φ : V → W` induces a complete subgraph in `G`. -/
theorem IsSkeletalMap.induce_fiber_eq_top {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : V → W} (hφ : IsSkeletalMap G H φ) (w : W) :
    G.induce (φ ⁻¹' {w}) = ⊤ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (⟨a, ha⟩ : φ ⁻¹' {w}) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
    have hadj : G.Adj a b := hφ.adj_of_eq hab (ha.trans hb.symm)
    simp [top_adj, hne, hadj]

/-- Every skeletal map `G → H` exhibits `H` as isomorphic to an induced subgraph of `G` (by
choosing a section of `φ`). -/
theorem IsSkeletalMap.exists_induce_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : V → W} (hφ : IsSkeletalMap G H φ) :
    ∃ s : Set V, Nonempty ((G.induce s) ≃g H) := by
  let σ : W → V := surjInv hφ.surjective
  refine ⟨Set.range σ, ⟨{
    toFun := fun x ↦ φ x.1
    invFun := fun w ↦ ⟨σ w, ⟨w, rfl⟩⟩
    left_inv := fun ⟨x, w, hwx⟩ ↦ Subtype.ext (by
      have hφx : φ x = w := by rw [← hwx]; exact surjInv_eq hφ.surjective w
      dsimp only
      rw [hφx, hwx])
    right_inv := fun w ↦ surjInv_eq hφ.surjective w
    map_rel_iff' := fun {x y} ↦ by
      by_cases hxy : x = y
      · subst hxy; simp
      · have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        obtain ⟨wx, hwx⟩ := x.2
        obtain ⟨wy, hwy⟩ := y.2
        have hφ_ne : φ x.1 ≠ φ y.1 := fun heq ↦ hxy_val (by
          rw [← hwx, ← hwy, surjInv_eq hφ.surjective wx, surjInv_eq hφ.surjective wy] at heq
          rw [← hwx, ← hwy, heq])
        exact (hφ.adj_iff_of_ne hφ_ne).symm
  }⟩⟩

/-- Along any skeletal map `φ : V → W` from `G` to `H`:
1. every fiber `φ ⁻¹' {v}` induces a complete subgraph of `G`;
2. `H` is isomorphic to an induced subgraph `G.induce s`;
3. composing `φ` with any skeletal map `ψ : W → X` from `H` to `K` yields a skeletal map
   `ψ ∘ φ` from `G` to `K`. -/
theorem skeletalMap_fiber_complete_and_induce_iso_and_trans
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W} (hφ : IsSkeletalMap G H φ) :
    (∀ v : W, G.induce (φ ⁻¹' {v}) = ⊤) ∧
      (∃ s : Set V, Nonempty ((G.induce s) ≃g H)) ∧
        (∀ ⦃X : Type*⦄ ⦃K : SimpleGraph X⦄ (ψ : W → X),
          IsSkeletalMap H K ψ → IsSkeletalMap G K (ψ ∘ φ)) :=
  ⟨hφ.induce_fiber_eq_top, hφ.exists_induce_iso, fun _ _ _ hψ ↦ hψ.comp hφ⟩

end StructuralProperties

/-! ### 3. Skeletal Quotient of Principal Ideal Graphs (Subsection 4.1) -/

section PrincipalIdealQuotientSkeletal

/-- The canonical quotient projection `a ↦ L_a` is a skeletal map from
$\mathbf{mPiG}_{\mathcal{L}}(S)$ to $\mathbf{smPiG}_{\mathcal{L}}(S)$ for any semigroup `S`. -/
theorem mPiGL_isSkeletalMap_smPiGL (S : Type*) [Semigroup S] :
    IsSkeletalMap (mPiGL S) (smPiGL S) (Quotient.mk (greenLSetoidNonzero S)) := by
  refine (isSkeletalMap_iff _ _ _).mpr ⟨Quotient.mk_surjective, fun a b hab ↦ ?_⟩
  constructor
  · intro hadj
    by_cases hL : GreenL a.1 b.1
    · exact Or.inl (Quotient.sound (greenLSetoidNonzero_r.mpr hL))
    · exact Or.inr (smPiGL_adj_mk_iff.mpr ⟨hL, (mPiGL_adj.mp hadj).2⟩)
  · rintro (heq | hadj)
    · exact mPiGL_adj_of_greenL hab (greenLSetoidNonzero_r.mp (Quotient.exact heq))
    · exact mPiGL_adj.mpr ⟨hab, (smPiGL_adj_mk_iff.mp hadj).2⟩

/-- For any semigroup `S`, $\mathbf{smPiG}_{\mathcal{L}}(S)$ is a skeletal of
$\mathbf{mPiG}_{\mathcal{L}}(S)$. -/
theorem smPiGL_isSkeletal_mPiGL (S : Type*) [Semigroup S] :
    IsSkeletal (smPiGL S) (mPiGL S) :=
  (isSkeletal_iff _ _).mpr ⟨Quotient.mk (greenLSetoidNonzero S), mPiGL_isSkeletalMap_smPiGL S⟩

/-- The canonical quotient projection `a ↦ R_a` is a skeletal map from
$\mathbf{mPiG}_{\mathcal{R}}(S)$ to $\mathbf{smPiG}_{\mathcal{R}}(S)$ for any semigroup `S`. -/
theorem mPiGR_isSkeletalMap_smPiGR (S : Type*) [Semigroup S] :
    IsSkeletalMap (mPiGR S) (smPiGR S) (Quotient.mk (greenRSetoidNonzero S)) := by
  refine (isSkeletalMap_iff _ _ _).mpr ⟨Quotient.mk_surjective, fun a b hab ↦ ?_⟩
  constructor
  · intro hadj
    by_cases hR : GreenR a.1 b.1
    · exact Or.inl (Quotient.sound (greenRSetoidNonzero_r.mpr hR))
    · exact Or.inr (smPiGR_adj_mk_iff.mpr ⟨hR, (mPiGR_adj.mp hadj).2⟩)
  · rintro (heq | hadj)
    · exact mPiGR_adj_of_greenR hab (greenRSetoidNonzero_r.mp (Quotient.exact heq))
    · exact mPiGR_adj.mpr ⟨hab, (smPiGR_adj_mk_iff.mp hadj).2⟩

/-- For any semigroup `S`, $\mathbf{smPiG}_{\mathcal{R}}(S)$ is a skeletal of
$\mathbf{mPiG}_{\mathcal{R}}(S)$. -/
theorem smPiGR_isSkeletal_mPiGR (S : Type*) [Semigroup S] :
    IsSkeletal (smPiGR S) (mPiGR S) :=
  (isSkeletal_iff _ _).mpr ⟨Quotient.mk (greenRSetoidNonzero S), mPiGR_isSkeletalMap_smPiGR S⟩

end PrincipalIdealQuotientSkeletal

section CounterexampleNotSkeleton

open InverseSemigroup

private lemma isZeroElem_infSemigroup_fin_four_iff {x : InfSemigroup (Fin 4)} :
    IsZeroElem x ↔ x.toInf = 0 := by
  constructor
  · intro hx
    have h0 := congrArg InfSemigroup.toInf (hx (InfSemigroup.ofInf 0)).1
    rw [InfSemigroup.toInf_mul, InfSemigroup.toInf_ofInf] at h0
    have hle : x.toInf ≤ 0 := h0 ▸ inf_le_right
    exact le_antisymm hle (Fin.zero_le x.toInf)
  · intro hx y
    constructor <;> apply InfSemigroup.ext <;> rw [InfSemigroup.toInf_mul, hx]
    · exact inf_of_le_left (Fin.zero_le y.toInf)
    · exact inf_of_le_right (Fin.zero_le y.toInf)

/-- For every `i : Fin 3`, `InfSemigroup.ofInf i.succ` is a non-zero element of
`InverseSemigroup.InfSemigroup (Fin 4)`. -/
theorem not_isZeroElem_infSemigroup_ofInf_succ (i : Fin 3) :
    ¬ IsZeroElem (InfSemigroup.ofInf i.succ) := by
  rw [isZeroElem_infSemigroup_fin_four_iff, InfSemigroup.toInf_ofInf]
  exact Fin.succ_ne_zero i

/-- For any `a : Nonzero (InverseSemigroup.InfSemigroup (Fin 4))`, its underlying element in
`Fin 4` is non-zero. -/
theorem nonzero_infSemigroup_fin_four_toInf_ne_zero (a : Nonzero (InfSemigroup (Fin 4))) :
    a.1.toInf ≠ 0 := by
  intro h0
  exact a.2 (isZeroElem_infSemigroup_fin_four_iff.mpr h0)

private lemma greenL_infSemigroup_fin_four_iff {a b : InfSemigroup (Fin 4)} :
    GreenL a b ↔ a = b := by
  constructor
  · rintro ⟨hab, hba⟩
    have hle₁ : a.toInf ≤ b.toInf := by
      rcases greenLLE_iff_eq_or_exists_mul.mp hab with rfl | ⟨u, rfl⟩
      · exact le_rfl
      · rw [InfSemigroup.toInf_mul]
        exact inf_le_right
    have hle₂ : b.toInf ≤ a.toInf := by
      rcases greenLLE_iff_eq_or_exists_mul.mp hba with rfl | ⟨v, rfl⟩
      · exact le_rfl
      · rw [InfSemigroup.toInf_mul]
        exact inf_le_right
    exact InfSemigroup.ext (le_antisymm hle₁ hle₂)
  · rintro rfl
    exact GreenL.refl a

private lemma ofInf_one_mem_leftPrincipalIdeal_of_nonzero
    (a : Nonzero (InfSemigroup (Fin 4))) :
    InfSemigroup.ofInf (1 : Fin 4) ∈ leftPrincipalIdeal a.1 := by
  rw [mem_leftPrincipalIdeal_iff, greenLLE_iff_eq_or_exists_mul]
  refine Or.inr ⟨InfSemigroup.ofInf (1 : Fin 4), ?_⟩
  apply InfSemigroup.ext
  simp only [InfSemigroup.toInf_mul, InfSemigroup.toInf_ofInf]
  have hne : a.1.toInf ≠ 0 := nonzero_infSemigroup_fin_four_toInf_ne_zero a
  have h1 : (1 : Fin 4) ≤ a.1.toInf := by
    change 1 ≤ a.1.toInf.val
    have hpos : 0 < a.1.toInf.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    omega
  exact inf_of_le_left h1

/-- For the 4-element meet-semilattice semigroup `InverseSemigroup.InfSemigroup (Fin 4)`, the
skeletal quotient graph $\mathbf{smPiG}_{\mathcal{L}}(S)$ is isomorphic to `K₃`. -/
def smPiGLInfSemigroupFinFourIsoTop :
    smPiGL (InfSemigroup (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 3)) where
  toFun := Quotient.lift
    (fun a : Nonzero (InfSemigroup (Fin 4)) ↦
      a.1.toInf.pred (nonzero_infSemigroup_fin_four_toInf_ne_zero a))
    fun a b h ↦ by
      have heq : a = b :=
        Subtype.ext (greenL_infSemigroup_fin_four_iff.mp (greenLSetoidNonzero_r.mp h))
      subst heq
      rfl
  invFun i := Quotient.mk (greenLSetoidNonzero (InfSemigroup (Fin 4)))
    ⟨InfSemigroup.ofInf i.succ, not_isZeroElem_infSemigroup_ofInf_succ i⟩
  left_inv u := Quotient.inductionOn u fun a ↦ by
    apply Quotient.sound
    refine greenLSetoidNonzero_r.mpr ?_
    rw [Quotient.lift_mk, greenL_infSemigroup_fin_four_iff]
    apply InfSemigroup.ext
    rw [InfSemigroup.toInf_ofInf, Fin.succ_pred]
  right_inv i := by
    dsimp only
    simp only [Quotient.lift_mk, InfSemigroup.toInf_ofInf, Fin.pred_succ]
  map_rel_iff' {u v} := Quotient.inductionOn₂ u v fun a b ↦ by
    simp only [Equiv.coe_fn_mk, Quotient.lift_mk, top_adj, smPiGL_adj_mk_iff,
      greenL_infSemigroup_fin_four_iff]
    have hne : a.1.toInf.pred (nonzero_infSemigroup_fin_four_toInf_ne_zero a) ≠
        b.1.toInf.pred (nonzero_infSemigroup_fin_four_toInf_ne_zero b) ↔ a.1 ≠ b.1 := by
      constructor
      · intro hne heq
        apply hne
        congr 1
        exact congrArg InfSemigroup.toInf heq
      · intro hne hpred
        apply hne
        apply InfSemigroup.ext
        have hsp := congrArg Fin.succ hpred
        rwa [Fin.succ_pred, Fin.succ_pred] at hsp
    rw [hne]
    have h1_nz : ¬ IsZeroElem (InfSemigroup.ofInf (1 : Fin 4)) := by
      rw [isZeroElem_infSemigroup_fin_four_iff, InfSemigroup.toInf_ofInf]
      decide
    exact ⟨fun hn ↦ ⟨hn, InfSemigroup.ofInf 1, h1_nz,
        ofInf_one_mem_leftPrincipalIdeal_of_nonzero a,
        ofInf_one_mem_leftPrincipalIdeal_of_nonzero b⟩,
      fun ⟨hn, _⟩ ↦ hn⟩

@[simp]
theorem smPiGLInfSemigroupFinFourIsoTop_apply
    (a : Nonzero (InfSemigroup (Fin 4))) :
    smPiGLInfSemigroupFinFourIsoTop
        (Quotient.mk (greenLSetoidNonzero (InfSemigroup (Fin 4))) a) =
      a.1.toInf.pred (nonzero_infSemigroup_fin_four_toInf_ne_zero a) := by rfl

@[simp]
theorem smPiGLInfSemigroupFinFourIsoTop_symm_apply (i : Fin 3) :
    smPiGLInfSemigroupFinFourIsoTop.symm i =
      Quotient.mk (greenLSetoidNonzero (InfSemigroup (Fin 4)))
        ⟨InfSemigroup.ofInf i.succ, not_isZeroElem_infSemigroup_ofInf_succ i⟩ := by rfl

/-- The skeletal quotient graph $\mathbf{smPiG}_{\mathcal{L}}(S)$ of
`InverseSemigroup.InfSemigroup (Fin 4)` is not a skeleton (it is isomorphic to `K₃`, which
admits true twins). -/
theorem not_isSkeleton_smPiGL_infSemigroup_fin_four :
    ¬ IsSkeleton (smPiGL (InfSemigroup (Fin 4))) := by
  rw [isSkeleton_iff_of_iso smPiGLInfSemigroupFinFourIsoTop,
    isSkeleton_iff_forall_not_isTrueTwin]
  push Not
  exact ⟨0, 1, isTrueTwin_top_iff.mpr (by decide)⟩

/-- Counterexample showing that $\mathbf{smPiG}_{\mathcal{L}}(S)$ need not be a skeleton even for
nontrivial semigroups: `InverseSemigroup.InfSemigroup (Fin 4)` is nontrivial, yet
$\mathbf{smPiG}_{\mathcal{L}}(S)$ is not a skeleton. -/
theorem exists_semigroup_not_isSkeleton_smPiGL :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ ¬ IsSkeleton (smPiGL S) :=
  ⟨InfSemigroup (Fin 4), inferInstance, inferInstance,
    not_isSkeleton_smPiGL_infSemigroup_fin_four⟩

/-- Counterexample showing that $\mathbf{smPiG}_{\mathcal{L}}(S)$ need not be a skeleton even for
nontrivial inverse semigroups: `InverseSemigroup.InfSemigroup (Fin 4)` is a nontrivial
inverse semigroup whose skeletal quotient is not a skeleton. -/
theorem exists_inverseSemigroup_not_isSkeleton_smPiGL :
    ∃ (S : Type) (_ : InverseSemigroup S), Nontrivial S ∧ ¬ IsSkeleton (smPiGL S) :=
  ⟨InfSemigroup (Fin 4), inferInstance, inferInstance,
    not_isSkeleton_smPiGL_infSemigroup_fin_four⟩

end CounterexampleNotSkeleton

end Papers.arxiv_2509_15656
