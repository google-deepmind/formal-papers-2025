module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Nafar, Michael Römer, Lin Xie, "A
   Clustering-Based Variable Ordering Framework for Relaxed Decision Diagrams for Maximum
   Weighted Independent Set Problem", arXiv:2512.15198 (v1), https://arxiv.org/abs/2512.15198v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15198.MWISP
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Clustering-Based Variable Ordering Framework for Relaxed Decision Diagrams

Formalizes generic dynamic variable-ordering top-down compilation (`dynamicCompile`, Algorithm 2),
the unclustered baseline MIN compilation (`minBaselineCompile`, `minBaselineOrdering`,
`minBaselineCompileMDD`, `minBaselineCompileMDD_arcs_functional`, and
`cbcCompile_indiscrete_eq_minBaselineCompile`), the MIN heuristic and per-layer complexity bounds
(`minHeuristic_eval_count_le`, `cbc_pas_eval_count_le`), MWISP clustering features and KMeans
Voronoi / Lloyd clustering (`mwispFeaturePoint`, `mwispVoronoiFinpartition`,
`mwisp_lloydStep_wcss_le`), Cluster-by-Cluster (`CbC`, Algorithm 3), Pick-and-Sort (`PaS` and
`PaS-VO`, Algorithm 4), single-target trace-to-`MDD` relaxation soundness and arc uniqueness
(`*_arcs_functional`), layer-width trace bridges (`cbcCompileMDD_layerWidth_eq`,
`pasCompileMDD_layerWidth_eq`), dual bounds, and fixed/adaptive cluster-count policies and bounds
(`fixedClusterCount_lt_two_mul_clog`, `div_two_lt_two_mul_clog_of_lt_four_mul_clog`,
`adaptiveClusterCount`) from Sections 2, 2.2, 3.1–3.3, and 4 of Nafar, Römer, and Xie
(`arXiv:2512.15198v1`).
-/

public section

namespace Papers.arxiv_2512_15198

open Optimization Optimization.DecisionDiagram

private lemma perm_cons_erase {V : Type*} [DecidableEq V] {v : V} {C : Finset V} (hv : v ∈ C) :
    (v :: (C.erase v).toList).Perm C.toList := by
  have hp := Finset.toList_insert (Finset.notMem_erase v C)
  rw [Finset.insert_erase hv] at hp
  exact hp.symm

private lemma finpartition_parts_flatten_perm {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    (P.parts.toList.map Finset.toList).flatten.Perm (Finset.univ : Finset V).toList := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_flatten.mpr ⟨fun l hl ↦ by
    rcases List.mem_map.mp hl with ⟨C, _, rfl⟩; exact Finset.nodup_toList C,
    List.pairwise_map.mpr <| (Finset.nodup_toList P.parts).imp_of_mem
      fun {C₁ C₂} h₁ h₂ hne x hx₁ hx₂ ↦ Finset.disjoint_left.mp
        (P.disjoint (Finset.mem_toList.mp h₁) (Finset.mem_toList.mp h₂) hne)
        (Finset.mem_toList.mp hx₁) (Finset.mem_toList.mp hx₂)⟩)
    (Finset.nodup_toList _)).mpr fun v ↦ ?_
  simp only [List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ, iff_true]
  rcases Finset.mem_biUnion.mp (by rw [P.biUnion_parts]; exact Finset.mem_univ v) with ⟨C, hC, hvC⟩
  exact ⟨C.toList, ⟨C, hC, rfl⟩, Finset.mem_toList.mpr hvC⟩

/-! ### MIN Dynamic Variable Ordering Heuristic -/

/-- Definitional equality for `minHeuristicScore`. -/
lemma minHeuristicScore_def {V : Type*} [DecidableEq V] (L : Finset (Finset V)) (v : V) :
    minHeuristicScore L v = (L.filter (fun S ↦ v ∈ S)).card := rfl

/-- `minHeuristicScore L v` is at most the layer width `L.card`. -/
theorem minHeuristicScore_le_card {V : Type*} [DecidableEq V] (L : Finset (Finset V)) (v : V) :
    minHeuristicScore L v ≤ L.card :=
  Finset.card_filter_le _ _

/-- `minSelectVar L U hU` belongs to the nonempty candidate set `U`. -/
theorem minSelectVar_mem {V : Type*} [DecidableEq V] [LinearOrder V]
    (L : Finset (Finset V)) (U : Finset V) (hU : U.Nonempty) :
    minSelectVar L U hU ∈ U :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- Optimality of MIN variable selection: `minSelectVar L U hU` achieves the minimum
`minHeuristicScore L` among all candidates in `U`. -/
theorem minSelectVar_minimal {V : Type*} [DecidableEq V] [LinearOrder V]
    (L : Finset (Finset V)) (U : Finset V) (hU : U.Nonempty) {u : V} (hu : u ∈ U) :
    minHeuristicScore L (minSelectVar L U hU) ≤ minHeuristicScore L u := by
  let m := (U.image (minHeuristicScore L)).min' (hU.image _)
  let s := U.filter (fun v ↦ minHeuristicScore L v = m)
  have hs : s.Nonempty := by
    obtain ⟨w, hw, hmw⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (U.image (minHeuristicScore L)) (hU.image _))
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hmw⟩⟩
  change minHeuristicScore L (s.min' hs) ≤ minHeuristicScore L u
  rw [(Finset.mem_filter.mp (Finset.min'_mem s hs)).2]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)

/-- Per-layer MIN evaluation bound: when `L.card ≤ W` and `U ⊆ C`, evaluating
`minHeuristicScore L` across `U` takes at most `W * C.card` state-membership checks. -/
theorem minHeuristic_eval_count_le {V : Type*} {L : Finset (Finset V)} {W : ℕ}
    {U C : Finset V} (hL : L.card ≤ W) (hUC : U ⊆ C) :
    L.card * U.card ≤ W * C.card :=
  (Nat.mul_le_mul_right _ hL).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hUC))

/-- Per-layer cluster-restricted MIN evaluation bound: when `L.card ≤ W`, `U ⊆ C`, `0 < n_c`,
and `n_c * C.card ≤ Fintype.card V`, evaluating `minHeuristicScore L` across `U` takes at most
`W * (Fintype.card V / n_c)` state-membership checks. -/
theorem cbc_pas_eval_count_le {V : Type*} [Fintype V] {L : Finset (Finset V)} {W : ℕ}
    {U C : Finset V} {n_c : ℕ} (hL : L.card ≤ W) (hUC : U ⊆ C)
    (hnc : 0 < n_c) (hC : n_c * C.card ≤ Fintype.card V) :
    L.card * U.card ≤ W * (Fintype.card V / n_c) :=
  (minHeuristic_eval_count_le hL hUC).trans
    (Nat.mul_le_mul_left W ((Nat.le_div_iff_mul_le hnc).mpr (by rw [Nat.mul_comm]; exact hC)))

/-! ### Width-Bounded Single-Vertex Layer Advancement & Clustering Features -/

/-- MWISP vertex feature vector `(G.degree v, w v)` combining degree and weight. -/
@[expose] def mwispFeatureVector {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (v : V) : ℕ × ℕ := (G.degree v, w v)

/-- Definitional equality for `mwispFeatureVector`. -/
lemma mwispFeatureVector_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (v : V) : mwispFeatureVector G w v = (G.degree v, w v) := rfl

/-- Aggregate weight `∑ v ∈ C, w v` of a vertex cluster `C`. -/
@[expose] def clusterWeight {V : Type*} (w : V → ℕ) (C : Finset V) : ℕ := ∑ v ∈ C, w v

/-- Definitional equality for `clusterWeight`. -/
lemma clusterWeight_def {V : Type*} (w : V → ℕ) (C : Finset V) :
    clusterWeight w C = ∑ v ∈ C, w v := rfl

/-- Single-vertex top-down MWISP layer expansion with state deduplication and width-`W` relaxation
merge. -/
@[expose] def mwispStepLayer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (relax : Finset (Finset V) → Finset (Finset V))
    (L : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  let next := L.image (fun S ↦ S.erase v) ∪
    (L.filter (fun S ↦ v ∈ S)).image (fun S ↦ (S.erase v) \ G.neighborFinset v)
  if W < next.card then relax next else next

/-- Width bound for `mwispStepLayer`: if `relax` outputs at most `W` states, so does
`mwispStepLayer`. -/
theorem card_mwispStepLayer_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (relax : Finset (Finset V) → Finset (Finset V)) (hrelax : ∀ M, (relax M).card ≤ W)
    (L : Finset (Finset V)) (v : V) :
    (mwispStepLayer G W relax L v).card ≤ W := by
  unfold mwispStepLayer; dsimp only
  split_ifs with hlt
  · exact hrelax _
  · exact Nat.not_lt.mp hlt

/-! ### KMeans Voronoi / Lloyd Clustering Bridge -/

/-- MWISP vertex feature vector `(G.degree v, w v)` embedded in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def mwispFeaturePoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) (v : V) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(G.degree v : ℝ), (w v : ℝ)]

/-- Definitional equality for `mwispFeaturePoint`. -/
lemma mwispFeaturePoint_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (v : V) :
    mwispFeaturePoint G w v =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(G.degree v : ℝ), (w v : ℝ)] := rfl

/-- `Finpartition (Finset.univ : Finset V)` induced by nonempty Voronoi clusters of an assignment
`assign : V → α` taking values in `C`. -/
@[expose] def voronoiClusterFinpartition {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (C : Finset α) (assign : V → α) (hassign : ∀ v : V, assign v ∈ C) :
    Finpartition (Finset.univ : Finset V) where
  parts := (C.image (ProbabilityTheory.voronoiCluster Finset.univ assign)).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    have hcp := ProbabilityTheory.isClusterPartition_voronoiCluster
      (S := (Finset.univ : Finset V)) (fun v _ ↦ hassign v)
    intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hs₁) with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hs₂) with ⟨c₂, hc₂, rfl⟩
    exact hcp.disjoint hc₁ hc₂ (fun h ↦ hne (congrArg _ h))
  sup_parts := by
    have hcp := ProbabilityTheory.isClusterPartition_voronoiCluster
      (S := (Finset.univ : Finset V)) (fun v _ ↦ hassign v)
    rw [← Finset.bot_eq_empty, Finset.sup_erase_bot, Finset.sup_image, Function.id_comp,
      Finset.sup_eq_biUnion]
    exact hcp.biUnion_eq
  bot_notMem := Finset.notMem_erase _ _

@[simp] lemma voronoiClusterFinpartition_parts {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (C : Finset α) (assign : V → α) (hassign : ∀ v : V, assign v ∈ C) :
    (voronoiClusterFinpartition C assign hassign).parts =
      (C.image (ProbabilityTheory.voronoiCluster Finset.univ assign)).erase ∅ := rfl

/-- The number of nonempty Voronoi clusters in `voronoiClusterFinpartition` is at most `C.card`. -/
theorem voronoiClusterFinpartition_card_le {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (C : Finset α) (assign : V → α) (hassign : ∀ v : V, assign v ∈ C) :
    (voronoiClusterFinpartition C assign hassign).parts.card ≤ C.card :=
  Finset.card_erase_le.trans Finset.card_image_le

/-- Concrete Voronoi assignment sending each vertex `v` to a center `c : Fin (k + 1)` minimizing
the squared Euclidean distance `‖mwispFeaturePoint G w v - μ c‖ ^ 2`. -/
noncomputable def mwispVoronoiAssign {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) {k : ℕ} (μ : Fin (k + 1) → EuclideanSpace ℝ (Fin 2))
    (v : V) : Fin (k + 1) :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1)))
    (fun c ↦ ‖mwispFeaturePoint G w v - μ c‖ ^ 2) Finset.univ_nonempty).choose

/-- Minimality of `mwispVoronoiAssign`: the assigned center minimizes squared distance among all
centers `c : Fin (k + 1)`. -/
theorem mwispVoronoiAssign_minimal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℕ) {k : ℕ} (μ : Fin (k + 1) → EuclideanSpace ℝ (Fin 2))
    (v : V) (c : Fin (k + 1)) :
    ‖mwispFeaturePoint G w v - μ (mwispVoronoiAssign G w μ v)‖ ^ 2 ≤
      ‖mwispFeaturePoint G w v - μ c‖ ^ 2 :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1)))
    (fun c ↦ ‖mwispFeaturePoint G w v - μ c‖ ^ 2) Finset.univ_nonempty).choose_spec.2 c
    (Finset.mem_univ c)

/-- Voronoi partition of `Finset.univ : Finset V` induced by `mwispVoronoiAssign`. -/
@[expose] noncomputable def mwispVoronoiFinpartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) {k : ℕ}
    (μ : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) : Finpartition (Finset.univ : Finset V) :=
  voronoiClusterFinpartition Finset.univ (mwispVoronoiAssign G w μ) (fun _ ↦ Finset.mem_univ _)

lemma mwispVoronoiFinpartition_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) {k : ℕ}
    (μ : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    (mwispVoronoiFinpartition G w μ).parts =
      ((Finset.univ : Finset (Fin (k + 1))).image
        (ProbabilityTheory.voronoiCluster Finset.univ (mwispVoronoiAssign G w μ))).erase ∅ := rfl

/-- The Voronoi partition around `k + 1` centers has at most `k + 1` nonempty parts. -/
theorem mwispVoronoiFinpartition_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) {k : ℕ}
    (μ : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    (mwispVoronoiFinpartition G w μ).parts.card ≤ k + 1 :=
  (voronoiClusterFinpartition_card_le _ _ _).trans_eq (by simp)

/-- One Lloyd `k`-means step (Voronoi assignment around `μ` followed by empirical centroid updates)
on MWISP vertex feature points `mwispFeaturePoint G w` never increases `partitionWCSS`. -/
theorem mwisp_lloydStep_wcss_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) {k : ℕ}
    {K : Fin (k + 1) → Finset V}
    (hK : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset V)
      (Finset.univ : Finset (Fin (k + 1))) K)
    (μ : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.partitionWCSS (Finset.univ : Finset (Fin (k + 1)))
        (ProbabilityTheory.voronoiCluster Finset.univ (mwispVoronoiAssign G w μ))
        (mwispFeaturePoint G w)
        (fun c ↦ (ProbabilityTheory.voronoiCluster Finset.univ
          (mwispVoronoiAssign G w μ) c).centroid ℝ (mwispFeaturePoint G w)) ≤
      ProbabilityTheory.partitionWCSS (Finset.univ : Finset (Fin (k + 1))) K
        (mwispFeaturePoint G w) μ := by
  refine ProbabilityTheory.partitionWCSS_lloydStep_le hK (fun _ _ ↦ Finset.mem_univ _)
    (mwispFeaturePoint G w) μ fun v _ c _ ↦ ?_
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (mwispVoronoiAssign_minimal G w μ v c)

/-! ### Variable-Ordering Trace Equivalence and `MDD` Soundness Helpers -/

/-- Variable ordering `Fin (Fintype.card V) ≃ V` induced by a list permutation `l` of
`(Finset.univ : Finset V).toList`. -/
@[expose] def orderingOfPermList {V : Type*} [Fintype V] [DecidableEq V] (l : List V)
    (hp : l.Perm (Finset.univ : Finset V).toList) : Fin (Fintype.card V) ≃ V where
  toFun i := l[i.1]'(by rw [hp.length_eq, Finset.length_toList, Finset.card_univ]; exact i.isLt)
  invFun v := ⟨l.idxOf v, by
    have hlen : l.length = Fintype.card V := by
      rw [hp.length_eq, Finset.length_toList, Finset.card_univ]
    exact hlen ▸ List.idxOf_lt_length_of_mem
      (hp.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v)))⟩
  left_inv i := by
    ext
    have hnd : l.Nodup := hp.nodup_iff.mpr (Finset.nodup_toList _)
    simp [hnd.idxOf_getElem]
  right_inv v :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem
      (hp.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))))

/-- Pointwise evaluation of `orderingOfPermList`. -/
@[simp] lemma orderingOfPermList_apply {V : Type*} [Fintype V] [DecidableEq V] (l : List V)
    (hp : l.Perm (Finset.univ : Finset V).toList) (i : Fin (Fintype.card V)) :
    orderingOfPermList l hp i =
      l[i.1]'(by rw [hp.length_eq, Finset.length_toList, Finset.card_univ]; exact i.isLt) := rfl

/-- `mwispStepLayer` coincides with `(mwispDP G w σ).buildLayerStates` when `σ k = v`. -/
lemma mwispStepLayer_eq_buildLayerStates {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V)
    (W : ℕ) (relax : Finset (Finset V) → Finset (Finset V))
    (L : Finset (Finset V)) (k : Fin n) {v : V} (hk : σ k = v) :
    mwispStepLayer G W relax L v = (mwispDP G w σ).buildLayerStates W relax k L := by
  subst hk
  have hraw : L.image (fun S ↦ S.erase (σ k)) ∪
      (L.filter (fun S ↦ σ k ∈ S)).image (fun S ↦ (S.erase (σ k)) \ G.neighborFinset (σ k)) =
      (mwispDP G w σ).rawNextStates k L := by
    ext S'
    rw [Optimization.RecursiveFormulation.mem_rawNextStates_iff]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      mwispDP_feasibleActions, mwispDP_transition]
    constructor
    · rintro (⟨S, hS, rfl⟩ | ⟨S, ⟨hS, hvS⟩, rfl⟩)
      · exact ⟨S, hS, false, by split_ifs <;> simp, rfl⟩
      · exact ⟨S, hS, true, by simp [hvS], rfl⟩
    · rintro ⟨S, hS, d, hd, rfl⟩
      cases d
      · exact Or.inl ⟨S, hS, rfl⟩
      · simp only [↓reduceIte] at hd ⊢
        split_ifs at hd with hvS
        · exact Or.inr ⟨S, ⟨hS, hvS⟩, rfl⟩
        · simp at hd
  change (if W < _ then relax _ else _) = if W < _ then relax _ else _
  rw [hraw]

private lemma foldl_take_mwispStepLayer_eq_compileTopDownStates {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (W : ℕ)
    (relax : Finset (Finset V) → Finset (Finset V)) (l : List V)
    (hp : l.Perm (Finset.univ : Finset V).toList) (m : ℕ) (hm : m ≤ Fintype.card V) :
    (l.take m).foldl (mwispStepLayer G W relax) {Finset.univ} =
      (mwispDP G w (orderingOfPermList l hp)).compileTopDownStates W relax m hm := by
  induction m with
  | zero => simp [DPFormulation.compileTopDownStates_zero, mwispDP_initState]
  | succ m ih =>
      have hlen : m < l.length := by
        rw [hp.length_eq, Finset.length_toList, Finset.card_univ]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hm), DPFormulation.compileTopDownStates_succ]
      exact mwispStepLayer_eq_buildLayerStates G w _ W relax _ ⟨m, hm⟩ rfl

private lemma foldl_mwispStepLayer_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (relax : Finset (Finset V) → Finset (Finset V)) (hcard : ∀ M, (relax M).card ≤ W)
    (vs : List V) (L : Finset (Finset V)) (hL : L.card ≤ W) :
    (vs.foldl (mwispStepLayer G W relax) L).card ≤ W := by
  induction vs generalizing L with
  | nil => exact hL
  | cons v vs ih =>
      exact ih _ (card_mwispStepLayer_le G W relax hcard L v)

/-- Subset-dominance validity for `mwispDP` when `relax` covers every state `S ∈ M` by a superset
`S' ∈ relax M`. -/
lemma mwisp_stepDominatesAt_of_subset_relax {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (W : ℕ)
    (relax : Finset (Finset V) → Finset (Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S')
    (k : Fin n) (L : Finset (Finset V)) (S : Finset V) (hS : S ∈ L) :
    ∃ S' ∈ (if W < L.card then relax L else L),
      (mwispDP G w σ).StepDominatesAt (k.1 + 1) S S' := by
  split_ifs with hgt
  · obtain ⟨S', hS', hSS'⟩ := hsub L S hS
    exact ⟨S', hS', mwispDP_stepDominatesAt_of_subset G w σ (k.1 + 1) hSS'⟩
  · exact ⟨S, hS, DPFormulation.StepDominatesAt.refl _ _ _⟩

private lemma ofCompileTopDown_mwisp_layerWidth_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin (Fintype.card V) ≃ V)
    (W : ℕ) (relax : Finset (Finset V) → Finset (Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') (m : ℕ) (hm : m < Fintype.card V) :
    ((ValidRelaxedLayers.ofCompileTopDown (mwispDP G w σ) W relax
      (mwisp_stepDominatesAt_of_subset_relax G w σ W relax hsub) ∅).toSingleTargetMDD).layerWidth
        ⟨m, Nat.lt_succ_of_lt hm⟩ =
      ((mwispDP G w σ).compileTopDownStates W relax m (Nat.le_of_lt hm)).card := by
  rw [ValidRelaxedLayers.toSingleTargetMDD_layerWidth_eq]
  exact congrArg Finset.card (dite_eq_left hm)

/-! ### Algorithm 2 Dynamic Compilation and Baseline MIN Ordering -/

section DynamicCompilation

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
  (relax : Finset (Finset V) → Finset (Finset V))

/-- Top-down dynamic variable-ordering compilation loop (Algorithm 2) starting from layer `L` and
unfixed variable set `U`, selecting the next variable via `nextVar` and advancing the layer via
`mwispStepLayer`. -/
def dynamicCompile
    (nextVar : Finset (Finset V) → (U : Finset V) → U.Nonempty → V)
    (hmem : ∀ L U hU, nextVar L U hU ∈ U)
    (L : Finset (Finset V)) (U : Finset V) : List V × Finset (Finset V) :=
  if hU : U.Nonempty then
    let v := nextVar L U hU
    let res := dynamicCompile nextVar hmem (mwispStepLayer G W relax L v) (U.erase v)
    (v :: res.1, res.2)
  else
    ([], L)
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (hmem L U hU)

variable (nextVar : Finset (Finset V) → (U : Finset V) → U.Nonempty → V)
  (hmem : ∀ L U hU, nextVar L U hU ∈ U)

/-- Unfolding equation for `dynamicCompile` when the unfixed set `U` is nonempty. -/
lemma dynamicCompile_of_nonempty {L : Finset (Finset V)} {U : Finset V} (hU : U.Nonempty) :
    dynamicCompile G W relax nextVar hmem L U =
      let v := nextVar L U hU
      let res := dynamicCompile G W relax nextVar hmem (mwispStepLayer G W relax L v)
        (U.erase v)
      (v :: res.1, res.2) := by
  rw [dynamicCompile]; exact dite_eq_left hU

/-- Base equation for `dynamicCompile` when the unfixed set is empty. -/
@[simp] lemma dynamicCompile_empty (L : Finset (Finset V)) :
    dynamicCompile G W relax nextVar hmem L ∅ = ([], L) := by
  rw [dynamicCompile]; exact dite_eq_right Finset.not_nonempty_empty

/-- Permutation completeness of `dynamicCompile`: `(dynamicCompile G W relax nextVar hmem L U).1`
visits every vertex of `U` exactly once. -/
theorem dynamicCompile_perm (L : Finset (Finset V)) (U : Finset V) :
    (dynamicCompile G W relax nextVar hmem L U).1.Perm U.toList := by
  induction hn : U.card generalizing L U with
  | zero => rcases Finset.card_eq_zero.mp hn with rfl; simp
  | succ k ih =>
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      rw [dynamicCompile_of_nonempty G W relax nextVar hmem hne]
      have hv := hmem L U hne
      exact ((ih _ _ (by rw [Finset.card_erase_of_mem hv, hn, Nat.add_sub_cancel])).cons _).trans
        (perm_cons_erase hv)

/-- Duplicate-freeness of the variable list produced by `dynamicCompile`. -/
theorem dynamicCompile_nodup (L : Finset (Finset V)) (U : Finset V) :
    (dynamicCompile G W relax nextVar hmem L U).1.Nodup :=
  (dynamicCompile_perm G W relax nextVar hmem L U).nodup_iff.mpr (Finset.nodup_toList _)

/-- Length of the variable list produced by `dynamicCompile` equals `U.card`. -/
theorem dynamicCompile_length (L : Finset (Finset V)) (U : Finset V) :
    (dynamicCompile G W relax nextVar hmem L U).1.length = U.card := by
  rw [(dynamicCompile_perm G W relax nextVar hmem L U).length_eq, Finset.length_toList]

/-- Final layer width bound for `dynamicCompile`. -/
theorem dynamicCompile_final_card_le (hrelax : ∀ M, (relax M).card ≤ W)
    {L : Finset (Finset V)} (hL : L.card ≤ W) (U : Finset V) :
    (dynamicCompile G W relax nextVar hmem L U).2.card ≤ W := by
  induction hn : U.card generalizing L U with
  | zero => rcases Finset.card_eq_zero.mp hn with rfl; simpa using hL
  | succ k ih =>
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      rw [dynamicCompile_of_nonempty G W relax nextVar hmem hne]
      exact ih (card_mwispStepLayer_le G W relax hrelax L _) _
        (by rw [Finset.card_erase_of_mem (hmem L U hne), hn, Nat.add_sub_cancel])

/-- Variable ordering `Fin (Fintype.card V) ≃ V` induced by `dynamicCompile` starting from
`{Finset.univ}` and `Finset.univ`. -/
def dynamicCompileOrdering : Fin (Fintype.card V) ≃ V :=
  orderingOfPermList (dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).1
    (dynamicCompile_perm G W relax nextVar hmem {Finset.univ} Finset.univ)

/-- Definitional equality for `dynamicCompileOrdering`. -/
lemma dynamicCompileOrdering_def :
    dynamicCompileOrdering G W relax nextVar hmem =
      orderingOfPermList (dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).1
        (dynamicCompile_perm G W relax nextVar hmem {Finset.univ} Finset.univ) := by rfl

private lemma dynamicCompile_snd_eq_foldl (L : Finset (Finset V)) (U : Finset V) :
    (dynamicCompile G W relax nextVar hmem L U).2 =
      (dynamicCompile G W relax nextVar hmem L U).1.foldl (mwispStepLayer G W relax) L := by
  induction hn : U.card generalizing L U with
  | zero => rcases Finset.card_eq_zero.mp hn with rfl; simp
  | succ k ih =>
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      rw [dynamicCompile_of_nonempty G W relax nextVar hmem hne]
      dsimp only; rw [List.foldl_cons]
      exact ih _ _ (by rw [Finset.card_erase_of_mem (hmem L U hne), hn, Nat.add_sub_cancel])

/-- Every prefix trace layer of `dynamicCompile` equals `mwispDP.compileTopDownStates` along
`dynamicCompileOrdering`. -/
theorem dynamicCompile_layers_eq_compileTopDownStates (w : V → ℕ)
    (m : ℕ) (hm : m ≤ Fintype.card V) :
    ((dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).1.take m).foldl
        (mwispStepLayer G W relax) {Finset.univ} =
      (mwispDP G w (dynamicCompileOrdering G W relax nextVar hmem)).compileTopDownStates
        W relax m hm :=
  foldl_take_mwispStepLayer_eq_compileTopDownStates G w W relax
    (dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).1
    (dynamicCompile_perm G W relax nextVar hmem {Finset.univ} Finset.univ) m hm

/-- The final layer `(dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).2` equals
`mwispDP.compileTopDownStates` at depth `Fintype.card V`. -/
theorem dynamicCompile_snd_eq_compileTopDownStates (w : V → ℕ) :
    (dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).2 =
      (mwispDP G w (dynamicCompileOrdering G W relax nextVar hmem)).compileTopDownStates
        W relax (Fintype.card V) le_rfl := by
  have hfold := dynamicCompile_snd_eq_foldl G W relax nextVar hmem {Finset.univ} Finset.univ
  have hlen :
      (dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).1.length =
        Fintype.card V := by
    rw [dynamicCompile_length, Finset.card_univ]
  have htake :
      (dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).1.take (Fintype.card V) =
        (dynamicCompile G W relax nextVar hmem {Finset.univ} Finset.univ).1 :=
    List.take_of_length_le hlen.le
  rw [hfold, ← htake]
  exact dynamicCompile_layers_eq_compileTopDownStates G W relax nextVar hmem w (Fintype.card V)
    le_rfl

end DynamicCompilation

section MinBaseline

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (W : ℕ)
  (relax : Finset (Finset V) → Finset (Finset V))

/-- Baseline unclustered top-down compilation using the MIN dynamic variable ordering heuristic
(Algorithm 2 with `NextVariable = minSelectVar`). -/
def minBaselineCompile : List V × Finset (Finset V) :=
  dynamicCompile G W relax minSelectVar minSelectVar_mem {Finset.univ} Finset.univ

/-- Definitional equality for `minBaselineCompile`. -/
lemma minBaselineCompile_def :
    minBaselineCompile G W relax =
      dynamicCompile G W relax minSelectVar minSelectVar_mem {Finset.univ} Finset.univ := by rfl

/-- Permutation completeness of `minBaselineCompile`: every vertex of `V` is visited once. -/
theorem minBaselineCompile_perm :
    (minBaselineCompile G W relax).1.Perm (Finset.univ : Finset V).toList :=
  dynamicCompile_perm G W relax minSelectVar minSelectVar_mem {Finset.univ} Finset.univ

/-- Duplicate-freeness of the `minBaselineCompile` variable ordering. -/
theorem minBaselineCompile_nodup : (minBaselineCompile G W relax).1.Nodup :=
  dynamicCompile_nodup G W relax minSelectVar minSelectVar_mem {Finset.univ} Finset.univ

/-- Length of the `minBaselineCompile` variable ordering equals `Fintype.card V`. -/
theorem minBaselineCompile_length : (minBaselineCompile G W relax).1.length = Fintype.card V := by
  rw [minBaselineCompile_def, dynamicCompile_length, Finset.card_univ]

/-- Final layer width bound for `minBaselineCompile`. -/
theorem minBaselineCompile_final_card_le (hW : 1 ≤ W) (hrelax : ∀ M, (relax M).card ≤ W) :
    (minBaselineCompile G W relax).2.card ≤ W :=
  dynamicCompile_final_card_le G W relax minSelectVar minSelectVar_mem hrelax (by simpa using hW)
    Finset.univ

/-- Variable ordering `Fin (Fintype.card V) ≃ V` produced by `minBaselineCompile`. -/
def minBaselineOrdering : Fin (Fintype.card V) ≃ V :=
  dynamicCompileOrdering G W relax minSelectVar minSelectVar_mem

/-- Definitional equality for `minBaselineOrdering`. -/
lemma minBaselineOrdering_def :
    minBaselineOrdering G W relax =
      dynamicCompileOrdering G W relax minSelectVar minSelectVar_mem := by rfl

/-- Every prefix trace layer of `minBaselineCompile` equals `mwispDP.compileTopDownStates` along
`minBaselineOrdering`. -/
theorem minBaselineCompile_layers_eq_compileTopDownStates (m : ℕ) (hm : m ≤ Fintype.card V) :
    ((minBaselineCompile G W relax).1.take m).foldl (mwispStepLayer G W relax) {Finset.univ} =
      (mwispDP G w (minBaselineOrdering G W relax)).compileTopDownStates W relax m hm :=
  dynamicCompile_layers_eq_compileTopDownStates G W relax minSelectVar minSelectVar_mem w m hm

/-- The final layer `(minBaselineCompile G W relax).2` equals `mwispDP.compileTopDownStates` at
depth `Fintype.card V`. -/
theorem minBaselineCompile_snd_eq_compileTopDownStates :
    (minBaselineCompile G W relax).2 =
      (mwispDP G w (minBaselineOrdering G W relax)).compileTopDownStates
        W relax (Fintype.card V) le_rfl :=
  dynamicCompile_snd_eq_compileTopDownStates G W relax minSelectVar minSelectVar_mem w

/-- Single-target relaxed `MDD` corresponding to `minBaselineCompile`, built from `mwispDP`
along `minBaselineOrdering`. -/
@[expose] noncomputable def minBaselineCompileMDD
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    MDD (Fintype.card V) Bool ℕᵒᵈ :=
  (ValidRelaxedLayers.ofCompileTopDown (mwispDP G w (minBaselineOrdering G W relax)) W relax
    (mwisp_stepDominatesAt_of_subset_relax G w _ W relax hsub) ∅).toSingleTargetMDD

/-- `minBaselineCompileMDD` is a valid relaxed MDD for MWISP under `minBaselineOrdering`. -/
theorem minBaselineCompileMDD_isRelaxed
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (minBaselineCompileMDD G w W relax hsub).IsRelaxed
      (mwispFeasibleSet G (minBaselineOrdering G W relax))
      (OrderDual.toDual ∘ mwispObjectiveFn w (minBaselineOrdering G W relax)) := by
  rw [← mwispDP_feasibleSet_eq G w _, ← mwispDP_objectiveFn_eq G w _]
  exact ValidRelaxedLayers.ofCompileTopDown_toSingleTargetMDD_isRelaxed _ _ _ _ ∅

/-- Width bound for `minBaselineCompileMDD` when `1 ≤ W` and `relax` caps layer size at
`W`. -/
theorem minBaselineCompileMDD_width_le (hW : 1 ≤ W) (hcard : ∀ M, (relax M).card ≤ W)
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (minBaselineCompileMDD G w W relax hsub).width ≤ W :=
  ValidRelaxedLayers.ofCompileTopDown_toSingleTargetMDD_width_le _ _ _ _ ∅ hW hcard

/-- Dual upper bound on `G.maxIndepSetWeight w` from `minBaselineCompileMDD`. -/
theorem minBaselineCompileMDD_dual_bound
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (minBaselineCompileMDD G w W relax hsub).shortestValue ≤
      ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) :=
  (isRelaxed_dual_bound (minBaselineCompileMDD_isRelaxed G w W relax hsub)).2.1.trans_eq
    (mwisp_probOptVal_eq_toDual_maxIndepSetWeight G w _)

/-- Layer width of `minBaselineCompileMDD` at depth `m < Fintype.card V` equals the cardinality
of the `m`-step `minBaselineCompile` prefix trace layer. -/
theorem minBaselineCompileMDD_layerWidth_eq
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S')
    (m : ℕ) (hm : m < Fintype.card V) :
    (minBaselineCompileMDD G w W relax hsub).layerWidth ⟨m, Nat.lt_succ_of_lt hm⟩ =
      (((minBaselineCompile G W relax).1.take m).foldl
        (mwispStepLayer G W relax) {Finset.univ}).card := by
  rw [minBaselineCompileMDD, ofCompileTopDown_mwisp_layerWidth_eq G w _ W relax hsub m hm,
    ← minBaselineCompile_layers_eq_compileTopDownStates G w W relax m (Nat.le_of_lt hm)]

/-- Single-target arc uniqueness for `minBaselineCompileMDD`: each `(node, decision)` pair has
at most one outgoing arc. -/
theorem minBaselineCompileMDD_arcs_functional
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') (k : Fin (Fintype.card V))
    {a₁ a₂ : MDArc Bool ℕᵒᵈ} (h₁ : a₁ ∈ (minBaselineCompileMDD G w W relax hsub).arcs k)
    (h₂ : a₂ ∈ (minBaselineCompileMDD G w W relax hsub).arcs k)
    (hsrc : a₁.src = a₂.src) (hlab : a₁.label = a₂.label) : a₁ = a₂ :=
  ValidRelaxedLayers.toSingleTargetMDD_arcs_functional _ k h₁ h₂ hsrc hlab

end MinBaseline

/-! ### Strategy 1: Cluster-by-Cluster (CbC) (Algorithm 3) -/

section ClusterByCluster

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Clusters of `P` sorted in non-decreasing order of `clusterWeight w`. -/
noncomputable def sortedClusters (w : V → ℕ)
    (P : Finpartition (Finset.univ : Finset V)) : List (Finset V) :=
  P.parts.toList.mergeSort (fun C₁ C₂ ↦ decide (clusterWeight w C₁ ≤ clusterWeight w C₂))

/-- `sortedClusters w P` is a permutation of `P.parts.toList`. -/
theorem sortedClusters_perm (w : V → ℕ) (P : Finpartition (Finset.univ : Finset V)) :
    (sortedClusters w P).Perm P.parts.toList :=
  List.mergeSort_perm _ _

/-- `sortedClusters w P` is sorted in non-decreasing order of `clusterWeight w`. -/
theorem sortedClusters_pairwise (w : V → ℕ) (P : Finpartition (Finset.univ : Finset V)) :
    (sortedClusters w P).Pairwise (fun C₁ C₂ ↦ clusterWeight w C₁ ≤ clusterWeight w C₂) :=
  List.pairwise_mergeSort' (r := fun C₁ C₂ ↦ clusterWeight w C₁ ≤ clusterWeight w C₂) P.parts.toList

section CbCCompile

variable [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (W : ℕ)
  (relax : Finset (Finset V) → Finset (Finset V))

/-- Exhausts cluster `C` sequentially via `minSelectVar`, returning `(ordering, finalLayer)`. -/
def cbcExhaustCluster (L : Finset (Finset V)) (C : Finset V) : List V × Finset (Finset V) :=
  if hC : C.Nonempty then
    let v := minSelectVar L C hC
    let res := cbcExhaustCluster (mwispStepLayer G W relax L v) (C.erase v)
    (v :: res.1, res.2)
  else
    ([], L)
termination_by C.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (minSelectVar_mem L C hC)

/-- The variables produced by `cbcExhaustCluster` on `C` form a permutation of `C.toList`. -/
theorem cbcExhaustCluster_perm (L : Finset (Finset V)) (C : Finset V) :
    (cbcExhaustCluster G W relax L C).1.Perm C.toList := by
  induction hn : C.card generalizing L C with
  | zero => rcases Finset.card_eq_zero.mp hn with rfl; simp [cbcExhaustCluster]
  | succ k ih =>
      have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      conv_lhs => rw [cbcExhaustCluster]; simp only [hne, ↓reduceDIte]
      have hv := minSelectVar_mem L C hne
      exact ((ih _ _ (by rw [Finset.card_erase_of_mem hv, hn, Nat.add_sub_cancel])).cons _).trans
        (perm_cons_erase hv)

/-- `cbcExhaustCluster` preserves the layer width bound `≤ W`. -/
theorem cbcExhaustCluster_card_le (hrelax : ∀ M, (relax M).card ≤ W)
    {L : Finset (Finset V)} (hL : L.card ≤ W) (C : Finset V) :
    (cbcExhaustCluster G W relax L C).2.card ≤ W := by
  induction hn : C.card generalizing L C with
  | zero => rcases Finset.card_eq_zero.mp hn with rfl; simpa [cbcExhaustCluster] using hL
  | succ k ih =>
      have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      conv_lhs => rw [cbcExhaustCluster]; simp only [hne, ↓reduceDIte]
      exact ih (card_mwispStepLayer_le G W relax hrelax L _) _
        (by rw [Finset.card_erase_of_mem (minSelectVar_mem L C hne), hn, Nat.add_sub_cancel])

private def cbcStep (acc : List V × Finset (Finset V)) (C : Finset V) :
    List V × Finset (Finset V) :=
  let r := cbcExhaustCluster G W relax acc.2 C; (acc.1 ++ r.1, r.2)

/-- Full Cluster-by-Cluster (`CbC`) top-down compilation (Algorithm 3). -/
noncomputable def cbcCompile (P : Finpartition (Finset.univ : Finset V)) :
    List V × Finset (Finset V) :=
  (sortedClusters w P).foldl (cbcStep G W relax) ([], {Finset.univ})

private lemma foldl_cbcStep_fst_eq (cs : List (Finset V)) (acc : List V × Finset (Finset V)) :
    (cs.foldl (cbcStep G W relax) acc).1 =
      acc.1 ++ (cs.foldl (cbcStep G W relax) ([], acc.2)).1 := by
  induction cs generalizing acc with
  | nil => simp
  | cons C cs ih =>
      simp only [List.foldl_cons, cbcStep, List.nil_append]
      rw [ih, ih (acc := ((cbcExhaustCluster G W relax acc.2 C).1, _)), List.append_assoc]

private lemma foldl_cbcStep_perm (cs : List (Finset V)) (acc : List V × Finset (Finset V)) :
    (cs.foldl (cbcStep G W relax) acc).1.Perm (acc.1 ++ (cs.map Finset.toList).flatten) := by
  induction cs generalizing acc with
  | nil => simp
  | cons C cs ih =>
      simp only [List.foldl_cons, cbcStep, List.map_cons, List.flatten_cons]
      refine (ih _).trans ?_; rw [← List.append_assoc]
      exact (cbcExhaustCluster_perm G W relax acc.2 C).append_left _ |>.append_right _

/-- Permutation completeness of `CbC`: `(cbcCompile G w W relax P).1` visits every vertex of `V`
exactly once. -/
theorem cbcCompile_perm (P : Finpartition (Finset.univ : Finset V)) :
    (cbcCompile G w W relax P).1.Perm (Finset.univ : Finset V).toList := by
  have h := foldl_cbcStep_perm G W relax (sortedClusters w P) ([], {Finset.univ})
  simp only [List.nil_append] at h
  exact h.trans ((((sortedClusters_perm w P).map Finset.toList).flatten).trans
    (finpartition_parts_flatten_perm P))

/-- Duplicate-freeness of the `CbC` variable ordering. -/
theorem cbcCompile_nodup (P : Finpartition (Finset.univ : Finset V)) :
    (cbcCompile G w W relax P).1.Nodup :=
  (cbcCompile_perm G w W relax P).nodup_iff.mpr (Finset.nodup_toList _)

/-- Length of the `CbC` variable ordering equals `Fintype.card V`. -/
theorem cbcCompile_length (P : Finpartition (Finset.univ : Finset V)) :
    (cbcCompile G w W relax P).1.length = Fintype.card V := by
  rw [(cbcCompile_perm G w W relax P).length_eq, Finset.length_toList, Finset.card_univ]

/-- Final layer width bound for `CbC` compilation. -/
theorem cbcCompile_final_card_le (hW : 1 ≤ W) (hrelax : ∀ M, (relax M).card ≤ W)
    (P : Finpartition (Finset.univ : Finset V)) :
    (cbcCompile G w W relax P).2.card ≤ W := by
  have hstep : ∀ (cs : List (Finset V)) (acc : List V × Finset (Finset V)),
      acc.2.card ≤ W → (cs.foldl (cbcStep G W relax) acc).2.card ≤ W := by
    intro cs; induction cs with
    | nil => exact fun _ h ↦ h
    | cons C cs ih =>
        exact fun acc h ↦
          ih _ (by simpa [List.foldl_cons,
            cbcStep] using cbcExhaustCluster_card_le G W relax hrelax h C)
  exact hstep _ _ (by simpa using hW)

private lemma foldl_cbcStep_idxOf_lt (cs : List (Finset V)) (hdisj : cs.Pairwise Disjoint)
    {C₁ C₂ : Finset V} (hC₂ : C₂ ∈ cs) (hord : cs.idxOf C₁ < cs.idxOf C₂)
    {u v : V} (hu : u ∈ C₁) (hv : v ∈ C₂) (L : Finset (Finset V)) :
    (cs.foldl (cbcStep G W relax) ([], L)).1.idxOf u <
      (cs.foldl (cbcStep G W relax) ([], L)).1.idxOf v := by
  induction cs generalizing L with
  | nil => simp at hC₂
  | cons D ds ih =>
      simp only [List.foldl_cons, cbcStep, List.nil_append]; rw [foldl_cbcStep_fst_eq]
      set r := cbcExhaustCluster G W relax L D
      have hrperm := cbcExhaustCluster_perm G W relax L D
      rw [List.pairwise_cons] at hdisj
      have hnot : ∀ {E : Finset V} {x : V}, E ∈ ds → x ∈ E → x ∉ r.1 := fun hE hx hm ↦
        Finset.disjoint_left.mp (hdisj.1 _ hE) (Finset.mem_toList.mp (hrperm.mem_iff.mp hm)) hx
      by_cases hDC₁ : D = C₁
      · subst hDC₁
        have hu_r := hrperm.mem_iff.mpr (Finset.mem_toList.mpr hu)
        rw [List.idxOf_append_of_mem hu_r, List.idxOf_append_of_notMem
          (hnot ((List.mem_cons.mp hC₂).resolve_left fun h ↦ by subst h; simp at hord) hv)]
        exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hu_r) (Nat.le_add_right _ _)
      · have hDC₂ : D ≠ C₂ := fun h ↦ by subst h; rw [List.idxOf_cons_self] at hord; omega
        rw [List.idxOf_cons_ne _ hDC₁, List.idxOf_cons_ne _ hDC₂] at hord
        have hord' := Nat.lt_of_succ_lt_succ hord
        have hC₂ds := (List.mem_cons.mp hC₂).resolve_left hDC₂.symm
        rw [List.idxOf_append_of_notMem
            (hnot (List.idxOf_lt_length_iff.mp (lt_of_lt_of_le hord' List.idxOf_le_length)) hu),
          List.idxOf_append_of_notMem (hnot hC₂ds hv)]
        exact Nat.add_lt_add_left (ih hdisj.2 hC₂ds hord' r.2) r.1.length

/-- Cluster-order preservation of `CbC`: if cluster `C₁` precedes cluster `C₂` in
`sortedClusters w P`, then every vertex `u ∈ C₁` appears before every vertex `v ∈ C₂` in
`(cbcCompile G w W relax P).1`. -/
theorem cbcCompile_cluster_ordered (P : Finpartition (Finset.univ : Finset V))
    {C₁ C₂ : Finset V} (hC₂ : C₂ ∈ P.parts)
    (hord : (sortedClusters w P).idxOf C₁ < (sortedClusters w P).idxOf C₂)
    {u v : V} (hu : u ∈ C₁) (hv : v ∈ C₂) :
    (cbcCompile G w W relax P).1.idxOf u < (cbcCompile G w W relax P).1.idxOf v := by
  have hsc_disj := (List.Perm.pairwise_iff (fun h ↦ h.symm) (sortedClusters_perm w P)).mpr
    ((Finset.nodup_toList P.parts).imp_of_mem fun {A B} hA hB hne ↦
      P.disjoint (Finset.mem_toList.mp hA) (Finset.mem_toList.mp hB) hne)
  unfold cbcCompile
  exact foldl_cbcStep_idxOf_lt G W relax (sortedClusters w P) hsc_disj
    ((sortedClusters_perm w P).mem_iff.mpr (Finset.mem_toList.mpr hC₂)) hord hu hv {Finset.univ}

/-- Strict weight-order preservation of `CbC`: if `clusterWeight w C₁ < clusterWeight w C₂` for
`C₁, C₂ ∈ P.parts`, then every vertex `u ∈ C₁` precedes every vertex `v ∈ C₂` in
`(cbcCompile G w W relax P).1`. -/
theorem cbcCompile_cluster_ordered_of_weight_lt (P : Finpartition (Finset.univ : Finset V))
    {C₁ C₂ : Finset V} (hC₁ : C₁ ∈ P.parts) (hC₂ : C₂ ∈ P.parts)
    (hlt : clusterWeight w C₁ < clusterWeight w C₂)
    {u v : V} (hu : u ∈ C₁) (hv : v ∈ C₂) :
    (cbcCompile G w W relax P).1.idxOf u < (cbcCompile G w W relax P).1.idxOf v := by
  have hm₁ := (sortedClusters_perm w P).mem_iff.mpr (Finset.mem_toList.mpr hC₁)
  have hm₂ := (sortedClusters_perm w P).mem_iff.mpr (Finset.mem_toList.mpr hC₂)
  have hi := List.idxOf_lt_length_iff.mpr hm₁; have hj := List.idxOf_lt_length_iff.mpr hm₂
  refine cbcCompile_cluster_ordered G w W relax P hC₂ (Nat.lt_of_le_of_ne
    (le_of_not_gt fun hji ↦ by
      have hle := (List.pairwise_iff_getElem.mp (sortedClusters_pairwise w P)) _ _ hj hi hji
      rw [List.getElem_idxOf hj, List.getElem_idxOf hi] at hle; omega)
    ((List.idxOf_inj hm₁).not.mpr fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt)) hu hv

private lemma cbcExhaustCluster_snd_eq (L : Finset (Finset V)) (C : Finset V) :
    (cbcExhaustCluster G W relax L C).2 =
      (cbcExhaustCluster G W relax L C).1.foldl (mwispStepLayer G W relax) L := by
  induction hn : C.card generalizing L C with
  | zero => rcases Finset.card_eq_zero.mp hn with rfl; simp [cbcExhaustCluster]
  | succ k ih =>
      have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      conv_lhs => rw [cbcExhaustCluster]; simp only [hne, ↓reduceDIte]
      conv_rhs => rw [cbcExhaustCluster]; simp only [hne, ↓reduceDIte]
      rw [List.foldl_cons]
      exact ih _ _ (by rw [Finset.card_erase_of_mem (minSelectVar_mem L C hne), hn,
        Nat.add_sub_cancel])

private lemma foldl_cbcStep_snd_eq (cs : List (Finset V)) (acc : List V × Finset (Finset V))
    (L₀ : Finset (Finset V)) (hacc : acc.2 = acc.1.foldl (mwispStepLayer G W relax) L₀) :
    (cs.foldl (cbcStep G W relax) acc).2 =
      (cs.foldl (cbcStep G W relax) acc).1.foldl (mwispStepLayer G W relax) L₀ := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons C cs ih =>
      simp only [List.foldl_cons, cbcStep]
      refine ih _ ?_; dsimp only
      rw [List.foldl_append, ← hacc]
      exact cbcExhaustCluster_snd_eq G W relax acc.2 C

/-- Variable ordering `Fin (Fintype.card V) ≃ V` produced by `cbcCompile`. -/
noncomputable def cbcOrdering (P : Finpartition (Finset.univ : Finset V)) :
    Fin (Fintype.card V) ≃ V :=
  orderingOfPermList (cbcCompile G w W relax P).1 (cbcCompile_perm G w W relax P)

/-- Every prefix trace layer of `cbcCompile` equals `mwispDP.compileTopDownStates` along
`cbcOrdering`. -/
theorem cbcCompile_layers_eq_compileTopDownStates
    (P : Finpartition (Finset.univ : Finset V)) (m : ℕ) (hm : m ≤ Fintype.card V) :
    ((cbcCompile G w W relax P).1.take m).foldl (mwispStepLayer G W relax) {Finset.univ} =
      (mwispDP G w (cbcOrdering G w W relax P)).compileTopDownStates W relax m hm :=
  foldl_take_mwispStepLayer_eq_compileTopDownStates G w W relax
    (cbcCompile G w W relax P).1 (cbcCompile_perm G w W relax P) m hm

/-- The final layer `(cbcCompile G w W relax P).2` equals `mwispDP.compileTopDownStates` at
depth `Fintype.card V`. -/
theorem cbcCompile_snd_eq_compileTopDownStates (P : Finpartition (Finset.univ : Finset V)) :
    (cbcCompile G w W relax P).2 =
      (mwispDP G w (cbcOrdering G w W relax P)).compileTopDownStates W relax
        (Fintype.card V) le_rfl := by
  have hfold : (cbcCompile G w W relax P).2 =
      (cbcCompile G w W relax P).1.foldl (mwispStepLayer G W relax) {Finset.univ} :=
    foldl_cbcStep_snd_eq G W relax (sortedClusters w P) ([], {Finset.univ}) {Finset.univ} rfl
  have htake : (cbcCompile G w W relax P).1.take (Fintype.card V) =
      (cbcCompile G w W relax P).1 :=
    List.take_of_length_le (cbcCompile_length G w W relax P).le
  rw [hfold, ← htake]
  exact cbcCompile_layers_eq_compileTopDownStates G w W relax P (Fintype.card V) le_rfl

/-- Every prefix layer along `cbcCompile` has cardinality at most `W`. -/
theorem cbcCompile_trace_card_le (hW : 1 ≤ W) (hcard : ∀ M, (relax M).card ≤ W)
    (P : Finpartition (Finset.univ : Finset V)) (m : ℕ) :
    (((cbcCompile G w W relax P).1.take m).foldl
      (mwispStepLayer G W relax) {Finset.univ}).card ≤ W :=
  foldl_mwispStepLayer_card_le G W relax hcard _ {Finset.univ} (by simpa using hW)

/-- Single-target relaxed `MDD` corresponding to `cbcCompile`, built from `mwispDP` along
`cbcOrdering`. -/
@[expose] noncomputable def cbcCompileMDD (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    MDD (Fintype.card V) Bool ℕᵒᵈ :=
  (ValidRelaxedLayers.ofCompileTopDown (mwispDP G w (cbcOrdering G w W relax P)) W relax
    (mwisp_stepDominatesAt_of_subset_relax G w _ W relax hsub) ∅).toSingleTargetMDD

/-- `cbcCompileMDD` is a valid relaxed MDD for MWISP under `cbcOrdering`. -/
theorem cbcCompileMDD_isRelaxed (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (cbcCompileMDD G w W relax P hsub).IsRelaxed
      (mwispFeasibleSet G (cbcOrdering G w W relax P))
      (OrderDual.toDual ∘ mwispObjectiveFn w (cbcOrdering G w W relax P)) := by
  rw [← mwispDP_feasibleSet_eq G w _, ← mwispDP_objectiveFn_eq G w _]
  exact ValidRelaxedLayers.ofCompileTopDown_toSingleTargetMDD_isRelaxed _ _ _ _ ∅

/-- Width bound for `cbcCompileMDD` when `1 ≤ W` and `relax` caps layer size at `W`. -/
theorem cbcCompileMDD_width_le (hW : 1 ≤ W) (hcard : ∀ M, (relax M).card ≤ W)
    (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (cbcCompileMDD G w W relax P hsub).width ≤ W :=
  ValidRelaxedLayers.ofCompileTopDown_toSingleTargetMDD_width_le _ _ _ _ ∅ hW hcard

/-- Dual upper bound on `G.maxIndepSetWeight w` from `cbcCompileMDD`. -/
theorem cbcCompileMDD_dual_bound (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (cbcCompileMDD G w W relax P hsub).shortestValue ≤
      ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) :=
  (isRelaxed_dual_bound (cbcCompileMDD_isRelaxed G w W relax P hsub)).2.1.trans_eq
    (mwisp_probOptVal_eq_toDual_maxIndepSetWeight G w _)

/-- Layer width of `cbcCompileMDD` at depth `m < Fintype.card V` equals the cardinality of the
`m`-step `cbcCompile` prefix trace layer. -/
theorem cbcCompileMDD_layerWidth_eq (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S')
    (m : ℕ) (hm : m < Fintype.card V) :
    (cbcCompileMDD G w W relax P hsub).layerWidth ⟨m, Nat.lt_succ_of_lt hm⟩ =
      (((cbcCompile G w W relax P).1.take m).foldl
        (mwispStepLayer G W relax) {Finset.univ}).card := by
  rw [cbcCompileMDD, ofCompileTopDown_mwisp_layerWidth_eq G w _ W relax hsub m hm,
    ← cbcCompile_layers_eq_compileTopDownStates G w W relax P m (Nat.le_of_lt hm)]

/-- Single-target arc uniqueness for `cbcCompileMDD`: each `(node, decision)` pair has at most
one outgoing arc. -/
theorem cbcCompileMDD_arcs_functional (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') (k : Fin (Fintype.card V))
    {a₁ a₂ : MDArc Bool ℕᵒᵈ} (h₁ : a₁ ∈ (cbcCompileMDD G w W relax P hsub).arcs k)
    (h₂ : a₂ ∈ (cbcCompileMDD G w W relax P hsub).arcs k)
    (hsrc : a₁.src = a₂.src) (hlab : a₁.label = a₂.label) : a₁ = a₂ :=
  ValidRelaxedLayers.toSingleTargetMDD_arcs_functional _ k h₁ h₂ hsrc hlab

private lemma cbcExhaustCluster_eq_dynamicCompile (L : Finset (Finset V)) (C : Finset V) :
    cbcExhaustCluster G W relax L C =
      dynamicCompile G W relax minSelectVar minSelectVar_mem L C := by
  induction hn : C.card generalizing L C with
  | zero =>
      rcases Finset.card_eq_zero.mp hn with rfl
      simp [cbcExhaustCluster]
  | succ k ih =>
      have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      conv_lhs => rw [cbcExhaustCluster]; simp only [hne, ↓reduceDIte]
      rw [dynamicCompile_of_nonempty G W relax minSelectVar minSelectVar_mem hne]
      dsimp only
      rw [ih _ _ (by rw [Finset.card_erase_of_mem (minSelectVar_mem L C hne), hn,
        Nat.add_sub_cancel])]

/-- When the clustering is the trivial indiscrete single-cluster partition `{Finset.univ}`,
Cluster-by-Cluster compilation (`cbcCompile`) coincides exactly with the unclustered baseline MIN
compilation (`minBaselineCompile`). -/
theorem cbcCompile_indiscrete_eq_minBaselineCompile [Nonempty V] :
    cbcCompile G w W relax (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) =
      minBaselineCompile G W relax := by
  have hsc : sortedClusters w (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) =
      [Finset.univ] := by
    rw [sortedClusters, Finpartition.indiscrete_parts, Finset.toList_singleton,
      List.mergeSort_singleton]
  rw [cbcCompile, hsc, List.foldl_cons, List.foldl_nil, cbcStep]
  dsimp only
  rw [List.nil_append, Prod.mk.eta]
  exact cbcExhaustCluster_eq_dynamicCompile G W relax {Finset.univ} Finset.univ

end CbCCompile

end ClusterByCluster

/-! ### Strategy 2: Pick-and-Sort (`PaS` and `PaS-VO`) (Algorithm 4) -/

section PickAndSort

variable {V : Type*} [DecidableEq V]

/-- Numerical key assigned to vertex `v` under sorting criterion `crit` (`w v` for `PaS`,
`minHeuristicScore L v` for `PaS-VO`). -/
@[expose] def pasCriterionKey (crit : PaSSortCriterion) (w : V → ℕ)
    (L : Finset (Finset V)) (v : V) : ℕ :=
  match crit with
  | .byWeight => w v
  | .byHeuristic => minHeuristicScore L v

@[simp] lemma pasCriterionKey_byWeight (w : V → ℕ) (L : Finset (Finset V)) (v : V) :
    pasCriterionKey .byWeight w L v = w v := rfl

@[simp] lemma pasCriterionKey_byHeuristic (w : V → ℕ) (L : Finset (Finset V)) (v : V) :
    pasCriterionKey .byHeuristic w L v = minHeuristicScore L v := rfl

/-- Picks at most one representative vertex from each remaining cluster using `minSelectVar`,
returning `(pickedWithKeys, remainingClusters)`. -/
def pasPickFromClusters [LinearOrder V] (w : V → ℕ) (crit : PaSSortCriterion)
    (L : Finset (Finset V)) : List (Finset V) → List (V × ℕ) × List (Finset V)
  | [] => ([], [])
  | C :: cs =>
      let rest := pasPickFromClusters w crit L cs
      if hC : C.Nonempty then
        let v := minSelectVar L C hC
        ((v, pasCriterionKey crit w L v) :: rest.1, C.erase v :: rest.2)
      else
        (rest.1, C :: rest.2)

private lemma pasPickFromClusters_perm [LinearOrder V] (w : V → ℕ) (crit : PaSSortCriterion)
    (L : Finset (Finset V)) (cs : List (Finset V)) :
    let res := pasPickFromClusters w crit L cs
    ((res.1.map Prod.fst) ++ (res.2.map Finset.toList).flatten).Perm
      (cs.map Finset.toList).flatten := by
  induction cs with
  | nil => simp [pasPickFromClusters]
  | cons C cs ih =>
      simp only [pasPickFromClusters]; split_ifs with hC <;> dsimp only <;>
        simp only [List.map_cons, List.cons_append, List.flatten_cons]
      · rw [← List.cons_append]
        exact (List.Perm.cons _ (List.perm_append_comm_assoc _ _ _)).trans
          ((perm_cons_erase (minSelectVar_mem L C hC)).append ih)
      · exact (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left C.toList ih)

private lemma pasPickFromClusters_card_le [LinearOrder V] (w : V → ℕ) (crit : PaSSortCriterion)
    (L : Finset (Finset V)) (cs : List (Finset V)) :
    ((pasPickFromClusters w crit L cs).2.map Finset.card).sum ≤ (cs.map Finset.card).sum := by
  induction cs with
  | nil => simp [pasPickFromClusters]
  | cons C cs ih =>
      simp only [pasPickFromClusters]; split_ifs with hC <;>
        simp only [List.map_cons, List.sum_cons]
      · have := Finset.card_erase_le (s := C) (a := minSelectVar L C hC); omega
      · omega

private lemma pasPickFromClusters_sum_lt [LinearOrder V] (w : V → ℕ) (crit : PaSSortCriterion)
    (L : Finset (Finset V)) (cs : List (Finset V)) (hpos : 0 < (cs.map Finset.card).sum) :
    ((pasPickFromClusters w crit L cs).2.map Finset.card).sum < (cs.map Finset.card).sum := by
  induction cs with
  | nil => simp at hpos
  | cons C cs ih =>
      simp only [pasPickFromClusters, List.map_cons, List.sum_cons] at hpos ⊢
      split_ifs with hC <;> simp only [List.map_cons, List.sum_cons]
      · have := Finset.card_erase_lt_of_mem (minSelectVar_mem L C hC)
        have := pasPickFromClusters_card_le w crit L cs; omega
      · have : C.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hC)
        have := ih (by omega); omega

/-- Within any round of Pick-and-Sort, the selected pairs are sorted in non-decreasing order of
their assigned criterion key (`w(v)` for `PaS`, `minHeuristicScore L v` for `PaS-VO`). -/
theorem pasRound_sorted [LinearOrder V] (w : V → ℕ)
    (crit : PaSSortCriterion) (L : Finset (Finset V)) (clusters : List (Finset V)) :
    let picked := pasPickFromClusters w crit L clusters
    let sortedPairs := picked.1.mergeSort (fun p q ↦ decide (p.2 ≤ q.2))
    sortedPairs.Pairwise (fun p q ↦ p.2 ≤ q.2) :=
  List.pairwise_mergeSort'
    (r := fun p q : V × ℕ ↦ p.2 ≤ q.2) (pasPickFromClusters w crit L clusters).1

private lemma pasPickFromClusters_filter_length_le [LinearOrder V] (w : V → ℕ)
    (crit : PaSSortCriterion) (L : Finset (Finset V)) (clusters : List (Finset V))
    (hdisj : clusters.Pairwise Disjoint) {C : Finset V} (hC : C ∈ clusters) :
    (((pasPickFromClusters w crit L clusters).1.map Prod.fst).filter
      (fun v ↦ v ∈ C)).length ≤ 1 := by
  induction clusters with
  | nil => simp at hC
  | cons D ds ih =>
      simp only [pasPickFromClusters]; rw [List.pairwise_cons] at hdisj
      rcases List.mem_cons.mp hC with rfl | hCds <;> split_ifs with hne <;> dsimp only
      · simp only [List.map_cons, List.filter_cons, decide_eq_true_eq,
          minSelectVar_mem L C hne, ↓reduceIte, List.length_cons]
        rw [List.length_eq_zero_iff.mpr <| List.filter_eq_nil_iff.mpr fun v hv ↦ by
          simp only [decide_eq_true_eq]
          rcases List.mem_flatten.mp ((pasPickFromClusters_perm w crit L ds).subset
            (List.mem_append_left _ hv)) with ⟨_, hl, hvE⟩
          rcases List.mem_map.mp hl with ⟨E, hEds, rfl⟩
          exact Finset.disjoint_right.mp (hdisj.1 E hEds) (Finset.mem_toList.mp hvE)]
      · rcases Finset.not_nonempty_iff_eq_empty.mp hne with rfl; simp
      · simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, ite_eq_right
          (fun h ↦ False.elim (Finset.disjoint_left.mp (hdisj.1 C hCds)
            (minSelectVar_mem L D hne) h))]
        exact ih hdisj.2 hCds
      · exact ih hdisj.2 hCds

private lemma mem_pasPickFromClusters_key_eq [LinearOrder V] (w : V → ℕ)
    (crit : PaSSortCriterion) (L : Finset (Finset V)) (clusters : List (Finset V))
    {p : V × ℕ} (hp : p ∈ (pasPickFromClusters w crit L clusters).1) :
    p.2 = pasCriterionKey crit w L p.1 := by
  induction clusters with
  | nil => simp [pasPickFromClusters] at hp
  | cons C cs ih =>
      simp only [pasPickFromClusters] at hp
      split_ifs at hp with hC
      · rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact ih hp'
      · exact ih hp

section PaSCompile

variable [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
  (crit : PaSSortCriterion) (W : ℕ) (relax : Finset (Finset V) → Finset (Finset V))

/-- Single round of Pick-and-Sort (Algorithm 4): picks one variable from each nonempty cluster,
sorts the batch by `crit`, and sequentially updates the DD layer. -/
def pasRound (L : Finset (Finset V)) (clusters : List (Finset V)) :
    List V × Finset (Finset V) × List (Finset V) :=
  let picked := pasPickFromClusters w crit L clusters
  let batch := (picked.1.mergeSort (fun p q ↦ decide (p.2 ≤ q.2))).map Prod.fst
  (batch, batch.foldl (mwispStepLayer G W relax) L, picked.2)

/-- Each round of Pick-and-Sort picks at most one vertex from each cluster (when clusters are
pairwise disjoint). -/
theorem pasRound_at_most_one_per_cluster (L : Finset (Finset V)) (clusters : List (Finset V))
    (hdisj : clusters.Pairwise Disjoint) {C : Finset V} (hC : C ∈ clusters) :
    ((pasRound G w crit W relax L clusters).1.filter (fun v ↦ v ∈ C)).length ≤ 1 := by
  unfold pasRound; dsimp only
  rw [(((List.mergeSort_perm (pasPickFromClusters w crit L clusters).1
    (fun p q ↦ decide (p.2 ≤ q.2))).map Prod.fst).filter (fun v ↦ decide (v ∈ C))).length_eq]
  exact pasPickFromClusters_filter_length_le w crit L clusters hdisj hC

private lemma pasRound_batch_pairwise_aux (L : Finset (Finset V)) (clusters : List (Finset V)) :
    (pasRound G w crit W relax L clusters).1.Pairwise
      (fun u v ↦ pasCriterionKey crit w L u ≤ pasCriterionKey crit w L v) := by
  unfold pasRound; dsimp only
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {p q} hp hq hpq ↦ ?_) (pasRound_sorted w crit L clusters)
  have hp' := mem_pasPickFromClusters_key_eq w crit L clusters
    ((List.mergeSort_perm _ _).mem_iff.mp hp)
  have hq' := mem_pasPickFromClusters_key_eq w crit L clusters
    ((List.mergeSort_perm _ _).mem_iff.mp hq)
  rwa [← hp', ← hq']

/-- Within any `PaS` round (`crit := .byWeight`), the emitted batch of vertices is sorted in
non-decreasing order of vertex weight `w`. -/
theorem pasRound_batch_weight_pairwise (L : Finset (Finset V)) (clusters : List (Finset V)) :
    (pasRound G w .byWeight W relax L clusters).1.Pairwise (fun u v ↦ w u ≤ w v) :=
  pasRound_batch_pairwise_aux G w .byWeight W relax L clusters

/-- Within any `PaS` / `PaS-VO` round, the emitted batch of vertices is sorted in non-decreasing
order of `pasCriterionKey crit w L`. -/
theorem pasRound_batch_pairwise (L : Finset (Finset V)) (clusters : List (Finset V)) :
    (pasRound G w crit W relax L clusters).1.Pairwise
      (fun u v ↦ pasCriterionKey crit w L u ≤ pasCriterionKey crit w L v) :=
  pasRound_batch_pairwise_aux G w crit W relax L clusters

/-- Recursive loop running Pick-and-Sort rounds until all clusters are exhausted. -/
def pasCompileLoop (L : Finset (Finset V)) (clusters : List (Finset V)) :
    List V × Finset (Finset V) :=
  match _ : (clusters.map Finset.card).sum with
  | 0 => ([], L)
  | _ + 1 =>
      let step := pasRound G w crit W relax L clusters
      let rest := pasCompileLoop step.2.1 step.2.2
      (step.1 ++ rest.1, rest.2)
termination_by (clusters.map Finset.card).sum
decreasing_by
  exact pasPickFromClusters_sum_lt w crit L clusters (by omega)

/-- Full Pick-and-Sort (`PaS` or `PaS-VO`) top-down compilation starting from partition `P`
(Algorithm 4). -/
noncomputable def pasCompile (P : Finpartition (Finset.univ : Finset V)) :
    List V × Finset (Finset V) :=
  pasCompileLoop G w crit W relax {Finset.univ} P.parts.toList

private lemma pasCompileLoop_perm (L : Finset (Finset V)) (clusters : List (Finset V)) :
    (pasCompileLoop G w crit W relax L clusters).1.Perm (clusters.map Finset.toList).flatten := by
  induction hn : (clusters.map Finset.card).sum using Nat.strong_induction_on
    generalizing L clusters with
  | ind s ih =>
      rw [pasCompileLoop]; split
      · rename_i hs0
        rw [List.flatten_eq_nil_iff.mpr fun l hl ↦ by
          rcases List.mem_map.mp hl with ⟨C, hC, rfl⟩
          have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Finset.card) hC)
          rw [hs0] at hle; simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)]]
      · dsimp only; let step := pasRound G w crit W relax L clusters
        exact (((List.mergeSort_perm _ _).map Prod.fst).append (ih _
          (by rw [← hn]; exact pasPickFromClusters_sum_lt w crit L clusters (by omega))
          step.2.1 step.2.2 rfl)).trans (pasPickFromClusters_perm w crit L clusters)

/-- Permutation completeness of Pick-and-Sort (Algorithm 4): `(pasCompile G w crit W relax P).1`
visits every vertex of `V` exactly once. -/
theorem pasCompile_perm (P : Finpartition (Finset.univ : Finset V)) :
    (pasCompile G w crit W relax P).1.Perm (Finset.univ : Finset V).toList :=
  (pasCompileLoop_perm G w crit W relax {Finset.univ} P.parts.toList).trans
    (finpartition_parts_flatten_perm P)

/-- Duplicate-freeness of the Pick-and-Sort variable ordering. -/
theorem pasCompile_nodup (P : Finpartition (Finset.univ : Finset V)) :
    (pasCompile G w crit W relax P).1.Nodup :=
  (pasCompile_perm G w crit W relax P).nodup_iff.mpr (Finset.nodup_toList _)

/-- Length of the Pick-and-Sort variable ordering equals `Fintype.card V`. -/
theorem pasCompile_length (P : Finpartition (Finset.univ : Finset V)) :
    (pasCompile G w crit W relax P).1.length = Fintype.card V := by
  rw [(pasCompile_perm G w crit W relax P).length_eq, Finset.length_toList, Finset.card_univ]

/-- Final layer width bound for Pick-and-Sort compilation. -/
theorem pasCompile_final_card_le (hW : 1 ≤ W) (hrelax : ∀ M, (relax M).card ≤ W)
    (P : Finpartition (Finset.univ : Finset V)) :
    (pasCompile G w crit W relax P).2.card ≤ W := by
  have hfold : ∀ (vs : List V) (M : Finset (Finset V)),
      M.card ≤ W → (vs.foldl (mwispStepLayer G W relax) M).card ≤ W := by
    intro vs; induction vs with
    | nil => exact fun _ hM ↦ hM
    | cons v vs ihv =>
        exact fun M hM ↦
          ihv _ (by simpa [List.foldl_cons] using card_mwispStepLayer_le G W relax hrelax M v)
  have hloop : ∀ (s : ℕ) (L : Finset (Finset V)) (cs : List (Finset V)),
      (cs.map Finset.card).sum = s → L.card ≤ W →
      (pasCompileLoop G w crit W relax L cs).2.card ≤ W := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
        intro L cs hs hL; rw [pasCompileLoop]; split
        · exact hL
        · dsimp only; let step := pasRound G w crit W relax L cs
          exact ih _ (by rw [← hs]; exact pasPickFromClusters_sum_lt w crit L cs (by omega))
            step.2.1 step.2.2 rfl (hfold _ L hL)
  exact hloop _ {Finset.univ} P.parts.toList rfl (by simpa using hW)

private lemma pasCompileLoop_snd_eq (L : Finset (Finset V)) (clusters : List (Finset V)) :
    (pasCompileLoop G w crit W relax L clusters).2 =
      (pasCompileLoop G w crit W relax L clusters).1.foldl (mwispStepLayer G W relax) L := by
  induction hn : (clusters.map Finset.card).sum using Nat.strong_induction_on
    generalizing L clusters with
  | ind s ih =>
      rw [pasCompileLoop]; split
      · simp
      · dsimp only
        let step := pasRound G w crit W relax L clusters
        have hstep2 : step.2.1 = step.1.foldl (mwispStepLayer G W relax) L := rfl
        rw [List.foldl_append, ← hstep2]
        exact ih _ (by rw [← hn]; exact pasPickFromClusters_sum_lt w crit L clusters (by omega))
          step.2.1 step.2.2 rfl

/-- Variable ordering `Fin (Fintype.card V) ≃ V` produced by `pasCompile`. -/
noncomputable def pasOrdering (P : Finpartition (Finset.univ : Finset V)) :
    Fin (Fintype.card V) ≃ V :=
  orderingOfPermList (pasCompile G w crit W relax P).1 (pasCompile_perm G w crit W relax P)

/-- Every prefix trace layer of `pasCompile` equals `mwispDP.compileTopDownStates` along
`pasOrdering`. -/
theorem pasCompile_layers_eq_compileTopDownStates
    (P : Finpartition (Finset.univ : Finset V)) (m : ℕ) (hm : m ≤ Fintype.card V) :
    ((pasCompile G w crit W relax P).1.take m).foldl (mwispStepLayer G W relax)
        {Finset.univ} =
      (mwispDP G w (pasOrdering G w crit W relax P)).compileTopDownStates W relax m hm :=
  foldl_take_mwispStepLayer_eq_compileTopDownStates G w W relax
    (pasCompile G w crit W relax P).1 (pasCompile_perm G w crit W relax P) m hm

/-- The final layer `(pasCompile G w crit W relax P).2` equals `mwispDP.compileTopDownStates` at
depth `Fintype.card V`. -/
theorem pasCompile_snd_eq_compileTopDownStates (P : Finpartition (Finset.univ : Finset V)) :
    (pasCompile G w crit W relax P).2 =
      (mwispDP G w (pasOrdering G w crit W relax P)).compileTopDownStates W relax
        (Fintype.card V) le_rfl := by
  have hfold : (pasCompile G w crit W relax P).2 =
      (pasCompile G w crit W relax P).1.foldl (mwispStepLayer G W relax) {Finset.univ} :=
    pasCompileLoop_snd_eq G w crit W relax {Finset.univ} P.parts.toList
  have htake : (pasCompile G w crit W relax P).1.take (Fintype.card V) =
      (pasCompile G w crit W relax P).1 :=
    List.take_of_length_le (pasCompile_length G w crit W relax P).le
  rw [hfold, ← htake]
  exact pasCompile_layers_eq_compileTopDownStates G w crit W relax P (Fintype.card V) le_rfl

/-- Every prefix layer along `pasCompile` has cardinality at most `W`. -/
theorem pasCompile_trace_card_le (hW : 1 ≤ W) (hcard : ∀ M, (relax M).card ≤ W)
    (P : Finpartition (Finset.univ : Finset V)) (m : ℕ) :
    (((pasCompile G w crit W relax P).1.take m).foldl
      (mwispStepLayer G W relax) {Finset.univ}).card ≤ W :=
  foldl_mwispStepLayer_card_le G W relax hcard _ {Finset.univ} (by simpa using hW)

/-- Single-target relaxed `MDD` corresponding to `pasCompile`, built from `mwispDP` along
`pasOrdering`. -/
@[expose] noncomputable def pasCompileMDD (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    MDD (Fintype.card V) Bool ℕᵒᵈ :=
  (ValidRelaxedLayers.ofCompileTopDown (mwispDP G w (pasOrdering G w crit W relax P)) W relax
    (mwisp_stepDominatesAt_of_subset_relax G w _ W relax hsub) ∅).toSingleTargetMDD

/-- `pasCompileMDD` is a valid relaxed MDD for MWISP under `pasOrdering`. -/
theorem pasCompileMDD_isRelaxed (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (pasCompileMDD G w crit W relax P hsub).IsRelaxed
      (mwispFeasibleSet G (pasOrdering G w crit W relax P))
      (OrderDual.toDual ∘ mwispObjectiveFn w (pasOrdering G w crit W relax P)) := by
  rw [← mwispDP_feasibleSet_eq G w _, ← mwispDP_objectiveFn_eq G w _]
  exact ValidRelaxedLayers.ofCompileTopDown_toSingleTargetMDD_isRelaxed _ _ _ _ ∅

/-- Width bound for `pasCompileMDD` when `1 ≤ W` and `relax` caps layer size at `W`. -/
theorem pasCompileMDD_width_le (hW : 1 ≤ W) (hcard : ∀ M, (relax M).card ≤ W)
    (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (pasCompileMDD G w crit W relax P hsub).width ≤ W :=
  ValidRelaxedLayers.ofCompileTopDown_toSingleTargetMDD_width_le _ _ _ _ ∅ hW hcard

/-- Dual upper bound on `G.maxIndepSetWeight w` from `pasCompileMDD`. -/
theorem pasCompileMDD_dual_bound (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') :
    (pasCompileMDD G w crit W relax P hsub).shortestValue ≤
      ((OrderDual.toDual (G.maxIndepSetWeight w) : ℕᵒᵈ) : WithTop ℕᵒᵈ) :=
  (isRelaxed_dual_bound (pasCompileMDD_isRelaxed G w crit W relax P hsub)).2.1.trans_eq
    (mwisp_probOptVal_eq_toDual_maxIndepSetWeight G w _)

/-- Layer width of `pasCompileMDD` at depth `m < Fintype.card V` equals the cardinality of the
`m`-step `pasCompile` prefix trace layer. -/
theorem pasCompileMDD_layerWidth_eq (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S')
    (m : ℕ) (hm : m < Fintype.card V) :
    (pasCompileMDD G w crit W relax P hsub).layerWidth ⟨m, Nat.lt_succ_of_lt hm⟩ =
      (((pasCompile G w crit W relax P).1.take m).foldl
        (mwispStepLayer G W relax) {Finset.univ}).card := by
  rw [pasCompileMDD, ofCompileTopDown_mwisp_layerWidth_eq G w _ W relax hsub m hm,
    ← pasCompile_layers_eq_compileTopDownStates G w crit W relax P m (Nat.le_of_lt hm)]

/-- Single-target arc uniqueness for `pasCompileMDD`: each `(node, decision)` pair has at most
one outgoing arc. -/
theorem pasCompileMDD_arcs_functional (P : Finpartition (Finset.univ : Finset V))
    (hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S') (k : Fin (Fintype.card V))
    {a₁ a₂ : MDArc Bool ℕᵒᵈ} (h₁ : a₁ ∈ (pasCompileMDD G w crit W relax P hsub).arcs k)
    (h₂ : a₂ ∈ (pasCompileMDD G w crit W relax P hsub).arcs k)
    (hsrc : a₁.src = a₂.src) (hlab : a₁.label = a₂.label) : a₁ = a₂ :=
  ValidRelaxedLayers.toSingleTargetMDD_arcs_functional _ k h₁ h₂ hsrc hlab

end PaSCompile

end PickAndSort

/-! ### Policies for Determining the Number of Clusters -/

/-- Fixed policy for the number of clusters: `n_c = 2`. -/
@[expose] def fixedClusterCount : ℕ := 2

/-- Adaptive policy for the number of clusters on a subproblem of size `n'` with maximum DD width
`W` (`main.tex:397`): `n_c = max(⌊R / 2⌋, 1)` where `R = ⌊n' / (2 * ⌈log₂ W⌉)⌋`, using
natural-number floor division for `R / 2` because cluster counts are natural numbers. -/
@[expose] def adaptiveClusterCount (W n' : ℕ) : ℕ :=
  max ((n' / (2 * Nat.clog 2 W)) / 2) 1

/-- Definitional equation for `adaptiveClusterCount`. -/
lemma adaptiveClusterCount_def (W n' : ℕ) :
    adaptiveClusterCount W n' = max ((n' / (2 * Nat.clog 2 W)) / 2) 1 := rfl

/-- Real-division floor equivalence for `adaptiveClusterCount`: natural-number division by `2`
equals `Nat.floor ((R : ℝ) / 2)`. -/
theorem adaptiveClusterCount_eq_natFloor_real (W n' : ℕ) :
    adaptiveClusterCount W n' = max (Nat.floor (((n' / (2 * Nat.clog 2 W) : ℕ) : ℝ) / 2)) 1 := by
  rw [adaptiveClusterCount_def]
  congr 1
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self _ 2
  · rw [div_lt_iff₀ (by norm_num)]
    have h := Nat.lt_div_mul_add (a := n' / (2 * Nat.clog 2 W)) (b := 2) (by decide)
    exact_mod_cast (show n' / (2 * Nat.clog 2 W) < (n' / (2 * Nat.clog 2 W) / 2 + 1) * 2 by omega)

/-- The fixed cluster count is at least `1`. -/
theorem one_le_fixedClusterCount : 1 ≤ fixedClusterCount := by decide

/-- The adaptive cluster count is always at least `1`. -/
theorem one_le_adaptiveClusterCount (W n' : ℕ) : 1 ≤ adaptiveClusterCount W n' :=
  Nat.le_max_right _ 1

/-- Monotonicity of `adaptiveClusterCount` in the subproblem size `n'`. -/
theorem adaptiveClusterCount_mono {W n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    adaptiveClusterCount W n₁ ≤ adaptiveClusterCount W n₂ :=
  max_le (le_trans (Nat.div_le_div_right (Nat.div_le_div_right hn)) (Nat.le_max_left _ 1))
    (Nat.le_max_right _ 1)

/-- For subproblems of size `n' < 4 * ⌈log₂ W⌉` (with `2 ≤ W`), the adaptive policy sets
`n_c = 1`. -/
theorem adaptiveClusterCount_eq_one_of_lt {W n' : ℕ} (hW : 2 ≤ W)
    (hn : n' < 4 * Nat.clog 2 W) :
    adaptiveClusterCount W n' = 1 := by
  have hclog : 1 ≤ Nat.clog 2 W := Nat.clog_pos (by omega) (by omega)
  rw [adaptiveClusterCount_def, Nat.div_eq_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr
    (by rw [← Nat.mul_assoc]; exact hn))]; rfl

/-- For any nonempty subproblem (`1 ≤ n'`) and `2 ≤ W`, the adaptive cluster count never exceeds
the subproblem vertex count `n'`. -/
theorem adaptiveClusterCount_le_of_pos {W n' : ℕ} (hW : 2 ≤ W) (hn : 1 ≤ n') :
    adaptiveClusterCount W n' ≤ n' := by
  have hclog : 1 ≤ Nat.clog 2 W := Nat.clog_pos (by omega) (by omega)
  have hmul : 0 < 2 * Nat.clog 2 W := by omega
  exact max_le
    ((Nat.div_le_self _ _).trans (Nat.div_le_of_le_mul (Nat.le_mul_of_pos_left n' hmul))) hn

/-- For subproblems of size `8 * ⌈log₂ W⌉ ≤ n'` (with `2 ≤ W`), the adaptive policy produces at
least `2` clusters (`2 ≤ adaptiveClusterCount W n'`). -/
theorem two_le_adaptiveClusterCount_of_le {W n' : ℕ} (hW : 2 ≤ W)
    (hn : 8 * Nat.clog 2 W ≤ n') :
    2 ≤ adaptiveClusterCount W n' := by
  have hclog : 1 ≤ Nat.clog 2 W := Nat.clog_pos (by omega) (by omega)
  exact le_trans (Nat.div_le_div_right (c := 2) ((Nat.le_div_iff_mul_le (x := 4) (by omega)).mpr
    (by rw [← Nat.mul_assoc]; exact hn))) (Nat.le_max_left _ 1)

/-- For `3 ≤ W`, the fixed cluster count `n_c = 2` satisfies the Section 3.3 bound
`n_c < 2 * ⌈log₂ W⌉` (`main.tex:392`). -/
theorem fixedClusterCount_lt_two_mul_clog {W : ℕ} (hW : 3 ≤ W) :
    fixedClusterCount < 2 * Nat.clog 2 W := by
  have hclog : 1 < Nat.clog 2 W := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  rw [fixedClusterCount]
  omega

/-- Halving bound motivating the fixed `n_c = 2` cluster policy (`main.tex:396`): whenever
`n' < 4 * ⌈log₂ W⌉`, splitting into `2` equal subproblems produces
`⌊n' / 2⌋ < 2 * ⌈log₂ W⌉`. -/
theorem div_two_lt_two_mul_clog_of_lt_four_mul_clog {W n' : ℕ}
    (hn : n' < 4 * Nat.clog 2 W) :
    n' / 2 < 2 * Nat.clog 2 W := by
  omega

end Papers.arxiv_2512_15198
