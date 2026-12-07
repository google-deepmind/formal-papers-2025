module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Sipione, Giacomo Como, "On the
   Stability of Dynamical Multi-Commodity Flow Networks", arXiv:2508.17804,
   https://arxiv.org/abs/2508.17804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17804.Network

/-!
# Multi-Commodity Transportation Networks, Capacity Regions, and Stability Regions

Multi-commodity transportation networks (MTNs), state spaces, relatively open free-flow regions,
capacity regions, exogenous-inflow stability regions, concavity-based convexity theorems, and
single-commodity / two-commodity capacity characterizations.

## Main declarations

* `Papers.arxiv_2508_17804.TransportationNetwork`,
  `Papers.arxiv_2508_17804.TransportationNetwork.stateSpace`,
  `Papers.arxiv_2508_17804.TransportationNetwork.freeFlowRegion`,
  `Papers.arxiv_2508_17804.TransportationNetwork.IsExogenousInflow`,
  `Papers.arxiv_2508_17804.TransportationNetwork.transportedFlow`,
  `Papers.arxiv_2508_17804.TransportationNetwork.capacityRegion`,
  `Papers.arxiv_2508_17804.TransportationNetwork.stabilityRegion`,
  `Papers.arxiv_2508_17804.TransportationNetwork.literalStabilityRegion`,
  `Papers.arxiv_2508_17804.TransportationNetwork.singleCommodityCapacity`,
  `Papers.arxiv_2508_17804.twoCellExampleNetwork`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`):
* Section II.A–B, Definition 1 and free-flow region: `TransportationNetwork`,
  `TransportationNetwork.stateSpace`, `TransportationNetwork.freeFlowRegion`,
  `TransportationNetwork.exists_isOpen_freeFlowRegion_eq_stateSpace_inter`,
  `TransportationNetwork.IsExogenousInflow`.
* Section III, Definition 3 and Example 1 (continued): `TransportationNetwork.transportedFlow`,
  `TransportationNetwork.capacityRegion`, `TransportationNetwork.stabilityRegion`,
  `TransportationNetwork.literalStabilityRegion`,
  `TransportationNetwork.convex_capacityRegion_of_concaveOn_posSet`,
  `TransportationNetwork.convex_stabilityRegion_of_concaveOn_posSet`,
  `TransportationNetwork.singleCommodityCapacity`,
  `TransportationNetwork.mem_capacityRegion_iff_lt_singleCommodityCapacity`,
  `TransportationNetwork.capacityRegion_linearDemand_one_affineSupply_two_one`,
  `twoCellExampleNetwork`.
-/

public section

open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

/-! ### 1. Multi-commodity transportation networks, regions, and convexity -/

/-- A Multi-commodity Transportation Network (MTN) on finite node set `V`, nonempty finite cell
set `E`, and nonempty finite commodity set `K`, equipped with supply functions on non-on-ramps,
demand functions on all cell-commodity pairs, and commodity routing matrices. -/
@[ext]
structure TransportationNetwork (V E K : Type*) [Fintype V] [Fintype E] [Fintype K] where
  /-- Underlying directed multigraph topology. -/
  graph : DirectedMultigraph V E
  /-- Nonemptiness of the cell set `E`. -/
  nonempty_cells : Nonempty E
  /-- Nonemptiness of the commodity set `K`. -/
  nonempty_commodities : Nonempty K
  /-- Cell supply functions `s_i`. -/
  supply : E → ℝ → ℝ
  /-- Commodity demand functions `d_i^{(k)}`. -/
  demand : E → K → ℝ → ℝ
  /-- Commodity routing matrices `R^{(k)}`. -/
  routing : K → Matrix E E ℝ
  /-- Supply regularity assumption on every non-on-ramp cell. -/
  isSupplyFunction : ∀ i ∉ graph.onRamps, IsSupplyFunction (supply i)
  /-- Demand regularity assumption on every cell and commodity. -/
  isDemandFunction : ∀ i k, IsDemandFunction (demand i k)
  /-- Routing regularity assumption on every commodity. -/
  isRoutingMatrix : ∀ k, IsRoutingMatrix graph (routing k)

private lemma concaveOn_posSet_of_concaveOn {s : ℝ → ℝ} (hs : ConcaveOn ℝ (Set.Ici 0) s) :
    ConcaveOn ℝ {ξ ≥ 0 | 0 < s ξ} s := by
  refine hs.subset (fun _ hx ↦ hx.1) fun x hx y hy a b ha hb hab ↦ ?_
  simp only [smul_eq_mul]; refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
  have hconc : a * s x + b * s y ≤ s (a * x + b * y) := by
    simpa only [smul_eq_mul] using hs.2 hx.1 hy.1 ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab
    exact hy.2.trans_le (by simpa only [zero_mul, one_mul, zero_add] using hconc)
  · exact (add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.2) (mul_nonneg hb hy.2.le)).trans_le hconc

namespace TransportationNetwork

section General

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K]

theorem nonempty_nodes (M : TransportationNetwork V E K) : Nonempty V := ⟨M.graph.world⟩
theorem offRamps_nonempty (M : TransportationNetwork V E K) : M.graph.offRamps.Nonempty := by
  have _ : Nonempty E := M.nonempty_cells
  obtain ⟨k⟩ := M.nonempty_commodities; exact (M.isRoutingMatrix k).offRamps_nonempty
theorem nonOnRamps_nonempty (M : TransportationNetwork V E K) :
    {i : E | i ∉ M.graph.onRamps}.Nonempty := by
  obtain ⟨i, hi⟩ := M.offRamps_nonempty; exact ⟨i, M.graph.notMem_onRamps_of_mem_offRamps hi⟩

/-- Nonnegative state orthant `𝒳 = ℝ_+^{E × K}`. -/
@[expose] def stateSpace : TransportationNetwork V E K → Set (E × K → ℝ) :=
  fun _ ↦ {x | ∀ p, 0 ≤ x p}
theorem stateSpace_def (M : TransportationNetwork V E K) :
    M.stateSpace = {x | ∀ p, 0 ≤ x p} := by rfl
@[grind =] theorem mem_stateSpace_iff {M : TransportationNetwork V E K} {x : E × K → ℝ} :
    x ∈ M.stateSpace ↔ ∀ p, 0 ≤ x p := Iff.rfl
theorem zero_mem_stateSpace (M : TransportationNetwork V E K) : 0 ∈ M.stateSpace := by
  rw [M.stateSpace_def]; exact fun _ ↦ le_rfl
theorem convex_stateSpace (M : TransportationNetwork V E K) : Convex ℝ M.stateSpace := by
  rw [M.stateSpace_def]
  exact fun _ hx _ hy _ _ ha hb _ p ↦ add_nonneg (mul_nonneg ha (hx p)) (mul_nonneg hb (hy p))
theorem isClosed_stateSpace (M : TransportationNetwork V E K) : IsClosed M.stateSpace := by
  have heq : M.stateSpace = ⋂ p : E × K, {x : E × K → ℝ | 0 ≤ x p} := by
    ext x; simp [mem_stateSpace_iff]
  rw [heq]; exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)

/-- Free-flow region `ℱ ⊆ 𝒳` where total routed demand into every non-on-ramp cell is strictly
below its available supply. -/
def freeFlowRegion (M : TransportationNetwork V E K) : Set (E × K → ℝ) :=
  {x ∈ M.stateSpace | ∀ i ∉ M.graph.onRamps,
    ∑ k, ∑ j, M.routing k j i * M.demand j k (x (j, k)) < M.supply i (∑ k, x (i, k))}
theorem freeFlowRegion_def (M : TransportationNetwork V E K) :
    M.freeFlowRegion = {x ∈ M.stateSpace | ∀ i ∉ M.graph.onRamps,
      ∑ k, ∑ j, M.routing k j i * M.demand j k (x (j, k)) < M.supply i (∑ k, x (i, k))} := by rfl
@[grind =] theorem mem_freeFlowRegion_iff {M : TransportationNetwork V E K} {x : E × K → ℝ} :
    x ∈ M.freeFlowRegion ↔ x ∈ M.stateSpace ∧ ∀ i ∉ M.graph.onRamps,
      ∑ k, ∑ j, M.routing k j i * M.demand j k (x (j, k)) < M.supply i (∑ k, x (i, k)) := Iff.rfl
theorem freeFlowRegion_subset_stateSpace (M : TransportationNetwork V E K) :
    M.freeFlowRegion ⊆ M.stateSpace := by
  rw [M.freeFlowRegion_def]; exact fun _ hx ↦ hx.1
/-- The zero state lies strictly inside the free-flow region. -/
theorem zero_mem_freeFlowRegion (M : TransportationNetwork V E K) : 0 ∈ M.freeFlowRegion := by
  refine ⟨M.zero_mem_stateSpace, fun i hi ↦ ?_⟩
  have hd0 : ∀ j k, M.demand j k 0 = 0 := fun j k ↦ (M.isDemandFunction j k).apply_zero
  simpa only [Pi.zero_apply, hd0, mul_zero, Finset.sum_const_zero] using
    (M.isSupplyFunction i hi).pos_zero

/-- `M.freeFlowRegion` is relatively open in `M.stateSpace`: there exists an open set `U` in the
ambient Euclidean space `E × K → ℝ` such that `M.freeFlowRegion = M.stateSpace ∩ U`. -/
theorem exists_isOpen_freeFlowRegion_eq_stateSpace_inter (M : TransportationNetwork V E K) :
    ∃ U : Set (E × K → ℝ), IsOpen U ∧ M.freeFlowRegion = M.stateSpace ∩ U := by
  let U : Set (E × K → ℝ) :=
    ⋂ i : E, {x | i ∉ M.graph.onRamps →
      ∑ k, ∑ j, M.routing k j i * M.demand j k (max 0 (x (j, k))) <
        M.supply i (∑ k, max 0 (x (i, k)))}
  refine ⟨U, isOpen_iInter_of_finite fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∉ M.graph.onRamps
    · have heq : {x : E × K → ℝ | i ∉ M.graph.onRamps →
          ∑ k, ∑ j, M.routing k j i * M.demand j k (max 0 (x (j, k))) <
            M.supply i (∑ k, max 0 (x (i, k)))} =
          {x : E × K → ℝ |
            ∑ k, ∑ j, M.routing k j i * M.demand j k (max 0 (x (j, k))) <
              M.supply i (∑ k, max 0 (x (i, k)))} := Set.ext fun _ ↦ ⟨fun h ↦ h hi, fun h _ ↦ h⟩
      rw [heq]
      have hLHS : Continuous (fun x : E × K → ℝ ↦
          ∑ k, ∑ j, M.routing k j i * M.demand j k (max 0 (x (j, k)))) :=
        continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((M.isDemandFunction j k).continuousOn.comp_continuous
            (continuous_const.max (continuous_apply (j, k))) fun _ ↦ le_max_left 0 _)
      have hRHS : Continuous (fun x : E × K → ℝ ↦ M.supply i (∑ k, max 0 (x (i, k)))) :=
        (M.isSupplyFunction i hi).continuousOn.comp_continuous
          (continuous_finsetSum _ fun k _ ↦ continuous_const.max (continuous_apply (i, k)))
          fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
      exact isOpen_lt hLHS hRHS
    · have heq : {x : E × K → ℝ | i ∉ M.graph.onRamps →
          ∑ k, ∑ j, M.routing k j i * M.demand j k (max 0 (x (j, k))) <
            M.supply i (∑ k, max 0 (x (i, k)))} = Set.univ :=
        Set.eq_univ_of_forall fun _ h ↦ absurd h hi
      rw [heq]; exact isOpen_univ
  · ext x
    simp only [mem_freeFlowRegion_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, U]
    exact ⟨fun ⟨hx, hff⟩ ↦ ⟨hx, fun i hi ↦ by simpa only [max_eq_right (hx _)] using hff i hi⟩,
      fun ⟨hx, hU⟩ ↦ ⟨hx, fun i hi ↦ by simpa only [max_eq_right (hx _)] using hU i hi⟩⟩

/-- Exogenous inflow arrays are nonnegative and supported on on-ramp cells. -/
def IsExogenousInflow (M : TransportationNetwork V E K) (inflow : E × K → ℝ) : Prop :=
  (∀ p, 0 ≤ inflow p) ∧ ∀ i ∉ M.graph.onRamps, ∀ k, inflow (i, k) = 0
theorem isExogenousInflow_def (M : TransportationNetwork V E K) (inflow : E × K → ℝ) :
    M.IsExogenousInflow inflow ↔
      (∀ p, 0 ≤ inflow p) ∧ ∀ i ∉ M.graph.onRamps, ∀ k, inflow (i, k) = 0 := by rfl
@[grind =] theorem isExogenousInflow_iff {M : TransportationNetwork V E K}
    {inflow : E × K → ℝ} :
    M.IsExogenousInflow inflow ↔
      (∀ p, 0 ≤ inflow p) ∧ ∀ i ∉ M.graph.onRamps, ∀ k, inflow (i, k) = 0 := Iff.rfl
theorem IsExogenousInflow.nonneg {M : TransportationNetwork V E K} {inflow : E × K → ℝ}
    (hin : M.IsExogenousInflow inflow) (p : E × K) : 0 ≤ inflow p := hin.1 p
theorem IsExogenousInflow.eq_zero_of_notMem_onRamps {M : TransportationNetwork V E K}
    {inflow : E × K → ℝ} (hin : M.IsExogenousInflow inflow) {i : E} (hi : i ∉ M.graph.onRamps)
    (k : K) : inflow (i, k) = 0 := hin.2 i hi k
theorem isExogenousInflow_zero (M : TransportationNetwork V E K) :
    M.IsExogenousInflow 0 := ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩

/-- Equilibrium transported commodity-`k` flow vector `(1 - (R^{(k)})ᵀ)⁻¹ *ᵥ inflow^{(k)}`. -/
noncomputable def transportedFlow [DecidableEq E] (M : TransportationNetwork V E K)
    (inflow : E × K → ℝ) (k : K) : E → ℝ := (1 - (M.routing k)ᵀ)⁻¹ *ᵥ fun i ↦ inflow (i, k)
theorem transportedFlow_def [DecidableEq E] (M : TransportationNetwork V E K)
    (inflow : E × K → ℝ) (k : K) :
    M.transportedFlow inflow k = (1 - (M.routing k)ᵀ)⁻¹ *ᵥ fun i ↦ inflow (i, k) := by rfl
@[simp] theorem transportedFlow_zero [DecidableEq E] (M : TransportationNetwork V E K) (k : K) :
    M.transportedFlow 0 k = 0 := by
  simp only [M.transportedFlow_def, Pi.zero_apply]; exact Matrix.mulVec_zero _
theorem transportedFlow_nonneg [DecidableEq E] (M : TransportationNetwork V E K)
    {inflow : E × K → ℝ} (hin : ∀ p, 0 ≤ inflow p) (k : K) (i : E) :
    0 ≤ M.transportedFlow inflow k i :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg ((M.isRoutingMatrix k).inv_one_sub_transpose_nonneg i j) (hin (j, k))
theorem transportedFlow_add [DecidableEq E] (M : TransportationNetwork V E K)
    (inflow₁ inflow₂ : E × K → ℝ) (k : K) :
    M.transportedFlow (inflow₁ + inflow₂) k =
      M.transportedFlow inflow₁ k + M.transportedFlow inflow₂ k := by
  simp only [M.transportedFlow_def]; exact Matrix.mulVec_add _ _ _
theorem transportedFlow_smul [DecidableEq E] (M : TransportationNetwork V E K)
    (c : ℝ) (inflow : E × K → ℝ) (k : K) :
    M.transportedFlow (c • inflow) k = c • M.transportedFlow inflow k := by
  simp only [M.transportedFlow_def]; exact Matrix.mulVec_smul _ c _
/-- Fundamental balance equation `(1 - (M.routing k)ᵀ) *ᵥ M.transportedFlow inflow k = inflow_k`.
-/
theorem one_sub_transpose_mulVec_transportedFlow [DecidableEq E] (M : TransportationNetwork V E K)
    (inflow : E × K → ℝ) (k : K) :
    (1 - (M.routing k)ᵀ) *ᵥ M.transportedFlow inflow k = fun i ↦ inflow (i, k) := by
  rw [transportedFlow_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (M.isRoutingMatrix k).isUnit_one_sub_transpose),
    Matrix.one_mulVec]

/-- Unique characterization of `M.transportedFlow inflow k` via the mass-balance linear system. -/
theorem transportedFlow_eq_of_one_sub_transpose_mulVec [DecidableEq E]
    (M : TransportationNetwork V E K) (inflow : E × K → ℝ) (k : K) (z : E → ℝ) :
    (1 - (M.routing k)ᵀ) *ᵥ z = (fun i ↦ inflow (i, k)) ↔ z = M.transportedFlow inflow k := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ M.one_sub_transpose_mulVec_transportedFlow inflow k⟩
  calc z = 1 *ᵥ z := (Matrix.one_mulVec z).symm
    _ = ((1 - (M.routing k)ᵀ)⁻¹ * (1 - (M.routing k)ᵀ)) *ᵥ z := by
        rw [Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp (M.isRoutingMatrix k).isUnit_one_sub_transpose)]
    _ = (1 - (M.routing k)ᵀ)⁻¹ *ᵥ ((1 - (M.routing k)ᵀ) *ᵥ z) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = M.transportedFlow inflow k := by rw [hz, transportedFlow_def]

/-- Cell capacity region `𝒞_i` consisting of commodity-outflow vectors `ζ : K → ℝ` in the demand
ranges whose sum lies strictly below `M.supply i (∑ k, invDemand (M.demand i k) (ζ k))`. -/
def capacityRegion (M : TransportationNetwork V E K) (i : E) : Set (K → ℝ) :=
  {ζ | (∀ k, ζ k ∈ M.demand i k '' Set.Ici 0) ∧
    ∑ k, ζ k < M.supply i (∑ k, invDemand (M.demand i k) (ζ k))}
theorem capacityRegion_def (M : TransportationNetwork V E K) (i : E) :
    M.capacityRegion i = {ζ | (∀ k, ζ k ∈ M.demand i k '' Set.Ici 0) ∧
      ∑ k, ζ k < M.supply i (∑ k, invDemand (M.demand i k) (ζ k))} := by rfl
@[grind =] theorem mem_capacityRegion_iff {M : TransportationNetwork V E K} {i : E}
    {ζ : K → ℝ} :
    ζ ∈ M.capacityRegion i ↔ (∀ k, ζ k ∈ M.demand i k '' Set.Ici 0) ∧
      ∑ k, ζ k < M.supply i (∑ k, invDemand (M.demand i k) (ζ k)) := Iff.rfl
theorem nonneg_of_mem_capacityRegion {M : TransportationNetwork V E K} {i : E} {ζ : K → ℝ}
    (hζ : ζ ∈ M.capacityRegion i) (k : K) : 0 ≤ ζ k :=
  (M.isDemandFunction i k).nonneg_of_mem_image_Ici (hζ.1 k)
/-- For every non-on-ramp cell `i`, the zero flow vector belongs to `M.capacityRegion i`. -/
theorem zero_mem_capacityRegion (M : TransportationNetwork V E K) {i : E}
    (hi : i ∉ M.graph.onRamps) : 0 ∈ M.capacityRegion i := by
  refine ⟨fun k ↦ (M.isDemandFunction i k).zero_mem_image_Ici, ?_⟩
  have hinv0 : ∀ k, invDemand (M.demand i k) 0 = 0 :=
    fun k ↦ invDemand_zero (M.isDemandFunction i k)
  simpa only [Pi.zero_apply, hinv0, Finset.sum_const_zero] using (M.isSupplyFunction i hi).pos_zero

/-- Exogenous-inflow stability region `Λ`: exogenous inflows whose transported flow lies in the
demand range at every cell and commodity and inside `M.capacityRegion i` at every non-on-ramp cell.
-/
def stabilityRegion [DecidableEq E] (M : TransportationNetwork V E K) : Set (E × K → ℝ) :=
  {inflow | M.IsExogenousInflow inflow ∧
    (∀ i k, M.transportedFlow inflow k i ∈ M.demand i k '' Set.Ici 0) ∧
    ∀ i ∉ M.graph.onRamps, (fun k ↦ M.transportedFlow inflow k i) ∈ M.capacityRegion i}
theorem stabilityRegion_def [DecidableEq E] (M : TransportationNetwork V E K) :
    M.stabilityRegion = {inflow | M.IsExogenousInflow inflow ∧
      (∀ i k, M.transportedFlow inflow k i ∈ M.demand i k '' Set.Ici 0) ∧
      ∀ i ∉ M.graph.onRamps, (fun k ↦ M.transportedFlow inflow k i) ∈ M.capacityRegion i} := by rfl
@[grind =] theorem mem_stabilityRegion_iff [DecidableEq E] {M : TransportationNetwork V E K}
    {inflow : E × K → ℝ} :
    inflow ∈ M.stabilityRegion ↔ M.IsExogenousInflow inflow ∧
      (∀ i k, M.transportedFlow inflow k i ∈ M.demand i k '' Set.Ici 0) ∧
      ∀ i ∉ M.graph.onRamps, (fun k ↦ M.transportedFlow inflow k i) ∈ M.capacityRegion i := Iff.rfl

/-- Literal stability region imposing cell-capacity membership only on non-on-ramp cells without
explicitly constraining on-ramp demand ranges. -/
def literalStabilityRegion [DecidableEq E] (M : TransportationNetwork V E K) : Set (E × K → ℝ) :=
  {inflow | M.IsExogenousInflow inflow ∧
    ∀ i ∉ M.graph.onRamps, (fun k ↦ M.transportedFlow inflow k i) ∈ M.capacityRegion i}
theorem literalStabilityRegion_def [DecidableEq E] (M : TransportationNetwork V E K) :
    M.literalStabilityRegion = {inflow | M.IsExogenousInflow inflow ∧
      ∀ i ∉ M.graph.onRamps, (fun k ↦ M.transportedFlow inflow k i) ∈ M.capacityRegion i} := by rfl
@[grind =] theorem mem_literalStabilityRegion_iff [DecidableEq E]
    {M : TransportationNetwork V E K} {inflow : E × K → ℝ} :
    inflow ∈ M.literalStabilityRegion ↔ M.IsExogenousInflow inflow ∧
      ∀ i ∉ M.graph.onRamps, (fun k ↦ M.transportedFlow inflow k i) ∈ M.capacityRegion i := Iff.rfl
theorem stabilityRegion_subset_literalStabilityRegion [DecidableEq E]
    (M : TransportationNetwork V E K) : M.stabilityRegion ⊆ M.literalStabilityRegion :=
  fun _ h ↦ ⟨h.1, h.2.2⟩
/-- Whenever every demand function maps `[0, ∞)` onto `[0, ∞)`, `M.stabilityRegion` and
`M.literalStabilityRegion` coincide. -/
theorem stabilityRegion_eq_literalStabilityRegion_of_surjOn [DecidableEq E]
    (M : TransportationNetwork V E K)
    (hsurj : ∀ i k, Set.SurjOn (M.demand i k) (Set.Ici 0) (Set.Ici 0)) :
    M.stabilityRegion = M.literalStabilityRegion :=
  Set.Subset.antisymm M.stabilityRegion_subset_literalStabilityRegion fun _ ⟨hin, hcap⟩ ↦
    ⟨hin, fun i k ↦ hsurj i k (M.transportedFlow_nonneg hin.nonneg k i), hcap⟩
/-- Zero exogenous inflow belongs to `M.stabilityRegion`. -/
theorem zero_mem_stabilityRegion [DecidableEq E] (M : TransportationNetwork V E K) :
    0 ∈ M.stabilityRegion := by
  refine ⟨M.isExogenousInflow_zero, fun i k ↦ ?_, fun i hi ↦ ?_⟩
  · simpa only [transportedFlow_zero, Pi.zero_apply] using
      (M.isDemandFunction i k).zero_mem_image_Ici
  · simp only [transportedFlow_zero, Pi.zero_apply]; exact M.zero_mem_capacityRegion hi

/-- **Convexity of cell capacity regions (positivity-set form)**: if at a non-on-ramp cell `i`
every demand function is concave on `[0, ∞)` and `M.supply i` is concave on its positivity set
`{ξ ≥ 0 | 0 < M.supply i ξ}`, then `M.capacityRegion i` is convex. -/
theorem convex_capacityRegion_of_concaveOn_posSet (M : TransportationNetwork V E K) {i : E}
    (hi : i ∉ M.graph.onRamps)
    (hd : ∀ k, ConcaveOn ℝ (Set.Ici 0) (M.demand i k))
    (hs : ConcaveOn ℝ {ξ ≥ 0 | 0 < M.supply i ξ} (M.supply i)) :
    Convex ℝ (M.capacityRegion i) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
  have hmem_comb : ∀ k, (a • ζ₁ + b • ζ₂) k ∈ M.demand i k '' Set.Ici 0 := fun k ↦
    (M.isDemandFunction i k).convex_image_Ici (hζ₁.1 k) (hζ₂.1 k) ha hb hab
  refine ⟨hmem_comb, ?_⟩
  set ξ₁ : ℝ := ∑ k, invDemand (M.demand i k) (ζ₁ k)
  set ξ₂ : ℝ := ∑ k, invDemand (M.demand i k) (ζ₂ k)
  set ξ : ℝ := ∑ k, invDemand (M.demand i k) ((a • ζ₁ + b • ζ₂) k)
  have hξ₁_nn : 0 ≤ ξ₁ := Finset.sum_nonneg fun k _ ↦ invDemand_nonneg (hζ₁.1 k)
  have hξ₂_nn : 0 ≤ ξ₂ := Finset.sum_nonneg fun k _ ↦ invDemand_nonneg (hζ₂.1 k)
  have hξ_nn : 0 ≤ ξ := Finset.sum_nonneg fun k _ ↦ invDemand_nonneg (hmem_comb k)
  have hξ₁_pos : ξ₁ ∈ {η ≥ 0 | 0 < M.supply i η} :=
    ⟨hξ₁_nn, (Finset.sum_nonneg fun k _ ↦ M.nonneg_of_mem_capacityRegion hζ₁ k).trans_lt hζ₁.2⟩
  have hξ₂_pos : ξ₂ ∈ {η ≥ 0 | 0 < M.supply i η} :=
    ⟨hξ₂_nn, (Finset.sum_nonneg fun k _ ↦ M.nonneg_of_mem_capacityRegion hζ₂ k).trans_lt hζ₂.2⟩
  have hξ_le : ξ ≤ a * ξ₁ + b * ξ₂ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hconv := convexOn_invDemand_of_concaveOn (M.isDemandFunction i k) (hd k)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      hconv.2 (hζ₁.1 k) (hζ₂.1 k) ha hb hab
  have hstrict : ∑ k, (a • ζ₁ + b • ζ₂) k < a * M.supply i ξ₁ + b * M.supply i ξ₂ := by
    have hlin : ∑ k, (a • ζ₁ + b • ζ₂) k = a * (∑ k, ζ₁ k) + b * (∑ k, ζ₂ k) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hlin]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab
      simpa only [zero_mul, one_mul, zero_add] using hζ₂.2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hζ₁.2 ha_pos)
        (mul_le_mul_of_nonneg_left hζ₂.2.le hb)
  have hs_conc : a * M.supply i ξ₁ + b * M.supply i ξ₂ ≤ M.supply i (a * ξ₁ + b * ξ₂) := by
    simpa only [smul_eq_mul] using hs.2 hξ₁_pos hξ₂_pos ha hb hab
  have hs_anti : M.supply i (a * ξ₁ + b * ξ₂) ≤ M.supply i ξ :=
    (M.isSupplyFunction i hi).antitoneOn hξ_nn
      (add_nonneg (mul_nonneg ha hξ₁_nn) (mul_nonneg hb hξ₂_nn)) hξ_le
  exact hstrict.trans_le (hs_conc.trans hs_anti)

/-- **Convexity of cell capacity regions**: if at a non-on-ramp cell `i` every demand function and
`M.supply i` are concave on `[0, ∞)`, then `M.capacityRegion i` is convex. -/
theorem convex_capacityRegion_of_concaveOn (M : TransportationNetwork V E K) {i : E}
    (hi : i ∉ M.graph.onRamps) (hd : ∀ k, ConcaveOn ℝ (Set.Ici 0) (M.demand i k))
    (hs : ConcaveOn ℝ (Set.Ici 0) (M.supply i)) : Convex ℝ (M.capacityRegion i) :=
  M.convex_capacityRegion_of_concaveOn_posSet hi hd (concaveOn_posSet_of_concaveOn hs)

/-- **Convexity of `M.stabilityRegion` (positivity-set form)**: if all demand functions are concave
on `[0, ∞)` and every non-on-ramp supply function is concave on its positivity set, then
`M.stabilityRegion` is convex. -/
theorem convex_stabilityRegion_of_concaveOn_posSet [DecidableEq E]
    (M : TransportationNetwork V E K) (hd : ∀ i k, ConcaveOn ℝ (Set.Ici 0) (M.demand i k))
    (hs : ∀ i ∉ M.graph.onRamps, ConcaveOn ℝ {ξ ≥ 0 | 0 < M.supply i ξ} (M.supply i)) :
    Convex ℝ M.stabilityRegion := by
  intro inflow₁ h₁ inflow₂ h₂ a b ha hb hab
  have hin : M.IsExogenousInflow (a • inflow₁ + b • inflow₂) :=
    ⟨fun p ↦ add_nonneg (mul_nonneg ha (h₁.1.nonneg p)) (mul_nonneg hb (h₂.1.nonneg p)),
      fun i hi k ↦ by
        simp [h₁.1.eq_zero_of_notMem_onRamps hi k, h₂.1.eq_zero_of_notMem_onRamps hi k]⟩
  have htf : ∀ k, M.transportedFlow (a • inflow₁ + b • inflow₂) k =
      a • M.transportedFlow inflow₁ k + b • M.transportedFlow inflow₂ k := fun k ↦ by
    rw [M.transportedFlow_add, M.transportedFlow_smul, M.transportedFlow_smul]
  refine ⟨hin, fun i k ↦ ?_, fun i hi ↦ ?_⟩
  · rw [htf k]
    exact (M.isDemandFunction i k).convex_image_Ici (h₁.2.1 i k) (h₂.2.1 i k) ha hb hab
  · have hfun : (fun k ↦ M.transportedFlow (a • inflow₁ + b • inflow₂) k i) =
        a • (fun k ↦ M.transportedFlow inflow₁ k i) +
          b • (fun k ↦ M.transportedFlow inflow₂ k i) := by ext k; simp [htf k]
    rw [hfun]
    exact M.convex_capacityRegion_of_concaveOn_posSet hi (fun k ↦ hd i k) (hs i hi)
      (h₁.2.2 i hi) (h₂.2.2 i hi) ha hb hab

/-- **Convexity of `M.stabilityRegion`**: if all demand functions and non-on-ramp supply functions
are concave on `[0, ∞)`, then `M.stabilityRegion` is convex. -/
theorem convex_stabilityRegion_of_concaveOn [DecidableEq E]
    (M : TransportationNetwork V E K) (hd : ∀ i k, ConcaveOn ℝ (Set.Ici 0) (M.demand i k))
    (hs : ∀ i ∉ M.graph.onRamps, ConcaveOn ℝ (Set.Ici 0) (M.supply i)) :
    Convex ℝ M.stabilityRegion :=
  M.convex_stabilityRegion_of_concaveOn_posSet hd fun i hi ↦ concaveOn_posSet_of_concaveOn (hs i hi)

end General

/-! ### 2. Single-commodity capacity interval and two-commodity benchmark -/

section SingleCommodity

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K] [Unique K]

/-- Single-commodity cell capacity `c_i = sup {d_i(ξ) | ξ ≥ 0 ∧ d_i(ξ) < s_i(ξ)}` in `ℝ≥0∞`. -/
noncomputable def singleCommodityCapacity (M : TransportationNetwork V E K) (i : E) : ℝ≥0∞ :=
  sSup ((fun ξ : ℝ ↦ ENNReal.ofReal (M.demand i default ξ)) ''
    {ξ : ℝ | 0 ≤ ξ ∧ M.demand i default ξ < M.supply i ξ})
theorem singleCommodityCapacity_def (M : TransportationNetwork V E K) (i : E) :
    M.singleCommodityCapacity i =
      sSup ((fun ξ : ℝ ↦ ENNReal.ofReal (M.demand i default ξ)) ''
        {ξ : ℝ | 0 ≤ ξ ∧ M.demand i default ξ < M.supply i ξ}) := by rfl

/-- In the single-commodity setting (`[Unique K]`), the capacity region of any non-on-ramp cell `i`
is the semi-open interval `{ζ | 0 ≤ ζ default ∧ ENNReal.ofReal (ζ default) < c_i}`. -/
theorem mem_capacityRegion_iff_lt_singleCommodityCapacity (M : TransportationNetwork V E K)
    {i : E} (hi : i ∉ M.graph.onRamps) (ζ : K → ℝ) :
    ζ ∈ M.capacityRegion i ↔
      0 ≤ ζ default ∧ ENNReal.ofReal (ζ default) < M.singleCommodityCapacity i := by
  have hd : IsDemandFunction (M.demand i default) := M.isDemandFunction i default
  have hs : IsSupplyFunction (M.supply i) := M.isSupplyFunction i hi
  rw [mem_capacityRegion_iff, Unique.forall_iff, Fintype.sum_unique, Fintype.sum_unique,
    singleCommodityCapacity_def]
  constructor
  · rintro ⟨hmem, hlt⟩
    have hζ0 : 0 ≤ ζ default := hd.nonneg_of_mem_image_Ici hmem
    refine ⟨hζ0, ?_⟩
    set ξ₀ : ℝ := invDemand (M.demand i default) (ζ default)
    have hξ₀ : 0 ≤ ξ₀ := invDemand_nonneg hmem
    have hdξ₀ : M.demand i default ξ₀ = ζ default := apply_invDemand hmem
    have hgap : 0 < M.supply i ξ₀ - M.demand i default ξ₀ := sub_pos.mpr (hdξ₀.symm ▸ hlt)
    have hcont : ContinuousWithinAt (fun x ↦ M.supply i x - M.demand i default x)
        (Set.Ici 0) ξ₀ := (hs.continuousOn ξ₀ hξ₀).sub (hd.continuousOn ξ₀ hξ₀)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont
      ((M.supply i ξ₀ - M.demand i default ξ₀) / 2) (half_pos hgap)
    let ξ₁ : ℝ := ξ₀ + δ / 2
    have hξ₁_nn : 0 ≤ ξ₁ := add_nonneg hξ₀ (half_pos hδ_pos).le
    have hdist : dist ξ₁ ξ₀ < δ := by
      rw [Real.dist_eq, show ξ₁ - ξ₀ = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hclose := Real.dist_eq _ _ ▸ hδ hξ₁_nn hdist
    have hdξ₁_lt : M.demand i default ξ₁ < M.supply i ξ₁ := by linarith [(abs_lt.mp hclose).1]
    have hd_strict : M.demand i default ξ₀ < M.demand i default ξ₁ :=
      hd.strictMonoOn hξ₀ hξ₁_nn (lt_add_of_pos_right ξ₀ (half_pos hδ_pos))
    have hofReal_lt :
        ENNReal.ofReal (ζ default) < ENNReal.ofReal (M.demand i default ξ₁) := by
      rw [← hdξ₀]
      exact (ENNReal.ofReal_lt_ofReal_iff (hζ0.trans_lt (hdξ₀ ▸ hd_strict))).mpr hd_strict
    exact hofReal_lt.trans_le (le_sSup ⟨ξ₁, ⟨hξ₁_nn, hdξ₁_lt⟩, rfl⟩)
  · rintro ⟨hζ0, hlt⟩
    obtain ⟨_, ⟨ξ₁, ⟨hξ₁_nn, hdξ₁_lt⟩, rfl⟩, hofReal⟩ := lt_sSup_iff.mp hlt
    have hζ_lt_d : ζ default < M.demand i default ξ₁ :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hζ0).mp hofReal
    have hmem : ζ default ∈ M.demand i default '' Set.Ici 0 :=
      hd.mem_image_Ici_of_le hζ0 hζ_lt_d.le ⟨ξ₁, hξ₁_nn, rfl⟩
    refine ⟨hmem, ?_⟩
    set ξ₀ : ℝ := invDemand (M.demand i default) (ζ default)
    have hξ₀_nn : 0 ≤ ξ₀ := invDemand_nonneg hmem
    have hdξ₀ : M.demand i default ξ₀ = ζ default := apply_invDemand hmem
    have hξ₀_le_ξ₁ : ξ₀ ≤ ξ₁ := by
      by_contra! hgt
      exact (hdξ₀ ▸ hζ_lt_d).not_ge (hd.monotoneOn hξ₁_nn hξ₀_nn hgt.le)
    calc ζ default < M.demand i default ξ₁ := hζ_lt_d
      _ < M.supply i ξ₁ := hdξ₁_lt
      _ ≤ M.supply i ξ₀ := hs.antitoneOn hξ₀_nn hξ₁_nn hξ₀_le_ξ₁

end SingleCommodity

section TwoCommodityExample

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Explicit two-commodity capacity triangle `{ζ : Fin 2 → ℝ | 0 ≤ ζ 0 ∧ 0 ≤ ζ 1 ∧ ζ 0 + ζ 1 < 1}`
for unit linear demands `d_i^{(k)}(ξ) = ξ` and affine supply `s_i(ξ) = max 0 (2 - ξ)`. -/
theorem capacityRegion_linearDemand_one_affineSupply_two_one
    (M : TransportationNetwork V E (Fin 2)) {i : E}
    (hd : ∀ k, M.demand i k = linearDemand 1) (hs : M.supply i = affineSupply 2 1) :
    M.capacityRegion i = {ζ : Fin 2 → ℝ | 0 ≤ ζ 0 ∧ 0 ≤ ζ 1 ∧ ζ 0 + ζ 1 < 1} := by
  ext ζ
  rw [mem_capacityRegion_iff, hs, Fin.forall_fin_two, Fin.sum_univ_two, Fin.sum_univ_two,
    hd 0, hd 1, image_Ici_linearDemand zero_lt_one]
  simp only [Set.mem_Ici, Set.mem_ofPred_eq, affineSupply_apply, one_mul]
  constructor
  · rintro ⟨⟨h0, h1⟩, hlt⟩
    rw [invDemand_linearDemand zero_lt_one h0, invDemand_linearDemand zero_lt_one h1,
      div_one, div_one, lt_max_iff] at hlt
    rcases hlt with hneg | hsub
    · linarith
    · exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, hsum⟩
    refine ⟨⟨h0, h1⟩, ?_⟩
    rw [invDemand_linearDemand zero_lt_one h0, invDemand_linearDemand zero_lt_one h1,
      div_one, div_one, lt_max_iff]
    exact Or.inr (by linarith)

end TwoCommodityExample

end TransportationNetwork

/-- Concrete two-cell, two-commodity transportation network with on-ramp `0` (`0 → 1`), off-ramp
`1` (`1 → 0`), external world `0`, unit linear demands, and supply `max 0 (2 - ξ)`. -/
def twoCellExampleNetwork : TransportationNetwork (Fin 2) (Fin 2) (Fin 2) where
  graph := { tail := ![0, 1], head := ![1, 0], tail_ne_head := by decide, world := 0 }
  nonempty_cells := ⟨0⟩
  nonempty_commodities := ⟨0⟩
  supply := fun _ ↦ affineSupply 2 1
  demand := fun _ _ ↦ linearDemand 1
  routing := fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  isSupplyFunction := fun _ _ ↦ isSupplyFunction_affineSupply zero_lt_two zero_le_one
  isDemandFunction := fun _ _ ↦ isDemandFunction_linearDemand_iff.mpr zero_lt_one
  isRoutingMatrix := fun _ ↦ by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro i j; by_cases h : i = 0 ∧ j = 1 <;> simp [h]
    · intro i j hij
      rw [DirectedMultigraph.mem_adjacentPairs_iff] at hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i hi
      rw [DirectedMultigraph.mem_offRamps_iff] at hi
      fin_cases i
      · simp
      · exact absurd rfl hi
    · intro i hi
      rw [DirectedMultigraph.mem_offRamps_iff] at hi
      fin_cases i
      · simp at hi
      · simp
    · intro i₀; fin_cases i₀
      · exact ⟨1, ![0, 1], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp⟩
      · exact ⟨0, ![1], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp⟩

@[simp] theorem twoCellExampleNetwork_graph_tail :
    twoCellExampleNetwork.graph.tail = ![0, 1] := by rfl
@[simp] theorem twoCellExampleNetwork_graph_head :
    twoCellExampleNetwork.graph.head = ![1, 0] := by rfl
@[simp] theorem twoCellExampleNetwork_graph_world :
    twoCellExampleNetwork.graph.world = 0 := by rfl
theorem twoCellExampleNetwork_onRamps_iff (i : Fin 2) :
    i ∈ twoCellExampleNetwork.graph.onRamps ↔ i = 0 := by
  rw [DirectedMultigraph.mem_onRamps_iff]; fin_cases i <;> decide
theorem twoCellExampleNetwork_offRamps_iff (i : Fin 2) :
    i ∈ twoCellExampleNetwork.graph.offRamps ↔ i = 1 := by
  rw [DirectedMultigraph.mem_offRamps_iff]; fin_cases i <;> decide
@[simp] theorem twoCellExampleNetwork_supply (i : Fin 2) :
    twoCellExampleNetwork.supply i = affineSupply 2 1 := by rfl
@[simp] theorem twoCellExampleNetwork_demand (i k : Fin 2) :
    twoCellExampleNetwork.demand i k = linearDemand 1 := by rfl
@[simp] theorem twoCellExampleNetwork_routing (k : Fin 2) :
    twoCellExampleNetwork.routing k =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Cell `1` of `twoCellExampleNetwork` is a non-on-ramp whose capacity region is the open right
triangle `{ζ : Fin 2 → ℝ | 0 ≤ ζ 0 ∧ 0 ≤ ζ 1 ∧ ζ 0 + ζ 1 < 1}` and is convex, and whose network
stability region is convex. -/
theorem twoCellExampleNetwork_capacityRegion_and_convex :
    (1 : Fin 2) ∉ twoCellExampleNetwork.graph.onRamps ∧
      twoCellExampleNetwork.capacityRegion 1 =
        {ζ : Fin 2 → ℝ | 0 ≤ ζ 0 ∧ 0 ≤ ζ 1 ∧ ζ 0 + ζ 1 < 1} ∧
      Convex ℝ (twoCellExampleNetwork.capacityRegion 1) ∧
      Convex ℝ twoCellExampleNetwork.stabilityRegion := by
  have hi : (1 : Fin 2) ∉ twoCellExampleNetwork.graph.onRamps := by
    rw [twoCellExampleNetwork_onRamps_iff]; decide
  refine ⟨hi,
    twoCellExampleNetwork.capacityRegion_linearDemand_one_affineSupply_two_one
      (fun _ ↦ rfl) rfl,
    twoCellExampleNetwork.convex_capacityRegion_of_concaveOn_posSet hi
      (fun _ ↦ concaveOn_linearDemand 1) (concaveOn_posSet_affineSupply 2 1),
    twoCellExampleNetwork.convex_stabilityRegion_of_concaveOn_posSet
      (fun _ _ ↦ concaveOn_linearDemand 1) (fun _ _ ↦ concaveOn_posSet_affineSupply 2 1)⟩

end Papers.arxiv_2508_17804
