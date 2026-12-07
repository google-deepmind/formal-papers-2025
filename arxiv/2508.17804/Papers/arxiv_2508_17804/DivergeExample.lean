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

public import Papers.arxiv_2508_17804.MainStability

/-!
# Analytical Diverge-Junction Example (Section IV)

Complete formalization of the two-commodity diverge junction network from Section IV of Sipione and
Como (`arXiv:2508.17804v1`, Figure 3):

* **Network specification**: `divergeNetwork` on `V = Fin 2`, `E = Fin 3` (`0` = incoming cell `1`,
  `1` = outgoing cell `2`, `2` = outgoing cell `3`), `K = Fin 2` (`0` = commodity `a`,
  `1` = commodity `b`), linear demand `d_i^{(k)}(ξ) = ξ`, affine supply `s_i(ξ) = max 0 (2 - ξ)`,
  and routing matrices `R^{(a)}_{0, 1} = R^{(a)}_{0, 2} = 1/2`, `R^{(b)}_{0, 1} = 1`.
* **Regions $\Lambda_{FF}$ and $\Lambda_B$**: `diverge_mem_stabilityRegion_iff` proves
  `divergeInflow lam_a lam_b ∈ divergeNetwork.stabilityRegion ↔ lam_a + 2 * lam_b < 2`.
  `diverge_exists_equilibrium_iff` proves that an equilibrium exists if and only if
  `lam_a + lam_b ≤ 2 ∧ lam_b ≤ 1 ∧ (lam_b < 1 ∨ lam_a = 0)`;
  `diverge_lambdaB_inadmissible_witness` exhibits
  `(lam_a, lam_b) = (1/4, 3/2)`, which lies in the paper's stated set
  `Λ_B = {λ : λ_a + λ_b ≤ 2}` (`multicommodity-stability-revised.tex:657`) yet admits no
  equilibrium because commodity `b` exits exclusively through cell `2` (capacity `≤ 1`).
* **Scenarios (i)–(iv) and benchmark points $A, B, C$**:
  - Scenario (i) (`diverge_scenario_i_freeFlowEquilibrium`, `diverge_pointA_las`): unique
    free-flow equilibrium for `lam_a + 2 * lam_b < 2`, locally asymptotically stable at
    `A = (1/2, 1/2)` with explicit `ℓ₁`-ball basin inside its region of attraction.
  - Scenario (ii) (`diverge_scenario_ii_equilibrium`, `diverge_pointB_equilibrium`,
    `diverge_scenario_ii_typo_witness`): unique equilibrium congested only on cell `2` for
    `2 < lam_a + 2 * lam_b` and `lam_a + lam_b < 2`, evaluating to `(7/5, 7/10, 1/2, 1/2, 7/10)`
    at `B = (6/5, 1/2)` and witnessing the typographical omission of `+ λ_b - 1` in the first
    coordinate of `(x^{(a)})^*` at `multicommodity-stability-revised.tex:705`.
  - Scenario (iii) (`diverge_no_scenario_iii_equilibrium`): non-existence of any equilibrium
    congested only on cell `3`.
  - Scenario (iv) (`diverge_scenario_iv_continuum`, `diverge_pointC_continuum`,
    `diverge_scenario_iv_c_bound_witness`): continuum of doubly congested equilibria on
    `lam_a + lam_b = 2` (`0 < lam_b < 1`) parameterized by `c > lam_b / (1 - lam_b)` (specifically
    `c > 1` at `C = (3/2, 1/2)`), witnessing the missing lower bound `c > lam_b / (1 - lam_b)`
    where `multicommodity-stability-revised.tex:738,761` writes `c ∈ ℝ_+`.

## Main declarations

* `Papers.arxiv_2508_17804.divergeNetwork`, `Papers.arxiv_2508_17804.divergeInflow`,
  `Papers.arxiv_2508_17804.divergeMDFN`, `Papers.arxiv_2508_17804.divergeState`.
* `Papers.arxiv_2508_17804.diverge_mem_stabilityRegion_iff`,
  `Papers.arxiv_2508_17804.diverge_exists_equilibrium_iff`,
  `Papers.arxiv_2508_17804.diverge_lambdaB_inadmissible_witness`.
* `Papers.arxiv_2508_17804.diverge_scenario_i_freeFlowEquilibrium`,
  `Papers.arxiv_2508_17804.diverge_scenario_ii_equilibrium`,
  `Papers.arxiv_2508_17804.diverge_no_scenario_iii_equilibrium`,
  `Papers.arxiv_2508_17804.diverge_scenario_iv_continuum`.
* `Papers.arxiv_2508_17804.diverge_pointA_las`,
  `Papers.arxiv_2508_17804.diverge_pointB_equilibrium`,
  `Papers.arxiv_2508_17804.diverge_pointC_continuum`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`), Section IV.
-/

public section

open Filter Function Metric Set Topology
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

section DivergeJunction

/-! ### 1. Diverge junction network definition and basic properties -/

/-- Routing matrix for commodity `a` (`0 : Fin 2`): `R^{(a)}_{0, 1} = R^{(a)}_{0, 2} = 1/2`. -/
noncomputable def divergeRoutingA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ (j = 1 ∨ j = 2) then 1 / 2 else 0

/-- Routing matrix for commodity `b` (`1 : Fin 2`): `R^{(b)}_{0, 1} = 1`. -/
noncomputable def divergeRoutingB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then 1 else 0

theorem divergeRoutingA_apply (i j : Fin 3) :
    divergeRoutingA i j = if i = 0 ∧ (j = 1 ∨ j = 2) then 1 / 2 else 0 := by rfl

theorem divergeRoutingB_apply (i j : Fin 3) :
    divergeRoutingB i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Directed multigraph of the diverge junction (`V = Fin 2`, `E = Fin 3`, `world = 1`): cell `0`
enters junction `0` from `world = 1`, while cells `1` and `2` exit junction `0` to `world = 1`. -/
def divergeGraph : DirectedMultigraph (Fin 2) (Fin 3) where
  tail := ![1, 0, 0]
  head := ![0, 1, 1]
  tail_ne_head := by decide
  world := 1

@[simp] theorem divergeGraph_tail : divergeGraph.tail = ![1, 0, 0] := by rfl

@[simp] theorem divergeGraph_head : divergeGraph.head = ![0, 1, 1] := by rfl

@[simp] theorem divergeGraph_world : divergeGraph.world = 1 := by rfl

theorem divergeGraph_onRamps_iff (i : Fin 3) : i ∈ divergeGraph.onRamps ↔ i = 0 := by
  rw [DirectedMultigraph.mem_onRamps_iff]
  fin_cases i <;> decide

theorem divergeGraph_offRamps_iff (i : Fin 3) :
    i ∈ divergeGraph.offRamps ↔ i = 1 ∨ i = 2 := by
  rw [DirectedMultigraph.mem_offRamps_iff]
  fin_cases i <;> decide

private lemma isRoutingMatrix_divergeRoutingA : IsRoutingMatrix divergeGraph divergeRoutingA := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    rw [divergeRoutingA_apply]; split_ifs <;> norm_num
  · intro i j hij
    rw [DirectedMultigraph.mem_adjacentPairs_iff] at hij
    fin_cases i <;> fin_cases j <;> simp [divergeRoutingA_apply, divergeGraph] at hij ⊢
  · intro i hi
    rw [divergeGraph_offRamps_iff] at hi
    fin_cases i
    · simp [divergeRoutingA_apply, Fin.sum_univ_three]; norm_num
    · simp at hi
    · simp at hi
  · intro i hi
    rw [divergeGraph_offRamps_iff] at hi
    fin_cases i
    · simp at hi
    · simp [divergeRoutingA_apply]
    · simp [divergeRoutingA_apply]
  · intro i₀
    fin_cases i₀
    · exact ⟨1, ![0, 1], rfl, by rw [divergeGraph_offRamps_iff]; decide,
        by simp [divergeRoutingA_apply]⟩
    · exact ⟨0, ![1], rfl, by rw [divergeGraph_offRamps_iff]; decide, by simp⟩
    · exact ⟨0, ![2], rfl, by rw [divergeGraph_offRamps_iff]; decide, by simp⟩

private lemma isRoutingMatrix_divergeRoutingB : IsRoutingMatrix divergeGraph divergeRoutingB := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    rw [divergeRoutingB_apply]; split_ifs <;> norm_num
  · intro i j hij
    rw [DirectedMultigraph.mem_adjacentPairs_iff] at hij
    fin_cases i <;> fin_cases j <;> simp [divergeRoutingB_apply, divergeGraph] at hij ⊢
  · intro i hi
    rw [divergeGraph_offRamps_iff] at hi
    fin_cases i <;> simp [divergeRoutingB_apply] at hi ⊢
  · intro i hi
    rw [divergeGraph_offRamps_iff] at hi
    fin_cases i <;> simp [divergeRoutingB_apply] at hi ⊢
  · intro i₀
    fin_cases i₀
    · exact ⟨1, ![0, 1], rfl, by rw [divergeGraph_offRamps_iff]; decide,
        by simp [divergeRoutingB_apply]⟩
    · exact ⟨0, ![1], rfl, by rw [divergeGraph_offRamps_iff]; decide, by simp⟩
    · exact ⟨0, ![2], rfl, by rw [divergeGraph_offRamps_iff]; decide, by simp⟩

/-- The two-commodity diverge junction transportation network of Section IV (Figure 3):
`s_i(ξ) = max 0 (2 - ξ)`, `d_i^{(k)}(ξ) = ξ`, `R^{(a)}_{0,1} = R^{(a)}_{0,2} = 1/2`, and
`R^{(b)}_{0,1} = 1`. -/
noncomputable def divergeNetwork : TransportationNetwork (Fin 2) (Fin 3) (Fin 2) where
  graph := divergeGraph
  nonempty_cells := ⟨0⟩
  nonempty_commodities := ⟨0⟩
  supply := fun _ ↦ affineSupply 2 1
  demand := fun _ _ ↦ linearDemand 1
  routing := fun k ↦ if k = 0 then divergeRoutingA else divergeRoutingB
  isSupplyFunction := fun _ _ ↦ isSupplyFunction_affineSupply (by norm_num) zero_le_one
  isDemandFunction := fun _ _ ↦ isDemandFunction_linearDemand_iff.mpr zero_lt_one
  isRoutingMatrix := fun k ↦ by
    fin_cases k
    · simpa using isRoutingMatrix_divergeRoutingA
    · simpa using isRoutingMatrix_divergeRoutingB

@[simp] theorem divergeNetwork_graph : divergeNetwork.graph = divergeGraph := by rfl

theorem divergeNetwork_demand (i : Fin 3) (k : Fin 2) (ξ : ℝ) :
    divergeNetwork.demand i k ξ = ξ := by
  rw [show divergeNetwork.demand i k ξ = linearDemand 1 ξ from rfl, linearDemand_def]; ring

theorem divergeNetwork_supply (i : Fin 3) (ξ : ℝ) :
    divergeNetwork.supply i ξ = max 0 (2 - ξ) := by
  rw [show divergeNetwork.supply i ξ = affineSupply 2 1 ξ from rfl, affineSupply_def]; ring_nf

@[simp] theorem divergeNetwork_routing_zero : divergeNetwork.routing 0 = divergeRoutingA := by rfl

@[simp] theorem divergeNetwork_routing_one : divergeNetwork.routing 1 = divergeRoutingB := by rfl

theorem divergeNetwork_onRamps_iff (i : Fin 3) :
    i ∈ divergeNetwork.graph.onRamps ↔ i = 0 :=
  divergeGraph_onRamps_iff i

theorem divergeNetwork_offRamps_iff (i : Fin 3) :
    i ∈ divergeNetwork.graph.offRamps ↔ i = 1 ∨ i = 2 :=
  divergeGraph_offRamps_iff i

/-- Exogenous inflow vector `(λ_a, λ_b)` entering incoming cell `0` (`1` in 1-based indexing). -/
def divergeInflow (lam_a lam_b : ℝ) : Fin 3 × Fin 2 → ℝ :=
  fun p ↦ if p = (0, 0) then lam_a else if p = (0, 1) then lam_b else 0

theorem divergeInflow_def (lam_a lam_b : ℝ) (p : Fin 3 × Fin 2) :
    divergeInflow lam_a lam_b p =
      if p = (0, 0) then lam_a else if p = (0, 1) then lam_b else 0 := by rfl

theorem isExogenousInflow_divergeInflow {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b) :
    divergeNetwork.IsExogenousInflow (divergeInflow lam_a lam_b) := by
  rw [TransportationNetwork.isExogenousInflow_iff]
  refine ⟨fun p ↦ ?_, fun i hi k ↦ ?_⟩
  · dsimp [divergeInflow]; split_ifs <;> linarith
  · rw [divergeNetwork_onRamps_iff] at hi
    fin_cases i
    · exact absurd rfl hi
    · simp [divergeInflow]
    · simp [divergeInflow]

/-- The non-FIFO multi-commodity dynamical flow network on `divergeNetwork` with inflow
`(lam_a, lam_b)`. -/
noncomputable def divergeMDFN {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b) :
    DynamicalFlowNetwork divergeNetwork :=
  divergeNetwork.nonFifoNetwork (isExogenousInflow_divergeInflow ha hb)
    fun _ _ ↦ isLocallyLipschitzOnIci_linearDemand zero_le_one

@[simp] theorem divergeMDFN_inflow {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b) :
    (divergeMDFN ha hb).inflow = divergeInflow lam_a lam_b :=
  divergeNetwork.nonFifoNetwork_inflow _ _

@[simp] theorem divergeMDFN_flow {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b) :
    (divergeMDFN ha hb).flow = divergeNetwork.nonFifoFlow :=
  divergeNetwork.nonFifoNetwork_flow _ _

/-- State array `(x_1^{(a)}, x_2^{(a)}, x_3^{(a)}, x_1^{(b)}, x_2^{(b)}, x_3^{(b)})` on
`Fin 3 × Fin 2`. -/
def divergeState (xa1 xa2 xa3 xb1 xb2 xb3 : ℝ) : Fin 3 × Fin 2 → ℝ := fun p ↦
  match p.1, p.2 with
  | 0, 0 => xa1
  | 1, 0 => xa2
  | 2, 0 => xa3
  | 0, 1 => xb1
  | 1, 1 => xb2
  | 2, 1 => xb3

@[simp] lemma divergeState_00 (xa1 xa2 xa3 xb1 xb2 xb3 : ℝ) :
    divergeState xa1 xa2 xa3 xb1 xb2 xb3 (0, 0) = xa1 := by rfl
@[simp] lemma divergeState_10 (xa1 xa2 xa3 xb1 xb2 xb3 : ℝ) :
    divergeState xa1 xa2 xa3 xb1 xb2 xb3 (1, 0) = xa2 := by rfl
@[simp] lemma divergeState_20 (xa1 xa2 xa3 xb1 xb2 xb3 : ℝ) :
    divergeState xa1 xa2 xa3 xb1 xb2 xb3 (2, 0) = xa3 := by rfl
@[simp] lemma divergeState_01 (xa1 xa2 xa3 xb1 xb2 xb3 : ℝ) :
    divergeState xa1 xa2 xa3 xb1 xb2 xb3 (0, 1) = xb1 := by rfl
@[simp] lemma divergeState_11 (xa1 xa2 xa3 xb1 xb2 xb3 : ℝ) :
    divergeState xa1 xa2 xa3 xb1 xb2 xb3 (1, 1) = xb2 := by rfl
@[simp] lemma divergeState_21 (xa1 xa2 xa3 xb1 xb2 xb3 : ℝ) :
    divergeState xa1 xa2 xa3 xb1 xb2 xb3 (2, 1) = xb3 := by rfl

lemma divergeState_mem_stateSpace_iff {xa1 xa2 xa3 xb1 xb2 xb3 : ℝ} :
    divergeState xa1 xa2 xa3 xb1 xb2 xb3 ∈ divergeNetwork.stateSpace ↔
      0 ≤ xa1 ∧ 0 ≤ xa2 ∧ 0 ≤ xa3 ∧ 0 ≤ xb1 ∧ 0 ≤ xb2 ∧ 0 ≤ xb3 := by
  constructor
  · intro h
    exact ⟨h (0, 0), h (1, 0), h (2, 0), h (0, 1), h (1, 1), h (2, 1)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> assumption

/-! ### 2. Transported flows, stability region `Λ_FF`, and admissibility region `Λ_B` -/

/-- Exact transported flow `(1 - (R^{(k)})ᵀ)⁻¹ λ^{(k)}` for commodities `a` and `b`. -/
theorem diverge_transportedFlow (lam_a lam_b : ℝ) :
    (∀ i : Fin 3, divergeNetwork.transportedFlow (divergeInflow lam_a lam_b) 0 i =
      if i = 0 then lam_a else lam_a / 2) ∧
    (∀ i : Fin 3, divergeNetwork.transportedFlow (divergeInflow lam_a lam_b) 1 i =
      if i = 2 then 0 else lam_b) := by
  constructor
  · have hmul :
        (1 - (divergeNetwork.routing 0)ᵀ) *ᵥ
          (fun i : Fin 3 ↦ if i = 0 then lam_a else lam_a / 2) =
          fun i : Fin 3 ↦ divergeInflow lam_a lam_b (i, 0) := by
      ext i
      rw [divergeNetwork_routing_zero]
      fin_cases i <;>
        simp [divergeRoutingA_apply, divergeInflow, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring
    have heq := (divergeNetwork.transportedFlow_eq_of_one_sub_transpose_mulVec
      (divergeInflow lam_a lam_b) 0 _).mp hmul
    intro i; exact (congr_fun heq i).symm
  · have hmul :
        (1 - (divergeNetwork.routing 1)ᵀ) *ᵥ
          (fun i : Fin 3 ↦ if i = 2 then 0 else lam_b) =
          fun i : Fin 3 ↦ divergeInflow lam_a lam_b (i, 1) := by
      ext i
      rw [divergeNetwork_routing_one]
      fin_cases i <;>
        simp [divergeRoutingB_apply, divergeInflow, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    have heq := (divergeNetwork.transportedFlow_eq_of_one_sub_transpose_mulVec
      (divergeInflow lam_a lam_b) 1 _).mp hmul
    intro i; exact (congr_fun heq i).symm

/-- **Stability region $\Lambda_{FF}$ (Eq. (9) / Section IV)**:
`divergeInflow lam_a lam_b ∈ divergeNetwork.stabilityRegion ↔ lam_a + 2 * lam_b < 2`. -/
theorem diverge_mem_stabilityRegion_iff {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b) :
    divergeInflow lam_a lam_b ∈ divergeNetwork.stabilityRegion ↔ lam_a + 2 * lam_b < 2 := by
  obtain ⟨htfa, htfb⟩ := diverge_transportedFlow lam_a lam_b
  have hinv_eq : ∀ (i : Fin 3) (k : Fin 2) {ζ : ℝ} (hζ : 0 ≤ ζ),
      invDemand (divergeNetwork.demand i k) ζ = ζ := by
    intro i k ζ hζ
    have hd : divergeNetwork.demand i k ζ = ζ := divergeNetwork_demand i k ζ
    rw [← hd, invDemand_apply_of_nonneg (divergeNetwork.isDemandFunction i k) hζ, hd]
  have htfa_nn : ∀ i : Fin 3, 0 ≤ divergeNetwork.transportedFlow (divergeInflow lam_a lam_b) 0 i :=
    fun i ↦ by rw [htfa i]; split_ifs <;> linarith
  have htfb_nn : ∀ i : Fin 3, 0 ≤ divergeNetwork.transportedFlow (divergeInflow lam_a lam_b) 1 i :=
    fun i ↦ by rw [htfb i]; split_ifs <;> linarith
  constructor
  · intro hstab
    have h1_not_on : (1 : Fin 3) ∉ divergeNetwork.graph.onRamps := by
      rw [divergeNetwork_onRamps_iff]; decide
    have hcap1 := (TransportationNetwork.mem_capacityRegion_iff.mp
      ((TransportationNetwork.mem_stabilityRegion_iff.mp hstab).2.2 1 h1_not_on)).2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hinv_eq 1 0 (htfa_nn 1),
      hinv_eq 1 1 (htfb_nn 1)] at hcap1
    simp only [htfa 1, htfb 1, divergeNetwork_supply, one_ne_zero, Fin.reduceEq,
      ↓reduceIte] at hcap1
    rcases lt_max_iff.mp hcap1 with hlt | hlt <;> linarith
  · intro hlt
    refine TransportationNetwork.mem_stabilityRegion_iff.mpr
      ⟨isExogenousInflow_divergeInflow ha hb, fun i k ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases k
      · exact ⟨_, htfa_nn i, divergeNetwork_demand i 0 _⟩
      · exact ⟨_, htfb_nn i, divergeNetwork_demand i 1 _⟩
    · rw [TransportationNetwork.mem_capacityRegion_iff]
      refine ⟨fun k ↦ ?_, ?_⟩
      · fin_cases k
        · exact ⟨_, htfa_nn i, divergeNetwork_demand i 0 _⟩
        · exact ⟨_, htfb_nn i, divergeNetwork_demand i 1 _⟩
      · rw [Fin.sum_univ_two, Fin.sum_univ_two, hinv_eq i 0 (htfa_nn i),
          hinv_eq i 1 (htfb_nn i), divergeNetwork_supply]
        rw [divergeNetwork_onRamps_iff] at hi
        fin_cases i
        · exact absurd rfl hi
        · simp only [Fin.mk_one, htfa 1, htfb 1, one_ne_zero, Fin.reduceEq, ↓reduceIte]
          exact lt_max_of_lt_right (by linarith)
        · simp only [Fin.reduceFinMk, htfa 2, htfb 2, Fin.reduceEq, ↓reduceIte, add_zero]
          exact lt_max_of_lt_right (by linarith)

/-- Explicit evaluation of `nonFifoScale` on cells `1` and `2` of `divergeNetwork`. -/
private lemma diverge_nonFifoScale_cells (x : Fin 3 × Fin 2 → ℝ) :
    divergeNetwork.nonFifoScale x 1 =
      (if (1 / 2) * x (0, 0) + x (0, 1) ≤ 0 then 1
       else min 1 (max 0 (2 - (x (1, 0) + x (1, 1))) / ((1 / 2) * x (0, 0) + x (0, 1)))) ∧
    divergeNetwork.nonFifoScale x 2 =
      (if (1 / 2) * x (0, 0) ≤ 0 then 1
       else min 1 (max 0 (2 - (x (2, 0) + x (2, 1))) / ((1 / 2) * x (0, 0)))) := by
  have hdin1 : divergeNetwork.desiredInflow x 1 = (1 / 2) * x (0, 0) + x (0, 1) := by
    rw [TransportationNetwork.desiredInflow_def, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [divergeNetwork_routing_zero, divergeNetwork_routing_one, divergeRoutingA_apply,
      divergeRoutingB_apply, divergeNetwork_demand]
  have hdin2 : divergeNetwork.desiredInflow x 2 = (1 / 2) * x (0, 0) := by
    rw [TransportationNetwork.desiredInflow_def, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [divergeNetwork_routing_zero, divergeNetwork_routing_one, divergeRoutingA_apply,
      divergeRoutingB_apply, divergeNetwork_demand]
  constructor
  · rw [TransportationNetwork.nonFifoScale_def]
    simp only [hdin1, Fin.sum_univ_two, divergeNetwork_supply]
  · rw [TransportationNetwork.nonFifoScale_def]
    simp only [hdin2, Fin.sum_univ_two, divergeNetwork_supply]

/-- Explicit coordinate-by-coordinate equations for `(divergeMDFN ha hb).vectorField x = 0` on
`x ∈ divergeNetwork.stateSpace`. -/
lemma diverge_isEquilibrium_iff {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b)
    {x : Fin 3 × Fin 2 → ℝ} (hx : x ∈ divergeNetwork.stateSpace) :
    (divergeMDFN ha hb).IsEquilibrium x ↔
      lam_a - (1 / 2) * x (0, 0) * divergeNetwork.nonFifoScale x 1 -
        (1 / 2) * x (0, 0) * divergeNetwork.nonFifoScale x 2 = 0 ∧
      lam_b - x (0, 1) * divergeNetwork.nonFifoScale x 1 = 0 ∧
      (1 / 2) * x (0, 0) * divergeNetwork.nonFifoScale x 1 - x (1, 0) = 0 ∧
      x (0, 1) * divergeNetwork.nonFifoScale x 1 - x (1, 1) = 0 ∧
      (1 / 2) * x (0, 0) * divergeNetwork.nonFifoScale x 2 - x (2, 0) = 0 ∧
      x (2, 1) = 0 := by
  let N := divergeMDFN ha hb
  have hvf : ∀ (i : Fin 3) (k : Fin 2), N.vectorField x (i, k) =
      divergeInflow lam_a lam_b (i, k) +
        (∑ j : Fin 3, divergeNetwork.nonFifoFlow x j i k) -
        (if i = 0 then ∑ j : Fin 3, divergeNetwork.nonFifoFlow x 0 j k else x (i, k)) := by
    intro i k
    rw [DynamicalFlowNetwork.vectorField_def]
    simp only [N, divergeMDFN_inflow, divergeMDFN_flow]
    congr 1
    fin_cases i
    · simp only [Fin.zero_eta]
      have hoff : (0 : Fin 3) ∉ divergeNetwork.graph.offRamps := by
        rw [divergeNetwork_offRamps_iff]; decide
      rw [(divergeMDFN ha hb).outflow_of_notMem_offRamps x hoff, divergeMDFN_flow]; simp
    · simp only [Fin.mk_one]
      have hoff : (1 : Fin 3) ∈ divergeNetwork.graph.offRamps := by
        rw [divergeNetwork_offRamps_iff]; decide
      rw [(divergeMDFN ha hb).outflow_of_mem_offRamps x hoff, divergeNetwork_demand]; simp
    · simp only [Fin.reduceFinMk]
      have hoff : (2 : Fin 3) ∈ divergeNetwork.graph.offRamps := by
        rw [divergeNetwork_offRamps_iff]; decide
      rw [(divergeMDFN ha hb).outflow_of_mem_offRamps x hoff, divergeNetwork_demand]; simp
  rw [N.isEquilibrium_iff_vectorField_eq_zero]
  simp only [hx, true_and, funext_iff]
  constructor
  · intro h0
    have h00 := h0 (0, 0)
    have h01 := h0 (0, 1)
    have h10 := h0 (1, 0)
    have h11 := h0 (1, 1)
    have h20 := h0 (2, 0)
    have h21 := h0 (2, 1)
    rw [hvf] at h00 h01 h10 h11 h20 h21
    simp only [Fin.sum_univ_three, TransportationNetwork.nonFifoFlow_def,
      divergeNetwork_routing_zero, divergeNetwork_routing_one, divergeRoutingA_apply,
      divergeRoutingB_apply, divergeNetwork_demand, divergeInflow, ↓reduceIte, one_ne_zero,
      Fin.reduceEq, Prod.mk.injEq, and_self, and_false, or_self, or_true, or_false, true_and,
      false_and, zero_mul, one_mul, add_zero, zero_add, Pi.zero_apply] at h00 h01 h10 h11 h20 h21
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨e00, e01, e10, e11, e20, e21⟩ ⟨i, k⟩
    rw [hvf]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three,
        TransportationNetwork.nonFifoFlow_def, divergeNetwork_routing_zero,
        divergeNetwork_routing_one, divergeRoutingA_apply, divergeRoutingB_apply,
        divergeNetwork_demand, divergeInflow, ↓reduceIte, one_ne_zero, Fin.reduceEq, Prod.mk.injEq,
        and_self, and_false, or_self, or_true, or_false, true_and, false_and, zero_mul, one_mul,
        add_zero, zero_add, Pi.zero_apply] <;>
      linarith

/-- **Necessary equilibrium bounds on `divergeNetwork`**: at any equilibrium `x` of `divergeMDFN`,
`x_3^{(b)} = 0`, `x_2^{(b)} = λ_b`, `x_2^{(a)} + x_3^{(a)} = λ_a`, `λ_b ≤ 1`, and
`λ_a + λ_b ≤ 2`. -/
theorem diverge_equilibrium_bounds {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b)
    {x : Fin 3 × Fin 2 → ℝ} (heq : (divergeMDFN ha hb).IsEquilibrium x) :
    x (2, 1) = 0 ∧ x (1, 1) = lam_b ∧ x (1, 0) + x (2, 0) = lam_a ∧
      lam_b ≤ 1 ∧ lam_a + lam_b ≤ 2 := by
  have hx : x ∈ divergeNetwork.stateSpace := ((divergeMDFN ha hb).isEquilibrium_def x).mp heq |>.1
  obtain ⟨e00, e01, e10, e11, e20, e21⟩ := (diverge_isEquilibrium_iff ha hb hx).mp heq
  have h1_not_on : (1 : Fin 3) ∉ divergeNetwork.graph.onRamps := by
    rw [divergeNetwork_onRamps_iff]; decide
  have h2_not_on : (2 : Fin 3) ∉ divergeNetwork.graph.onRamps := by
    rw [divergeNetwork_onRamps_iff]; decide
  have hsup1 : x (1, 0) + x (1, 1) ≤ max 0 (2 - (x (1, 0) + x (1, 1))) := by
    have hsc : ∑ k : Fin 2, ∑ j : Fin 3, divergeNetwork.nonFifoFlow x j 1 k ≤
        divergeNetwork.supply 1 (∑ k : Fin 2, x (1, k)) := by
      simpa [divergeMDFN_flow] using (divergeMDFN ha hb).supply_constraint x hx 1 h1_not_on
    rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_two] at hsc
    simp only [TransportationNetwork.nonFifoFlow_def, divergeNetwork_routing_zero,
      divergeNetwork_routing_one, divergeRoutingA_apply, divergeRoutingB_apply,
      divergeNetwork_demand, divergeNetwork_supply, ↓reduceIte, one_ne_zero, Fin.reduceEq,
      false_and, true_and, or_false] at hsc
    linarith
  have hsup2 : x (2, 0) + x (2, 1) ≤ max 0 (2 - (x (2, 0) + x (2, 1))) := by
    have hsc : ∑ k : Fin 2, ∑ j : Fin 3, divergeNetwork.nonFifoFlow x j 2 k ≤
        divergeNetwork.supply 2 (∑ k : Fin 2, x (2, k)) := by
      simpa [divergeMDFN_flow] using (divergeMDFN ha hb).supply_constraint x hx 2 h2_not_on
    rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_two] at hsc
    simp only [TransportationNetwork.nonFifoFlow_def, divergeNetwork_routing_zero,
      divergeNetwork_routing_one, divergeRoutingA_apply, divergeRoutingB_apply,
      divergeNetwork_demand, divergeNetwork_supply, ↓reduceIte, one_ne_zero, Fin.reduceEq,
      false_and, true_and, or_true] at hsc
    linarith
  have hx1_sum : x (1, 0) + x (1, 1) ≤ 1 := by
    have hnn : 0 ≤ x (1, 0) + x (1, 1) := add_nonneg (hx (1, 0)) (hx (1, 1))
    rcases le_max_iff.mp hsup1 with h0 | h2 <;> linarith
  have hx2_sum : x (2, 0) + x (2, 1) ≤ 1 := by
    have hnn : 0 ≤ x (2, 0) + x (2, 1) := add_nonneg (hx (2, 0)) (hx (2, 1))
    rcases le_max_iff.mp hsup2 with h0 | h2 <;> linarith
  have hx10_nn : 0 ≤ x (1, 0) := hx (1, 0)
  refine ⟨e21, by linarith, by linarith, by linarith, by linarith⟩

/-- **Admissibility-bound witness for `Λ_B` (Section IV)**: the inflow pair
`(λ_a, λ_b) = (1/4, 3/2)` satisfies `0 ≤ λ_a`, `0 ≤ λ_b`, and `λ_a + λ_b = 7/4 ≤ 2` (so it lies
in the paper's stated set `Λ_B = {λ : λ_a + λ_b ≤ 2}`), yet no equilibrium exists because
`λ_b > 1`. -/
theorem diverge_lambdaB_inadmissible_witness :
    (0 : ℝ) ≤ 1 / 4 ∧ (0 : ℝ) ≤ 3 / 2 ∧ (1 / 4 : ℝ) + 3 / 2 ≤ 2 ∧
      ¬ ∃ x, (divergeMDFN (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)).IsEquilibrium x := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨x, heq⟩
  obtain ⟨_, _, _, hlb, _⟩ := diverge_equilibrium_bounds _ _ heq
  norm_num at hlb

/-! ### 3. Scenarios (i)–(iv) and benchmark points $A, B, C$ -/

/-- **Scenario (i) — Free-flow equilibrium**: for `0 ≤ lam_a`, `0 ≤ lam_b`, and
`lam_a + 2 * lam_b < 2` (`λ ∈ Λ_{FF}`), `divergeState lam_a (lam_a / 2) (lam_a / 2) lam_b lam_b 0`
is the unique free-flow equilibrium of `divergeMDFN`. -/
theorem diverge_scenario_i_freeFlowEquilibrium {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b)
    (hff : lam_a + 2 * lam_b < 2) :
    divergeState lam_a (lam_a / 2) (lam_a / 2) lam_b lam_b 0 ∈ divergeNetwork.freeFlowRegion ∧
      (divergeMDFN ha hb).IsEquilibrium
        (divergeState lam_a (lam_a / 2) (lam_a / 2) lam_b lam_b 0) ∧
      divergeNetwork.freeFlowEquilibrium (divergeInflow lam_a lam_b) =
        divergeState lam_a (lam_a / 2) (lam_a / 2) lam_b lam_b 0 := by
  let xStar := divergeState lam_a (lam_a / 2) (lam_a / 2) lam_b lam_b 0
  have hx_ss : xStar ∈ divergeNetwork.stateSpace :=
    divergeState_mem_stateSpace_iff.mpr ⟨ha, by linarith, by linarith, hb, hb, le_rfl⟩
  have hsc := diverge_nonFifoScale_cells xStar
  have hsc1 : divergeNetwork.nonFifoScale xStar 1 = 1 := by
    rw [hsc.1]
    split_ifs with h0
    · rfl
    · simp only [xStar, divergeState_00, divergeState_10, divergeState_01, divergeState_11] at h0 ⊢
      refine min_eq_left ((one_le_div (lt_of_not_ge h0)).mpr ?_)
      exact le_max_of_le_right (by linarith)
  have hsc2 : divergeNetwork.nonFifoScale xStar 2 = 1 := by
    rw [hsc.2]
    split_ifs with h0
    · rfl
    · simp only [xStar, divergeState_00, divergeState_20, divergeState_21] at h0 ⊢
      refine min_eq_left ((one_le_div (lt_of_not_ge h0)).mpr ?_)
      exact le_max_of_le_right (by linarith)
  have heq : (divergeMDFN ha hb).IsEquilibrium xStar := by
    rw [diverge_isEquilibrium_iff ha hb hx_ss]
    simp only [xStar, divergeState_00, divergeState_10, divergeState_20, divergeState_01,
      divergeState_11, divergeState_21, hsc1, hsc2, mul_one]
    refine ⟨by ring, by ring, by ring, by ring, by ring, trivial⟩
  have hx_ff : xStar ∈ divergeNetwork.freeFlowRegion := by
    rw [TransportationNetwork.mem_freeFlowRegion_iff]
    refine ⟨hx_ss, fun i hi ↦ ?_⟩
    rw [divergeNetwork_onRamps_iff] at hi
    fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, Fin.sum_univ_two, Fin.sum_univ_three, divergeNetwork_routing_zero,
        divergeNetwork_routing_one, divergeRoutingA_apply, divergeRoutingB_apply,
        divergeNetwork_demand, divergeNetwork_supply, xStar, divergeState_00, divergeState_10,
        divergeState_20, divergeState_01, divergeState_11, divergeState_21, one_mul, zero_mul,
        add_zero, one_ne_zero, Fin.reduceEq, false_and, true_and, or_false, ↓reduceIte]
      exact lt_max_of_lt_right (by linarith)
    · simp only [Fin.reduceFinMk, Fin.sum_univ_two, Fin.sum_univ_three, divergeNetwork_routing_zero,
        divergeNetwork_routing_one, divergeRoutingA_apply, divergeRoutingB_apply,
        divergeNetwork_demand, divergeNetwork_supply, xStar, divergeState_00, divergeState_10,
        divergeState_20, divergeState_01, divergeState_11, divergeState_21, zero_mul,
        add_zero, one_ne_zero, Fin.reduceEq, false_and, true_and, or_true, ↓reduceIte]
      exact lt_max_of_lt_right (by linarith)
  exact ⟨hx_ff, heq, by
    simpa only [divergeMDFN_inflow] using
      ((divergeMDFN ha hb).eq_freeFlowEquilibrium hx_ff heq).symm⟩

/-- **Scenario (ii) — Congestion only on cell 2 (`multicommodity-stability-revised.tex:684–713`)**:
for `0 ≤ lam_a`, `0 ≤ lam_b`, `lam_b < 1`, `2 < lam_a + 2 * lam_b`, and `lam_a + lam_b < 2`
(`λ ∈ int(Λ_B) \ Λ_{FF}`),
`x^* = divergeState (2*(λ_a+λ_b-1)) (1-λ_b) (λ_a+λ_b-1) (λ_b*(λ_a+λ_b-1)/(1-λ_b)) λ_b 0`
is the unique equilibrium of `divergeMDFN`, with cell `2` congested (`0 < nonFifoScale x^* 1 < 1`)
and cell `3` in free flow (`nonFifoScale x^* 2 = 1`). -/
theorem diverge_scenario_ii_equilibrium {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b)
    (hlb : lam_b < 1) (hout : 2 < lam_a + 2 * lam_b) (hinB : lam_a + lam_b < 2) :
    (divergeMDFN ha hb).IsEquilibrium
        (divergeState (2 * (lam_a + lam_b - 1)) (1 - lam_b) (lam_a + lam_b - 1)
          (lam_b * (lam_a + lam_b - 1) / (1 - lam_b)) lam_b 0) ∧
      0 < divergeNetwork.nonFifoScale
        (divergeState (2 * (lam_a + lam_b - 1)) (1 - lam_b) (lam_a + lam_b - 1)
          (lam_b * (lam_a + lam_b - 1) / (1 - lam_b)) lam_b 0) 1 ∧
      divergeNetwork.nonFifoScale
        (divergeState (2 * (lam_a + lam_b - 1)) (1 - lam_b) (lam_a + lam_b - 1)
          (lam_b * (lam_a + lam_b - 1) / (1 - lam_b)) lam_b 0) 1 < 1 ∧
      divergeNetwork.nonFifoScale
        (divergeState (2 * (lam_a + lam_b - 1)) (1 - lam_b) (lam_a + lam_b - 1)
          (lam_b * (lam_a + lam_b - 1) / (1 - lam_b)) lam_b 0) 2 = 1 ∧
      ∀ y, (divergeMDFN ha hb).IsEquilibrium y →
        y = divergeState (2 * (lam_a + lam_b - 1)) (1 - lam_b) (lam_a + lam_b - 1)
          (lam_b * (lam_a + lam_b - 1) / (1 - lam_b)) lam_b 0 := by
  let s := lam_a + lam_b - 1
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have h1mb_pos : 0 < 1 - lam_b := by linarith
  let xStar := divergeState (2 * s) (1 - lam_b) s (lam_b * s / (1 - lam_b)) lam_b 0
  have hx_ss : xStar ∈ divergeNetwork.stateSpace :=
    divergeState_mem_stateSpace_iff.mpr
      ⟨by positivity, h1mb_pos.le, hs_pos.le, by positivity, hb, le_rfl⟩
  have hsc := diverge_nonFifoScale_cells xStar
  have hden1 : (1 / 2) * (2 * s) + lam_b * s / (1 - lam_b) = s / (1 - lam_b) := by
    field_simp [h1mb_pos.ne']; ring
  have hden1_pos : 0 < s / (1 - lam_b) := by positivity
  have hnum1 : max 0 (2 - ((1 - lam_b) + lam_b)) = 1 := by
    rw [show 2 - ((1 - lam_b) + lam_b) = (1 : ℝ) by ring, max_eq_right zero_le_one]
  have hsc1 : divergeNetwork.nonFifoScale xStar 1 = (1 - lam_b) / s := by
    rw [hsc.1]
    simp only [xStar, divergeState_00, divergeState_10, divergeState_01, divergeState_11,
      hden1, hnum1]
    rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr hden1_pos))]
    have hlt1 : 1 / (s / (1 - lam_b)) < 1 := by
      rw [div_lt_one hden1_pos, one_lt_div h1mb_pos]
      dsimp [s]; linarith
    rw [min_eq_right hlt1.le]
    field_simp [hs_pos.ne', h1mb_pos.ne']
  have hsc2 : divergeNetwork.nonFifoScale xStar 2 = 1 := by
    rw [hsc.2]
    split_ifs with h0
    · rfl
    · simp only [xStar, divergeState_00, divergeState_20, divergeState_21] at h0 ⊢
      refine min_eq_left ((one_le_div (lt_of_not_ge h0)).mpr ?_)
      exact le_max_of_le_right (by dsimp [s]; linarith)
  have heq : (divergeMDFN ha hb).IsEquilibrium xStar := by
    rw [diverge_isEquilibrium_iff ha hb hx_ss]
    simp only [xStar, divergeState_00, divergeState_10, divergeState_20, divergeState_01,
      divergeState_11, divergeState_21, hsc1, hsc2, mul_one]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · field_simp [hs_ne]; dsimp [s]; ring
    · field_simp [h1mb_pos.ne', hs_ne]; ring
    · field_simp [hs_ne]; ring
    · field_simp [h1mb_pos.ne', hs_ne]; ring
    · ring
  refine ⟨heq, ?_, ?_, hsc2, ?_⟩
  · rw [hsc1]; positivity
  · rw [hsc1, div_lt_one hs_pos]; dsimp [s]; linarith
  · intro y hy
    have hy_ss : y ∈ divergeNetwork.stateSpace :=
      ((divergeMDFN ha hb).isEquilibrium_def y).mp hy |>.1
    obtain ⟨_, e01, e10, e11, e20, _⟩ := (diverge_isEquilibrium_iff ha hb hy_ss).mp hy
    obtain ⟨hy21, hy11, hy_sum, _, _⟩ := diverge_equilibrium_bounds ha hb hy
    have hysc := diverge_nonFifoScale_cells y
    have hcong1 : divergeNetwork.nonFifoScale y 1 < 1 → y (1, 0) + y (1, 1) = 1 := by
      intro h1
      rw [hysc.1] at h1
      split_ifs at h1 with h0
      · linarith
      · have hden : 0 < (1 / 2) * y (0, 0) + y (0, 1) := lt_of_not_ge h0
        rw [min_lt_iff] at h1
        rcases h1 with hlt1 | hdiv
        · linarith
        · have hysc1_val :
              divergeNetwork.nonFifoScale y 1 =
                max 0 (2 - (y (1, 0) + y (1, 1))) / ((1 / 2) * y (0, 0) + y (0, 1)) := by
            rw [hysc.1, ite_eq_right (fun h ↦ absurd h (not_le.mpr hden)), min_eq_right hdiv.le]
          have hsum_eq :
              y (1, 0) + y (1, 1) =
                ((1 / 2) * y (0, 0) + y (0, 1)) * divergeNetwork.nonFifoScale y 1 := by
            linarith
          rw [hysc1_val, mul_div_cancel₀ _ hden.ne'] at hsum_eq
          have hnn : 0 ≤ y (1, 0) + y (1, 1) := add_nonneg (hy_ss (1, 0)) (hy_ss (1, 1))
          rcases le_max_iff.mp hsum_eq.le with hle0 | hle2
          · exfalso
            have hzero : y (1, 0) + y (1, 1) = 0 := le_antisymm hle0 hnn
            rw [hzero] at hsum_eq
            norm_num at hsum_eq
          · have h2_eq : max 0 (2 - (y (1, 0) + y (1, 1))) = 2 - (y (1, 0) + y (1, 1)) :=
              max_eq_right (by linarith)
            linarith
    have hcong2 : divergeNetwork.nonFifoScale y 2 < 1 → y (2, 0) = 1 := by
      intro h2
      rw [hysc.2] at h2
      split_ifs at h2 with h0
      · linarith
      · have hden : 0 < (1 / 2) * y (0, 0) := lt_of_not_ge h0
        rw [min_lt_iff] at h2
        rcases h2 with hlt1 | hdiv
        · linarith
        · have hysc2_val :
              divergeNetwork.nonFifoScale y 2 =
                max 0 (2 - (y (2, 0) + y (2, 1))) / ((1 / 2) * y (0, 0)) := by
            rw [hysc.2, ite_eq_right (fun h ↦ absurd h (not_le.mpr hden)), min_eq_right hdiv.le]
          have hy20_eq : y (2, 0) = ((1 / 2) * y (0, 0)) * divergeNetwork.nonFifoScale y 2 := by
            linarith
          rw [hysc2_val, mul_div_cancel₀ _ hden.ne', hy21, add_zero] at hy20_eq
          have hnn : 0 ≤ y (2, 0) := hy_ss (2, 0)
          rcases le_max_iff.mp hy20_eq.le with hle0 | hle2
          · exfalso
            have hzero : y (2, 0) = 0 := le_antisymm hle0 hnn
            rw [hzero] at hy20_eq
            norm_num at hy20_eq
          · have h2_eq : max 0 (2 - y (2, 0)) = 2 - y (2, 0) := max_eq_right (by linarith)
            linarith
    have hysc2 : divergeNetwork.nonFifoScale y 2 = 1 := by
      by_contra hne2
      have hlt2 : divergeNetwork.nonFifoScale y 2 < 1 :=
        lt_of_le_of_ne (divergeNetwork.nonFifoScale_le_one y 2) hne2
      have hne1 : divergeNetwork.nonFifoScale y 1 ≠ 1 := by
        intro h1
        have hy10_half : y (1, 0) = (1 / 2) * y (0, 0) := by rw [h1, mul_one] at e10; linarith
        have hy20_eq1 : y (2, 0) = 1 := hcong2 hlt2
        have hlt2' := hlt2
        rw [hysc.2] at hlt2'
        split_ifs at hlt2' with h0
        · linarith
        · have hpos : 0 < (1 / 2) * y (0, 0) := lt_of_not_ge h0
          rw [min_lt_iff] at hlt2'
          rcases hlt2' with hlt1 | hdiv_lt
          · linarith
          · rw [div_lt_one hpos, hy21, add_zero] at hdiv_lt
            have hs3_lt : 2 - y (2, 0) < (1 / 2) * y (0, 0) :=
              lt_of_le_of_lt (le_max_right 0 _) hdiv_lt
            linarith
      have hlt1 : divergeNetwork.nonFifoScale y 1 < 1 :=
        lt_of_le_of_ne (divergeNetwork.nonFifoScale_le_one y 1) hne1
      have h1 := hcong1 hlt1
      have h2 := hcong2 hlt2
      linarith
    have hysc1_lt : divergeNetwork.nonFifoScale y 1 < 1 := by
      by_contra hge1
      have heq1 : divergeNetwork.nonFifoScale y 1 = 1 :=
        le_antisymm (divergeNetwork.nonFifoScale_le_one y 1) (not_lt.mp hge1)
      have hy10 : y (1, 0) = (1 / 2) * y (0, 0) := by rw [heq1, mul_one] at e10; linarith
      have hy20 : y (2, 0) = (1 / 2) * y (0, 0) := by rw [hysc2, mul_one] at e20; linarith
      have hy01 : y (0, 1) = lam_b := by rw [heq1, mul_one, hy11] at e11; linarith
      have hy00 : (1 / 2) * y (0, 0) = lam_a / 2 := by linarith
      rw [hysc.1] at heq1
      split_ifs at heq1 with h0
      · linarith
      · have hden : 0 < (1 / 2) * y (0, 0) + y (0, 1) := lt_of_not_ge h0
        have hle_div :
            1 ≤ max 0 (2 - (y (1, 0) + y (1, 1))) / ((1 / 2) * y (0, 0) + y (0, 1)) := by
          linarith [min_le_right (1 : ℝ)
            (max 0 (2 - (y (1, 0) + y (1, 1))) / ((1 / 2) * y (0, 0) + y (0, 1)))]
        rw [one_le_div hden, hy10, hy11, hy00, hy01] at hle_div
        rcases le_max_iff.mp hle_div with h0' | h2'
        · linarith
        · linarith
    have hy1_sum := hcong1 hysc1_lt
    have hy10 : y (1, 0) = 1 - lam_b := by linarith
    have hy20 : y (2, 0) = s := by dsimp [s]; linarith
    have hy00 : y (0, 0) = 2 * s := by rw [hysc2, mul_one] at e20; linarith
    have hysc1_eq : divergeNetwork.nonFifoScale y 1 = (1 - lam_b) / s := by
      rw [hy00, hy10] at e10
      exact eq_div_of_mul_eq hs_pos.ne' (by linarith)
    have hy01 : y (0, 1) = lam_b * s / (1 - lam_b) := by
      rw [hysc1_eq] at e01
      have hmul : y (0, 1) * (1 - lam_b) = lam_b * s := by
        calc y (0, 1) * (1 - lam_b)
            = (y (0, 1) * ((1 - lam_b) / s)) * s := by field_simp [hs_pos.ne']
          _ = lam_b * s := by rw [show y (0, 1) * ((1 - lam_b) / s) = lam_b by linarith]
      exact eq_div_of_mul_eq h1mb_pos.ne' hmul
    funext ⟨i, k⟩
    dsimp only [xStar, s] at hy00 hy20 hy01 ⊢
    fin_cases i <;> fin_cases k <;> simp [hy00, hy10, hy20, hy01, hy11, hy21]

/-- **Formula witness for Scenario (ii) (Section IV)**: at Point `B = (6/5, 1/2)`, replacing
`2 * (λ_a + λ_b - 1)` by the printed first coordinate `2 * λ_a` violates the equilibrium
condition. -/
theorem diverge_scenario_ii_typo_witness :
    ¬ (divergeMDFN (by norm_num : (0 : ℝ) ≤ 6 / 5)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).IsEquilibrium
        (divergeState (2 * (6 / 5)) (1 - 1 / 2) (6 / 5 + 1 / 2 - 1)
          ((1 / 2) * (6 / 5 + 1 / 2 - 1) / (1 - 1 / 2)) (1 / 2) 0) := by
  let lam_a : ℝ := 6 / 5
  let lam_b : ℝ := 1 / 2
  let xTypo := divergeState (2 * lam_a) (1 - lam_b) (lam_a + lam_b - 1)
    (lam_b * (lam_a + lam_b - 1) / (1 - lam_b)) lam_b 0
  intro heq
  obtain ⟨_, _, _, _, e20, _⟩ :=
    (diverge_isEquilibrium_iff _ _ ((divergeMDFN _ _).isEquilibrium_def _ |>.mp heq).1).mp heq
  have hsc := diverge_nonFifoScale_cells xTypo
  have hsc2 : divergeNetwork.nonFifoScale xTypo 2 = 1 := by
    rw [hsc.2]; dsimp [xTypo, lam_a, lam_b]; norm_num
  rw [hsc2] at e20
  norm_num at e20

/-- **Scenario (iii) — Congestion only on cell 3 never occurs**: for any non-negative inflows
`(lam_a, lam_b)` and any equilibrium `x`, cell `3` cannot be strictly congested while cell `2` is
uncongested (`nonFifoScale x 1 = 1` and `nonFifoScale x 2 < 1` is impossible). -/
theorem diverge_no_scenario_iii_equilibrium {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b)
    {x : Fin 3 × Fin 2 → ℝ} (heq : (divergeMDFN ha hb).IsEquilibrium x) :
    ¬ (divergeNetwork.nonFifoScale x 1 = 1 ∧ divergeNetwork.nonFifoScale x 2 < 1) := by
  rintro ⟨hsc1, hsc2⟩
  have hx := ((divergeMDFN ha hb).isEquilibrium_def x).mp heq |>.1
  obtain ⟨_, _, e10, _, _, e21⟩ := (diverge_isEquilibrium_iff ha hb hx).mp heq
  obtain ⟨_, hx11, hx10_20, _, hsum⟩ := diverge_equilibrium_bounds ha hb heq
  have hx10 : x (1, 0) = (1 / 2) * x (0, 0) := by rw [hsc1, mul_one] at e10; linarith
  have hsc := diverge_nonFifoScale_cells x
  rw [hsc.2] at hsc2
  split_ifs at hsc2 with h0
  · linarith
  · have hpos : 0 < (1 / 2) * x (0, 0) := lt_of_not_ge h0
    rw [min_lt_iff] at hsc2
    rcases hsc2 with hlt1 | hdiv_lt
    · linarith
    · rw [div_lt_one hpos, e21, add_zero] at hdiv_lt
      have hs3_lt : 2 - x (2, 0) < (1 / 2) * x (0, 0) :=
        lt_of_le_of_lt (le_max_right 0 _) hdiv_lt
      linarith

/-- **Scenario (iv) — Doubly congested continuum on `∂Λ_B`**: when `0 < lam_b`, `lam_b < 1`, and
`lam_a + lam_b = 2`, for every `c > lam_b / (1 - lam_b)`,
`x^*(c) = divergeState (c * (lam_a - 1) / ((1 / 2) * lam_b)) (lam_a - 1) 1 c lam_b 0`
is an equilibrium congested on both cells `2` and `3` (`0 < nonFifoScale x^*(c) 1 < 1` and
`0 < nonFifoScale x^*(c) 2 < 1`). -/
theorem diverge_scenario_iv_continuum {lam_a lam_b : ℝ} (hb0 : 0 < lam_b) (hb1 : lam_b < 1)
    (hbd : lam_a + lam_b = 2) {c : ℝ} (hc : lam_b / (1 - lam_b) < c) :
    (divergeMDFN (by linarith : 0 ≤ lam_a) hb0.le).IsEquilibrium
        (divergeState (c * (lam_a - 1) / ((1 / 2) * lam_b)) (lam_a - 1) 1 c lam_b 0) ∧
      0 < divergeNetwork.nonFifoScale
        (divergeState (c * (lam_a - 1) / ((1 / 2) * lam_b)) (lam_a - 1) 1 c lam_b 0) 1 ∧
      divergeNetwork.nonFifoScale
        (divergeState (c * (lam_a - 1) / ((1 / 2) * lam_b)) (lam_a - 1) 1 c lam_b 0) 1 < 1 ∧
      0 < divergeNetwork.nonFifoScale
        (divergeState (c * (lam_a - 1) / ((1 / 2) * lam_b)) (lam_a - 1) 1 c lam_b 0) 2 ∧
      divergeNetwork.nonFifoScale
        (divergeState (c * (lam_a - 1) / ((1 / 2) * lam_b)) (lam_a - 1) 1 c lam_b 0) 2 < 1 := by
  have ha_pos : 0 < lam_a := by linarith
  have h1mb_pos : 0 < 1 - lam_b := by linarith
  have hc_pos : 0 < c := lt_trans (by positivity) hc
  have hlc : lam_b < c := by
    have : lam_b < lam_b / (1 - lam_b) := (lt_div_iff₀ h1mb_pos).mpr (by nlinarith)
    linarith
  have hxa1_eq : c * (lam_a - 1) / ((1 / 2) * lam_b) = 2 * c * (1 - lam_b) / lam_b := by
    have h1 : lam_a - 1 = 1 - lam_b := by linarith
    rw [h1]; field_simp [hb0.ne']
  let xStar := divergeState (c * (lam_a - 1) / ((1 / 2) * lam_b)) (lam_a - 1) 1 c lam_b 0
  have hx_ss : xStar ∈ divergeNetwork.stateSpace :=
    divergeState_mem_stateSpace_iff.mpr
      ⟨by rw [hxa1_eq]; positivity, by linarith, zero_le_one, hc_pos.le, hb0.le, le_rfl⟩
  have hsc := diverge_nonFifoScale_cells xStar
  have hhalf_xa1 : (1 / 2) * (c * (lam_a - 1) / ((1 / 2) * lam_b)) =
      c * (1 - lam_b) / lam_b := by
    rw [hxa1_eq]; field_simp [hb0.ne']
  have hden1 : (1 / 2) * (c * (lam_a - 1) / ((1 / 2) * lam_b)) + c = c / lam_b := by
    rw [hhalf_xa1]; field_simp [hb0.ne']; ring
  have hnum1 : max 0 (2 - ((lam_a - 1) + lam_b)) = 1 := by
    rw [show 2 - ((lam_a - 1) + lam_b) = (1 : ℝ) by linarith, max_eq_right zero_le_one]
  have hsc1 : divergeNetwork.nonFifoScale xStar 1 = lam_b / c := by
    rw [hsc.1]
    simp only [xStar, divergeState_00, divergeState_10, divergeState_01, divergeState_11,
      hden1, hnum1]
    rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr (by positivity)))]
    have hlt1 : 1 / (c / lam_b) < 1 := by
      rw [div_lt_one (by positivity), one_lt_div hb0]
      exact hlc
    rw [min_eq_right hlt1.le]
    field_simp [hb0.ne', hc_pos.ne']
  have hnum2 : max 0 (2 - ((1 : ℝ) + 0)) = 1 := by
    rw [show 2 - ((1 : ℝ) + 0) = (1 : ℝ) by ring, max_eq_right zero_le_one]
  have hsc2 : divergeNetwork.nonFifoScale xStar 2 = lam_b / (c * (1 - lam_b)) := by
    rw [hsc.2]
    simp only [xStar, divergeState_00, divergeState_20, divergeState_21, hhalf_xa1, hnum2]
    rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr (by positivity)))]
    have hlt1 : 1 / (c * (1 - lam_b) / lam_b) < 1 := by
      rw [div_lt_one (by positivity), one_lt_div hb0]
      exact (div_lt_iff₀ h1mb_pos).mp hc
    rw [min_eq_right hlt1.le]
    field_simp [hb0.ne', hc_pos.ne', h1mb_pos.ne']
  have heq : (divergeMDFN ha_pos.le hb0.le).IsEquilibrium xStar := by
    rw [diverge_isEquilibrium_iff ha_pos.le hb0.le hx_ss]
    simp only [xStar, divergeState_00, divergeState_10, divergeState_20, divergeState_01,
      divergeState_11, divergeState_21, hsc1, hsc2, hhalf_xa1]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · field_simp [hb0.ne', hc_pos.ne', h1mb_pos.ne']; linarith
    · field_simp [hc_pos.ne']; ring
    · field_simp [hb0.ne', hc_pos.ne']; linarith
    · field_simp [hc_pos.ne']; ring
    · field_simp [hb0.ne', hc_pos.ne', h1mb_pos.ne']; ring
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · rw [hsc1]; positivity
  · rw [hsc1, div_lt_one hc_pos]; exact hlc
  · rw [hsc2]; positivity
  · rw [hsc2, div_lt_one (by positivity)]
    exact (div_lt_iff₀ h1mb_pos).mp hc

/-- **Parameter-bound witness for Scenario (iv) (Section IV)**: at Point `C = (3/2, 1/2)`
(`lam_b / (1 - lam_b) = 1`), choosing `c = 1/2 > 0` fails the equilibrium condition because
`(1/2) * x_1^{(a)} = 1/2 < 1`, so cell `3` is not congested. -/
theorem diverge_scenario_iv_c_bound_witness :
    (0 : ℝ) < 1 / 2 ∧
      ¬ (divergeMDFN (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).IsEquilibrium
          (divergeState ((1 / 2 : ℝ) * (3 / 2 - 1) / ((1 / 2) * (1 / 2)))
            (3 / 2 - 1) 1 (1 / 2) (1 / 2) 0) := by
  refine ⟨by norm_num, ?_⟩
  intro heq
  obtain ⟨_, _, _, _, e20, _⟩ :=
    (diverge_isEquilibrium_iff _ _ ((divergeMDFN _ _).isEquilibrium_def _ |>.mp heq).1).mp heq
  have hsc := diverge_nonFifoScale_cells
    (divergeState ((1 / 2 : ℝ) * (3 / 2 - 1) / ((1 / 2) * (1 / 2))) (3 / 2 - 1) 1 (1 / 2) (1 / 2) 0)
  simp only [divergeState_00, divergeState_20] at e20 hsc
  have hsc2 : divergeNetwork.nonFifoScale
      (divergeState ((1 / 2) * (3 / 2 - 1) / ((1 / 2) * (1 / 2))) (3 / 2 - 1) 1 (1 / 2) (1 / 2) 0)
      2 = 1 := by
    rw [hsc.2]; norm_num
  rw [hsc2] at e20
  norm_num at e20

/-- **Existence of equilibria on `divergeNetwork`**: for non-negative exogenous inflows
`(lam_a, lam_b)`, an equilibrium of `divergeMDFN` exists if and only if
`lam_a + lam_b ≤ 2 ∧ lam_b ≤ 1 ∧ (lam_b < 1 ∨ lam_a = 0)` (in particular, the corner
`(lam_a, lam_b) = (1, 1)` admits no equilibrium). -/
theorem diverge_exists_equilibrium_iff {lam_a lam_b : ℝ} (ha : 0 ≤ lam_a) (hb : 0 ≤ lam_b) :
    (∃ x, (divergeMDFN ha hb).IsEquilibrium x) ↔
      lam_a + lam_b ≤ 2 ∧ lam_b ≤ 1 ∧ (lam_b < 1 ∨ lam_a = 0) := by
  constructor
  · rintro ⟨x, heq⟩
    have hx := ((divergeMDFN ha hb).isEquilibrium_def x).mp heq |>.1
    obtain ⟨_, hx11, _, hlb, hsum⟩ := diverge_equilibrium_bounds ha hb heq
    refine ⟨hsum, hlb, ?_⟩
    by_cases hlb1 : lam_b < 1
    · exact Or.inl hlb1
    · right
      have hlb_eq : lam_b = 1 := le_antisymm hlb (not_lt.mp hlb1)
      obtain ⟨e00, e01, e10, _, e20, _⟩ := (diverge_isEquilibrium_iff ha hb hx).mp heq
      have hsc := diverge_nonFifoScale_cells x
      have hx01_sc : x (0, 1) * divergeNetwork.nonFifoScale x 1 = 1 := by linarith
      have hsc_pos : 0 < divergeNetwork.nonFifoScale x 1 := by
        by_contra hle
        push Not at hle
        have hx01_nn : 0 ≤ x (0, 1) := hx (0, 1)
        nlinarith
      have hx01_pos : 0 < x (0, 1) := by
        by_contra hle
        push Not at hle
        have hx01_eq : x (0, 1) = 0 := le_antisymm hle (hx (0, 1))
        rw [hx01_eq, zero_mul] at hx01_sc
        norm_num at hx01_sc
      have hden_pos : 0 < (1 / 2) * x (0, 0) + x (0, 1) := by
        have : 0 ≤ x (0, 0) := hx (0, 0)
        linarith
      have hsc_le : divergeNetwork.nonFifoScale x 1 ≤
          max 0 (2 - (x (1, 0) + x (1, 1))) / ((1 / 2) * x (0, 0) + x (0, 1)) := by
        rw [hsc.1, ite_eq_right (fun h ↦ absurd h (not_le.mpr hden_pos))]
        exact min_le_right _ _
      have hnum_pos : 0 < max 0 (2 - (x (1, 0) + x (1, 1))) := by
        by_contra hle
        push Not at hle
        have hnum0 : max 0 (2 - (x (1, 0) + x (1, 1))) = 0 := le_antisymm hle (le_max_left _ _)
        rw [hnum0, zero_div] at hsc_le
        linarith
      have hnum_eq : max 0 (2 - (x (1, 0) + x (1, 1))) = 1 - x (1, 0) := by
        rw [hx11, hlb_eq] at hnum_pos ⊢
        have hlt : 0 < 2 - (x (1, 0) + 1) := by
          by_contra hle
          rw [max_eq_left (not_lt.mp hle)] at hnum_pos
          exact lt_irrefl 0 hnum_pos
        rw [max_eq_right hlt.le]
        ring
      rw [hnum_eq, le_div_iff₀ hden_pos] at hsc_le
      have hx10_eq : x (1, 0) = 0 := by
        have hx10_nn : 0 ≤ x (1, 0) := hx (1, 0)
        nlinarith
      have hx00_eq : x (0, 0) = 0 := by
        have hx00_nn : 0 ≤ x (0, 0) := hx (0, 0)
        nlinarith
      rw [hx00_eq] at e00 e20
      linarith
  · rintro ⟨hsum, hlb, hcorner⟩
    by_cases hff_le : lam_a + 2 * lam_b ≤ 2
    · let xBd := divergeState lam_a (lam_a / 2) (lam_a / 2) lam_b lam_b 0
      have hx_ss : xBd ∈ divergeNetwork.stateSpace :=
        divergeState_mem_stateSpace_iff.mpr ⟨ha, by linarith, by linarith, hb, hb, le_rfl⟩
      have hsc := diverge_nonFifoScale_cells xBd
      have hsc1 : divergeNetwork.nonFifoScale xBd 1 = 1 := by
        rw [hsc.1]
        split_ifs with h0
        · rfl
        · simp only [xBd, divergeState_00, divergeState_10, divergeState_01, divergeState_11]
            at h0 ⊢
          refine min_eq_left ((one_le_div (lt_of_not_ge h0)).mpr ?_)
          exact le_max_of_le_right (by linarith)
      have hsc2 : divergeNetwork.nonFifoScale xBd 2 = 1 := by
        rw [hsc.2]
        split_ifs with h0
        · rfl
        · simp only [xBd, divergeState_00, divergeState_20, divergeState_21] at h0 ⊢
          refine min_eq_left ((one_le_div (lt_of_not_ge h0)).mpr ?_)
          exact le_max_of_le_right (by linarith)
      refine ⟨xBd, (diverge_isEquilibrium_iff ha hb hx_ss).mpr ?_⟩
      simp only [xBd, divergeState_00, divergeState_10, divergeState_20, divergeState_01,
        divergeState_11, divergeState_21, hsc1, hsc2, mul_one]
      refine ⟨by ring, by ring, by ring, by ring, by ring, trivial⟩
    · push Not at hff_le
      have hb_pos : 0 < lam_b := by linarith
      have hb_lt1 : lam_b < 1 := by
        rcases hcorner with hlt1 | rfl
        · exact hlt1
        · linarith
      by_cases hbd : lam_a + lam_b = 2
      · obtain ⟨heq, _⟩ :=
          diverge_scenario_iv_continuum hb_pos hb_lt1 hbd (lt_add_one (lam_b / (1 - lam_b)))
        exact ⟨_, heq⟩
      · have hsum_lt : lam_a + lam_b < 2 := lt_of_le_of_ne hsum hbd
        obtain ⟨heq, _⟩ := diverge_scenario_ii_equilibrium ha hb hb_lt1 hff_le hsum_lt
        exact ⟨_, heq⟩

/-! ### 4. Benchmark points $A = (1/2, 1/2)$, $B = (6/5, 1/2)$, $C = (3/2, 1/2)$ -/

/-- **Benchmark Point `A = (1/2, 1/2)` (Figure 4)**: lies in `Λ_{FF}`, has unique
free-flow equilibrium `(x_1^{(a)}, x_2^{(a)}, x_3^{(a)}, x_1^{(b)}, x_2^{(b)}, x_3^{(b)}) =
(1/2, 1/4, 1/4, 1/2, 1/2, 0)`, and is locally asymptotically stable with a positive-radius
`ℓ₁`-ball basin inside its region of attraction. -/
theorem diverge_pointA_las :
    divergeInflow (1 / 2) (1 / 2) ∈ divergeNetwork.stabilityRegion ∧
      divergeNetwork.freeFlowEquilibrium (divergeInflow (1 / 2) (1 / 2)) =
        divergeState (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 2) 0 ∧
      0 < divergeNetwork.freeFlowRadius
        (divergeState (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 2) 0) ∧
      (divergeMDFN (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).IsAsymptoticallyStable
          (divergeState (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 2) 0) ∧
      divergeNetwork.l1BallENNReal (divergeState (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 2) 0)
          (divergeNetwork.freeFlowRadius
            (divergeState (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 2) 0)) ⊆
        (divergeMDFN (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)).regionOfAttraction
            (divergeState (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 2) 0) := by
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hb : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hstab : divergeInflow (1 / 2) (1 / 2) ∈ divergeNetwork.stabilityRegion :=
    (diverge_mem_stabilityRegion_iff ha hb).mpr (by norm_num)
  obtain ⟨_, _, hff_eq⟩ := diverge_scenario_i_freeFlowEquilibrium ha hb (by norm_num)
  have hff_norm :
      divergeState (1 / 2 : ℝ) ((1 / 2) / 2) ((1 / 2) / 2) (1 / 2) (1 / 2) 0 =
        divergeState (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 2) 0 := by norm_num
  obtain ⟨_, _, hpos, has, _, hball_sub, hattr_sub⟩ :=
    (divergeMDFN ha hb).theorem1_freeFlowStability (by simpa only [divergeMDFN_inflow] using hstab)
  have hcanon : divergeNetwork.freeFlowEquilibrium (divergeInflow (1 / 2) (1 / 2)) =
      divergeState (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 2) 0 := hff_eq.trans hff_norm
  have hsub := hball_sub.trans hattr_sub
  rw [divergeMDFN_inflow, hcanon] at hpos has hsub
  exact ⟨hstab, hcanon, hpos, has, hsub⟩

/-- **Benchmark Point `B = (6/5, 1/2)` (Figure 4)**: lies in `Λ_{B \ FF}` and admits the
unique congested equilibrium `(x_1^{(a)}, x_1^{(b)}, x_2^{(a)}, x_2^{(b)}, x_3^{(a)}) =
(7/5, 7/10, 1/2, 1/2, 7/10)` (with `x_3^{(b)} = 0`). -/
theorem diverge_pointB_equilibrium :
    divergeInflow (6 / 5) (1 / 2) ∉ divergeNetwork.stabilityRegion ∧
      (divergeMDFN (by norm_num : (0 : ℝ) ≤ 6 / 5)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).IsEquilibrium
          (divergeState (7 / 5) (1 / 2) (7 / 10) (7 / 10) (1 / 2) 0) ∧
      ∀ y, (divergeMDFN (by norm_num : (0 : ℝ) ≤ 6 / 5)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).IsEquilibrium y →
          y = divergeState (7 / 5) (1 / 2) (7 / 10) (7 / 10) (1 / 2) 0 := by
  have ha : (0 : ℝ) ≤ 6 / 5 := by norm_num
  have hb : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hnot_stab : divergeInflow (6 / 5) (1 / 2) ∉ divergeNetwork.stabilityRegion := by
    rw [diverge_mem_stabilityRegion_iff ha hb]; norm_num
  obtain ⟨heq, _, _, _, huniq⟩ :=
    diverge_scenario_ii_equilibrium ha hb (by norm_num) (by norm_num) (by norm_num)
  have hxB_eq :
      divergeState (2 * (6 / 5 + 1 / 2 - 1 : ℝ)) (1 - 1 / 2) (6 / 5 + 1 / 2 - 1)
          ((1 / 2) * (6 / 5 + 1 / 2 - 1) / (1 - 1 / 2)) (1 / 2) 0 =
        divergeState (7 / 5) (1 / 2) (7 / 10) (7 / 10) (1 / 2) 0 := by norm_num
  rw [hxB_eq] at heq huniq
  exact ⟨hnot_stab, heq, huniq⟩

/-- **Benchmark Point `C = (3/2, 1/2)` (Figure 4)**: lies on `∂Λ_B` and admits a
continuum of equilibria `(x_1^{(a)}, x_1^{(b)}, x_2^{(a)}, x_2^{(b)}, x_3^{(a)}) =
(2c, c, 1/2, 1/2, 1)` (with `x_3^{(b)} = 0`) for every `c > 1`. -/
theorem diverge_pointC_continuum {c : ℝ} (hc : 1 < c) :
    (divergeMDFN (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).IsEquilibrium
        (divergeState (2 * c) (1 / 2) 1 c (1 / 2) 0) := by
  have hb0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hb1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hc' : (1 / 2 : ℝ) / (1 - 1 / 2) < c := by linarith
  obtain ⟨heq, _⟩ := diverge_scenario_iv_continuum (lam_a := 3 / 2) hb0 hb1 (by norm_num) hc'
  have hxC_eq :
      divergeState (c * (3 / 2 - 1 : ℝ) / ((1 / 2) * (1 / 2))) (3 / 2 - 1) 1 c (1 / 2) 0 =
        divergeState (2 * c) (1 / 2) 1 c (1 / 2) 0 := by
    congr 1
    · ring
    · norm_num
  rw [hxC_eq] at heq
  exact heq

end DivergeJunction

end Papers.arxiv_2508_17804
