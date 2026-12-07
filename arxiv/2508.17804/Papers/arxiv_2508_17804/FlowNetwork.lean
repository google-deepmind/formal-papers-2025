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

public import Papers.arxiv_2508_17804.Regions

/-!
# Multi-Commodity Dynamical Flow Networks and Vector-Field Regularity

Multi-commodity dynamical flow networks (MDFNs) on a transportation network, cell outflows,
mass-conservation vector fields, free-flow simplifications, inward boundary conditions, total
commodity mass bounds, and local Lipschitz continuity on bounded orthant boxes.

## Main declarations

* `Papers.arxiv_2508_17804.l1Norm`, `Papers.arxiv_2508_17804.clampNonnegBox`.
* `Papers.arxiv_2508_17804.DynamicalFlowNetwork`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.outflow`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.vectorField`.
* `Papers.arxiv_2508_17804.DynamicalFlowNetwork.outflow_eq_demand_of_mem_freeFlowRegion`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.vectorField_eq_of_mem_freeFlowRegion`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.vectorField_nonneg_of_eq_zero`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.sum_vectorField_le_sum_inflow`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.exists_lipschitzOnWith_vectorField`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`):
* Section II.B, Definition 2 and mass-conservation dynamics: `DynamicalFlowNetwork`,
  `DynamicalFlowNetwork.outflow`, `DynamicalFlowNetwork.vectorField`,
  `DynamicalFlowNetwork.outflow_eq_demand_of_mem_freeFlowRegion`,
  `DynamicalFlowNetwork.vectorField_eq_of_mem_freeFlowRegion`.
-/

public section

open Filter Function Metric Set Topology
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

/-! ### 1. `ℓ₁` norm and nonnegative box clamping on finite product spaces -/

/-- The `ℓ₁` norm `∑ p, |x p|` on finite product arrays `ι → ℝ`. -/
def l1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ p, |x p|
theorem l1Norm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) : l1Norm x = ∑ p, |x p| := by rfl
@[simp] theorem l1Norm_zero {ι : Type*} [Fintype ι] : l1Norm (0 : ι → ℝ) = 0 := by
  simp [l1Norm_def]
theorem l1Norm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem l1Norm_eq_zero_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [funext_iff]
theorem l1Norm_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]
theorem l1Norm_sub_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l1Norm (x - y) = l1Norm (y - x) := by
  rw [← l1Norm_neg, neg_sub]
theorem l1Norm_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ abs_add_le (x p) (y p)
theorem l1Norm_sub_le_l1Norm_sub_add {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l1Norm (x - z) ≤ l1Norm (x - y) + l1Norm (y - z) := by
  simpa only [sub_add_sub_cancel] using l1Norm_add_le (x - y) (y - z)
theorem l1Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
theorem abs_apply_le_l1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) (p : ι) : |x p| ≤ l1Norm x :=
  Finset.single_le_sum (fun q _ ↦ abs_nonneg (x q)) (Finset.mem_univ p)
theorem norm_le_l1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖x‖ ≤ l1Norm x :=
  (pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)).mpr fun p ↦
    (Real.norm_eq_abs (x p)).le.trans (abs_apply_le_l1Norm x p)
theorem l1Norm_le_card_mul_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l1Norm x ≤ (Fintype.card ι : ℝ) * ‖x‖ := by
  rw [l1Norm_def]
  calc ∑ _p : ι, |x _p| ≤ ∑ _p : ι, ‖x‖ :=
        Finset.sum_le_sum fun p _ ↦ (Real.norm_eq_abs (x p)).symm.le.trans (norm_le_pi_norm x p)
    _ = (Fintype.card ι : ℝ) * ‖x‖ := by simp
theorem continuous_l1Norm {ι : Type*} [Fintype ι] : Continuous (l1Norm : (ι → ℝ) → ℝ) := by
  unfold l1Norm; fun_prop

/-- Coordinatewise clamping `x p ↦ max 0 (min r (x p))` onto the nonnegative box `[0, r]^ι`. -/
def clampNonnegBox {ι : Type*} (r : ℝ) (x : ι → ℝ) (p : ι) : ℝ := max 0 (min r (x p))
theorem clampNonnegBox_def {ι : Type*} (r : ℝ) (x : ι → ℝ) (p : ι) :
    clampNonnegBox r x p = max 0 (min r (x p)) := by rfl
theorem clampNonnegBox_nonneg {ι : Type*} (r : ℝ) (x : ι → ℝ) (p : ι) :
    0 ≤ clampNonnegBox r x p := le_max_left 0 _
theorem clampNonnegBox_le {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (x : ι → ℝ) (p : ι) :
    clampNonnegBox r x p ≤ r := max_le hr (min_le_left r (x p))
theorem clampNonnegBox_eq_self {ι : Type*} {r : ℝ} {x : ι → ℝ}
    (hx0 : ∀ p, 0 ≤ x p) (hxr : ∀ p, x p ≤ r) : clampNonnegBox r x = x := by
  ext p; rw [clampNonnegBox_def, min_eq_right (hxr p), max_eq_right (hx0 p)]
theorem lipschitzWith_one_clampNonnegBox {ι : Type*} [Fintype ι] (r : ℝ) :
    LipschitzWith 1 (clampNonnegBox (ι := ι) r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff (dist_nonneg)]
  intro p
  rw [clampNonnegBox_def, clampNonnegBox_def]
  have h1 : |max 0 (min r (x p)) - max 0 (min r (y p))| ≤ |min r (x p) - min r (y p)| := by
    have hle : ∀ a b : ℝ, max 0 a - max 0 b ≤ |a - b| := fun a b ↦
      sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
        (by linarith [le_max_right 0 b, le_abs_self (a - b)]))
    exact abs_sub_le_iff.mpr ⟨hle _ _, by rw [abs_sub_comm]; exact hle _ _⟩
  have h2 : |min r (x p) - min r (y p)| ≤ |x p - y p| := by
    have hle : ∀ a b : ℝ, min r a - min r b ≤ |a - b| := fun a b ↦ by
      rcases le_total r b with hrb | hrb
      · rw [min_eq_left hrb]
        exact (sub_nonpos.mpr (min_le_left r a)).trans (abs_nonneg (a - b))
      · rw [min_eq_right hrb]
        exact (sub_le_sub_right (min_le_right r a) b).trans (le_abs_self (a - b))
    exact abs_sub_le_iff.mpr ⟨hle _ _, by rw [abs_sub_comm]; exact hle _ _⟩
  exact (h1.trans h2).trans ((Real.dist_eq (x p) (y p)).symm.le.trans (dist_le_pi_dist x y p))

/-! ### 2. Multi-commodity Dynamical Flow Networks (MDFNs) -/

/-- A Multi-Commodity Dynamical Flow Network (MDFN) on a transportation network `M`, specified by
an exogenous inflow array `inflow` and a locally Lipschitz state-dependent direct flow allocation
rule `flow x i j k` obeying nonnegativity, demand/routing bounds, supply bounds, and exact
free-flow routing on `M.freeFlowRegion`. -/
structure DynamicalFlowNetwork {V E K : Type*} [Fintype V] [Fintype E] [Fintype K]
    (M : TransportationNetwork V E K) where
  /-- Exogenous inflow array `λ_{i}^{(k)}`. -/
  inflow : E × K → ℝ
  /-- Exogenous inflow regularity: nonnegative and supported on on-ramps. -/
  isExogenousInflow : M.IsExogenousInflow inflow
  /-- State-dependent direct cell-to-cell commodity flow `f_{ij}^{(k)}(x)`. -/
  flow : (E × K → ℝ) → E → E → K → ℝ
  /-- Nonnegativity of direct flows on `M.stateSpace`. -/
  flow_nonneg : ∀ x ∈ M.stateSpace, ∀ i j k, 0 ≤ flow x i j k
  /-- Demand and routing upper bound `f_{ij}^{(k)}(x) ≤ R_{ij}^{(k)} d_i^{(k)}(x_i^{(k)})`. -/
  flow_le_demand_routing : ∀ x ∈ M.stateSpace, ∀ i j k,
    flow x i j k ≤ M.routing k i j * M.demand i k (x (i, k))
  /-- Aggregate supply constraint `∑_{k, j} f_{ji}^{(k)}(x) ≤ s_i(∑_k x_i^{(k)})` on
  non-on-ramps. -/
  supply_constraint : ∀ x ∈ M.stateSpace, ∀ i ∉ M.graph.onRamps,
    ∑ k, ∑ j, flow x j i k ≤ M.supply i (∑ k, x (i, k))
  /-- Free-flow identity `f_{ij}^{(k)}(x) = R_{ij}^{(k)} d_i^{(k)}(x_i^{(k)})` on
  `M.freeFlowRegion`. -/
  freeFlow_eq : ∀ x ∈ M.freeFlowRegion, ∀ i j k,
    flow x i j k = M.routing k i j * M.demand i k (x (i, k))
  /-- Local Lipschitz continuity of `x ↦ flow x i j k` on bounded subsets of `M.stateSpace`. -/
  flow_locallyLipschitzOn : ∀ r ≥ 0, ∀ i j k, ∃ L : ℝ≥0,
    LipschitzOnWith L (fun x ↦ flow x i j k) {x ∈ M.stateSpace | ∀ p, x p ≤ r}
  /-- Local Lipschitz continuity of off-ramp demand functions on `[0, r]`. -/
  offRamp_demand_locallyLipschitzOn :
    ∀ i ∈ M.graph.offRamps, ∀ k, IsLocallyLipschitzOnIci (M.demand i k)

namespace DynamicalFlowNetwork

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K]
variable {M : TransportationNetwork V E K} (N : DynamicalFlowNetwork M)

/-- Total commodity-`k` outflow `z_i^{(k)}(x)` from cell `i`. -/
def outflow [DecidableEq V] (x : E × K → ℝ) (i : E) (k : K) : ℝ :=
  if M.graph.head i = M.graph.world then M.demand i k (x (i, k)) else ∑ j, N.flow x i j k
theorem outflow_def [DecidableEq V] (x : E × K → ℝ) (i : E) (k : K) :
    N.outflow x i k =
      if M.graph.head i = M.graph.world then M.demand i k (x (i, k)) else ∑ j, N.flow x i j k := by
  rfl
theorem outflow_of_mem_offRamps [DecidableEq V] (x : E × K → ℝ) {i : E}
    (hi : i ∈ M.graph.offRamps) (k : K) : N.outflow x i k = M.demand i k (x (i, k)) := by
  rw [outflow_def, ite_eq_left_iff]; exact fun h ↦ absurd (M.graph.mem_offRamps_iff.mp hi) h
theorem outflow_of_notMem_offRamps [DecidableEq V] (x : E × K → ℝ) {i : E}
    (hi : i ∉ M.graph.offRamps) (k : K) : N.outflow x i k = ∑ j, N.flow x i j k := by
  rw [outflow_def, ite_eq_right_iff]; exact fun h ↦ absurd (M.graph.mem_offRamps_iff.mpr h) hi

theorem outflow_nonneg [DecidableEq V] {x : E × K → ℝ} (hx : x ∈ M.stateSpace) (i : E) (k : K) :
    0 ≤ N.outflow x i k := by
  by_cases hi : i ∈ M.graph.offRamps
  · rw [N.outflow_of_mem_offRamps x hi]
    exact (M.isDemandFunction i k).nonneg ((M.mem_stateSpace_iff.mp hx) (i, k))
  · rw [N.outflow_of_notMem_offRamps x hi]
    exact Finset.sum_nonneg fun j _ ↦ N.flow_nonneg x hx i j k

theorem outflow_le_demand [DecidableEq V] {x : E × K → ℝ} (hx : x ∈ M.stateSpace) (i : E) (k : K) :
    N.outflow x i k ≤ M.demand i k (x (i, k)) := by
  by_cases hi : i ∈ M.graph.offRamps
  · rw [N.outflow_of_mem_offRamps x hi]
  · rw [N.outflow_of_notMem_offRamps x hi]
    calc ∑ j, N.flow x i j k
        ≤ ∑ j, M.routing k i j * M.demand i k (x (i, k)) :=
          Finset.sum_le_sum fun j _ ↦ N.flow_le_demand_routing x hx i j k
      _ = (∑ j, M.routing k i j) * M.demand i k (x (i, k)) := (Finset.sum_mul _ _ _).symm
      _ = 1 * M.demand i k (x (i, k)) := by
          rw [(M.isRoutingMatrix k).rowSum_eq_one_of_notMem_offRamps hi]
      _ = M.demand i k (x (i, k)) := one_mul _

theorem flow_eq_zero_of_notMem_adjacentPairs {x : E × K → ℝ} (hx : x ∈ M.stateSpace)
    {i j : E} (hij : (i, j) ∉ M.graph.adjacentPairs) (k : K) : N.flow x i j k = 0 := by
  have hle : N.flow x i j k ≤ 0 := calc
    N.flow x i j k ≤ M.routing k i j * M.demand i k (x (i, k)) :=
      N.flow_le_demand_routing x hx i j k
    _ = 0 * M.demand i k (x (i, k)) := by
      rw [(M.isRoutingMatrix k).eq_zero_of_notMem_adjacentPairs hij]
    _ = 0 := zero_mul _
  exact le_antisymm hle (N.flow_nonneg x hx i j k)

/-- In free-flow `x ∈ M.freeFlowRegion`, the total outflow of commodity `k` from every cell `i`
equals its demand `M.demand i k (x (i, k))`. -/
theorem outflow_eq_demand_of_mem_freeFlowRegion [DecidableEq V] {x : E × K → ℝ}
    (hx : x ∈ M.freeFlowRegion) (i : E) (k : K) : N.outflow x i k = M.demand i k (x (i, k)) := by
  by_cases hi : i ∈ M.graph.offRamps
  · exact N.outflow_of_mem_offRamps x hi k
  · rw [N.outflow_of_notMem_offRamps x hi]
    simp_rw [N.freeFlow_eq x hx i _ k]
    rw [← Finset.sum_mul, (M.isRoutingMatrix k).rowSum_eq_one_of_notMem_offRamps hi, one_mul]

/-- Mass-conservation ODE right-hand side `F(x)_{i, k} = λ_i^{(k)} + ∑_j f_{ji}^{(k)}(x) -
z_i^{(k)}(x)`. -/
def vectorField [DecidableEq V] (x : E × K → ℝ) (p : E × K) : ℝ :=
  N.inflow p + (∑ j, N.flow x j p.1 p.2) - N.outflow x p.1 p.2
theorem vectorField_def [DecidableEq V] (x : E × K → ℝ) (p : E × K) :
    N.vectorField x p = N.inflow p + (∑ j, N.flow x j p.1 p.2) - N.outflow x p.1 p.2 := by rfl

/-- Compact vector form of `N.vectorField` on `M.freeFlowRegion`. -/
theorem vectorField_eq_of_mem_freeFlowRegion [DecidableEq V] {x : E × K → ℝ}
    (hx : x ∈ M.freeFlowRegion) (i : E) (k : K) :
    N.vectorField x (i, k) =
      N.inflow (i, k) + ∑ j, M.routing k j i * M.demand j k (x (j, k)) -
        M.demand i k (x (i, k)) := by
  rw [vectorField_def, N.outflow_eq_demand_of_mem_freeFlowRegion hx i k]
  simp_rw [N.freeFlow_eq x hx _ i k]

/-- On the boundary of `M.stateSpace`, where `x p = 0`, the vector field points inward
(`0 ≤ N.vectorField x p`). -/
theorem vectorField_nonneg_of_eq_zero [DecidableEq V] {x : E × K → ℝ}
    (hx : x ∈ M.stateSpace) {p : E × K} (hp : x p = 0) : 0 ≤ N.vectorField x p := by
  have hd0 : M.demand p.1 p.2 (x p) = 0 := by
    rw [hp]; exact (M.isDemandFunction p.1 p.2).apply_zero
  have hout0 : N.outflow x p.1 p.2 = 0 :=
    le_antisymm (hd0 ▸ N.outflow_le_demand hx p.1 p.2) (N.outflow_nonneg hx p.1 p.2)
  rw [vectorField_def, hout0, sub_zero]
  exact add_nonneg (N.isExogenousInflow.nonneg p)
    (Finset.sum_nonneg fun j _ ↦ N.flow_nonneg x hx j p.1 p.2)

/-- Total mass balance across all cells for a commodity `k`: the sum of `N.vectorField x (i, k)`
equals total exogenous inflow of commodity `k` minus total off-ramp outflow, hence is bounded
above by `∑ i, N.inflow (i, k)`. -/
theorem sum_vectorField_le_sum_inflow [DecidableEq V] {x : E × K → ℝ}
    (hx : x ∈ M.stateSpace) (k : K) :
    ∑ i, N.vectorField x (i, k) ≤ ∑ i, N.inflow (i, k) := by
  simp_rw [vectorField_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcomm : ∑ i : E, ∑ j : E, N.flow x j i k = ∑ j : E, ∑ i : E, N.flow x j i k :=
    Finset.sum_comm
  rw [hcomm]
  suffices hle : ∑ j : E, ∑ i : E, N.flow x j i k ≤ ∑ j : E, N.outflow x j k by linarith
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j ∈ M.graph.offRamps
  · have hzero : ∀ i : E, N.flow x j i k = 0 := fun i ↦
      N.flow_eq_zero_of_notMem_adjacentPairs hx
        (fun hp ↦ M.graph.fst_notMem_offRamps_of_mem_adjacentPairs hp hj) k
    simp only [hzero, Finset.sum_const_zero]
    exact N.outflow_nonneg hx j k
  · rw [N.outflow_of_notMem_offRamps x hj k]

/-- On every bounded box `{x ∈ M.stateSpace | ∀ p, x p ≤ r}` (`r ≥ 0`), `N.vectorField` is
Lipschitz continuous. -/
theorem exists_lipschitzOnWith_vectorField [DecidableEq V] {r : ℝ} (hr : 0 ≤ r) :
    ∃ L : ℝ≥0, LipschitzOnWith L N.vectorField {x ∈ M.stateSpace | ∀ p, x p ≤ r} := by
  classical
  choose Lf hLf using fun i j k ↦ N.flow_locallyLipschitzOn r hr i j k
  let Ld : E → K → ℝ≥0 := fun i k ↦
    if hi : i ∈ M.graph.offRamps then
      (N.offRamp_demand_locallyLipschitzOn i hi k).lipschitzOnWith_Icc hr |>.choose
    else 0
  let L : ℝ≥0 := ∑ p : E × K, ((∑ j : E, Lf j p.1 p.2) + (Ld p.1 p.2 + ∑ j : E, Lf p.1 j p.2))
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)]
  intro p
  have h1 : ∀ j : E, dist (N.flow x j p.1 p.2) (N.flow y j p.1 p.2) ≤
      (Lf j p.1 p.2 : ℝ) * dist x y := fun j ↦ (hLf j p.1 p.2).dist_le_mul x hx y hy
  have h2 : dist (N.outflow x p.1 p.2) (N.outflow y p.1 p.2) ≤
      ((Ld p.1 p.2 + ∑ j : E, Lf p.1 j p.2 : ℝ≥0) : ℝ) * dist x y := by
    by_cases hp : p.1 ∈ M.graph.offRamps
    · rw [N.outflow_of_mem_offRamps x hp, N.outflow_of_mem_offRamps y hp]
      have hLd_spec :=
        ((N.offRamp_demand_locallyLipschitzOn p.1 hp p.2).lipschitzOnWith_Icc hr).choose_spec
      have hd_lip := hLd_spec.dist_le_mul (x p)
        ⟨(M.mem_stateSpace_iff.mp hx.1) p, hx.2 p⟩ (y p)
        ⟨(M.mem_stateSpace_iff.mp hy.1) p, hy.2 p⟩
      have hLd_eq : Ld p.1 p.2 =
          ((N.offRamp_demand_locallyLipschitzOn p.1 hp p.2).lipschitzOnWith_Icc hr).choose := by
        simp only [Ld, hp, ↓reduceDIte]
      have hxp : dist (x p) (y p) ≤ dist x y := dist_le_pi_dist x y p
      calc dist (M.demand p.1 p.2 (x p)) (M.demand p.1 p.2 (y p))
          ≤ (Ld p.1 p.2 : ℝ) * dist (x p) (y p) := by rw [hLd_eq]; exact hd_lip
        _ ≤ (Ld p.1 p.2 : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_left hxp (Ld p.1 p.2).coe_nonneg
        _ ≤ ((Ld p.1 p.2 + ∑ j : E, Lf p.1 j p.2 : ℝ≥0) : ℝ) * dist x y := by
          push_cast; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            dist_nonneg
    · rw [N.outflow_of_notMem_offRamps x hp, N.outflow_of_notMem_offRamps y hp]
      calc dist (∑ j, N.flow x p.1 j p.2) (∑ j, N.flow y p.1 j p.2)
          ≤ ∑ j, dist (N.flow x p.1 j p.2) (N.flow y p.1 j p.2) := dist_sum_sum_le _ _ _
        _ ≤ ∑ j, (Lf p.1 j p.2 : ℝ) * dist x y :=
          Finset.sum_le_sum fun j _ ↦ (hLf p.1 j p.2).dist_le_mul x hx y hy
        _ = (∑ j, (Lf p.1 j p.2 : ℝ)) * dist x y := (Finset.sum_mul _ _ _).symm
        _ ≤ ((Ld p.1 p.2 + ∑ j : E, Lf p.1 j p.2 : ℝ≥0) : ℝ) * dist x y := by
          push_cast
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Ld p.1 p.2).coe_nonneg)
            dist_nonneg
  have hdiff : dist (N.vectorField x p) (N.vectorField y p) ≤
      (∑ j, dist (N.flow x j p.1 p.2) (N.flow y j p.1 p.2)) +
        dist (N.outflow x p.1 p.2) (N.outflow y p.1 p.2) := by
    rw [Real.dist_eq, Real.dist_eq, vectorField_def, vectorField_def]
    have hring : (N.inflow p + ∑ j, N.flow x j p.1 p.2 - N.outflow x p.1 p.2) -
        (N.inflow p + ∑ j, N.flow y j p.1 p.2 - N.outflow y p.1 p.2) =
        ((∑ j, N.flow x j p.1 p.2) - (∑ j, N.flow y j p.1 p.2)) -
          (N.outflow x p.1 p.2 - N.outflow y p.1 p.2) := by ring
    rw [hring, ← Finset.sum_sub_distrib]
    exact (abs_sub _ _).trans
      (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
  have hsum1 : ∑ j, dist (N.flow x j p.1 p.2) (N.flow y j p.1 p.2) ≤
      ((∑ j, Lf j p.1 p.2 : ℝ≥0) : ℝ) * dist x y := by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ h1 j
  have hterm : ((∑ j, Lf j p.1 p.2 : ℝ≥0) : ℝ) * dist x y +
      ((Ld p.1 p.2 + ∑ j : E, Lf p.1 j p.2 : ℝ≥0) : ℝ) * dist x y ≤ (L : ℝ) * dist x y := by
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    norm_cast
    exact Finset.single_le_sum (f := fun q : E × K ↦
      (∑ j : E, Lf j q.1 q.2) + (Ld q.1 q.2 + ∑ j : E, Lf q.1 j q.2))
      (fun _ _ ↦ bot_le) (Finset.mem_univ p)
  exact hdiff.trans ((add_le_add hsum1 h2).trans hterm)

end DynamicalFlowNetwork

end Papers.arxiv_2508_17804
