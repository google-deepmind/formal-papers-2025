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

public import Papers.arxiv_2508_17804.FlowNetwork

/-!
# FIFO and Non-FIFO Allocation Rules for Multi-Commodity Dynamical Flow Networks

Formalization of the two canonical cell-to-cell flow allocation rules from Section II.B of
Sipione and Como (`arXiv:2508.17804v1`):

* The **non-FIFO allocation rule** (Example 3, Eq. (7)), which scales incoming flows into
  each downstream cell `j` independently by `min {1, s_j(∑_h x_j^{(h)}) / D_j^{in}(x)}`.
* The **FIFO allocation rule** (Example 2), which scales all outflows from each
  upstream cell `i` uniformly by the largest `γ_i^F(x) ∈ [0, 1]` satisfying downstream supply
  bounds across all reachable cells `j`.

Both rules are proved to satisfy nonnegativity, demand/routing upper bounds, supply constraints,
exact free-flow routing on `M.freeFlowRegion`, and local Lipschitz continuity on bounded orthant
boxes, yielding `DynamicalFlowNetwork` instances `nonFifoNetwork` and `fifoNetwork`.

## Main declarations

* `Papers.arxiv_2508_17804.TransportationNetwork.desiredInflow`,
  `Papers.arxiv_2508_17804.TransportationNetwork.nonFifoScale`,
  `Papers.arxiv_2508_17804.TransportationNetwork.nonFifoFlow`,
  `Papers.arxiv_2508_17804.TransportationNetwork.nonFifoNetwork`.
* `Papers.arxiv_2508_17804.TransportationNetwork.fifoFactor`,
  `Papers.arxiv_2508_17804.TransportationNetwork.fifoFlow`,
  `Papers.arxiv_2508_17804.TransportationNetwork.fifoNetwork`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`):
* Section II.B, Example 2 (FIFO allocation rule): `TransportationNetwork.fifoFactor`,
  `TransportationNetwork.fifoFlow`, `TransportationNetwork.fifoNetwork`.
* Section II.B, Example 3 (non-FIFO allocation rule): `TransportationNetwork.desiredInflow`,
  `TransportationNetwork.nonFifoScale`, `TransportationNetwork.nonFifoFlow`,
  `TransportationNetwork.nonFifoNetwork`.
-/

public section

open Filter Function Metric Set Topology
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

section LipschitzHelpers

/-- Ratio-clamped product `Φ(a, b, c) = if c ≤ 0 then 0 else a * min 1 (b / c)`. -/
private noncomputable def ratioClampMul (a b c : ℝ) : ℝ :=
  if c ≤ 0 then 0 else a * min 1 (b / c)

private lemma ratioClampMul_eq_mul_div_min {a b c : ℝ} (hc : 0 < c) :
    ratioClampMul a b c = a * min b c / c := by
  simp only [ratioClampMul, not_le.mpr hc, ↓reduceIte]
  rcases le_total b c with hbc | hcb
  · have hdiv : b / c ≤ 1 := (div_le_one hc).mpr hbc
    rw [min_eq_right hdiv, min_eq_left hbc]; ring
  · have hdiv : 1 ≤ b / c := (one_le_div hc).mpr hcb
    rw [min_eq_left hdiv, min_eq_right hcb]; field_simp

private lemma abs_ratioClampMul_sub_le {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hac₁ : a₁ ≤ c₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hac₂ : a₂ ≤ c₂) (hb₂ : 0 ≤ b₂) :
    |ratioClampMul a₁ b₁ c₁ - ratioClampMul a₂ b₂ c₂| ≤
      |a₁ - a₂| + |b₁ - b₂| + 2 * |c₁ - c₂| := by
  have hc₁_nn : 0 ≤ c₁ := ha₁.trans hac₁
  have hc₂_nn : 0 ≤ c₂ := ha₂.trans hac₂
  rcases hc₁_nn.eq_or_lt with hc₁0 | hc₁_pos
  · have ha₁0 : a₁ = 0 := le_antisymm (hac₁.trans hc₁0.symm.le) ha₁
    have h1 : ratioClampMul a₁ b₁ c₁ = 0 := by simp [ratioClampMul, ← hc₁0]
    rw [h1, zero_sub, abs_neg, ha₁0, zero_sub, abs_neg]
    have h2_nn : 0 ≤ ratioClampMul a₂ b₂ c₂ := by
      simp only [ratioClampMul]
      split_ifs with h
      · exact le_rfl
      · have hc₂_pos : 0 < c₂ := lt_of_not_ge h
        exact mul_nonneg ha₂ (le_min zero_le_one (div_nonneg hb₂ hc₂_pos.le))
    have h2_le : ratioClampMul a₂ b₂ c₂ ≤ a₂ := by
      simp only [ratioClampMul]
      split_ifs with h
      · exact ha₂
      · exact mul_le_of_le_one_right ha₂ (min_le_left _ _)
    rw [abs_of_nonneg h2_nn, abs_of_nonneg ha₂]
    linarith [abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
  · rcases hc₂_nn.eq_or_lt with hc₂0 | hc₂_pos
    · have ha₂0 : a₂ = 0 := le_antisymm (hac₂.trans hc₂0.symm.le) ha₂
      have h2 : ratioClampMul a₂ b₂ c₂ = 0 := by simp [ratioClampMul, ← hc₂0]
      rw [h2, sub_zero, ha₂0, sub_zero]
      have h1_nn : 0 ≤ ratioClampMul a₁ b₁ c₁ := by
        simp only [ratioClampMul, not_le.mpr hc₁_pos, ↓reduceIte]
        exact mul_nonneg ha₁ (le_min zero_le_one (div_nonneg hb₁ hc₁_pos.le))
      have h1_le : ratioClampMul a₁ b₁ c₁ ≤ a₁ := by
        simp only [ratioClampMul, not_le.mpr hc₁_pos, ↓reduceIte]
        exact mul_le_of_le_one_right ha₁ (min_le_left _ _)
      rw [abs_of_nonneg h1_nn, abs_of_nonneg ha₁]
      linarith [abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    · rw [ratioClampMul_eq_mul_div_min hc₁_pos, ratioClampMul_eq_mul_div_min hc₂_pos]
      set u₁ : ℝ := a₁ / c₁
      set v₂ : ℝ := min b₂ c₂ / c₂
      have hu₁_nn : 0 ≤ u₁ := div_nonneg ha₁ hc₁_pos.le
      have hu₁_le : u₁ ≤ 1 := (div_le_one hc₁_pos).mpr hac₁
      have hv₂_nn : 0 ≤ v₂ := div_nonneg (le_min hb₂ hc₂_pos.le) hc₂_pos.le
      have hv₂_le : v₂ ≤ 1 := (div_le_one hc₂_pos).mpr (min_le_right _ _)
      have hid : a₁ * min b₁ c₁ / c₁ - a₂ * min b₂ c₂ / c₂ =
          u₁ * (min b₁ c₁ - min b₂ c₂) + v₂ * (a₁ - a₂) + u₁ * v₂ * (c₂ - c₁) := by
        simp only [u₁, v₂]; field_simp; ring
      have hmin_diff : |min b₁ c₁ - min b₂ c₂| ≤ |b₁ - b₂| + |c₁ - c₂| := by
        have hle : ∀ x₁ y₁ x₂ y₂ : ℝ, min x₁ y₁ - min x₂ y₂ ≤ |x₁ - x₂| + |y₁ - y₂| :=
          fun x₁ y₁ x₂ y₂ ↦ by
            rcases le_total x₂ y₂ with hxy | hyx
            · rw [min_eq_left hxy]
              have h1 : min x₁ y₁ ≤ x₁ := min_le_left _ _
              linarith [le_abs_self (x₁ - x₂), abs_nonneg (y₁ - y₂)]
            · rw [min_eq_right hyx]
              have h1 : min x₁ y₁ ≤ y₁ := min_le_right _ _
              linarith [abs_nonneg (x₁ - x₂), le_abs_self (y₁ - y₂)]
        exact abs_sub_le_iff.mpr ⟨hle b₁ c₁ b₂ c₂,
          by rw [abs_sub_comm b₁ b₂, abs_sub_comm c₁ c₂]; exact hle b₂ c₂ b₁ c₁⟩
      rw [hid]
      calc |u₁ * (min b₁ c₁ - min b₂ c₂) + v₂ * (a₁ - a₂) + u₁ * v₂ * (c₂ - c₁)|
          ≤ |u₁ * (min b₁ c₁ - min b₂ c₂) + v₂ * (a₁ - a₂)| + |u₁ * v₂ * (c₂ - c₁)| :=
            abs_add_le _ _
        _ ≤ |u₁ * (min b₁ c₁ - min b₂ c₂)| + |v₂ * (a₁ - a₂)| + |u₁ * v₂ * (c₂ - c₁)| := by
            linarith [abs_add_le (u₁ * (min b₁ c₁ - min b₂ c₂)) (v₂ * (a₁ - a₂))]
        _ = u₁ * |min b₁ c₁ - min b₂ c₂| + v₂ * |a₁ - a₂| + u₁ * v₂ * |c₁ - c₂| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hu₁_nn, abs_of_nonneg hv₂_nn,
              abs_of_nonneg (mul_nonneg hu₁_nn hv₂_nn), abs_sub_comm c₂ c₁]
        _ ≤ 1 * (|b₁ - b₂| + |c₁ - c₂|) + 1 * |a₁ - a₂| + 1 * 1 * |c₁ - c₂| := by
            gcongr
        _ = |a₁ - a₂| + |b₁ - b₂| + 2 * |c₁ - c₂| := by ring

private noncomputable def ratioClamp (b c : ℝ) : ℝ :=
  if c ≤ 0 then 1 else min 1 (b / c)

private lemma ratioClamp_eq_min_div_max {σ b c : ℝ} (hσ : 0 < σ) (hb : σ ≤ b) :
    ratioClamp b c = min 1 (b / max σ c) := by
  simp only [ratioClamp]
  split_ifs with hc0
  · have hle : max σ c ≤ b := max_le hb (hc0.trans (hσ.le.trans hb))
    exact (min_eq_left ((one_le_div (lt_max_of_lt_left hσ)).mpr hle)).symm
  · rcases le_total c σ with hcs | hsc
    · rw [max_eq_left hcs]
      have hc_pos : 0 < c := lt_of_not_ge hc0
      have h1 : 1 ≤ b / c := (one_le_div hc_pos).mpr (hcs.trans hb)
      have h2 : 1 ≤ b / σ := (one_le_div hσ).mpr hb
      rw [min_eq_left h1, min_eq_left h2]
    · rw [max_eq_right hsc]

private lemma abs_ratioClamp_sub_le {σ B b₁ c₁ b₂ c₂ : ℝ}
    (hσ : 0 < σ) (hb₁ : σ ≤ b₁) (hb₁B : b₁ ≤ B)
    (hb₂ : σ ≤ b₂) (hb₂B : b₂ ≤ B) :
    |ratioClamp b₁ c₁ - ratioClamp b₂ c₂| ≤
      (1 / σ) * |b₁ - b₂| + (B / σ ^ 2) * |c₁ - c₂| := by
  have hB_nn : 0 ≤ B := (hσ.le.trans hb₁).trans hb₁B
  rw [ratioClamp_eq_min_div_max hσ hb₁, ratioClamp_eq_min_div_max hσ hb₂]
  set d₁ : ℝ := max σ c₁
  set d₂ : ℝ := max σ c₂
  have hd₁ : σ ≤ d₁ := le_max_left σ c₁
  have hd₂ : σ ≤ d₂ := le_max_left σ c₂
  have hd₁_pos : 0 < d₁ := hσ.trans_le hd₁
  have hd₂_pos : 0 < d₂ := hσ.trans_le hd₂
  have hmin_lip : |min 1 (b₁ / d₁) - min 1 (b₂ / d₂)| ≤ |b₁ / d₁ - b₂ / d₂| := by
    have hle : ∀ x y : ℝ, min 1 x - min 1 y ≤ |x - y| := fun x y ↦ by
      rcases le_total 1 y with hy | hy
      · rw [min_eq_left hy]; exact (sub_nonpos.mpr (min_le_left 1 x)).trans (abs_nonneg _)
      · rw [min_eq_right hy]; exact (sub_le_sub_right (min_le_right 1 x) y).trans (le_abs_self _)
    exact abs_sub_le_iff.mpr ⟨hle _ _, by rw [abs_sub_comm]; exact hle _ _⟩
  have hid : b₁ / d₁ - b₂ / d₂ = (b₁ - b₂) / d₁ + b₂ * (d₂ - d₁) / (d₁ * d₂) := by
    field_simp; ring
  have hd_diff : |d₂ - d₁| ≤ |c₁ - c₂| := by
    have hle : ∀ x y : ℝ, max σ x - max σ y ≤ |x - y| := fun x y ↦
      sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left σ y, abs_nonneg (x - y)])
        (by linarith [le_max_right σ y, le_abs_self (x - y)]))
    exact abs_sub_le_iff.mpr ⟨by rw [abs_sub_comm c₁ c₂]; exact hle c₂ c₁, hle c₁ c₂⟩
  refine hmin_lip.trans ?_
  rw [hid]
  calc |(b₁ - b₂) / d₁ + b₂ * (d₂ - d₁) / (d₁ * d₂)|
      ≤ |(b₁ - b₂) / d₁| + |b₂ * (d₂ - d₁) / (d₁ * d₂)| := abs_add_le _ _
    _ = |b₁ - b₂| / d₁ + b₂ * |d₂ - d₁| / (d₁ * d₂) := by
        rw [abs_div, abs_of_pos hd₁_pos, abs_div, abs_mul,
          abs_of_nonneg (hσ.le.trans hb₂), abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
    _ ≤ |b₁ - b₂| / σ + B * |c₁ - c₂| / (σ * σ) := by
        have h1 : |b₁ - b₂| / d₁ ≤ |b₁ - b₂| / σ :=
          div_le_div_of_nonneg_left (abs_nonneg _) hσ hd₁
        have h2 : b₂ * |d₂ - d₁| ≤ B * |c₁ - c₂| :=
          mul_le_mul hb₂B hd_diff (abs_nonneg _) hB_nn
        have h3 : σ * σ ≤ d₁ * d₂ := mul_le_mul hd₁ hd₂ hσ.le hd₁_pos.le
        have h4 : b₂ * |d₂ - d₁| / (d₁ * d₂) ≤ B * |c₁ - c₂| / (σ * σ) :=
          (div_le_div_of_nonneg_right h2 (mul_pos hd₁_pos hd₂_pos).le).trans
            (div_le_div_of_nonneg_left (mul_nonneg hB_nn (abs_nonneg _)) (mul_pos hσ hσ) h3)
        linarith
    _ = (1 / σ) * |b₁ - b₂| + (B / σ ^ 2) * |c₁ - c₂| := by ring

end LipschitzHelpers

namespace TransportationNetwork

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K]
variable (M : TransportationNetwork V E K)

/-! ### 1. Total desired inflow and the non-FIFO allocation rule (Example 3, Eq. (7)) -/

/-- Total unconstrained desired inflow `∑_{h ∈ K} ∑_{l ∈ E} R_{lj}^{(h)} d_l^{(h)}(x_l^{(h)})` into
cell `j`. -/
def desiredInflow (x : E × K → ℝ) (j : E) : ℝ :=
  ∑ h : K, ∑ l : E, M.routing h l j * M.demand l h (x (l, h))
theorem desiredInflow_def (x : E × K → ℝ) (j : E) :
    M.desiredInflow x j = ∑ h : K, ∑ l : E, M.routing h l j * M.demand l h (x (l, h)) := by rfl

theorem desiredInflow_nonneg {x : E × K → ℝ} (hx : x ∈ M.stateSpace) (j : E) :
    0 ≤ M.desiredInflow x j := by
  rw [desiredInflow_def]
  exact Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg ((M.isRoutingMatrix h).nonneg l j)
      ((M.isDemandFunction l h).nonneg ((M.mem_stateSpace_iff.mp hx) (l, h)))

theorem desiredInflow_eq_zero_of_mem_onRamps (x : E × K → ℝ) {j : E}
    (hj : j ∈ M.graph.onRamps) : M.desiredInflow x j = 0 := by
  classical
  rw [desiredInflow_def]
  refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hnotAdj : (l, j) ∉ M.graph.adjacentPairs := by
    rw [DirectedMultigraph.mem_adjacentPairs_iff]
    rintro ⟨htail, hhead⟩
    exact hhead (htail.trans (M.graph.mem_onRamps_iff.mp hj))
  rw [(M.isRoutingMatrix h).eq_zero_of_notMem_adjacentPairs hnotAdj, zero_mul]

theorem demand_routing_le_desiredInflow {x : E × K → ℝ} (hx : x ∈ M.stateSpace)
    (i j : E) (k : K) :
    M.routing k i j * M.demand i k (x (i, k)) ≤ M.desiredInflow x j := by
  rw [desiredInflow_def]
  have hx' := M.mem_stateSpace_iff.mp hx
  have hinner : M.routing k i j * M.demand i k (x (i, k)) ≤
      ∑ l : E, M.routing k l j * M.demand l k (x (l, k)) :=
    Finset.single_le_sum
      (fun l _ ↦ mul_nonneg ((M.isRoutingMatrix k).nonneg l j)
        ((M.isDemandFunction l k).nonneg (hx' (l, k))))
      (Finset.mem_univ i)
  exact hinner.trans (Finset.single_le_sum
    (fun h _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg ((M.isRoutingMatrix h).nonneg l j)
        ((M.isDemandFunction l h).nonneg (hx' (l, h))))
    (Finset.mem_univ k))

theorem exists_lipschitzOnWith_desiredInflow
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    {r : ℝ} (hr : 0 ≤ r) (j : E) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ M.desiredInflow x j)
      {x ∈ M.stateSpace | ∀ p, x p ≤ r} := by
  choose Ld hLd using fun (l : E) (h : K) ↦ (hdem_lip l h).lipschitzOnWith_Icc hr
  let L : ℝ≥0 := ∑ h : K, ∑ l : E,
    ⟨M.routing h l j, (M.isRoutingMatrix h).nonneg l j⟩ * Ld l h
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, desiredInflow_def, desiredInflow_def, ← Finset.sum_sub_distrib]
  calc |∑ h : K, (∑ l : E, M.routing h l j * M.demand l h (x (l, h)) -
          ∑ l : E, M.routing h l j * M.demand l h (y (l, h)))|
      ≤ ∑ h : K, |∑ l : E, M.routing h l j * M.demand l h (x (l, h)) -
          ∑ l : E, M.routing h l j * M.demand l h (y (l, h))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h : K, ∑ l : E,
          M.routing h l j * |M.demand l h (x (l, h)) - M.demand l h (y (l, h))| := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg ((M.isRoutingMatrix h).nonneg l j)]
    _ ≤ ∑ h : K, ∑ l : E, (M.routing h l j * (Ld l h : ℝ)) * dist x y := by
        refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        have h1 := (hLd l h).dist_le_mul (x (l, h))
          ⟨(M.mem_stateSpace_iff.mp hx.1) (l, h), hx.2 (l, h)⟩
          (y (l, h)) ⟨(M.mem_stateSpace_iff.mp hy.1) (l, h), hy.2 (l, h)⟩
        rw [Real.dist_eq, Real.dist_eq] at h1
        have h2 : |x (l, h) - y (l, h)| ≤ dist x y :=
          (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist x y (l, h))
        calc M.routing h l j * |M.demand l h (x (l, h)) - M.demand l h (y (l, h))|
            ≤ M.routing h l j * ((Ld l h : ℝ) * |x (l, h) - y (l, h)|) :=
              mul_le_mul_of_nonneg_left h1 ((M.isRoutingMatrix h).nonneg l j)
          _ ≤ M.routing h l j * ((Ld l h : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (Ld l h).coe_nonneg)
                ((M.isRoutingMatrix h).nonneg l j)
          _ = (M.routing h l j * (Ld l h : ℝ)) * dist x y := by ring
    _ = (L : ℝ) * dist x y := by
        simp only [L, NNReal.coe_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1

/-- Non-FIFO scaling factor `min {1, s_j(∑_h x_j^{(h)}) / D_j^{in}(x)}` at cell `j`
(Example 3, Eq. (7)), equal to `1` when `D_j^{in}(x) ≤ 0`. -/
noncomputable def nonFifoScale (x : E × K → ℝ) (j : E) : ℝ :=
  if M.desiredInflow x j ≤ 0 then 1
  else min 1 (M.supply j (∑ h : K, x (j, h)) / M.desiredInflow x j)
theorem nonFifoScale_def (x : E × K → ℝ) (j : E) :
    M.nonFifoScale x j =
      if M.desiredInflow x j ≤ 0 then 1
      else min 1 (M.supply j (∑ h : K, x (j, h)) / M.desiredInflow x j) := by rfl

theorem nonFifoScale_nonneg {x : E × K → ℝ} (hx : x ∈ M.stateSpace) (j : E) :
    0 ≤ M.nonFifoScale x j := by
  classical
  rw [nonFifoScale_def]
  split_ifs with h
  · exact zero_le_one
  · by_cases hj : j ∈ M.graph.onRamps
    · exact absurd (M.desiredInflow_eq_zero_of_mem_onRamps x hj).le h
    · have hd_pos : 0 < M.desiredInflow x j := lt_of_not_ge h
      have hs_nn : 0 ≤ M.supply j (∑ h : K, x (j, h)) :=
        (M.isSupplyFunction j hj).nonneg
          (Finset.sum_nonneg fun h _ ↦ (M.mem_stateSpace_iff.mp hx) (j, h))
      exact le_min zero_le_one (div_nonneg hs_nn hd_pos.le)

theorem nonFifoScale_le_one (x : E × K → ℝ) (j : E) : M.nonFifoScale x j ≤ 1 := by
  rw [nonFifoScale_def]
  split_ifs with h
  · exact le_rfl
  · exact min_le_left 1 _

theorem nonFifoScale_eq_one_of_mem_freeFlowRegion {x : E × K → ℝ}
    (hx : x ∈ M.freeFlowRegion) (j : E) : M.nonFifoScale x j = 1 := by
  classical
  rw [nonFifoScale_def]
  split_ifs with h
  · rfl
  · by_cases hj : j ∈ M.graph.onRamps
    · exact absurd (M.desiredInflow_eq_zero_of_mem_onRamps x hj).le h
    · have hd_pos : 0 < M.desiredInflow x j := lt_of_not_ge h
      have hlt : M.desiredInflow x j < M.supply j (∑ h : K, x (j, h)) :=
        (M.mem_freeFlowRegion_iff.mp hx).2 j hj
      exact min_eq_left ((one_le_div hd_pos).mpr hlt.le)

/-- Non-FIFO direct cell-to-cell flow allocation rule (Example 3, Eq. (7)):
`f_{ij}^{(k)}(x) = R_{ij}^{(k)} d_i^{(k)}(x_i^{(k)}) min {1, s_j(∑_h x_j^{(h)}) / D_j^{in}(x)}`. -/
noncomputable def nonFifoFlow (x : E × K → ℝ) (i j : E) (k : K) : ℝ :=
  M.routing k i j * M.demand i k (x (i, k)) * M.nonFifoScale x j
theorem nonFifoFlow_def (x : E × K → ℝ) (i j : E) (k : K) :
    M.nonFifoFlow x i j k =
      M.routing k i j * M.demand i k (x (i, k)) * M.nonFifoScale x j := by rfl

private lemma nonFifoFlow_eq_ratioClampMul {x : E × K → ℝ} (hx : x ∈ M.stateSpace)
    (i j : E) (k : K) :
    M.nonFifoFlow x i j k =
      ratioClampMul (M.routing k i j * M.demand i k (x (i, k)))
        (M.supply j (∑ h : K, x (j, h))) (M.desiredInflow x j) := by
  rw [nonFifoFlow_def, nonFifoScale_def, ratioClampMul]
  split_ifs with h
  · have ha_nn : 0 ≤ M.routing k i j * M.demand i k (x (i, k)) :=
      mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
        ((M.isDemandFunction i k).nonneg ((M.mem_stateSpace_iff.mp hx) (i, k)))
    have ha_le : M.routing k i j * M.demand i k (x (i, k)) ≤ 0 :=
      (M.demand_routing_le_desiredInflow hx i j k).trans h
    rw [le_antisymm ha_le ha_nn, mul_one]
  · ring

theorem exists_lipschitzOnWith_nonFifoFlow
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    {r : ℝ} (hr : 0 ≤ r) (i j : E) (k : K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ M.nonFifoFlow x i j k)
      {x ∈ M.stateSpace | ∀ p, x p ≤ r} := by
  classical
  obtain ⟨Ld, hLd⟩ := (hdem_lip i k).lipschitzOnWith_Icc hr
  obtain ⟨Lc, hLc⟩ := M.exists_lipschitzOnWith_desiredInflow hdem_lip hr j
  by_cases hj : j ∈ M.graph.onRamps
  · refine ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hnotAdj : (i, j) ∉ M.graph.adjacentPairs := by
      rw [DirectedMultigraph.mem_adjacentPairs_iff]
      rintro ⟨htail, hhead⟩
      exact hhead (htail.trans (M.graph.mem_onRamps_iff.mp hj))
    have hr0 : M.routing k i j = 0 :=
      (M.isRoutingMatrix k).eq_zero_of_notMem_adjacentPairs hnotAdj
    simp [nonFifoFlow_def, hr0]
  · obtain ⟨Ls, hLs⟩ := (M.isSupplyFunction j hj).lipschitzOnWith
    let La : ℝ≥0 := ⟨M.routing k i j, (M.isRoutingMatrix k).nonneg i j⟩ * Ld
    let Lb : ℝ≥0 := Ls * ⟨(Fintype.card K : ℝ), Nat.cast_nonneg _⟩
    refine ⟨La + Lb + 2 * Lc, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hx' := M.mem_stateSpace_iff.mp hx.1
    have hy' := M.mem_stateSpace_iff.mp hy.1
    rw [Real.dist_eq, M.nonFifoFlow_eq_ratioClampMul hx.1, M.nonFifoFlow_eq_ratioClampMul hy.1]
    have ha_x : 0 ≤ M.routing k i j * M.demand i k (x (i, k)) :=
      mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
        ((M.isDemandFunction i k).nonneg (hx' (i, k)))
    have ha_y : 0 ≤ M.routing k i j * M.demand i k (y (i, k)) :=
      mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
        ((M.isDemandFunction i k).nonneg (hy' (i, k)))
    have hb_x : 0 ≤ M.supply j (∑ h : K, x (j, h)) :=
      (M.isSupplyFunction j hj).nonneg (Finset.sum_nonneg fun h _ ↦ hx' (j, h))
    have hb_y : 0 ≤ M.supply j (∑ h : K, y (j, h)) :=
      (M.isSupplyFunction j hj).nonneg (Finset.sum_nonneg fun h _ ↦ hy' (j, h))
    have hdiff := abs_ratioClampMul_sub_le ha_x (M.demand_routing_le_desiredInflow hx.1 i j k) hb_x
      ha_y (M.demand_routing_le_desiredInflow hy.1 i j k) hb_y
    have hda : |M.routing k i j * M.demand i k (x (i, k)) -
        M.routing k i j * M.demand i k (y (i, k))| ≤ (La : ℝ) * dist x y := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ((M.isRoutingMatrix k).nonneg i j)]
      have h1 := hLd.dist_le_mul (x (i, k)) ⟨hx' (i, k), hx.2 (i, k)⟩
        (y (i, k)) ⟨hy' (i, k), hy.2 (i, k)⟩
      rw [Real.dist_eq, Real.dist_eq] at h1
      have h2 : |x (i, k) - y (i, k)| ≤ dist x y :=
        (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist x y (i, k))
      have h3 : M.routing k i j * |M.demand i k (x (i, k)) - M.demand i k (y (i, k))| ≤
          M.routing k i j * ((Ld : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h2 Ld.coe_nonneg))
          ((M.isRoutingMatrix k).nonneg i j)
      refine h3.trans_eq ?_
      change M.routing k i j * (↑Ld * dist x y) = (M.routing k i j * ↑Ld) * dist x y
      ring
    have hdb : |M.supply j (∑ h : K, x (j, h)) - M.supply j (∑ h : K, y (j, h))| ≤
        (Lb : ℝ) * dist x y := by
      have hxsum : ∑ h : K, x (j, h) ∈ Ici 0 := Finset.sum_nonneg fun h _ ↦ hx' (j, h)
      have hysum : ∑ h : K, y (j, h) ∈ Ici 0 := Finset.sum_nonneg fun h _ ↦ hy' (j, h)
      have h1 := hLs.dist_le_mul _ hxsum _ hysum
      rw [Real.dist_eq, Real.dist_eq] at h1
      have h2 : |∑ h : K, x (j, h) - ∑ h : K, y (j, h)| ≤ (Fintype.card K : ℝ) * dist x y := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ h : K, (x (j, h) - y (j, h))|
            ≤ ∑ h : K, |x (j, h) - y (j, h)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _h : K, dist x y :=
              Finset.sum_le_sum fun h _ ↦
                (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist x y (j, h))
          _ = (Fintype.card K : ℝ) * dist x y := by simp
      have h3 : |M.supply j (∑ h : K, x (j, h)) - M.supply j (∑ h : K, y (j, h))| ≤
          (Ls : ℝ) * ((Fintype.card K : ℝ) * dist x y) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 Ls.coe_nonneg)
      refine h3.trans_eq ?_
      change ↑Ls * (↑(Fintype.card K) * dist x y) = (↑Ls * ↑(Fintype.card K)) * dist x y
      ring
    have hdc : |M.desiredInflow x j - M.desiredInflow y j| ≤ (Lc : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using hLc.dist_le_mul x hx y hy
    calc |ratioClampMul (M.routing k i j * M.demand i k (x (i, k)))
            (M.supply j (∑ h : K, x (j, h))) (M.desiredInflow x j) -
          ratioClampMul (M.routing k i j * M.demand i k (y (i, k)))
            (M.supply j (∑ h : K, y (j, h))) (M.desiredInflow y j)|
        ≤ (La : ℝ) * dist x y + (Lb : ℝ) * dist x y + 2 * ((Lc : ℝ) * dist x y) := by linarith
      _ = ((La + Lb + 2 * Lc : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- The Multi-Commodity Dynamical Flow Network governed by the non-FIFO allocation rule
(Example 3, Eq. (7)). -/
noncomputable def nonFifoNetwork {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k)) :
    DynamicalFlowNetwork M where
  inflow := lam
  isExogenousInflow := hlam
  flow := M.nonFifoFlow
  flow_nonneg x hx i j k := by
    rw [nonFifoFlow_def]
    exact mul_nonneg (mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
      ((M.isDemandFunction i k).nonneg ((M.mem_stateSpace_iff.mp hx) (i, k))))
      (M.nonFifoScale_nonneg hx j)
  flow_le_demand_routing x hx i j k := by
    rw [nonFifoFlow_def]
    exact mul_le_of_le_one_right
      (mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
        ((M.isDemandFunction i k).nonneg ((M.mem_stateSpace_iff.mp hx) (i, k))))
      (M.nonFifoScale_le_one x j)
  supply_constraint x hx j hj := by
    simp only [nonFifoFlow_def, ← Finset.sum_mul, ← desiredInflow_def]
    rw [nonFifoScale_def]
    split_ifs with h
    · have h0 : M.desiredInflow x j = 0 := le_antisymm h (M.desiredInflow_nonneg hx j)
      rw [h0, zero_mul]
      exact (M.isSupplyFunction j hj).nonneg
        (Finset.sum_nonneg fun k _ ↦ (M.mem_stateSpace_iff.mp hx) (j, k))
    · have hd_pos : 0 < M.desiredInflow x j := lt_of_not_ge h
      calc M.desiredInflow x j * min 1 (M.supply j (∑ h : K, x (j, h)) / M.desiredInflow x j)
          ≤ M.desiredInflow x j * (M.supply j (∑ h : K, x (j, h)) / M.desiredInflow x j) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hd_pos.le
        _ = M.supply j (∑ h : K, x (j, h)) := mul_div_cancel₀ _ hd_pos.ne'
  freeFlow_eq x hx i j k := by
    rw [nonFifoFlow_def, M.nonFifoScale_eq_one_of_mem_freeFlowRegion hx j, mul_one]
  flow_locallyLipschitzOn r hr i j k := M.exists_lipschitzOnWith_nonFifoFlow hdem_lip hr i j k
  offRamp_demand_locallyLipschitzOn i _ k := hdem_lip i k

@[simp] theorem nonFifoNetwork_inflow {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k)) :
    (M.nonFifoNetwork hlam hdem_lip).inflow = lam := by rfl

@[simp] theorem nonFifoNetwork_flow {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k)) :
    (M.nonFifoNetwork hlam hdem_lip).flow = M.nonFifoFlow := by rfl

/-! ### 2. The FIFO allocation rule (Example 2) -/

/-- The Finset of downstream cells `j` to which cell `i` routes positive flow for at least one
commodity `k`. -/
noncomputable def positiveOutCells (i : E) : Finset E :=
  @Finset.filter E (fun j : E ↦ ∃ k : K, 0 < M.routing k i j)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
theorem positiveOutCells_def (i : E) :
    M.positiveOutCells i =
      @Finset.filter E (fun j : E ↦ ∃ k : K, 0 < M.routing k i j)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl
@[simp] theorem mem_positiveOutCells_iff (i j : E) :
    j ∈ M.positiveOutCells i ↔ ∃ k : K, 0 < M.routing k i j := by
  simp [positiveOutCells]

/-- FIFO scaling factor `γ_i^F(x) ∈ [0, 1]` from Example 2, equal to the minimum
of `1` and `nonFifoScale x j` over all downstream cells `j` with `∃ k, R_{ij}^{(k)} > 0`. -/
noncomputable def fifoFactor (x : E × K → ℝ) (i : E) : ℝ :=
  (insert (1 : ℝ) ((M.positiveOutCells i).image (M.nonFifoScale x))).inf'
    (Finset.insert_nonempty _ _) id
theorem fifoFactor_def (x : E × K → ℝ) (i : E) :
    M.fifoFactor x i =
      (insert (1 : ℝ) ((M.positiveOutCells i).image (M.nonFifoScale x))).inf'
        (Finset.insert_nonempty _ _) id := by rfl

theorem fifoFactor_nonneg {x : E × K → ℝ} (hx : x ∈ M.stateSpace) (i : E) :
    0 ≤ M.fifoFactor x i := by
  rw [fifoFactor_def, Finset.le_inf'_iff]
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact zero_le_one
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
    exact M.nonFifoScale_nonneg hx j

theorem fifoFactor_le_one (x : E × K → ℝ) (i : E) : M.fifoFactor x i ≤ 1 := by
  rw [fifoFactor_def]
  exact Finset.inf'_le id (Finset.mem_insert_self 1 _)

theorem fifoFactor_le_nonFifoScale {x : E × K → ℝ} {i j : E} {k : K}
    (hk : 0 < M.routing k i j) : M.fifoFactor x i ≤ M.nonFifoScale x j := by
  rw [fifoFactor_def]
  refine Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
  simp only [positiveOutCells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, hk⟩

theorem fifoFactor_eq_one_of_mem_freeFlowRegion {x : E × K → ℝ}
    (hx : x ∈ M.freeFlowRegion) (i : E) : M.fifoFactor x i = 1 := by
  refine le_antisymm (M.fifoFactor_le_one x i) ?_
  rw [fifoFactor_def, Finset.le_inf'_iff]
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact le_rfl
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
    exact (M.nonFifoScale_eq_one_of_mem_freeFlowRegion hx j).ge

/-- FIFO direct cell-to-cell flow allocation rule (Example 2):
`f_{ij}^{(k)}(x) = γ_i^F(x) R_{ij}^{(k)} d_i^{(k)}(x_i^{(k)})`. -/
noncomputable def fifoFlow (x : E × K → ℝ) (i j : E) (k : K) : ℝ :=
  M.fifoFactor x i * (M.routing k i j * M.demand i k (x (i, k)))
theorem fifoFlow_def (x : E × K → ℝ) (i j : E) (k : K) :
    M.fifoFlow x i j k =
      M.fifoFactor x i * (M.routing k i j * M.demand i k (x (i, k))) := by rfl

theorem fifoFlow_le_nonFifoFlow {x : E × K → ℝ} (hx : x ∈ M.stateSpace) (i j : E) (k : K) :
    M.fifoFlow x i j k ≤ M.nonFifoFlow x i j k := by
  rw [fifoFlow_def, nonFifoFlow_def, mul_comm (M.fifoFactor x i)]
  have ha_nn : 0 ≤ M.routing k i j * M.demand i k (x (i, k)) :=
    mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
      ((M.isDemandFunction i k).nonneg ((M.mem_stateSpace_iff.mp hx) (i, k)))
  rcases ((M.isRoutingMatrix k).nonneg i j).eq_or_lt with hr0 | hr_pos
  · simp [← hr0]
  · exact mul_le_mul_of_nonneg_left (M.fifoFactor_le_nonFifoScale hr_pos) ha_nn

private lemma exists_lipschitzOnWith_nonFifoScale_of_supply_pos
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    (hs_pos : ∀ j ∉ M.graph.onRamps, ∀ ξ ≥ 0, 0 < M.supply j ξ)
    {r : ℝ} (hr : 0 ≤ r) (j : E) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ M.nonFifoScale x j)
      {x ∈ M.stateSpace | ∀ p, x p ≤ r} := by
  classical
  by_cases hj : j ∈ M.graph.onRamps
  · refine ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have h1 : M.nonFifoScale x j = 1 := by
      rw [nonFifoScale_def, M.desiredInflow_eq_zero_of_mem_onRamps x hj]; simp
    have h2 : M.nonFifoScale y j = 1 := by
      rw [nonFifoScale_def, M.desiredInflow_eq_zero_of_mem_onRamps y hj]; simp
    simp [h1, h2]
  · obtain ⟨Ls, hLs⟩ := (M.isSupplyFunction j hj).lipschitzOnWith
    obtain ⟨Lc, hLc⟩ := M.exists_lipschitzOnWith_desiredInflow hdem_lip hr j
    let R_sum : ℝ := (Fintype.card K : ℝ) * r
    have hR_nn : 0 ≤ R_sum := mul_nonneg (Nat.cast_nonneg _) hr
    have hs_cont : ContinuousOn (M.supply j) (Icc 0 R_sum) :=
      hLs.continuousOn.mono Icc_subset_Ici_self
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr hR_nn⟩ hs_cont
    set σ : ℝ := M.supply j ξ₀
    have hσ : 0 < σ := hs_pos j hj ξ₀ hξ₀_mem.1
    set B : ℝ := M.supply j 0
    have hB_nn : 0 ≤ B := (M.isSupplyFunction j hj).nonneg le_rfl
    let L : ℝ≥0 :=
      ⟨(1 / σ) * ((Ls : ℝ) * (Fintype.card K : ℝ)) + (B / σ ^ 2) * (Lc : ℝ), by positivity⟩
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hx' := M.mem_stateSpace_iff.mp hx.1
    have hy' := M.mem_stateSpace_iff.mp hy.1
    rw [Real.dist_eq]
    have hx_sum_mem : ∑ h : K, x (j, h) ∈ Icc 0 R_sum :=
      ⟨Finset.sum_nonneg fun h _ ↦ hx' (j, h),
        (Finset.sum_le_sum fun h _ ↦ hx.2 (j, h)).trans_eq (by simp [R_sum])⟩
    have hy_sum_mem : ∑ h : K, y (j, h) ∈ Icc 0 R_sum :=
      ⟨Finset.sum_nonneg fun h _ ↦ hy' (j, h),
        (Finset.sum_le_sum fun h _ ↦ hy.2 (j, h)).trans_eq (by simp [R_sum])⟩
    have hb₁ : σ ≤ M.supply j (∑ h : K, x (j, h)) := hξ₀_min hx_sum_mem
    have hb₂ : σ ≤ M.supply j (∑ h : K, y (j, h)) := hξ₀_min hy_sum_mem
    have hb₁B : M.supply j (∑ h : K, x (j, h)) ≤ B :=
      (M.isSupplyFunction j hj).antitoneOn le_rfl hx_sum_mem.1 hx_sum_mem.1
    have hb₂B : M.supply j (∑ h : K, y (j, h)) ≤ B :=
      (M.isSupplyFunction j hj).antitoneOn le_rfl hy_sum_mem.1 hy_sum_mem.1
    have hdiff := abs_ratioClamp_sub_le (c₁ := M.desiredInflow x j) (c₂ := M.desiredInflow y j)
      hσ hb₁ hb₁B hb₂ hb₂B
    have hdb : |M.supply j (∑ h : K, x (j, h)) - M.supply j (∑ h : K, y (j, h))| ≤
        (Ls : ℝ) * (Fintype.card K : ℝ) * dist x y := by
      have h1 := hLs.dist_le_mul _ hx_sum_mem.1 _ hy_sum_mem.1
      rw [Real.dist_eq, Real.dist_eq] at h1
      have h2 : |∑ h : K, x (j, h) - ∑ h : K, y (j, h)| ≤ (Fintype.card K : ℝ) * dist x y := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ h : K, (x (j, h) - y (j, h))|
            ≤ ∑ h : K, |x (j, h) - y (j, h)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _h : K, dist x y :=
              Finset.sum_le_sum fun h _ ↦
                (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist x y (j, h))
          _ = (Fintype.card K : ℝ) * dist x y := by simp
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 Ls.coe_nonneg)).trans_eq (by ring)
    have hdc : |M.desiredInflow x j - M.desiredInflow y j| ≤ (Lc : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using hLc.dist_le_mul x hx y hy
    have hscale_eq : ∀ z : E × K → ℝ, M.nonFifoScale z j =
        ratioClamp (M.supply j (∑ h : K, z (j, h))) (M.desiredInflow z j) := fun _ ↦ rfl
    rw [hscale_eq x, hscale_eq y]
    calc |ratioClamp (M.supply j (∑ h : K, x (j, h))) (M.desiredInflow x j) -
          ratioClamp (M.supply j (∑ h : K, y (j, h))) (M.desiredInflow y j)|
        ≤ (1 / σ) * |M.supply j (∑ h : K, x (j, h)) - M.supply j (∑ h : K, y (j, h))| +
            (B / σ ^ 2) * |M.desiredInflow x j - M.desiredInflow y j| := hdiff
      _ ≤ (1 / σ) * ((Ls : ℝ) * (Fintype.card K : ℝ) * dist x y) +
            (B / σ ^ 2) * ((Lc : ℝ) * dist x y) := by gcongr
      _ = (L : ℝ) * dist x y := by
          change 1 / σ * (↑Ls * ↑(Fintype.card K) * dist x y) + B / σ ^ 2 * (↑Lc * dist x y) =
            (1 / σ * (↑Ls * ↑(Fintype.card K)) + B / σ ^ 2 * ↑Lc) * dist x y
          ring

theorem exists_lipschitzOnWith_fifoFlow_of_supply_pos
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    (hs_pos : ∀ j ∉ M.graph.onRamps, ∀ ξ ≥ 0, 0 < M.supply j ξ)
    {r : ℝ} (hr : 0 ≤ r) (i j : E) (k : K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ M.fifoFlow x i j k)
      {x ∈ M.stateSpace | ∀ p, x p ≤ r} := by
  obtain ⟨Ld, hLd⟩ := (hdem_lip i k).lipschitzOnWith_Icc hr
  choose Lsc hLsc using fun j' : E ↦
    M.exists_lipschitzOnWith_nonFifoScale_of_supply_pos hdem_lip hs_pos hr j'
  let Lγ : ℝ≥0 := ∑ j' ∈ M.positiveOutCells i, Lsc j'
  let La : ℝ≥0 := ⟨M.routing k i j, (M.isRoutingMatrix k).nonneg i j⟩ * Ld
  let Ma : ℝ := M.routing k i j * M.demand i k r
  have hMa_nn : 0 ≤ Ma :=
    mul_nonneg ((M.isRoutingMatrix k).nonneg i j) ((M.isDemandFunction i k).nonneg hr)
  refine ⟨La + ⟨Ma, hMa_nn⟩ * Lγ, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx' := M.mem_stateSpace_iff.mp hx.1
  have hy' := M.mem_stateSpace_iff.mp hy.1
  have hγ_lip : |M.fifoFactor x i - M.fifoFactor y i| ≤ (Lγ : ℝ) * dist x y := by
    have honeside : ∀ u v : E × K → ℝ, u ∈ {z ∈ M.stateSpace | ∀ p, z p ≤ r} →
        v ∈ {z ∈ M.stateSpace | ∀ p, z p ≤ r} →
        M.fifoFactor u i - M.fifoFactor v i ≤ (Lγ : ℝ) * dist u v := by
      intro u v hu hv
      rw [fifoFactor_def, fifoFactor_def]
      obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_inf'
        (s := insert (1 : ℝ) ((M.positiveOutCells i).image (M.nonFifoScale v)))
        (Finset.insert_nonempty _ _) id
      dsimp only [id_eq] at hw_eq
      rw [hw_eq]
      rcases Finset.mem_insert.mp hw_mem with rfl | hw'
      · have hu_le : M.fifoFactor u i ≤ 1 := M.fifoFactor_le_one u i
        rw [fifoFactor_def] at hu_le
        have h0 : 0 ≤ (Lγ : ℝ) * dist u v := mul_nonneg Lγ.coe_nonneg dist_nonneg
        linarith
      · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hw'
        have hu_le : (insert (1 : ℝ) ((M.positiveOutCells i).image (M.nonFifoScale u))).inf'
            (Finset.insert_nonempty _ _) id ≤ M.nonFifoScale u j' :=
          Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j', hj', rfl⟩))
        have h1 := (hLsc j').dist_le_mul u hu v hv
        rw [Real.dist_eq] at h1
        have hLsc_le : (Lsc j' : ℝ) ≤ (Lγ : ℝ) := by
          simp only [Lγ, NNReal.coe_sum]
          exact Finset.single_le_sum (fun m _ ↦ (Lsc m).coe_nonneg) hj'
        calc (insert (1 : ℝ) ((M.positiveOutCells i).image (M.nonFifoScale u))).inf'
                (Finset.insert_nonempty _ _) id - M.nonFifoScale v j'
            ≤ M.nonFifoScale u j' - M.nonFifoScale v j' := by linarith
          _ ≤ |M.nonFifoScale u j' - M.nonFifoScale v j'| := le_abs_self _
          _ ≤ (Lsc j' : ℝ) * dist u v := h1
          _ ≤ (Lγ : ℝ) * dist u v := mul_le_mul_of_nonneg_right hLsc_le dist_nonneg
    exact abs_sub_le_iff.mpr ⟨honeside x y hx hy, by rw [dist_comm]; exact honeside y x hy hx⟩
  have hda : |M.routing k i j * M.demand i k (x (i, k)) -
      M.routing k i j * M.demand i k (y (i, k))| ≤ (La : ℝ) * dist x y := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ((M.isRoutingMatrix k).nonneg i j)]
    have h1 := hLd.dist_le_mul (x (i, k)) ⟨hx' (i, k), hx.2 (i, k)⟩
      (y (i, k)) ⟨hy' (i, k), hy.2 (i, k)⟩
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 : |x (i, k) - y (i, k)| ≤ dist x y :=
      (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist x y (i, k))
    have h3 : M.routing k i j * |M.demand i k (x (i, k)) - M.demand i k (y (i, k))| ≤
        M.routing k i j * ((Ld : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h2 Ld.coe_nonneg))
        ((M.isRoutingMatrix k).nonneg i j)
    refine h3.trans_eq ?_
    change M.routing k i j * (↑Ld * dist x y) = (M.routing k i j * ↑Ld) * dist x y
    ring
  have hay_nn : 0 ≤ M.routing k i j * M.demand i k (y (i, k)) :=
    mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
      ((M.isDemandFunction i k).nonneg (hy' (i, k)))
  have hay_le : M.routing k i j * M.demand i k (y (i, k)) ≤ Ma :=
    mul_le_mul_of_nonneg_left
      ((M.isDemandFunction i k).monotoneOn (hy' (i, k)) hr (hy.2 (i, k)))
      ((M.isRoutingMatrix k).nonneg i j)
  rw [Real.dist_eq, fifoFlow_def, fifoFlow_def]
  set ax : ℝ := M.routing k i j * M.demand i k (x (i, k))
  set ay : ℝ := M.routing k i j * M.demand i k (y (i, k))
  have hid : M.fifoFactor x i * ax - M.fifoFactor y i * ay =
      M.fifoFactor x i * (ax - ay) + (M.fifoFactor x i - M.fifoFactor y i) * ay := by ring
  rw [hid]
  calc |M.fifoFactor x i * (ax - ay) + (M.fifoFactor x i - M.fifoFactor y i) * ay|
      ≤ |M.fifoFactor x i * (ax - ay)| + |(M.fifoFactor x i - M.fifoFactor y i) * ay| :=
        abs_add_le _ _
    _ = M.fifoFactor x i * |ax - ay| + |M.fifoFactor x i - M.fifoFactor y i| * ay := by
        rw [abs_mul, abs_mul, abs_of_nonneg (M.fifoFactor_nonneg hx.1 i), abs_of_nonneg hay_nn]
    _ ≤ 1 * ((La : ℝ) * dist x y) + ((Lγ : ℝ) * dist x y) * Ma := by
        gcongr
        exact M.fifoFactor_le_one x i
    _ = ((La + ⟨Ma, hMa_nn⟩ * Lγ : ℝ≥0) : ℝ) * dist x y := by
        change 1 * (↑La * dist x y) + ↑Lγ * dist x y * Ma = (↑La + Ma * ↑Lγ) * dist x y
        ring

/-- The Multi-Commodity Dynamical Flow Network governed by the FIFO allocation rule
(Example 2), for transportation networks whose supply functions remain strictly positive. -/
noncomputable def fifoNetwork {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    (hs_pos : ∀ j ∉ M.graph.onRamps, ∀ ξ ≥ 0, 0 < M.supply j ξ) :
    DynamicalFlowNetwork M where
  inflow := lam
  isExogenousInflow := hlam
  flow := M.fifoFlow
  flow_nonneg x hx i j k := by
    rw [fifoFlow_def]
    exact mul_nonneg (M.fifoFactor_nonneg hx i)
      (mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
        ((M.isDemandFunction i k).nonneg ((M.mem_stateSpace_iff.mp hx) (i, k))))
  flow_le_demand_routing x hx i j k := by
    rw [fifoFlow_def]
    exact mul_le_of_le_one_left
      (mul_nonneg ((M.isRoutingMatrix k).nonneg i j)
        ((M.isDemandFunction i k).nonneg ((M.mem_stateSpace_iff.mp hx) (i, k))))
      (M.fifoFactor_le_one x i)
  supply_constraint x hx j hj := by
    calc ∑ k : K, ∑ i : E, M.fifoFlow x i j k
        ≤ ∑ k : K, ∑ i : E, M.nonFifoFlow x i j k :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ M.fifoFlow_le_nonFifoFlow hx i j k
      _ ≤ M.supply j (∑ k : K, x (j, k)) :=
          (M.nonFifoNetwork hlam hdem_lip).supply_constraint x hx j hj
  freeFlow_eq x hx i j k := by
    rw [fifoFlow_def, M.fifoFactor_eq_one_of_mem_freeFlowRegion hx i, one_mul]
  flow_locallyLipschitzOn r hr i j k :=
    M.exists_lipschitzOnWith_fifoFlow_of_supply_pos hdem_lip hs_pos hr i j k
  offRamp_demand_locallyLipschitzOn i _ k := hdem_lip i k

@[simp] theorem fifoNetwork_inflow {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    (hs_pos : ∀ j ∉ M.graph.onRamps, ∀ ξ ≥ 0, 0 < M.supply j ξ) :
    (M.fifoNetwork hlam hdem_lip hs_pos).inflow = lam := by rfl

@[simp] theorem fifoNetwork_flow {lam : E × K → ℝ} (hlam : M.IsExogenousInflow lam)
    (hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k))
    (hs_pos : ∀ j ∉ M.graph.onRamps, ∀ ξ ≥ 0, 0 < M.supply j ξ) :
    (M.fifoNetwork hlam hdem_lip hs_pos).flow = M.fifoFlow := by rfl

end TransportationNetwork

end Papers.arxiv_2508_17804
