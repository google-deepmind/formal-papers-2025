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

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Counterexample Witnesses for Section II–III Hypotheses

Compiling counterexample witnesses documenting three subtle boundary conditions in Sipione and
Como (`arXiv:2508.17804v1`):

1. `corollary2_counterexample`: shows that the per-cell inequality
   `∑_k d_i^{(k)}(x_i^{(k)}) < s_i(∑_k x_i^{(k)})` holding for all `x ∈ M.stateSpace` and `i ∈ E`
   (Section III, Corollary 2) does not imply `M.freeFlowRegion = M.stateSpace`,
   `M.freeFlowRadius x^* = ⊤`, or global asymptotic stability of `x^*`.
2. `literalStabilityRegion_counterexample`: shows that omitting the on-ramp demand-range condition
   `transportedFlow lam k i ∈ demand i k '' Ici 0` in Eq. (9) allows inflows
   `lam ∈ M.literalStabilityRegion \ M.stabilityRegion` admitting no free-flow equilibrium.
3. `fifoFactor_discontinuous_at_zero_supply` and `fifoFlow_discontinuous_at_zero_supply`: show that
   if a downstream supply vanishes `s_j(∑_k x_j^{(k)}) = 0`, both the FIFO scaling factor
   `γ_i^F(x)` and the FIFO direct flow `f_{ij}^{(k)}(x)` itself (Example 2) can be discontinuous
   at `D_j^{in}(x) = 0`.

## Main declarations

* `Papers.arxiv_2508_17804.corollary2_counterexample`.
* `Papers.arxiv_2508_17804.literalStabilityRegion_counterexample`.
* `Papers.arxiv_2508_17804.fifoFactor_discontinuous_at_zero_supply`.
* `Papers.arxiv_2508_17804.fifoFlow_discontinuous_at_zero_supply`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`):
* Section III, Corollary 2: `corollary2_counterexample`.
* Section III, Definition 3(ii) and Proposition 1: `literalStabilityRegion_counterexample`.
* Section II.B, Example 2: `fifoFactor_discontinuous_at_zero_supply`,
  `fifoFlow_discontinuous_at_zero_supply`.
-/

public section

open Filter Function Metric Set Topology
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

section Counterexamples

private noncomputable def satDemand (α : ℝ) (ξ : ℝ) : ℝ := α * ξ / (1 + ξ)

private lemma isLocallyLipschitzOnIci_satDemand {α : ℝ} (hα : 0 < α) :
    IsLocallyLipschitzOnIci (satDemand α) := by
  rw [isLocallyLipschitzOnIci_iff]
  intro _ _
  refine ⟨⟨α, hα.le⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, satDemand, satDemand]
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hid : α * x / (1 + x) - α * y / (1 + y) = α * (x - y) / ((1 + x) * (1 + y)) := by
    field_simp; ring
  rw [hid, abs_div, abs_mul, abs_of_pos hα, abs_of_pos (mul_pos hx1 hy1)]
  have hden : 1 ≤ (1 + x) * (1 + y) := by nlinarith
  exact div_le_self (mul_nonneg hα.le (abs_nonneg _)) hden

private lemma isDemandFunction_satDemand {α : ℝ} (hα : 0 < α) :
    IsDemandFunction (satDemand α) := by
  rw [isDemandFunction_iff]
  refine ⟨by simp [satDemand], fun ξ hξ ↦ ⟨α / (1 + ξ) ^ 2, by positivity, ?_⟩⟩
  have hξ0 : 0 ≤ ξ := hξ
  have hden : 1 + ξ ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ α * x) α ξ := by
    simpa using (hasDerivAt_id ξ).const_mul α
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 ξ := by
    simpa using (hasDerivAt_id ξ).const_add (1 : ℝ)
  have hq := (hd1.fun_div hd2 hden).congr_deriv
    (by field_simp [hden]; ring : (α * (1 + ξ) - α * ξ * 1) / (1 + ξ) ^ 2 = α / (1 + ξ) ^ 2)
  exact hq.hasDerivWithinAt

private noncomputable def satSupply (c : ℝ) (ξ : ℝ) : ℝ := c + 1 / (1 + ξ)

private lemma isSupplyFunction_satSupply {c : ℝ} (hc : 0 ≤ c) :
    IsSupplyFunction (satSupply c) := by
  rw [isSupplyFunction_iff]
  refine ⟨fun ξ hξ ↦ by dsimp [satSupply]; positivity,
    ⟨1, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩,
    by dsimp [satSupply]; positivity, fun x hx y _ hxy ↦ ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, satSupply, satSupply]
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hx1 : 0 < 1 + x := by linarith
    have hy1 : 0 < 1 + y := by linarith
    have hid : c + 1 / (1 + x) - (c + 1 / (1 + y)) = (y - x) / ((1 + x) * (1 + y)) := by
      field_simp; ring
    rw [hid, abs_div, abs_of_pos (mul_pos hx1 hy1), abs_sub_comm]
    have hden : 1 ≤ (1 + x) * (1 + y) := by nlinarith
    exact div_le_self (abs_nonneg _) hden
  · dsimp [satSupply]
    have hx0 : 0 ≤ x := hx
    have hx1 : 0 < 1 + x := by linarith
    linarith [div_le_div_of_nonneg_left zero_le_one hx1 (by linarith : 1 + x ≤ 1 + y)]

private def twoCellGraph : DirectedMultigraph (Fin 2) (Fin 2) where
  tail := ![0, 1]
  head := ![1, 0]
  tail_ne_head := by decide
  world := 0

private lemma isRoutingMatrix_twoCell :
    IsRoutingMatrix twoCellGraph (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i j; by_cases h : i = 0 ∧ j = 1 <;> simp [h]
  · intro i j hij
    rw [DirectedMultigraph.mem_adjacentPairs_iff] at hij
    fin_cases i <;> fin_cases j <;> simp_all [twoCellGraph]
  · intro i hi
    rw [DirectedMultigraph.mem_offRamps_iff] at hi
    fin_cases i
    · simp
    · exact absurd rfl hi
  · intro i hi
    rw [DirectedMultigraph.mem_offRamps_iff] at hi
    fin_cases i
    · simp [twoCellGraph] at hi
    · simp
  · intro i₀; fin_cases i₀
    · exact ⟨1, ![0, 1], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp⟩
    · exact ⟨0, ![1], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp⟩

/-- **Counterexample to the literal Corollary 2 hypothesis**: on a two-cell single-commodity
network with `d_0(ξ) = 4ξ/(1+ξ)`, `s_0(ξ) = 5 + 1/(1+ξ)`, `d_1(ξ) = ξ/(2(1+ξ))`, and
`s_1(ξ) = 1 + 1/(1+ξ)`, the inflow `lam = ![1/4, 0]` belongs to `M.stabilityRegion` and the local
cell inequality `∑_k d_i^{(k)}(x_i^{(k)}) < s_i(∑_k x_i^{(k)})` holds for every `x ∈ M.stateSpace`
and `i : Fin 2` (hence along every trajectory for all `t ≥ 0`). Yet `M.freeFlowRegion ≠
M.stateSpace` and `M.freeFlowRadius x^* < ⊤`, and an admissible MDFN on `M` fails global asymptotic
stability of `x^*`. -/
theorem corollary2_counterexample :
    ∃ (M : TransportationNetwork (Fin 2) (Fin 2) (Fin 1))
      (lam : Fin 2 × Fin 1 → ℝ) (N : DynamicalFlowNetwork M),
      N.inflow = lam ∧
      lam ∈ M.stabilityRegion ∧
      (∀ x ∈ M.stateSpace, ∀ i : Fin 2,
        ∑ k : Fin 1, M.demand i k (x (i, k)) < M.supply i (∑ k : Fin 1, x (i, k))) ∧
      M.freeFlowRegion ≠ M.stateSpace ∧
      M.freeFlowRadius (M.freeFlowEquilibrium lam) < ⊤ ∧
      ¬ N.IsGloballyAsymptoticallyStable (M.freeFlowEquilibrium lam) := by
  let M : TransportationNetwork (Fin 2) (Fin 2) (Fin 1) :=
    { graph := twoCellGraph
      nonempty_cells := ⟨0⟩
      nonempty_commodities := ⟨0⟩
      supply := fun i ↦ if i = 0 then satSupply 5 else satSupply 1
      demand := fun i _ ↦ if i = 0 then satDemand 4 else satDemand (1 / 2)
      routing := fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
      isSupplyFunction := fun i _ ↦ by
        split_ifs <;> exact isSupplyFunction_satSupply (by norm_num)
      isDemandFunction := fun i _ ↦ by
        split_ifs <;> exact isDemandFunction_satDemand (by norm_num)
      isRoutingMatrix := fun _ ↦ isRoutingMatrix_twoCell }
  let lam : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 / 4 else 0
  have hlam : M.IsExogenousInflow lam := by
    rw [TransportationNetwork.isExogenousInflow_iff]
    refine ⟨fun p ↦ ?_, fun i hi k ↦ ?_⟩
    · dsimp [lam]; split_ifs <;> norm_num
    · fin_cases i
      · simp [M, twoCellGraph] at hi
      · simp [lam]
  have htf : ∀ i : Fin 2, M.transportedFlow lam 0 i = 1 / 4 := by
    have hmul : (1 - (M.routing 0)ᵀ) *ᵥ (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) = fun i ↦ lam (i, 0) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        Matrix.transpose_apply]
      fin_cases i <;> simp [M, lam]
    have heq := (M.transportedFlow_eq_of_one_sub_transpose_mulVec lam 0 (fun _ ↦ 1 / 4)).mp hmul
    intro i; exact (congr_fun heq i).symm
  have hstab : lam ∈ M.stabilityRegion := by
    refine M.mem_stabilityRegion_iff.mpr ⟨hlam, fun i k ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases k
      fin_cases i
      · simp only [Fin.zero_eta, htf 0]
        refine ⟨1 / 15, by norm_num, ?_⟩
        simp [M, satDemand]; norm_num
      · simp only [Fin.zero_eta, Fin.mk_one, htf 1]
        refine ⟨1, by norm_num, ?_⟩
        simp [M, satDemand]; norm_num
    · fin_cases i
      · simp [M, twoCellGraph] at hi
      · simp only [Fin.mk_one]
        rw [TransportationNetwork.mem_capacityRegion_iff]
        refine ⟨fun k ↦ ?_, ?_⟩
        · fin_cases k
          simp only [Fin.zero_eta, htf 1]
          refine ⟨1, by norm_num, ?_⟩
          simp [M, satDemand]; norm_num
        · rw [Fintype.sum_unique (ι := Fin 1), Fintype.sum_unique (ι := Fin 1)]
          simp only [Subsingleton.elim default (0 : Fin 1), htf 1]
          have hinv : invDemand (M.demand 1 0) (1 / 4) = 1 := by
            have hd1 : M.demand 1 0 1 = 1 / 4 := by simp [M, satDemand]; norm_num
            rw [← hd1, invDemand_apply_of_nonneg (M.isDemandFunction 1 0) zero_le_one]
          rw [hinv]
          simp [M, satSupply]; norm_num
  have hlocal_ineq : ∀ x ∈ M.stateSpace, ∀ i : Fin 2,
      ∑ k : Fin 1, M.demand i k (x (i, k)) < M.supply i (∑ k : Fin 1, x (i, k)) := by
    intro x hx i
    rw [Fintype.sum_unique (ι := Fin 1), Fintype.sum_unique (ι := Fin 1)]
    fin_cases i
    · simp only [Fin.zero_eta]
      have hxi : 0 ≤ x (0, 0) := hx (0, 0)
      have h1 : 0 < 1 + x (0, 0) := by linarith
      change satDemand 4 (x (0, 0)) < satSupply 5 (x (0, 0))
      dsimp [satDemand, satSupply]
      have hd_lt : 4 * x (0, 0) / (1 + x (0, 0)) < 4 := by
        rw [div_lt_iff₀ h1]; linarith
      have hs_ge : 5 ≤ 5 + 1 / (1 + x (0, 0)) :=
        le_add_of_nonneg_right (div_nonneg zero_le_one h1.le)
      linarith
    · simp only [Fin.mk_one]
      have hxi : 0 ≤ x (1, 0) := hx (1, 0)
      have h1 : 0 < 1 + x (1, 0) := by linarith
      change satDemand (1 / 2) (x (1, 0)) < satSupply 1 (x (1, 0))
      dsimp [satDemand, satSupply]
      have hd_lt : 1 / 2 * x (1, 0) / (1 + x (1, 0)) < 1 / 2 := by
        rw [div_lt_iff₀ h1]; linarith
      have hs_ge : 1 ≤ 1 + 1 / (1 + x (1, 0)) :=
        le_add_of_nonneg_right (div_nonneg zero_le_one h1.le)
      linarith
  let y₀ : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 3 else 0
  have hy₀_ss : y₀ ∈ M.stateSpace := fun p ↦ by dsimp [y₀]; split_ifs <;> norm_num
  have hy₀_nff : y₀ ∉ M.freeFlowRegion := by
    intro hff
    have h1 := (M.mem_freeFlowRegion_iff.mp hff).2 1 (by simp [M, twoCellGraph])
    rw [Fintype.sum_unique (ι := Fin 1), Fintype.sum_unique (ι := Fin 1), Fin.sum_univ_two] at h1
    simp only [M, y₀, Matrix.of_apply, true_and, ↓reduceIte, one_mul, one_ne_zero, add_zero,
      satDemand, satSupply] at h1
    norm_num at h1
  have hff_ne : M.freeFlowRegion ≠ M.stateSpace := fun h ↦ hy₀_nff (h ▸ hy₀_ss)
  have hrad_lt : M.freeFlowRadius (M.freeFlowEquilibrium lam) < ⊤ := by
    rw [TransportationNetwork.freeFlowRadius_def]
    have hmem_s :
        ENNReal.ofReal (l1Norm (y₀ - M.freeFlowEquilibrium lam)) ∈
          (fun x ↦ ENNReal.ofReal (l1Norm (x - M.freeFlowEquilibrium lam))) ''
            (M.stateSpace \ M.freeFlowRegion) :=
      ⟨y₀, ⟨hy₀_ss, hy₀_nff⟩, rfl⟩
    exact (sInf_le hmem_s).trans_lt ENNReal.ofReal_lt_top
  let ψ : (Fin 2 × Fin 1 → ℝ) → ℝ := fun x ↦
    max 0 (1 - 2 * max 0 (satDemand 4 (x (0, 0)) - satSupply 1 (x (1, 0))))
  have hψ_bounds : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (sub_le_self 1 (by positivity))⟩
  have hψ_ff : ∀ x ∈ M.freeFlowRegion, ψ x = 1 := by
    intro x hx
    have h1 := (M.mem_freeFlowRegion_iff.mp hx).2 1 (by simp [M, twoCellGraph])
    rw [Fintype.sum_unique (ι := Fin 1), Fintype.sum_unique (ι := Fin 1), Fin.sum_univ_two] at h1
    simp only [M, Matrix.of_apply, true_and, ↓reduceIte, one_mul, one_ne_zero, false_and, zero_mul,
      add_zero, Subsingleton.elim default (0 : Fin 1)] at h1
    dsimp [ψ]
    rw [max_eq_left (sub_nonpos.mpr h1.le), mul_zero, sub_zero, max_eq_right zero_le_one]
  have hψ_lip : LipschitzOnWith 10 ψ M.stateSpace := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, NNReal.coe_ofNat]
    have hmax0 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      have hle : ∀ u v : ℝ, max 0 u - max 0 v ≤ |u - v| := fun u v ↦
        sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left 0 v, abs_nonneg (u - v)])
          (by linarith [le_max_right 0 v, le_abs_self (u - v)]))
      exact abs_sub_le_iff.mpr ⟨hle a b, by rw [abs_sub_comm]; exact hle b a⟩
    have hd_lip : |satDemand 4 (x (0, 0)) - satDemand 4 (y (0, 0))| ≤ 4 * dist x y := by
      have hx0 : 0 ≤ x (0, 0) := hx (0, 0)
      have hy0 : 0 ≤ y (0, 0) := hy (0, 0)
      have h1 : 0 < 1 + x (0, 0) := by linarith
      have h2 : 0 < 1 + y (0, 0) := by linarith
      have hid : satDemand 4 (x (0, 0)) - satDemand 4 (y (0, 0)) =
          4 * (x (0, 0) - y (0, 0)) / ((1 + x (0, 0)) * (1 + y (0, 0))) := by
        dsimp [satDemand]; field_simp; ring
      rw [hid, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (mul_pos h1 h2)]
      have hden : 1 ≤ (1 + x (0, 0)) * (1 + y (0, 0)) := by nlinarith
      calc 4 * |x (0, 0) - y (0, 0)| / ((1 + x (0, 0)) * (1 + y (0, 0)))
          ≤ 4 * |x (0, 0) - y (0, 0)| := div_le_self (by positivity) hden
        _ ≤ 4 * dist x y := mul_le_mul_of_nonneg_left
            ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist x y (0, 0))) (by norm_num)
    have hs_lip : |satSupply 1 (x (1, 0)) - satSupply 1 (y (1, 0))| ≤ dist x y := by
      have hx0 : 0 ≤ x (1, 0) := hx (1, 0)
      have hy0 : 0 ≤ y (1, 0) := hy (1, 0)
      have h1 : 0 < 1 + x (1, 0) := by linarith
      have h2 : 0 < 1 + y (1, 0) := by linarith
      have hid : satSupply 1 (x (1, 0)) - satSupply 1 (y (1, 0)) =
          (y (1, 0) - x (1, 0)) / ((1 + x (1, 0)) * (1 + y (1, 0))) := by
        dsimp [satSupply]; field_simp; ring
      rw [hid, abs_div, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
      have hden : 1 ≤ (1 + x (1, 0)) * (1 + y (1, 0)) := by nlinarith
      exact (div_le_self (abs_nonneg _) hden).trans
        ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist x y (1, 0)))
    calc |ψ x - ψ y|
        ≤ |(1 - 2 * max 0 (satDemand 4 (x (0, 0)) - satSupply 1 (x (1, 0)))) -
            (1 - 2 * max 0 (satDemand 4 (y (0, 0)) - satSupply 1 (y (1, 0))))| :=
          hmax0 _ _
      _ = 2 * |max 0 (satDemand 4 (x (0, 0)) - satSupply 1 (x (1, 0))) -
            max 0 (satDemand 4 (y (0, 0)) - satSupply 1 (y (1, 0)))| := by
          rw [show (1 - 2 * max 0 (satDemand 4 (x (0, 0)) - satSupply 1 (x (1, 0)))) -
              (1 - 2 * max 0 (satDemand 4 (y (0, 0)) - satSupply 1 (y (1, 0)))) =
              (-2) * (max 0 (satDemand 4 (x (0, 0)) - satSupply 1 (x (1, 0))) -
                max 0 (satDemand 4 (y (0, 0)) - satSupply 1 (y (1, 0)))) by ring,
            abs_mul, abs_neg, abs_of_pos zero_lt_two]
      _ ≤ 2 * |(satDemand 4 (x (0, 0)) - satSupply 1 (x (1, 0))) -
            (satDemand 4 (y (0, 0)) - satSupply 1 (y (1, 0)))| :=
          mul_le_mul_of_nonneg_left (hmax0 _ _) zero_le_two
      _ ≤ 2 * (|satDemand 4 (x (0, 0)) - satDemand 4 (y (0, 0))| +
            |satSupply 1 (x (1, 0)) - satSupply 1 (y (1, 0))|) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          rw [show (satDemand 4 (x (0, 0)) - satSupply 1 (x (1, 0))) -
              (satDemand 4 (y (0, 0)) - satSupply 1 (y (1, 0))) =
              (satDemand 4 (x (0, 0)) - satDemand 4 (y (0, 0))) -
                (satSupply 1 (x (1, 0)) - satSupply 1 (y (1, 0))) by ring]
          exact abs_sub _ _
      _ ≤ 2 * (4 * dist x y + dist x y) := by linarith
      _ = 10 * dist x y := by ring
  have hdem_lip : ∀ i k, IsLocallyLipschitzOnIci (M.demand i k) := fun i _ ↦ by
    dsimp [M]
    split_ifs <;> exact isLocallyLipschitzOnIci_satDemand (by norm_num)
  let N0 := M.nonFifoNetwork hlam hdem_lip
  let N : DynamicalFlowNetwork M :=
    { inflow := lam
      isExogenousInflow := hlam
      flow := fun x i j k ↦ ψ x * M.nonFifoFlow x i j k
      flow_nonneg := fun x hx i j k ↦
        mul_nonneg (hψ_bounds x).1
          (by simpa [N0] using N0.flow_nonneg x hx i j k)
      flow_le_demand_routing := fun x hx i j k ↦ by
        have hnn : 0 ≤ M.nonFifoFlow x i j k := by
          simpa [N0] using N0.flow_nonneg x hx i j k
        have hle : M.nonFifoFlow x i j k ≤ M.routing k i j * M.demand i k (x (i, k)) := by
          simpa [N0] using N0.flow_le_demand_routing x hx i j k
        exact (mul_le_of_le_one_left hnn (hψ_bounds x).2).trans hle
      supply_constraint := fun x hx j hj ↦ by
        have hnn : ∀ i k, 0 ≤ M.nonFifoFlow x i j k := fun i k ↦ by
          simpa [N0] using N0.flow_nonneg x hx i j k
        have hsc : ∑ k : Fin 1, ∑ i : Fin 2, M.nonFifoFlow x i j k ≤
            M.supply j (∑ k : Fin 1, x (j, k)) := by
          simpa [N0] using N0.supply_constraint x hx j hj
        calc ∑ k : Fin 1, ∑ i : Fin 2, ψ x * M.nonFifoFlow x i j k
            ≤ ∑ k : Fin 1, ∑ i : Fin 2, M.nonFifoFlow x i j k :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
                mul_le_of_le_one_left (hnn i k) (hψ_bounds x).2
          _ ≤ M.supply j (∑ k : Fin 1, x (j, k)) := hsc
      freeFlow_eq := fun x hx i j k ↦ by
        rw [hψ_ff x hx, one_mul]
        simpa [N0] using N0.freeFlow_eq x hx i j k
      flow_locallyLipschitzOn := fun r hr i j k ↦ by
        obtain ⟨Lf, hLf⟩ := N0.flow_locallyLipschitzOn r hr i j k
        simp only [N0, TransportationNetwork.nonFifoNetwork_flow] at hLf
        let Ma : ℝ := M.routing k i j * M.demand i k r
        have hMa_nn : 0 ≤ Ma :=
          mul_nonneg ((M.isRoutingMatrix k).nonneg i j) ((M.isDemandFunction i k).nonneg hr)
        refine ⟨Lf + ⟨Ma, hMa_nn⟩ * 10, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
        rw [Real.dist_eq]
        have hid : ψ x * M.nonFifoFlow x i j k - ψ y * M.nonFifoFlow y i j k =
            ψ x * (M.nonFifoFlow x i j k - M.nonFifoFlow y i j k) +
              (ψ x - ψ y) * M.nonFifoFlow y i j k := by ring
        have hle_y : M.nonFifoFlow y i j k ≤ M.routing k i j * M.demand i k (y (i, k)) := by
          simpa [N0] using N0.flow_le_demand_routing y hy.1 i j k
        have hfy_le : M.nonFifoFlow y i j k ≤ Ma :=
          hle_y.trans
            (mul_le_mul_of_nonneg_left
              ((M.isDemandFunction i k).monotoneOn (hy.1 (i, k)) hr (hy.2 (i, k)))
              ((M.isRoutingMatrix k).nonneg i j))
        have h1 : |M.nonFifoFlow x i j k - M.nonFifoFlow y i j k| ≤ (Lf : ℝ) * dist x y :=
          (Real.dist_eq _ _).symm.le.trans (hLf.dist_le_mul x hx y hy)
        have h2 : |ψ x - ψ y| ≤ (10 : ℝ) * dist x y :=
          (Real.dist_eq _ _).symm.le.trans (hψ_lip.dist_le_mul x hx.1 y hy.1)
        have hfy_nn : 0 ≤ M.nonFifoFlow y i j k := by
          simpa [N0] using N0.flow_nonneg y hy.1 i j k
        rw [hid]
        calc |ψ x * (M.nonFifoFlow x i j k - M.nonFifoFlow y i j k) +
              (ψ x - ψ y) * M.nonFifoFlow y i j k|
            ≤ |ψ x * (M.nonFifoFlow x i j k - M.nonFifoFlow y i j k)| +
                |(ψ x - ψ y) * M.nonFifoFlow y i j k| := abs_add_le _ _
          _ = ψ x * |M.nonFifoFlow x i j k - M.nonFifoFlow y i j k| +
                |ψ x - ψ y| * M.nonFifoFlow y i j k := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hψ_bounds x).1, abs_of_nonneg hfy_nn]
          _ ≤ 1 * ((Lf : ℝ) * dist x y) + ((10 : ℝ) * dist x y) * Ma := by
              gcongr
              exact (hψ_bounds x).2
          _ = ((Lf + ⟨Ma, hMa_nn⟩ * 10 : ℝ≥0) : ℝ) * dist x y := by
              change 1 * ((Lf : ℝ) * dist x y) + ((10 : ℝ) * dist x y) * Ma =
                ((Lf : ℝ) + Ma * 10) * dist x y
              ring
      offRamp_demand_locallyLipschitzOn := fun i _ k ↦ hdem_lip i k }
  let γ : ℝ → Fin 2 × Fin 1 → ℝ := fun t p ↦ if p.1 = 0 then 3 + t / 4 else 0
  have hγ_ss : ∀ t ≥ (0 : ℝ), γ t ∈ M.stateSpace := fun t ht p ↦ by
    dsimp [γ]; split_ifs <;> linarith
  have hψ_γ : ∀ t ≥ (0 : ℝ), ψ (γ t) = 0 := fun t ht ↦ by
    dsimp [ψ, γ, satDemand, satSupply]
    have hden : 0 < 1 + (3 + t / 4) := by linarith
    have h3_le : 3 ≤ 4 * (3 + t / 4) / (1 + (3 + t / 4)) := by
      rw [le_div_iff₀ hden]; linarith
    have hge : 1 ≤ 4 * (3 + t / 4) / (1 + (3 + t / 4)) - (1 + 1 / (1 + (0 : ℝ))) := by
      linarith [show (1 : ℝ) + 1 / (1 + (0 : ℝ)) = 2 by norm_num]
    have hinner :
        max 0 (4 * (3 + t / 4) / (1 + (3 + t / 4)) - (1 + 1 / (1 + (0 : ℝ)))) =
          4 * (3 + t / 4) / (1 + (3 + t / 4)) - (1 + 1 / (1 + (0 : ℝ))) :=
      max_eq_right (by linarith)
    rw [hinner]
    exact max_eq_left (by linarith)
  have hγ_vf : ∀ t ≥ (0 : ℝ), N.vectorField (γ t) = fun p ↦ if p.1 = 0 then 1 / 4 else 0 := by
    intro t ht
    have hflow0 : ∀ i j k, N.flow (γ t) i j k = 0 := fun i j k ↦ by
      change ψ (γ t) * M.nonFifoFlow (γ t) i j k = 0
      rw [hψ_γ t ht, zero_mul]
    ext ⟨i, k⟩
    rw [N.vectorField_def]
    simp_rw [hflow0, Finset.sum_const_zero, add_zero]
    fin_cases i
    · simp only [Fin.zero_eta]
      have hoff0 : (0 : Fin 2) ∉ M.graph.offRamps := by simp [M, twoCellGraph]
      rw [N.outflow_of_notMem_offRamps _ hoff0, Fin.sum_univ_two, hflow0 0 0 k, hflow0 0 1 k,
        zero_add]
      simp [N, lam]
    · simp only [Fin.mk_one]
      have hoff1 : (1 : Fin 2) ∈ M.graph.offRamps := by simp [M, twoCellGraph]
      rw [N.outflow_of_mem_offRamps _ hoff1]
      simp [N, lam, M, γ, satDemand]
  have hsemiflow_γ : ∀ t ≥ (0 : ℝ), N.semiflow t y₀ = γ t := by
    intro t ht
    refine (N.eq_semiflow_of_hasDerivWithinAt hy₀_ss (by ext ⟨i, k⟩; fin_cases i <;> simp [γ, y₀])
      hγ_ss (fun s hs ↦ ?_) ht).symm
    rw [hγ_vf s hs, hasDerivWithinAt_pi]
    intro ⟨i, k⟩
    fin_cases i
    · have hd : HasDerivAt (fun r : ℝ ↦ 3 + r / 4) (1 / 4) s := by
        simpa [div_eq_mul_inv, mul_comm] using
          ((hasDerivAt_id s).const_mul (1 / 4 : ℝ)).const_add (3 : ℝ)
      simpa [γ] using hd.hasDerivWithinAt
    · simpa [γ] using hasDerivWithinAt_const s (Ici (0 : ℝ)) (0 : ℝ)
  refine ⟨M, lam, N, rfl, hstab, hlocal_ineq, hff_ne, hrad_lt, fun hgas ↦ ?_⟩
  have hy₀_att : y₀ ∈ N.regionOfAttraction (M.freeFlowEquilibrium lam) :=
    ((N.isGloballyAsymptoticallyStable_def _).mp hgas).2 ▸ hy₀_ss
  obtain ⟨S, hS⟩ :=
    (Metric.tendsto_atTop.mp (N.mem_regionOfAttraction_iff.mp hy₀_att).2) 1 zero_lt_one
  let T : ℝ := max (max 0 S) (4 * (|M.freeFlowEquilibrium lam (0, 0)| + 1))
  have hT_nn : 0 ≤ T := (le_max_left 0 S).trans (le_max_left _ _)
  have hT_S : S ≤ T := (le_max_right 0 S).trans (le_max_left _ _)
  have hT_big : 4 * (|M.freeFlowEquilibrium lam (0, 0)| + 1) ≤ T := le_max_right _ _
  have hdist_lt := hS T hT_S
  rw [dist_eq_norm, hsemiflow_γ T hT_nn] at hdist_lt
  have hcoord_lt : |γ T (0, 0) - M.freeFlowEquilibrium lam (0, 0)| < 1 :=
    (Real.norm_eq_abs _).symm.le.trans_lt ((norm_le_pi_norm _ (0, 0)).trans_lt hdist_lt)
  simp only [γ, ↓reduceIte] at hcoord_lt
  have habs := abs_lt.mp hcoord_lt
  have hT4 : 4 * |M.freeFlowEquilibrium lam (0, 0)| + 4 ≤ T := by linarith
  linarith [le_abs_self (M.freeFlowEquilibrium lam (0, 0))]

/-- **Counterexample to `literalStabilityRegion` (Eq. (9))**: when
`d_0(ξ) = ξ / (1 + ξ)` has bounded range `[0, 1)`, the exogenous inflow `lam_0 = 1` satisfies the
non-on-ramp capacity inequality (`1 ∉ onRamps` has `ζ_1 = 1 < s_1(d_1⁻¹(1))` with `s_1 ≡ 2` and
`d_1(ξ) = 2ξ`), so `lam ∈ literalStabilityRegion \ stabilityRegion`, and no free-flow equilibrium
exists. -/
theorem literalStabilityRegion_counterexample :
    ∃ (M : TransportationNetwork (Fin 2) (Fin 2) (Fin 1)) (lam : Fin 2 × Fin 1 → ℝ),
      lam ∈ M.literalStabilityRegion ∧
      lam ∉ M.stabilityRegion ∧
      ∀ N : DynamicalFlowNetwork M, N.inflow = lam →
        ¬ ∃ xStar ∈ M.freeFlowRegion, N.IsEquilibrium xStar := by
  let M : TransportationNetwork (Fin 2) (Fin 2) (Fin 1) :=
    { graph := twoCellGraph
      nonempty_cells := ⟨0⟩
      nonempty_commodities := ⟨0⟩
      supply := fun _ _ ↦ 2
      demand := fun i _ ↦ if i = 0 then satDemand 1 else linearDemand 2
      routing := fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
      isSupplyFunction := fun _ _ ↦ isSupplyFunction_iff.mpr ⟨fun _ _ ↦ zero_le_two,
        ⟨0, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩, zero_lt_two,
        fun _ _ _ _ _ ↦ le_rfl⟩
      isDemandFunction := fun i _ ↦ by
        split_ifs
        · exact isDemandFunction_satDemand zero_lt_one
        · exact isDemandFunction_linearDemand_iff.mpr zero_lt_two
      isRoutingMatrix := fun _ ↦ isRoutingMatrix_twoCell }
  let lam : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
  have htf : ∀ i : Fin 2, M.transportedFlow lam 0 i = 1 := by
    have hmul : (1 - (M.routing 0)ᵀ) *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun i ↦ lam (i, 0) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        Matrix.transpose_apply]
      fin_cases i <;> simp [M, lam]
    have heq := (M.transportedFlow_eq_of_one_sub_transpose_mulVec lam 0 (fun _ ↦ 1)).mp hmul
    intro i; exact (congr_fun heq i).symm
  have hnot_range : (1 : ℝ) ∉ satDemand 1 '' Ici 0 := by
    rintro ⟨ξ, hξ, hval⟩
    have hξ0 : 0 ≤ ξ := hξ
    dsimp [satDemand] at hval
    have hden : 0 < 1 + ξ := by linarith
    rw [div_eq_iff hden.ne'] at hval
    linarith
  have hmem_lit : lam ∈ M.literalStabilityRegion := by
    rw [TransportationNetwork.mem_literalStabilityRegion_iff,
      TransportationNetwork.isExogenousInflow_iff]
    refine ⟨⟨fun p ↦ by dsimp [lam]; split_ifs <;> norm_num, fun i hi k ↦ ?_⟩, fun i hi ↦ ?_⟩
    · fin_cases i
      · simp [M, twoCellGraph] at hi
      · simp [lam]
    · fin_cases i
      · simp [M, twoCellGraph] at hi
      · simp only [Fin.mk_one]
        rw [TransportationNetwork.mem_capacityRegion_iff]
        refine ⟨fun k ↦ ?_, ?_⟩
        · fin_cases k
          simp only [Fin.zero_eta]
          rw [htf 1]
          simp only [M, one_ne_zero, ↓reduceIte, image_Ici_linearDemand zero_lt_two, mem_Ici]
          exact zero_le_one
        · simp [htf 1, M]
  have hnot_stab : lam ∉ M.stabilityRegion := by
    intro hstab
    have h0 := (M.mem_stabilityRegion_iff.mp hstab).2.1 0 0
    rw [htf 0] at h0
    simp only [M, ↓reduceIte] at h0
    exact hnot_range h0
  refine ⟨M, lam, hmem_lit, hnot_stab, fun N hN ⟨xStar, hx_ff, hx_eq⟩ ↦ ?_⟩
  have h1 := (N.existsUnique_freeFlowEquilibrium_iff.mp ⟨xStar, hx_ff, hx_eq⟩)
  rw [hN] at h1
  exact hnot_stab h1

/-- **Zero-supply discontinuity witness for the FIFO scaling factor (Example 2)**: on the
two-cell network with `s_1(ξ) = max 0 (1 - ξ)`, at `x₀ = (0, 1)` (`s_1(1) = 0`, `D_1^{in}(x₀) = 0`)
we have `M.fifoFactor x₀ 0 = 1`, whereas along `x_n = (1/(n+1), 1) → x₀` inside
`{x ∈ M.stateSpace | ∀ p, x p ≤ 1}` we have `M.fifoFactor (x_n) 0 = 0`. Hence `x ↦ M.fifoFactor x 0`
is discontinuous within `M.stateSpace` at `x₀` and fails local Lipschitz continuity on the unit
orthant box. -/
theorem fifoFactor_discontinuous_at_zero_supply :
    ∃ (M : TransportationNetwork (Fin 2) (Fin 2) (Fin 1)) (x₀ : Fin 2 × Fin 1 → ℝ),
      x₀ ∈ M.stateSpace ∧ (∀ p, x₀ p ≤ 1) ∧
      ¬ ContinuousWithinAt (fun x : Fin 2 × Fin 1 → ℝ ↦ M.fifoFactor x 0) M.stateSpace x₀ ∧
      ¬ ∃ L : ℝ≥0, LipschitzOnWith L (fun x : Fin 2 × Fin 1 → ℝ ↦ M.fifoFactor x 0)
        {x ∈ M.stateSpace | ∀ p, x p ≤ 1} := by
  let M : TransportationNetwork (Fin 2) (Fin 2) (Fin 1) :=
    { graph := twoCellGraph
      nonempty_cells := ⟨0⟩
      nonempty_commodities := ⟨0⟩
      supply := fun _ ↦ affineSupply 1 1
      demand := fun _ _ ↦ linearDemand 1
      routing := fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
      isSupplyFunction := fun _ _ ↦ isSupplyFunction_affineSupply zero_lt_one zero_le_one
      isDemandFunction := fun _ _ ↦ isDemandFunction_linearDemand_iff.mpr zero_lt_one
      isRoutingMatrix := fun _ ↦ isRoutingMatrix_twoCell }
  let x₀ : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 1 then 1 else 0
  have hx₀_ss : x₀ ∈ M.stateSpace := fun p ↦ by dsimp [x₀]; split_ifs <;> norm_num
  have hx₀_le : ∀ p, x₀ p ≤ 1 := fun p ↦ by dsimp [x₀]; split_ifs <;> norm_num
  have hf_x₀ : M.fifoFactor x₀ 0 = 1 := by
    refine le_antisymm (M.fifoFactor_le_one x₀ 0) ?_
    rw [TransportationNetwork.fifoFactor_def, Finset.le_inf'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
      fin_cases j
      · simp only [Fin.zero_eta]
        rw [TransportationNetwork.nonFifoScale_def,
          M.desiredInflow_eq_zero_of_mem_onRamps x₀ (by simp [M, twoCellGraph])]
        simp
      · simp only [Fin.mk_one]
        rw [TransportationNetwork.nonFifoScale_def]
        have hd0 : M.desiredInflow x₀ 1 = 0 := by
          simp [TransportationNetwork.desiredInflow_def, M, x₀]
        simp [hd0]
  let seq : ℕ → Fin 2 × Fin 1 → ℝ := fun n p ↦ if p.1 = 0 then 1 / ((n : ℝ) + 1) else 1
  have hseq_ss : ∀ n : ℕ, seq n ∈ M.stateSpace := fun n p ↦ by
    dsimp [seq]; split_ifs <;> positivity
  have hseq_box : ∀ n : ℕ, seq n ∈ {x ∈ M.stateSpace | ∀ p, x p ≤ 1} := fun n ↦
    ⟨hseq_ss n, fun p ↦ by
      dsimp [seq]
      split_ifs
      · exact div_le_one_of_le₀ (by linarith) (by positivity)
      · exact le_rfl⟩
  have hf_seq : ∀ n : ℕ, M.fifoFactor (seq n) 0 = 0 := by
    intro n
    have hr_pos : 0 < M.routing 0 0 1 := by simp [M]
    have hle := M.fifoFactor_le_nonFifoScale (x := seq n) hr_pos
    have hsc0 : M.nonFifoScale (seq n) 1 = 0 := by
      rw [TransportationNetwork.nonFifoScale_def]
      have hd_eq : M.desiredInflow (seq n) 1 = 1 / ((n : ℝ) + 1) := by
        simp [TransportationNetwork.desiredInflow_def, M, seq]
      have hd_pos : 0 < M.desiredInflow (seq n) 1 := by rw [hd_eq]; positivity
      have hs0 : M.supply 1 (seq n (1, 0)) = 0 := by
        dsimp [M]; simp [seq]
      simp [not_le.mpr hd_pos, hs0]
    exact le_antisymm (hle.trans_eq hsc0) (M.fifoFactor_nonneg (hseq_ss n) 0)
  have hseq_tend : Tendsto seq atTop (𝓝[{x ∈ M.stateSpace | ∀ p, x p ≤ 1}] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hseq_box⟩
    rw [tendsto_pi_nhds]
    intro ⟨i, k⟩
    fin_cases i
    · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq, x₀] using h1
    · simp [seq, x₀]
  have hnot_box :
      ¬ ContinuousWithinAt (fun x : Fin 2 × Fin 1 → ℝ ↦ M.fifoFactor x 0)
        {x ∈ M.stateSpace | ∀ p, x p ≤ 1} x₀ := by
    intro hcont
    have hlim := hcont.tendsto.comp hseq_tend
    have hlim0 : Tendsto (fun n : ℕ ↦ M.fifoFactor (seq n) 0) atTop (𝓝 0) := by
      simp [hf_seq]
    have hlim1 : Tendsto (fun n : ℕ ↦ M.fifoFactor (seq n) 0) atTop (𝓝 1) := by
      simpa [Function.comp_def, hf_x₀] using hlim
    exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)
  refine ⟨M, x₀, hx₀_ss, hx₀_le, fun hc ↦ hnot_box (hc.mono fun _ h ↦ h.1), ?_⟩
  rintro ⟨L, hL⟩
  exact hnot_box (hL.continuousOn.continuousWithinAt ⟨hx₀_ss, hx₀_le⟩)

/-- **Zero-supply discontinuity witness for the FIFO direct flow (Example 2)**: on a three-cell
two-commodity diverge network with `s_i(ξ) = max 0 (1 - ξ)`, `d_i^{(k)}(ξ) = ξ`,
`R^{(0)}_{0,2} = 1`, and `R^{(1)}_{0,1} = 1`, at `x₀` with `x₀(0,0) = 1`, `x₀(1,1) = 1`, and `0`
elsewhere (`s_1(1) = 0`, `D_1^{in}(x₀) = 0`), we have `M.fifoFlow x₀ 0 2 0 = 1`, whereas along
`x_n → x₀` inside `{x ∈ M.stateSpace | ∀ p, x p ≤ 1}` with `x_n(0,1) = 1/(n+1)` we have
`M.fifoFlow (x_n) 0 2 0 = 0`. Hence `M.fifoFlow` itself is discontinuous within `M.stateSpace` at
`x₀` and fails local Lipschitz continuity on the unit orthant box when downstream supply can vanish.
-/
theorem fifoFlow_discontinuous_at_zero_supply :
    ∃ (M : TransportationNetwork (Fin 2) (Fin 3) (Fin 2)) (x₀ : Fin 3 × Fin 2 → ℝ),
      x₀ ∈ M.stateSpace ∧ (∀ p, x₀ p ≤ 1) ∧
      ¬ ContinuousWithinAt (fun x : Fin 3 × Fin 2 → ℝ ↦ M.fifoFlow x 0 2 0) M.stateSpace x₀ ∧
      ¬ ∃ L : ℝ≥0, LipschitzOnWith L (fun x : Fin 3 × Fin 2 → ℝ ↦ M.fifoFlow x 0 2 0)
        {x ∈ M.stateSpace | ∀ p, x p ≤ 1} := by
  let R0 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then 1 else 0
  let R1 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then 1 else 0
  let G : DirectedMultigraph (Fin 2) (Fin 3) :=
    { tail := ![1, 0, 0], head := ![0, 1, 1], tail_ne_head := by decide, world := 1 }
  let M : TransportationNetwork (Fin 2) (Fin 3) (Fin 2) :=
    { graph := G
      nonempty_cells := ⟨0⟩
      nonempty_commodities := ⟨0⟩
      supply := fun _ ↦ affineSupply 1 1
      demand := fun _ _ ↦ linearDemand 1
      routing := fun k ↦ if k = 0 then R0 else R1
      isSupplyFunction := fun _ _ ↦ isSupplyFunction_affineSupply zero_lt_one zero_le_one
      isDemandFunction := fun _ _ ↦ isDemandFunction_linearDemand_iff.mpr zero_lt_one
      isRoutingMatrix := fun k ↦ by
        fin_cases k
        · refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
          · intro i j; dsimp [R0]; split_ifs <;> norm_num
          · intro i j hij
            rw [DirectedMultigraph.mem_adjacentPairs_iff] at hij
            fin_cases i <;> fin_cases j <;> simp_all [G, R0]
          · intro i hi
            rw [DirectedMultigraph.mem_offRamps_iff] at hi
            fin_cases i
            · simp [R0]
            · exact absurd rfl hi
            · exact absurd rfl hi
          · intro i hi
            rw [DirectedMultigraph.mem_offRamps_iff] at hi
            fin_cases i
            · simp [G] at hi
            · simp [R0]
            · simp [R0]
          · intro i₀; fin_cases i₀
            · exact ⟨1, ![0, 2], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp [R0]⟩
            · exact ⟨0, ![1], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp⟩
            · exact ⟨0, ![2], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp⟩
        · refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
          · intro i j; dsimp [R1]; split_ifs <;> norm_num
          · intro i j hij
            rw [DirectedMultigraph.mem_adjacentPairs_iff] at hij
            fin_cases i <;> fin_cases j <;> simp_all [G, R1]
          · intro i hi
            rw [DirectedMultigraph.mem_offRamps_iff] at hi
            fin_cases i
            · simp [R1]
            · exact absurd rfl hi
            · exact absurd rfl hi
          · intro i hi
            rw [DirectedMultigraph.mem_offRamps_iff] at hi
            fin_cases i
            · simp [G] at hi
            · simp [R1]
            · simp [R1]
          · intro i₀; fin_cases i₀
            · exact ⟨1, ![0, 1], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp [R1]⟩
            · exact ⟨0, ![1], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp⟩
            · exact ⟨0, ![2], rfl, DirectedMultigraph.mem_offRamps_iff.mpr rfl, by simp⟩ }
  let x₀ : Fin 3 × Fin 2 → ℝ := fun p ↦
    if p = (0, 0) ∨ p = (1, 1) then 1 else 0
  have hx₀_ss : x₀ ∈ M.stateSpace := fun p ↦ by dsimp [x₀]; split_ifs <;> norm_num
  have hx₀_le : ∀ p, x₀ p ≤ 1 := fun p ↦ by dsimp [x₀]; split_ifs <;> norm_num
  have hsc0_x₀ : M.nonFifoScale x₀ 0 = 1 := by
    rw [TransportationNetwork.nonFifoScale_def,
      M.desiredInflow_eq_zero_of_mem_onRamps x₀ (by simp [M, G])]
    simp
  have hsc1_x₀ : M.nonFifoScale x₀ 1 = 1 := by
    rw [TransportationNetwork.nonFifoScale_def]
    have hd1 : M.desiredInflow x₀ 1 = 0 := by
      rw [TransportationNetwork.desiredInflow_def, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp [M, R0, R1, x₀]
    simp [hd1]
  have hsc2_x₀ : M.nonFifoScale x₀ 2 = 1 := by
    rw [TransportationNetwork.nonFifoScale_def]
    have hd2 : M.desiredInflow x₀ 2 = 1 := by
      rw [TransportationNetwork.desiredInflow_def, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp [M, R0, R1, x₀]
    have hs2 : M.supply 2 (∑ h : Fin 2, x₀ (2, h)) = 1 := by
      rw [Fin.sum_univ_two]; dsimp [M]; simp [x₀]
    rw [hd2, hs2]
    norm_num
  have hf_x₀ : M.fifoFlow x₀ 0 2 0 = 1 := by
    have hγ : M.fifoFactor x₀ 0 = 1 := by
      refine le_antisymm (M.fifoFactor_le_one x₀ 0) ?_
      rw [TransportationNetwork.fifoFactor_def, Finset.le_inf'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_rfl
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
        fin_cases j
        · simpa using hsc0_x₀.ge
        · simpa using hsc1_x₀.ge
        · simpa using hsc2_x₀.ge
    rw [TransportationNetwork.fifoFlow_def, hγ]
    simp [M, R0, x₀]
  let seq : ℕ → Fin 3 × Fin 2 → ℝ := fun n p ↦
    if p = (0, 1) then 1 / ((n : ℝ) + 1) else x₀ p
  have hseq_ss : ∀ n : ℕ, seq n ∈ M.stateSpace := fun n p ↦ by
    dsimp [seq]
    split_ifs
    · positivity
    · exact hx₀_ss p
  have hseq_box : ∀ n : ℕ, seq n ∈ {x ∈ M.stateSpace | ∀ p, x p ≤ 1} := fun n ↦
    ⟨hseq_ss n, fun p ↦ by
      dsimp [seq]
      split_ifs
      · exact div_le_one_of_le₀ (by linarith) (by positivity)
      · exact hx₀_le p⟩
  have hf_seq : ∀ n : ℕ, M.fifoFlow (seq n) 0 2 0 = 0 := by
    intro n
    have hr_pos : 0 < M.routing 1 0 1 := by simp [M, R1]
    have hle := M.fifoFactor_le_nonFifoScale (x := seq n) hr_pos
    have hsc1 : M.nonFifoScale (seq n) 1 = 0 := by
      rw [TransportationNetwork.nonFifoScale_def]
      have hd1 : M.desiredInflow (seq n) 1 = 1 / ((n : ℝ) + 1) := by
        rw [TransportationNetwork.desiredInflow_def, Fin.sum_univ_two, Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp [M, R0, R1, seq, x₀]
      have hd_pos : 0 < M.desiredInflow (seq n) 1 := by rw [hd1]; positivity
      have hs1 : M.supply 1 (∑ h : Fin 2, seq n (1, h)) = 0 := by
        rw [Fin.sum_univ_two]; dsimp [M]; simp [seq, x₀]
      rw [hs1, ite_eq_right (fun h ↦ absurd h (not_le.mpr hd_pos)), zero_div,
        min_eq_right zero_le_one]
    have hγ0 : M.fifoFactor (seq n) 0 = 0 :=
      le_antisymm (hle.trans_eq hsc1) (M.fifoFactor_nonneg (hseq_ss n) 0)
    rw [TransportationNetwork.fifoFlow_def, hγ0, zero_mul]
  have hseq_tend : Tendsto seq atTop (𝓝[{x ∈ M.stateSpace | ∀ p, x p ≤ 1}] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hseq_box⟩
    rw [tendsto_pi_nhds]
    intro ⟨i, k⟩
    by_cases h01 : (i, k) = (0, 1)
    · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hx01 : x₀ (0, 1) = 0 := by simp [x₀]
      simpa [seq, h01, hx01] using h1
    · simp [seq, h01]
  have hnot_box :
      ¬ ContinuousWithinAt (fun x : Fin 3 × Fin 2 → ℝ ↦ M.fifoFlow x 0 2 0)
        {x ∈ M.stateSpace | ∀ p, x p ≤ 1} x₀ := by
    intro hcont
    have hlim := hcont.tendsto.comp hseq_tend
    have hlim0 : Tendsto (fun n : ℕ ↦ M.fifoFlow (seq n) 0 2 0) atTop (𝓝 0) := by
      simp [hf_seq]
    have hlim1 : Tendsto (fun n : ℕ ↦ M.fifoFlow (seq n) 0 2 0) atTop (𝓝 1) := by
      simpa [Function.comp_def, hf_x₀] using hlim
    exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)
  refine ⟨M, x₀, hx₀_ss, hx₀_le, fun hc ↦ hnot_box (hc.mono fun _ h ↦ h.1), ?_⟩
  rintro ⟨L, hL⟩
  exact hnot_box (hL.continuousOn.continuousWithinAt ⟨hx₀_ss, hx₀_le⟩)

end Counterexamples

end Papers.arxiv_2508_17804
