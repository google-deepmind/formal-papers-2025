module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Reza Rastegar, "Growing Avoiders from the Right: An Operator-Theoretic Approach",
   arXiv:2511.06118, https://arxiv.org/abs/2511.06118v4. Original paper copyright (c) 2025 Reza
   Rastegar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Papers.arxiv_2511_06118.Frontier
public import Papers.arxiv_2511_06118.TransferOperator

/-!
# Separable Predual Invariance, Dual Transfer Operator, and Abstract Growth

This module formalizes Section 4.4 (`lem:B0-invariant`, `def:dual-operator`) and Section 4.5
(`thm:RV-abstract`, `cor:SW-from-RV`) together with the Section 2.3 nonemptiness remark on
`A_v(x)` of `arXiv:2511.06118` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_06118.rvTransferOp_mem_weightedC0`,
  `Papers.arxiv_2511_06118.rvTransferOpC0`,
  `Papers.arxiv_2511_06118.norm_rvTransferOpC0_le`: invariance and boundedness of `T_z` on the
  separable predual `𝓑_{θ,κ}⁰` for all `0 < θ < 1` and `0 < κ < 1` (`lem:B0-invariant`).
- `Papers.arxiv_2511_06118.dualRVTransferOp`,
  `Papers.arxiv_2511_06118.pairing_dualRVTransferOp`,
  `Papers.arxiv_2511_06118.dualRVTransferOp_unique`,
  `Papers.arxiv_2511_06118.norm_dualRVTransferOp_le`,
  `Papers.arxiv_2511_06118.norm_dualRVTransferOp_eq`: Banach adjoint `T_1^*` on `ℓ¹(X, w)`
  (`def:dual-operator`).
- `Papers.arxiv_2511_06118.abstract_rightVisible_growth`,
  `Papers.arxiv_2511_06118.neumannSeries_dualRVTransferOp`,
  `Papers.arxiv_2511_06118.analyticOnNhd_neumannSeries_dualRVTransferOp`,
  `Papers.arxiv_2511_06118.abstract_rightVisible_growth_neumann`: abstract right-visible growth
  theorem establishing quasi-compactness on `𝓑_{θ,κ}`, operator Neumann-series summability,
  two-sided inversion and `IsUnit` of `1 - z • T_1^*`, operator/scalar evaluation identity, and
  analyticity (`thm:RV-abstract`).
- `Papers.arxiv_2511_06118.avoidanceGrowthSystem`,
  `Papers.arxiv_2511_06118.avoidance_admissibleRanks_nonempty`,
  `Papers.arxiv_2511_06118.nonempty_avoidanceGrowthSystem_ext`,
  `Papers.arxiv_2511_06118.avoidanceTransferOp`,
  `Papers.arxiv_2511_06118.avoidanceTransferOpC0`,
  `Papers.arxiv_2511_06118.dualAvoidanceTransferOp`,
  `Papers.arxiv_2511_06118.exists_kappa_norm_avoidanceTransferOp_le`,
  `Papers.arxiv_2511_06118.avoidanceTransferOp_mem_weightedC0`,
  `Papers.arxiv_2511_06118.avoidanceGrowthSystem_quasiCompact`,
  `Papers.arxiv_2511_06118.dualOperator_witness_perm231`: instantiation of `RightVisibleSystem`
  on `v`-avoiding permutations (`cor:SW-from-RV`), nonemptiness of `A_v(x)` for `|v| ≥ 2`,
  `avoidanceTransferOp` boundedness and `𝓑_{θ,κ}⁰`-invariance instantiations, and non-degeneracy
  witness for `v = 231`.

## Source correspondence

- `main6_fixed_continuity_issue.tex`:
  - Section 2.3 remark after `lem:legal-preserves-Av`: `avoidance_admissibleRanks_nonempty`,
    `nonempty_avoidanceGrowthSystem_ext`.
  - `lem:B0-invariant`: `rvTransferOp_mem_weightedC0`, `rvTransferOpC0`, `norm_rvTransferOpC0_le`,
    `avoidanceTransferOp_mem_weightedC0`.
  - `lem:Tvz-bounded` (avoidance instantiation): `exists_kappa_norm_avoidanceTransferOp_le`.
  - `def:dual-operator`: `dualRVTransferOp`, `pairing_dualRVTransferOp`,
    `dualRVTransferOp_unique`, `norm_dualRVTransferOp_le`, `norm_dualRVTransferOp_eq`.
  - `thm:RV-abstract`: `abstract_rightVisible_growth`, `neumannSeries_dualRVTransferOp`,
    `analyticOnNhd_neumannSeries_dualRVTransferOp`, `abstract_rightVisible_growth_neumann`.
  - `cor:SW-from-RV`: `avoidanceGrowthSystem`, `avoidanceTransferOp`, `avoidanceTransferOpC0`,
    `dualAvoidanceTransferOp`, `avoidanceGrowthSystem_quasiCompact`.
-/

@[expose] public section

namespace Papers.arxiv_2511_06118

open scoped ENNReal NNReal Topology
open Filter Set

section SeparablePredual

/-- **Lemma `lem:B0-invariant`**: for all `0 < θ < 1` and `0 < κ < 1`, the transfer operator `T_z`
maps the decaying subspace `WeightedC0 (sys.weight_pos hθ₀ hκ₀)` into itself. -/
theorem rvTransferOp_mem_weightedC0 (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ)
    (f : WeightedC0 (sys.weight_pos hθ₀ hκ₀)) :
    Filter.Tendsto
      (fun x ↦ invWeight (sys.weight θ κ) x *
        ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z f.toWeightedLp x‖)
      Filter.cofinite (𝓝 0) := by
  classical
  refine tendsto_cofinite_of_forall_length_le (sys.weight_pos hθ₀ hκ₀) sys.finite_length_le
    (fun x ↦ rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z f.toWeightedLp x) fun ε hε ↦ ?_
  let M : ℝ := ‖z‖ * branchingSup sys.branchingConst₀ sys.branchingConst₁ κ
  have hM_sup_nonneg : 0 ≤ branchingSup sys.branchingConst₀ sys.branchingConst₁ κ :=
    branchingSup_nonneg sys.branchingConst₀_nonneg sys.branchingConst₁_nonneg hκ₀.le
  have hM_nonneg : 0 ≤ M := by positivity
  let δ : ℝ := ε / (M + 1)
  have hδ : 0 < δ := by positivity
  have hfin : {y : sys.State | ¬ invWeight (sys.weight θ κ) y * ‖f y‖ < δ}.Finite :=
    Filter.eventually_cofinite.1 (f.tendsto_mul_norm.eventually (gt_mem_nhds hδ))
  refine ⟨hfin.toFinset.sup sys.length + 1, fun x hx ↦ ?_⟩
  have hchild : ∀ r : sys.Ext x, ‖f (sys.step x r)‖ ≤ δ * sys.weight θ κ (sys.step x r) := by
    intro r
    have hlen_step : sys.length (sys.step x r) = sys.length x + 1 := sys.length_step x r
    have hnot_mem : sys.step x r ∉ hfin.toFinset := by
      intro hmem
      have hle : sys.length (sys.step x r) ≤ hfin.toFinset.sup sys.length := Finset.le_sup hmem
      omega
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hnot_mem
    have hy_pos := sys.weight_pos hθ₀ hκ₀ (sys.step x r)
    calc
      ‖f (sys.step x r)‖
          = sys.weight θ κ (sys.step x r) *
              (invWeight (sys.weight θ κ) (sys.step x r) * ‖f (sys.step x r)‖) := by
            rw [invWeight_apply, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
      _ ≤ sys.weight θ κ (sys.step x r) * δ :=
            mul_le_mul_of_nonneg_left hnot_mem.le hy_pos.le
      _ = δ * sys.weight θ κ (sys.step x r) := mul_comm _ _
  have hw_pos := sys.weight_pos hθ₀ hκ₀ x
  have hsum_norm :
      ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z f.toWeightedLp x‖ ≤
        ∑ r : sys.Ext x, ‖z‖ * (δ * sys.weight θ κ (sys.step x r)) := by
    rw [rvTransferOp_apply]
    calc
      ‖∑ r : sys.Ext x, z * f.toWeightedLp (sys.step x r)‖
          ≤ ∑ r : sys.Ext x, ‖z * f.toWeightedLp (sys.step x r)‖ := norm_sum_le _ _
      _ ≤ ∑ r : sys.Ext x, ‖z‖ * (δ * sys.weight θ κ (sys.step x r)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, SequenceSpace.WeightedC0.toWeightedLp_apply]
          exact mul_le_mul_of_nonneg_left (hchild r) (norm_nonneg z)
  have hstep_sum :
      (∑ r : sys.Ext x, ‖z‖ * (δ * sys.weight θ κ (sys.step x r))) ≤
        (Fintype.card (sys.Ext x) : ℝ) *
          (‖z‖ * (δ * (sys.weight θ κ x * κ ^ (2 * sys.length x + 1)))) := by
    calc
      (∑ r : sys.Ext x, ‖z‖ * (δ * sys.weight θ κ (sys.step x r)))
          ≤ ∑ _r : sys.Ext x,
              ‖z‖ * (δ * (sys.weight θ κ x * κ ^ (2 * sys.length x + 1))) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            gcongr
            exact sys.weight_step_le hθ₀ hθ₁.le hκ₀ x r
      _ = (Fintype.card (sys.Ext x) : ℝ) *
            (‖z‖ * (δ * (sys.weight θ κ x * κ ^ (2 * sys.length x + 1)))) := by
          simp
  have hbranch :
      (Fintype.card (sys.Ext x) : ℝ) * κ ^ (2 * sys.length x + 1) ≤
        branchingSup sys.branchingConst₀ sys.branchingConst₁ κ := by
    calc
      (Fintype.card (sys.Ext x) : ℝ) * κ ^ (2 * sys.length x + 1)
          ≤ (sys.branchingConst₀ + sys.branchingConst₁ * sys.length x) *
              κ ^ (2 * sys.length x + 1) := by
            have hcard := sys.card_ext_le x
            gcongr
      _ = branchingTerm sys.branchingConst₀ sys.branchingConst₁ κ (sys.length x) := rfl
      _ ≤ branchingSup sys.branchingConst₀ sys.branchingConst₁ κ :=
            branchingTerm_le_branchingSup sys.branchingConst₀ sys.branchingConst₁
              hκ₀ hκ₁ (sys.length x)
  calc
    (sys.weight θ κ x)⁻¹ * ‖rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z f.toWeightedLp x‖
        ≤ (sys.weight θ κ x)⁻¹ *
            ((Fintype.card (sys.Ext x) : ℝ) *
              (‖z‖ * (δ * (sys.weight θ κ x * κ ^ (2 * sys.length x + 1))))) :=
          mul_le_mul_of_nonneg_left (hsum_norm.trans hstep_sum) (inv_nonneg.mpr hw_pos.le)
    _ = δ * (‖z‖ * ((Fintype.card (sys.Ext x) : ℝ) * κ ^ (2 * sys.length x + 1))) := by
          field_simp [hw_pos.ne']
    _ ≤ δ * M := by
          dsimp [M]
          gcongr
    _ ≤ δ * (M + 1) := by gcongr; linarith
    _ = ε := by
          dsimp [δ]
          exact div_mul_cancel₀ ε (by positivity)

/-- Bounded transfer operator `T_z` acting on the separable predual
`WeightedC0 (sys.weight_pos hθ₀ hκ₀)` for all `0 < θ < 1` and `0 < κ < 1` (`lem:B0-invariant`). -/
noncomputable def rvTransferOpC0 (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ) :
    WeightedC0 (sys.weight_pos hθ₀ hκ₀) →L[ℂ] WeightedC0 (sys.weight_pos hθ₀ hκ₀) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ SequenceSpace.WeightedC0.ofTendsto
        (fun x ↦ rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z f.toWeightedLp x)
        (rvTransferOp_mem_weightedC0 sys hθ₀ hθ₁ hκ₀ hκ₁ z f)
      map_add' := fun f g ↦ SequenceSpace.WeightedC0.ext fun x ↦ by
        simp only [SequenceSpace.WeightedC0.ofTendsto_apply, rvTransferOp_apply,
          SequenceSpace.WeightedC0.toWeightedLp_apply, SequenceSpace.WeightedC0.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ SequenceSpace.WeightedC0.ext fun x ↦ by
        simp only [SequenceSpace.WeightedC0.ofTendsto_apply, RingHom.id_apply, rvTransferOp_apply,
          SequenceSpace.WeightedC0.toWeightedLp_apply, SequenceSpace.WeightedC0.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring }
    (‖z‖ * branchingSup sys.branchingConst₀ sys.branchingConst₁ κ)
    (fun f ↦ by
      have hM := branchingSup_nonneg sys.branchingConst₀_nonneg sys.branchingConst₁_nonneg hκ₀.le
      refine SequenceSpace.WeightedC0.norm_le_of_forall_mul_le _ (by positivity) fun x ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, SequenceSpace.WeightedC0.ofTendsto_apply]
      have hbd := rvTransferFun_unif_bound_invWeight sys hθ₀ hθ₁ hκ₀ hκ₁ z f.toWeightedLp x
      rw [SequenceSpace.WeightedC0.norm_def f]
      exact hbd)

/-- Coordinate evaluation of `rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ z f`. -/
@[simp] theorem rvTransferOpC0_apply (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (z : ℂ) (f : WeightedC0 (sys.weight_pos hθ₀ hκ₀)) (x : sys.State) :
    rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ z f x = ∑ r : sys.Ext x, z * f (sys.step x r) := by
  have h :
      rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ z f x =
        rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z f.toWeightedLp x := rfl
  rw [h, rvTransferOp_apply]
  simp only [SequenceSpace.WeightedC0.toWeightedLp_apply]

/-- Operator norm bound `‖T_z‖ ≤ ‖z‖ M(κ)` on `WeightedC0 (sys.weight_pos hθ₀ hκ₀)`. -/
theorem norm_rvTransferOpC0_le (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ) :
    ‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ z‖ ≤
      ‖z‖ * branchingSup sys.branchingConst₀ sys.branchingConst₁ κ := by
  have hM := branchingSup_nonneg sys.branchingConst₀_nonneg sys.branchingConst₁_nonneg hκ₀.le
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end SeparablePredual

section DualOperator

/-- Banach adjoint `T_1^*` of `rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1` acting on
`WeightedL1 (sys.weight_pos hθ₀ hκ₀)` (`def:dual-operator`). -/
noncomputable def dualRVTransferOp (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    WeightedL1 (sys.weight_pos hθ₀ hκ₀) →L[ℂ] WeightedL1 (sys.weight_pos hθ₀ hκ₀) :=
  let e := toStrongDualEquiv (sys.weight_pos hθ₀ hκ₀)
  (e.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (((rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1).precomp ℂ).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Duality relation `⟨T_1^* μ, f⟩ = ⟨μ, T_1 f⟩` characterizing `dualRVTransferOp`
(`def:dual-operator`). -/
theorem pairing_dualRVTransferOp (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (μ : WeightedL1 (sys.weight_pos hθ₀ hκ₀))
    (f : WeightedC0 (sys.weight_pos hθ₀ hκ₀)) :
    pairing (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ) f.toWeightedLp =
      pairing μ (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f).toWeightedLp := by
  let e := toStrongDualEquiv (sys.weight_pos hθ₀ hκ₀)
  rw [← toStrongDualEquiv_apply (sys.weight_pos hθ₀ hκ₀)]
  have hcomp :
      e (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ) =
        ((rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1).precomp ℂ) (e μ) := by
    simp only [dualRVTransferOp, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.apply_symm_apply, e]
  rw [hcomp, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    toStrongDualEquiv_apply]

/-- Uniqueness of the Banach adjoint `dualRVTransferOp` with respect to `pairing`
(`def:dual-operator`). -/
theorem dualRVTransferOp_unique (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (S : WeightedL1 (sys.weight_pos hθ₀ hκ₀) →L[ℂ] WeightedL1 (sys.weight_pos hθ₀ hκ₀))
    (hS : ∀ (μ : WeightedL1 (sys.weight_pos hθ₀ hκ₀))
      (f : WeightedC0 (sys.weight_pos hθ₀ hκ₀)),
      pairing (S μ) f.toWeightedLp =
        pairing μ (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f).toWeightedLp) :
    S = dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ := by
  let e := toStrongDualEquiv (sys.weight_pos hθ₀ hκ₀)
  refine ContinuousLinearMap.ext fun μ ↦ e.injective ?_
  ext f
  rw [toStrongDualEquiv_apply, hS μ f, ← pairing_dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ f,
    ← toStrongDualEquiv_apply]

/-- Operator norm bound `‖T_1^*‖ ≤ ‖T_1|_{𝓑_{θ,κ}⁰}‖` for the Banach adjoint (`def:dual-operator`).
-/
theorem norm_dualRVTransferOp_le (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ ≤ ‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1‖ := by
  let e := toStrongDualEquiv (sys.weight_pos hθ₀ hκ₀)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun μ ↦ ?_
  have hiso :
      ‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ‖ =
        ‖((rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1).precomp ℂ) (e μ)‖ := by
    rw [← e.norm_map]
    congr 1
    simp only [dualRVTransferOp, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.apply_symm_apply, e]
  rw [hiso]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg μ)) fun f ↦ ?_
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
  calc
    ‖(e μ) (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f)‖
        ≤ ‖e μ‖ * ‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f‖ := (e μ).le_opNorm _
    _ ≤ ‖μ‖ * (‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1‖ * ‖f‖) := by
          rw [e.norm_map]
          exact mul_le_mul_of_nonneg_left
            ((rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1).le_opNorm f) (norm_nonneg μ)
    _ = ‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1‖ * ‖μ‖ * ‖f‖ := by ring

/-- Exact Banach-adjoint operator norm identity `‖T_1^*‖ = ‖T_1|_{𝓑_{θ,κ}⁰}‖`
(`def:dual-operator`). -/
theorem norm_dualRVTransferOp_eq (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ = ‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1‖ := by
  refine le_antisymm (norm_dualRVTransferOp_le sys hθ₀ hθ₁ hκ₀ hκ₁) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  by_cases hzero : ‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f‖ = 0
  · rw [hzero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg f)
  · obtain ⟨Λ, hΛ_norm, hΛ_apply⟩ :=
      exists_dual_vector ℂ (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f) hzero
    let e := toStrongDualEquiv (sys.weight_pos hθ₀ hκ₀)
    let μ : WeightedL1 (sys.weight_pos hθ₀ hκ₀) := e.symm Λ
    have hμ_norm : ‖μ‖ = 1 := by
      rw [show μ = e.symm Λ from rfl, e.symm.norm_map, hΛ_norm]
    have heμ : e μ = Λ := e.apply_symm_apply Λ
    have hnorm_eq :
        ‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f‖ =
          ‖Λ (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f)‖ := by
      rw [hΛ_apply]
      simp
    have hdual_val :
        Λ (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f) =
          (e (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ)) f := by
      rw [← heμ, toStrongDualEquiv_apply,
        ← pairing_dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ f, ← toStrongDualEquiv_apply]
    calc
      ‖rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f‖
          = ‖Λ (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 f)‖ := hnorm_eq
      _ = ‖(e (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ)) f‖ := by rw [hdual_val]
      _ ≤ ‖e (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ)‖ * ‖f‖ :=
            (e (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ)).le_opNorm f
      _ = ‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ‖ * ‖f‖ := by rw [e.norm_map]
      _ ≤ (‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ * ‖μ‖) * ‖f‖ :=
            mul_le_mul_of_nonneg_right
              ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁).le_opNorm μ) (norm_nonneg f)
      _ = ‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ * ‖f‖ := by rw [hμ_norm, mul_one]

end DualOperator

section AbstractGrowth

private lemma clm_norm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  cases n with
  | zero => simpa only [pow_zero, ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
  | succ n => exact norm_pow_le' T (Nat.succ_pos n)

/-- **Neumann-series inverse and scalar evaluation (`thm:RV-abstract` proof)**: for every
`0 < θ < 1`, `0 < κ < 1`, and `z` in the disc `Metric.ball 0 (1 / (‖T₁‖ + 1))`, the Neumann
series `∑' n, z ^ n • (T₁ ^ n)` converges in operator norm, yields the two-sided inverse to
`1 - z • T₁` (so `IsUnit (1 - z • T₁)`), and commutes with evaluation against any continuous
linear functional `Λ` and element `μ : WeightedL1 (sys.weight_pos hθ₀ hκ₀)`. -/
theorem neumannSeries_dualRVTransferOp (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / (‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ + 1))) :
    Summable (fun n : ℕ ↦ z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) ∧
      (1 - z • dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁) *
          (∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) = 1 ∧
      (∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) *
          (1 - z • dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁) = 1 ∧
      IsUnit (1 - z • dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁) ∧
      (∀ (Λ : StrongDual ℂ (WeightedL1 (sys.weight_pos hθ₀ hκ₀)))
         (μ : WeightedL1 (sys.weight_pos hθ₀ hκ₀)),
        Summable (fun n : ℕ ↦ Λ ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n) μ) * z ^ n) ∧
          ∑' n : ℕ, Λ ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n) μ) * z ^ n =
            Λ ((∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) μ)) := by
  let T₁ := dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁
  let M : ℝ := ‖T₁‖ + 1
  have hM_pos : 0 < M := by positivity
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hr_lt : ‖z‖ * M < 1 := by
    calc
      ‖z‖ * M < (1 / M) * M := mul_lt_mul_of_pos_right hz hM_pos
      _ = 1 := div_mul_cancel₀ 1 hM_pos.ne'
  have hsum : Summable (fun n : ℕ ↦ z ^ n • (T₁ ^ n)) := by
    refine (summable_geometric_of_lt_one (by positivity) hr_lt).of_norm_bounded fun n ↦ ?_
    calc
      ‖z ^ n • (T₁ ^ n)‖ = ‖z‖ ^ n * ‖T₁ ^ n‖ := by rw [norm_smul, norm_pow]
      _ ≤ ‖z‖ ^ n * ‖T₁‖ ^ n :=
          mul_le_mul_of_nonneg_left (clm_norm_pow_le T₁ n) (pow_nonneg (norm_nonneg z) n)
      _ ≤ ‖z‖ ^ n * M ^ n := by gcongr; linarith
      _ = (‖z‖ * M) ^ n := (mul_pow _ _ n).symm
  have hsum_pow : Summable (fun n : ℕ ↦ (z • T₁) ^ n) := by
    simpa only [smul_pow] using hsum
  have hleft : (1 - z • T₁) * (∑' n : ℕ, z ^ n • (T₁ ^ n)) = 1 := by
    simpa only [smul_pow] using hsum_pow.one_sub_mul_tsum_pow
  have hright : (∑' n : ℕ, z ^ n • (T₁ ^ n)) * (1 - z • T₁) = 1 := by
    simpa only [smul_pow] using hsum_pow.tsum_pow_mul_one_sub
  have hunit : IsUnit (1 - z • T₁) :=
    ⟨⟨1 - z • T₁, ∑' n : ℕ, z ^ n • (T₁ ^ n), hleft, hright⟩, rfl⟩
  refine ⟨hsum, hleft, hright, hunit, fun Λ μ ↦ ?_⟩
  let E := WeightedL1 (sys.weight_pos hθ₀ hκ₀)
  let Φ : (E →L[ℂ] E) →L[ℂ] ℂ := Λ.comp (ContinuousLinearMap.apply ℂ E μ)
  have hterm : ∀ n : ℕ, Φ (z ^ n • (T₁ ^ n)) = Λ ((T₁ ^ n) μ) * z ^ n := fun n ↦ by
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have hsum_scalar : Summable (fun n : ℕ ↦ Λ ((T₁ ^ n) μ) * z ^ n) := by
    simpa only [hterm] using Φ.summable hsum
  have heval : ∑' n : ℕ, Λ ((T₁ ^ n) μ) * z ^ n = Λ ((∑' n : ℕ, z ^ n • (T₁ ^ n)) μ) := by
    have hmap := (Φ.map_tsum hsum).symm
    simp_rw [hterm] at hmap
    exact hmap
  exact ⟨hsum_scalar, heval⟩

/-- Operator-valued analyticity of the Neumann series `z ↦ ∑' n, z ^ n • (T₁ ^ n)` on
`Metric.ball 0 (1 / (‖T₁‖ + 1))` (`thm:RV-abstract` proof). -/
theorem analyticOnNhd_neumannSeries_dualRVTransferOp (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n))
      (Metric.ball (0 : ℂ) (1 / (‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ + 1))) := by
  let T₁ := dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁
  let M : ℝ := ‖T₁‖ + 1
  have hM_pos : 0 < M := by positivity
  let R : ℝ := 1 / M
  have hR_pos : 0 < R := by positivity
  let E := WeightedL1 (sys.weight_pos hθ₀ hκ₀)
  let p : FormalMultilinearSeries ℂ ℂ (E →L[ℂ] E) := fun n ↦
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T₁ ^ n)
  let rNN : ℝ≥0 := ⟨R, hR_pos.le⟩
  have hrad : (rNN : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    rw [ContinuousMultilinearMap.norm_mkPiRing]
    calc
      ‖T₁ ^ n‖ * (rNN : ℝ) ^ n ≤ ‖T₁‖ ^ n * (1 / M) ^ n := by
        have hr_eq : (rNN : ℝ) = 1 / M := rfl
        rw [hr_eq]
        exact mul_le_mul_of_nonneg_right (clm_norm_pow_le T₁ n) (by positivity)
      _ ≤ M ^ n * (1 / M) ^ n := by gcongr; linarith
      _ = (M * (1 / M)) ^ n := (mul_pow _ _ n).symm
      _ = 1 := by rw [mul_one_div_cancel hM_pos.ne', one_pow]
  have hfun_eq : (fun z : ℂ ↦ ∑' n : ℕ, z ^ n • (T₁ ^ n)) = p.sum := by
    funext z
    simp [FormalMultilinearSeries.sum, p]
  rw [hfun_eq]
  intro z hz
  refine p.analyticOnNhd z ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_eball, edist_zero_right]
  have hlt : (‖z‖₊ : ℝ≥0∞) < (rNN : ℝ≥0∞) := by exact_mod_cast hz
  exact lt_of_lt_of_le hlt hrad

private lemma analyticOnNhd_scalar_neumann (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (Λ : StrongDual ℂ (WeightedL1 (sys.weight_pos hθ₀ hκ₀))) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∑' n : ℕ,
        Λ ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
          (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)) * z ^ n)
      (Metric.ball 0 (1 / (‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ + 1))) := by
  let E := WeightedL1 (sys.weight_pos hθ₀ hκ₀)
  let μ₀ : E := dirac (sys.weight_pos hθ₀ hκ₀) sys.root
  let Φ : (E →L[ℂ] E) →L[ℂ] ℂ := Λ.comp (ContinuousLinearMap.apply ℂ E μ₀)
  have hana_op := analyticOnNhd_neumannSeries_dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁
  have hana_comp :
      AnalyticOnNhd ℂ
        (fun z : ℂ ↦ Λ ((∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) μ₀))
        (Metric.ball 0 (1 / (‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ + 1))) :=
    (Φ.analyticOnNhd Set.univ).comp hana_op (Set.mapsTo_univ _ _)
  exact AnalyticOnNhd.congr Metric.isOpen_ball hana_comp fun z hz ↦
    ((neumannSeries_dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ hz).2.2.2.2 Λ μ₀).2.symm

/-- **Theorem `thm:RV-abstract` (Abstract right-visible growth)**: for every
`RightVisibleSystem`, there exist `0 < θ < 1`, `0 < κ < 1`, and `R > 0` such that:
(a) for all `‖z‖ ≤ 1`, `T_z` is bounded and quasi-compact on
`WeightedLInf (sys.weight_pos hθ₀ hκ₀)`;
(b) the operator Neumann series `∑ z^n (T_1^*)^n` is norm-summable on `Metric.ball 0 R`;
(c) for every continuous linear functional `Λ` on `WeightedL1 (sys.weight_pos hθ₀ hκ₀)`, the
scalar series `z ↦ ∑' n : ℕ, Λ ((T_1^*)^n δ_{x_∅}) z^n` is summable on `Metric.ball 0 R`
(positive radius of convergence) and is analytic on `Metric.ball 0 R`. -/
theorem abstract_rightVisible_growth (sys : RightVisibleSystem) :
    ∃ (θ κ R : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1), 0 < R ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z).IsQuasiCompactOperator) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R,
        Summable (fun n : ℕ ↦ z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n))) ∧
      (∀ Λ : StrongDual ℂ (WeightedL1 (sys.weight_pos hθ₀ hκ₀)),
        (∀ z ∈ Metric.ball (0 : ℂ) R,
          Summable (fun n : ℕ ↦
            Λ ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
              (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)) * z ^ n)) ∧
        AnalyticOnNhd ℂ
          (fun z : ℂ ↦ ∑' n : ℕ,
            Λ ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
              (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)) * z ^ n)
          (Metric.ball 0 R)) := by
  have hθ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨κ, _, hκ₀, hκ₁, _, _⟩ := exists_kappa_norm_rvTransferOp_le sys hθ₀ hθ₁
  let R : ℝ := 1 / (‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ + 1)
  exact ⟨1 / 2, κ, R, hθ₀, hθ₁, hκ₀, hκ₁, by positivity,
    fun z hz ↦ isQuasiCompactOperator_rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ hz,
    fun z hz ↦ (neumannSeries_dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ hz).1,
    fun Λ ↦
      ⟨fun z hz ↦ ((neumannSeries_dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ hz).2.2.2.2 Λ
          (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)).1,
       analyticOnNhd_scalar_neumann sys hθ₀ hθ₁ hκ₀ hκ₁ Λ⟩⟩

/-- **Theorem `thm:RV-abstract` (with Neumann-series resolvent inverse)**: extends
`abstract_rightVisible_growth` with operator-valued analyticity of `∑' n, z ^ n • (T₁ ^ n)`,
two-sided inversion of `1 - z • T₁`, `IsUnit (1 - z • T₁)`, and the scalar evaluation identity
`∑' n, Λ ((T₁ ^ n) μ) * z ^ n = Λ ((∑' n, z ^ n • (T₁ ^ n)) μ)` on `Metric.ball 0 R`. -/
theorem abstract_rightVisible_growth_neumann (sys : RightVisibleSystem) :
    ∃ (θ κ R : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1), 0 < R ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ z).IsQuasiCompactOperator) ∧
      AnalyticOnNhd ℂ
        (fun z : ℂ ↦ ∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n))
        (Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R,
        Summable (fun n : ℕ ↦ z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) ∧
          (1 - z • dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁) *
              (∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) = 1 ∧
          (∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) *
              (1 - z • dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁) = 1 ∧
          IsUnit (1 - z • dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁) ∧
          (∀ (Λ : StrongDual ℂ (WeightedL1 (sys.weight_pos hθ₀ hκ₀)))
             (μ : WeightedL1 (sys.weight_pos hθ₀ hκ₀)),
            Summable (fun n : ℕ ↦ Λ ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n) μ) * z ^ n) ∧
              ∑' n : ℕ, Λ ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n) μ) * z ^ n =
                Λ ((∑' n : ℕ, z ^ n • (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)) μ))) ∧
      (∀ Λ : StrongDual ℂ (WeightedL1 (sys.weight_pos hθ₀ hκ₀)),
        AnalyticOnNhd ℂ
          (fun z : ℂ ↦ ∑' n : ℕ,
            Λ ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
              (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)) * z ^ n)
          (Metric.ball 0 R)) := by
  have hθ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨κ, _, hκ₀, hκ₁, _, _⟩ := exists_kappa_norm_rvTransferOp_le sys hθ₀ hθ₁
  let R : ℝ := 1 / (‖dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁‖ + 1)
  exact ⟨1 / 2, κ, R, hθ₀, hθ₁, hκ₀, hκ₁, by positivity,
    fun z hz ↦ isQuasiCompactOperator_rvTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ hz,
    analyticOnNhd_neumannSeries_dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁,
    fun z hz ↦ neumannSeries_dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ hz,
    fun Λ ↦ analyticOnNhd_scalar_neumann sys hθ₀ hθ₁ hκ₀ hκ₁ Λ⟩

end AbstractGrowth

section AvoidanceSpecialization

/-- Specialization of `RightVisibleSystem` to `v`-avoiding permutations grown by legal right
insertions (`cor:SW-from-RV`). -/
noncomputable def avoidanceGrowthSystem (v : PatternPerm) : RightVisibleSystem where
  State := AvoidanceState v
  root := AvoidanceState.empty v
  length := AvoidanceState.length
  complexity := AvoidanceState.frontierSize
  Ext x := {r : Fin (x.length + 1) // r ∈ x.admissibleRanks}
  step x r := x.step r.1 r.2
  finite_length_le := AvoidanceState.finite_length_le v
  length_step x r := x.length_step r.1 r.2
  complexity_le_step x r := x.frontierSize_le_step r.1 r.2
  branchingConst₀ := 1
  branchingConst₁ := 1
  branchingConst₀_nonneg := zero_le_one
  branchingConst₁_nonneg := zero_le_one
  card_ext_le x := by
    rw [Fintype.card_coe]
    have hle : (x.admissibleRanks.card : ℝ) ≤ ((x.length + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr x.card_admissibleRanks_le
    push_cast at hle
    linarith

@[simp] theorem avoidanceGrowthSystem_state (v : PatternPerm) :
    (avoidanceGrowthSystem v).State = AvoidanceState v := rfl

@[simp] theorem avoidanceGrowthSystem_root (v : PatternPerm) :
    (avoidanceGrowthSystem v).root = AvoidanceState.empty v := rfl

/-- Remark after `lem:legal-preserves-Av`: for every classical pattern `v` with `2 ≤ v.size`,
every `v`-avoiding state `x` has at least one admissible right-insertion rank. -/
theorem avoidance_admissibleRanks_nonempty {v : PatternPerm} (hv : 2 ≤ v.size)
    (x : AvoidanceState v) : x.admissibleRanks.Nonempty := by
  by_cases h0 : (v.perm (lastIdx v)).val = 0
  · refine ⟨Fin.last x.length, (mem_legalRanks_iff v x.perm _).mpr fun hmem ↦ ?_⟩
    obtain ⟨p, hp_front, hp_forb⟩ := Finset.mem_biUnion.mp hmem
    have hp := ((mem_frontier_iff v x.perm p).mp hp_front).1
    have hpred := (mem_forbiddenRanks_iff_pred hp (Fin.last x.length)).mp hp_forb
    let l : Fin (v.size - 1) := ⟨0, by omega⟩
    have hne : v.perm (lastIdx v) ≠ v.perm (prefixIdx v l) := fun heq ↦
      lt_irrefl _ (v.perm.injective heq ▸ prefixIdx_lt_lastIdx v l)
    have hlt : v.perm (lastIdx v) < v.perm (prefixIdx v l) := Fin.lt_def.mpr (by
      have hne_val : (v.perm (lastIdx v)).val ≠ (v.perm (prefixIdx v l)).val :=
        fun h ↦ hne (Fin.ext h)
      omega)
    have hle : x.length ≤ (x.perm (p l)).val := (hpred l).2 hlt
    exact absurd hle (not_le_of_gt (x.perm (p l)).isLt)
  · refine ⟨⟨0, Nat.succ_pos x.length⟩, (mem_legalRanks_iff v x.perm _).mpr fun hmem ↦ ?_⟩
    obtain ⟨p, hp_front, hp_forb⟩ := Finset.mem_biUnion.mp hmem
    have hp := ((mem_frontier_iff v x.perm p).mp hp_front).1
    have hpred := (mem_forbiddenRanks_iff_pred hp ⟨0, Nat.succ_pos x.length⟩).mp hp_forb
    let i₀ : Fin v.size := v.perm.symm ⟨0, v.size_pos⟩
    have hi₀_val : (v.perm i₀).val = 0 := by simp [i₀]
    have hi₀_lt : v.perm i₀ < v.perm (lastIdx v) := Fin.lt_def.mpr (by omega)
    have hi₀_ne : i₀ ≠ lastIdx v := fun heq ↦ lt_irrefl _ (heq ▸ hi₀_lt)
    have hi₀_lt_sub : i₀.val < v.size - 1 := by
      have hi₀_isLt := i₀.isLt
      have hne_val : i₀.val ≠ (lastIdx v).val := fun h ↦ hi₀_ne (Fin.ext h)
      simp only [lastIdx_val] at hne_val
      omega
    let l : Fin (v.size - 1) := ⟨i₀.val, hi₀_lt_sub⟩
    have hlt_perm : v.perm (prefixIdx v l) < v.perm (lastIdx v) := by
      simpa [show prefixIdx v l = i₀ from Fin.ext rfl] using hi₀_lt
    exact Nat.not_lt_zero _ ((hpred l).1 hlt_perm)

/-- Extension-type nonemptiness for `avoidanceGrowthSystem v` when `2 ≤ v.size` (remark after
`lem:legal-preserves-Av`). -/
theorem nonempty_avoidanceGrowthSystem_ext {v : PatternPerm} (hv : 2 ≤ v.size)
    (x : AvoidanceState v) : Nonempty ((avoidanceGrowthSystem v).Ext x) := by
  obtain ⟨r, hr⟩ := avoidance_admissibleRanks_nonempty hv x
  exact ⟨⟨r, hr⟩⟩

/-- Transfer operator `T_{v,z}` on `WeightedLInf` for `v`-avoiding permutations (`cor:SW-from-RV`).
-/
noncomputable abbrev avoidanceTransferOp (v : PatternPerm) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ) :=
  rvTransferOp (avoidanceGrowthSystem v) hθ₀ hθ₁ hκ₀ hκ₁ z

/-- Transfer operator `T_{v,z}` on the separable predual `WeightedC0` for `v`-avoiding
permutations (`cor:SW-from-RV`). -/
noncomputable abbrev avoidanceTransferOpC0 (v : PatternPerm) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ) :=
  rvTransferOpC0 (avoidanceGrowthSystem v) hθ₀ hθ₁ hκ₀ hκ₁ z

/-- Dual transfer operator `T_{v,1}^*` on `WeightedL1` for `v`-avoiding permutations
(`cor:SW-from-RV`). -/
noncomputable abbrev dualAvoidanceTransferOp (v : PatternPerm) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :=
  dualRVTransferOp (avoidanceGrowthSystem v) hθ₀ hθ₁ hκ₀ hκ₁

/-- **Lemma `lem:Tvz-bounded`** for `avoidanceTransferOp`: for every `v` and `0 < θ < 1`, there
exist `0 < κ < 1` and `r₀ ≥ 1` such that `‖T_{v,z}‖ ≤ 1` for all `‖z‖ ≤ r₀`. -/
theorem exists_kappa_norm_avoidanceTransferOp_le (v : PatternPerm) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ (κ r₀ : ℝ) (hκ₀ : 0 < κ) (hκ₁ : κ < 1),
      1 ≤ r₀ ∧ ∀ z : ℂ, ‖z‖ ≤ r₀ →
        ‖avoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ z‖ ≤ 1 :=
  exists_kappa_norm_rvTransferOp_le (avoidanceGrowthSystem v) hθ₀ hθ₁

/-- **Lemma `lem:B0-invariant`** for `avoidanceTransferOp`: for all `0 < θ < 1` and `0 < κ < 1`,
`T_{v,z}` preserves `WeightedC0 ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀)`. -/
theorem avoidanceTransferOp_mem_weightedC0 (v : PatternPerm) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ)
    (f : WeightedC0 ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀)) :
    Filter.Tendsto
      (fun x ↦ invWeight ((avoidanceGrowthSystem v).weight θ κ) x *
        ‖avoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ z f.toWeightedLp x‖)
      Filter.cofinite (𝓝 0) :=
  rvTransferOp_mem_weightedC0 (avoidanceGrowthSystem v) hθ₀ hθ₁ hκ₀ hκ₁ z f

/-- **Corollary `cor:SW-from-RV` (quasi-compactness for `Av(v)`)**: for every classical pattern
`v : PatternPerm`, there exist parameters `0 < θ < 1` and `0 < κ < 1` such that the avoidance
transfer operator `T_{v,z}` is quasi-compact on `𝓑_{θ,κ}` for all `‖z‖ ≤ 1`. -/
theorem avoidanceGrowthSystem_quasiCompact (v : PatternPerm) :
    ∃ (θ κ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1),
      ∀ z : ℂ, ‖z‖ ≤ 1 →
        (avoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ z).IsQuasiCompactOperator := by
  obtain ⟨θ, κ, _, hθ₀, hθ₁, hκ₀, hκ₁, _, hqc, _, _⟩ :=
    abstract_rightVisible_growth (avoidanceGrowthSystem v)
  exact ⟨θ, κ, hθ₀, hθ₁, hκ₀, hκ₁, hqc⟩

/-- Concrete non-degenerate witness for `avoidanceGrowthSystem PatternPerm.perm231`: the
`231`-avoiding state `π = 12` of length `2` has `2` admissible right extensions (`1` and `2`), and
`dualAvoidanceTransferOp PatternPerm.perm231` is nonzero for all `0 < θ < 1` and `0 < κ < 1`. -/
theorem dualOperator_witness_perm231 {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ x : (avoidanceGrowthSystem PatternPerm.perm231).State,
      (avoidanceGrowthSystem PatternPerm.perm231).length x = 2 ∧
        Fintype.card ((avoidanceGrowthSystem PatternPerm.perm231).Ext x) = 2 ∧
        dualAvoidanceTransferOp PatternPerm.perm231 hθ₀ hθ₁ hκ₀ hκ₁ ≠ 0 := by
  let v := PatternPerm.perm231
  let sys := avoidanceGrowthSystem v
  let π : Equiv.Perm (Fin 2) := PatternPerm.perm12.perm
  have hπ : π.AvoidsPattern v := Equiv.Perm.avoidsPattern_of_lt _ (by decide)
  have hadm : legalRanks v π = ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 3)) := by
    ext r
    rw [mem_legalRanks_iff_avoidsPattern_rightInsert hπ r, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases r <;> dsimp only
    · rw [show ((⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ ∨
          (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩) ↔ False by simp [Fin.ext_iff],
        iff_false, Equiv.Perm.avoidsPattern_iff, not_not,
        Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      refine ⟨RelEmbedding.refl (· ≤ ·), fun i j ↦ ?_⟩
      dsimp only [π, v]
      fin_cases i <;> fin_cases j <;> decide
    · rw [show ((⟨1, by decide⟩ : Fin 3) = ⟨1, by decide⟩ ∨
          (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩) ↔ True by simp [Fin.ext_iff],
        iff_true, Equiv.Perm.avoidsPattern_iff,
        Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      rintro ⟨e, he⟩
      have h20 := (he ⟨2, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
      change rightInsert π ⟨1, by decide⟩ (e ⟨2, by decide⟩) <
        rightInsert π ⟨1, by decide⟩ (e ⟨0, by decide⟩) at h20
      have h01' : (e ⟨0, by decide⟩).val < (e ⟨1, by decide⟩).val := e.strictMono (by decide)
      have h12' : (e ⟨1, by decide⟩).val < (e ⟨2, by decide⟩).val := e.strictMono (by decide)
      have ha0 : e ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext (by change _ = 0; omega)
      have ha2 : e ⟨2, by decide⟩ = ⟨2, by decide⟩ := Fin.ext (by change _ = 2; omega)
      dsimp only [π] at h20
      rw [ha0, ha2] at h20
      exact absurd h20 (by decide)
    · rw [show ((⟨2, by decide⟩ : Fin 3) = ⟨1, by decide⟩ ∨
          (⟨2, by decide⟩ : Fin 3) = ⟨2, by decide⟩) ↔ True by simp [Fin.ext_iff],
        iff_true, Equiv.Perm.avoidsPattern_iff,
        Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      rintro ⟨e, he⟩
      have h20 := (he ⟨2, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
      change rightInsert π ⟨2, by decide⟩ (e ⟨2, by decide⟩) <
        rightInsert π ⟨2, by decide⟩ (e ⟨0, by decide⟩) at h20
      have h01' : (e ⟨0, by decide⟩).val < (e ⟨1, by decide⟩).val := e.strictMono (by decide)
      have h12' : (e ⟨1, by decide⟩).val < (e ⟨2, by decide⟩).val := e.strictMono (by decide)
      have ha0 : e ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext (by change _ = 0; omega)
      have ha2 : e ⟨2, by decide⟩ = ⟨2, by decide⟩ := Fin.ext (by change _ = 2; omega)
      dsimp only [π] at h20
      rw [ha0, ha2] at h20
      exact absurd h20 (by decide)
  let x : sys.State := (⟨2, π, hπ⟩ : AvoidanceState v)
  have hcard : Fintype.card (sys.Ext x) = 2 := by
    have hcard_eq : Fintype.card (sys.Ext x) = (legalRanks v π).card := by
      dsimp only [sys, avoidanceGrowthSystem, x]
      exact Fintype.card_coe _
    rw [hcard_eq, hadm]
    exact Finset.card_pair (by intro h; simp at h)
  refine ⟨x, rfl, hcard, fun hdual ↦ ?_⟩
  let x₀ : sys.State := sys.root
  let r₀ : Fin (x₀.length + 1) := ⟨0, by decide⟩
  have hr₀ : r₀ ∈ x₀.admissibleRanks := by
    change r₀ ∈ legalRanks v x₀.perm
    rw [mem_legalRanks_iff_avoidsPattern_rightInsert x₀.avoids r₀]
    exact Equiv.Perm.avoidsPattern_of_lt _ (by decide)
  let e₀ : sys.Ext x₀ := ⟨r₀, hr₀⟩
  let y₀ : sys.State := sys.step x₀ e₀
  let μ₀ : WeightedL1 (sys.weight_pos hθ₀ hκ₀) := dirac (sys.weight_pos hθ₀ hκ₀) x₀
  let f₀ : WeightedC0 (sys.weight_pos hθ₀ hκ₀) := c0Single (sys.weight_pos hθ₀ hκ₀) y₀ 1
  have heval : pairing (dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ μ₀) f₀.toWeightedLp = 1 := by
    rw [pairing_dualRVTransferOp]
    dsimp only [μ₀]
    rw [pairing_dirac, SequenceSpace.WeightedC0.toWeightedLp_apply, rvTransferOpC0_apply]
    have huniq : ∀ r : sys.Ext x₀, r = e₀ := fun r ↦ by
      refine Subtype.ext (Fin.ext ?_)
      have h := r.1.isLt
      have h0 : x₀.length = 0 := rfl
      omega
    have huniv : (Finset.univ : Finset (sys.Ext x₀)) = {e₀} := by
      ext r; simp [huniq r]
    rw [huniv, Finset.sum_singleton]
    dsimp only [f₀]
    rw [c0Single_apply, one_mul]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hzero : pairing (dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ μ₀) f₀.toWeightedLp = 0 := by
    rw [hdual, zero_apply, pairing_def]
    simp only [SequenceSpace.WeightedLp.zero_apply, zero_mul, tsum_zero]
  rw [heval] at hzero
  exact one_ne_zero hzero

end AvoidanceSpecialization

end Papers.arxiv_2511_06118
