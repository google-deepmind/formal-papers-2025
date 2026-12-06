module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08229.Nonresonance

import PaperLib.Analysis.Sobolev.WkpReflexive
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Counterexamples on `unitBallR2` for the Constrained Cone $\mathcal{C}$ (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes concrete, verified counterexamples on the
2-dimensional open unit ball `Ω = unitBallR2` (`N = 2`, satisfying all standing hypotheses `(C1)`–
`(C5)`, `1 < p, q < ∞`, `p ≠ q`) refuting the literal constrained-cone (`\mathcal{C}`) statements
of Lemma 9 (iii) (`Manuscript.tex:449`), Theorem 1 (`Manuscript.tex:183`), Corollary 1 (i)–(ii)
(`Manuscript.tex:187`), Theorem 2 (`Manuscript.tex:200`), and Theorem 3 (`Manuscript.tex:212`) in
`Manuscript.tex` (`arXiv:2507.08229v1`).

Specifically:
* **Neumann eigenvalue counterexample** (`neumann_Lambda_q_lt_Lambda_q_constr_unitBallR2`,
  `neumann_isEigenvalue_at_Lambda_q_constr_unitBallR2`): for `N = 2`, `Ω = unitBallR2`, `p = 2`,
  `q = 3`, `c_1 = c_2 = 1`, `m = 1`, `ρ = 0`, we have `1 = Λ_3(1,0) < Λ_3^{constr}(1,0)` and
  `λ = Λ_3^{constr}(1,0)` is an eigenvalue of problem `(2)`. This refutes the
  constrained-`\mathcal{C}` versions of Lemma 9 (iii), Theorem 1, and Corollary 1 (ii).
* **Steklov eigenvalue counterexample**
  (`steklov_exists_isEigenvalue_at_Lambda_q_constr_unitBallR2`): for `N = 2`, `Ω = unitBallR2`,
  `p = 3`, `q = 2`, `c_1 = 1`, `m = 0`, `ρ = 1`, there exists a positive constant weight
  `c_2 ≡ ε > 0` satisfying `(C1)` such that `Λ_2(0,1) < Λ_2^{constr}(0,1)` and
  `λ = Λ_2^{constr}(0,1)` is an eigenvalue of problem `(2)`. This refutes the
  constrained-`\mathcal{C}` version of Corollary 1 (i).
* **Nonresonance counterexamples** (`not_exists_weakSolution_below_Lambda_q_constr_unitBallR2`,
  `not_exists_weakSolution_below_constr_line_unitBallR2`): for `N = 2`, `Ω = unitBallR2`, `p = 2`,
  `q = 3`, `c_1 = c_2 = 1`, `m = 1`, `ρ = 0`, `f(x,u) = u + |u|u + 1`, `g = 0`, `λ = 1`, `μ = 0`,
  all hypotheses `(C1)`–`(C5)` and the constrained nonresonance inequalities
  `max{λ, μ} < Λ_3^{constr}(1,0)` and `Π_3^{constr} μ + Γ_3^{constr} λ < Π_3^{constr} Γ_3^{constr}`
  hold, yet problem `(1)` admits **no** weak solution in `W^{1,3}(Ω)`. This refutes the
  constrained-`\mathcal{C}` versions of Theorems 2 and 3.

See `README.md#formalization-notes` for full mathematical context.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

section CounterexampleHelpers

private lemma isPreconnected_unitBallR2 :
    IsPreconnected (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [show (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 from coe_unitBallR2]
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected

private lemma nonempty_unitBallR2 :
    (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, by rw [coe_unitBallR2]; simp⟩

private lemma vol_unitBallR2_pos :
    0 < (volume.restrict (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp isBoundedLipschitzDomain_unitBallR2).1
  rw [Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos
    (unitBallR2.isOpen.measure_pos volume nonempty_unitBallR2).ne' hΩ_bdd.measure_lt_top.ne

private lemma surf_unitBallR2_pos :
    0 < (euclideanSurfaceMeasure
      (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
  have hΩ := isBoundedLipschitzDomain_unitBallR2
  have hsurf_eq : euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) univ =
      euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))
        (frontier (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      euclideanSurfaceMeasure_univ]
  rw [hsurf_eq]
  exact ENNReal.toReal_pos
    (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ nonempty_unitBallR2).ne'
    (euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ).ne

private lemma isFiniteMeasure_vol_unitBallR2 :
    IsFiniteMeasure (volume.restrict (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_restrict.mpr
    (isBoundedLipschitzDomain_iff.mp isBoundedLipschitzDomain_unitBallR2).1.measure_lt_top.ne

private lemma isFiniteMeasure_surf_unitBallR2 :
    IsFiniteMeasure
      (euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hΩ := isBoundedLipschitzDomain_unitBallR2
  refine ⟨?_⟩
  have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
  rwa [euclideanSurfaceMeasure_univ]

private lemma integral_one_vol_pos :
    0 < ∫ x in (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))),
      (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  have _ := isFiniteMeasure_vol_unitBallR2
  simp only [Pi.one_apply, integral_const, Measure.real, smul_eq_mul, mul_one]
  exact vol_unitBallR2_pos

private lemma condC1_const_unitBallR2 {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    CondC1 unitBallR2 (fun _ ↦ c₁) (fun _ ↦ c₂) := by
  have _ := isFiniteMeasure_vol_unitBallR2
  have hvol := vol_unitBallR2_pos
  rw [condC1_iff]
  refine ⟨memLp_const c₁, memLp_const c₂, Eventually.of_forall fun _ ↦ hc₁.le,
    Eventually.of_forall fun _ ↦ hc₂.le, ?_, ?_⟩
  · simp only [integral_const, Measure.real, smul_eq_mul]
    exact mul_pos hvol hc₁
  · simp only [integral_const, Measure.real, smul_eq_mul]
    exact mul_pos hvol hc₂

private lemma condC1_one_one_unitBallR2 : CondC1 unitBallR2 1 1 :=
  condC1_const_unitBallR2 zero_lt_one zero_lt_one

private lemma condC2_neumann_unitBallR2 : CondC2 unitBallR2 1 0 := by
  have _ := isFiniteMeasure_vol_unitBallR2
  have _ := isFiniteMeasure_surf_unitBallR2
  rw [condC2_iff]
  refine ⟨memLp_const 1, memLp_const 0, Eventually.of_forall fun _ ↦ zero_le_one,
    Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
  simp only [Pi.one_apply, Pi.zero_apply, integral_const, Measure.real, smul_eq_mul, mul_one,
    mul_zero, add_zero]
  exact vol_unitBallR2_pos

private lemma condC2_steklov_unitBallR2 : CondC2 unitBallR2 0 1 := by
  have _ := isFiniteMeasure_vol_unitBallR2
  have _ := isFiniteMeasure_surf_unitBallR2
  rw [condC2_iff]
  refine ⟨memLp_const 0, memLp_const 1, Eventually.of_forall fun _ ↦ le_rfl,
    Eventually.of_forall fun _ ↦ zero_le_one, ?_⟩
  simp only [Pi.zero_apply, integral_zero, Pi.one_apply, integral_const, Measure.real,
    smul_eq_mul, mul_one, zero_add]
  exact surf_unitBallR2_pos

private lemma gradient_toW1q_constant_eq_zero {p q : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (c : ℝ) :
    let Ω := unitBallR2
    let hΩ := isBoundedLipschitzDomain_unitBallR2
    let hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
    W1p.gradient (toW1q hΩ p q (constantW1p (m := volume) (p := max p q) Ω hΩ_bdd c)) = 0 := by
  intro Ω hΩ hΩ_bdd
  let u₁ := constantW1p (m := volume) (p := max p q) Ω hΩ_bdd c
  have hg0 : W1p.gradient u₁ = 0 := gradient_constantW1p Ω hΩ_bdd c
  apply Lp.ext
  filter_upwards [gradient_toW1q_ae hΩ p q u₁,
    hg0 ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) (max p q)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

/-! ### 1. Neumann Eigenvalue Counterexample (`p = 2, q = 3, c₁ = c₂ = 1, m = 1, ρ = 0`) -/

private lemma neumann_K_q_eq_norm_value_rpow :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∀ w : W1p volume unitBallR2 3,
      K_q isBoundedLipschitzDomain_unitBallR2 1 0 3 ENNReal.ofNat_ne_top w =
        ‖W1p.value w‖ ^ (3 : ℝ) := by
  intro _ w
  let Ω := unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  rw [K_q_def]
  have hbdry : ∫ x, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
      |euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top w x| ^ (3 : ℝ≥0∞).toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by simp)
  rw [hbdry, add_zero]
  have hnorm := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top (W1p.value w)
  rw [ENNReal.toReal_ofNat] at hnorm ⊢
  calc ∫ x in (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))),
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x * |W1p.value w x| ^ (3 : ℝ)
      = ∫ x in (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))), ‖W1p.value w x‖ ^ (3 : ℝ) := by
        refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
        dsimp only; rw [Pi.one_apply, one_mul, Real.norm_eq_abs]
    _ = ‖W1p.value w‖ ^ (3 : ℝ) := hnorm

private lemma neumann_weightedEnergy_eq :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∀ w : W1p volume unitBallR2 3,
      weightedEnergy unitBallR2 1 3 w =
        ‖W1p.gradient w‖ ^ (3 : ℝ) +
          K_q isBoundedLipschitzDomain_unitBallR2 1 0 3 ENNReal.ofNat_ne_top w := by
  intro _ w
  rw [weightedEnergy_def, neumann_K_q_eq_norm_value_rpow w]
  have hnorm := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top (W1p.value w)
  rw [ENNReal.toReal_ofNat] at hnorm ⊢
  congr 1
  calc ∫ x in (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))),
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x * |W1p.value w x| ^ (3 : ℝ)
      = ∫ x in (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))), ‖W1p.value w x‖ ^ (3 : ℝ) := by
        refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
        dsimp only; rw [Pi.one_apply, one_mul, Real.norm_eq_abs]
    _ = ‖W1p.value w‖ ^ (3 : ℝ) := hnorm

private lemma neumann_Lambda_q_le_one :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    Lambda_q_ennreal isBoundedLipschitzDomain_unitBallR2 1 1 0 2 3 ENNReal.ofNat_ne_top ≠ ⊤ ∧
      Lambda_q isBoundedLipschitzDomain_unitBallR2 1 1 0 2 3 ENNReal.ofNat_ne_top ≤ 1 := by
  intro _ _ _
  have _ := isFiniteMeasure_vol_unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hvol_pos := vol_unitBallR2_pos
  let Ω := unitBallR2
  let u₁ : W1p volume Ω (max 2 3) := constantW1p (m := volume) (p := max 2 3) Ω hΩ_bdd 1
  have hu₁_grad_q : W1p.gradient (toW1q hΩ 2 3 u₁) = 0 :=
    gradient_toW1q_constant_eq_zero (p := 2) (q := 3) 1
  have hu₁_K : K_q_W hΩ 1 0 2 3 ENNReal.ofNat_ne_top u₁ =
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
    rw [K_q_W_eq hΩ 1 0 2 3 ENNReal.ofNat_ne_top u₁]
    have hbdry : ∫ x, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
        |traceLq hΩ 2 3 ENNReal.ofNat_ne_top u₁ x| ^ (3 : ℝ≥0∞).toReal
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by simp)
    rw [hbdry, add_zero]
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x * |W1p.value u₁ x| ^ (3 : ℝ≥0∞).toReal
        = ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) := by
          refine integral_congr_ae
            ((value_constantW1p_ae (m := volume) (p := max 2 3) Ω hΩ_bdd 1).mono fun x hx ↦ ?_)
          dsimp only at hx ⊢
          rw [Pi.one_apply, one_mul, hx]; norm_num
      _ = (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
          simp [Measure.real]
  have hu₁_E : weightedEnergy Ω 1 3 (toW1q hΩ 2 3 u₁) =
      K_q_W hΩ 1 0 2 3 ENNReal.ofNat_ne_top u₁ := by
    rw [neumann_weightedEnergy_eq (toW1q hΩ 2 3 u₁), hu₁_grad_q, norm_zero, ← K_q_W_def]
    have h0 : (0 : ℝ) ^ (3 : ℝ) = 0 := by norm_num
    rw [h0, zero_add]
  have hu₁_K_pos : 0 < K_q_W hΩ 1 0 2 3 ENNReal.ofNat_ne_top u₁ := hu₁_K ▸ hvol_pos
  obtain ⟨hLam_ne_top, hLam_le⟩ := Lambda_q_le_div_K_q_W hΩ (c₂ := 1)
    (Eventually.of_forall fun _ ↦ zero_le_one) 2 3 ENNReal.ofNat_ne_top hu₁_K_pos
  refine ⟨hLam_ne_top, hLam_le.trans_eq ?_⟩
  change weightedEnergy Ω 1 3 (toW1q hΩ 2 3 u₁) / K_q_W hΩ 1 0 2 3 ENNReal.ofNat_ne_top u₁ = 1
  rw [hu₁_E, div_self hu₁_K_pos.ne']

private lemma neumann_Lambda_q_eq_one :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    Lambda_q isBoundedLipschitzDomain_unitBallR2 1 1 0 2 3 ENNReal.ofNat_ne_top = 1 := by
  intro _ _ _
  let Ω := unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have _ := isFiniteMeasure_vol_unitBallR2
  obtain ⟨hLam_ne_top, hle1⟩ := neumann_Lambda_q_le_one
  have hge1 : 1 ≤ Lambda_q hΩ 1 1 0 2 3 ENNReal.ofNat_ne_top := by
    rw [Lambda_q_def]
    have h1_le_enn : (1 : ℝ≥0∞) ≤ Lambda_q_ennreal hΩ 1 1 0 2 3 ENNReal.ofNat_ne_top := by
      rw [Lambda_q_ennreal_eq_sInf_diff_zeroWeightSet hΩ isPreconnected_unitBallR2
        ENNReal.ofNat_ne_top (c₂ := 1) (memLp_const 1)
        (Eventually.of_forall fun _ ↦ zero_le_one) integral_one_vol_pos]
      refine le_sInf ?_
      rintro r ⟨w, hw_nZ, rfl⟩
      have hwK_pos : 0 < K_q_W hΩ 1 0 2 3 ENNReal.ofNat_ne_top w :=
        lt_of_le_of_ne (K_q_W_nonneg hΩ condC2_neumann_unitBallR2 2 3 ENNReal.ofNat_ne_top w)
          (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ 1 0 2 3 ENNReal.ofNat_ne_top w).mpr hw_nZ))
      have hK_le_E : K_q_W hΩ 1 0 2 3 ENNReal.ofNat_ne_top w ≤
          weightedEnergy Ω 1 3 (toW1q hΩ 2 3 w) := by
        rw [neumann_weightedEnergy_eq (toW1q hΩ 2 3 w), ← K_q_W_def]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
      rw [← ENNReal.ofReal_div_of_pos hwK_pos, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div hwK_pos).mpr hK_le_E)
    simpa using ENNReal.toReal_mono hLam_ne_top h1_le_enn
  exact le_antisymm hle1 hge1

private lemma tendsto_w1p_of_tendsto_value_and_gradient_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [CompleteSpace (W1p volume Ω q)]
    {v : ℕ → W1p volume Ω q}
    {z : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hval : Tendsto (fun j ↦ W1p.value (v j)) atTop (𝓝 z))
    (hgrad : Tendsto (fun j ↦ ‖W1p.gradient (v j)‖) atTop (𝓝 0)) :
    ∃ v_star : W1p volume Ω q, Tendsto v atTop (𝓝 v_star) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hval_c : CauchySeq (fun j ↦ W1p.value (v j)) := hval.cauchySeq
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hval_c (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hgrad) (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun j hj k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hj1 : N₁ ≤ j := (le_max_left _ _).trans hj
  have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
  have hj2 : N₂ ≤ j := (le_max_right _ _).trans hj
  have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
  have hv_lt : ‖W1p.value (v j - v k)‖ < ε / 2 := by
    have h := hN₁ j hj1 k hk1
    rwa [dist_eq_norm, ← W1p.valueL_apply, ← W1p.valueL_apply, ← map_sub, W1p.valueL_apply] at h
  have hgj : ‖W1p.gradient (v j)‖ < ε / 4 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₂ j hj2
  have hgk : ‖W1p.gradient (v k)‖ < ε / 4 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₂ k hk2
  have hg_le : ‖W1p.gradient (v j - v k)‖ ≤ ‖W1p.gradient (v j)‖ + ‖W1p.gradient (v k)‖ := by
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    exact norm_sub_le _ _
  have hnorm_le := W1p.norm_le_norm_value_add_norm_gradient (v j - v k)
  linarith

private lemma neumann_lambda_q_constr_ge_one_and_ne_top :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    lambda_q_constr_ennreal isBoundedLipschitzDomain_unitBallR2 1 1 0 3 ENNReal.ofNat_ne_top ≠ ⊤ ∧
      1 ≤ lambda_q_constr isBoundedLipschitzDomain_unitBallR2 1 1 0 3 ENNReal.ofNat_ne_top := by
  intro _
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have _ := isFiniteMeasure_vol_unitBallR2
  obtain ⟨u₀, hu₀_C, hu₀_nZ⟩ := exists_mem_coneCTheta_diff_zeroWeightSet (by norm_num : 2 ≤ 2)
    hΩ condC2_neumann_unitBallR2 3 (by norm_num) ENNReal.ofNat_ne_top
  have hu₀_K : 0 < K_q hΩ 1 0 3 ENNReal.ofNat_ne_top u₀ :=
    lt_of_le_of_ne (K_q_nonneg hΩ condC2_neumann_unitBallR2 3 ENNReal.ofNat_ne_top u₀)
      (Ne.symm (mt (mem_zeroWeightSet_iff hΩ 1 0 3 ENNReal.ofNat_ne_top u₀).mpr hu₀_nZ))
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀_K.ne' (h0 ▸ K_q_zero hΩ 1 0 3 ENNReal.ofNat_ne_top)
  have hlam_top : lambda_q_constr_ennreal hΩ 1 1 0 3 ENNReal.ofNat_ne_top ≠ ⊤ := by
    rw [lambda_q_constr_ennreal_def]
    exact ne_top_of_le_ne_top
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hu₀_K))
      (sInf_le ⟨u₀, ⟨hu₀_C, hu₀_ne⟩, rfl⟩)
  refine ⟨hlam_top, ?_⟩
  rw [lambda_q_constr_def]
  have h1_enn : (1 : ℝ≥0∞) ≤ lambda_q_constr_ennreal hΩ 1 1 0 3 ENNReal.ofNat_ne_top := by
    rw [lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet hΩ isPreconnected_unitBallR2
      ENNReal.ofNat_ne_top (c₂ := 1) (memLp_const 1)
      (Eventually.of_forall fun _ ↦ zero_le_one) integral_one_vol_pos]
    refine le_sInf ?_
    rintro r ⟨w, ⟨_, hw_nZ⟩, rfl⟩
    have hwK_pos : 0 < K_q hΩ 1 0 3 ENNReal.ofNat_ne_top w :=
      lt_of_le_of_ne (K_q_nonneg hΩ condC2_neumann_unitBallR2 3 ENNReal.ofNat_ne_top w)
        (Ne.symm (mt (mem_zeroWeightSet_iff hΩ 1 0 3 ENNReal.ofNat_ne_top w).mpr hw_nZ))
    have hK_le_E : K_q hΩ 1 0 3 ENNReal.ofNat_ne_top w ≤ weightedEnergy unitBallR2 1 3 w := by
      rw [neumann_weightedEnergy_eq w]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    rw [← ENNReal.ofReal_div_of_pos hwK_pos, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hwK_pos).mpr hK_le_E)
  simpa using ENNReal.toReal_mono hlam_top h1_enn

private lemma neumann_minimizing_seq_of_eq_one :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    lambda_q_constr_ennreal isBoundedLipschitzDomain_unitBallR2 1 1 0 3
        ENNReal.ofNat_ne_top = 1 →
      ∀ n : ℕ, ∃ v : W1p volume unitBallR2 3,
        v ∈ coneCTheta isBoundedLipschitzDomain_unitBallR2 1 0 3 ENNReal.ofNat_ne_top ∧
        K_q isBoundedLipschitzDomain_unitBallR2 1 0 3 ENNReal.ofNat_ne_top v = 1 ∧
        weightedEnergy unitBallR2 1 3 v < 1 + 1 / ((n : ℝ) + 1) := by
  intro _ heq1_enn n
  let Ω := unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have _ := isFiniteMeasure_vol_unitBallR2
  have h1_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one (by positivity)
  have hlt_enn : lambda_q_constr_ennreal hΩ 1 1 0 3 ENNReal.ofNat_ne_top <
      ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) := by
    rw [heq1_enn, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  rw [lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet hΩ isPreconnected_unitBallR2
    ENNReal.ofNat_ne_top (c₂ := 1) (memLp_const 1)
    (Eventually.of_forall fun _ ↦ zero_le_one) integral_one_vol_pos] at hlt_enn
  have hex : ∃ r ∈ {r : ℝ≥0∞ | ∃ w ∈ coneCTheta hΩ 1 0 3 ENNReal.ofNat_ne_top \
      zeroWeightSet hΩ 1 0 3 ENNReal.ofNat_ne_top,
      r = ENNReal.ofReal (weightedEnergy Ω 1 3 w) /
        ENNReal.ofReal (K_q hΩ 1 0 3 ENNReal.ofNat_ne_top w)},
      r < ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) := by
    by_contra hall; push Not at hall; exact (le_sInf hall).not_gt hlt_enn
  obtain ⟨_, ⟨w, ⟨hwC, hw_nZ⟩, rfl⟩, hr_lt⟩ := hex
  have hwK : 0 < K_q hΩ 1 0 3 ENNReal.ofNat_ne_top w :=
    lt_of_le_of_ne (K_q_nonneg hΩ condC2_neumann_unitBallR2 3 ENNReal.ofNat_ne_top w)
      (Ne.symm (mt (mem_zeroWeightSet_iff hΩ 1 0 3 ENNReal.ofNat_ne_top w).mpr hw_nZ))
  rw [← ENNReal.ofReal_div_of_pos hwK] at hr_lt
  have hquot : weightedEnergy Ω 1 3 w / K_q hΩ 1 0 3 ENNReal.ofNat_ne_top w <
      1 + 1 / ((n : ℝ) + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hr_lt
  let t : ℝ := (K_q hΩ 1 0 3 ENNReal.ofNat_ne_top w) ^ (-1 / 3 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hwK _
  have ht_pow3 : |t| ^ (3 : ℝ≥0∞).toReal = (K_q hΩ 1 0 3 ENNReal.ofNat_ne_top w)⁻¹ := by
    rw [abs_of_pos ht_pos, ENNReal.toReal_ofNat, ← Real.rpow_mul hwK.le]
    norm_num
    exact Real.rpow_neg_one _
  refine ⟨t • w, ?_, ?_, ?_⟩
  · rw [mem_coneCTheta_iff] at hwC ⊢
    have hbdry : ∀ z : W1p volume Ω 3,
        ∫ x, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          (|euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top z x| ^
            ((3 : ℝ≥0∞).toReal - 2) *
            euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top z x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 0 := fun z ↦
      integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by simp)
    rw [hbdry, add_zero] at hwC ⊢
    have heq_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          (|W1p.value (t • w) x| ^ ((3 : ℝ≥0∞).toReal - 2) * W1p.value (t • w) x) =
        (t * |t|) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
            (|W1p.value w x| ^ ((3 : ℝ≥0∞).toReal - 2) * W1p.value w x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((W1p.value_smul_ae t w).mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      have h32 : (3 : ℝ≥0∞).toReal - 2 = 1 := by norm_num
      rw [h32, Real.rpow_one, Real.rpow_one, hx, Pi.smul_apply, smul_eq_mul, abs_mul, Pi.one_apply]
      ring
    rw [heq_int, hwC, mul_zero]
  · rw [K_q_smul, ht_pow3, inv_mul_cancel₀ hwK.ne']
  · rw [weightedEnergy_smul, ht_pow3, inv_mul_eq_div]
    exact hquot

private lemma compact_value_lim_of_weak {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : ℕ → W1p volume Ω q} {u_w : W1p volume Ω q}
    {R : ℝ} (hbdd : ∀ j, ‖w j‖ ≤ R)
    (hw_weak : Tendsto (fun j ↦ toWeakSpace ℝ (W1p volume Ω q) (w j)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω q) u_w))) :
    Tendsto (fun j ↦ W1p.value (w j)) atTop (𝓝 (W1p.value u_w)) := by
  have hbnd_w : IsBounded (range w) :=
    isBounded_iff_forall_norm_le.mpr ⟨R, forall_mem_range.mpr hbdd⟩
  have hK : IsCompact (closure (W1p.valueL '' range w)) :=
    (isCompactOperator_valueL (p := q) hΩ).isCompact_closure_image_of_bounded hbnd_w
  have hweak_T : Tendsto
      (fun j ↦ toWeakSpace ℝ (Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (W1p.valueL (w j)))
      atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (W1p.valueL u_w))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro L
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak)
      (L.comp (W1p.valueL : W1p volume Ω q →L[ℝ] _))
  have hT_lim : Tendsto (fun j ↦ W1p.valueL (w j)) atTop (𝓝 (W1p.valueL u_w)) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK
      (Eventually.of_forall fun j ↦
        subset_closure (mem_image_of_mem W1p.valueL (mem_range_self j)))
      hweak_T
  change Tendsto (fun j ↦ W1p.valueL (w j)) atTop (𝓝 (W1p.valueL u_w)) at hT_lim
  simpa only [W1p.valueL_apply] using hT_lim

private lemma exists_strong_subseq_limit_neumann :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∀ v : ℕ → W1p volume unitBallR2 3,
      (∀ n, K_q isBoundedLipschitzDomain_unitBallR2 1 0 3 ENNReal.ofNat_ne_top (v n) = 1) →
      (∀ n, weightedEnergy unitBallR2 1 3 (v n) < 1 + 1 / ((n : ℝ) + 1)) →
      ∃ (v_star : W1p volume unitBallR2 3) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (fun j ↦ v (φ j)) atTop (𝓝 v_star) ∧
        W1p.gradient v_star = 0 := by
  intro _ v hv_K hv_E
  let Ω := unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have _ := isFiniteMeasure_vol_unitBallR2
  have hconn := isPreconnected_unitBallR2
  obtain ⟨α, hα_pos, hα_le⟩ := exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn
    ENNReal.ofNat_ne_top (c := 1) (memLp_const 1)
    (Eventually.of_forall fun _ ↦ zero_le_one) integral_one_vol_pos (θ := 3)
  have hv_bdd : ∀ n, ‖v n‖ ≤ (2 / α) ^ (1 / 3 : ℝ) := fun n ↦ by
    have hE_le2 : weightedEnergy Ω 1 3 (v n) ≤ 2 := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn_ge1 (by positivity)
      linarith [hv_E n]
    have hpow3 : ‖v n‖ ^ (3 : ℝ) ≤ 2 / α := by
      have h1 : α * ‖v n‖ ^ (3 : ℝ) ≤ 2 := by
        have h2 := hα_le (v n)
        rw [ENNReal.toReal_ofNat] at h2
        exact h2.trans hE_le2
      exact (le_div_iff₀' hα_pos).mpr h1
    calc ‖v n‖ = (‖v n‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
      _ ≤ (2 / α) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow3 (by positivity)
  have hgrad_pow3_lt : ∀ n, ‖W1p.gradient (v n)‖ ^ (3 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hE_eq : weightedEnergy Ω 1 3 (v n) = ‖W1p.gradient (v n)‖ ^ (3 : ℝ) + 1 := by
      rw [neumann_weightedEnergy_eq (v n), hv_K n]
    linarith [hv_E n]
  have hgrad_tendsto : Tendsto (fun n ↦ ‖W1p.gradient (v n)‖) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 3)).tendsto 0).comp h1
      have h0 : (0 : ℝ) ^ (1 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      rw [h0] at h2
      exact h2.congr fun _ ↦ rfl
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow_lim
    calc ‖W1p.gradient (v n)‖ = (‖W1p.gradient (v n)‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
      _ ≤ (1 / ((n : ℝ) + 1)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hgrad_pow3_lt n).le
            (by positivity)
  obtain ⟨u_w, φ, hφ_mono, hw_weak⟩ :
      ∃ x : W1p volume Ω 3, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ toWeakSpace ℝ (W1p volume Ω 3) (v (φ j))) atTop
          (𝓝 (toWeakSpace ℝ (W1p volume Ω 3) x)) :=
    TauCeti.Wkp.exists_subseq_tendsto_toWeakSpace (by norm_num) ENNReal.ofNat_ne_top 1
      (isBounded_iff_forall_norm_le.mpr ⟨_, forall_mem_range.mpr hv_bdd⟩)
  have hval_lim : Tendsto (fun j ↦ W1p.value (v (φ j))) atTop (𝓝 (W1p.value u_w)) :=
    compact_value_lim_of_weak hΩ (fun j ↦ hv_bdd (φ j)) hw_weak
  obtain ⟨v_star, hv_lim⟩ := tendsto_w1p_of_tendsto_value_and_gradient_zero hval_lim
    (hgrad_tendsto.comp hφ_mono.tendsto_atTop)
  have hv_grad0 : W1p.gradient v_star = 0 := by
    have hg1 : Tendsto (fun j ↦ ‖W1p.gradient (v (φ j))‖) atTop (𝓝 ‖W1p.gradient v_star‖) := by
      have h0 := (W1p.gradientL.continuous.tendsto v_star |>.comp hv_lim).norm
      change Tendsto (fun j ↦ ‖W1p.gradientL (v (φ j))‖) atTop (𝓝 ‖W1p.gradientL v_star‖) at h0
      simpa only [W1p.gradientL_apply] using h0
    exact norm_eq_zero.mp (tendsto_nhds_unique hg1 (hgrad_tendsto.comp hφ_mono.tendsto_atTop))
  exact ⟨v_star, φ, hφ_mono, hv_lim, hv_grad0⟩

private lemma contradiction_of_strong_limit_neumann :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∀ (w : ℕ → W1p volume unitBallR2 3) (v_star : W1p volume unitBallR2 3),
      (∀ j, w j ∈ coneCTheta isBoundedLipschitzDomain_unitBallR2 1 0 3 ENNReal.ofNat_ne_top) →
      (∀ j, K_q isBoundedLipschitzDomain_unitBallR2 1 0 3 ENNReal.ofNat_ne_top (w j) = 1) →
      Tendsto w atTop (𝓝 v_star) →
      W1p.gradient v_star = 0 →
      False := by
  intro _ w v_star hw_cone hw_K hw_lim hv_grad0
  let Ω := unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ := isFiniteMeasure_vol_unitBallR2
  have hvol_pos := vol_unitBallR2_pos
  obtain ⟨a, ha_ae⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    isPreconnected_unitBallR2 hv_grad0
  have hv_val_lim : Tendsto (fun j ↦ W1p.value (w j)) atTop (𝓝 (W1p.value v_star)) := by
    have h0 := (W1p.valueL.continuous.tendsto v_star).comp hw_lim
    change Tendsto (fun j ↦ W1p.valueL (w j)) atTop (𝓝 (W1p.valueL v_star)) at h0
    simpa only [W1p.valueL_apply] using h0
  have hv_norm3 : ‖W1p.value v_star‖ ^ (3 : ℝ) = 1 := by
    have h1 : Tendsto (fun j ↦ ‖W1p.value (w j)‖ ^ (3 : ℝ)) atTop
        (𝓝 (‖W1p.value v_star‖ ^ (3 : ℝ))) :=
      (Real.continuous_rpow_const (by positivity)).tendsto _ |>.comp hv_val_lim.norm
    have h2 : ∀ j, ‖W1p.value (w j)‖ ^ (3 : ℝ) = 1 := fun j ↦
      (neumann_K_q_eq_norm_value_rpow (w j)).symm.trans (hw_K j)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun j ↦ (h2 j).symm)
  have ha_ne0 : a ≠ 0 := by
    intro ha0
    have hv0 : W1p.value v_star = 0 := by
      apply Lp.ext
      filter_upwards [ha_ae, Lp.coeFn_zero ℝ 3 _] with x hx1 hx2
      rw [hx1, ha0, hx2, Pi.zero_apply]
    rw [hv0, norm_zero] at hv_norm3
    norm_num at hv_norm3
  have hc1_mem : MemLp (1 : EuclideanSpace ℝ (Fin 2) → ℝ) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := memLp_const 1
  let one_lp : Lp ℝ 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    W1p.value (constantW1p (m := volume) (p := 3) Ω hΩ_bdd 1)
  have hone_ae : (one_lp : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) :=
    value_constantW1p_ae (m := volume) (p := 3) Ω hΩ_bdd 1
  let L_sign : Lp ℝ 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) → ℝ :=
    fun u ↦ weightedLpPowerFDeriv (q := 3) (by norm_num) ENNReal.ofNat_ne_top
      hc1_mem.aestronglyMeasurable (memLp_top_ae_abs_le hc1_mem) u one_lp
  have hL_cont : Continuous L_sign :=
    (ContinuousLinearMap.apply ℝ ℝ one_lp).continuous.comp
      (continuous_weightedLpPowerFDeriv (q := 3) (by norm_num) ENNReal.ofNat_ne_top
        hc1_mem.aestronglyMeasurable (memLp_top_ae_abs_le hc1_mem))
  have hL_seq0 : ∀ j, L_sign (W1p.value (w j)) = 0 := fun j ↦ by
    dsimp only [L_sign]
    rw [weightedLpPowerFDeriv_apply]
    have hcone := (mem_coneCTheta_iff hΩ 1 0 3 ENNReal.ofNat_ne_top (w j)).mp (hw_cone j)
    have hbdry : ∫ x, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
        (|euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top (w j) x| ^
          ((3 : ℝ≥0∞).toReal - 2) *
          euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top (w j) x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by simp)
    rw [hbdry, add_zero] at hcone
    refine (integral_congr_ae (hone_ae.mono fun x hx ↦ ?_)).trans hcone
    dsimp only at hx ⊢
    rw [hx, mul_one]
  have hL_star0 : L_sign (W1p.value v_star) = 0 :=
    tendsto_nhds_unique (hL_cont.tendsto _ |>.comp hv_val_lim)
      (tendsto_const_nhds.congr fun j ↦ (hL_seq0 j).symm)
  dsimp only [L_sign] at hL_star0
  rw [weightedLpPowerFDeriv_apply] at hL_star0
  have ha_sign_int : (|a| * a) *
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal = 0 := by
    have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          (|W1p.value v_star x| ^ ((3 : ℝ≥0∞).toReal - 2) * W1p.value v_star x) * one_lp x =
        ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (|a| * a) := by
      refine integral_congr_ae ?_
      filter_upwards [ha_ae, hone_ae] with x hx1 hx2
      have h32 : (3 : ℝ≥0∞).toReal - 2 = 1 := by norm_num
      rw [Pi.one_apply, one_mul, hx1, hx2, mul_one, h32, Real.rpow_one]
    rw [heq, integral_const, Measure.real, smul_eq_mul, mul_comm] at hL_star0
    exact hL_star0
  rcases mul_eq_zero.mp ha_sign_int with habs_a | hvol0
  · rcases mul_eq_zero.mp habs_a with habs0 | ha0
    · exact ha_ne0 (abs_eq_zero.mp habs0)
    · exact ha_ne0 ha0
  · exact hvol_pos.ne' hvol0

private lemma one_lt_lambda_q_constr_neumann_unitBallR2 :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    1 < lambda_q_constr isBoundedLipschitzDomain_unitBallR2 1 1 0 3 ENNReal.ofNat_ne_top := by
  intro _
  have _ := isFiniteMeasure_vol_unitBallR2
  obtain ⟨hlam_top, hge1⟩ := neumann_lambda_q_constr_ge_one_and_ne_top
  by_contra hnot_gt
  push Not at hnot_gt
  have heq1 :
      lambda_q_constr isBoundedLipschitzDomain_unitBallR2 1 1 0 3 ENNReal.ofNat_ne_top = 1 :=
    le_antisymm hnot_gt hge1
  have heq1_enn : lambda_q_constr_ennreal isBoundedLipschitzDomain_unitBallR2 1 1 0 3
      ENNReal.ofNat_ne_top = 1 := by
    rw [← ENNReal.ofReal_toReal hlam_top, ← lambda_q_constr_def, heq1, ENNReal.ofReal_one]
  choose v hv_cone hv_K hv_E using neumann_minimizing_seq_of_eq_one heq1_enn
  obtain ⟨v_star, φ, _, hv_lim, hv_grad0⟩ := exists_strong_subseq_limit_neumann v hv_K hv_E
  exact contradiction_of_strong_limit_neumann (fun j ↦ v (φ j)) v_star
    (fun j ↦ hv_cone (φ j)) (fun j ↦ hv_K (φ j)) hv_lim hv_grad0

/-- Strict gap `1 = Λ_3(1,0) < Λ_3^{constr}(1,0)` for the Neumann `(2,3)`-Laplacian problem on
`unitBallR2` (`c_1 = c_2 = 1`, `m = 1`, `ρ = 0`). -/
theorem neumann_Lambda_q_lt_Lambda_q_constr_unitBallR2 :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    let hΩ := isBoundedLipschitzDomain_unitBallR2
    Lambda_q hΩ 1 1 0 2 3 ENNReal.ofNat_ne_top = 1 ∧
      1 < Lambda_q_constr hΩ 1 1 0 2 3 ENNReal.ofNat_ne_top := by
  intro _ _ _ hΩ
  have _ := isFiniteMeasure_vol_unitBallR2
  have h1 := neumann_Lambda_q_eq_one
  have h2 := one_lt_lambda_q_constr_neumann_unitBallR2
  obtain ⟨_, hle⟩ := lambda_q_constr_le_Lambda_q_constr (by norm_num : 2 ≤ 2) hΩ
    isPreconnected_unitBallR2 condC2_neumann_unitBallR2 2 3 ENNReal.ofNat_ne_top
    (by norm_num) ENNReal.ofNat_ne_top (c₂ := 1) (memLp_const 1)
    (Eventually.of_forall fun _ ↦ zero_le_one) integral_one_vol_pos
  exact ⟨h1, lt_of_lt_of_le h2 hle⟩

/-- Counterexample refuting the constrained-`\mathcal{C}` versions of Lemma 9 (iii)
(`Manuscript.tex:449`), Theorem 1 (`Manuscript.tex:183`), and Corollary 1 (ii)
(`Manuscript.tex:191`): on `unitBallR2` with `N = 2`, `p = 2`, `q = 3`, `c_1 = c_2 = 1`, `m = 1`,
`ρ = 0`, all standing hypotheses `(C1)` and `(C2)` hold, yet `λ = Λ_3^{constr}(1,0)` **is** an
eigenvalue of problem `(2)` (with `λ ≤ Λ_3^{constr}(1,0)`). -/
theorem neumann_isEigenvalue_at_Lambda_q_constr_unitBallR2 :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    let hΩ := isBoundedLipschitzDomain_unitBallR2
    CondC1 unitBallR2 1 1 ∧ CondC2 unitBallR2 1 0 ∧
      IsEigenvalue hΩ 1 1 1 0 2 3 ENNReal.ofNat_ne_top
        (Lambda_q_constr hΩ 1 1 0 2 3 ENNReal.ofNat_ne_top) := by
  intro _ _ _ hΩ
  obtain ⟨_, hLam_constr_gt⟩ := neumann_Lambda_q_lt_Lambda_q_constr_unitBallR2
  refine ⟨condC1_one_one_unitBallR2, condC2_neumann_unitBallR2, ?_⟩
  rw [isEigenvalue_neumann_iff_gt_Pi_q (by norm_num : 2 ≤ 2) hΩ isPreconnected_unitBallR2
    condC1_one_one_unitBallR2 (by norm_num) ENNReal.ofNat_ne_top (by norm_num)
    ENNReal.ofNat_ne_top (by norm_num)]
  linarith

/-! ### 2. Steklov Eigenvalue Counterexample (`p = 3, q = 2, c₁ = 1, c₂ = ε, m = 0, ρ = 1`) -/

private def surfaceMeanCLM :
    W1p volume unitBallR2 2 →L[ℝ] ℝ :=
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ := isFiniteMeasure_surf_unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  let hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  let σ := euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))
  let c1_mem : MemLp (1 : EuclideanSpace ℝ (Fin 2) → ℝ) ⊤ σ := memLp_const 1
  let one_surf : Lp ℝ 2 σ :=
    euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top
      (constantW1p (m := volume) (p := 2) unitBallR2 hΩ_bdd 1)
  ((weightedLpPowerFDeriv (q := 2) (by norm_num) ENNReal.ofNat_ne_top
      c1_mem.aestronglyMeasurable (memLp_top_ae_abs_le c1_mem) one_surf).comp
    (euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top))

private lemma surfaceMeanCLM_apply :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∀ w : W1p volume unitBallR2 2,
      surfaceMeanCLM w =
        ∫ x, euclideanFrontierTraceLp isBoundedLipschitzDomain_unitBallR2 ENNReal.ofNat_ne_top w x
          ∂euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro _ w
  let _ := isFiniteMeasure_surf_unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  let hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hone_tr : (euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top
      (constantW1p (m := volume) (p := 2) unitBallR2 hΩ_bdd 1) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) :=
    euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ ENNReal.ofNat_ne_top continuousOn_const
      (value_constantW1p_ae (m := volume) (p := 2) unitBallR2 hΩ_bdd 1)
  dsimp only [surfaceMeanCLM, ContinuousLinearMap.comp_apply]
  rw [weightedLpPowerFDeriv_apply]
  refine integral_congr_ae (hone_tr.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  have h22 : (2 : ℝ≥0∞).toReal - 2 = 0 := by norm_num
  rw [Pi.one_apply, h22, Real.rpow_zero, hx, one_mul, one_mul, one_mul]

private lemma exists_steklov_uniform_lower_bound :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (3 : ℝ≥0∞) 2) := ⟨by norm_num⟩
    ∃ γ_low : ℝ, 0 < γ_low ∧ ∀ ε : ℝ, 0 < ε →
      γ_low ≤ Lambda_q_constr isBoundedLipschitzDomain_unitBallR2 (fun _ ↦ ε) 0 1 3 2
        ENNReal.ofNat_ne_top := by
  intro _ _ _
  let Ω := unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have hconn := isPreconnected_unitBallR2
  have _ := isFiniteMeasure_vol_unitBallR2
  have _ := isFiniteMeasure_surf_unitBallR2
  have hvol_pos := vol_unitBallR2_pos
  have hsurf_pos := surf_unitBallR2_pos
  obtain ⟨c_ker, hc_ker_pos, hpeetre⟩ :=
    exists_pos_mul_norm_w1p_le_of_ker hΩ surfaceMeanCLM fun w hgrad hLw ↦ by
      obtain ⟨a, ha_ae⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
      have htr_a : (euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top w :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ a :=
        euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ ENNReal.ofNat_ne_top
          continuousOn_const ha_ae
      have ha_surf : a * (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
          Set.univ).toReal = 0 := by
        rw [surfaceMeanCLM_apply] at hLw
        have heq : ∫ x, euclideanFrontierTraceLp hΩ ENNReal.ofNat_ne_top w x
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
            ∫ _, a ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
          integral_congr_ae htr_a
        rw [heq, integral_const, Measure.real, smul_eq_mul, mul_comm] at hLw
        exact hLw
      have ha0 : a = 0 := (mul_eq_zero.mp ha_surf).resolve_right hsurf_pos.ne'
      apply Lp.ext
      filter_upwards [ha_ae, Lp.coeFn_zero ℝ 2 _] with x hx1 hx2
      rw [hx1, ha0, hx2, Pi.zero_apply]
  obtain ⟨C₁, hC₁_pos, hK_le⟩ :=
    exists_K_q_le_mul_norm_rpow hΩ condC2_steklov_unitBallR2 2 ENNReal.ofNat_ne_top
  let γ_low : ℝ := c_ker ^ (2 : ℝ) / C₁
  have hγ_low_pos : 0 < γ_low := by positivity
  refine ⟨γ_low, hγ_low_pos, fun ε hε ↦ ?_⟩
  obtain ⟨u₀, hu₀_C, hu₀_nZ⟩ := exists_mem_coneC_diff_zeroWeightSet (by norm_num : 2 ≤ 2) hΩ
    condC2_steklov_unitBallR2 3 2 ENNReal.ofNat_ne_top (by norm_num) ENNReal.ofNat_ne_top
  have hu₀_K : 0 < K_q_W hΩ 0 1 3 2 ENNReal.ofNat_ne_top u₀ :=
    lt_of_le_of_ne (K_q_W_nonneg hΩ condC2_steklov_unitBallR2 3 2 ENNReal.ofNat_ne_top u₀)
      (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ 0 1 3 2 ENNReal.ofNat_ne_top u₀).mpr hu₀_nZ))
  obtain ⟨hLam_top, _⟩ := Lambda_q_constr_le_div_K_q_W hΩ
    (Eventually.of_forall fun _ ↦ hε.le) 3 2 ENNReal.ofNat_ne_top hu₀_C hu₀_K
  rw [Lambda_q_constr_def]
  have henn : ENNReal.ofReal γ_low ≤
      Lambda_q_constr_ennreal hΩ (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top := by
    rw [Lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet hΩ hconn ENNReal.ofNat_ne_top
      (memLp_const ε) (Eventually.of_forall fun _ ↦ hε.le)
      (by simp only [integral_const, Measure.real, smul_eq_mul]; exact mul_pos hvol_pos hε)]
    refine le_sInf ?_
    rintro r ⟨w, ⟨hwC, hw_nZ⟩, rfl⟩
    have hwK : 0 < K_q_W hΩ 0 1 3 2 ENNReal.ofNat_ne_top w :=
      lt_of_le_of_ne (K_q_W_nonneg hΩ condC2_steklov_unitBallR2 3 2 ENNReal.ofNat_ne_top w)
        (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ 0 1 3 2 ENNReal.ofNat_ne_top w).mpr hw_nZ))
    let w₂ : W1p volume Ω 2 := toW1q hΩ 3 2 w
    have hw₂_mean0 : surfaceMeanCLM w₂ = 0 := by
      rw [surfaceMeanCLM_apply]
      have hcone := (mem_coneC_iff hΩ 0 1 3 2 ENNReal.ofNat_ne_top w).mp hwC
      have hint0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
            (|W1p.value w x| ^ ((2 : ℝ≥0∞).toReal - 2) * W1p.value w x) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by simp)
      rw [hint0, zero_add] at hcone
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hcone
      dsimp only [w₂, Pi.one_apply]
      rw [← traceLq_def hΩ 3 2 ENNReal.ofNat_ne_top w]
      have h22 : (2 : ℝ≥0∞).toReal - 2 = 0 := by norm_num
      rw [h22, Real.rpow_zero, one_mul, one_mul]
    have hgrad_ge : c_ker * ‖w₂‖ ≤ ‖W1p.gradient w₂‖ := by
      have hp := hpeetre w₂
      rw [hw₂_mean0, norm_zero, add_zero] at hp
      exact hp
    have hgrad_sq : c_ker ^ (2 : ℝ) * ‖w₂‖ ^ (2 : ℝ) ≤ weightedEnergy Ω (fun _ ↦ ε) 2 w₂ := by
      rw [weightedEnergy_def, ENNReal.toReal_ofNat]
      have h1 : (c_ker * ‖w₂‖) ^ (2 : ℝ) ≤ ‖W1p.gradient w₂‖ ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hgrad_ge (by positivity)
      rw [Real.mul_rpow hc_ker_pos.le (norm_nonneg _)] at h1
      have h2 : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ε * |W1p.value w₂ x| ^ (2 : ℝ) :=
        integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ by positivity)
      exact h1.trans (le_add_of_nonneg_right h2)
    have hK_le' : K_q_W hΩ 0 1 3 2 ENNReal.ofNat_ne_top w ≤ C₁ * ‖w₂‖ ^ (2 : ℝ) := by
      have h := hK_le w₂
      rwa [ENNReal.toReal_ofNat, ← K_q_W_def hΩ 0 1 3 2 ENNReal.ofNat_ne_top w] at h
    have hdiv_ge : γ_low ≤ weightedEnergy Ω (fun _ ↦ ε) 2 w₂ /
        K_q_W hΩ 0 1 3 2 ENNReal.ofNat_ne_top w := by
      rw [le_div_iff₀ hwK]
      calc γ_low * K_q_W hΩ 0 1 3 2 ENNReal.ofNat_ne_top w
          ≤ γ_low * (C₁ * ‖w₂‖ ^ (2 : ℝ)) := mul_le_mul_of_nonneg_left hK_le' hγ_low_pos.le
        _ = c_ker ^ (2 : ℝ) * ‖w₂‖ ^ (2 : ℝ) := by
            dsimp only [γ_low]; field_simp [hC₁_pos.ne']
        _ ≤ weightedEnergy Ω (fun _ ↦ ε) 2 w₂ := hgrad_sq
    rw [← ENNReal.ofReal_div_of_pos hwK]
    exact ENNReal.ofReal_le_ofReal hdiv_ge
  have hmono := ENNReal.toReal_mono hLam_top henn
  rwa [ENNReal.toReal_ofReal hγ_low_pos.le] at hmono

private lemma steklov_Lambda_q_le_const_ratio :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (3 : ℝ≥0∞) 2) := ⟨by norm_num⟩
    ∀ ε : ℝ, 0 < ε →
      Lambda_q isBoundedLipschitzDomain_unitBallR2 (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top ≤
        ε * (volume.restrict (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal /
          (euclideanSurfaceMeasure
            (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
  intro _ _ _ ε hε_pos
  let Ω := unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ := isFiniteMeasure_vol_unitBallR2
  have _ := isFiniteMeasure_surf_unitBallR2
  let u₁ : W1p volume Ω (max 3 2) := constantW1p (m := volume) (p := max 3 2) Ω hΩ_bdd 1
  have hu₁_val : W1p.value (toW1q hΩ 3 2 u₁) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) :=
    (value_toW1q_ae hΩ 3 2 u₁).trans (value_constantW1p_ae (m := volume) (p := max 3 2) Ω hΩ_bdd 1)
  have hu₁_grad : W1p.gradient (toW1q hΩ 3 2 u₁) = 0 :=
    gradient_toW1q_constant_eq_zero (p := 3) (q := 2) 1
  have hu₁_E : weightedEnergy Ω (fun _ ↦ ε) 2 (toW1q hΩ 3 2 u₁) =
      ε * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
    rw [weightedEnergy_def, hu₁_grad, norm_zero]
    have h0 : (0 : ℝ) ^ (2 : ℝ≥0∞).toReal = 0 := by norm_num
    rw [h0, zero_add]
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ε * |W1p.value (toW1q hΩ 3 2 u₁) x| ^ (2 : ℝ≥0∞).toReal
        = ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ε := by
          refine integral_congr_ae (hu₁_val.mono fun x hx ↦ ?_)
          dsimp only at hx ⊢
          rw [hx]; norm_num
      _ = ε * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
          simp [Measure.real, mul_comm]
  have hu₁_tr : (traceLq hΩ 3 2 ENNReal.ofNat_ne_top u₁ :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) :=
    traceLq_ae_eq_of_continuousOn hΩ ENNReal.ofNat_ne_top continuousOn_const
      (value_constantW1p_ae (m := volume) (p := max 3 2) Ω hΩ_bdd 1)
  have hu₁_K : K_q_W hΩ 0 1 3 2 ENNReal.ofNat_ne_top u₁ =
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
    rw [K_q_W_eq hΩ 0 1 3 2 ENNReal.ofNat_ne_top u₁]
    have hint0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x * |W1p.value u₁ x| ^ (2 : ℝ≥0∞).toReal = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by simp)
    rw [hint0, zero_add]
    calc ∫ x, (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          |traceLq hΩ 3 2 ENNReal.ofNat_ne_top u₁ x| ^ (2 : ℝ≥0∞).toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        = ∫ _, (1 : ℝ) ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
          refine integral_congr_ae (hu₁_tr.mono fun x hx ↦ ?_)
          dsimp only at hx ⊢
          rw [Pi.one_apply, one_mul, hx]; norm_num
      _ = (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
          simp [Measure.real]
  have hu₁_K_pos : 0 < K_q_W hΩ 0 1 3 2 ENNReal.ofNat_ne_top u₁ := hu₁_K ▸ surf_unitBallR2_pos
  obtain ⟨_, hle⟩ := Lambda_q_le_div_K_q_W hΩ (Eventually.of_forall fun _ ↦ hε_pos.le)
    3 2 ENNReal.ofNat_ne_top hu₁_K_pos
  exact hle.trans_eq (by rw [hu₁_E, hu₁_K])

/-- Counterexample refuting the constrained-`\mathcal{C}` version of Corollary 1 (i)
(`Manuscript.tex:189`): on `unitBallR2` with `N = 2`, `p = 3`, `q = 2`, `c_1 = 1`, `m = 0`,
`ρ = 1`, there exists `ε > 0` such that `c_2 ≡ ε` satisfies `(C1)` and `(C2)` holds, yet
`Γ_2 = Λ_2(0,1) < Λ_2^{constr}(0,1)` and `λ = Λ_2^{constr}(0,1)` **is** an eigenvalue of the
Steklov-like `(p,q)`-Laplacian eigenvalue problem `(2)`. -/
theorem steklov_exists_isEigenvalue_at_Lambda_q_constr_unitBallR2 :
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (3 : ℝ≥0∞) 2) := ⟨by norm_num⟩
    let Ω := unitBallR2
    let hΩ := isBoundedLipschitzDomain_unitBallR2
    ∃ ε : ℝ, 0 < ε ∧
      CondC1 Ω 1 (fun _ ↦ ε) ∧ CondC2 Ω 0 1 ∧
      Lambda_q hΩ (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top <
        Lambda_q_constr hΩ (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top ∧
      IsEigenvalue hΩ 1 (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top
        (Lambda_q_constr hΩ (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top) := by
  intro _ _ _ Ω hΩ
  obtain ⟨γ_low, hγ_pos, hconstr_ge⟩ := exists_steklov_uniform_lower_bound
  have hvol_pos := vol_unitBallR2_pos
  have hsurf_pos := surf_unitBallR2_pos
  let V_vol : ℝ := (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal
  let V_surf : ℝ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal
  let ε : ℝ := (γ_low / 2) * (V_surf / V_vol)
  have hε_pos : 0 < ε := by positivity
  have halg : ∀ g vv vs : ℝ, vv ≠ 0 → vs ≠ 0 → (g / 2 * (vs / vv)) * vv / vs = g / 2 :=
    fun g vv vs hvv hvs ↦ by field_simp [hvv, hvs]
  have hLam_le : Lambda_q hΩ (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top ≤ γ_low / 2 :=
    (steklov_Lambda_q_le_const_ratio ε hε_pos).trans_eq
      (halg γ_low V_vol V_surf hvol_pos.ne' hsurf_pos.ne')
  have hstrict : Lambda_q hΩ (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top <
      Lambda_q_constr hΩ (fun _ ↦ ε) 0 1 3 2 ENNReal.ofNat_ne_top := by
    linarith [hconstr_ge ε hε_pos]
  have hc1_eps : CondC1 Ω 1 (fun _ ↦ ε) := condC1_const_unitBallR2 zero_lt_one hε_pos
  refine ⟨ε, hε_pos, hc1_eps, condC2_steklov_unitBallR2, hstrict, ?_⟩
  rw [isEigenvalue_steklov_iff_gt_Gamma_q (by norm_num : 2 ≤ 2) hΩ isPreconnected_unitBallR2
    hc1_eps (by norm_num) ENNReal.ofNat_ne_top (by norm_num) ENNReal.ofNat_ne_top (by norm_num)]
  exact hstrict

/-! ### 3. Nonresonance Counterexamples (Theorems 2 and 3 over `\mathcal{C}`) -/

/-- The resonant source nonlinearity `f(x, u) = u + |u| * u + 1` on `unitBallR2` (`p = 2, q = 3`).
-/
@[nolint defsWithUnderscore]
def resonantSourceF (_ : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : ℝ :=
  u + |u| * u + 1

/-- Definitional unfolding of `resonantSourceF`. -/
theorem resonantSourceF_def (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    resonantSourceF x u = u + |u| * u + 1 := by rfl

private lemma hasDerivAt_abs_cube_div_three (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ 3 / 3) (|s| * s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hderiv : HasDerivAt (fun t : ℝ ↦ (-t) ^ 3 / 3) (|s| * s) s := by
      have h2 : HasDerivAt (fun t : ℝ ↦ (-t) ^ 3 / 3) (3 * (-s) ^ (3 - 1) * (-1) / 3) s :=
        (((hasDerivAt_id' s).neg).pow 3).div_const 3
      have hd : 3 * (-s) ^ (3 - 1) * (-1) / 3 = |s| * s := by
        rw [abs_of_neg hs]; ring
      rwa [hd] at h2
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs] with t ht
    rw [abs_of_neg ht]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_add, sub_zero, mul_zero]
    have hlim : Tendsto (fun t : ℝ ↦ t * |t| / 3) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t * |t| / 3) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [smul_eq_mul]
    have habs2 : |t| ^ 3 = |t| ^ 2 * |t| := by ring
    rw [habs2, sq_abs]
    field_simp [ht]
  · have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (|s| * s) s := by
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (3 * s ^ (3 - 1) * 1 / 3) s :=
        ((hasDerivAt_id' s).pow 3).div_const 3
      have hd : 3 * s ^ (3 - 1) * 1 / 3 = |s| * s := by
        rw [abs_of_pos hs]; ring
      rwa [hd] at h2
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [abs_of_pos ht]

private lemma primitiveF_resonantSourceF (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    primitiveF resonantSourceF x u = u ^ 2 / 2 + |u| ^ 3 / 3 + u := by
  rw [primitiveF_def]
  let H : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + |t| ^ 3 / 3 + t
  have hderiv : ∀ t ∈ Set.uIcc 0 u, HasDerivAt H (resonantSourceF x t) t := fun t _ ↦ by
    have h1a : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t ^ (2 - 1) * 1 / 2) t :=
      ((hasDerivAt_id' t).pow 2).div_const 2
    have hd1 : 2 * t ^ (2 - 1) * 1 / 2 = t := by ring
    rw [hd1] at h1a
    have h2 := hasDerivAt_abs_cube_div_three t
    have h3 := hasDerivAt_id' t
    exact (h1a.add h2).add h3
  have hint : IntervalIntegrable (resonantSourceF x) volume 0 u := by
    have hc : Continuous (resonantSourceF x) := by
      unfold resonantSourceF; fun_prop
    exact hc.intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [H]
  norm_num

private lemma condC3_resonantSourceF :
    CondC3 unitBallR2 resonantSourceF 0 := by
  rw [condC3_iff]
  refine ⟨?_, continuousOn_const⟩
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2 + |p.2| * p.2 + 1) := by
    fun_prop
  exact hc.continuousOn

private lemma condC4_resonantSourceF :
    CondC4 unitBallR2 (max (2 : ℝ≥0∞) 3) 2 2 2 resonantSourceF := by
  rw [condC4_iff]
  refine ⟨by norm_num, by norm_num, ?_, Eventually.of_forall fun _ u ↦ ?_⟩
  · rw [subcriticalInteriorExponent_iff]
    refine ⟨by norm_num, fun hlt ↦ ?_⟩
    have hmax : (max (2 : ℝ≥0∞) 3).toReal = 3 := by norm_num
    rw [hmax] at hlt
    norm_num at hlt
  · dsimp only [resonantSourceF]
    have ha1 : |u + |u| * u + 1| ≤ |u + |u| * u| + 1 := by
      simpa using abs_add_le (u + |u| * u) 1
    have ha2 : |u + |u| * u| ≤ |u| + |(|u| * u)| := abs_add_le u (|u| * u)
    have ha3 : |(|u| * u)| = |u| ^ 2 := by rw [abs_mul, abs_abs, sq]
    have h2 : |u| ≤ 1 + |u| ^ 2 := by nlinarith [sq_nonneg (|u| - 1)]
    have hpow : |u| ^ (2 : ℝ) = |u| ^ 2 := Real.rpow_two |u|
    rw [hpow]
    linarith

private lemma condC5_zero_23 :
    CondC5 unitBallR2 (max (2 : ℝ≥0∞) 3) 1 1 0 0 := by
  rw [condC5_iff]
  refine ⟨zero_lt_one, zero_lt_one, ?_, Eventually.of_forall fun _ _ ↦ by simp⟩
  rw [subcriticalBoundaryExponent_iff]
  refine ⟨le_rfl, fun hlt ↦ ?_⟩
  have hmax : (max (2 : ℝ≥0∞) 3).toReal = 3 := by norm_num
  rw [hmax] at hlt
  norm_num at hlt

private lemma uniformAsymptotic_resonantSourceF :
    UniformAsymptoticRpowBound unitBallR2 (3 : ℝ≥0∞).toReal
      (primitiveF resonantSourceF) (fun _ ↦ (1 : ℝ)) := by
  rw [uniformAsymptoticRpowBound_iff]
  intro ε hε
  refine ⟨max 1 (6 / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x _ u hu ↦ ?_⟩
  rw [primitiveF_resonantSourceF, ENNReal.toReal_ofNat]
  have hu1 : 1 ≤ |u| := (le_max_left 1 (6 / ε)).trans hu
  have hu_eps : 6 / ε ≤ |u| := (le_max_right 1 (6 / ε)).trans hu
  have hu_pos : 0 < |u| := lt_of_lt_of_le zero_lt_one hu1
  have hpow3 : |u| ^ (3 : ℝ) = |u| ^ 3 := by norm_cast
  rw [hpow3, div_le_iff₀ (pow_pos hu_pos 3)]
  have h6 : 6 ≤ ε * |u| := (div_le_iff₀' hε).mp hu_eps
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have hu_le_abs : u ≤ |u| := le_abs_self u
  have habs_le_sq : |u| ≤ |u| ^ 2 := by nlinarith
  nlinarith [pow_nonneg hu_pos.le 2]

private lemma uniformAsymptotic_zero_3 :
    UniformAsymptoticRpowBound unitBallR2 (3 : ℝ≥0∞).toReal
      (primitiveG (0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)) (fun _ ↦ (0 : ℝ)) := by
  rw [uniformAsymptoticRpowBound_iff]
  intro ε hε
  refine ⟨1, zero_lt_one, fun x _ u _ ↦ ?_⟩
  rw [primitiveG_def]
  simp [hε.le]

private lemma weakFormB_constant_one_23 :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    let Ω := unitBallR2
    let hΩ := isBoundedLipschitzDomain_unitBallR2
    let hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
    ∀ u : W1p volume Ω (max 2 3),
      weakFormB hΩ 1 1 2 3 u (constantW1p (m := volume) (p := max 2 3) Ω hΩ_bdd 1) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value u x) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value u x| * W1p.value u x := by
  intro _ _ _ Ω hΩ hΩ_bdd u
  let φ : W1p volume Ω (max 2 3) := constantW1p (m := volume) (p := max 2 3) Ω hΩ_bdd 1
  have hgrad_p : W1p.gradient (toW1p hΩ 2 3 φ) = 0 := by
    have hg0 : W1p.gradient φ = 0 := gradient_constantW1p Ω hΩ_bdd 1
    apply Lp.ext
    filter_upwards [gradient_toW1p_ae hΩ 2 3 φ,
      hg0 ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) (max 2 3)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2 hx3
    exact hx1.trans (hx2.trans hx3.symm)
  have hgrad_q : W1p.gradient (toW1q hΩ 2 3 φ) = 0 :=
    gradient_toW1q_constant_eq_zero (p := 2) (q := 3) 1
  have hp_pair0 : pLaplacePairing (toW1p hΩ 2 3 u) (toW1p hΩ 2 3 φ) = 0 := by
    rw [pLaplacePairing_def, hgrad_p]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx
    change inner ℝ _ ((0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 _) x) = 0
    rw [hx, Pi.zero_apply, inner_zero_right]
  have hq_pair0 : pLaplacePairing (toW1q hΩ 2 3 u) (toW1q hΩ 2 3 φ) = 0 := by
    rw [pLaplacePairing_def, hgrad_q]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 3
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx
    change inner ℝ _ ((0 : Lp (EuclideanSpace ℝ (Fin 2)) 3 _) x) = 0
    rw [hx, Pi.zero_apply, inner_zero_right]
  have hφ_ae : W1p.value φ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ (1 : ℝ) := value_constantW1p_ae (m := volume) (p := max 2 3) Ω hΩ_bdd 1
  rw [weakFormB_def, hp_pair0, hq_pair0, zero_add, zero_add]
  congr 1
  · refine integral_congr_ae (hφ_ae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    have h22 : (2 : ℝ≥0∞).toReal - 2 = 0 := by norm_num
    rw [Pi.one_apply, one_mul, hx, mul_one, h22, Real.rpow_zero, one_mul]
  · refine integral_congr_ae (hφ_ae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    have h32 : (3 : ℝ≥0∞).toReal - 2 = 1 := by norm_num
    rw [Pi.one_apply, one_mul, hx, mul_one, h32, Real.rpow_one]

private lemma not_isWeakSolution_resonantSourceF :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    ∀ u : W1p volume unitBallR2 (max 2 3),
      ¬ IsWeakSolution isBoundedLipschitzDomain_unitBallR2 1 1
          resonantSourceF 0 2 3 ENNReal.ofNat_ne_top u := by
  intro _ _ _ u hsol
  let Ω := unitBallR2
  let hΩ := isBoundedLipschitzDomain_unitBallR2
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ := isFiniteMeasure_vol_unitBallR2
  have hvol_pos := vol_unitBallR2_pos
  let φ : W1p volume Ω (max 2 3) := constantW1p (m := volume) (p := max 2 3) Ω hΩ_bdd 1
  have htest := (isWeakSolution_iff hΩ 1 1 resonantSourceF 0 2 3 ENNReal.ofNat_ne_top u).mp hsol φ
  have hB_eq := weakFormB_constant_one_23 u
  have hbdry0 : ∫ x, (0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) x
      (traceLq hΩ 2 3 ENNReal.ofNat_ne_top u x) *
      traceLq hΩ 2 3 ENNReal.ofNat_ne_top φ x
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by simp)
  have hu_L1 : Integrable (fun x ↦ W1p.value u x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.memLp (W1p.value u)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ max 2 3)
  have hu_L2 : Integrable (fun x ↦ |W1p.value u x| * W1p.value u x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hmem2 : MemLp (W1p.value u) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (Lp.memLp (W1p.value u)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ max 2 3)
    refine (hmem2.integrable_sq).norm.mono' ?_ ?_
    · exact hmem2.aestronglyMeasurable.norm.mul hmem2.aestronglyMeasurable
    · exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq, Real.norm_eq_abs, sq_abs]
        exact le_abs_self _
  have hφ_ae : W1p.value φ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ (1 : ℝ) := value_constantW1p_ae (m := volume) (p := max 2 3) Ω hΩ_bdd 1
  have hf_int_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      resonantSourceF x (W1p.value u x) * W1p.value φ x =
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value u x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value u x| * W1p.value u x) +
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
    have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        resonantSourceF x (W1p.value u x) * W1p.value φ x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ((W1p.value u x + |W1p.value u x| * W1p.value u x) + 1) := by
      refine integral_congr_ae (hφ_ae.mono fun x hx ↦ ?_)
      dsimp only [resonantSourceF] at hx ⊢
      rw [hx, mul_one]
    have hadd1 := integral_add (f := fun x ↦ W1p.value u x + |W1p.value u x| * W1p.value u x)
      (g := fun _ ↦ (1 : ℝ)) (hu_L1.add hu_L2) (integrable_const 1)
    have hadd2 := integral_add (f := fun x ↦ W1p.value u x)
      (g := fun x ↦ |W1p.value u x| * W1p.value u x) hu_L1 hu_L2
    rw [heq, hadd1, hadd2, integral_const, Measure.real, smul_eq_mul, mul_one]
  change weakFormB hΩ 1 1 2 3 u φ = _ at hB_eq
  rw [hB_eq, hbdry0, add_zero, hf_int_eq] at htest
  linarith

private lemma resonant_hypotheses_unitBallR2 :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    let Ω := unitBallR2
    let hΩ := isBoundedLipschitzDomain_unitBallR2
    CondC1 Ω 1 1 ∧ CondC3 Ω resonantSourceF 0 ∧
      CondC4 Ω (max 2 3) 2 2 2 resonantSourceF ∧ CondC5 Ω (max 2 3) 1 1 0 0 ∧
      UniformAsymptoticRpowBound Ω (3 : ℝ≥0∞).toReal (primitiveF resonantSourceF) (fun _ ↦ 1) ∧
      UniformAsymptoticRpowBound Ω (3 : ℝ≥0∞).toReal
        (primitiveG (0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)) (fun _ ↦ 0) ∧
      ¬ ∃ u : W1p volume Ω (max 2 3),
        IsWeakSolution hΩ 1 1 resonantSourceF 0 2 3 ENNReal.ofNat_ne_top u := by
  intro _ _ _ Ω hΩ
  refine ⟨condC1_one_one_unitBallR2, condC3_resonantSourceF, condC4_resonantSourceF,
    condC5_zero_23, uniformAsymptotic_resonantSourceF, uniformAsymptotic_zero_3, ?_⟩
  rintro ⟨u, hu⟩
  exact not_isWeakSolution_resonantSourceF u hu

/-- Counterexample refuting the constrained-`\mathcal{C}` version of Theorem 2
(`Manuscript.tex:200`): on `unitBallR2` (`N = 2`, `p = 2`, `q = 3`, `c_1 = c_2 = 1`, `m = 1`,
`ρ = 0`, `f(x,u) = u + |u|u + 1`, `g = 0`, `λ = 1`, `μ = 0`), all standing conditions `(C1)`–`(C5)`
and uniform asymptotic bounds Eq. (9) (`Manuscript.tex:203`) hold with
`max{λ, μ} = 1 < Λ_3^{constr}(1,0)`, yet problem `(1)` admits **no** weak solution in
`W^{1,3}(Ω)`. -/
theorem not_exists_weakSolution_below_Lambda_q_constr_unitBallR2 :
    let hΩ := isBoundedLipschitzDomain_unitBallR2
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    CondC1 unitBallR2 1 1 ∧ CondC2 unitBallR2 1 0 ∧ CondC3 unitBallR2 resonantSourceF 0 ∧
      CondC4 unitBallR2 (max 2 3) 2 2 2 resonantSourceF ∧
      CondC5 unitBallR2 (max 2 3) 1 1 0 0 ∧
      UniformAsymptoticRpowBound unitBallR2 (3 : ℝ≥0∞).toReal
        (primitiveF resonantSourceF) (fun x ↦ (1 : ℝ) * (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
      UniformAsymptoticRpowBound unitBallR2 (3 : ℝ≥0∞).toReal
        (primitiveG (0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ))
        (fun x ↦ (0 : ℝ) * (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
      max (1 : ℝ) 0 < Lambda_q_constr hΩ 1 1 0 2 3 ENNReal.ofNat_ne_top ∧
      ¬ ∃ u : W1p volume unitBallR2 (max 2 3),
        IsWeakSolution hΩ 1 1 resonantSourceF 0 2 3 ENNReal.ofNat_ne_top u := by
  intro hΩ _ _ _
  obtain ⟨_, hLam_constr_gt⟩ := neumann_Lambda_q_lt_Lambda_q_constr_unitBallR2
  obtain ⟨hc1, hc3, hc4, hc5, huf, hug, hno⟩ := resonant_hypotheses_unitBallR2
  refine ⟨hc1, condC2_neumann_unitBallR2, hc3, hc4, hc5, ?_, ?_, ?_, hno⟩
  · simpa using huf
  · simpa using hug
  · simpa [max_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] using hLam_constr_gt

/-- Counterexample refuting the constrained-`\mathcal{C}` version of Theorem 3
(`Manuscript.tex:212`): on `unitBallR2` (`N = 2`, `p = 2`, `q = 3`, `c_1 = c_2 = 1`,
`f(x,u) = u + |u|u + 1`, `g = 0`, `λ = 1`, `μ = 0`), all standing conditions `(C1)`–`(C5)` and
uniform asymptotic bounds Eqs. (10)–(11) (`Manuscript.tex:214–219`) hold with
`λ = 1 < Π_3^{constr}`, `μ = 0 < Γ_3^{constr}`, and
`Π_3^{constr} μ + Γ_3^{constr} λ < Π_3^{constr} Γ_3^{constr}`, yet problem `(1)` admits **no**
weak solution in `W^{1,3}(Ω)`. -/
theorem not_exists_weakSolution_below_constr_line_unitBallR2 :
    let hΩ := isBoundedLipschitzDomain_unitBallR2
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (2 : ℝ≥0∞) 3) := ⟨by norm_num⟩
    let pi3_constr := Lambda_q_constr hΩ 1 1 0 2 3 ENNReal.ofNat_ne_top
    let gamma3_constr := Lambda_q_constr hΩ 1 0 1 2 3 ENNReal.ofNat_ne_top
    CondC1 unitBallR2 1 1 ∧ CondC3 unitBallR2 resonantSourceF 0 ∧
      CondC4 unitBallR2 (max 2 3) 2 2 2 resonantSourceF ∧
      CondC5 unitBallR2 (max 2 3) 1 1 0 0 ∧
      UniformAsymptoticRpowBound unitBallR2 (3 : ℝ≥0∞).toReal
        (primitiveF resonantSourceF) (fun _ ↦ 1) ∧
      UniformAsymptoticRpowBound unitBallR2 (3 : ℝ≥0∞).toReal
        (primitiveG (0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)) (fun _ ↦ 0) ∧
      (1 : ℝ) < pi3_constr ∧ (0 : ℝ) < gamma3_constr ∧
      pi3_constr * 0 + gamma3_constr * 1 < pi3_constr * gamma3_constr ∧
      ¬ ∃ u : W1p volume unitBallR2 (max 2 3),
        IsWeakSolution hΩ 1 1 resonantSourceF 0 2 3 ENNReal.ofNat_ne_top u := by
  intro hΩ _ _ _ pi3_constr gamma3_constr
  have _ := isFiniteMeasure_vol_unitBallR2
  obtain ⟨_, hpi3_gt⟩ := neumann_Lambda_q_lt_Lambda_q_constr_unitBallR2
  obtain ⟨hgam_pos, hgam_le⟩ := lambda_q_constr_le_Lambda_q_constr (by norm_num : 2 ≤ 2) hΩ
    isPreconnected_unitBallR2 condC2_steklov_unitBallR2 2 3 ENNReal.ofNat_ne_top
    (by norm_num) ENNReal.ofNat_ne_top (c₂ := 1) (memLp_const 1)
    (Eventually.of_forall fun _ ↦ zero_le_one) integral_one_vol_pos
  have hgamma3_pos : 0 < gamma3_constr := lt_of_lt_of_le hgam_pos hgam_le
  obtain ⟨hc1, hc3, hc4, hc5, huf, hug, hno⟩ := resonant_hypotheses_unitBallR2
  refine ⟨hc1, hc3, hc4, hc5, huf, hug, hpi3_gt, hgamma3_pos, ?_, hno⟩
  nlinarith

end CounterexampleHelpers

end Papers.arxiv_2507_08229
