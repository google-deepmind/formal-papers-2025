module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2511_06542.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# General Regression Consistency, Generalized Linear Models, and Empirical Models

Deterministic KKT recovery and asymptotic category collapsing consistency for general nonlinear
regression (GPVF-LASSO), exponential-family generalized linear model (GLM) score and convexity
specializations, adaptive PVF-LASSO / GPVF-LASSO objectives, and concrete simulation and Spotify
music regression models.

## Main declarations

- **General regression recovery and consistency**: `totalN`, `hessianProjOp`,
  `deterministic_gpvf_recovery`, `theorem_category_collapsing_nonlinear_case`.
- **Generalized linear model (GLM) specialization**: `designRow`, `glmLoss`, `glmLossGrad`,
  `hasGradientAt_glmLoss`, `hasGradientAt_glmLoss_canonical`, `convexOn_glmLoss_canonical`,
  `tendsto_prob_glm_score_bound`, `tendsto_prob_glm_projected_score_bound`.
- **Adaptive PVF-LASSO and GPVF-LASSO**: `adaptivePairWeights`, `adaptivePairWeights_nonneg`,
  `adaptivePairWeights_pos`, `adaptivePairWeights_symm`, `adaptivePvfLinearObj`,
  `adaptiveGpvfObj`, `convexOn_adaptivePvfLinearObj`, `convexOn_adaptiveGpvfObj`.
- **Simulation, Spotify, and non-vacuity witnesses**: `simDistinctGamma`, `simTrueBeta`,
  `sim_partition_valid`, `simDistinctGamma_pairwise`, `simTrueBeta_zero_eq_one`,
  `simTrueBeta_two_eq_three`, `simTrueBeta_four_eq_five`, `simTrueBeta_eq_iff`,
  `spotifyCategoryWeights`, `spotifyPvfObj`, `convexOn_spotifyPvfObj`,
  `deterministic_gpvf_recovery_benchmark_witness`, `glm_logistic_benchmark_witness`.

## Source correspondence

Formalizes Sections 3.2, 3.3, 5, and 6, together with the general regression consistency theorem
of Section 3.1, of `arXiv:2511.06542`
(`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`):
- Theorem 3.1 and reduced KKT equation (Section 3.1):
  `deterministic_gpvf_recovery`, `theorem_category_collapsing_nonlinear_case`;
- Section 3.2 (Generalized linear models): `glmLoss`, `glmLossGrad`, `hasGradientAt_glmLoss`,
  `convexOn_glmLoss_canonical`, `tendsto_prob_glm_score_bound`;
- Section 3.3 (Adaptive PVF-LASSO): `adaptivePairWeights`, `adaptivePvfLinearObj`,
  `adaptiveGpvfObj`, `convexOn_adaptivePvfLinearObj`;
- Section 5 (Simulation): `simDistinctGamma`, `simTrueBeta`, `sim_partition_valid`,
  `simDistinctGamma_pairwise`, `simTrueBeta_eq_iff`;
- Section 6 (Spotify music data): `spotifyCategoryWeights`, `spotifyPvfObj`,
  `convexOn_spotifyPvfObj`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2511_06542

/-! ### Private helpers -/

section PrivateHelpers

private lemma tendsto_probReal_of_compl_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (E : ℕ → Set Ω)
    (hcompl : Tendsto (fun N ↦ (P : Measure Ω).real (E N)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P : Measure Ω).real (E N)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun N ↦ 1 - (P : Measure Ω).real (E N)ᶜ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hcompl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun N ↦ ?_)
    (fun N ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have huniv : (1 : ℝ) = (P : Measure Ω).real Set.univ := probReal_univ.symm
  have hunion : (P : Measure Ω).real Set.univ ≤
      (P : Measure Ω).real (E N) + (P : Measure Ω).real (E N)ᶜ := by
    rw [← Set.union_compl_self (E N)]
    exact measureReal_union_le (E N) (E N)ᶜ
  linarith

private lemma tendsto_probReal_pair_union_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {A B : ℕ → Set Ω}
    (hA : Tendsto (fun N ↦ (P : Measure Ω).real (A N)) atTop (𝓝 0))
    (hB : Tendsto (fun N ↦ (P : Measure Ω).real (B N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P : Measure Ω).real (A N ∪ B N)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun N ↦ (P : Measure Ω).real (A N) + (P : Measure Ω).real (B N))
      atTop (𝓝 0) := by
    simpa using hA.add hB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_union_le (A N) (B N))

private lemma tendsto_probReal_finset_biUnion_zero {Ω ι : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (s : Finset ι) (A : ι → ℕ → Set Ω)
    (hA : ∀ i ∈ s, Tendsto (fun N ↦ (P : Measure Ω).real (A i N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P : Measure Ω).real (⋃ i ∈ s, A i N)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun N ↦ ∑ i ∈ s, (P : Measure Ω).real (A i N)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s hA
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_biUnion_finset_le s (fun i ↦ A i N))

private lemma tendsto_probReal_subset_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {A B : ℕ → Set Ω}
    (hsub : ∀ᶠ N in atTop, A N ⊆ B N)
    (hB : Tendsto (fun N ↦ (P : Measure Ω).real (B N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P : Measure Ω).real (A N)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hsub] with N hN
  exact measureReal_mono hN

private lemma tendsto_probReal_mul_op_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {a b : ℕ → ℝ} {Z : ℕ → Ω → ℝ}
    (hO : ∀ ε > 0, ∃ M > 0, ∀ᶠ N in atTop, (P : Measure Ω).real {ω | M * a N < Z N ω} < ε)
    (hb : ∀ N, 0 < b N) (hab : Tendsto (fun N ↦ a N / b N) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (P : Measure Ω).real {ω | δ < (1 / b N) * Z N ω}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, hM_ev⟩ := hO ε hε
  have hratio : ∀ᶠ N in atTop, a N / b N < δ / M :=
    (tendsto_order.1 hab).2 (δ / M) (div_pos hδ hM)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hM_ev.and hratio)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hprob, hrat⟩ := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | δ < (1 / b N) * Z N ω} ⊆ {ω | M * a N < Z N ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hbN := hb N
    have h1 : a N < (δ / M) * b N := (div_lt_iff₀ hbN).1 hrat
    have h2 : M * a N < δ * b N := by
      have := mul_lt_mul_of_pos_left h1 hM
      rwa [← mul_assoc, mul_div_cancel₀ _ hM.ne'] at this
    have h3 : δ * b N < Z N ω := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hbN] at hω
      exact hω
    exact h2.trans h3
  exact (measureReal_mono hsub).trans_lt hprob

private lemma continuousAt_betweenSubgrad {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ v, sizes v = m) {γ₀ : BlockVec s p} (hγ₀ : Pairwise (fun k r ↦ γ₀ k ≠ γ₀ r)) :
    ContinuousAt (betweenSubgrad (m := m) (p := p) sizes) γ₀ := by
  rw [continuousAt_def]
  have hfn : betweenSubgrad (m := m) (p := p) sizes = fun γ : BlockVec s p ↦
      ∑ q ∈ activePairs (m := m) sizes,
        (blockEmbed (m := m) (p := p) q.1 - blockEmbed (m := m) (p := p) q.2)
          (‖collapseOp sizes γ q.1 - collapseOp sizes γ q.2‖⁻¹ •
            (collapseOp sizes γ q.1 - collapseOp sizes γ q.2)) :=
    funext fun γ ↦ betweenSubgrad_def (m := m) (p := p) sizes γ
  rw [hfn]
  refine tendsto_finsetSum (activePairs (m := m) sizes) fun q hq ↦ ?_
  have hidx_ne : groupIdx sizes hsum q.1 ≠ groupIdx sizes hsum q.2 :=
    ((mem_activePairs_iff sizes hsum).1 hq).2
  have hdiff_ne : collapseOp sizes γ₀ q.1 - collapseOp sizes γ₀ q.2 ≠ 0 := by
    rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum]
    exact sub_ne_zero.2 (hγ₀ hidx_ne)
  let d : BlockVec s p → EuclideanSpace ℝ (Fin p) :=
    fun γ ↦ collapseOp sizes γ q.1 - collapseOp sizes γ q.2
  have hd_cont : Continuous d :=
    ((PiLp.continuous_apply 2 _ q.1).comp
        (collapseOp (m := m) (p := p) sizes).continuous_of_finiteDimensional).sub
      ((PiLp.continuous_apply 2 _ q.2).comp
        (collapseOp (m := m) (p := p) sizes).continuous_of_finiteDimensional)
  have hunit_cont : ContinuousAt (fun γ : BlockVec s p ↦ ‖d γ‖⁻¹ • d γ) γ₀ :=
    ((continuous_norm.comp hd_cont).continuousAt.inv₀
      (norm_ne_zero_iff.2 hdiff_ne)).smul hd_cont.continuousAt
  exact (((blockEmbed (m := m) (p := p) q.1).continuous_of_finiteDimensional.continuousAt.comp
    hunit_cont).sub
    ((blockEmbed (m := m) (p := p) q.2).continuous_of_finiteDimensional.continuousAt.comp
      hunit_cont)).tendsto

private lemma convex_combination_mem_sameGroupSubdiffSum {m s p : ℕ} (sizes : Fin s → ℕ)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) {x y : BlockVec m p}
    (hx : x ∈ (1 - η) • sameGroupSubdiffSum sizes)
    (hy : y ∈ η • sameGroupSubdiffSum sizes) :
    x + y ∈ sameGroupSubdiffSum sizes := by
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  obtain ⟨α₁, hα₁, rfl⟩ := mem_sameGroupSubdiffSum_iff.1 hu
  obtain ⟨α₂, hα₂, rfl⟩ := mem_sameGroupSubdiffSum_iff.1 hv
  refine mem_sameGroupSubdiffSum_iff.2 ⟨fun q ↦ (1 - η) • α₁ q + η • α₂ q, fun q hq ↦ ?_, ?_⟩
  · have h1 := hα₁ q hq
    have h2 := hα₂ q hq
    calc ‖(1 - η) • α₁ q + η • α₂ q‖
        ≤ ‖(1 - η) • α₁ q‖ + ‖η • α₂ q‖ := norm_add_le _ _
      _ = (1 - η) * ‖α₁ q‖ + η * ‖α₂ q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hη₁),
            Real.norm_of_nonneg hη₀]
      _ ≤ (1 - η) * 1 + η * 1 := by nlinarith [sub_nonneg.2 hη₁]
      _ = 1 := by ring
  · dsimp only
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [map_add, map_smul]
    module

private lemma mem_subdifferential_pairPenalty_of_kkt {m s p : ℕ}
    (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m) {l : ℝ} (hl : 0 < l)
    {γHat : BlockVec s p} (hγHat : Pairwise (fun k r ↦ γHat k ≠ γHat r))
    {g : BlockVec m p}
    (h_res : (1 / l) • g - betweenSubgrad (m := m) sizes γHat ∈ sameGroupSubdiffSum sizes) :
    g ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
      (fun β ↦ (pairPenalty (fun _ _ ↦ l) β : EReal)) (collapseOp sizes γHat) := by
  let βCand : BlockVec m p := collapseOp sizes γHat
  obtain ⟨α, hα_norm, hα_sum⟩ := mem_sameGroupSubdiffSum_iff.1 h_res
  let ξ : Fin m × Fin m → BlockVec m p := fun q ↦
    if q ∈ activePairs sizes then
      blockEmbed q.1 (‖βCand q.1 - βCand q.2‖⁻¹ • (βCand q.1 - βCand q.2)) -
        blockEmbed q.2 (‖βCand q.1 - βCand q.2‖⁻¹ • (βCand q.1 - βCand q.2))
    else
      blockEmbed q.1 (α q) - blockEmbed q.2 (α q)
  refine (mem_subdifferential_pairPenalty_iff (fun _ _ _ ↦ hl.le)).2 ⟨ξ, fun q hq ↦ ?_, ?_⟩
  · by_cases hqa : q ∈ activePairs sizes
    · rw [lemma_subdifferential_vecfuse_ne]
      · dsimp only [ξ]; rw [ite_eq_left hqa]; rfl
      · have hidx_ne := ((mem_activePairs_iff sizes hsum).1 hqa).2
        dsimp only [βCand]; simp only [collapseOp_apply sizes hsum]
        exact hγHat hidx_ne
    · have hqi : q ∈ inactivePairs sizes := by
        rw [← activePairs_union_inactivePairs sizes, Finset.mem_union] at hq
        exact hq.resolve_left hqa
      have hidx_eq := ((mem_inactivePairs_iff sizes hsum).1 hqi).2
      have hβ_eq : βCand q.1 = βCand q.2 := by
        dsimp only [βCand]; simp only [collapseOp_apply sizes hsum, hidx_eq]
      rw [lemma_subdifferential_vecfuse_eq hβ_eq]
      dsimp only [ξ]; rw [ite_eq_right hqa]
      exact mem_activeSubdiffSet_iff.2 ⟨α q, hα_norm q hqi, rfl⟩
  · have hsum_act : ∑ q ∈ activePairs sizes, ξ q = betweenSubgrad sizes γHat := by
      rw [betweenSubgrad_def]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      dsimp only [ξ, βCand]; rw [ite_eq_left hq]
    have hsum_inact : ∑ q ∈ inactivePairs sizes, ξ q =
        (1 / l) • g - betweenSubgrad sizes γHat := by
      rw [← hα_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hnot : q ∉ activePairs sizes :=
        Finset.disjoint_right.1 (disjoint_activePairs_inactivePairs sizes) hq
      dsimp only [ξ]; rw [ite_eq_right hnot]
    rw [← Finset.smul_sum, ← activePairs_union_inactivePairs sizes,
      Finset.sum_union (disjoint_activePairs_inactivePairs sizes), hsum_act, hsum_inact,
      add_sub_cancel, smul_smul, mul_one_div_cancel hl.ne', one_smul]

end PrivateHelpers

/-! ### 1. General regression category collapsing consistency -/

section GeneralConsistency

/-- Total sample size `∑_{u=1}^m n_{N, u}` at sample index `N`. -/
def totalN {m : ℕ} (n : ℕ → Fin m → ℕ) (N : ℕ) : ℕ :=
  ∑ u : Fin m, n N u

theorem totalN_def {m : ℕ} (n : ℕ → Fin m → ℕ) (N : ℕ) :
    totalN n N = ∑ u : Fin m, n N u := by rfl

/-- Hessian-weighted oblique projection `Xᵀ H X A (Aᵀ Xᵀ H X A)⁻¹ Aᵀ` on `BlockVec m p`. -/
noncomputable def hessianProjOp {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    (H : RespVec n →ₗ[ℝ] RespVec n) : BlockVec m p →ₗ[ℝ] BlockVec m p :=
  let A := collapseOp sizes
  let Xop := blockDesignOp X
  let M : BlockVec s p →ₗ[ℝ] BlockVec s p := A.adjoint ∘ₗ Xop.adjoint ∘ₗ H ∘ₗ Xop ∘ₗ A
  Xop.adjoint ∘ₗ H ∘ₗ Xop ∘ₗ A ∘ₗ Ring.inverse M ∘ₗ A.adjoint

theorem hessianProjOp_def {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    (H : RespVec n →ₗ[ℝ] RespVec n) :
    hessianProjOp sizes X H =
      (blockDesignOp X).adjoint ∘ₗ H ∘ₗ blockDesignOp X ∘ₗ collapseOp sizes ∘ₗ
        Ring.inverse ((collapseOp sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ H ∘ₗ
          blockDesignOp X ∘ₗ collapseOp sizes) ∘ₗ (collapseOp sizes).adjoint := by rfl

@[simp, grind =] theorem hessianProjOp_apply {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    (H : RespVec n →ₗ[ℝ] RespVec n) (z : BlockVec m p) :
    hessianProjOp sizes X H z =
      (blockDesignOp X).adjoint (H (blockDesignOp X (collapseOp sizes
        (Ring.inverse ((collapseOp sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ H ∘ₗ
          blockDesignOp X ∘ₗ collapseOp sizes) ((collapseOp sizes).adjoint z))))) := by rfl

private lemma isSymmetric_hessianGram {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    {H : RespVec n →ₗ[ℝ] RespVec n} (hH : H.IsSymmetric) :
    ((collapseOp (m := m) (p := p) sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ H ∘ₗ
      blockDesignOp X ∘ₗ collapseOp sizes).IsSymmetric := by
  intro u v
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  exact hH _ _

private lemma isUnit_hessianGram {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    (H : RespVec n →ₗ[ℝ] RespVec n) {c₁ : ℝ} {nTot : ℕ} (hc₁ : 0 < c₁) (hn : 0 < nTot)
    (hH_pd : ∀ γ : BlockVec s p, c₁ * (nTot : ℝ) * ‖γ‖ ^ 2 ≤
      ⟪blockDesignOp X (collapseOp sizes γ), H (blockDesignOp X (collapseOp sizes γ))⟫_ℝ) :
    IsUnit ((collapseOp (m := m) (p := p) sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ H ∘ₗ
      blockDesignOp X ∘ₗ collapseOp sizes) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro γ hγ
  rw [LinearMap.mem_ker] at hγ
  have hinner : ⟪γ, ((collapseOp (m := m) (p := p) sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ
      H ∘ₗ blockDesignOp X ∘ₗ collapseOp sizes) γ⟫_ℝ = 0 := by
    rw [hγ, inner_zero_right]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right] at hinner
  have hle := hH_pd γ
  rw [hinner] at hle
  have hpos : 0 < c₁ * (nTot : ℝ) := mul_pos hc₁ (Nat.cast_pos.2 hn)
  have hnorm0 : ‖γ‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
  exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg γ]) (norm_nonneg γ))

private lemma norm_ringInverse_hessianGram_le {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    {H : RespVec n →ₗ[ℝ] RespVec n} (hH : H.IsSymmetric)
    {c₁ : ℝ} {nTot : ℕ} (hc₁ : 0 < c₁) (hn : 0 < nTot)
    (hH_pd : ∀ γ : BlockVec s p, c₁ * (nTot : ℝ) * ‖γ‖ ^ 2 ≤
      ⟪blockDesignOp X (collapseOp sizes γ), H (blockDesignOp X (collapseOp sizes γ))⟫_ℝ)
    (v : BlockVec s p) :
    ‖Ring.inverse ((collapseOp (m := m) (p := p) sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ
        H ∘ₗ blockDesignOp X ∘ₗ collapseOp sizes) v‖ ≤
      (c₁ * (nTot : ℝ))⁻¹ * ‖v‖ := by
  let M : BlockVec s p →ₗ[ℝ] BlockVec s p :=
    (collapseOp sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ H ∘ₗ
      blockDesignOp X ∘ₗ collapseOp sizes
  have hM : IsUnit M := isUnit_hessianGram sizes X H hc₁ hn hH_pd
  let γ := Ring.inverse M v
  have hMγ : M γ = v := by
    change (M * Ring.inverse M) v = v
    rw [Ring.mul_inverse_cancel M hM, one_apply_eq_self]
  have hpos : 0 < c₁ * (nTot : ℝ) := mul_pos hc₁ (Nat.cast_pos.2 hn)
  have hquad : c₁ * (nTot : ℝ) * ‖γ‖ ^ 2 ≤ ⟪M γ, γ⟫_ℝ := by
    calc c₁ * (nTot : ℝ) * ‖γ‖ ^ 2
        ≤ ⟪blockDesignOp X (collapseOp sizes γ), H (blockDesignOp X (collapseOp sizes γ))⟫_ℝ :=
          hH_pd γ
      _ = ⟪γ, M γ⟫_ℝ := by
          simp only [M, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = ⟪M γ, γ⟫_ℝ := (isSymmetric_hessianGram sizes X hH γ γ).symm
  rw [hMγ] at hquad
  rcases eq_or_lt_of_le (norm_nonneg γ) with h0 | hγ_pos
  · rw [← h0]; positivity
  · have hcs : ⟪v, γ⟫_ℝ ≤ ‖v‖ * ‖γ‖ := real_inner_le_norm v γ
    have hmul : (c₁ * (nTot : ℝ) * ‖γ‖) * ‖γ‖ ≤ ‖v‖ * ‖γ‖ := by
      calc (c₁ * (nTot : ℝ) * ‖γ‖) * ‖γ‖ = c₁ * (nTot : ℝ) * ‖γ‖ ^ 2 := by ring
        _ ≤ ⟪v, γ⟫_ℝ := hquad
        _ ≤ ‖v‖ * ‖γ‖ := hcs
    have hle1 : c₁ * (nTot : ℝ) * ‖γ‖ ≤ ‖v‖ := le_of_mul_le_mul_right hmul hγ_pos
    exact (le_inv_mul_iff₀ hpos).2 hle1

private lemma adjoint_collapseOp_hessianProjOp {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    (H : RespVec n →ₗ[ℝ] RespVec n)
    (hM : IsUnit ((collapseOp (m := m) (p := p) sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ
      H ∘ₗ blockDesignOp X ∘ₗ collapseOp sizes)) (z : BlockVec m p) :
    (collapseOp sizes).adjoint (hessianProjOp sizes X H z) = (collapseOp sizes).adjoint z := by
  let M : BlockVec s p →ₗ[ℝ] BlockVec s p :=
    (collapseOp sizes).adjoint ∘ₗ (blockDesignOp X).adjoint ∘ₗ H ∘ₗ
      blockDesignOp X ∘ₗ collapseOp sizes
  have h1 : (collapseOp sizes).adjoint (hessianProjOp sizes X H z) =
      (M * Ring.inverse M) ((collapseOp sizes).adjoint z) := by rfl
  rw [h1, Ring.mul_inverse_cancel M hM, one_apply_eq_self]

private lemma norm_hessianProjOp_le {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    {H : RespVec n →ₗ[ℝ] RespVec n} (hH : H.IsSymmetric)
    {c₁ C₂ : ℝ} {nTot : ℕ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hn : 0 < nTot)
    (hH_pd : ∀ γ : BlockVec s p, c₁ * (nTot : ℝ) * ‖γ‖ ^ 2 ≤
      ⟪blockDesignOp X (collapseOp sizes γ), H (blockDesignOp X (collapseOp sizes γ))⟫_ℝ)
    (hH_ub : ‖((blockDesignOp X).adjoint ∘ₗ H ∘ₗ blockDesignOp X).toContinuousLinearMap‖ ≤
      C₂ * (nTot : ℝ)) (z : BlockVec m p) :
    ‖hessianProjOp sizes X H z‖ ≤
      (C₂ * ‖(collapseOp (m := m) (p := p) sizes).toContinuousLinearMap‖ *
        ‖(collapseOp (m := m) (p := p) sizes).adjoint.toContinuousLinearMap‖ / c₁) * ‖z‖ := by
  let A := collapseOp (m := m) (p := p) sizes
  let G := (blockDesignOp X).adjoint ∘ₗ H ∘ₗ blockDesignOp X
  let M := A.adjoint ∘ₗ G ∘ₗ A
  have hn_pos : (0 : ℝ) < nTot := Nat.cast_pos.2 hn
  have h1 : ‖hessianProjOp sizes X H z‖ ≤ (C₂ * (nTot : ℝ)) *
      ‖A (Ring.inverse M (A.adjoint z))‖ := by
    calc ‖G.toContinuousLinearMap (A (Ring.inverse M (A.adjoint z)))‖
        ≤ ‖G.toContinuousLinearMap‖ * ‖A (Ring.inverse M (A.adjoint z))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₂ * (nTot : ℝ)) * ‖A (Ring.inverse M (A.adjoint z))‖ :=
          mul_le_mul_of_nonneg_right hH_ub (norm_nonneg _)
  have h2 : ‖A (Ring.inverse M (A.adjoint z))‖ ≤
      ‖A.toContinuousLinearMap‖ * ‖Ring.inverse M (A.adjoint z)‖ :=
    A.toContinuousLinearMap.le_opNorm _
  have h3 : ‖Ring.inverse M (A.adjoint z)‖ ≤ (c₁ * (nTot : ℝ))⁻¹ * ‖A.adjoint z‖ :=
    norm_ringInverse_hessianGram_le sizes X hH hc₁ hn hH_pd (A.adjoint z)
  have h4 : ‖A.adjoint z‖ ≤ ‖A.adjoint.toContinuousLinearMap‖ * ‖z‖ :=
    A.adjoint.toContinuousLinearMap.le_opNorm z
  have h5 : (C₂ * (nTot : ℝ)) * (‖A.toContinuousLinearMap‖ *
      ((c₁ * (nTot : ℝ))⁻¹ * (‖A.adjoint.toContinuousLinearMap‖ * ‖z‖))) =
      (C₂ * ‖A.toContinuousLinearMap‖ * ‖A.adjoint.toContinuousLinearMap‖ / c₁) * ‖z‖ := by
    field_simp [hc₁.ne', hn_pos.ne']
  calc ‖hessianProjOp sizes X H z‖
      ≤ (C₂ * (nTot : ℝ)) * ‖A (Ring.inverse M (A.adjoint z))‖ := h1
    _ ≤ (C₂ * (nTot : ℝ)) * (‖A.toContinuousLinearMap‖ * ‖Ring.inverse M (A.adjoint z)‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₂ hn_pos.le)
    _ ≤ (C₂ * (nTot : ℝ)) * (‖A.toContinuousLinearMap‖ *
          ((c₁ * (nTot : ℝ))⁻¹ * ‖A.adjoint z‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)) (mul_nonneg hC₂ hn_pos.le)
    _ ≤ (C₂ * (nTot : ℝ)) * (‖A.toContinuousLinearMap‖ *
          ((c₁ * (nTot : ℝ))⁻¹ * (‖A.adjoint.toContinuousLinearMap‖ * ‖z‖))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (norm_nonneg _))
          (mul_nonneg hC₂ hn_pos.le)
    _ = _ := h5

private lemma norm_sub_hessianProjOp_le {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    {H : RespVec n →ₗ[ℝ] RespVec n} (hH : H.IsSymmetric)
    {c₁ C₂ : ℝ} {nTot : ℕ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hn : 0 < nTot)
    (hH_pd : ∀ γ : BlockVec s p, c₁ * (nTot : ℝ) * ‖γ‖ ^ 2 ≤
      ⟪blockDesignOp X (collapseOp sizes γ), H (blockDesignOp X (collapseOp sizes γ))⟫_ℝ)
    (hH_ub : ‖((blockDesignOp X).adjoint ∘ₗ H ∘ₗ blockDesignOp X).toContinuousLinearMap‖ ≤
      C₂ * (nTot : ℝ)) (z : BlockVec m p) :
    ‖z - hessianProjOp sizes X H z‖ ≤
      (C₂ * ‖(collapseOp (m := m) (p := p) sizes).toContinuousLinearMap‖ *
        ‖(collapseOp (m := m) (p := p) sizes).adjoint.toContinuousLinearMap‖ / c₁ + 1) * ‖z‖ := by
  have h1 := norm_hessianProjOp_le sizes X hH hc₁ hC₂ hn hH_pd hH_ub z
  have h2 := norm_sub_le z (hessianProjOp sizes X H z)
  have h3 : ‖z‖ + (C₂ * ‖(collapseOp (m := m) (p := p) sizes).toContinuousLinearMap‖ *
      ‖(collapseOp (m := m) (p := p) sizes).adjoint.toContinuousLinearMap‖ / c₁) * ‖z‖ =
      (C₂ * ‖(collapseOp (m := m) (p := p) sizes).toContinuousLinearMap‖ *
        ‖(collapseOp (m := m) (p := p) sizes).adjoint.toContinuousLinearMap‖ / c₁ + 1) * ‖z‖ := by
    rw [add_comm, ← add_one_mul]
  linarith

/-- **Deterministic general KKT recovery lemma**: if `γHat` has pairwise distinct group vectors,
satisfies the reduced stationarity equation, and its scaled residual lies in
`sameGroupSubdiffSum sizes`, then `collapseOp sizes γHat` is the unique global minimizer `βHat`
of `gpvfObj ρ X Y (fun _ _ ↦ l)` and recovers the exact true category collapse structure. -/
theorem deterministic_gpvf_recovery {m s p s₀ : ℕ} {n : Fin m → ℕ}
    {sizes : Fin s → ℕ} (hpart : IsContiguousPartition (m := m) s₀ sizes)
    {γ₀ : BlockVec s p} (hγ₀ : Pairwise (fun k r ↦ γ₀ k ≠ γ₀ r))
    {β₀ : BlockVec m p} (hβ₀ : β₀ = collapseOp sizes γ₀)
    {l : ℝ} (hl : 0 < l)
    {ρ : RespVec n → RespVec n → ℝ}
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ} {Y : RespVec n}
    (hρ : ConvexOn ℝ Set.univ (ρ Y))
    {βHat : BlockVec m p}
    (hmin : IsMinOn (gpvfObj ρ X Y (fun _ _ ↦ l)) Set.univ βHat)
    (huniq : ∀ β₁ β₂, IsMinOn (gpvfObj ρ X Y (fun _ _ ↦ l)) Set.univ β₁ →
      IsMinOn (gpvfObj ρ X Y (fun _ _ ↦ l)) Set.univ β₂ → β₁ = β₂)
    {γHat : BlockVec s p} (hγHat : Pairwise (fun k r ↦ γHat k ≠ γHat r))
    {gη : RespVec n}
    (hgη : HasGradientAt (fun η ↦ ρ Y η) gη (blockDesignOp X (collapseOp sizes γHat)))
    (h_res : -(1 / l) • ((blockDesignOp X).adjoint gη) - betweenSubgrad (m := m) sizes γHat ∈
      sameGroupSubdiffSum sizes) :
    βHat = collapseOp sizes γHat ∧
      ∀ i j : Fin m, i < j → (βHat i = βHat j ↔ β₀ i = β₀ j) := by
  have hres' : (1 / l) • (-((blockDesignOp X).adjoint gη)) - betweenSubgrad (m := m) sizes γHat ∈
      sameGroupSubdiffSum sizes := by
    simpa [smul_neg] using h_res
  have hcand_min : IsMinOn (gpvfObj ρ X Y (fun _ _ ↦ l)) Set.univ (collapseOp sizes γHat) := by
    rw [isMinOn_gpvfObj_iff X Y hρ (fun _ _ _ ↦ hl.le) hgη]
    exact mem_subdifferential_pairPenalty_of_kkt sizes hpart.sum_eq hl hγHat hres'
  have hβHat_eq : βHat = collapseOp sizes γHat := huniq βHat (collapseOp sizes γHat) hmin hcand_min
  exact ⟨hβHat_eq, (lemma_A_hat_gamma sizes hpart.pos hpart.sum_eq hβ₀ hγ₀).2
    ⟨γHat, hβHat_eq, hγHat⟩⟩

/-- **General regression category collapsing consistency**: under sub-sample-size tuning
rate `√n ≪ λ ≪ n`, global loss convexity, unique global minimization, consistent reduced KKT
solutions `γHat`, local Hessian quadratic expansion with `o_P(λ)` gradient remainder,
`O_P(√n)` Hessian-projected score, and the Hessian-weighted interior irrepresentable condition
with margin `η ∈ (0, 1)`, the GPVF-LASSO estimator recovers the true category partition with
probability tending to `1`. -/
theorem theorem_category_collapsing_nonlinear_case {m s p s₀ : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (n : ℕ → Fin m → ℕ)
    {sizes : Fin s → ℕ} (hpart : IsContiguousPartition (m := m) s₀ sizes)
    {γ₀ : BlockVec s p} (hγ₀ : Pairwise (fun k r ↦ γ₀ k ≠ γ₀ r))
    {β₀ : BlockVec m p} (hβ₀ : β₀ = collapseOp sizes γ₀)
    (ρ : ∀ N : ℕ, RespVec (n N) → RespVec (n N) → ℝ)
    (X : ∀ N : ℕ, Ω → ∀ u : Fin m, Matrix (Fin (n N u)) (Fin p) ℝ)
    (Y : ∀ N : ℕ, Ω → RespVec (n N))
    (lam : ℕ → ℝ)
    (βHat : ℕ → Ω → BlockVec m p)
    (γHat : ℕ → Ω → BlockVec s p)
    (gη_hat gη₀ : ∀ N : ℕ, Ω → RespVec (n N))
    (H : ∀ N : ℕ, Ω → RespVec (n N) →ₗ[ℝ] RespVec (n N))
    {c₁ C₂ η : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hn_pos : ∀ N, 0 < totalN n N)
    (hlam_pos : ∀ N, 0 < lam N)
    (hlam_lower : Tendsto (fun N ↦ √(totalN n N : ℝ) / lam N) atTop (𝓝 0))
    (hlam_upper : Tendsto (fun N ↦ lam N / (totalN n N : ℝ)) atTop (𝓝 0))
    (hρ_conv : ∀ N ω, ConvexOn ℝ Set.univ (ρ N (Y N ω)))
    (hβHat_min : ∀ N ω, IsMinOn (gpvfObj (ρ N) (X N ω) (Y N ω) (fun _ _ ↦ lam N))
      Set.univ (βHat N ω))
    (hβHat_uniq : ∀ N ω β₁ β₂,
      IsMinOn (gpvfObj (ρ N) (X N ω) (Y N ω) (fun _ _ ↦ lam N)) Set.univ β₁ →
      IsMinOn (gpvfObj (ρ N) (X N ω) (Y N ω) (fun _ _ ↦ lam N)) Set.univ β₂ → β₁ = β₂)
    (hγHat_grad : ∀ N ω, HasGradientAt (fun η' ↦ ρ N (Y N ω) η') (gη_hat N ω)
      (blockDesignOp (X N ω) (collapseOp sizes (γHat N ω))))
    (hγHat_stat : ∀ N ω,
      -(collapseOp (m := m) sizes).adjoint ((blockDesignOp (X N ω)).adjoint (gη_hat N ω)) =
        lam N • (collapseOp (m := m) sizes).adjoint (betweenSubgrad (m := m) sizes (γHat N ω)))
    (hγHat_consist : ∀ ε > 0,
      Tendsto (fun N ↦ (P : Measure Ω).real {ω | ε < ‖γHat N ω - γ₀‖}) atTop (𝓝 0))
    (hH_symm : ∀ N ω, (H N ω).IsSymmetric)
    (hH_pd : ∀ N ω (γ : BlockVec s p),
      c₁ * (totalN n N : ℝ) * ‖γ‖ ^ 2 ≤
        ⟪blockDesignOp (X N ω) (collapseOp sizes γ),
          H N ω (blockDesignOp (X N ω) (collapseOp sizes γ))⟫_ℝ)
    (hH_ub : ∀ N ω,
      ‖((blockDesignOp (X N ω)).adjoint ∘ₗ H N ω ∘ₗ blockDesignOp (X N ω)).toContinuousLinearMap‖ ≤
        C₂ * (totalN n N : ℝ))
    (h_rem : ∀ ε > 0, Tendsto (fun N ↦ (P : Measure Ω).real {ω | ε <
      ‖(blockDesignOp (X N ω)).adjoint (gη_hat N ω - gη₀ N ω -
        H N ω (blockDesignOp (X N ω) (collapseOp sizes (γHat N ω - γ₀))))‖ / lam N})
      atTop (𝓝 0))
    (h_score : ∀ ε > 0, ∃ M > 0, ∀ᶠ N in atTop, (P : Measure Ω).real {ω | M * √(totalN n N : ℝ) <
      ‖(LinearMap.id (R := ℝ) (M := BlockVec m p) -
          hessianProjOp (m := m) (p := p) sizes (X N ω) (H N ω))
        ((blockDesignOp (X N ω)).adjoint (gη₀ N ω))‖} < ε)
    (h_irrep_meas : ∀ N, NullMeasurableSet {ω |
      hessianProjOp sizes (X N ω) (H N ω) (betweenSubgrad (m := m) sizes γ₀) -
        betweenSubgrad (m := m) sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes} P)
    (h_irrep : Tendsto (fun N ↦ (P : Measure Ω).real {ω |
      hessianProjOp sizes (X N ω) (H N ω) (betweenSubgrad (m := m) sizes γ₀) -
        betweenSubgrad (m := m) sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes})
      atTop (𝓝 1)) :
    Tendsto (fun N ↦ (P : Measure Ω).real {ω | ∀ i j : Fin m, i < j →
      (βHat N ω i = βHat N ω j ↔ β₀ i = β₀ j)}) atTop (𝓝 1) := by
  have _hlam_prod : Tendsto (fun N ↦ (√(totalN n N : ℝ) / lam N) *
      (lam N / (totalN n N : ℝ))) atTop (𝓝 0) := by
    simpa using hlam_lower.mul hlam_upper
  let A := collapseOp (m := m) (p := p) sizes
  let K : ℝ := C₂ * ‖A.toContinuousLinearMap‖ * ‖A.adjoint.toContinuousLinearMap‖ / c₁ + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ C₂ * ‖A.toContinuousLinearMap‖ * ‖A.adjoint.toContinuousLinearMap‖ / c₁ :=
      div_nonneg (mul_nonneg (mul_nonneg hC₂ (norm_nonneg _)) (norm_nonneg _)) hc₁.le
    linarith
  have hn_pos_ev : ∀ᶠ N in atTop, 0 < totalN n N := Eventually.of_forall hn_pos
  let E_score : ℕ → Set Ω := fun N ↦ {ω | η / 3 < (1 / lam N) *
    ‖(LinearMap.id (R := ℝ) (M := BlockVec m p) -
        hessianProjOp (m := m) (p := p) sizes (X N ω) (H N ω))
      ((blockDesignOp (X N ω)).adjoint (gη₀ N ω))‖}
  have hE_score : Tendsto (fun N ↦ (P : Measure Ω).real (E_score N)) atTop (𝓝 0) :=
    tendsto_probReal_mul_op_zero P h_score hlam_pos hlam_lower (by linarith)
  let E_rem : ℕ → Set Ω := fun N ↦ {ω | η / (3 * K) <
    ‖(blockDesignOp (X N ω)).adjoint (gη_hat N ω - gη₀ N ω -
      H N ω (blockDesignOp (X N ω) (collapseOp sizes (γHat N ω - γ₀))))‖ / lam N}
  have hE_rem : Tendsto (fun N ↦ (P : Measure Ω).real (E_rem N)) atTop (𝓝 0) :=
    h_rem (η / (3 * K)) (by positivity)
  have hcont_v : ContinuousAt (betweenSubgrad (m := m) (p := p) sizes) γ₀ :=
    continuousAt_betweenSubgrad sizes hpart.sum_eq hγ₀
  obtain ⟨δ_v, hδ_v_pos, hδ_v_ball⟩ :=
    Metric.continuousAt_iff.1 hcont_v (η / (3 * K)) (by positivity)
  let E_v : ℕ → Set Ω := fun N ↦ {ω | δ_v / 2 < ‖γHat N ω - γ₀‖}
  have hE_v : Tendsto (fun N ↦ (P : Measure Ω).real (E_v N)) atTop (𝓝 0) :=
    hγHat_consist (δ_v / 2) (half_pos hδ_v_pos)
  let offPairs : Finset (Fin s × Fin s) := Finset.univ.filter (fun q : Fin s × Fin s ↦ q.1 ≠ q.2)
  let E_pair : ℕ → Set Ω := fun N ↦
    ⋃ q ∈ offPairs, {ω | ‖γ₀ q.1 - γ₀ q.2‖ / 4 < ‖γHat N ω - γ₀‖}
  have hE_pair : Tendsto (fun N ↦ (P : Measure Ω).real (E_pair N)) atTop (𝓝 0) := by
    refine tendsto_probReal_finset_biUnion_zero P offPairs _ fun q hq ↦ ?_
    have hne : γ₀ q.1 ≠ γ₀ q.2 := hγ₀ (Finset.mem_filter.1 hq).2
    have hpos_q : 0 < ‖γ₀ q.1 - γ₀ q.2‖ / 4 :=
      div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) (by norm_num)
    exact hγHat_consist (‖γ₀ q.1 - γ₀ q.2‖ / 4) hpos_q
  let irrepSet : ℕ → Set Ω := fun N ↦ {ω |
    hessianProjOp sizes (X N ω) (H N ω) (betweenSubgrad (m := m) sizes γ₀) -
      betweenSubgrad (m := m) sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes}
  let E_irrep : ℕ → Set Ω := fun N ↦ (irrepSet N)ᶜ
  have hE_irrep : Tendsto (fun N ↦ (P : Measure Ω).real (E_irrep N)) atTop (𝓝 0) := by
    have h1 : (fun N ↦ (P : Measure Ω).real (E_irrep N)) =
        fun N ↦ 1 - (P : Measure Ω).real (irrepSet N) :=
      funext fun N ↦ probReal_compl_eq_one_sub₀ (h_irrep_meas N)
    rw [h1]
    have h_irrep' : Tendsto (fun N ↦ (P : Measure Ω).real (irrepSet N)) atTop (𝓝 1) := h_irrep
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_irrep'
  let E_bad : ℕ → Set Ω := fun N ↦
    E_score N ∪ E_rem N ∪ E_v N ∪ E_pair N ∪ E_irrep N
  have hE_bad : Tendsto (fun N ↦ (P : Measure Ω).real (E_bad N)) atTop (𝓝 0) :=
    tendsto_probReal_pair_union_zero P
      (tendsto_probReal_pair_union_zero P
        (tendsto_probReal_pair_union_zero P
          (tendsto_probReal_pair_union_zero P hE_score hE_rem) hE_v) hE_pair) hE_irrep
  let G : ℕ → Set Ω := fun N ↦ {ω | ∀ i j : Fin m, i < j →
    (βHat N ω i = βHat N ω j ↔ β₀ i = β₀ j)}
  have hsub_compl : ∀ᶠ N in atTop, (G N)ᶜ ⊆ E_bad N := by
    filter_upwards [hn_pos_ev] with N hn_pos ω hω
    by_contra hnot_bad
    have hns : ω ∉ E_score N := fun h ↦ hnot_bad (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hnr : ω ∉ E_rem N := fun h ↦ hnot_bad (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hnv : ω ∉ E_v N := fun h ↦ hnot_bad (Or.inl (Or.inl (Or.inr h)))
    have hnp : ω ∉ E_pair N := fun h ↦ hnot_bad (Or.inl (Or.inr h))
    have hni : ω ∉ E_irrep N := fun h ↦ hnot_bad (Or.inr h)
    simp only [E_score, E_rem, E_v, E_irrep, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt,
      not_not] at hns hnr hnv hni
    have hγHat_pw : Pairwise (fun k r ↦ γHat N ω k ≠ γHat N ω r) := by
      intro k r hkr heq
      apply hnp
      rw [Set.mem_iUnion]
      refine ⟨(k, r), ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hkr⟩, ?_⟩
      rw [Set.mem_ofPred_eq]
      have hdiff_le : ‖γ₀ k - γ₀ r‖ ≤ 2 * ‖γHat N ω - γ₀‖ := by
        have h1 : γ₀ k - γ₀ r = (γ₀ - γHat N ω) k - (γ₀ - γHat N ω) r := by
          simp only [PiLp.sub_apply, heq]; abel
        rw [h1]
        have hk := PiLp.norm_apply_le (p := 2) (γ₀ - γHat N ω) k
        have hr := PiLp.norm_apply_le (p := 2) (γ₀ - γHat N ω) r
        rw [norm_sub_rev] at hk hr
        linarith [norm_sub_le ((γ₀ - γHat N ω) k) ((γ₀ - γHat N ω) r)]
      have hpos_d : 0 < ‖γ₀ k - γ₀ r‖ := norm_pos_iff.2 (sub_ne_zero.2 (hγ₀ hkr))
      linarith
    let Xop := blockDesignOp (X N ω)
    let M : BlockVec s p →ₗ[ℝ] BlockVec s p := A.adjoint ∘ₗ Xop.adjoint ∘ₗ H N ω ∘ₗ Xop ∘ₗ A
    have hM : IsUnit M := isUnit_hessianGram sizes (X N ω) (H N ω) hc₁ hn_pos (hH_pd N ω)
    let P_H : BlockVec m p →ₗ[ℝ] BlockVec m p := hessianProjOp sizes (X N ω) (H N ω)
    let idSubPH : BlockVec m p →ₗ[ℝ] BlockVec m p :=
      LinearMap.id (R := ℝ) (M := BlockVec m p) - P_H
    have hPH_bound : ∀ z : BlockVec m p, ‖idSubPH z‖ ≤ K * ‖z‖ := fun z ↦ by
      dsimp only [idSubPH]
      exact norm_sub_hessianProjOp_le sizes (X N ω) (hH_symm N ω) hc₁ hC₂ hn_pos
        (hH_pd N ω) (hH_ub N ω) z
    let l := lam N
    have hl : 0 < l := hlam_pos N
    let gHat := gη_hat N ω
    let g₀ := gη₀ N ω
    let r := gHat - g₀ - H N ω (Xop (A (γHat N ω - γ₀)))
    have hgHat_eq : gHat = g₀ + H N ω (Xop (A (γHat N ω - γ₀))) + r := by
      dsimp [r]; abel
    have hM_diff : M (γHat N ω - γ₀) =
        -A.adjoint (Xop.adjoint g₀) - A.adjoint (Xop.adjoint r) -
          l • A.adjoint (betweenSubgrad sizes (γHat N ω)) := by
      have hk := hγHat_stat N ω
      change -(A.adjoint (Xop.adjoint gHat)) = l • A.adjoint (betweenSubgrad sizes (γHat N ω)) at hk
      rw [hgHat_eq, map_add, map_add, map_add, map_add] at hk
      have hM_app : A.adjoint (Xop.adjoint (H N ω (Xop (A (γHat N ω - γ₀))))) =
          M (γHat N ω - γ₀) := by rfl
      rw [hM_app] at hk
      calc M (γHat N ω - γ₀)
          = (A.adjoint (Xop.adjoint g₀) + M (γHat N ω - γ₀) + A.adjoint (Xop.adjoint r)) -
              A.adjoint (Xop.adjoint g₀) - A.adjoint (Xop.adjoint r) := by abel
        _ = -(l • A.adjoint (betweenSubgrad sizes (γHat N ω))) -
              A.adjoint (Xop.adjoint g₀) - A.adjoint (Xop.adjoint r) := by
              rw [neg_eq_iff_eq_neg.1 hk]
        _ = _ := by abel
    have hdiff_eq : γHat N ω - γ₀ =
        -Ring.inverse M (A.adjoint (Xop.adjoint g₀)) -
          Ring.inverse M (A.adjoint (Xop.adjoint r)) -
          l • Ring.inverse M (A.adjoint (betweenSubgrad sizes (γHat N ω))) := by
      have hinv : Ring.inverse M (M (γHat N ω - γ₀)) = γHat N ω - γ₀ := by
        change (Ring.inverse M * M) (γHat N ω - γ₀) = _
        rw [Ring.inverse_mul_cancel M hM, one_apply_eq_self]
      rw [← hinv, hM_diff, map_sub, map_sub, map_neg, map_smul]
    have hPH_app : ∀ u : BlockVec m p,
        Xop.adjoint (H N ω (Xop (A (Ring.inverse M (A.adjoint u))))) = P_H u := fun _ ↦ rfl
    let Δ : BlockVec m p :=
      -(1 / l) • idSubPH (Xop.adjoint g₀) - (1 / l) • idSubPH (Xop.adjoint r) -
        idSubPH (betweenSubgrad sizes (γHat N ω) - betweenSubgrad sizes γ₀)
    have hw_eq : -(1 / l) • (Xop.adjoint gHat) - betweenSubgrad sizes (γHat N ω) =
        (P_H (betweenSubgrad sizes γ₀) - betweenSubgrad sizes γ₀) + Δ := by
      have hterm : -(1 / l) • Xop.adjoint (H N ω (Xop (A (γHat N ω - γ₀)))) =
          (1 / l) • P_H (Xop.adjoint g₀) + (1 / l) • P_H (Xop.adjoint r) +
            P_H (betweenSubgrad sizes (γHat N ω)) := by
        simp only [hdiff_eq, map_sub, map_neg, map_smul, hPH_app, smul_sub, smul_neg,
          smul_smul, neg_mul, one_div_mul_cancel hl.ne', neg_one_smul]
        module
      rw [hgHat_eq, map_add, map_add, smul_add, smul_add, hterm]
      dsimp [Δ, idSubPH]
      simp only [map_sub, smul_sub]
      module
    have hA_Δ : A.adjoint Δ = 0 := by
      have hA_id : ∀ z : BlockVec m p, A.adjoint (idSubPH z) = 0 := fun z ↦ by
        dsimp [idSubPH]
        rw [map_sub, adjoint_collapseOp_hessianProjOp sizes (X N ω) (H N ω) hM z, sub_self]
      dsimp [Δ]
      rw [map_sub, map_sub, map_smul, map_smul, hA_id, hA_id, hA_id]
      simp
    have hnorm_1 : ‖-(1 / l) • idSubPH (Xop.adjoint g₀)‖ ≤ η / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.2 hl)]
      exact hns
    have hnorm_2 : ‖(1 / l) • idSubPH (Xop.adjoint r)‖ ≤ η / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hl)]
      have h1 : (1 / l) * ‖idSubPH (Xop.adjoint r)‖ ≤ (1 / l) * (K * ‖Xop.adjoint r‖) :=
        mul_le_mul_of_nonneg_left (hPH_bound (Xop.adjoint r)) (one_div_nonneg.2 hl.le)
      have h2 : (1 / l) * (K * ‖Xop.adjoint r‖) = K * (‖Xop.adjoint r‖ / l) := by ring
      have h3 : K * (‖Xop.adjoint r‖ / l) ≤ K * (η / (3 * K)) :=
        mul_le_mul_of_nonneg_left hnr hK_pos.le
      have h4 : K * (η / (3 * K)) = η / 3 := by field_simp [hK_pos.ne']
      linarith
    have hnorm_3 :
        ‖idSubPH (betweenSubgrad sizes (γHat N ω) - betweenSubgrad sizes γ₀)‖ ≤ η / 3 := by
      have hv_lt :
          ‖betweenSubgrad (m := m) sizes (γHat N ω) - betweenSubgrad (m := m) sizes γ₀‖ <
            η / (3 * K) := by
        apply hδ_v_ball
        rw [dist_eq_norm]
        linarith
      have h1 := hPH_bound (betweenSubgrad sizes (γHat N ω) - betweenSubgrad sizes γ₀)
      have h2 : K * ‖betweenSubgrad sizes (γHat N ω) - betweenSubgrad sizes γ₀‖ ≤
          K * (η / (3 * K)) := mul_le_mul_of_nonneg_left hv_lt.le hK_pos.le
      have h3 : K * (η / (3 * K)) = η / 3 := by field_simp [hK_pos.ne']
      linarith
    have hnorm_Δ : ‖Δ‖ ≤ η := by
      dsimp [Δ]
      have htri1 := norm_sub_le
        (-(1 / l) • idSubPH (Xop.adjoint g₀) - (1 / l) • idSubPH (Xop.adjoint r))
        (idSubPH (betweenSubgrad sizes (γHat N ω) - betweenSubgrad sizes γ₀))
      have htri2 := norm_sub_le
        (-(1 / l) • idSubPH (Xop.adjoint g₀)) ((1 / l) • idSubPH (Xop.adjoint r))
      linarith
    have hΔ_mem : Δ ∈ η • sameGroupSubdiffSum sizes :=
      closedBall_inter_orth_subset_sameGroupSubdiffSum sizes hpart.sum_eq hη₀.le hA_Δ hnorm_Δ
    have hw_mem : -(1 / l) • (Xop.adjoint gHat) - betweenSubgrad sizes (γHat N ω) ∈
        sameGroupSubdiffSum sizes := by
      rw [hw_eq]
      exact convex_combination_mem_sameGroupSubdiffSum sizes hη₀.le hη₁.le hni hΔ_mem
    have hrec := (deterministic_gpvf_recovery hpart hγ₀ hβ₀ hl (hρ_conv N ω)
      (hβHat_min N ω) (hβHat_uniq N ω) hγHat_pw (hγHat_grad N ω) hw_mem).2
    exact hω hrec
  refine tendsto_probReal_of_compl_tendsto_zero P G ?_
  exact tendsto_probReal_subset_zero P hsub_compl hE_bad

end GeneralConsistency

/-! ### 2. Generalized linear models (GLM) specialization -/

section GLMSpecialization

/-- `i`-th row of design matrix `A` as a vector in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def designRow {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (A i)

theorem designRow_def {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    designRow A i = WithLp.toLp 2 (A i) := by rfl

@[simp, grind =] theorem designRow_apply {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (k : Fin p) : designRow A i k = A i k := by rfl

@[simp, grind =] theorem norm_sq_designRow {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    ‖designRow A i‖ ^ 2 = ∑ k : Fin p, A i k ^ 2 := by
  rw [designRow_def, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Generalized linear model negative log-likelihood loss
`ρ(Y, η) = -∑_{u=1}^m ∑_{i=1}^{n_u} (Y_{ui} θ(η_{ui}) - b(θ(η_{ui})))`. -/
noncomputable def glmLoss {m : ℕ} {n : Fin m → ℕ} (b θ : ℝ → ℝ) (Y : RespVec n)
    (η : RespVec n) : ℝ :=
  -∑ u : Fin m, ∑ i : Fin (n u), (Y u i * θ (η u i) - b (θ (η u i)))

theorem glmLoss_def {m : ℕ} {n : Fin m → ℕ} (b θ : ℝ → ℝ) (Y : RespVec n) (η : RespVec n) :
    glmLoss b θ Y η = -∑ u : Fin m, ∑ i : Fin (n u), (Y u i * θ (η u i) - b (θ (η u i))) := by rfl

/-- Gradient `∇_η glmLoss b θ Y η` with coordinates `-θ'(η_{ui}) (Y_{ui} - b'(θ(η_{ui})))`. -/
noncomputable def glmLossGrad {m : ℕ} {n : Fin m → ℕ} (b' θ θ' : ℝ → ℝ)
    (Y η : RespVec n) : RespVec n :=
  WithLp.toLp 2 (fun u ↦ WithLp.toLp 2 (fun i ↦ -θ' (η u i) * (Y u i - b' (θ (η u i)))))

theorem glmLossGrad_def {m : ℕ} {n : Fin m → ℕ} (b' θ θ' : ℝ → ℝ) (Y η : RespVec n) :
    glmLossGrad b' θ θ' Y η =
      WithLp.toLp 2 (fun u ↦ WithLp.toLp 2 (fun i ↦ -θ' (η u i) * (Y u i - b' (θ (η u i))))) :=
  by rfl

@[simp, grind =] theorem glmLossGrad_apply {m : ℕ} {n : Fin m → ℕ} (b' θ θ' : ℝ → ℝ)
    (Y η : RespVec n) (u : Fin m) (i : Fin (n u)) :
    glmLossGrad b' θ θ' Y η u i = -θ' (η u i) * (Y u i - b' (θ (η u i))) := by rfl

/-- Exact Fréchet gradient of `glmLoss b θ Y` with respect to the linear predictor `η`. -/
theorem hasGradientAt_glmLoss {m : ℕ} {n : Fin m → ℕ} {b θ b' θ' : ℝ → ℝ}
    (hθ : ∀ x, HasDerivAt θ (θ' x) x) (hb : ∀ x, HasDerivAt b (b' x) x)
    (Y η : RespVec n) :
    HasGradientAt (glmLoss b θ Y) (glmLossGrad b' θ θ' Y η) η := by
  let coord : ∀ u : Fin m, Fin (n u) → RespVec n →L[ℝ] ℝ := fun u i ↦
    ({ toFun := fun z ↦ z u i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      RespVec n →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hterm : ∀ u : Fin m, ∀ i : Fin (n u),
      HasFDerivAt (fun z : RespVec n ↦ -(Y u i * θ (z u i) - b (θ (z u i))))
        ((-θ' (η u i) * (Y u i - b' (θ (η u i)))) • coord u i) η := by
    intro u i
    let φ : ℝ → ℝ := fun x ↦ -(Y u i * θ x - b (θ x))
    have hd1 : HasDerivAt (fun x ↦ Y u i * θ x - b (θ x))
        (Y u i * θ' (η u i) - b' (θ (η u i)) * θ' (η u i)) (η u i) :=
      ((hθ (η u i)).const_mul (Y u i)).sub ((hb (θ (η u i))).comp (η u i) (hθ (η u i)))
    have hd2 : HasDerivAt φ (-θ' (η u i) * (Y u i - b' (θ (η u i)))) (η u i) := by
      dsimp only [φ]
      convert hd1.neg using 1
      ring
    exact HasDerivAt.comp_hasFDerivAt (h₂ := φ) η hd2 ((coord u i).hasFDerivAt (x := η))
  have hsum : HasFDerivAt (glmLoss b θ Y)
      (∑ u : Fin m, ∑ i : Fin (n u),
        (-θ' (η u i) * (Y u i - b' (θ (η u i)))) • coord u i) η := by
    have hfn : glmLoss b θ Y = ∑ u : Fin m, ∑ i : Fin (n u),
        fun z : RespVec n ↦ -(Y u i * θ (z u i) - b (θ (z u i))) := by
      funext z
      rw [glmLoss_def, ← Finset.sum_neg_distrib]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_neg_distrib
        (f := fun i : Fin (n u) ↦ Y u i * θ (z u i) - b (θ (z u i)))).symm
    rw [hfn]
    exact HasFDerivAt.sum fun u _ ↦ HasFDerivAt.sum fun i _ ↦ hterm u i
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum using 1
  ext h
  rw [InnerProductSpace.toDual_apply_apply, sum_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sum_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, glmLossGrad_apply]
  have hc : coord u i h = h u i := rfl
  rw [hc]
  ring

/-- Canonical-link specialization (`θ = id`) of `hasGradientAt_glmLoss`. -/
theorem hasGradientAt_glmLoss_canonical {m : ℕ} {n : Fin m → ℕ} {b b' : ℝ → ℝ}
    (hb : ∀ x, HasDerivAt b (b' x) x) (Y η : RespVec n) :
    HasGradientAt (glmLoss b id Y) (glmLossGrad b' id (fun _ ↦ 1) Y η) η :=
  hasGradientAt_glmLoss (fun x ↦ hasDerivAt_id x) hb Y η

/-- Global convexity of the canonical-link GLM negative log-likelihood `glmLoss b id Y` when the
cumulant generating function `b : ℝ → ℝ` is convex on `ℝ`. -/
theorem convexOn_glmLoss_canonical {m : ℕ} {n : Fin m → ℕ} {b : ℝ → ℝ}
    (hb : ConvexOn ℝ Set.univ b) (Y : RespVec n) :
    ConvexOn ℝ Set.univ (glmLoss b id Y) := by
  have hfn : glmLoss b id Y = fun η : RespVec n ↦ ∑ u : Fin m, (1 : ℝ) *
      (∑ i : Fin (n u), (1 : ℝ) * (b (η u i) + (-Y u i) * η u i)) := by
    funext η
    rw [glmLoss_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [one_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [id_eq, one_mul]
    ring
  rw [hfn]
  refine Optimization.convexOn_finset_sum_mul convex_univ Finset.univ (fun _ _ ↦ zero_le_one)
    fun u _ ↦ ?_
  refine Optimization.convexOn_finset_sum_mul convex_univ Finset.univ (fun _ _ ↦ zero_le_one)
    fun i _ ↦ ?_
  let proj : RespVec n →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ η u i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hb_comp : ConvexOn ℝ Set.univ (fun η : RespVec n ↦ b (proj η)) :=
    hb.comp_linearMap proj
  have hlin : ConvexOn ℝ Set.univ (fun η : RespVec n ↦ (-Y u i) * proj η) :=
    ((-Y u i) • proj).convexOn convex_univ
  exact hb_comp.add hlin

/-- Under measurable, mean-zero, uncorrelated response residuals with variance `≤ σ^2` and
bounded weighted design row energy `∑_{u, i} θ'(η_{0,ui})^2 ‖x_{ui}‖^2 ≤ C n`, the GLM score
`X_Nᵀ ∇_η ρ(Y_N, η_{0,N})` has Euclidean norm `O_P(√n)`. -/
theorem tendsto_prob_glm_score_bound {m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (n : ℕ → Fin m → ℕ)
    {b' θ θ' : ℝ → ℝ} {σ C : ℝ}
    (X : ∀ N : ℕ, ∀ u : Fin m, Matrix (Fin (n N u)) (Fin p) ℝ)
    (Y : ∀ N : ℕ, Ω → RespVec (n N))
    (η₀ : ∀ N : ℕ, RespVec (n N))
    (h_meas : ∀ N u i, Measurable (fun ω ↦ Y N ω u i - b' (θ (η₀ N u i))))
    (h_memLp : ∀ N u i, MemLp (fun ω ↦ Y N ω u i - b' (θ (η₀ N u i))) 2 P)
    (h_mean : ∀ N u i, ∫ ω, (Y N ω u i - b' (θ (η₀ N u i))) ∂P = 0)
    (h_uncorr : ∀ N (u₁ : Fin m) (i₁ : Fin (n N u₁)) (u₂ : Fin m) (i₂ : Fin (n N u₂)),
      (⟨u₁, i₁⟩ : Sigma fun u ↦ Fin (n N u)) ≠ ⟨u₂, i₂⟩ →
      cov[fun ω ↦ Y N ω u₁ i₁ - b' (θ (η₀ N u₁ i₁)),
        fun ω ↦ Y N ω u₂ i₂ - b' (θ (η₀ N u₂ i₂)); P] = 0)
    (h_var : ∀ N u i,
      Var[fun ω ↦ Y N ω u i - b' (θ (η₀ N u i)); P] ≤ σ ^ 2)
    (h_design : ∀ N,
      ∑ u : Fin m, ∑ i : Fin (n N u),
        (θ' (η₀ N u i)) ^ 2 * ‖designRow (X N u) i‖ ^ 2 ≤ C * (totalN n N : ℝ)) :
    ∀ ε > 0, ∃ M > 0, ∀ N : ℕ,
      (P : Measure Ω).real {ω | M * √(totalN n N : ℝ) <
        ‖(blockDesignOp (X N)).adjoint (glmLossGrad b' θ θ' (Y N ω) (η₀ N))‖} < ε := by
  intro ε hε
  let M : ℝ := √((σ ^ 2 * max C 0 + 1) / ε)
  have hnum_pos : 0 < σ ^ 2 * max C 0 + 1 := by
    have : 0 ≤ σ ^ 2 * max C 0 := mul_nonneg (sq_nonneg σ) (le_max_right C 0)
    linarith
  have hM_pos : 0 < M := Real.sqrt_pos.2 (div_pos hnum_pos hε)
  refine ⟨M, hM_pos, fun N ↦ ?_⟩
  let Z : Ω → BlockVec m p := fun ω ↦
    (blockDesignOp (X N)).adjoint (glmLossGrad b' θ θ' (Y N ω) (η₀ N))
  rcases Nat.eq_zero_or_pos (totalN n N) with hn0 | hn_pos
  · have hn_u0 : ∀ u : Fin m, n N u = 0 := fun u ↦
      Finset.sum_eq_zero_iff.1 hn0 u (Finset.mem_univ u)
    have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ by
      ext u k
      simp only [Z, adjoint_blockDesignOp_apply, PiLp.zero_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 ((hn_u0 u) ▸ i)
    have hemp : {ω | M * √(totalN n N : ℝ) < ‖Z ω‖} = ∅ := by
      ext ω
      simp [hZ0 ω, hn0]
    rw [hemp, measureReal_empty]
    exact hε
  · let res : Fin m → (u : Fin m) → Fin (n N u) → Ω → ℝ := fun _ u i ω ↦
      Y N ω u i - b' (θ (η₀ N u i))
    let coeff : (u : Fin m) → Fin p → Fin (n N u) → ℝ := fun u k i ↦
      -X N u i k * θ' (η₀ N u i)
    let S : Fin m → Fin p → Ω → ℝ := fun u k ω ↦
      ∑ i : Fin (n N u), coeff u k i * res u u i ω
    have hZ_coord : ∀ ω (u : Fin m) (k : Fin p), Z ω u k = S u k ω := by
      intro ω u k
      simp only [Z, S, coeff, res, adjoint_blockDesignOp_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        glmLossGrad_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hZ_sq : ∀ ω, ‖Z ω‖ ^ 2 = ∑ u : Fin m, ∑ k : Fin p, S u k ω ^ 2 := by
      intro ω
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, hZ_coord ω u k]
    have hS_memLp : ∀ u k, MemLp (S u k) 2 P := fun u k ↦
      memLp_finsetSum Finset.univ fun i _ ↦ (h_memLp N u i).const_mul (coeff u k i)
    have hS_mean : ∀ u k, ∫ ω, S u k ω ∂P = 0 := fun u k ↦ by
      have hint : ∀ i ∈ (Finset.univ : Finset (Fin (n N u))),
          Integrable (fun ω ↦ coeff u k i * res u u i ω) P := fun i _ ↦
        ((h_memLp N u i).const_mul (coeff u k i)).integrable one_le_two
      simp_rw [S]
      rw [integral_finsetSum Finset.univ hint]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_const_mul, h_mean N u i, mul_zero]
    have hS_sq_int : ∀ u k, ∫ ω, S u k ω ^ 2 ∂P ≤
        ∑ i : Fin (n N u), coeff u k i ^ 2 * σ ^ 2 := by
      intro u k
      have hvar_eq : ∫ ω, S u k ω ^ 2 ∂P = Var[S u k; P] := by
        rw [variance_eq_sub (hS_memLp u k), hS_mean u k]
        simp [Pi.pow_apply]
      rw [hvar_eq]
      have hvar_sum : Var[S u k; P] = ∑ i : Fin (n N u), ∑ j : Fin (n N u),
          cov[fun ω ↦ coeff u k i * res u u i ω, fun ω ↦ coeff u k j * res u u j ω; P] := by
        change Var[fun ω ↦ ∑ i : Fin (n N u), coeff u k i * res u u i ω; P] = _
        exact variance_fun_sum fun i ↦ (h_memLp N u i).const_mul (coeff u k i)
      rw [hvar_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_self (h_meas N u i).aemeasurable]
        have hmul : coeff u k i * (coeff u k i * Var[res u u i; P]) =
            coeff u k i ^ 2 * Var[res u u i; P] := by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_left (h_var N u i) (sq_nonneg _)
      · intro j _ hji
        rw [covariance_const_mul_left, covariance_const_mul_right]
        have hne : (⟨u, i⟩ : Sigma fun v ↦ Fin (n N v)) ≠ ⟨u, j⟩ := fun h ↦
          hji (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm
        rw [h_uncorr N u i u j hne, mul_zero, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
      have heq : (fun ω ↦ ‖Z ω‖ ^ 2) = fun ω ↦ ∑ u : Fin m, ∑ k : Fin p, S u k ω ^ 2 :=
        funext hZ_sq
      rw [heq]
      exact integrable_finsetSum Finset.univ fun u _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hS_memLp u k).integrable_sq
    have hEZ_le : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ σ ^ 2 * C * (totalN n N : ℝ) := by
      have heq : (fun ω ↦ ‖Z ω‖ ^ 2) =
          fun ω ↦ ∑ u : Fin m, (fun ω' ↦ ∑ k : Fin p, S u k ω' ^ 2) ω :=
        funext hZ_sq
      rw [heq, integral_finsetSum Finset.univ fun u _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hS_memLp u k).integrable_sq]
      calc ∑ u : Fin m, ∫ ω, (∑ k : Fin p, S u k ω ^ 2) ∂P
          = ∑ u : Fin m, ∑ k : Fin p, ∫ ω, S u k ω ^ 2 ∂P :=
            Finset.sum_congr rfl fun u _ ↦
              integral_finsetSum Finset.univ fun k _ ↦ (hS_memLp u k).integrable_sq
        _ ≤ ∑ u : Fin m, ∑ k : Fin p, ∑ i : Fin (n N u), coeff u k i ^ 2 * σ ^ 2 :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun k _ ↦ hS_sq_int u k
        _ = σ ^ 2 * ∑ u : Fin m, ∑ i : Fin (n N u),
              (θ' (η₀ N u i)) ^ 2 * ‖designRow (X N u) i‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_sq_designRow, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [coeff]
            ring
        _ ≤ σ ^ 2 * (C * (totalN n N : ℝ)) :=
            mul_le_mul_of_nonneg_left (h_design N) (sq_nonneg σ)
        _ = σ ^ 2 * C * (totalN n N : ℝ) := by ring
    let thresh : ℝ := M ^ 2 * (totalN n N : ℝ)
    have hn_cast_pos : (0 : ℝ) < totalN n N := Nat.cast_pos.2 hn_pos
    have hthresh_pos : 0 < thresh := mul_pos (sq_pos_of_pos hM_pos) hn_cast_pos
    have hsub : {ω | M * √(totalN n N : ℝ) < ‖Z ω‖} ⊆ {ω | thresh ≤ ‖Z ω‖ ^ 2} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      have hsq : (M * √(totalN n N : ℝ)) ^ 2 ≤ ‖Z ω‖ ^ 2 := by
        nlinarith [norm_nonneg (Z ω), mul_nonneg hM_pos.le (Real.sqrt_nonneg (totalN n N : ℝ))]
      calc thresh = M ^ 2 * (√(totalN n N : ℝ)) ^ 2 := by
            dsimp [thresh]; rw [Real.sq_sqrt hn_cast_pos.le]
        _ = (M * √(totalN n N : ℝ)) ^ 2 := by ring
        _ ≤ ‖Z ω‖ ^ 2 := hsq
    have hmarkov : thresh * (P : Measure Ω).real {ω | thresh ≤ ‖Z ω‖ ^ 2} ≤
        ∫ ω, ‖Z ω‖ ^ 2 ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hZ_int thresh
    have hprob_le : (P : Measure Ω).real {ω | M * √(totalN n N : ℝ) < ‖Z ω‖} ≤
        (σ ^ 2 * C) / M ^ 2 := by
      have h1 : thresh * (P : Measure Ω).real {ω | M * √(totalN n N : ℝ) < ‖Z ω‖} ≤
          σ ^ 2 * C * (totalN n N : ℝ) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hthresh_pos.le).trans
          (hmarkov.trans hEZ_le)
      rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
      have h2 : (P : Measure Ω).real {ω | M * √(totalN n N : ℝ) < ‖Z ω‖} * M ^ 2 *
          (totalN n N : ℝ) ≤ (σ ^ 2 * C) * (totalN n N : ℝ) := by
        calc (P : Measure Ω).real {ω | M * √(totalN n N : ℝ) < ‖Z ω‖} * M ^ 2 *
              (totalN n N : ℝ)
            = thresh * (P : Measure Ω).real {ω | M * √(totalN n N : ℝ) < ‖Z ω‖} := by
              dsimp [thresh]; ring
          _ ≤ σ ^ 2 * C * (totalN n N : ℝ) := h1
      exact le_of_mul_le_mul_right h2 hn_cast_pos
    have hM_sq : M ^ 2 = (σ ^ 2 * max C 0 + 1) / ε := by
      dsimp [M]; exact Real.sq_sqrt (div_pos hnum_pos hε).le
    have hstrict : (σ ^ 2 * C) / M ^ 2 < ε := by
      rw [hM_sq, div_div_eq_mul_div, div_lt_iff₀ hnum_pos]
      have hC_le : σ ^ 2 * C ≤ σ ^ 2 * max C 0 :=
        mul_le_mul_of_nonneg_left (le_max_left C 0) (sq_nonneg σ)
      nlinarith
    exact hprob_le.trans_lt hstrict

/-- Under the GLM score assumptions together with uniform Hessian regularity bounds for
deterministic designs `X N` and Hessians `H N`, the Hessian-projected GLM score has norm
`O_P(√(totalN n N))`. -/
theorem tendsto_prob_glm_projected_score_bound {m s p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (n : ℕ → Fin m → ℕ)
    (sizes : Fin s → ℕ)
    {b' θ θ' : ℝ → ℝ} {σ C c₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂)
    (hn_pos : ∀ N, 0 < totalN n N)
    (X : ∀ N : ℕ, ∀ u : Fin m, Matrix (Fin (n N u)) (Fin p) ℝ)
    (Y : ∀ N : ℕ, Ω → RespVec (n N))
    (η₀ : ∀ N : ℕ, RespVec (n N))
    (H : ∀ N : ℕ, RespVec (n N) →ₗ[ℝ] RespVec (n N))
    (hH_symm : ∀ N, (H N).IsSymmetric)
    (hH_pd : ∀ N (γ : BlockVec s p),
      c₁ * (totalN n N : ℝ) * ‖γ‖ ^ 2 ≤
        ⟪blockDesignOp (X N) (collapseOp sizes γ),
          H N (blockDesignOp (X N) (collapseOp sizes γ))⟫_ℝ)
    (hH_ub : ∀ N,
      ‖((blockDesignOp (X N)).adjoint ∘ₗ H N ∘ₗ blockDesignOp (X N)).toContinuousLinearMap‖ ≤
        C₂ * (totalN n N : ℝ))
    (h_meas : ∀ N u i, Measurable (fun ω ↦ Y N ω u i - b' (θ (η₀ N u i))))
    (h_memLp : ∀ N u i, MemLp (fun ω ↦ Y N ω u i - b' (θ (η₀ N u i))) 2 P)
    (h_mean : ∀ N u i, ∫ ω, (Y N ω u i - b' (θ (η₀ N u i))) ∂P = 0)
    (h_uncorr : ∀ N (u₁ : Fin m) (i₁ : Fin (n N u₁)) (u₂ : Fin m) (i₂ : Fin (n N u₂)),
      (⟨u₁, i₁⟩ : Sigma fun u ↦ Fin (n N u)) ≠ ⟨u₂, i₂⟩ →
      cov[fun ω ↦ Y N ω u₁ i₁ - b' (θ (η₀ N u₁ i₁)),
        fun ω ↦ Y N ω u₂ i₂ - b' (θ (η₀ N u₂ i₂)); P] = 0)
    (h_var : ∀ N u i,
      Var[fun ω ↦ Y N ω u i - b' (θ (η₀ N u i)); P] ≤ σ ^ 2)
    (h_design : ∀ N,
      ∑ u : Fin m, ∑ i : Fin (n N u),
        (θ' (η₀ N u i)) ^ 2 * ‖designRow (X N u) i‖ ^ 2 ≤ C * (totalN n N : ℝ)) :
    ∀ ε > 0, ∃ M > 0, ∀ N : ℕ,
      (P : Measure Ω).real {ω | M * √(totalN n N : ℝ) <
        ‖(LinearMap.id (R := ℝ) (M := BlockVec m p) - hessianProjOp sizes (X N) (H N))
          ((blockDesignOp (X N)).adjoint (glmLossGrad b' θ θ' (Y N ω) (η₀ N)))‖} < ε := by
  let A := collapseOp (m := m) (p := p) sizes
  let K : ℝ := C₂ * ‖A.toContinuousLinearMap‖ * ‖A.adjoint.toContinuousLinearMap‖ / c₁ + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ C₂ * ‖A.toContinuousLinearMap‖ * ‖A.adjoint.toContinuousLinearMap‖ / c₁ :=
      div_nonneg (mul_nonneg (mul_nonneg hC₂ (norm_nonneg _)) (norm_nonneg _)) hc₁.le
    linarith
  have hbase :=
    tendsto_prob_glm_score_bound P n X Y η₀ h_meas h_memLp h_mean h_uncorr h_var h_design
  intro ε hε
  obtain ⟨M₀, hM₀, hbound⟩ := hbase ε hε
  refine ⟨K * M₀, mul_pos hK_pos hM₀, fun N ↦ ?_⟩
  have hsub : {ω | (K * M₀) * √(totalN n N : ℝ) <
        ‖(LinearMap.id (R := ℝ) (M := BlockVec m p) -
            hessianProjOp (m := m) (p := p) sizes (X N) (H N))
          ((blockDesignOp (X N)).adjoint (glmLossGrad b' θ θ' (Y N ω) (η₀ N)))‖} ⊆
      {ω | M₀ * √(totalN n N : ℝ) <
        ‖(blockDesignOp (X N)).adjoint (glmLossGrad b' θ θ' (Y N ω) (η₀ N))‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    let z := (blockDesignOp (X N)).adjoint (glmLossGrad b' θ θ' (Y N ω) (η₀ N))
    have hω' : (K * M₀) * √(totalN n N : ℝ) < ‖z - hessianProjOp sizes (X N) (H N) z‖ := hω
    have hproj : ‖z - hessianProjOp sizes (X N) (H N) z‖ ≤ K * ‖z‖ :=
      norm_sub_hessianProjOp_le sizes (X N) (hH_symm N) hc₁ hC₂ (hn_pos N)
        (hH_pd N) (hH_ub N) z
    have hlt : K * (M₀ * √(totalN n N : ℝ)) < K * ‖z‖ := by
      calc K * (M₀ * √(totalN n N : ℝ)) = (K * M₀) * √(totalN n N : ℝ) := by ring
        _ < ‖z - hessianProjOp sizes (X N) (H N) z‖ := hω'
        _ ≤ K * ‖z‖ := hproj
    exact lt_of_mul_lt_mul_left hlt hK_pos.le
  exact (measureReal_mono hsub).trans_lt (hbound N)

end GLMSpecialization

/-! ### 3. Adaptive PVF-LASSO and Adaptive GPVF-LASSO -/

section AdaptivePVF

/-- Adaptive pairwise fusion weights `w_{u, v} = ‖βInit_u - βInit_v‖^{-γ}`. -/
noncomputable def adaptivePairWeights {m p : ℕ} (βInit : BlockVec m p) (γ : ℝ) :
    Fin m → Fin m → ℝ :=
  fun u v ↦ ‖βInit u - βInit v‖ ^ (-γ)

theorem adaptivePairWeights_def {m p : ℕ} (βInit : BlockVec m p) (γ : ℝ) :
    adaptivePairWeights βInit γ = fun u v ↦ ‖βInit u - βInit v‖ ^ (-γ) := by rfl

@[simp, grind =] theorem adaptivePairWeights_apply {m p : ℕ} (βInit : BlockVec m p) (γ : ℝ)
    (u v : Fin m) : adaptivePairWeights βInit γ u v = ‖βInit u - βInit v‖ ^ (-γ) := by rfl

theorem adaptivePairWeights_nonneg {m p : ℕ} (βInit : BlockVec m p) (γ : ℝ) (u v : Fin m) :
    0 ≤ adaptivePairWeights βInit γ u v :=
  Real.rpow_nonneg (norm_nonneg _) (-γ)

theorem adaptivePairWeights_pos {m p : ℕ} {βInit : BlockVec m p} {u v : Fin m}
    (hne : βInit u ≠ βInit v) (γ : ℝ) :
    0 < adaptivePairWeights βInit γ u v :=
  Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) (-γ)

theorem adaptivePairWeights_symm {m p : ℕ} (βInit : BlockVec m p) (γ : ℝ) (u v : Fin m) :
    adaptivePairWeights βInit γ u v = adaptivePairWeights βInit γ v u := by
  simp only [adaptivePairWeights_apply, norm_sub_rev]

/-- Adaptive PVF-LASSO linear regression objective using initial estimator `βOls`. -/
noncomputable def adaptivePvfLinearObj {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (βOls : BlockVec m p) (l γ : ℝ) : BlockVec m p → ℝ :=
  pvfLinearObj X Y (fun _ ↦ 1) (fun u v ↦ l * adaptivePairWeights βOls γ u v)

theorem adaptivePvfLinearObj_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (βOls : BlockVec m p) (l γ : ℝ) :
    adaptivePvfLinearObj X Y βOls l γ =
      pvfLinearObj X Y (fun _ ↦ 1) (fun u v ↦ l * adaptivePairWeights βOls γ u v) := by rfl

/-- Adaptive GPVF-LASSO general regression objective using unpenalized estimator `βUnp`. -/
noncomputable def adaptiveGpvfObj {m p : ℕ} {n : Fin m → ℕ} (ρ : RespVec n → RespVec n → ℝ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (βUnp : BlockVec m p) (l γ : ℝ) : BlockVec m p → ℝ :=
  gpvfObj ρ X Y (fun u v ↦ l * adaptivePairWeights βUnp γ u v)

theorem adaptiveGpvfObj_def {m p : ℕ} {n : Fin m → ℕ} (ρ : RespVec n → RespVec n → ℝ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (βUnp : BlockVec m p) (l γ : ℝ) :
    adaptiveGpvfObj ρ X Y βUnp l γ =
      gpvfObj ρ X Y (fun u v ↦ l * adaptivePairWeights βUnp γ u v) := by rfl

/-- Global convexity of `adaptivePvfLinearObj X Y βOls l γ` when `0 ≤ l`. -/
theorem convexOn_adaptivePvfLinearObj {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (βOls : BlockVec m p) {l : ℝ} (hl : 0 ≤ l) (γ : ℝ) :
    ConvexOn ℝ Set.univ (adaptivePvfLinearObj X Y βOls l γ) :=
  convexOn_pvfLinearObj X Y (fun _ ↦ zero_le_one)
    (fun i j _ ↦ mul_nonneg hl (adaptivePairWeights_nonneg βOls γ i j))

/-- Global convexity of `adaptiveGpvfObj ρ X Y βUnp l γ` when `ρ Y` is convex and `0 ≤ l`. -/
theorem convexOn_adaptiveGpvfObj {m p : ℕ} {n : Fin m → ℕ} {ρ : RespVec n → RespVec n → ℝ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (hρ : ConvexOn ℝ Set.univ (fun η ↦ ρ Y η))
    (βUnp : BlockVec m p) {l : ℝ} (hl : 0 ≤ l) (γ : ℝ) :
    ConvexOn ℝ Set.univ (adaptiveGpvfObj ρ X Y βUnp l γ) :=
  convexOn_gpvfObj X Y hρ (fun i j _ ↦ mul_nonneg hl (adaptivePairWeights_nonneg βUnp γ i j))

end AdaptivePVF

/-! ### 4. Simulation, Spotify empirical model, and non-vacuity witnesses -/

section EmpiricalModelsAndWitnesses

/-- Distinct group regression vectors `(γ₁, γ₂, γ₃)` in the 6-category simulation model. -/
noncomputable def simDistinctGamma : BlockVec 3 3 :=
  WithLp.toLp 2 ![
    WithLp.toLp 2 ![(1 : ℝ), (1.3 : ℝ), (-1.3 : ℝ)],
    WithLp.toLp 2 ![(0.5 : ℝ), (-0.5 : ℝ), (0.5 : ℝ)],
    WithLp.toLp 2 ![(-1.5 : ℝ), (-0.8 : ℝ), (0.8 : ℝ)]
  ]

theorem simDistinctGamma_def :
    simDistinctGamma = WithLp.toLp 2 ![
      WithLp.toLp 2 ![(1 : ℝ), (1.3 : ℝ), (-1.3 : ℝ)],
      WithLp.toLp 2 ![(0.5 : ℝ), (-0.5 : ℝ), (0.5 : ℝ)],
      WithLp.toLp 2 ![(-1.5 : ℝ), (-0.8 : ℝ), (0.8 : ℝ)]
    ] := by rfl

/-- True 6-category regression parameter `β₀ = A γ₀` with three collapsed pairs of size `2`. -/
noncomputable def simTrueBeta : BlockVec 6 3 :=
  collapseOp ![2, 2, 2] simDistinctGamma

theorem simTrueBeta_def : simTrueBeta = collapseOp ![2, 2, 2] simDistinctGamma := by rfl

/-- The group-size vector `![2, 2, 2]` forms a valid contiguous partition of `6` into `3`
non-singleton groups. -/
theorem sim_partition_valid : IsContiguousPartition (m := 6) 3 ![2, 2, 2] := by
  rw [isContiguousPartition_def]
  exact ⟨fun u ↦ by fin_cases u <;> decide, by decide, by decide, fun u ↦ by fin_cases u <;> decide⟩

/-- The three distinct group vectors in `simDistinctGamma` are pairwise distinct. -/
theorem simDistinctGamma_pairwise :
    Pairwise (fun k r ↦ simDistinctGamma k ≠ simDistinctGamma r) := by
  intro k r hkr heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  fin_cases k <;> fin_cases r
  · exact hkr rfl
  · norm_num [simDistinctGamma] at h0
  · norm_num [simDistinctGamma] at h0
  · norm_num [simDistinctGamma] at h0
  · exact hkr rfl
  · norm_num [simDistinctGamma] at h0
  · norm_num [simDistinctGamma] at h0
  · norm_num [simDistinctGamma] at h0
  · exact hkr rfl

private lemma simTrueBeta_eq_group (i : Fin 6) (u : Fin 3) (hi : i ∈ groupMembers ![2, 2, 2] u) :
    simTrueBeta i = simDistinctGamma u := by
  rw [simTrueBeta_def, collapseOp_def, Finset.sum_eq_single u]
  · rw [ite_eq_left hi]
  · intro v _ hvu
    have hnot : i ∉ groupMembers ![2, 2, 2] v :=
      Finset.disjoint_left.1 (disjoint_groupMembers (m := 6) ![2, 2, 2] hvu.symm) hi
    simp [hnot]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

theorem simTrueBeta_zero_eq_simDistinctGamma_zero : simTrueBeta 0 = simDistinctGamma 0 :=
  simTrueBeta_eq_group 0 0 (by decide)

theorem simTrueBeta_one_eq_simDistinctGamma_zero : simTrueBeta 1 = simDistinctGamma 0 :=
  simTrueBeta_eq_group 1 0 (by decide)

theorem simTrueBeta_two_eq_simDistinctGamma_one : simTrueBeta 2 = simDistinctGamma 1 :=
  simTrueBeta_eq_group 2 1 (by decide)

theorem simTrueBeta_three_eq_simDistinctGamma_one : simTrueBeta 3 = simDistinctGamma 1 :=
  simTrueBeta_eq_group 3 1 (by decide)

theorem simTrueBeta_four_eq_simDistinctGamma_two : simTrueBeta 4 = simDistinctGamma 2 :=
  simTrueBeta_eq_group 4 2 (by decide)

theorem simTrueBeta_five_eq_simDistinctGamma_two : simTrueBeta 5 = simDistinctGamma 2 :=
  simTrueBeta_eq_group 5 2 (by decide)

theorem simTrueBeta_zero_eq_one : simTrueBeta 0 = simTrueBeta 1 :=
  simTrueBeta_zero_eq_simDistinctGamma_zero.trans
    simTrueBeta_one_eq_simDistinctGamma_zero.symm

theorem simTrueBeta_two_eq_three : simTrueBeta 2 = simTrueBeta 3 :=
  simTrueBeta_two_eq_simDistinctGamma_one.trans
    simTrueBeta_three_eq_simDistinctGamma_one.symm

theorem simTrueBeta_four_eq_five : simTrueBeta 4 = simTrueBeta 5 :=
  simTrueBeta_four_eq_simDistinctGamma_two.trans
    simTrueBeta_five_eq_simDistinctGamma_two.symm

theorem simTrueBeta_zero_ne_two : simTrueBeta 0 ≠ simTrueBeta 2 := by
  rw [simTrueBeta_zero_eq_simDistinctGamma_zero, simTrueBeta_two_eq_simDistinctGamma_one]
  exact simDistinctGamma_pairwise (by decide)

theorem simTrueBeta_zero_ne_four : simTrueBeta 0 ≠ simTrueBeta 4 := by
  rw [simTrueBeta_zero_eq_simDistinctGamma_zero, simTrueBeta_four_eq_simDistinctGamma_two]
  exact simDistinctGamma_pairwise (by decide)

theorem simTrueBeta_two_ne_four : simTrueBeta 2 ≠ simTrueBeta 4 := by
  rw [simTrueBeta_two_eq_simDistinctGamma_one, simTrueBeta_four_eq_simDistinctGamma_two]
  exact simDistinctGamma_pairwise (by decide)

/-- Complete characterization of equal category pairs in `simTrueBeta`. -/
theorem simTrueBeta_eq_iff (i j : Fin 6) (hij : i < j) :
    simTrueBeta i = simTrueBeta j ↔ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5) := by
  let grpOf : Fin 6 → Fin 3
    | 0 | 1 => 0
    | 2 | 3 => 1
    | 4 | 5 => 2
  have hgrp : ∀ k : Fin 6, simTrueBeta k = simDistinctGamma (grpOf k) := fun k ↦ by
    fin_cases k
    · exact simTrueBeta_zero_eq_simDistinctGamma_zero
    · exact simTrueBeta_one_eq_simDistinctGamma_zero
    · exact simTrueBeta_two_eq_simDistinctGamma_one
    · exact simTrueBeta_three_eq_simDistinctGamma_one
    · exact simTrueBeta_four_eq_simDistinctGamma_two
    · exact simTrueBeta_five_eq_simDistinctGamma_two
  rw [hgrp i, hgrp j]
  have hinj : Function.Injective (fun u : Fin 3 ↦ simDistinctGamma u) :=
    fun u v huv ↦ by_contra fun hne ↦ simDistinctGamma_pairwise hne huv
  rw [hinj.eq_iff]
  revert hij
  fin_cases i <;> fin_cases j <;> decide

/-- Inverse subgenre sample-size weights `w_u = n_u⁻¹` for the 9-subgenre Spotify model. -/
noncomputable def spotifyCategoryWeights (n : Fin 9 → ℕ) : Fin 9 → ℝ :=
  fun u ↦ (n u : ℝ)⁻¹

theorem spotifyCategoryWeights_def (n : Fin 9 → ℕ) :
    spotifyCategoryWeights n = fun u ↦ (n u : ℝ)⁻¹ := by rfl

@[simp, grind =] theorem spotifyCategoryWeights_apply (n : Fin 9 → ℕ) (u : Fin 9) :
    spotifyCategoryWeights n u = (n u : ℝ)⁻¹ := by rfl

theorem spotifyCategoryWeights_nonneg (n : Fin 9 → ℕ) (u : Fin 9) :
    0 ≤ spotifyCategoryWeights n u :=
  inv_nonneg.2 (Nat.cast_nonneg (n u))

theorem spotifyCategoryWeights_pos {n : Fin 9 → ℕ} (hn : ∀ u, 0 < n u) (u : Fin 9) :
    0 < spotifyCategoryWeights n u :=
  inv_pos.2 (Nat.cast_pos.2 (hn u))

/-- Weighted PVF-LASSO objective for the Spotify dataset (`9` subgenres, `6` audio features). -/
noncomputable def spotifyPvfObj {n : Fin 9 → ℕ}
    (X : ∀ u : Fin 9, Matrix (Fin (n u)) (Fin 6) ℝ) (Y : RespVec n) (l : ℝ) :
    BlockVec 9 6 → ℝ :=
  weightedPvfObj X Y (spotifyCategoryWeights n) l

theorem spotifyPvfObj_def {n : Fin 9 → ℕ}
    (X : ∀ u : Fin 9, Matrix (Fin (n u)) (Fin 6) ℝ) (Y : RespVec n) (l : ℝ) :
    spotifyPvfObj X Y l = weightedPvfObj X Y (spotifyCategoryWeights n) l := by rfl

/-- Global convexity of the Spotify weighted PVF-LASSO objective when `0 ≤ l`. -/
theorem convexOn_spotifyPvfObj {n : Fin 9 → ℕ}
    (X : ∀ u : Fin 9, Matrix (Fin (n u)) (Fin 6) ℝ) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l) :
    ConvexOn ℝ Set.univ (spotifyPvfObj X Y l) := by
  have heq : weightedPvfObj X Y (spotifyCategoryWeights n) l =
      pvfLinearObj X Y (spotifyCategoryWeights n) (fun _ _ ↦ l) :=
    funext fun β ↦ weightedPvfObj_def X Y (spotifyCategoryWeights n) l β
  rw [spotifyPvfObj_def, heq]
  exact convexOn_pvfLinearObj X Y (spotifyCategoryWeights_nonneg n) (fun _ _ _ ↦ hl)

/-- Non-vacuity benchmark witness for logistic regression GLM loss: the logistic cumulant
`b(x) = log(1 + exp(x))` with canonical link `θ = id` satisfies global convexity of `glmLoss`
and exact gradient differentiation. -/
theorem glm_logistic_benchmark_witness {m : ℕ} {n : Fin m → ℕ}
    (Y η : RespVec n) :
    let b : ℝ → ℝ := fun x ↦ Real.log (1 + Real.exp x)
    let b' : ℝ → ℝ := fun x ↦ Real.exp x / (1 + Real.exp x)
    ConvexOn ℝ Set.univ (glmLoss b id Y) ∧
      HasGradientAt (glmLoss b id Y) (glmLossGrad b' id (fun _ ↦ 1) Y η) η := by
  intro b b'
  have hb_deriv : ∀ x, HasDerivAt b (b' x) x := fun x ↦
    ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)
  have hb'_deriv : ∀ x, HasDerivAt b' (Real.exp x / (1 + Real.exp x) ^ 2) x := fun x ↦ by
    have hpos : 1 + Real.exp x ≠ 0 := by positivity
    convert (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add 1) hpos using 1
    ring
  have hb_conv : ConvexOn ℝ Set.univ b :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun x _ ↦ (hb_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hb_deriv x).hasDerivWithinAt) (fun x _ ↦ (hb'_deriv x).hasDerivWithinAt)
      (fun x _ ↦ by positivity)
  exact ⟨convexOn_glmLoss_canonical hb_conv Y, hasGradientAt_glmLoss_canonical hb_deriv Y η⟩

/-- Non-vacuity benchmark witness for `deterministic_gpvf_recovery` on a concrete 3-category,
2-group, `p = 2` Gaussian-GLM regression model with partition `![2, 1]`, identity block designs,
true group vectors `(4 e₀, -4 e₀)`, and exact KKT solution `(3 e₀, -2 e₀)`. -/
theorem deterministic_gpvf_recovery_benchmark_witness :
    let sizes : Fin 2 → ℕ := ![2, 1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let γ₀ : BlockVec 2 2 := WithLp.toLp 2 ![4 • e₀, (-4 : ℝ) • e₀]
    let β₀ : BlockVec 3 2 := collapseOp sizes γ₀
    let X : ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Y : RespVec (fun _ : Fin 3 ↦ 2) := blockDesignOp X β₀
    let ρ := glmLoss (n := fun _ : Fin 3 ↦ 2) (fun x ↦ x ^ 2 / 2) id
    let γHat : BlockVec 2 2 := WithLp.toLp 2 ![3 • e₀, (-2 : ℝ) • e₀]
    let βHat : BlockVec 3 2 := collapseOp sizes γHat
    IsContiguousPartition (m := 3) 1 sizes ∧
      IsMinOn (gpvfObj ρ X Y (fun _ _ ↦ 1)) Set.univ βHat ∧
      βHat = collapseOp sizes γHat ∧
      ∀ i j : Fin 3, i < j → (βHat i = βHat j ↔ β₀ i = β₀ j) := by
  intro sizes e₀ γ₀ β₀ X Y ρ γHat βHat
  have hpart : IsContiguousPartition (m := 3) 1 sizes := by
    rw [isContiguousPartition_def]
    exact ⟨fun u ↦ by fin_cases u <;> decide, by decide, by decide,
      fun u ↦ by fin_cases u <;> decide⟩
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hγ₀ : Pairwise (fun k r ↦ γ₀ k ≠ γ₀ r) := by
    intro k r hkr heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    fin_cases k <;> fin_cases r <;> first | exact hkr rfl | norm_num [γ₀, e₀] at h0
  have hγHat : Pairwise (fun k r ↦ γHat k ≠ γHat r) := by
    intro k r hkr heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    fin_cases k <;> fin_cases r <;> first | exact hkr rfl | norm_num [γHat, e₀] at h0
  have hb_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦ by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    ring
  have hb_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2 / 2) :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun x _ ↦ (hb_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hb_deriv x).hasDerivWithinAt)
      (fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt)
      (fun _ _ ↦ zero_le_one)
  have hρ_conv : ConvexOn ℝ Set.univ (ρ Y) := convexOn_glmLoss_canonical hb_conv Y
  have hX_id : ∀ β : BlockVec 3 2, blockDesignOp X β = β := fun β ↦ by
    ext u i; simp [X]
  have hX_adj_id : ∀ y : RespVec (fun _ : Fin 3 ↦ 2), (blockDesignOp X).adjoint y = y := fun y ↦ by
    ext u i; simp [X]
  let gη : RespVec (fun _ : Fin 3 ↦ 2) := glmLossGrad id id (fun _ ↦ 1) Y βHat
  have hgη : HasGradientAt (fun η ↦ ρ Y η) gη (blockDesignOp X (collapseOp sizes γHat)) := by
    rw [hX_id]
    exact hasGradientAt_glmLoss_canonical hb_deriv Y βHat
  have hcol : ∀ (γ : BlockVec 2 2) (i : Fin 3) (u : Fin 2),
      i ∈ groupMembers sizes u → collapseOp sizes γ i = γ u := by
    intro γ i u hi
    rw [collapseOp_def, Finset.sum_eq_single u]
    · rw [ite_eq_left hi]
    · intro v _ hvu
      have hnot : i ∉ groupMembers sizes v :=
        Finset.disjoint_left.1 (disjoint_groupMembers (m := 3) sizes hvu.symm) hi
      simp [hnot]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  have hβ₀_coord : β₀ 0 = 4 • e₀ ∧ β₀ 1 = 4 • e₀ ∧ β₀ 2 = (-4 : ℝ) • e₀ :=
    ⟨hcol γ₀ 0 0 (by decide), hcol γ₀ 1 0 (by decide), hcol γ₀ 2 1 (by decide)⟩
  have hβHat_coord : βHat 0 = 3 • e₀ ∧ βHat 1 = 3 • e₀ ∧ βHat 2 = (-2 : ℝ) • e₀ :=
    ⟨hcol γHat 0 0 (by decide), hcol γHat 1 0 (by decide), hcol γHat 2 1 (by decide)⟩
  have hbetw : betweenSubgrad (m := 3) sizes γHat =
      blockEmbed (m := 3) 0 e₀ + blockEmbed (m := 3) 1 e₀ - (2 : ℝ) • blockEmbed (m := 3) 2 e₀ := by
    rw [betweenSubgrad_def]
    have hact : activePairs (m := 3) sizes = {(0, 2), (1, 2)} := by decide
    rw [hact, Finset.sum_pair (by decide)]
    have hdiff02 : collapseOp (m := 3) sizes γHat 0 - collapseOp (m := 3) sizes γHat 2 =
        (5 : ℝ) • e₀ := by
      change βHat 0 - βHat 2 = (5 : ℝ) • e₀
      rw [hβHat_coord.1, hβHat_coord.2.2]; module
    have hdiff12 : collapseOp (m := 3) sizes γHat 1 - collapseOp (m := 3) sizes γHat 2 =
        (5 : ℝ) • e₀ := by
      change βHat 1 - βHat 2 = (5 : ℝ) • e₀
      rw [hβHat_coord.2.1, hβHat_coord.2.2]; module
    have hunit : ‖(5 : ℝ) • e₀‖⁻¹ • ((5 : ℝ) • e₀) = e₀ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one, smul_smul,
        inv_mul_cancel₀ (by norm_num), one_smul]
    rw [hdiff02, hdiff12, hunit]
    module
  have hsub0 : -(1 / (1 : ℝ)) • ((blockDesignOp X).adjoint gη) - betweenSubgrad sizes γHat = 0 := by
    rw [hX_adj_id, hbetw]
    ext u i
    fin_cases u <;>
      simp [gη, Y, hX_id, hβ₀_coord, hβHat_coord, blockEmbed_apply_self, blockEmbed_apply_of_ne] <;>
      ring
  have h_res : -(1 / (1 : ℝ)) • ((blockDesignOp X).adjoint gη) - betweenSubgrad sizes γHat ∈
      sameGroupSubdiffSum sizes := by
    rw [hsub0]
    exact zero_mem_sameGroupSubdiffSum sizes
  have h_stat : -(collapseOp (m := 3) sizes).adjoint ((blockDesignOp X).adjoint gη) =
      (1 : ℝ) • (collapseOp (m := 3) sizes).adjoint (betweenSubgrad (m := 3) sizes γHat) := by
    have heq : -((blockDesignOp X).adjoint gη) = betweenSubgrad (m := 3) sizes γHat := by
      simpa using sub_eq_zero.1 hsub0
    rw [← map_neg, heq, one_smul]
  have hmin : IsMinOn (gpvfObj ρ X Y (fun _ _ ↦ 1)) Set.univ βHat := by
    rw [isMinOn_gpvfObj_iff X Y hρ_conv (fun _ _ _ ↦ zero_le_one) hgη]
    exact mem_subdifferential_pairPenalty_of_kkt sizes hpart.sum_eq zero_lt_one hγHat
      (by simpa [smul_neg] using h_res)
  have huniq : ∀ β', IsMinOn (gpvfObj ρ X Y (fun _ _ ↦ 1)) Set.univ β' → β' = βHat := by
    intro β' hmin'
    have hle1 : gpvfObj ρ X Y (fun _ _ ↦ 1) β' ≤ gpvfObj ρ X Y (fun _ _ ↦ 1) βHat :=
      hmin' (Set.mem_univ βHat)
    have hle2 : gpvfObj ρ X Y (fun _ _ ↦ 1) βHat ≤ gpvfObj ρ X Y (fun _ _ ↦ 1) β' :=
      hmin (Set.mem_univ β')
    have hmid : gpvfObj ρ X Y (fun _ _ ↦ 1) ((1 / 2 : ℝ) • β' + (1 / 2 : ℝ) • βHat) ≥
        gpvfObj ρ X Y (fun _ _ ↦ 1) βHat := hmin (Set.mem_univ _)
    have hpen := (convexOn_pairPenalty (m := 3) (p := 2) (fun _ _ _ ↦ zero_le_one)).2
      (Set.mem_univ β') (Set.mem_univ βHat) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hquad : ∀ z : BlockVec 3 2,
        ρ Y (blockDesignOp X z) = (1 / 2 : ℝ) * ‖Y - z‖ ^ 2 - (1 / 2 : ℝ) * ‖Y‖ ^ 2 := by
      intro z
      dsimp only [ρ]
      rw [hX_id, glmLoss_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_neg_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [id_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    simp only [gpvfObj_def, hquad, smul_eq_mul] at hle1 hle2 hmid hpen
    have hpar : ‖Y - ((1 / 2 : ℝ) • β' + (1 / 2 : ℝ) • βHat)‖ ^ 2 +
        (1 / 4 : ℝ) * ‖β' - βHat‖ ^ 2 =
        (1 / 2 : ℝ) * ‖Y - β'‖ ^ 2 + (1 / 2 : ℝ) * ‖Y - βHat‖ ^ 2 := by
      have hid : Y - ((1 / 2 : ℝ) • β' + (1 / 2 : ℝ) • βHat) =
          (1 / 2 : ℝ) • (Y - β') + (1 / 2 : ℝ) • (Y - βHat) := by module
      rw [hid, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm βHat β']
      ring
    have hnorm0 : ‖β' - βHat‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (β' - βHat)])
      (norm_nonneg _)))
  obtain ⟨_, hrec⟩ := deterministic_gpvf_recovery hpart hγ₀ rfl zero_lt_one hρ_conv hmin
    (fun β₁ β₂ h1 h2 ↦ (huniq β₁ h1).trans (huniq β₂ h2).symm)
    hγHat hgη h_res
  exact ⟨hpart, hmin, rfl, hrec⟩

end EmpiricalModelsAndWitnesses

end Papers.arxiv_2511_06542
