module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.MartingalePreliminaries
public import Papers.arxiv_2504_03560.SubspaceProjectionBounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Generic Subspace Asymptotic Normality (`arXiv:2504.03560`)

This module formalizes the subspace Polyak–Juditsky / Duchi–Ruan central limit theorems
(`duchi_subspace_clt_general`, `duchi_subspace_clt`, and `duchi_subspace_clt_iterates`) and the
non-symmetric coercivity counterexample (`exists_nonsymmetric_coercive_not_posSemidef`) for
*Stochastic Optimization with Optimal Importance Sampling* (`arXiv:2504.03560v3`), under standard
Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2504_03560
attribute [local simp] ndaStepSize_zero ndaStepSize_succ ndaStepClock_zero ndaStepClock_succ
  assumptionGenericCLTI_iff assumptionGenericCLTII_iff subspaceRestrictEquiv_apply
  pjPhi_zero pjPhi_succ

/-! ### Subspace Polyak–Juditsky / Duchi–Ruan Central Limit Theorems -/

/-- **General subspace Polyak–Juditsky / Duchi–Ruan CLT**: under `AssumptionGenericCLTI` and
`AssumptionGenericCLTII` for the subspace recursion
`Δ (n + 1) = Δ n - α_{n+1} P H P Δ n - α_{n+1} P (ξ n + ζ n) + ε n` with polynomial step sizes
`α_n = α / n^γ` (`α > 0`, `1/2 < γ < 1`), `(√n)⁻¹ • ∑_{k < n} Δ k` converges in distribution to
`multivariateGaussian 0 (Q† S (Q†)ᵀ)` where `Q†` is the matrix of `(P H P)†`. -/
theorem duchi_subspace_clt_general {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {H S : Matrix (Fin d) (Fin d) ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ : ℝ} (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 1)
    {ξ ζ ε Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hI : AssumptionGenericCLTI 𝒯 H S ℱ P ξ) (hII : AssumptionGenericCLTII 𝒯 P ζ ε Δ)
    (hΔ_mem : ∀ n ω, Δ n ω ∈ 𝒯) (hε_mem : ∀ n ω, ε n ω ∈ 𝒯)
    (hΔ_meas : ∀ n, AEMeasurable (Δ n) P) (hζ_meas : ∀ n, AEMeasurable (ζ n) P)
    (hε_meas : ∀ n, AEMeasurable (ε n) P)
    (hrec : ∀ n ω, Δ (n + 1) ω = Δ n ω - ndaStepSize α γ (n + 1) •
      (𝒯.starProjection (H.toEuclideanLin (𝒯.starProjection (Δ n ω)))) -
      ndaStepSize α γ (n + 1) • 𝒯.starProjection (ξ n ω + ζ n ω) + ε n ω) :
    let Q_pinv := Matrix.toEuclideanLin.symm
      (𝒯.starProjection.toLinearMap ∘ₗ H.toEuclideanLin ∘ₗ
        𝒯.starProjection.toLinearMap).moorePenroseInverse
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, Δ k ω)
      atTop id (fun _ ↦ P)
      (ProbabilityTheory.multivariateGaussian 0 (Q_pinv * S * Q_pinv.transpose)) := by
  intro Q_pinv
  obtain ⟨⟨c, hc, hcoerc⟩, hξ_md, hξ_L2, ⟨C, hξ_cond⟩, hS_psd, hξ_clt⟩ :=
    assumptionGenericCLTI_iff.mp hI
  obtain ⟨hζ_ae, hε_ae, _⟩ := assumptionGenericCLTII_iff.mp hII
  let β := ProbabilityTheory.polyStepSize α 1 γ; let eA := subspaceRestrictEquiv hc hcoerc
  let A_clm := eA.toLinearMap.toContinuousLinearMap
  let A_inv := eA.symm.toLinearMap.toContinuousLinearMap
  have hcoerc_A (w : 𝒯) : c * ‖w‖ ^ 2 ≤ ⟪w, A_clm w⟫ := by
    have h_in : ⟪w, A_clm w⟫ = ⟪(w : EuclideanSpace ℝ (Fin d)), H.toEuclideanLin w⟫ := by
      have hAe : A_clm w = eA w := rfl
      rw [hAe]; dsimp only [eA]
      rw [subspaceRestrictEquiv_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [h_in, ← Submodule.norm_coe]; exact hcoerc w w.2
  obtain ⟨⟨M, hM_nn, hM⟩, hsum_phi, hW_cesaro⟩ := pj_weights_bound_and_cesaro A_clm A_inv
    (ContinuousLinearMap.ext fun w ↦ eA.symm_apply_apply w) hc hcoerc_A hα hγ₁ hγ₂
  let W (j n : ℕ) := β j • (∑ k ∈ Finset.Ico (j + 1) n, pjPhi A_clm β (j + 1) k) - A_inv
  let emb := 𝒯.subtypeL; let pr := 𝒯.orthogonalProjectionOnto
  have hQ_pinv_eq : Q_pinv.toEuclideanLin.toContinuousLinearMap = emb.comp (A_inv.comp pr) :=
    ContinuousLinearMap.ext fun x ↦ congrArg (fun f : _ →ₗ[ℝ] _ ↦ f x)
      ((Matrix.toEuclideanLin.apply_symm_apply _).trans (moorePenroseInverse_subspace_eq hc hcoerc))
  let y (n : ℕ) (ω : Ω) : 𝒯 := ⟨Δ n ω, hΔ_mem n ω⟩
  let r (n : ℕ) (ω : Ω) : 𝒯 := -(β n • pr (ξ n ω)) + (-(β n • pr (ζ n ω)) + pr (ε n ω))
  let X (n : ℕ) (ω : Ω) := -((√(n : ℝ))⁻¹ • Q_pinv.toEuclideanLin (∑ j ∈ Finset.range n, ξ j ω))
  have hX_clt : TendstoInDistribution X atTop id (fun _ ↦ P)
      (ProbabilityTheory.multivariateGaussian 0 (Q_pinv * S * Q_pinv.transpose)) := by
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (-Q_pinv).toEuclideanLin x
    have hcont := hξ_clt.continuous_comp (-Q_pinv).toEuclideanLin.toContinuousLinearMap.continuous
    have hmap : (ProbabilityTheory.multivariateGaussian 0 S).map g =
        ProbabilityTheory.multivariateGaussian 0 (Q_pinv * S * Q_pinv.transpose) := by
      simpa [g] using TauCeti.Probability.map_affine_multivariateGaussian 0 hS_psd (-Q_pinv) 0
    have hpm : (⟨(ProbabilityTheory.multivariateGaussian 0 S).map (g ∘ id), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
        ⟨(ProbabilityTheory.multivariateGaussian 0 (Q_pinv * S * Q_pinv.transpose)).map id,
          inferInstance⟩ :=
      Subtype.ext (by simp only [Function.comp_id, Measure.map_id]; exact hmap)
    have hX_eq : X = fun (n : ℕ) ω ↦ g ((√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range n, ξ j ω) := by
      ext n ω i; simp [X, g, map_smul, map_neg]
    exact hX_eq ▸ ⟨hcont.forall_aemeasurable, aemeasurable_id, hpm ▸ hcont.tendsto⟩
  let R_init (n : ℕ) (ω : Ω) :=
    (√(n : ℝ))⁻¹ • emb ((∑ k ∈ Finset.range n, pjPhi A_clm β 0 k) (pr (Δ 0 ω)))
  let R_mart (n : ℕ) (ω : Ω) := -((√(n : ℝ))⁻¹ • emb (∑ j ∈ Finset.range n, W j n (pr (ξ j ω))))
  let R_zeta (n : ℕ) (ω : Ω) :=
    -((√(n : ℝ))⁻¹ • emb (∑ j ∈ Finset.range n, (W j n + A_inv) (pr (ζ j ω))))
  let R_eps (n : ℕ) (ω : Ω) := (√(n : ℝ))⁻¹ • emb (∑ j ∈ Finset.range n,
    (∑ k ∈ Finset.Ico (j + 1) n, pjPhi A_clm β (j + 1) k) (pr (ε j ω)))
  have hdecomp (n : ℕ) (ω : Ω) : (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, Δ k ω - X n ω =
      (R_init n ω + R_mart n ω) + (R_zeta n ω + R_eps n ω) := by
    have hpr_Δ0 : pr (Δ 0 ω) = y 0 ω :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (hΔ_mem 0 ω))
    have hsum_y := pj_unroll_sum A_clm β (fun m ↦ y m ω) (fun m ↦ r m ω) (fun k ↦ Subtype.ext <| by
      have h1 := hrec k ω
      rw [ndaStepSize_succ_eq_polyStepSize,
        Submodule.starProjection_eq_self_iff.mpr (hΔ_mem k ω)] at h1
      have hpr_ε : (pr (ε k ω) : EuclideanSpace ℝ (Fin d)) = ε k ω :=
        Submodule.starProjection_eq_self_iff.mpr (hε_mem k ω)
      have hA_coe : (A_clm (y k ω) : EuclideanSpace ℝ (Fin d)) =
          𝒯.starProjection (H.toEuclideanLin (Δ k ω)) :=
        congrArg Subtype.val (subspaceRestrictEquiv_apply hc hcoerc (y k ω))
      change Δ (k + 1) ω = Δ k ω - β k • (A_clm (y k ω) : EuclideanSpace ℝ (Fin d)) +
        (-(β k • 𝒯.starProjection (ξ k ω)) + (-(β k • 𝒯.starProjection (ζ k ω)) + pr (ε k ω)))
      rw [hA_coe, hpr_ε, h1, map_add, smul_add]; abel) n
    have hr_split (j : ℕ) : (∑ k ∈ Finset.Ico (j + 1) n, pjPhi A_clm β (j + 1) k) (r j ω) =
        -(W j n (pr (ξ j ω))) + -(A_inv (pr (ξ j ω))) + (-((W j n + A_inv) (pr (ζ j ω))) +
          (∑ k ∈ Finset.Ico (j + 1) n, pjPhi A_clm β (j + 1) k) (pr (ε j ω))) := by
      let S_jn := ∑ k ∈ Finset.Ico (j + 1) n, pjPhi A_clm β (j + 1) k
      have hW_add : β j • S_jn = W j n + A_inv := by dsimp only [W, S_jn]; abel
      dsimp only [r]; rw [map_add, map_add, map_neg, map_neg, map_smul, map_smul]
      have h1 : β j • S_jn (pr (ξ j ω)) = W j n (pr (ξ j ω)) + A_inv (pr (ξ j ω)) := by
        change (β j • S_jn) (pr (ξ j ω)) = _; rw [hW_add]; rfl
      have h2 : β j • S_jn (pr (ζ j ω)) = (W j n + A_inv) (pr (ζ j ω)) := by
        change (β j • S_jn) (pr (ζ j ω)) = _; rw [hW_add]
      change -(β j • S_jn (pr (ξ j ω))) +
        (-(β j • S_jn (pr (ζ j ω))) + S_jn (pr (ε j ω))) = _
      rw [h1, h2]; abel
    have hQ_sum : Q_pinv.toEuclideanLin (∑ j ∈ Finset.range n, ξ j ω) =
        emb (∑ j ∈ Finset.range n, A_inv (pr (ξ j ω))) := by
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦
        congrArg (fun T : _ →L[ℝ] _ ↦ T (ξ j ω)) hQ_pinv_eq
    rw [show ∑ k ∈ Finset.range n, Δ k ω = emb (∑ k ∈ Finset.range n, y k ω) by rw [map_sum]; rfl,
      hsum_y, map_add]
    simp_rw [hr_split, Finset.sum_add_distrib, Finset.sum_neg_distrib, map_add, map_neg]
    dsimp only [X, R_init, R_mart, R_zeta, R_eps]
    rw [hpr_Δ0, hQ_sum]; simp only [smul_add, smul_neg]; abel
  have h_ae_prob {R : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ n, AEStronglyMeasurable (R n) P)
      (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ R n ω) atTop (𝓝 0)) :
      ∀ ε₀ > 0, Tendsto (fun n ↦ P.real {ω | ε₀ ≤ ‖R n ω‖}) atTop (𝓝 0) := by
    have h := MeasureTheory.tendstoInMeasure_of_tendsto_ae hm hae
    rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at h; simpa only [sub_zero] using h
  have hR_init := h_ae_prob (R := R_init) (fun n ↦
    (((√(n : ℝ))⁻¹ •
      emb.comp ((∑ k ∈ Finset.range n, pjPhi A_clm β 0 k).comp pr)).continuous.measurable
        |>.comp_aemeasurable (hΔ_meas 0)).aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      obtain ⟨B₀, _, hB₀⟩ := hsum_phi 0
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (B₀ * ‖pr (Δ 0 ω)‖))
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (((∑ k ∈ Finset.range n, pjPhi A_clm β 0 k).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by simpa [Nat.Ico_zero_eq_range] using hB₀ n) (norm_nonneg _)))
        (by positivity))
  have hR_mart (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
      Tendsto (fun n ↦ P.real {ω | ε₀ ≤ ‖R_mart n ω‖}) atTop (𝓝 0) := by
    let C₀ := max C 0
    let d_n (n j : ℕ) (ω : Ω) := emb (W j n (pr (ξ j ω)))
    have hd_L2 (n j : ℕ) : MemLp (d_n n j) 2 P := (emb.comp ((W j n).comp pr)).comp_memLp' (hξ_L2 j)
    have hL2_lim : Tendsto (fun n ↦ ∫ ω, ‖R_mart n ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using hW_cesaro.const_mul C₀)
      have hd_md : MeasureTheory.IsMartingaleDifference (d_n n) ℱ P :=
        MeasureTheory.isMartingaleDifference_iff.mpr
          ⟨fun j ↦ (emb.comp ((W j n).comp pr)).continuous.comp_stronglyMeasurable
              (hξ_md.stronglyMeasurable_succ j),
            fun j ↦ (emb.comp ((W j n).comp pr)).integrable_comp (hξ_md.integrable j), fun j ↦ by
              let T := emb.comp ((W j n).comp pr); change P[⇑T ∘ ξ j | ℱ j] =ᵐ[P] 0
              filter_upwards [(T.comp_condExp_comm (m := ℱ j) (hξ_md.integrable j)).symm,
                hξ_md.condExp_ae_eq_zero j] with ω h1 h2; rw [h1]; simp [Function.comp_apply, h2]⟩
      have hpt (ω : Ω) :
          ‖R_mart n ω‖ ^ 2 = (n : ℝ)⁻¹ * ‖MeasureTheory.martingaleSum (d_n n) n ω‖ ^ 2 := by
        dsimp only [R_mart]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
          inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), MeasureTheory.martingaleSum_def, map_sum]
      simp_rw [hpt]; rw [integral_const_mul, hd_md.integral_norm_martingaleSum_sq_eq (hd_L2 n) n]
      calc (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ ω, ‖d_n n j ω‖ ^ 2 ∂P
          ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (‖W j n‖ ^ 2 * C₀) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ by
              have hle (ω : Ω) : ‖d_n n j ω‖ ^ 2 ≤ ‖W j n‖ ^ 2 * ‖ξ j ω‖ ^ 2 := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
                  (((W j n).le_opNorm _).trans (mul_le_mul_of_nonneg_left
                    (by simpa [pr] using Submodule.norm_starProjection_apply_le 𝒯 (ξ j ω))
                    (norm_nonneg _))) 2
              have hξ_int : ∫ ω, ‖ξ j ω‖ ^ 2 ∂P ≤ C₀ := by
                rw [← integral_condExp (ℱ.le j)]
                exact (integral_mono_ae integrable_condExp (integrable_const C₀)
                  ((hξ_cond j).mono fun _ hω ↦ hω.trans (le_max_left C 0))).trans (by simp)
              exact (integral_mono ((hd_L2 n j).integrable_norm_pow (by norm_num))
                (((hξ_L2 j).integrable_norm_pow (by norm_num)).const_mul _) hle).trans
                (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hξ_int (sq_nonneg _)))
            (by positivity)
        _ = C₀ * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖W j n‖ ^ 2) := by rw [← Finset.sum_mul]; ring
    have hR_L2 (n : ℕ) : MemLp (R_mart n) 2 P := by
      have hsum_L2 : ∀ m, MemLp (fun ω ↦ ∑ j ∈ Finset.range m, d_n n j ω) 2 P := by
        intro m; induction m with
        | zero => simp
        | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hd_L2 n m)
      rw [show R_mart n = (-((√(n : ℝ))⁻¹)) • fun ω ↦ ∑ j ∈ Finset.range n, d_n n j ω by
        ext ω; simp [R_mart, d_n, map_sum]]
      exact (hsum_L2 n).const_smul _
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using hL2_lim.const_mul (ε₀ ^ 2)⁻¹)
    rw [show {ω | ε₀ ≤ ‖R_mart n ω‖} = {ω | ε₀ ^ 2 ≤ ‖R_mart n ω‖ ^ 2} by
      ext ω; exact ⟨fun h ↦ pow_le_pow_left₀ hε₀.le h 2, fun h ↦ le_of_sq_le_sq h (norm_nonneg _)⟩,
      le_inv_mul_iff₀ (sq_pos_of_pos hε₀)]
    exact MeasureTheory.mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((hR_L2 n).integrable_norm_pow (by norm_num)) (ε₀ ^ 2)
  have hemb_norm (w : 𝒯) : ‖emb w‖ = ‖w‖ := rfl
  have hR_zeta := h_ae_prob (R := R_zeta) (fun n ↦ by
    rw [show R_zeta n = fun ω ↦ (-((√(n : ℝ))⁻¹)) • ∑ j ∈ Finset.range n,
      emb ((W j n + A_inv) (pr (ζ j ω))) by ext ω; simp [R_zeta, map_sum]]
    exact ((measurable_const_smul _).comp_aemeasurable (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (emb.comp ((W j n + A_inv).comp pr)).continuous.measurable.comp_aemeasurable
        (hζ_meas j))).aestronglyMeasurable)
    (by
      filter_upwards [hζ_ae] with ω hω
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hω.const_mul (M + ‖A_inv‖))
      dsimp only [R_zeta]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hemb_norm]
      have hle : ‖∑ j ∈ Finset.range n, (W j n + A_inv) (pr (ζ j ω))‖ ≤
          (M + ‖A_inv‖) * ∑ j ∈ Finset.range n, ‖𝒯.starProjection (ζ j ω)‖ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦ ((W j n + A_inv).le_opNorm _).trans
          (mul_le_mul ((norm_add_le _ _).trans
            (add_le_add (hM j n (Finset.mem_range.mp hj)) le_rfl))
            le_rfl (norm_nonneg _) (add_nonneg hM_nn (norm_nonneg A_inv)))).trans_eq
              (Finset.mul_sum _ _ _).symm)
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring))
  have hR_eps := h_ae_prob (R := R_eps) (fun n ↦ by
    rw [show R_eps n = fun ω ↦ (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range n,
      emb ((∑ k ∈ Finset.Ico (j + 1) n, pjPhi A_clm β (j + 1) k) (pr (ε j ω))) by
        ext ω; simp [R_eps, map_sum]]
    exact ((measurable_const_smul _).comp_aemeasurable (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (emb.comp ((∑ k ∈ Finset.Ico (j + 1) n,
        pjPhi A_clm β (j + 1) k).comp pr)).continuous.measurable.comp_aemeasurable
          (hε_meas j))).aestronglyMeasurable)
    (by
      choose B hB_nn hB using hsum_phi; filter_upwards [hε_ae] with ω ⟨N, hN⟩
      let K_ω := ∑ j ∈ Finset.range N, B (j + 1) * ‖pr (ε j ω)‖
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const K_ω)
      dsimp only [R_eps]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hemb_norm]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      have htail0 : ∑ j ∈ Finset.Ico (min n N) n,
          ‖(∑ k ∈ Finset.Ico (j + 1) n, pjPhi A_clm β (j + 1) k) (pr (ε j ω))‖ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hN j (by have := Finset.mem_Ico.mp hj; omega), map_zero, map_zero, norm_zero]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.min_le_left n N), htail0, add_zero]
      exact (Finset.sum_le_sum fun j _ ↦
        ((∑ k ∈ Finset.Ico (j + 1) n, pjPhi A_clm β (j + 1) k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB (j + 1) n) (norm_nonneg _))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.min_le_right n N))
          fun j _ _ ↦ mul_nonneg (hB_nn _) (norm_nonneg _)))
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt
    (fun n ↦ (measurable_const_smul _).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ hΔ_meas k))
    fun ε₀ hε₀ ↦ (tendsto_measureReal_norm_add_zero
      (tendsto_measureReal_norm_add_zero hR_init hR_mart)
      (tendsto_measureReal_norm_add_zero hR_zeta hR_eps) ε₀ hε₀).congr fun n ↦ by
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, dist_eq_norm, hdecomp n ω]

/-- **Symmetric-Hessian subspace CLT**: when `H` is symmetric, `(P H P)†` is symmetric, so the
limiting covariance simplifies to `Q† S Q†`. -/
theorem duchi_subspace_clt {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {H S : Matrix (Fin d) (Fin d) ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ : ℝ} (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 1) (hH : H.IsSymm)
    {ξ ζ ε Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hI : AssumptionGenericCLTI 𝒯 H S ℱ P ξ) (hII : AssumptionGenericCLTII 𝒯 P ζ ε Δ)
    (hΔ_mem : ∀ n ω, Δ n ω ∈ 𝒯) (hε_mem : ∀ n ω, ε n ω ∈ 𝒯)
    (hΔ_meas : ∀ n, AEMeasurable (Δ n) P) (hζ_meas : ∀ n, AEMeasurable (ζ n) P)
    (hε_meas : ∀ n, AEMeasurable (ε n) P)
    (hrec : ∀ n ω, Δ (n + 1) ω = Δ n ω - ndaStepSize α γ (n + 1) •
      (𝒯.starProjection (H.toEuclideanLin (𝒯.starProjection (Δ n ω)))) -
      ndaStepSize α γ (n + 1) • 𝒯.starProjection (ξ n ω + ζ n ω) + ε n ω) :
    let Q_pinv := Matrix.toEuclideanLin.symm
      (𝒯.starProjection.toLinearMap ∘ₗ H.toEuclideanLin ∘ₗ
        𝒯.starProjection.toLinearMap).moorePenroseInverse
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, Δ k ω)
      atTop id (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 (Q_pinv * S * Q_pinv)) := by
  intro Q_pinv
  have hQ_tr : Q_pinv.transpose = Q_pinv := by
    let P_𝒯 := 𝒯.starProjection.toLinearMap; let Q := P_𝒯 ∘ₗ H.toEuclideanLin ∘ₗ P_𝒯
    have hPsym : P_𝒯.IsSymmetric := fun x y ↦ Submodule.inner_starProjection_left_eq_right 𝒯 x y
    have hHsym : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr <| by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH
    have hQadj : Q.adjoint = Q := by
      dsimp only [Q]; rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hPsym.adjoint_eq,
        hHsym.adjoint_eq]; rfl
    have hsym : Q_pinv.toEuclideanLin.IsSymmetric := by
      rw [Matrix.toEuclideanLin.apply_symm_apply]
      intro x y; rw [← LinearMap.adjoint_inner_left, ← LinearMap.moorePenroseInverse_adjoint, hQadj]
    simpa [Matrix.IsHermitian] using Matrix.isSymmetric_toEuclideanLin_iff.mp hsym
  have hgen := duchi_subspace_clt_general hα hγ₁ hγ₂ hI hII hΔ_mem hε_mem
    hΔ_meas hζ_meas hε_meas hrec
  change TendstoInDistribution _ _ _ _
    (ProbabilityTheory.multivariateGaussian 0 (Q_pinv * S * Q_pinv.transpose)) at hgen
  rwa [hQ_tr] at hgen

/-- **Iterate-difference form of `duchi_subspace_clt`**: stated directly for
`Δ n ω = x n ω - xStar`. -/
theorem duchi_subspace_clt_iterates {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒯 : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {H S : Matrix (Fin d) (Fin d) ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ : ℝ} (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 1) (hH : H.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin d)} {x ξ ζ ε : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hI : AssumptionGenericCLTI 𝒯 H S ℱ P ξ)
    (hII : AssumptionGenericCLTII 𝒯 P ζ ε (fun n ω ↦ x n ω - xStar))
    (hx_mem : ∀ n ω, x n ω - xStar ∈ 𝒯) (hε_mem : ∀ n ω, ε n ω ∈ 𝒯)
    (hx_meas : ∀ n, AEMeasurable (x n) P) (hζ_meas : ∀ n, AEMeasurable (ζ n) P)
    (hε_meas : ∀ n, AEMeasurable (ε n) P)
    (hrec : ∀ n ω, x (n + 1) ω - xStar = (x n ω - xStar) - ndaStepSize α γ (n + 1) •
      (𝒯.starProjection (H.toEuclideanLin (𝒯.starProjection (x n ω - xStar)))) -
      ndaStepSize α γ (n + 1) • 𝒯.starProjection (ξ n ω + ζ n ω) + ε n ω) :
    let Q_pinv := Matrix.toEuclideanLin.symm
      (𝒯.starProjection.toLinearMap ∘ₗ H.toEuclideanLin ∘ₗ
        𝒯.starProjection.toLinearMap).moorePenroseInverse
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, (x k ω - xStar))
      atTop id (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 (Q_pinv * S * Q_pinv)) :=
  duchi_subspace_clt hα hγ₁ hγ₂ hH hI hII hx_mem hε_mem
    (fun n ↦ (hx_meas n).sub aemeasurable_const) hζ_meas hε_meas hrec

/-- **Non-symmetric coercivity counterexample**: on `EuclideanSpace ℝ (Fin 2)` with `𝒯 = ⊤`, there
exist a strictly coercive non-symmetric matrix `H` and a positive semidefinite covariance `S` such
that `(P H P)† S (P H P)†` is neither symmetric nor positive semidefinite. -/
theorem exists_nonsymmetric_coercive_not_posSemidef :
    ∃ (H S : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ w : EuclideanSpace ℝ (Fin 2), 1 * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫) ∧ S.PosSemidef ∧
      let P_𝒯 := (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).starProjection.toLinearMap
      let Q_pinv := Matrix.toEuclideanLin.symm (P_𝒯 ∘ₗ H.toEuclideanLin ∘ₗ P_𝒯).moorePenroseInverse
      ¬ (Q_pinv * S * Q_pinv).IsSymm ∧ ¬ (Q_pinv * S * Q_pinv).PosSemidef := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 1]]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![-1 / 2, 1 / 2]]
  have hmul1 : H * Hinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Hinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmul2 : Hinv * H = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Hinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hcoerc (w : EuclideanSpace ℝ (Fin 2)) : 1 * ‖w‖ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫ := by
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [H, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]; linarith
  have hS_psd : S.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [S], fun x ↦ by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (x 0)]⟩
  refine ⟨H, S, hcoerc, hS_psd, ?_⟩
  have hP_id : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).starProjection.toLinearMap = .id :=
    LinearMap.ext fun _ ↦ Submodule.starProjection_eq_self_iff.mpr trivial
  have hmp : H.toEuclideanLin.IsMoorePenroseInverse Hinv.toEuclideanLin :=
    LinearMap.IsMoorePenroseInverse.of_comp_eq_id
      (by rw [← Matrix.toLpLin_mul_same 2, hmul2]; exact LinearMap.ext fun _ ↦ by simp)
      (by rw [← Matrix.toLpLin_mul_same 2, hmul1]; exact LinearMap.ext fun _ ↦ by simp)
  have hpinv_eq : Matrix.toEuclideanLin.symm H.toEuclideanLin.moorePenroseInverse = Hinv := by
    rw [← (H.toEuclideanLin.isMoorePenroseInverse_iff_eq_moorePenroseInverse).mp hmp,
      Matrix.toEuclideanLin.symm_apply_apply]
  dsimp only; rw [hP_id, show LinearMap.id ∘ₗ H.toEuclideanLin ∘ₗ LinearMap.id = H.toEuclideanLin
    from rfl, hpinv_eq]
  have hnot_symm : ¬ (Hinv * S * Hinv).IsSymm := fun hs ↦ by
    have h01 := congr_fun (congr_fun hs 0) 1
    simp [Hinv, S, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  exact ⟨hnot_symm, fun hpsd ↦ hnot_symm hpsd.isHermitian.isSymm⟩

end Papers.arxiv_2504_03560
