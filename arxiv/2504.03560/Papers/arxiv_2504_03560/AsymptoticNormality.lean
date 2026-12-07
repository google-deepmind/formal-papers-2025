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

public import Papers.arxiv_2504_03560.SquaredErrorDecayCLT
public import Papers.arxiv_2504_03560.SubspaceCLT
import TauCeti.Analysis.Calculus.Gradient

/-!
# Asymptotic Normality and Optimal Variance Attainment (`arXiv:2504.03560`, Section 5.3)

This module formalizes the main asymptotic normality theorems of
*Stochastic Optimization with Optimal Importance Sampling* (`arXiv:2504.03560v3`, Section 5.3 &
Appendix D):
1. `sigmaGStarMatrix` and `sigmaHStarMatrix`: asymptotic covariance matrices
   $\Sigma_G^\star = Q^\dagger \mathrm{Var}_{\mathbb{P}_{\mu^\star}}(G_{\mu^\star}) Q^\dagger$
   and $\Sigma_H^\star = R^\dagger \mathrm{Var}_{\mathbb{P}_0}(H) R^\dagger$;
2. **Theorem 5.9** (`thm_asymp_norm`): joint asymptotic normality of the Cesàro-averaged coupled
   NDA iterates $\sqrt{n}(\bar\theta_n - \theta^\star, \bar\mu_n - \mu^\star) \xrightarrow{d}
   \mathcal{N}(0, \mathrm{diag}(\Sigma_G^\star, \Sigma_H^\star))$ together with marginal
   asymptotic normality
   $\sqrt{n}(\bar\theta_n - \theta^\star) \xrightarrow{d} \mathcal{N}(0, \Sigma_G^\star)$;
3. **Corollary 5.10** (`cor_asymp_norm`): projected-gradient asymptotic normality
   $\sqrt{n} P_{A_{a^\star}} \nabla f(\bar\theta_n) \xrightarrow{d} \mathcal{N}(0, V^\star)$
   where $V^\star = \mathrm{Var}_{\mathbb{P}_{\mu^\star}}(P_{A_{a^\star}} G_{\mu^\star})$,
   and strict global optimality of $\mu^\star$ for the asymptotic projected gradient covariance
   trace over $\mathcal{M}$.

All proofs are formalized under standard Lean axioms with zero megatheorems.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2504_03560

attribute [local simp] mem_polyhedron_iff mem_activeFinset_iff mem_inactiveFinset_iff
  mem_activeNullspace_iff activeProjector_comp_self activeProjector_apply_idem
  ndaAvg_apply projHessian_apply toEuclideanLin_projHessianPseudoInvMatrix
  isVarLoss_apply isVarObj_apply isVarStochGrad_apply paramISStochGrad_apply
  ofLp_jointVec jointFst_apply jointSnd_apply jointFst_jointVec jointSnd_jointVec
  jointVec_jointFst_jointSnd jointVec_zero jointVec_add jointVec_neg jointVec_sub
  jointVec_smul inner_jointVec norm_jointVec_sq coupledGSeq_apply coupledHSeq_apply
  coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ coupledNDAMu_succ
  ndaStepSize_zero ndaStepSize_succ ndaStepClock_zero ndaStepClock_succ
  assumptionGenericCLTI_iff assumptionGenericCLTII_iff mem_jointActiveNullspace_iff
  coupledNoiseG_apply coupledNoiseH_apply coupledNoise_apply

local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "covM " μ:1024 => TauCeti.covMatrix μ
local notation:1024 "mvG " m:1024 S:1024 => ProbabilityTheory.multivariateGaussian m S

variable {p s r q m : ℕ}

/-! ### 1. Asymptotic Covariance Matrices `Σ_G*` and `Σ_H*` -/

/-- Asymptotic decision-parameter covariance matrix
`Σ_G* = Q† Var_{ℙ_{μ*}}(G_{μ*}(θ*, ·)) Q†` where `Q = P_{A_a*} ∇²f(θ*) P_{A_a*}`. -/
noncomputable def sigmaGStarMatrix (A : Mat p s) (b : Fin p → ℝ)
    (ℙ_IS : EucV m → Measure (EucV r)) (f : EucV s → ℝ) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) : Mat s s :=
  let Q := projHessianPseudoInvMatrix A b f θStar
  Q * covM ((ℙ_IS μStar).map (paramISStochGrad G ℓ μStar θStar)) * Q

theorem sigmaGStarMatrix_def (A : Mat p s) (b : Fin p → ℝ)
    (ℙ_IS : EucV m → Measure (EucV r)) (f : EucV s → ℝ) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) :
    sigmaGStarMatrix A b ℙ_IS f G ℓ θStar μStar =
      projHessianPseudoInvMatrix A b f θStar *
        covM ((ℙ_IS μStar).map (paramISStochGrad G ℓ μStar θStar)) *
        projHessianPseudoInvMatrix A b f θStar := by rfl

/-- Asymptotic IS-parameter covariance matrix
`Σ_H* = R† Var_{ℙ₀}(H(θ*, μ*, ·)) R†` where `R = P_{C_a*} ∇²_μ v(θ*, μ*) P_{C_a*}`. -/
noncomputable def sigmaHStarMatrix (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    (ℙ₀ : Measure (EucV r)) (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ)
    (θStar : EucV s) (μStar : EucV m) : Mat m m :=
  let R := projHessianPseudoInvMatrix C d (isVarObj A b ℙ₀ G ℓ θStar) μStar
  R * covM (ℙ₀.map (isVarStochGrad A b G ℓ θStar μStar)) * R

theorem sigmaHStarMatrix_def (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    (ℙ₀ : Measure (EucV r)) (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ)
    (θStar : EucV s) (μStar : EucV m) :
    sigmaHStarMatrix A b C d ℙ₀ G ℓ θStar μStar =
      projHessianPseudoInvMatrix C d (isVarObj A b ℙ₀ G ℓ θStar) μStar *
        covM (ℙ₀.map (isVarStochGrad A b G ℓ θStar μStar)) *
        projHessianPseudoInvMatrix C d (isVarObj A b ℙ₀ G ℓ θStar) μStar := by rfl

/-! ### 2. Theorem 5.9: Joint and Marginal Asymptotic Normality -/

/-- **Theorem 5.9 (`arXiv:2504.03560`)**: under `AssumptionSO`, `IsParametricISFamily`,
`AssumptionIS`, `AssumptionRegI`, `AssumptionRegII`, `AssumptionRegIII`, `IsAdaptiveISSampling`,
and `AssumptionRegIV` with step sizes `α_n = α / n^γ` (`α > 0`, `1 / 2 < γ < 1`), the Cesàro
averages `(θ̄_n, μ̄_n)` satisfy both:
1. Joint asymptotic normality
   `√n • jointVec (θ̄_n - θ*) (μ̄_n - μ*) →ᵈ N(0, blockDiagMatrix Σ_G* Σ_H*)`; and
2. Marginal asymptotic normality `√n • (θ̄_n - θ*) →ᵈ N(0, Σ_G*)`. -/
theorem thm_asymp_norm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hSO : AssumptionSO A b f θStar)
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hRegI : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hRegII : AssumptionRegII A b C d ℙ₀ f G ℓ θStar μStar)
    (hRegIII : AssumptionRegIII A b C d ℙ₀ f G ℓ θStar μStar)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom)
    (hRegIV : AssumptionRegIV ℱ P A b C d ℙ₀ ℙ_IS f G ℓ
      (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀ θStar μStar) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let SigmaG := sigmaGStarMatrix A b ℙ_IS f G ℓ θStar μStar
    let SigmaH := sigmaHStarMatrix A b C d ℙ₀ G ℓ θStar μStar
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) •
        jointVec (ndaAvg (fun k ↦ θ_seq k ω) n - θStar)
          (ndaAvg (fun k ↦ μ_seq k ω) n - μStar))
      atTop id (fun _ ↦ P) (mvG 0 (blockDiagMatrix SigmaG SigmaH)) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (ndaAvg (fun k ↦ θ_seq k ω) n - θStar))
      atTop id (fun _ ↦ P) (mvG 0 SigmaG) := by
  dsimp only
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set ξ := coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀
  set 𝒯 := jointActiveNullspace A b C d θStar μStar
  set H_mat := blockDiagMatrix (hessianMatrix f θStar)
    (hessianMatrix (isVarObj A b ℙ₀ G ℓ θStar) μStar)
  set S_mat := sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar
  set SigmaG := sigmaGStarMatrix A b ℙ_IS f G ℓ θStar μStar
  set SigmaH := sigmaHStarMatrix A b C d ℙ₀ G ℓ θStar μStar
  have hHf_symm : (hessianMatrix f θStar).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hSO.posDef_hessian.isHermitian
  have hHv_symm : (hessianMatrix (isVarObj A b ℙ₀ G ℓ θStar) μStar).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hIS.posDef_hessian.isHermitian
  have hH_symm : H_mat.IsSymm := (blockDiagMatrix_isSymm _ _).mpr ⟨hHf_symm, hHv_symm⟩
  -- Define `Δ`, `ζ`, and the algebraic active-face remainder `ε`
  let Δ (k : ℕ) (ω : Ω) : EucV (s + m) :=
    jointVec (activeProjector A b θStar (θ_seq k ω - θStar))
      (activeProjector C d μStar (μ_seq k ω - μStar))
  let ζ_θ (k : ℕ) (ω : Ω) : EucV s :=
    gradient f (θ_seq k ω) - gradient f θStar - hessianLin f θStar (θ_seq k ω - θStar)
  let ζ_μ (k : ℕ) (ω : Ω) : EucV m :=
    gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
      gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar -
      hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar (μ_seq k ω - μStar)
  let ζ (k : ℕ) (ω : Ω) : EucV (s + m) := jointVec (ζ_θ k ω) (ζ_μ k ω)
  let ε (n : ℕ) (ω : Ω) : EucV (s + m) :=
    Δ (n + 1) ω - Δ n ω +
      ndaStepSize α γ (n + 1) • 𝒯.starProjection (H_mat.toEuclideanLin (𝒯.starProjection (Δ n ω))) +
      ndaStepSize α γ (n + 1) • 𝒯.starProjection (ξ n ω + ζ n ω)
  have hΔ_mem (n : ℕ) (ω : Ω) : Δ n ω ∈ 𝒯 :=
    jointVec_mem_jointActiveNullspace_iff.mpr
      ⟨activeProjector_mem_activeNullspace .., activeProjector_mem_activeNullspace ..⟩
  have hε_mem (n : ℕ) (ω : Ω) : ε n ω ∈ 𝒯 :=
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.sub_mem _ (hΔ_mem (n + 1) ω) (hΔ_mem n ω))
        (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)))
      (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
  have hrec (n : ℕ) (ω : Ω) :
      Δ (n + 1) ω = Δ n ω -
        ndaStepSize α γ (n + 1) •
          𝒯.starProjection (H_mat.toEuclideanLin (𝒯.starProjection (Δ n ω))) -
        ndaStepSize α γ (n + 1) • 𝒯.starProjection (ξ n ω + ζ n ω) + ε n ω := by
    dsimp only [ε]; abel
  -- Strong measurability of iterates, noise, `Δ`, `ζ`, and `ε`
  have hsm (k : ℕ) := stronglyMeasurable_coupledNDA ℱ A b C d hIS.isOpen_domain
    hIS.polyhedron_subset_domain hG_meas hℓ_meas hIS.isClass.differentiableAt α_seq
    hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ k
  have hθ_sm (k : ℕ) : StronglyMeasurable (θ_seq k) := (hsm k).1.mono (ℱ.le k)
  have hμ_sm (k : ℕ) : StronglyMeasurable (μ_seq k) := (hsm k).2.1.mono (ℱ.le k)
  have hΔ_sm (k : ℕ) : StronglyMeasurable (Δ k) :=
    continuous_jointVec.comp_stronglyMeasurable <|
      ((activeProjector A b θStar).toContinuousLinearMap.continuous.comp_stronglyMeasurable
        ((hθ_sm k).sub stronglyMeasurable_const)).prodMk
      ((activeProjector C d μStar).toContinuousLinearMap.continuous.comp_stronglyMeasurable
        ((hμ_sm k).sub stronglyMeasurable_const))
  have hΔ_meas (k : ℕ) : AEMeasurable (Δ k) P := (hΔ_sm k).aestronglyMeasurable.aemeasurable
  have hζ_sm (k : ℕ) : StronglyMeasurable (ζ k) := by
    have hgf : StronglyMeasurable fun ω ↦ gradient f (θ_seq k ω) :=
      ((TauCeti.measurable_gradient f).comp (hθ_sm k).measurable).stronglyMeasurable
    have hgv : StronglyMeasurable fun ω ↦
        gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) :=
      ((condExp_coupledHSeq hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k).2.1).mono (ℱ.le k)
    have hζθ : StronglyMeasurable (ζ_θ k) :=
      (hgf.sub stronglyMeasurable_const).sub
        ((hessianLin f θStar).toContinuousLinearMap.continuous.comp_stronglyMeasurable
          ((hθ_sm k).sub stronglyMeasurable_const))
    have hζμ : StronglyMeasurable (ζ_μ k) :=
      (hgv.sub stronglyMeasurable_const).sub
        ((hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar).toContinuousLinearMap.continuous
          |>.comp_stronglyMeasurable ((hμ_sm k).sub stronglyMeasurable_const))
    exact continuous_jointVec.comp_stronglyMeasurable (hζθ.prodMk hζμ)
  have hζ_meas (k : ℕ) : AEMeasurable (ζ k) P := (hζ_sm k).aestronglyMeasurable.aemeasurable
  obtain ⟨hMD, hLp, hξ_bd⟩ :=
    isMartingaleDifference_and_memLp_coupledNoise hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt
  have hε_meas (n : ℕ) : AEMeasurable (ε n) P := by
    have hξ_m : AEMeasurable (ξ n) P := (hLp n).aestronglyMeasurable.aemeasurable
    have hp1 : AEMeasurable
        (fun ω ↦ 𝒯.starProjection (H_mat.toEuclideanLin (𝒯.starProjection (Δ n ω)))) P :=
      (𝒯.starProjection.comp (H_mat.toEuclideanLin.toContinuousLinearMap.comp
        𝒯.starProjection)).continuous.measurable.comp_aemeasurable (hΔ_meas n)
    have hp2 : AEMeasurable (fun ω ↦ 𝒯.starProjection (ξ n ω + ζ n ω)) P :=
      𝒯.starProjection.continuous.measurable.comp_aemeasurable (hξ_m.add (hζ_meas n))
    exact (((hΔ_meas (n + 1)).sub (hΔ_meas n)).add
      ((measurable_const_smul _).comp_aemeasurable hp1)).add
      ((measurable_const_smul _).comp_aemeasurable hp2)
  -- Verify `AssumptionGenericCLTI`
  have hS_psd : S_mat.PosSemidef :=
    sigmaStarMatrix_posSemidef hF hIS hSO.mem_polyhedron hG_meas hℓ_meas
  obtain ⟨ρ, hρ, hcoerc_θ, hcoerc_μ⟩ := hRegIII.restricted_strong_convex
  have hCLTI : AssumptionGenericCLTI 𝒯 H_mat S_mat ℱ P ξ := by
    refine assumptionGenericCLTI_iff.mpr ⟨⟨ρ, hρ, fun w hw ↦ ?_⟩, hMD, hLp,
      ⟨2 * (G_M ^ 2 + H_M ^ 2), hξ_bd⟩, hS_psd,
      lemma_CLT_gradient_error hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt hRegIV⟩
    rw [← jointVec_jointFst_jointSnd w]
    have hw' := mem_jointActiveNullspace_iff.mp hw
    dsimp only [H_mat]
    rw [blockDiagMatrix_toEuclideanLin, toEuclideanLin_hessianMatrix,
      toEuclideanLin_hessianMatrix, inner_jointVec, norm_jointVec_sq, mul_add]
    exact add_le_add (hcoerc_θ _ hw'.1) (hcoerc_μ _ hw'.2)
  -- Verify `AssumptionGenericCLTII`
  have has_conv := (thm_as_conv hα hγ₁ hγ₂.le hθ₀ hμ₀ hSO hF hIS hRegI hG_meas hℓ_meas
    hmean hAdapt).1
  have hident := prop_fin_time_ident hα hγ₁ hγ₂.le hθ₀ hμ₀ hSO hF hIS hRegI hRegII hG_meas
    hℓ_meas hmean hAdapt
  have hsq_clt := (lemma_assump_conv_CLT hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hRegI hRegII hRegIII
    hG_meas hℓ_meas hmean hAdapt).2
  obtain ⟨c_θ, ε_θ, hc_θ, hε_θ, htaylor_θ⟩ := hRegIII.taylor_theta
  obtain ⟨c_μ, ε_μ, hc_μ, hε_μ, htaylor_μ⟩ := hRegIII.taylor_mu
  obtain ⟨c₃, hlip_θ⟩ := hRegI.var_grad_theta_lip
  have hθ_mem (k : ℕ) := coupledNDATheta_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hθ₀ k
  have hμ_mem (k : ℕ) := coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k
  have hkkt_θ := hSO.fact_optimality_conditions.2
  have hkkt_μ := hIS.kkt_optimality_conditions.2.1
  have hCLTII : AssumptionGenericCLTII 𝒯 P ζ ε Δ := by
    refine assumptionGenericCLTII_iff.mpr ⟨?_, ?_, ?_⟩
    · -- `(√n)⁻¹ ∑_{k < n} ‖P_𝒯 ζ_k‖ → 0` a.s.
      let C_ζ : ℝ := c_θ + max c₃ 0 + c_μ
      have hC_nn : 0 ≤ C_ζ := by positivity
      filter_upwards [has_conv, hident, hsq_clt] with ω hlim ⟨N₁, hN₁⟩ hsq_ω
      have hθ_lim : Tendsto (fun k ↦ ‖θ_seq k ω - θStar‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_fst.tendsto _).comp hlim)
      have hμ_lim : Tendsto (fun k ↦ ‖μ_seq k ω - μStar‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_snd.tendsto _).comp hlim)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hθ_lim.eventually (ge_mem_nhds hε_θ))
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hμ_lim.eventually (ge_mem_nhds hε_μ))
      let N := max N₁ (max N₂ N₃)
      let K_head : ℝ := ∑ k ∈ Finset.range N, ‖𝒯.starProjection (ζ k ω)‖
      have hhead_lim : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * K_head) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const K_head
      refine squeeze_zero
        (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        (fun n ↦ ?_)
        (by simpa only [mul_zero, add_zero] using hhead_lim.add (hsq_ω.const_mul C_ζ))
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.min_le_left n N), mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.min_le_right n N))
          fun _ _ _ ↦ norm_nonneg _) (by positivity)) ?_
      have htail : ∑ k ∈ Finset.Ico (min n N) n, ‖𝒯.starProjection (ζ k ω)‖ ≤
          C_ζ * ∑ k ∈ Finset.range n, (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2) := by
        calc ∑ k ∈ Finset.Ico (min n N) n, ‖𝒯.starProjection (ζ k ω)‖
            ≤ ∑ k ∈ Finset.Ico (min n N) n,
                C_ζ * (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkN : N ≤ k := by
                have hk_pair := Finset.mem_Ico.mp hk
                have hnN : N ≤ n := by omega
                simpa [Nat.min_eq_right hnN] using hk_pair.1
              obtain ⟨ha₁, hi₁, _, _, _, _, _, _⟩ := hN₁ k ((le_max_left _ _).trans hkN)
              have hr₁ := hN₂ k (((le_max_left N₂ N₃).trans (le_max_right N₁ _)).trans hkN)
              have hr₂ := hN₃ k (((le_max_right N₂ N₃).trans (le_max_right N₁ _)).trans hkN)
              have hb_θ : ‖ζ_θ k ω‖ ≤ c_θ * ‖θ_seq k ω - θStar‖ ^ 2 :=
                htaylor_θ _ (hθ_mem k ω) hr₁
              have hb_μ : ‖ζ_μ k ω‖ ≤
                  max c₃ 0 * ‖θ_seq k ω - θStar‖ ^ 2 + c_μ * ‖μ_seq k ω - μStar‖ ^ 2 := by
                have hsplit : ζ_μ k ω =
                    (gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
                      gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω)) +
                    (gradient (isVarObj A b ℙ₀ G ℓ θStar) (μ_seq k ω) -
                      gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar -
                      hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar (μ_seq k ω - μStar)) := by
                  dsimp only [ζ_μ]; abel
                rw [hsplit]
                exact (norm_add_le _ _).trans (add_le_add
                  ((hlip_θ _ (hμ_mem k ω) _ (hθ_mem k ω) ha₁ hi₁).trans
                    (mul_le_mul_of_nonneg_right (le_max_left c₃ 0) (sq_nonneg _)))
                  (htaylor_μ _ (hμ_mem k ω) hr₂))
              have hproj_le : ‖𝒯.starProjection (ζ k ω)‖ ≤ ‖ζ_θ k ω‖ + ‖ζ_μ k ω‖ := by
                refine (Submodule.norm_starProjection_apply_le 𝒯 (ζ k ω)).trans ?_
                have hsq : ‖ζ k ω‖ ^ 2 ≤ (‖ζ_θ k ω‖ + ‖ζ_μ k ω‖) ^ 2 := by
                  dsimp only [ζ]; rw [norm_jointVec_sq]
                  nlinarith [norm_nonneg (ζ_θ k ω), norm_nonneg (ζ_μ k ω)]
                exact le_of_sq_le_sq hsq (by positivity)
              dsimp only [C_ζ] at *
              nlinarith [sq_nonneg ‖θ_seq k ω - θStar‖, sq_nonneg ‖μ_seq k ω - μStar‖,
                hc_θ, hc_μ, le_max_right c₃ 0]
          _ ≤ ∑ k ∈ Finset.range n,
                C_ζ * (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
                fun _ _ _ ↦ mul_nonneg hC_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = C_ζ * ∑ k ∈ Finset.range n, (‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2) :=
              (Finset.mul_sum _ _ _).symm
      exact (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq (by ring)
    · -- `ε n ω = 0` for all `n ≥ N` almost surely
      filter_upwards [hident] with ω ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hθa₀, hθi₀, _, _, hμa₀, hμi₀, _, _⟩ := hN n hn
      obtain ⟨hθa₁, hθi₁, _, _, hμa₁, hμi₁, _, _⟩ := hN (n + 1) (hn.trans (Nat.le_succ n))
      have hr0 := coupledNDA_eq_ndaStep_range (A := A) (b := b) (C := C) (d := d)
        G ℓ α_seq X_IS X_nom hθ₀ hμ₀ n ω
      have hr1 := coupledNDA_eq_ndaStep_range (A := A) (b := b) (C := C) (d := d)
        G ℓ α_seq X_IS X_nom hθ₀ hμ₀ (n + 1) ω
      have hθ_r0 : θ_seq n ω = ndaStep (polyhedron A b) θ₀
          (∑ j ∈ Finset.range n, α_seq j • G_seq j ω) := hr0.1
      have hθ_r1 : θ_seq (n + 1) ω = ndaStep (polyhedron A b) θ₀
          (∑ j ∈ Finset.range (n + 1), α_seq j • G_seq j ω) := hr1.1
      have hμ_r0 : μ_seq n ω = ndaStep (polyhedron C d) μ₀
          (∑ j ∈ Finset.range n, α_seq j • H_seq j ω) := hr0.2
      have hμ_r1 : μ_seq (n + 1) ω = ndaStep (polyhedron C d) μ₀
          (∑ j ∈ Finset.range (n + 1), α_seq j • H_seq j ω) := hr1.2
      obtain ⟨hn_θ₀, hn_θ₁, hstep_θ, _⟩ := ndaStep_projected_step_on_active_face hθ₀
        hSO.mem_polyhedron (by rw [← hθ_r0]; exact hθa₀)
        (by rw [← hθ_r0]; exact hθi₀) (by rw [← hθ_r1]; exact hθa₁)
        (by rw [← hθ_r1]; exact hθi₁)
      obtain ⟨hn_μ₀, hn_μ₁, hstep_μ, _⟩ := ndaStep_projected_step_on_active_face hμ₀
        hIS.mem_polyhedron (by rw [← hμ_r0]; exact hμa₀)
        (by rw [← hμ_r0]; exact hμi₀) (by rw [← hμ_r1]; exact hμa₁)
        (by rw [← hμ_r1]; exact hμi₁)
      rw [← hθ_r0] at hn_θ₀ hstep_θ
      rw [← hθ_r1] at hn_θ₁ hstep_θ
      rw [Finset.sum_range_succ, add_sub_cancel_left] at hstep_θ
      rw [← hμ_r0] at hn_μ₀ hstep_μ
      rw [← hμ_r1] at hn_μ₁ hstep_μ
      rw [Finset.sum_range_succ, add_sub_cancel_left] at hstep_μ
      have hPθ₀ : activeProjector A b θStar (θ_seq n ω - θStar) = θ_seq n ω - θStar := by
        rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_eq_self_iff.mpr hn_θ₀
      have hPθ₁ : activeProjector A b θStar (θ_seq (n + 1) ω - θStar) =
          θ_seq (n + 1) ω - θStar := by
        rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_eq_self_iff.mpr hn_θ₁
      have hPμ₀ : activeProjector C d μStar (μ_seq n ω - μStar) = μ_seq n ω - μStar := by
        rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_eq_self_iff.mpr hn_μ₀
      have hPμ₁ : activeProjector C d μStar (μ_seq (n + 1) ω - μStar) =
          μ_seq (n + 1) ω - μStar := by
        rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_eq_self_iff.mpr hn_μ₁
      have hG_decomp : G_seq n ω = gradient f θStar +
          hessianLin f θStar (θ_seq n ω - θStar) +
          (coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω + ζ_θ n ω) := by
        dsimp only [ζ_θ]; rw [coupledNoiseG_apply]; abel
      have hH_decomp : H_seq n ω = gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar +
          hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar (μ_seq n ω - μStar) +
          (coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω + ζ_μ n ω) := by
        dsimp only [ζ_μ]; rw [coupledNoiseH_apply]; abel
      dsimp only [ε, Δ]
      rw [Submodule.starProjection_eq_self_iff.mpr (hΔ_mem n ω)]
      dsimp only [Δ, H_mat, ξ, ζ]
      rw [hPθ₀, hPθ₁, hPμ₀, hPμ₁, blockDiagMatrix_toEuclideanLin, toEuclideanLin_hessianMatrix,
        toEuclideanLin_hessianMatrix, jointActiveNullspace_starProjection, coupledNoise_apply,
        ← jointVec_add, jointActiveNullspace_starProjection, ← jointVec_sub, ← jointVec_smul,
        ← jointVec_smul, ← jointVec_add, ← jointVec_add]
      have hc₁ : (θ_seq (n + 1) ω - θStar) - (θ_seq n ω - θStar) +
          ndaStepSize α γ (n + 1) • activeProjector A b θStar
            (hessianLin f θStar (θ_seq n ω - θStar)) +
          ndaStepSize α γ (n + 1) • activeProjector A b θStar
            (coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω + ζ_θ n ω) = 0 := by
        rw [hstep_θ, map_smul, hG_decomp, map_add, map_add, hkkt_θ, zero_add, smul_add]
        dsimp only [α_seq]; abel
      have hc₂ : (μ_seq (n + 1) ω - μStar) - (μ_seq n ω - μStar) +
          ndaStepSize α γ (n + 1) • activeProjector C d μStar
            (hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar (μ_seq n ω - μStar)) +
          ndaStepSize α γ (n + 1) • activeProjector C d μStar
            (coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω + ζ_μ n ω) = 0 := by
        rw [hstep_μ, map_smul, hH_decomp, map_add, map_add, hkkt_μ, zero_add, smul_add]
        dsimp only [α_seq]; abel
      rw [hc₁, hc₂, jointVec_zero]
    · -- `Δ_n → 0` and `(√n)⁻¹ ∑_{k < n} ‖Δ_k‖² → 0` a.s.
      filter_upwards [has_conv, hsq_clt] with ω hlim hsq_ω
      have hΔ_le (k : ℕ) : ‖Δ k ω‖ ^ 2 ≤ ‖θ_seq k ω - θStar‖ ^ 2 + ‖μ_seq k ω - μStar‖ ^ 2 := by
        dsimp only [Δ]; rw [norm_jointVec_sq]
        exact add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) (norm_activeProjector_apply_le A b θStar _) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_activeProjector_apply_le C d μStar _) 2)
      refine ⟨?_, squeeze_zero
        (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hΔ_le k) (by positivity))
        hsq_ω⟩
      have hθ_lim : Tendsto (fun k ↦ θ_seq k ω - θStar) atTop (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr ((continuous_fst.tendsto _).comp hlim)
      have hμ_lim : Tendsto (fun k ↦ μ_seq k ω - μStar) atTop (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr ((continuous_snd.tendsto _).comp hlim)
      have hpθ := ((activeProjector A b θStar).toContinuousLinearMap.continuous.tendsto 0).comp
        hθ_lim
      have hpμ := ((activeProjector C d μStar).toContinuousLinearMap.continuous.tendsto 0).comp
        hμ_lim
      rw [ContinuousLinearMap.map_zero] at hpθ hpμ
      have hcomp := (continuous_jointVec.tendsto ((0 : EucV s), (0 : EucV m))).comp
        (hpθ.prodMk_nhds hpμ)
      dsimp only at hcomp
      rw [jointVec_zero] at hcomp
      exact hcomp.congr fun k ↦ rfl
  -- Apply `duchi_subspace_clt` and identify the block-diagonal covariance
  have hclt_Δ := duchi_subspace_clt hα hγ₁ hγ₂ hH_symm hCLTI hCLTII hΔ_mem hε_mem
    hΔ_meas hζ_meas hε_meas hrec
  let Q_pinv := Matrix.toEuclideanLin.symm
    (𝒯.starProjection.toLinearMap ∘ₗ H_mat.toEuclideanLin ∘ₗ
      𝒯.starProjection.toLinearMap).moorePenroseInverse
  have hcov_eq : Q_pinv * S_mat * Q_pinv = blockDiagMatrix SigmaG SigmaH := by
    dsimp only [Q_pinv, 𝒯, H_mat, S_mat, SigmaG, SigmaH]
    rw [projHessianPseudoInv_blockDiag, sigmaStarMatrix_def, blockDiagMatrix_mul,
      blockDiagMatrix_mul, sigmaGStarMatrix_def, sigmaHStarMatrix_def]
  change TendstoInDistribution _ _ _ _ (mvG 0 (Q_pinv * S_mat * Q_pinv)) at hclt_Δ
  rw [hcov_eq] at hclt_Δ
  -- Transfer from `(√n)⁻¹ ∑_{k < n} Δ_k` to `√n • jointVec (θ̄_n - θ*) (μ̄_n - μ*)` via Slutsky
  let Y_avg (n : ℕ) (ω : Ω) : EucV (s + m) :=
    √(n : ℝ) • jointVec (ndaAvg (fun k ↦ θ_seq k ω) n - θStar)
      (ndaAvg (fun k ↦ μ_seq k ω) n - μStar)
  have hY_eq (n : ℕ) (ω : Ω) :
      Y_avg n ω = (√(n : ℝ))⁻¹ •
        ∑ k ∈ Finset.range n, jointVec (θ_seq k ω - θStar) (μ_seq k ω - μStar) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Y_avg]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hdiff_θ : ndaAvg (fun k ↦ θ_seq k ω) n - θStar =
          (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (θ_seq k ω - θStar) := by
        rw [ndaAvg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ hn_pos.ne']
      have hdiff_μ : ndaAvg (fun k ↦ μ_seq k ω) n - μStar =
          (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (μ_seq k ω - μStar) := by
        rw [ndaAvg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ hn_pos.ne']
      have hsc : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        nth_rw 2 [← Real.mul_self_sqrt hn_pos.le]
        field_simp [hsq_pos.ne']
      dsimp only [Y_avg]
      rw [hdiff_θ, hdiff_μ, jointVec_smul, ← jointVec_sum, smul_smul, hsc]
  let R_diff (n : ℕ) (ω : Ω) : EucV (s + m) :=
    Y_avg n ω - (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, Δ k ω
  have hY_sm (n : ℕ) : StronglyMeasurable (Y_avg n) := by
    rw [funext (hY_eq n)]
    have hsum : StronglyMeasurable fun ω ↦
        ∑ k ∈ Finset.range n, jointVec (θ_seq k ω - θStar) (μ_seq k ω - μStar) :=
      Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
        continuous_jointVec.comp_stronglyMeasurable <|
          ((hθ_sm k).sub stronglyMeasurable_const).prodMk
          ((hμ_sm k).sub stronglyMeasurable_const)
    exact hsum.const_smul (√(n : ℝ))⁻¹
  have hR_sm (n : ℕ) : StronglyMeasurable (R_diff n) := by
    have hsum : StronglyMeasurable fun ω ↦ ∑ k ∈ Finset.range n, Δ k ω :=
      Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ hΔ_sm k
    exact (hY_sm n).sub (hsum.const_smul (√(n : ℝ))⁻¹)
  have hR_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ R_diff n ω) atTop (𝓝 0) := by
    filter_upwards [hident] with ω ⟨N, hN⟩
    let K_ω : ℝ := ∑ k ∈ Finset.range N,
      ‖jointVec (θ_seq k ω - θStar) (μ_seq k ω - μStar) - Δ k ω‖
    refine squeeze_zero_norm (fun n ↦ ?_) (by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const K_ω)
    dsimp only [R_diff]
    rw [hY_eq, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    have htail0 : ∑ k ∈ Finset.Ico (min n N) n,
        ‖jointVec (θ_seq k ω - θStar) (μ_seq k ω - μStar) - Δ k ω‖ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkN : N ≤ k := by
        have hk_pair := Finset.mem_Ico.mp hk
        have hnN : N ≤ n := by omega
        simpa [Nat.min_eq_right hnN] using hk_pair.1
      obtain ⟨ha₁, _, _, _, ha₂, _, _, _⟩ := hN k hkN
      have hn₁ : θ_seq k ω - θStar ∈ activeNullspace A b θStar :=
        mem_activeNullspace_iff.mpr fun j hj ↦ by
          rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, ha₁ j hj,
            mem_activeFinset_iff.mp hj, sub_self]
      have hn₂ : μ_seq k ω - μStar ∈ activeNullspace C d μStar :=
        mem_activeNullspace_iff.mpr fun j hj ↦ by
          rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, ha₂ j hj,
            mem_activeFinset_iff.mp hj, sub_self]
      have hp₁ : activeProjector A b θStar (θ_seq k ω - θStar) = θ_seq k ω - θStar := by
        rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_eq_self_iff.mpr hn₁
      have hp₂ : activeProjector C d μStar (μ_seq k ω - μStar) = μ_seq k ω - μStar := by
        rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_eq_self_iff.mpr hn₂
      dsimp only [Δ]; rw [hp₁, hp₂, sub_self, norm_zero]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.min_le_left n N), htail0, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.min_le_right n N))
      fun _ _ _ ↦ norm_nonneg _
  have hR_prob : ∀ ε₀ > 0, Tendsto (fun n ↦ P.real {ω | ε₀ ≤ ‖R_diff n ω‖}) atTop (𝓝 0) := by
    have hm := MeasureTheory.tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hR_sm n).aestronglyMeasurable) hR_ae
    rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hm
    simpa only [sub_zero] using hm
  have hjoint_clt : TendstoInDistribution Y_avg atTop id (fun _ ↦ P)
      (mvG 0 (blockDiagMatrix SigmaG SigmaH)) :=
    MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt_Δ
      (fun n ↦ (hY_sm n).aestronglyMeasurable.aemeasurable)
      fun ε₀ hε₀ ↦ (hR_prob ε₀ hε₀).congr fun n ↦ by
        congr 1
  -- Marginal CLT for `θ̄_n` via `continuous_jointFst` and block-diagonal Gaussian marginalization
  have hSigma_psd : SigmaG.PosSemidef ∧ SigmaH.PosSemidef := by
    let Q_m := projHessianPseudoInvMatrix A b f θStar
    let R_m := projHessianPseudoInvMatrix C d (isVarObj A b ℙ₀ G ℓ θStar) μStar
    let K_m := blockDiagMatrix Q_m R_m
    have hK_symm : K_m.IsSymm := (blockDiagMatrix_isSymm Q_m R_m).mpr
      ⟨isSymm_projHessianPseudoInvMatrix hHf_symm, isSymm_projHessianPseudoInvMatrix hHv_symm⟩
    have hblock_psd : (K_m * S_mat * K_m).PosSemidef := by
      have hct : K_m.conjTranspose = K_m := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hK_symm
      nth_rw 2 [← hct]; exact hS_psd.mul_mul_conjTranspose_same K_m
    have hblock_eq : K_m * S_mat * K_m = blockDiagMatrix SigmaG SigmaH := by
      dsimp only [K_m, S_mat, SigmaG, SigmaH, Q_m, R_m]
      rw [sigmaStarMatrix_def, blockDiagMatrix_mul, blockDiagMatrix_mul,
        sigmaGStarMatrix_def, sigmaHStarMatrix_def]
    exact (blockDiagMatrix_posSemidef SigmaG SigmaH).mp (hblock_eq ▸ hblock_psd)
  have hcont := hjoint_clt.continuous_comp continuous_jointFst
  have hmap := map_jointFst_multivariateGaussian_blockDiag hSigma_psd.1 hSigma_psd.2
  have hpm : (⟨(mvG (0 : EucV (s + m)) (blockDiagMatrix SigmaG SigmaH)).map (jointFst ∘ id),
        inferInstance⟩ : ProbabilityMeasure (EucV s)) =
      ⟨(mvG (0 : EucV s) SigmaG).map id, inferInstance⟩ :=
    Subtype.ext (by simp only [Function.comp_id, Measure.map_id]; exact hmap)
  have hmarg_eq : (fun (n : ℕ) ω ↦ √(n : ℝ) • (ndaAvg (fun k ↦ θ_seq k ω) n - θStar)) =
      fun (n : ℕ) ω ↦ jointFst (Y_avg n ω) := by
    ext n ω : 2; dsimp only [Y_avg]; rw [← jointVec_smul, jointFst_jointVec]
  exact ⟨hjoint_clt, hmarg_eq ▸ ⟨hcont.forall_aemeasurable, aemeasurable_id, hpm ▸ hcont.tendsto⟩⟩

/-! ### 3. Corollary 5.10: Projected-Gradient Asymptotic Normality and Optimal Variance -/

/-- **Corollary 5.10 (`arXiv:2504.03560`)**: under the hypotheses of Theorem 5.9 (`thm_asymp_norm`),
the projected true gradient along the Cesàro-averaged iterates satisfies
`√n • P_{A_a*} ∇f(θ̄_n) →ᵈ N(0, Var_{ℙ_{μ*}}(P_{A_a*} G_{μ*}(θ*, ·)))`, and `μ*` uniquely minimizes
the asymptotic covariance trace `μ ↦ tr(Var_{ℙ_μ}(P_{A_a*} G_μ(θ*, ·))) = projISVarTrace(ℙ_μ)` over
`polyhedron C d`. -/
theorem cor_asymp_norm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hSO : AssumptionSO A b f θStar)
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hRegI : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hRegII : AssumptionRegII A b C d ℙ₀ f G ℓ θStar μStar)
    (hRegIII : AssumptionRegIII A b C d ℙ₀ f G ℓ θStar μStar)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hG_int : Integrable (G θStar) ℙ₀)
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom)
    (hRegIV : AssumptionRegIV ℱ P A b C d ℙ₀ ℙ_IS f G ℓ
      (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀ θStar μStar) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) •
        activeProjector A b θStar (gradient f (ndaAvg (fun k ↦ θ_seq k ω) n)))
      atTop id (fun _ ↦ P)
      (mvG 0 (covM ((ℙ_IS μStar).map
        (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μStar θStar x))))) ∧
    IsMinOn (fun μ ↦ (covM ((ℙ_IS μ).map
      (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)))).trace)
      (polyhedron C d) μStar ∧
    IsMinOn (fun μ ↦ projISVarTrace A b ℙ₀ (ℙ_IS μ) G θStar) (polyhedron C d) μStar ∧
    ∀ μ ∈ polyhedron C d, μ ≠ μStar →
      projISVarTrace A b ℙ₀ (ℙ_IS μStar) G θStar < projISVarTrace A b ℙ₀ (ℙ_IS μ) G θStar := by
  dsimp only
  have hmarg := (thm_asymp_norm hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hRegI hRegII hRegIII hG_meas
    hℓ_meas hmean hAdapt hRegIV).2
  have := hF.isProb μStar hIS.mem_polyhedron
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite ℙ₀ (ℙ_IS μStar)
  have hG_m_θ : Measurable (G θStar) := hG_meas.comp (measurable_const.prodMk measurable_id)
  have hG_lp : MemLp (paramISStochGrad G ℓ μStar θStar) 2 (ℙ_IS μStar) := by
    rw [memLp_two_iff_integrable_sq_norm (by
      rw [paramISStochGrad_def]
      exact ((hF.measurable_ℓ μStar hIS.mem_polyhedron).smul hG_m_θ).aestronglyMeasurable)]
    refine ((integrable_rnDeriv_smul_iff (hF.absCont μStar hIS.mem_polyhedron)).mpr
      (hIS.integrable_G_sq θStar hSO.mem_polyhedron μStar
        (hIS.polyhedron_subset_domain hIS.mem_polyhedron))).congr ?_
    filter_upwards [hF.rnDeriv_ae_eq μStar hIS.mem_polyhedron] with x hx
    rw [smul_eq_mul, hx, paramISStochGrad_apply, norm_smul,
      Real.norm_of_nonneg (hF.nonneg_ℓ x μStar)]; ring
  have hpg_clt := hSO.projected_gradient_clt hG_lp hmarg
    (ProbabilityTheory.HasLaw.id (μ := mvG 0 (sigmaGStarMatrix A b ℙ_IS f G ℓ θStar μStar)))
    (ProbabilityTheory.HasLaw.id (μ := mvG 0 (covM ((ℙ_IS μStar).map
      (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μStar θStar x))))))
  have htrace_eq {μ : EucV m} (hμ : μ ∈ polyhedron C d) :
      (covM ((ℙ_IS μ).map
        (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)))).trace =
        isVarObj A b ℙ₀ G ℓ θStar μ ∧
      projISVarTrace A b ℙ₀ (ℙ_IS μ) G θStar = isVarObj A b ℙ₀ G ℓ θStar μ := by
    have hY := memLp_two_activeProjector_paramISStochGrad hF hμ A b hG_m_θ
      (hIS.integrable_G_sq θStar hSO.mem_polyhedron μ (hIS.polyhedron_subset_domain hμ))
    exact projISVarTrace_eq_isVarObj_at_opt hF hμ A b hY hG_int
      (hmean θStar hSO.mem_polyhedron) hSO.fact_optimality_conditions.2
  have hmin_v : IsMinOn (isVarObj A b ℙ₀ G ℓ θStar) (polyhedron C d) μStar :=
    fun μ hμ ↦ if hne : μ = μStar then hne ▸ le_rfl else (hIS.unique_minimizer μ hμ hne).le
  refine ⟨hpg_clt, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_, fun μ hμ hne ↦ ?_⟩
  · change (covM ((ℙ_IS μStar).map
        (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μStar θStar x)))).trace ≤
      (covM ((ℙ_IS μ).map
        (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)))).trace
    rw [(htrace_eq hIS.mem_polyhedron).1, (htrace_eq hμ).1]
    exact hmin_v hμ
  · change projISVarTrace A b ℙ₀ (ℙ_IS μStar) G θStar ≤ projISVarTrace A b ℙ₀ (ℙ_IS μ) G θStar
    rw [(htrace_eq hIS.mem_polyhedron).2, (htrace_eq hμ).2]
    exact hmin_v hμ
  · rw [(htrace_eq hIS.mem_polyhedron).2, (htrace_eq hμ).2]
    exact hIS.unique_minimizer μ hμ hne

end Papers.arxiv_2504_03560
