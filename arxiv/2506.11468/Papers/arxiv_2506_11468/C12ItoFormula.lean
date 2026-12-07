module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: De-xuan Xu, Zhun Gou, Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468, https://arxiv.org/abs/2506.11468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11468.C12ItoBounds

/-!
# General `C^{1,2}` and Quadratic Itô Expectation Formulas Along State Trajectories

Combines the dyadic discretization identity `c12_step_id` with the `L¹`-error integrability
`c12Error_integrable` and asymptotic vanishing `c12_lim_helpers` to establish the general
`C^{1,2}` Itô expectation formula `integral_c12_trajectory`, its specialization
`integral_inner_selfAdjoint_trajectory` to quadratic forms `⟪Π(t) x, x⟫`, and running-cost
integrability `integrable_quad_runningCost`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.11468».integral_c12_trajectory`: general `C^{1,2}` Itô expectation identity
  along `IsStateTrajectory`.
* `Papers.«arxiv-2506.11468».isC12ValueFunction_quad`: `C^{1,2}` regularity and growth for
  time-dependent self-adjoint quadratic value functions.
* `Papers.«arxiv-2506.11468».integral_inner_selfAdjoint_trajectory`: quadratic Itô expectation
  identity along `IsStateTrajectory`.
* `Papers.«arxiv-2506.11468».integrable_quad_runningCost`: pathwise and `L¹(μP)` integrability
  of quadratic running costs along admissible controls and trajectories.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Proposition 2.1 (Eq. (5)–Eq. (6), lines 231–248): `integral_c12_trajectory`.
* Lines 266–271: `isC12ValueFunction_quad`, `integral_inner_selfAdjoint_trajectory`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped NNReal ENNReal InnerProductSpace lp Topology Interval

namespace Papers.arxiv_2506_11468

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

/-- **General `C^{1,2}` Itô expectation formula along state trajectories**: for any
`V : ℝ → JointStateSpace → ℝ` satisfying `IsC12ValueFunction P V Vt` and any state trajectory `x`
driven by `(W, u₁, u₂)`, `E[V(T, x_T)] - V(0, x₀) = E[∫_0^T (∂_t V + ℒ_{u¹ u²} V)(s, x_s) ds]`.
-/
theorem integral_c12_trajectory
    {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W)
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x)
    {V Vt : ℝ → JointStateSpace → ℝ} (hV : IsC12ValueFunction P V Vt) :
    (∫ ω, V (P.T : ℝ) (x P.T ω) ∂μP) - V 0 x₀ =
      ∫ ω, (∫ s in Icc (0 : ℝ) P.T,
        (Vt s (x s.toNNReal ω) +
          gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
            (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) ∂μP := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  have hV' := hV
  obtain ⟨hVt, hVx_diff, hVxx_diff, hVt_cont, hVx_cont, hVxx_cont,
    ⟨Ct, hCt_nn, hCt⟩, ⟨Cx, hCx_nn, hCx⟩, ⟨Cxx, hCxx_nn, hCxx⟩⟩ := hV'
  have hI := hW.noiseOp_comp hβ P
  have hW0 : ∀ ω, W 0 ω = 0 := hW.eval_zero
  have hV_eval_int : ∀ {r : ℝ≥0}, r ≤ P.T → Integrable (fun ω ↦ V (r : ℝ) (x r ω)) μP :=
    fun hr ↦ integrable_c12_eval hx.1 hV hr
  obtain ⟨_, hb₀_ae_all, _⟩ := b₀_integrableOn_and_sq_le (ε := ε) hx.1 hu₁ hu₂
  obtain ⟨hG_ae, hG_int⟩ := integrable_c12_generator hx.1 hu₁ hu₂ hV
  have hstep := fun m ↦ c12_step_id hβ hx hW0 hI (fun _ _ ↦ rfl) hVt hVx_diff hVxx_diff
    hVt_cont hVxx_cont hCxx_nn hCx hCxx hV_eval_int (hb₀_ae_all.mono fun _ h ↦ h.1)
    hG_ae hG_int m
  have hint := fun m ↦ c12Error_integrable hβ hu₁ hu₂ hx hI (fun _ _ ↦ rfl)
    hVt_cont hVx_cont hVxx_cont hCt_nn hCx_nn hCxx_nn hCt hCx hCxx m
  obtain ⟨hL1, hL2, hL3a, hL3b, hL4, hL5⟩ := c12_lim_helpers hβ hu₁ hu₂ hx hI (fun _ _ ↦ rfl)
    hVt_cont hVx_cont hVxx_cont hCt_nn hCx_nn hCxx_nn hCt hCx hCxx
  have hL : Tendsto (fun m ↦
      (∫ ω, c12Error1 P.T Vt x m ω ∂μP) +
      (∫ ω, c12Error2 P.T V x (trajDriftProcess P ε x u₁ u₂) m ω ∂μP) +
      (∫ ω, c12Error3a P.T V x (trajDriftProcess P ε x u₁ u₂) m ω ∂μP) +
      (∫ ω, c12Error3b P.T V x (trajDriftProcess P ε x u₁ u₂)
        (fun t ω ↦ noiseOp P (W t ω)) m ω ∂μP) +
      (∫ ω, c12Error4 P.T V x m ω ∂μP) +
      (∫ ω, c12Error5 P (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
        V x m ω ∂μP)) atTop (𝓝 0) := by
    simpa only [add_zero] using ((((hL1.add hL2).add hL3a).add hL3b).add hL4).add hL5
  have hsum_lim : Tendsto (fun m ↦
      ∫ ω, (c12Error1 P.T Vt x m ω +
        c12Error2 P.T V x (trajDriftProcess P ε x u₁ u₂) m ω +
        c12Error3a P.T V x (trajDriftProcess P ε x u₁ u₂) m ω +
        c12Error3b P.T V x (trajDriftProcess P ε x u₁ u₂)
          (fun t ω ↦ noiseOp P (W t ω)) m ω +
        c12Error4 P.T V x m ω +
        c12Error5 P (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          V x m ω) ∂μP) atTop (𝓝 0) := by
    refine hL.congr fun m ↦ ?_
    obtain ⟨hi1, hi2, hi3a, hi3b, hi4, hi5⟩ := hint m
    rw [integral_add ((((hi1.fun_add hi2).fun_add hi3a).fun_add hi3b).fun_add hi4) hi5,
      integral_add (((hi1.fun_add hi2).fun_add hi3a).fun_add hi3b) hi4,
      integral_add ((hi1.fun_add hi2).fun_add hi3a) hi3b,
      integral_add (hi1.fun_add hi2) hi3a,
      integral_add hi1 hi2]
  have hconst_lim : Tendsto (fun _ : ℕ ↦
      (∫ ω, V (P.T : ℝ) (x P.T ω) ∂μP) - V 0 x₀ -
        (∫ ω, (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
          gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
            (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) ∂μP)) atTop (𝓝 0) :=
    hsum_lim.congr fun m ↦ (hstep m).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst_lim)

/-- Regularity and quadratic-growth verification (`IsC12ValueFunction`) for time-dependent
self-adjoint quadratic value functions `V(t, y) = ⟪PiOp t y, y⟫_ℝ + q t`. -/
theorem isC12ValueFunction_quad {P : TeamGameParams}
    {PiOp PiOp' : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hPi_deriv : ∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt PiOp (PiOp' t) (Icc (0 : ℝ) P.T) t)
    (hPi'_cont : ContinuousOn PiOp' (Icc (0 : ℝ) P.T))
    (hPi_sa : ∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (PiOp t))
    {q g : ℝ → ℝ}
    (hq_deriv : ∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt q (-g t) (Icc (0 : ℝ) P.T) t)
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) P.T)) :
    IsC12ValueFunction P (fun t y ↦ ⟪PiOp t y, y⟫_ℝ + q t)
      (fun t y ↦ ⟪PiOp' t y, y⟫_ℝ - g t) := by
  have hPi_cont : ContinuousOn PiOp (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hPi_deriv t ht).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hPi_cont
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hPi'_cont
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let C := max M 0; let C' := max M' 0; let Cg := max Mg 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hPi_bd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T) : ‖PiOp t‖ ≤ C :=
    (hM t ht).trans (le_max_left _ _)
  have hPi'_bd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T) : ‖PiOp' t‖ ≤ C' :=
    (hM' t ht).trans (le_max_left _ _)
  have hg_bd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T) : ‖g t‖ ≤ Cg :=
    (hMg t ht).trans (le_max_left _ _)
  have hmem1 :
      MapsTo Prod.fst (Icc (0 : ℝ) P.T ×ˢ (univ : Set JointStateSpace)) (Icc (0 : ℝ) P.T) :=
    fun _ hp ↦ hp.1
  refine ⟨fun t ht y ↦ ?_,
    fun t ht y ↦ (hasFDerivAt_inner_selfAdjoint (hPi_sa t ht) (q t) y).differentiableAt,
    fun t ht ↦ by
      rw [stateGrad_quad (hPi_sa t ht) (q t)]
      exact ((2 : ℝ) • PiOp t).differentiable,
    (((hPi'_cont.comp continuousOn_fst hmem1).clm_apply
      continuousOn_snd).inner continuousOn_snd).sub (hg_cont.comp continuousOn_fst hmem1),
    ((((hPi_cont.comp continuousOn_fst hmem1).const_smul (2 : ℝ)).clm_apply
      continuousOn_snd).congr fun p hp ↦ by
        dsimp only; rw [stateGrad_quad (hPi_sa p.1 hp.1) (q p.1)]; rfl),
    (((hPi_cont.comp continuousOn_fst hmem1).const_smul (2 : ℝ)).congr fun p hp ↦ by
      dsimp only; rw [stateHessOp_quad (hPi_sa p.1 hp.1) (q p.1) p.2]; rfl),
    ⟨C' + Cg, add_nonneg hC' (le_max_right _ _), fun t ht y ↦ by
      have h1 : |⟪PiOp' t y, y⟫_ℝ| ≤ C' * ‖y‖ ^ 2 := (abs_real_inner_le_norm _ _).trans <| by
        have h := ((PiOp' t).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (hPi'_bd ht) (norm_nonneg y))
        calc ‖PiOp' t y‖ * ‖y‖ ≤ (C' * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right h (norm_nonneg y)
          _ = C' * ‖y‖ ^ 2 := by ring
      have h2 : |g t| ≤ Cg := hg_bd ht
      have htri := abs_sub (⟪PiOp' t y, y⟫_ℝ) (g t)
      have hsq : 0 ≤ C' * ‖y‖ ^ 2 := mul_nonneg hC' (sq_nonneg ‖y‖)
      have hpos : 0 ≤ C' + Cg * ‖y‖ ^ 2 := by positivity
      linarith⟩,
    ⟨2 * C, mul_nonneg zero_le_two (le_max_right _ _), fun t ht y ↦ by
      rw [stateGrad_quad (hPi_sa t ht) (q t)]
      have h : ‖((2 : ℝ) • PiOp t) y‖ ≤ 2 * C * ‖y‖ :=
        (((2 : ℝ) • PiOp t).le_opNorm y).trans (mul_le_mul_of_nonneg_right (by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two]
          exact mul_le_mul_of_nonneg_left (hPi_bd ht) zero_le_two) (norm_nonneg y))
      have hC_nn : 0 ≤ C := le_max_right _ _
      linarith⟩,
    ⟨2 * C, mul_nonneg zero_le_two (le_max_right _ _), fun t ht y ↦ by
      rw [stateHessOp_quad (hPi_sa t ht) (q t) y, norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hPi_bd ht) zero_le_two⟩⟩
  have h1 : HasDerivWithinAt (fun s ↦ ⟪PiOp s y, y⟫_ℝ) ⟪PiOp' t y, y⟫_ℝ (Icc (0 : ℝ) P.T) t := by
    have hd := ((InnerProductSpace.toDual ℝ JointStateSpace y).hasFDerivAt).comp_hasDerivWithinAt t
      ((hPi_deriv t ht).clm_apply (hasDerivWithinAt_const t (Icc (0 : ℝ) P.T) y))
    refine (hd.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply]
      exact real_inner_comm _ _
    · simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply]
      exact real_inner_comm _ _
    · simp only [InnerProductSpace.toDual_apply_apply, map_zero, add_zero]
      exact real_inner_comm _ _
  exact (h1.add (hq_deriv t ht)).congr_deriv (sub_eq_add_neg _ _).symm

/-- **Quadratic Itô expectation formula along state trajectories**: for a continuously
differentiable family `PiOp : ℝ → JointStateSpace →L[ℝ] JointStateSpace` of self-adjoint operators
on `[0, P.T]`, the expected change in `⟪PiOp(t) x_t, x_t⟫` equals the expected integral of the
quadratic generator. -/
theorem integral_inner_selfAdjoint_trajectory
    {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W)
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x)
    {PiOp PiOp' : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hPi_deriv : ∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt PiOp (PiOp' t) (Icc (0 : ℝ) P.T) t)
    (hPi'_cont : ContinuousOn PiOp' (Icc (0 : ℝ) P.T))
    (hPi_sa : ∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (PiOp t)) :
    (∫ ω, ⟪PiOp (P.T : ℝ) (x P.T ω), x P.T ω⟫_ℝ ∂μP) - ⟪PiOp 0 x₀, x₀⟫_ℝ =
      ∫ ω, (∫ s in Icc (0 : ℝ) P.T,
        (⟪PiOp' s (x s.toNNReal ω), x s.toNNReal ω⟫_ℝ +
          ⟪(2 : ℝ) • PiOp s (x s.toNNReal ω),
            driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
              controlOp₂ P (u₂ s.toNNReal ω)⟫_ℝ +
          (PiOp s ∘L (noiseOp P ∘L
            jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
            (noiseOp P).adjoint)).operatorTrace)) ∂μP := by
  have hV_c12 := isC12ValueFunction_quad hPi_deriv hPi'_cont hPi_sa
    (fun t _ ↦ by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) P.T) (0 : ℝ))
    (continuousOn_const (c := (0 : ℝ)))
  have h0 := integral_c12_trajectory hβ hu₁ hu₂ hW hx hV_c12
  simp only [add_zero, sub_zero] at h0
  refine h0.trans (integral_congr_ae (Eventually.of_forall fun ω ↦
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_))
  have hgq := gameGenerator_quad P ε
    (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
    (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (hPi_sa s hs) 0 (x s.toNNReal ω)
  simp only [add_zero] at hgq
  rw [hgq]; ring

/-- Pathwise and `L¹(μP)` integrability of quadratic running-cost integrands along a state
trajectory and admissible controls. -/
theorem integrable_quad_runningCost
    {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsProbabilityMeasure μP]
    {x : ℝ≥0 → Ω → JointStateSpace} (hx : HasContinuousSupMoment ℱ μP P.T 2 x)
    {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    (Qop : JointStateSpace →L[ℝ] JointStateSpace) (c₁ c₂ : ℝ) :
    (∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦
      ⟪Qop (x s.toNNReal ω), x s.toNNReal ω⟫_ℝ +
        c₁ * ⟪u₁ s.toNNReal ω, u₁ s.toNNReal ω⟫_ℝ +
        c₂ * ⟪u₂ s.toNNReal ω, u₂ s.toNNReal ω⟫_ℝ) (Icc (0 : ℝ) P.T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) P.T,
      (⟪Qop (x s.toNNReal ω), x s.toNNReal ω⟫_ℝ +
        c₁ * ⟪u₁ s.toNNReal ω, u₁ s.toNNReal ω⟫_ℝ +
        c₂ * ⟪u₂ s.toNNReal ω, u₂ s.toNNReal ω⟫_ℝ)) μP :=
  integrable_setIntegral_Icc_of_le_sSup_add_controls hx hu₁ hu₂
    (f := fun s ω ↦
      ⟪Qop (x s ω), x s ω⟫_ℝ + c₁ * ⟪u₁ s ω, u₁ s ω⟫_ℝ + c₂ * ⟪u₂ s ω, u₂ s ω⟫_ℝ)
    (fun t ht ↦ (((Qop.continuous.comp_stronglyMeasurable (hx.isStronglyProgressiveOn t ht)).inner
      (hx.isStronglyProgressiveOn t ht)).add
      (stronglyMeasurable_const.mul ((hu₁.1 t ht).inner (hu₁.1 t ht)))).add
      (stronglyMeasurable_const.mul ((hu₂.1 t ht).inner (hu₂.1 t ht))))
    (C₀ := 0) (C₁ := ‖Qop‖) (C₂ := |c₁|) (C₃ := |c₂|) fun ω s hs ↦ by
      have hx_le := norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
        (hx.continuousOn_path ω)
      have h1 : |⟪Qop (x s.toNNReal ω), x s.toNNReal ω⟫_ℝ| ≤
          ‖Qop‖ * (sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)) ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hq := (Qop.le_opNorm (x s.toNNReal ω)).trans
          (mul_le_mul_of_nonneg_left hx_le (norm_nonneg Qop))
        calc ‖Qop (x s.toNNReal ω)‖ * ‖x s.toNNReal ω‖
            ≤ (‖Qop‖ * sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)) *
                sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T) :=
              mul_le_mul hq hx_le (norm_nonneg _)
                (mul_nonneg (norm_nonneg Qop) ((norm_nonneg _).trans hx_le))
          _ = ‖Qop‖ * (sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)) ^ 2 := by ring
      have h2 : |c₁ * ⟪u₁ s.toNNReal ω, u₁ s.toNNReal ω⟫_ℝ| = |c₁| * ‖u₁ s.toNNReal ω‖ ^ 2 := by
        rw [abs_mul, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖u₁ s.toNNReal ω‖)]
      have h3 : |c₂ * ⟪u₂ s.toNNReal ω, u₂ s.toNNReal ω⟫_ℝ| = |c₂| * ‖u₂ s.toNNReal ω‖ ^ 2 := by
        rw [abs_mul, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖u₂ s.toNNReal ω‖)]
      have htri1 := abs_add_le
        (⟪Qop (x s.toNNReal ω), x s.toNNReal ω⟫_ℝ + c₁ * ⟪u₁ s.toNNReal ω, u₁ s.toNNReal ω⟫_ℝ)
        (c₂ * ⟪u₂ s.toNNReal ω, u₂ s.toNNReal ω⟫_ℝ)
      have htri2 := abs_add_le
        ⟪Qop (x s.toNNReal ω), x s.toNNReal ω⟫_ℝ (c₁ * ⟪u₁ s.toNNReal ω, u₁ s.toNNReal ω⟫_ℝ)
      linarith

end Papers.arxiv_2506_11468
