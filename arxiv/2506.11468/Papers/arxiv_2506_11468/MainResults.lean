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

public import Papers.arxiv_2506_11468.NashVerification
public import Papers.arxiv_2506_11468.RiccatiExistence

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Bases
import Papers.arxiv_2506_11468.Tikhonov

/-!
# End-to-End Two-Team Graphon Differential Game Equilibrium Results and Witnesses

Synthesizes the coupled Riccati existence theory (`RiccatiExistence`), dynamic programming
verification (`NashVerification`), and Q-Wiener state dynamics (`Dynamics`) for the two-team
linear-quadratic graphon differential game (`arXiv:2506.11468v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Small-coupling Riccati existence in `DiagSelfAdjointOp` and `IsCoupledRiccatiSolution`**
   (`Papers.«arxiv-2506.11468».thm_exists_bigRiccati_smallEps`,
   `Papers.«arxiv-2506.11468».thm_exists_coupledRiccati_smallEps_sol`):
   `C¹([0, P.T]; 𝒟)` solutions to Eq. (12) and `IsCoupledRiccatiSolution` solutions to
   Eq. (10) for small coupling `|ε| ≤ ε₀`.
2. **Small-coupling feedback Nash equilibrium and value identification**
   (`Papers.«arxiv-2506.11468».thm_exists_feedbackNash_value_smallEps`,
   `Papers.«arxiv-2506.11468».thm_exists_feedbackNashEquilibrium_smallEps`):
   for sufficiently small `|ε| ≤ ε₀`, continuous linear feedback strategies solve the closed-loop
   feedback Nash game with explicit quadratic-plus-trace equilibrium values.
3. **Decoupled open-loop two-team Nash equilibrium at `ε = 0`**
   (`Papers.«arxiv-2506.11468».thm_openLoopNash_zeroCoupling`):
   at zero cross-team coupling `ε = 0`, decoupled single-team Riccati equations yield an open-loop
   two-team Nash equilibrium (`IsTwoTeamNashEquilibrium`).
4. **Concrete infinite-dimensional witness and joint non-vacuity**
   (`Papers.«arxiv-2506.11468».standardGameParamsExample`,
   `Papers.«arxiv-2506.11468».exists_unitCoupling_witness`,
   `Papers.«arxiv-2506.11468».exists_concrete_game_equilibria`):
   jointly realizes all game, Q-Wiener, local unit-coupling contraction, small-coupling feedback,
   and zero-coupling open-loop equilibrium hypotheses on `TeamSpace = L²([0, 1], ℝ)`.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Problem 1.1 (`LQSNDGBGFT.tex:96–102`): `thm_openLoopNash_zeroCoupling`.
* Theorem 2.1 (Eq. (10)) and Theorem 3.2 (Eq. (12)):
  `thm_exists_bigRiccati_smallEps`, `thm_exists_coupledRiccati_smallEps_sol`,
  `thm_exists_feedbackNash_value_smallEps`, `thm_exists_feedbackNashEquilibrium_smallEps`.
* Theorem 3.1 (`LQSNDGBGFT.tex:368–381`): `exists_unitCoupling_witness`.

## Formalization notes

Problem 1.1 (`LQSNDGBGFT.tex:96–102`) literally defines open-loop Nash
(`IsTwoTeamNashEquilibrium`), while Proposition 2.1 (line 252) and Theorem 2.1
(lines 297–322) evaluate `ū²_s = K̄₂(s, x_s)` along the deviated trajectory `x_s`
(closed-loop `IsFeedbackNashEquilibrium`). Literal open-loop `IsTwoTeamNashEquilibrium` is
false for `ε ≠ 0` under `TeamGameParams.IsStandard` (disproved in `OpenLoopDisproof.lean`);
see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped unitInterval NNReal ENNReal InnerProductSpace lp Topology
open scoped Papers.arxiv_2506_11468

namespace Papers.arxiv_2506_11468

/-! ### Section 1: Small-coupling Riccati solutions and Nash equilibria -/

section SmallCouplingResults

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

private lemma symmPart_isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) : IsSelfAdjoint ((1 / 2 : ℝ) • (T + T.adjoint)) := by
  rw [isSelfAdjoint_iff', map_smul, map_add, adjoint_adjoint, add_comm]

private lemma symmPart_eq_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    (1 / 2 : ℝ) • (T + T.adjoint) = T := by
  rw [hT.adjoint_eq, ← two_smul ℝ T, smul_smul]; norm_num

private lemma continuousOn_blockOpDiag {s : Set ℝ}
    {S₁ S₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (h₁ : ContinuousOn S₁ s) (h₂ : ContinuousOn S₂ s) :
    ContinuousOn (fun t ↦ blockOp (S₁ t) 0 0 (S₂ t)) s := by
  have hc1 : ContinuousOn (fun t ↦
      WithLp.inlL 2 ℝ JointStateSpace JointStateSpace ∘L
        (S₁ t ∘L WithLp.fstL 2 ℝ JointStateSpace JointStateSpace)) s :=
    (ContinuousLinearMap.compL ℝ FourTeamSpace JointStateSpace FourTeamSpace
      (WithLp.inlL 2 ℝ JointStateSpace JointStateSpace)).continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ FourTeamSpace JointStateSpace
        JointStateSpace).flip (WithLp.fstL 2 ℝ JointStateSpace
        JointStateSpace)).continuous.comp_continuousOn h₁)
  have hc2 : ContinuousOn (fun t ↦
      WithLp.inrL 2 ℝ JointStateSpace JointStateSpace ∘L
        (S₂ t ∘L WithLp.sndL 2 ℝ JointStateSpace JointStateSpace)) s :=
    (ContinuousLinearMap.compL ℝ FourTeamSpace JointStateSpace FourTeamSpace
      (WithLp.inrL 2 ℝ JointStateSpace JointStateSpace)).continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ FourTeamSpace JointStateSpace
        JointStateSpace).flip (WithLp.sndL 2 ℝ JointStateSpace
        JointStateSpace)).continuous.comp_continuousOn h₂)
  simpa only [blockOp_def, zero_comp, add_zero, zero_add] using hc1.fun_add hc2

private lemma continuousOn_coupledRiccatiBlocks (P : TeamGameParams) (ε : ℝ) {s : Set ℝ}
    {Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hsa₁ : ∀ t ∈ s, IsSelfAdjoint (Pi₁ t)) (hsa₂ : ∀ t ∈ s, IsSelfAdjoint (Pi₂ t))
    (h₁ : ContinuousOn Pi₁ s) (h₂ : ContinuousOn Pi₂ s) :
    ContinuousOn (fun t ↦ coupledRiccatiBlock₁ P ε (Pi₁ t) (Pi₂ t)) s ∧
    ContinuousOn (fun t ↦ coupledRiccatiBlock₂ P ε (Pi₁ t) (Pi₂ t)) s := by
  let S₁ : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun t ↦ (1 / 2 : ℝ) • (Pi₁ t + (Pi₁ t).adjoint)
  let S₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun t ↦ (1 / 2 : ℝ) • (Pi₂ t + (Pi₂ t).adjoint)
  have hS₁ : ContinuousOn S₁ s := (continuousOn_const (c := (1 / 2 : ℝ))).smul
    (h₁.add (ContinuousLinearMap.adjoint.isometry.continuous.comp_continuousOn h₁))
  have hS₂ : ContinuousOn S₂ s := (continuousOn_const (c := (1 / 2 : ℝ))).smul
    (h₂.add (ContinuousLinearMap.adjoint.isometry.continuous.comp_continuousOn h₂))
  let Φ : ℝ → DiagSelfAdjointOp := fun t ↦
    diagSelfAdjointMk (S₁ t) (S₂ t) (symmPart_isSelfAdjoint (Pi₁ t))
      (symmPart_isSelfAdjoint (Pi₂ t))
  have hΦ_coe : ContinuousOn (fun t ↦ (Φ t : FourTeamSpace →L[ℝ] FourTeamSpace)) s := by
    simpa only [Φ, coe_diagSelfAdjointMk] using continuousOn_blockOpDiag hS₁ hS₂
  have hΦ : ContinuousOn Φ s :=
    continuousOn_iff_continuous_domRestrict.mpr <| continuous_induced_rng.mpr
      (continuousOn_iff_continuous_domRestrict.mp hΦ_coe)
  let rhsCoe : ℝ → FourTeamSpace →L[ℝ] FourTeamSpace :=
    fun t ↦ (bigRiccatiRhs P ε (Φ t) : FourTeamSpace →L[ℝ] FourTeamSpace)
  have hRhs : ContinuousOn rhsCoe s := continuous_subtype_val.comp_continuousOn
    ((continuous_bigRiccatiRhs P).comp_continuousOn (hΦ.prodMk continuousOn_const))
  refine ⟨?_, ?_⟩
  · have h11 : ContinuousOn (fun t ↦ (rhsCoe t).blockEntry11) s := by
      simp_rw [blockEntry11_def]
      exact (ContinuousLinearMap.compL ℝ JointStateSpace FourTeamSpace JointStateSpace
        (WithLp.fstL 2 ℝ JointStateSpace JointStateSpace)).continuous.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ JointStateSpace FourTeamSpace FourTeamSpace).flip
          (WithLp.inlL 2 ℝ JointStateSpace JointStateSpace)).continuous.comp_continuousOn hRhs)
    exact h11.congr fun t ht ↦ by
      dsimp only [rhsCoe, Φ, S₁, S₂]
      rw [← DiagSelfAdjointOp.block1_def, block1_bigRiccatiRhs,
        block1_diagSelfAdjointMk, block2_diagSelfAdjointMk,
        symmPart_eq_self (hsa₁ t ht), symmPart_eq_self (hsa₂ t ht)]
  · have h22 : ContinuousOn (fun t ↦ (rhsCoe t).blockEntry22) s := by
      simp_rw [blockEntry22_def]
      exact (ContinuousLinearMap.compL ℝ JointStateSpace FourTeamSpace JointStateSpace
        (WithLp.sndL 2 ℝ JointStateSpace JointStateSpace)).continuous.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ JointStateSpace FourTeamSpace FourTeamSpace).flip
          (WithLp.inrL 2 ℝ JointStateSpace JointStateSpace)).continuous.comp_continuousOn hRhs)
    exact h22.congr fun t ht ↦ by
      dsimp only [rhsCoe, Φ, S₁, S₂]
      rw [← DiagSelfAdjointOp.block2_def, block2_bigRiccatiRhs,
        block1_diagSelfAdjointMk, block2_diagSelfAdjointMk,
        symmPart_eq_self (hsa₁ t ht), symmPart_eq_self (hsa₂ t ht)]

/-- Small-coupling global existence on `[0, P.T]` for the block-diagonal Riccati differential
equation in `DiagSelfAdjointOp`: under the standard parameter regime `P.IsStandard`, there exists
`ε₀ > 0` such that for every `ε ∈ [-ε₀, ε₀]`, `bigRiccatiRhs P ε` admits a `C¹` solution
`Pi : ℝ → DiagSelfAdjointOp` on `[0, P.T]` with `Pi P.T = bigTermCostOp P`. -/
theorem thm_exists_bigRiccati_smallEps {P : TeamGameParams} (hP : P.IsStandard) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀,
      ∃ Pi : ℝ → DiagSelfAdjointOp,
        ContDiffOn ℝ 1 Pi (Icc (0 : ℝ) P.T) ∧ Pi P.T = bigTermCostOp P ∧
        ∀ t ∈ Icc (0 : ℝ) P.T,
          HasDerivWithinAt Pi (bigRiccatiRhs P ε (Pi t)) (Icc (0 : ℝ) P.T) t := by
  obtain ⟨ε₀, hε₀_pos, hex⟩ := thm_exists_coupledRiccati_smallEps hP
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  obtain ⟨Pi₁, Pi₂, hPi₁_c1, hPi₂_c1, hsa, hT₁, hT₂, _, hquad⟩ := hex ε hε
  let S₁ : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun t ↦ (1 / 2 : ℝ) • (Pi₁ t + (Pi₁ t).adjoint)
  let S₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun t ↦ (1 / 2 : ℝ) • (Pi₂ t + (Pi₂ t).adjoint)
  have hS₁_sa : ∀ t : ℝ, IsSelfAdjoint (S₁ t) := fun t ↦ symmPart_isSelfAdjoint (Pi₁ t)
  have hS₂_sa : ∀ t : ℝ, IsSelfAdjoint (S₂ t) := fun t ↦ symmPart_isSelfAdjoint (Pi₂ t)
  have hEq₁ : EqOn S₁ Pi₁ (Icc (0 : ℝ) P.T) := fun t ht ↦ symmPart_eq_self (hsa t ht).1
  have hEq₂ : EqOn S₂ Pi₂ (Icc (0 : ℝ) P.T) := fun t ht ↦ symmPart_eq_self (hsa t ht).2
  have hT_mem : (P.T : ℝ) ∈ Icc (0 : ℝ) P.T := ⟨P.T.coe_nonneg, le_rfl⟩
  have hdiff₁ : ∀ t ∈ Icc (0 : ℝ) P.T, DifferentiableWithinAt ℝ S₁ (Icc (0 : ℝ) P.T) t :=
    fun t ht ↦ (hPi₁_c1.differentiableOn one_ne_zero t ht).congr hEq₁ (hEq₁ ht)
  have hdiff₂ : ∀ t ∈ Icc (0 : ℝ) P.T, DifferentiableWithinAt ℝ S₂ (Icc (0 : ℝ) P.T) t :=
    fun t ht ↦ (hPi₂_c1.differentiableOn one_ne_zero t ht).congr hEq₂ (hEq₂ ht)
  have hSquad : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
      HasDerivWithinAt (fun s ↦ ⟪S₁ s x, x⟫_ℝ)
        (⟪coupledRiccatiBlock₁ P ε (S₁ t) (S₂ t) x, x⟫_ℝ) (Icc (0 : ℝ) P.T) t ∧
      HasDerivWithinAt (fun s ↦ ⟪S₂ s x, x⟫_ℝ)
        (⟪coupledRiccatiBlock₂ P ε (S₁ t) (S₂ t) x, x⟫_ℝ) (Icc (0 : ℝ) P.T) t := by
    intro t ht x
    refine ⟨((hquad t ht x).1.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_,
      ((hquad t ht x).2.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_⟩
    · rw [hEq₁ hs]
    · rw [hEq₁ ht]
    · rw [hEq₁ ht, hEq₂ ht]
    · rw [hEq₂ hs]
    · rw [hEq₂ ht]
    · rw [hEq₁ ht, hEq₂ ht]
  let Pi : ℝ → DiagSelfAdjointOp := fun t ↦ diagSelfAdjointMk (S₁ t) (S₂ t) (hS₁_sa t) (hS₂_sa t)
  obtain ⟨hPi_deriv, hPi_T⟩ :=
    (hasDerivWithinAt_bigRiccati_iff_coupled P hP.1 ε hS₁_sa hS₂_sa hdiff₁ hdiff₂).mpr
      ⟨(hEq₁ hT_mem).trans hT₁, (hEq₂ hT_mem).trans hT₂, hSquad⟩
  have hPi_rhs_cont : ContinuousOn (fun t ↦ bigRiccatiRhs P ε (Pi t)) (Icc (0 : ℝ) P.T) :=
    (continuous_bigRiccatiRhs P).comp_continuousOn
      (ContinuousOn.prodMk (fun t ht ↦ (hPi_deriv t ht).continuousWithinAt) continuousOn_const)
  exact ⟨Pi, contDiffOn_one_Icc_of_hasDerivWithinAt P.T.coe_nonneg hPi_deriv hPi_rhs_cont,
    hPi_T, hPi_deriv⟩

/-- Small-coupling existence of packaged `IsCoupledRiccatiSolution` pairs `(Pi₁, Pi₂)` on `[0, P.T]`
under `P.IsStandard`. -/
theorem thm_exists_coupledRiccati_smallEps_sol {P : TeamGameParams} (hP : P.IsStandard) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀,
      ∃ Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
        IsCoupledRiccatiSolution P ε Pi₁ Pi₂ := by
  obtain ⟨ε₀, hε₀_pos, hex⟩ := thm_exists_coupledRiccati_smallEps hP
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  obtain ⟨Pi₁, Pi₂, hPi₁_c1, hPi₂_c1, hsa, hT₁, hT₂, hderiv, _⟩ := hex ε hε
  have hcb := continuousOn_coupledRiccatiBlocks P ε (fun t ht ↦ (hsa t ht).1)
    (fun t ht ↦ (hsa t ht).2) hPi₁_c1.continuousOn hPi₂_c1.continuousOn
  refine ⟨Pi₁, Pi₂, fun t ht ↦ (hsa t ht).1, fun t ht ↦ (hsa t ht).2, hT₁, hT₂, ?_⟩
  refine ⟨fun t ↦ coupledRiccatiBlock₁ P ε (Pi₁ t) (Pi₂ t),
    fun t ↦ coupledRiccatiBlock₂ P ε (Pi₁ t) (Pi₂ t),
    fun t ht ↦ (hderiv t ht).1, fun t ht ↦ (hderiv t ht).2, hcb.1, hcb.2,
    fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [coupledRiccatiBlock₁_inner_self P ε (hsa t ht).1 x]
    simp only [smul_apply, comp_apply, inner_smul_left, conj_trivial]; linarith
  · rw [coupledRiccatiBlock₂_inner_self P ε (hsa t ht).2 x]
    simp only [smul_apply, comp_apply, inner_smul_left, conj_trivial]; linarith

/-- Full small-coupling two-team Nash equilibrium and equilibrium cost identification: under
`P.IsStandard`, there exists `ε₀ > 0` (depending only on `P`) such that for every `ε ∈ [-ε₀, ε₀]`,
coupled Riccati solutions `(Pi₁, Pi₂)` generate continuous linear feedback controls realizing a
feedback Nash equilibrium with quadratic-plus-trace values
`J^i = ⟪Piᵢ(0) x₀, x₀⟫ + q^i(0)`. -/
theorem thm_exists_feedbackNash_value_smallEps {P : TeamGameParams} (hstd : P.IsStandard) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀,
      ∀ {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
        {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β μP →
        ∀ {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
          {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
          {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
          {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
          (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace},
          IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W →
          ∃ Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
            IsCoupledRiccatiSolution P ε Pi₁ Pi₂ ∧
            let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
              fun t ↦ -(2 / P.R₁₁) • ((controlOp₁ P).adjoint.comp (Pi₁ t))
            let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
              fun t ↦ -(2 / P.R₂₂) • ((controlOp₂ P).adjoint.comp (Pi₂ t))
            let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
            ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
              IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) ∧
              IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ∧
              IsStateTrajectory P ε ℱ μP x₀
                (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar ∧
              controlCost₁ P ε ℱ μP x₀ W
                  (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) =
                ⟪Pi₁ 0 x₀, x₀⟫_ℝ + riccatiScalarOffset P Q Pi₁ 0 ∧
              controlCost₂ P ε ℱ μP x₀ W
                  (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) =
                ⟪Pi₂ 0 x₀, x₀⟫_ℝ + riccatiScalarOffset P Q Pi₂ 0 ∧
              IsFeedbackNashEquilibrium P ε ℱ μP x₀ W
                (fun t y ↦ Kbar₁ t y) (fun t y ↦ Kbar₂ t y) := by
  obtain ⟨ε₀, hε₀_pos, hsol⟩ := thm_exists_coupledRiccati_smallEps_sol hstd
  refine ⟨ε₀, hε₀_pos, fun ε hε _ _ _ hβ _ _ _ _ _ _ _ _ x₀ _ hW ↦ ?_⟩
  obtain ⟨Pi₁, Pi₂, hRic⟩ := hsol ε hε
  obtain ⟨xbar, hu₁, hu₂, hx, hc₁, hc₂, hopt₁, hopt₂⟩ :=
    thm_feedbackNash_value_of_riccati hstd hβ x₀ hW hRic
  refine ⟨Pi₁, Pi₂, hRic, xbar, hu₁, hu₂, hx, ?_, ?_, xbar, hu₁, hu₂, hx, hopt₁, hopt₂⟩
  · rw [← teamCost₁_eq_controlCost₁ hu₁ hu₂ hx]; exact hc₁
  · rw [← teamCost₂_eq_controlCost₂ hu₁ hu₂ hx]; exact hc₂

/-- Existence of continuous linear feedback Nash equilibrium strategies `(Kbar₁, Kbar₂)` on
`[0, P.T]` for all sufficiently small coupling parameters `ε ∈ [-ε₀, ε₀]` under `P.IsStandard`. -/
theorem thm_exists_feedbackNashEquilibrium_smallEps {P : TeamGameParams} (hstd : P.IsStandard) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀,
      ∀ {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
        {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β μP →
        ∀ {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
          {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
          {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
          {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
          (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace},
          IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W →
          ∃ Kbar₁ Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace,
            ContinuousOn Kbar₁ (Icc (0 : ℝ) P.T) ∧ ContinuousOn Kbar₂ (Icc (0 : ℝ) P.T) ∧
            IsFeedbackNashEquilibrium P ε ℱ μP x₀ W
              (fun t y ↦ Kbar₁ t y) (fun t y ↦ Kbar₂ t y) := by
  obtain ⟨ε₀, hε₀_pos, hsol⟩ := thm_exists_feedbackNash_value_smallEps hstd
  refine ⟨ε₀, hε₀_pos, fun ε hε _ _ _ hβ _ _ _ _ _ _ _ _ x₀ _ hW ↦ ?_⟩
  obtain ⟨Pi₁, Pi₂, hRic, _, _, _, _, _, _, hfn⟩ := hsol ε hε hβ x₀ hW
  let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / P.R₁₁) • ((controlOp₁ P).adjoint.comp (Pi₁ t))
  let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / P.R₂₂) • ((controlOp₂ P).adjoint.comp (Pi₂ t))
  have hPi₁_cont : ContinuousOn Pi₁ (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hRic.2.2.2.2.choose_spec.choose_spec.1 t ht).continuousWithinAt
  have hPi₂_cont : ContinuousOn Pi₂ (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hRic.2.2.2.2.choose_spec.choose_spec.2.1 t ht).continuousWithinAt
  have hK₁_cont : ContinuousOn Kbar₁ (Icc (0 : ℝ) P.T) :=
    (continuousOn_const (c := -(2 / P.R₁₁))).smul
      ((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace TeamSpace
        (controlOp₁ P).adjoint).continuous.comp_continuousOn hPi₁_cont)
  have hK₂_cont : ContinuousOn Kbar₂ (Icc (0 : ℝ) P.T) :=
    (continuousOn_const (c := -(2 / P.R₂₂))).smul
      ((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace TeamSpace
        (controlOp₂ P).adjoint).continuous.comp_continuousOn hPi₂_cont)
  exact ⟨Kbar₁, Kbar₂, hK₁_cont, hK₂_cont, hfn⟩

end SmallCouplingResults

/-! ### Section 2: Decoupled open-loop two-team Nash equilibrium at `ε = 0` -/

section ZeroCouplingOpenLoop

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

private lemma exists_decoupled_riccati_zeroCoupling {P : TeamGameParams} (hstd : P.IsStandard) :
    ∃ X₁ X₂ : ℝ → TeamSpace →L[ℝ] TeamSpace,
      IsCoupledRiccatiSolution P 0
        (fun t ↦ blockOp (X₁ t) 0 0 0)
        (fun t ↦ blockOp 0 0 0 (X₂ t)) := by
  obtain ⟨X₁, X₂, hsa, hT₁, hT₂, hd⟩ := exists_global_decoupled_riccati_blocks hstd
  let Pi₁ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ blockOp (X₁ t) 0 0 0
  let Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ blockOp 0 0 0 (X₂ t)
  have hc₁ : ContinuousOn Pi₁ (Icc (0 : ℝ) P.T) := fun t ht ↦ (hd t ht).1.continuousWithinAt
  have hc₂ : ContinuousOn Pi₂ (Icc (0 : ℝ) P.T) := fun t ht ↦ (hd t ht).2.continuousWithinAt
  have hcb := continuousOn_coupledRiccatiBlocks P 0 (fun t ht ↦ (hsa t ht).1)
    (fun t ht ↦ (hsa t ht).2) hc₁ hc₂
  refine ⟨X₁, X₂, fun t ht ↦ (hsa t ht).1, fun t ht ↦ (hsa t ht).2, hT₁, hT₂,
    fun t ↦ coupledRiccatiBlock₁ P 0 (Pi₁ t) (Pi₂ t),
    fun t ↦ coupledRiccatiBlock₂ P 0 (Pi₁ t) (Pi₂ t),
    fun t ht ↦ (hd t ht).1, fun t ht ↦ (hd t ht).2, hcb.1, hcb.2,
    fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [coupledRiccatiBlock₁_inner_self P 0 (hsa t ht).1 x]
    simp only [smul_apply, comp_apply, inner_smul_left, conj_trivial]; linarith
  · rw [coupledRiccatiBlock₂_inner_self P 0 (hsa t ht).2 x]
    simp only [smul_apply, comp_apply, inner_smul_left, conj_trivial]; linarith

private lemma integrableOn_of_sq {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {g : ℝ → E}
    (hsm : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hsq : IntegrableOn (fun s : ℝ ↦ ‖g s‖ ^ 2) (Icc (0 : ℝ) T)) :
    IntegrableOn g (Icc (0 : ℝ) T) :=
  (hsq.fun_add (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc]))).mono' hsm
    (Eventually.of_forall fun s ↦ by nlinarith [sq_nonneg (‖g s‖ - 1)])

private lemma aesm_eval_Icc {E : Type*} [TopologicalSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressiveOn ℱ T u) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ u s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      (@measurable_const Ω ℝ (ℱ T) inferInstance ω)
  refine ((hu T le_rfl).comp_measurable hφ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  dsimp only [Function.comp_apply, φ]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

private lemma ae_eq_snd_of_isStateTrajectory_zero {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {u₁ u₂ v₁ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    (hv₁ : IsAdmissibleControl ℱ μP P.T v₁) {W x y : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P 0 ℱ μP x₀ u₁ u₂ W x)
    (hy : IsStateTrajectory P 0 ℱ μP x₀ v₁ u₂ W y) :
    ∀ᵐ ω ∂μP, ∀ t ≤ P.T, (x t ω).snd = (y t ω).snd := by
  have hx_comp := (isStateTrajectory_iff_components hu₁ hu₂).mp hx
  have hy_comp := (isStateTrajectory_iff_components hv₁ hu₂).mp hy
  filter_upwards [hx_comp.2, hy_comp.2, hu₂.2.1] with ω hxω hyω hu₂ω
  have hx_int : IntegrableOn (fun s : ℝ ↦ (x s.toNNReal ω).snd) (Icc (0 : ℝ) P.T) volume :=
    (((WithLp.sndL 2 ℝ TeamSpace TeamSpace).continuous.comp_continuousOn
      (hx.1.continuousOn_path ω)).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hy_int : IntegrableOn (fun s : ℝ ↦ (y s.toNNReal ω).snd) (Icc (0 : ℝ) P.T) volume :=
    (((WithLp.sndL 2 ℝ TeamSpace TeamSpace).continuous.comp_continuousOn
      (hy.1.continuousOn_path ω)).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hu₂_int := integrableOn_of_sq (aesm_eval_Icc hu₂.1 ω) hu₂ω
  let A₂ := teamDriftOp₂ P
  have hdiff_eq (t : ℝ≥0) (ht : t ≤ P.T) :
      (x t ω).snd - (y t ω).snd =
        ∫ s in Icc (0 : ℝ) t, A₂ ((x s.toNNReal ω).snd - (y s.toNNReal ω).snd) := by
    have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc_right (by exact_mod_cast ht)
    have hIxT : IntegrableOn (fun s : ℝ ↦ A₂ (x s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω)
        (Icc (0 : ℝ) P.T) :=
      (A₂.integrable_comp hx_int).fun_add (hu₂_int.smul P.B₂)
    have hIyT : IntegrableOn (fun s : ℝ ↦ A₂ (y s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω)
        (Icc (0 : ℝ) P.T) :=
      (A₂.integrable_comp hy_int).fun_add (hu₂_int.smul P.B₂)
    have hx_t := (hxω t ht).2
    have hy_t := (hyω t ht).2
    simp only [zero_mul, zero_smul, add_zero] at hx_t hy_t
    have hx_t' : (x t ω).snd = x₀.snd + (∫ s in Icc (0 : ℝ) t,
        (A₂ (x s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω)) + P.σ₂ • (W t ω).snd := by
      rw [hx_t]; congr 1; congr 1; refine setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ ?_
      simp only [A₂, teamDriftOp₂_apply]; abel
    have hy_t' : (y t ω).snd = x₀.snd + (∫ s in Icc (0 : ℝ) t,
        (A₂ (y s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω)) + P.σ₂ • (W t ω).snd := by
      rw [hy_t]; congr 1; congr 1; refine setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ ?_
      simp only [A₂, teamDriftOp₂_apply]; abel
    rw [hx_t', hy_t']
    have hsub_eq :
        (x₀.snd + (∫ s in Icc (0 : ℝ) t, (A₂ (x s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω)) +
            P.σ₂ • (W t ω).snd) -
          (x₀.snd + (∫ s in Icc (0 : ℝ) t, (A₂ (y s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω)) +
            P.σ₂ • (W t ω).snd) =
        (∫ s in Icc (0 : ℝ) t, (A₂ (x s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω)) -
          (∫ s in Icc (0 : ℝ) t, (A₂ (y s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω)) := by abel
    rw [hsub_eq, ← integral_sub (hIxT.mono_set hsub) (hIyT.mono_set hsub)]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by rw [map_sub]; abel
  let f : ℝ → TeamSpace := fun r ↦ (x (min r.toNNReal P.T) ω).snd - (y (min r.toNNReal P.T) ω).snd
  have hf_cont : Continuous f :=
    ((WithLp.sndL 2 ℝ TeamSpace TeamSpace).continuous.comp_continuousOn
      ((hx.1.continuousOn_path ω).sub (hy.1.continuousOn_path ω))).comp_continuous
      (continuous_real_toNNReal.min continuous_const) fun _ ↦ min_le_right _ _
  have hf_int_eq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) P.T) : f r = ∫ s in (0 : ℝ)..r, A₂ (f s) := by
    have hrT : r.toNNReal ≤ P.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have h1 : f r = (x r.toNNReal ω).snd - (y r.toNNReal ω).snd := by simp [f, min_eq_left hrT]
    rw [h1, hdiff_eq r.toNNReal hrT, Real.coe_toNNReal r hr.1,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le hr.1] at hs
    simp [f, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hr.2))]
  have hderiv : ∀ r ∈ Ico (0 : ℝ) P.T, HasDerivWithinAt f (A₂ (f r)) (Ici r) r := fun r hr ↦ by
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, A₂ (f s)) (A₂ (f r)) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((A₂.continuous.comp hf_cont).intervalIntegrable 0 r)
        ((A₂.continuous.comp hf_cont).stronglyMeasurableAtFilter volume (𝓝 r))
        (A₂.continuous.comp hf_cont).continuousAt
    refine hftc.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hf_int_eq r ⟨hr.1, hr.2.le⟩)
    filter_upwards [Icc_mem_nhdsGE hr.2] with u hu
    exact hf_int_eq u ⟨hr.1.trans hu.1, hu.2⟩
  intro t ht
  have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := f) (f' := fun r ↦ A₂ (f r)) (K := ‖A₂‖) (a := 0) (b := P.T)
    hf_cont.continuousOn hderiv
    (by simp [hf_int_eq 0 ⟨le_rfl, NNReal.coe_nonneg P.T⟩])
    (fun u _ ↦ A₂.le_opNorm (f u)) (t : ℝ) ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  have h1 : f (t : ℝ) = (x t ω).snd - (y t ω).snd := by simp [f, min_eq_left ht]
  exact sub_eq_zero.mp (h1.symm.trans h0)

private lemma ae_eq_fst_of_isStateTrajectory_zero {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {u₁ u₂ v₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    (hv₂ : IsAdmissibleControl ℱ μP P.T v₂) {W x y : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P 0 ℱ μP x₀ u₁ u₂ W x)
    (hy : IsStateTrajectory P 0 ℱ μP x₀ u₁ v₂ W y) :
    ∀ᵐ ω ∂μP, ∀ t ≤ P.T, (x t ω).fst = (y t ω).fst := by
  have hx_comp := (isStateTrajectory_iff_components hu₁ hu₂).mp hx
  have hy_comp := (isStateTrajectory_iff_components hu₁ hv₂).mp hy
  filter_upwards [hx_comp.2, hy_comp.2, hu₁.2.1] with ω hxω hyω hu₁ω
  have hx_int : IntegrableOn (fun s : ℝ ↦ (x s.toNNReal ω).fst) (Icc (0 : ℝ) P.T) volume :=
    (((WithLp.fstL 2 ℝ TeamSpace TeamSpace).continuous.comp_continuousOn
      (hx.1.continuousOn_path ω)).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hy_int : IntegrableOn (fun s : ℝ ↦ (y s.toNNReal ω).fst) (Icc (0 : ℝ) P.T) volume :=
    (((WithLp.fstL 2 ℝ TeamSpace TeamSpace).continuous.comp_continuousOn
      (hy.1.continuousOn_path ω)).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hu₁_int := integrableOn_of_sq (aesm_eval_Icc hu₁.1 ω) hu₁ω
  let A₁ := teamDriftOp₁ P
  have hdiff_eq (t : ℝ≥0) (ht : t ≤ P.T) :
      (x t ω).fst - (y t ω).fst =
        ∫ s in Icc (0 : ℝ) t, A₁ ((x s.toNNReal ω).fst - (y s.toNNReal ω).fst) := by
    have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc_right (by exact_mod_cast ht)
    have hIxT : IntegrableOn (fun s : ℝ ↦ A₁ (x s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω)
        (Icc (0 : ℝ) P.T) :=
      (A₁.integrable_comp hx_int).fun_add (hu₁_int.smul P.B₁)
    have hIyT : IntegrableOn (fun s : ℝ ↦ A₁ (y s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω)
        (Icc (0 : ℝ) P.T) :=
      (A₁.integrable_comp hy_int).fun_add (hu₁_int.smul P.B₁)
    have hx_t := (hxω t ht).1
    have hy_t := (hyω t ht).1
    simp only [zero_mul, zero_smul, add_zero] at hx_t hy_t
    have hx_t' : (x t ω).fst = x₀.fst + (∫ s in Icc (0 : ℝ) t,
        (A₁ (x s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω)) + P.σ₁ • (W t ω).fst := by
      rw [hx_t]; congr 1; congr 1; refine setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ ?_
      simp only [A₁, teamDriftOp₁_apply]; abel
    have hy_t' : (y t ω).fst = x₀.fst + (∫ s in Icc (0 : ℝ) t,
        (A₁ (y s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω)) + P.σ₁ • (W t ω).fst := by
      rw [hy_t]; congr 1; congr 1; refine setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ ?_
      simp only [A₁, teamDriftOp₁_apply]; abel
    rw [hx_t', hy_t']
    have hsub_eq :
        (x₀.fst + (∫ s in Icc (0 : ℝ) t, (A₁ (x s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω)) +
            P.σ₁ • (W t ω).fst) -
          (x₀.fst + (∫ s in Icc (0 : ℝ) t, (A₁ (y s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω)) +
            P.σ₁ • (W t ω).fst) =
        (∫ s in Icc (0 : ℝ) t, (A₁ (x s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω)) -
          (∫ s in Icc (0 : ℝ) t, (A₁ (y s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω)) := by abel
    rw [hsub_eq, ← integral_sub (hIxT.mono_set hsub) (hIyT.mono_set hsub)]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by rw [map_sub]; abel
  let f : ℝ → TeamSpace := fun r ↦ (x (min r.toNNReal P.T) ω).fst - (y (min r.toNNReal P.T) ω).fst
  have hf_cont : Continuous f :=
    ((WithLp.fstL 2 ℝ TeamSpace TeamSpace).continuous.comp_continuousOn
      ((hx.1.continuousOn_path ω).sub (hy.1.continuousOn_path ω))).comp_continuous
      (continuous_real_toNNReal.min continuous_const) fun _ ↦ min_le_right _ _
  have hf_int_eq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) P.T) : f r = ∫ s in (0 : ℝ)..r, A₁ (f s) := by
    have hrT : r.toNNReal ≤ P.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have h1 : f r = (x r.toNNReal ω).fst - (y r.toNNReal ω).fst := by simp [f, min_eq_left hrT]
    rw [h1, hdiff_eq r.toNNReal hrT, Real.coe_toNNReal r hr.1,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le hr.1] at hs
    simp [f, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hr.2))]
  have hderiv : ∀ r ∈ Ico (0 : ℝ) P.T, HasDerivWithinAt f (A₁ (f r)) (Ici r) r := fun r hr ↦ by
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, A₁ (f s)) (A₁ (f r)) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((A₁.continuous.comp hf_cont).intervalIntegrable 0 r)
        ((A₁.continuous.comp hf_cont).stronglyMeasurableAtFilter volume (𝓝 r))
        (A₁.continuous.comp hf_cont).continuousAt
    refine hftc.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hf_int_eq r ⟨hr.1, hr.2.le⟩)
    filter_upwards [Icc_mem_nhdsGE hr.2] with u hu
    exact hf_int_eq u ⟨hr.1.trans hu.1, hu.2⟩
  intro t ht
  have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := f) (f' := fun r ↦ A₁ (f r)) (K := ‖A₁‖) (a := 0) (b := P.T)
    hf_cont.continuousOn hderiv
    (by simp [hf_int_eq 0 ⟨le_rfl, NNReal.coe_nonneg P.T⟩])
    (fun u _ ↦ A₁.le_opNorm (f u)) (t : ℝ) ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  have h1 : f (t : ℝ) = (x t ω).fst - (y t ω).fst := by simp [f, min_eq_left ht]
  exact sub_eq_zero.mp (h1.symm.trans h0)

/-- Zero-coupling open-loop two-team Nash equilibrium: when `ε = 0` and `P.IsStandard`, the
decoupled single-team Riccati solutions produce admissible open-loop controls `(ubar₁, ubar₂)`
satisfying `IsTwoTeamNashEquilibrium P 0 ℱ μP x₀ W ubar₁ ubar₂` along with exact cost values. -/
theorem thm_openLoopNash_zeroCoupling {P : TeamGameParams} (hstd : P.IsStandard)
    {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W) :
    ∃ (Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace)
      (ubar₁ ubar₂ : ℝ≥0 → Ω → TeamSpace),
      IsCoupledRiccatiSolution P 0 Pi₁ Pi₂ ∧
      IsTwoTeamNashEquilibrium P 0 ℱ μP x₀ W ubar₁ ubar₂ ∧
      controlCost₁ P 0 ℱ μP x₀ W ubar₁ ubar₂ =
        ⟪Pi₁ 0 x₀, x₀⟫_ℝ +
          riccatiScalarOffset P (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) Pi₁ 0 ∧
      controlCost₂ P 0 ℱ μP x₀ W ubar₁ ubar₂ =
        ⟪Pi₂ 0 x₀, x₀⟫_ℝ +
          riccatiScalarOffset P (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) Pi₂ 0 := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  obtain ⟨X₁, X₂, hRic⟩ := exists_decoupled_riccati_zeroCoupling hstd
  let Pi₁ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ blockOp (X₁ t) 0 0 0
  let Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ blockOp 0 0 0 (X₂ t)
  let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / P.R₁₁) • ((controlOp₁ P).adjoint.comp (Pi₁ t))
  let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / P.R₂₂) • ((controlOp₂ P).adjoint.comp (Pi₂ t))
  have hPi₁_cont : ContinuousOn Pi₁ (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hRic.2.2.2.2.choose_spec.choose_spec.1 t ht).continuousWithinAt
  have hPi₂_cont : ContinuousOn Pi₂ (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hRic.2.2.2.2.choose_spec.choose_spec.2.1 t ht).continuousWithinAt
  have hK₁_cont : ContinuousOn Kbar₁ (Icc (0 : ℝ) P.T) :=
    (continuousOn_const (c := -(2 / P.R₁₁))).smul
      ((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace TeamSpace
        (controlOp₁ P).adjoint).continuous.comp_continuousOn hPi₁_cont)
  have hK₂_cont : ContinuousOn Kbar₂ (Icc (0 : ℝ) P.T) :=
    (continuousOn_const (c := -(2 / P.R₂₂))).smul
      ((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace TeamSpace
        (controlOp₂ P).adjoint).continuous.comp_continuousOn hPi₂_cont)
  obtain ⟨xbar, hubar₁, hubar₂, hxbar, hc₁, hc₂, hopt₁, hopt₂⟩ :=
    thm_feedbackNash_value_of_riccati hstd hβ x₀ hW hRic
  let ubar₁ : ℝ≥0 → Ω → TeamSpace := fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)
  let ubar₂ : ℝ≥0 → Ω → TeamSpace := fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)
  have hK₁_fst (t : ℝ) {y₁ y₂ : JointStateSpace} (h : y₁.fst = y₂.fst) :
      Kbar₁ t y₁ = Kbar₁ t y₂ := by
    simp [Kbar₁, Pi₁, adjoint_controlOp₁, h]
  have hK₂_snd (t : ℝ) {y₁ y₂ : JointStateSpace} (h : y₁.snd = y₂.snd) :
      Kbar₂ t y₁ = Kbar₂ t y₂ := by
    simp [Kbar₂, Pi₂, adjoint_controlOp₂, h]
  refine ⟨Pi₁, Pi₂, ubar₁, ubar₂, hRic, ⟨hubar₁, hubar₂, ?_, ?_⟩, ?_, ?_⟩
  · intro v₁ hv₁
    let x₁ := stateTrajectory P 0 ℱ μP x₀ v₁ ubar₂ W
    have hx₁ : IsStateTrajectory P 0 ℱ μP x₀ v₁ ubar₂ W x₁ :=
      isStateTrajectory_stateTrajectory P 0
        (fun _ hN hP ↦ hβ.measurableSet_zero_of_null hN hP) x₀ hv₁ hubar₂
        hW.hasContinuousSupMoment
    have h_snd := ae_eq_snd_of_isStateTrajectory_zero hubar₁ hubar₂ hv₁ hxbar hx₁
    have h_u2 : ∀ᵐ ω ∂μP, ∀ t ≤ P.T, Kbar₂ (t : ℝ) (x₁ t ω) = ubar₂ t ω :=
      h_snd.mono fun ω hω t ht ↦ (hK₂_snd (t : ℝ) (hω t ht)).symm
    have hK₂x₁_adm : IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) :=
      isAdmissibleControl_feedback hK₂_cont hx₁.1
    have hx₁_cl :
        IsStateTrajectory P 0 ℱ μP x₀ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) W x₁ := by
      refine ⟨hx₁.1, ?_⟩
      filter_upwards [hx₁.2, h_u2] with ω hω1 hω2 t ht
      rw [hω1 t ht]; congr 1; congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      rw [hω2 s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
        (hs.2.trans (NNReal.coe_le_coe.mpr ht)))]
    have hcost₁_eq :
        teamCost₁ P 0 μP x₁ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) =
          controlCost₁ P 0 ℱ μP x₀ W v₁ ubar₂ := by
      rw [controlCost₁_def, teamCost₁_def, teamCost₁_def]; congr 1
      refine integral_congr_ae (h_u2.mono fun ω hω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ ?_)
      rw [hω s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
    rw [← teamCost₁_eq_controlCost₁ hubar₁ hubar₂ hxbar, ← hcost₁_eq]
    exact hopt₁ v₁ x₁ hv₁ hK₂x₁_adm hx₁_cl
  · intro v₂ hv₂
    let x₂ := stateTrajectory P 0 ℱ μP x₀ ubar₁ v₂ W
    have hx₂ : IsStateTrajectory P 0 ℱ μP x₀ ubar₁ v₂ W x₂ :=
      isStateTrajectory_stateTrajectory P 0
        (fun _ hN hP ↦ hβ.measurableSet_zero_of_null hN hP) x₀ hubar₁ hv₂
        hW.hasContinuousSupMoment
    have h_fst := ae_eq_fst_of_isStateTrajectory_zero hubar₁ hubar₂ hv₂ hxbar hx₂
    have h_u1 : ∀ᵐ ω ∂μP, ∀ t ≤ P.T, Kbar₁ (t : ℝ) (x₂ t ω) = ubar₁ t ω :=
      h_fst.mono fun ω hω t ht ↦ (hK₁_fst (t : ℝ) (hω t ht)).symm
    have hK₁x₂_adm : IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) :=
      isAdmissibleControl_feedback hK₁_cont hx₂.1
    have hx₂_cl :
        IsStateTrajectory P 0 ℱ μP x₀ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂ W x₂ := by
      refine ⟨hx₂.1, ?_⟩
      filter_upwards [hx₂.2, h_u1] with ω hω1 hω2 t ht
      rw [hω1 t ht]; congr 1; congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      rw [hω2 s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
        (hs.2.trans (NNReal.coe_le_coe.mpr ht)))]
    have hcost₂_eq :
        teamCost₂ P 0 μP x₂ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂ =
          controlCost₂ P 0 ℱ μP x₀ W ubar₁ v₂ := by
      rw [controlCost₂_def, teamCost₂_def, teamCost₂_def]; congr 1
      refine integral_congr_ae (h_u1.mono fun ω hω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ ?_)
      rw [hω s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
    rw [← teamCost₂_eq_controlCost₂ hubar₁ hubar₂ hxbar, ← hcost₂_eq]
    exact hopt₂ v₂ x₂ hv₂ hK₁x₂_adm hx₂_cl
  · rw [← teamCost₁_eq_controlCost₁ hubar₁ hubar₂ hxbar]; exact hc₁
  · rw [← teamCost₂_eq_controlCost₂ hubar₁ hubar₂ hxbar]; exact hc₂

end ZeroCouplingOpenLoop

/-! ### Section 3: Concrete infinite-dimensional witness and joint non-vacuity -/

section ConcreteWitness

/-- Non-degenerate concrete `TeamGameParams` instance with unit time horizon, unit control/state
weights, nontrivial mean-field graphons `meanGraphon`, and nonzero cross-team couplings. -/
@[expose] def standardGameParamsExample : TeamGameParams where
  T := 1
  A₁ := 1; B₁ := 1; D₁ := 1; F₁ := 1; σ₁ := 1
  A₂ := 1; B₂ := 1; D₂ := 1; F₂ := 1; σ₂ := 1
  M₁ := meanGraphon; M₂ := meanGraphon
  Qbar₁ := 1; Qbar₂ := 1; Qbar₁f := 1; Qbar₂f := 1
  R₁₁ := 1; R₁₂ := 1; R₂₁ := 1; R₂₂ := 1
  Γ₁ := 1; Γ₂ := 1

/-- `standardGameParamsExample` satisfies the standard parameter regime `TeamGameParams.IsStandard`.
-/
theorem standardGameParamsExample_isStandard : standardGameParamsExample.IsStandard := by
  rw [TeamGameParams.isStandard_iff]
  refine ⟨by norm_num [standardGameParamsExample], ?_⟩
  norm_num [standardGameParamsExample]

/-- `TeamSpace = L²([0, 1], ℝ)` contains a unit vector (specifically the constant-one function). -/
theorem exists_unit_teamSpace : ∃ φ : TeamSpace, φ ≠ 0 ∧ ‖φ‖ = 1 := by
  let φ : TeamSpace := (memLp_const (1 : ℝ)).toLp (fun _ : I ↦ (1 : ℝ))
  have hnorm : ‖φ‖ = 1 := by
    rw [Lp.norm_toLp _ (memLp_const (1 : ℝ)),
      eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero (volume : Measure I)),
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_one, ENNReal.toReal_one]
  refine ⟨φ, fun h0 ↦ ?_, hnorm⟩
  rw [h0, norm_zero] at hnorm; norm_num at hnorm

/-- Whenever at least one terminal weight `P.Qbar₁f` or `P.Qbar₂f` is strictly positive, the
block terminal cost operator `bigTermCostOp P` on `FourTeamSpace` has strictly positive operator
norm. -/
theorem norm_bigTermCostOp_pos_of_pos {P : TeamGameParams} (hQf : 0 < P.Qbar₁f ∨ 0 < P.Qbar₂f) :
    0 < ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖ := by
  obtain ⟨φ, _, hφ_norm⟩ := exists_unit_teamSpace
  rcases hQf with h1 | h2
  · let z : FourTeamSpace :=
      WithLp.toLp 2 (WithLp.toLp 2 (φ, (0 : TeamSpace)), (0 : JointStateSpace))
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_fst, hφ_norm]
    have hval : ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace) z‖ =
        (1 / 2 : ℝ) * P.Qbar₁f := by
      rw [coe_bigTermCostOp, blockOp_apply, _root_.zero_apply, _root_.zero_apply, add_zero,
        zero_add]
      dsimp only [z]; simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero]
      rw [WithLp.norm_toLp_fst, termCostOp₁_apply, WithLp.toLp_fst, WithLp.norm_toLp_fst,
        norm_smul, Real.norm_of_nonneg (by positivity), hφ_norm, mul_one]
    have hle := ((bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)).le_opNorm z
    rw [hval, hz_norm, mul_one] at hle
    exact lt_of_lt_of_le (by positivity) hle
  · let z : FourTeamSpace :=
      WithLp.toLp 2 ((0 : JointStateSpace), WithLp.toLp 2 ((0 : TeamSpace), φ))
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [WithLp.norm_toLp_snd, WithLp.norm_toLp_snd, hφ_norm]
    have hval : ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace) z‖ =
        (1 / 2 : ℝ) * P.Qbar₂f := by
      rw [coe_bigTermCostOp, blockOp_apply, _root_.zero_apply, _root_.zero_apply, add_zero,
        zero_add]
      dsimp only [z]; simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero]
      rw [WithLp.norm_toLp_snd, termCostOp₂_apply, WithLp.toLp_snd, WithLp.norm_toLp_snd,
        norm_smul, Real.norm_of_nonneg (by positivity), hφ_norm, mul_one]
    have hle := ((bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)).le_opNorm z
    rw [hval, hz_norm, mul_one] at hle
    exact lt_of_lt_of_le (by positivity) hle

/-- Joint non-vacuity of the local unit-coupling contraction theorem: whenever `0 < P.Qbar₁f` or
`0 < P.Qbar₂f` (e.g. `standardGameParamsExample`), there exist `α ∈ (0, 1)` and `τ > 0` satisfying
all hypotheses of `thm_localExistence_unitCoupling`, yielding a unique local `C¹` Riccati solution
at unit coupling `ε = 1` on `[P.T - τ, P.T]`. -/
theorem exists_unitCoupling_witness {P : TeamGameParams} (hQf : 0 < P.Qbar₁f ∨ 0 < P.Qbar₂f) :
    let g := ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖
    let r := 2 * g
    ∃ (α τ : ℝ), α ∈ Ioo (0 : ℝ) 1 ∧ 0 < τ ∧
      (∃ Pi : ℝ → DiagSelfAdjointOp,
        ContDiffOn ℝ 1 Pi (Icc ((P.T : ℝ) - τ) P.T) ∧ Pi P.T = bigTermCostOp P ∧
        (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T, ‖Pi t‖ ≤ r) ∧
        (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T,
          HasDerivWithinAt Pi (bigRiccatiRhs P 1 (Pi t)) (Icc ((P.T : ℝ) - τ) P.T) t)) ∧
      (∀ Pi₁ Pi₂ : ℝ → DiagSelfAdjointOp,
        Pi₁ P.T = bigTermCostOp P → (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T, ‖Pi₁ t‖ ≤ r) →
          (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T,
            HasDerivWithinAt Pi₁ (bigRiccatiRhs P 1 (Pi₁ t)) (Icc ((P.T : ℝ) - τ) P.T) t) →
        Pi₂ P.T = bigTermCostOp P → (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T, ‖Pi₂ t‖ ≤ r) →
          (∀ t ∈ Icc ((P.T : ℝ) - τ) P.T,
            HasDerivWithinAt Pi₂ (bigRiccatiRhs P 1 (Pi₂ t)) (Icc ((P.T : ℝ) - τ) P.T) t) →
        EqOn Pi₁ Pi₂ (Icc ((P.T : ℝ) - τ) P.T)) := by
  let g := ‖(bigTermCostOp P : FourTeamSpace →L[ℝ] FourTeamSpace)‖
  let r := 2 * g
  have hg_pos : 0 < g := norm_bigTermCostOp_pos_of_pos hQf
  let M₁ : ℝ := 2 * r * ‖bigDriftOp P 1‖ + r ^ 2 * ‖bigControlQuadOp P‖ +
    2 * r ^ 2 * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp P‖ +
    r ^ 2 * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖ + ‖bigStateCostOp P‖
  let M₂ : ℝ := 2 * ‖bigDriftOp P 1‖ + 2 * r * ‖bigControlQuadOp P‖ +
    4 * r * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp P‖ +
    2 * r * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp P‖
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁, r, g]; positivity
  have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂, r, g]; positivity
  let α : ℝ := 1 / 2
  let τ : ℝ := min (g / (M₁ + 1)) (α / (M₂ + 1))
  have hτ_pos : 0 < τ :=
    lt_min (div_pos hg_pos (by linarith)) (div_pos (by norm_num [α]) (by linarith))
  have hineq₁ : τ * M₁ ≤ g := by
    have h1 : τ * M₁ ≤ (g / (M₁ + 1)) * M₁ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hM₁_nn
    have h2 : (g / (M₁ + 1)) * M₁ ≤ (g / (M₁ + 1)) * (M₁ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hg_pos.le (by linarith))
    rw [div_mul_cancel₀ _ (by linarith)] at h2
    exact h1.trans h2
  have hineq₂ : τ * M₂ ≤ α := by
    have h1 : τ * M₂ ≤ (α / (M₂ + 1)) * M₂ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hM₂_nn
    have h2 : (α / (M₂ + 1)) * M₂ ≤ (α / (M₂ + 1)) * (M₂ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num [α]) (by linarith))
    rw [div_mul_cancel₀ _ (by linarith)] at h2
    exact h1.trans h2
  exact ⟨α, τ, ⟨by norm_num [α], by norm_num [α]⟩, hτ_pos,
    thm_localExistence_unitCoupling P ⟨by norm_num [α], by norm_num [α]⟩ hτ_pos hineq₁ hineq₂⟩

private lemma exists_countable_pos_eigenbasis_teamSpace :
    ∃ (w : Set TeamSpace) (_ : HilbertBasis w ℝ TeamSpace) (lam : w → ℝ),
      Nonempty w ∧ (∀ k, 0 < lam k) ∧ Summable lam := by
  obtain ⟨w, e, _⟩ := exists_hilbertBasis ℝ TeamSpace
  have hne : Nonempty w := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hzero : ∀ x : TeamSpace, x = 0 := fun x ↦ by
      rw [← (e.hasSum_repr x).tsum_eq]
      exact tsum_empty
    have h1 := exists_unit_teamSpace
    rcases h1 with ⟨ψ, hψ, _⟩
    exact hψ (hzero ψ)
  let d := TopologicalSpace.denseSeq TeamSpace
  have hd := TopologicalSpace.denseRange_denseSeq TeamSpace
  let idx : w → ℕ :=
    fun x ↦ Classical.choose (hd.exists_dist_lt (e x) (by norm_num : (0 : ℝ) < 1 / 2))
  have h_inj : Function.Injective idx := by
    intro x y hxy_eq
    by_contra hne_xy
    have hdx := Classical.choose_spec (hd.exists_dist_lt (e x) (by norm_num : (0 : ℝ) < 1 / 2))
    have hdy := Classical.choose_spec (hd.exists_dist_lt (e y) (by norm_num : (0 : ℝ) < 1 / 2))
    have htri : dist (e x) (e y) ≤ dist (e x) (d (idx x)) + dist (e y) (d (idx y)) := by
      simpa only [← hxy_eq] using dist_triangle_right (e x) (e y) (d (idx x))
    have hlt : ‖e x - e y‖ < 1 := by
      rw [← dist_eq_norm]; linarith
    have hsq : ‖e x - e y‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        e.orthonormal.1 x, e.orthonormal.1 y,
        e.orthonormal.inner_eq_zero hne_xy, e.orthonormal.inner_eq_zero (Ne.symm hne_xy)]
      norm_num
    nlinarith [norm_nonneg (e x - e y)]
  have hcw : Countable w := Function.Injective.countable h_inj
  let _ : Encodable w := Encodable.ofCountable w
  refine ⟨w, e, fun k ↦ (1 / 2 : ℝ) ^ Encodable.encode k, hne,
    fun k ↦ by positivity, summable_geometric_two_encode⟩

/-- Joint non-vacuity of the complete game theory on `TeamSpace = L²([0, 1], ℝ)`: exhibits concrete
non-degenerate `standardGameParamsExample`, a countable strictly positive Hilbert-basis covariance
expansion on `TeamSpace`, a probability space carrying a normal cylindrical Brownian motion and
continuous joint `Q`-Wiener process `W`, a nonzero deterministic initial condition `x₀`, small
coupling `ε₀ > 0` with feedback Nash equilibria on `[-ε₀, ε₀]`, and an unconditional open-loop
`IsTwoTeamNashEquilibrium` at `ε = 0`. -/
theorem exists_concrete_game_equilibria :
    ∃ (κ : Type) (e : HilbertBasis κ ℝ TeamSpace) (lam : κ → ℝ)
      (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μP : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (β : κ ⊕ κ → ℝ≥0 → Ω → ℝ) (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace),
      Nonempty κ ∧ (∀ k, 0 < lam k) ∧ x₀ ≠ 0 ∧
      IsNormalCylindricalBrownian ℱ β μP ∧
      IsJointQWiener ℱ μP β e hlam_nn hlam_sum e hlam_nn hlam_sum
        standardGameParamsExample.T W ∧
      (∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀,
        ∃ Kbar₁ Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace,
          ContinuousOn Kbar₁ (Icc (0 : ℝ) standardGameParamsExample.T) ∧
          ContinuousOn Kbar₂ (Icc (0 : ℝ) standardGameParamsExample.T) ∧
          IsFeedbackNashEquilibrium standardGameParamsExample ε ℱ μP x₀ W
            (fun t y ↦ Kbar₁ t y) (fun t y ↦ Kbar₂ t y)) ∧
      (∃ ubar₁ ubar₂ : ℝ≥0 → Ω → TeamSpace,
        IsTwoTeamNashEquilibrium standardGameParamsExample 0 ℱ μP x₀ W ubar₁ ubar₂) := by
  obtain ⟨w, e, lam, hne, hlam_pos, hlam_sum⟩ := exists_countable_pos_eigenbasis_teamSpace
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦ (hlam_pos k).le
  obtain ⟨Ω, mΩ, hΩ, μP, ℱ, β, hβ⟩ :=
    ProbabilityTheory.exists_isNormalCylindricalBrownian (κ := w ⊕ w)
  obtain ⟨W, hW, _⟩ :=
    exists_isJointQWiener hβ e hlam_nn hlam_sum e hlam_nn hlam_sum standardGameParamsExample.T
  obtain ⟨φ, hφ_ne, _⟩ := exists_unit_teamSpace
  let x₀ : JointStateSpace := WithLp.toLp 2 (φ, φ)
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hφ_ne (by simpa [x₀] using congrArg WithLp.ofLp h0)
  obtain ⟨ε₀, hε₀_pos, hfb⟩ :=
    thm_exists_feedbackNashEquilibrium_smallEps standardGameParamsExample_isStandard
  obtain ⟨_, _, ubar₁, ubar₂, _, hol, _, _⟩ :=
    thm_openLoopNash_zeroCoupling standardGameParamsExample_isStandard hβ x₀ hW
  exact ⟨w, e, lam, hlam_nn, hlam_sum, Ω, mΩ, hΩ, μP, ℱ, β, x₀, W,
    hne, hlam_pos, hx₀_ne, hβ, hW, ⟨ε₀, hε₀_pos, fun ε hε ↦ hfb ε hε hβ x₀ hW⟩,
    ⟨ubar₁, ubar₂, hol⟩⟩

end ConcreteWitness

end Papers.arxiv_2506_11468
