module

/- Source paper attribution (adapted work):
   Adapted from: De-xuan Xu, Zhun Gou, and Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468 (v1), https://arxiv.org/abs/2506.11468.
   Copyright (c) 2025 De-xuan Xu, Zhun Gou, and Nan-jing Huang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2506_11468.MainResults

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2506_11468.Tikhonov

/-!
# Open-Loop Problem 1.1 Fails for Feedback Solutions When `ε ≠ 0`

Constructs an explicit standard-parameter counterexample (`cexParams`, `cexInitialState`) refuting
the literal open-loop Problem 1.1 conclusions (`IsTwoTeamNashEquilibrium`) of Proposition 2.1 and
Theorem 2.1 under nonzero cross-team coupling `ε ≠ 0` (at unit coupling `ε = 1` and for all
sufficiently small `ε ∈ [-ε₀, ε₀] \ {0}`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Counterexample witness (`cexParams`, `cexInitialState`, `cexParams_isStandard`)**:
   satisfies `TeamGameParams.IsStandard` with `T = 1 / 100`, `B₁ = B₂ = F₂ = R₁₁ = R₁₂ = R₂₂ = 1`,
   `Qbar₂f = 2`, vanishing noise/state/team-1 terminal weights (`σ₁ = σ₂ = Qbar₁ = Qbar₁f = 0`),
   and initial state `x₀ = (0, 1)`.
2. **Unit-coupling and small-coupling disproofs (`thm_openLoopNash_false_unitCoupling`,
   `thm_openLoopNash_false_smallEps`, `exists_cex_openLoopNash_false_unitCoupling`,
   `exists_cex_openLoopNash_false_smallEps`)**:
   exhibit coupled Riccati solutions `(Pi₁, Pi₂)` (`IsCoupledRiccatiSolution`), `C^{1,2}` value
   functions satisfying all Proposition 2.1 HJB verification hypotheses, and closed-loop feedback
   Nash strategies `(Kbar₁, Kbar₂)` (`IsFeedbackNashEquilibrium`), yet prove
   `¬ IsTwoTeamNashEquilibrium cexParams ε ℱ μP cexInitialState W ubar₁ ubar₂`.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Problem 1.1 (`LQSNDGBGFT.tex:96–102`): open-loop `IsTwoTeamNashEquilibrium`.
* Proposition 2.1 (Eq. (6)–Eq. (7), lines 204–262) & Theorem 2.1 (Eq. (10),
  lines 297–322): disproved as literal open-loop statements when `ε ≠ 0`; repaired via closed-loop
  `IsFeedbackNashEquilibrium` in `NashVerification.lean` and `MainResults.lean`.

## Formalization notes

See `README.md#formalization-notes` for full discrepancy analysis of Problem 1.1 vs.
Proposition 2.1 / Theorem 2.1 for `ε ≠ 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped unitInterval NNReal ENNReal InnerProductSpace lp Topology Interval
open scoped Papers.arxiv_2506_11468

namespace Papers.arxiv_2506_11468

/-! ### Section 1: Standard counterexample parameters and initial state -/

section CounterexampleData

/-- Unit constant function in `TeamSpace = L²([0, 1], ℝ)`. -/
@[expose] def unitConstTeam : TeamSpace := (memLp_const (1 : ℝ)).toLp (fun _ : I ↦ (1 : ℝ))

private lemma norm_unitConstTeam : ‖unitConstTeam‖ = 1 := by
  rw [unitConstTeam, Lp.norm_toLp _ (memLp_const (1 : ℝ)),
    eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero (volume : Measure I)),
    measure_univ, ENNReal.one_rpow, mul_one, eNorm_one, ENNReal.toReal_one]

private lemma inner_unitConstTeam_self : ⟪unitConstTeam, unitConstTeam⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitConstTeam, one_pow]

private lemma meanGraphonOp_unitConstTeam : meanGraphonOp unitConstTeam = unitConstTeam := by
  refine Lp.ext ?_
  have hcoe : (unitConstTeam : I → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hint : ∫ β : I, unitConstTeam β = 1 := by
    rw [integral_congr_ae hcoe]; simp
  filter_upwards [coeFn_meanGraphonOp unitConstTeam, hcoe] with α hα1 hα2
  rw [hα1, hint, hα2]

/-- Standard-regime counterexample parameters refuting literal open-loop Problem 1.1 for
Proposition 2.1 and Theorem 2.1 whenever `ε ≠ 0`. -/
@[expose] def cexParams : TeamGameParams where
  T := 1 / 100
  A₁ := 0; B₁ := 1; D₁ := 0; F₁ := 0; σ₁ := 0
  A₂ := 0; B₂ := 1; D₂ := 0; F₂ := 1; σ₂ := 0
  M₁ := zeroSignedGraphon; M₂ := zeroSignedGraphon
  Qbar₁ := 0; Qbar₂ := 0; Qbar₁f := 0; Qbar₂f := 2
  R₁₁ := 1; R₁₂ := 1; R₂₁ := 0; R₂₂ := 1
  Γ₁ := 0; Γ₂ := 0

/-- Deterministic initial state `x₀ = (0, 1) ∈ JointStateSpace` for the counterexample. -/
@[expose] def cexInitialState : JointStateSpace := WithLp.toLp 2 ((0 : TeamSpace), unitConstTeam)

/-- Joint non-vacuity check: `cexParams` belongs to the standard regime `TeamGameParams.IsStandard`.
-/
theorem cexParams_isStandard : cexParams.IsStandard := by
  rw [TeamGameParams.isStandard_iff]
  refine ⟨by norm_num [cexParams], ?_⟩
  norm_num [cexParams]

@[simp]
private lemma cexParams_teamDriftOp₁ : teamDriftOp₁ cexParams = 0 := by
  ext x; rw [teamDriftOp₁_def]; simp [cexParams]

@[simp]
private lemma cexParams_teamDriftOp₂ : teamDriftOp₂ cexParams = 0 := by
  ext x; rw [teamDriftOp₂_def]; simp [cexParams]

@[simp]
private lemma cexParams_noiseOp : noiseOp cexParams = 0 := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [cexParams]) (by simp [cexParams])

@[simp]
private lemma cexParams_stateCostOp₁ : stateCostOp₁ cexParams = 0 := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [cexParams]) (by simp [cexParams])

@[simp]
private lemma cexParams_stateCostOp₂ : stateCostOp₂ cexParams = 0 := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [cexParams]) (by simp [cexParams])

@[simp]
private lemma cexParams_termCostOp₁ : termCostOp₁ cexParams = 0 := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [cexParams]) (by simp [cexParams])

private lemma cexParams_termCostOp₂ :
    termCostOp₂ cexParams = blockOp 0 0 0 (ContinuousLinearMap.id ℝ TeamSpace) := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [cexParams]
  · simp [cexParams]

private lemma cexParams_driftOp (ε : ℝ) :
    driftOp cexParams ε = blockOp 0 0 (ε • meanGraphonOp) 0 := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [cexParams]
  · simp [cexParams]

private lemma cexParams_controlOp₁_comp_adj :
    controlOp₁ cexParams ∘L (controlOp₁ cexParams).adjoint =
      blockOp (ContinuousLinearMap.id ℝ TeamSpace) 0 0 0 := by
  rw [controlOp₁_comp_adjoint]; simp [cexParams]

private lemma cexParams_controlOp₂_comp_adj :
    controlOp₂ cexParams ∘L (controlOp₂ cexParams).adjoint =
      blockOp 0 0 0 (ContinuousLinearMap.id ℝ TeamSpace) := by
  rw [controlOp₂_comp_adjoint]; simp [cexParams]

private lemma cexParams_bigStateCostOp : bigStateCostOp cexParams = 0 := by
  rw [bigStateCostOp_def, cexParams_stateCostOp₁, cexParams_stateCostOp₂, blockOp_zero]

private lemma norm_cexParams_bigDriftOp_le (ε : ℝ) : ‖bigDriftOp cexParams ε‖ ≤ |ε| := by
  rw [bigDriftOp_def, norm_diagSelfAdjointOp_eq_max, max_self, cexParams_driftOp]
  have h1 := opNorm_blockOp_le (0 : TeamSpace →L[ℝ] TeamSpace)
    (0 : TeamSpace →L[ℝ] TeamSpace) (ε • meanGraphonOp) (0 : TeamSpace →L[ℝ] TeamSpace)
  simp only [norm_zero, zero_add, add_zero] at h1
  have h2 : ‖ε • meanGraphonOp‖ ≤ |ε| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg ε) (norm_graphonOp_le_one meanGraphon)
  exact h1.trans h2

private lemma norm_cexParams_bigControlQuadOp_le : ‖bigControlQuadOp cexParams‖ ≤ 2 := by
  have hR11 : cexParams.R₁₁ = 1 := rfl
  have hR22 : cexParams.R₂₂ = 1 := rfl
  rw [bigControlQuadOp_def, norm_diagSelfAdjointOp_eq_max, hR11, hR22,
    show (2 / (1 : ℝ)) = 2 by norm_num, cexParams_controlOp₁_comp_adj,
    cexParams_controlOp₂_comp_adj]
  have h1 : ‖(2 : ℝ) • blockOp (ContinuousLinearMap.id ℝ TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace) 0‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hb := opNorm_blockOp_le (ContinuousLinearMap.id ℝ TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace)
    simp only [norm_zero, add_zero] at hb
    linarith [hb.trans norm_id_le]
  have h2 : ‖(2 : ℝ) • blockOp (0 : TeamSpace →L[ℝ] TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
      (ContinuousLinearMap.id ℝ TeamSpace)‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hb := opNorm_blockOp_le (0 : TeamSpace →L[ℝ] TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
      (ContinuousLinearMap.id ℝ TeamSpace)
    simp only [norm_zero, zero_add] at hb
    linarith [hb.trans norm_id_le]
  exact max_le h1 h2

private lemma norm_cexParams_bigCrossControlOp_le : ‖bigCrossControlOp cexParams‖ ≤ 2 := by
  have hR11 : cexParams.R₁₁ = 1 := rfl
  have hR12 : cexParams.R₁₂ = 1 := rfl
  have hR21 : cexParams.R₂₁ = 0 := rfl
  have hR22 : cexParams.R₂₂ = 1 := rfl
  rw [bigCrossControlOp_def, norm_diagSelfAdjointOp_eq_max, hR11, hR12, hR21, hR22,
    show (2 * (1 : ℝ) / (1 : ℝ) ^ 2) = 2 by norm_num,
    show (2 * (0 : ℝ) / (1 : ℝ) ^ 2) = 0 by norm_num, zero_smul,
    cexParams_controlOp₂_comp_adj, norm_zero]
  have h1 : ‖(2 : ℝ) • blockOp (0 : TeamSpace →L[ℝ] TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
      (ContinuousLinearMap.id ℝ TeamSpace)‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hb := opNorm_blockOp_le (0 : TeamSpace →L[ℝ] TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
      (ContinuousLinearMap.id ℝ TeamSpace)
    simp only [norm_zero, zero_add] at hb
    linarith [hb.trans norm_id_le]
  exact max_le h1 (by norm_num)

private lemma norm_cexParams_bigTermCostOp :
    ‖(bigTermCostOp cexParams : FourTeamSpace →L[ℝ] FourTeamSpace)‖ = 1 := by
  rw [coe_bigTermCostOp, norm_diagSelfAdjointOp_eq_max, cexParams_termCostOp₁, norm_zero,
    cexParams_termCostOp₂, max_eq_right (norm_nonneg _)]
  refine le_antisymm ?_ ?_
  · have hb := opNorm_blockOp_le (0 : TeamSpace →L[ℝ] TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
      (ContinuousLinearMap.id ℝ TeamSpace)
    simp only [norm_zero, zero_add] at hb
    exact hb.trans norm_id_le
  · have hx0 : ‖cexInitialState‖ = 1 := by
      have hsq : ‖cexInitialState‖ ^ 2 = 1 := by
        rw [cexInitialState, WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, zero_add,
          norm_unitConstTeam, one_pow]
      nlinarith [norm_nonneg cexInitialState]
    have hval : blockOp (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
        (0 : TeamSpace →L[ℝ] TeamSpace) (ContinuousLinearMap.id ℝ TeamSpace) cexInitialState =
        cexInitialState := by
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [cexInitialState]
      · simp [cexInitialState]
    have hle := (blockOp (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) (ContinuousLinearMap.id ℝ TeamSpace)).le_opNorm
      cexInitialState
    rw [hval, hx0, mul_one] at hle
    exact hle

end CounterexampleData

/-! ### Section 2: Riccati existence with norm bound `‖Pi t‖ ≤ 2` for `ε = 1` and small `ε` -/

section CounterexampleRiccati

private lemma continuousOn_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set ℝ} {f : ℝ → F →L[ℝ] G} {g : ℝ → E →L[ℝ] F}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ f t ∘L g t) s :=
  (ContinuousLinearMap.compL ℝ E F G).isBoundedBilinearMap.continuous.comp_continuousOn
    (hf.prodMk hg)

private lemma hasDerivWithinAt_block1 {f : ℝ → DiagSelfAdjointOp}
    {D : DiagSelfAdjointOp} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f D s t) :
    HasDerivWithinAt (fun u ↦ (f u).block1) D.block1 s t := by
  let pr1 : (FourTeamSpace →L[ℝ] FourTeamSpace) →L[ℝ] (JointStateSpace →L[ℝ] JointStateSpace) :=
    (ContinuousLinearMap.compL ℝ JointStateSpace FourTeamSpace JointStateSpace
      (WithLp.fstL 2 ℝ JointStateSpace JointStateSpace)).comp
      ((ContinuousLinearMap.compL ℝ JointStateSpace FourTeamSpace FourTeamSpace).flip
        (WithLp.inlL 2 ℝ JointStateSpace JointStateSpace))
  have hL : (fun u ↦ (f u).block1) =
      fun u ↦ pr1 (DiagSelfAdjointSubmodule.subtypeL (f u)) := by
    ext u x; simp [pr1, DiagSelfAdjointOp.block1_def, blockEntry11_def]
  have hD : D.block1 = pr1 (DiagSelfAdjointSubmodule.subtypeL D) := by
    ext x; simp [pr1, DiagSelfAdjointOp.block1_def, blockEntry11_def]
  rw [hL, hD]
  exact (pr1.comp DiagSelfAdjointSubmodule.subtypeL).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_block2 {f : ℝ → DiagSelfAdjointOp}
    {D : DiagSelfAdjointOp} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f D s t) :
    HasDerivWithinAt (fun u ↦ (f u).block2) D.block2 s t := by
  let pr2 : (FourTeamSpace →L[ℝ] FourTeamSpace) →L[ℝ] (JointStateSpace →L[ℝ] JointStateSpace) :=
    (ContinuousLinearMap.compL ℝ JointStateSpace FourTeamSpace JointStateSpace
      (WithLp.sndL 2 ℝ JointStateSpace JointStateSpace)).comp
      ((ContinuousLinearMap.compL ℝ JointStateSpace FourTeamSpace FourTeamSpace).flip
        (WithLp.inrL 2 ℝ JointStateSpace JointStateSpace))
  have hL : (fun u ↦ (f u).block2) =
      fun u ↦ pr2 (DiagSelfAdjointSubmodule.subtypeL (f u)) := by
    ext u x; simp [pr2, DiagSelfAdjointOp.block2_def, blockEntry22_def]
  have hD : D.block2 = pr2 (DiagSelfAdjointSubmodule.subtypeL D) := by
    ext x; simp [pr2, DiagSelfAdjointOp.block2_def, blockEntry22_def]
  rw [hL, hD]
  exact (pr2.comp DiagSelfAdjointSubmodule.subtypeL).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma isCoupledRiccatiSolution_of_bigRiccati {ε : ℝ} {Pi : ℝ → DiagSelfAdjointOp}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt Pi (bigRiccatiRhs cexParams ε (Pi t)) (Icc (0 : ℝ) cexParams.T) t)
    (hterm : Pi cexParams.T = bigTermCostOp cexParams) :
    IsCoupledRiccatiSolution cexParams ε (fun t ↦ (Pi t).block1) (fun t ↦ (Pi t).block2) := by
  let Pi₁ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ (Pi t).block1
  let Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ (Pi t).block2
  have hPi₁_cont : ContinuousOn Pi₁ (Icc (0 : ℝ) cexParams.T) :=
    fun t ht ↦ (hasDerivWithinAt_block1 (hderiv t ht)).continuousWithinAt
  have hPi₂_cont : ContinuousOn Pi₂ (Icc (0 : ℝ) cexParams.T) :=
    fun t ht ↦ (hasDerivWithinAt_block2 (hderiv t ht)).continuousWithinAt
  have hc_block {c₁ c₂ c₃ : ℝ} {K S₁ S₂ Q : JointStateSpace →L[ℝ] JointStateSpace}
      {A B : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
      (hA : ContinuousOn A (Icc (0 : ℝ) cexParams.T))
      (hB : ContinuousOn B (Icc (0 : ℝ) cexParams.T)) :
      ContinuousOn (fun t ↦ -(A t ∘L K + K.adjoint ∘L A t -
        c₁ • (A t ∘L S₁ ∘L A t) - c₂ • (A t ∘L S₂ ∘L B t) -
        c₂ • (B t ∘L S₂ ∘L A t) + c₃ • (B t ∘L S₂ ∘L B t) + Q))
        (Icc (0 : ℝ) cexParams.T) := by
    have hK : ContinuousOn (fun _ : ℝ ↦ K) (Icc (0 : ℝ) cexParams.T) := continuousOn_const
    have hKa : ContinuousOn (fun _ : ℝ ↦ K.adjoint) (Icc (0 : ℝ) cexParams.T) :=
      continuousOn_const
    have hS1 : ContinuousOn (fun _ : ℝ ↦ S₁) (Icc (0 : ℝ) cexParams.T) := continuousOn_const
    have hS2 : ContinuousOn (fun _ : ℝ ↦ S₂) (Icc (0 : ℝ) cexParams.T) := continuousOn_const
    have hQ : ContinuousOn (fun _ : ℝ ↦ Q) (Icc (0 : ℝ) cexParams.T) := continuousOn_const
    have h1 := continuousOn_clm_comp hA hK
    have h2 := continuousOn_clm_comp hKa hA
    have h3 := (continuousOn_clm_comp hA (continuousOn_clm_comp hS1 hA)).const_smul c₁
    have h4 := (continuousOn_clm_comp hA (continuousOn_clm_comp hS2 hB)).const_smul c₂
    have h5 := (continuousOn_clm_comp hB (continuousOn_clm_comp hS2 hA)).const_smul c₂
    have h6 := (continuousOn_clm_comp hB (continuousOn_clm_comp hS2 hB)).const_smul c₃
    exact ((((((h1.add h2).sub h3).sub h4).sub h5).add h6).add hQ).neg
  have hforw := coupledRiccatiForm_of_hasDerivWithinAt_bigRiccati cexParams ε hderiv hterm
  refine ⟨fun t ht ↦ (hforw.1 t ht).1, fun t ht ↦ (hforw.1 t ht).2, hforw.2.1, hforw.2.2.1,
    fun t ↦ coupledRiccatiBlock₁ cexParams ε (Pi₁ t) (Pi₂ t),
    fun t ↦ coupledRiccatiBlock₂ cexParams ε (Pi₁ t) (Pi₂ t),
    fun t ht ↦ (hasDerivWithinAt_block1 (hderiv t ht)).congr_deriv
      (block1_bigRiccatiRhs cexParams ε (Pi t)),
    fun t ht ↦ (hasDerivWithinAt_block2 (hderiv t ht)).congr_deriv
      (block2_bigRiccatiRhs cexParams ε (Pi t)),
    ?_, ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hhc := hc_block
      (c₁ := 2 / cexParams.R₁₁) (c₂ := 2 / cexParams.R₂₂)
      (c₃ := ε * (2 * cexParams.R₁₂ / cexParams.R₂₂ ^ 2)) (K := driftOp cexParams ε)
      (S₁ := controlOp₁ cexParams ∘L (controlOp₁ cexParams).adjoint)
      (S₂ := controlOp₂ cexParams ∘L (controlOp₂ cexParams).adjoint)
      (Q := stateCostOp₁ cexParams) hPi₁_cont hPi₂_cont
    simp_rw [comp_assoc] at hhc
    simp_rw [coupledRiccatiBlock₁_def]
    exact hhc
  · have hhc := hc_block
      (c₁ := 2 / cexParams.R₂₂) (c₂ := 2 / cexParams.R₁₁)
      (c₃ := ε * (2 * cexParams.R₂₁ / cexParams.R₁₁ ^ 2)) (K := driftOp cexParams ε)
      (S₁ := controlOp₂ cexParams ∘L (controlOp₂ cexParams).adjoint)
      (S₂ := controlOp₁ cexParams ∘L (controlOp₁ cexParams).adjoint)
      (Q := stateCostOp₂ cexParams) hPi₂_cont hPi₁_cont
    simp_rw [comp_assoc] at hhc
    simp_rw [coupledRiccatiBlock₂_def]
    exact hhc
  · rw [coupledRiccatiBlock₁_inner_self cexParams ε (hforw.1 t ht).1 x]
    simp only [smul_apply, comp_apply, inner_smul_left, conj_trivial]
    have hc : ε * (2 * cexParams.R₁₂ / cexParams.R₂₂ ^ 2) =
        ε * cexParams.R₁₂ * (2 / cexParams.R₂₂ ^ 2) := by ring
    rw [hc]; linarith
  · rw [coupledRiccatiBlock₂_inner_self cexParams ε (hforw.1 t ht).2 x]
    simp only [smul_apply, comp_apply, inner_smul_left, conj_trivial]
    have hc : ε * (2 * cexParams.R₂₁ / cexParams.R₁₁ ^ 2) =
        ε * cexParams.R₂₁ * (2 / cexParams.R₁₁ ^ 2) := by ring
    rw [hc]; linarith

private lemma exists_cex_bigRiccati_unitCoupling :
    ∃ Pi : ℝ → DiagSelfAdjointOp,
      Pi cexParams.T = bigTermCostOp cexParams ∧
      (∀ t ∈ Icc (0 : ℝ) cexParams.T, ‖Pi t‖ ≤ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) cexParams.T,
        HasDerivWithinAt Pi (bigRiccatiRhs cexParams 1 (Pi t)) (Icc (0 : ℝ) cexParams.T) t) := by
  have hT_eq : (cexParams.T : ℝ) - (1 / 100 : ℝ) = 0 := by norm_num [cexParams]
  have hg : ‖(bigTermCostOp cexParams : FourTeamSpace →L[ℝ] FourTeamSpace)‖ = 1 :=
    norm_cexParams_bigTermCostOp
  have hd : ‖bigDriftOp cexParams 1‖ ≤ 1 := by
    simpa using norm_cexParams_bigDriftOp_le 1
  have hcq := norm_cexParams_bigControlQuadOp_le
  have hcc := norm_cexParams_bigCrossControlOp_le
  have hsw := norm_bigSwapOp_le_one
  have hsc : ‖bigStateCostOp cexParams‖ = 0 := by rw [cexParams_bigStateCostOp, norm_zero]
  have hineq₁ :
      let r := 2 * ‖(bigTermCostOp cexParams : FourTeamSpace →L[ℝ] FourTeamSpace)‖
      (1 / 100 : ℝ) * (2 * r * ‖bigDriftOp cexParams 1‖ + r ^ 2 * ‖bigControlQuadOp cexParams‖ +
        2 * r ^ 2 * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp cexParams‖ +
        r ^ 2 * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp cexParams‖ +
        ‖bigStateCostOp cexParams‖) ≤
        ‖(bigTermCostOp cexParams : FourTeamSpace →L[ℝ] FourTeamSpace)‖ := by
    dsimp only; rw [hg, hsc]
    have hsw2 : ‖bigSwapOp‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg bigSwapOp]
    have hsw4 : ‖bigSwapOp‖ ^ 4 ≤ 1 := by nlinarith [sq_nonneg ‖bigSwapOp‖]
    nlinarith [norm_nonneg (bigDriftOp cexParams 1), norm_nonneg (bigControlQuadOp cexParams),
      norm_nonneg (bigCrossControlOp cexParams)]
  have hineq₂ :
      let r := 2 * ‖(bigTermCostOp cexParams : FourTeamSpace →L[ℝ] FourTeamSpace)‖
      (1 / 100 : ℝ) * (2 * ‖bigDriftOp cexParams 1‖ + 2 * r * ‖bigControlQuadOp cexParams‖ +
        4 * r * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp cexParams‖ +
        2 * r * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp cexParams‖) ≤ (1 / 2 : ℝ) := by
    dsimp only; rw [hg]
    have hsw2 : ‖bigSwapOp‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg bigSwapOp]
    have hsw4 : ‖bigSwapOp‖ ^ 4 ≤ 1 := by nlinarith [sq_nonneg ‖bigSwapOp‖]
    nlinarith [norm_nonneg (bigDriftOp cexParams 1), norm_nonneg (bigControlQuadOp cexParams),
      norm_nonneg (bigCrossControlOp cexParams)]
  obtain ⟨⟨Pi, _, hPi_T, hPi_bd, hPi_deriv⟩, _⟩ :=
    thm_localExistence_unitCoupling cexParams (α := 1 / 2) (τ := 1 / 100)
      ⟨by norm_num, by norm_num⟩ (by norm_num) hineq₁ hineq₂
  rw [hT_eq] at hPi_bd hPi_deriv
  rw [hg, mul_one] at hPi_bd
  exact ⟨Pi, hPi_T, hPi_bd, hPi_deriv⟩

private lemma exists_cex_bigRiccati_smallEps :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀,
      ∃ Pi : ℝ → DiagSelfAdjointOp,
        Pi cexParams.T = bigTermCostOp cexParams ∧
        (∀ t ∈ Icc (0 : ℝ) cexParams.T, ‖Pi t‖ ≤ 2) ∧
        (∀ t ∈ Icc (0 : ℝ) cexParams.T,
          HasDerivWithinAt Pi (bigRiccatiRhs cexParams ε (Pi t)) (Icc (0 : ℝ) cexParams.T) t) := by
  let c : ℝ → ℝ := fun t ↦ (1 + 2 * ((cexParams.T : ℝ) - t))⁻¹
  have hc_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) cexParams.T) :
      0 < 1 + 2 * ((cexParams.T : ℝ) - t) := by linarith [ht.1, ht.2]
  have hc_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) cexParams.T) : c t ≤ 1 := by
    dsimp only [c]; exact inv_le_one_of_one_le₀ (by linarith [ht.2])
  have hc_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) cexParams.T) : 0 ≤ c t :=
    (inv_pos.mpr (hc_pos ht)).le
  let E : JointStateSpace →L[ℝ] JointStateSpace :=
    blockOp 0 0 0 (ContinuousLinearMap.id ℝ TeamSpace)
  have hE_sa : IsSelfAdjoint E := by
    rw [isSelfAdjoint_blockOp_iff]
    exact ⟨IsSelfAdjoint.zero _, adjoint_id, by simp⟩
  let E_op : DiagSelfAdjointOp := diagSelfAdjointMk 0 E (IsSelfAdjoint.zero _) hE_sa
  let ybar : ℝ → DiagSelfAdjointOp := fun t ↦ c t • E_op
  have hybar_T : ybar cexParams.T = bigTermCostOp cexParams := by
    have hcT : c cexParams.T = 1 := by dsimp [c]; norm_num
    ext1; simp [ybar, E_op, hcT, E, cexParams_termCostOp₁, cexParams_termCostOp₂]
  have hybar_mem : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      (ybar t, t) ∈ tikhonovTube (2 : ℝ) (cexParams.T : ℝ) := fun t ht ↦ by
    refine ⟨?_, ht⟩
    change ‖((ybar t : DiagSelfAdjointOp) : FourTeamSpace →L[ℝ] FourTeamSpace)‖ < 2
    dsimp only [ybar]
    rw [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg (hc_nn ht),
      coe_diagSelfAdjointMk, norm_diagSelfAdjointOp_eq_max, norm_zero,
      max_eq_right (norm_nonneg _)]
    have hE_le : ‖E‖ ≤ 1 := by
      have hb := opNorm_blockOp_le (0 : TeamSpace →L[ℝ] TeamSpace)
        (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
        (ContinuousLinearMap.id ℝ TeamSpace)
      simp only [norm_zero, zero_add] at hb
      exact hb.trans norm_id_le
    nlinarith [hc_le ht, hc_nn ht]
  have hc_deriv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) cexParams.T) :
      HasDerivWithinAt c (2 * c t ^ 2) (Icc (0 : ℝ) cexParams.T) t := by
    have hlin : HasDerivWithinAt (fun s ↦ 1 + 2 * ((cexParams.T : ℝ) - s)) (-2)
        (Icc (0 : ℝ) cexParams.T) t := by
      have hsub : HasDerivWithinAt (fun s : ℝ ↦ (cexParams.T : ℝ) - s) (-1)
          (Icc (0 : ℝ) cexParams.T) t :=
        ((hasDerivWithinAt_const t _ _).sub (hasDerivWithinAt_id t _)).congr_deriv (by ring)
      exact ((hasDerivWithinAt_const t _ _).add (hsub.const_mul 2)).congr_deriv (by ring)
    refine (hlin.inv (hc_pos ht).ne').congr_deriv ?_
    dsimp only [c]; rw [neg_neg, div_eq_mul_inv, inv_pow]
  have hybar_deriv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt ybar (bigRiccatiRhs cexParams 0 (ybar t)) (Icc (0 : ℝ) cexParams.T) t := by
    intro t ht
    have hd := ((hc_deriv ht).smul
      (hasDerivWithinAt_const t (Icc (0 : ℝ) cexParams.T) E_op)).congr_deriv
      (by rw [smul_zero, zero_add])
    have hrhs : (2 * c t ^ 2) • E_op = bigRiccatiRhs cexParams 0 (ybar t) := by
      ext1
      dsimp only [ybar, E_op]
      rw [coe_bigRiccatiRhs]
      simp only [Submodule.coe_smul, coe_diagSelfAdjointMk, ← blockOp_smul, smul_zero]
      rw [bigRiccatiRaw_blockOp]
      have hcb1 : coupledRiccatiBlock₁ cexParams 0 0 (c t • E) = 0 := by
        rw [coupledRiccatiBlock₁_def, cexParams_stateCostOp₁]
        simp only [zero_comp, comp_zero, zero_mul, zero_smul, smul_zero, add_zero, sub_zero,
          neg_zero]
      have hcb2 : coupledRiccatiBlock₂ cexParams 0 0 (c t • E) = (2 * c t ^ 2) • E := by
        have hE_comp : E ∘L controlOp₂ cexParams ∘L (controlOp₂ cexParams).adjoint ∘L E = E := by
          rw [← comp_assoc (controlOp₂ cexParams) _ E, cexParams_controlOp₂_comp_adj]
          ext z; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [E]) (by simp [E])
        have hR22 : cexParams.R₂₂ = 1 := rfl
        rw [coupledRiccatiBlock₂_def, cexParams_driftOp, cexParams_stateCostOp₂]
        simp only [zero_mul, zero_smul, blockOp_zero, map_zero, comp_zero, zero_comp,
          smul_zero, add_zero, sub_zero]
        rw [hR22, show (2 / (1 : ℝ)) = 2 by norm_num]
        simp only [smul_comp, comp_smul, smul_smul, hE_comp]
        rw [neg_sub, sub_zero]; congr 1; ring
      rw [hcb1, hcb2]
    rw [hrhs] at hd
    exact hd
  have hf_lip : ∀ ⦃op₁ op₂ : DiagSelfAdjointOp⦄, ‖op₁‖ < (2 : ℝ) → ‖op₂‖ < (2 : ℝ) →
      ∀ _ : ℝ, ∀ ⦃ε : ℝ⦄, |ε| ≤ 1 →
      ‖bigRiccatiRhs cexParams ε op₁ - bigRiccatiRhs cexParams ε op₂‖ ≤ 34 * ‖op₁ - op₂‖ := by
    intro op₁ op₂ hop₁ hop₂ _ ε hε
    have hd := norm_cexParams_bigDriftOp_le ε |>.trans hε
    have hcq := norm_cexParams_bigControlQuadOp_le
    have hcc := norm_cexParams_bigCrossControlOp_le
    have hsw := norm_bigSwapOp_le_one
    have hsw2 : ‖bigSwapOp‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg bigSwapOp]
    have hsw4 : ‖bigSwapOp‖ ^ 4 ≤ 1 := by nlinarith [sq_nonneg ‖bigSwapOp‖]
    have hterm3 : 4 * 2 * ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp cexParams‖ ≤ 16 := by
      have h1 : ‖bigSwapOp‖ ^ 2 * ‖bigControlQuadOp cexParams‖ ≤ 2 := by
        nlinarith [sq_nonneg ‖bigSwapOp‖, norm_nonneg (bigControlQuadOp cexParams)]
      linarith
    have hterm4 : 2 * |ε| * 2 * ‖bigSwapOp‖ ^ 4 * ‖bigCrossControlOp cexParams‖ ≤ 8 := by
      have h1 : |ε| * ‖bigSwapOp‖ ^ 4 ≤ 1 := by nlinarith [abs_nonneg ε, sq_nonneg ‖bigSwapOp‖]
      nlinarith [h1, norm_nonneg (bigCrossControlOp cexParams)]
    have hbd := norm_bigRiccatiRhs_sub_le cexParams ε (by norm_num : (0 : ℝ) ≤ 2) hop₁.le hop₂.le
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith
  obtain ⟨ε₀, hε₀_pos, _, hex⟩ := exists_perturbed_terminal_ode_solution cexParams.T.coe_nonneg
    zero_lt_one ((continuous_bigRiccatiRhs cexParams).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn
    hf_lip hybar_deriv hybar_T hybar_mem
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  obtain ⟨Pi, hPi_T, hPi_mem, hPi_deriv, _⟩ := hex ε hε
  exact ⟨Pi, hPi_T, fun t ht ↦ (hPi_mem t ht).1.le, hPi_deriv⟩

end CounterexampleRiccati

/-! ### Section 3: Core second-derivative contradiction and open-loop disproofs -/

section DisproofEngine

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

private lemma hasDerivWithinAt_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → F →L[ℝ] G} {g : ℝ → E →L[ℝ] F} {f' : F →L[ℝ] G} {g' : E →L[ℝ] F}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ f u ∘L g u) (f' ∘L g t + f t ∘L g') s t :=
  hf.clm_comp hg

private lemma continuous_on_Icc_eq_zero_of_integral_sq_zero {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {u : ℝ → TeamSpace} (hcont : ContinuousOn u (Icc (0 : ℝ) T))
    (hint : ∫ s in Icc (0 : ℝ) T, ‖u s‖ ^ 2 = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, u t = 0 := by
  have hsq_cont : ContinuousOn (fun s ↦ ‖u s‖ ^ 2) (Icc (0 : ℝ) T) :=
    (continuous_norm.comp_continuousOn hcont).pow 2
  have hae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ‖u s‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_cont.integrableOn_Icc).mp hint
  intro t ht
  by_contra hne
  have hpos : 0 < ‖u t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hnhds : ∀ᶠ s in 𝓝[Icc (0 : ℝ) T] t, 0 < ‖u s‖ ^ 2 :=
    (hsq_cont t ht).eventually (Ioi_mem_nhds hpos)
  rw [ae_iff] at hae
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  have hsub_oo : Set.Nonempty (Metric.ball t δ ∩ Ioo (0 : ℝ) T) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · refine ⟨min (δ / 2) (T / 2), ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero,
          abs_of_pos (lt_min (half_pos hδ_pos) (half_pos hT))]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      · exact ⟨lt_min (half_pos hδ_pos) (half_pos hT),
          (min_le_right _ _).trans_lt (half_lt_self hT)⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | htT
      · refine ⟨T - min (δ / 2) (T / 2), ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq,
            show (T : ℝ) - min (δ / 2) (T / 2) - T = -(min (δ / 2) (T / 2)) by ring, abs_neg,
            abs_of_pos (lt_min (half_pos hδ_pos) (half_pos hT))]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
        · exact ⟨by linarith [min_le_right (δ / 2) ((T : ℝ) / 2)],
            sub_lt_self _ (lt_min (half_pos hδ_pos) (half_pos hT))⟩
      · exact ⟨t, Metric.mem_ball_self hδ_pos, ht0, htT⟩
  have hvol_oo : 0 < volume (Metric.ball t δ ∩ Ioo (0 : ℝ) T) :=
    (Metric.isOpen_ball.inter isOpen_Ioo).measure_pos volume hsub_oo
  have hvol : 0 < volume (Metric.ball t δ ∩ Icc (0 : ℝ) T) :=
    lt_of_lt_of_le hvol_oo (measure_mono (Set.inter_subset_inter_right _ Ioo_subset_Icc_self))
  have hmem_null : Metric.ball t δ ∩ Icc (0 : ℝ) T ⊆ {s | ¬ ‖u s‖ ^ 2 = 0} :=
    fun s hs h0 ↦ (hball hs).ne' h0
  have hle0 : volume (Metric.ball t δ ∩ Icc (0 : ℝ) T) = 0 := by
    have h1 : volume.restrict (Icc (0 : ℝ) T) (Metric.ball t δ ∩ Icc (0 : ℝ) T) = 0 :=
      measure_mono_null hmem_null hae
    rwa [Measure.restrict_apply (measurableSet_ball.inter measurableSet_Icc),
      Set.inter_assoc, Set.inter_self] at h1
  exact hvol.ne' hle0

private lemma cexParams_teamCost₁_eq {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {v₁ v₂ : ℝ≥0 → Ω → TeamSpace}
    (hv₁ : IsAdmissibleControl ℱ μP cexParams.T v₁)
    (hv₂ : IsAdmissibleControl ℱ μP cexParams.T v₂)
    (x : ℝ≥0 → Ω → JointStateSpace) :
    teamCost₁ cexParams ε μP x v₁ v₂ =
      (1 / 2 : ℝ) * (∫ ω, (∫ s in Icc (0 : ℝ) cexParams.T, ‖v₁ s.toNNReal ω‖ ^ 2) ∂μP) +
        (1 / 2 : ℝ) * ε *
          (∫ ω, (∫ s in Icc (0 : ℝ) cexParams.T, ‖v₂ s.toNNReal ω‖ ^ 2) ∂μP) := by
  rw [teamCost₁_def]
  have hterm : ∫ ω, ⟪termCostOp₁ cexParams (x cexParams.T ω), x cexParams.T ω⟫_ℝ ∂μP = 0 := by
    simp [cexParams_termCostOp₁]
  rw [hterm, add_zero]
  have hrun (y : JointStateSpace) (a b : TeamSpace) :
      runningCost₁ cexParams ε y a b = (1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ε * ‖b‖ ^ 2 := by
    rw [runningCost₁_eq_norm_sq]; simp [cexParams]; ring
  have hint_ae : ∀ᵐ ω ∂μP,
      (∫ s in Icc (0 : ℝ) cexParams.T,
        runningCost₁ cexParams ε (x s.toNNReal ω) (v₁ s.toNNReal ω) (v₂ s.toNNReal ω)) =
      (1 / 2 : ℝ) * (∫ s in Icc (0 : ℝ) cexParams.T, ‖v₁ s.toNNReal ω‖ ^ 2) +
        (1 / 2 : ℝ) * ε * (∫ s in Icc (0 : ℝ) cexParams.T, ‖v₂ s.toNNReal ω‖ ^ 2) := by
    filter_upwards [hv₁.2.1, hv₂.2.1] with ω hω₁ hω₂
    simp_rw [hrun]
    rw [integral_add (hω₁.const_mul _) (hω₂.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [integral_congr_ae hint_ae,
    integral_add (hv₁.2.2.const_mul _) (hv₂.2.2.const_mul _),
    integral_const_mul, integral_const_mul]

private lemma norm_snd_le_jointState (z : JointStateSpace) : ‖z.snd‖ ≤ ‖z‖ := by
  have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 z]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg z.snd, norm_nonneg z]

private def cexE : JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp 0 0 0 (ContinuousLinearMap.id ℝ TeamSpace)

private lemma cexE_apply_fst (z : JointStateSpace) : (cexE z).fst = 0 := by simp [cexE]

private lemma cexE_comp_cexE : cexE ∘L cexE = cexE := by
  ext z; refine WithLp.ofLp_injective 2 <| Prod.ext (by simp [cexE]) (by simp [cexE])

private lemma cex_second_deriv_contradiction {ε : ℝ} (hε : ε ≠ 0)
    {Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace} {y : ℝ → JointStateSpace}
    (hT_pos : (0 : ℝ) < cexParams.T)
    (hPi₁_deriv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt Pi₁ (coupledRiccatiBlock₁ cexParams ε (Pi₁ t) (Pi₂ t))
        (Icc (0 : ℝ) cexParams.T) t)
    (hPi₂_deriv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt Pi₂ (coupledRiccatiBlock₂ cexParams ε (Pi₁ t) (Pi₂ t))
        (Icc (0 : ℝ) cexParams.T) t)
    (hPi₁_T : Pi₁ cexParams.T = 0) (hPi₂_T : Pi₂ cexParams.T = cexE)
    (hy_deriv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt y
        ((driftOp cexParams ε + controlOp₂ cexParams ∘L
          (-(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp (Pi₂ t)))) (y t))
        (Icc (0 : ℝ) cexParams.T) t)
    (hy_fst_zero : ∀ t ∈ Icc (0 : ℝ) cexParams.T, (y t).fst = 0)
    (hK1_zero : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      (-(2 / cexParams.R₁₁) • ((controlOp₁ cexParams).adjoint.comp (Pi₁ t))) (y t) = 0)
    (hyT_inner : (23 / 24 : ℝ) ≤ ⟪(y cexParams.T).snd, unitConstTeam⟫_ℝ) : False := by
  let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp (Pi₂ t))
  let G : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun t ↦ driftOp cexParams ε + controlOp₂ cexParams ∘L Kbar₂ t
  let e₁Vec : JointStateSpace := WithLp.toLp 2 (unitConstTeam, (0 : TeamSpace))
  let g : ℝ → ℝ := fun t ↦ ⟪Pi₁ t (y t), e₁Vec⟫_ℝ
  have hg_zero : ∀ t ∈ Icc (0 : ℝ) cexParams.T, g t = 0 := fun t ht ↦ by
    have hK := hK1_zero t ht
    have hR11 : cexParams.R₁₁ = 1 := rfl
    have hB1 : cexParams.B₁ = 1 := rfl
    rw [hR11, adjoint_controlOp₁, hB1, one_smul] at hK
    have hfst0 : (Pi₁ t (y t)).fst = 0 := by
      have h1 : (-(2 / (1 : ℝ))) • (Pi₁ t (y t)).fst = 0 := by simpa using hK
      exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
    simp [g, e₁Vec, WithLp.prod_inner_apply, hfst0]
  let Pi₁' : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun t ↦ coupledRiccatiBlock₁ cexParams ε (Pi₁ t) (Pi₂ t)
  let g₁ : ℝ → ℝ := fun t ↦ ⟪Pi₁' t (y t) + Pi₁ t (G t (y t)), e₁Vec⟫_ℝ
  have hg₁_zero : ∀ t ∈ Icc (0 : ℝ) cexParams.T, g₁ t = 0 := fun t ht ↦ by
    have hd_g : HasDerivWithinAt g (g₁ t) (Icc (0 : ℝ) cexParams.T) t := by
      have hd_app : HasDerivWithinAt (fun u ↦ Pi₁ u (y u)) (Pi₁' t (y t) + Pi₁ t (G t (y t)))
          (Icc (0 : ℝ) cexParams.T) t :=
        (hPi₁_deriv t ht).clm_apply (hy_deriv t ht)
      exact (HasDerivWithinAt.inner ℝ hd_app (hasDerivWithinAt_const t _ e₁Vec)).congr_deriv
        (by simp [g₁, Pi₁'])
    have hd_0 : HasDerivWithinAt g 0 (Icc (0 : ℝ) cexParams.T) t :=
      (hasDerivWithinAt_const t (Icc (0 : ℝ) cexParams.T) (0 : ℝ)).congr
        (fun s hs ↦ hg_zero s hs) (hg_zero t ht)
    have hux := (uniqueDiffOn_Icc hT_pos).uniqueDiffWithinAt ht
    exact (hd_g.derivWithin hux).symm.trans (hd_0.derivWithin hux)
  have hT_mem : (cexParams.T : ℝ) ∈ Icc (0 : ℝ) cexParams.T := ⟨cexParams.T.coe_nonneg, le_rfl⟩
  let S₁ : JointStateSpace →L[ℝ] JointStateSpace :=
    (2 : ℝ) • blockOp (ContinuousLinearMap.id ℝ TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
      (0 : TeamSpace →L[ℝ] TeamSpace) 0
  let S₂ : JointStateSpace →L[ℝ] JointStateSpace := (2 : ℝ) • cexE
  let K : JointStateSpace →L[ℝ] JointStateSpace := blockOp 0 0 (ε • meanGraphonOp) 0
  have hB1 (A B : JointStateSpace →L[ℝ] JointStateSpace) :
      A ∘L controlOp₁ cexParams ∘L (controlOp₁ cexParams).adjoint ∘L B =
        A ∘L blockOp (ContinuousLinearMap.id ℝ TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace)
          (0 : TeamSpace →L[ℝ] TeamSpace) 0 ∘L B := by
    rw [← comp_assoc (controlOp₁ cexParams) _ B, cexParams_controlOp₁_comp_adj]
  have hB2 (A B : JointStateSpace →L[ℝ] JointStateSpace) :
      A ∘L controlOp₂ cexParams ∘L (controlOp₂ cexParams).adjoint ∘L B = A ∘L cexE ∘L B := by
    rw [← comp_assoc (controlOp₂ cexParams) _ B, cexParams_controlOp₂_comp_adj]; rfl
  have hEEE : cexE ∘L cexE ∘L cexE = cexE := by rw [cexE_comp_cexE, cexE_comp_cexE]
  have hES2E : cexE ∘L S₂ ∘L cexE = (2 : ℝ) • cexE := by
    simp only [S₂, smul_comp, comp_smul, hEEE]
  have hPi₁'_eq (t : ℝ) :
      Pi₁' t = -(Pi₁ t ∘L K + K.adjoint ∘L Pi₁ t - Pi₁ t ∘L S₁ ∘L Pi₁ t -
        Pi₁ t ∘L S₂ ∘L Pi₂ t - Pi₂ t ∘L S₂ ∘L Pi₁ t + ε • (Pi₂ t ∘L S₂ ∘L Pi₂ t)) := by
    have hR11 : cexParams.R₁₁ = 1 := rfl
    have hR12 : cexParams.R₁₂ = 1 := rfl
    have hR22 : cexParams.R₂₂ = 1 := rfl
    dsimp only [Pi₁']
    rw [coupledRiccatiBlock₁_def, cexParams_stateCostOp₁, add_zero, cexParams_driftOp,
      hB1, hB2, hB2, hB2, hR11, hR12, hR22]
    simp only [div_one, mul_one, one_pow, S₁, S₂, K, smul_comp, comp_smul, smul_smul]
  have hPi₁'T : Pi₁' cexParams.T = -(2 * ε) • cexE := by
    rw [hPi₁'_eq, hPi₁_T, hPi₂_T]
    simp only [zero_comp, comp_zero, add_zero, zero_add, sub_zero, hES2E, smul_smul, neg_smul]
    congr 1; ring
  have hPi₂'T :
      coupledRiccatiBlock₂ cexParams ε (Pi₁ cexParams.T) (Pi₂ cexParams.T) =
        -(cexE ∘L K + K.adjoint ∘L cexE - (2 : ℝ) • cexE) := by
    have hR11 : cexParams.R₁₁ = 1 := rfl
    have hR21 : cexParams.R₂₁ = 0 := rfl
    have hR22 : cexParams.R₂₂ = 1 := rfl
    rw [hPi₁_T, hPi₂_T, coupledRiccatiBlock₂_def, cexParams_stateCostOp₂, add_zero,
      cexParams_driftOp, hB2, hB1, hB1, hB1, hR11, hR21, hR22]
    simp only [div_one, one_pow, mul_zero, smul_zero, zero_comp, comp_zero,
      add_zero, sub_zero, hEEE, K]
  let Pi₂'T := coupledRiccatiBlock₂ cexParams ε (Pi₁ cexParams.T) (Pi₂ cexParams.T)
  let Pi₁''T : JointStateSpace →L[ℝ] JointStateSpace :=
    -(Pi₁' cexParams.T ∘L K + K.adjoint ∘L Pi₁' cexParams.T -
      Pi₁' cexParams.T ∘L S₂ ∘L Pi₂ cexParams.T - Pi₂ cexParams.T ∘L S₂ ∘L Pi₁' cexParams.T +
      ε • (Pi₂'T ∘L S₂ ∘L Pi₂ cexParams.T + Pi₂ cexParams.T ∘L S₂ ∘L Pi₂'T))
  have hPi₁'_deriv :
      HasDerivWithinAt Pi₁' Pi₁''T (Icc (0 : ℝ) cexParams.T) cexParams.T := by
    have hd1 := hPi₁_deriv cexParams.T hT_mem
    have hd2 := hPi₂_deriv cexParams.T hT_mem
    have ha := hasDerivWithinAt_clm_comp hd1 (hasDerivWithinAt_const (cexParams.T : ℝ) _ K)
    have hb := hasDerivWithinAt_clm_comp
      (hasDerivWithinAt_const (cexParams.T : ℝ) _ K.adjoint) hd1
    have hc := hasDerivWithinAt_clm_comp hd1
      (hasDerivWithinAt_clm_comp (hasDerivWithinAt_const (cexParams.T : ℝ) _ S₁) hd1)
    have hd_cross1 := hasDerivWithinAt_clm_comp hd1
      (hasDerivWithinAt_clm_comp (hasDerivWithinAt_const (cexParams.T : ℝ) _ S₂) hd2)
    have hd_cross2 := hasDerivWithinAt_clm_comp hd2
      (hasDerivWithinAt_clm_comp (hasDerivWithinAt_const (cexParams.T : ℝ) _ S₂) hd1)
    have he := (hasDerivWithinAt_clm_comp hd2
      (hasDerivWithinAt_clm_comp (hasDerivWithinAt_const (cexParams.T : ℝ) _ S₂) hd2)).const_smul
      ε
    have hsum := (((((ha.add hb).sub hc).sub hd_cross1).sub hd_cross2).add he).neg
    refine (hsum.congr (fun t _ ↦ hPi₁'_eq t) (hPi₁'_eq cexParams.T)).congr_deriv ?_
    simp only [Pi₁''T, Pi₂'T, Pi₁', comp_zero, zero_comp, add_zero, sub_zero, zero_add, hPi₁_T]
  have hG_deriv : ∃ G' : JointStateSpace,
      HasDerivWithinAt (fun t ↦ G t (y t)) G' (Icc (0 : ℝ) cexParams.T) cexParams.T := by
    have hKbar₂_deriv : ∃ K2',
        HasDerivWithinAt Kbar₂ K2' (Icc (0 : ℝ) cexParams.T) cexParams.T :=
      ⟨-(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp
        (coupledRiccatiBlock₂ cexParams ε (Pi₁ cexParams.T) (Pi₂ cexParams.T))),
        ((hasDerivWithinAt_clm_comp
          (hasDerivWithinAt_const (cexParams.T : ℝ) _ (controlOp₂ cexParams).adjoint)
          (hPi₂_deriv cexParams.T hT_mem)).congr_deriv (by rw [zero_comp, zero_add])).const_smul
          (-(2 / cexParams.R₂₂))⟩
    obtain ⟨K2', hK2'⟩ := hKbar₂_deriv
    have h1 := (hasDerivWithinAt_const (cexParams.T : ℝ) _ (driftOp cexParams ε)).clm_apply
      (hy_deriv cexParams.T hT_mem)
    have h2 := (hasDerivWithinAt_clm_comp
      (hasDerivWithinAt_const (cexParams.T : ℝ) _ (controlOp₂ cexParams)) hK2').clm_apply
      (hy_deriv cexParams.T hT_mem)
    exact ⟨_, h1.add h2⟩
  obtain ⟨G'T, hG_d⟩ := hG_deriv
  have hd_g₁ :
      HasDerivWithinAt g₁
        ⟪Pi₁''T (y cexParams.T) + Pi₁' cexParams.T (G cexParams.T (y cexParams.T)) +
          Pi₁' cexParams.T (G cexParams.T (y cexParams.T)), e₁Vec⟫_ℝ
        (Icc (0 : ℝ) cexParams.T) cexParams.T := by
    have hd1 := hPi₁'_deriv.clm_apply (hy_deriv cexParams.T hT_mem)
    have hd2 := (hPi₁_deriv cexParams.T hT_mem).clm_apply hG_d
    have htot := HasDerivWithinAt.inner ℝ (hd1.add hd2)
      (hasDerivWithinAt_const (cexParams.T : ℝ) _ e₁Vec)
    refine htot.congr_deriv ?_
    simp only [hPi₁_T, zero_apply, add_zero, inner_zero_right, zero_add, G, Kbar₂, Pi₁']
  have hd_g₁_0 : HasDerivWithinAt g₁ 0 (Icc (0 : ℝ) cexParams.T) cexParams.T :=
    (hasDerivWithinAt_const (cexParams.T : ℝ) (Icc (0 : ℝ) cexParams.T) (0 : ℝ)).congr
      (fun s hs ↦ hg₁_zero s hs) (hg₁_zero cexParams.T hT_mem)
  have huxT := (uniqueDiffOn_Icc hT_pos).uniqueDiffWithinAt hT_mem
  have heq_deriv := (hd_g₁.derivWithin huxT).symm.trans (hd_g₁_0.derivWithin huxT)
  have hPi₁'T_fst (z : JointStateSpace) : (Pi₁' cexParams.T z).fst = 0 := by
    rw [hPi₁'T]; simp [cexE_apply_fst]
  have hPi₁''T_fst :
      (Pi₁''T (y cexParams.T)).fst = (4 * ε ^ 2) • meanGraphonOp (y cexParams.T).snd := by
    have hyT_fst := hy_fst_zero cexParams.T hT_mem
    have hKadj : K.adjoint = blockOp 0 (ε • meanGraphonOp) 0 0 := by
      simp only [K, adjoint_blockOp, map_zero, map_smul]
      rw [meanGraphonOp_def, (isSelfAdjoint_graphonOp meanGraphon).adjoint_eq, ← meanGraphonOp_def]
    have hK_yT : K (y cexParams.T) = 0 := by
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [K]
      · simp [K, hyT_fst]
    have hPi₂'T_fst (z : JointStateSpace) :
        (Pi₂'T z).fst = -ε • meanGraphonOp z.snd := by
      dsimp only [Pi₂'T]; rw [hPi₂'T]
      simp only [neg_apply, add_apply, sub_apply, comp_apply, WithLp.add_fst, WithLp.sub_fst,
        WithLp.neg_fst, cexE_apply_fst]
      rw [hKadj]; simp [cexE]
    dsimp only [Pi₁''T]
    simp only [neg_apply, add_apply, sub_apply, comp_apply, smul_apply, WithLp.neg_fst,
      WithLp.add_fst, WithLp.sub_fst, WithLp.smul_fst, hPi₁'T_fst, hPi₂_T, cexE_apply_fst,
      hK_yT, map_zero, sub_zero, add_zero, zero_add]
    rw [hKadj, hPi₁'T]
    have hS2_E_yT : (S₂ (cexE (y cexParams.T))).snd = (2 : ℝ) • (y cexParams.T).snd := by
      simp [S₂, cexE]
    have h1 : ((blockOp (0 : TeamSpace →L[ℝ] TeamSpace) (ε • meanGraphonOp)
        (0 : TeamSpace →L[ℝ] TeamSpace) (0 : TeamSpace →L[ℝ] TeamSpace))
        ((-(2 * ε) • cexE) (y cexParams.T))).fst =
        (-2 * ε ^ 2) • meanGraphonOp (y cexParams.T).snd := by
      simp [cexE, smul_smul]; congr 1; ring
    have h2 : ε • (Pi₂'T (S₂ (cexE (y cexParams.T)))).fst =
        (-2 * ε ^ 2) • meanGraphonOp (y cexParams.T).snd := by
      rw [hPi₂'T_fst, hS2_E_yT, map_smul, smul_smul, smul_smul]; congr 1; ring
    rw [h1, h2, ← add_smul, ← neg_smul]
    congr 1; ring
  have heval :
      ⟪Pi₁''T (y cexParams.T) + Pi₁' cexParams.T (G cexParams.T (y cexParams.T)) +
        Pi₁' cexParams.T (G cexParams.T (y cexParams.T)), e₁Vec⟫_ℝ =
        4 * ε ^ 2 * ⟪(y cexParams.T).snd, unitConstTeam⟫_ℝ := by
    have hpr (z : JointStateSpace) : ⟪z, e₁Vec⟫_ℝ = ⟪z.fst, unitConstTeam⟫_ℝ := by
      dsimp only [e₁Vec]; rw [WithLp.prod_inner_apply]; simp
    rw [hpr]
    simp only [WithLp.add_fst, hPi₁'T_fst, hPi₁''T_fst, add_zero, inner_smul_left,
      RCLike.conj_to_real]
    have hadj : ⟪meanGraphonOp (y cexParams.T).snd, unitConstTeam⟫_ℝ =
        ⟪(y cexParams.T).snd, unitConstTeam⟫_ℝ := by
      rw [meanGraphonOp_def, ← (isSelfAdjoint_graphonOp meanGraphon).adjoint_eq,
        adjoint_inner_left, ← meanGraphonOp_def, meanGraphonOp_unitConstTeam]
    rw [hadj]
  rw [heval] at heq_deriv
  have hpos_rhs : 0 < 4 * ε ^ 2 * ⟪(y cexParams.T).snd, unitConstTeam⟫_ℝ :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hε))
      (lt_of_lt_of_le (by norm_num) hyT_inner)
  linarith

private lemma openLoop_false_of_cex_bigRiccati {ε : ℝ} (hε : ε ≠ 0)
    {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum cexParams.T W)
    {Pi : ℝ → DiagSelfAdjointOp}
    (hPi_T : Pi cexParams.T = bigTermCostOp cexParams)
    (hPi_bd : ∀ t ∈ Icc (0 : ℝ) cexParams.T, ‖Pi t‖ ≤ 2)
    (hPi_deriv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt Pi (bigRiccatiRhs cexParams ε (Pi t)) (Icc (0 : ℝ) cexParams.T) t) :
    let Pi₁ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ (Pi t).block1
    let Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ (Pi t).block2
    let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
      fun t ↦ -(2 / cexParams.R₁₁) • ((controlOp₁ cexParams).adjoint.comp (Pi₁ t))
    let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
      fun t ↦ -(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp (Pi₂ t))
    ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
      IsAdmissibleControl ℱ μP cexParams.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) ∧
      IsAdmissibleControl ℱ μP cexParams.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ∧
      IsStateTrajectory cexParams ε ℱ μP cexInitialState
        (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar ∧
      ¬ IsTwoTeamNashEquilibrium cexParams ε ℱ μP cexInitialState W
        (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  dsimp only
  let Pi₁ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ (Pi t).block1
  let Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace := fun t ↦ (Pi t).block2
  let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / cexParams.R₁₁) • ((controlOp₁ cexParams).adjoint.comp (Pi₁ t))
  let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp (Pi₂ t))
  have hPi₁_deriv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt Pi₁ (coupledRiccatiBlock₁ cexParams ε (Pi₁ t) (Pi₂ t))
        (Icc (0 : ℝ) cexParams.T) t := fun t ht ↦
    (hasDerivWithinAt_block1 (hPi_deriv t ht)).congr_deriv (block1_bigRiccatiRhs cexParams ε (Pi t))
  have hPi₂_deriv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt Pi₂ (coupledRiccatiBlock₂ cexParams ε (Pi₁ t) (Pi₂ t))
        (Icc (0 : ℝ) cexParams.T) t := fun t ht ↦
    (hasDerivWithinAt_block2 (hPi_deriv t ht)).congr_deriv (block2_bigRiccatiRhs cexParams ε (Pi t))
  have hPi₁_cont : ContinuousOn Pi₁ (Icc (0 : ℝ) cexParams.T) :=
    fun t ht ↦ (hPi₁_deriv t ht).continuousWithinAt
  have hPi₂_cont : ContinuousOn Pi₂ (Icc (0 : ℝ) cexParams.T) :=
    fun t ht ↦ (hPi₂_deriv t ht).continuousWithinAt
  have hKbar₁_cont : ContinuousOn Kbar₁ (Icc (0 : ℝ) cexParams.T) :=
    (continuousOn_const (c := -(2 / cexParams.R₁₁))).smul
      ((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace TeamSpace
        (controlOp₁ cexParams).adjoint).continuous.comp_continuousOn hPi₁_cont)
  have hKbar₂_cont : ContinuousOn Kbar₂ (Icc (0 : ℝ) cexParams.T) :=
    (continuousOn_const (c := -(2 / cexParams.R₂₂))).smul
      ((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace TeamSpace
        (controlOp₂ cexParams).adjoint).continuous.comp_continuousOn hPi₂_cont)
  obtain ⟨xbar, hubar₁, hubar₂, hxbar⟩ := exists_closedLoop_isStateTrajectory cexParams ε
    cexInitialState hW.hasContinuousSupMoment hKbar₁_cont hKbar₂_cont
  refine ⟨xbar, hubar₁, hubar₂, hxbar, fun hnash ↦ ?_⟩
  let ubar₁ : ℝ≥0 → Ω → TeamSpace := fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)
  let ubar₂ : ℝ≥0 → Ω → TeamSpace := fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)
  have hzero_adm : IsAdmissibleControl ℱ μP cexParams.T (fun _ _ ↦ (0 : TeamSpace)) :=
    isAdmissibleControl_zero ℱ μP cexParams.T
  have hle_zero := hnash.2.2.1 (fun _ _ ↦ 0) hzero_adm
  rw [controlCost₁_def, controlCost₁_def] at hle_zero
  change teamCost₁ cexParams ε μP _ ubar₁ ubar₂ ≤
    teamCost₁ cexParams ε μP _ (fun _ _ ↦ 0) ubar₂ at hle_zero
  rw [cexParams_teamCost₁_eq hubar₁ hubar₂ _,
    cexParams_teamCost₁_eq hzero_adm hubar₂ _] at hle_zero
  have h0_zero : ∫ ω, (∫ s in Icc (0 : ℝ) cexParams.T, ‖(0 : TeamSpace)‖ ^ 2) ∂μP = 0 := by
    simp
  rw [h0_zero, mul_zero, zero_add] at hle_zero
  have hnorm_int_nn : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) cexParams.T, ‖ubar₁ s.toNNReal ω‖ ^ 2) ∂μP :=
    integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hnorm_int_zero :
      ∫ ω, (∫ s in Icc (0 : ℝ) cexParams.T, ‖ubar₁ s.toNNReal ω‖ ^ 2) ∂μP = 0 := by
    linarith
  have hae_ω : ∀ᵐ ω ∂μP, ∫ s in Icc (0 : ℝ) cexParams.T, ‖ubar₁ s.toNNReal ω‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      hubar₁.2.2).mp hnorm_int_zero
  have hne_ae : NeBot (ae μP) := IsProbabilityMeasure.ae_neBot
  obtain ⟨ω₀, hω₀_zero, hω₀_traj⟩ := @Eventually.exists _ _ _ hne_ae (hae_ω.and hxbar.2)
  have hT_pos : (0 : ℝ) < cexParams.T := by norm_num [cexParams]
  let y : ℝ → JointStateSpace := fun t ↦ xbar t.toNNReal ω₀
  have hy_cont : ContinuousOn y (Icc (0 : ℝ) cexParams.T) :=
    (hxbar.1.continuousOn_path ω₀).comp continuous_real_toNNReal.continuousOn fun t ht ↦
      Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hu1_cont : ContinuousOn (fun t : ℝ ↦ ubar₁ t.toNNReal ω₀) (Icc (0 : ℝ) cexParams.T) :=
    (hKbar₁_cont.clm_apply hy_cont).congr fun t ht ↦ by
      dsimp only [ubar₁, y]; rw [Real.coe_toNNReal t ht.1]
  have hu1_zero : ∀ t ∈ Icc (0 : ℝ) cexParams.T, ubar₁ t.toNNReal ω₀ = 0 :=
    continuous_on_Icc_eq_zero_of_integral_sq_zero hT_pos hu1_cont hω₀_zero
  have hK1_zero : ∀ t ∈ Icc (0 : ℝ) cexParams.T, Kbar₁ t (y t) = 0 := fun t ht ↦ by
    have h := hu1_zero t ht
    dsimp only [ubar₁, y] at h ⊢
    rwa [Real.coe_toNNReal t ht.1] at h
  let G : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun t ↦ driftOp cexParams ε + controlOp₂ cexParams ∘L Kbar₂ t
  have hy_int_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) cexParams.T) :
      y t = cexInitialState + ∫ s in (0 : ℝ)..t, G s (y s) := by
    have htr := hω₀_traj t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    rw [Real.coe_toNNReal t ht.1, cexParams_noiseOp, zero_apply, add_zero,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1] at htr
    change y t = cexInitialState + ∫ s in (0 : ℝ)..t, _ at htr
    rw [htr]
    refine congrArg (cexInitialState + ·) ?_
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    have hs_mem : s ∈ Icc (0 : ℝ) cexParams.T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hu1s : Kbar₁ (s.toNNReal : ℝ) (xbar s.toNNReal ω₀) = 0 := hu1_zero s hs_mem
    have hu2s : Kbar₂ (s.toNNReal : ℝ) (xbar s.toNNReal ω₀) = Kbar₂ s (y s) := by
      dsimp only [y]; rw [Real.coe_toNNReal s hs_mem.1]
    dsimp only [y, G]
    rw [add_apply, comp_apply, hu1s, hu2s, map_zero, add_zero]
  have hG_cont : ContinuousOn (fun s ↦ G s (y s)) (Icc (0 : ℝ) cexParams.T) :=
    ((continuousOn_const :
        ContinuousOn (fun _ : ℝ ↦ driftOp cexParams ε) (Icc (0 : ℝ) cexParams.T)).clm_apply
      hy_cont).add
      ((continuousOn_clm_comp
        (continuousOn_const :
          ContinuousOn (fun _ : ℝ ↦ controlOp₂ cexParams) (Icc (0 : ℝ) cexParams.T))
        hKbar₂_cont).clm_apply hy_cont)
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min t (cexParams.T : ℝ))
  have hclamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) cexParams.T :=
    ⟨le_max_left _ _, max_le cexParams.T.coe_nonneg (min_le_right _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) cexParams.T) : clamp t = t := by
    simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  let Gy_ext : ℝ → JointStateSpace := fun s ↦ G (clamp s) (y (clamp s))
  have hGy_ext_cont : Continuous Gy_ext := hG_cont.comp_continuous hclamp_cont hclamp_mem
  have hy_deriv : ∀ t ∈ Icc (0 : ℝ) cexParams.T,
      HasDerivWithinAt y (G t (y t)) (Icc (0 : ℝ) cexParams.T) t := by
    intro t ht
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Gy_ext s) (Gy_ext t) t :=
      intervalIntegral.integral_hasDerivAt_right (hGy_ext_cont.intervalIntegrable 0 t)
        (hGy_ext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hGy_ext_cont.continuousAt
    have heq : EqOn y (fun u : ℝ ↦ cexInitialState + ∫ s in (0 : ℝ)..u, Gy_ext s)
        (Icc (0 : ℝ) cexParams.T) := fun u hu ↦ by
      rw [hy_int_eq hu]
      refine congrArg (cexInitialState + ·) ?_
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hu.1] at hs
      dsimp only [Gy_ext]
      rw [hclamp_eq ⟨hs.1.le, hs.2.trans hu.2⟩]
    exact ((hftc.const_add cexInitialState).hasDerivWithinAt.congr heq (heq ht)).congr_deriv
      (by dsimp only [Gy_ext]; rw [hclamp_eq ht])
  have hy_fst_zero : ∀ t ∈ Icc (0 : ℝ) cexParams.T, (y t).fst = 0 := by
    intro t ht
    have hfst_deriv : ∀ s ∈ Icc (0 : ℝ) cexParams.T,
        HasDerivWithinAt (fun r ↦ (y r).fst) 0 (Icc (0 : ℝ) cexParams.T) s := fun s hs ↦ by
      have hd := (WithLp.fstL 2 ℝ TeamSpace TeamSpace).hasFDerivAt.comp_hasDerivWithinAt s
        (hy_deriv s hs)
      refine hd.congr_deriv ?_
      simp [G, cexParams]
    have hconst := (convex_Icc (0 : ℝ) cexParams.T).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hfst_deriv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(HasDerivWithinAt.hasFDerivWithinAt (hfst_deriv s hs)).fderivWithin
          ((uniqueDiffOn_Icc hT_pos).uniqueDiffWithinAt hs), toSpanSingleton_zero])
      ⟨le_rfl, cexParams.T.coe_nonneg⟩ ht
    have hy0 : y 0 = cexInitialState := by simpa using hy_int_eq ⟨le_rfl, cexParams.T.coe_nonneg⟩
    rw [← hconst, hy0]; rfl
  have hPi₂_bd : ∀ t ∈ Icc (0 : ℝ) cexParams.T, ‖Pi₂ t‖ ≤ 2 := fun t ht ↦ by
    exact (opNorm_blockEntry22_le (Pi t : FourTeamSpace →L[ℝ] FourTeamSpace)).trans (hPi_bd t ht)
  have hG_bd : ∀ s ∈ Icc (0 : ℝ) cexParams.T, ‖G s (y s)‖ ≤ 4 * ‖y s‖ := fun s hs ↦ by
    have hGs : G s (y s) = WithLp.toLp 2 ((0 : TeamSpace), Kbar₂ s (y s)) := by
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [G, cexParams]
      · simp [G, hy_fst_zero s hs, cexParams]
    have hnorm_G : ‖G s (y s)‖ = ‖Kbar₂ s (y s)‖ := by
      rw [hGs]
      have hsq : ‖WithLp.toLp 2 ((0 : TeamSpace), Kbar₂ s (y s))‖ ^ 2 = ‖Kbar₂ s (y s)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : TeamSpace), Kbar₂ s (y s))),
        norm_nonneg (Kbar₂ s (y s))]
    have hK₂_le : ‖Kbar₂ s (y s)‖ ≤ 4 * ‖y s‖ := by
      have hK₂_op : ‖Kbar₂ s‖ ≤ 4 := by
        have hR22 : cexParams.R₂₂ = 1 := rfl
        have hB2 : cexParams.B₂ = 1 := rfl
        dsimp only [Kbar₂]
        rw [hR22, norm_smul, Real.norm_eq_abs, show |-(2 / (1 : ℝ))| = 2 by norm_num]
        have hadj : ‖(controlOp₂ cexParams).adjoint‖ ≤ 1 := by
          rw [adjoint_controlOp₂, hB2, one_smul]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
            by simpa using norm_snd_le_jointState z
        have hc := (opNorm_comp_le ((controlOp₂ cexParams).adjoint) (Pi₂ s)).trans
          (mul_le_mul hadj (hPi₂_bd s hs) (norm_nonneg _) zero_le_one)
        linarith
      exact (Kbar₂ s).le_opNorm (y s) |>.trans (mul_le_mul_of_nonneg_right hK₂_op (norm_nonneg _))
    rwa [hnorm_G]
  have hyT_inner : (23 / 24 : ℝ) ≤ ⟪(y cexParams.T).snd, unitConstTeam⟫_ℝ := by
    let S := sSup ((fun t ↦ ‖y t‖) '' Icc (0 : ℝ) cexParams.T)
    have hbdd : BddAbove ((fun t ↦ ‖y t‖) '' Icc (0 : ℝ) cexParams.T) :=
      (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hy_cont)).bddAbove
    have hS_nn : 0 ≤ S :=
      (norm_nonneg (y 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, cexParams.T.coe_nonneg⟩, rfl⟩)
    have hdiff_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) cexParams.T) :
        ‖y t - cexInitialState‖ ≤ S / 25 := by
      have hy_sub : y t - cexInitialState = ∫ s in (0 : ℝ)..t, G s (y s) := by
        rw [hy_int_eq ht]; abel
      rw [hy_sub]
      have hnorm_le : ∀ s ∈ uIoc 0 t, ‖G s (y s)‖ ≤ 4 * S := fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        have hs_mem : s ∈ Icc (0 : ℝ) cexParams.T := ⟨hs.1.le, hs.2.trans ht.2⟩
        exact (hG_bd s hs_mem).trans
          (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, hs_mem, rfl⟩) (by norm_num))
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
      rw [sub_zero, abs_of_nonneg ht.1] at hint_le
      have ht_le : t ≤ (1 / 100 : ℝ) := by simpa [cexParams] using ht.2
      exact hint_le.trans (by nlinarith)
    have hS_le : S ≤ 25 / 24 := by
      have hsup_le : S ≤ 1 + S / 25 := by
        refine csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr cexParams.T.coe_nonneg)) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hx0 : ‖cexInitialState‖ = 1 := by
          have hsq : ‖cexInitialState‖ ^ 2 = 1 := by
            rw [cexInitialState, WithLp.prod_norm_sq_eq_of_L2]
            simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero,
              zero_add, norm_unitConstTeam, one_pow]
          nlinarith [norm_nonneg cexInitialState]
        calc ‖y t‖ = ‖cexInitialState + (y t - cexInitialState)‖ := by congr 1; abel
          _ ≤ ‖cexInitialState‖ + ‖y t - cexInitialState‖ := norm_add_le _ _
          _ ≤ 1 + S / 25 := by linarith [hdiff_le ht]
      linarith
    have hT_mem : (cexParams.T : ℝ) ∈ Icc (0 : ℝ) cexParams.T := ⟨cexParams.T.coe_nonneg, le_rfl⟩
    have hsnd_diff : ‖(y cexParams.T).snd - unitConstTeam‖ ≤ 1 / 24 := by
      have h1 : ‖(y cexParams.T).snd - cexInitialState.snd‖ ≤
          ‖y cexParams.T - cexInitialState‖ := by
        simpa using norm_snd_le_jointState (y cexParams.T - cexInitialState)
      have h2 : cexInitialState.snd = unitConstTeam := rfl
      rw [← h2]
      exact h1.trans ((hdiff_le hT_mem).trans (by linarith))
    have hcs : |⟪(y cexParams.T).snd - unitConstTeam, unitConstTeam⟫_ℝ| ≤ 1 / 24 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hsnd_diff (norm_nonneg _)).trans_eq
          (by rw [norm_unitConstTeam, mul_one]))
    have hsplit : ⟪(y cexParams.T).snd, unitConstTeam⟫_ℝ =
        ⟪unitConstTeam, unitConstTeam⟫_ℝ +
          ⟪(y cexParams.T).snd - unitConstTeam, unitConstTeam⟫_ℝ := by
      rw [inner_sub_left]; ring
    rw [hsplit, inner_unitConstTeam_self]
    linarith [(abs_le.mp hcs).1]
  have hPi₁_T : Pi₁ cexParams.T = 0 := by
    dsimp only [Pi₁]
    rw [hPi_T, block1_bigTermCostOp, cexParams_termCostOp₁]
  have hPi₂_T : Pi₂ cexParams.T = cexE := by
    dsimp only [Pi₂, cexE]
    rw [hPi_T, block2_bigTermCostOp, cexParams_termCostOp₂]
  exact cex_second_deriv_contradiction hε hT_pos hPi₁_deriv hPi₂_deriv hPi₁_T hPi₂_T hy_deriv
    hy_fst_zero hK1_zero hyT_inner

/-- **Unit-coupling open-loop refutation (`ε = 1`)**: For `cexParams` (`cexParams.IsStandard`) and
`cexInitialState`, there exist coupled Riccati solutions `(Pi₁, Pi₂)` (`IsCoupledRiccatiSolution`),
`C^{1,2}` value functions satisfying all Proposition 2.1 HJB conditions, and linear feedback
strategies `(Kbar₁, Kbar₂)` forming an `IsFeedbackNashEquilibrium`, yet the realized controls
`(ubar₁, ubar₂)` are NOT an open-loop Problem 1.1 equilibrium (`¬ IsTwoTeamNashEquilibrium`). -/
theorem thm_openLoopNash_false_unitCoupling
    {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum cexParams.T W) :
    ∃ Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
      IsCoupledRiccatiSolution cexParams 1 Pi₁ Pi₂ ∧
      let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
        fun t ↦ -(2 / cexParams.R₁₁) • ((controlOp₁ cexParams).adjoint.comp (Pi₁ t))
      let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
        fun t ↦ -(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp (Pi₂ t))
      let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
      let q₁ : ℝ → ℝ := riccatiScalarOffset cexParams Q Pi₁
      let q₂ : ℝ → ℝ := riccatiScalarOffset cexParams Q Pi₂
      let V₁ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₁ t y, y⟫_ℝ + q₁ t
      let V₂ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₂ t y, y⟫_ℝ + q₂ t
      (∃ Vt₁ Vt₂ : ℝ → JointStateSpace → ℝ,
        IsC12ValueFunction cexParams V₁ Vt₁ ∧
        IsC12ValueFunction cexParams V₂ Vt₂ ∧
        (∀ y : JointStateSpace, V₁ (cexParams.T : ℝ) y = ⟪termCostOp₁ cexParams y, y⟫_ℝ) ∧
        (∀ y : JointStateSpace, V₂ (cexParams.T : ℝ) y = ⟪termCostOp₂ cexParams y, y⟫_ℝ) ∧
        (∀ t ∈ Icc (0 : ℝ) cexParams.T, ∀ y : JointStateSpace,
          0 = Vt₁ t y + gameGenerator cexParams 1 Q (Kbar₁ t y) (Kbar₂ t y) (V₁ t) y +
            runningCost₁ cexParams 1 y (Kbar₁ t y) (Kbar₂ t y)) ∧
        (∀ t ∈ Icc (0 : ℝ) cexParams.T, ∀ (y : JointStateSpace) (u₁ : TeamSpace),
          0 ≤ Vt₁ t y + gameGenerator cexParams 1 Q u₁ (Kbar₂ t y) (V₁ t) y +
            runningCost₁ cexParams 1 y u₁ (Kbar₂ t y)) ∧
        (∀ t ∈ Icc (0 : ℝ) cexParams.T, ∀ y : JointStateSpace,
          0 = Vt₂ t y + gameGenerator cexParams 1 Q (Kbar₁ t y) (Kbar₂ t y) (V₂ t) y +
            runningCost₂ cexParams 1 y (Kbar₁ t y) (Kbar₂ t y)) ∧
        (∀ t ∈ Icc (0 : ℝ) cexParams.T, ∀ (y : JointStateSpace) (u₂ : TeamSpace),
          0 ≤ Vt₂ t y + gameGenerator cexParams 1 Q (Kbar₁ t y) u₂ (V₂ t) y +
            runningCost₂ cexParams 1 y (Kbar₁ t y) u₂)) ∧
      IsFeedbackNashEquilibrium cexParams 1 ℱ μP cexInitialState W
        (fun t y ↦ Kbar₁ t y) (fun t y ↦ Kbar₂ t y) ∧
      ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
        IsAdmissibleControl ℱ μP cexParams.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) ∧
        IsAdmissibleControl ℱ μP cexParams.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ∧
        IsStateTrajectory cexParams 1 ℱ μP cexInitialState
          (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar ∧
        ¬ IsTwoTeamNashEquilibrium cexParams 1 ℱ μP cexInitialState W
          (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) := by
  obtain ⟨Pi, hPi_T, hPi_bd, hPi_deriv⟩ := exists_cex_bigRiccati_unitCoupling
  have hRic := isCoupledRiccatiSolution_of_bigRiccati hPi_deriv hPi_T
  have hhjb := hjbVerification_of_coupledRiccati (e₁ := e₁) (lam₁ := lam₁)
    (hlam₁_nn := hlam₁_nn) (hlam₁_sum := hlam₁_sum) (e₂ := e₂) (lam₂ := lam₂)
    (hlam₂_nn := hlam₂_nn) (hlam₂_sum := hlam₂_sum) cexParams_isStandard hRic
  have hfb :=
    thm_isFeedbackNashEquilibrium_of_riccati cexParams_isStandard hβ cexInitialState hW hRic
  obtain ⟨xbar, hu₁, hu₂, hx, hnot⟩ :=
    openLoop_false_of_cex_bigRiccati one_ne_zero hβ hW hPi_T hPi_bd hPi_deriv
  exact ⟨fun t ↦ (Pi t).block1, fun t ↦ (Pi t).block2, hRic, hhjb, hfb, xbar, hu₁, hu₂, hx, hnot⟩

/-- **Small-coupling open-loop refutation (`0 < |ε| ≤ ε₀`)**: Even for arbitrarily small nonzero
coupling `ε ∈ [-ε₀, ε₀] \ {0}`, `cexParams` admits coupled Riccati solutions `(Pi₁, Pi₂)` and
Proposition 2.1 `C^{1,2}` HJB value functions whose feedback strategies `(Kbar₁, Kbar₂)` satisfy
`IsFeedbackNashEquilibrium` yet fail literal open-loop Problem 1.1 (`¬ IsTwoTeamNashEquilibrium`).
-/
theorem thm_openLoopNash_false_smallEps :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀, ε ≠ 0 →
      ∀ {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
        {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β μP →
        ∀ {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
          {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
          {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
          {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
          {W : ℝ≥0 → Ω → JointStateSpace},
          IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum cexParams.T W →
          ∃ Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
            IsCoupledRiccatiSolution cexParams ε Pi₁ Pi₂ ∧
            let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
              fun t ↦ -(2 / cexParams.R₁₁) • ((controlOp₁ cexParams).adjoint.comp (Pi₁ t))
            let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
              fun t ↦ -(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp (Pi₂ t))
            let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
            let q₁ : ℝ → ℝ := riccatiScalarOffset cexParams Q Pi₁
            let q₂ : ℝ → ℝ := riccatiScalarOffset cexParams Q Pi₂
            let V₁ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₁ t y, y⟫_ℝ + q₁ t
            let V₂ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₂ t y, y⟫_ℝ + q₂ t
            (∃ Vt₁ Vt₂ : ℝ → JointStateSpace → ℝ,
              IsC12ValueFunction cexParams V₁ Vt₁ ∧
              IsC12ValueFunction cexParams V₂ Vt₂ ∧
              (∀ y : JointStateSpace, V₁ (cexParams.T : ℝ) y = ⟪termCostOp₁ cexParams y, y⟫_ℝ) ∧
              (∀ y : JointStateSpace, V₂ (cexParams.T : ℝ) y = ⟪termCostOp₂ cexParams y, y⟫_ℝ) ∧
              (∀ t ∈ Icc (0 : ℝ) cexParams.T, ∀ y : JointStateSpace,
                0 = Vt₁ t y + gameGenerator cexParams ε Q (Kbar₁ t y) (Kbar₂ t y) (V₁ t) y +
                  runningCost₁ cexParams ε y (Kbar₁ t y) (Kbar₂ t y)) ∧
              (∀ t ∈ Icc (0 : ℝ) cexParams.T, ∀ (y : JointStateSpace) (u₁ : TeamSpace),
                0 ≤ Vt₁ t y + gameGenerator cexParams ε Q u₁ (Kbar₂ t y) (V₁ t) y +
                  runningCost₁ cexParams ε y u₁ (Kbar₂ t y)) ∧
              (∀ t ∈ Icc (0 : ℝ) cexParams.T, ∀ y : JointStateSpace,
                0 = Vt₂ t y + gameGenerator cexParams ε Q (Kbar₁ t y) (Kbar₂ t y) (V₂ t) y +
                  runningCost₂ cexParams ε y (Kbar₁ t y) (Kbar₂ t y)) ∧
              (∀ t ∈ Icc (0 : ℝ) cexParams.T, ∀ (y : JointStateSpace) (u₂ : TeamSpace),
                0 ≤ Vt₂ t y + gameGenerator cexParams ε Q (Kbar₁ t y) u₂ (V₂ t) y +
                  runningCost₂ cexParams ε y (Kbar₁ t y) u₂)) ∧
            IsFeedbackNashEquilibrium cexParams ε ℱ μP cexInitialState W
              (fun t y ↦ Kbar₁ t y) (fun t y ↦ Kbar₂ t y) ∧
            ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
              IsAdmissibleControl ℱ μP cexParams.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) ∧
              IsAdmissibleControl ℱ μP cexParams.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ∧
              IsStateTrajectory cexParams ε ℱ μP cexInitialState
                (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω))
                W xbar ∧
              ¬ IsTwoTeamNashEquilibrium cexParams ε ℱ μP cexInitialState W
                (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) := by
  obtain ⟨ε₀, hε₀_pos, hex⟩ := exists_cex_bigRiccati_smallEps
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_ne _ _ _ hβ e₁ lam₁ hlam₁_nn hlam₁_sum
    e₂ lam₂ hlam₂_nn hlam₂_sum _ hW ↦ ?_⟩
  obtain ⟨Pi, hPi_T, hPi_bd, hPi_deriv⟩ := hex ε hε
  have hRic := isCoupledRiccatiSolution_of_bigRiccati hPi_deriv hPi_T
  have hhjb := hjbVerification_of_coupledRiccati (e₁ := e₁) (lam₁ := lam₁)
    (hlam₁_nn := hlam₁_nn) (hlam₁_sum := hlam₁_sum) (e₂ := e₂) (lam₂ := lam₂)
    (hlam₂_nn := hlam₂_nn) (hlam₂_sum := hlam₂_sum) cexParams_isStandard hRic
  have hfb :=
    thm_isFeedbackNashEquilibrium_of_riccati cexParams_isStandard hβ cexInitialState hW hRic
  obtain ⟨xbar, hu₁, hu₂, hx, hnot⟩ :=
    openLoop_false_of_cex_bigRiccati hε_ne hβ hW hPi_T hPi_bd hPi_deriv
  exact ⟨fun t ↦ (Pi t).block1, fun t ↦ (Pi t).block2, hRic, hhjb, hfb, xbar, hu₁, hu₂, hx, hnot⟩

/-- Non-vacuous infinite-dimensional realization of `thm_openLoopNash_false_unitCoupling` on a
concrete nontrivial probability space supporting joint `Q`-Wiener noise. -/
theorem exists_cex_openLoopNash_false_unitCoupling :
    ∃ (κ : Type) (e : HilbertBasis κ ℝ TeamSpace) (lam : κ → ℝ)
      (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μP : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (β : κ ⊕ κ → ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → JointStateSpace),
      cexParams.IsStandard ∧
      Nonempty κ ∧ (∀ k, 0 < lam k) ∧
      IsNormalCylindricalBrownian ℱ β μP ∧
      IsJointQWiener ℱ μP β e hlam_nn hlam_sum e hlam_nn hlam_sum cexParams.T W ∧
      ∃ Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
        IsCoupledRiccatiSolution cexParams 1 Pi₁ Pi₂ ∧
        let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
          fun t ↦ -(2 / cexParams.R₁₁) • ((controlOp₁ cexParams).adjoint.comp (Pi₁ t))
        let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
          fun t ↦ -(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp (Pi₂ t))
        IsFeedbackNashEquilibrium cexParams 1 ℱ μP cexInitialState W
          (fun t y ↦ Kbar₁ t y) (fun t y ↦ Kbar₂ t y) ∧
        ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
          IsStateTrajectory cexParams 1 ℱ μP cexInitialState
            (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar ∧
          ¬ IsTwoTeamNashEquilibrium cexParams 1 ℱ μP cexInitialState W
            (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) := by
  obtain ⟨κ, e, lam, hlam_nn, hlam_sum, _, _, _, _, _, _, _, _, hne, hlam_pos, _, _⟩ :=
    exists_concrete_game_equilibria
  obtain ⟨Ω, mΩ, hΩ, μP, ℱ, β, hβ⟩ :=
    ProbabilityTheory.exists_isNormalCylindricalBrownian (κ := κ ⊕ κ)
  obtain ⟨W, hW, _⟩ :=
    exists_isJointQWiener hβ e hlam_nn hlam_sum e hlam_nn hlam_sum cexParams.T
  obtain ⟨Pi₁, Pi₂, hRic, _, hfb, xbar, _, _, hx, hnot⟩ :=
    thm_openLoopNash_false_unitCoupling hβ hW
  exact ⟨κ, e, lam, hlam_nn, hlam_sum, Ω, mΩ, hΩ, μP, ℱ, β, W,
    cexParams_isStandard, hne, hlam_pos, hβ, hW, Pi₁, Pi₂, hRic, hfb, xbar, hx, hnot⟩

/-- Non-vacuous infinite-dimensional realization of `thm_openLoopNash_false_smallEps` on a
concrete nontrivial probability space supporting joint `Q`-Wiener noise. -/
theorem exists_cex_openLoopNash_false_smallEps :
    ∃ (κ : Type) (e : HilbertBasis κ ℝ TeamSpace) (lam : κ → ℝ)
      (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μP : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (β : κ ⊕ κ → ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → JointStateSpace),
      cexParams.IsStandard ∧
      Nonempty κ ∧ (∀ k, 0 < lam k) ∧
      IsNormalCylindricalBrownian ℱ β μP ∧
      IsJointQWiener ℱ μP β e hlam_nn hlam_sum e hlam_nn hlam_sum cexParams.T W ∧
      ∃ ε₀ > 0, ∀ ε ∈ Icc (-ε₀) ε₀, ε ≠ 0 →
        ∃ Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
          IsCoupledRiccatiSolution cexParams ε Pi₁ Pi₂ ∧
          let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
            fun t ↦ -(2 / cexParams.R₁₁) • ((controlOp₁ cexParams).adjoint.comp (Pi₁ t))
          let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
            fun t ↦ -(2 / cexParams.R₂₂) • ((controlOp₂ cexParams).adjoint.comp (Pi₂ t))
          IsFeedbackNashEquilibrium cexParams ε ℱ μP cexInitialState W
            (fun t y ↦ Kbar₁ t y) (fun t y ↦ Kbar₂ t y) ∧
          ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
            IsStateTrajectory cexParams ε ℱ μP cexInitialState
              (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω))
              W xbar ∧
            ¬ IsTwoTeamNashEquilibrium cexParams ε ℱ μP cexInitialState W
              (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) := by
  obtain ⟨κ, e, lam, hlam_nn, hlam_sum, _, _, _, _, _, _, _, _, hne, hlam_pos, _, _⟩ :=
    exists_concrete_game_equilibria
  obtain ⟨Ω, mΩ, hΩ, μP, ℱ, β, hβ⟩ :=
    ProbabilityTheory.exists_isNormalCylindricalBrownian (κ := κ ⊕ κ)
  obtain ⟨W, hW, _⟩ :=
    exists_isJointQWiener hβ e hlam_nn hlam_sum e hlam_nn hlam_sum cexParams.T
  obtain ⟨ε₀, hε₀_pos, hsmall⟩ := thm_openLoopNash_false_smallEps
  refine ⟨κ, e, lam, hlam_nn, hlam_sum, Ω, mΩ, hΩ, μP, ℱ, β, W,
    cexParams_isStandard, hne, hlam_pos, hβ, hW, ε₀, hε₀_pos, fun ε hε hε_ne ↦ ?_⟩
  obtain ⟨Pi₁, Pi₂, hRic, _, hfb, xbar, _, _, hx, hnot⟩ := hsmall ε hε hε_ne hβ hW
  exact ⟨Pi₁, Pi₂, hRic, hfb, xbar, hx, hnot⟩

end DisproofEngine

end Papers.arxiv_2506_11468
