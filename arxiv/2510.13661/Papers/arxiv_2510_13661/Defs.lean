module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Divergence.Unified.HellingerChiSq
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Local Information-Theoretic Security via Euclidean Geometry

Canonical definitions, information-theoretic bridges, and Divergence Transfer Matrix (DTM)
properties for Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and Hariprasad Manjunath,
*Local Information-Theoretic Security via Euclidean Geometry* (`arXiv:2510.13661v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.composeChannel`,
  `Papers.arxiv_2510_13661.channelMutualInfoNat_const`,
  `Papers.arxiv_2510_13661.toReal_mutualInfo_eq_pmfMutualInfo`,
  `Papers.arxiv_2510_13661.pmfMutualInfo_channelJointPMF`:
  discrete channel composition and bridges connecting `InformationTheory.pmfMutualInfo`,
  `InformationTheory.channelMutualInfoNat`, and `InformationTheory.mutualInfo`.
- `Papers.arxiv_2510_13661.IsSICFeasible`,
  `Papers.arxiv_2510_13661.sicOptUtility`,
  `Papers.arxiv_2510_13661.putJointPMF`,
  `Papers.arxiv_2510_13661.IsPUTFeasible`:
  the original Secret Information Coupling (SIC) problem and canonical Privacy–Utility Trade-off
  (PUT) problem.
- `Papers.arxiv_2510_13661.sqrtVec`,
  `Papers.arxiv_2510_13661.perturbationSubspace`,
  `Papers.arxiv_2510_13661.pMin`,
  `Papers.arxiv_2510_13661.dtm`,
  `Papers.arxiv_2510_13661.dtmGram`:
  Euclidean Information Theory perturbation space, minimum probability weight, Divergence
  Transfer Matrix $B_{Y|X}$, and Gram matrix $V = B_{Y|X}^{\mathsf{T}} B_{Y|X}$.
- `Papers.arxiv_2510_13661.IsEITSICFeasible`,
  `Papers.arxiv_2510_13661.eitObjective`,
  `Papers.arxiv_2510_13661.eitOptValueFixedPU`,
  `Papers.arxiv_2510_13661.eitOptValue`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity`,
  `Papers.arxiv_2510_13661.IsPosDefOnPerturb`,
  `Papers.arxiv_2510_13661.IsSDPDualFeasible`,
  `Papers.arxiv_2510_13661.sdpDualOpt`:
  the EIT-approximated quadratic optimization problem, positive-definiteness assumption on
  $\mathcal{S}^{\perp}$, and exact 2-variable dual SDP formulation.
- `Papers.arxiv_2510_13661.secretLocalContractionCoeff`,
  `Papers.arxiv_2510_13661.secretGlobalContractionCoeff`:
  secret local and global contraction coefficients.
- DTM spectral properties: `dtm_mulVec_sqrtVec`, `dtm_transpose_mulVec_sqrtVec`,
  `dtmGram_isHermitian`, `dtmGram_posSemidef`, `dtmGram_mulVec_sqrtVec`,
  `dtm_preserves_ortho`, `dtmGram_preserves_ortho`, `dotProduct_dtmGram_mulVec_le`,
  and exact $\chi^2$-identity `chiSqDivFinite_output_eq_dtmGram_quad`.

## Source correspondence

- Section II-B Problem 1 (`prob:slic_original`, `ath_SIC_EIT_v12.tex:480-493`) and Section II-D
  Definition 1 (`def:put_general`, `ath_SIC_EIT_v12.tex:538-550`):
  `IsSICFeasible`, `sicOptUtility`, `putJointPMF`, `IsPUTFeasible`.
- Section III-A–III-B (`eq:eit_kl_approx_L`, `eq:eit_dtm_definition_direct`,
  `eq:eit_dtm_bzx_direct`, `ath_SIC_EIT_v12.tex:557-660`) and Appendix M (`eq:app_kl_lower_chi2`,
  `ath_SIC_EIT_v12.tex:1892-1905`):
  `sqrtVec`, `perturbationSubspace`, `dtm`, `dtm_eq_diagonal_mul`, `dtmGram`,
  `dtm_mulVec_sqrtVec`, `dtm_transpose_mulVec_sqrtVec`, `dotProduct_dtmGram_mulVec_le`,
  `chiSqDivFinite_output_eq_dtmGram_quad`.
- Section IV-A–IV-B Problem 2 (`prob:eit_slic_approximated`, `ath_SIC_EIT_v12.tex:704-748`),
  Section V Assumption 1 (`ass_1`, `ath_SIC_EIT_v12.tex:762-764`), Appendix D (`eq:app_clic_def`,
  `ath_SIC_EIT_v12.tex:1438-1441`), and Appendix E (`eq:app_k_psd_main_lmi`,
  `ath_SIC_EIT_v12.tex:1485-1493`):
  `IsEITSICFeasible`, `eitObjective`, `eitOptValueFixedPU`, `eitOptValue`,
  `approxLocalSecrecyCapacity`, `IsPosDefOnPerturb`, `IsSDPDualFeasible`, `sdpDualOpt`.
- Section VII-B Definition 2 (`def:secret_local_contraction_coefficient_final`,
  `ath_SIC_EIT_v12.tex:1062-1068`) and Section VII-D (`eq:eta_glo_sec_definition_sec7_v2`,
  `lem:glo_ge_loc_sec_final`, `ath_SIC_EIT_v12.tex:1147-1159`):
  `secretLocalContractionCoeff`, `secretGlobalContractionCoeff`, `pMin`.

## Formalization notes

See `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
regarding the dual minimization sense and the exact 2-variable SDP dual (`IsSDPDualFeasible`,
`sdpDualOpt`) for Theorem 8 (`thm:general_lp_for_multipliers`) and Theorem 10
(`thm_c_lic_regimes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace
open InformationTheory Matrix MeasureTheory
open PaperLib.InformationTheory (pmfMutualInfo pmfMutualInfo_def)

namespace Papers.arxiv_2510_13661

/-! ### Channel composition and mutual information in nats -/

section Channels

variable {U X Y Z : Type*}

/-- Serial composition of discrete memoryless channels `W₁ : DiscreteChannel U X` and
`W₂ : DiscreteChannel X Y`, modeling the Markov chain `U → X → Y`. -/
def composeChannel (W₁ : DiscreteChannel U X) (W₂ : DiscreteChannel X Y) :
    DiscreteChannel U Y :=
  fun u ↦ channelOutputPMF (W₁ u) W₂

/-- Definitional unfolding of `composeChannel`. -/
lemma composeChannel_def (W₁ : DiscreteChannel U X) (W₂ : DiscreteChannel X Y) :
    composeChannel W₁ W₂ = fun u ↦ channelOutputPMF (W₁ u) W₂ := rfl

/-- Pointwise evaluation of `composeChannel`. -/
@[simp, grind =]
theorem composeChannel_apply (W₁ : DiscreteChannel U X) (W₂ : DiscreteChannel X Y) (u : U) :
    composeChannel W₁ W₂ u = channelOutputPMF (W₁ u) W₂ := rfl

/-- Real-valued transition probability of a composed discrete channel on a finite intermediate
alphabet `X`. -/
theorem toReal_composeChannel_apply [Fintype X] (W₁ : DiscreteChannel U X)
    (W₂ : DiscreteChannel X Y) (u : U) (y : Y) :
    (composeChannel W₁ W₂ u y).toReal = ∑ x : X, (W₁ u x).toReal * (W₂ x y).toReal :=
  toReal_channelOutputPMF_apply (W₁ u) W₂ y

/-- Associativity of output marginals under channel composition. -/
@[simp, grind =]
theorem channelOutputPMF_composeChannel (pU : PMF U) (W₁ : DiscreteChannel U X)
    (W₂ : DiscreteChannel X Y) :
    channelOutputPMF pU (composeChannel W₁ W₂) =
      channelOutputPMF (channelOutputPMF pU W₁) W₂ := by
  simp only [channelOutputPMF_def, composeChannel_def, PMF.bind_bind]

/-- Constant conditional channels (independent `U` and `X`) have zero natural-base mutual
information. -/
@[simp]
theorem channelMutualInfoNat_const [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X) :
    channelMutualInfoNat pU (fun _ ↦ pX) = 0 := by
  rw [channelMutualInfoNat_eq_sum_discreteKLDiv]
  have hout : channelOutputPMF pU (fun _ ↦ pX) = pX := by
    rw [channelOutputPMF_def, PMF.bind_const]
  simp [hout]

/-- Bridge equating measure-theoretic `(mutualInfo q.toMeasure).toReal` with
`InformationTheory.pmfMutualInfo q` on finite measurable singleton spaces. -/
theorem toReal_mutualInfo_eq_pmfMutualInfo [Fintype U] [Fintype Z]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (q : PMF (U × Z)) :
    (mutualInfo q.toMeasure).toReal = pmfMutualInfo q := by
  rw [toReal_mutualInfo_eq, Measure.fst, PMF.toMeasure_map _ _ measurable_fst,
    Measure.snd, PMF.toMeasure_map _ _ measurable_snd,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    pmfMutualInfo_def]

/-- Natural-base joint-PMF mutual information of `channelJointPMF pU W` coincides with
`InformationTheory.channelMutualInfoNat pU W`. -/
@[simp]
theorem pmfMutualInfo_channelJointPMF [Fintype U] [Fintype X] (pU : PMF U)
    (W : DiscreteChannel U X) :
    pmfMutualInfo (channelJointPMF pU W) = channelMutualInfoNat pU W := by
  let _ : MeasurableSpace U := ⊤
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rw [← toReal_mutualInfo_eq_pmfMutualInfo,
    toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat]

end Channels

/-! ### Original SIC problem and PUT problem -/

section OriginalSIC

variable {U X Y Z : Type*}

/-- Feasibility predicate for the Secret Information Coupling (SIC) problem: `(pU, W_XU)`
satisfies the encoding-rate constraint `I(U; X) ≤ R`, the eavesdropper leakage constraint
`I(U; Z) ≤ Θ`, and input marginal consistency `∑ u, P_U(u) P_{X|U}(x|u) = P_X(x)`. -/
def IsSICFeasible [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X)
    (W_Z : DiscreteChannel X Z) (R Θ : ℝ) (pU : PMF U) (W_XU : DiscreteChannel U X) : Prop :=
  channelMutualInfoNat pU W_XU ≤ R ∧
    channelMutualInfoNat pU (composeChannel W_XU W_Z) ≤ Θ ∧
    channelOutputPMF pU W_XU = pX

/-- Unfolding characterization of `IsSICFeasible`. -/
@[simp, grind =]
theorem isSICFeasible_iff [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X)
    (W_Z : DiscreteChannel X Z) (R Θ : ℝ) (pU : PMF U) (W_XU : DiscreteChannel U X) :
    IsSICFeasible pX W_Z R Θ pU W_XU ↔
      channelMutualInfoNat pU W_XU ≤ R ∧
        channelMutualInfoNat pU (composeChannel W_XU W_Z) ≤ Θ ∧
        channelOutputPMF pU W_XU = pX := Iff.rfl

/-- Optimal utility $I^*(R, \Theta) = \sup_{(P_U, P_{X|U})} I(U; Y)$ of the Secret Information
Coupling problem over message alphabet `U`. -/
def sicOptUtility (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z] (pX : PMF X)
    (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z) (R Θ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
    IsSICFeasible pX W_Z R Θ pU W_XU ∧ v = channelMutualInfoNat pU (composeChannel W_XU W_Y)}

/-- Definitional unfolding of `sicOptUtility`. -/
lemma sicOptUtility_def (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z] (pX : PMF X)
    (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z) (R Θ : ℝ) :
    sicOptUtility U pX W_Y W_Z R Θ =
      sSup {v : ℝ | ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
        IsSICFeasible pX W_Z R Θ pU W_XU ∧
          v = channelMutualInfoNat pU (composeChannel W_XU W_Y)} := rfl

/-- Joint PMF $P_{U,S}(u, s) = \sum_{x \in \mathcal{X}} P_X(x) P_{U|X}(u \mid x) P_{S|X}(s \mid x)$
induced by the Markov chain $S \leftarrow X \rightarrow U$ for a privacy mechanism `W_UX` and
side-channel `W_S`. -/
def putJointPMF (pX : PMF X) (W_UX : DiscreteChannel X U) (W_S : DiscreteChannel X Z) :
    PMF (U × Z) :=
  pX.bind fun x ↦ (W_UX x).bind fun u ↦ (W_S x).map fun s ↦ (u, s)

/-- Definitional unfolding of `putJointPMF`. -/
lemma putJointPMF_def (pX : PMF X) (W_UX : DiscreteChannel X U) (W_S : DiscreteChannel X Z) :
    putJointPMF pX W_UX W_S =
      pX.bind fun x ↦ (W_UX x).bind fun u ↦ (W_S x).map fun s ↦ (u, s) := rfl

/-- Feasibility predicate for the canonical Privacy–Utility Trade-off (PUT) problem with Markov
chain $(Y, S) \leftarrow X \rightarrow U$ encoded by a privacy mechanism
`W_UX : DiscreteChannel X U` on observed variable `X ~ pX`, compression budget `I(X; U) ≤ R_X`,
and privacy leakage budget `I(U; S) ≤ Θ_S`. -/
def IsPUTFeasible [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X) (W_S : DiscreteChannel X Z)
    (R_X Θ_S : ℝ) (W_UX : DiscreteChannel X U) : Prop :=
  channelMutualInfoNat pX W_UX ≤ R_X ∧
    pmfMutualInfo (putJointPMF pX W_UX W_S) ≤ Θ_S

/-- Unfolding characterization of `IsPUTFeasible`. -/
@[simp, grind =]
theorem isPUTFeasible_iff [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X)
    (W_S : DiscreteChannel X Z) (R_X Θ_S : ℝ) (W_UX : DiscreteChannel X U) :
    IsPUTFeasible pX W_S R_X Θ_S W_UX ↔
      channelMutualInfoNat pX W_UX ≤ R_X ∧
        pmfMutualInfo (putJointPMF pX W_UX W_S) ≤ Θ_S := Iff.rfl

end OriginalSIC

/-! ### EIT perturbation geometry, DTM, and discrete $\chi^2$-divergence -/

section EITGeometry

variable {X Y : Type*}

/-- The componentwise square-root vector $\sqrt{P_X}$ of a probability mass function `pX`. -/
def sqrtVec (pX : PMF X) : X → ℝ := fun x ↦ Real.sqrt (pX x).toReal

/-- Definitional unfolding of `sqrtVec`. -/
lemma sqrtVec_def (pX : PMF X) : sqrtVec pX = fun x ↦ Real.sqrt (pX x).toReal := rfl

/-- Pointwise evaluation of `sqrtVec`. -/
@[simp, grind =]
theorem sqrtVec_apply (pX : PMF X) (x : X) : sqrtVec pX x = Real.sqrt (pX x).toReal := rfl

/-- The square-root vector $\sqrt{P_X}$ is a unit vector in $\mathbb{R}^{|\mathcal{X}|}$. -/
@[simp, grind =]
theorem dotProduct_sqrtVec_self [Fintype X] (pX : PMF X) : sqrtVec pX ⬝ᵥ sqrtVec pX = 1 := by
  simp only [dotProduct, sqrtVec_apply, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  exact pX.sum_toReal_eq_one

/-- `sqrtVec pX` is always nonzero (since its squared norm equals `1`). -/
theorem sqrtVec_ne_zero [Finite X] (pX : PMF X) : sqrtVec pX ≠ 0 := by
  have : Fintype X := Fintype.ofFinite X
  intro h
  have h1 := dotProduct_sqrtVec_self pX
  rw [h, dotProduct_zero] at h1
  norm_num at h1

/-- The valid EIT perturbation subspace
$\mathcal{S}^{\perp} = \{\mathbf{L} \in \mathbb{R}^{|\mathcal{X}|} \mid
\mathbf{L}^{\mathsf{T}} \sqrt{\mathbf{P}_X} = 0\}$ as a submodule of `EuclideanSpace ℝ X`. -/
def perturbationSubspace [Fintype X] (pX : PMF X) : Submodule ℝ (EuclideanSpace ℝ X) :=
  (Submodule.span ℝ {WithLp.toLp 2 (sqrtVec pX)})ᗮ

/-- Definitional unfolding of `perturbationSubspace`. -/
lemma perturbationSubspace_def [Fintype X] (pX : PMF X) :
    perturbationSubspace pX = (Submodule.span ℝ {WithLp.toLp 2 (sqrtVec pX)})ᗮ := rfl

/-- Membership in `perturbationSubspace pX` is equivalent to dot-product orthogonality to
`sqrtVec pX`. -/
@[simp, grind =]
theorem mem_perturbationSubspace_iff [Fintype X] (pX : PMF X) (L : EuclideanSpace ℝ X) :
    L ∈ perturbationSubspace pX ↔ L.ofLp ⬝ᵥ sqrtVec pX = 0 := by
  rw [perturbationSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Minimum probability entry $P_{\min} = \min_{x \in \mathcal{X}} P_X(x)$ of a probability mass
function `pX` on a finite alphabet `X`. -/
def pMin [Fintype X] (pX : PMF X) : ℝ :=
  Finset.univ.inf' ⟨pX.support_nonempty.some, Finset.mem_univ _⟩ (fun x ↦ (pX x).toReal)

/-- Definitional unfolding of `pMin`. -/
lemma pMin_def [Fintype X] (pX : PMF X) :
    pMin pX = Finset.univ.inf' ⟨pX.support_nonempty.some, Finset.mem_univ _⟩
      (fun x ↦ (pX x).toReal) := rfl

/-- `pMin pX` bounds every entry `(pX x).toReal` from below. -/
theorem pMin_le [Fintype X] (pX : PMF X) (x : X) : pMin pX ≤ (pX x).toReal :=
  Finset.inf'_le _ (Finset.mem_univ x)

/-- If `pX` lies in the relative interior of the simplex (`∀ x, 0 < (pX x).toReal`), then
`0 < pMin pX`. -/
theorem pMin_pos [Fintype X] {pX : PMF X} (hPX : ∀ x, 0 < (pX x).toReal) :
    0 < pMin pX :=
  (Finset.lt_inf'_iff _).2 fun x _ ↦ hPX x

/-- `pMin pX ≤ 1` for every PMF on a finite alphabet. -/
theorem pMin_le_one [Fintype X] (pX : PMF X) : pMin pX ≤ 1 := by
  let x₀ := pX.support_nonempty.some
  exact (pMin_le pX x₀).trans (by
    rw [← pX.sum_toReal_eq_one]
    exact Finset.single_le_sum (fun x _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x₀))

/-- `pMin pX` is attained at some symbol `x : X`. -/
theorem exists_eq_pMin [Fintype X] (pX : PMF X) :
    ∃ x : X, (pX x).toReal = pMin pX := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf'
    ⟨pX.support_nonempty.some, Finset.mem_univ _⟩ (fun x ↦ (pX x).toReal)
  exact ⟨x, hx.symm⟩

/-- The Divergence Transfer Matrix (DTM) $B_{Y|X} = \mathrm{diag}(P_Y)^{-1/2} P_{Y|X}
\mathrm{diag}(P_X)^{1/2}$ of a discrete channel `W : DiscreteChannel X Y` at reference input
distribution `pX`. -/
def dtm (pX : PMF X) (W : DiscreteChannel X Y) : Matrix Y X ℝ :=
  Matrix.of fun y x ↦
    (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ * (W x y).toReal * Real.sqrt (pX x).toReal

/-- Definitional unfolding of `dtm`. -/
lemma dtm_def (pX : PMF X) (W : DiscreteChannel X Y) :
    dtm pX W = Matrix.of fun y x ↦
      (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ * (W x y).toReal *
        Real.sqrt (pX x).toReal := rfl

/-- Entrywise evaluation of `dtm`. -/
@[simp, grind =]
theorem dtm_apply (pX : PMF X) (W : DiscreteChannel X Y) (y : Y) (x : X) :
    dtm pX W y x =
      (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ * (W x y).toReal *
        Real.sqrt (pX x).toReal := rfl

/-- Diagonal-sandwich factorization of the Divergence Transfer Matrix:
$B_{Y|X} = \mathrm{diag}(P_Y)^{-1/2} P_{Y|X} \mathrm{diag}(P_X)^{1/2}$. -/
theorem dtm_eq_diagonal_mul [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    dtm pX W =
      Matrix.diagonal (fun y ↦ (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹) *
        Matrix.of (fun y x ↦ (W x y).toReal) *
        Matrix.diagonal (fun x ↦ Real.sqrt (pX x).toReal) := by
  ext y x
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

/-- The channel Divergence Transfer Matrix Gram matrix $B_{Y|X}^{\mathsf{T}} B_{Y|X}$. -/
def dtmGram [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) : Matrix X X ℝ :=
  (dtm pX W)ᵀ * dtm pX W

/-- Definitional unfolding of `dtmGram`. -/
lemma dtmGram_def [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) :
    dtmGram pX W = (dtm pX W)ᵀ * dtm pX W := rfl

/-- Quadratic form identity $\mathbf{L}^{\mathsf{T}} (B^{\mathsf{T}} B) \mathbf{L} =
\|B \mathbf{L}\|_2^2$. -/
theorem dotProduct_dtmGram_mulVec [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (L : X → ℝ) :
    L ⬝ᵥ (dtmGram pX W *ᵥ L) = (dtm pX W *ᵥ L) ⬝ᵥ (dtm pX W *ᵥ L) := by
  rw [dtmGram_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Every DTM Gram matrix is real symmetric (`IsHermitian`). -/
theorem dtmGram_isHermitian [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) :
    (dtmGram pX W).IsHermitian := by
  rw [dtmGram_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Nonnegativity of the quadratic form $\mathbf{L}^{\mathsf{T}} (B^{\mathsf{T}} B) \mathbf{L}$. -/
theorem dotProduct_dtmGram_mulVec_nonneg [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (L : X → ℝ) :
    0 ≤ L ⬝ᵥ (dtmGram pX W *ᵥ L) := by
  rw [dotProduct_dtmGram_mulVec]
  exact Finset.sum_nonneg fun y _ ↦ mul_self_nonneg _

/-- Every DTM Gram matrix is positive semidefinite (`Matrix.PosSemidef`). -/
theorem dtmGram_posSemidef [Finite X] [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) :
    (dtmGram pX W).PosSemidef := by
  have : Fintype X := Fintype.ofFinite X
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨dtmGram_isHermitian pX W, fun x ↦ ?_⟩
  simpa only [star_trivial] using dotProduct_dtmGram_mulVec_nonneg pX W x

/-- Right singular vector property $B_{Y|X} \sqrt{P_X} = \sqrt{P_Y}$ for strictly positive output
marginals. -/
theorem dtm_mulVec_sqrtVec [Fintype X] (pX : PMF X) (W : DiscreteChannel X Y)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W y).toReal) :
    dtm pX W *ᵥ sqrtVec pX = sqrtVec (channelOutputPMF pX W) := by
  ext y
  have hy : 0 < Real.sqrt (channelOutputPMF pX W y).toReal := Real.sqrt_pos.mpr (hPY y)
  simp only [Matrix.mulVec, dotProduct, dtm_apply, sqrtVec_apply]
  have hterm : ∀ x : X,
      (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ * (W x y).toReal * Real.sqrt (pX x).toReal *
        Real.sqrt (pX x).toReal =
      (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ * ((pX x).toReal * (W x y).toReal) := by
    intro x
    rw [mul_assoc, mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← toReal_channelOutputPMF_apply]
  rw [inv_mul_eq_iff_eq_mul₀ hy.ne', Real.mul_self_sqrt (hPY y).le]

/-- Left singular vector property $B_{Y|X}^{\mathsf{T}} \sqrt{P_Y} = \sqrt{P_X}$ for strictly
positive output marginals. -/
theorem dtm_transpose_mulVec_sqrtVec [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W y).toReal) :
    (dtm pX W)ᵀ *ᵥ sqrtVec (channelOutputPMF pX W) = sqrtVec pX := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dtm_apply, sqrtVec_apply]
  have hterm : ∀ y : Y,
      (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ * (W x y).toReal * Real.sqrt (pX x).toReal *
        Real.sqrt (channelOutputPMF pX W y).toReal =
      (W x y).toReal * Real.sqrt (pX x).toReal := by
    intro y
    have hy : Real.sqrt (channelOutputPMF pX W y).toReal ≠ 0 := (Real.sqrt_pos.mpr (hPY y)).ne'
    field_simp [hy]
  simp_rw [hterm, ← Finset.sum_mul, (W x).sum_toReal_eq_one, one_mul]

/-- The reference square-root vector $\sqrt{P_X}$ is an eigenvector of `dtmGram pX W` with
eigenvalue $1$. -/
theorem dtmGram_mulVec_sqrtVec [Fintype X] [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W y).toReal) :
    dtmGram pX W *ᵥ sqrtVec pX = sqrtVec pX := by
  rw [dtmGram_def, ← Matrix.mulVec_mulVec, dtm_mulVec_sqrtVec pX W hPY,
    dtm_transpose_mulVec_sqrtVec pX W hPY]

/-- The DTM maps valid input perturbations ($\perp \sqrt{P_X}$) to valid output perturbations
($\perp \sqrt{P_Y}$). -/
theorem dtm_preserves_ortho [Fintype X] [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W y).toReal)
    {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) :
    (dtm pX W *ᵥ L) ⬝ᵥ sqrtVec (channelOutputPMF pX W) = 0 := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dtm_transpose_mulVec_sqrtVec pX W hPY, dotProduct_comm, hL]

/-- The DTM Gram matrix preserves the valid perturbation subspace $\mathcal{S}^{\perp}$. -/
theorem dtmGram_preserves_ortho [Fintype X] [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W y).toReal)
    {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) :
    (dtmGram pX W *ᵥ L) ⬝ᵥ sqrtVec pX = 0 := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    show (dtmGram pX W)ᵀ = dtmGram pX W from (dtmGram_isHermitian pX W).eq,
    dtmGram_mulVec_sqrtVec pX W hPY, dotProduct_comm, hL]

/-- Contraction property of the DTM ($\sigma_1(B_{Y|X}) = 1$):
$\mathbf{L}^{\mathsf{T}} (B_{Y|X}^{\mathsf{T}} B_{Y|X}) \mathbf{L} = \|B_{Y|X}\mathbf{L}\|_2^2
\le \|\mathbf{L}\|_2^2$ for all $\mathbf{L} \in \mathbb{R}^{|\mathcal{X}|}$. -/
theorem dotProduct_dtmGram_mulVec_le [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (hPY : ∀ y, 0 < (channelOutputPMF pX W y).toReal) (L : X → ℝ) :
    L ⬝ᵥ (dtmGram pX W *ᵥ L) ≤ L ⬝ᵥ L := by
  rw [dotProduct_dtmGram_mulVec]
  have hrow : ∀ y : Y,
      ((dtm pX W *ᵥ L) y) * ((dtm pX W *ᵥ L) y) ≤ ∑ x : X, (W x y).toReal * (L x * L x) := by
    intro y
    have hy : 0 < (channelOutputPMF pX W y).toReal := hPY y
    have hsq : ((dtm pX W *ᵥ L) y) ^ 2 =
        (∑ x : X, (W x y).toReal * Real.sqrt (pX x).toReal * L x) ^ 2 /
          (channelOutputPMF pX W y).toReal := by
      simp only [Matrix.mulVec, dotProduct, dtm_apply]
      have hfactor :
          (∑ x : X, (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ * (W x y).toReal *
            Real.sqrt (pX x).toReal * L x) =
          (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ *
            ∑ x : X, (W x y).toReal * Real.sqrt (pX x).toReal * L x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hfactor, mul_pow, inv_pow, Real.sq_sqrt hy.le, inv_mul_eq_div]
    rw [← sq, hsq, div_le_iff₀ hy]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
      (fun x ↦ Real.sqrt ((W x y).toReal * (pX x).toReal))
      (fun x ↦ Real.sqrt (W x y).toReal * L x)
    have hlhs :
        ∑ x : X, Real.sqrt ((W x y).toReal * (pX x).toReal) * (Real.sqrt (W x y).toReal * L x) =
        ∑ x : X, (W x y).toReal * Real.sqrt (pX x).toReal * L x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.sqrt_mul ENNReal.toReal_nonneg]
      calc Real.sqrt (W x y).toReal * Real.sqrt (pX x).toReal * (Real.sqrt (W x y).toReal * L x)
          = (Real.sqrt (W x y).toReal * Real.sqrt (W x y).toReal) *
              Real.sqrt (pX x).toReal * L x := by ring
        _ = (W x y).toReal * Real.sqrt (pX x).toReal * L x := by
              rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hrhs1 :
        ∑ x : X, Real.sqrt ((W x y).toReal * (pX x).toReal) ^ 2 =
        (channelOutputPMF pX W y).toReal := by
      rw [toReal_channelOutputPMF_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), mul_comm]
    have hrhs2 :
        ∑ x : X, (Real.sqrt (W x y).toReal * L x) ^ 2 =
        ∑ x : X, (W x y).toReal * (L x * L x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq]
    rw [hlhs, hrhs1, hrhs2] at hcs
    linarith
  calc (dtm pX W *ᵥ L) ⬝ᵥ (dtm pX W *ᵥ L)
      = ∑ y : Y, (dtm pX W *ᵥ L) y * (dtm pX W *ᵥ L) y := rfl
    _ ≤ ∑ y : Y, ∑ x : X, (W x y).toReal * (L x * L x) := Finset.sum_le_sum fun y _ ↦ hrow y
    _ = ∑ x : X, ∑ y : Y, (W x y).toReal * (L x * L x) := Finset.sum_comm
    _ = ∑ x : X, (∑ y : Y, (W x y).toReal) * (L x * L x) :=
          Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
    _ = L ⬝ᵥ L := by
          simp_rw [(W _).sum_toReal_eq_one, one_mul]; rfl

/-- Exact DTM propagation of scaled probability deviations: for any `q : PMF X`, defining
$L(x) = (q(x) - P_X(x)) / \sqrt{P_X(x)}$ gives
$(B_{Y|X} L)(y) = ((q W)(y) - P_Y(y)) / \sqrt{P_Y(y)}$. -/
theorem dtm_mulVec_scaled_diff [Fintype X] (pX q : PMF X) (W : DiscreteChannel X Y)
    (hPX : ∀ x, 0 < (pX x).toReal) :
    dtm pX W *ᵥ (fun x ↦ ((q x).toReal - (pX x).toReal) / Real.sqrt (pX x).toReal) =
      fun y ↦ ((channelOutputPMF q W y).toReal - (channelOutputPMF pX W y).toReal) /
        Real.sqrt (channelOutputPMF pX W y).toReal := by
  ext y
  simp only [Matrix.mulVec, dotProduct, dtm_apply]
  have hterm : ∀ x : X,
      (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ * (W x y).toReal * Real.sqrt (pX x).toReal *
        (((q x).toReal - (pX x).toReal) / Real.sqrt (pX x).toReal) =
      (Real.sqrt (channelOutputPMF pX W y).toReal)⁻¹ *
        ((q x).toReal * (W x y).toReal - (pX x).toReal * (W x y).toReal) := by
    intro x
    have hx : Real.sqrt (pX x).toReal ≠ 0 := (Real.sqrt_pos.mpr (hPX x)).ne'
    field_simp [hx]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← toReal_channelOutputPMF_apply]
  ring

/-- The scaled deviation vector $L(x) = (q(x) - P_X(x)) / \sqrt{P_X(x)}$ is orthogonal to
$\sqrt{P_X}$. -/
theorem scaled_diff_dotProduct_sqrtVec [Fintype X] (pX q : PMF X) (hPX : ∀ x, 0 < (pX x).toReal) :
    (fun x ↦ ((q x).toReal - (pX x).toReal) / Real.sqrt (pX x).toReal) ⬝ᵥ sqrtVec pX = 0 := by
  simp only [dotProduct, sqrtVec_apply]
  have hterm : ∀ x : X,
      (((q x).toReal - (pX x).toReal) / Real.sqrt (pX x).toReal) * Real.sqrt (pX x).toReal =
        (q x).toReal - (pX x).toReal := fun x ↦
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hPX x)).ne'
  simp_rw [hterm, Finset.sum_sub_distrib, q.sum_toReal_eq_one, pX.sum_toReal_eq_one, sub_self]

/-- Exact algebraic identity equating output $\chi^2$-divergence with the DTM quadratic form: for
$L(x) = (q(x) - P_X(x))/\sqrt{P_X(x)}$,
$\chi^2(q W, P_X W) = L^{\mathsf{T}} (B_{Y|X}^{\mathsf{T}} B_{Y|X}) L$. -/
theorem chiSqDivFinite_output_eq_dtmGram_quad [Fintype X] [Fintype Y] (pX q : PMF X)
    (W : DiscreteChannel X Y) (hPX : ∀ x, 0 < (pX x).toReal) :
    InformationTheory.UnifiedDiv.chiSqDivFinite (fun y ↦ (channelOutputPMF q W y).toReal)
        (fun y ↦ (channelOutputPMF pX W y).toReal) =
      (fun x ↦ ((q x).toReal - (pX x).toReal) / Real.sqrt (pX x).toReal) ⬝ᵥ
        (dtmGram pX W *ᵥ
          (fun x ↦ ((q x).toReal - (pX x).toReal) / Real.sqrt (pX x).toReal)) := by
  rw [dotProduct_dtmGram_mulVec, dtm_mulVec_scaled_diff pX q W hPX,
    InformationTheory.UnifiedDiv.chiSqDivFinite_def]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt ENNReal.toReal_nonneg]

end EITGeometry

/-! ### EIT-approximated SIC problem, positive definiteness, SDP dual, and contraction coeffs -/

section EITSIC

variable {U X Y Z : Type*}

/-- Feasibility predicate for the quadratic EIT-approximated SIC optimization problem:
scaled rate budget $\sum_u P_U(u)\|\mathbf{L}_u\|^2 \le R'$, scaled leakage budget
$\sum_u P_U(u)\mathbf{L}_u^{\mathsf{T}}\Lambda \mathbf{L}_u \le \Theta'$, orthogonality
$\mathbf{L}_u^{\mathsf{T}}\sqrt{\mathbf{P}_X} = 0$, and zero-mean consistency
$\sum_u P_U(u)\mathbf{L}_u = 0$. -/
def IsEITSICFeasible [Fintype U] [Fintype X] (pX : PMF X) (Λ : Matrix X X ℝ) (R' Θ' : ℝ)
    (pU : PMF U) (L : U → X → ℝ) : Prop :=
  (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) ≤ R') ∧
    (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u)) ≤ Θ') ∧
    (∀ u : U, L u ⬝ᵥ sqrtVec pX = 0) ∧
    (∀ x : X, ∑ u : U, (pU u).toReal * L u x = 0)

/-- Unfolding characterization of `IsEITSICFeasible`. -/
@[simp, grind =]
theorem isEITSICFeasible_iff [Fintype U] [Fintype X] (pX : PMF X) (Λ : Matrix X X ℝ) (R' Θ' : ℝ)
    (pU : PMF U) (L : U → X → ℝ) :
    IsEITSICFeasible pX Λ R' Θ' pU L ↔
      (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) ≤ R') ∧
        (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u)) ≤ Θ') ∧
        (∀ u : U, L u ⬝ᵥ sqrtVec pX = 0) ∧
        (∀ x : X, ∑ u : U, (pU u).toReal * L u x = 0) := Iff.rfl

/-- Quadratic utility objective $\sum_u P_U(u)\, \mathbf{L}_u^{\mathsf{T}} V \mathbf{L}_u$ of the
EIT-approximated SIC problem. -/
def eitObjective [Fintype U] [Fintype X] (V : Matrix X X ℝ) (pU : PMF U) (L : U → X → ℝ) : ℝ :=
  ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (V *ᵥ L u))

/-- Definitional unfolding of `eitObjective`. -/
lemma eitObjective_def [Fintype U] [Fintype X] (V : Matrix X X ℝ) (pU : PMF U) (L : U → X → ℝ) :
    eitObjective V pU L = ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (V *ᵥ L u)) := rfl

/-- Optimal objective value of the EIT-approximated SIC problem for a fixed source distribution
`pU`. -/
def eitOptValueFixedPU [Fintype U] [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (R' Θ' : ℝ)
    (pU : PMF U) : ℝ :=
  sSup {v : ℝ | ∃ L : U → X → ℝ, IsEITSICFeasible pX Λ R' Θ' pU L ∧ v = eitObjective V pU L}

/-- Definitional unfolding of `eitOptValueFixedPU`. -/
lemma eitOptValueFixedPU_def [Fintype U] [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ)
    (R' Θ' : ℝ) (pU : PMF U) :
    eitOptValueFixedPU pX V Λ R' Θ' pU =
      sSup {v : ℝ | ∃ L : U → X → ℝ,
        IsEITSICFeasible pX Λ R' Θ' pU L ∧ v = eitObjective V pU L} := rfl

/-- Joint optimal objective value of the EIT-approximated SIC problem over both `pU : PMF U` and
`L : U → X → ℝ`. -/
def eitOptValue (U : Type*) [Fintype U] [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ)
    (R' Θ' : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (pU : PMF U) (L : U → X → ℝ),
    IsEITSICFeasible pX Λ R' Θ' pU L ∧ v = eitObjective V pU L}

/-- Definitional unfolding of `eitOptValue`. -/
lemma eitOptValue_def (U : Type*) [Fintype U] [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ)
    (R' Θ' : ℝ) :
    eitOptValue U pX V Λ R' Θ' =
      sSup {v : ℝ | ∃ (pU : PMF U) (L : U → X → ℝ),
        IsEITSICFeasible pX Λ R' Θ' pU L ∧ v = eitObjective V pU L} := rfl

/-- Approximate local secrecy capacity $C_{\mathrm{SIC}} = \frac{\epsilon^2}{2} \sup \sum_u P_U(u)
\mathbf{L}_u^{\mathsf{T}} V \mathbf{L}_u$ evaluated at scaled budgets
$R' = 2R/\epsilon^2, \Theta' = 2\Theta/\epsilon^2$. -/
def approxLocalSecrecyCapacity (U : Type*) [Fintype U] [Fintype X] (pX : PMF X)
    (V Λ : Matrix X X ℝ) (ε R Θ : ℝ) : ℝ :=
  (ε ^ 2 / 2) * eitOptValue U pX V Λ (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)

/-- Definitional unfolding of `approxLocalSecrecyCapacity`. -/
lemma approxLocalSecrecyCapacity_def (U : Type*) [Fintype U] [Fintype X] (pX : PMF X)
    (V Λ : Matrix X X ℝ) (ε R Θ : ℝ) :
    approxLocalSecrecyCapacity U pX V Λ ε R Θ =
      (ε ^ 2 / 2) * eitOptValue U pX V Λ (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) := rfl

/-- Positive definiteness of a matrix `Λ` when restricted to the valid perturbation subspace
$\mathcal{S}^{\perp} = \{\mathbf{L} \mid \mathbf{L}^{\mathsf{T}}\sqrt{\mathbf{P}_X} = 0\}$. -/
def IsPosDefOnPerturb [Fintype X] (pX : PMF X) (Λ : Matrix X X ℝ) : Prop :=
  ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L ≠ 0 → 0 < L ⬝ᵥ (Λ *ᵥ L)

/-- Unfolding characterization of `IsPosDefOnPerturb`. -/
@[simp, grind =]
theorem isPosDefOnPerturb_iff [Fintype X] (pX : PMF X) (Λ : Matrix X X ℝ) :
    IsPosDefOnPerturb pX Λ ↔
      ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L ≠ 0 → 0 < L ⬝ᵥ (Λ *ᵥ L) := Iff.rfl

/-- Feasibility for the exact 2-variable dual SDP: $\rho \ge 0$, $\nu \ge 0$, and
$-V + \rho I + \nu \Lambda \succeq_{\mathcal{S}^{\perp}} 0$. -/
def IsSDPDualFeasible [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (ρ ν : ℝ) : Prop :=
  0 ≤ ρ ∧ 0 ≤ ν ∧
    ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L ⬝ᵥ (V *ᵥ L) ≤ ρ * (L ⬝ᵥ L) + ν * (L ⬝ᵥ (Λ *ᵥ L))

/-- Unfolding characterization of `IsSDPDualFeasible`. -/
@[simp, grind =]
theorem isSDPDualFeasible_iff [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (ρ ν : ℝ) :
    IsSDPDualFeasible pX V Λ ρ ν ↔
      0 ≤ ρ ∧ 0 ≤ ν ∧
        ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 →
          L ⬝ᵥ (V *ᵥ L) ≤ ρ * (L ⬝ᵥ L) + ν * (L ⬝ᵥ (Λ *ᵥ L)) := Iff.rfl

/-- Optimal value $\inf \{\rho R + \nu \Theta \mid (\rho, \nu) \text{ SDP-dual feasible}\}$ of the
exact 2-variable dual SDP. -/
def sdpDualOpt [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (R Θ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R + ν * Θ}

/-- Definitional unfolding of `sdpDualOpt`. -/
lemma sdpDualOpt_def [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (R Θ : ℝ) :
    sdpDualOpt pX V Λ R Θ =
      sInf {v : ℝ | ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R + ν * Θ} := rfl

/-- Secret local contraction coefficient $\eta_{\mathrm{loc}}^{\mathrm{sec}} =
\sup_{\mathbf{L} \in \mathcal{S}^{\perp},\, \mathbf{L}^{\mathsf{T}} \Lambda \mathbf{L} > 0}
\frac{\mathbf{L}^{\mathsf{T}} V \mathbf{L}}{\mathbf{L}^{\mathsf{T}} \Lambda \mathbf{L}}$. -/
def secretLocalContractionCoeff [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) : ℝ :=
  sSup {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
    r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))}

/-- Definitional unfolding of `secretLocalContractionCoeff`. -/
lemma secretLocalContractionCoeff_def [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) :
    secretLocalContractionCoeff pX V Λ =
      sSup {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
        r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))} := rfl

/-- Global secret contraction coefficient $\eta_{\mathrm{glo}}^{\mathrm{sec}} =
\sup_{P_U, P_{X|U}} I(U; Y) / I(U; Z)$ over feasible SIC strategies with strictly positive leakage
$I(U; Z) > 0$. -/
def secretGlobalContractionCoeff (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z) (R Θ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
    IsSICFeasible pX W_Z R Θ pU W_XU ∧
    0 < channelMutualInfoNat pU (composeChannel W_XU W_Z) ∧
    r = channelMutualInfoNat pU (composeChannel W_XU W_Y) /
      channelMutualInfoNat pU (composeChannel W_XU W_Z)}

/-- Definitional unfolding of `secretGlobalContractionCoeff`. -/
lemma secretGlobalContractionCoeff_def (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (W_Y : DiscreteChannel X Y) (W_Z : DiscreteChannel X Z) (R Θ : ℝ) :
    secretGlobalContractionCoeff U pX W_Y W_Z R Θ =
      sSup {r : ℝ | ∃ (pU : PMF U) (W_XU : DiscreteChannel U X),
        IsSICFeasible pX W_Z R Θ pU W_XU ∧
        0 < channelMutualInfoNat pU (composeChannel W_XU W_Z) ∧
        r = channelMutualInfoNat pU (composeChannel W_XU W_Y) /
          channelMutualInfoNat pU (composeChannel W_XU W_Z)} := rfl

end EITSIC

end Papers.arxiv_2510_13661

end
