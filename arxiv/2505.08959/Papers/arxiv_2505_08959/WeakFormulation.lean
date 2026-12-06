module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonello Tamburrino, Antonio Corbo
   Esposito, Gianpaolo Piscitelli, "Monotonicity of the Laplace transform for tomography in
   dissipative systems", arXiv:2505.08959, https://arxiv.org/abs/2505.08959, DOI:
   https://doi.org/10.1088/1361-6420/ae4823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2505_08959.EddyCurrentModes
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Weak Magneto-Quasi-Static Formulation, Modal Uniqueness, and Transient Asymptotics

Bochner weak time differentiation on $(0, T)$, the variational magneto-quasi-static (MQS)
eddy-current problem on $H_L(\Omega_C)$, its projected operator form and sensor observables on
$H_L(\Omega_S)$, modal uniqueness of weak solutions, and the source-free transient modal series
with $\mathcal{O}(e^{-t / \tau_1(\eta)})$ large-time decay under standard Lean axioms.

## Main declarations
`timeIntervalOpens`, `HasWeakTimeDerivOn`, `hasWeakTimeDerivOn_of_hasDerivAt`, `sourcePotential`,
`inner_dtSourcePotential_eq_inner_Asc`, `memLp_Ioo_iff_memLp_Icc`, `IsWeakMQSSolution`,
`isWeakMQSSolution_iff_proj`, `proj_governing_eq_of_weakTimeDeriv`, `reactionVectorPotential`,
`reactionElectricField`, `IsHomogeneousWeakMQSSolution`, `modalCoord`, `modalResistance`,
`modalInductance`, `IsWeakMQSSolution.modalWeakODE`, `homogeneous_weakMQSSolution_ae_eq_zero`,
`weakMQSSolution_unique_ae`, `transientCoeff`, `transientResponse`, `transientResponseDeriv`,
`hasSum_transientResponse`, `norm_transientResponse_le`, `transientResponse_isBigO_exp`,
`hasDerivAt_transientResponse`, `transientResponseDeriv_isBigO_exp`,
`isHomogeneousWeakMQSSolution_transientResponse`,
`weakMQSSolution_ae_eq_transientResponse_add_forced`.

## Source correspondence
Sections 2.2–2.6 of `Main_02.tex`: `\label{governing_eq}`,
`\label{eq:vectpot}`–`\label{prj_ar}`, and
Proposition `\label{eq:large_t}`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Asymptotics Bornology ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set
open TopologicalSpace
open scoped ENNReal InnerProduct NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_08959
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)
local notation "L2Vec3" Ω => Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))

/-! ### Section 1: Weak Time Derivative on $(0, T)$, Source Potential, and Observables -/

/-- Open time interval $(0, T) \subseteq \mathbb{R}$ as a bundled `Opens ℝ`. -/
def timeIntervalOpens (T : ℝ) : Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
theorem timeIntervalOpens_def (T : ℝ) : timeIntervalOpens T = ⟨Ioo 0 T, isOpen_Ioo⟩ := by rfl
@[simp] theorem coe_timeIntervalOpens (T : ℝ) : (timeIntervalOpens T : Set ℝ) = Ioo 0 T := by rfl
/-- Weak time derivative on $(0, T)$ for Bochner maps $u, \partial_t u : \mathbb{R} \to E$. -/
def HasWeakTimeDerivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (u dtU : ℝ → E) : Prop := TauCeti.HasWeakLineDerivOn volume (timeIntervalOpens T) u dtU 1
@[simp, grind =] theorem hasWeakTimeDerivOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {u dtU : ℝ → E} : HasWeakTimeDerivOn T u dtU ↔
      TauCeti.HasWeakLineDerivOn volume (timeIntervalOpens T) u dtU 1 := Iff.rfl

section WeakTimeDerivAPI
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}
  {u dtU u₁ dtU₁ u₂ dtU₂ : ℝ → E}
local notation "WTD" => HasWeakTimeDerivOn T
/-- Weak time differentiation commutes with addition. -/
theorem HasWeakTimeDerivOn.add (h₁ : WTD u₁ dtU₁) (h₂ : WTD u₂ dtU₂) :
    WTD (u₁ + u₂) (dtU₁ + dtU₂) := TauCeti.HasWeakLineDerivOn.add h₁ h₂
/-- Weak time differentiation commutes with subtraction. -/
theorem HasWeakTimeDerivOn.sub (h₁ : WTD u₁ dtU₁) (h₂ : WTD u₂ dtU₂) :
    WTD (u₁ - u₂) (dtU₁ - dtU₂) := TauCeti.HasWeakLineDerivOn.sub h₁ h₂
/-- Weak time differentiation commutes with negation. -/
theorem HasWeakTimeDerivOn.neg (h : WTD u dtU) : WTD (-u) (-dtU) :=
  TauCeti.HasWeakLineDerivOn.neg h
/-- Weak time differentiation commutes with scalar multiplication. -/
theorem HasWeakTimeDerivOn.const_smul (h : WTD u dtU) (c : ℝ) : WTD (c • u) (c • dtU) :=
  TauCeti.HasWeakLineDerivOn.const_smul h c
/-- Continuous linear operators into a complete normed space commute with `HasWeakTimeDerivOn`. -/
theorem HasWeakTimeDerivOn.clm_comp [CompleteSpace F] (h : WTD u dtU) (L : E →L[ℝ] F) :
    WTD (fun t ↦ L (u t)) (fun t ↦ L (dtU t)) := TauCeti.HasWeakLineDerivOn.clm_comp h L
/-- Pairing on the left with a fixed Hilbert-space vector commutes with `HasWeakTimeDerivOn`. -/
theorem HasWeakTimeDerivOn.inner_left {v dtV : ℝ → H} (w : H) (h : WTD v dtV) :
    WTD (fun t ↦ ⟪w, v t⟫_ℝ) (fun t ↦ ⟪w, dtV t⟫_ℝ) := h.clm_comp (innerSL ℝ w)
/-- Pairing on the right with a fixed Hilbert-space vector commutes with `HasWeakTimeDerivOn`. -/
theorem HasWeakTimeDerivOn.inner_right {v dtV : ℝ → H} (h : WTD v dtV) (w : H) :
    WTD (fun t ↦ ⟪v t, w⟫_ℝ) (fun t ↦ ⟪dtV t, w⟫_ℝ) := by
  convert h.clm_comp (innerSL ℝ w) using 1
  · exact funext fun t ↦ (real_inner_comm w (v t)).trans (innerSL_apply_apply ℝ w (v t)).symm
  · exact funext fun t ↦ (real_inner_comm w (dtV t)).trans (innerSL_apply_apply ℝ w (dtV t)).symm
/-- Classical-to-weak bridge on $(0, T)$ for pointwise `HasDerivAt` functions. -/
theorem hasWeakTimeDerivOn_of_hasDerivAt [CompleteSpace E]
    (hdtU : LocallyIntegrableOn dtU (Ioo 0 T) volume) (h : ∀ t ∈ Ioo 0 T, HasDerivAt u (dtU t) t) :
    WTD u dtU :=
  TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt ((ContinuousOn.locallyIntegrableOn fun t ht ↦
    (h t ht).continuousAt.continuousWithinAt) isOpen_Ioo.measurableSet) hdtU fun t ht ↦ by
    simpa using (h t ht).hasFDerivAt.hasLineDerivAt (1 : ℝ)
end WeakTimeDerivAPI

section SourceAndObservables
variable (μ₀ : ℝ) (ΩC ΩS : Opens Vec3) (hΩC : IsBounded (SetLike.coe ΩC))
  (hΩS : IsBounded (SetLike.coe ΩS))
local notation "AcsOp" => Acs μ₀ ΩC ΩS hΩC hΩS
local notation "AscOp" => Asc μ₀ ΩC ΩS hΩC hΩS
local notation "pAsc" => projAsc μ₀ ΩC ΩS hΩC hΩS
local notation "W12S" => TauCeti.W1p volume ΩS 2
/-- Magnetic vector potential $\mathbf{A}_s = \mathcal{A}_{cs}[\mathbf{J}_S]$ on $\Omega_C$. -/
def sourcePotential (JS : ℝ → HL ΩS) (t : ℝ) : L2Vec3 ΩC := AcsOp (JS t)
local notation "spPot" => sourcePotential μ₀ ΩC ΩS hΩC hΩS
theorem sourcePotential_def (JS : ℝ → HL ΩS) : spPot JS = fun t ↦ AcsOp (JS t) := by rfl
@[simp, grind =] theorem sourcePotential_apply (JS : ℝ → HL ΩS) (t : ℝ) :
    spPot JS t = AcsOp (JS t) := by rfl
/-- Spatial operator $\mathcal{A}_{cs}$ commutes with weak time differentiation. -/
theorem hasWeakTimeDerivOn_sourcePotential {T : ℝ} {JS dtJS : ℝ → HL ΩS}
    (hJS : HasWeakTimeDerivOn T JS dtJS) :
    HasWeakTimeDerivOn T (spPot JS) (fun t ↦ AcsOp (dtJS t)) := hJS.clm_comp AcsOp
/-- Mutual $L^2$ reciprocity for the source forcing term. -/
theorem inner_dtSourcePotential_eq_inner_Asc (w : HL ΩC) (dtJS : ℝ → HL ΩS) (t : ℝ) :
    ⟪inclHL ΩC w, AcsOp (dtJS t)⟫_ℝ = ⟪AscOp w, inclHL ΩS (dtJS t)⟫_ℝ :=
  (inner_Asc_eq_inner_Acs μ₀ ΩC ΩS hΩC hΩS w (dtJS t)).symm
/-- Compressed $H_L$ reciprocity for the source forcing term. -/
theorem inner_dtSourcePotential_eq_inner_projAsc (w : HL ΩC) (dtJS : ℝ → HL ΩS) (t : ℝ) :
    ⟪w, projAcs μ₀ ΩC ΩS hΩC hΩS (dtJS t)⟫_ℝ = ⟪pAsc w, dtJS t⟫_ℝ :=
  (inner_projAsc_eq_inner_projAcs μ₀ ΩC ΩS hΩC hΩS w (dtJS t)).symm
/-- Reaction magnetic vector potential $\mathbf{A}_R = \mathcal{A}_{sc}[\mathbf{J}]$. -/
def reactionVectorPotential (J : ℝ → HL ΩC) (t : ℝ) : L2Vec3 ΩS := AscOp (J t)
local notation "rvPot" => reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS
theorem reactionVectorPotential_def (J : ℝ → HL ΩC) : rvPot J = fun t ↦ AscOp (J t) := by rfl
@[simp, grind =] theorem reactionVectorPotential_apply (J : ℝ → HL ΩC) (t : ℝ) :
    rvPot J t = AscOp (J t) := by rfl
/-- Sensor projection $\mathcal{P}_S \mathbf{A}_R = \mathcal{P}_S \mathcal{A}_{sc}\mathbf{J}$. -/
theorem projHL_reactionVectorPotential (J : ℝ → HL ΩC) (t : ℝ) :
    projHL ΩS (rvPot J t) = pAsc (J t) := by rw [reactionVectorPotential_apply, projAsc_apply]
/-- Reaction electric field $\mathbf{E}_R = -\partial_t \mathbf{A}_R - \nabla\varphi_R$. -/
def reactionElectricField (dtAR : ℝ → L2Vec3 ΩS) (φR : ℝ → W12S) (t : ℝ) : L2Vec3 ΩS :=
  -dtAR t - TauCeti.W1p.gradient (φR t)
theorem reactionElectricField_def (dtAR : ℝ → L2Vec3 ΩS) (φR : ℝ → W12S) :
    reactionElectricField ΩS dtAR φR = fun t ↦ -dtAR t - TauCeti.W1p.gradient (φR t) := by rfl
@[simp, grind =] theorem reactionElectricField_apply (dtAR : ℝ → L2Vec3 ΩS) (φR : ℝ → W12S)
    (t : ℝ) :
    reactionElectricField ΩS dtAR φR t = -dtAR t - TauCeti.W1p.gradient (φR t) := by rfl
/-- Testing $\mathbf{E}_R$ against $\mathbf{w}_S \in H_L(\Omega_S)$ drops $\nabla\varphi_R$. -/
theorem inner_reactionElectricField_eq_neg_dtAR (dtAR : ℝ → L2Vec3 ΩS) (φR : ℝ → W12S)
    (wS : HL ΩS) (t : ℝ) :
    ⟪reactionElectricField ΩS dtAR φR t, inclHL ΩS wS⟫_ℝ = -⟪dtAR t, inclHL ΩS wS⟫_ℝ := by
  rw [reactionElectricField_apply, inner_sub_left (𝕜 := ℝ), inner_neg_left (𝕜 := ℝ),
    inner_gradient_inclHL_eq_zero (φR t) wS, sub_zero]
/-- Pairing of $\mathbf{E}_R$ against $\mathbf{w}_S \in H_L(\Omega_S)$ via $\mathcal{A}_{sc}$. -/
theorem inner_reactionElectricField_eq_neg_Asc (dtJ : ℝ → HL ΩC) (φR : ℝ → W12S) (wS : HL ΩS)
    (t : ℝ) : ⟪reactionElectricField ΩS (fun s ↦ AscOp (dtJ s)) φR t, inclHL ΩS wS⟫_ℝ =
      -⟪AscOp (dtJ t), inclHL ΩS wS⟫_ℝ := inner_reactionElectricField_eq_neg_dtAR ΩS _ φR wS t
/-- Projection identity $\mathcal{P}_S \mathbf{E}_R = -\mathcal{P}_S \partial_t \mathbf{A}_R$. -/
theorem projHL_reactionElectricField_eq (dtAR : ℝ → L2Vec3 ΩS) (φR : ℝ → W12S) (t : ℝ) :
    projHL ΩS (reactionElectricField ΩS dtAR φR t) = -projHL ΩS (dtAR t) := by
  rw [reactionElectricField_apply, (projHL ΩS).map_sub, (projHL ΩS).map_neg,
    projHL_gradient_eq_zero ΩS (φR t), sub_zero]
/-- Compressed sensor electric field $-\mathcal{P}_S \mathcal{A}_{sc}[\partial_t \mathbf{J}]$. -/
theorem projHL_reactionElectricField_eq_neg_projAsc (dtJ : ℝ → HL ΩC) (φR : ℝ → W12S) (t : ℝ) :
    projHL ΩS (reactionElectricField ΩS (fun s ↦ AscOp (dtJ s)) φR t) = -pAsc (dtJ t) := by
  rw [projHL_reactionElectricField_eq, projAsc_apply]
end SourceAndObservables

/-! ### Section 2: Weak MQS Formulation and Projected Operator Equation -/

/-- Equivalence of Bochner $L^p(0, T; E)$ and $L^p([0, T]; E)$ via nullity of endpoints. -/
theorem memLp_Ioo_iff_memLp_Icc {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {T : ℝ}
    {f : ℝ → E} :
    MemLp f p (volume.restrict (Ioo 0 T)) ↔ MemLp f p (volume.restrict (Icc 0 T)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]

section WeakMQSDefs
variable (μ₀ : ℝ) (ΩC : Opens Vec3) (hΩC : IsBounded (SetLike.coe ΩC)) (η : Vec3 → ℝ)
  (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (T : ℝ) (J : ℝ → HL ΩC)
  (dtAccJ dtAs : ℝ → L2Vec3 ΩC)
local notation "IooT" => volume.restrict (Ioo 0 T)
/-- Weak formulation of the magneto-quasi-static (MQS) eddy-current problem on $(0, T)$. -/
def IsWeakMQSSolution : Prop :=
  MemLp J 2 IooT ∧ HasWeakTimeDerivOn T (fun t ↦ Acc μ₀ ΩC hΩC (J t)) dtAccJ ∧ ∀ᵐ t ∂IooT,
    ∀ w : HL ΩC, ⟪inclHL ΩC w, mulResistivity ΩC η hη (inclHL ΩC (J t))⟫_ℝ =
      -⟪inclHL ΩC w, dtAccJ t⟫_ℝ - ⟪inclHL ΩC w, dtAs t⟫_ℝ
@[simp, grind =] theorem isWeakMQSSolution_iff :
    IsWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ dtAs ↔
      MemLp J 2 IooT ∧ HasWeakTimeDerivOn T (fun t ↦ Acc μ₀ ΩC hΩC (J t)) dtAccJ ∧ ∀ᵐ t ∂IooT,
        ∀ w : HL ΩC, ⟪inclHL ΩC w, mulResistivity ΩC η hη (inclHL ΩC (J t))⟫_ℝ =
          -⟪inclHL ΩC w, dtAccJ t⟫_ℝ - ⟪inclHL ΩC w, dtAs t⟫_ℝ := Iff.rfl
/-- Equivalence of the variational weak MQS problem and its projected $H_L(\Omega_C)$ form. -/
theorem isWeakMQSSolution_iff_proj :
    IsWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ dtAs ↔
      MemLp J 2 IooT ∧ HasWeakTimeDerivOn T (fun t ↦ Acc μ₀ ΩC hΩC (J t)) dtAccJ ∧ ∀ᵐ t ∂IooT,
        projResistivityOp ΩC η hη (J t) + projHL ΩC (dtAccJ t) = -projHL ΩC (dtAs t) := by
  rw [isWeakMQSSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ eventually_congr (ae_of_all _ fun t ↦ ?_)
  have hlhs (w : HL ΩC) : ⟪w, projResistivityOp ΩC η hη (J t) + projHL ΩC (dtAccJ t)⟫_ℝ =
      ⟪inclHL ΩC w, mulResistivity ΩC η hη (inclHL ΩC (J t))⟫_ℝ + ⟪inclHL ΩC w, dtAccJ t⟫_ℝ :=
    (inner_add_right (𝕜 := ℝ) w _ _).trans (congr_arg₂ (· + ·) ((congr_arg (⟪w, ·⟫_ℝ)
      (projResistivityOp_apply ΩC η hη (J t))).trans (inner_projHL_right ΩC w _))
      (inner_projHL_right ΩC w (dtAccJ t)))
  have hrhs (w : HL ΩC) : ⟪w, -projHL ΩC (dtAs t)⟫_ℝ = -⟪inclHL ΩC w, dtAs t⟫_ℝ :=
    (inner_neg_right (𝕜 := ℝ) w _).trans (congr_arg Neg.neg (inner_projHL_right ΩC w (dtAs t)))
  refine ⟨fun h ↦ ext_inner_left ℝ fun w ↦ by rw [hlhs w, hrhs w]; linarith [h w], fun heq w ↦ ?_⟩
  linarith [(hlhs w).symm.trans ((congr_arg (⟪w, ·⟫_ℝ) heq).trans (hrhs w))]
/-- Weak solution of the source-free (homogeneous) MQS system on $(0, T)$ (`dtAs = 0`). -/
def IsHomogeneousWeakMQSSolution : Prop := IsWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ 0
@[simp, grind =] theorem isHomogeneousWeakMQSSolution_iff :
    IsHomogeneousWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ ↔
      IsWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ 0 := Iff.rfl
end WeakMQSDefs

/-- Projected governing operator equation when $\mathbf{J}$ has weak time derivative `dtJ`. -/
theorem proj_governing_eq_of_weakTimeDeriv (μ₀ : ℝ) (ΩC ΩS : Opens Vec3)
    (hΩC : IsBounded (SetLike.coe ΩC)) (hΩS : IsBounded (SetLike.coe ΩS)) (η : Vec3 → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) {T : ℝ} {J dtJ : ℝ → HL ΩC}
    (dtJS : ℝ → HL ΩS) (hJ : HasWeakTimeDerivOn T J dtJ) :
    IsWeakMQSSolution μ₀ ΩC hΩC η hη T J (fun t ↦ Acc μ₀ ΩC hΩC (dtJ t))
        (fun t ↦ Acs μ₀ ΩC ΩS hΩC hΩS (dtJS t)) ↔
      MemLp J 2 (volume.restrict (Ioo 0 T)) ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        projResistivityOp ΩC η hη (J t) + projAcc μ₀ ΩC hΩC (dtJ t) =
          -projAcs μ₀ ΩC ΩS hΩC hΩS (dtJS t) := by
  rw [isWeakMQSSolution_iff_proj]; refine and_congr_right fun _ ↦
    ⟨fun h ↦ h.2.mono fun t ht ↦ (congr_arg (projResistivityOp ΩC η hη (J t) + ·)
      (projAcc_apply μ₀ ΩC hΩC _)).trans
        (ht.trans (congr_arg Neg.neg (projAcs_apply μ₀ ΩC ΩS hΩC hΩS (dtJS t)).symm)),
    fun h ↦ ⟨hJ.clm_comp (Acc μ₀ ΩC hΩC), h.mono fun t ht ↦
      (congr_arg (projResistivityOp ΩC η hη (J t) + ·) (projAcc_apply μ₀ ΩC hΩC _).symm).trans
        (ht.trans (congr_arg Neg.neg (projAcs_apply μ₀ ΩC ΩS hΩC hΩS (dtJS t))))⟩⟩

/-! ### Section 3: Homogeneous System, Modal ODEs, and Uniqueness of Weak Solution -/

/-- Difference of two weak MQS solutions with the same `dtAs` solves the homogeneous system. -/
theorem IsWeakMQSSolution.sub_isHomogeneous {μ₀ : ℝ} {ΩC : Opens Vec3}
    {hΩC : IsBounded (SetLike.coe ΩC)} {η : Vec3 → ℝ}
    {hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))} {T : ℝ} {J₁ J₂ : ℝ → HL ΩC}
    {dtAccJ₁ dtAccJ₂ dtAs : ℝ → L2Vec3 ΩC}
    (h₁ : IsWeakMQSSolution μ₀ ΩC hΩC η hη T J₁ dtAccJ₁ dtAs)
    (h₂ : IsWeakMQSSolution μ₀ ΩC hΩC η hη T J₂ dtAccJ₂ dtAs) :
    IsHomogeneousWeakMQSSolution μ₀ ΩC hΩC η hη T (J₁ - J₂) (dtAccJ₁ - dtAccJ₂) := by
  rw [isHomogeneousWeakMQSSolution_iff]; rw [isWeakMQSSolution_iff] at h₁ h₂ ⊢
  have hfn : (fun t ↦ Acc μ₀ ΩC hΩC ((J₁ - J₂) t)) =
      (fun t ↦ Acc μ₀ ΩC hΩC (J₁ t)) - fun t ↦ Acc μ₀ ΩC hΩC (J₂ t) :=
    funext fun t ↦ (Acc μ₀ ΩC hΩC).map_sub (J₁ t) (J₂ t)
  refine ⟨h₁.1.sub h₂.1, hfn ▸ h₁.2.1.sub h₂.2.1, ?_⟩
  filter_upwards [h₁.2.2, h₂.2.2] with t ht₁ ht₂ w
  have hl : ⟪inclHL ΩC w, mulResistivity ΩC η hη (inclHL ΩC ((J₁ - J₂) t))⟫_ℝ =
      ⟪inclHL ΩC w, mulResistivity ΩC η hη (inclHL ΩC (J₁ t))⟫_ℝ -
        ⟪inclHL ΩC w, mulResistivity ΩC η hη (inclHL ΩC (J₂ t))⟫_ℝ :=
    (congr_arg (⟪inclHL ΩC w, ·⟫_ℝ) (((mulResistivity ΩC η hη).comp (inclHL ΩC)).map_sub
      (J₁ t) (J₂ t))).trans (inner_sub_right (𝕜 := ℝ) (inclHL ΩC w) _ _)
  have hr₁ : ⟪inclHL ΩC w, (dtAccJ₁ - dtAccJ₂) t⟫_ℝ =
      ⟪inclHL ΩC w, dtAccJ₁ t⟫_ℝ - ⟪inclHL ΩC w, dtAccJ₂ t⟫_ℝ :=
    inner_sub_right (𝕜 := ℝ) (inclHL ΩC w) (dtAccJ₁ t) (dtAccJ₂ t)
  have hr₂ : ⟪inclHL ΩC w, (0 : ℝ → L2Vec3 ΩC) t⟫_ℝ = 0 := inner_zero_right (𝕜 := ℝ) _
  linarith [ht₁ w, ht₂ w]

section ModalCoordinates
variable (μ₀ : ℝ) (ΩC : Opens Vec3) (hΩC : IsBounded (SetLike.coe ΩC))
  (hΩC_ne : (SetLike.coe ΩC).Nonempty) (η : Vec3 → ℝ) (hη : IsAdmissibleResistivity ΩC η)
  (hμ₀ : 0 < μ₀)
local notation "emode" => eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "etau" => eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "ebasis" => reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "rSqrt" => projResistivitySqrtEquiv ΩC η hη
local notation "resOp" => projResistivityOp ΩC η hη.memLp
/-- Eddy-current modal coordinate $i_n(u) = \langle \eta u, \mathbf{j}_n \rangle_C$. -/
def modalCoord (u : HL ΩC) (n : ℕ) : ℝ := ⟪resOp u, emode n⟫_ℝ
local notation "mcoord" => modalCoord μ₀ ΩC hΩC hΩC_ne η hη hμ₀
theorem modalCoord_def (u : HL ΩC) : mcoord u = fun n ↦ ⟪resOp u, emode n⟫_ℝ := by rfl
@[simp, grind =] theorem modalCoord_apply (u : HL ΩC) (n : ℕ) :
    mcoord u n = ⟪resOp u, emode n⟫_ℝ := by rfl
private lemma modalCoord_eq_repr (u : HL ΩC) (n : ℕ) :
    mcoord u n = (ebasis).repr (rSqrt u) n := by
  rw [(ebasis).repr_apply_apply, real_inner_comm (rSqrt u), modalCoord_apply,
    ← inner_projResistivitySqrtEquiv_eq ΩC η hη, projResistivitySqrtEquiv_eddyMode]
/-- Modal resistance $r_n = \langle \eta \mathbf{j}_n, \mathbf{j}_n \rangle_C$. -/
def modalResistance (n : ℕ) : ℝ :=
  ⟪mulResistivity ΩC η hη.memLp (inclHL ΩC (emode n)), inclHL ΩC (emode n)⟫_ℝ
theorem modalResistance_def : modalResistance μ₀ ΩC hΩC hΩC_ne η hη hμ₀ = fun n ↦
    ⟪mulResistivity ΩC η hη.memLp (inclHL ΩC (emode n)), inclHL ΩC (emode n)⟫_ℝ := by rfl
@[simp] theorem modalResistance_eq_one (n : ℕ) :
    modalResistance μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n = 1 := by
  rw [modalResistance, ← inner_projHL_left, ← projResistivityOp_apply,
    inner_projResistivityOp_eddyMode]; simp
/-- Modal self-inductance $l_n = \langle \mathcal{A}_{cc}\mathbf{j}_n, \mathbf{j}_n \rangle_C$. -/
def modalInductance (n : ℕ) : ℝ := ⟪Acc μ₀ ΩC hΩC (emode n), inclHL ΩC (emode n)⟫_ℝ
theorem modalInductance_def : modalInductance μ₀ ΩC hΩC hΩC_ne η hη hμ₀ =
    fun n ↦ ⟪Acc μ₀ ΩC hΩC (emode n), inclHL ΩC (emode n)⟫_ℝ := by rfl
@[simp] theorem modalInductance_eq_eddyTimeConst (n : ℕ) :
    modalInductance μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n = etau n := by
  rw [modalInductance, ← inner_projAcc_eq_inner_Acc, inner_projAcc_eddyMode]; simp
/-- Pointwise norm-convergent eigenmode expansion $\mathbf{J}(t) = \sum_n i_n(t)\mathbf{j}_n$. -/
theorem hasSum_modalCoord_eddyMode (J : ℝ → HL ΩC) (t : ℝ) :
    HasSum (fun n ↦ mcoord (J t) n • emode n) (J t) :=
  hasSum_eddyMode_expansion μ₀ ΩC hΩC hΩC_ne η hη hμ₀ (J t)
private lemma inner_projAcc_eddyMode_eq_mul_modalCoord (u : HL ΩC) (n : ℕ) :
    ⟪projAcc μ₀ ΩC hΩC u, emode n⟫_ℝ = etau n * mcoord u n := by
  have hsa₁ := (isSelfAdjoint_projAcc μ₀ ΩC hΩC).isSymmetric u (emode n)
  have hsa₂ : ⟪u, resOp (emode n)⟫_ℝ = mcoord u n :=
    ((isSelfAdjoint_projResistivityOp ΩC η hη.memLp).isSymmetric u _).symm
  exact hsa₁.trans ((congr_arg (⟪u, ·⟫_ℝ) (projAcc_eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)).trans
    ((real_inner_smul_right _ _ _).trans (congr_arg _ hsa₂)))
/-- Ambient $L^2(\Omega_C)$ self-inductance pairing against an eigenmode is $\tau_n i_n(u)$. -/
theorem inner_Acc_eddyMode_eq_eddyTimeConst_mul_modalCoord (u : HL ΩC) (n : ℕ) :
    ⟪Acc μ₀ ΩC hΩC u, inclHL ΩC (emode n)⟫_ℝ = etau n * mcoord u n :=
  (inner_projAcc_eq_inner_Acc μ₀ ΩC hΩC u _).symm.trans
    (inner_projAcc_eddyMode_eq_mul_modalCoord μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u n)
end ModalCoordinates

private lemma ae_eq_zero_of_scalar_weakODE {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ) {f df : ℝ → ℝ}
    (hf_lp : MemLp f 2 (volume.restrict (Ioo 0 T))) (hdf : HasWeakTimeDerivOn T f df)
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t + τ * df t = 0)
    (h0 : Tendsto f (𝓝[Ioo 0 T] 0) (𝓝 0)) : ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t = 0 := by
  have hdf_ae : df =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -τ⁻¹ * f t := hode.mono fun t ht ↦ by
    rw [← inv_mul_cancel_left₀ hτ.ne' (df t), show τ * df t = -f t by linarith]; ring
  have hdf_int := ((hf_lp.integrable one_le_two).const_mul (-τ⁻¹)).congr hdf_ae.symm
  obtain ⟨v, hv_cont, hfv_ae⟩ := TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq hdf hdf_int
  have hdiff : Tendsto (fun t ↦ v t - f t) (𝓝[Ioo 0 T] 0) (𝓝 (v 0)) := by
    simpa only [sub_zero] using
      (((hv_cont 0 (left_mem_Icc.mpr hT.le)).mono Ioo_subset_Icc_self).tendsto).sub h0
  have hv0 : v 0 = 0 := eq_of_forall_dist_le fun ε hε ↦ by
    obtain ⟨δ, hδ, hd⟩ := tendsto_nhdsWithin_nhds.mp hdiff ε hε
    have hsub : Ioo 0 (min T δ) ⊆ Ioo 0 T := Ioo_subset_Ioo_right (min_le_left _ _)
    have hne : (ae (volume.restrict (Ioo 0 (min T δ)))).NeBot := ae_restrict_neBot.mpr (by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hT hδ))).ne')
    obtain ⟨t, ht_eq, ht_mem⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hfv_ae).and
      (self_mem_ae_restrict measurableSet_Ioo)).exists
    have hlt := hd (hsub ht_mem) (by
      rw [Real.dist_0_eq_abs, abs_of_pos ht_mem.1]; exact ht_mem.2.trans_le (min_le_right _ _))
    rw [← ht_eq, sub_self, dist_comm] at hlt; exact hlt.le
  let vExt : ℝ → ℝ := fun t ↦ v (max 0 (min T t))
  have hvExt_cont : Continuous vExt := hv_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hvExt_eq {t : ℝ} (ht : t ∈ Icc 0 T) : vExt t = v t := by
    simp only [vExt, min_eq_right ht.2, max_eq_right ht.1]
  have hdf_v_ae : df =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -τ⁻¹ * v t :=
    hdf_ae.trans (hfv_ae.mono fun _ ht ↦ by dsimp only; rw [ht])
  have hv_eq (t : ℝ) (ht : t ∈ Icc 0 T) : v t = -τ⁻¹ * ∫ s in 0..t, vExt s := by
    have hsub := TauCeti.HasWeakLineDerivOn.integral_eq_sub hdf hdf_int hv_cont hfv_ae
      (left_mem_Icc.mpr hT.le) ht
    rw [hv0, sub_zero] at hsub; rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hdf_v_ae,
      compl_mem_ae_iff.mpr Real.volume_singleton] with s hs hst hs_mem
    rw [uIoc_of_le ht.1] at hs_mem
    have hs_Ioo : s ∈ Ioo 0 T := ⟨hs_mem.1, (lt_of_le_of_ne hs_mem.2 hst).trans_le ht.2⟩
    rw [hvExt_eq (Ioo_subset_Icc_self hs_Ioo)]; exact hs hs_Ioo
  let g : ℝ → ℝ := fun t ↦ Real.exp (t / τ) * ∫ s in 0..t, vExt s
  have hg_cont : Continuous g := (Real.continuous_exp.comp (continuous_id.div_const τ)).mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hvExt_cont.intervalIntegrable a b) 0)
  have hg_deriv (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt g 0 (Ici t) t := by
    have hd := (((hasDerivAt_id' t).div_const τ).exp).mul
      (hvExt_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hval : (Real.exp (t / τ) * (1 / τ)) * (∫ r in 0..t, vExt r) +
        Real.exp (t / τ) * vExt t = 0 := by
      rw [hvExt_eq ⟨ht.1, ht.2.le⟩, hv_eq t ⟨ht.1, ht.2.le⟩, one_div]; ring
    exact (hval ▸ hd).hasDerivWithinAt
  filter_upwards [hfv_ae, self_mem_ae_restrict measurableSet_Ioo] with t hft ht
  have hgt : g t = 0 := (constant_of_has_deriv_right_zero hg_cont.continuousOn hg_deriv t
    (Ioo_subset_Icc_self ht)).trans (by simp [g])
  dsimp only [g] at hgt; rw [hft, hv_eq t (Ioo_subset_Icc_self ht),
    (mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _), mul_zero]

section ModalODE
variable {μ₀ : ℝ} {ΩC : Opens Vec3} {hΩC : IsBounded (SetLike.coe ΩC)}
  (hΩC_ne : (SetLike.coe ΩC).Nonempty) {η : Vec3 → ℝ} (hη : IsAdmissibleResistivity ΩC η)
  (hμ₀ : 0 < μ₀)
local notation "emode" => eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "etau" => eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "mcoord" => modalCoord μ₀ ΩC hΩC hΩC_ne η hη hμ₀
/-- Modal weak ODE system for any weak MQS solution on $(0, T)$. -/
theorem IsWeakMQSSolution.modalWeakODE {T : ℝ} {J : ℝ → HL ΩC} {dtAccJ dtAs : ℝ → L2Vec3 ΩC}
    (hsol : IsWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T J dtAccJ dtAs) (n : ℕ) :
    let dtIn : ℝ → ℝ := fun t ↦ (etau n)⁻¹ * ⟪dtAccJ t, inclHL ΩC (emode n)⟫_ℝ
    HasWeakTimeDerivOn T (fun t ↦ mcoord (J t) n) dtIn ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        mcoord (J t) n + etau n * dtIn t = -⟪inclHL ΩC (emode n), dtAs t⟫_ℝ) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        modalResistance μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n * mcoord (J t) n +
          modalInductance μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n * dtIn t =
          -⟪inclHL ΩC (emode n), dtAs t⟫_ℝ) := by
  intro dtIn; rw [isWeakMQSSolution_iff] at hsol
  have hτn := (eddyTimeConst_pos μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n).ne'
  have hpair := (hsol.2.1.inner_right (inclHL ΩC (emode n))).const_smul (etau n)⁻¹
  have hfn_eq : ((etau n)⁻¹ • fun t ↦ ⟪Acc μ₀ ΩC hΩC (J t), inclHL ΩC (emode n)⟫_ℝ) =
      fun t ↦ mcoord (J t) n := funext fun t ↦ by
    change (etau n)⁻¹ * ⟪Acc μ₀ ΩC hΩC (J t), inclHL ΩC (emode n)⟫_ℝ = _
    rw [inner_Acc_eddyMode_eq_eddyTimeConst_mul_modalCoord, inv_mul_cancel_left₀ hτn]
  rw [hfn_eq] at hpair
  have hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      mcoord (J t) n + etau n * dtIn t = -⟪inclHL ΩC (emode n), dtAs t⟫_ℝ := by
    filter_upwards [hsol.2.2] with t ht
    have hlhs : ⟪inclHL ΩC (emode n), mulResistivity ΩC η hη.memLp (inclHL ΩC (J t))⟫_ℝ =
        mcoord (J t) n := by
      rw [← inner_projHL_right, ← projResistivityOp_apply, real_inner_comm, modalCoord_apply]
    have hmul : etau n * dtIn t = ⟪inclHL ΩC (emode n), dtAccJ t⟫_ℝ := by
      dsimp only [dtIn]; rw [mul_inv_cancel_left₀ hτn, real_inner_comm]
    linarith [ht (emode n)]
  refine ⟨hpair, hae, hae.mono fun _ ht ↦ ?_⟩
  rwa [modalResistance_eq_one, one_mul, modalInductance_eq_eddyTimeConst]
private lemma homogeneous_modalCoord_ae_eq_zero {T : ℝ} (hT : 0 < T) {J0 : ℝ → HL ΩC}
    {dtAccJ0 : ℝ → L2Vec3 ΩC}
    (hsol : IsHomogeneousWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T J0 dtAccJ0)
    (h0 : Tendsto (fun t ↦ projAcc μ₀ ΩC hΩC (J0 t)) (𝓝[Ioo 0 T] 0) (𝓝 0)) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), mcoord (J0 t) n = 0 := by
  have hτn := eddyTimeConst_pos μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n
  have hode := IsWeakMQSSolution.modalWeakODE hΩC_ne hη hμ₀ hsol n
  have hlp : MemLp (fun t ↦ mcoord (J0 t) n) 2 (volume.restrict (Ioo 0 T)) :=
    (((innerSL ℝ (emode n)).comp (projResistivityOp ΩC η hη.memLp)).comp_memLp' hsol.1).ae_eq
      (ae_of_all _ fun t ↦ by
        change ⟪emode n, projResistivityOp ΩC η hη.memLp (J0 t)⟫_ℝ = mcoord (J0 t) n
        rw [real_inner_comm, modalCoord_apply])
  have ht₀ := (Tendsto.inner h0 (tendsto_const_nhds (x := emode n))).const_mul (etau n)⁻¹
  rw [inner_zero_left (𝕜 := ℝ), mul_zero] at ht₀
  exact ae_eq_zero_of_scalar_weakODE hT hτn hlp hode.1
    (hode.2.1.mono fun _ ht ↦ by rwa [Pi.zero_apply, inner_zero_right (𝕜 := ℝ), neg_zero] at ht)
    (ht₀.congr fun _ ↦ by
      rw [inner_projAcc_eddyMode_eq_mul_modalCoord, inv_mul_cancel_left₀ hτn.ne'])
end ModalODE

/-- Any homogeneous weak MQS solution on $(0, T)$ whose compressed vector potential vanishes as
$t \to 0^+$ vanishes almost everywhere on $(0, T)$. -/
theorem homogeneous_weakMQSSolution_ae_eq_zero {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {ΩC : Opens Vec3}
    (hΩC : IsBounded (SetLike.coe ΩC)) {η : Vec3 → ℝ} (hη : IsAdmissibleResistivity ΩC η)
    {T : ℝ} (hT : 0 < T) {J0 : ℝ → HL ΩC} {dtAccJ0 : ℝ → L2Vec3 ΩC}
    (hsol : IsHomogeneousWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T J0 dtAccJ0)
    (h0 : Tendsto (fun t ↦ projAcc μ₀ ΩC hΩC (J0 t)) (𝓝[Ioo 0 T] 0) (𝓝 0)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), J0 t = 0 := by
  by_cases hΩC_ne : (SetLike.coe ΩC).Nonempty
  · filter_upwards [ae_all_iff.mpr (homogeneous_modalCoord_ae_eq_zero hΩC_ne hη hμ₀ hT hsol h0)]
      with _ ht using eq_zero_of_forall_inner_eddyMode_eq_zero μ₀ ΩC hΩC hΩC_ne η hη hμ₀ ht
  · refine ae_of_all _ fun t ↦ norm_eq_zero.mp ?_
    have hsq : ‖inclHL ΩC (J0 t)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ (hΩC_ne ⟨x, hx⟩).elim
    rw [← norm_inclHL_apply ΩC (J0 t)]; exact sq_eq_zero_iff.mp hsq
/-- Uniqueness almost everywhere on $(0, T)$ of weak MQS solutions that are right-continuous at
$t = 0$ and share the same initial eddy-current distribution. -/
theorem weakMQSSolution_unique_ae {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {ΩC : Opens Vec3}
    (hΩC : IsBounded (SetLike.coe ΩC)) {η : Vec3 → ℝ} (hη : IsAdmissibleResistivity ΩC η)
    {T : ℝ} (hT : 0 < T) {J₁ J₂ : ℝ → HL ΩC} {dtAccJ₁ dtAccJ₂ dtAs : ℝ → L2Vec3 ΩC}
    (h₁ : IsWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T J₁ dtAccJ₁ dtAs)
    (h₂ : IsWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T J₂ dtAccJ₂ dtAs)
    (hc₁ : ContinuousWithinAt J₁ (Ici 0) 0) (hc₂ : ContinuousWithinAt J₂ (Ici 0) 0)
    (hinit : J₁ 0 = J₂ 0) : J₁ =ᵐ[volume.restrict (Ioo 0 T)] J₂ := by
  have hdiff : Tendsto (fun t ↦ J₁ t - J₂ t) (𝓝[Ioo 0 T] 0) (𝓝 0) := by
    rw [← sub_eq_zero.mpr hinit]; exact (hc₁.sub hc₂).mono fun _ ht ↦ ht.1.le
  have hproj : Tendsto (fun t ↦ projAcc μ₀ ΩC hΩC ((J₁ - J₂) t)) (𝓝[Ioo 0 T] 0) (𝓝 0) := by
    have ht := ((projAcc μ₀ ΩC hΩC).continuous.tendsto 0).comp hdiff; rwa [map_zero] at ht
  filter_upwards [homogeneous_weakMQSSolution_ae_eq_zero hμ₀ hΩC hη hT (h₁.sub_isHomogeneous h₂)
    hproj] with _ ht using sub_eq_zero.mp ht

/-! ### Section 4: Source-Free Transient Response and Large-Time Asymptotics -/

section HilbertBasisSemigroup
private lemma continuous_range_sum {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (N : ℕ) {f : ℕ → ℝ → E} (hf : ∀ n, Continuous (f n)) :
    Continuous fun t ↦ ∑ n ∈ Finset.range N, f n t :=
  Nat.recOn N (by simpa using continuous_const) fun n ih ↦ by
    simp_rw [Finset.sum_range_succ]; exact ih.add (hf n)
private lemma hasDerivAt_range_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (f f' : ℕ → ℝ → E) {s : ℝ} (hf : ∀ n, HasDerivAt (f n) (f' n s) s) :
    HasDerivAt (fun r ↦ ∑ n ∈ Finset.range N, f n r) (∑ n ∈ Finset.range N, f' n s) s :=
  Nat.recOn N (by simpa using hasDerivAt_const s (0 : E)) fun n ih ↦ by
    simp_rw [Finset.sum_range_succ]; exact ih.add (hf n)
private lemma abs_exp_neg_div_le {τ : ℕ → ℝ} {τ₁ t : ℝ} (hτ : ∀ n, 0 < τ n)
    (hτ_le : ∀ n, τ n ≤ τ₁) (ht : 0 ≤ t) (n : ℕ) :
    |Real.exp (-t / τ n)| ≤ Real.exp (-t / τ₁) := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left ht (hτ n) (hτ_le n)
private lemma abs_neg_inv_mul_exp_le_two_div {τ : ℕ → ℝ} {t₀ s : ℝ} (hτ : ∀ n, 0 < τ n)
    (ht₀ : 0 < t₀) (hs : t₀ / 2 < s) (n : ℕ) : |-(τ n)⁻¹ * Real.exp (-s / τ n)| ≤ 2 / t₀ := by
  have hs_pos : 0 < s := by linarith
  rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (hτ n)), abs_of_pos (Real.exp_pos _)]
  have hprod : (τ n)⁻¹ * Real.exp (-s / τ n) ≤ s⁻¹ := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact (by rw [div_eq_mul_inv, inv_mul_cancel_left₀ hs_pos.ne'] : (τ n)⁻¹ = s⁻¹ * (s / τ n)) ▸
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (s / τ n)])
        (inv_nonneg.mpr hs_pos.le)
  exact hprod.trans (by rw [inv_eq_one_div, div_le_div_iff₀ hs_pos ht₀]; linarith)
private lemma abs_neg_inv_mul_exp_le_tau1 {τ : ℕ → ℝ} {τ₁ t : ℝ} (hτ : ∀ n, 0 < τ n)
    (hτ₁ : 0 < τ₁) (hτ_le : ∀ n, τ n ≤ τ₁) (ht : τ₁ ≤ t) (n : ℕ) :
    |-(τ n)⁻¹ * Real.exp (-t / τ n)| ≤ τ₁⁻¹ * Real.exp (-t / τ₁) := by
  have hδ : 0 ≤ (τ n)⁻¹ - τ₁⁻¹ := sub_nonneg.mpr (inv_anti₀ (hτ n) (hτ_le n))
  have hratio : τ₁ * (τ n)⁻¹ ≤ Real.exp (t * ((τ n)⁻¹ - τ₁⁻¹)) := calc
    τ₁ * (τ n)⁻¹ = 1 + τ₁ * ((τ n)⁻¹ - τ₁⁻¹) := by rw [mul_sub, mul_inv_cancel₀ hτ₁.ne']; ring
    _ ≤ 1 + t * ((τ n)⁻¹ - τ₁⁻¹) := add_le_add_right (mul_le_mul_of_nonneg_right ht hδ) 1
    _ ≤ Real.exp (t * ((τ n)⁻¹ - τ₁⁻¹)) := by
      linarith [Real.add_one_le_exp (t * ((τ n)⁻¹ - τ₁⁻¹))]
  rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (hτ n)), abs_of_pos (Real.exp_pos _)]
  calc (τ n)⁻¹ * Real.exp (-t / τ n)
      = τ₁⁻¹ * (τ₁ * (τ n)⁻¹) * Real.exp (-t / τ n) := by rw [inv_mul_cancel_left₀ hτ₁.ne']
    _ ≤ τ₁⁻¹ * Real.exp (t * ((τ n)⁻¹ - τ₁⁻¹)) * Real.exp (-t / τ n) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hτ₁.le)) (Real.exp_pos _).le
    _ = τ₁⁻¹ * Real.exp (-t / τ₁) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; rw [neg_div, neg_div]; ring
private lemma norm_mul_le_smul_lp (x : lp (fun _ : ℕ ↦ ℝ) 2) {m : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, |m n| ≤ B) (n : ℕ) : ‖x n * m n‖ ≤ ‖(B • x) n‖ := by
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_nonneg hB, mul_comm]; exact mul_le_mul_of_nonneg_right (hm n) (abs_nonneg _)
private def lpDiagMul (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, |m n| ≤ B) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ x n * m n, (lp.memℓp (B • x)).mono' (norm_mul_le_smul_lp x hB hm)⟩
private lemma norm_lpDiagMul_le (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, |m n| ≤ B) : ‖lpDiagMul x m hB hm‖ ≤ B * ‖x‖ := by
  have hle := lp.norm_mono (x := lpDiagMul x m hB hm) (y := B • x) two_ne_zero
    (norm_mul_le_smul_lp x hB hm)
  rwa [norm_smul, Real.norm_of_nonneg hB] at hle
private lemma lpDiagMul_sub_eq (x y z : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, |m n| ≤ B) (N : ℕ) (hy : ∀ k, y k = if k ∈ Finset.range N then x k * m k else 0)
    (hz : ∀ k, z k = if k ∈ Finset.range N then x k else 0) :
    lpDiagMul x m hB hm - y = lpDiagMul (x - z) m hB hm :=
  lp.ext (funext fun k ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply]; change x k * m k - y k = (x - z) k * m k
    rw [lp.coeFn_sub, Pi.sub_apply, hy k, hz k]; split_ifs <;> ring)
variable {ΩC : Opens Vec3}
private lemma hasSum_hilbertBasis_diagMul (b : HilbertBasis ℕ ℝ (HL ΩC)) (S : HL ΩC ≃L[ℝ] HL ΩC)
    (v : HL ΩC) (m : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hm : ∀ n, |m n| ≤ B) :
    HasSum (fun n ↦ (b.repr v n * m n) • S.symm (b n))
      (S.symm (b.repr.symm (lpDiagMul (b.repr v) m hB hm))) :=
  (S.symm.toContinuousLinearMap.hasSum
    (b.hasSum_repr_symm (lpDiagMul (b.repr v) m hB hm))).congr_fun
    fun n ↦ (S.symm.map_smul (b.repr v n * m n) (b n)).symm
private lemma norm_symm_lpDiagMul_le (b : HilbertBasis ℕ ℝ (HL ΩC)) (v : HL ΩC) (m : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ n, |m n| ≤ B) :
    ‖b.repr.symm (lpDiagMul (b.repr v) m hB hm)‖ ≤ B * ‖v‖ := by
  rw [LinearIsometryEquiv.norm_map, ← b.repr.norm_map v]; exact norm_lpDiagMul_le _ m hB hm
private lemma tendstoUniformlyOn_hilbertBasis_diagMul (b : HilbertBasis ℕ ℝ (HL ΩC))
    (S : HL ΩC ≃L[ℝ] HL ΩC) (v : HL ΩC) {U : Set ℝ} (m : ℝ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ t ∈ U, ∀ n, |m t n| ≤ B) :
    TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N, (b.repr v n * m t n) • S.symm (b n))
      (fun t ↦ ∑' n, (b.repr v n * m t n) • S.symm (b n)) atTop U := by
  let L : HL ΩC →L[ℝ] HL ΩC := S.symm.toContinuousLinearMap
  have hnorm_v : Tendsto (fun N ↦ ‖L‖ * (B * ‖v - ∑ n ∈ Finset.range N, b.repr v n • b n‖))
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using tendsto_const_nhds.mul
      (tendsto_const_nhds.mul (((tendsto_const_nhds (x := v)).sub
        (b.hasSum_repr v).tendsto_sum_nat).norm))
  rw [tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hnorm_v.eventually (gt_mem_nhds hε)] with N hN t ht
  have hmap_sum : (∑ n ∈ Finset.range N, (b.repr v n * m t n) • S.symm (b n)) =
      S.symm (∑ n ∈ Finset.range N, (b.repr v n * m t n) • b n) :=
    ((map_sum S.symm (fun n ↦ (b.repr v n * m t n) • b n) (Finset.range N)).trans
      (Finset.sum_congr rfl fun n _ ↦ S.symm.map_smul _ _)).symm
  have hdist : dist (∑' n, (b.repr v n * m t n) • S.symm (b n))
      (∑ n ∈ Finset.range N, (b.repr v n * m t n) • S.symm (b n)) =
      ‖L (b.repr.symm (lpDiagMul (b.repr v) (m t) hB (hm t ht)) -
        ∑ n ∈ Finset.range N, (b.repr v n * m t n) • b n)‖ :=
    (dist_eq_norm _ _).trans (congr_arg Norm.norm ((congr_arg₂ (· - ·)
      (hasSum_hilbertBasis_diagMul b S v (m t) hB (hm t ht)).tsum_eq hmap_sum).trans
      (S.symm.map_sub _ _).symm))
  have hrepr_sum (c : ℕ → ℝ) (k : ℕ) :
      b.repr (∑ n ∈ Finset.range N, c n • b n) k = if k ∈ Finset.range N then c k else 0 := by
    rw [b.repr_apply_apply, inner_sum]
    have hterm (n : ℕ) : ⟪b k, c n • b n⟫_ℝ = if k = n then c n else 0 := by
      rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k n]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_eq]
  let y := b.repr (∑ n ∈ Finset.range N, (b.repr v n * m t n) • b n)
  let z := b.repr (∑ n ∈ Finset.range N, b.repr v n • b n)
  have htail : ‖b.repr.symm (lpDiagMul (b.repr v) (m t) hB (hm t ht)) -
      ∑ n ∈ Finset.range N, (b.repr v n * m t n) • b n‖ ≤
      B * ‖v - ∑ n ∈ Finset.range N, b.repr v n • b n‖ := calc
    _ = ‖lpDiagMul (b.repr v - z) (m t) hB (hm t ht)‖ :=
      (b.repr.norm_map _).symm.trans (congr_arg Norm.norm ((b.repr.map_sub _ _).trans
        ((congr_arg (· - y) (b.repr.apply_symm_apply _)).trans (lpDiagMul_sub_eq (b.repr v) y z
          (m t) hB (hm t ht) N (hrepr_sum fun n ↦ b.repr v n * m t n) (hrepr_sum (b.repr v))))))
    _ ≤ B * ‖b.repr v - z‖ := norm_lpDiagMul_le (b.repr v - z) (m t) hB (hm t ht)
    _ = B * ‖v - ∑ n ∈ Finset.range N, b.repr v n • b n‖ := congr_arg (B * ·)
        ((congr_arg Norm.norm (b.repr.map_sub _ _).symm).trans (b.repr.norm_map _))
  rw [hdist]
  exact ((le_opNorm L _).trans (mul_le_mul_of_nonneg_left htail (norm_nonneg L))).trans_lt hN
private lemma continuousOn_hilbertBasis_diagMul (b : HilbertBasis ℕ ℝ (HL ΩC))
    (S : HL ΩC ≃L[ℝ] HL ΩC) (v : HL ΩC) {U : Set ℝ} (m : ℝ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ t ∈ U, ∀ n, |m t n| ≤ B) (hcont : ∀ n, Continuous fun t ↦ m t n) :
    ContinuousOn (fun t ↦ ∑' n, (b.repr v n * m t n) • S.symm (b n)) U :=
  (tendstoUniformlyOn_hilbertBasis_diagMul b S v m hB hm).continuousOn
    ((Filter.Eventually.of_forall fun N ↦ (continuous_range_sum N fun n ↦
      (continuous_const.mul (hcont n)).smul continuous_const).continuousOn).frequently)
private lemma hasDerivAt_exp_diagMul (b : HilbertBasis ℕ ℝ (HL ΩC)) (S : HL ΩC ≃L[ℝ] HL ΩC)
    (v : HL ΩC) {τ : ℕ → ℝ} {τ₁ t : ℝ} (hτ : ∀ n, 0 < τ n) (hτ_le : ∀ n, τ n ≤ τ₁) (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∑' n, (b.repr v n * Real.exp (-s / τ n)) • S.symm (b n))
      (∑' n, (b.repr v n * (-(τ n)⁻¹ * Real.exp (-t / τ n))) • S.symm (b n)) t := by
  have hunif := tendstoUniformlyOn_hilbertBasis_diagMul b S v (U := Ioi (t / 2))
    (fun s n ↦ -(τ n)⁻¹ * Real.exp (-s / τ n)) (by positivity)
    fun s hs n ↦ abs_neg_inv_mul_exp_le_two_div hτ ht hs n
  have hderiv_N : ∀ᶠ N in atTop, ∀ s ∈ Ioi (t / 2), HasDerivAt
      (fun r ↦ ∑ n ∈ Finset.range N, (b.repr v n * Real.exp (-r / τ n)) • S.symm (b n))
      (∑ n ∈ Finset.range N, (b.repr v n * (-(τ n)⁻¹ * Real.exp (-s / τ n))) • S.symm (b n)) s :=
    Filter.Eventually.of_forall fun N s _ ↦ hasDerivAt_range_sum N
      (fun n r ↦ (b.repr v n * Real.exp (-r / τ n)) • S.symm (b n))
      (fun n s ↦ (b.repr v n * (-(τ n)⁻¹ * Real.exp (-s / τ n))) • S.symm (b n)) fun n ↦ by
      have hd_lin : HasDerivAt (fun r ↦ -r / τ n) (-1 / τ n) s :=
        ((hasDerivAt_id' s).neg).div_const (τ n)
      have hd_sc : HasDerivAt (fun r ↦ b.repr v n * Real.exp (-r / τ n))
          (b.repr v n * (-(τ n)⁻¹ * Real.exp (-s / τ n))) s := by
        convert hd_lin.exp.const_mul (b.repr v n) using 1; ring
      exact hd_sc.smul_const (S.symm (b n))
  have hpt : ∀ s ∈ Ioi (t / 2), Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, (b.repr v n * Real.exp (-s / τ n)) • S.symm (b n)) atTop
      (𝓝 (∑' n, (b.repr v n * Real.exp (-s / τ n)) • S.symm (b n))) := fun s hs ↦ by
    have hsum := hasSum_hilbertBasis_diagMul b S v (fun n ↦ Real.exp (-s / τ n))
      (Real.exp_pos _).le (abs_exp_neg_div_le hτ hτ_le (by have : t / 2 < s := hs; linarith))
    rw [hsum.tsum_eq]; exact hsum.tendsto_sum_nat
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hunif hderiv_N hpt (half_lt_self ht)
end HilbertBasisSemigroup

section TransientResponse
variable (μ₀ : ℝ) (ΩC : Opens Vec3) (hΩC : IsBounded (SetLike.coe ΩC))
  (hΩC_ne : (SetLike.coe ΩC).Nonempty) (η : Vec3 → ℝ) (hη : IsAdmissibleResistivity ΩC η)
  (hμ₀ : 0 < μ₀)
local notation "emode" => eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "etau" => eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "ebasis" => reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "rSqrt" => projResistivitySqrtEquiv ΩC η hη
local notation "mcoord" => modalCoord μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "resOp" => projResistivityOp ΩC η hη.memLp
local notation "tau_one" => tau1 μ₀ ΩC hΩC η hη
local notation "etau_pos" => eddyTimeConst_pos μ₀ ΩC hΩC hΩC_ne η hη hμ₀
/-- Initial-condition modal coefficient $c_m$ for the source-free transient response. -/
def transientCoeff (u₀ : HL ΩC) (m : ℕ) : ℝ :=
  ⟪resOp u₀, emode m⟫_ℝ / ⟪resOp (emode m), emode m⟫_ℝ
theorem transientCoeff_def (u₀ : HL ΩC) : transientCoeff μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ =
    fun m ↦ ⟪resOp u₀, emode m⟫_ℝ / ⟪resOp (emode m), emode m⟫_ℝ := by rfl
@[simp, grind =] theorem transientCoeff_eq_modalCoord (u₀ : HL ΩC) (m : ℕ) :
    transientCoeff μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ m = mcoord u₀ m := by
  rw [transientCoeff, inner_projResistivityOp_eddyMode, modalCoord_apply]; simp
/-- Source-free transient response $\sum_{n=0}^\infty c_n e^{-t/\tau_n}\mathbf{j}_n$. -/
def transientResponse (u₀ : HL ΩC) (t : ℝ) : HL ΩC :=
  ∑' n : ℕ, (mcoord u₀ n * Real.exp (-t / etau n)) • emode n
local notation "trResp" => transientResponse μ₀ ΩC hΩC hΩC_ne η hη hμ₀
theorem transientResponse_def (u₀ : HL ΩC) :
    trResp u₀ = fun t ↦ ∑' n : ℕ, (mcoord u₀ n * Real.exp (-t / etau n)) • emode n := by rfl
theorem transientResponse_apply (u₀ : HL ΩC) (t : ℝ) :
    trResp u₀ t = ∑' n : ℕ, (mcoord u₀ n * Real.exp (-t / etau n)) • emode n := by rfl
/-- Time derivative series of `transientResponse` for $t > 0$. -/
def transientResponseDeriv (u₀ : HL ΩC) (t : ℝ) : HL ΩC :=
  ∑' n : ℕ, (-mcoord u₀ n / etau n * Real.exp (-t / etau n)) • emode n
local notation "trDeriv" => transientResponseDeriv μ₀ ΩC hΩC hΩC_ne η hη hμ₀
theorem transientResponseDeriv_def (u₀ : HL ΩC) :
    trDeriv u₀ = fun t ↦
      ∑' n : ℕ, (-mcoord u₀ n / etau n * Real.exp (-t / etau n)) • emode n := by rfl
theorem transientResponseDeriv_apply (u₀ : HL ΩC) (t : ℝ) :
    trDeriv u₀ t =
      ∑' n : ℕ, (-mcoord u₀ n / etau n * Real.exp (-t / etau n)) • emode n := by rfl
local notation "trResp_apply" => transientResponse_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "trDeriv_apply" => transientResponseDeriv_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀

section TransientHelpers
variable {μ₀ ΩC hΩC hΩC_ne η hη hμ₀}
private lemma eddyTimeConst_le_tau1 (n : ℕ) : etau n ≤ tau_one :=
  eddyTimeConst_zero_eq_tau1 μ₀ ΩC hΩC hΩC_ne η hη hμ₀ ▸
    antitone_eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ (Nat.zero_le n)
private lemma transientResponse_term_eq (u₀ : HL ΩC) (t : ℝ) (n : ℕ) :
    (mcoord u₀ n * Real.exp (-t / etau n)) • emode n =
      ((ebasis).repr (rSqrt u₀) n * Real.exp (-t / etau n)) • (rSqrt).symm (ebasis n) :=
  congr_arg₂ (· • ·) (congr_arg (· * _) (modalCoord_eq_repr μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ n))
    (eddyMode_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)
private lemma transientResponseDeriv_term_eq (u₀ : HL ΩC) (t : ℝ) (n : ℕ) :
    (-mcoord u₀ n / etau n * Real.exp (-t / etau n)) • emode n =
      ((ebasis).repr (rSqrt u₀) n * (-(etau n)⁻¹ * Real.exp (-t / etau n))) •
        (rSqrt).symm (ebasis n) :=
  congr_arg₂ (· • ·) (by rw [modalCoord_eq_repr μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ n]; ring)
    (eddyMode_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)
private lemma norm_eddyMode_diagMul_le (u₀ : HL ΩC) {m : ℕ → ℝ} {B η₀ : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, |m n| ≤ B) (hη₀_pos : 0 < η₀)
    (hη₀ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), η₀ ≤ η x) (f : ℕ → HL ΩC)
    (hf : ∀ n, f n = ((ebasis).repr (rSqrt u₀) n * m n) • (rSqrt).symm (ebasis n)) :
    ‖∑' n, f n‖ ≤ (B * ‖rSqrt u₀‖) / Real.sqrt η₀ := by
  let w := (ebasis).repr.symm (lpDiagMul ((ebasis).repr (rSqrt u₀)) m hB hm)
  have hsq : η₀ * ‖(rSqrt).symm w‖ ^ 2 ≤ ‖w‖ ^ 2 := calc
    η₀ * ‖(rSqrt).symm w‖ ^ 2 ≤ ⟪resOp ((rSqrt).symm w), (rSqrt).symm w⟫_ℝ :=
      le_inner_projResistivityOp_self hη.memLp hη₀ _
    _ = ‖rSqrt ((rSqrt).symm w)‖ ^ 2 := (norm_projResistivitySqrtEquiv_sq ΩC η hη _).symm
    _ = ‖w‖ ^ 2 := by rw [ContinuousLinearEquiv.apply_symm_apply]
  have hsymm : ‖(rSqrt).symm w‖ ≤ ‖w‖ / Real.sqrt η₀ := (le_div_iff₀ (Real.sqrt_pos.mpr
    hη₀_pos)).mpr ((sq_le_sq₀ (by positivity) (norm_nonneg w)).mp
      (by rwa [mul_pow, Real.sq_sqrt hη₀_pos.le, mul_comm]))
  rw [congr_arg Norm.norm ((hasSum_hilbertBasis_diagMul ebasis rSqrt (rSqrt u₀) m hB hm).congr_fun
    hf).tsum_eq]
  exact hsymm.trans (div_le_div_of_nonneg_right
    (norm_symm_lpDiagMul_le ebasis (rSqrt u₀) m hB hm) (Real.sqrt_nonneg η₀))
private lemma hasSum_transientResponseDeriv (u₀ : HL ΩC) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ (-mcoord u₀ n / etau n * Real.exp (-t / etau n)) • emode n)
      (trDeriv u₀ t) := by
  have hsum := (hasSum_hilbertBasis_diagMul ebasis rSqrt (rSqrt u₀) _ (by positivity)
    (abs_neg_inv_mul_exp_le_two_div etau_pos ht (half_lt_self ht))).congr_fun
      (transientResponseDeriv_term_eq u₀ t)
  exact ((trDeriv_apply u₀ t).trans hsum.tsum_eq).symm ▸ hsum
private lemma continuousOn_transientResponseDeriv (u₀ : HL ΩC) :
    ContinuousOn (trDeriv u₀) (Ioi 0) := by
  have hc : ContinuousOn (fun s ↦ ∑' n, ((ebasis).repr (rSqrt u₀) n *
      (-(etau n)⁻¹ * Real.exp (-s / etau n))) • (rSqrt).symm (ebasis n)) (Ioi 0) :=
    fun t (ht : 0 < t) ↦ (((continuousOn_hilbertBasis_diagMul ebasis rSqrt (rSqrt u₀)
      (U := Ioi (t / 2)) _ (by positivity) (fun _ hs n ↦ abs_neg_inv_mul_exp_le_two_div etau_pos ht
        hs n) fun n ↦ continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.neg.div_const (etau n)))) t (half_lt_self ht)).continuousAt
      (isOpen_Ioi.mem_nhds (half_lt_self ht))).continuousWithinAt
  exact hc.congr fun t _ ↦
    (trDeriv_apply u₀ t).trans (tsum_congr (transientResponseDeriv_term_eq u₀ t))
end TransientHelpers

/-- Unconditional norm convergence of the `transientResponse` modal series for $t \ge 0$. -/
theorem hasSum_transientResponse (u₀ : HL ΩC) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n ↦ (mcoord u₀ n * Real.exp (-t / etau n)) • emode n) (trResp u₀ t) := by
  have hsum := (hasSum_hilbertBasis_diagMul ebasis rSqrt (rSqrt u₀) _ (Real.exp_pos _).le
    (abs_exp_neg_div_le etau_pos eddyTimeConst_le_tau1 ht)).congr_fun
      (transientResponse_term_eq u₀ t)
  exact ((trResp_apply u₀ t).trans hsum.tsum_eq).symm ▸ hsum
/-- At $t = 0$, the source-free transient response equals the prescribed initial discrepancy. -/
@[simp] theorem transientResponse_zero (u₀ : HL ΩC) : trResp u₀ 0 = u₀ :=
  (trResp_apply u₀ 0).trans ((tsum_congr fun n ↦ congr_arg (· • _)
    (by rw [neg_zero, zero_div, Real.exp_zero, mul_one, modalCoord_apply])).trans
      (hasSum_eddyMode_expansion μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀).tsum_eq)
/-- Continuity of the source-free transient response on $[0, \infty)$. -/
theorem continuousOn_transientResponse (u₀ : HL ΩC) : ContinuousOn (trResp u₀) (Ici 0) :=
  (continuousOn_hilbertBasis_diagMul ebasis rSqrt (rSqrt u₀) _ zero_le_one
    (fun _ (ht : 0 ≤ _) n ↦ (abs_exp_neg_div_le etau_pos eddyTimeConst_le_tau1 ht n).trans
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
        (tau1_nonneg μ₀ ΩC hΩC η hη))))
    fun n ↦ Real.continuous_exp.comp (continuous_id.neg.div_const (etau n))).congr fun t _ ↦
    (trResp_apply u₀ t).trans (tsum_congr (transientResponse_term_eq u₀ t))
/-- Explicit exponential $H_L(\Omega_C)$ norm bound on `transientResponse` for $t \ge 0$. -/
theorem norm_transientResponse_le (u₀ : HL ΩC) {η₀ : ℝ} (hη₀_pos : 0 < η₀)
    (hη₀ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), η₀ ≤ η x) {t : ℝ} (ht : 0 ≤ t) :
    ‖trResp u₀ t‖ ≤
      Real.sqrt ((eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal / η₀) * ‖u₀‖ *
        Real.exp (-t / tau_one) := by
  let etaSup : ℝ := (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal
  have hB : 0 ≤ Real.exp (-t / tau_one) := (Real.exp_pos _).le
  have hsu : ‖rSqrt u₀‖ ≤ Real.sqrt etaSup * ‖u₀‖ := by
    have hsq : ‖rSqrt u₀‖ ^ 2 ≤ etaSup * ‖u₀‖ ^ 2 := by
      rw [norm_projResistivitySqrtEquiv_sq]
      calc ⟪resOp u₀, u₀⟫_ℝ ≤ (‖resOp‖ * ‖u₀‖) * ‖u₀‖ := (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _))
        _ ≤ (etaSup * ‖u₀‖) * ‖u₀‖ := by gcongr; exact norm_projResistivityOp_le ΩC η hη.memLp
        _ = etaSup * ‖u₀‖ ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg])
  rw [congr_arg Norm.norm (trResp_apply u₀ t)]
  refine ((norm_eddyMode_diagMul_le u₀ hB (abs_exp_neg_div_le etau_pos eddyTimeConst_le_tau1 ht)
    hη₀_pos hη₀ _ (transientResponse_term_eq u₀ t)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsu hB) (Real.sqrt_nonneg η₀))).trans_eq ?_
  rw [Real.sqrt_div ENNReal.toReal_nonneg]; dsimp only [etaSup]; ring
/-- Large-time asymptotic decay of `transientResponse` at rate $\mathcal{O}(e^{-t / \tau_1})$. -/
theorem transientResponse_isBigO_exp (u₀ : HL ΩC) :
    (fun t ↦ trResp u₀ t) =O[atTop] fun t ↦ Real.exp (-t / tau_one) := by
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  let etaSup : ℝ := (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal
  refine IsBigO.of_bound (Real.sqrt (etaSup / η₀) * ‖u₀‖) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact norm_transientResponse_le μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ hη₀_pos hη₀_ae ht
/-- Classical time differentiability of `transientResponse` on $(0, \infty)$. -/
theorem hasDerivAt_transientResponse (u₀ : HL ΩC) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (trResp u₀) (trDeriv u₀ t) t := by
  have hd := hasDerivAt_exp_diagMul ebasis rSqrt (rSqrt u₀) etau_pos eddyTimeConst_le_tau1 ht
  have hval := (tsum_congr fun n ↦
    (transientResponseDeriv_term_eq u₀ t n).symm).trans (trDeriv_apply u₀ t).symm
  exact (hval ▸ hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    (trResp_apply u₀ s).trans (tsum_congr (transientResponse_term_eq u₀ s)))
/-- Large-time decay of `transientResponseDeriv` at rate $\mathcal{O}(e^{-t/\tau_1})$. -/
theorem transientResponseDeriv_isBigO_exp (u₀ : HL ΩC) :
    (fun t ↦ trDeriv u₀ t) =O[atTop] fun t ↦ Real.exp (-t / tau_one) := by
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  have hτ₁ : 0 < tau_one := tau1_pos hμ₀ ΩC hΩC hΩC_ne η hη
  refine IsBigO.of_bound (‖rSqrt u₀‖ / (Real.sqrt η₀ * tau_one)) ?_
  filter_upwards [eventually_ge_atTop tau_one] with t ht
  rw [congr_arg Norm.norm (trDeriv_apply u₀ t), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (norm_eddyMode_diagMul_le u₀ (mul_nonneg (inv_nonneg.mpr hτ₁.le) (Real.exp_pos _).le)
    (abs_neg_inv_mul_exp_le_tau1 etau_pos hτ₁ eddyTimeConst_le_tau1 ht) hη₀_pos hη₀_ae _
    (transientResponseDeriv_term_eq u₀ t)).trans_eq (by ring)
private lemma projAcc_transientResponseDeriv {u₀ : HL ΩC} {t : ℝ} (ht : 0 < t) :
    projAcc μ₀ ΩC hΩC (trDeriv u₀ t) = -resOp (trResp u₀ t) := by
  refine ((projAcc μ₀ ΩC hΩC).hasSum (hasSum_transientResponseDeriv u₀ ht)).unique
    ((ContinuousLinearMap.hasSum resOp
      (hasSum_transientResponse μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ ht.le)).neg.congr_fun
      fun n ↦ ?_)
  have hτn := (etau_pos n).ne'
  exact ((projAcc μ₀ ΩC hΩC).map_smul _ _).trans
    ((congr_arg (_ • ·) (projAcc_eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)).trans
      ((smul_smul _ _ _).trans ((congr_arg (· • _) (by field_simp [hτn])).trans
        ((neg_smul _ _).trans
          (congr_arg Neg.neg (ContinuousLinearMap.map_smul resOp _ _).symm)))))
/-- For every initial state $u_0 \in H_L(\Omega_C)$, `transientResponse` is a genuine weak
solution of the homogeneous MQS system on $(0, T)$. -/
theorem isHomogeneousWeakMQSSolution_transientResponse (u₀ : HL ΩC) (T : ℝ) :
    IsHomogeneousWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T (trResp u₀)
      (fun t ↦ Acc μ₀ ΩC hΩC (trDeriv u₀ t)) := by
  rw [isHomogeneousWeakMQSSolution_iff, isWeakMQSSolution_iff_proj]
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  let etaSup : ℝ := (eLpNorm η ⊤ (volume.restrict (SetLike.coe ΩC))).toReal
  have hcont : ContinuousOn (trResp u₀) (Ioo 0 T) :=
    (continuousOn_transientResponse μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀).mono fun _ (ht : _ ∈ Ioo 0 T) ↦
      ht.1.le
  have hmemLp : MemLp (trResp u₀) 2 (volume.restrict (Ioo 0 T)) := by
    refine MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Ioo)
      (Real.sqrt (etaSup / η₀) * ‖u₀‖) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact (norm_transientResponse_le μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ hη₀_pos hη₀_ae ht.1.le).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) (tau1_nonneg μ₀ ΩC hΩC η hη))))
  have hwtd : HasWeakTimeDerivOn T (trResp u₀) (trDeriv u₀) := hasWeakTimeDerivOn_of_hasDerivAt
    (((continuousOn_transientResponseDeriv u₀).mono fun _ (ht : _ ∈ Ioo 0 T) ↦
      ht.1).locallyIntegrableOn isOpen_Ioo.measurableSet)
    fun _ ht ↦ hasDerivAt_transientResponse μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ ht.1
  refine ⟨hmemLp, hwtd.clm_comp (Acc μ₀ ΩC hΩC), ?_⟩
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  exact (congr_arg (resOp _ + ·) ((projAcc_apply μ₀ ΩC hΩC _).symm.trans
    (projAcc_transientResponseDeriv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ ht.1))).trans
    ((add_neg_cancel _).trans (neg_eq_zero.mpr ((projHL ΩC).map_zero)).symm)
/-- Decomposition of any weak MQS solution into the transient modal series plus a forced response
solving the same inhomogeneous MQS equation. -/
theorem weakMQSSolution_ae_eq_transientResponse_add_forced {T : ℝ} (hT : 0 < T)
    {J JF : ℝ → HL ΩC} {dtAccJ dtAccJF dtAs : ℝ → L2Vec3 ΩC}
    (hJ : IsWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T J dtAccJ dtAs)
    (hJF : IsWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T JF dtAccJF dtAs)
    (hcJ : ContinuousWithinAt J (Ici 0) 0) (hcJF : ContinuousWithinAt JF (Ici 0) 0) :
    J =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ trResp (J 0 - JF 0) t + JF t :=
  (weakMQSSolution_unique_ae hμ₀ hΩC hη hT (hJ.sub_isHomogeneous hJF)
    (isHomogeneousWeakMQSSolution_transientResponse μ₀ ΩC hΩC hΩC_ne η hη hμ₀ (J 0 - JF 0) T)
    (hcJ.sub hcJF) (continuousOn_transientResponse μ₀ ΩC hΩC hΩC_ne η hη hμ₀ (J 0 - JF 0) 0
      (le_rfl : (0 : ℝ) ≤ 0))
    (transientResponse_zero μ₀ ΩC hΩC hΩC_ne η hη hμ₀ (J 0 - JF 0)).symm).mono
    fun _ ht ↦ eq_add_of_sub_eq ht
end TransientResponse

end Papers.arxiv_2505_08959
end
