module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaj T. Mücke, Benjamin Sanderse,
   "Physics-aware generative models for turbulent fluid flows through energy-consistent
   stochastic interpolants", arXiv:2504.05852 (v1), https://arxiv.org/abs/2504.05852. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2504_05852.EnergyConsistency

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smoothness and Armijo Gradient / Newton Backtracking Optimization for Algorithm 2

Formalizes the differentiability, Armijo backtracking line-search descent, steepest-descent and
positive-definite damped-Newton direction guarantees, and non-vacuity witness for Algorithm 2
(`sections/methodology.tex`, lines 92–104) and batched Newton backtracking
(`sections/implementation.tex`, line 36) of Nikolaj T. Mücke and Benjamin Sanderse
(`arXiv:2504.05852v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05852

open Filter InnerProductSpace Matrix
open scoped Topology

section ScheduleOptimization

variable {d : ℕ}

/-- Extract the `α`-Fourier coefficients from a Euclidean parameter vector in `ℝ^(Nα + Nβ)`. -/
@[nolint defsWithUnderscore]
def splitAlpha (Nα Nβ : ℕ) (p : EuclideanSpace ℝ (Fin (Nα + Nβ))) : Fin Nα → ℝ :=
  fun i ↦ p.ofLp (Fin.castAdd Nβ i)

/-- Extract the `β`-Fourier coefficients from a Euclidean parameter vector in `ℝ^(Nα + Nβ)`. -/
@[nolint defsWithUnderscore]
def splitBeta (Nα Nβ : ℕ) (p : EuclideanSpace ℝ (Fin (Nα + Nβ))) : Fin Nβ → ℝ :=
  fun j ↦ p.ofLp (Fin.natAdd Nα j)

/-- Pack `(cα, cβ)` into a Euclidean parameter vector in `EuclideanSpace ℝ (Fin (Nα + Nβ))`. -/
@[nolint defsWithUnderscore]
def joinFourierParams {Nα Nβ : ℕ} (cα : Fin Nα → ℝ) (cβ : Fin Nβ → ℝ) :
    EuclideanSpace ℝ (Fin (Nα + Nβ)) :=
  WithLp.toLp 2 (Fin.addCases cα cβ)

theorem splitAlpha_def (Nα Nβ : ℕ) (p : EuclideanSpace ℝ (Fin (Nα + Nβ))) :
    splitAlpha Nα Nβ p = fun i ↦ p.ofLp (Fin.castAdd Nβ i) := by rfl

theorem splitBeta_def (Nα Nβ : ℕ) (p : EuclideanSpace ℝ (Fin (Nα + Nβ))) :
    splitBeta Nα Nβ p = fun j ↦ p.ofLp (Fin.natAdd Nα j) := by rfl

theorem joinFourierParams_def {Nα Nβ : ℕ} (cα : Fin Nα → ℝ) (cβ : Fin Nβ → ℝ) :
    joinFourierParams cα cβ = WithLp.toLp 2 (Fin.addCases cα cβ) := by rfl

@[simp] theorem splitAlpha_joinFourierParams {Nα Nβ : ℕ} (cα : Fin Nα → ℝ) (cβ : Fin Nβ → ℝ) :
    splitAlpha Nα Nβ (joinFourierParams cα cβ) = cα := by
  ext i; simp [splitAlpha, joinFourierParams]

@[simp] theorem splitBeta_joinFourierParams {Nα Nβ : ℕ} (cα : Fin Nα → ℝ) (cβ : Fin Nβ → ℝ) :
    splitBeta Nα Nβ (joinFourierParams cα cβ) = cβ := by
  ext j; simp [splitBeta, joinFourierParams]

private lemma contDiff_splitAlpha_coord (Nα Nβ : ℕ) (i : Fin Nα) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin (Nα + Nβ)) ↦ splitAlpha Nα Nβ p i) :=
  ((EuclideanSpace.proj (Fin.castAdd Nβ i) :
    EuclideanSpace ℝ (Fin (Nα + Nβ)) →L[ℝ] ℝ)).contDiff

private lemma contDiff_splitBeta_coord (Nα Nβ : ℕ) (j : Fin Nβ) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin (Nα + Nβ)) ↦ splitBeta Nα Nβ p j) :=
  ((EuclideanSpace.proj (Fin.natAdd Nα j) :
    EuclideanSpace ℝ (Fin (Nα + Nβ)) →L[ℝ] ℝ)).contDiff

/-- Smoothness (`C^∞`) of `empiricalInterpolantObjective` with respect to `(cα, cβ)` in
`EuclideanSpace ℝ (Fin (Nα + Nβ))`. -/
theorem contDiff_empiricalInterpolantObjective {Nτ Ns : ℕ} (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ)
    (τs : Fin Nτ → ℝ) (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin (Nα + Nβ)) ↦
      empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
        (splitAlpha Nα Nβ p, splitBeta Nα Nβ p)) := by
  simp_rw [empiricalInterpolantObjective_def, empiricalInterpolantLoss_def]
  have hα : ∀ τ, ContDiff ℝ ⊤ (fun p ↦ fourierAlpha Nα (splitAlpha Nα Nβ p) τ) := fun τ ↦ by
    simp_rw [fourierAlpha_def]
    exact contDiff_const.add <| ContDiff.sum fun i _ ↦
      (contDiff_splitAlpha_coord Nα Nβ i).mul contDiff_const
  have hα' : ∀ τ, ContDiff ℝ ⊤ (fun p ↦ fourierAlphaDeriv Nα (splitAlpha Nα Nβ p) τ) :=
    fun τ ↦ by
      simp_rw [fourierAlphaDeriv_def]
      exact contDiff_const.add <| ContDiff.sum fun i _ ↦
        ((contDiff_splitAlpha_coord Nα Nβ i).mul contDiff_const).mul contDiff_const
  have hβ : ∀ τ, ContDiff ℝ ⊤ (fun p ↦ fourierBeta Nβ (splitBeta Nα Nβ p) τ) := fun τ ↦ by
    simp_rw [fourierBeta_def]
    exact contDiff_const.add <| ContDiff.sum fun j _ ↦
      (contDiff_splitBeta_coord Nα Nβ j).mul contDiff_const
  have hβ' : ∀ τ, ContDiff ℝ ⊤ (fun p ↦ fourierBetaDeriv Nβ (splitBeta Nα Nβ p) τ) :=
    fun τ ↦ by
      simp_rw [fourierBetaDeriv_def]
      exact contDiff_const.add <| ContDiff.sum fun j _ ↦
        ((contDiff_splitBeta_coord Nα Nβ j).mul contDiff_const).mul contDiff_const
  have hker : ∀ τ x₀ x₁, ContDiff ℝ ⊤ (fun p ↦ energyRateKernel d
      (fourierAlpha Nα (splitAlpha Nα Nβ p)) (fourierAlphaDeriv Nα (splitAlpha Nα Nβ p))
      (fourierBeta Nβ (splitBeta Nα Nβ p)) (fourierBetaDeriv Nβ (splitBeta Nα Nβ p))
      γ γ' τ x₀ x₁) := fun τ x₀ x₁ ↦ by
    simp_rw [energyRateKernel_apply]
    fun_prop (disch := exact hα τ <|> exact hα' τ <|> exact hβ τ <|> exact hβ')
  have hE : ContDiff ℝ ⊤ (fun p ↦ empiricalEnergyConsistencyLoss
      (fourierAlpha Nα (splitAlpha Nα Nβ p)) (fourierAlphaDeriv Nα (splitAlpha Nα Nβ p))
      (fourierBeta Nβ (splitBeta Nα Nβ p)) (fourierBetaDeriv Nβ (splitBeta Nα Nβ p))
      γ γ' τs x₀s x₁s k) := by
    simp_rw [empiricalEnergyConsistencyLoss_def]
    refine contDiff_const.mul <| ContDiff.sum fun i _ ↦ (contDiff_const.mul <|
      ContDiff.sum fun j _ ↦ (hker (τs i) (x₀s j) (x₁s j)).sub contDiff_const).pow 2
  have hT : ContDiff ℝ ⊤ (fun p ↦ empiricalTransportLoss
      (fourierAlphaDeriv Nα (splitAlpha Nα Nβ p))
      (fourierBetaDeriv Nβ (splitBeta Nα Nβ p)) γ' τs x₀s x₁s ws) := by
    simp_rw [empiricalTransportLoss_def]
    refine contDiff_const.mul <| ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    have hv : ContDiff ℝ ⊤ (fun p ↦
        fourierAlphaDeriv Nα (splitAlpha Nα Nβ p) (τs i) • x₀s j +
          fourierBetaDeriv Nβ (splitBeta Nα Nβ p) (τs i) • x₁s j + γ' (τs i) • ws i) :=
      (((hα' (τs i)).smul contDiff_const).add ((hβ' (τs i)).smul contDiff_const)).add
        contDiff_const
    have hnorm :
        (fun p : EuclideanSpace ℝ (Fin (Nα + Nβ)) ↦
          ‖fourierAlphaDeriv Nα (splitAlpha Nα Nβ p) (τs i) • x₀s j +
              fourierBetaDeriv Nβ (splitBeta Nα Nβ p) (τs i) • x₁s j + γ' (τs i) • ws i‖ ^ 2) =
        fun p ↦ ∑ r : Fin d, (EuclideanSpace.proj r
          (fourierAlphaDeriv Nα (splitAlpha Nα Nβ p) (τs i) • x₀s j +
            fourierBetaDeriv Nβ (splitBeta Nα Nβ p) (τs i) • x₁s j + γ' (τs i) • ws i)) ^ 2 := by
      ext p
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact ContDiff.sum fun r _ ↦ ((EuclideanSpace.proj r).contDiff.comp hv).pow 2
  exact hE.add hT

/-- **Armijo backtracking existence**: for any differentiable objective `L : E → ℝ` and any
descent direction `dir` satisfying `(fderiv ℝ L p) dir < 0` (such as steepest descent `-∇L` or
positive-definite Newton `-H⁻¹ ∇L` in `sections/implementation.tex`, line 36), a finite
backtracking step `η = α₀ * β_bt ^ m` satisfies the Armijo sufficient-decrease condition. -/
theorem exists_armijo_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p dir : E} (hL : DifferentiableAt ℝ L p) (hdir : (fderiv ℝ L p) dir < 0)
    {c₁ α₀ β_bt : ℝ} (hc₁ : c₁ < 1) (hα₀ : 0 < α₀) (hβ0 : 0 < β_bt) (hβ1 : β_bt < 1) :
    ∃ m : ℕ, L (p + (α₀ * β_bt ^ m) • dir) ≤
      L p + c₁ * (α₀ * β_bt ^ m) * (fderiv ℝ L p) dir := by
  have hcurve : HasDerivAt (fun η : ℝ ↦ L (p + η • dir)) ((fderiv ℝ L p) dir) 0 := by
    have hs : HasDerivAt (fun η : ℝ ↦ p + η • dir) dir 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add p
    have hLp : HasFDerivAt L (fderiv ℝ L p) (p + (0 : ℝ) • dir) := by
      simpa [zero_smul, add_zero] using hL.hasFDerivAt
    exact hLp.comp_hasDerivAt 0 hs
  have htend := hcurve.tendsto_slope_zero_right
  have hlim : (fderiv ℝ L p) dir < c₁ * (fderiv ℝ L p) dir := by nlinarith
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend
    (c₁ * (fderiv ℝ L p) dir - (fderiv ℝ L p) dir) (sub_pos.mpr hlim)
  have hpow : Tendsto (fun m : ℕ ↦ α₀ * β_bt ^ m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)
  obtain ⟨m, hm⟩ := (hpow.eventually (Metric.ball_mem_nhds 0 hδ)).exists
  refine ⟨m, ?_⟩
  set η : ℝ := α₀ * β_bt ^ m
  have hηpos : 0 < η := mul_pos hα₀ (pow_pos hβ0 m)
  have hmem : η ∈ Set.Ioi (0 : ℝ) := hηpos
  have hdist : dist (η⁻¹ * (L (p + η • dir) - L p)) ((fderiv ℝ L p) dir) <
      c₁ * (fderiv ℝ L p) dir - (fderiv ℝ L p) dir := by
    simpa [slope_def_field, η, zero_smul, add_zero] using hball hmem hm
  have hle : η⁻¹ * (L (p + η • dir) - L p) ≤ c₁ * (fderiv ℝ L p) dir := by
    have := (abs_lt.mp (Real.dist_eq _ _ ▸ hdist)).2
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle hηpos.le
  rw [mul_inv_cancel_left₀ hηpos.ne'] at hmul
  linarith

/-- One step of a general `C¹` descent-direction optimizer with Armijo backtracking line search
(covering steepest gradient descent and damped Newton updates). -/
@[nolint defsWithUnderscore]
def armijoDescentStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (dir : (E → ℝ) → E → E) (c₁ α₀ β_bt : ℝ) (p : E) : E := by
  classical
  exact if h : DifferentiableAt ℝ L p ∧ (fderiv ℝ L p) (dir L p) < 0 ∧
      c₁ < 1 ∧ 0 < α₀ ∧ 0 < β_bt ∧ β_bt < 1 then
    let m := Nat.find (exists_armijo_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
    p + (α₀ * β_bt ^ m) • dir L p
  else p

theorem armijoDescentStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (dir : (E → ℝ) → E → E) (c₁ α₀ β_bt : ℝ) (p : E) :
    armijoDescentStep L dir c₁ α₀ β_bt p = by
      classical
      exact if h : DifferentiableAt ℝ L p ∧ (fderiv ℝ L p) (dir L p) < 0 ∧
          c₁ < 1 ∧ 0 < α₀ ∧ 0 < β_bt ∧ β_bt < 1 then
        let m := Nat.find (exists_armijo_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
        p + (α₀ * β_bt ^ m) • dir L p
      else p := by rfl

/-- Every `armijoDescentStep` never increases the objective `L` when `0 ≤ c₁`. -/
theorem armijoDescentStep_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (dir : (E → ℝ) → E → E) {c₁ α₀ β_bt : ℝ} (hc₁0 : 0 ≤ c₁) (p : E) :
    L (armijoDescentStep L dir c₁ α₀ β_bt p) ≤ L p := by
  classical
  unfold armijoDescentStep
  split_ifs with h
  · have hspec := Nat.find_spec
      (exists_armijo_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
    have hη : 0 ≤ α₀ * β_bt ^
        Nat.find (exists_armijo_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) :=
      mul_nonneg h.2.2.2.1.le (pow_nonneg h.2.2.2.2.1.le _)
    have hprod : c₁ * (α₀ * β_bt ^
        Nat.find (exists_armijo_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)) *
        (fderiv ℝ L p) (dir L p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁0 hη) h.2.1.le
    linarith
  · exact le_rfl

/-- Strict objective decrease for `armijoDescentStep` whenever `0 < c₁ < 1` and `dir` is a
strict descent direction (`(fderiv ℝ L p) (dir L p) < 0`). -/
theorem armijoDescentStep_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {dir : (E → ℝ) → E → E} {p : E} (hL : DifferentiableAt ℝ L p)
    (hdir : (fderiv ℝ L p) (dir L p) < 0) {c₁ α₀ β_bt : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    (hα₀ : 0 < α₀) (hβ0 : 0 < β_bt) (hβ1 : β_bt < 1) :
    L (armijoDescentStep L dir c₁ α₀ β_bt p) < L p := by
  classical
  have h : DifferentiableAt ℝ L p ∧ (fderiv ℝ L p) (dir L p) < 0 ∧
      c₁ < 1 ∧ 0 < α₀ ∧ 0 < β_bt ∧ β_bt < 1 := ⟨hL, hdir, hc₁1, hα₀, hβ0, hβ1⟩
  unfold armijoDescentStep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hspec := Nat.find_spec
    (exists_armijo_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  have hη : 0 < α₀ * β_bt ^
      Nat.find (exists_armijo_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) :=
    mul_pos hα₀ (pow_pos hβ0 _)
  have hneg : c₁ * (α₀ * β_bt ^
      Nat.find (exists_armijo_step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)) *
      (fderiv ℝ L p) (dir L p) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc₁0 hη) hdir
  linarith

/-- Steepest-descent direction `-∇L(p)` in an inner product space. -/
@[nolint defsWithUnderscore]
def steepestDescentDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (p : E) : E :=
  -((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ L p))

theorem steepestDescentDir_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (p : E) :
    steepestDescentDir L p = -((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ L p)) := by rfl

theorem fderiv_steepestDescentDir_lt_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {p : E} (hg : fderiv ℝ L p ≠ 0) :
    (fderiv ℝ L p) (steepestDescentDir L p) < 0 := by
  let g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ L p)
  have hg0 : g ≠ 0 := by
    intro h0; apply hg
    have := congrArg (InnerProductSpace.toDual ℝ E) h0
    simpa [g] using this
  have hfd : fderiv ℝ L p = InnerProductSpace.toDual ℝ E g :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ L p)).symm
  have heval : (fderiv ℝ L p) (steepestDescentDir L p) = -‖g‖ ^ 2 := by
    rw [steepestDescentDir, map_neg, hfd, LinearIsometryEquiv.symm_apply_apply,
      InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E), real_inner_self_eq_norm_sq]
  rw [heval]
  exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg0))

/-- Preconditioned / damped-Newton search direction `-H⁻¹ ∇L(p)` (`sections/implementation.tex`,
line 36). -/
@[nolint defsWithUnderscore]
def newtonDescentDir {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -((H p)⁻¹.toEuclideanLin ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ L p)))

theorem newtonDescentDir_def {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    newtonDescentDir H L p =
      -((H p)⁻¹.toEuclideanLin ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ L p))) := by rfl

/-- Any positive-definite Hessian preconditioner `H p` yields a strict descent direction
`-H(p)⁻¹ ∇L(p)` whenever `fderiv ℝ L p ≠ 0`. -/
theorem fderiv_newtonDescentDir_lt_zero {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hH : (H p).PosDef) (hg : fderiv ℝ L p ≠ 0) :
    (fderiv ℝ L p) (newtonDescentDir H L p) < 0 := by
  let g : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ L p)
  have hg0 : g ≠ 0 := by
    intro h0; apply hg
    have := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) h0
    simpa [g] using this
  have hinv : (H p)⁻¹.PosDef := hH.inv
  have hfd : fderiv ℝ L p = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply
      (fderiv ℝ L p)).symm
  have heval :
      (fderiv ℝ L p) (newtonDescentDir H L p) = -(star g.ofLp ⬝ᵥ ((H p)⁻¹ *ᵥ g.ofLp)) := by
    rw [newtonDescentDir, map_neg, hfd,
      InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), PiLp.inner_apply]
    simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct, mul_comm]
  rw [heval]
  have hof : g.ofLp ≠ 0 := fun h0 ↦ hg0 (by ext i; exact congrFun h0 i)
  exact neg_lt_zero.mpr (hinv.dotProduct_mulVec_pos hof)

/-- Algorithm 2 optimizer wrapper lifting `armijoDescentStep` on `EuclideanSpace ℝ (Fin (Nα + Nβ))`
to Fourier parameter pairs `(Fin Nα → ℝ) × (Fin Nβ → ℝ)`. -/
@[nolint defsWithUnderscore]
def empiricalLossArmijoOptimizer (Nα Nβ : ℕ)
    (dir : (EuclideanSpace ℝ (Fin (Nα + Nβ)) → ℝ) → EuclideanSpace ℝ (Fin (Nα + Nβ)) →
      EuclideanSpace ℝ (Fin (Nα + Nβ)))
    (c₁ α₀ β_bt : ℝ) (p : (Fin Nα → ℝ) × (Fin Nβ → ℝ))
    (L : ((Fin Nα → ℝ) × (Fin Nβ → ℝ)) → ℝ) : (Fin Nα → ℝ) × (Fin Nβ → ℝ) :=
  let Lvec : EuclideanSpace ℝ (Fin (Nα + Nβ)) → ℝ :=
    fun v ↦ L (splitAlpha Nα Nβ v, splitBeta Nα Nβ v)
  let vNext := armijoDescentStep Lvec dir c₁ α₀ β_bt (joinFourierParams p.1 p.2)
  (splitAlpha Nα Nβ vNext, splitBeta Nα Nβ vNext)

theorem empiricalLossArmijoOptimizer_def (Nα Nβ : ℕ)
    (dir : (EuclideanSpace ℝ (Fin (Nα + Nβ)) → ℝ) → EuclideanSpace ℝ (Fin (Nα + Nβ)) →
      EuclideanSpace ℝ (Fin (Nα + Nβ)))
    (c₁ α₀ β_bt : ℝ) (p : (Fin Nα → ℝ) × (Fin Nβ → ℝ))
    (L : ((Fin Nα → ℝ) × (Fin Nβ → ℝ)) → ℝ) :
    empiricalLossArmijoOptimizer Nα Nβ dir c₁ α₀ β_bt p L =
      let Lvec : EuclideanSpace ℝ (Fin (Nα + Nβ)) → ℝ :=
        fun v ↦ L (splitAlpha Nα Nβ v, splitBeta Nα Nβ v)
      let vNext := armijoDescentStep Lvec dir c₁ α₀ β_bt (joinFourierParams p.1 p.2)
      (splitAlpha Nα Nβ vNext, splitBeta Nα Nβ vNext) := by rfl

/-- Monotone descent of `interpolantOptimizationLoop` under `empiricalLossArmijoOptimizer`
across epochs. -/
theorem interpolantOptimizationLoop_armijo_antitone {Nτ Ns : ℕ} (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ)
    (τs : Fin Nτ → ℝ) (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (dir : (EuclideanSpace ℝ (Fin (Nα + Nβ)) → ℝ) → EuclideanSpace ℝ (Fin (Nα + Nβ)) →
      EuclideanSpace ℝ (Fin (Nα + Nβ)))
    {c₁ α₀ β_bt : ℝ} (hc₁0 : 0 ≤ c₁) (init : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) :
    Antitone (fun e ↦ empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
      (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
        (empiricalLossArmijoOptimizer Nα Nβ dir c₁ α₀ β_bt) init e)) := by
  refine antitone_nat_of_succ_le fun e ↦ ?_
  rw [interpolantOptimizationLoop_succ]
  dsimp only
  rw [empiricalLossArmijoOptimizer_def]
  dsimp only
  have hle := armijoDescentStep_le
    (fun v ↦ empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
      (splitAlpha Nα Nβ v, splitBeta Nα Nβ v)) dir (α₀ := α₀) (β_bt := β_bt) hc₁0
    (joinFourierParams
      (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
        (empiricalLossArmijoOptimizer Nα Nβ dir c₁ α₀ β_bt) init e).1
      (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
        (empiricalLossArmijoOptimizer Nα Nβ dir c₁ α₀ β_bt) init e).2)
  simpa only [splitAlpha_joinFourierParams, splitBeta_joinFourierParams, Prod.mk.eta] using hle

/-- Strict decrease of `empiricalInterpolantObjective` at any non-stationary epoch of
`interpolantOptimizationLoop` using steepest descent + Armijo backtracking. -/
theorem interpolantOptimizationLoop_steepest_strict_of_fderiv_ne_zero {Nτ Ns : ℕ} (Nα Nβ : ℕ)
    (γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ) (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {c₁ α₀ β_bt : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hα₀ : 0 < α₀) (hβ0 : 0 < β_bt)
    (hβ1 : β_bt < 1) (init : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) (e : ℕ)
    (hne : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (Nα + Nβ)) ↦
        empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
          (splitAlpha Nα Nβ v, splitBeta Nα Nβ v))
      (joinFourierParams
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ steepestDescentDir c₁ α₀ β_bt) init e).1
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ steepestDescentDir c₁ α₀ β_bt) init e).2) ≠ 0) :
    empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ steepestDescentDir c₁ α₀ β_bt) init (e + 1)) <
      empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ steepestDescentDir c₁ α₀ β_bt) init e) := by
  rw [interpolantOptimizationLoop_succ]
  dsimp only
  rw [empiricalLossArmijoOptimizer_def]
  dsimp only
  have hdiff : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin (Nα + Nβ)) ↦
      empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
        (splitAlpha Nα Nβ v, splitBeta Nα Nβ v))
      (joinFourierParams
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ steepestDescentDir c₁ α₀ β_bt) init e).1
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ steepestDescentDir c₁ α₀ β_bt) init e).2) :=
    (contDiff_empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k).differentiable
      (by simp) _
  have hlt := armijoDescentStep_lt hdiff (fderiv_steepestDescentDir_lt_zero hne)
    hc₁0 hc₁1 hα₀ hβ0 hβ1
  simpa only [splitAlpha_joinFourierParams, splitBeta_joinFourierParams, Prod.mk.eta] using hlt

/-- Strict decrease of `empiricalInterpolantObjective` at any non-stationary epoch of
`interpolantOptimizationLoop` using a positive-definite damped-Newton preconditioner `H` and
Armijo backtracking (`sections/implementation.tex`, line 36). -/
theorem interpolantOptimizationLoop_newton_strict_of_posDef_fderiv_ne_zero {Nτ Ns : ℕ}
    (Nα Nβ : ℕ) (γ γ' : ℝ → ℝ) (τs : Fin Nτ → ℝ) (x₀s x₁s : Fin Ns → EuclideanSpace ℝ (Fin d))
    (ws : Fin Nτ → EuclideanSpace ℝ (Fin d))
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin (Nα + Nβ)) → Matrix (Fin (Nα + Nβ)) (Fin (Nα + Nβ)) ℝ)
    {c₁ α₀ β_bt : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hα₀ : 0 < α₀) (hβ0 : 0 < β_bt)
    (hβ1 : β_bt < 1) (init : (Fin Nα → ℝ) × (Fin Nβ → ℝ)) (e : ℕ)
    (hH : (H (joinFourierParams
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ (newtonDescentDir H) c₁ α₀ β_bt) init e).1
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ (newtonDescentDir H) c₁ α₀ β_bt) init e).2)).PosDef)
    (hne : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (Nα + Nβ)) ↦
        empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
          (splitAlpha Nα Nβ v, splitBeta Nα Nβ v))
      (joinFourierParams
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ (newtonDescentDir H) c₁ α₀ β_bt) init e).1
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ (newtonDescentDir H) c₁ α₀ β_bt) init e).2) ≠ 0) :
    empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ (newtonDescentDir H) c₁ α₀ β_bt) init (e + 1)) <
      empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ (newtonDescentDir H) c₁ α₀ β_bt) init e) := by
  rw [interpolantOptimizationLoop_succ]
  dsimp only
  rw [empiricalLossArmijoOptimizer_def]
  dsimp only
  have hdiff : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin (Nα + Nβ)) ↦
      empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k
        (splitAlpha Nα Nβ v, splitBeta Nα Nβ v))
      (joinFourierParams
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ (newtonDescentDir H) c₁ α₀ β_bt) init e).1
        (interpolantOptimizationLoop Nα Nβ γ γ' τs x₀s x₁s ws k
          (empiricalLossArmijoOptimizer Nα Nβ (newtonDescentDir H) c₁ α₀ β_bt) init e).2) :=
    (contDiff_empiricalInterpolantObjective Nα Nβ γ γ' τs x₀s x₁s ws k).differentiable
      (by simp) _
  have hlt := armijoDescentStep_lt hdiff (fderiv_newtonDescentDir_lt_zero hH hne)
    hc₁0 hc₁1 hα₀ hβ0 hβ1
  simpa only [splitAlpha_joinFourierParams, splitBeta_joinFourierParams, Prod.mk.eta] using hlt

/-- Concrete `d = 2`, `Nα = Nβ = 1` non-vacuity witness for Algorithm 2 Armijo steepest-descent
optimization: starting from `init = (0, 0)` on non-stationary data `(x₀, x₁)`, the gradient is
non-zero, epoch 1 strictly decreases `empiricalInterpolantObjective`, and `IsInterpolantSchedule`
is preserved at every epoch. -/
theorem exists_interpolantOptimizationLoop_strict_descent_witness :
    ∃ (τs : Fin 1 → ℝ) (x₀s x₁s : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (ws : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      let opt := empiricalLossArmijoOptimizer 1 1 steepestDescentDir (1 / 4) 1 (1 / 2)
      let init : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0)
      let out := interpolantOptimizationLoop 1 1 linearNoiseSchedule (fun _ ↦ -1 / 10)
        τs x₀s x₁s ws 0 opt
      let Lvec := fun v : EuclideanSpace ℝ (Fin 2) ↦
        empiricalInterpolantObjective 1 1 linearNoiseSchedule (fun _ ↦ -1 / 10)
          τs x₀s x₁s ws 0 (splitAlpha 1 1 v, splitBeta 1 1 v)
      fderiv ℝ Lvec (joinFourierParams init.1 init.2) ≠ 0 ∧
      empiricalInterpolantObjective 1 1 linearNoiseSchedule (fun _ ↦ -1 / 10)
        τs x₀s x₁s ws 0 (out init 1) <
      empiricalInterpolantObjective 1 1 linearNoiseSchedule (fun _ ↦ -1 / 10)
        τs x₀s x₁s ws 0 (out init 0) ∧
      ∀ e, IsInterpolantSchedule (fourierAlpha 1 (out init e).1)
        (fourierBeta 1 (out init e).2) linearNoiseSchedule := by
  let τs : Fin 1 → ℝ := fun _ ↦ 0
  let x₀s : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
  let x₁s : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
  let ws : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let opt := empiricalLossArmijoOptimizer 1 1 steepestDescentDir (1 / 4) 1 (1 / 2)
  let init : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0)
  let Lvec := fun v : EuclideanSpace ℝ (Fin 2) ↦
    empiricalInterpolantObjective 1 1 linearNoiseSchedule (fun _ ↦ -1 / 10)
      τs x₀s x₁s ws 0 (splitAlpha 1 1 v, splitBeta 1 1 v)
  have hLdiff : Differentiable ℝ Lvec :=
    (contDiff_empiricalInterpolantObjective 1 1 linearNoiseSchedule (fun _ ↦ -1 / 10)
      τs x₀s x₁s ws 0).differentiable (by simp)
  have hne : fderiv ℝ Lvec (joinFourierParams init.1 init.2) ≠ 0 := by
    intro h0
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hcurve : HasDerivAt (fun t : ℝ ↦ Lvec (joinFourierParams init.1 init.2 + t • e₁)) 0 0 := by
      have hs : HasDerivAt (fun t : ℝ ↦ joinFourierParams init.1 init.2 + t • e₁) e₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add
          (joinFourierParams init.1 init.2)
      have hfd : HasFDerivAt Lvec (fderiv ℝ Lvec (joinFourierParams init.1 init.2))
          (joinFourierParams init.1 init.2 + (0 : ℝ) • e₁) := by
        simpa [zero_smul, add_zero] using (hLdiff (joinFourierParams init.1 init.2)).hasFDerivAt
      have hd := hfd.comp_hasDerivAt 0 hs
      rw [h0, zero_apply] at hd
      exact hd
    have hval : (fun t : ℝ ↦ Lvec (joinFourierParams init.1 init.2 + t • e₁)) =
        fun t : ℝ ↦ (1 / 100 + ((1 / 2 : ℝ) * Real.pi + t * Real.pi)) ^ 2 +
          ((1 / 2 : ℝ) * Real.pi + t * Real.pi) ^ 2 := by
      ext t
      have ha : splitAlpha 1 1 (joinFourierParams (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) + t • e₁) 0 =
          0 := by
        simp [splitAlpha, joinFourierParams, e₁, EuclideanSpace.single, Fin.addCases]
      have hb : splitBeta 1 1 (joinFourierParams (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) + t • e₁) 0 =
          t := by
        simp [splitBeta, joinFourierParams, e₁, EuclideanSpace.single, Fin.addCases]
      simp only [Lvec, init, empiricalInterpolantObjective_def, empiricalInterpolantLoss_def,
        empiricalEnergyConsistencyLoss_def, empiricalTransportLoss_def, energyRateKernel_apply,
        Fin.sum_univ_one, Nat.cast_one, div_one, one_mul, mul_one, Pi.zero_apply, sub_zero,
        fourierAlpha_def, fourierAlphaDeriv_def, fourierBeta_def, fourierBetaDeriv_def,
        linearNoiseSchedule_def, τs, x₀s, x₁s, ws, ha, hb]
      norm_num
      simp only [EuclideanSpace.single, norm_smul, Real.norm_eq_abs, sq_abs,
        PiLp.norm_single, norm_one, mul_one]
      ring
    have hderiv2 : HasDerivAt
        (fun t : ℝ ↦ (1 / 100 + ((1 / 2 : ℝ) * Real.pi + t * Real.pi)) ^ 2 +
          ((1 / 2 : ℝ) * Real.pi + t * Real.pi) ^ 2)
        (Real.pi * (1 / 50) + 2 * Real.pi ^ 2) 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.pi + t * Real.pi) Real.pi 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const Real.pi).const_add
          ((1 / 2 : ℝ) * Real.pi)
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 / 100 + ((1 / 2 : ℝ) * Real.pi + t * Real.pi))
          Real.pi 0 := hid.const_add (1 / 100 : ℝ)
      exact ((h1.pow 2).add (hid.pow 2)).congr_deriv (by ring)
    rw [hval] at hcurve
    have heq := hcurve.unique hderiv2
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    nlinarith
  refine ⟨τs, x₀s, x₁s, ws, hne, ?_, fun e ↦
    isInterpolantSchedule_interpolantOptimizationLoop 1 1 linearNoiseSchedule_one
      τs x₀s x₁s ws 0 opt init e⟩
  exact interpolantOptimizationLoop_steepest_strict_of_fderiv_ne_zero 1 1 linearNoiseSchedule
    (fun _ ↦ -1 / 10) τs x₀s x₁s ws 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) init 0 (by simpa only [interpolantOptimizationLoop_zero] using hne)

end ScheduleOptimization

end Papers.arxiv_2504_05852
