module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, "Network Behavioral-Feedback SIR Epidemic Model",
   arXiv:2507.03852, https://arxiv.org/abs/2507.03852. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03852.Model
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Stability Analysis and Optimal Equilibria of the NBF-SIR Model

Formalization of Section `\label{sec:stability}` ("Stability analysis") of
*Network Behavioral-Feedback SIR Epidemic Model* (`arXiv:2507.03852v2`) in Lean with standard
axioms:

1. **Equilibrium Jacobian and spectrum (`\eqref{J}`)**: `jacobianEq`, `jacobianEq_charpoly`,
   `jacobianEqCLM`, `jacobianEqCLM_charpoly`, and `hasFDerivAt_nbfField_equilibrium`.
2. **Threshold stability and instability**:
   `nbf_unstable_of_perronRoot_gt` and `nbf_stable_of_perronRoot_lt`.
3. **Monotonicity of the stability condition**:
   `partialX` and `stability_monotone_of_partialX_nonneg`.
4. **Stability region and susceptible-maximizing equilibria**: `stabilityRegion`, `stabilityBox`,
   `maxSusceptibleSet`, `maxSusceptibleSet_nonempty`,
   `maxSusceptibleSet_subset_frontier_stabilityBox`, and
   `image_maxSusceptibleSet_subset_frontier_stabilityRegion`.
5. **Invariance under perturbations preserving `A(x, 0)` (Remark, line 386)**:
   `stabilityBox_congr_zero`, `stabilityRegion_congr_zero`, and `maxSusceptibleSet_congr_zero`.

## Source correspondence

- `\label{sec:stability}` (`Automatica_bf_final.tex`, lines 247–318 and 386–393):
  - `\eqref{J}` and spectrum: `jacobianEq`, `jacobianEq_charpoly`, `jacobianEqCLM`,
    `jacobianEqCLM_charpoly`, `hasFDerivAt_nbfField_equilibrium`.
  - `\label{theo:stability}`: `nbf_unstable_of_perronRoot_gt`, `nbf_stable_of_perronRoot_lt`.
  - `\label{prop:monotone}`: `partialX`, `stability_monotone_of_partialX_nonneg`.
  - Stability region $\mathcal{S}^{**}$ and $\mathcal{X}$: `stabilityRegion`, `stabilityBox`,
    `maxSusceptibleSet`, `maxSusceptibleSet_nonempty`,
    `maxSusceptibleSet_subset_frontier_stabilityBox`,
    `image_maxSusceptibleSet_subset_frontier_stabilityRegion`.
  - Section 3 Remark (line 386): `stabilityBox_congr_zero`, `stabilityRegion_congr_zero`,
    `maxSusceptibleSet_congr_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2507_03852

private lemma zero_mem_unitBox (ι : Type*) : (0 : ι → ℝ) ∈ unitBox ι :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

private lemma perronRoot_zero_mat {ι : Type*} [Fintype ι] :
    Matrix.perronRoot (0 : Matrix ι ι ℝ) = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  have h0 : (0 : Matrix ι ι ℝ).map Complex.ofReal = 0 := by ext i j; simp
  rw [Matrix.perronRoot_eq_gelfandRadius, h0, gelfandRadius_zero]

/-! ## 1. Equilibrium Jacobian, Spectrum, and Fréchet Derivative -/

section EquilibriumJacobian

/-- Jacobian block matrix of `nbfField A γ` at a disease-free equilibrium `(xStar, 0)`:
`[[0, -[x*] A(x*, 0)], [0, [x*] A(x*, 0) - γ I]]`. -/
def jacobianEq {ι : Type*} [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 (-scaledMatrix xStar (A (xStar, 0))) 0
    (scaledMatrix xStar (A (xStar, 0)) - γ • 1)

theorem jacobianEq_def {ι : Type*} [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) :
    jacobianEq A γ xStar = Matrix.fromBlocks 0 (-scaledMatrix xStar (A (xStar, 0))) 0
      (scaledMatrix xStar (A (xStar, 0)) - γ • 1) := rfl

@[simp, grind =]
theorem jacobianEq_apply_inl_inl {ι : Type*} [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) (i j : ι) :
    jacobianEq A γ xStar (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem jacobianEq_apply_inl_inr {ι : Type*} [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) (i j : ι) :
    jacobianEq A γ xStar (Sum.inl i) (Sum.inr j) = -scaledMatrix xStar (A (xStar, 0)) i j := rfl

@[simp, grind =]
theorem jacobianEq_apply_inr_inl {ι : Type*} [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) (i j : ι) :
    jacobianEq A γ xStar (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem jacobianEq_apply_inr_inr {ι : Type*} [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) (i j : ι) :
    jacobianEq A γ xStar (Sum.inr i) (Sum.inr j) =
      (scaledMatrix xStar (A (xStar, 0)) - γ • 1) i j := rfl

/-- Characteristic polynomial factorization of the disease-free equilibrium Jacobian:
`(jacobianEq A γ xStar).charpoly` equals
`X ^ card ι * (scaledMatrix xStar (A (xStar, 0)) - γ • 1).charpoly`. -/
theorem jacobianEq_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) :
    (jacobianEq A γ xStar).charpoly =
      Polynomial.X ^ Fintype.card ι * (scaledMatrix xStar (A (xStar, 0)) - γ • 1).charpoly := by
  rw [jacobianEq_def, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero]

/-- Continuous linear map on `(ι → ℝ) × (ι → ℝ)` representing the Jacobian of `nbfField A γ` at a
disease-free equilibrium `(xStar, 0)`. -/
noncomputable def jacobianEqCLM {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) :
    ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
  let _ : DecidableEq ι := Classical.decEq ι
  let M : Matrix ι ι ℝ := scaledMatrix xStar (A (xStar, 0))
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  let snd := ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)
  (-L.comp snd).prod ((L - γ • ContinuousLinearMap.id ℝ (ι → ℝ)).comp snd)

theorem jacobianEqCLM_def {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) :
    jacobianEqCLM A γ xStar =
      (let _ : DecidableEq ι := Classical.decEq ι
       let M : Matrix ι ι ℝ := scaledMatrix xStar (A (xStar, 0))
       let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
       let snd := ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)
       (-L.comp snd).prod ((L - γ • ContinuousLinearMap.id ℝ (ι → ℝ)).comp snd)) := rfl

@[simp, grind =]
theorem jacobianEqCLM_apply {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar dx dy : ι → ℝ) :
    jacobianEqCLM A γ xStar (dx, dy) =
      (-(scaledMatrix xStar (A (xStar, 0)) *ᵥ dy),
       scaledMatrix xStar (A (xStar, 0)) *ᵥ dy - γ • dy) := rfl

private noncomputable def prodSumCLE (ι : Type*) [Fintype ι] :
    ((ι → ℝ) × (ι → ℝ)) ≃L[ℝ] (ι ⊕ ι → ℝ) :=
  let toLin : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    { toFun := fun z ↦ Sum.elim z.1 z.2
      map_add' := fun _ _ ↦ by ext (i | i) <;> rfl
      map_smul' := fun _ _ ↦ by ext (i | i) <;> rfl }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toLin
      invFun := fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun w ↦ by ext (i | i) <;> rfl }

/-- The operator `jacobianEqCLM A γ xStar` has the same characteristic polynomial as the block
matrix `jacobianEq A γ xStar`. -/
theorem jacobianEqCLM_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (xStar : ι → ℝ) :
    ((jacobianEqCLM A γ xStar :
      ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ((ι → ℝ) × (ι → ℝ))).charpoly) =
      (jacobianEq A γ xStar).charpoly := by
  let e := prodSumCLE ι
  have hconj : (e : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι ⊕ ι → ℝ)).comp ((jacobianEqCLM A γ xStar).comp
      (e.symm : (ι ⊕ ι → ℝ) →L[ℝ] ((ι → ℝ) × (ι → ℝ)))) =
      LinearMap.toContinuousLinearMap (jacobianEq A γ xStar).mulVecLin := by
    refine ContinuousLinearMap.ext fun w ↦ ?_; ext k; rcases k with i | i
    · change -((scaledMatrix xStar (A (xStar, 0)) *ᵥ (w ∘ Sum.inr)) i) =
        ((jacobianEq A γ xStar) *ᵥ w) (Sum.inl i)
      simp [Matrix.mulVec, dotProduct, jacobianEq_def, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Fintype.sum_sum_type]
    · change (scaledMatrix xStar (A (xStar, 0)) *ᵥ (w ∘ Sum.inr) - γ • (w ∘ Sum.inr)) i =
        ((jacobianEq A γ xStar) *ᵥ w) (Sum.inr i)
      simp [Matrix.mulVec, dotProduct, jacobianEq_def, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type, Matrix.one_apply, sub_mul,
        Finset.sum_sub_distrib, mul_assoc]
  rw [← ContinuousLinearMap.charpoly_conj e (jacobianEqCLM A γ xStar), hconj,
    Matrix.charpoly_toContinuousLinearMap_mulVecLin]

/-- **Fréchet derivative at a disease-free equilibrium**: if `A` is continuous at `(xStar, 0)`, then
`nbfField A γ` is Fréchet differentiable at `(xStar, 0)` with derivative
`jacobianEqCLM A γ xStar`. -/
theorem hasFDerivAt_nbfField_equilibrium {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {xStar : ι → ℝ}
    (hA : ContinuousAt A (xStar, 0)) :
    HasFDerivAt (nbfField A γ) (jacobianEqCLM A γ xStar) (xStar, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let g : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ := fun z ↦ scaledMatrix z.1 (A z)
  have hg_cont : ContinuousAt g (xStar, 0) := continuousAt_pi.mpr fun i ↦
    continuousAt_pi.mpr fun j ↦ ((continuous_apply i).comp continuous_fst).continuousAt.mul
      (continuousAt_pi.mp (continuousAt_pi.mp hA i) j)
  let δ : ℝ := c / (Fintype.card ι + 1); have hδ_pos : 0 < δ := div_pos hc (by positivity)
  have hev : ∀ᶠ h : (ι → ℝ) × (ι → ℝ) in 𝓝 0,
      ∀ i j, |g ((xStar, 0) + h) i j - g (xStar, 0) i j| ≤ δ := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have hcomp : ContinuousAt (fun h : (ι → ℝ) × (ι → ℝ) ↦ g ((xStar, 0) + h) i j) 0 := by
      have hgij : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ g z i j)
          ((xStar, (0 : ι → ℝ)) + 0) := by
        rw [add_zero]; exact continuousAt_pi.mp (continuousAt_pi.mp hg_cont i) j
      exact hgij.comp (continuousAt_const.add continuousAt_id)
    filter_upwards [Metric.tendsto_nhds.mp hcomp.tendsto δ hδ_pos] with h hh
    simpa [Real.dist_eq] using hh.le
  filter_upwards [hev] with h hh
  have hzero : nbfField A γ (xStar, 0) = 0 := by
    ext i <;> simp [nbfField_fst_apply, nbfField_snd_apply]
  have hsum_eq : ((xStar, (0 : ι → ℝ)) + h) = (xStar + h.1, h.2) := by
    ext <;> simp
  let R : ι → ℝ := fun i ↦ ((g ((xStar, 0) + h) - g (xStar, 0)) *ᵥ h.2) i
  have hR_eq : ∀ i : ι, R i = (xStar + h.1) i * ∑ j, A (xStar + h.1, h.2) i j * h.2 j -
      xStar i * ∑ j, A (xStar, 0) i j * h.2 j := fun i ↦ by
    simp only [R, g, hsum_eq, Matrix.sub_mulVec, Matrix.mulVec, dotProduct, scaledMatrix_apply,
      Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_assoc]
  have hdiff : (nbfField A γ ((xStar, 0) + h) - nbfField A γ (xStar, 0) -
      jacobianEqCLM A γ xStar h) = (-R, R) := by
    rw [hsum_eq, ← Prod.eta h]
    ext i <;> simp only [hzero, sub_zero, Prod.fst_sub, Prod.snd_sub, nbfField_fst_apply,
      nbfField_snd_apply, jacobianEqCLM_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, scaledMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc,
      hR_eq i] <;> ring
  have hR_bound : ‖R‖ ≤ c * ‖h‖ := (pi_norm_le_iff_of_nonneg
    (mul_nonneg hc.le (norm_nonneg h))).mpr fun i ↦ calc
    ‖R i‖ = |∑ j, (g ((xStar, 0) + h) i j - g (xStar, 0) i j) * h.2 j| := by
        simp [R, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    _ ≤ ∑ j, |(g ((xStar, 0) + h) i j - g (xStar, 0) i j) * h.2 j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, δ * ‖h‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hh i j) ((norm_le_pi_norm h.2 j).trans (norm_snd_le h))
          (abs_nonneg _) hδ_pos.le
    _ = (Fintype.card ι : ℝ) * δ * ‖h‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right
        (by dsimp [δ]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [hc])
        (norm_nonneg h)
  rw [hdiff, Prod.norm_def, norm_neg, max_self]; exact hR_bound

end EquilibriumJacobian

/-! ## 2. Threshold Stability and Instability at Disease-Free Equilibria -/

section StabilityCriterion

private lemma dotProduct_nbfField_snd_eq {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (w : ι → ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    ∑ i, w i * (nbfField A γ z).2 i =
      ∑ j, (∑ i, w i * scaledMatrix z.1 (A z) i j - γ * w j) * z.2 j := by
  simp only [nbfField_snd_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, scaledMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivWithinAt_fst_apply_of_sol {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z)
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) (i : ι) :
    HasDerivWithinAt (fun u ↦ (z u).1 i) ((nbfField A γ (z s)).1 i) (Ici s) s :=
  ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    (hz.hasDerivWithinAt_Ici hs)

private lemma hasDerivWithinAt_snd_apply_of_sol {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z)
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) (i : ι) :
    HasDerivWithinAt (fun u ↦ (z u).2 i) ((nbfField A γ (z s)).2 i) (Ici s) s :=
  ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    (hz.hasDerivWithinAt_Ici hs)

private lemma exists_radius_weighted_scaledMatrix_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} (hAc : ContinuousOn A (unitCube ι))
    {xStar : ι → ℝ} (hxStar : xStar ∈ unitBox ι) (w : ι → ℝ) {η : ι → ℝ}
    (hη : ∀ j, 0 < η j) :
    ∃ r > 0, ∀ z ∈ unitCube ι, dist z (xStar, 0) < r → ∀ j,
      |∑ i, w i * scaledMatrix z.1 (A z) i j -
        ∑ i, w i * scaledMatrix xStar (A (xStar, 0)) i j| < η j := by
  have hg_cont : ContinuousOn (fun z : (ι → ℝ) × (ι → ℝ) ↦ scaledMatrix z.1 (A z))
      (unitCube ι) := continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    ((continuous_apply i).comp continuous_fst).continuousOn.mul
      (continuousOn_pi.mp (continuousOn_pi.mp hAc i) j)
  have hex : ∀ j : ι, ∃ r_j > 0, ∀ z ∈ unitCube ι, dist z (xStar, 0) < r_j →
      |∑ i, w i * scaledMatrix z.1 (A z) i j -
        ∑ i, w i * scaledMatrix xStar (A (xStar, 0)) i j| < η j := fun j ↦ by
    have hcont_on : ContinuousOn
        (fun z : (ι → ℝ) × (ι → ℝ) ↦ ∑ i, w i * scaledMatrix z.1 (A z) i j)
        (unitCube ι) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul
        ((continuousOn_pi.mp (continuousOn_pi.mp hg_cont i)) j)
    obtain ⟨r_j, hr_j, hb⟩ := Metric.continuousWithinAt_iff.mp
      (hcont_on (xStar, 0) ⟨hxStar, zero_mem_unitBox ι⟩) (η j) (hη j)
    exact ⟨r_j, hr_j, fun z hz hd ↦ by simpa [Real.dist_eq] using hb hz hd⟩
  choose rj hrj_pos hrj using hex
  refine ⟨Finset.univ.inf' Finset.univ_nonempty rj,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hrj_pos j, fun z hz hd j ↦
    hrj j z hz (lt_of_lt_of_le hd (Finset.inf'_le rj (Finset.mem_univ j)))⟩

/-- **Spectral threshold instability (`\label{theo:stability}`(i))**: if `A` is `C¹` and nonnegative
on `unitCube ι`, `γ > 0`, `xStar ∈ unitBox ι`, and `perronRoot ([xStar] A(xStar, 0)) > γ`, then
`(xStar, 0)` is unstable both inside `feasibleSet ι` and in the ambient space. -/
theorem nbf_unstable_of_perronRoot_gt {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {xStar : ι → ℝ}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hAnn : ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ A z i j)
    (hγ : 0 < γ) (hxStar : xStar ∈ unitBox ι)
    (hperron : γ < Matrix.perronRoot (scaledMatrix xStar (A (xStar, 0)))) :
    ¬ ODE.IsLyapunovStableOn (nbfField A γ) (feasibleSet ι) (xStar, 0) ∧
      ¬ ODE.IsLyapunovStable (nbfField A γ) (xStar, 0) := by
  classical
  have hne : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    rw [Matrix.perronRoot_eq_zero_of_isEmpty] at hperron; linarith
  let M : Matrix ι ι ℝ := scaledMatrix xStar (A (xStar, 0))
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    scaledMatrix_nonneg (fun i ↦ (hxStar i).1) (hAnn _ ⟨hxStar, zero_mem_unitBox ι⟩)
  obtain ⟨r, hr0, hspec, v, hv_nn, hv_ne, hMv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (A := Mᵀ) fun i j ↦ hM_nn j i
  have hr_eq : r = Matrix.perronRoot M := by
    rw [← Matrix.perronRoot_transpose M, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  let c : ℝ := (r - γ) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith [hr_eq ▸ hperron]
  have hv_sum_pos : 0 < ∑ i, v i := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun i _ ↦ hv_nn i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hv_nn i₀) hi₀.symm⟩
  obtain ⟨ε, hε_pos, hε⟩ := exists_radius_weighted_scaledMatrix_bound hAc1.continuousOn hxStar v
    (η := fun j ↦ if v j = 0 then 1 else c * v j) fun j ↦ by
      split_ifs with h <;> [exact zero_lt_one;
        exact mul_pos hc_pos (lt_of_le_of_ne (hv_nn j) (Ne.symm h))]
  have hgrowth : ∀ z ∈ unitCube ι, dist z (xStar, 0) < ε → ∀ j,
      c * v j ≤ ∑ i, v i * scaledMatrix z.1 (A z) i j - γ * v j := fun z hz hd j ↦ by
    by_cases hvj : v j = 0
    · simpa [hvj] using Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hv_nn i) (mul_nonneg (hz.1 i).1 (hAnn z hz i j))
    · have hbd := hε z hz hd j; simp only [hvj, ↓reduceIte] at hbd
      have heq : ∑ i, v i * M i j = r * v j := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun hMv j
      rw [show (∑ i, v i * scaledMatrix xStar (A (xStar, 0)) i j) = r * v j from heq] at hbd
      have := (abs_lt.mp hbd).1; dsimp [c] at *; linarith
  have hnot_on : ¬ ODE.IsLyapunovStableOn (nbfField A γ) (feasibleSet ι) (xStar, 0) := by
    intro hstab; obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε hε_pos
    let η : ℝ := min (δ / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by norm_num)
    let z₀ : (ι → ℝ) × (ι → ℝ) := (fun i ↦ min (xStar i) (1 - η), fun _ ↦ η)
    have hz₀_mem : z₀ ∈ feasibleSet ι :=
      ⟨⟨fun i ↦ ⟨le_min (hxStar i).1 (by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]),
          (min_le_left _ _).trans (hxStar i).2⟩,
        fun _ ↦ ⟨hη_pos.le, by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]⟩⟩,
        fun i ↦ by dsimp [z₀]; linarith [min_le_right (xStar i) (1 - η)]⟩
    have hz₀_dist : dist z₀ (xStar, 0) < δ := by
      have hdx : dist z₀.1 xStar ≤ η := (dist_pi_le_iff hη_pos.le).mpr fun i ↦ by
        rw [Real.dist_eq]; dsimp [z₀]
        rcases le_total (xStar i) (1 - η) with hle | hge
        · rw [min_eq_left hle, sub_self, abs_zero]; exact hη_pos.le
        · rw [min_eq_right hge, abs_of_nonpos (by linarith)]; linarith [(hxStar i).2]
      have hdy : dist z₀.2 0 ≤ η := (dist_pi_le_iff hη_pos.le).mpr fun _ ↦ by
        simp [z₀, abs_of_pos hη_pos]
      exact (max_le hdx hdy).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    obtain ⟨z, hz_sol⟩ := nbf_exists_globalForwardODESol hAc1 hAnn hγ hz₀_mem
    let Φ : ℝ → ℝ := fun t ↦ ∑ i, v i * (z t).2 i
    have hΦ_cont : ContinuousOn Φ (Ici 0) := continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_const.mul ((continuousOn_pi.mp (continuous_snd.comp_continuousOn
        hz_sol.continuousOn)) i)
    have hΦ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ -Φ s)
        (-(∑ i, v i * (nbfField A γ (z t)).2 i)) (Ici t) t := fun t ht ↦
      (HasDerivWithinAt.fun_sum fun i _ ↦
        (hasDerivWithinAt_snd_apply_of_sol hz_sol ht i).const_mul (v i)).neg
    have hΦ_ineq : ∀ t ∈ Ici (0 : ℝ),
        -(∑ i, v i * (nbfField A γ (z t)).2 i) ≤ -(-c) * (-Φ t) := fun t ht ↦ by
      have hz_mem := feasibleSet_subset_unitCube ι (hz_sol.mem_domain ht)
      have hge : c * Φ t ≤ ∑ i, v i * (nbfField A γ (z t)).2 i := by
        rw [dotProduct_nbfField_snd_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc c * (v j * (z t).2 j) = (c * v j) * (z t).2 j := by ring
          _ ≤ (∑ i, v i * scaledMatrix (z t).1 (A (z t)) i j - γ * v j) * (z t).2 j :=
              mul_le_mul_of_nonneg_right
                (hgrowth (z t) hz_mem (hδ z₀ hz₀_mem hz₀_dist z hz_sol t ht) j)
                (hz_mem.2 j).1
      linarith
    have hΦ0 : Φ 0 = η * ∑ i, v i := by
      simp only [Φ, hz_sol.apply_zero, z₀, ← Finset.sum_mul, mul_comm]
    have hΦ0_pos : 0 < Φ 0 := by rw [hΦ0]; exact mul_pos hη_pos hv_sum_pos
    let t₁ : ℝ := (∑ i, v i) / (c * Φ 0) + 1; have ht₁_nn : 0 ≤ t₁ := by positivity
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ -Φ s) (V' := fun t ↦ -(∑ i, v i * (nbfField A γ (z t)).2 i))
      (a := 0) (lam := -c) hΦ_cont.neg hΦ_deriv hΦ_ineq ht₁_nn
    simp only [sub_zero, neg_neg] at hcomp
    have hΦ_lower : Φ 0 * (1 + c * t₁) ≤ Φ t₁ :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c * t₁)]) hΦ0_pos.le).trans
        (by linarith)
    have hΦ_upper : Φ t₁ ≤ ∑ i, v i := Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hv_nn i)
        ((feasibleSet_subset_unitCube ι (hz_sol.mem_domain ht₁_nn)).2 i).2
    have hcalc : Φ 0 * (1 + c * t₁) = Φ 0 + (∑ i, v i) + c * Φ 0 := by
      have hne0 : c * Φ 0 ≠ 0 := (mul_pos hc_pos hΦ0_pos).ne'; dsimp [t₁]; field_simp [hne0]; ring
    linarith [mul_pos hc_pos hΦ0_pos]
  refine ⟨hnot_on, fun hstab ↦ hnot_on fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab_u⟩ := hstab.norm_lt_of_global hε
  refine ⟨δ, hδ, fun z₀ _ hz₀ z hz t ht ↦ ?_⟩
  have hnorm : ‖z 0 - (xStar, 0)‖ < δ := by rwa [← dist_eq_norm, hz.apply_zero]
  have hz' : ODE.IsGlobalForwardODESol (nbfField A γ) univ (z 0) z := by
    rw [hz.apply_zero]; exact hz.mono_domain (subset_univ _)
  simpa only [dist_eq_norm] using hstab_u z hz' hnorm t ht

private lemma exists_first_exit_norm_le {E : Type*} [NormedAddCommGroup E]
    {z : ℝ → E} {zStar : E} {T r : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn z (Icc 0 T)) (h0 : dist (z 0) zStar < r) (hT_ge : r ≤ dist (z T) zStar) :
    ∃ tstar ∈ Ioc 0 T, dist (z tstar) zStar = r ∧ ∀ s ∈ Ico 0 tstar, dist (z s) zStar < r := by
  let g : ℝ → ℝ := fun s ↦ r - dist (z s) zStar
  have hg : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.sub (continuous_dist.comp_continuousOn (hcont.prodMk continuousOn_const))
  let S : Set ℝ := {s ∈ Icc 0 T | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S :=
    hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, sub_nonpos.mpr hT_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hgt0 : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by
    have h0g : g 0 ≤ 0 := h ▸ hmem.2
    change r - dist (z 0) zStar ≤ 0 at h0g; linarith
  have hlt : ∀ s ∈ Ico 0 tstar, dist (z s) zStar < r := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, sub_nonpos.mpr (not_lt.mp hnot)⟩)
  have hle : dist (z tstar) zStar ≤ r := by
    have hc : ContinuousWithinAt (fun s ↦ dist (z s) zStar) (Ico 0 tstar) tstar :=
      (continuous_dist.continuousAt.comp_continuousWithinAt
        ((hcont tstar hmem.1).prodMk continuousWithinAt_const)).mono
        fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩
    have : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hgt0]; infer_instance
    exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le)
  exact ⟨tstar, ⟨hgt0, hmem.1.2⟩, le_antisymm hle (sub_nonpos.mp hmem.2), hlt⟩

/-- **Spectral threshold stability (`\label{theo:stability}`(ii))**: if `A` is continuous and
nonnegative on `unitCube ι`, `xStar ∈ unitBox ι`, and
`perronRoot ([xStar] A(xStar, 0)) < γ` (which automatically implies `0 < γ` since the Perron root is
nonnegative), then `(xStar, 0)` is Lyapunov stable on `feasibleSet ι`. -/
theorem nbf_stable_of_perronRoot_lt {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {xStar : ι → ℝ}
    (hAc : ContinuousOn A (unitCube ι))
    (hAnn : ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ A z i j)
    (hxStar : xStar ∈ unitBox ι)
    (hperron : Matrix.perronRoot (scaledMatrix xStar (A (xStar, 0))) < γ) :
    ODE.IsLyapunovStableOn (nbfField A γ) (feasibleSet ι) (xStar, 0) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ _ z _ t _ ↦ by
      have : z t = (xStar, 0) := Subsingleton.elim _ _; simpa [this] using hε⟩
  let M : Matrix ι ι ℝ := scaledMatrix xStar (A (xStar, 0))
  have hMT_nn : Mᵀ.IsEntrywiseNonneg := fun i j ↦
    scaledMatrix_nonneg (fun k ↦ (hxStar k).1) (hAnn _ ⟨hxStar, zero_mem_unitBox ι⟩) j i
  have hperronT : Matrix.perronRoot Mᵀ < γ := by rwa [Matrix.perronRoot_transpose]
  let w : ι → ℝ := Matrix.perronWeight Mᵀ γ
  have hw_pos : ∀ i, 0 < w i := Matrix.perronWeight_pos hMT_nn hperronT
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw_pos i
  let wSum : ℝ := ∑ i, w i
  have hwSum_pos : 0 < wSum := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  let c : ℝ := (1 / 2) * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ γ - (Mᵀ *ᵥ w) j / w j)
  have hc_pos : 0 < c := mul_pos (by norm_num) <|
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ by
      rw [sub_pos, div_lt_iff₀ (hw_pos j)]; exact Matrix.mulVec_perronWeight_lt hperronT j
  obtain ⟨r₀, hr0_pos, hr0⟩ := exists_radius_weighted_scaledMatrix_bound hAc hxStar w
    (η := fun _ ↦ c * wMin) fun _ ↦ mul_pos hc_pos hwMin_pos
  have hr_decay : ∀ z ∈ unitCube ι, dist z (xStar, 0) < r₀ → ∀ j,
      ∑ i, w i * scaledMatrix z.1 (A z) i j ≤ (γ - c) * w j := fun z hz hd j ↦ by
    have hbd := (abs_lt.mp (hr0 z hz hd j)).2
    have hcw : c * wMin ≤ c * w j :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le w (Finset.mem_univ j)) hc_pos.le
    have hle : 2 * c ≤ γ - (Mᵀ *ᵥ w) j / w j := by
      have := Finset.inf'_le (fun k ↦ γ - (Mᵀ *ᵥ w) k / w k) (Finset.mem_univ j)
      dsimp [c]; linarith
    have hmul : (Mᵀ *ᵥ w) j ≤ (γ - 2 * c) * w j := by
      have h := mul_le_mul_of_nonneg_right hle (hw_pos j).le
      rw [sub_mul, div_mul_cancel₀ _ (hw_pos j).ne'] at h; linarith
    have hM_eq : ∑ i, w i * scaledMatrix xStar (A (xStar, 0)) i j = (Mᵀ *ᵥ w) j := by
      simp [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    linarith
  obtain ⟨B, hB⟩ := (isCompact_unitCube ι).exists_bound_of_continuousOn hAc
  let L : ℝ := max B 0 / wMin; have hL_nn : 0 ≤ L := div_nonneg (le_max_right B 0) hwMin_pos.le
  have hL_bound : ∀ z ∈ unitCube ι, ∀ i : ι,
      z.1 i * ∑ j, A z i j * z.2 j ≤ L * ∑ j, w j * z.2 j := fun z hz i ↦ by
    have hsum_le : ∑ j, A z i j * z.2 j ≤ L * ∑ j, w j * z.2 j := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hA_le : A z i j ≤ max B 0 := (le_abs_self _).trans
        (((norm_le_pi_norm (A z i) j).trans (norm_le_pi_norm (A z) i)).trans
          ((hB z hz).trans (le_max_left B 0)))
      have hratio : max B 0 ≤ L * w j := by
        dsimp [L]; rw [div_mul_eq_mul_div, le_div_iff₀ hwMin_pos]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le w (Finset.mem_univ j)) (le_max_right B 0)
      nlinarith [mul_le_mul_of_nonneg_right hA_le (hz.2 j).1,
        mul_le_mul_of_nonneg_right hratio (hz.2 j).1]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hAnn z hz i j) (hz.2 j).1) (hz.1 i).2).trans hsum_le
  intro ε hε
  let ε' : ℝ := min ε (r₀ / 2); have hε'_pos : 0 < ε' := lt_min hε (half_pos hr0_pos)
  let C : ℝ := max (1 / wMin) (L / c) + 1; have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε' / (2 * (C * wSum + 1)); have hδ_pos : 0 < δ := div_pos hε'_pos (by positivity)
  have hδ_lt_half : δ < ε' / 2 := by
    rw [show ε' / 2 = ε' / (2 * 1) by ring]
    exact div_lt_div_of_pos_left hε'_pos (by positivity) (by nlinarith [mul_pos hC_pos hwSum_pos])
  have hδ_C : C * wSum * δ < ε' / 2 := by
    calc C * wSum * δ < (C * wSum + 1) * (ε' / (2 * (C * wSum + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one _) hδ_pos
      _ = ε' / 2 := by field_simp [(show C * wSum + 1 ≠ 0 by positivity)]
  refine ⟨δ, hδ_pos, fun z₀ hz₀ hdist₀ z hz_sol t ht ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨tstar, htstar, hdist_eq, hdist_lt⟩ :=
    exists_first_exit_norm_le ht (hz_sol.continuousOn.mono Icc_subset_Ici_self)
      (by rw [hz_sol.apply_zero]; exact hdist₀.trans (hδ_lt_half.trans (half_lt_self hε'_pos)))
      ((min_le_left ε (r₀ / 2)).trans hnot)
  let Vy : ℝ → ℝ := fun s ↦ ∑ i, w i * (z s).2 i
  have hVy_cont : ContinuousOn Vy (Icc 0 tstar) := continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_const.mul ((continuousOn_pi.mp (continuous_snd.comp_continuousOn
      hz_sol.continuousOn)) i |>.mono Icc_subset_Ici_self)
  have hVy_deriv : ∀ s ∈ Ico 0 tstar, HasDerivWithinAt Vy
      (∑ i, w i * (nbfField A γ (z s)).2 i) (Ici s) s := fun s hs ↦
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_snd_apply_of_sol hz_sol hs.1 i).const_mul (w i)
  have hVy_le : ∀ s ∈ Ico 0 tstar, ∑ i, w i * (nbfField A γ (z s)).2 i ≤ -c * Vy s := fun s hs ↦ by
    have hz_mem := feasibleSet_subset_unitCube ι (hz_sol.mem_domain hs.1)
    have hds : dist (z s) (xStar, 0) < r₀ :=
      (hdist_lt s hs).trans ((min_le_right _ _).trans_lt (half_lt_self hr0_pos))
    rw [dotProduct_nbfField_snd_eq]
    calc ∑ j, (∑ i, w i * scaledMatrix (z s).1 (A (z s)) i j - γ * w j) * (z s).2 j
        ≤ ∑ j, ((-c) * w j) * (z s).2 j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (by linarith [hr_decay (z s) hz_mem hds j]) (hz_mem.2 j).1
      _ = -c * Vy s := by simp [Vy, Finset.mul_sum, mul_assoc]
  have hVy_tstar : Vy tstar ≤ Vy 0 := (ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hVy_cont hVy_deriv hVy_le ⟨htstar.1.le, le_rfl⟩).trans (mul_le_of_le_one_right
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le
      ((feasibleSet_subset_unitCube ι (hz_sol.mem_domain le_rfl)).2 i).1)
    (Real.exp_le_one_iff.mpr (by nlinarith [hc_pos, htstar.1])))
  have hVy0_le : Vy 0 ≤ wSum * δ := by
    have hy0_le : ∀ i, (z 0).2 i ≤ δ := fun i ↦ by
      have hdy : dist (z 0).2 0 < δ := by
        simpa [hz_sol.apply_zero, dist_prod_same_right] using
          lt_of_le_of_lt (le_max_right (dist z₀.1 xStar) (dist z₀.2 0)) hdist₀
      simpa [Real.dist_eq, abs_of_nonneg
        ((feasibleSet_subset_unitCube ι (hz_sol.mem_domain le_rfl)).2 i).1] using
        ((dist_pi_lt_iff hδ_pos).mp hdy i).le
    calc Vy 0 ≤ ∑ i, w i * δ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy0_le i) (hw_pos i).le
      _ = wSum * δ := by rw [← Finset.sum_mul]
  have hy_tstar_lt : ∀ i : ι, dist ((z tstar).2 i) 0 < ε' := fun i ↦ by
    have hm := feasibleSet_subset_unitCube ι (hz_sol.mem_domain htstar.1.le)
    have hdiv : (z tstar).2 i ≤ (1 / wMin) * (wSum * δ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hwMin_pos]
      exact ((mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ i)) (hm.2 i).1).trans
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw_pos j).le (hm.2 j).1)
          (Finset.mem_univ i))).trans (hVy_tstar.trans hVy0_le)
    have hbound : (1 / wMin) * (wSum * δ) ≤ C * wSum * δ := by
      have hC1 : 1 / wMin ≤ C := (le_max_left (1 / wMin) (L / c)).trans (by dsimp [C]; linarith)
      nlinarith [mul_le_mul_of_nonneg_right hC1 (mul_nonneg hwSum_pos.le hδ_pos.le)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm.2 i).1]; linarith
  have hx_tstar_lt : ∀ i : ι, dist ((z tstar).1 i) (xStar i) < ε' := fun i ↦ by
    let gx : ℝ → ℝ := fun s ↦ (L / c) * Vy s - (z s).1 i
    have hgx_comp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      ((continuousOn_const.mul hVy_cont).sub ((continuousOn_pi.mp (continuous_fst.comp_continuousOn
        hz_sol.continuousOn)) i |>.mono Icc_subset_Ici_self))
      (fun s hs ↦ ((hVy_deriv s hs).const_mul (L / c)).sub
        (hasDerivWithinAt_fst_apply_of_sol hz_sol hs.1 i))
      (fun s hs ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hVy_le s hs) (div_nonneg hL_nn hc_pos.le)
        have h2 : -(nbfField A γ (z s)).1 i ≤ L * Vy s := by
          rw [nbfField_fst_apply, neg_neg]
          exact hL_bound (z s) (feasibleSet_subset_unitCube ι (hz_sol.mem_domain hs.1)) i
        have h3 : (L / c) * (-c * Vy s) = -L * Vy s := by field_simp [hc_pos.ne']
        linarith) ⟨htstar.1.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgx_comp
    have hVy_tstar_nn : 0 ≤ Vy tstar := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_pos j).le
      ((feasibleSet_subset_unitCube ι (hz_sol.mem_domain htstar.1.le)).2 j).1
    have hdiff_le : (z 0).1 i - (z tstar).1 i ≤ (L / c) * (wSum * δ) := by
      have hLc : 0 ≤ (L / c) * Vy tstar := mul_nonneg (div_nonneg hL_nn hc_pos.le) hVy_tstar_nn
      have h1 : (z 0).1 i - (z tstar).1 i ≤ (L / c) * Vy 0 := by dsimp [gx] at hgx_comp; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hVy0_le (div_nonneg hL_nn hc_pos.le))
    have hanti : (z tstar).1 i ≤ (z 0).1 i :=
      nbf_x_antitoneOn hAnn hz_sol i (le_rfl : (0 : ℝ) ∈ Ici 0) htstar.1.le htstar.1.le
    have hdx0 : dist ((z 0).1 i) (xStar i) < δ := (dist_pi_lt_iff hδ_pos).mp (by
      simpa [hz_sol.apply_zero] using
        lt_of_le_of_lt (le_max_left (dist z₀.1 xStar) (dist z₀.2 0)) hdist₀) i
    have hLc_bound : (L / c) * (wSum * δ) ≤ C * wSum * δ := by
      have hC2 : L / c ≤ C := (le_max_right (1 / wMin) (L / c)).trans (by dsimp [C]; linarith)
      nlinarith [mul_le_mul_of_nonneg_right hC2 (mul_nonneg hwSum_pos.le hδ_pos.le)]
    have hd_tri : dist ((z tstar).1 i) (xStar i) ≤
        ((z 0).1 i - (z tstar).1 i) + dist ((z 0).1 i) (xStar i) := by
      refine (dist_triangle _ ((z 0).1 i) _).trans_eq ?_
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
    linarith
  have hdist_final : dist (z tstar) (xStar, 0) < ε' := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff hε'_pos).mpr hx_tstar_lt, (dist_pi_lt_iff hε'_pos).mpr hy_tstar_lt⟩
  linarith

end StabilityCriterion

/-! ## 3. Monotonicity of the Stability Condition and Stability Region -/

section MonotoneAndRegion

/-- Coordinatewise partial derivative of `x ↦ A (x, 0) i j` along coordinate `k` within
`[0, 1]`. -/
noncomputable def partialX {ι : Type*} [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (i j k : ι) (x : ι → ℝ) : ℝ :=
  derivWithin (fun s ↦ A (Function.update x k s, 0) i j) (Icc 0 1) (x k)

theorem partialX_def {ι : Type*} [DecidableEq ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (i j k : ι) (x : ι → ℝ) :
    partialX A i j k x =
      derivWithin (fun s ↦ A (Function.update x k s, 0) i j) (Icc 0 1) (x k) := rfl

/-- Stability region `𝒮**` of `nbfField A γ`: disease-free equilibria `(x*, 0)` with
`perronRoot ([x*] A(x*, 0)) < γ`. -/
noncomputable def stabilityRegion {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {z ∈ equilibriaSet ι | Matrix.perronRoot (scaledMatrix z.1 (A (z.1, 0))) < γ}

theorem stabilityRegion_def {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) :
    stabilityRegion A γ =
      {z ∈ equilibriaSet ι | Matrix.perronRoot (scaledMatrix z.1 (A (z.1, 0))) < γ} := rfl

@[simp, grind =]
theorem mem_stabilityRegion {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    z ∈ stabilityRegion A γ ↔
      z ∈ equilibriaSet ι ∧ Matrix.perronRoot (scaledMatrix z.1 (A (z.1, 0))) < γ := Iff.rfl

/-- Susceptible-state projection of `stabilityRegion A γ` inside `unitBox ι`. -/
noncomputable def stabilityBox {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) : Set (ι → ℝ) :=
  {x ∈ unitBox ι | Matrix.perronRoot (scaledMatrix x (A (x, 0))) < γ}

theorem stabilityBox_def {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) :
    stabilityBox A γ =
      {x ∈ unitBox ι | Matrix.perronRoot (scaledMatrix x (A (x, 0))) < γ} := rfl

@[simp, grind =]
theorem mem_stabilityBox {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (x : ι → ℝ) :
    x ∈ stabilityBox A γ ↔
      x ∈ unitBox ι ∧ Matrix.perronRoot (scaledMatrix x (A (x, 0))) < γ := Iff.rfl

theorem stabilityRegion_eq_image {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) :
    stabilityRegion A γ = (fun x : ι → ℝ ↦ (x, (0 : ι → ℝ))) '' stabilityBox A γ := by
  ext ⟨x, y⟩
  simp only [mem_stabilityRegion, mem_equilibriaSet, mem_image, mem_stabilityBox, Prod.mk.injEq]
  exact ⟨fun ⟨⟨hx, hy⟩, hp⟩ ↦ ⟨x, ⟨hx, hp⟩, rfl, hy.symm⟩,
    fun ⟨_, ⟨hx', hp⟩, hux, hy⟩ ↦ ⟨⟨hux ▸ hx', hy.symm⟩, hux ▸ hp⟩⟩

theorem mem_closure_stabilityRegion_iff {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {x : ι → ℝ} :
    (x, (0 : ι → ℝ)) ∈ closure (stabilityRegion A γ) ↔ x ∈ closure (stabilityBox A γ) := by
  rw [stabilityRegion_eq_image]
  let f : (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun u ↦ (u, 0)
  have hf_closed : IsClosedMap f := fun s hs ↦ by
    have heq : f '' s = s ×ˢ ({(0 : ι → ℝ)} : Set (ι → ℝ)) := by
      ext ⟨u, v⟩; simp [f, eq_comm]
    rw [heq]; exact hs.prod isClosed_singleton
  have hcl : closure (f '' stabilityBox A γ) = f '' closure (stabilityBox A γ) :=
    subset_antisymm (hf_closed.closure_image_subset _)
      (image_closure_subset_closure_image (continuous_id.prodMk continuous_const))
  rw [hcl]; refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨u, hu, heq⟩; rwa [← (Prod.mk.inj heq).1]

theorem stabilityBox_congr_zero {ι : Type*} [Fintype ι]
    {A B : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} (γ : ℝ)
    (h : ∀ x ∈ unitBox ι, A (x, 0) = B (x, 0)) :
    stabilityBox A γ = stabilityBox B γ := by
  ext x; simp only [mem_stabilityBox]; exact and_congr_right fun hx ↦ by rw [h x hx]

/-- **Remark (independence of `y`-derivatives at equilibrium)**: `stabilityRegion A γ` depends
only on the restriction of `A` to `{(x, 0) | x ∈ unitBox ι}`. -/
theorem stabilityRegion_congr_zero {ι : Type*} [Fintype ι]
    {A B : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} (γ : ℝ)
    (h : ∀ x ∈ unitBox ι, A (x, 0) = B (x, 0)) :
    stabilityRegion A γ = stabilityRegion B γ := by
  rw [stabilityRegion_eq_image, stabilityRegion_eq_image, stabilityBox_congr_zero γ h]

private lemma contDiffOn_update_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι)) {u : ι → ℝ} (hu : u ∈ unitBox ι) (i j k : ι) :
    ContDiffOn ℝ 1 (fun s : ℝ ↦ A (Function.update u k s, 0) i j) (Icc 0 1) := by
  let line : ℝ → (ι → ℝ) × (ι → ℝ) := fun s ↦ (Function.update u k s, 0)
  have hline_maps : MapsTo line (Icc 0 1) (unitCube ι) := fun s hs ↦ ⟨fun m ↦ by
    dsimp [line]; by_cases hm : m = k <;> [subst hm; simp [hm, hu m]]
    simpa using hs, zero_mem_unitBox ι⟩
  have hline_cd : ContDiffOn ℝ 1 line (Icc 0 1) := by
    refine (contDiffOn_pi.mpr fun m ↦ ?_).prodMk contDiffOn_const
    by_cases hm : m = k
    · subst hm
      have hid : ContDiffOn ℝ 1 (fun s : ℝ ↦ s) (Icc 0 1) := contDiffOn_id
      simpa [Function.update_self] using hid
    · rw [show (fun s : ℝ ↦ Function.update u k s m) = fun _ ↦ u m from
        funext fun s ↦ by simp [hm]]
      exact contDiffOn_const
  exact (contDiffOn_pi.mp ((contDiffOn_pi.mp (hAc1.comp hline_cd hline_maps)) i)) j

theorem scaledMatrix_le_of_partialX_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hcond1 : ∀ x ∈ unitBox ι, ∀ i j, 0 ≤ A (x, 0) i j + x i * partialX A i j i x)
    (hcond2 : ∀ x ∈ unitBox ι, ∀ i j k, k ≠ i → 0 ≤ partialX A i j k x)
    {x z : ι → ℝ} (hx : x ∈ unitBox ι) (hz : z ∈ unitBox ι) (hxz : ∀ m, x m ≤ z m) :
    ∀ i j, scaledMatrix x (A (x, 0)) i j ≤ scaledMatrix z (A (z, 0)) i j := by
  have hstep : ∀ u ∈ unitBox ι, ∀ k : ι,
      (∀ s ∈ Icc (0 : ℝ) 1, Function.update u k s ∈ unitBox ι) →
      ∀ s₁ s₂ : ℝ, s₁ ∈ Icc 0 1 → s₂ ∈ Icc 0 1 → s₁ ≤ s₂ →
      ∀ i j, scaledMatrix (Function.update u k s₁) (A (Function.update u k s₁, 0)) i j ≤
        scaledMatrix (Function.update u k s₂) (A (Function.update u k s₂, 0)) i j := by
    intro u hu k hupd s₁ s₂ hs₁ hs₂ hs₁₂ i j
    let φ : ℝ → ℝ := fun s ↦ A (Function.update u k s, 0) i j
    have hφ_cd : ContDiffOn ℝ 1 φ (Icc 0 1) := contDiffOn_update_coord hAc1 hu i j k
    have hφ_d : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (partialX A i j k (Function.update u k s)) (Icc 0 1) s := fun s hs ↦ by
      have hd := (hφ_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
      rwa [show derivWithin φ (Icc 0 1) s = partialX A i j k (Function.update u k s) from by
        rw [partialX_def, Function.update_self]
        exact congrFun (congrArg (fun f ↦ derivWithin f (Icc 0 1))
          (funext fun t ↦ by rw [Function.update_idem])) s |>.symm] at hd
    let ψ : ℝ → ℝ := fun s ↦ (Function.update u k s) i * φ s
    have hψ_mono : MonotoneOn ψ (Icc 0 1) := by
      by_cases hki : k = i
      · subst hki
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun s ↦ φ s + s * partialX A k j k (Function.update u k s)) (convex_Icc 0 1)
          ((continuousOn_id.congr fun s _ ↦ by simp [Function.update_self]).mul hφ_cd.continuousOn)
          (fun s hs ↦ by
            have h1 : HasDerivWithinAt (fun t : ℝ ↦ Function.update u k t k) 1 (Icc 0 1) s := by
              rw [show (fun t : ℝ ↦ Function.update u k t k) = id from funext fun t ↦ by simp]
              exact (hasDerivAt_id s).hasDerivWithinAt
            exact ((h1.mul (hφ_d s (interior_subset hs))).mono interior_subset).congr_deriv
              (by simp [Function.update_self]))
          (fun s hs ↦ by
            simpa [φ, Function.update_self] using
              hcond1 (Function.update u k s) (hupd s (interior_subset hs)) k j)
      · refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun s ↦ u i * partialX A i j k (Function.update u k s)) (convex_Icc 0 1)
          (((continuousOn_const (c := u i)).congr fun s _ ↦ by simp [Ne.symm hki]).mul
            hφ_cd.continuousOn)
          (fun s hs ↦ by
            rw [show ψ = fun t ↦ u i * φ t from funext fun t ↦ by simp [ψ, Ne.symm hki]]
            exact ((hφ_d s (interior_subset hs)).const_mul (u i)).mono interior_subset)
          (fun s hs ↦ mul_nonneg (hu i).1
            (hcond2 (Function.update u k s) (hupd s (interior_subset hs)) i j k hki))
    simpa [ψ, φ, scaledMatrix_apply] using hψ_mono hs₁ hs₂ hs₁₂
  let w : Finset ι → ι → ℝ := fun S m ↦ if m ∈ S then z m else x m
  have hw_mem : ∀ S : Finset ι, w S ∈ unitBox ι := fun S m ↦ by
    dsimp [w]; split_ifs <;> [exact hz m; exact hx m]
  have hw_le : ∀ S : Finset ι, ∀ i j,
      scaledMatrix x (A (x, 0)) i j ≤ scaledMatrix (w S) (A (w S, 0)) i j := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro i j; rw [show w ∅ = x from funext fun m ↦ by simp [w]]
    | @insert k S hk ih =>
      intro i j; refine (ih i j).trans ?_
      have hmono := hstep (w S) (hw_mem S) k (fun s hs m ↦ by
        by_cases hm : m = k <;> [simpa [hm] using hs; simpa [hm] using hw_mem S m])
        (x k) (z k) (hx k) (hz k) (hxz k) i j
      rwa [show Function.update (w S) k (x k) = w S from funext fun m ↦ by
          dsimp [w]; by_cases hm : m = k <;> simp [hm, hk],
        show Function.update (w S) k (z k) = w (insert k S) from funext fun m ↦ by
          dsimp [w]; by_cases hm : m = k <;> simp [hm]] at hmono
  intro i j
  simpa [show w Finset.univ = z from funext fun m ↦ by simp [w]] using hw_le Finset.univ i j

/-- **Monotonicity of the stability condition**: under
`A_{ij} + x_i ∂A_{ij}/∂x_i ≥ 0` and `∂A_{ij}/∂x_k ≥ 0` (`k ≠ i`) on `unitBox ι`, if `x ≤ z` in
`unitBox ι` and `(z, 0) ∈ stabilityRegion A γ`, then `(x, 0) ∈ stabilityRegion A γ`. -/
theorem stability_monotone_of_partialX_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hAnn : ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ A z i j)
    (hcond1 : ∀ x ∈ unitBox ι, ∀ i j, 0 ≤ A (x, 0) i j + x i * partialX A i j i x)
    (hcond2 : ∀ x ∈ unitBox ι, ∀ i j k, k ≠ i → 0 ≤ partialX A i j k x)
    {x z : ι → ℝ} (hx : x ∈ unitBox ι) (hz : z ∈ unitBox ι) (hxz : ∀ m, x m ≤ z m)
    (hstable : (z, (0 : ι → ℝ)) ∈ stabilityRegion A γ) :
    (x, (0 : ι → ℝ)) ∈ stabilityRegion A γ := by
  have hMx_nn : (scaledMatrix x (A (x, 0))).IsEntrywiseNonneg :=
    scaledMatrix_nonneg (fun i ↦ (hx i).1) (hAnn _ ⟨hx, zero_mem_unitBox ι⟩)
  have hle : Matrix.perronRoot (scaledMatrix x (A (x, 0))) ≤
      Matrix.perronRoot (scaledMatrix z (A (z, 0))) :=
    Matrix.perronRoot_le_of_entrywise_le hMx_nn
      (scaledMatrix_le_of_partialX_nonneg hAc1 hcond1 hcond2 hx hz hxz)
  exact ⟨⟨hx, rfl⟩, lt_of_le_of_lt hle hstable.2⟩

/-- Susceptible-maximizing equilibria `𝒳` in the closure of the stability region. -/
noncomputable def maxSusceptibleSet {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) : Set (ι → ℝ) :=
  {x ∈ unitBox ι | (x, 0) ∈ closure (stabilityRegion A γ) ∧
    ∀ x' ∈ unitBox ι, (x', 0) ∈ closure (stabilityRegion A γ) →
      (∑ j, x' j) / (Fintype.card ι : ℝ) ≤ (∑ j, x j) / (Fintype.card ι : ℝ)}

theorem maxSusceptibleSet_def {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) :
    maxSusceptibleSet A γ =
      {x ∈ unitBox ι | (x, 0) ∈ closure (stabilityRegion A γ) ∧
        ∀ x' ∈ unitBox ι, (x', 0) ∈ closure (stabilityRegion A γ) →
          (∑ j, x' j) / (Fintype.card ι : ℝ) ≤ (∑ j, x j) / (Fintype.card ι : ℝ)} := rfl

@[simp, grind =]
theorem mem_maxSusceptibleSet {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (x : ι → ℝ) :
    x ∈ maxSusceptibleSet A γ ↔
      x ∈ unitBox ι ∧ (x, 0) ∈ closure (stabilityRegion A γ) ∧
        ∀ x' ∈ unitBox ι, (x', 0) ∈ closure (stabilityRegion A γ) →
          (∑ j, x' j) / (Fintype.card ι : ℝ) ≤ (∑ j, x j) / (Fintype.card ι : ℝ) := Iff.rfl

theorem maxSusceptibleSet_congr_zero {ι : Type*} [Fintype ι]
    {A B : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} (γ : ℝ)
    (h : ∀ x ∈ unitBox ι, A (x, 0) = B (x, 0)) :
    maxSusceptibleSet A γ = maxSusceptibleSet B γ := by
  ext x; simp only [mem_maxSusceptibleSet, stabilityRegion_congr_zero γ h]

/-- Whenever `γ > 0`, `0 ∈ stabilityBox A γ` and hence `maxSusceptibleSet A γ` is nonempty by
compactness of `closure (stabilityBox A γ)`. -/
theorem maxSusceptibleSet_nonempty {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (maxSusceptibleSet A γ).Nonempty := by
  have h0_mem : (0 : ι → ℝ) ∈ stabilityBox A γ := ⟨zero_mem_unitBox ι, by
    simpa [show scaledMatrix (0 : ι → ℝ) (A ((0 : ι → ℝ), 0)) = 0 from by
      ext i j; simp [scaledMatrix_apply], perronRoot_zero_mat] using hγ⟩
  have hsub : closure (stabilityBox A γ) ⊆ unitBox ι :=
    closure_minimal (fun _ hx ↦ hx.1) (isCompact_unitBox ι).isClosed
  obtain ⟨x, hx_cl, hx_max⟩ := ((isCompact_unitBox ι).of_isClosed_subset isClosed_closure
    hsub).exists_isMaxOn ⟨0, subset_closure h0_mem⟩
    ((continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j).div_const _).continuousOn
  exact ⟨x, hsub hx_cl, mem_closure_stabilityRegion_iff.mpr hx_cl, fun _ _ hx' ↦
    hx_max (mem_closure_stabilityRegion_iff.mp hx')⟩

/-- Every susceptible-maximizing equilibrium lies on the boundary of `stabilityBox A γ` (for
`Nonempty ι`). -/
theorem maxSusceptibleSet_subset_frontier_stabilityBox {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) :
    maxSusceptibleSet A γ ⊆ frontier (stabilityBox A γ) := by
  classical
  intro x hx; refine ⟨mem_closure_stabilityRegion_iff.mp hx.2.1, fun hx_int ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  let i₀ : ι := Classical.arbitrary ι
  let x' : ι → ℝ := fun i ↦ if i = i₀ then x i + r / 2 else x i
  have hx'_stab : x' ∈ stabilityBox A γ := interior_subset <| hr_ball <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]; intro i; dsimp [x']
    split_ifs with h
    · simp [abs_of_pos hr_pos, half_lt_self hr_pos]
    · simp [hr_pos]
  have hsum_gt : ∑ j, x j < ∑ j, x' j :=
    Finset.sum_lt_sum (fun j _ ↦ by dsimp [x']; split_ifs <;> linarith)
      ⟨i₀, Finset.mem_univ i₀, by simp [x', half_pos hr_pos]⟩
  exact absurd (div_lt_div_of_pos_right hsum_gt (Nat.cast_pos.mpr Fintype.card_pos)) (not_lt.mpr
    (hx.2.2 x' hx'_stab.1 (mem_closure_stabilityRegion_iff.mpr (subset_closure hx'_stab))))

/-- Every point `(x, 0)` with `x ∈ maxSusceptibleSet A γ` lies on the boundary of
`stabilityRegion A γ`. -/
theorem image_maxSusceptibleSet_subset_frontier_stabilityRegion {ι : Type*} [Fintype ι]
    [Nonempty ι] (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) :
    (fun x : ι → ℝ ↦ (x, (0 : ι → ℝ))) '' maxSusceptibleSet A γ ⊆
      frontier (stabilityRegion A γ) := by
  classical
  rintro _ ⟨x, hx, rfl⟩; refine ⟨hx.2.1, fun hint ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (x, (0 : ι → ℝ)) hint
  let i₀ : ι := Classical.arbitrary ι
  let y' : ι → ℝ := fun i ↦ if i = i₀ then r / 2 else 0
  have hy'_zero : y' = 0 := (interior_subset <| hr_ball (a := (x, y')) <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hr_pos, (dist_pi_lt_iff hr_pos).mpr fun i ↦ ?_⟩
    dsimp [y']
    split_ifs with h
    · simp [abs_of_pos hr_pos, half_lt_self hr_pos]
    · simp [hr_pos]).1.2
  have h0 := congrFun hy'_zero i₀; simp [y'] at h0; linarith

end MonotoneAndRegion

end Papers.arxiv_2507_03852
