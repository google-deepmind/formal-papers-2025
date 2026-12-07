module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicHamiltonJacobi.TorusSemiconcave
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Smooth Hamiltonian, Sign, and Space-Time Mollification

Smooth approximation infrastructure for the $L^1$ adjoint-method error estimates in
Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex
Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`, Sections 4 and 5).

## Main declarations

1. **Smooth convex Hamiltonian mollification**:
   - `Papers.«arxiv-2512.24051».mollifyHamiltonian`, `contDiff_mollifyHamiltonian`,
     `convexOn_mollifyHamiltonian`, `tendstoUniformlyOn_mollifyHamiltonian`,
     `gradient_mollifyHamiltonian`, `tendstoUniformlyOn_gradient_mollifyHamiltonian`,
     `norm_iteratedFDeriv_two_mollifyHamiltonian_le`,
     `norm_iteratedFDeriv_two_mollifyHamiltonian_diag_le`,
     `exists_uniform_bound_iteratedFDeriv_two_mollifyHamiltonian`,
     `isPositive_fderiv_gradient_mollifyHamiltonian`.
2. **Smooth sign approximation**:
   - `Papers.«arxiv-2512.24051».smoothSign`, `contDiff_smoothSign`, `abs_smoothSign_le_one`,
     `abs_sub_le_mul_smoothSign`, `smoothSign_neg`.
3. **Periodic space-time mollification**:
   - `Papers.«arxiv-2512.24051».spaceTimeExtend`, `spaceTimeMollify`,
     `contDiff_spaceTimeMollify`, `isLatticePeriodic_spaceTimeMollify`,
     `isPeriodicSemiConcaveDiff_spaceTimeMollify`, `abs_spaceTimeMollify_sub_le`,
     `norm_gradient_spaceTimeMollify_le`, `abs_deriv_spaceTimeMollify_le`,
     `ae_tendsto_timeDeriv_spaceTimeMollify`, `ae_tendsto_gradient_spaceTimeMollify`,
     `tendsto_l1_timeDeriv_spaceTimeMollify`, `tendsto_l1_gradient_spaceTimeMollify`.

## Source correspondence

- `error_et_adjoint_6.tex` (`arXiv:2512.24051v2`):
  - Section 4 (`\label{thm:stima_L1_finitediff}`, lines 384–496): smooth regularization of the
    Hamiltonian, terminal sign datum `\eqref{adjoint_d}`, and space-time Lipschitz trajectories.
  - Section 5 (`\label{thm:stima_L1_semilag}`, lines 723–827): smooth regularization for the
    forward conservative adjoint equation `\eqref{HJ_adjoint}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open TauCeti
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Smooth Convex Hamiltonian Mollification -/

section HamiltonianMollification

variable {d : ℕ}

/-- Smooth mollification of a Hamiltonian `H : EuclideanSpace ℝ (Fin d) → ℝ` by the shrinking
normalized bump kernel `ContDiffBump.shrinking (c := 0) one_pos n`. -/
def mollifyHamiltonian (H : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed volume ⋆[
    lsmul ℝ ℝ, volume] H

lemma mollifyHamiltonian_def (H : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    mollifyHamiltonian H n =
      (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed volume ⋆[
        lsmul ℝ ℝ, volume] H := by rfl

@[simp, grind =]
lemma mollifyHamiltonian_apply (H : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d)) :
    mollifyHamiltonian H n p =
      ∫ q, (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed
        volume q * H (p - q) := by rfl

/-- `mollifyHamiltonian H n` is `C^∞` whenever `H` is continuous. -/
theorem contDiff_mollifyHamiltonian {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : Continuous H)
    (n : ℕ) : ContDiff ℝ ∞ (mollifyHamiltonian H n) :=
  (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos
    n).hasCompactSupport_normed.contDiff_convolution_left _
    (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).contDiff_normed
    hH.locallyIntegrable

/-- Uniform modulus bound on `closedBall 0 R` for `mollifyHamiltonian H n` from a bound on
`closedBall 0 (R + 1)`. -/
theorem abs_mollifyHamiltonian_le {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {R M₀ : ℝ} (hM₀ : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1), |H q| ≤ M₀)
    (n : ℕ) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ closedBall 0 R) :
    |mollifyHamiltonian H n p| ≤ M₀ := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n
  rw [mollifyHamiltonian_apply, ← Real.norm_eq_abs]
  have hint : Integrable (fun q ↦ ρ.normed volume q * M₀) := ρ.integrable_normed.mul_const M₀
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun q ↦ ?_)).trans_eq ?_
  · by_cases hq : ρ.normed volume q = 0
    · simp [ρ, hq]
    · have hqb : q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ.rOut := by
        rw [← ρ.support_normed_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))]
        exact Function.mem_support.mpr hq
      have hmem : p - q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
        rw [mem_ball_zero_iff, ContDiffBump.rOut_shrinking] at hqb
        rw [mem_closedBall_zero_iff]
        exact (norm_sub_le p q).trans (add_le_add (mem_closedBall_zero_iff.mp hp)
          (hqb.le.trans (div_le_self zero_le_one (by linarith))))
      rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed q), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM₀ (p - q) hmem) (ρ.nonneg_normed q)
  · rw [integral_mul_const, ρ.integral_normed, one_mul]

/-- `mollifyHamiltonian H n` preserves global convexity on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_mollifyHamiltonian {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ConvexOn ℝ Set.univ H) (n : ℕ) : ConvexOn ℝ Set.univ (mollifyHamiltonian H n) := by
  have hH_cont : Continuous H := continuousOn_univ.mp (hH.continuousOn isOpen_univ)
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n
  have hex := ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) (μ := volume) ρ.integrable_normed.locallyIntegrable hH_cont
  have hi (z : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun q ↦ ρ.normed volume q * H (z - q)) := by
    simpa [lsmul_apply, smul_eq_mul] using (hex z).integrable
  have hcomb (q : EuclideanSpace ℝ (Fin d)) :
      (a • p₁ + b • p₂) - q = a • (p₁ - q) + b • (p₂ - q) := by
    calc
      (a • p₁ + b • p₂) - q = (a • p₁ + b • p₂) - (a + b) • q := by rw [hab, one_smul]
      _ = a • (p₁ - q) + b • (p₂ - q) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hpt (q : EuclideanSpace ℝ (Fin d)) :
      ρ.normed volume q * H ((a • p₁ + b • p₂) - q) ≤
        a * (ρ.normed volume q * H (p₁ - q)) + b * (ρ.normed volume q * H (p₂ - q)) := by
    rw [hcomb]
    have hcv := hH.2 (mem_univ (p₁ - q)) (mem_univ (p₂ - q)) ha hb hab
    have hnn : 0 ≤ ρ.normed volume q := ρ.nonneg_normed q
    have hmul := mul_le_mul_of_nonneg_left hcv hnn
    simpa only [smul_eq_mul] using hmul.trans_eq (by ring)
  have hrhs : Integrable (fun q ↦
      a * (ρ.normed volume q * H (p₁ - q)) + b * (ρ.normed volume q * H (p₂ - q))) :=
    ((hi p₁).const_mul a).add ((hi p₂).const_mul b)
  simp only [mollifyHamiltonian_apply, smul_eq_mul]
  refine (integral_mono (hi (a • p₁ + b • p₂)) hrhs hpt).trans_eq ?_
  rw [integral_add ((hi p₁).const_mul a) ((hi p₂).const_mul b),
    integral_const_mul, integral_const_mul]

/-- `mollifyHamiltonian H n` converges uniformly to `H` on every closed ball `closedBall 0 R`. -/
theorem tendstoUniformlyOn_mollifyHamiltonian {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : Continuous H) (R : ℝ) :
    TendstoUniformlyOn (mollifyHamiltonian H) H atTop (closedBall 0 R) := by
  have huc : UniformContinuousOn H (thickening 1 (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).uniformContinuousOn_of_continuous
      hH.continuousOn |>.mono fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
        rw [mem_closedBall_zero_iff] at hy ⊢
        calc
          ‖x‖ ≤ dist x y + ‖y‖ := by
            simpa [dist_zero_right] using dist_triangle x y 0
          _ ≤ 1 + R := add_le_add hxy.le hy
          _ = R + 1 := add_comm 1 R
  exact ContDiffBump.tendstoUniformlyOn_normed_convolution (ContDiffBump.tendsto_rOut_shrinking
    one_pos) one_pos huc hH.aestronglyMeasurable

private lemma fderiv_normed_convolution_of_contDiff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ 1 f)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x =
      (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ f) x := by
  have hweak : TauCeti.HasWeakFDerivOn volume ⊤ f (fderiv ℝ f) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hf.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun y _ ↦ hf.differentiable one_ne_zero y
  have hfd := hweak.fderiv_convolution_right hf.continuous.locallyIntegrable
    (hf.continuous_fderiv one_ne_zero).locallyIntegrable (ρ.normed volume) ρ.contDiff_normed
    ρ.hasCompactSupport_normed x fun _ _ ↦ trivial
  rwa [convolution_flip (L := lsmul ℝ ℝ), convolution_flip (L := lsmul ℝ ℝ)] at hfd

/-- The gradient of `mollifyHamiltonian H n` is the mollification of `gradient H`. -/
theorem gradient_mollifyHamiltonian {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 1 H)
    (n : ℕ) (p : EuclideanSpace ℝ (Fin d)) :
    gradient (mollifyHamiltonian H n) p =
      ((ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed volume ⋆[
        lsmul ℝ ℝ, volume] gradient H) p := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n
  have hex : ConvolutionExistsAt (ρ.normed volume) (fderiv ℝ H) p (lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right _
      ρ.integrable_normed.locallyIntegrable (hH.continuous_fderiv one_ne_zero) p
  rw [gradient, mollifyHamiltonian_def, fderiv_normed_convolution_of_contDiff hH ρ p]
  have hcomp := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
    ).convolution_lsmul_comp_comm hex
  exact hcomp.symm

/-- `gradient (mollifyHamiltonian H n)` converges uniformly to `gradient H` on every closed
ball `closedBall 0 R` when `H` is `C¹`. -/
theorem tendstoUniformlyOn_gradient_mollifyHamiltonian {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 1 H) (R : ℝ) :
    TendstoUniformlyOn (fun n ↦ gradient (mollifyHamiltonian H n)) (gradient H) atTop
      (closedBall 0 R) := by
  have hg_cont : Continuous (gradient H) := hH.continuous_gradient one_ne_zero
  have huc : UniformContinuousOn (gradient H)
      (thickening 1 (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).uniformContinuousOn_of_continuous
      hg_cont.continuousOn |>.mono fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
        rw [mem_closedBall_zero_iff] at hy ⊢
        calc
          ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_zero_right] using dist_triangle x y 0
          _ ≤ 1 + R := add_le_add hxy.le hy
          _ = R + 1 := add_comm 1 R
  have ht := ContDiffBump.tendstoUniformlyOn_normed_convolution
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ContDiffBump.tendsto_rOut_shrinking one_pos) one_pos huc hg_cont.aestronglyMeasurable
  exact ht.congr (Eventually.of_forall fun n x _ ↦ (gradient_mollifyHamiltonian hH n x).symm)

private lemma iteratedFDeriv_two_mollifyHamiltonian_eq_integral
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 2 H) (n : ℕ)
    (p v w : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (mollifyHamiltonian H n) p ![v, w] =
      ∫ q, (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed
        volume q * iteratedFDeriv ℝ 2 H (p - q) ![v, w] := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n
  have h1 : fderiv ℝ (mollifyHamiltonian H n) = ρ.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ H :=
    funext fun x ↦ fderiv_normed_convolution_of_contDiff (hH.of_le (by norm_num)) ρ x
  have hH1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
  have h2 : fderiv ℝ (fderiv ℝ (mollifyHamiltonian H n)) p =
      (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (fderiv ℝ H)) p := by
    rw [h1]; exact fderiv_normed_convolution_of_contDiff hH1 ρ p
  have hex1 : ConvolutionExistsAt (ρ.normed volume) (fderiv ℝ (fderiv ℝ H)) p (lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right _
      ρ.integrable_normed.locallyIntegrable (hH1.continuous_fderiv one_ne_zero) p
  have hev1 : (fderiv ℝ (fderiv ℝ (mollifyHamiltonian H n)) p v) =
      ∫ q, ρ.normed volume q • fderiv ℝ (fderiv ℝ H) (p - q) v := by
    rw [h2, convolution_def]
    simpa [lsmul_apply, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v).integral_comp_comm
        hex1.integrable).symm
  have hex2 : Integrable (fun q ↦ ρ.normed volume q • fderiv ℝ (fderiv ℝ H) (p - q) v) := by
    simpa [lsmul_apply] using
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v).integrable_comp
        hex1.integrable)
  have hev2 : fderiv ℝ (fderiv ℝ (mollifyHamiltonian H n)) p v w =
      ∫ q, ρ.normed volume q * fderiv ℝ (fderiv ℝ H) (p - q) v w := by
    rw [hev1]
    simpa [smul_eq_mul, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hex2).symm
  simpa only [ρ, _root_.iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hev2

/-- Uniform operator-norm second-derivative bound on `closedBall 0 R` for `mollifyHamiltonian`,
preserving any bound `M₂` valid for `H` on `closedBall 0 (R + 1)`. -/
theorem norm_iteratedFDeriv_two_mollifyHamiltonian_le {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 2 H) {R M₂ : ℝ}
    (hM₂ : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1), ‖iteratedFDeriv ℝ 2 H q‖ ≤ M₂)
    (n : ℕ) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ closedBall 0 R) :
    ‖iteratedFDeriv ℝ 2 (mollifyHamiltonian H n) p‖ ≤ M₂ := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n
  have hball : ∀ q ∈ Function.support (ρ.normed volume), p - q ∈ closedBall 0 (R + 1) := by
    intro q hq
    have hqb : q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ.rOut := by
      rwa [← ρ.support_normed_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))]
    rw [mem_ball_zero_iff, ContDiffBump.rOut_shrinking] at hqb
    rw [mem_closedBall_zero_iff]
    have hq1 : ‖q‖ ≤ 1 := hqb.le.trans (div_le_self zero_le_one (by linarith))
    exact (norm_sub_le p q).trans (add_le_add (mem_closedBall_zero_iff.mp hp) hq1)
  have hM₂_nonneg : 0 ≤ M₂ := by
    have hq0 : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
      rw [mem_closedBall_zero_iff]
      exact (mem_closedBall_zero_iff.mp hp).trans (by linarith)
    exact (norm_nonneg _).trans (hM₂ p hq0)
  refine ContinuousMultilinearMap.opNorm_le_bound hM₂_nonneg fun m ↦ ?_
  have hm_eq : m = ![m 0, m 1] := by
    ext i; fin_cases i <;> rfl
  rw [hm_eq, iteratedFDeriv_two_mollifyHamiltonian_eq_integral hH n p (m 0) (m 1), Real.norm_eq_abs]
  have hint : Integrable (fun q ↦ ρ.normed volume q * (M₂ * ‖m 0‖ * ‖m 1‖)) :=
    ρ.integrable_normed.mul_const _
  have hpt : ∀ q, ‖ρ.normed volume q * iteratedFDeriv ℝ 2 H (p - q) ![m 0, m 1]‖ ≤
      ρ.normed volume q * (M₂ * ‖m 0‖ * ‖m 1‖) := fun q ↦ by
    by_cases hq : ρ.normed volume q = 0
    · simp [ρ, hq]
    · have hmem := hball q (Function.mem_support.mpr hq)
      rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed q)]
      refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed q)
      have h1 := (iteratedFDeriv ℝ 2 H (p - q)).le_opNorm ![m 0, m 1]
      have hprod : (∏ i : Fin 2, ‖(![m 0, m 1] : Fin 2 → EuclideanSpace ℝ (Fin d)) i‖) =
          ‖m 0‖ * ‖m 1‖ := by simp [Fin.prod_univ_two]
      rw [hprod] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_right (hM₂ (p - q) hmem) (by positivity))).trans_eq
        (mul_assoc _ _ _).symm
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_mul_const, ρ.integral_normed, one_mul]
  simp [Fin.prod_univ_two, mul_assoc]

/-- Uniform directional quadratic-form bound `‖D² Hₙ(p)[v, v]‖ ≤ M₂ * ‖v‖ ^ 2` on
`closedBall 0 R`, preserving any quadratic-form bound `M₂` valid for `H` on
`closedBall 0 (R + 1)`. -/
theorem norm_iteratedFDeriv_two_mollifyHamiltonian_diag_le {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 2 H) {R M₂ : ℝ}
    (hM₂ : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      ∀ v : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 2 H q ![v, v]‖ ≤ M₂ * ‖v‖ ^ 2)
    (n : ℕ) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ closedBall 0 R)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 2 (mollifyHamiltonian H n) p ![v, v]‖ ≤ M₂ * ‖v‖ ^ 2 := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n
  rw [iteratedFDeriv_two_mollifyHamiltonian_eq_integral hH n p v v]
  have hint : Integrable (fun q ↦ ρ.normed volume q * (M₂ * ‖v‖ ^ 2)) :=
    ρ.integrable_normed.mul_const _
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun q ↦ ?_)).trans_eq ?_
  · by_cases hq : ρ.normed volume q = 0
    · simp [ρ, hq]
    · have hqs : q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ.rOut := by
        rw [← ρ.support_normed_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))]
        exact Function.mem_support.mpr hq
      have hmem : p - q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
        rw [mem_ball_zero_iff, ContDiffBump.rOut_shrinking] at hqs
        rw [mem_closedBall_zero_iff]
        exact (norm_sub_le p q).trans (add_le_add (mem_closedBall_zero_iff.mp hp)
          (hqs.le.trans (div_le_self zero_le_one (by linarith))))
      rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed q)]
      exact mul_le_mul_of_nonneg_left (hM₂ (p - q) hmem v) (ρ.nonneg_normed q)
  · rw [integral_mul_const, ρ.integral_normed, one_mul]

/-- Existence of a smoothing-independent bound `M₂ ≥ 0` on `closedBall 0 R` for the second
derivatives of `mollifyHamiltonian H n` when `H` is `C²`. -/
theorem exists_uniform_bound_iteratedFDeriv_two_mollifyHamiltonian
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 2 H) (R : ℝ) :
    ∃ M₂ ≥ 0, ∀ n, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ v : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ 2 (mollifyHamiltonian H n) p ![v, v]‖ ≤ M₂ * ‖v‖ ^ 2 := by
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).exists_bound_of_continuousOn
      (hH.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun n p hp v ↦ ?_⟩
  refine norm_iteratedFDeriv_two_mollifyHamiltonian_diag_le hH (R := R) (M₂ := max M 0)
    (fun q hq w ↦ ?_) n hp v
  have h1 := (iteratedFDeriv ℝ 2 H q).le_opNorm ![w, w]
  have hprod : (∏ i : Fin 2, ‖(![w, w] : Fin 2 → EuclideanSpace ℝ (Fin d)) i‖) = ‖w‖ ^ 2 := by
    simp [Fin.prod_univ_two, sq]
  rw [hprod] at h1
  have hnorm : ‖iteratedFDeriv ℝ 2 H q‖ ≤ max M 0 :=
    (hM q hq).trans (le_max_left _ _)
  exact h1.trans (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))

/-- For convex `H`, the Hessian linear operator `fderiv ℝ (gradient (mollifyHamiltonian H n)) p`
is symmetric and positive semidefinite at every point `p`. -/
theorem isPositive_fderiv_gradient_mollifyHamiltonian {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ConvexOn ℝ Set.univ H) (n : ℕ) (p : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (gradient (mollifyHamiltonian H n)) p :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsPositive := by
  have hH_cont : Continuous H := continuousOn_univ.mp (hH.continuousOn isOpen_univ)
  have hcd := contDiff_mollifyHamiltonian hH_cont n
  exact (convexOn_mollifyHamiltonian hH n).isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Eventually.of_forall fun y ↦ hcd.differentiable (by simp) y)
    ((hcd.gradient_right (m := 1) (by simp)).differentiable one_ne_zero p).hasFDerivAt

end HamiltonianMollification

/-! ### 2. Smooth Sign and Space-Time Mollification -/

section SmoothSign

/-- Smooth odd approximation `s ↦ s / √(s^2 + eps^2)` to the sign function. -/
def smoothSign (eps s : ℝ) : ℝ := s / Real.sqrt (s ^ 2 + eps ^ 2)

lemma smoothSign_def (eps s : ℝ) : smoothSign eps s = s / Real.sqrt (s ^ 2 + eps ^ 2) := by rfl

@[simp]
lemma smoothSign_zero (eps : ℝ) : smoothSign eps 0 = 0 := by
  simp [smoothSign]

/-- `smoothSign eps` is odd in its second argument. -/
theorem smoothSign_neg (eps s : ℝ) : smoothSign eps (-s) = -smoothSign eps s := by
  simp [smoothSign, neg_div]

/-- `smoothSign eps` is globally bounded in absolute value by `1`. -/
theorem abs_smoothSign_le_one (eps s : ℝ) : |smoothSign eps s| ≤ 1 := by
  rw [smoothSign_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases h0 : Real.sqrt (s ^ 2 + eps ^ 2) = 0
  · simp [h0]
  · refine (div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))).mpr ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Lower bound `|s| - |eps| ≤ s * smoothSign eps s`. -/
theorem abs_sub_le_mul_smoothSign (eps s : ℝ) : |s| - |eps| ≤ s * smoothSign eps s := by
  rw [smoothSign_def, mul_div_assoc', ← sq]
  by_cases h0 : Real.sqrt (s ^ 2 + eps ^ 2) = 0
  · have hsum : s ^ 2 + eps ^ 2 = 0 :=
      le_antisymm (Real.sqrt_eq_zero'.mp h0) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hs0 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg eps]
    have he0 : eps = 0 := by nlinarith [sq_nonneg s, sq_nonneg eps]
    simp [hs0, he0]
  · have hpos : 0 < Real.sqrt (s ^ 2 + eps ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hsq : Real.sqrt (s ^ 2 + eps ^ 2) ^ 2 = s ^ 2 + eps ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h1 : |s| ≤ Real.sqrt (s ^ 2 + eps ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : eps ^ 2 / Real.sqrt (s ^ 2 + eps ^ 2) ≤ |eps| := by
      rw [div_le_iff₀ hpos]
      calc
        eps ^ 2 = |eps| * |eps| := by rw [← sq, sq_abs]
        _ ≤ |eps| * Real.sqrt (s ^ 2 + eps ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hid : s ^ 2 / Real.sqrt (s ^ 2 + eps ^ 2) =
        Real.sqrt (s ^ 2 + eps ^ 2) - eps ^ 2 / Real.sqrt (s ^ 2 + eps ^ 2) := by
      field_simp [hpos.ne']
      linarith [hsq]
    linarith

/-- For any `eps ≠ 0`, `smoothSign eps` is `C^∞`. -/
theorem contDiff_smoothSign {eps : ℝ} (heps : eps ≠ 0) : ContDiff ℝ ∞ (smoothSign eps) := by
  have hden : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.sqrt (s ^ 2 + eps ^ 2)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity
  exact contDiff_id.div hden fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

end SmoothSign

section SpaceTimeMollification

variable {d : ℕ}

local instance instIsAddHaarMeasureVolumeSpaceTime :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Space-time extension of `u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` outside `[t₀, t₁]` via
`Set.projIcc`. -/
def spaceTimeExtend (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t₀ t₁ : ℝ)
    (q : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if ht : t₀ ≤ t₁ then u (Set.projIcc t₀ t₁ ht q.2 : ℝ) q.1 else u t₀ q.1

lemma spaceTimeExtend_def (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t₀ t₁ : ℝ)
    (q : EuclideanSpace ℝ (Fin d) × ℝ) :
    spaceTimeExtend u t₀ t₁ q =
      if ht : t₀ ≤ t₁ then u (Set.projIcc t₀ t₁ ht q.2 : ℝ) q.1 else u t₀ q.1 := by rfl

lemma spaceTimeExtend_eq_of_le {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (q : EuclideanSpace ℝ (Fin d) × ℝ) :
    spaceTimeExtend u t₀ t₁ q = u (Set.projIcc t₀ t₁ ht q.2 : ℝ) q.1 := by
  simp [spaceTimeExtend, ht]

/-- Smooth space-time mollification on `EuclideanSpace ℝ (Fin d) × ℝ` of a function `u t x`
extended constantly outside `[t₀, t₁]` via `Set.projIcc`. -/
def spaceTimeMollify (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t₀ t₁ : ℝ) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ((ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) one_pos k).normed volume ⋆[
    lsmul ℝ ℝ, volume] spaceTimeExtend u t₀ t₁) p

lemma spaceTimeMollify_def (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t₀ t₁ : ℝ) (k : ℕ) :
    spaceTimeMollify u t₀ t₁ k =
      (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) one_pos k).normed
        volume ⋆[lsmul ℝ ℝ, volume] spaceTimeExtend u t₀ t₁ := by rfl

private lemma abs_projIcc_sub_projIcc_le {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (s r : ℝ) :
    |(Set.projIcc t₀ t₁ ht s : ℝ) - (Set.projIcc t₀ t₁ ht r : ℝ)| ≤ |s - r| := by
  have hs_val : (Set.projIcc t₀ t₁ ht s : ℝ) = max t₀ (min t₁ s) := by rw [Set.projIcc]
  have hr_val : (Set.projIcc t₀ t₁ ht r : ℝ) = max t₀ (min t₁ r) := by rw [Set.projIcc]
  rw [hs_val, hr_val]
  exact (abs_max_sub_max_le_max t₀ (min t₁ s) t₀ (min t₁ r)).trans <|
    max_le (by simp) ((abs_min_sub_min_le_max t₁ s t₁ r).trans (max_le (by simp) le_rfl))

private lemma continuous_spaceTimeExtend {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁)
    (hu : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2) (Icc t₀ t₁ ×ˢ univ)) :
    Continuous (spaceTimeExtend u t₀ t₁) := by
  have heq : spaceTimeExtend u t₀ t₁ =
      fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ u (Set.projIcc t₀ t₁ ht q.2 : ℝ) q.1 :=
    funext (spaceTimeExtend_eq_of_le ht)
  rw [heq]
  have hmaps : MapsTo (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((Set.projIcc t₀ t₁ ht q.2 : ℝ), q.1)) univ (Icc t₀ t₁ ×ˢ univ) :=
    fun q _ ↦ ⟨(Set.projIcc t₀ t₁ ht q.2).2, mem_univ _⟩
  exact continuousOn_univ.mp (hu.comp
    (((continuous_subtype_val.comp (continuous_projIcc (h := ht))).comp continuous_snd).prodMk
      continuous_fst).continuousOn hmaps)

private lemma lipschitzWith_spaceTimeExtend {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    LipschitzWith (Real.toNNReal (Kx + Kt)) (spaceTimeExtend u t₀ t₁) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (add_nonneg hKx hKt)]
  rw [spaceTimeExtend_eq_of_le ht p, spaceTimeExtend_eq_of_le ht q]
  have h1 := hu _ (Set.projIcc t₀ t₁ ht p.2).2 _ (Set.projIcc t₀ t₁ ht q.2).2 p.1 q.1
  have hpx : ‖p.1 - q.1‖ ≤ dist p q := by
    rw [← dist_eq_norm]; exact le_max_left _ _
  have hpt : |(Set.projIcc t₀ t₁ ht p.2 : ℝ) - (Set.projIcc t₀ t₁ ht q.2 : ℝ)| ≤ dist p q :=
    (abs_projIcc_sub_projIcc_le ht p.2 q.2).trans (by simp [Real.dist_eq, Prod.dist_eq])
  calc
    |u (Set.projIcc t₀ t₁ ht p.2 : ℝ) p.1 - u (Set.projIcc t₀ t₁ ht q.2 : ℝ) q.1|
      ≤ Kx * ‖p.1 - q.1‖ +
          Kt * |(Set.projIcc t₀ t₁ ht p.2 : ℝ) - (Set.projIcc t₀ t₁ ht q.2 : ℝ)| := h1
    _ ≤ Kx * dist p q + Kt * dist p q :=
        add_le_add (mul_le_mul_of_nonneg_left hpx hKx) (mul_le_mul_of_nonneg_left hpt hKt)
    _ = (Kx + Kt) * dist p q := by ring

/-- Joint continuity on `Icc t₀ t₁ ×ˢ univ` for space-time Lipschitz trajectories. -/
theorem continuousOn_of_spaceTimeLip {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ t₁ Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2) (Icc t₀ t₁ ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, x⟩ ⟨ht_mem, _⟩ ε hε
  refine ⟨ε / (Kx + Kt + 1), div_pos hε (by linarith), ?_⟩
  rintro ⟨s, y⟩ ⟨hs_mem, _⟩ hdist
  have h1 := hu s hs_mem t ht_mem y x
  have hxy : ‖y - x‖ < ε / (Kx + Kt + 1) :=
    (le_max_right (dist s t) (dist y x)).trans_lt
      (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hts : |s - t| < ε / (Kx + Kt + 1) :=
    (le_max_left (dist s t) (dist y x)).trans_lt
      (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
  rw [Real.dist_eq]
  calc
    |u s y - u t x| ≤ Kx * ‖y - x‖ + Kt * |s - t| := h1
    _ ≤ (Kx + Kt) * (ε / (Kx + Kt + 1)) := by
        nlinarith [mul_le_mul_of_nonneg_left hxy.le hKx, mul_le_mul_of_nonneg_left hts.le hKt]
    _ < (Kx + Kt + 1) * (ε / (Kx + Kt + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma isLatticePeriodic_spaceTimeExtend {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu : ∀ t ∈ Icc t₀ t₁, Dynamics.IsLatticePeriodic (u t)) (t : ℝ) :
    Dynamics.IsLatticePeriodic (fun x ↦ spaceTimeExtend u t₀ t₁ (x, t)) := fun x m ↦ by
  dsimp only
  rw [spaceTimeExtend_eq_of_le ht, spaceTimeExtend_eq_of_le ht]
  exact hu _ (Set.projIcc t₀ t₁ ht t).2 x m

/-- `spaceTimeMollify u t₀ t₁ k` is `C^∞` on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem contDiff_spaceTimeMollify {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁)
    (hu : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2) (Icc t₀ t₁ ×ˢ univ))
    (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u t₀ t₁ k) :=
  (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) one_pos
    k).hasCompactSupport_normed.contDiff_convolution_left _
    (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) one_pos k).contDiff_normed
    (continuous_spaceTimeExtend ht hu).locallyIntegrable

/-- Spatial lattice periodicity is preserved on every time slice of `spaceTimeMollify`. -/
theorem isLatticePeriodic_spaceTimeMollify {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu : ∀ t ∈ Icc t₀ t₁, Dynamics.IsLatticePeriodic (u t)) (k : ℕ) (t : ℝ) :
    Dynamics.IsLatticePeriodic (fun x ↦ spaceTimeMollify u t₀ t₁ k (x, t)) := fun x m ↦ by
  simp only [spaceTimeMollify_def, convolution_def, lsmul_apply, smul_eq_mul,
    Dynamics.intShift_def]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hshift : (x + Dynamics.intLatticeVec m, t) - q =
      (Dynamics.intShift m (x - q.1), t - q.2) := by
    ext <;> simp [Dynamics.intShift_def]; abel
  congr 1
  rw [hshift, show (x, t) - q = (x - q.1, t - q.2) from rfl]
  exact isLatticePeriodic_spaceTimeExtend ht hu (t - q.2) (x - q.1) m

/-- Spatial `IsPeriodicSemiConcaveDiff C` is preserved on every time slice of
`spaceTimeMollify`. -/
theorem isPeriodicSemiConcaveDiff_spaceTimeMollify {C : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2)
      (Icc t₀ t₁ ×ˢ univ))
    (hu_sc : ∀ t ∈ Icc t₀ t₁, Dynamics.IsPeriodicSemiConcaveDiff C (u t)) (k : ℕ) (t : ℝ) :
    Dynamics.IsPeriodicSemiConcaveDiff C (fun x ↦ spaceTimeMollify u t₀ t₁ k (x, t)) := by
  refine ⟨isLatticePeriodic_spaceTimeMollify ht (fun s hs ↦ (hu_sc s hs).1) k t, fun x y ↦ ?_⟩
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) one_pos k
  have hex := ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) (μ := volume) ρ.integrable_normed.locallyIntegrable
    (continuous_spaceTimeExtend ht hu_cont)
  have hi (z : EuclideanSpace ℝ (Fin d) × ℝ) :
      Integrable (fun q ↦ ρ.normed volume q * spaceTimeExtend u t₀ t₁ (z - q)) := by
    simpa [lsmul_apply, smul_eq_mul] using (hex z).integrable
  have hdiff (q : EuclideanSpace ℝ (Fin d) × ℝ) :
      spaceTimeExtend u t₀ t₁ ((x + y, t) - q) + spaceTimeExtend u t₀ t₁ ((x - y, t) - q) -
          2 * spaceTimeExtend u t₀ t₁ ((x, t) - q) ≤ C * ‖y‖ ^ 2 := by
    rw [spaceTimeExtend_eq_of_le ht, spaceTimeExtend_eq_of_le ht, spaceTimeExtend_eq_of_le ht]
    simp only [Prod.fst_sub, Prod.snd_sub]
    have hrew1 : x + y - q.1 = x - q.1 + y := by abel
    have hrew2 : x - y - q.1 = x - q.1 - y := by abel
    rw [hrew1, hrew2]
    exact (hu_sc _ (Set.projIcc t₀ t₁ ht (t - q.2)).2).2 (x - q.1) y
  have hrew (q : EuclideanSpace ℝ (Fin d) × ℝ) :
      ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x + y, t) - q) +
          ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x - y, t) - q) -
          2 * (ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x, t) - q)) =
        ρ.normed volume q * (spaceTimeExtend u t₀ t₁ ((x + y, t) - q) +
          spaceTimeExtend u t₀ t₁ ((x - y, t) - q) - 2 * spaceTimeExtend u t₀ t₁ ((x, t) - q)) := by
    ring
  have h12 : Integrable (fun q ↦
      ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x + y, t) - q) +
        ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x - y, t) - q)) :=
    (hi (x + y, t)).add (hi (x - y, t))
  have hint_diff : Integrable (fun q ↦ ρ.normed volume q *
      (spaceTimeExtend u t₀ t₁ ((x + y, t) - q) +
        spaceTimeExtend u t₀ t₁ ((x - y, t) - q) - 2 * spaceTimeExtend u t₀ t₁ ((x, t) - q))) :=
    (h12.sub ((hi (x, t)).const_mul 2)).congr (Eventually.of_forall hrew)
  have hsum : ∫ q, ρ.normed volume q * (spaceTimeExtend u t₀ t₁ ((x + y, t) - q) +
        spaceTimeExtend u t₀ t₁ ((x - y, t) - q) - 2 * spaceTimeExtend u t₀ t₁ ((x, t) - q)) =
      (∫ q, ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x + y, t) - q)) +
        (∫ q, ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x - y, t) - q)) -
        2 * ∫ q, ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x, t) - q) := by
    calc
      _ = ∫ q, ((ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x + y, t) - q) +
            ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x - y, t) - q)) -
            2 * (ρ.normed volume q * spaceTimeExtend u t₀ t₁ ((x, t) - q))) :=
          integral_congr_ae (Eventually.of_forall fun q ↦ (hrew q).symm)
      _ = _ := by
          rw [integral_sub h12 ((hi (x, t)).const_mul 2),
            integral_add (hi (x + y, t)) (hi (x - y, t)), integral_const_mul]
  simp only [spaceTimeMollify_def, convolution_def, lsmul_apply, smul_eq_mul]
  rw [← hsum]
  exact (integral_mono hint_diff (ρ.integrable_normed.mul_const _) fun q ↦
    mul_le_mul_of_nonneg_left (hdiff q) (ρ.nonneg_normed q)).trans_eq
    (by rw [integral_mul_const, ρ.integral_normed, one_mul])

/-- Uniform approximation error `|u_k(x, t) - u(t, x)| ≤ (Kx + Kt) / (k + 1)` on `[t₀, t₁]`. -/
theorem abs_spaceTimeMollify_sub_le {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht_mem : t ∈ Icc t₀ t₁) :
    |spaceTimeMollify u t₀ t₁ k (x, t) - u t x| ≤ (Kx + Kt) / ((k : ℝ) + 1) := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) one_pos k
  have hLip := lipschitzWith_spaceTimeExtend ht hKx hKt hu
  have hext : spaceTimeExtend u t₀ t₁ (x, t) = u t x := by
    rw [spaceTimeExtend_eq_of_le ht, Set.projIcc_of_mem ht ht_mem]
  rw [← hext, spaceTimeMollify_def]
  simpa only [Real.dist_eq] using ρ.dist_normed_convolution_le (μ := volume)
    hLip.continuous.aestronglyMeasurable fun q hq ↦ by
      rw [Metric.mem_ball, ContDiffBump.rOut_shrinking] at hq
      calc
        dist (spaceTimeExtend u t₀ t₁ q) (spaceTimeExtend u t₀ t₁ (x, t))
          ≤ (Real.toNNReal (Kx + Kt) : ℝ) * dist q (x, t) := hLip.dist_le_mul q (x, t)
        _ = (Kx + Kt) * dist q (x, t) := by rw [Real.coe_toNNReal _ (add_nonneg hKx hKt)]
        _ ≤ (Kx + Kt) * (1 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hq.le (add_nonneg hKx hKt)
        _ = (Kx + Kt) / ((k : ℝ) + 1) := by ring

/-- The spatial gradient of `spaceTimeMollify` is bounded uniformly by the spatial Lipschitz
constant `Kx`. -/
theorem norm_gradient_spaceTimeMollify_le {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, t)) x‖ ≤ Kx := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) one_pos k
  have hLip := lipschitzWith_spaceTimeExtend ht hKx hKt hu
  have hcd : ContDiff ℝ ∞ (spaceTimeMollify u t₀ t₁ k) :=
    contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu) k
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  refine opNorm_le_bound _ hKx fun w ↦ ?_
  have hslice : HasFDerivAt (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, t))
      ((fderiv ℝ (spaceTimeMollify u t₀ t₁ k) (x, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) x :=
    (hcd.differentiable (by simp) (x, t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  rw [hslice.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    Real.norm_eq_abs, abs_le]
  have hle : ∀ z : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (spaceTimeMollify u t₀ t₁ k) (x, t) (z, 0) ≤ Kx * ‖z‖ := fun z ↦ by
    rw [spaceTimeMollify_def]
    refine ρ.hasCompactSupport_normed.fderiv_convolution_left_apply_le
      ρ.contDiff_normed ρ.nonneg_normed ρ.integral_normed
      hLip.continuous.locallyIntegrable ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) q _
    rw [spaceTimeExtend_eq_of_le ht, spaceTimeExtend_eq_of_le ht]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      Prod.fst_sub, Prod.snd_sub]
    have hdiff := hu _ (Set.projIcc t₀ t₁ ht (t - q.2)).2 _ (Set.projIcc t₀ t₁ ht (t - q.2)).2
      (x - q.1 + s • z) (x - q.1)
    rw [sub_self, abs_zero, mul_zero, add_zero, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le] at hdiff
    linarith [(abs_le.mp hdiff).2]
  have hneg : -(Kx * ‖w‖) ≤ fderiv ℝ (spaceTimeMollify u t₀ t₁ k) (x, t) (w, 0) := by
    have h1 := hle (-w)
    rw [norm_neg, show (-w, (0 : ℝ)) = -((w, (0 : ℝ))) by ext <;> simp, map_neg] at h1
    linarith
  exact ⟨hneg, hle w⟩

/-- The time derivative of `spaceTimeMollify` is bounded uniformly by the temporal Lipschitz
constant `Kt`. -/
theorem abs_deriv_spaceTimeMollify_le {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    |deriv (fun s ↦ spaceTimeMollify u t₀ t₁ k (x, s)) t| ≤ Kt := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) one_pos k
  have hLip := lipschitzWith_spaceTimeExtend ht hKx hKt hu
  have hcd : ContDiff ℝ ∞ (spaceTimeMollify u t₀ t₁ k) :=
    contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu) k
  have hd : HasDerivAt (fun s ↦ spaceTimeMollify u t₀ t₁ k (x, s))
      (fderiv ℝ (spaceTimeMollify u t₀ t₁ k) (x, t) (0, 1)) t :=
    (hcd.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  rw [hd.deriv, abs_le]
  have hle : ∀ c : ℝ, |c| = 1 →
      fderiv ℝ (spaceTimeMollify u t₀ t₁ k) (x, t) (0, c) ≤ Kt := fun c hc ↦ by
    rw [spaceTimeMollify_def]
    refine ρ.hasCompactSupport_normed.fderiv_convolution_left_apply_le
      ρ.contDiff_normed ρ.nonneg_normed ρ.integral_normed
      hLip.continuous.locallyIntegrable ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) q _
    rw [spaceTimeExtend_eq_of_le ht, spaceTimeExtend_eq_of_le ht]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    have hdiff := hu _ (Set.projIcc t₀ t₁ ht (t - q.2 + s * c)).2
      _ (Set.projIcc t₀ t₁ ht (t - q.2)).2 (x - q.1) (x - q.1)
    rw [sub_self, norm_zero, mul_zero, zero_add] at hdiff
    have hproj : |(Set.projIcc t₀ t₁ ht (t - q.2 + s * c) : ℝ) -
        (Set.projIcc t₀ t₁ ht (t - q.2) : ℝ)| ≤ s := by
      refine (abs_projIcc_sub_projIcc_le ht _ _).trans ?_
      rw [add_sub_cancel_left, abs_mul, hc, mul_one, abs_of_pos hs]
    linarith [(abs_le.mp hdiff).2, mul_le_mul_of_nonneg_left hproj hKt]
  have hneg : -Kt ≤ fderiv ℝ (spaceTimeMollify u t₀ t₁ k) (x, t) (0, 1) := by
    have h1 := hle (-1) (by simp)
    rw [show ((0 : EuclideanSpace ℝ (Fin d)), (-1 : ℝ)) = -(0, (1 : ℝ)) by ext <;> simp,
      map_neg] at h1
    linarith
  exact ⟨hneg, hle 1 (by simp)⟩

/-- Almost-everywhere convergence on `fundamentalCube d ×ˢ Ioo t₀ t₁` of the time derivative of
`spaceTimeMollify u` for space-time Lipschitz functions on `[t₀, t₁]`. -/
theorem ae_tendsto_timeDeriv_spaceTimeMollify {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × ℝ ∂volume.restrict (Dynamics.fundamentalCube d ×ˢ Ioo t₀ t₁),
      Tendsto (fun k ↦ deriv (fun s ↦ spaceTimeMollify u t₀ t₁ k (p.1, s)) p.2) atTop
        (𝓝 (deriv (fun s ↦ u s p.1) p.2)) := by
  let extU := spaceTimeExtend u t₀ t₁
  have hLip := lipschitzWith_spaceTimeExtend ht hKx hKt hu
  have hcd (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u t₀ t₁ k) :=
    contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu) k
  let v₀ : EuclideanSpace ℝ (Fin d) × ℝ := (0, 1)
  have hae_raw := hLip.ae_tendsto_fderiv_normed_convolution_apply
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ))) (C := 2)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ))
      (one_pos : (0 : ℝ) < 1))
    (Eventually.of_forall fun k ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn
      (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) (one_pos : (0 : ℝ) < 1) k).le) v₀
  have hrad := ae_restrict_of_ae (s := Dynamics.fundamentalCube d ×ˢ Ioo t₀ t₁)
    (hLip.ae_differentiableAt (μ := volume))
  have hmem := ae_restrict_mem (μ := (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))
    ((Dynamics.measurableSet_fundamentalCube (d := d)).prod (measurableSet_Ioo (a := t₀) (b := t₁)))
  filter_upwards [ae_restrict_of_ae hae_raw, hrad, hmem] with p hp hdp hp_mem
  have hderiv_eq (k : ℕ) :
      fderiv ℝ (spaceTimeMollify u t₀ t₁ k) p v₀ =
        deriv (fun s ↦ spaceTimeMollify u t₀ t₁ k (p.1, s)) p.2 :=
    (((hcd k).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
  have hline : lineDeriv ℝ extU p v₀ = deriv (fun s ↦ u s p.1) p.2 := by
    have hev : (fun s : ℝ ↦ extU (p.1, s)) =ᶠ[𝓝 p.2] fun s ↦ u s p.1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hp_mem.2] with s hs
      rw [show extU (p.1, s) = spaceTimeExtend u t₀ t₁ (p.1, s) from rfl,
        spaceTimeExtend_eq_of_le ht, Set.projIcc_of_mem ht (Ioo_subset_Icc_self hs)]
    have hp_fderiv : HasFDerivAt extU (fderiv ℝ extU p) (p.1, p.2) := hdp.hasFDerivAt
    have hd_ext : HasDerivAt (fun s ↦ extU (p.1, s)) (fderiv ℝ extU p v₀) p.2 :=
      hp_fderiv.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    rw [hdp.lineDeriv_eq_fderiv, ← hd_ext.deriv, hev.deriv_eq]
  have hp' : Tendsto (fun k ↦ fderiv ℝ (spaceTimeMollify u t₀ t₁ k) p v₀) atTop
      (𝓝 (lineDeriv ℝ extU p v₀)) := by
    simpa only [← spaceTimeMollify_def] using hp
  simpa only [hderiv_eq, hline] using hp'

/-- Almost-everywhere convergence on `fundamentalCube d ×ˢ Ioo t₀ t₁` of the spatial gradient of
`spaceTimeMollify u` for space-time Lipschitz functions on `[t₀, t₁]`. -/
theorem ae_tendsto_gradient_spaceTimeMollify {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × ℝ ∂volume.restrict (Dynamics.fundamentalCube d ×ˢ Ioo t₀ t₁),
      Tendsto (fun k ↦ gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2)) p.1) atTop
        (𝓝 (gradient (u p.2) p.1)) := by
  let extU := spaceTimeExtend u t₀ t₁
  have hLip := lipschitzWith_spaceTimeExtend ht hKx hKt hu
  have hcd (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u t₀ t₁ k) :=
    contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu) k
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let v (i : Fin d) : EuclideanSpace ℝ (Fin d) × ℝ := (e i, 0)
  have hcoord : ∀ᵐ p ∂volume.restrict (Dynamics.fundamentalCube d ×ˢ Ioo t₀ t₁), ∀ i : Fin d,
      Tendsto (fun k ↦ fderiv ℝ (spaceTimeMollify u t₀ t₁ k) p (v i)) atTop
        (𝓝 (lineDeriv ℝ extU p (v i))) := by
    rw [ae_all_iff]
    intro i
    exact ae_restrict_of_ae <| by
      simpa only [← spaceTimeMollify_def] using
        hLip.ae_tendsto_fderiv_normed_convolution_apply
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ))) (C := 2)
          (ContDiffBump.tendsto_rOut_shrinking (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ))
            (one_pos : (0 : ℝ) < 1))
          (Eventually.of_forall fun k ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn
            (c := (0 : EuclideanSpace ℝ (Fin d) × ℝ)) (one_pos : (0 : ℝ) < 1) k).le)
          (v i)
  have hrad := ae_restrict_of_ae (s := Dynamics.fundamentalCube d ×ˢ Ioo t₀ t₁)
    (hLip.ae_differentiableAt (μ := volume))
  have hmem := ae_restrict_mem (μ := (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))
    ((Dynamics.measurableSet_fundamentalCube (d := d)).prod (measurableSet_Ioo (a := t₀) (b := t₁)))
  have hgrad_repr (k : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2)) p.1 =
        ∑ i : Fin d, fderiv ℝ (spaceTimeMollify u t₀ t₁ k) p (v i) • e i := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hsum := b.sum_repr' (gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2)) p.1)
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b i = e i := by simp [b, e, EuclideanSpace.basisFun_apply]
    have hslice : HasFDerivAt (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2))
        ((fderiv ℝ (spaceTimeMollify u t₀ t₁ k) p).comp (ContinuousLinearMap.inl ℝ _ ℝ)) p.1 :=
      ((hcd k).differentiable (by simp) p).hasFDerivAt.comp p.1
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
    rw [hbi, real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      toDual_gradient (𝕜 := ℝ) (f := fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2)) (x := p.1),
      hslice.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  filter_upwards [hcoord, hrad, hmem] with p hp hdp hp_mem
  have hslice_eq : (fun y ↦ extU (y, p.2)) = u p.2 := funext fun y ↦ by
    rw [show extU (y, p.2) = spaceTimeExtend u t₀ t₁ (y, p.2) from rfl,
      spaceTimeExtend_eq_of_le ht, Set.projIcc_of_mem ht (Ioo_subset_Icc_self hp_mem.2)]
  have hslice_fderiv : HasFDerivAt (u p.2)
      ((fderiv ℝ extU p).comp (ContinuousLinearMap.inl ℝ _ ℝ)) p.1 := by
    rw [← hslice_eq]
    exact hdp.hasFDerivAt.comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
  have hg_eq : (∑ i : Fin d, lineDeriv ℝ extU p (v i) • e i) = gradient (u p.2) p.1 := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hsum := b.sum_repr' (gradient (u p.2) p.1)
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b i = e i := by simp [b, e, EuclideanSpace.basisFun_apply]
    have hline : lineDeriv ℝ extU p (v i) = inner ℝ (e i) (gradient (u p.2) p.1) := by
      rw [hdp.lineDeriv_eq_fderiv, real_inner_comm,
        ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
        toDual_gradient (𝕜 := ℝ) (f := u p.2) (x := p.1), hslice_fderiv.fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [hbi, hline]
  rw [← hg_eq]
  simp_rw [hgrad_repr _ p]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ (hp i).smul_const (e i)

/-- $L^1((t_0, t_1) \times Q)$ convergence of the time derivative of `spaceTimeMollify u` for
jointly space-time Lipschitz functions on `[t₀, t₁]`. -/
theorem tendsto_l1_timeDeriv_spaceTimeMollify {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    Tendsto (fun k ↦ ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        |deriv (fun s ↦ spaceTimeMollify u t₀ t₁ k (x, s)) t - deriv (fun s ↦ u s x) t|)
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · simp
  have hcd (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u t₀ t₁ k) :=
    contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu) k
  let Q : Set (EuclideanSpace ℝ (Fin d)) := Dynamics.fundamentalCube d
  let I : Set ℝ := Ioo t₀ t₁
  let μQ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Q
  let μI : Measure ℝ := volume.restrict I
  have hfinQ : IsFiniteMeasure μQ :=
    ⟨by rw [Measure.restrict_apply_univ, Dynamics.volume_fundamentalCube]; exact ENNReal.one_lt_top⟩
  have hfinI : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hprod_eq : μQ.prod μI = (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).restrict
      (Q ×ˢ I) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hae : ∀ᵐ p ∂(μQ.prod μI),
      Tendsto (fun k ↦ deriv (fun s ↦ spaceTimeMollify u t₀ t₁ k (p.1, s)) p.2) atTop
        (𝓝 (deriv (fun s ↦ u s p.1) p.2)) := by
    rw [hprod_eq]; exact ae_tendsto_timeDeriv_spaceTimeMollify ht hKx hKt hu
  have hm_f (k : ℕ) : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      deriv (fun s ↦ spaceTimeMollify u t₀ t₁ k (p.1, s)) p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        deriv (fun s ↦ spaceTimeMollify u t₀ t₁ k (p.1, s)) p.2) =
        fun p ↦ fderiv ℝ (spaceTimeMollify u t₀ t₁ k) p (0, 1) := funext fun p ↦ by
      exact (((hcd k).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    rw [heq]
    exact ((hcd k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hm_lim : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      deriv (fun s ↦ u s p.1) p.2) (μQ.prod μI) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hm_f k).aestronglyMeasurable) hae
  have hlim_bd : ∀ᵐ p ∂(μQ.prod μI), |deriv (fun s ↦ u s p.1) p.2| ≤ Kt := by
    filter_upwards [hae] with p hp
    exact le_of_tendsto hp.abs
      (Eventually.of_forall fun k ↦ abs_deriv_spaceTimeMollify_le ht hKx hKt hu k p.1 p.2)
  let G : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun k p ↦ |deriv (fun s ↦ spaceTimeMollify u t₀ t₁ k (p.1, s)) p.2 -
      deriv (fun s ↦ u s p.1) p.2|
  have hG_meas (k : ℕ) : AEStronglyMeasurable (G k) (μQ.prod μI) :=
    ((hm_f k).aestronglyMeasurable.sub hm_lim).norm
  have hG_bd (k : ℕ) : ∀ᵐ p ∂(μQ.prod μI), ‖G k p‖ ≤ 2 * Kt := by
    filter_upwards [hlim_bd] with p hp
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith [abs_deriv_spaceTimeMollify_le ht hKx hKt hu k p.1 p.2])
  have hG_int (k : ℕ) : Integrable (G k) (μQ.prod μI) :=
    (integrable_const (2 * Kt)).mono' (hG_meas k) (hG_bd k)
  have hG_ae : ∀ᵐ p ∂(μQ.prod μI), Tendsto (fun k ↦ G k p) atTop (𝓝 0) := by
    filter_upwards [hae] with p hp
    simpa [G, sub_self, abs_zero] using
      (hp.sub (tendsto_const_nhds (x := deriv (fun s ↦ u s p.1) p.2))).abs
  have htend : Tendsto (fun k ↦ ∫ p, G k p ∂(μQ.prod μI)) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Kt)
      hG_meas (integrable_const (2 * Kt)) hG_bd hG_ae
  refine htend.congr fun k ↦ ?_
  rw [integral_prod_symm _ (hG_int k), intervalIntegral.integral_of_le ht_lt.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- $L^1((t_0, t_1) \times Q)$ convergence of the spatial gradient of `spaceTimeMollify u` for
jointly space-time Lipschitz functions on `[t₀, t₁]`. -/
theorem tendsto_l1_gradient_spaceTimeMollify {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Kx Kt : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    Tendsto (fun k ↦ ∫ t in t₀..t₁, ∫ x in Dynamics.fundamentalCube d,
        ‖gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, t)) x - gradient (u t) x‖)
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · simp
  have hcd (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u t₀ t₁ k) :=
    contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu) k
  let Q : Set (EuclideanSpace ℝ (Fin d)) := Dynamics.fundamentalCube d
  let I : Set ℝ := Ioo t₀ t₁
  let μQ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Q
  let μI : Measure ℝ := volume.restrict I
  have hfinQ : IsFiniteMeasure μQ :=
    ⟨by rw [Measure.restrict_apply_univ, Dynamics.volume_fundamentalCube]; exact ENNReal.one_lt_top⟩
  have hfinI : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hprod_eq : μQ.prod μI = (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).restrict
      (Q ×ˢ I) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hae : ∀ᵐ p ∂(μQ.prod μI),
      Tendsto (fun k ↦ gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2)) p.1) atTop
        (𝓝 (gradient (u p.2) p.1)) := by
    rw [hprod_eq]; exact ae_tendsto_gradient_spaceTimeMollify ht hKx hKt hu
  have hm_uk (k : ℕ) :
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2)) p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2)) p.1) =
        fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((fderiv ℝ (spaceTimeMollify u t₀ t₁ k) p).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) := funext fun p ↦ by
      have hslice : HasFDerivAt (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2))
          ((fderiv ℝ (spaceTimeMollify u t₀ t₁ k) p).comp (ContinuousLinearMap.inl ℝ _ ℝ)) p.1 :=
        ((hcd k).differentiable (by simp) p).hasFDerivAt.comp p.1
          ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
      rw [gradient, hslice.fderiv]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (((hcd k).continuous_fderiv (by simp)).clm_comp continuous_const)
  have hm_g : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (u p.2) p.1) (μQ.prod μI) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hm_uk k).aestronglyMeasurable) hae
  have hg_bd : ∀ᵐ p ∂(μQ.prod μI), ‖gradient (u p.2) p.1‖ ≤ Kx := by
    filter_upwards [hae] with p hp
    exact le_of_tendsto hp.norm
      (Eventually.of_forall fun k ↦ norm_gradient_spaceTimeMollify_le ht hKx hKt hu k p.1 p.2)
  let G : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun k p ↦ ‖gradient (fun y ↦ spaceTimeMollify u t₀ t₁ k (y, p.2)) p.1 - gradient (u p.2) p.1‖
  have hG_meas (k : ℕ) : AEStronglyMeasurable (G k) (μQ.prod μI) :=
    ((hm_uk k).aestronglyMeasurable.sub hm_g).norm
  have hG_bd (k : ℕ) : ∀ᵐ p ∂(μQ.prod μI), ‖G k p‖ ≤ 2 * Kx := by
    filter_upwards [hg_bd] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans
      (by linarith [norm_gradient_spaceTimeMollify_le ht hKx hKt hu k p.1 p.2])
  have hG_int (k : ℕ) : Integrable (G k) (μQ.prod μI) :=
    (integrable_const (2 * Kx)).mono' (hG_meas k) (hG_bd k)
  have hG_ae : ∀ᵐ p ∂(μQ.prod μI), Tendsto (fun k ↦ G k p) atTop (𝓝 0) := by
    filter_upwards [hae] with p hp
    simpa [G, sub_self, norm_zero] using
      (hp.sub (tendsto_const_nhds (x := gradient (u p.2) p.1))).norm
  have htend : Tendsto (fun k ↦ ∫ p, G k p ∂(μQ.prod μI)) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Kx)
      hG_meas (integrable_const (2 * Kx)) hG_bd hG_ae
  refine htend.congr fun k ↦ ?_
  rw [integral_prod_symm _ (hG_int k), intervalIntegral.integral_of_le ht_lt.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]

end SpaceTimeMollification

end Papers.arxiv_2512_24051
