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

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.ConservativeConvection
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.LinearizedConvection
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Incompressible Navier–Stokes Equations, Continuous Energy Balance, and Kolmogorov Flow

Formalization of Section 2.1, Appendix A.1, and Section 5.1 (2D Kolmogorov flow) of Nikolaj T.
Mücke and
Benjamin Sanderse (`arXiv:2504.05852v1`) on `EuclideanSpace ℝ (Fin d)` using canonical
`TauCeti.PDE` operators and `Laplacian.laplacian` (`Δ`).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05852

open Filter InnerProductSpace Laplacian MeasureTheory PaperLib.Analysis.PDE
  PaperLib.Geometry.MeasureTheory Set TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Continuous Incompressible Navier–Stokes Predicate and Strain-Rate Diffusion -/

section IncompressibleNS

variable {d : ℕ}

/-- Continuous classical incompressible Navier–Stokes solution on `ℝ × EuclideanSpace ℝ (Fin d)`
with kinematic viscosity `invRe`, state-dependent forcing `f (u t x) x`, space-time `C¹`
regularity for `u`, and spatial `C¹` pressure `p`, built
directly on `TauCeti.PDE.IsClassicalNavierStokesOn`. -/
@[nolint defsWithUnderscore]
def IsIncompressibleNSSolution (invRe : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry u) ∧
  (∀ t, ContDiff ℝ 1 (p t)) ∧
  IsClassicalNavierStokesOn invRe (fun q ↦ f (u q.1 q.2) q.2)
    Set.univ Set.univ (Function.uncurry u) (Function.uncurry p)

/-- Conservative-form characterization of `IsIncompressibleNSSolution` in terms of `spatialDiv`,
`timeDerivVec`, `divOuterProd`, `spatialGrad`, and `Δ`. -/
@[simp, grind =]
theorem isIncompressibleNSSolution_iff {invRe : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsIncompressibleNSSolution invRe f u p ↔
      ContDiff ℝ 1 (Function.uncurry u) ∧
      (∀ t, ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 1 (p t)) ∧
      (∀ t x, spatialDiv (u t) x = 0) ∧
      ∀ t x, timeDerivVec (Function.uncurry u) t x + divOuterProd (u t) (u t) x =
        -spatialGrad (p t) x + invRe • Δ (u t) x + f (u t x) x := by
  constructor
  · rintro ⟨hu_tx, hp_x, hns⟩
    refine ⟨hu_tx, fun t ↦ ⟨contDiffOn_univ.mp (hns t (mem_univ t)).1, hp_x t⟩, fun t x ↦ ?_,
      fun t x ↦ ?_⟩
    · rcases hns t (mem_univ t) with ⟨_, hdiv, _, _⟩
      have hdx : DifferentiableAt ℝ (u t) x := hdiv.differentiableOn.differentiableAt univ_mem
      rw [spatialDiv_eq_pointwiseDiv hdx]
      simpa [Function.uncurry] using hdiv.pointwiseDiv_eq_zero (mem_univ x)
    · rcases hns t (mem_univ t) with ⟨hu2, hdiv, _, hmom⟩
      have hdx : DifferentiableAt ℝ (u t) x :=
        (contDiffOn_univ.mp hu2).differentiable (by norm_num) x
      have hdivx : spatialDiv (u t) x = 0 := by
        rw [spatialDiv_eq_pointwiseDiv hdx]
        exact hdiv.pointwiseDiv_eq_zero (mem_univ x)
      have hm := (hmom x (mem_univ x)).2
      dsimp only [Function.uncurry] at hm
      rw [timeDerivVec_apply, divOuterProd_eq_directionalConvection hdx hdx hdivx,
        spatialGrad_eq_gradient]
      change deriv (fun s ↦ u s x) t + directionalConvection (u t) (u t) x =
        -∇ (p t) x + invRe • Δ (u t) x + f (u t x) x
      rw [← hm]; abel
  · rintro ⟨hu_tx, hreg, hdiv, hmom⟩
    refine ⟨hu_tx, fun t ↦ (hreg t).2, fun t _ ↦ ⟨(hreg t).1.contDiffOn, ?_,
      (hreg t).2.differentiable one_ne_zero |>.differentiableOn, fun x _ ↦ ⟨?_, ?_⟩⟩⟩
    · refine ⟨(hreg t).1.differentiable (by norm_num) |>.differentiableOn, fun x _ ↦ ?_⟩
      dsimp only [Function.uncurry]
      rw [← spatialDiv_eq_pointwiseDiv ((hreg t).1.differentiable (by norm_num) x)]
      exact hdiv t x
    · exact (hu_tx.differentiable one_ne_zero (t, x)).comp t
        ((differentiableAt_id : DifferentiableAt ℝ id t).prodMk (differentiableAt_const x))
    · have hdx : DifferentiableAt ℝ (u t) x := (hreg t).1.differentiable (by norm_num) x
      have hm := hmom t x
      rw [timeDerivVec_apply, divOuterProd_eq_directionalConvection hdx hdx (hdiv t x),
        spatialGrad_eq_gradient] at hm
      change deriv (fun s ↦ u s x) t + directionalConvection (u t) (u t) x =
        -∇ (p t) x + invRe • Δ (u t) x + f (u t x) x at hm
      dsimp only [Function.uncurry]
      change deriv (fun s ↦ u s x) t + directionalConvection (u t) (u t) x -
        invRe • Δ (u t) x + ∇ (p t) x = f (u t x) x
      rw [hm]; abel

theorem IsIncompressibleNSSolution.contDiff_uncurry {invRe : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hns : IsIncompressibleNSSolution invRe f u p) : ContDiff ℝ 1 (Function.uncurry u) :=
  hns.1

theorem IsIncompressibleNSSolution.contDiff_vel {invRe : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hns : IsIncompressibleNSSolution invRe f u p) (t : ℝ) : ContDiff ℝ 2 (u t) :=
  ((isIncompressibleNSSolution_iff.mp hns).2.1 t).1

theorem IsIncompressibleNSSolution.contDiff_press {invRe : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hns : IsIncompressibleNSSolution invRe f u p) (t : ℝ) : ContDiff ℝ 1 (p t) :=
  hns.2.1 t

theorem IsIncompressibleNSSolution.spatialDiv_eq_zero {invRe : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hns : IsIncompressibleNSSolution invRe f u p) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (u t) x = 0 :=
  (isIncompressibleNSSolution_iff.mp hns).2.2.1 t x

theorem IsIncompressibleNSSolution.momentum_eq {invRe : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hns : IsIncompressibleNSSolution invRe f u p) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeDerivVec (Function.uncurry u) t x + divOuterProd (u t) (u t) x =
      -spatialGrad (p t) x + invRe • Δ (u t) x + f (u t x) x :=
  (isIncompressibleNSSolution_iff.mp hns).2.2.2 t x

theorem IsIncompressibleNSSolution.toIsClassicalNavierStokesOn {invRe : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hns : IsIncompressibleNSSolution invRe f u p) :
    IsClassicalNavierStokesOn invRe (fun q ↦ f (u q.1 q.2) q.2)
      Set.univ Set.univ (Function.uncurry u) (Function.uncurry p) :=
  hns.2.2

/-- Strain-rate diffusion operator `D u = invRe • ∇ · (∇u + (∇u)ᵀ)` built from
`TauCeti.PDE.divMatrix` and `TauCeti.PDE.symmGrad` (`sections/appendix_NS.tex`, line 22). -/
@[nolint defsWithUnderscore]
def strainRateDiv (invRe : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  invRe • ((2 : ℝ) • divMatrix (symmGrad u) x)

theorem strainRateDiv_def (invRe : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    strainRateDiv invRe u x = invRe • ((2 : ℝ) • divMatrix (symmGrad u) x) := by rfl

@[simp, grind =]
theorem strainRateDiv_apply (invRe : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    strainRateDiv invRe u x i = invRe * ((2 : ℝ) * divMatrix (symmGrad u) x i) := by
  simp [strainRateDiv]

/-- For `C²` locally divergence-free velocity fields, `strainRateDiv invRe u = invRe • Δ u` via
`TauCeti.PDE.two_smul_divMatrix_symmGrad`. -/
theorem strainRateDiv_eq_smul_laplacian {invRe : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 2 u)
    (hdiv : ∀ x, spatialDiv u x = 0) (x : EuclideanSpace ℝ (Fin d)) :
    strainRateDiv invRe u x = invRe • Δ u x := by
  have hdiv_zero : spatialGrad (spatialDiv u) x = 0 := by
    rw [show spatialDiv u = 0 from funext hdiv]
    exact spatialGrad_const 0 x
  rw [strainRateDiv, two_smul_divMatrix_symmGrad hu.contDiffAt, hdiv_zero, add_zero]

end IncompressibleNS

/-! ### 2. Three Symmetry Identities and Continuous Kinetic Energy Balance -/

section EnergyConservation

variable {d : ℕ}

/-- `L²` inner product `⟨u, v⟩ = ∫_{euclideanBox a b} ⟪u(x), v(x)⟫ dx` (`appendix_NS.tex` l. 18).
-/
@[nolint defsWithUnderscore]
def l2BoxInner (a b : EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in euclideanBox a b, ⟪u x, v x⟫_ℝ

theorem l2BoxInner_def (a b : EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2BoxInner a b u v = ∫ x in euclideanBox a b, ⟪u x, v x⟫_ℝ := by rfl

@[simp, grind =]
theorem l2BoxInner_zero_left (a b : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : l2BoxInner a b 0 v = 0 := by
  simp [l2BoxInner]

/-- Kinetic energy `E(u) = (1 / 2) ∫_{euclideanBox a b} ‖u(x)‖² dx` (`appendix_NS.tex` l. 18). -/
@[nolint defsWithUnderscore]
def flowKineticEnergy (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in euclideanBox a b, ‖u x‖ ^ 2

theorem flowKineticEnergy_def (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    flowKineticEnergy a b u = (1 / 2 : ℝ) * ∫ x in euclideanBox a b, ‖u x‖ ^ 2 := by rfl

theorem flowKineticEnergy_eq_half_l2BoxInner (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    flowKineticEnergy a b u = (1 / 2 : ℝ) * l2BoxInner a b u u := by
  simp [flowKineticEnergy, l2BoxInner]

theorem flowKineticEnergy_nonneg (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ flowKineticEnergy a b u :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Squared `L²` Frobenius norm `‖∇u‖₂² = ∫_{euclideanBox a b} ∑ i j, (gradMatrix u x i j)²`
(`sections/appendix_NS.tex`, line 24). -/
@[nolint defsWithUnderscore]
def gradFrobeniusSq (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in euclideanBox a b, ∑ i : Fin d, ∑ j : Fin d, (gradMatrix u x i j) ^ 2

theorem gradFrobeniusSq_def (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gradFrobeniusSq a b u =
      ∫ x in euclideanBox a b, ∑ i : Fin d, ∑ j : Fin d, (gradMatrix u x i j) ^ 2 := by rfl

theorem gradFrobeniusSq_nonneg (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ gradFrobeniusSq a b u :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Homogeneous Dirichlet (no-slip) boundary condition `u = 0` on `frontier (euclideanBox a b)`
(`sections/appendix_NS.tex`, line 15). -/
@[nolint defsWithUnderscore]
def HasNoSlipBC (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ frontier (euclideanBox a b), u x = 0

@[simp, grind =]
theorem hasNoSlipBC_iff {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasNoSlipBC a b u ↔ ∀ x ∈ frontier (euclideanBox a b), u x = 0 := by rfl

/-- Coordinatewise `partialDeriv` preserves spatial translation `Function.Periodic`. -/
theorem periodic_partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → F} {v : EuclideanSpace ℝ (Fin d)}
    (hg : Function.Periodic g v) (j : Fin d) : Function.Periodic (partialDeriv j g) v := by
  intro x
  have hf := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := x) v
  rw [show (fun y ↦ g (y + v)) = g from funext hg] at hf
  simp [partialDeriv_apply, ← hf]

private lemma integrableOn_box {a b : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    IntegrableOn g (euclideanBox a b) volume :=
  hg.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)

private lemma l2BoxInner_add_left {a b : EuclideanSpace ℝ (Fin d)}
    {u₁ u₂ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (hv : Continuous v) :
    l2BoxInner a b (fun x ↦ u₁ x + u₂ x) v = l2BoxInner a b u₁ v + l2BoxInner a b u₂ v := by
  simp_rw [l2BoxInner, inner_add_left]
  exact integral_add (integrableOn_box (hu₁.inner hv)) (integrableOn_box (hu₂.inner hv))

/-- Divergence theorem on `euclideanBox a b` for `C¹` spatially periodic vector fields. -/
theorem integral_spatialDiv_euclideanBox_eq_zero_of_periodic
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : ContDiff ℝ 1 w)
    (hper : ∀ i : Fin d, Function.Periodic w ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) :
    ∫ x in euclideanBox a b, spatialDiv w x = 0 := by
  cases d with
  | zero => simp [spatialDiv_apply]
  | succ n =>
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    have hbox_eq : eL ⁻¹' Set.Icc (eL a) (eL b) = euclideanBox a b := by
      ext x; simp only [mem_preimage, mem_euclideanBox_iff, mem_Icc, Pi.le_def, forall_and]; rfl
    have hbox_eq' : Set.Icc (eL a) (eL b) = eL.symm ⁻¹' euclideanBox a b := by
      rw [← hbox_eq, eL.symm_preimage_preimage]
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y ↦ w (eL.symm y) i
    let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i y ↦ fderiv ℝ (fun z ↦ w z i) (eL.symm y) ∘L eL.symm.toContinuousLinearMap
    have hvol_eq : ∫ x in euclideanBox a b, spatialDiv w x =
        ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) := by
      rw [← he_vol.setIntegral_preimage_emb he_emb, hbox_eq]
      refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ ?_
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    have hdiv_cd : Continuous (spatialDiv w) := by
      have hEq : spatialDiv w = fun x ↦ ∑ i : Fin (n + 1), partialDeriv i (fun y ↦ w y i) x := rfl
      rw [hEq]
      exact continuous_finsetSum _ fun i _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw).partialDeriv (m := 0) (by norm_num)
          i).continuous
    have hdiv_eq := integral_divergence_of_hasFDerivAt_off_countable' (eL a) (eL b) hab f f' ∅
      countable_empty (fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hw.continuous.comp eL.symm.continuous)).continuousOn)
      (fun y _ i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (eL.symm y)
        (hw.differentiable one_ne_zero (eL.symm y))).hasFDerivAt.comp y eL.symm.hasFDerivAt)
      (by
        rw [← he_vol.integrableOn_comp_preimage he_emb, hbox_eq]
        refine (integrableOn_box hdiv_cd).congr_fun (fun x _ ↦ ?_)
          (isClosed_euclideanBox a b).measurableSet
        rw [spatialDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]
        rfl)
    rw [hvol_eq, hdiv_eq]
    refine Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc
      fun y _ ↦ ?_)
    have hshift : eL.symm (i.insertNth (eL b i) y) =
        eL.symm (i.insertNth (eL a i) y) + (b i - a i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [eL]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [eL]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v i) (hshift ▸ hper i _)

/-- **Convective skew-symmetry** (`appendix_NS.tex` l. 22): `⟨div (u ⊗ u), u⟩ = 0` when
`spatialDiv u = 0` and `u` is either coordinate-periodic or no-slip on `euclideanBox a b`. -/
theorem l2BoxInner_divOuterProd_eq_zero {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ x ∈ euclideanBox a b, spatialDiv u x = 0)
    (hbc : (∀ i : Fin d, Function.Periodic u ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) ∨
      HasNoSlipBC a b u) :
    l2BoxInner a b (divOuterProd u u) u = 0 := by
  rcases hbc with hper | hns
  · let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ (1 / 2 : ℝ) • (⟪u y, u y⟫_ℝ • u y)
    have hw_cd : ContDiff ℝ 1 w := ((hu.inner ℝ hu).smul hu).const_smul (1 / 2 : ℝ)
    have hw_per : ∀ i, Function.Periodic w ((b i - a i) • EuclideanSpace.single i (1 : ℝ)) :=
      fun i x ↦ by simp [w, hper i x]
    have hw_eq : ∀ x ∈ euclideanBox a b, ⟪divOuterProd u u x, u x⟫_ℝ = spatialDiv w x := by
      intro x hx
      have hdx := hu.differentiable one_ne_zero x
      have hcd : DifferentiableAt ℝ (fun y ↦ ⟪u y, u y⟫_ℝ • u y) x :=
        ((hdx.inner ℝ hdx).smul hdx)
      have hdiv_inner := spatialDiv_inner_smul_eq_add hdx hdx hdx
      rw [divOuterProd_eq_directionalConvection hdx hdx (hdiv x hx),
        show spatialDiv w x = (1 / 2 : ℝ) * spatialDiv (fun y ↦ ⟪u y, u y⟫_ℝ • u y) x from
          spatialDiv_const_smul (1 / 2 : ℝ) hcd,
        hdiv_inner, divOuterProd_eq_directionalConvection hdx hdx (hdiv x hx)]
      simp only [real_inner_comm (directionalConvection u u x) (u x)]
      ring
    rw [l2BoxInner, setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet hw_eq,
      integral_spatialDiv_euclideanBox_eq_zero_of_periodic hab hw_cd hw_per]
  · exact integral_inner_divOuterProd_self_euclideanBox hab isOpen_univ (subset_univ _)
      hu.contDiffOn hu.contDiffOn hdiv hns

/-- **Pressure-gradient orthogonality** (`appendix_NS.tex` l. 22): `⟨∇p, u⟩ = 0` when
`spatialDiv u = 0` under periodic `(p, u)` or no-slip `u` boundary conditions. -/
theorem l2BoxInner_spatialGrad_eq_zero {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : ContDiff ℝ 1 p) (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ x ∈ euclideanBox a b, spatialDiv u x = 0)
    (hbc : ((∀ i : Fin d, Function.Periodic p ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) ∧
        (∀ i : Fin d, Function.Periodic u ((b i - a i) • EuclideanSpace.single i (1 : ℝ)))) ∨
      HasNoSlipBC a b u) :
    l2BoxInner a b (spatialGrad p) u = 0 := by
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ p y • u y
  have hw_cd : ContDiff ℝ 1 w := hp.smul hu
  have hw_eq : ∀ x ∈ euclideanBox a b, ⟪spatialGrad p x, u x⟫_ℝ = spatialDiv w x := fun x hx ↦ by
    rw [spatialDiv_smul (hp.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x),
      hdiv x hx, mul_zero, add_zero]
  rw [l2BoxInner, setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet hw_eq]
  rcases hbc with ⟨hpp, hpu⟩ | hns
  · exact integral_spatialDiv_euclideanBox_eq_zero_of_periodic hab hw_cd
      fun i x ↦ by simp [w, hpp i x, hpu i x]
  · have hdiv_cd : Continuous (spatialDiv w) := by
      have hEq : spatialDiv w = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ w y i) x := rfl
      rw [hEq]
      exact continuous_finsetSum _ fun i _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw_cd).partialDeriv (m := 0) (by norm_num)
          i).continuous
    exact integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier hab
      hw_cd.continuous.continuousOn (hw_cd.differentiable one_ne_zero).differentiableOn
      (integrableOn_box hdiv_cd) fun x hx ↦ by simp [w, hns x hx]

/-- **Diffusive dissipation symmetry** (`appendix_NS.tex` ll. 22–24): `⟨Δu, u⟩ = -‖∇u‖₂²`. -/
theorem l2BoxInner_laplacian_eq_neg_gradFrobeniusSq {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u)
    (hbc : (∀ i : Fin d, Function.Periodic u ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) ∨
      HasNoSlipBC a b u) :
    l2BoxInner a b (Δ u) u = -gradFrobeniusSq a b u := by
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦
      ∑ i : Fin d, u y i * partialDeriv j (fun z ↦ u z i) y
  have hui : ∀ i : Fin d, ContDiff ℝ 2 (fun z ↦ u z i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hw_cd : ContDiff ℝ 1 w := contDiff_euclidean.mpr fun j ↦ by
    change ContDiff ℝ 1 fun y ↦ ∑ i : Fin d, u y i * partialDeriv j (fun z ↦ u z i) y
    exact ContDiff.sum fun i _ ↦ ((hui i).of_le one_le_two).mul
      ((hui i).partialDeriv (m := 1) (by norm_num) j)
  have hpt : ∀ x, spatialDiv w x =
      (∑ i : Fin d, ∑ j : Fin d, (gradMatrix u x i j) ^ 2) + ⟪Δ u x, u x⟫_ℝ := by
    intro x
    have hud i := (hui i).differentiable two_ne_zero x
    have hpd i j := ((hui i).partialDeriv (m := 1) (by norm_num) j).differentiable one_ne_zero x
    rw [spatialDiv_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    have hwsum : (∑ j : Fin d, partialDeriv j (fun y ↦ w y j) x) = ∑ j : Fin d, ∑ i : Fin d,
        ((gradMatrix u x i j) ^ 2 +
          u x i * partialDeriv j (partialDeriv j (fun z ↦ u z i)) x) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change partialDeriv j (fun y ↦ ∑ i : Fin d, u y i * partialDeriv j (fun z ↦ u z i) y) x = _
      rw [partialDeriv_sum Finset.univ j (fun i _ ↦ (hud i).fun_mul (hpd i j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partialDeriv_fun_mul j (hud i) (hpd i j), gradMatrix_apply]; ring
    rw [hwsum, Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laplacian_vec_apply hu.contDiffAt i,
      laplacian_eq_sum_partialDeriv_of_contDiffAt (hui i).contDiffAt, Finset.mul_sum]
  have hz : ∫ x in euclideanBox a b, spatialDiv w x = 0 := by
    rcases hbc with hper | hns
    · refine integral_spatialDiv_euclideanBox_eq_zero_of_periodic hab hw_cd fun k x ↦ ?_
      ext j
      change (∑ i, u (x + (b k - a k) • EuclideanSpace.single k 1) i *
          partialDeriv j (fun z ↦ u z i) (x + (b k - a k) • EuclideanSpace.single k 1)) =
        ∑ i, u x i * partialDeriv j (fun z ↦ u z i) x
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp1 : u (x + (b k - a k) • EuclideanSpace.single k (1 : ℝ)) i = u x i :=
        congrArg (· i) (hper k x)
      have hui_per : Function.Periodic (fun z ↦ u z i)
          ((b k - a k) • EuclideanSpace.single k (1 : ℝ)) := fun z ↦ congrArg (· i) (hper k z)
      rw [hp1, periodic_partialDeriv hui_per j x]
    · have hdiv_cd : Continuous (spatialDiv w) := by
        have hEq : spatialDiv w = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ w y i) x := rfl
        rw [hEq]
        exact continuous_finsetSum _ fun i _ ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw_cd).partialDeriv (m := 0)
            (by norm_num) i).continuous
      refine integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier hab
        hw_cd.continuous.continuousOn (hw_cd.differentiable one_ne_zero).differentiableOn
        (integrableOn_box hdiv_cd) fun x hx ↦ ?_
      ext j
      change (∑ i, u x i * partialDeriv j (fun z ↦ u z i) x) = 0
      simp [hns x hx]
  have hg_int : IntegrableOn (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (gradMatrix u x i j) ^ 2)
      (euclideanBox a b) volume :=
    integrableOn_box (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((hui i).partialDeriv (m := 0) (by norm_num) j).continuous).pow 2)
  have hl_int : IntegrableOn (fun x ↦ ⟪Δ u x, u x⟫_ℝ) (euclideanBox a b) volume :=
    integrableOn_box (hu.continuous_laplacian.inner hu.continuous)
  rw [show spatialDiv w = _ from funext hpt, integral_add hg_int hl_int] at hz
  linarith [l2BoxInner_def a b (Δ u) u, gradFrobeniusSq_def a b u]

/-- Symmetrized strain-rate dissipation identity `⟨D u, u⟩ = -invRe * ‖∇u‖₂²` (`∇ · u = 0`). -/
theorem l2BoxInner_strainRateDiv_eq_neg_mul_gradFrobeniusSq {invRe : ℝ}
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 2 u)
    (hdiv : ∀ x, spatialDiv u x = 0)
    (hbc : (∀ i : Fin d, Function.Periodic u ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) ∨
      HasNoSlipBC a b u) :
    l2BoxInner a b (strainRateDiv invRe u) u = -invRe * gradFrobeniusSq a b u := by
  rw [l2BoxInner, show (fun x ↦ ⟪strainRateDiv invRe u x, u x⟫_ℝ) =
      fun x ↦ invRe * ⟪Δ u x, u x⟫_ℝ from funext fun x ↦ by
        rw [strainRateDiv_eq_smul_laplacian hu hdiv x, real_inner_smul_left],
    integral_const_mul, ← l2BoxInner_def,
    l2BoxInner_laplacian_eq_neg_gradFrobeniusSq hab hu hbc]
  ring

/-- Time derivative of `flowKineticEnergy`: `(d/dt)((1 / 2) ‖u(t)‖₂²) = ⟨∂_t u(t), u(t)⟩`. -/
theorem hasDerivAt_flowKineticEnergy (a b : EuclideanSpace ℝ (Fin d))
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) :
    HasDerivAt (fun s ↦ flowKineticEnergy a b (u s))
      (l2BoxInner a b (fun x ↦ timeDerivVec (Function.uncurry u) t x) (u t)) t := by
  have hslice (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      HasDerivAt (fun r ↦ u r x) (fderiv ℝ (Function.uncurry u) (s, x) (1, 0)) s := by
    have hp := ((hu.differentiable one_ne_zero (s, x)).hasFDerivAt.comp s
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const x s))).hasDerivAt
    change HasDerivAt (fun r ↦ u r x) _ s at hp
    simpa using hp
  have hF'c : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      2 * ⟪u q.1 q.2, timeDerivVec (Function.uncurry u) q.1 q.2⟫_ℝ) := by
    rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          2 * ⟪u q.1 q.2, timeDerivVec (Function.uncurry u) q.1 q.2⟫_ℝ) =
        fun q ↦ 2 * ⟪Function.uncurry u q, fderiv ℝ (Function.uncurry u) q (1, 0)⟫_ℝ from by
      ext ⟨s, x⟩; simp [timeDerivVec_apply, (hslice s x).deriv]]
    exact continuous_const.mul (hu.continuous.inner ((hu.continuous_fderiv one_ne_zero).clm_apply
      continuous_const))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_euclideanBox a b)
    ).exists_bound_of_continuousOn hF'c.continuousOn
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (euclideanBox a b))
    (F := fun s x ↦ ‖u s x‖ ^ 2)
    (F' := fun s x ↦ 2 * ⟪u s x, timeDerivVec (Function.uncurry u) s x⟫_ℝ)
    (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds t zero_lt_one)
    (.of_forall fun s ↦ ((hu.continuous.comp (Continuous.prodMk_right s)).norm.pow 2
      ).aestronglyMeasurable)
    (integrableOn_box ((hu.continuous.comp (Continuous.prodMk_right t)).norm.pow 2))
    ((hF'c.comp (Continuous.prodMk_right t)).aestronglyMeasurable)
    ((ae_restrict_mem (isClosed_euclideanBox a b).measurableSet).mono fun x hx s hs ↦
      hC (s, x) ⟨hs, hx⟩)
    (integrableOn_const (hs := (isCompact_euclideanBox a b).measure_lt_top.ne))
    (.of_forall fun x s _ ↦ by
      simpa [timeDerivVec_apply, (hslice s x).deriv] using (hslice s x).norm_sq)).2
  refine (hd.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [l2BoxInner, ← integral_const_mul]
  exact setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ by
    rw [real_inner_comm]; ring

/-- General `L²` inner product balance against `u₀` for incompressible momentum equations. -/
theorem l2BoxInner_momentum_balance {invRe : ℝ} {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i)
    {u₀ w rhs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiv : ∀ x, spatialDiv u₀ x = 0)
    (hmom : ∀ x, w x + divOuterProd u₀ u₀ x = -spatialGrad p₀ x + invRe • Δ u₀ x + rhs x)
    (hu : ContDiff ℝ 2 u₀) (hp : ContDiff ℝ 1 p₀) (hrhs : Continuous rhs)
    (hbc : ((∀ i : Fin d, Function.Periodic u₀ ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) ∧
        (∀ i : Fin d, Function.Periodic p₀ ((b i - a i) • EuclideanSpace.single i (1 : ℝ)))) ∨
      HasNoSlipBC a b u₀) :
    l2BoxInner a b w u₀ = -invRe * gradFrobeniusSq a b u₀ + l2BoxInner a b rhs u₀ := by
  have hu1 := hu.of_le one_le_two
  have hc_c : Continuous (divOuterProd u₀ u₀) := by
    have hEq : divOuterProd u₀ u₀ = directionalConvection u₀ u₀ := funext fun x ↦
      divOuterProd_eq_directionalConvection (hu1.differentiable one_ne_zero x)
        (hu1.differentiable one_ne_zero x) (hdiv x)
    rw [hEq]
    exact ((hu1.continuous_fderiv one_ne_zero).clm_apply hu1.continuous)
  have hc_g : Continuous (spatialGrad p₀) := by
    have hEq : spatialGrad p₀ =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
          fderiv ℝ p₀ := funext fun y ↦ spatialGrad_eq_gradient p₀ y
    rw [hEq]
    exact ContinuousLinearMap.continuous _ |>.comp (hp.continuous_fderiv one_ne_zero)
  have hc_l : Continuous (fun x ↦ invRe • Δ u₀ x) := hu.continuous_laplacian.const_smul invRe
  have hcw : w = fun x ↦ -spatialGrad p₀ x + (invRe • Δ u₀ x + rhs x) - divOuterProd u₀ u₀ x :=
    funext fun x ↦ eq_sub_iff_add_eq.mpr (by simpa [add_assoc] using hmom x)
  have hw0 : l2BoxInner a b (fun x ↦ w x + divOuterProd u₀ u₀ x) u₀ =
      l2BoxInner a b (fun x ↦ -spatialGrad p₀ x + (invRe • Δ u₀ x + rhs x)) u₀ := by
    simp only [hmom, add_assoc]
  rw [l2BoxInner_add_left (hcw ▸ ((hc_g.neg.add (hc_l.add hrhs)).sub hc_c)) hc_c hu1.continuous,
    l2BoxInner_add_left (u₁ := fun x ↦ -spatialGrad p₀ x)
      (u₂ := fun x ↦ invRe • Δ u₀ x + rhs x) hc_g.neg (hc_l.add hrhs) hu1.continuous,
    l2BoxInner_add_left (u₁ := fun x ↦ invRe • Δ u₀ x) (u₂ := rhs) hc_l hrhs hu1.continuous,
    l2BoxInner_divOuterProd_eq_zero hab hu1 (fun x _ ↦ hdiv x) (hbc.imp And.left id),
    show l2BoxInner a b (fun x ↦ -spatialGrad p₀ x) u₀ = -l2BoxInner a b (spatialGrad p₀) u₀ by
      simp [l2BoxInner, integral_neg],
    l2BoxInner_spatialGrad_eq_zero hab hp hu1 (fun x _ ↦ hdiv x) (hbc.imp And.symm id),
    show l2BoxInner a b (fun x ↦ invRe • Δ u₀ x) u₀ = invRe * l2BoxInner a b (Δ u₀) u₀ by
      simp [l2BoxInner, real_inner_smul_left, integral_const_mul],
    l2BoxInner_laplacian_eq_neg_gradFrobeniusSq hab hu (hbc.imp And.left id)] at hw0
  linarith

/-- **Continuous Kinetic Energy Evolution** (`sections/appendix_NS.tex`, line 23):
`(dE/dt)(t) = -invRe * ‖∇u(t)‖₂² + ⟨f(u(t)), u(t)⟩`. -/
theorem hasDerivAt_flowKineticEnergy_ns {invRe : ℝ} {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {f u p} (hns : IsIncompressibleNSSolution invRe f u p) (t : ℝ)
    (hf_cont : Continuous (fun x ↦ f (u t x) x))
    (hbc : ((∀ i : Fin d, Function.Periodic (u t) ((b i - a i) • EuclideanSpace.single i (1 : ℝ)))
        ∧ (∀ i : Fin d, Function.Periodic (p t) ((b i - a i) • EuclideanSpace.single i (1 : ℝ))))
      ∨ HasNoSlipBC a b (u t)) :
    HasDerivAt (fun s ↦ flowKineticEnergy a b (u s))
      (-invRe * gradFrobeniusSq a b (u t) + l2BoxInner a b (fun x ↦ f (u t x) x) (u t)) t :=
  (hasDerivAt_flowKineticEnergy a b hns.contDiff_uncurry t).congr_deriv
    (l2BoxInner_momentum_balance hab (hns.spatialDiv_eq_zero t) (hns.momentum_eq t)
      (hns.contDiff_vel t) (hns.contDiff_press t) hf_cont hbc)

/-- Reynolds-number specialization of continuous kinetic energy evolution for `Re * ν = 1`
(`sections/appendix_NS.tex`, line 23). -/
theorem hasDerivAt_flowKineticEnergy_ns_re {Re ν : ℝ} (hν : Re * ν = 1)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {f u p}
    (hns : IsIncompressibleNSSolution ν f u p) (t : ℝ)
    (hf_cont : Continuous (fun x ↦ f (u t x) x))
    (hbc : ((∀ i : Fin d, Function.Periodic (u t) ((b i - a i) • EuclideanSpace.single i (1 : ℝ)))
        ∧ (∀ i : Fin d, Function.Periodic (p t) ((b i - a i) • EuclideanSpace.single i (1 : ℝ))))
      ∨ HasNoSlipBC a b (u t)) :
    HasDerivAt (fun s ↦ flowKineticEnergy a b (u s))
      (-(1 / Re) * gradFrobeniusSq a b (u t) + l2BoxInner a b (fun x ↦ f (u t x) x) (u t)) t := by
  have hν_eq : ν = 1 / Re := eq_one_div_of_mul_eq_one_right hν
  subst hν_eq
  exact hasDerivAt_flowKineticEnergy_ns hab hns t hf_cont hbc

/-- **Unforced viscous energy decay** (`appendix_NS.tex` ll. 25–26): `dE/dt ≤ 0` when `0 < Re`
and `Re * ν = 1`. -/
theorem deriv_flowKineticEnergy_nonpos_of_unforced {Re ν : ℝ} (hRe : 0 < Re) (hν : Re * ν = 1)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i) {u p}
    (hns : IsIncompressibleNSSolution ν 0 u p) (t : ℝ)
    (hbc : ((∀ i : Fin d, Function.Periodic (u t) ((b i - a i) • EuclideanSpace.single i (1 : ℝ)))
        ∧ (∀ i : Fin d, Function.Periodic (p t) ((b i - a i) • EuclideanSpace.single i (1 : ℝ))))
      ∨ HasNoSlipBC a b (u t)) :
    deriv (fun s ↦ flowKineticEnergy a b (u s)) t ≤ 0 := by
  rw [(hasDerivAt_flowKineticEnergy_ns_re hν hab hns t continuous_const hbc).deriv,
    show l2BoxInner a b (fun x ↦ (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (u t x) x) (u t) = 0 by simp [l2BoxInner], add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg zero_le_one hRe.le))
    (gradFrobeniusSq_nonneg a b (u t))

/-- **Unforced inviscid energy conservation** (`appendix_NS.tex` l. 26): `E(u(t)) = E(u(0))`. -/
theorem flowKineticEnergy_conserved_of_inviscid {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {u p} (hns : IsIncompressibleNSSolution 0 0 u p)
    (hbc : ∀ s, ((∀ i : Fin d, Function.Periodic (u s)
        ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) ∧
        (∀ i : Fin d, Function.Periodic (p s) ((b i - a i) • EuclideanSpace.single i (1 : ℝ))))
      ∨ HasNoSlipBC a b (u s))
    (t : ℝ) : flowKineticEnergy a b (u t) = flowKineticEnergy a b (u 0) := by
  have hd (s : ℝ) : HasDerivAt (fun r ↦ flowKineticEnergy a b (u r)) 0 s :=
    (hasDerivAt_flowKineticEnergy_ns hab hns s continuous_const (hbc s)).congr_deriv
      (by simp [l2BoxInner])
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end EnergyConservation

/-! ### 3. 2D Kolmogorov Flow Forcing, Energy Balance, and Stationary Shear Witness -/

section KolmogorovFlow

/-- Upper corner `(2π, 2π)` of the periodic Kolmogorov domain `[0, 2π]²`. -/
@[nolint defsWithUnderscore]
def kolmogorovCorner : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2 * Real.pi

theorem kolmogorovCorner_def :
    kolmogorovCorner = (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2 * Real.pi := by rfl

@[simp, grind =]
theorem kolmogorovCorner_apply (i : Fin 2) : kolmogorovCorner i = 2 * Real.pi := by rfl

/-- Periodic domain `Ω = [0, 2π]²` of the 2D Kolmogorov flow (`sections/results.tex`, line 66). -/
@[nolint defsWithUnderscore]
def kolmogorovBox : Set (EuclideanSpace ℝ (Fin 2)) := euclideanBox 0 kolmogorovCorner

theorem kolmogorovBox_def : kolmogorovBox = euclideanBox 0 kolmogorovCorner := by rfl

private lemma zero_le_kolmogorovCorner : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) i ≤
    kolmogorovCorner i := fun _ ↦ by simp only [PiLp.zero_apply, kolmogorovCorner_apply]; positivity

/-- 2D Kolmogorov body force `f(u)(x) = (sin(4 x₁), 0) - 0.1 u` built on
`TauCeti.PDE.planarShearVelocity` (`sections/results.tex`, line 64). -/
@[nolint defsWithUnderscore]
def kolmogorovForcing (u x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarShearVelocity (fun y ↦ Real.sin (4 * y)) x - (1 / 10 : ℝ) • u

theorem kolmogorovForcing_def (u x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovForcing u x =
      planarShearVelocity (fun y ↦ Real.sin (4 * y)) x - (1 / 10 : ℝ) • u := by rfl

@[simp, grind =]
theorem kolmogorovForcing_zero_coord (u x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovForcing u x 0 = Real.sin (4 * x 1) - (1 / 10 : ℝ) * u 0 := by
  simp [kolmogorovForcing]

@[simp, grind =]
theorem kolmogorovForcing_one_coord (u x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovForcing u x 1 = -(1 / 10 : ℝ) * u 1 := by
  simp [kolmogorovForcing]

/-- Stationary laminar Kolmogorov shear `u(x) = (1 / (16 / Re + 1 / 10)) • (sin(4 x₁), 0)`
defined via `TauCeti.PDE.planarShearVelocity`. -/
@[nolint defsWithUnderscore]
def kolmogorovStationaryShear (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarShearVelocity (fun y ↦ (1 / (16 / Re + 1 / 10)) * Real.sin (4 * y)) x

theorem kolmogorovStationaryShear_def (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovStationaryShear Re x =
      planarShearVelocity (fun y ↦ (1 / (16 / Re + 1 / 10)) * Real.sin (4 * y)) x := by rfl

@[simp, grind =]
theorem kolmogorovStationaryShear_zero_coord (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovStationaryShear Re x 0 = (1 / (16 / Re + 1 / 10)) * Real.sin (4 * x 1) := by
  simp [kolmogorovStationaryShear]

@[simp, grind =]
theorem kolmogorovStationaryShear_one_coord (Re : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovStationaryShear Re x 1 = 0 := by
  simp [kolmogorovStationaryShear]

private lemma setIntegral_euclideanFin2 {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : ∀ i, a i ≤ b i) {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : Continuous h) :
    ∫ x in euclideanBox a b, h x =
      ∫ x₀ in a 0..b 0, ∫ x₁ in a 1..b 1, h ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]) := by
  let eL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let eF := MeasurableEquiv.finTwoArrow (α := ℝ)
  have heL_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin 2)
  have heF_vol : MeasurePreserving eF.symm (volume.prod volume) volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have hbox_eq : eL ⁻¹' Set.Icc (eL a) (eL b) = euclideanBox a b := by
    ext x; simp only [mem_preimage, mem_euclideanBox_iff, mem_Icc, Pi.le_def, forall_and]; rfl
  have hint : IntegrableOn (fun z : ℝ × ℝ ↦ h (eL.symm (eF.symm z)))
      (Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1)) :=
    ((hh.comp eL.symm.continuous).comp (Homeomorph.finTwoArrow (X := ℝ)).symm.continuous
      ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [show ∫ x in euclideanBox a b, h x = ∫ x in eL ⁻¹' Icc (eL a) (eL b), h (eL.symm (eL x)) by
        rw [hbox_eq]; simp,
    heL_vol.setIntegral_preimage_emb eL.toHomeomorph.measurableEmbedding (fun y ↦ h (eL.symm y))
      (Icc (eL a) (eL b)),
    ← heF_vol.setIntegral_preimage_emb eF.symm.measurableEmbedding (fun y ↦ h (eL.symm y))
      (Icc (eL a) (eL b)),
    show eF.symm ⁻¹' Set.Icc (eL a) (eL b) = Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1) by
      ext ⟨x₀, x₁⟩
      simp only [mem_preimage, mem_Icc, mem_prod, eF, eL, MeasurableEquiv.finTwoArrow]
      change (∀ i : Fin 2, a i ≤ ![x₀, x₁] i) ∧ (∀ i : Fin 2, ![x₀, x₁] i ≤ b i) ↔ _
      rw [Fin.forall_fin_two, Fin.forall_fin_two]; simp; tauto,
    MeasureTheory.setIntegral_prod _ hint, intervalIntegral.integral_of_le (hab 0),
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  refine setIntegral_congr_fun measurableSet_Icc fun x₀ _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hab 1),
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  refine setIntegral_congr_fun measurableSet_Icc fun x₁ _ ↦ ?_
  congr 1

/-- **Kolmogorov Kinetic Energy Balance** (`sections/results.tex`, lines 63–66), guarded with
`Re * ν = 1`. -/
theorem hasDerivAt_flowKineticEnergy_kolmogorov {Re ν : ℝ} (hν : Re * ν = 1)
    {u p} (hns : IsIncompressibleNSSolution ν kolmogorovForcing u p) (t : ℝ)
    (hbc : ((∀ i : Fin 2, Function.Periodic (u t) ((2 * Real.pi) • EuclideanSpace.single i 1)) ∧
        (∀ i : Fin 2, Function.Periodic (p t) ((2 * Real.pi) • EuclideanSpace.single i 1))) ∨
      HasNoSlipBC 0 kolmogorovCorner (u t)) :
    HasDerivAt (fun s ↦ flowKineticEnergy 0 kolmogorovCorner (u s))
      (-(1 / Re) * gradFrobeniusSq 0 kolmogorovCorner (u t) -
        (1 / 5 : ℝ) * flowKineticEnergy 0 kolmogorovCorner (u t) +
        ∫ x in kolmogorovBox, Real.sin (4 * x 1) * u t x 0) t := by
  have hc := (hns.contDiff_vel t).continuous
  have hf_cont : Continuous (fun x ↦ kolmogorovForcing (u t x) x) := by
    have hs : Continuous (planarShearVelocity (fun y ↦ Real.sin (4 * y))) :=
      (contDiff_planarShearVelocity (n := 1)
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).continuous
    exact hs.sub (hc.const_smul (1 / 10 : ℝ))
  have hbc' : ((∀ i : Fin 2, Function.Periodic (u t)
        ((kolmogorovCorner i - (0 : EuclideanSpace ℝ (Fin 2)) i) •
          EuclideanSpace.single i (1 : ℝ))) ∧
      (∀ i : Fin 2, Function.Periodic (p t)
        ((kolmogorovCorner i - (0 : EuclideanSpace ℝ (Fin 2)) i) •
          EuclideanSpace.single i (1 : ℝ)))) ∨
      HasNoSlipBC 0 kolmogorovCorner (u t) := by
    simpa [kolmogorovCorner_apply] using hbc
  refine (hasDerivAt_flowKineticEnergy_ns_re hν zero_le_kolmogorovCorner hns t hf_cont
    hbc').congr_deriv ?_
  have hs0 : IntegrableOn (fun x ↦ Real.sin (4 * x 1) * u t x 0) (euclideanBox 0 kolmogorovCorner)
      volume :=
    integrableOn_box ((Real.continuous_sin.comp (continuous_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hc))
  have hcn : IntegrableOn (fun x ↦ (1 / 10 : ℝ) * ‖u t x‖ ^ 2) (euclideanBox 0 kolmogorovCorner)
      volume :=
    integrableOn_box (continuous_const.mul (hc.norm.pow 2))
  rw [l2BoxInner, show (fun x ↦ ⟪kolmogorovForcing (u t x) x, u t x⟫_ℝ) = fun x ↦
      Real.sin (4 * x 1) * u t x 0 - (1 / 10 : ℝ) * ‖u t x‖ ^ 2 from funext fun x ↦ by
      rw [kolmogorovForcing, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, mul_comm],
    integral_sub hs0 hcn, integral_const_mul, flowKineticEnergy, kolmogorovBox]
  ring

/-- Viscous dissipation bound on the 2D Kolmogorov flow energy rate for `0 < Re` and
`Re * ν = 1`. -/
theorem deriv_flowKineticEnergy_kolmogorov_le {Re ν : ℝ} (hRe : 0 < Re) (hν : Re * ν = 1)
    {u p} (hns : IsIncompressibleNSSolution ν kolmogorovForcing u p) (t : ℝ)
    (hbc : ((∀ i : Fin 2, Function.Periodic (u t) ((2 * Real.pi) • EuclideanSpace.single i 1)) ∧
        (∀ i : Fin 2, Function.Periodic (p t) ((2 * Real.pi) • EuclideanSpace.single i 1))) ∨
      HasNoSlipBC 0 kolmogorovCorner (u t)) :
    deriv (fun s ↦ flowKineticEnergy 0 kolmogorovCorner (u s)) t ≤
      -(1 / 5 : ℝ) * flowKineticEnergy 0 kolmogorovCorner (u t) +
        ∫ x in kolmogorovBox, Real.sin (4 * x 1) * u t x 0 := by
  rw [(hasDerivAt_flowKineticEnergy_kolmogorov hν hns t hbc).deriv]
  have hvisc : -(1 / Re) * gradFrobeniusSq 0 kolmogorovCorner (u t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg zero_le_one hRe.le))
      (gradFrobeniusSq_nonneg 0 kolmogorovCorner (u t))
  linarith

private lemma partialDeriv_planarShear_coord (ψ : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hψ : DifferentiableAt ℝ ψ (x 1)) (j : Fin 2) :
    partialDeriv j (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 1)) x =
      if j = 1 then deriv ψ (x 1) else 0 := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 1))
      (deriv ψ (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    hψ.hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [partialDeriv_apply, hd.fderiv, smul_apply, smul_eq_mul]
  change deriv ψ (x 1) * (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) (1 : Fin 2)) = _
  by_cases hj : j = 1
  · subst hj; simp
  · simp [hj, Ne.symm hj]

/-- **Intended-domain non-vacuity and stationary balance for 2D Kolmogorov flow**: for `0 < Re`
(e.g. `Re = 1000` in Table 1), `kolmogorovStationaryShear Re` is non-zero, `C^∞`-smooth,
`2π`-periodic, solves incompressible Navier–Stokes with `kolmogorovForcing`, has positive kinetic
energy, and satisfies `-(1 / Re) ‖∇u‖₂² - (1 / 5) E(u) + ∫ sin(4 x₁) u₀ = 0`. -/
theorem isIncompressibleNSSolution_kolmogorovStationaryShear {Re : ℝ} (hRe : 0 < Re) :
    kolmogorovStationaryShear Re ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.pi / 8]) ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) (kolmogorovStationaryShear Re) ∧
      (∀ i : Fin 2, Function.Periodic (kolmogorovStationaryShear Re)
        ((2 * Real.pi) • EuclideanSpace.single i 1)) ∧
      IsIncompressibleNSSolution (1 / Re) kolmogorovForcing
        (fun _ ↦ kolmogorovStationaryShear Re) (fun _ _ ↦ 0) ∧
      0 < flowKineticEnergy 0 kolmogorovCorner (kolmogorovStationaryShear Re) ∧
      -(1 / Re) * gradFrobeniusSq 0 kolmogorovCorner (kolmogorovStationaryShear Re) -
        (1 / 5 : ℝ) * flowKineticEnergy 0 kolmogorovCorner (kolmogorovStationaryShear Re) +
        (∫ x in kolmogorovBox,
          Real.sin (4 * x 1) * kolmogorovStationaryShear Re x 0) = 0 := by
  set amp : ℝ := 1 / (16 / Re + 1 / 10)
  have hden : 0 < 16 / Re + 1 / 10 := by positivity
  let ψ : ℝ → ℝ := fun y ↦ amp * Real.sin (4 * y)
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hsheq : kolmogorovStationaryShear Re = planarShearVelocity ψ := rfl
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (kolmogorovStationaryShear Re) :=
    contDiff_planarShearVelocity hψ_sm
  have hper : ∀ i : Fin 2, Function.Periodic (kolmogorovStationaryShear Re)
      ((2 * Real.pi) • EuclideanSpace.single i 1) := by
    refine Fin.forall_fin_two.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · ext k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp [kolmogorovStationaryShear]
    · ext k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [kolmogorovStationaryShear_zero_coord, kolmogorovStationaryShear_zero_coord,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          show (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 by simp, mul_one,
          show 4 * (x 1 + 2 * Real.pi) = 4 * x 1 + (4 : ℕ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_nat_mul_two_pi]
      · simp
  have hlap : ∀ x : EuclideanSpace ℝ (Fin 2),
      Δ (kolmogorovStationaryShear Re) x = (-16 : ℝ) • kolmogorovStationaryShear Re x := by
    intro x
    have hu2 : ContDiff ℝ 2 (kolmogorovStationaryShear Re) := hsm.of_le (by simp)
    ext k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h0_sm : ContDiffAt ℝ 2 (fun y ↦ kolmogorovStationaryShear Re y 0) x :=
        (contDiff_euclidean.mp hu2 0).contDiffAt
      rw [laplacian_vec_apply hu2.contDiffAt 0,
        laplacian_eq_sum_partialDeriv_of_contDiffAt h0_sm, Fin.sum_univ_two]
      have hcoord0 : (fun y ↦ kolmogorovStationaryShear Re y 0) = fun y ↦ ψ (y 1) := funext fun y ↦
        by simp [kolmogorovStationaryShear, ψ, amp]
      have h0 : partialDeriv 0 (fun y ↦ kolmogorovStationaryShear Re y 0) = 0 := funext fun y ↦ by
        rw [hcoord0, partialDeriv_planarShear_coord ψ
          ((hψ_sm.differentiable (by simp)) (y 1)) 0]; simp
      have h1 : partialDeriv 1 (fun y ↦ kolmogorovStationaryShear Re y 0) =
          fun y ↦ (4 * amp) * Real.cos (4 * y 1) := funext fun y ↦ by
        rw [hcoord0, partialDeriv_planarShear_coord ψ ((hψ_sm.differentiable (by simp)) (y 1)) 1]
        have hd : HasDerivAt ψ (4 * amp * Real.cos (4 * y 1)) (y 1) :=
          (((Real.hasDerivAt_sin (4 * y 1)).comp (y 1)
            ((hasDerivAt_id (y 1)).const_mul 4)).const_mul amp).congr_deriv (by ring)
        simp [hd.deriv]
      rw [h0, partialDeriv_zero, zero_add, h1]
      have hd2 : HasDerivAt (fun s ↦ 4 * amp * Real.cos (4 * s))
          (-16 * amp * Real.sin (4 * x 1)) (x 1) :=
        (((Real.hasDerivAt_cos (4 * x 1)).comp (x 1)
          ((hasDerivAt_id (x 1)).const_mul 4)).const_mul (4 * amp)).congr_deriv (by ring)
      rw [partialDeriv_planarShear_coord (fun s ↦ 4 * amp * Real.cos (4 * s))
        hd2.differentiableAt 1]
      split_ifs
      · rw [hd2.deriv]
        simp [kolmogorovStationaryShear, amp]; ring
      · contradiction
    · have hpz : ∀ j : Fin 2,
          (partialDeriv j fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 := fun j ↦
        funext fun y ↦ by simp [partialDeriv_apply]
      rw [laplacian_vec_apply hu2.contDiffAt 1,
        show (fun y ↦ kolmogorovStationaryShear Re y 1) = fun _ ↦ (0 : ℝ) from
          funext fun _ ↦ by simp,
        laplacian_eq_sum_partialDeriv_of_contDiffAt (contDiff_const (c := (0 : ℝ))).contDiffAt,
        Fin.sum_univ_two, hpz 0, hpz 1]
      simp [partialDeriv_apply]
  have hns : IsIncompressibleNSSolution (1 / Re) kolmogorovForcing
      (fun _ ↦ kolmogorovStationaryShear Re) (fun _ _ ↦ 0) := by
    rw [isIncompressibleNSSolution_iff]
    refine ⟨(hsm.of_le (by simp)).comp contDiff_snd, fun _ ↦ ⟨hsm.of_le (by simp), contDiff_const⟩,
      fun _ x ↦ ?_, fun t x ↦ ?_⟩
    · rw [spatialDiv_eq_pointwiseDiv ((hsm.differentiable (by simp)) x), hsheq]
      exact pointwiseDiv_planarShearVelocity ((hψ_sm.differentiable (by simp)) (x 1))
    · have hdx := (hsm.differentiable (by simp)) x
      have hdivx : spatialDiv (kolmogorovStationaryShear Re) x = 0 := by
        rw [spatialDiv_eq_pointwiseDiv hdx, hsheq]
        exact pointwiseDiv_planarShearVelocity ((hψ_sm.differentiable (by simp)) (x 1))
      rw [show (Function.uncurry fun _ ↦ kolmogorovStationaryShear Re) =
            fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ kolmogorovStationaryShear Re q.2 from rfl,
          timeDerivVec_const_time, zero_add, divOuterProd_eq_directionalConvection hdx hdx hdivx,
          hsheq, directionalConvection_planarShearVelocity_self
            ((hψ_sm.differentiable (by simp)) (x 1)),
          ← hsheq, hlap x, show spatialGrad (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 from
            spatialGrad_const 0 x]
      ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          kolmogorovForcing_zero_coord, kolmogorovStationaryShear_zero_coord, neg_zero, zero_add]
        linear_combination Real.sin (4 * x 1) * mul_one_div_cancel hden.ne'
      · simp [kolmogorovForcing_one_coord]
  refine ⟨fun h0 ↦ (div_pos zero_lt_one hden).ne' ?_, hsm, hper, hns, ?_,
    (hasDerivAt_flowKineticEnergy_kolmogorov (mul_one_div_cancel hRe.ne') hns 0
      (Or.inl ⟨hper, fun _ _ ↦ rfl⟩)).unique (hasDerivAt_const 0 _)⟩
  · have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simpa [kolmogorovStationaryShear_zero_coord, show (4 : ℝ) * (Real.pi / 8) = Real.pi / 2 by ring,
      amp] using hz
  · have hint4 : ∫ x₁ in (0 : ℝ)..2 * Real.pi, Real.sin (4 * x₁) ^ 2 = Real.pi := by
      rw [intervalIntegral.integral_comp_mul_left (fun s ↦ Real.sin s ^ 2)
          (a := 0) (b := 2 * Real.pi) (c := 4) (by norm_num), mul_zero, integral_sin_sq,
        show (4 : ℝ) * (2 * Real.pi) = 0 + (4 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi]
      simp; ring
    rw [flowKineticEnergy]
    simp_rw [fun x ↦ show ‖kolmogorovStationaryShear Re x‖ ^ 2 = amp ^ 2 * Real.sin (4 * x 1) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [amp, mul_pow]]
    rw [setIntegral_euclideanFin2 zero_le_kolmogorovCorner (by fun_prop)]
    simp_rw [show ∀ x₀ x₁ : ℝ, ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]) 1 = x₁ from
      fun _ _ ↦ rfl]
    simp only [PiLp.zero_apply, kolmogorovCorner_apply, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hint4, smul_eq_mul, sub_zero]
    have := Real.pi_pos
    have hamp : 0 < amp := div_pos zero_lt_one hden
    positivity

end KolmogorovFlow

end Papers.arxiv_2504_05852
