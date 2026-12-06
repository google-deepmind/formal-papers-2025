/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. K. Cocke, A. Akerson, S. F. Gorske, K.
   T. Faber, K. Bhattacharya, "On recovering intragranular strain fields from grain-averaged
   strains obtained by high-energy X-ray diffraction microscopy", arXiv:2505.00834 (v1),
   https://arxiv.org/abs/2505.00834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuous Linear-Elasticity Strain Recovery Formulation

Formalizes the continuous mathematical setting of Section 2 (`\label{sec:problem_formulation}`,
Equations `\ref{eq:elas}`–`\ref{eq:comp}`) of Cocke et al. (`arXiv:2505.00834v1`):

1. **Heterogeneous Stiffness Field & Elastic Bilinear Form**: models the piecewise-constant
   uniformly positive-definite symmetric fourth-order stiffness tensor field `ℂ(x)` on a
   bounded connected Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) and builds the continuous symmetric
   bilinear energy form `heteroElasticBilin` on `SobolevH1Vec Ω`.
2. **Rigid-Body-Free Subspace & Pure-Neumann Coercivity**: defines the rigid-body-orthogonal
   closed subspace `rigidBodyFreeSubmodule hb` enforcing `\int_Ω u dV = 0` and
   `\int_Ω (x_i u_j - x_j u_i) dV = 0` (`\ref{eq:elas_constraint}`), proves Killing's rigidity
   lemma on connected domains, deduces Korn's inequality on `RigidBodyFreeH1Vec hb` via Korn's
   second inequality and Rellich–Kondrachov compactness, and proves coercivity of
   `rigidElasticBilin`.
3. **Neumann Solution Operator & Grain-Averaging Operator**: constructs the continuous linear
   solution operator `elasticSolutionOp : TractionL2 →L[ℝ] RigidBodyFreeH1Vec hb`
   (`\ref{eq:solution_operator}`) via Lax–Milgram, proves equivalence with the full weak
   Neumann elasticity equations (`\ref{eq:elas}`) on the equilibrated traction subspace
   `equilibratedTractionSubmodule` (`\ref{eq:t}`), proves injectivity of `elasticSolutionOp`
   on `equilibratedTractionSubmodule` via Stone–Weierstrass boundary-trace density, defines the
   admissible traction set `admissibleTractionSet` (`\ref{eq:admissible_tractions}`), and
   defines the grain-averaging operator `grainAvgOp` (`\ref{eq:ave}`) and composed forward
   operator `forwardStrainOp` (`\ref{eq:comp}`).

## Main declarations

* `Papers.arxiv_2505_00834.ElasticityTensorField`,
  `Papers.arxiv_2505_00834.heteroElasticBilin`,
  `Papers.arxiv_2505_00834.rigidBodyFreeSubmodule`,
  `Papers.arxiv_2505_00834.RigidBodyFreeH1Vec`,
  `Papers.arxiv_2505_00834.isCoercive_rigidElasticBilin`,
  `Papers.arxiv_2505_00834.TractionL2`,
  `Papers.arxiv_2505_00834.equilibratedTractionSubmodule`,
  `Papers.arxiv_2505_00834.admissibleTractionSet`,
  `Papers.arxiv_2505_00834.elasticSolutionOp`,
  `Papers.arxiv_2505_00834.elasticSolutionOp_weak_full`,
  `Papers.arxiv_2505_00834.injective_elasticSolutionOp`,
  `Papers.arxiv_2505_00834.grainAvgOp`,
  `Papers.arxiv_2505_00834.forwardStrainOp`.

## Source correspondence

* `\label{eq:elas}` (`hedm_strain_recovery.tex:74-81`): `rigidBodyFreeSubmodule`,
  `elasticSolutionOp_weak_full`.
* `\label{eq:admissible_tractions}` (`hedm_strain_recovery.tex:83-85`): `admissibleTractionSet`.
* `\label{eq:ave}` (`hedm_strain_recovery.tex:87-89`): `grainAvgOp`.
* `\label{eq:t}` (`hedm_strain_recovery.tex:91-93`): `equilibratedTractionSubmodule`.
* `\label{eq:solution_operator}` (`hedm_strain_recovery.tex:104-106`): `elasticSolutionOp`.
* `\label{eq:comp}` (`hedm_strain_recovery.tex:112-114`): `forwardStrainOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00834

open Bornology Filter LineDeriv MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal TestFunction Topology

/-! ### 1. Heterogeneous Fourth-Order Elasticity Tensor Field and Bilinear Form -/

section ElasticForm

/-- A measurable, uniformly bounded, symmetric, uniformly positive-definite fourth-order
stiffness tensor field `ℂ(x)` on `ℝ^d`. -/
structure ElasticityTensorField (d : ℕ) where
  /-- Pointwise fourth-order stiffness tensor `ℂ(x)_{ijkl}`. -/
  tensor : EuclideanSpace ℝ (Fin d) → Elasticity.FourthOrderTensor (Fin d)
  /-- Measurability of every tensor component. -/
  measurable : ∀ i j k l : Fin d, Measurable (fun x ↦ tensor x i j k l)
  /-- Minor and major symmetries of `ℂ(x)` at every point. -/
  symm : ∀ x : EuclideanSpace ℝ (Fin d),
    Elasticity.HasMinorSymm (tensor x) ∧ Elasticity.HasMajorSymm (tensor x)
  /-- Uniform pointwise upper bound on tensor entries. -/
  upperBound : ℝ
  /-- Positivity of the uniform upper bound. -/
  upperBound_pos : 0 < upperBound
  /-- Entrywise bound `|ℂ(x)_{ijkl}| ≤ upperBound`. -/
  bound_le : ∀ (x : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d), |tensor x i j k l| ≤ upperBound
  /-- Uniform coercivity constant on symmetric strain tensors. -/
  coerciveConst : ℝ
  /-- Positivity of the uniform coercivity constant. -/
  coerciveConst_pos : 0 < coerciveConst
  /-- Pointwise coercivity `c₀ ∑_{i,j} ε_{ij}² ≤ ∑_{i,j,k,l} ℂ(x)_{ijkl} ε_{ij} ε_{kl}` for
  symmetric `ε`. -/
  coercive_le : ∀ (x : EuclideanSpace ℝ (Fin d)) (ε : Matrix (Fin d) (Fin d) ℝ),
    ε.IsSymm →
      coerciveConst * (∑ i : Fin d, ∑ j : Fin d, (ε i j) ^ 2) ≤
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          tensor x i j k l * ε i j * ε k l

private abbrev QuadIdx (d : ℕ) := (Fin d × Fin d) × (Fin d × Fin d)

private def strainEntryL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i j : Fin d) :
    SobolevH1Vec Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (PiLp.proj 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) j).comp
    ((PiLp.proj 2 (fun _ : Fin d ↦
        PiLp 2 (fun _ : Fin d ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) i).comp
      (sobolevSymmStrainL (Ω := Ω)))

private lemma strainEntryL_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i j : Fin d) (u : SobolevH1Vec Ω) :
    strainEntryL i j u = sobolevSymmStrainL u i j := rfl

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_quadTerm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : ElasticityTensorField d) (u v : SobolevH1Vec Ω) (q : QuadIdx d) :
    IntegrableOn
      (fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
        (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 v x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have hu : MemLp (fun x ↦ strainEntryL q.1.1 q.1.2 u x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp (strainEntryL q.1.1 q.1.2 u)
  have hv : MemLp (fun x ↦ strainEntryL q.2.1 q.2.2 v x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp (strainEntryL q.2.1 q.2.2 v)
  have huv : IntegrableOn
      (fun x ↦ |strainEntryL q.1.1 q.1.2 u x * strainEntryL q.2.1 q.2.2 v x|)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (hu.integrable_mul hv).norm
  have hae : AEStronglyMeasurable
      (fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
        (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((C.measurable q.1.1 q.1.2 q.2.1 q.2.2).aestronglyMeasurable.mul hu.aestronglyMeasurable).mul
      hv.aestronglyMeasurable
  refine (huv.const_mul C.upperBound).mono' hae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, ← abs_mul]
  exact mul_le_mul_of_nonneg_right (C.bound_le x q.1.1 q.1.2 q.2.1 q.2.2) (abs_nonneg _)

private lemma integral_abs_mul_lp2_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    ∫ x, |f x * g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hint_fg : Integrable (fun x ↦ |f x * g x|) μ :=
    ((Lp.memLp f).integrable_mul (Lp.memLp g)).norm
  have hint_f2 : Integrable (fun x ↦ (f x) ^ 2) μ := (Lp.memLp f).integrable_sq
  have hint_g2 : Integrable (fun x ↦ (g x) ^ 2) μ := (Lp.memLp g).integrable_sq
  have hf_sq : ∫ x, (f x) ^ 2 ∂μ = ‖f‖ ^ 2 := by
    have h1 : ⟪f, f⟫_ℝ = ∫ x, f x * f x ∂μ := L2.inner_def f f
    rw [real_inner_self_eq_norm_sq] at h1
    simpa [sq] using h1.symm
  have hg_sq : ∫ x, (g x) ^ 2 ∂μ = ‖g‖ ^ 2 := by
    have h1 : ⟪g, g⟫_ℝ = ∫ x, g x * g x ∂μ := L2.inner_def g g
    rw [real_inner_self_eq_norm_sq] at h1
    simpa [sq] using h1.symm
  by_cases hf0 : ‖f‖ = 0
  · have hf_eq0 : f = 0 := norm_eq_zero.mp hf0
    have hf_ae : (f : α → ℝ) =ᵐ[μ] 0 := by rw [hf_eq0]; exact Lp.coeFn_zero ℝ 2 μ
    have h0 : ∫ x, |f x * g x| ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf_ae] with x hx
      simp [hx]
    rw [h0, hf0, zero_mul]
  by_cases hg0 : ‖g‖ = 0
  · have hg_eq0 : g = 0 := norm_eq_zero.mp hg0
    have hg_ae : (g : α → ℝ) =ᵐ[μ] 0 := by rw [hg_eq0]; exact Lp.coeFn_zero ℝ 2 μ
    have h0 : ∫ x, |f x * g x| ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hg_ae] with x hx
      simp [hx]
    rw [h0, hg0, mul_zero]
  have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
  have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
  let a : ℝ := ‖g‖ / (2 * ‖f‖)
  let b : ℝ := ‖f‖ / (2 * ‖g‖)
  have ha_nn : 0 ≤ a := div_nonneg hg_pos.le (by positivity)
  have hb_nn : 0 ≤ b := div_nonneg hf_pos.le (by positivity)
  have hsqrt : Real.sqrt a * Real.sqrt b = 1 / 2 := by
    rw [← Real.sqrt_mul ha_nn]
    have hab : a * b = (1 / 2 : ℝ) ^ 2 := by
      dsimp only [a, b]; field_simp [hf0, hg0]
    rw [hab, Real.sqrt_sq (by norm_num)]
  have hpt : ∀ x, |f x * g x| ≤ a * (f x) ^ 2 + b * (g x) ^ 2 := by
    intro x
    have hsq : 0 ≤ (Real.sqrt a * |f x| - Real.sqrt b * |g x|) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt a * |f x| - Real.sqrt b * |g x|) ^ 2 =
        a * (f x) ^ 2 + b * (g x) ^ 2 - |f x * g x| := by
      calc (Real.sqrt a * |f x| - Real.sqrt b * |g x|) ^ 2
          = (Real.sqrt a) ^ 2 * |f x| ^ 2 + (Real.sqrt b) ^ 2 * |g x| ^ 2 -
              2 * (Real.sqrt a * Real.sqrt b) * (|f x| * |g x|) := by ring
        _ = a * (f x) ^ 2 + b * (g x) ^ 2 - |f x * g x| := by
            rw [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, sq_abs, sq_abs, hsqrt, ← abs_mul]
            ring
    linarith
  have hle : ∫ x, |f x * g x| ∂μ ≤ ∫ x, (a * (f x) ^ 2 + b * (g x) ^ 2) ∂μ :=
    integral_mono hint_fg ((hint_f2.const_mul a).add (hint_g2.const_mul b)) hpt
  rw [integral_add (hint_f2.const_mul a) (hint_g2.const_mul b),
    integral_const_mul, integral_const_mul, hf_sq, hg_sq] at hle
  have hrhs : a * ‖f‖ ^ 2 + b * ‖g‖ ^ 2 = ‖f‖ * ‖g‖ := by
    dsimp only [a, b]; field_simp [hf0, hg0]; ring
  exact hle.trans_eq hrhs

private lemma norm_strainEntryL_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH1Vec Ω) (i j : Fin d) :
    ‖strainEntryL i j u‖ ≤ ‖u‖ := by
  calc ‖strainEntryL i j u‖
      ≤ ‖sobolevSymmStrainL u i‖ := PiLp.norm_apply_le (sobolevSymmStrainL u i) j
    _ ≤ ‖sobolevSymmStrainL u‖ := PiLp.norm_apply_le (sobolevSymmStrainL u) i
    _ ≤ ‖sobolevGradL u‖ := norm_sobolevSymmStrainL_le_norm_sobolevGradL u
    _ ≤ ‖u‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg u)
      rw [norm_sobolevH1Vec_sq_eq]
      linarith [sq_nonneg ‖sobolevH1VecValueL u‖]

private def rawElasticQuadSum {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : ElasticityTensorField d) (u v : SobolevH1Vec Ω) : ℝ :=
  ∑ q : QuadIdx d,
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
        (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 v x)

private lemma abs_rawElasticQuadSum_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : ElasticityTensorField d) (u v : SobolevH1Vec Ω) :
    |rawElasticQuadSum C u v| ≤ ((d : ℝ) ^ 4 * C.upperBound) * ‖u‖ * ‖v‖ := by
  dsimp only [rawElasticQuadSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : QuadIdx d,
          |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
              (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 v x)|
      ≤ ∑ _q : QuadIdx d, C.upperBound * (‖u‖ * ‖v‖) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have hdom : IntegrableOn
            (fun x ↦ C.upperBound *
              |strainEntryL q.1.1 q.1.2 u x * strainEntryL q.2.1 q.2.2 v x|)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
          ((Lp.memLp (strainEntryL q.1.1 q.1.2 u)).integrable_mul
            (Lp.memLp (strainEntryL q.2.1 q.2.2 v))).norm.const_mul C.upperBound
        have h1 : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
                (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 v x)| ≤
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              C.upperBound *
                |strainEntryL q.1.1 q.1.2 u x * strainEntryL q.2.1 q.2.2 v x| := by
          refine abs_integral_le_integral_abs.trans
            (setIntegral_mono_on (integrableOn_quadTerm C u v q).norm hdom
              Ω.isOpen.measurableSet fun x _ ↦ ?_)
          rw [abs_mul, abs_mul, mul_assoc, ← abs_mul]
          exact mul_le_mul_of_nonneg_right (C.bound_le x q.1.1 q.1.2 q.2.1 q.2.2) (abs_nonneg _)
        rw [integral_const_mul] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.upperBound_pos.le)
        exact (integral_abs_mul_lp2_le (strainEntryL q.1.1 q.1.2 u)
          (strainEntryL q.2.1 q.2.2 v)).trans
          (mul_le_mul (norm_strainEntryL_le u q.1.1 q.1.2)
            (norm_strainEntryL_le v q.2.1 q.2.2) (norm_nonneg _) (norm_nonneg _))
    _ = ((d : ℝ) ^ 4 * C.upperBound) * ‖u‖ * ‖v‖ := by
        simp [QuadIdx]; ring

private def rawElasticRightCLM {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : ElasticityTensorField d) (u : SobolevH1Vec Ω) : SobolevH1Vec Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ rawElasticQuadSum C u v
      map_add' := fun v₁ v₂ ↦ by
        dsimp only [rawElasticQuadSum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hkl := map_add (strainEntryL (Ω := Ω) q.2.1 q.2.2) v₁ v₂
        have hae : (fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
            (strainEntryL q.1.1 q.1.2 u x) *
            (strainEntryL q.2.1 q.2.2 (v₁ + v₂) x)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
              (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 v₁ x) +
              C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
              (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 v₂ x) := by
          rw [hkl]
          filter_upwards [Lp.coeFn_add (strainEntryL q.2.1 q.2.2 v₁)
            (strainEntryL q.2.1 q.2.2 v₂)] with x hx
          simp only [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (integrableOn_quadTerm C u v₁ q)
          (integrableOn_quadTerm C u v₂ q)]
      map_smul' := fun c v ↦ by
        dsimp only [rawElasticQuadSum, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hkl := map_smul (strainEntryL (Ω := Ω) q.2.1 q.2.2) c v
        have hae : (fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
            (strainEntryL q.1.1 q.1.2 u x) *
            (strainEntryL q.2.1 q.2.2 (c • v) x)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ c * (C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
              (strainEntryL q.1.1 q.1.2 u x) *
              (strainEntryL q.2.1 q.2.2 v x)) := by
          rw [hkl]
          filter_upwards [Lp.coeFn_smul c (strainEntryL q.2.1 q.2.2 v)] with x hx
          simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    (((d : ℝ) ^ 4 * C.upperBound) * ‖u‖)
    fun v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        abs_rawElasticQuadSum_le C u v

/-- Continuous bilinear elastic energy form `a_ℂ(u, v) = ∫_Ω ℂ(x) ε(u) : ε(v) dV` on
`SobolevH1Vec Ω`. -/
def heteroElasticBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : ElasticityTensorField d) : SobolevH1Vec Ω →L[ℝ] SobolevH1Vec Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := rawElasticRightCLM C
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        change rawElasticQuadSum C (u₁ + u₂) v = rawElasticQuadSum C u₁ v + rawElasticQuadSum C u₂ v
        dsimp only [rawElasticQuadSum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hij := map_add (strainEntryL (Ω := Ω) q.1.1 q.1.2) u₁ u₂
        have hae : (fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
            (strainEntryL q.1.1 q.1.2 (u₁ + u₂) x) *
            (strainEntryL q.2.1 q.2.2 v x)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
              (strainEntryL q.1.1 q.1.2 u₁ x) * (strainEntryL q.2.1 q.2.2 v x) +
              C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
              (strainEntryL q.1.1 q.1.2 u₂ x) * (strainEntryL q.2.1 q.2.2 v x) := by
          rw [hij]
          filter_upwards [Lp.coeFn_add (strainEntryL q.1.1 q.1.2 u₁)
            (strainEntryL q.1.1 q.1.2 u₂)] with x hx
          simp only [hx, Pi.add_apply, mul_add, add_mul]
        rw [integral_congr_ae hae, integral_add (integrableOn_quadTerm C u₁ v q)
          (integrableOn_quadTerm C u₂ v q)]
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        change rawElasticQuadSum C (c • u) v = c * rawElasticQuadSum C u v
        dsimp only [rawElasticQuadSum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hij := map_smul (strainEntryL (Ω := Ω) q.1.1 q.1.2) c u
        have hae : (fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
            (strainEntryL q.1.1 q.1.2 (c • u) x) *
            (strainEntryL q.2.1 q.2.2 v x)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ c * (C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
              (strainEntryL q.1.1 q.1.2 u x) *
              (strainEntryL q.2.1 q.2.2 v x)) := by
          rw [hij]
          filter_upwards [Lp.coeFn_smul c (strainEntryL q.1.1 q.1.2 u)] with x hx
          simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    ((d : ℝ) ^ 4 * C.upperBound)
    fun u ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (by positivity) C.upperBound_pos.le) (norm_nonneg u))
      fun v ↦ by
        change |rawElasticQuadSum C u v| ≤ ((d : ℝ) ^ 4 * C.upperBound) * ‖u‖ * ‖v‖
        exact abs_rawElasticQuadSum_le C u v

private lemma heteroElasticBilin_eq_rawElasticQuadSum {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (C : ElasticityTensorField d)
    (u v : SobolevH1Vec Ω) :
    heteroElasticBilin C u v = rawElasticQuadSum C u v := rfl

private lemma quadSum_eq_nested {d : ℕ} (f : Fin d → Fin d → Fin d → Fin d → ℝ) :
    (∑ q : QuadIdx d, f q.1.1 q.1.2 q.2.1 q.2.2) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, f i j k l := by
  simp only [QuadIdx, Fintype.sum_prod_type]

/-- Evaluation formula for `heteroElasticBilin`. -/
theorem heteroElasticBilin_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : ElasticityTensorField d) (u v : SobolevH1Vec Ω) :
    heteroElasticBilin C u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          C.tensor x i j k l * (sobolevSymmStrainL u i j x) * (sobolevSymmStrainL v k l x) := by
  rw [heteroElasticBilin_eq_rawElasticQuadSum]
  dsimp only [rawElasticQuadSum]
  rw [← integral_finset_sum_aux Finset.univ _ fun q _ ↦ integrableOn_quadTerm C u v q]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  exact quadSum_eq_nested fun i j k l ↦
    C.tensor x i j k l * (strainEntryL i j u x) * (strainEntryL k l v x)

/-- Symmetry of `heteroElasticBilin` following from major symmetry of `ℂ(x)`. -/
theorem heteroElasticBilin_symm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : ElasticityTensorField d) (u v : SobolevH1Vec Ω) :
    heteroElasticBilin C u v = heteroElasticBilin C v u := by
  rw [heteroElasticBilin_eq_rawElasticQuadSum, heteroElasticBilin_eq_rawElasticQuadSum]
  dsimp only [rawElasticQuadSum]
  let swapQ : QuadIdx d ≃ QuadIdx d := Equiv.prodComm (Fin d × Fin d) (Fin d × Fin d)
  refine Fintype.sum_equiv swapQ _ _ fun q ↦ ?_
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  have hmaj := Elasticity.hasMajorSymm_iff.mp (C.symm x).2 q.1.1 q.1.2 q.2.1 q.2.2
  dsimp only [swapQ, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hmaj]
  ring

private lemma norm_sobolevSymmStrainL_sq_eq_integral {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevH1Vec Ω) :
    ‖sobolevSymmStrainL u‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ p : Fin d × Fin d, (strainEntryL p.1 p.2 u x) ^ 2 := by
  have hsum : ‖sobolevSymmStrainL u‖ ^ 2 =
      ∑ p : Fin d × Fin d, ‖strainEntryL p.1 p.2 u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [PiLp.norm_sq_eq_of_L2]
    rw [Fintype.sum_prod_type]
    rfl
  have hij (p : Fin d × Fin d) : ‖strainEntryL p.1 p.2 u‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (strainEntryL p.1 p.2 u x) ^ 2 := by
    have h1 : ⟪strainEntryL p.1 p.2 u, strainEntryL p.1 p.2 u⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          strainEntryL p.1 p.2 u x * strainEntryL p.1 p.2 u x := L2.inner_def _ _
    rw [real_inner_self_eq_norm_sq] at h1
    calc ‖strainEntryL p.1 p.2 u‖ ^ 2 =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              strainEntryL p.1 p.2 u x * strainEntryL p.1 p.2 u x := h1
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (strainEntryL p.1 p.2 u x) ^ 2 := by
            simp_rw [sq]
  rw [hsum]
  simp_rw [hij]
  rw [← integral_finset_sum_aux Finset.univ _ fun p _ ↦
    (Lp.memLp (strainEntryL p.1 p.2 u)).integrable_sq]

/-- Strain coercivity of `heteroElasticBilin`: `c₀ ‖ε(u)‖_{L²}² ≤ a_ℂ(u, u)`. -/
theorem heteroElasticBilin_strain_coercive {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : ElasticityTensorField d) (u : SobolevH1Vec Ω) :
    C.coerciveConst * ‖sobolevSymmStrainL u‖ ^ 2 ≤ heteroElasticBilin C u u := by
  have hint_lhs : IntegrableOn
      (fun x ↦ C.coerciveConst * ∑ p : Fin d × Fin d, (strainEntryL p.1 p.2 u x) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (integrable_finset_sum_aux Finset.univ _ fun p _ ↦
      (Lp.memLp (strainEntryL p.1 p.2 u)).integrable_sq).const_mul C.coerciveConst
  have hint_rhs : IntegrableOn
      (fun x ↦ ∑ q : QuadIdx d,
        C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
          (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 u x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    integrable_finset_sum_aux Finset.univ _ fun q _ ↦ integrableOn_quadTerm C u u q
  rw [norm_sobolevSymmStrainL_sq_eq_integral, ← integral_const_mul,
    heteroElasticBilin_eq_rawElasticQuadSum]
  dsimp only [rawElasticQuadSum]
  rw [← integral_finset_sum_aux Finset.univ _ fun q _ ↦ integrableOn_quadTerm C u u q]
  refine setIntegral_mono_on hint_lhs hint_rhs Ω.isOpen.measurableSet fun x _ ↦ ?_
  let ε : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ strainEntryL i j u x
  have hε_symm : ε.IsSymm := by
    ext i j
    have hsym := congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ↦
      (f : EuclideanSpace ℝ (Fin d) → ℝ) x) (sobolevSymmStrainL_symm u j i)
    simpa [ε, strainEntryL_apply] using hsym
  have hpt := C.coercive_le x ε hε_symm
  rw [Fintype.sum_prod_type]
  rw [quadSum_eq_nested (fun i j k l ↦
    C.tensor x i j k l * (strainEntryL i j u x) * (strainEntryL k l u x))]
  simpa [ε, strainEntryL_apply] using hpt

/-- Left-annihilation when `ε(u) = 0`. -/
theorem heteroElasticBilin_eq_zero_of_strain_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (C : ElasticityTensorField d)
    {u : SobolevH1Vec Ω} (hu : sobolevSymmStrainL u = 0) (v : SobolevH1Vec Ω) :
    heteroElasticBilin C u v = 0 := by
  rw [heteroElasticBilin_eq_rawElasticQuadSum]
  dsimp only [rawElasticQuadSum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have h0 : strainEntryL (Ω := Ω) q.1.1 q.1.2 u = 0 := by
    rw [strainEntryL_apply, hu]; rfl
  have hae : (fun x ↦ C.tensor x q.1.1 q.1.2 q.2.1 q.2.2 *
      (strainEntryL q.1.1 q.1.2 u x) * (strainEntryL q.2.1 q.2.2 v x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ 0 := by
    rw [h0]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx
    simp only [hx, Pi.zero_apply, mul_zero, zero_mul]
  exact integral_eq_zero_of_ae hae

end ElasticForm

/-! ### 2. Rigid-Body-Free Subspace, Korn's Inequality, and Pure-Neumann Coercivity -/

section RigidBodyFree

private lemma coordMemLp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine MemLp.mono' (memLp_const (max R 0))
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have h1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hR hx
  rw [mem_closedBall_zero_iff] at h1
  have hxi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs]
  exact hxi.trans (h1.trans (le_max_left R 0))

private def coordLp2 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (coordMemLp hb i).toLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)

private lemma coordLp2_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    (coordLp2 hb i : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ x i :=
  (coordMemLp hb i).coeFn_toLp

/-- Continuous linear functional computing the componentwise volume mean `∫_Ω u_i dV`. -/
def meanFunctionalL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) :
    SobolevH1Vec Ω →L[ℝ] ℝ :=
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  (innerSL ℝ (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ))).comp
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
      (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) i))

/-- Evaluation of `meanFunctionalL`. -/
theorem meanFunctionalL_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) (u : SobolevH1Vec Ω) :
    meanFunctionalL hb i u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (u i) x := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  dsimp only [meanFunctionalL, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)]
    with x hx
  simp only [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one,
    PiLp.proj_apply, W1p.valueL_apply]

/-- Continuous linear functional computing the angular-momentum component
`∫_Ω (x_i u_j - x_j u_i) dV`. -/
def momentFunctionalL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i j : Fin d) :
    SobolevH1Vec Ω →L[ℝ] ℝ :=
  ((innerSL ℝ (coordLp2 hb i)).comp
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) j))) -
    ((innerSL ℝ (coordLp2 hb j)).comp
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) i)))

/-- Evaluation of `momentFunctionalL`. -/
theorem momentFunctionalL_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i j : Fin d) (u : SobolevH1Vec Ω) :
    momentFunctionalL hb i j u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (x i * W1p.value (u j) x - x j * W1p.value (u i) x) := by
  rw [momentFunctionalL, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
    PiLp.proj_apply, PiLp.proj_apply, W1p.valueL_apply, W1p.valueL_apply]
  rw [L2.inner_def, L2.inner_def, ← integral_sub]
  · refine integral_congr_ae ?_
    filter_upwards [coordLp2_ae hb i, coordLp2_ae hb j] with x hxi hxj
    simp only [hxi, hxj, RCLike.inner_apply, conj_trivial]
    ring
  · exact L2.integrable_inner (coordLp2 hb i) (W1p.value (u j))
  · exact L2.integrable_inner (coordLp2 hb j) (W1p.value (u i))

/-- Closed subspace of `H¹(Ω; ℝ^d)` orthogonal to infinitesimal rigid-body translations and
rotations (`\int_Ω u dV = 0` and `\int_Ω (x_i u_j - x_j u_i) dV = 0`,
Eq. `\ref{eq:elas_constraint}`). -/
def rigidBodyFreeSubmodule {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Submodule ℝ (SobolevH1Vec Ω) :=
  (⨅ i : Fin d, LinearMap.ker (meanFunctionalL hb i).toLinearMap) ⊓
    (⨅ p : {p : Fin d × Fin d // p.1 < p.2},
      LinearMap.ker (momentFunctionalL hb p.1.1 p.1.2).toLinearMap)

/-- Hilbert space of rigid-body-orthogonal `H¹(Ω; ℝ^d)` displacements
(`\ref{eq:elas_constraint}`). -/
abbrev RigidBodyFreeH1Vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  rigidBodyFreeSubmodule hb

/-- Membership characterization for `rigidBodyFreeSubmodule`. -/
theorem mem_rigidBodyFreeSubmodule_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u : SobolevH1Vec Ω) :
    u ∈ rigidBodyFreeSubmodule hb ↔
      (∀ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (u i) x = 0) ∧
      (∀ i j : Fin d, i < j →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (x i * W1p.value (u j) x - x j * W1p.value (u i) x) = 0) := by
  simp only [rigidBodyFreeSubmodule, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, meanFunctionalL_apply, momentFunctionalL_apply, Subtype.forall,
    Prod.forall]

/-- `rigidBodyFreeSubmodule hb` is topologically closed in `SobolevH1Vec Ω`. -/
theorem isClosed_rigidBodyFreeSubmodule {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsClosed (rigidBodyFreeSubmodule hb : Set (SobolevH1Vec Ω)) := by
  dsimp only [rigidBodyFreeSubmodule]
  rw [Submodule.coe_inf]
  refine IsClosed.inter ?_ ?_
  · rw [Submodule.coe_iInf]
    exact isClosed_iInter fun i ↦ (meanFunctionalL hb i).isClosed_ker
  · rw [Submodule.coe_iInf]
    exact isClosed_iInter fun p ↦ (momentFunctionalL hb p.1.1 p.1.2).isClosed_ker

/-- Complete-space instance on `RigidBodyFreeH1Vec hb`. -/
instance completeSpace_rigidBodyFreeSubmodule {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    CompleteSpace (RigidBodyFreeH1Vec hb) :=
  (isClosed_rigidBodyFreeSubmodule hb).completeSpace_coe

/-- **Killing's Lemma**: if `ε(u) = 0` on a bounded connected open set `Ω ⊆ ℝ^d`, then
`u(x) = a + B x` a.e. on `Ω` for a translation `a` and skew-symmetric matrix `B`. -/
theorem exists_rigidMotion_of_strain_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : SobolevH1Vec Ω} (hu : sobolevSymmStrainL u = 0) :
    ∃ (a : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
      (∀ i j : Fin d, B i j = -B j i) ∧
      ∀ i : Fin d,
        W1p.value (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ a i + ∑ j : Fin d, B i j * x j := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun m ↦ EuclideanSpace.single m (1 : ℝ)
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hskew_lp (i j : Fin d) : w1pPartialDerivL j (u i) = -w1pPartialDerivL i (u j) := by
    have h0 : sobolevSymmStrainL u i j = 0 := by
      simpa only [PiLp.zero_apply] using congrArg (fun M ↦ M i j) hu
    rw [sobolevSymmStrainL_apply, smul_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_left (h0.resolve_left (by norm_num))
  have hwd (i j : Fin d) :
      HasWeakLineDerivOn volume Ω (W1p.value (u i)) (w1pPartialDerivL j (u i)) (e j) := by
    refine ((W1p.hasWeakFDerivOn (u i)).hasWeakLineDerivOn (e j)).congr_ae_deriv ?_
    filter_upwards [w1pPartialDerivL_apply_ae j (u i)] with x hx
    rw [innerSL_apply_apply, hx]
  have hsecond (φ : 𝓓(Ω, ℝ)) (i j k : Fin d) :
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (e k) •
        (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    let I : Fin d → Fin d → Fin d → ℝ := fun a b c ↦
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (e c) •
        (w1pPartialDerivL b (u a) : EuclideanSpace ℝ (Fin d) → ℝ) x
    have hanti (a b c : Fin d) : I a b c = -I b a c := by
      have hae : (w1pPartialDerivL b (u a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ -(w1pPartialDerivL a (u b) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        rw [hskew_lp a b]; exact Lp.coeFn_neg (w1pPartialDerivL a (u b))
      dsimp only [I]
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ (e c),
        ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ (e c),
        ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx, smul_neg]
    have hsym (a b c : Fin d) : I a b c = I a c b := by
      have hrep (p q : Fin d) : I a p q =
          -∫ x, lineDeriv ℝ (∂_{e q} φ : 𝓓(Ω, ℝ)) x (e p) • W1p.value (u a) x := by
        have h1 := (hwd a p).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{e q} φ)
        have h2 : (∫ x, (∂_{e q} φ) x •
            (w1pPartialDerivL p (u a) : EuclideanSpace ℝ (Fin d) → ℝ) x) = I a p q := by
          dsimp only [I]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [TestFunction.lineDerivOp_apply]
        linarith
      rw [hrep b c, hrep c b]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [TestFunction.lineDeriv_lineDerivOp_comm φ (e c) (e b) x]
    have hbraid : I i j k = -I i j k := calc
      I i j k = -I j i k := hanti i j k
      _ = -I j k i := by rw [hsym j i k]
      _ = I k j i := by rw [hanti j k i, neg_neg]
      _ = I k i j := hsym k j i
      _ = -I i k j := hanti k i j
      _ = -I i j k := by rw [hsym i k j]
    change I i j k = 0; linarith
  have hconst_exists (i j : Fin d) :
      ∃ c : ℝ, (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c := by
    have hloc : LocallyIntegrableOn
        (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      IntegrableOn.locallyIntegrableOn
        ((Lp.memLp (w1pPartialDerivL j (u i))).integrable one_le_two)
    have hline (k : Fin d) :
        HasWeakLineDerivOn volume Ω (w1pPartialDerivL j (u i)) (fun _ ↦ (0 : ℝ)) (e k) := by
      rw [hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, hloc, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
      simpa using hsecond φ i j k
    have hwf0 : HasWeakFDerivOn volume Ω (w1pPartialDerivL j (u i))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := by
      refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall hloc fun k ↦ ?_
      simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, zero_apply] using
        hline k
    have hwf : HasWeakFDerivOn volume Ω (w1pPartialDerivL j (u i))
        (fun x ↦ innerSL ℝ ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x)) := by
      refine hwf0.congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
      rw [hx, Pi.zero_apply, map_zero]
    let w : W1p volume Ω 2 := W1p.mk (w1pPartialDerivL j (u i)) 0 hwf
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected
      (W1p.gradient_mk _ _ hwf)
    refine ⟨c, ?_⟩
    rw [show W1p.value w = w1pPartialDerivL j (u i) from W1p.value_mk _ _ hwf] at hc
    exact hc
  choose b hb_ae using hconst_exists
  have _ : (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).NeBot := ae_neBot.mpr (by
    rw [ne_eq, Measure.restrict_eq_zero]
    exact Ω.isOpen.measure_ne_zero volume hconn.nonempty)
  have hb_skew (i j : Fin d) : b i j = -b j i := by
    have hae_neg : (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ -(w1pPartialDerivL i (u j) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [hskew_lp i j]; exact Lp.coeFn_neg (w1pPartialDerivL i (u j))
    have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), b i j = -b j i := by
      filter_upwards [hb_ae i j, hb_ae j i, hae_neg] with x h1 h2 h3
      rw [← h1, h3, h2]
    exact hpt.exists.choose_spec
  obtain ⟨R, hΩ_sub⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hdiff_const (i : Fin d) :
      ∃ c : ℝ, W1p.value (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c + ∑ j : Fin d, b i j * x j := by
    let g_i : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ b i j)
    let f_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ g_i
    have hf_eq (x : EuclideanSpace ℝ (Fin d)) : f_i x = ∑ j : Fin d, b i j * x j := by
      simp only [f_i, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, g_i]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hf_mem : MemLp (f_i : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine MemLp.mono' (memLp_const (‖f_i‖ * max R 0)) f_i.continuous.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have h1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hΩ_sub hx
      rw [mem_closedBall_zero_iff] at h1
      exact (f_i.le_opNorm x).trans
        (mul_le_mul_of_nonneg_left (h1.trans (le_max_left R 0)) (norm_nonneg f_i))
    let gLp : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) g_i
    have hwf_v : HasWeakFDerivOn volume Ω (hf_mem.toLp (f_i : EuclideanSpace ℝ (Fin d) → ℝ))
        (fun x ↦ innerSL ℝ (gLp x)) := by
      have hfd : ∀ x : EuclideanSpace ℝ (Fin d),
          fderiv ℝ (f_i : EuclideanSpace ℝ (Fin d) → ℝ) x = f_i := fun x ↦ f_i.hasFDerivAt.fderiv
      have hloc : LocallyIntegrableOn (fderiv ℝ (f_i : EuclideanSpace ℝ (Fin d) → ℝ))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
        rw [show fderiv ℝ (f_i : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ f_i from funext hfd]
        exact locallyIntegrableOn_const f_i
      refine ((hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
        (fun x _ ↦ f_i.differentiableAt)).congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_const 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) g_i] with x hx
      rw [hfd x, hx]; rfl
    let v : W1p volume Ω 2 := W1p.mk (hf_mem.toLp (f_i : EuclideanSpace ℝ (Fin d) → ℝ)) gLp hwf_v
    have hgrad_eq : W1p.gradient (u i - v) = 0 := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply, sub_eq_zero,
        W1p.gradient_mk _ _ hwf_v]
      refine Lp.ext ?_
      have hcoord : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∀ j : Fin d, W1p.gradient (u i) x j = g_i j := by
        rw [ae_all_iff]; intro j
        filter_upwards [w1pPartialDerivL_apply_ae j (u i), hb_ae i j] with x hx1 hx2
        have hx1' : W1p.gradient (u i) x j = w1pPartialDerivL j (u i) x := by
          rw [hx1, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
        rw [hx1', hx2]
      filter_upwards [hcoord, Lp.coeFn_const 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) g_i] with x hx1 hx2
      rw [hx2]; exact PiLp.ext fun j ↦ hx1 j
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected hgrad_eq
    refine ⟨c, ?_⟩
    filter_upwards [hc, W1p.value_sub_ae (u i) v, hf_mem.coeFn_toLp] with x h1 h2 h3
    rw [W1p.value_mk _ _ hwf_v, Pi.sub_apply] at h2
    have hsub : W1p.value (u i) x - f_i x = c := by rw [← h3, ← h2]; exact h1
    rw [← hf_eq x]; linarith
  choose a_coord ha_coord using hdiff_const
  exact ⟨a_coord, Matrix.of b, hb_skew, ha_coord⟩

/-- **Rigid-Body Elimination**: if an affine rigid motion `a + B x` (`B` skew-symmetric) has zero
mean and zero angular momentum on a bounded nonempty open set `Ω ⊆ ℝ^d`, then `a = 0` and
`B = 0`. -/
theorem rigidMotion_eq_zero_of_moments_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (a : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (hB_skew : ∀ i j : Fin d, B i j = -B j i)
    (hmean : ∀ i : Fin d,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (a i + ∑ j : Fin d, B i j * x j) = 0)
    (hmom : ∀ i j : Fin d, i < j →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (x i * (a j + ∑ k : Fin d, B j k * x k) -
         x j * (a i + ∑ k : Fin d, B i k * x k)) = 0) :
    a = 0 ∧ B = 0 := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  let volΩ : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let xBar : Fin d → ℝ := fun j ↦ volΩ⁻¹ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j
  have hint_coord (j : Fin d) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x j)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    ((Lp.memLp (coordLp2 hb j)).integrable one_le_two).congr (coordLp2_ae hb j)
  have ha_eq (i : Fin d) : a i = -∑ j : Fin d, B i j * xBar j := by
    have hm := hmean i
    rw [integral_add (integrableOn_const hb.measure_lt_top.ne)
      (integrable_finset_sum_aux Finset.univ _ fun j _ ↦ (hint_coord j).const_mul (B i j)),
      setIntegral_const, smul_eq_mul,
      integral_finset_sum_aux Finset.univ _ fun j _ ↦ (hint_coord j).const_mul (B i j)] at hm
    simp_rw [integral_const_mul] at hm
    have hmul : volΩ * (a i + ∑ j : Fin d, B i j * xBar j) = 0 := by
      dsimp only [volΩ, xBar]
      calc volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
              (a i + ∑ j : Fin d, B i j *
                ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
                  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j))
          = volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * a i +
              ∑ j : Fin d, B i j * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), x j := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [hvol_pos.ne']
        _ = 0 := hm
    have hzero := (mul_eq_zero.mp hmul).resolve_left hvol_pos.ne'
    linarith
  let r : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun x i ↦ ∑ j : Fin d, B i j * (x j - xBar j)
  have hr_eq (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      a i + ∑ j : Fin d, B i j * x j = r x i := by
    dsimp only [r]; rw [ha_eq i]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hint_r (i : Fin d) : IntegrableOn (fun x ↦ r x i)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    integrable_finset_sum_aux Finset.univ _ fun j _ ↦
      ((hint_coord j).sub (integrableOn_const hb.measure_lt_top.ne)).const_mul (B i j)
  have hint_xr (i j : Fin d) : IntegrableOn (fun x ↦ x i * r x j)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    obtain ⟨R, hΩ_sub⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    refine ((hint_r j).norm.const_mul (max R 0)).mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).aestronglyMeasurable.mul
        (hint_r j).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    have h1 := hΩ_sub hxΩ; rw [mem_closedBall_zero_iff] at h1
    have hxi : |x i| ≤ max R 0 := (PiLp.norm_apply_le x i).trans (h1.trans (le_max_left R 0))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
  have hint_yr (i j : Fin d) : IntegrableOn (fun x ↦ (x i - xBar i) * r x j)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    have heq : (fun x ↦ (x i - xBar i) * r x j) = fun x ↦ x i * r x j - xBar i * r x j := by
      ext x; ring
    rw [heq]; exact (hint_xr i j).sub ((hint_r j).const_mul (xBar i))
  have hmom_all (i j : Fin d) :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((x i - xBar i) * r x j - (x j - xBar j) * r x i) = 0 := by
    have hmean_r (k : Fin d) : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), r x k = 0 := by
      have h1 := hmean k
      simp_rw [hr_eq] at h1; exact h1
    have hraw (p q : Fin d) (hpq : p < q) :
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (x p * r x q - x q * r x p) = 0 := by
      have h1 := hmom p q hpq
      simp_rw [hr_eq] at h1; exact h1
    have hshift : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((x i - xBar i) * r x j - (x j - xBar j) * r x i) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (x i * r x j - x j * r x i)) -
          xBar i * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), r x j) +
          xBar j * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), r x i) := by
      have hdecomp : (fun x ↦ (x i - xBar i) * r x j - (x j - xBar j) * r x i) =
          fun x ↦ (x i * r x j - x j * r x i) - xBar i * r x j + xBar j * r x i := by
        ext x; ring
      rw [hdecomp, integral_add (f := fun x ↦ x i * r x j - x j * r x i - xBar i * r x j)
        (g := fun x ↦ xBar j * r x i)
        (((hint_xr i j).sub (hint_xr j i)).sub ((hint_r j).const_mul _)) ((hint_r i).const_mul _),
        integral_sub (f := fun x ↦ x i * r x j - x j * r x i) (g := fun x ↦ xBar i * r x j)
        ((hint_xr i j).sub (hint_xr j i)) ((hint_r j).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hshift, hmean_r j, hmean_r i, mul_zero, mul_zero, sub_zero, add_zero]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hraw i j hij
    · simp
    · have hneg : (fun x ↦ x i * r x j - x j * r x i) = fun x ↦ -(x j * r x i - x i * r x j) := by
        ext x; ring
      rw [hneg, integral_neg, hraw j i hji, neg_zero]
  have hsum_zero : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ j : Fin d, (r x j) ^ 2 = 0 := by
    have h1 : ∑ p : Fin d × Fin d, B p.2 p.1 *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((x p.1 - xBar p.1) * r x p.2 - (x p.2 - xBar p.2) * r x p.1) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hmom_all p.1 p.2, mul_zero]
    have h2 : ∑ p : Fin d × Fin d, B p.2 p.1 *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((x p.1 - xBar p.1) * r x p.2 - (x p.2 - xBar p.2) * r x p.1) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ p : Fin d × Fin d,
            B p.2 p.1 * ((x p.1 - xBar p.1) * r x p.2 - (x p.2 - xBar p.2) * r x p.1) := by
      simp_rw [← integral_const_mul]
      rw [← integral_finset_sum_aux Finset.univ]
      intro p _
      exact ((hint_yr p.1 p.2).sub (hint_yr p.2 p.1)).const_mul (B p.2 p.1)
    have h3 : ∀ x : EuclideanSpace ℝ (Fin d),
        ∑ p : Fin d × Fin d,
          B p.2 p.1 * ((x p.1 - xBar p.1) * r x p.2 - (x p.2 - xBar p.2) * r x p.1) =
        2 * ∑ j : Fin d, (r x j) ^ 2 := by
      intro x
      rw [Fintype.sum_prod_type]
      have hsplit : ∑ i : Fin d, ∑ j : Fin d,
            B j i * ((x i - xBar i) * r x j - (x j - xBar j) * r x i) =
          (∑ j : Fin d, (∑ i : Fin d, B j i * (x i - xBar i)) * r x j) +
          (∑ i : Fin d, (∑ j : Fin d, B i j * (x j - xBar j)) * r x i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun i j ↦ B j i * ((x i - xBar i) * r x j))]
        have hswap : (∑ i : Fin d, ∑ j : Fin d, B j i * ((x j - xBar j) * r x i)) =
            -(∑ i : Fin d, ∑ j : Fin d, B i j * (x j - xBar j) * r x i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hB_skew j i]; ring
        rw [hswap]
        have hassoc1 : (∑ j : Fin d, ∑ i : Fin d, B j i * ((x i - xBar i) * r x j)) =
            ∑ j : Fin d, (∑ i : Fin d, B j i * (x i - xBar i)) * r x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hassoc2 : (∑ i : Fin d, ∑ j : Fin d, B i j * (x j - xBar j) * r x i) =
            ∑ i : Fin d, (∑ j : Fin d, B i j * (x j - xBar j)) * r x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
        rw [hassoc1, hassoc2, sub_neg_eq_add]
        refine congrArg (fun s : ℝ ↦ s + s) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsplit]
      have hr_fold : ∀ m : Fin d, (∑ n : Fin d, B m n * (x n - xBar n)) * r x m = (r x m) ^ 2 := by
        intro m; dsimp only [r]; ring
      simp_rw [hr_fold]; ring
    rw [h2] at h1
    simp_rw [h3] at h1
    rw [integral_const_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
  have hcont_r : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, (r x j) ^ 2) := by
    have hlin (j : Fin d) : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ r x j) := by
      dsimp only [r]
      refine Finset.univ.induction_on continuous_const fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).sub continuous_const)).add ih
    refine Finset.univ.induction_on continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact ((hlin a).pow 2).add ih
  have hint_r_sq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, (r x j) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    obtain ⟨R, hΩ_sub⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    refine integrable_finset_sum_aux Finset.univ _ fun j _ ↦ ?_
    let M : ℝ := ∑ i : Fin d, |B j i| * (max R 0 + |xBar i|)
    refine ((hint_r j).norm.const_mul M).mono' ((hint_r j).aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    have h1 := hΩ_sub hxΩ; rw [mem_closedBall_zero_iff] at h1
    have hbound : |r x j| ≤ M := by
      dsimp only [r, M]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hxi : |x i| ≤ max R 0 := (PiLp.norm_apply_le x i).trans (h1.trans (le_max_left R 0))
      exact (abs_sub _ _).trans (add_le_add_left hxi _)
    rw [Real.norm_eq_abs, sq, abs_mul]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  have hae_zero : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, (r x j) ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg
      (fun x ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hint_r_sq]
    exact hsum_zero
  have hall_zero : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ j : Fin d, r x j = 0 := by
    have hpt : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ j : Fin d, (r x j) ^ 2 = 0 := by
      have heq_on : EqOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, (r x j) ^ 2) 0
          (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        Measure.eqOn_open_of_ae_eq hae_zero Ω.isOpen hcont_r.continuousOn continuousOn_const
      exact fun x hx ↦ heq_on hx
    intro x hx j
    have hsum0 := hpt x hx
    have hsq0 : (r x j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (r x k)).mp hsum0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  have hB0 : B = 0 := by
    ext j k
    let ek : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (Pi.single (M := fun _ : Fin d ↦ ℝ) k (1 : ℝ))
    have hek_norm : ‖ek‖ = 1 := by
      have hsq : ‖ek‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [ek, Pi.single_apply]
      nlinarith [norm_nonneg ek]
    let y : EuclideanSpace ℝ (Fin d) := x₀ + (δ / 2) • ek
    have hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x₀ = (δ / 2) • ek := add_sub_cancel_left x₀ _
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hek_norm, mul_one]
      linarith
    have hr0 := hall_zero x₀ hx₀ j
    have hry := hall_zero y hy j
    have hdiff : r y j - r x₀ j = B j k * (δ / 2) := by
      dsimp only [r, y]
      rw [← Finset.sum_sub_distrib]
      have hterm (i : Fin d) :
          B j i * ((x₀ + (δ / 2) • ek) i - xBar i) -
            B j i * (x₀ i - xBar i) =
          if i = k then B j k * (δ / 2) else 0 := by
        have hcoord : (x₀ + (δ / 2) • ek) i =
            x₀ i + (if i = k then δ / 2 else 0) := by
          simp [ek, PiLp.add_apply, PiLp.smul_apply]
        rw [hcoord]
        by_cases hik : i = k
        · subst hik
          simp; ring
        · simp [hik]
      simp_rw [hterm]
      simp
    have hmul0 : B j k * (δ / 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right (by positivity)
  have ha0 : a = 0 := by
    ext i
    simp [ha_eq i, hB0]
  exact ⟨ha0, hB0⟩

/-- Disjointness of `ker ε` and `rigidBodyFreeSubmodule hb` on connected bounded open domains. -/
theorem disjoint_ker_sobolevSymmStrainL_rigidBodyFreeSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Disjoint (sobolevSymmStrainL (Ω := Ω)).ker (rigidBodyFreeSubmodule hb) := by
  rw [Submodule.disjoint_def]
  intro u hu_ker hu_rig
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu_ker
  obtain ⟨a, B, hB_skew, hae⟩ := exists_rigidMotion_of_strain_eq_zero hb hconn hu_ker
  obtain ⟨hmean_u, hmom_u⟩ := (mem_rigidBodyFreeSubmodule_iff hb u).mp hu_rig
  have hmean : ∀ i : Fin d,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (a i + ∑ j : Fin d, B i j * x j) = 0 := by
    intro i
    rw [← integral_congr_ae (hae i)]
    exact hmean_u i
  have hmom : ∀ i j : Fin d, i < j →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (x i * (a j + ∑ k : Fin d, B j k * x k) -
         x j * (a i + ∑ k : Fin d, B i k * x k)) = 0 := by
    intro i j hij
    have hae_mom : (fun x : EuclideanSpace ℝ (Fin d) ↦
        x i * W1p.value (u j) x - x j * W1p.value (u i) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ x i * (a j + ∑ k : Fin d, B j k * x k) -
          x j * (a i + ∑ k : Fin d, B i k * x k) := by
      filter_upwards [hae j, hae i] with x hxj hxi
      rw [hxj, hxi]
    rw [← integral_congr_ae hae_mom]
    exact hmom_u i j hij
  obtain ⟨ha0, hB0⟩ := rigidMotion_eq_zero_of_moments_zero hb hconn.nonempty a B hB_skew hmean hmom
  refine PiLp.ext fun i ↦ W1p.ext_value ?_
  have hv0 : W1p.value ((0 : SobolevH1Vec Ω) i) = 0 := by
    rw [PiLp.zero_apply, ← W1p.valueL_apply, map_zero]
  rw [hv0]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hae i] with x hx
  simp [hx, ha0, hB0]

end RigidBodyFree

end Papers.arxiv_2505_00834
