module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Diagonal Smooth Pseudo-Riemannian and Riemannian Metrics on Open Coordinate Domains

General coordinate infrastructure for smooth diagonal metrics
`g_x(u, v) = ∑ i, d i x * u i * v i` on open subsets `U : TopologicalSpace.Opens` of
`EuclideanSpace ℝ (Fin n)`. Used to instantiate the 4D Lorentz Gauge Theory exterior metric,
the 4D Schwarzschild metric, the 2D induced `(t, r)` metric, the 2D optical metric, and the 3D
Jacobi metric directly on `TauCeti.Manifold.ContMDiffNondegenerateMetric` and
`Bundle.ContMDiffRiemannianMetric`.

## Main declarations

- `coordProj`, `coordBasis`, `diagBilinCLM`, `openTangentEquiv`, `diagMetric`,
  `diagRiemannianMetric`: smooth diagonal nondegenerate and Riemannian metrics on open subsets
  of `EuclideanSpace ℝ (Fin n)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2504_04331

section DiagonalBilinear

/-- Coordinate projection `EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ` onto the `i`-th coordinate. -/
def coordProj (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

theorem coordProj_def (n : ℕ) (i : Fin n) : coordProj n i = EuclideanSpace.proj i := by rfl

@[simp]
theorem coordProj_apply (n : ℕ) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    coordProj n i v = v i := by rfl

/-- Standard coordinate basis vector `eᵢ` in `EuclideanSpace ℝ (Fin n)`. -/
def coordBasis (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.basisFun (Fin n) ℝ i

theorem coordBasis_def (n : ℕ) (i : Fin n) :
    coordBasis n i = EuclideanSpace.basisFun (Fin n) ℝ i := by rfl

@[simp]
theorem coordBasis_apply (n : ℕ) (i j : Fin n) :
    coordBasis n i j = if i = j then 1 else 0 := by
  classical
  rw [coordBasis_def, EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.single i (1 : ℝ)) j = _
  rw [PiLp.single_apply]
  simp only [eq_comm]

/-- Continuous bilinear form `u, v ↦ ∑ i, d i * u i * v i` on `EuclideanSpace ℝ (Fin n)`. -/
def diagBilinCLM {n : ℕ} (d : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, d i • (coordProj n i).smulRight (coordProj n i)

theorem diagBilinCLM_def {n : ℕ} (d : Fin n → ℝ) :
    diagBilinCLM d = ∑ i : Fin n, d i • (coordProj n i).smulRight (coordProj n i) := by rfl

@[simp]
theorem diagBilinCLM_apply {n : ℕ} (d : Fin n → ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    diagBilinCLM d u v = ∑ i : Fin n, d i * u i * v i := by
  rw [diagBilinCLM_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coordProj_apply, smul_eq_mul, mul_assoc]

theorem diagBilinCLM_isSymm {n : ℕ} (d : Fin n → ℝ) :
    (diagBilinCLM d).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, diagBilinCLM_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagBilinCLM_nondegenerate {n : ℕ} {d : Fin n → ℝ} (hnz : ∀ i, d i ≠ 0) :
    (diagBilinCLM d).toBilinForm.Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · ext i
    have h0 := hu (coordBasis n i)
    simp only [ContinuousLinearMap.toBilinForm_apply, diagBilinCLM_apply, coordBasis_apply,
      mul_ite, mul_one, mul_zero] at h0
    have hmul : d i * u i = 0 := by simpa using h0
    exact mul_eq_zero.mp hmul |>.resolve_left (hnz i)
  · ext i
    have h0 := hv (coordBasis n i)
    simp only [ContinuousLinearMap.toBilinForm_apply, diagBilinCLM_apply, coordBasis_apply,
      mul_ite, mul_one, mul_zero] at h0
    have hmul : d i * v i = 0 := by simpa [mul_comm] using h0
    exact mul_eq_zero.mp hmul |>.resolve_left (hnz i)

theorem diagBilinCLM_pos {n : ℕ} {d : Fin n → ℝ} (hpos : ∀ i, 0 < d i)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < diagBilinCLM d v v := by
  rw [diagBilinCLM_apply]
  have hne : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (by ext i; exact h i)
  obtain ⟨i₀, hi₀⟩ := hne
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [mul_assoc]
    exact mul_nonneg (hpos i).le (mul_self_nonneg (v i))
  · rw [mul_assoc]
    exact mul_pos (hpos i₀) (mul_self_pos.mpr hi₀)

private theorem contDiffOn_diagBilinCLM {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    {d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) :
    ContDiffOn ℝ ∞ (fun x ↦ diagBilinCLM (fun i ↦ d i x)) U := by
  classical
  simp only [diagBilinCLM_def]
  refine ContDiffOn.sum fun i _ ↦ ?_
  exact (hd i).smul contDiffOn_const

end DiagonalBilinear

section OpensHelpers

/-- Canonical continuous linear equivalence identifying `TangentSpace 𝓘(ℝ, E) x` on an open
domain `U : Opens (EuclideanSpace ℝ (Fin n))` with the model space `EuclideanSpace ℝ (Fin n)`. -/
def openTangentEquiv {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))} (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)

theorem openTangentEquiv_apply {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))} (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    openTangentEquiv x v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x v) := by
  rfl

theorem openTangentEquiv_symm_apply {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))} (x : U)
    (v : EuclideanSpace ℝ (Fin n)) :
    (openTangentEquiv x).symm v =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm v) := by
  rfl

private def modelSpaceBilin {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ] ℝ :=
  let e : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap
  (ContinuousLinearMap.precomp ℝ e).comp ((B y).comp e)

private lemma modelSpaceBilin_apply {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y) :
    modelSpaceBilin B y u v =
      B y (NormedSpace.fromTangentSpace (𝕜 := ℝ) y u)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v) := rfl

private def openDomainBilin {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (B : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ :=
  TauCeti.Manifold.restrictOpenTangentSpaceBilinear
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (modelSpaceBilin B) U x

private lemma openDomainBilin_apply {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (B : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    openDomainBilin B x u v = B x.1 (openTangentEquiv x u) (openTangentEquiv x v) := by
  rw [openDomainBilin, TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
    modelSpaceBilin_apply, openTangentEquiv_apply, openTangentEquiv_apply]

private lemma contMDiffAt_modelSpace_bilinSection {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (B : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun z : EuclideanSpace ℝ (Fin n) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z →L[ℝ] ℝ)
        y (modelSpaceBilin B y)) x := by
  refine (contMDiffAt_section_iff x).2 ?_
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((trivializationAt
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z →L[ℝ] ℝ) x)
        ⟨y, modelSpaceBilin B y⟩).2) = B := by
    funext y
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    have hsymm (u : EuclideanSpace ℝ (Fin n)) :
        (trivializationAt (EuclideanSpace ℝ (Fin n))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).symm y u =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u := by
      have h := (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).symm_apply_apply_mk
        (by simp : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x).baseSet)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
      rwa [trivializationAt_model_space_apply, NormedSpace.fromTangentSpace_symm_apply] at h
    rw [hsymm v, hsymm w, modelSpaceBilin_apply]
    simp
  rw [heq]
  exact (hB.contDiffAt (U.isOpen.mem_nhds hx)).contMDiffAt

private lemma contMDiff_opens_bilinSection {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (B : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B U) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      ∞ (fun x : U ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y →L[ℝ] ℝ)
        x (openDomainBilin B x)) := fun x₀ ↦
  TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
    (contMDiffAt_modelSpace_bilinSection B hB x₀.2)

end OpensHelpers

section DiagMetrics

variable {n : ℕ}

/-- Smooth symmetric nondegenerate diagonal metric `∑ i, d i x * u i * v i` on an open
domain `U : Opens (EuclideanSpace ℝ (Fin n))`. -/
def diagMetric (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U)
    (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := U) where
  toContMDiffSection :=
    { toFun := openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y))
      contMDiff_toFun := contMDiff_opens_bilinSection _ (contDiffOn_diagBilinCLM hd) }
  symm x := by
    refine ⟨fun u v ↦ ?_⟩
    change openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y)) x u v =
      openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y)) x v u
    rw [openDomainBilin_apply, openDomainBilin_apply]
    exact (diagBilinCLM_isSymm (fun i ↦ d i x.1)).eq _ _
  nondegenerate x := by
    have hcongr :
        (openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y)) x).toBilinForm =
          LinearMap.BilinForm.congr (openTangentEquiv x).symm.toLinearEquiv
            (diagBilinCLM (fun i ↦ d i x.1)).toBilinForm := by
      ext u v
      simp only [ContinuousLinearMap.toBilinForm_apply, openDomainBilin_apply,
        LinearMap.BilinForm.congr_apply, ContinuousLinearEquiv.toLinearEquiv_symm]
      rfl
    change (openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y)) x).toBilinForm.Nondegenerate
    rw [hcongr]
    exact (diagBilinCLM_nondegenerate (fun i ↦ hnz i x.1 x.2)).congr
      (openTangentEquiv x).symm.toLinearEquiv

@[simp]
theorem diagMetric_apply (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    diagMetric U d hd hnz x u v =
      ∑ i : Fin n, d i x.1 * (openTangentEquiv x u) i * (openTangentEquiv x v) i := by
  change openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y)) x u v = _
  rw [openDomainBilin_apply, diagBilinCLM_apply]

/-- Smooth positive-definite diagonal Riemannian metric `∑ i, d i x * u i * v i` on an open
domain `U : Opens (EuclideanSpace ℝ (Fin n))`. -/
def diagRiemannianMetric (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U)
    (hpos : ∀ i, ∀ x ∈ U, 0 < d i x) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) where
  inner x := openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y)) x
  symm x u v := by
    rw [openDomainBilin_apply, openDomainBilin_apply]
    exact (diagBilinCLM_isSymm (fun i ↦ d i x.1)).eq _ _
  pos x u hu := by
    rw [openDomainBilin_apply]
    have heu : openTangentEquiv x u ≠ 0 :=
      (openTangentEquiv x).toLinearEquiv.map_ne_zero_iff.mpr hu
    exact diagBilinCLM_pos (fun i ↦ hpos i x.1 x.2) heu
  isVonNBounded x := by
    let _ : NormedAddCommGroup (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))
    let _ : NormedSpace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin n)))
    let c : ℝ := 1 + ∑ i : Fin n, (d i x.1)⁻¹
    have hc : 0 < c := by
      have hnonneg : 0 ≤ ∑ i : Fin n, (d i x.1)⁻¹ :=
        Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hpos i x.1 x.2)).le
      linarith
    refine NormedSpace.isVonNBounded_of_isBounded ℝ
      ((Metric.isBounded_ball
        (x := (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
        (r := Real.sqrt c)).subset ?_)
    intro (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) hv
    have hv' : openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y)) x v v < 1 := hv
    rw [openDomainBilin_apply, diagBilinCLM_apply] at hv'
    rw [Metric.mem_ball, dist_zero_right]
    have hv_norm : ‖v‖ = ‖openTangentEquiv x v‖ := by
      rw [openTangentEquiv_apply, NormedSpace.fromTangentSpace_apply,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      rfl
    have hnormsq : ‖openTangentEquiv x v‖ ^ 2 < c := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖openTangentEquiv x v i‖ ^ 2
          = ∑ i : Fin n, (d i x.1)⁻¹ * (d i x.1 * (openTangentEquiv x v i) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, ← mul_assoc,
              inv_mul_cancel₀ (hpos i x.1 x.2).ne', one_mul]
        _ ≤ ∑ i : Fin n, (d i x.1)⁻¹ * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            gcongr
            · exact (inv_pos.mpr (hpos i x.1 x.2)).le
            · have hi_le : d i x.1 * (openTangentEquiv x v i) ^ 2 ≤
                  ∑ j : Fin n, d j x.1 * openTangentEquiv x v j * openTangentEquiv x v j := by
                have hnonneg : ∀ j : Fin n,
                    0 ≤ d j x.1 * openTangentEquiv x v j * openTangentEquiv x v j := fun j ↦ by
                  rw [mul_assoc]
                  exact mul_nonneg (hpos j x.1 x.2).le (mul_self_nonneg _)
                calc d i x.1 * (openTangentEquiv x v i) ^ 2
                    = d i x.1 * openTangentEquiv x v i * openTangentEquiv x v i := by ring
                  _ ≤ ∑ j : Fin n, d j x.1 * openTangentEquiv x v j *
                        openTangentEquiv x v j :=
                    Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
              exact hi_le.trans hv'.le
        _ < c := by
            simp only [mul_one, c]
            linarith
    rw [hv_norm]
    exact Real.lt_sqrt_of_sq_lt hnormsq
  contMDiff := contMDiff_opens_bilinSection _ (contDiffOn_diagBilinCLM hd)

@[simp]
theorem diagRiemannianMetric_inner (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hpos : ∀ i, ∀ x ∈ U, 0 < d i x)
    (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (diagRiemannianMetric U d hd hpos).inner x u v =
      ∑ i : Fin n, d i x.1 * (openTangentEquiv x u) i * (openTangentEquiv x v) i := by
  change openDomainBilin (fun y ↦ diagBilinCLM (fun i ↦ d i y)) x u v = _
  rw [openDomainBilin_apply, diagBilinCLM_apply]

theorem diagRiemannianMetric_toNondegenerateMetric (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hpos : ∀ i, ∀ x ∈ U, 0 < d i x) :
    (diagRiemannianMetric U d hd hpos).toNondegenerateMetric =
      diagMetric U d hd (fun i x hx ↦ (hpos i x hx).ne') := by
  ext x u v
  rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    diagRiemannianMetric_inner, diagMetric_apply]

end DiagMetrics

section CoordinateVectorFields

variable {n : ℕ}

private lemma eventually_trivializationAt_opens_symm
    {U : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : U) :
    ∀ᶠ y in nhds x₀, ∀ u : EuclideanSpace ℝ (Fin n),
      (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀).symm y u =
        (openTangentEquiv y).symm u := by
  have hbase : ∀ᶠ y in nhds x₀, y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀).baseSet :=
    (trivializationAt _ _ x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ x₀)
  filter_upwards [hbase,
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀] with y hy hsymm u
  have hsymm_amb :
      (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) → Type _) x₀.1).symmL ℝ y.1 u =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm u := by
    rw [Trivialization.symmL_apply _ (by simp)]
    have h := (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀.1).symm_apply_apply_mk
      (by simp) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm u)
    rwa [trivializationAt_model_space_apply, NormedSpace.fromTangentSpace_symm_apply] at h
  have heq := hsymm u
  rw [Trivialization.symmL_apply _ hy, hsymm_amb] at heq
  apply (openTangentEquiv y).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, openTangentEquiv_apply, heq,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Near `x₀ : U`, the canonical tangent-bundle trivialization at `x₀` reads tangent vectors
via `openTangentEquiv`. -/
theorem eventually_trivializationAt_opens_snd
    {U : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : U) :
    ∀ᶠ y in nhds x₀, ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y,
      ((trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀) ⟨y, v⟩).2 =
        openTangentEquiv y v := by
  have hbase : ∀ᶠ y in nhds x₀, y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀).baseSet :=
    (trivializationAt _ _ x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ x₀)
  filter_upwards [hbase, eventually_trivializationAt_opens_symm x₀] with y hy hsymm v
  let e := trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀
  have hv : v = e.symmL ℝ y (openTangentEquiv y v) := by
    rw [Trivialization.symmL_apply _ hy, hsymm (openTangentEquiv y v),
      ContinuousLinearEquiv.symm_apply_apply]
  change (e ⟨y, v⟩).2 = openTangentEquiv y v
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy]
  conv_lhs => rw [hv]
  exact e.continuousLinearMapAt_symmL (R := ℝ) hy (openTangentEquiv y v)

/-- Standard `i`-th coordinate vector field `∂_i` on an open subset `U` of
`EuclideanSpace ℝ (Fin n)`. -/
def coordVec (U : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
  (openTangentEquiv x).symm (coordBasis n i)

theorem coordVec_def (U : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) (x : U) :
    coordVec U i x = (openTangentEquiv x).symm (coordBasis n i) := by rfl

@[simp]
theorem openTangentEquiv_coordVec (U : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) (x : U) :
    openTangentEquiv x (coordVec U i x) = coordBasis n i := by
  rw [coordVec_def, ContinuousLinearEquiv.apply_symm_apply]

theorem coordVec_contMDiff (U : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    CMDiff ∞ (T% (coordVec U i)) := by
  intro x₀
  refine (contMDiffAt_section_iff x₀).2 ?_
  have heq :
      (fun y : U ↦ ((trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀) ⟨y, coordVec U i y⟩).2) =ᶠ[nhds x₀]
      fun _ ↦ coordBasis n i := by
    filter_upwards [eventually_trivializationAt_opens_snd x₀] with y hy
    rw [hy, openTangentEquiv_coordVec]
  exact (contMDiffAt_const (c := coordBasis n i)).congr_of_eventuallyEq heq

/-- Basis of `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x` for `x : U` given by the
coordinate vectors `coordVec U i x`. -/
def openCoordBasis {U : Opens (EuclideanSpace ℝ (Fin n))} (x : U) :
    Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (openTangentEquiv x).symm.toLinearEquiv

@[simp]
theorem openCoordBasis_apply {U : Opens (EuclideanSpace ℝ (Fin n))} (x : U) (i : Fin n) :
    openCoordBasis x i = coordVec U i x := by
  simp only [openCoordBasis, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
    ContinuousLinearEquiv.coe_toLinearEquiv, coordVec_def, coordBasis_def]

@[simp]
theorem openCoordBasis_repr_apply {U : Opens (EuclideanSpace ℝ (Fin n))} (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) (i : Fin n) :
    (openCoordBasis x).repr v i = openTangentEquiv x v i := by
  have hv : ∑ j : Fin n, openTangentEquiv x v j • openCoordBasis x j = v := by
    apply (openTangentEquiv x).injective
    rw [map_sum]
    have hsum : (∑ j : Fin n, (openTangentEquiv x) (openTangentEquiv x v j •
        openCoordBasis x j)) =
        ∑ j : Fin n, (EuclideanSpace.basisFun (Fin n) ℝ).repr (openTangentEquiv x v) j •
          (EuclideanSpace.basisFun (Fin n) ℝ) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, openCoordBasis_apply, openTangentEquiv_coordVec, EuclideanSpace.basisFun_repr,
        coordBasis_def]
    rw [hsum, (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (openTangentEquiv x v)]
  have hv' : (openCoordBasis x).equivFun.symm (openTangentEquiv x v) = v := by
    rw [Module.Basis.equivFun_symm_apply]
    exact hv
  have heq : (openCoordBasis x).equivFun v i = openTangentEquiv x v i := by
    conv_lhs => rw [← hv']
    rw [(openCoordBasis x).equivFun.apply_symm_apply]
  simpa only [Module.Basis.equivFun_apply] using heq

theorem mvfderiv_comp_subtypeVal {U : Opens (EuclideanSpace ℝ (Fin n))}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : EuclideanSpace ℝ (Fin n) → F} {x : U}
    (hφ : DifferentiableAt ℝ φ x.1)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y : U ↦ φ y.1) x v =
      fderiv ℝ φ x.1 (openTangentEquiv x v) := by
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F) (φ ∘ Subtype.val) x v = _
  rw [mfderiv_comp_apply x (hφ.mdifferentiableAt)
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
    openTangentEquiv_apply, NormedSpace.fromTangentSpace_apply]

theorem fderiv_apply_coordBasis_eq_of_hasDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) {i : Fin n} {v : F}
    (hv : HasDerivAt (fun s : ℝ ↦ φ (x + s • coordBasis n i)) v 0) :
    fderiv ℝ φ x (coordBasis n i) = v := by
  let line : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • coordBasis n i
  have hline : HasDerivAt line (coordBasis n i) 0 := by
    convert (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis n i)) using 1
    · ext s k; rfl
    · simp
  have h0 : line (0 : ℝ) = x := by simp [line]
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (line 0) := by
    rw [h0]
    exact hφ.hasFDerivAt
  have hcomp := (hφ'.comp_hasDerivAt (0 : ℝ) hline).deriv
  dsimp only [Function.comp_def, line] at hcomp
  rw [hv.deriv] at hcomp
  exact hcomp.symm

@[simp]
theorem mlieBracket_coordVec (U : Opens (EuclideanSpace ℝ (Fin n))) (i j : Fin n) (x : U) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (coordVec U i) (coordVec U j) x = 0 := by
  apply (openTangentEquiv x).injective
  rw [map_zero]
  ext k
  rw [PiLp.zero_apply]
  have hφ : ∀ z : EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ (w k : ℝ)) z := fun z ↦
    (coordProj n k).differentiableAt
  have hproj_fderiv (z : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ (w k : ℝ)) z = coordProj n k :=
    (coordProj n k).hasFDerivAt.fderiv
  have hφ_cmd : CMDiffAt ∞ (fun y : U ↦ (y.1 k : ℝ)) x :=
    ((coordProj n k).contDiff.contMDiff.comp contMDiff_subtype_val).contMDiffAt
  have hder (l : Fin n) (y : U) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun z : U ↦ (z.1 k : ℝ)) y (coordVec U l y) =
        coordBasis n l k := by
    rw [mvfderiv_comp_subtypeVal (hφ y.1), openTangentEquiv_coordVec, hproj_fderiv, coordProj_apply]
  have hbr := mvfderiv_mlieBracket hφ_cmd (by simp)
    ((coordVec_contMDiff U i).mdifferentiable (by simp) x)
    ((coordVec_contMDiff U j).mdifferentiable (by simp) x)
  have hml : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y : U ↦ (y.1 k : ℝ)) x
      (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (coordVec U i) (coordVec U j) x) = 0 := by
    rw [hbr]
    simp only [hder, mvfderiv_const, zero_apply, sub_self]
  have hev := mvfderiv_comp_subtypeVal (hφ x.1)
    (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (coordVec U i) (coordVec U j) x)
  rw [hproj_fderiv, coordProj_apply] at hev
  exact hev.symm.trans hml

end CoordinateVectorFields

section LeviCivitaAndChristoffel

variable {n : ℕ}

/-- Coordinate Christoffel symbol `Γᵏ_{ij}` of a diagonal metric `∑ a, d a x * u a * v a`. -/
def diagChristoffel (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  ((if j = k then fderiv ℝ (d k) x (coordBasis n i) else 0) +
   (if i = k then fderiv ℝ (d k) x (coordBasis n j) else 0) -
   (if i = j then fderiv ℝ (d i) x (coordBasis n k) else 0)) / (2 * d k x)

theorem diagChristoffel_def (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    diagChristoffel d x k i j =
      ((if j = k then fderiv ℝ (d k) x (coordBasis n i) else 0) +
       (if i = k then fderiv ℝ (d k) x (coordBasis n j) else 0) -
       (if i = j then fderiv ℝ (d i) x (coordBasis n k) else 0)) / (2 * d k x) := by rfl

theorem diagChristoffel_symm (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    diagChristoffel d x k i j = diagChristoffel d x k j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [diagChristoffel_def, hij, hji, ↓reduceIte, sub_zero]
    ring

theorem diagMetric_coordVec (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    (x : U) (i j : Fin n) :
    diagMetric U d hd hnz x (coordVec U i x) (coordVec U j x) =
      if i = j then d i x.1 else 0 := by
  rw [diagMetric_apply]
  simp only [openTangentEquiv_coordVec, coordBasis_apply, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    split_ifs with ha hb
    · exact False.elim (hij (by rw [ha, hb]))
    · rfl
    · rfl

theorem diagMetric_leviCivita_coordVec (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    (x : U) (i j : Fin n) :
    (diagMetric U d hd hnz).leviCivitaConnection (coordVec U j) x (coordVec U i x) =
      ∑ k : Fin n, diagChristoffel d x.1 k i j • coordVec U k x := by
  let g := diagMetric U d hd hnz
  have hcov : ∀ k : Fin n,
      openTangentEquiv x (g.leviCivitaConnection (coordVec U j) x (coordVec U i x)) k =
        diagChristoffel d x.1 k i j := by
    intro k
    have hkos := g.two_apply_leviCivitaConnection_eq_koszul
      ((coordVec_contMDiff U i).mdifferentiable (by simp) x)
      ((coordVec_contMDiff U j).mdifferentiable (by simp) x)
      ((coordVec_contMDiff U k).mdifferentiable (by simp) x)
    rw [g.koszul_apply] at hkos
    have hpair (a b : Fin n) : (fun y : U ↦ g y (coordVec U a y) (coordVec U b y)) =
        fun y : U ↦ if a = b then d a y.1 else 0 :=
      funext fun y ↦ diagMetric_coordVec U d hd hnz y a b
    have hderiv (a b c : Fin n) :
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (fun y : U ↦ g y (coordVec U a y) (coordVec U b y)) x (coordVec U c x) =
          if a = b then fderiv ℝ (d a) x.1 (coordBasis n c) else 0 := by
      rw [hpair a b]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        have hd_a : DifferentiableAt ℝ (d a) x.1 :=
          ((hd a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
        rw [mvfderiv_comp_subtypeVal hd_a, openTangentEquiv_coordVec]
      · simp [hab]
        rfl
    simp only [hderiv j k i, hderiv k i j, hderiv i j k, mlieBracket_coordVec, map_zero,
      zero_apply] at hkos
    change 2 * g x (g.leviCivitaConnection (coordVec U j) x (coordVec U i x)) (coordVec U k x) =
      ((if j = k then fderiv ℝ (d j) x.1 (coordBasis n i) else 0) +
       (if k = i then fderiv ℝ (d k) x.1 (coordBasis n j) else 0) -
       (if i = j then fderiv ℝ (d i) x.1 (coordBasis n k) else 0)) + 0 - 0 - 0 at hkos
    have hlhs : g x (g.leviCivitaConnection (coordVec U j) x (coordVec U i x)) (coordVec U k x) =
        d k x.1 * openTangentEquiv x (g.leviCivitaConnection (coordVec U j) x
          (coordVec U i x)) k := by
      rw [diagMetric_apply]
      simp only [openTangentEquiv_coordVec, coordBasis_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hlhs] at hkos
    have hd_nz : (2 * d k x.1) ≠ 0 := mul_ne_zero two_ne_zero (hnz k x.1 x.2)
    rw [diagChristoffel_def]
    have hjk_ite : (if j = k then fderiv ℝ (d j) x.1 (coordBasis n i) else 0) =
        if j = k then fderiv ℝ (d k) x.1 (coordBasis n i) else 0 := by
      by_cases h : j = k
      · subst h; rfl
      · simp [h]
    have hik_ite : (if k = i then fderiv ℝ (d k) x.1 (coordBasis n j) else 0) =
        if i = k then fderiv ℝ (d k) x.1 (coordBasis n j) else 0 := by
      by_cases h : k = i
      · subst h; simp
      · have h' : i ≠ k := Ne.symm h
        simp [h, h']
    rw [hjk_ite, hik_ite] at hkos
    apply eq_div_of_mul_eq hd_nz
    linear_combination hkos
  conv_lhs => rw [← (openCoordBasis x).sum_repr
    (g.leviCivitaConnection (coordVec U j) x (coordVec U i x))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [openCoordBasis_repr_apply, openCoordBasis_apply, hcov k]

end LeviCivitaAndChristoffel

end Papers.arxiv_2504_04331
