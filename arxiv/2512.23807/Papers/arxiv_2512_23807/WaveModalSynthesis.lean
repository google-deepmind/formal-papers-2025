module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.WaveModalCalculus

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Modal Duhamel Solution Elements in $H^1_{0;0,}(Q;\square)$

This module constructs single-mode Duhamel harmonic-oscillator elements inside
$H^1_{0;0,}(Q;\square)$ along Dirichlet Laplacian eigenmodes for Marco Zank
(`arXiv:2512.23807v2`, Sections 1 and 3):

1. **Distributional wave operator and initial velocity (`modalBoxElem`)**: proves that
   $u_k(x, t) = z_k(t) \phi_k(x)$ lies in $H^1_{0;0,}(Q;\square)$ with
   $\square u_k = \text{modalRhs}(f, \phi_k)$, satisfies
   $a_{H^1}(u_k, w) = \langle \text{modalRhs}(f, \phi_k), w \rangle_{L^2(Q)}$ for all
   $w \in H^{1,1}_{0;,0}(Q)$, and obeys the sharp mode-wise energy bounds $\frac{T^2}{2}$ and
   $\frac{T^2}{2} + 1$.
2. **Modal orthogonality**: proves $H^1(Q)$-orthogonality of distinct modal elements
   `inner_modalBoxElem_eq_zero_of_ne`.

## Main declarations

* `Papers.«arxiv-2512.23807».modalBoxElem`, `Papers.«arxiv-2512.23807».squareOp_modalBoxElem`,
  `Papers.«arxiv-2512.23807».cylVal_modalBoxElem_ae`,
  `Papers.«arxiv-2512.23807».cylDt_modalBoxElem_ae`: single-mode Duhamel solution elements in
  $H^1_{0;0,}(Q;\square)$ and their wave-operator and slice evaluations.
* `Papers.«arxiv-2512.23807».aH1_modalBoxElem_eq`: single-mode variational identity
  $a_{H^1}(u_k, w) = \langle \text{modalRhs}(f, \phi_k), w \rangle_{L^2(Q)}$.
* `Papers.«arxiv-2512.23807».inner_modalBoxElem_eq_zero_of_ne`,
  `Papers.«arxiv-2512.23807».norm_sq_modalBoxElem_le`: $H^1(Q)$-orthogonality and mode-wise
  energy bounds.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 1, `zank:einf:VFH1` and `zank:einf:stab` (lines 64–74)
* Section 3, distributional wave operator $\square = \partial_{tt} - \Delta_x$ and initial
  velocity $\partial_t v(\cdot, 0) = 0$ (lines 124–134)

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section ModalBoxElements

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

private lemma lineDeriv_eq_zero_of_open_compl {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hg : ∀ q ∈ U, g q = 0) (v : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U) :
    lineDeriv ℝ g p v = 0 := by
  have hev : (fun t : ℝ ↦ g (p + t • v)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ p + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ U := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using hU.mem_nhds hp
    exact hmem.mono fun t ht ↦ hg _ ht
  rw [lineDeriv, hev.deriv_eq, deriv_const]

private lemma contDiff_lineDeriv_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ lineDeriv ℝ g x v) := by
  have hf : (fun x ↦ lineDeriv ℝ g x v) = fun x ↦ (fderiv ℝ g x) v :=
    funext fun x ↦ (hg.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [hf]; exact (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma memLp_second_lineDeriv_testFunction
    (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    MemLp (fun p ↦ lineDeriv ℝ
        (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r v) p v) 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have hcd2 := contDiff_lineDeriv_of_contDiff (contDiff_lineDeriv_of_contDiff φ.contDiff v) v
  refine (hcd2.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
      fun p hp ↦ ?_)).restrict _
  by_contra hnot
  apply hp
  have hU : IsOpen ((tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ))ᶜ) :=
    (isClosed_tsupport _).isOpen_compl
  have hg0 : ∀ q ∈ (tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ))ᶜ,
      (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q = 0 := fun _ hq ↦
    image_eq_zero_of_notMem_tsupport hq
  exact lineDeriv_eq_zero_of_open_compl hU
    (fun _ hq ↦ lineDeriv_eq_zero_of_open_compl hU hg0 v hq) v hnot

private lemma integrableOn_cylTimeCoeff_mul_cont
    (g : L2Cylinder Omega T) (b : L2Spatial Omega) (η : ℝ → ℝ) (hη : Continuous η) :
    IntegrableOn (fun t ↦ cylTimeCoeff g b t * η t) (Ioo 0 T) volume := by
  have h := (integrableOn_cylTimeCoeff g b).bdd_mul
    (c := sSup ((fun t ↦ ‖η t‖) '' Icc (min 0 T) (max 0 T)))
    hη.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦
      le_csSup (isCompact_Icc.bddAbove_image hη.norm.continuousOn)
        (mem_image_of_mem _ ⟨(min_le_left 0 T).trans ht.1.le,
          ht.2.le.trans (le_max_right 0 T)⟩)))
  simpa only [IntegrableOn, mul_comm] using h

private lemma contDiff_cylCoord_left (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ cylCoord x t) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ cylCoord x t) =
      fun x ↦ (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm (Fin.snoc x.ofLp t) := by
    ext x i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [heq]
  refine (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact contDiff_const
  · simp only [Fin.snoc_castSucc]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j).contDiff.comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.contDiff

private lemma contDiff_cylCoord_right (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ cylCoord x t) := by
  have heq : (fun t : ℝ ↦ cylCoord x t) =
      fun t ↦ (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm (Fin.snoc x.ofLp t) := by
    ext t i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [heq]
  refine (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact contDiff_id
  · simp only [Fin.snoc_castSucc]; exact contDiff_const

private def spatialSliceTest (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) (t : ℝ) : 𝓓(Omega, ℝ) where
  toFun x := (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t)
  contDiff' := φ.contDiff.comp (contDiff_cylCoord_left t)
  hasCompactSupport' := by
    have hsub : tsupport (fun x : EuclideanSpace ℝ (Fin d) ↦
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t)) ⊆
        spatialGradProjCLM d '' tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
      intro x hx
      have hmem : cylCoord x t ∈ tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
        closure_minimal (preimage_mono (subset_tsupport _))
          ((isClosed_tsupport _).preimage (contDiff_cylCoord_left t).continuous) hx
      refine ⟨cylCoord x t, hmem, ?_⟩
      rw [spatialGradProjCLM_apply, cylSpacePart_cylCoord]
    exact HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.image (spatialGradProjCLM d).continuous)
      ((subset_tsupport _).trans hsub)
  tsupport_subset' := by
    intro x hx
    have hmem : cylCoord x t ∈ tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
      closure_minimal (preimage_mono (subset_tsupport _))
        ((isClosed_tsupport _).preimage (contDiff_cylCoord_left t).continuous) hx
    have hcyl := (mem_spaceTimeCylinder_iff Omega T (cylCoord x t)).1 (φ.tsupport_subset hmem)
    rw [cylSpacePart_cylCoord] at hcyl; exact SetLike.mem_coe.2 hcyl.1

private def temporalSliceTest (φ : 𝓓(spaceTimeCylinder Omega T, ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : 𝓓(⟨Ioo 0 T, isOpen_Ioo⟩, ℝ) where
  toFun t := (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t)
  contDiff' := φ.contDiff.comp (contDiff_cylCoord_right x)
  hasCompactSupport' := by
    have hsub : tsupport (fun t : ℝ ↦
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t)) ⊆
        temporalDerivProjCLM d '' tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
      intro t ht
      have hmem : cylCoord x t ∈ tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
        closure_minimal (preimage_mono (subset_tsupport _))
          ((isClosed_tsupport _).preimage (contDiff_cylCoord_right x).continuous) ht
      refine ⟨cylCoord x t, hmem, ?_⟩
      rw [temporalDerivProjCLM_apply, cylTimePart_cylCoord]
    exact HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.image (temporalDerivProjCLM d).continuous)
      ((subset_tsupport _).trans hsub)
  tsupport_subset' := by
    intro t ht
    have hmem : cylCoord x t ∈ tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
      closure_minimal (preimage_mono (subset_tsupport _))
        ((isClosed_tsupport _).preimage (contDiff_cylCoord_right x).continuous) ht
    have hcyl := (mem_spaceTimeCylinder_iff Omega T (cylCoord x t)).1 (φ.tsupport_subset hmem)
    rw [cylTimePart_cylCoord] at hcyl; exact SetLike.mem_coe.2 hcyl.2

private lemma lineDeriv_spatialSliceTest (φ : 𝓓(spaceTimeCylinder Omega T, ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    lineDeriv ℝ (spatialSliceTest φ t : EuclideanSpace ℝ (Fin d) → ℝ) x
      (EuclideanSpace.single j 1) =
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) (spaceUnitVec d j) := by
  have heq : (fun s : ℝ ↦ (spatialSliceTest φ t : EuclideanSpace ℝ (Fin d) → ℝ)
      (x + s • EuclideanSpace.single j 1)) =
      fun s : ℝ ↦ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
        (cylCoord x t + s • spaceUnitVec d j) := by
    ext s; rw [cylCoord_add_smul_spaceUnitVec]; rfl
  rw [lineDeriv, lineDeriv, heq]

private lemma deriv_temporalSliceTest (φ : 𝓓(spaceTimeCylinder Omega T, ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (temporalSliceTest φ x : ℝ → ℝ) t =
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) (timeUnitVec d) := by
  have heq : (fun s : ℝ ↦ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      (cylCoord x t + s • timeUnitVec d)) =
      fun s : ℝ ↦ (temporalSliceTest φ x : ℝ → ℝ) (t + s) := by
    ext s; rw [cylCoord_add_smul_timeUnitVec]; rfl
  rw [lineDeriv, heq]
  have hd : HasDerivAt (temporalSliceTest φ x : ℝ → ℝ)
      (deriv (temporalSliceTest φ x : ℝ → ℝ) t) (t + 0) := by
    simpa using (((temporalSliceTest φ x).contDiff.differentiable (by simp)).differentiableAt
      (x := t)).hasDerivAt
  simpa [smul_eq_mul, add_comm] using (hd.comp_const_add t).deriv.symm

private lemma deriv_deriv_temporalSliceTest (φ : 𝓓(spaceTimeCylinder Omega T, ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (deriv (temporalSliceTest φ x : ℝ → ℝ)) t =
      lineDeriv ℝ (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q
        (timeUnitVec d)) (cylCoord x t) (timeUnitVec d) := by
  have h1 : deriv (temporalSliceTest φ x : ℝ → ℝ) =
      fun s ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
        (cylCoord x s) (timeUnitVec d) :=
    funext fun s ↦ deriv_temporalSliceTest φ x s
  rw [h1, lineDeriv]
  have heq : (fun s : ℝ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      (cylCoord x t + s • timeUnitVec d) (timeUnitVec d)) =
      fun s : ℝ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
        (cylCoord x (t + s)) (timeUnitVec d) := by
    ext s; rw [cylCoord_add_smul_timeUnitVec]
  rw [heq]
  have hcd_ld : ContDiff ℝ (⊤ : ℕ∞)
      (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (timeUnitVec d)) := by
    have hf : (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (timeUnitVec d)) =
        fun q ↦ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q) (timeUnitVec d) :=
      funext fun q ↦ (φ.contDiff.differentiable (by simp) q).lineDeriv_eq_fderiv
    rw [hf]
    exact (φ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (contDiff_const (c := timeUnitVec d))
  have hd : HasDerivAt (fun s : ℝ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      (cylCoord x s) (timeUnitVec d))
      (deriv (fun s : ℝ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
        (cylCoord x s) (timeUnitVec d)) t) (t + 0) := by
    have hcomp := (hcd_ld.comp (contDiff_cylCoord_right x)).differentiable (by simp)
    dsimp only [Function.comp_def] at hcomp
    simpa using (hcomp.differentiableAt (x := t)).hasDerivAt
  simpa [smul_eq_mul, add_comm] using (hd.comp_const_add t).deriv.symm

private lemma integrable_finset_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : ι, f i x) μ := by
  classical
  have haux : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
  exact haux Finset.univ

private lemma integral_finset_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, ∑ i : ι, f i x ∂μ = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  have haux : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hf a).add ih.1, by rw [integral_add (hf a) ih.1, ih.2]⟩
  exact (haux Finset.univ).2

private lemma memLp_lineDeriv_testFunction_space
    (ψ : 𝓓(Omega, ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hU : IsOpen ((tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ) :=
    (isClosed_tsupport _).isOpen_compl
  have hg0 : ∀ q ∈ (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ,
      (ψ : EuclideanSpace ℝ (Fin d) → ℝ) q = 0 := fun _ hq ↦
    image_eq_zero_of_notMem_tsupport hq
  refine ((contDiff_lineDeriv_of_contDiff ψ.contDiff v).continuous.memLp_of_hasCompactSupport
    (p := 2) (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact
      fun x hx ↦ by
        by_contra hnot
        exact hx (lineDeriv_eq_zero_of_open_compl hU hg0 v hnot))).restrict _

private lemma spatial_eigenmode_ibp
    (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ)
    (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) (t : ℝ) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
      b_k x * ∑ j : Fin d,
        lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
          (spaceUnitVec d j)) (cylCoord x t) (spaceUnitVec d j)) =
      -κ_k * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        b_k x * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) := by
  let ψ0 := spatialSliceTest φ t
  let ψ : H10Spatial Omega :=
    ⟨W1p.ofTestFunctionₗ volume Omega 2 ψ0, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ0⟩
  have hUψ : IsOpen ((tsupport (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ) :=
    (isClosed_tsupport _).isOpen_compl
  have hgψ0 : ∀ q ∈ (tsupport (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ,
      (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) q = 0 := fun _ hq ↦
    image_eq_zero_of_notMem_tsupport hq
  let dψ0 : Fin d → 𝓓(Omega, ℝ) := fun j ↦
    have hsub : tsupport (fun x ↦ lineDeriv ℝ (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j 1)) ⊆ tsupport (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
      closure_minimal (fun x hx ↦ by
        by_contra hnot
        exact hx (lineDeriv_eq_zero_of_open_compl hUψ hgψ0 (EuclideanSpace.single j 1) hnot))
        (isClosed_tsupport _)
    { toFun := fun x ↦ lineDeriv ℝ (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1)
      contDiff' := contDiff_lineDeriv_of_contDiff ψ0.contDiff (EuclideanSpace.single j 1)
      hasCompactSupport' :=
        HasCompactSupport.of_support_subset_isCompact ψ0.hasCompactSupport.isCompact
          ((subset_tsupport _).trans hsub)
      tsupport_subset' := hsub.trans ψ0.tsupport_subset }
  have hld2 : ∀ (j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      lineDeriv ℝ (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) =
      lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
        (spaceUnitVec d j)) (cylCoord x t) (spaceUnitVec d j) := by
    intro j x
    have hdψ_eq : (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord y t)
          (spaceUnitVec d j) :=
      funext fun y ↦ lineDeriv_spatialSliceTest φ t y j
    have heq : (fun s : ℝ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
        (cylCoord (x + s • EuclideanSpace.single j 1) t) (spaceUnitVec d j)) =
        fun s : ℝ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
          (cylCoord x t + s • spaceUnitVec d j) (spaceUnitVec d j) := by
      ext s; rw [cylCoord_add_smul_spaceUnitVec]
    rw [hdψ_eq, lineDeriv, lineDeriv, heq]
  have hbilin : dirichletBilin u_k ψ =
      -∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        b_k x * ∑ j : Fin d,
          lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
            (spaceUnitVec d j)) (cylCoord x t) (spaceUnitVec d j) := by
    rw [dirichletBilin_def, L2.inner_def]
    have hae_grad : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪W1p.gradient (u_k : W1p volume Omega 2) x,
          W1p.gradient (ψ : W1p volume Omega 2) x⟫_ℝ) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ j : Fin d, (W1p.gradient (u_k : W1p volume Omega 2) x).ofLp j *
          lineDeriv ℝ (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) := by
      have hgψ : (W1p.gradient (ψ : W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
          gradient (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
        change (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ0) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[_] _
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae 2 ψ0
      filter_upwards [hgψ] with x hx
      rw [hx, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      have hld : lineDeriv ℝ (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) =
          (gradient (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x).ofLp j := by
        rw [(ψ0.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
        have hdual : (fderiv ℝ (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x) (EuclideanSpace.single j 1) =
            ⟪gradient (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x, EuclideanSpace.single j 1⟫_ℝ := by
          simp
        rw [hdual, PiLp.inner_apply]
        simp [PiLp.single_apply]
      rw [hld, mul_comm]
    have hmem_grad : ∀ j : Fin d,
        MemLp (fun x ↦ (W1p.gradient (u_k : W1p volume Omega 2) x).ofLp j) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := fun j ↦
      (Lp.memLp (W1p.gradient (u_k : W1p volume Omega 2))).norm.mono'
        ((continuous_apply j).comp_aestronglyMeasurable
          ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable _)))
        (Eventually.of_forall fun x ↦ PiLp.norm_apply_le _ j)
    rw [integral_congr_ae hae_grad,
      integral_finset_sum_univ (fun j x ↦
        (W1p.gradient (u_k : W1p volume Omega 2) x).ofLp j *
          lineDeriv ℝ (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1))
        fun j ↦ (hmem_grad j).integrable_mul
          (memLp_lineDeriv_testFunction_space ψ0 (EuclideanSpace.single j 1))]
    have hterm_j : ∀ j : Fin d,
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          (W1p.gradient (u_k : W1p volume Omega 2) x).ofLp j *
            lineDeriv ℝ (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1)) =
        -∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          b_k x * lineDeriv ℝ (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) x
            (EuclideanSpace.single j 1) := by
      intro j
      have hw := (hasWeakFDerivOn_iff.1 (W1p.hasWeakFDerivOn (u_k : W1p volume Omega 2)))
        (EuclideanSpace.single j 1)
      have hw_tf := (hasWeakLineDerivOn_iff_testFunction.1 hw).2.2.2 (dψ0 j)
      have h1 : ∫ x, lineDeriv ℝ (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single j 1) • W1p.value (u_k : W1p volume Omega 2) x =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
            b_k x * lineDeriv ℝ (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single j 1) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Omega : Set _)) fun x hx ↦ ?_]
        · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [smul_eq_mul, hu_val, mul_comm]
        · have hxU : x ∈ (tsupport (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ := fun hmem ↦
            hx (ψ0.tsupport_subset hmem)
          have h0 : lineDeriv ℝ (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single j 1) = 0 :=
            lineDeriv_eq_zero_of_open_compl hUψ
              (fun _ hq ↦ lineDeriv_eq_zero_of_open_compl hUψ hgψ0 _ hq) _ hxU
          rw [h0, zero_smul]
      have h2 : ∫ x, (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) x •
          ((innerSL ℝ) (W1p.gradient (u_k : W1p volume Omega 2) x)) (EuclideanSpace.single j 1) =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
            (W1p.gradient (u_k : W1p volume Omega 2) x).ofLp j *
              lineDeriv ℝ (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Omega : Set _)) fun x hx ↦ ?_]
        · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [dψ0, TestFunction.coe_mk]
          rw [smul_eq_mul, mul_comm]; congr 1
          rw [innerSL_apply_apply ℝ, PiLp.inner_apply]; simp [PiLp.single_apply]
        · have hxU : x ∈ (tsupport (ψ0 : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ := fun hmem ↦
            hx (ψ0.tsupport_subset hmem)
          have h0 : (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
            lineDeriv_eq_zero_of_open_compl hUψ hgψ0 _ hxU
          rw [h0, zero_smul]
      linarith
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm_j j), Finset.sum_neg_distrib,
      ← integral_finset_sum_univ (fun j x ↦
        b_k x * lineDeriv ℝ (dψ0 j : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1))
        fun j ↦ (Lp.memLp b_k).integrable_mul
          (memLp_lineDeriv_testFunction_space (dψ0 j) (EuclideanSpace.single j 1))]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hld2 j x]
  have hrhs : dirichletBilin u_k ψ =
      κ_k * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        b_k x * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) := by
    rw [hu_eig ψ, dirichletL2Inner_def, L2.inner_def, hu_val]
    congr 1
    have hψ_ae : (W1p.value (ψ : W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] ψ0 := by
      change (W1p.value (W1p.ofTestFunctionₗ volume Omega 2 ψ0) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[_] ψ0
      rw [W1p.value_ofTestFunctionₗ]
      exact testFunctionLp_apply_ae 2 ψ0
    refine integral_congr_ae ?_
    filter_upwards [hψ_ae] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    exact mul_comm _ _
  linarith

private lemma lineDeriv_one_eq_zero_of_notMem_tsupport
    (g : ℝ → ℝ) {t : ℝ} (ht : t ∉ tsupport g) :
    lineDeriv ℝ g t 1 = 0 := by
  have hev : g =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 ht
  have htend : Tendsto (fun s : ℝ ↦ t + s • (1 : ℝ)) (𝓝 0) (𝓝 t) := by
    rw [show (fun s : ℝ ↦ t + s • (1 : ℝ)) = fun s ↦ t + s by ext s; simp]
    have hcont : Continuous (fun s : ℝ ↦ t + s) := continuous_const.add continuous_id
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hev' : (fun s : ℝ ↦ g (t + s • (1 : ℝ))) =ᶠ[𝓝 0] 0 := htend.eventually hev
  rw [lineDeriv, hev'.deriv_eq]
  simp

private lemma temporal_duhamel_ibp {ω_k : ℝ} (hω_k : 0 < ω_k)
    (f : L2Cylinder Omega T) (b_k : L2Spatial Omega)
    (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ t in Ioo 0 T, duhamelMode ω_k (extTimeCoeff f b_k) t *
      lineDeriv ℝ (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q
        (timeUnitVec d)) (cylCoord x t) (timeUnitVec d)) =
      ∫ t in Ioo 0 T,
        (-(ω_k ^ 2) * duhamelMode ω_k (extTimeCoeff f b_k) t + cylTimeCoeff f b_k t) *
          (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) := by
  let η0 := temporalSliceTest φ x
  let dη0 : 𝓓(⟨Ioo 0 T, isOpen_Ioo⟩, ℝ) :=
    { toFun := deriv (η0 : ℝ → ℝ)
      contDiff' :=
        (η0.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
          (contDiff_const (c := (1 : ℝ)))
      hasCompactSupport' := η0.hasCompactSupport.deriv
      tsupport_subset' := fun t ht ↦ by
        by_contra hnot
        have hnot_ts : t ∉ tsupport (η0 : ℝ → ℝ) := fun hm ↦ hnot (η0.tsupport_subset hm)
        have hev : (η0 : ℝ → ℝ) =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot_ts
        have hdev : deriv (η0 : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
          hev.deriv.trans (Eventually.of_forall fun _ ↦ deriv_const _ 0)
        exact notMem_tsupport_iff_eventuallyEq.2 hdev ht }
  have hweak_m : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (duhamelMode ω_k (extTimeCoeff f b_k))
      (duhamelDeriv ω_k (extTimeCoeff f b_k)) 1 :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((continuous_duhamelMode_ext ω_k f b_k).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      ((continuous_duhamelDeriv_ext ω_k f b_k).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      fun t _ ↦ by
        simpa using (hasDerivAt_duhamelMode_ext hω_k f b_k t).hasFDerivAt.hasLineDerivAt 1
  have hm_tf := (hasWeakLineDerivOn_iff_testFunction.1 hweak_m).2.2.2 dη0
  have hd_tf := (hasWeakLineDerivOn_iff_testFunction.1
    (hasWeakLineDerivOn_duhamelDeriv_ext hω_k f b_k)).2.2.2 η0
  have hline_dη : ∀ t : ℝ, lineDeriv ℝ (dη0 : ℝ → ℝ) t 1 =
      lineDeriv ℝ (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q
        (timeUnitVec d)) (cylCoord x t) (timeUnitVec d) := fun t ↦ by
    have hd : HasDerivAt (dη0 : ℝ → ℝ) (deriv (dη0 : ℝ → ℝ) t) (t + 0) := by
      simpa using ((dη0.contDiff.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    rw [lineDeriv, show (fun s : ℝ ↦ (dη0 : ℝ → ℝ) (t + s • (1 : ℝ))) =
      fun s ↦ (dη0 : ℝ → ℝ) (t + s) by ext s; simp, (hd.comp_const_add t).deriv]
    exact deriv_deriv_temporalSliceTest φ x t
  have hline_η : ∀ t : ℝ, lineDeriv ℝ (η0 : ℝ → ℝ) t 1 = (dη0 : ℝ → ℝ) t := fun t ↦ by
    have hd : HasDerivAt (η0 : ℝ → ℝ) (deriv (η0 : ℝ → ℝ) t) (t + 0) := by
      simpa using ((η0.contDiff.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    rw [lineDeriv, show (fun s : ℝ ↦ (η0 : ℝ → ℝ) (t + s • (1 : ℝ))) =
      fun s ↦ (η0 : ℝ → ℝ) (t + s) by ext s; simp]
    exact (hd.comp_const_add t).deriv
  have h1 : ∫ t, lineDeriv ℝ (dη0 : ℝ → ℝ) t 1 • duhamelMode ω_k (extTimeCoeff f b_k) t =
      ∫ t in Ioo 0 T, duhamelMode ω_k (extTimeCoeff f b_k) t *
        lineDeriv ℝ (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q
          (timeUnitVec d)) (cylCoord x t) (timeUnitVec d) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) (fun t ht ↦ by
      have hnt : t ∉ tsupport (dη0 : ℝ → ℝ) := fun hm ↦ ht (dη0.tsupport_subset hm)
      rw [lineDeriv_one_eq_zero_of_notMem_tsupport _ hnt, zero_smul])]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hline_dη, mul_comm]
  have h2 : ∫ t, (dη0 : ℝ → ℝ) t • duhamelDeriv ω_k (extTimeCoeff f b_k) t =
      ∫ t, lineDeriv ℝ (η0 : ℝ → ℝ) t 1 • duhamelDeriv ω_k (extTimeCoeff f b_k) t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hline_η]
  have h3 : ∫ t, (η0 : ℝ → ℝ) t •
      (-(ω_k ^ 2) * duhamelMode ω_k (extTimeCoeff f b_k) t + cylTimeCoeff f b_k t) =
      ∫ t in Ioo 0 T,
        (-(ω_k ^ 2) * duhamelMode ω_k (extTimeCoeff f b_k) t + cylTimeCoeff f b_k t) *
          (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) (fun t ht ↦ by
      have hnt : t ∉ tsupport (η0 : ℝ → ℝ) := fun hm ↦ ht (η0.tsupport_subset hm)
      rw [image_eq_zero_of_notMem_tsupport hnt, zero_smul])]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    rfl
  linarith

private lemma hasDistributionalWaveOp_modal
    (f : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hκ_pos : 0 < κ_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ) :
    HasDistributionalWaveOp
      (ofSpatialTemporal (T := T) u_k (duhamelMode (Real.sqrt κ_k) (extTimeCoeff f b_k))
        (contDiff_duhamelMode_ext (Real.sqrt_pos.2 hκ_pos) f b_k))
      (modalRhs f b_k) := by
  have hω_pos : 0 < Real.sqrt κ_k := Real.sqrt_pos.2 hκ_pos
  have hω_sq : (Real.sqrt κ_k) ^ 2 = κ_k := Real.sq_sqrt hκ_pos.le
  let ζ_k := duhamelMode (Real.sqrt κ_k) (extTimeCoeff f b_k)
  let hζ_k := contDiff_duhamelMode_ext hω_pos f b_k
  let u_mode := ofSpatialTemporal (T := T) u_k ζ_k hζ_k
  let gLp := (memLp_cylTimeCoeff_and_sq_le f b_k).1.toLp (cylTimeCoeff f b_k)
  rw [hasDistributionalWaveOp_iff]
  intro φ
  have hlhs_ae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal u_mode p * testWaveOp φ p) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ (b_k (cylSpacePart p) * ζ_k (cylTimePart p)) * testWaveOp φ p := by
    filter_upwards [cylVal_ofSpatialTemporal_ae (T := T) u_k ζ_k hζ_k] with p hp
    rw [hp, hu_val]
  have hrhs_ae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      modalRhs f b_k p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ (b_k (cylSpacePart p) * gLp (cylTimePart p)) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p := by
    filter_upwards [modalRhs_ae f b_k] with p hp
    rw [hp]
    ring
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae,
    setIntegral_spaceTimeCylinder_eq_prod, setIntegral_spaceTimeCylinder_eq_prod]
  simp only [cylSpacePart_cylCoord, cylTimePart_cylCoord]
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hint_u_mul : ∀ {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
      MemLp g 2
        (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) →
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (b_k q.1 * ζ_k q.2) * g (cylCoord q.1 q.2)) (μΩ.prod μT) := by
    intro g hg
    refine integrable_prod_of_cyl_ae (Omega := Omega) (T := T)
      (G := fun x t ↦ (b_k x * ζ_k t) * g (cylCoord x t))
      ((Lp.memLp (cylVal u_mode)).integrable_mul hg) ?_
    filter_upwards [cylVal_ofSpatialTemporal_ae (T := T) u_k ζ_k hζ_k] with p hp
    rw [Pi.mul_apply, hp, hu_val, cylCoord_cylSpacePart_cylTimePart]
  have hint_uφ := hint_u_mul (memLp_testFunction 2 φ)
  have hint_mφ : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (b_k q.1 * gLp q.2) * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2))
      (μΩ.prod μT) := by
    refine integrable_prod_of_cyl_ae (Omega := Omega) (T := T)
      (G := fun x t ↦ (b_k x * gLp t) * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t))
      ((Lp.memLp (modalRhs f b_k)).integrable_mul (memLp_testFunction 2 φ)) ?_
    filter_upwards [modalRhs_ae f b_k] with p hp
    rw [Pi.mul_apply, hp, cylCoord_cylSpacePart_cylTimePart]; ring
  have hint_ut := hint_u_mul (memLp_second_lineDeriv_testFunction φ (timeUnitVec d))
  have hint_ux : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (b_k q.1 * ζ_k q.2) * ∑ j : Fin d,
        lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
          (spaceUnitVec d j)) (cylCoord q.1 q.2) (spaceUnitVec d j)) (μΩ.prod μT) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (b_k q.1 * ζ_k q.2) * ∑ j : Fin d,
          lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
            (spaceUnitVec d j)) (cylCoord q.1 q.2) (spaceUnitVec d j)) =
        fun q ↦ ∑ j : Fin d, (b_k q.1 * ζ_k q.2) *
          lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
            (spaceUnitVec d j)) (cylCoord q.1 q.2) (spaceUnitVec d j) := by
      ext ⟨x, t⟩; rw [Finset.mul_sum]
    rw [heq]
    exact integrable_finset_sum_univ _ fun j ↦
      hint_u_mul (memLp_second_lineDeriv_testFunction φ (spaceUnitVec d j))
  have hterm_t : (∫ q : EuclideanSpace ℝ (Fin d) × ℝ,
      (b_k q.1 * ζ_k q.2) *
        lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
          (timeUnitVec d)) (cylCoord q.1 q.2) (timeUnitVec d) ∂(μΩ.prod μT)) =
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ,
        (b_k q.1 * (-κ_k * ζ_k q.2 + gLp q.2)) *
          (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2) ∂(μΩ.prod μT) := by
    have hint2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (b_k q.1 * (-κ_k * ζ_k q.2 + gLp q.2)) *
          (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) (μΩ.prod μT) := by
      have hae_r : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (b_k q.1 * (-κ_k * ζ_k q.2 + gLp q.2)) *
            (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) =
          fun q ↦ (-κ_k) * ((b_k q.1 * ζ_k q.2) *
            (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) +
            (b_k q.1 * gLp q.2) *
              (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2) := by
        ext ⟨x, t⟩; ring
      rw [hae_r]; exact (hint_uφ.const_mul (-κ_k)).add hint_mφ
    rw [MeasureTheory.integral_prod _ hint_ut, MeasureTheory.integral_prod _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    beta_reduce
    have hmul1 : (∫ t : ℝ, (b_k x * ζ_k t) *
        lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
          (timeUnitVec d)) (cylCoord x t) (timeUnitVec d) ∂μT) =
        b_k x * ∫ t in Ioo 0 T, ζ_k t *
          lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
            (timeUnitVec d)) (cylCoord x t) (timeUnitVec d) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    have hmul2 : (∫ t : ℝ, (b_k x * (-κ_k * ζ_k t + gLp t)) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) ∂μT) =
        b_k x * ∫ t in Ioo 0 T, (-κ_k * ζ_k t + cylTimeCoeff f b_k t) *
          (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cylTimeCoeff_and_sq_le f b_k).1.coeFn_toLp] with t ht
      rw [ht]; ring
    rw [hmul1, hmul2, temporal_duhamel_ibp hω_pos f b_k φ x, hω_sq]
  have hterm_x : (∫ q : EuclideanSpace ℝ (Fin d) × ℝ,
      (b_k q.1 * ζ_k q.2) * ∑ j : Fin d,
        lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
          (spaceUnitVec d j)) (cylCoord q.1 q.2) (spaceUnitVec d j) ∂(μΩ.prod μT)) =
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ,
        (b_k q.1 * (-κ_k * ζ_k q.2)) *
          (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2) ∂(μΩ.prod μT) := by
    have hint2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (b_k q.1 * (-κ_k * ζ_k q.2)) *
          (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) (μΩ.prod μT) := by
      have hae_r : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (b_k q.1 * (-κ_k * ζ_k q.2)) *
            (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) =
          fun q ↦ (-κ_k) * ((b_k q.1 * ζ_k q.2) *
            (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) := by
        ext ⟨x, t⟩; ring
      rw [hae_r]; exact hint_uφ.const_mul (-κ_k)
    rw [MeasureTheory.integral_prod_symm _ hint_ux, MeasureTheory.integral_prod_symm _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    beta_reduce
    have hmul1 : (∫ x : EuclideanSpace ℝ (Fin d), (b_k x * ζ_k t) * ∑ j : Fin d,
        lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
          (spaceUnitVec d j)) (cylCoord x t) (spaceUnitVec d j) ∂μΩ) =
        ζ_k t * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), b_k x * ∑ j : Fin d,
          lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
            (spaceUnitVec d j)) (cylCoord x t) (spaceUnitVec d j) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hmul2 : (∫ x : EuclideanSpace ℝ (Fin d), (b_k x * (-κ_k * ζ_k t)) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t) ∂μΩ) =
        ζ_k t * (-κ_k * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          b_k x * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [hmul1, hmul2, spatial_eigenmode_ibp u_k b_k κ_k hu_val hu_eig φ t]
  have hlhs_split : (∫ q : EuclideanSpace ℝ (Fin d) × ℝ,
      (b_k q.1 * ζ_k q.2) * testWaveOp φ (cylCoord q.1 q.2) ∂(μΩ.prod μT)) =
      (∫ q : EuclideanSpace ℝ (Fin d) × ℝ,
        (b_k q.1 * ζ_k q.2) *
          lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
            (timeUnitVec d)) (cylCoord q.1 q.2) (timeUnitVec d) ∂(μΩ.prod μT)) -
      (∫ q : EuclideanSpace ℝ (Fin d) × ℝ,
        (b_k q.1 * ζ_k q.2) * ∑ j : Fin d,
          lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
            (spaceUnitVec d j)) (cylCoord q.1 q.2) (spaceUnitVec d j) ∂(μΩ.prod μT)) := by
    have heq_sub : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (b_k q.1 * ζ_k q.2) * testWaveOp φ (cylCoord q.1 q.2)) =
        fun q ↦ (b_k q.1 * ζ_k q.2) *
          lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
            (timeUnitVec d)) (cylCoord q.1 q.2) (timeUnitVec d) -
          (b_k q.1 * ζ_k q.2) * ∑ j : Fin d,
            lineDeriv ℝ (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r
              (spaceUnitVec d j)) (cylCoord q.1 q.2) (spaceUnitVec d j) := by
      ext ⟨x, t⟩; simp only [testWaveOp_def]; ring
    rw [heq_sub, integral_sub hint_ut hint_ux]
  rw [parabolicCylinderMeasure_def]
  dsimp only [μΩ, μT] at hlhs_split hterm_t hterm_x
  rw [hlhs_split, hterm_t, hterm_x]
  have heq_f1 : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (b_k q.1 * (-κ_k * ζ_k q.2 + gLp q.2)) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) =
      fun q ↦ (-κ_k) * ((b_k q.1 * ζ_k q.2) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) +
        (b_k q.1 * gLp q.2) * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2) :=
    funext fun ⟨x, t⟩ ↦ by dsimp only; ring
  have heq_f2 : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (b_k q.1 * (-κ_k * ζ_k q.2)) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) =
      fun q ↦ (-κ_k) * ((b_k q.1 * ζ_k q.2) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) :=
    funext fun ⟨x, t⟩ ↦ by dsimp only; ring
  rw [heq_f1, heq_f2, integral_add (hint_uφ.const_mul (-κ_k)) hint_mφ]; ring

private lemma hasZeroInitVelocity_modal (hT : 0 < T)
    (f : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hκ_pos : 0 < κ_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ) :
    HasZeroInitVelocity
      (ofSpatialTemporal (T := T) u_k (duhamelMode (Real.sqrt κ_k) (extTimeCoeff f b_k))
        (contDiff_duhamelMode_ext (Real.sqrt_pos.2 hκ_pos) f b_k))
      (modalRhs f b_k) := by
  let ω_k := Real.sqrt κ_k
  have hω_pos : 0 < ω_k := Real.sqrt_pos.2 hκ_pos
  have hω_sq : ω_k ^ 2 = κ_k := Real.sq_sqrt hκ_pos.le
  let ζ_k := duhamelMode ω_k (extTimeCoeff f b_k)
  let hζ_k := contDiff_duhamelMode_ext hω_pos f b_k
  rw [hasZeroInitVelocity_iff]
  intro ψ η hη hηT
  have hdt := inner_cylDt_ofSpatialTemporal (T := T) u_k ψ ζ_k η hζ_k hη
  have hgx := inner_cylGradX_ofSpatialTemporal (T := T) u_k ψ ζ_k η hζ_k hη
  have hrhs : ⟪modalRhs f b_k, cylVal (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ =
      dirichletL2Inner u_k ψ * ∫ t in Ioo 0 T, cylTimeCoeff f b_k t * η t := by
    rw [inner_modalRhs_left, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [slice_ae_of_cyl_ae (cylVal_ofSpatialTemporal_ae (T := T) ψ η hη)] with t ht
    rw [cylTimeCoeff_def (f := f),
      cylTimeCoeff_def (f := cylVal (ofSpatialTemporal (T := T) ψ η hη)),
      dirichletL2Inner_eq_setIntegral, hu_val]
    have h1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        cylVal (ofSpatialTemporal (T := T) ψ η hη) (cylCoord x t) * b_k x =
        η t * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          b_k x * W1p.value (ψ : W1p volume Omega 2) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      rw [hx, cylSpacePart_cylCoord, cylTimePart_cylCoord]; ring
    rw [h1]; ring
  rw [hdt, hgx, hrhs, hu_eig ψ]
  have h1d : (-∫ t in Ioo 0 T, deriv ζ_k t * deriv η t) +
      κ_k * ∫ t in Ioo 0 T, ζ_k t * η t = ∫ t in Ioo 0 T, cylTimeCoeff f b_k t * η t := by
    have hibp := (hasWeakLineDerivOn_duhamelDeriv_ext hω_pos f b_k).integral_deriv_smul_eq_sub
      ((((continuous_duhamelMode_ext ω_k f b_k).integrableOn_Ioc.mono_set
          Ioo_subset_Ioc_self).const_mul (-(ω_k ^ 2))).add (integrableOn_cylTimeCoeff f b_k))
      (continuous_duhamelDeriv_ext ω_k f b_k).continuousOn EventuallyEq.rfl hT.le hη
    rw [hηT, zero_smul, zero_sub, duhamelDeriv_zero, smul_zero, neg_zero,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
    have hderiv_eq : (fun t ↦ deriv η t • duhamelDeriv ω_k (extTimeCoeff f b_k) t) =
        fun t ↦ deriv ζ_k t * deriv η t :=
      funext fun t ↦ by rw [smul_eq_mul, deriv_duhamelMode_ext hω_pos f b_k t, mul_comm]
    have h1 : IntegrableOn (fun t ↦ -(ω_k ^ 2) * (ζ_k t * η t)) (Ioo 0 T) volume :=
      (((continuous_duhamelMode_ext ω_k f b_k).mul hη.continuous).integrableOn_Ioc.mono_set
        Ioo_subset_Ioc_self).const_mul (-(ω_k ^ 2))
    have heq_f : (fun t ↦ η t • (-(ω_k ^ 2) * ζ_k t + cylTimeCoeff f b_k t)) =
        fun t ↦ -(ω_k ^ 2) * (ζ_k t * η t) + cylTimeCoeff f b_k t * η t :=
      funext fun t ↦ by simp only [smul_eq_mul]; ring
    have hsplit : (∫ t in Ioo 0 T, η t • (-(ω_k ^ 2) * ζ_k t + cylTimeCoeff f b_k t)) =
        -(ω_k ^ 2) * (∫ t in Ioo 0 T, ζ_k t * η t) +
          ∫ t in Ioo 0 T, cylTimeCoeff f b_k t * η t := by
      rw [heq_f, integral_add h1 (integrableOn_cylTimeCoeff_mul_cont f b_k η hη.continuous),
        integral_const_mul]
    rw [hderiv_eq, hsplit, hω_sq] at hibp
    linarith [hibp]
  have hfactor : -(dirichletL2Inner u_k ψ * ∫ t in Ioo 0 T, deriv ζ_k t * deriv η t) +
      κ_k * dirichletL2Inner u_k ψ * ∫ t in Ioo 0 T, ζ_k t * η t =
      dirichletL2Inner u_k ψ *
        ((-∫ t in Ioo 0 T, deriv ζ_k t * deriv η t) + κ_k * ∫ t in Ioo 0 T, ζ_k t * η t) := by
    ring
  rw [hfactor, h1d]

/-- Single-mode solution element $u_k(x, t) = z_k(t) \phi_k(x) \in H^1_{0;0,}(Q;\square)$
solving $\square u_k = \text{modalRhs}(f, \phi_k)$ (`zank.tex`, lines 64–74, 128–134). -/
def modalBoxElem (hT : 0 < T)
    (f : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hκ_pos : 0 < κ_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ) :
    H1BoxSpace Omega T :=
  let ω_k := Real.sqrt κ_k
  let hω_pos : 0 < ω_k := Real.sqrt_pos.2 hκ_pos
  let ζ_k := duhamelMode ω_k (extTimeCoeff f b_k)
  let hζ_k := contDiff_duhamelMode_ext hω_pos f b_k
  ⟨ofSpatialTemporal (T := T) u_k ζ_k hζ_k,
    (mem_h1BoxSubmodule_iff _).2
      ⟨mem_h11InitZeroSubmodule_ofSpatialTemporal hT u_k ζ_k hζ_k (duhamelMode_zero ω_k _),
        modalRhs f b_k,
        hasDistributionalWaveOp_modal f u_k b_k κ_k hκ_pos hu_val hu_eig,
        hasZeroInitVelocity_modal hT f u_k b_k κ_k hκ_pos hu_val hu_eig⟩⟩

/-- Evaluation of the underlying $H^1(Q)$ element of `modalBoxElem`. -/
theorem modalBoxElem_toH1_def (hT : 0 < T)
    (f : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hκ_pos : 0 < κ_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ) :
    (modalBoxElem hT f u_k b_k κ_k hκ_pos hu_val hu_eig).toH1 =
      ofSpatialTemporal (T := T) u_k (duhamelMode (Real.sqrt κ_k) (extTimeCoeff f b_k))
        (contDiff_duhamelMode_ext (Real.sqrt_pos.2 hκ_pos) f b_k) := by
  rfl

/-- Almost-everywhere evaluation of `cylVal (modalBoxElem ...).toH1` on $Q$. -/
theorem cylVal_modalBoxElem_ae (hT : 0 < T)
    (f : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hκ_pos : 0 < κ_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ) :
    (cylVal (modalBoxElem hT f u_k b_k κ_k hκ_pos hu_val hu_eig).toH1 :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ duhamelMode (Real.sqrt κ_k) (extTimeCoeff f b_k) (cylTimePart p) *
        b_k (cylSpacePart p) := by
  let ω_k := Real.sqrt κ_k
  let ζ_k := duhamelMode ω_k (extTimeCoeff f b_k)
  let hζ_k := contDiff_duhamelMode_ext (Real.sqrt_pos.2 hκ_pos) f b_k
  filter_upwards [cylVal_ofSpatialTemporal_ae (T := T) u_k ζ_k hζ_k] with p hp
  change cylVal (ofSpatialTemporal (T := T) u_k ζ_k hζ_k) p = _
  dsimp only [ζ_k, ω_k]; rw [hp, hu_val, mul_comm]

/-- Almost-everywhere evaluation of the time derivative `cylDt (modalBoxElem ...).toH1` on $Q$. -/
theorem cylDt_modalBoxElem_ae (hT : 0 < T)
    (f : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hκ_pos : 0 < κ_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ) :
    (cylDt (modalBoxElem hT f u_k b_k κ_k hκ_pos hu_val hu_eig).toH1 :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ duhamelDeriv (Real.sqrt κ_k) (extTimeCoeff f b_k) (cylTimePart p) *
        b_k (cylSpacePart p) := by
  let ω_k := Real.sqrt κ_k
  have hω_pos : 0 < ω_k := Real.sqrt_pos.2 hκ_pos
  let ζ_k := duhamelMode ω_k (extTimeCoeff f b_k)
  let hζ_k := contDiff_duhamelMode_ext hω_pos f b_k
  filter_upwards [cylDt_ofSpatialTemporal_ae (T := T) u_k ζ_k hζ_k] with p hp
  change cylDt (ofSpatialTemporal (T := T) u_k ζ_k hζ_k) p = _
  dsimp only [ζ_k, ω_k]; rw [hp, hu_val, deriv_duhamelMode_ext hω_pos f b_k, mul_comm]

/-- Distributional wave operator evaluation `squareOp (modalBoxElem ...) = modalRhs f b_k`. -/
theorem squareOp_modalBoxElem (hT : 0 < T)
    (f : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hκ_pos : 0 < κ_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ) :
    squareOp (modalBoxElem hT f u_k b_k κ_k hκ_pos hu_val hu_eig) = modalRhs f b_k :=
  squareOp_eq_of_hasDistributionalWaveOp
    (hasDistributionalWaveOp_modal f u_k b_k κ_k hκ_pos hu_val hu_eig)

private lemma inner_cylGradX_eigen_ofSpatialTemporal
    {v : H1Cylinder Omega T} (hv_lat : HasZeroLateralTrace v)
    (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    ⟪cylGradX v, cylGradX (ofSpatialTemporal (T := T) u_k ζ hζ)⟫_ℝ =
      ∫ t in Ioo 0 T, κ_k * cylTimeCoeff (cylVal v) b_k t * ζ t := by
  let w := ofSpatialTemporal (T := T) u_k ζ hζ
  rw [L2.inner_def]
  have hae_Q : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪cylGradX v p, cylGradX w p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ ζ (cylTimePart p) *
        ⟪cylGradX v (cylCoord (cylSpacePart p) (cylTimePart p)),
          W1p.gradient (u_k : W1p volume Omega 2) (cylSpacePart p)⟫_ℝ := by
    filter_upwards [cylGradX_ofSpatialTemporal_ae (T := T) u_k ζ hζ] with p hp
    rw [hp, real_inner_smul_right, cylCoord_cylSpacePart_cylTimePart]
  rw [integral_congr_ae hae_Q, setIntegral_spaceTimeCylinder_eq_prod,
    parabolicCylinderMeasure_def]
  simp only [cylTimePart_cylCoord, cylSpacePart_cylCoord]
  have hprod_int := integrable_prod_of_cyl_ae (Omega := Omega) (T := T)
    (G := fun x t ↦ ζ t *
      ⟪cylGradX v (cylCoord x t), W1p.gradient (u_k : W1p volume Omega 2) x⟫_ℝ)
    (L2.integrable_inner (𝕜 := ℝ) (cylGradX v) (cylGradX w)) hae_Q
  rw [MeasureTheory.integral_prod_symm _ hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [(hasZeroLateralTrace_iff v).1 hv_lat] with t ⟨ψ_t, hψ_val, hψ_grad⟩
  rw [integral_const_mul]
  have hslice_g : ∫ x in (Omega : Set _),
      ⟪cylGradX v (cylCoord x t), W1p.gradient (u_k : W1p volume Omega 2) x⟫_ℝ =
      dirichletBilin u_k ψ_t := by
    rw [dirichletBilin_comm, dirichletBilin_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hψ_grad] with x hx; rw [hx]
  have hslice_v : cylTimeCoeff (cylVal v) b_k t = dirichletL2Inner u_k ψ_t := by
    have hbk := congrArg (fun g : L2Spatial Omega ↦ (g : EuclideanSpace ℝ (Fin d) → ℝ)) hu_val
    rw [cylTimeCoeff_def, ← hbk, dirichletL2Inner_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hψ_val] with x hx
    exact (congrArg (· * (W1p.value (u_k : W1p volume Omega 2)) x) hx).trans (mul_comm _ _)
  rw [hslice_g, hu_eig ψ_t, ← hslice_v]; ring

/-- Single-mode variational identity $a_{H^1}(u_k, w) = \langle \text{modalRhs}(f, b_k),
w \rangle_{L^2(Q)}$ for all $w \in H^{1,1}_{0;,0}(Q)$. -/
theorem aH1_modalBoxElem_eq (hT : 0 < T)
    (f : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (κ_k : ℝ)
    (hκ_pos : 0 < κ_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_k ψ = κ_k * dirichletL2Inner u_k ψ)
    (w : H11TermZero Omega T) :
    aH1 (modalBoxElem hT f u_k b_k κ_k hκ_pos hu_val hu_eig).toH11InitZero w =
      ⟪modalRhs f b_k, cylVal w.toH1⟫_ℝ := by
  let ω_k := Real.sqrt κ_k
  have hω_pos : 0 < ω_k := Real.sqrt_pos.2 hκ_pos
  have hω_sq : ω_k ^ 2 = κ_k := Real.sq_sqrt hκ_pos.le
  let ζ_k := duhamelMode ω_k (extTimeCoeff f b_k)
  let hζ_k := contDiff_duhamelMode_ext hω_pos f b_k
  let u_mode := ofSpatialTemporal (T := T) u_k ζ_k hζ_k
  let wk := cylTimeCoeff (cylVal w.toH1) b_k
  let dwk := cylTimeCoeff (cylDt w.toH1) b_k
  let g_k : ℝ → ℝ := fun s ↦ -(ω_k ^ 2) * ζ_k s + cylTimeCoeff f b_k s
  rw [aH1_def]
  have hdt_in : ⟪cylDt u_mode, cylDt w.toH1⟫_ℝ = ∫ t in Ioo 0 T, dwk t * deriv ζ_k t := by
    rw [real_inner_comm (cylDt w.toH1) (cylDt u_mode), L2.inner_def]
    have hdt_u := cylDt_ofSpatialTemporal_ae (T := T) u_k ζ_k hζ_k
    rw [hu_val] at hdt_u
    have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ⟪cylDt w.toH1 p, cylDt u_mode p⟫_ℝ) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set _)]
        fun p ↦ cylDt w.toH1 p * deriv ζ_k (cylTimePart p) * b_k (cylSpacePart p) := by
      filter_upwards [hdt_u] with p hp; rw [hp, RCLike.inner_apply, conj_trivial]; ring
    rw [integral_congr_ae hae,
      integral_cyl_mul_time_spatial (cylDt w.toH1) b_k (hζ_k.continuous_deriv le_rfl)]
  have hgx_in : ⟪cylGradX u_mode, cylGradX w.toH1⟫_ℝ = ∫ t in Ioo 0 T, κ_k * wk t * ζ_k t := by
    rw [real_inner_comm (cylGradX w.toH1) (cylGradX u_mode)]
    exact inner_cylGradX_eigen_ofSpatialTemporal w.hasZeroLateralTrace u_k b_k κ_k hu_val hu_eig
      ζ_k hζ_k
  have hrhs_in : ⟪modalRhs f b_k, cylVal w.toH1⟫_ℝ =
      ∫ t in Ioo 0 T, cylTimeCoeff f b_k t * wk t := inner_modalRhs_left f b_k (cylVal w.toH1)
  have hg_int : IntegrableOn g_k (Ioo 0 T) volume :=
    (((continuous_duhamelMode_ext ω_k f b_k).integrableOn_Ioc.mono_set
      Ioo_subset_Ioc_self).const_mul (-(ω_k ^ 2))).add (integrableOn_cylTimeCoeff f b_k)
  have hdz_eq_int : ∀ t ∈ Icc 0 T, deriv ζ_k t = ∫ s in (0 : ℝ)..t, g_k s := by
    intro t ht; rw [deriv_duhamelMode_ext hω_pos f b_k t]
    have heq := (hasWeakLineDerivOn_duhamelDeriv_ext hω_pos f b_k).integral_eq_sub
      hg_int (continuous_duhamelDeriv_ext ω_k f b_k).continuousOn EventuallyEq.rfl
      (left_mem_Icc.2 hT.le) ht
    rw [duhamelDeriv_zero, sub_zero] at heq; exact heq.symm
  let μT := volume.restrict (Ioo 0 T)
  let S_tri : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < q.2}
  have hS_meas : MeasurableSet S_tri := measurableSet_lt measurable_fst measurable_snd
  have hdw_int : IntegrableOn dwk (Ioo 0 T) volume := integrableOn_cylTimeCoeff (cylDt w.toH1) b_k
  have hind_int : Integrable (S_tri.indicator (fun q : ℝ × ℝ ↦ g_k q.1 * dwk q.2)) (μT.prod μT) :=
    (Integrable.mul_prod hg_int hdw_int).indicator hS_meas
  have hlhs_fub : ∫ t, (∫ s, S_tri.indicator (fun q : ℝ × ℝ ↦ g_k q.1 * dwk q.2) (s, t) ∂μT) ∂μT =
      ∫ t in Ioo 0 T, dwk t * deriv ζ_k t := by
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))
    have hsub : ∫ s, S_tri.indicator (fun q : ℝ × ℝ ↦ g_k q.1 * dwk q.2) (s, t) ∂μT =
        (∫ s in Ioo 0 t, g_k s) * dwk t := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
        ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo 0 t
      · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩; simp [S_tri, hs, hsT, hs.2]
      · by_cases hsT : s ∈ Ioo 0 T
        · have hst : ¬ s < t := fun hlt ↦ hs ⟨hsT.1, hlt⟩; simp [S_tri, hst, hs, hsT]
        · simp [hs, hsT]
    dsimp only
    rw [hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le, ← hdz_eq_int t (Ioo_subset_Icc_self ht), mul_comm]
  have hrhs_fub : ∫ s, (∫ t, S_tri.indicator (fun q : ℝ × ℝ ↦ g_k q.1 * dwk q.2) (s, t) ∂μT) ∂μT =
      ∫ s in Ioo 0 T, g_k s * (-wk s) := by
    have h1 : ∫ s, (∫ t, S_tri.indicator (fun q : ℝ × ℝ ↦ g_k q.1 * dwk q.2) (s, t) ∂μT) ∂μT =
        ∫ s in Ioo 0 T, g_k s * ∫ t in s..T, dwk t := by
      refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun s hs ↦ ?_))
      have hsub : ∫ t, S_tri.indicator (fun q : ℝ × ℝ ↦ g_k q.1 * dwk q.2) (s, t) ∂μT =
          g_k s * ∫ t in Ioo s T, dwk t := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Ioo s T
        · have htT : t ∈ Ioo 0 T := ⟨hs.1.trans ht.1, ht.2⟩; simp [S_tri, ht, htT, ht.1]
        · by_cases htT : t ∈ Ioo 0 T
          · have hst : ¬ s < t := fun hlt ↦ ht ⟨hlt, htT.2⟩; simp [S_tri, hst, ht, htT]
          · simp [ht, htT]
      dsimp only
      rw [hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.2.le]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [cylTimeCoeff_cylVal_ae_eq_neg_integral_of_hasZeroTermTrace hT
      w.hasZeroTermTrace b_k] with s hs
    have hs' : ∫ t in s..T, dwk t = -wk s := by dsimp only [wk, dwk] at hs ⊢; linarith
    rw [hs']
  have hfub_eq : ∫ t in Ioo 0 T, dwk t * deriv ζ_k t = ∫ s in Ioo 0 T, g_k s * (-wk s) := by
    rw [← hlhs_fub, ← hrhs_fub]
    exact (MeasureTheory.integral_integral_swap
      (f := fun s t ↦ S_tri.indicator (fun q ↦ g_k q.1 * dwk q.2) (s, t)) hind_int).symm
  rw [H1BoxSpace.toH11InitZero_toH1]
  have htoH1 : (modalBoxElem hT f u_k b_k κ_k hκ_pos hu_val hu_eig).toH1 = u_mode := rfl
  rw [htoH1, hdt_in, hgx_in, hrhs_in, hfub_eq]
  have h1_int : IntegrableOn (fun s ↦ κ_k * wk s * ζ_k s) (Ioo 0 T) volume := by
    have heq : (fun s ↦ κ_k * wk s * ζ_k s) =
        fun s ↦ cylTimeCoeff (cylVal w.toH1) b_k s * (κ_k * ζ_k s) := by
      ext s; dsimp only [wk]; ring
    rw [heq]
    exact integrableOn_cylTimeCoeff_mul_cont (cylVal w.toH1) b_k (fun s ↦ κ_k * ζ_k s)
      (continuous_const.mul (continuous_duhamelMode_ext ω_k f b_k))
  have h2_int : IntegrableOn (fun s ↦ cylTimeCoeff f b_k s * wk s) (Ioo 0 T) volume :=
    (memLp_cylTimeCoeff_and_sq_le f b_k).1.integrable_mul
      (memLp_cylTimeCoeff_and_sq_le (cylVal w.toH1) b_k).1
  have hg_split : ∫ s in Ioo 0 T, g_k s * (-wk s) =
      (∫ s in Ioo 0 T, κ_k * wk s * ζ_k s) - ∫ s in Ioo 0 T, cylTimeCoeff f b_k s * wk s := by
    have heq_f : (fun s ↦ g_k s * (-wk s)) =
        fun s ↦ (κ_k * wk s * ζ_k s) - cylTimeCoeff f b_k s * wk s := by
      ext s; dsimp only [g_k]; rw [hω_sq]; ring
    rw [heq_f, integral_sub h1_int h2_int]
  rw [hg_split]; ring

/-- Decomposition of the $L^2(Q)^{d+1}$ gradient inner product into spatial and temporal parts. -/
theorem inner_gradient_eq_inner_cylGradX_add_cylDt (u v : H1Cylinder Omega T) :
    ⟪W1p.gradient u, W1p.gradient v⟫_ℝ = ⟪cylGradX u, cylGradX v⟫_ℝ + ⟪cylDt u, cylDt v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add
    (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  refine integral_congr_ae ?_
  filter_upwards [cylGradX_apply_ae u, cylGradX_apply_ae v, cylDt_apply_ae u, cylDt_apply_ae v]
    with p hgx1 hgx2 hdt1 hdt2
  rw [hgx1, hgx2, hdt1, hdt2, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, cylTimePart_eq, cylSpacePart_ofLp]

private lemma inner_h1Cylinder_eq (u v : H1Cylinder Omega T) :
    ⟪u, v⟫_ℝ = ⟪cylVal u, cylVal v⟫_ℝ + ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  have h1 := norm_sq_h1Cylinder_eq (u + v)
  have h2 := norm_sq_h1Cylinder_eq u
  have h3 := norm_sq_h1Cylinder_eq v
  simp only [cylVal_add, cylGradX_add, cylDt_add, norm_add_sq_real] at h1
  rw [inner_gradient_eq_inner_cylGradX_add_cylDt]; linarith

/-- Orthogonality in $H^1(Q)$ of modal Duhamel solution elements for distinct eigenmodes
$j \neq k$. -/
theorem inner_modalBoxElem_eq_zero_of_ne (hT : 0 < T)
    (f : L2Cylinder Omega T) (basis : HilbertBasis ℕ ℝ (L2Spatial Omega))
    (kappa : ℕ → ℝ) (u_eig : ℕ → H10Spatial Omega)
    (hkappa_pos : ∀ k, 0 < kappa k)
    (hu_val : ∀ k, W1p.value (u_eig k : W1p volume Omega 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (ψ : H10Spatial Omega),
      dirichletBilin (u_eig k) ψ = kappa k * dirichletL2Inner (u_eig k) ψ)
    {j k : ℕ} (hjk : j ≠ k) :
    ⟪(modalBoxElem hT f (u_eig j) (basis j) (kappa j) (hkappa_pos j) (hu_val j)
        (hu_eig j)).toH1,
      (modalBoxElem hT f (u_eig k) (basis k) (kappa k) (hkappa_pos k) (hu_val k)
        (hu_eig k)).toH1⟫_ℝ = 0 := by
  change ⟪ofSpatialTemporal (T := T) (u_eig j) _ _, ofSpatialTemporal (T := T) (u_eig k) _ _⟫_ℝ = 0
  have hjk0 : (if j = k then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hjk
  rw [inner_h1Cylinder_eq, inner_gradient_eq_inner_cylGradX_add_cylDt,
    inner_cylVal_ofSpatialTemporal, inner_cylGradX_ofSpatialTemporal,
    inner_cylDt_ofSpatialTemporal, hu_eig j (u_eig k),
    dirichletL2Inner_of_eigenbasis hu_val j k, hjk0]
  ring

/-- Sharp energy bounds $\frac{T^2}{2}$ and $\frac{T^2}{2} + 1$ for a single modal Duhamel
solution element (`zank.tex`, lines 68–71 and 152). -/
theorem norm_sq_modalBoxElem_le (hT : 0 < T)
    (f : L2Cylinder Omega T) (basis : HilbertBasis ℕ ℝ (L2Spatial Omega))
    (kappa : ℕ → ℝ) (u_eig : ℕ → H10Spatial Omega)
    (hkappa_pos : ∀ k, 0 < kappa k)
    (hu_val : ∀ k, W1p.value (u_eig k : W1p volume Omega 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (ψ : H10Spatial Omega),
      dirichletBilin (u_eig k) ψ = kappa k * dirichletL2Inner (u_eig k) ψ) (k : ℕ) :
    let u_box :=
      modalBoxElem hT f (u_eig k) (basis k) (kappa k) (hkappa_pos k) (hu_val k) (hu_eig k)
    ‖cylDt u_box.toH1‖ ^ 2 + ‖cylGradX u_box.toH1‖ ^ 2 ≤
      (T ^ 2 / 2) * ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2 ∧
    ‖cylDt u_box.toH1‖ ^ 2 + ‖cylGradX u_box.toH1‖ ^ 2 + ‖squareOp u_box‖ ^ 2 ≤
      (T ^ 2 / 2 + 1) * ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2 := by
  dsimp only
  let ω_k := Real.sqrt (kappa k)
  have hω_pos : 0 < ω_k := Real.sqrt_pos.2 (hkappa_pos k)
  have hω_sq : ω_k ^ 2 = kappa k := Real.sq_sqrt (hkappa_pos k).le
  let gLp := (memLp_cylTimeCoeff_and_sq_le f (basis k)).1.toLp (cylTimeCoeff f (basis k))
  let ζ_k := duhamelMode ω_k (extTimeCoeff f (basis k))
  let hζ_k := contDiff_duhamelMode_ext hω_pos f (basis k)
  have hdt_sq : ‖cylDt (ofSpatialTemporal (T := T) (u_eig k) ζ_k hζ_k)‖ ^ 2 =
      ∫ t in Ioo 0 T, (duhamelDeriv ω_k gLp t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cylDt_ofSpatialTemporal,
      dirichletL2Inner_self, dirichletL2NormSq_of_eigenbasis hu_val k, one_mul]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))
    dsimp only
    rw [deriv_duhamelMode_ext hω_pos f (basis k) t,
      duhamelDeriv_ext_eq_lp f (basis k) (Ioo_subset_Icc_self ht)]
    exact (sq _).symm
  have hgx_sq : ‖cylGradX (ofSpatialTemporal (T := T) (u_eig k) ζ_k hζ_k)‖ ^ 2 =
      ω_k ^ 2 * ∫ t in Ioo 0 T, (duhamelMode ω_k gLp t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cylGradX_ofSpatialTemporal,
      hu_eig k (u_eig k), dirichletL2Inner_of_eigenbasis hu_val k k,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, hω_sq, ← hω_sq]
    refine congrArg (ω_k ^ 2 * ·) (integral_congr_ae (μ := volume.restrict (Ioo 0 T))
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)))
    dsimp only [ζ_k]
    rw [duhamelMode_ext_eq_lp f (basis k) (Ioo_subset_Icc_self ht)]; exact (sq _).symm
  have hgLp_norm : ‖gLp‖ ^ 2 = ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_cylTimeCoeff_and_sq_le f (basis k)).1.coeFn_toLp] with t ht
    rw [ht, Real.norm_eq_abs, sq_abs]
  have hstab := integral_duhamelDeriv_sq_add_mul_integral_duhamelMode_sq_le hω_pos hT.le gLp
  rw [hgLp_norm, ← hdt_sq, ← hgx_sq] at hstab
  have hsq_op : ‖squareOp (modalBoxElem hT f (u_eig k) (basis k) (kappa k) (hkappa_pos k)
      (hu_val k) (hu_eig k))‖ ^ 2 = ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2 := by
    rw [squareOp_modalBoxElem, norm_sq_modalRhs f (basis.orthonormal.1 k)]
  change ‖cylDt (ofSpatialTemporal (T := T) (u_eig k) ζ_k hζ_k)‖ ^ 2 +
      ‖cylGradX (ofSpatialTemporal (T := T) (u_eig k) ζ_k hζ_k)‖ ^ 2 ≤ _ ∧
    ‖cylDt (ofSpatialTemporal (T := T) (u_eig k) ζ_k hζ_k)‖ ^ 2 +
      ‖cylGradX (ofSpatialTemporal (T := T) (u_eig k) ζ_k hζ_k)‖ ^ 2 + ‖squareOp _‖ ^ 2 ≤ _
  exact ⟨hstab, by rw [hsq_op]; linarith⟩
end ModalBoxElements
end Papers.arxiv_2512_23807
end
