module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gian Paolo Leonardi and Giacomo Vianello, "Stability of axial free-boundary hyperplanes in
circular cones", arXiv:2502.21205, https://arxiv.org/abs/2502.21205 (DOI:
https://doi.org/10.1007/s00526-025-03145-9). Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.KatoTrace.Inequality
public import PaperLib.Analysis.Sobolev.KatoTrace.Supersolution
public import Papers.arxiv_2502_21205.Defs
public import Papers.arxiv_2502_21205.FirstSecondVariation

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Kato's Inequality and Strict Stability in Dimensions `n ≥ 3` (`arXiv:2502.21205`)

For an axial hyperplane slice `Σ = coneSlice d lam` (`n = d + 1 ≥ 3`) inside the circular cone
`Ω_λ` (`λ ≥ 0`), this module:

1. Identifies `H¹(Σ)` (`TauCeti.W1p volume (coneSliceOpens d lam) 2`) with the Lipschitz epigraph
   Sobolev space `TauCeti.W1p volume (TauCeti.normalEpigraph (coneBoundaryGraph d lam)) 2` via the
   rigid coordinate exchange `sliceToNormalProd d`, preserving the Dirichlet energy, and constructs
   the canonical boundary trace operator `coneSliceTrace : H¹(Σ) →L[ℝ] L²(ℝ^d)`.
2. Establishes Kato's boundary trace Hardy inequality on `H¹(Σ)` (`2 ≤ d`, `0 ≤ lam`), together
   with a sharpened flattening norm bound replacing `(1 + lam) ^ 2` by `(1 + lam) ^ 2 - lam`,
   which yields strict inequality whenever `0 < lam` and the Dirichlet energy is positive.
3. Embeds compactly supported Lipschitz deformations `f` on `closure (coneSlice d lam)` into
   `H¹(Σ)` (`ofLipschitzConeSlice`), proves that any nonzero compactly supported Lipschitz
   deformation on `closure (coneSlice d lam)` has strictly positive Dirichlet energy on the
   unbounded connected slice `coneSlice d lam`, and deduces Kato's inequality (and its strict form
   for `0 < lam`) for Lipschitz deformations.
4. Constructs the positive threshold aperture parameter `apertureThreshold n` (`λ*(n) > 0` for
   `3 ≤ n`) solving `λ* (1 + λ*)² = MeasureTheory.katoTraceConst n`, proves uniqueness and sublevel
   equivalence `lam ≤ katoTraceConst n / (1 + lam) ^ 2 ↔ lam ≤ apertureThreshold n`, derives the
   functional stability inequality and its strict form for nonzero deformations throughout
   `0 < lam ≤ apertureThreshold (d + 1)`, proves Theorem 3.4
   for the lower-right variations of `squaredArea` and `deformedArea`, and exhibits a concrete
   active four-dimensional slice witness (`d = 3`, `n = 4`, `lam = 1 / 4 < apertureThreshold 4`).

## Main declarations

* `Papers.arxiv_2502_21205.coneSliceOpens`, `Papers.arxiv_2502_21205.convex_coneSlice`,
  `Papers.arxiv_2502_21205.isPreconnected_coneSlice`,
  `Papers.arxiv_2502_21205.coneBoundaryGraph`,
  `Papers.arxiv_2502_21205.lipschitzWith_coneBoundaryGraph`:
  open slice carrier, convexity, and Lipschitz cone boundary graph.
* `Papers.arxiv_2502_21205.coneSliceW1pEquivL`,
  `Papers.arxiv_2502_21205.setIntegral_norm_gradient_coneSliceW1pEquivL_sq`,
  `Papers.arxiv_2502_21205.coneSliceTrace`,
  `Papers.arxiv_2502_21205.coneSliceTrace_apply_ae_of_continuousOn`:
  `H¹(Σ)` epigraph equivalence and boundary trace operator.
* `Papers.arxiv_2502_21205.integrable_coneSliceTrace_sq_div_norm`,
  `Papers.arxiv_2502_21205.sharpened_kato_coneSlice_inequality`,
  `Papers.arxiv_2502_21205.kato_coneSlice_inequality`,
  `Papers.arxiv_2502_21205.strict_kato_coneSlice_inequality`:
  Kato's trace Hardy inequality on `H¹(Σ)` and its sharpened/strict forms.
* `Papers.arxiv_2502_21205.ofLipschitzConeSlice`,
  `Papers.arxiv_2502_21205.integrable_boundary_of_lipschitz_coneSlice`,
  `Papers.arxiv_2502_21205.kato_coneSlice_of_lipschitz`,
  `Papers.arxiv_2502_21205.dirichletEnergy_pos_of_ne_zero_on_closure`,
  `Papers.arxiv_2502_21205.strict_kato_coneSlice_of_lipschitz`:
  Sobolev embedding and strict Kato inequality for compactly supported Lipschitz deformations.
* `Papers.arxiv_2502_21205.apertureThreshold`,
  `Papers.arxiv_2502_21205.apertureThreshold_pos`,
  `Papers.arxiv_2502_21205.apertureThreshold_spec`,
  `Papers.arxiv_2502_21205.existsUnique_apertureThreshold`,
  `Papers.arxiv_2502_21205.le_katoTraceConst_div_iff_le_apertureThreshold`,
  `Papers.arxiv_2502_21205.one_fourth_lt_apertureThreshold_four`:
  threshold aperture parameter `λ*(n)`.
* `Papers.arxiv_2502_21205.coneSlice_functional_stability`,
  `Papers.arxiv_2502_21205.strict_coneSlice_functional_stability`,
  `Papers.arxiv_2502_21205.coneSlice_quadratic_variation_nonneg`,
  `Papers.arxiv_2502_21205.coneSlice_quadratic_variation_pos`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_eq`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_deformedArea_cone_eq_zero`,
  `Papers.arxiv_2502_21205.lowerRightSecondDeriv_deformedArea_cone_eq`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_nonneg`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_pos`,
  `Papers.arxiv_2502_21205.lowerRightSecondDeriv_deformedArea_cone_nonneg`,
  `Papers.arxiv_2502_21205.lowerRightSecondDeriv_deformedArea_cone_pos`,
  `Papers.arxiv_2502_21205.exists_coneSlice_strict_stability_witness`,
  `Papers.arxiv_2502_21205.exists_coneSlice_strict_area_stability_witness`:
  functional stability and Theorem 3.4 area-variation stability theorems
  for `0 < lam ≤ apertureThreshold (d + 1)` and concrete `n = 4` active witness.

## Source correspondence

* `ArXiv_resub_14_09_25.tex`:
  * Section 3, `\label{eq:funcineq}`: `Papers.arxiv_2502_21205.coneSlice_functional_stability`,
    `Papers.arxiv_2502_21205.strict_coneSlice_functional_stability`.
  * Section 3.2, `\label{eq:Kato}`:
    `Papers.arxiv_2502_21205.integrable_coneSliceTrace_sq_div_norm`,
    `Papers.arxiv_2502_21205.kato_coneSlice_inequality`,
    `Papers.arxiv_2502_21205.kato_coneSlice_of_lipschitz`.
  * Section 3.2, `\label{eq:d+4}`:
    `Papers.arxiv_2502_21205.apertureThreshold`,
    `Papers.arxiv_2502_21205.apertureThreshold_pos`,
    `Papers.arxiv_2502_21205.apertureThreshold_spec`,
    `Papers.arxiv_2502_21205.existsUnique_apertureThreshold`,
    `Papers.arxiv_2502_21205.le_katoTraceConst_div_iff_le_apertureThreshold`,
    `Papers.arxiv_2502_21205.coneSlice_quadratic_variation_nonneg`,
    `Papers.arxiv_2502_21205.coneSlice_quadratic_variation_pos`,
    `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_nonneg`,
    `Papers.arxiv_2502_21205.lowerRightDeriv_squaredArea_cone_pos`,
    `Papers.arxiv_2502_21205.lowerRightSecondDeriv_deformedArea_cone_nonneg`,
    `Papers.arxiv_2502_21205.lowerRightSecondDeriv_deformedArea_cone_pos`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2502_21205

/-! ### 1. Open circular-cone slice, `H¹(Σ)` epigraph equivalence, and boundary trace -/

section ConeSliceSobolev

variable {d : ℕ}

/-- The circular-cone axial slice `coneSlice d lam` bundled as an element of
`TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)))`. -/
noncomputable def coneSliceOpens (d : ℕ) (lam : ℝ) :
    Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨coneSlice d lam, isOpen_coneSlice d lam⟩

/-- Definitional equation for `coneSliceOpens`. -/
theorem coneSliceOpens_def (d : ℕ) (lam : ℝ) :
    coneSliceOpens d lam = ⟨coneSlice d lam, isOpen_coneSlice d lam⟩ := by
  rw [coneSliceOpens]

@[simp]
theorem coe_coneSliceOpens (d : ℕ) (lam : ℝ) :
    (coneSliceOpens d lam : Set (EuclideanSpace ℝ (Fin (d + 1)))) = coneSlice d lam := by
  rw [coneSliceOpens]
  rfl

@[simp]
theorem mem_coneSliceOpens {lam : ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ coneSliceOpens d lam ↔ x ∈ coneSlice d lam := by
  rw [coneSliceOpens]
  rfl

/-- For `0 ≤ lam`, the axial slice `coneSlice d lam` is convex in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem convex_coneSlice {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ (coneSlice d lam) := by
  have hpre : coneSlice d lam = (embedSliceL d) ⁻¹' circularCone d lam := by
    ext x
    simp [coneSlice_def, circularCone_def, mem_epigraph, mem_axialSlice]
  rw [hpre]
  exact (convex_circularCone hlam).linear_preimage (embedSliceL d).toLinearMap

/-- For `0 ≤ lam`, the axial slice `coneSlice d lam` is preconnected. -/
theorem isPreconnected_coneSlice {lam : ℝ} (hlam : 0 ≤ lam) :
    IsPreconnected (coneSlice d lam) :=
  (convex_coneSlice hlam).isPreconnected

/-- Continuous boundary graph height `x' ↦ lam * ‖x'‖` of `coneSlice d lam` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coneBoundaryGraph (d : ℕ) (lam : ℝ) :
    C(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨fun x' ↦ lam * ‖x'‖, by fun_prop⟩

/-- Definitional equation for `coneBoundaryGraph`. -/
theorem coneBoundaryGraph_def (d : ℕ) (lam : ℝ) :
    coneBoundaryGraph d lam = ⟨fun x' ↦ lam * ‖x'‖, by fun_prop⟩ := by
  rw [coneBoundaryGraph]

@[simp]
theorem coneBoundaryGraph_apply (d : ℕ) (lam : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    coneBoundaryGraph d lam x' = lam * ‖x'‖ := by
  rw [coneBoundaryGraph]
  rfl

/-- For `0 ≤ lam`, the boundary graph height `coneBoundaryGraph d lam` is `lam`-Lipschitz on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_coneBoundaryGraph {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith ⟨lam, hlam⟩ (coneBoundaryGraph d lam) := by
  refine LipschitzWith.of_dist_le_mul fun x' y' ↦ ?_
  simp only [coneBoundaryGraph_apply, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hlam]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x' y') hlam

private theorem coneSlice_eq_preimage_normalEpigraph (d : ℕ) (lam : ℝ) :
    (coneSliceOpens d lam : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (sliceToNormalProd d).toAffineIsometryEquiv ⁻¹'
        (TauCeti.normalEpigraph (coneBoundaryGraph d lam) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) := by
  ext x
  simp [TauCeti.mem_normalEpigraph, mem_coneSlice_iff]

private theorem normalEpigraph_eq_preimage_coneSlice (d : ℕ) (lam : ℝ) :
    (TauCeti.normalEpigraph (coneBoundaryGraph d lam) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      (sliceToNormalProd d).symm.toAffineIsometryEquiv ⁻¹'
        (coneSliceOpens d lam : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  ext z
  simp [TauCeti.mem_normalEpigraph, mem_coneSlice_iff]

private theorem coneSliceW1p_leftInv (d : ℕ) (lam : ℝ)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    TauCeti.W1p.compAffineIsometryEquivL
      (sliceToNormalProd d).toAffineIsometryEquiv
      (coneSlice_eq_preimage_normalEpigraph d lam)
      (TauCeti.W1p.compAffineIsometryEquivL
        (sliceToNormalProd d).symm.toAffineIsometryEquiv
        (normalEpigraph_eq_preimage_coneSlice d lam) u) = u := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hmp : MeasurePreserving (sliceToNormalProd d).toAffineIsometryEquiv
      (volume.restrict (coneSliceOpens d lam))
      (volume.restrict (TauCeti.normalEpigraph (coneBoundaryGraph d lam))) :=
    coneSlice_eq_preimage_normalEpigraph d lam ▸
      (sliceToNormalProd d).measurePreserving.restrict_preimage
        (TauCeti.normalEpigraph (coneBoundaryGraph d lam)).isOpen.measurableSet
  filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := 2)
      (sliceToNormalProd d).toAffineIsometryEquiv
      (coneSlice_eq_preimage_normalEpigraph d lam) _,
    hmp.quasiMeasurePreserving.ae (TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := 2)
      (sliceToNormalProd d).symm.toAffineIsometryEquiv
      (normalEpigraph_eq_preimage_coneSlice d lam) u)] with x h1 h2
  rw [h1, h2]
  exact congrArg (TauCeti.W1p.value u) ((sliceToNormalProd d).symm_apply_apply x)

private theorem coneSliceW1p_rightInv (d : ℕ) (lam : ℝ)
    (v : TauCeti.W1p volume (TauCeti.normalEpigraph (coneBoundaryGraph d lam)) 2) :
    TauCeti.W1p.compAffineIsometryEquivL
      (sliceToNormalProd d).symm.toAffineIsometryEquiv
      (normalEpigraph_eq_preimage_coneSlice d lam)
      (TauCeti.W1p.compAffineIsometryEquivL
        (sliceToNormalProd d).toAffineIsometryEquiv
        (coneSlice_eq_preimage_normalEpigraph d lam) v) = v := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hmp : MeasurePreserving (sliceToNormalProd d).symm.toAffineIsometryEquiv
      (volume.restrict (TauCeti.normalEpigraph (coneBoundaryGraph d lam)))
      (volume.restrict (coneSliceOpens d lam)) :=
    normalEpigraph_eq_preimage_coneSlice d lam ▸
      (sliceToNormalProd d).symm.measurePreserving.restrict_preimage
        (coneSliceOpens d lam).isOpen.measurableSet
  filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := 2)
      (sliceToNormalProd d).symm.toAffineIsometryEquiv
      (normalEpigraph_eq_preimage_coneSlice d lam) _,
    hmp.quasiMeasurePreserving.ae (TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := 2)
      (sliceToNormalProd d).toAffineIsometryEquiv
      (coneSlice_eq_preimage_normalEpigraph d lam) v)] with z h1 h2
  rw [h1, h2]
  exact congrArg (TauCeti.W1p.value v) ((sliceToNormalProd d).apply_symm_apply z)

/-- Canonical continuous linear equivalence between `H¹(coneSlice d lam)` and
`H¹(TauCeti.normalEpigraph (coneBoundaryGraph d lam))` induced by the coordinate linear isometry
`sliceToNormalProd d`. -/
noncomputable def coneSliceW1pEquivL (d : ℕ) (lam : ℝ) :
    TauCeti.W1p volume (coneSliceOpens d lam) 2 ≃L[ℝ]
      TauCeti.W1p volume (TauCeti.normalEpigraph (coneBoundaryGraph d lam)) 2 :=
  ContinuousLinearEquiv.equivOfInverse
    (TauCeti.W1p.compAffineIsometryEquivL
      (sliceToNormalProd d).symm.toAffineIsometryEquiv
      (normalEpigraph_eq_preimage_coneSlice d lam))
    (TauCeti.W1p.compAffineIsometryEquivL
      (sliceToNormalProd d).toAffineIsometryEquiv
      (coneSlice_eq_preimage_normalEpigraph d lam))
    (coneSliceW1p_leftInv d lam)
    (coneSliceW1p_rightInv d lam)

/-- Almost everywhere on `TauCeti.normalEpigraph (coneBoundaryGraph d lam)`, the value of
`coneSliceW1pEquivL d lam u` is `TauCeti.W1p.value u ∘ (sliceToNormalProd d).symm`. -/
theorem value_coneSliceW1pEquivL_ae (d : ℕ) (lam : ℝ)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    TauCeti.W1p.value (coneSliceW1pEquivL d lam u) =ᵐ[
        volume.restrict (TauCeti.normalEpigraph (coneBoundaryGraph d lam))]
      fun z ↦ TauCeti.W1p.value u ((sliceToNormalProd d).symm z) := by
  rw [coneSliceW1pEquivL, ContinuousLinearEquiv.equivOfInverse_apply]
  exact TauCeti.W1p.value_compAffineIsometryEquivL_ae _ _ u

/-- Almost everywhere on `TauCeti.normalEpigraph (coneBoundaryGraph d lam)`, the weak gradient of
`coneSliceW1pEquivL d lam u` is `sliceToNormalProd d ∘ TauCeti.W1p.gradient u ∘
(sliceToNormalProd d).symm`. -/
theorem gradient_coneSliceW1pEquivL_ae (d : ℕ) (lam : ℝ)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    TauCeti.W1p.gradient (coneSliceW1pEquivL d lam u) =ᵐ[
        volume.restrict (TauCeti.normalEpigraph (coneBoundaryGraph d lam))]
      fun z ↦ sliceToNormalProd d (TauCeti.W1p.gradient u ((sliceToNormalProd d).symm z)) := by
  rw [coneSliceW1pEquivL, ContinuousLinearEquiv.equivOfInverse_apply]
  filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
    (sliceToNormalProd d).symm.toAffineIsometryEquiv
    (normalEpigraph_eq_preimage_coneSlice d lam) u] with z hz
  simpa using hz

/-- The `H¹` coordinate equivalence `coneSliceW1pEquivL` preserves the Dirichlet energy:
`∫_{normalEpigraph} ‖∇(coneSliceW1pEquivL u)‖² = ∫_{coneSlice} ‖∇u‖²`. -/
theorem setIntegral_norm_gradient_coneSliceW1pEquivL_sq (d : ℕ) (lam : ℝ)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    ∫ z in TauCeti.normalEpigraph (coneBoundaryGraph d lam),
        ‖TauCeti.W1p.gradient (coneSliceW1pEquivL d lam u) z‖ ^ 2 =
      ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have hae : (fun z ↦ ‖TauCeti.W1p.gradient (coneSliceW1pEquivL d lam u) z‖ ^ 2) =ᵐ[
        volume.restrict (TauCeti.normalEpigraph (coneBoundaryGraph d lam))]
      fun z ↦ ‖TauCeti.W1p.gradient u ((sliceToNormalProd d).symm z)‖ ^ 2 := by
    filter_upwards [gradient_coneSliceW1pEquivL_ae d lam u] with z hz
    rw [hz, LinearIsometryEquiv.norm_map]
  rw [integral_congr_ae hae]
  have hpre : (TauCeti.normalEpigraph (coneBoundaryGraph d lam) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      (sliceToNormalProd d).symm ⁻¹' coneSlice d lam :=
    normalEpigraph_eq_preimage_coneSlice d lam
  rw [hpre]
  exact (sliceToNormalProd d).symm.measurePreserving.setIntegral_preimage_emb
    (sliceToNormalProd d).symm.toHomeomorph.measurableEmbedding
    (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) (coneSlice d lam)

/-- Canonical boundary trace operator `H¹(coneSlice d lam) →L[ℝ] L²(ℝ^d)` for `0 ≤ lam`, reading
boundary values along the cone-slice frontier `x' ↦ mkSlice x' (lam * ‖x'‖)`. -/
noncomputable def coneSliceTrace {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.W1p volume (coneSliceOpens d lam) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (TauCeti.W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top
    (lipschitzWith_coneBoundaryGraph (d := d) hlam)).comp
    (coneSliceW1pEquivL d lam).toContinuousLinearMap

/-- Definitional equation for `coneSliceTrace`. -/
theorem coneSliceTrace_def {lam : ℝ} (hlam : 0 ≤ lam) :
    coneSliceTrace (d := d) hlam =
      (TauCeti.W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top
        (lipschitzWith_coneBoundaryGraph (d := d) hlam)).comp
        (coneSliceW1pEquivL d lam).toContinuousLinearMap := by
  rw [coneSliceTrace]

theorem coneSliceTrace_apply {lam : ℝ} (hlam : 0 ≤ lam)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    coneSliceTrace hlam u =
      TauCeti.W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top
        (lipschitzWith_coneBoundaryGraph (d := d) hlam) (coneSliceW1pEquivL d lam u) := by
  rw [coneSliceTrace]
  rfl

/-- If `u ∈ H¹(coneSlice d lam)` (`0 ≤ lam`) agrees almost everywhere on `coneSlice d lam` with a
function `f` continuous on `closure (coneSlice d lam)`, then its boundary trace `coneSliceTrace`
equals `x' ↦ f (mkSlice x' (lam * ‖x'‖))` almost everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem coneSliceTrace_apply_ae_of_continuousOn {lam : ℝ} (hlam : 0 ≤ lam)
    {u : TauCeti.W1p volume (coneSliceOpens d lam) 2}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ContinuousOn f (closure (coneSlice d lam)))
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (coneSliceOpens d lam)] f) :
    ∀ᵐ x' ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      coneSliceTrace hlam u x' = f (mkSlice x' (lam * ‖x'‖)) := by
  let F : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun z ↦ f ((sliceToNormalProd d).symm z)
  have hF_cont : ContinuousOn F
      {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) | coneBoundaryGraph d lam z.snd ≤ z.fst} := by
    refine hf.comp (sliceToNormalProd d).symm.continuous.continuousOn fun z hz ↦ ?_
    rw [closure_coneSlice_eq]
    simpa [mem_ofPred_eq] using hz
  have hmp : MeasurePreserving (sliceToNormalProd d).symm
      (volume.restrict (TauCeti.normalEpigraph (coneBoundaryGraph d lam)))
      (volume.restrict (coneSliceOpens d lam)) := by
    rw [show (TauCeti.normalEpigraph (coneBoundaryGraph d lam) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
        (sliceToNormalProd d).symm ⁻¹' (coneSliceOpens d lam : Set _) from
      normalEpigraph_eq_preimage_coneSlice d lam]
    exact (sliceToNormalProd d).symm.measurePreserving.restrict_preimage
      (coneSliceOpens d lam).isOpen.measurableSet
  have hv_ae : TauCeti.W1p.value (coneSliceW1pEquivL d lam u) =ᵐ[
      volume.restrict (TauCeti.normalEpigraph (coneBoundaryGraph d lam))] F := by
    filter_upwards [value_coneSliceW1pEquivL_ae d lam u, hmp.quasiMeasurePreserving.ae hu]
      with z h1 h2
    exact h1.trans h2
  filter_upwards [TauCeti.W1p.normalEpigraphTrace_apply_ae_of_continuousOn
    ENNReal.ofNat_ne_top (lipschitzWith_coneBoundaryGraph (d := d) hlam) hF_cont hv_ae]
    with x' hx'
  rw [coneSliceTrace_apply, hx']
  simp [F, TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd]

end ConeSliceSobolev

/-! ### 2. Kato's inequality on `H¹(Σ)` and sharpened flattening norm bound -/

section KatoSobolev

private lemma norm_sq_adjoint_fderiv_graphFlattening_symm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ℝ≥0} {φ : C(E, ℝ)} (hφ : LipschitzWith K φ)
    (z g : WithLp 2 (ℝ × E)) :
    ‖ContinuousLinearMap.adjoint
        (fderiv ℝ (TauCeti.graphFlattening φ φ.continuous).symm z) g‖ ^ 2 ≤
      ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) * ‖g‖ ^ 2 := by
  set T : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    ⇑(TauCeti.graphFlattening φ φ.continuous).symm
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hpos_coef : 0 ≤ (1 + (K : ℝ)) ^ 2 - (K : ℝ) := by nlinarith
  by_cases hz : DifferentiableAt ℝ T z
  · let e₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
    let ψ : WithLp 2 (ℝ × E) → ℝ := fun y ↦ φ y.snd
    have hψ_eq : ψ = fun y ↦ (WithLp.fstL 2 ℝ ℝ E) (T y - y) := by
      ext y
      simp [ψ, T]
    have hψ_diff : DifferentiableAt ℝ ψ z := by
      rw [hψ_eq]
      exact (WithLp.fstL 2 ℝ ℝ E).differentiableAt.comp z (hz.sub differentiableAt_id)
    have hT_eq : T = fun y ↦ y + ψ y • e₁ := by
      ext y
      apply (WithLp.ext_iff 2).2
      ext <;> simp [T, ψ, e₁]
    set L : WithLp 2 (ℝ × E) →L[ℝ] ℝ := fderiv ℝ ψ z
    have hT_fd : HasFDerivAt T (ContinuousLinearMap.id ℝ _ + L.smulRight e₁) z := by
      rw [hT_eq]
      exact (hasFDerivAt_id z).add (hψ_diff.hasFDerivAt.smul_const e₁)
    have hLe₁ : L e₁ = 0 := by
      let P : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
        (WithLp.fstL 2 ℝ ℝ E).smulRight e₁
      have hPe₁ : P e₁ = e₁ := by
        apply (WithLp.ext_iff 2).2
        ext <;> simp [P, e₁]
      have hψ_at : HasFDerivAt ψ L (z + P 0) := by
        simpa using hψ_diff.hasFDerivAt
      have hc1 : HasFDerivAt (fun v : WithLp 2 (ℝ × E) ↦ z + P v) P 0 :=
        (P.hasFDerivAt (x := 0)).const_add z
      have hc2 : HasFDerivAt (ψ ∘ fun v : WithLp 2 (ℝ × E) ↦ z + P v) (L.comp P) 0 :=
        hψ_at.comp 0 hc1
      have hconst_fn : (ψ ∘ fun v : WithLp 2 (ℝ × E) ↦ z + P v) = fun _ ↦ φ z.snd := by
        ext v
        simp [ψ, P, e₁]
      rw [hconst_fn] at hc2
      have hLP0 : L.comp P = 0 := hc2.unique (hasFDerivAt_const (φ z.snd) 0)
      have happ := ContinuousLinearMap.ext_iff.mp hLP0 e₁
      simpa [ContinuousLinearMap.comp_apply, hPe₁] using happ
    have hψ_lip : LipschitzWith K ψ := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      refine (hφ.dist_le_mul y₁.snd y₂.snd).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [dist_eq_norm, dist_eq_norm]
      exact WithLp.norm_snd_le (x := y₁ - y₂)
    have hL_norm : ‖L‖ ≤ (K : ℝ) := by
      simpa [L] using norm_fderiv_le_of_lipschitz ℝ hψ_lip
    set w : WithLp 2 (ℝ × E) := ContinuousLinearMap.adjoint (fderiv ℝ T z) g
    have hw_decomp : ∀ v : WithLp 2 (ℝ × E),
        v = v.fst • e₁ + WithLp.toLp 2 (0, v.snd) := fun v ↦ by
      apply (WithLp.ext_iff 2).2
      ext <;> simp [e₁]
    have hLw_le : |L w| ≤ (K : ℝ) * ‖w.snd‖ := by
      have hLw_eq : L w = L (WithLp.toLp 2 (0, w.snd)) := by
        conv_lhs => rw [hw_decomp w]
        rw [map_add, map_smul, hLe₁, smul_zero, zero_add]
      rw [hLw_eq, ← Real.norm_eq_abs]
      calc ‖L (WithLp.toLp 2 (0, w.snd))‖
          ≤ ‖L‖ * ‖WithLp.toLp 2 ((0 : ℝ), w.snd)‖ := L.le_opNorm _
        _ = ‖L‖ * ‖w.snd‖ := by
            rw [WithLp.prod_norm_eq_of_L2]
            simp
        _ ≤ (K : ℝ) * ‖w.snd‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
    have hw_sq : ‖w‖ ^ 2 = ⟪(fderiv ℝ T z) w, g⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact (real_inner_self_eq_norm_sq w).symm
    have hTw : (fderiv ℝ T z) w = w + (L w) • e₁ := by
      rw [hT_fd.fderiv]
      simp
    have hinner_le : ‖w‖ ^ 2 ≤ |w.fst| * |g.fst| + ‖w.snd‖ * (‖g.snd‖ + (K : ℝ) * |g.fst|) := by
      rw [hw_sq, hTw, inner_add_left, inner_smul_left]
      have h1 : ⟪w, g⟫_ℝ = w.fst * g.fst + ⟪w.snd, g.snd⟫_ℝ := by
        rw [WithLp.prod_inner_apply]
        simp [mul_comm]
      have h2 : ⟪e₁, g⟫_ℝ = g.fst := by
        rw [WithLp.prod_inner_apply]
        simp [e₁]
      rw [h1, h2]
      simp only [conj_trivial]
      have hfst : w.fst * g.fst ≤ |w.fst| * |g.fst| := by
        rw [← abs_mul]
        exact le_abs_self _
      have hsnd : ⟪w.snd, g.snd⟫_ℝ ≤ ‖w.snd‖ * ‖g.snd‖ := real_inner_le_norm _ _
      have hLg : L w * g.fst ≤ (K : ℝ) * ‖w.snd‖ * |g.fst| := by
        calc L w * g.fst
            ≤ |L w * g.fst| := le_abs_self _
          _ = |L w| * |g.fst| := abs_mul _ _
          _ ≤ (K : ℝ) * ‖w.snd‖ * |g.fst| :=
              mul_le_mul_of_nonneg_right hLw_le (abs_nonneg _)
      linarith
    have hw_norm_sq : ‖w‖ ^ 2 = |w.fst| ^ 2 + ‖w.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    have hg_norm_sq : ‖g‖ ^ 2 = |g.fst| ^ 2 + ‖g.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    have hcs : (|w.fst| * |g.fst| + ‖w.snd‖ * (‖g.snd‖ + (K : ℝ) * |g.fst|)) ^ 2 ≤
        ‖w‖ ^ 2 * (|g.fst| ^ 2 + (‖g.snd‖ + (K : ℝ) * |g.fst|) ^ 2) := by
      rw [hw_norm_sq]
      nlinarith [sq_nonneg (|w.fst| * (‖g.snd‖ + (K : ℝ) * |g.fst|) - ‖w.snd‖ * |g.fst|)]
    have hw_bound : ‖w‖ ^ 2 ≤ |g.fst| ^ 2 + (‖g.snd‖ + (K : ℝ) * |g.fst|) ^ 2 := by
      have hsq4 : (‖w‖ ^ 2) ^ 2 ≤
          ‖w‖ ^ 2 * (|g.fst| ^ 2 + (‖g.snd‖ + (K : ℝ) * |g.fst|) ^ 2) :=
        (pow_le_pow_left₀ (sq_nonneg _) hinner_le 2).trans hcs
      rcases eq_or_lt_of_le (sq_nonneg ‖w‖) with hw0 | hw_pos
      · rw [← hw0]
        positivity
      · nlinarith
    have halg : |g.fst| ^ 2 + (‖g.snd‖ + (K : ℝ) * |g.fst|) ^ 2 ≤
        ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) * ‖g‖ ^ 2 := by
      rw [hg_norm_sq]
      nlinarith [sq_nonneg (‖g.snd‖ - |g.fst|), sq_nonneg ‖g.snd‖, sq_nonneg (K : ℝ)]
    exact hw_bound.trans halg
  · simp only [fderiv_zero_of_not_differentiableAt hz, map_zero, zero_apply,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg hpos_coef (sq_nonneg _)

private lemma sharpened_kato_normalEpigraph_trace_inequality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hm : 2 ≤ Module.finrank ℝ E)
    {K : ℝ≥0} {φ : C(E, ℝ)} (hφ : LipschitzWith K φ)
    (u : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) (TauCeti.normalEpigraph φ) 2) :
    MeasureTheory.katoTraceConst (Module.finrank ℝ E + 1) *
        ∫ x' : E, (TauCeti.W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u x') ^ 2 / ‖x'‖ ≤
      ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) *
        ∫ y in TauCeti.normalEpigraph φ, ‖TauCeti.W1p.gradient u y‖ ^ 2 := by
  set v := TauCeti.W1p.normalEpigraphEquivL (p := 2) hφ u
  have hv_kato := TauCeti.W1p.kato_halfSpace_trace_inequality hm v
  have htr_eq : TauCeti.W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u =
      TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v :=
    TauCeti.W1p.normalEpigraphTrace_apply ENNReal.ofNat_ne_top hφ u
  set T := (TauCeti.graphFlattening φ φ.continuous).symm
  have hT_pre : (TauCeti.normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      T ⁻¹' (TauCeti.normalEpigraph φ : Set (WithLp 2 (ℝ × E))) := by
    rw [← Homeomorph.image_eq_preimage_symm, TauCeti.coe_normalEpigraph,
      TauCeti.graphFlattening_image_lt]
    ext z
    exact TauCeti.mem_normalHalfSpace 0 z
  have hT_mp : MeasurePreserving T (volume.restrict (TauCeti.normalHalfSpace (E := E) 0))
      (volume.restrict (TauCeti.normalEpigraph φ)) :=
    hT_pre ▸ (TauCeti.measurePreserving_graphFlattening_symm φ φ.continuous).restrict_preimage
      (TauCeti.normalEpigraph φ).isOpen.measurableSet
  have hpt : (fun z ↦ ‖TauCeti.W1p.gradient v z‖ ^ 2) ≤ᵐ[
        volume.restrict (TauCeti.normalHalfSpace (E := E) 0)]
      fun z ↦ ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) * ‖TauCeti.W1p.gradient u (T z)‖ ^ 2 := by
    filter_upwards [TauCeti.W1p.gradient_normalEpigraphEquivL_ae hφ u] with z hz
    rw [hz]
    exact norm_sq_adjoint_fderiv_graphFlattening_symm_le hφ z (TauCeti.W1p.gradient u (T z))
  have hint_v : Integrable (fun z ↦ ‖TauCeti.W1p.gradient v z‖ ^ 2)
      (volume.restrict (TauCeti.normalHalfSpace (E := E) 0)) :=
    (Lp.memLp (TauCeti.W1p.gradient v)).integrable_norm_pow two_ne_zero
  have hint_u : Integrable (fun y ↦ ‖TauCeti.W1p.gradient u y‖ ^ 2)
      (volume.restrict (TauCeti.normalEpigraph φ)) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).integrable_norm_pow two_ne_zero
  have hint_uT : Integrable
      (fun z ↦ ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) * ‖TauCeti.W1p.gradient u (T z)‖ ^ 2)
      (volume.restrict (TauCeti.normalHalfSpace (E := E) 0)) :=
    (hT_mp.integrable_comp_of_integrable hint_u).const_mul _
  have hgrad_le : ∫ z in TauCeti.normalHalfSpace (E := E) 0, ‖TauCeti.W1p.gradient v z‖ ^ 2 ≤
      ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) *
        ∫ y in TauCeti.normalEpigraph φ, ‖TauCeti.W1p.gradient u y‖ ^ 2 := by
    calc ∫ z in TauCeti.normalHalfSpace (E := E) 0, ‖TauCeti.W1p.gradient v z‖ ^ 2
        ≤ ∫ z in TauCeti.normalHalfSpace (E := E) 0,
            ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) * ‖TauCeti.W1p.gradient u (T z)‖ ^ 2 :=
          integral_mono_ae hint_v hint_uT hpt
      _ = ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) *
            ∫ z in TauCeti.normalHalfSpace (E := E) 0, ‖TauCeti.W1p.gradient u (T z)‖ ^ 2 :=
          integral_const_mul _ _
      _ = ((1 + (K : ℝ)) ^ 2 - (K : ℝ)) *
            ∫ y in TauCeti.normalEpigraph φ, ‖TauCeti.W1p.gradient u y‖ ^ 2 := by
          congr 1
          exact hT_mp.integral_comp'
            (f := (TauCeti.graphFlattening φ φ.continuous).symm.toMeasurableEquiv)
            (fun y ↦ ‖TauCeti.W1p.gradient u y‖ ^ 2)
  rw [htr_eq]
  exact hv_kato.trans hgrad_le

/-- For `2 ≤ d`, `0 ≤ lam`, and any `u ∈ H¹(coneSlice d lam)`, the weighted boundary trace
quotient `x' ↦ (coneSliceTrace hlam u x') ^ 2 / ‖x'‖` is integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_coneSliceTrace_sq_div_norm {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦
      (coneSliceTrace hlam u x') ^ 2 / ‖x'‖) volume := by
  have hm : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rwa [finrank_euclideanSpace_fin]
  simpa only [coneSliceTrace_apply] using
    TauCeti.W1p.integrable_normalEpigraphTrace_sq_div_norm hm
      (lipschitzWith_coneBoundaryGraph (d := d) hlam) (coneSliceW1pEquivL d lam u)

/-- **Sharpened Kato trace Hardy inequality on `H¹(coneSlice d lam)`.** For `2 ≤ d`, `0 ≤ lam`,
and every `u ∈ H¹(coneSlice d lam)`,
`katoTraceConst (d + 1) * ∫_{ℝ^d} (Tr u x')² / ‖x'‖ ≤ ((1 + lam)² - lam) * ∫_{Σ} ‖∇u‖²`. -/
theorem sharpened_kato_coneSlice_inequality {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    MeasureTheory.katoTraceConst (d + 1) *
        ∫ x' : EuclideanSpace ℝ (Fin d), (coneSliceTrace hlam u x') ^ 2 / ‖x'‖ ≤
      ((1 + lam) ^ 2 - lam) *
        ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have hm : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rwa [finrank_euclideanSpace_fin]
  have h := sharpened_kato_normalEpigraph_trace_inequality hm
    (lipschitzWith_coneBoundaryGraph (d := d) hlam) (coneSliceW1pEquivL d lam u)
  have hk : MeasureTheory.katoTraceConst (d + 1) =
      MeasureTheory.katoTraceConst (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) := by
    rw [finrank_euclideanSpace_fin]
  have hrhs : ((1 + ((⟨lam, hlam⟩ : ℝ≥0) : ℝ)) ^ 2 - ((⟨lam, hlam⟩ : ℝ≥0) : ℝ)) *
        (∫ y in TauCeti.normalEpigraph (coneBoundaryGraph d lam),
          ‖TauCeti.W1p.gradient (coneSliceW1pEquivL d lam u) y‖ ^ 2) =
      ((1 + lam) ^ 2 - lam) *
        ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    rw [setIntegral_norm_gradient_coneSliceW1pEquivL_sq]
  rw [coneSliceTrace_apply, hk]
  exact h.trans_eq hrhs

/-- **Kato's inequality on `H¹(coneSlice d lam)`.** For `2 ≤ d` (`n = d + 1 ≥ 3`), `0 ≤ lam`, and
every `u ∈ H¹(coneSlice d lam)`,
`katoTraceConst (d + 1) / (1 + lam)² * ∫_{ℝ^d} (Tr u x')² / ‖x'‖ ≤ ∫_{coneSlice d lam} ‖∇u‖²`. -/
theorem kato_coneSlice_inequality {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    MeasureTheory.katoTraceConst (d + 1) / (1 + lam) ^ 2 *
        ∫ x' : EuclideanSpace ℝ (Fin d), (coneSliceTrace hlam u x') ^ 2 / ‖x'‖ ≤
      ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have h1 : 0 < (1 + lam) ^ 2 := by positivity
  have hsharp := sharpened_kato_coneSlice_inequality hd hlam u
  have hdir_nn : 0 ≤ ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
    setIntegral_nonneg (isOpen_coneSlice d lam).measurableSet fun _ _ ↦ sq_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀' h1]
  refine hsharp.trans ?_
  nlinarith

/-- **Strict Kato inequality on `H¹(coneSlice d lam)` for `0 < lam`.** When `2 ≤ d`, `0 < lam`,
and `u ∈ H¹(coneSlice d lam)` has strictly positive Dirichlet energy, Kato's inequality on
`coneSlice d lam` is strict. -/
theorem strict_kato_coneSlice_inequality {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2)
    (hgrad : 0 < ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2) :
    MeasureTheory.katoTraceConst (d + 1) / (1 + lam) ^ 2 *
        ∫ x' : EuclideanSpace ℝ (Fin d), (coneSliceTrace hlam.le u x') ^ 2 / ‖x'‖ <
      ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have h1 : 0 < (1 + lam) ^ 2 := by positivity
  have hsharp := sharpened_kato_coneSlice_inequality hd hlam.le u
  rw [div_mul_eq_mul_div, div_lt_iff₀' h1]
  refine lt_of_le_of_lt hsharp ?_
  nlinarith

end KatoSobolev

/-! ### 3. Sobolev embedding and strict Kato inequality for Lipschitz deformations -/

section LipschitzDeformations

variable {d : ℕ} {lam : ℝ} {L : ℝ≥0}

private lemma memLp_lipschitz_coneSlice {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    MemLp f 2 (volume.restrict (coneSliceOpens d lam)) := by
  let Kset := sliceSupport (coneProfile lam) f
  have hK_comp : IsCompact Kset := isCompact_sliceSupport hf_supp
  have hK_meas : MeasurableSet Kset := measurableSet_sliceSupport (coneProfile lam) f
  obtain ⟨f_ext, hf_ext_lip, hf_ext_eq⟩ := hf_lip.extend_real
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hf_ext_lip.continuous.continuousOn
  have hind : MemLp (Kset.indicator fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ |C|) 2
      (volume.restrict (coneSliceOpens d lam)) :=
    (memLp_indicator_const 2 hK_meas.nullMeasurableSet |C|
      (.inr hK_comp.measure_lt_top.ne)).mono_measure Measure.restrict_le_self
  have hmeas : AEStronglyMeasurable f (volume.restrict (coneSliceOpens d lam)) :=
    (hf_lip.continuousOn.mono subset_closure).aestronglyMeasurable
      (isOpen_coneSlice d lam).measurableSet
  refine hind.of_le hmeas
    ((ae_restrict_iff' (isOpen_coneSlice d lam).measurableSet).2 <| Eventually.of_forall
      fun x hx ↦ ?_)
  by_cases hxK : x ∈ Kset
  · rw [indicator_of_mem hxK, Real.norm_of_nonneg (abs_nonneg C), hf_ext_eq (subset_closure hx)]
    exact (hC x hxK).trans (le_abs_self C)
  · simp [indicator_of_notMem hxK, eq_zero_of_notMem_sliceSupport (subset_closure hx) hxK]

private lemma memLp_gradient_lipschitz_coneSlice {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    MemLp (∇ f) 2 (volume.restrict (coneSliceOpens d lam)) := by
  let Kset := sliceSupport (coneProfile lam) f
  have hK_comp : IsCompact Kset := isCompact_sliceSupport hf_supp
  have hK_meas : MeasurableSet Kset := measurableSet_sliceSupport (coneProfile lam) f
  obtain ⟨f_ext, hf_ext_lip, hf_ext_eq⟩ := hf_lip.extend_real
  have hind : MemLp (Kset.indicator fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (L : ℝ)) 2
      (volume.restrict (coneSliceOpens d lam)) :=
    (memLp_indicator_const 2 hK_meas.nullMeasurableSet (L : ℝ)
      (.inr hK_comp.measure_lt_top.ne)).mono_measure Measure.restrict_le_self
  have hmeas : AEStronglyMeasurable (∇ f) (volume.restrict (coneSliceOpens d lam)) :=
    (TauCeti.measurable_gradient f).aestronglyMeasurable
  refine hind.of_le hmeas
    ((ae_restrict_iff' (isOpen_coneSlice d lam).measurableSet).2 <| Eventually.of_forall
      fun x hx ↦ ?_)
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  by_cases hxK : x ∈ Kset
  · rw [indicator_of_mem hxK, Real.norm_of_nonneg L.coe_nonneg]
    have hev : f =ᶠ[𝓝 x] f_ext := by
      filter_upwards [(isOpen_coneSlice d lam).mem_nhds hx] with y hy
      exact hf_ext_eq (subset_closure hy)
    rw [hev.fderiv_eq]
    simpa using norm_fderiv_le_of_lipschitz ℝ hf_ext_lip (x₀ := x)
  · simp [indicator_of_notMem hxK,
      fderiv_eq_zero_of_notMem_sliceSupport (continuous_coneProfile lam) ⟨hx, hxK⟩]

/-- A compactly supported Lipschitz function `f` on `closure (coneSlice d lam)` bundled as an
element of `H¹(coneSlice d lam)` (`TauCeti.W1p volume (coneSliceOpens d lam) 2`). -/
noncomputable def ofLipschitzConeSlice {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    TauCeti.W1p volume (coneSliceOpens d lam) 2 :=
  let hf_mem := memLp_lipschitz_coneSlice hf_lip hf_supp
  let hg_mem := memLp_gradient_lipschitz_coneSlice hf_lip hf_supp
  have hloc : LocallyLipschitzOn (coneSliceOpens d lam) f :=
    fun _ _ ↦ ⟨L, coneSlice d lam, self_mem_nhdsWithin, hf_lip.mono subset_closure⟩
  have hweak : TauCeti.HasWeakFDerivOn volume (coneSliceOpens d lam) f (fderiv ℝ f) :=
    LocallyLipschitzOn.hasWeakFDerivOn_fderiv hloc
  TauCeti.W1p.mk (hf_mem.toLp f) (hg_mem.toLp (∇ f)) <| by
    refine (hweak.congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    ext v
    rw [hx, innerSL_apply_apply]
    exact inner_gradient_left.symm

/-- Almost everywhere on `coneSlice d lam`, `ofLipschitzConeSlice` has value `f`. -/
theorem value_ofLipschitzConeSlice_ae {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    TauCeti.W1p.value (ofLipschitzConeSlice hf_lip hf_supp) =ᵐ[
        volume.restrict (coneSliceOpens d lam)] f := by
  rw [ofLipschitzConeSlice, TauCeti.W1p.value_mk]
  exact (memLp_lipschitz_coneSlice hf_lip hf_supp).coeFn_toLp

/-- Almost everywhere on `coneSlice d lam`, `ofLipschitzConeSlice` has weak gradient `∇ f`. -/
theorem gradient_ofLipschitzConeSlice_ae {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    TauCeti.W1p.gradient (ofLipschitzConeSlice hf_lip hf_supp) =ᵐ[
        volume.restrict (coneSliceOpens d lam)] ∇ f := by
  rw [ofLipschitzConeSlice, TauCeti.W1p.gradient_mk]
  exact (memLp_gradient_lipschitz_coneSlice hf_lip hf_supp).coeFn_toLp

/-- The Dirichlet energy of `ofLipschitzConeSlice` equals `∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2`. -/
theorem setIntegral_norm_gradient_ofLipschitzConeSlice_sq {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient (ofLipschitzConeSlice hf_lip hf_supp) x‖ ^ 2 =
      ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [gradient_ofLipschitzConeSlice_ae hf_lip hf_supp] with x hx
  rw [hx]

/-- For `2 ≤ d`, `0 ≤ lam`, and any compactly supported Lipschitz function `f` on
`closure (coneSlice d lam)`, the weighted boundary trace function
`x' ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_boundary_of_lipschitz_coneSlice (hd : 2 ≤ d) (hlam : 0 ≤ lam)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    Integrable
      (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) volume := by
  let u := ofLipschitzConeSlice hf_lip hf_supp
  have htr := coneSliceTrace_apply_ae_of_continuousOn hlam hf_lip.continuousOn
    (value_ofLipschitzConeSlice_ae hf_lip hf_supp)
  refine (integrable_coneSliceTrace_sq_div_norm hd hlam u).congr ?_
  filter_upwards [htr] with x' hx'
  rw [hx']

/-- **Kato's inequality for compactly supported Lipschitz deformations on `coneSlice d lam`.**
For `2 ≤ d`, `0 ≤ lam`, and any compactly supported Lipschitz function `f` on
`closure (coneSlice d lam)`,
`katoTraceConst (d + 1) / (1 + lam)² * ∫_{ℝ^d} f(x', lam ‖x'‖)² / ‖x'‖ ≤ ∫_{Σ} ‖∇f‖²`. -/
theorem kato_coneSlice_of_lipschitz (hd : 2 ≤ d) (hlam : 0 ≤ lam)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    MeasureTheory.katoTraceConst (d + 1) / (1 + lam) ^ 2 *
        ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ ≤
      ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 := by
  let u := ofLipschitzConeSlice hf_lip hf_supp
  have htr := coneSliceTrace_apply_ae_of_continuousOn hlam hf_lip.continuousOn
    (value_ofLipschitzConeSlice_ae hf_lip hf_supp)
  have hint_eq : ∫ x' : EuclideanSpace ℝ (Fin d), (coneSliceTrace hlam u x') ^ 2 / ‖x'‖ =
      ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ := by
    refine integral_congr_ae ?_
    filter_upwards [htr] with x' hx'
    rw [hx']
  rw [← hint_eq, ← setIntegral_norm_gradient_ofLipschitzConeSlice_sq hf_lip hf_supp]
  exact kato_coneSlice_inequality hd hlam u

/-- Any compactly supported Lipschitz deformation `f` on `closure (coneSlice d lam)` (`0 ≤ lam`)
that is not identically zero on `closure (coneSlice d lam)` has strictly positive Dirichlet energy
`0 < ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2`. -/
theorem dirichletEnergy_pos_of_ne_zero_on_closure (hlam : 0 ≤ lam)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hne : ∃ x ∈ closure (coneSlice d lam), f x ≠ 0) :
    0 < ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 := by
  let u := ofLipschitzConeSlice hf_lip hf_supp
  rw [← setIntegral_norm_gradient_ofLipschitzConeSlice_sq hf_lip hf_supp]
  have hgrad_sq : ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 =
      ‖TauCeti.W1p.gradient u‖ ^ 2 :=
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  rw [hgrad_sq]
  by_contra hnotpos
  have hnorm_zero : ‖TauCeti.W1p.gradient u‖ = 0 := by
    have hsq0 : ‖TauCeti.W1p.gradient u‖ ^ 2 = 0 :=
      le_antisymm (not_lt.mp hnotpos) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hgrad_zero : TauCeti.W1p.gradient u = 0 := norm_eq_zero.mp hnorm_zero
  obtain ⟨c, hc_ae⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (isPreconnected_coneSlice hlam) hgrad_zero
  have hf_ae : ∀ᵐ x ∂volume.restrict (coneSliceOpens d lam), f x = c := by
    filter_upwards [value_ofLipschitzConeSlice_ae hf_lip hf_supp, hc_ae] with x h1 h2
    exact h1.symm.trans h2
  have hf_ae_unres : ∀ᵐ x ∂volume, x ∈ coneSlice d lam → f x = c :=
    (ae_restrict_iff' (isOpen_coneSlice d lam).measurableSet).mp hf_ae
  -- Outside the compact support inside the unbounded open slice, `f = 0`, forcing `c = 0`.
  have hc0 : c = 0 := by
    obtain ⟨R, hR⟩ := (isCompact_sliceSupport hf_supp).isBounded.subset_closedBall 0
    let a : ℝ := max 0 R + 1
    have ha_pos : 0 < a := by positivity
    let p : EuclideanSpace ℝ (Fin (d + 1)) := mkSlice 0 a
    have hp_slice : p ∈ coneSlice d lam := by
      rw [mem_coneSlice_iff, sliceHoriz_mkSlice, sliceVert_mkSlice, norm_zero, mul_zero]
      exact ha_pos
    have hp_not_supp : p ∉ sliceSupport (coneProfile lam) f := by
      intro hpK
      have hpB : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R := hR hpK
      rw [Metric.mem_closedBall, dist_zero_right] at hpB
      have hp_norm : ‖p‖ = a := by
        have hsq : ‖p‖ ^ 2 = a ^ 2 := by
          simpa [p] using norm_sq_mkSlice (0 : EuclideanSpace ℝ (Fin d)) a
        exact (sq_eq_sq₀ (norm_nonneg p) ha_pos.le).mp hsq
      have haR : R < a := lt_of_le_of_lt (le_max_right 0 R) (lt_add_one _)
      linarith
    let V : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      coneSlice d lam \ sliceSupport (coneProfile lam) f
    have hV_open : IsOpen V :=
      (isOpen_coneSlice d lam).sdiff (isClosed_sliceSupport (coneProfile lam) f)
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨p, hp_slice, hp_not_supp⟩
    have hV_inter_pos : 0 < volume (V ∩ {x | x ∈ coneSlice d lam → f x = c}) := by
      rwa [measure_inter_conull hf_ae_unres]
    have hV_nonempty : (V ∩ {x | x ∈ coneSlice d lam → f x = c}).Nonempty :=
      nonempty_of_measure_ne_zero hV_inter_pos.ne'
    obtain ⟨q, ⟨hq_slice, hq_not_supp⟩, hqc⟩ := hV_nonempty
    have hq0 : f q = 0 := eq_zero_of_notMem_sliceSupport (subset_closure hq_slice) hq_not_supp
    exact (hqc hq_slice).symm.trans hq0
  -- Continuity of `f` on the open slice forces `f = 0` everywhere on `coneSlice d lam`,
  -- hence on `closure (coneSlice d lam)`.
  have hf_zero_slice : ∀ x ∈ coneSlice d lam, f x = 0 := by
    intro x hx
    by_contra hfx
    have hcont_slice : ContinuousOn f (coneSlice d lam) := hf_lip.continuousOn.mono subset_closure
    have hnhds : {y | f y ≠ 0} ∈ 𝓝[coneSlice d lam] x :=
      (hcont_slice x hx).eventually_ne hfx
    rw [nhdsWithin_eq_nhds.mpr ((isOpen_coneSlice d lam).mem_nhds hx)] at hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let W := Metric.ball x ε ∩ coneSlice d lam
    have hW_open : IsOpen W := Metric.isOpen_ball.inter (isOpen_coneSlice d lam)
    have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x, Metric.mem_ball_self hε, hx⟩
    have hW_sub : W ⊆ {y | ¬(y ∈ coneSlice d lam → f y = c)} := by
      intro y ⟨hy_ball, hy_slice⟩ hyc
      exact hball hy_ball ((hyc hy_slice).trans hc0)
    have hW_null : volume W = 0 := measure_mono_null hW_sub (ae_iff.mp hf_ae_unres)
    exact hW_pos.ne' hW_null
  obtain ⟨x₀, hx₀_clos, hx₀_ne⟩ := hne
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hx₀_clos
  have hflim : Tendsto (f ∘ seq) atTop (𝓝 (f x₀)) :=
    (hf_lip.continuousOn x₀ hx₀_clos).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
        (Eventually.of_forall fun k ↦ subset_closure (hseq_mem k)))
  have hf0_lim : Tendsto (f ∘ seq) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    exact (hf_zero_slice (seq k) (hseq_mem k)).symm
  exact hx₀_ne (tendsto_nhds_unique hflim hf0_lim)

/-- **Strict Kato inequality for nonzero compactly supported Lipschitz deformations.**
When `2 ≤ d`, `0 < lam`, and `f` is a compactly supported Lipschitz function on
`closure (coneSlice d lam)` that does not vanish identically on `closure (coneSlice d lam)`,
`katoTraceConst (d + 1) / (1 + lam)² * ∫_{ℝ^d} f(x', lam ‖x'‖)² / ‖x'‖ < ∫_{Σ} ‖∇f‖²`. -/
theorem strict_kato_coneSlice_of_lipschitz (hd : 2 ≤ d) (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hne : ∃ x ∈ closure (coneSlice d lam), f x ≠ 0) :
    MeasureTheory.katoTraceConst (d + 1) / (1 + lam) ^ 2 *
        ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ <
      ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 := by
  let u := ofLipschitzConeSlice hf_lip hf_supp
  have htr := coneSliceTrace_apply_ae_of_continuousOn hlam.le hf_lip.continuousOn
    (value_ofLipschitzConeSlice_ae hf_lip hf_supp)
  have hint_eq : ∫ x' : EuclideanSpace ℝ (Fin d), (coneSliceTrace hlam.le u x') ^ 2 / ‖x'‖ =
      ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ := by
    refine integral_congr_ae ?_
    filter_upwards [htr] with x' hx'
    rw [hx']
  have hgrad_pos : 0 < ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    rw [setIntegral_norm_gradient_ofLipschitzConeSlice_sq hf_lip hf_supp]
    exact dirichletEnergy_pos_of_ne_zero_on_closure hlam.le hf_lip hf_supp hne
  rw [← hint_eq, ← setIntegral_norm_gradient_ofLipschitzConeSlice_sq hf_lip hf_supp]
  exact strict_kato_coneSlice_inequality hd hlam u hgrad_pos

end LipschitzDeformations

/-! ### 4. Threshold aperture parameter `λ*(n)` -/

section ApertureThreshold

private lemma strictMonoOn_mul_one_add_sq :
    StrictMonoOn (fun lam : ℝ ↦ lam * (1 + lam) ^ 2) (Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  have h1 : (1 + a) ^ 2 < (1 + b) ^ 2 := by nlinarith
  have h2 : a * (1 + a) ^ 2 ≤ a * (1 + b) ^ 2 := mul_le_mul_of_nonneg_left h1.le ha
  have h3 : a * (1 + b) ^ 2 < b * (1 + b) ^ 2 :=
    mul_lt_mul_of_pos_right hab (by positivity)
  exact lt_of_le_of_lt h2 h3

private lemma exists_pos_mul_one_add_sq_eq_katoTraceConst {n : ℕ} (hn : 3 ≤ n) :
    ∃ lam : ℝ, 0 < lam ∧ lam * (1 + lam) ^ 2 = MeasureTheory.katoTraceConst n := by
  set K := MeasureTheory.katoTraceConst n
  have hK : 0 < K := MeasureTheory.katoTraceConst_pos hn
  set P : ℝ → ℝ := fun lam ↦ lam * (1 + lam) ^ 2
  have hP_cont : Continuous P := by fun_prop
  let M : ℝ := max 1 K
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
  have hPM : K ≤ P M := by
    have hM1 : 1 ≤ M := le_max_left 1 K
    have hMK : K ≤ M := le_max_right 1 K
    have hsq : 1 ≤ (1 + M) ^ 2 := by nlinarith
    dsimp [P]
    nlinarith
  have hmem : K ∈ Icc (P 0) (P M) := ⟨by simpa [P] using hK.le, hPM⟩
  obtain ⟨lam, ⟨hlam0, _⟩, hPlam⟩ :=
    intermediate_value_Icc hM_pos.le hP_cont.continuousOn hmem
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    simp only [P, zero_mul] at hPlam
    exact hK.ne hPlam
  exact ⟨lam, lt_of_le_of_ne hlam0 hlam_ne.symm, hPlam⟩

/-- Threshold aperture parameter `λ*(n)` (`3 ≤ n`), defined as the supremum of nonnegative
apertures `lam ≥ 0` satisfying `lam * (1 + lam) ^ 2 ≤ MeasureTheory.katoTraceConst n`. -/
noncomputable def apertureThreshold (n : ℕ) : ℝ :=
  sSup {lam : ℝ | 0 ≤ lam ∧ lam * (1 + lam) ^ 2 ≤ MeasureTheory.katoTraceConst n}

/-- Definitional equation for `apertureThreshold`. -/
theorem apertureThreshold_def (n : ℕ) :
    apertureThreshold n =
      sSup {lam : ℝ | 0 ≤ lam ∧ lam * (1 + lam) ^ 2 ≤ MeasureTheory.katoTraceConst n} := by
  rw [apertureThreshold]

private lemma sublevel_eq_Icc_of_root {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr_eq : r * (1 + r) ^ 2 = MeasureTheory.katoTraceConst n) :
    {lam : ℝ | 0 ≤ lam ∧ lam * (1 + lam) ^ 2 ≤ MeasureTheory.katoTraceConst n} = Icc 0 r := by
  ext lam
  simp only [mem_ofPred_eq, mem_Icc, ← hr_eq]
  refine ⟨fun ⟨h0, hle⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hle⟩ ↦ ⟨h0, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    exact (strictMonoOn_mul_one_add_sq hr0 h0 hlt).not_ge hle
  · exact strictMonoOn_mul_one_add_sq.monotoneOn h0 hr0 hle

/-- For `3 ≤ n`, the threshold aperture parameter `apertureThreshold n` is strictly positive. -/
theorem apertureThreshold_pos {n : ℕ} (hn : 3 ≤ n) : 0 < apertureThreshold n := by
  obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_mul_one_add_sq_eq_katoTraceConst hn
  rw [apertureThreshold_def, sublevel_eq_Icc_of_root hr_pos.le hr_eq, csSup_Icc hr_pos.le]
  exact hr_pos

/-- For `3 ≤ n`, `apertureThreshold n` satisfies the defining cubic equation
`apertureThreshold n * (1 + apertureThreshold n) ^ 2 = MeasureTheory.katoTraceConst n`. -/
theorem apertureThreshold_spec {n : ℕ} (hn : 3 ≤ n) :
    apertureThreshold n * (1 + apertureThreshold n) ^ 2 = MeasureTheory.katoTraceConst n := by
  obtain ⟨r, hr_pos, hr_eq⟩ := exists_pos_mul_one_add_sq_eq_katoTraceConst hn
  rw [apertureThreshold_def, sublevel_eq_Icc_of_root hr_pos.le hr_eq, csSup_Icc hr_pos.le]
  exact hr_eq

/-- For `3 ≤ n`, any `lam ≥ 0` satisfying
`lam * (1 + lam) ^ 2 = MeasureTheory.katoTraceConst n` equals
`apertureThreshold n`. -/
theorem apertureThreshold_unique {n : ℕ} (hn : 3 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (heq : lam * (1 + lam) ^ 2 = MeasureTheory.katoTraceConst n) :
    lam = apertureThreshold n := by
  refine strictMonoOn_mul_one_add_sq.injOn hlam (apertureThreshold_pos hn).le ?_
  exact heq.trans (apertureThreshold_spec hn).symm

/-- For `3 ≤ n`, `apertureThreshold n` is the unique positive root of
`lam * (1 + lam) ^ 2 = MeasureTheory.katoTraceConst n`. -/
theorem existsUnique_apertureThreshold {n : ℕ} (hn : 3 ≤ n) :
    ∃! lam : ℝ, 0 < lam ∧ lam * (1 + lam) ^ 2 = MeasureTheory.katoTraceConst n := by
  refine ⟨apertureThreshold n, ⟨apertureThreshold_pos hn, apertureThreshold_spec hn⟩, ?_⟩
  rintro lam ⟨hlam_pos, heq⟩
  exact apertureThreshold_unique hn hlam_pos.le heq

/-- Characterization of the aperture stability condition: for
`3 ≤ n` and `0 ≤ lam`, `lam ≤ MeasureTheory.katoTraceConst n / (1 + lam) ^ 2` holds if and only if
`lam ≤ apertureThreshold n`. -/
theorem le_katoTraceConst_div_iff_le_apertureThreshold {n : ℕ} (hn : 3 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    lam ≤ MeasureTheory.katoTraceConst n / (1 + lam) ^ 2 ↔ lam ≤ apertureThreshold n := by
  have h1 : 0 < (1 + lam) ^ 2 := by positivity
  rw [le_div_iff₀ h1, ← apertureThreshold_spec hn]
  have hstar_nn : 0 ≤ apertureThreshold n := (apertureThreshold_pos hn).le
  refine ⟨fun hle ↦ ?_, fun hle ↦ strictMonoOn_mul_one_add_sq.monotoneOn hlam hstar_nn hle⟩
  by_contra hlt
  push Not at hlt
  exact (strictMonoOn_mul_one_add_sq hstar_nn hlam hlt).not_ge hle

/-- Strict aperture stability condition: for `3 ≤ n` and `0 ≤ lam`,
`lam < MeasureTheory.katoTraceConst n / (1 + lam) ^ 2` holds if and only if
`lam < apertureThreshold n`. -/
theorem lt_katoTraceConst_div_iff_lt_apertureThreshold {n : ℕ} (hn : 3 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    lam < MeasureTheory.katoTraceConst n / (1 + lam) ^ 2 ↔ lam < apertureThreshold n := by
  have h1 : 0 < (1 + lam) ^ 2 := by positivity
  rw [lt_div_iff₀ h1, ← apertureThreshold_spec hn]
  have hstar_nn : 0 ≤ apertureThreshold n := (apertureThreshold_pos hn).le
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ strictMonoOn_mul_one_add_sq hlam hstar_nn hlt⟩
  by_contra hge
  push Not at hge
  exact (strictMonoOn_mul_one_add_sq.monotoneOn hstar_nn hlam hge).not_gt hlt

/-- Explicit lower bound at slice dimension `n = 4` (`katoTraceConst 4 = 2 / π`):
`(1 / 4 : ℝ) < apertureThreshold 4`. -/
theorem one_fourth_lt_apertureThreshold_four : (1 / 4 : ℝ) < apertureThreshold 4 := by
  rw [← lt_katoTraceConst_div_iff_lt_apertureThreshold (by norm_num) (by positivity),
    MeasureTheory.katoTraceConst_four]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hhalf_lt : (1 / 2 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) hpi_pos]
    linarith
  have hquarter : (1 / 4 : ℝ) * (1 + 1 / 4) ^ 2 < 1 / 2 := by norm_num
  rw [lt_div_iff₀ (by positivity)]
  exact hquarter.trans hhalf_lt

end ApertureThreshold

/-! ### 5. Functional stability inequalities and concrete `n = 4` witness -/

section StabilityTheorems

/-- **Functional stability inequality on `H¹(coneSlice d lam)`** for `2 ≤ d` (`n = d + 1 ≥ 3`)
and `0 < lam ≤ apertureThreshold (d + 1)`. -/
theorem coneSlice_stability_inequality_w1p {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1))
    (u : TauCeti.W1p volume (coneSliceOpens d lam) 2) :
    lam * ∫ x' : EuclideanSpace ℝ (Fin d), (coneSliceTrace hlam_pos.le u x') ^ 2 / ‖x'‖ ≤
      ∫ x in coneSlice d lam, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have hbd_nn : 0 ≤ ∫ x' : EuclideanSpace ℝ (Fin d),
      (coneSliceTrace hlam_pos.le u x') ^ 2 / ‖x'‖ :=
    integral_nonneg fun x' ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)
  have hlam_kato : lam ≤ MeasureTheory.katoTraceConst (d + 1) / (1 + lam) ^ 2 :=
    (le_katoTraceConst_div_iff_le_apertureThreshold (by omega) hlam_pos.le).2 hlam_le
  exact (mul_le_mul_of_nonneg_right hlam_kato hbd_nn).trans
    (kato_coneSlice_inequality hd hlam_pos.le u)

/-- **Functional stability inequality for Lipschitz deformations** when
`2 ≤ d` (`n = d + 1 ≥ 3`) and `0 < lam ≤ apertureThreshold (d + 1)`. -/
theorem coneSlice_functional_stability {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    lam * ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ ≤
      ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 := by
  have hbd_nn : 0 ≤ ∫ x' : EuclideanSpace ℝ (Fin d),
      f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ :=
    integral_nonneg fun x' ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)
  have hlam_kato : lam ≤ MeasureTheory.katoTraceConst (d + 1) / (1 + lam) ^ 2 :=
    (le_katoTraceConst_div_iff_le_apertureThreshold (by omega) hlam_pos.le).2 hlam_le
  exact (mul_le_mul_of_nonneg_right hlam_kato hbd_nn).trans
    (kato_coneSlice_of_lipschitz hd hlam_pos.le hf_lip hf_supp)

/-- **Strict functional stability inequality** for nonzero compactly supported Lipschitz
deformations throughout `0 < lam ≤ apertureThreshold (d + 1)` (`2 ≤ d`), including at the
critical endpoint `lam = apertureThreshold (d + 1)`. -/
theorem strict_coneSlice_functional_stability {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hne : ∃ x ∈ closure (coneSlice d lam), f x ≠ 0) :
    lam * ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ <
      ∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2 := by
  have hbd_nn : 0 ≤ ∫ x' : EuclideanSpace ℝ (Fin d),
      f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ :=
    integral_nonneg fun x' ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)
  have hlam_kato : lam ≤ MeasureTheory.katoTraceConst (d + 1) / (1 + lam) ^ 2 :=
    (le_katoTraceConst_div_iff_le_apertureThreshold (by omega) hlam_pos.le).2 hlam_le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlam_kato hbd_nn)
    (strict_kato_coneSlice_of_lipschitz hd hlam_pos hf_lip hf_supp hne)

/-- Nonnegativity of the quadratic second-variation functional
`(1 / 2) * (∫_{Σ} ‖∇f‖² - lam * ∫_{ℝ^d} f(x', lam ‖x'‖)² / ‖x'‖)` for `2 ≤ d`,
`0 < lam ≤ apertureThreshold (d + 1)`, and every compactly supported Lipschitz deformation `f`
on `closure (coneSlice d lam)`. -/
theorem coneSlice_quadratic_variation_nonneg {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    0 ≤ (1 / 2 : ℝ) *
      ((∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2) -
        lam * ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) := by
  have h := coneSlice_functional_stability hd hlam_pos hlam_le hf_lip hf_supp
  linarith

/-- Strict positivity of the quadratic second-variation functional
`(1 / 2) * (∫_{Σ} ‖∇f‖² - lam * ∫_{ℝ^d} f(x', lam ‖x'‖)² / ‖x'‖)` for `2 ≤ d`,
`0 < lam ≤ apertureThreshold (d + 1)`, and every compactly supported Lipschitz deformation `f`
that is not identically zero on `closure (coneSlice d lam)`. -/
theorem coneSlice_quadratic_variation_pos {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hne : ∃ x ∈ closure (coneSlice d lam), f x ≠ 0) :
    0 < (1 / 2 : ℝ) *
      ((∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2) -
        lam * ∫ x' : EuclideanSpace ℝ (Fin d), f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) := by
  have h := strict_coneSlice_functional_stability hd hlam_pos hlam_le hf_lip hf_supp hne
  linarith

/-- Concrete non-vacuous active witness at slice dimension `n = 4` (`d = 3`, ambient circular
cone `Ω_{1/4} ⊂ ℝ^5`): `0 < (1 / 4 : ℝ) < apertureThreshold 4`, and the radial tent deformation
`f(x) = max 0 (2 - ‖x‖)` is `1`-Lipschitz and compactly supported on
`closure (coneSlice 3 (1 / 4))`, has strictly positive weighted boundary trace integral on
`EuclideanSpace ℝ (Fin 3)`, and satisfies the strict functional stability inequality. -/
theorem exists_coneSlice_strict_stability_witness :
    (0 : ℝ) < 1 / 4 ∧
      (1 / 4 : ℝ) ≤ apertureThreshold 4 ∧
      ∃ f : EuclideanSpace ℝ (Fin 4) → ℝ,
        LipschitzOnWith 1 f (closure (coneSlice 3 (1 / 4))) ∧
        HasCompactSupport (fun x : closure (coneSlice 3 (1 / 4)) ↦ f x) ∧
        0 < (∫ x' : EuclideanSpace ℝ (Fin 3),
          f (mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)) ^ 2 / ‖x'‖) ∧
        (1 / 4 : ℝ) *
          (∫ x' : EuclideanSpace ℝ (Fin 3),
            f (mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)) ^ 2 / ‖x'‖) <
          ∫ x in coneSlice 3 (1 / 4), ‖∇ f x‖ ^ 2 := by
  have hpos : (0 : ℝ) < 1 / 4 := by norm_num
  have hle : (1 / 4 : ℝ) ≤ apertureThreshold 4 := one_fourth_lt_apertureThreshold_four.le
  refine ⟨hpos, hle, ?_⟩
  let f : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ max 0 (2 - ‖x‖)
  have hf_lip_glob : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [f, Real.dist_eq, NNReal.coe_one, one_mul]
    calc |max 0 (2 - ‖x‖) - max 0 (2 - ‖y‖)|
        ≤ max |0 - 0| |(2 - ‖x‖) - (2 - ‖y‖)| := abs_max_sub_max_le_max 0 (2 - ‖x‖) 0 (2 - ‖y‖)
      _ = |‖y‖ - ‖x‖| := by
          rw [sub_self, abs_zero, show (2 - ‖x‖) - (2 - ‖y‖) = ‖y‖ - ‖x‖ by ring,
            max_eq_right (abs_nonneg _)]
      _ = |‖x‖ - ‖y‖| := abs_sub_comm _ _
      _ ≤ dist x y := abs_norm_sub_norm_le x y
  have hf_lip : LipschitzOnWith 1 f (closure (coneSlice 3 (1 / 4))) :=
    hf_lip_glob.lipschitzOnWith
  have hf_supp_glob : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hx (max_eq_left (by linarith))
  have hf_supp : HasCompactSupport (fun x : closure (coneSlice 3 (1 / 4)) ↦ f x) :=
    hf_supp_glob.comp_isClosedEmbedding isClosed_closure.isClosedEmbedding_subtypeVal
  have h0_clos : (0 : EuclideanSpace ℝ (Fin 4)) ∈ closure (coneSlice 3 (1 / 4)) := by
    rw [closure_coneSlice_eq]
    simp
  have hf0_ne : f 0 ≠ 0 := by
    simp [f]
  have hbd_int := integrable_boundary_of_lipschitz_coneSlice (d := 3) (by norm_num) hpos.le
    hf_lip hf_supp
  have hbd_pos : 0 < ∫ x' : EuclideanSpace ℝ (Fin 3),
      f (mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)) ^ 2 / ‖x'‖ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x' ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)) hbd_int]
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}
    have hS_sub : S ⊆ Function.support
        (fun x' : EuclideanSpace ℝ (Fin 3) ↦
          f (mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)) ^ 2 / ‖x'‖) := by
      intro x' ⟨hx1, hx0⟩
      rw [Metric.mem_ball, dist_zero_right] at hx1
      rw [mem_singleton_iff] at hx0
      have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx0
      have hnorm_lt : ‖mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)‖ < 2 := by
        have hsq : ‖mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)‖ ^ 2 < 2 ^ 2 := by
          rw [norm_sq_mkSlice]
          nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hf_pos : 0 < f (mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)) := by
        dsimp [f]
        exact lt_max_of_lt_right (by linarith)
      rw [Function.mem_support]
      exact (div_pos (sq_pos_of_pos hf_pos) hx'_pos).ne'
    have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hS_meas : volume S = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      measure_sdiff_null (measure_singleton 0)
    exact (hS_meas ▸ hball_pos).trans_le (measure_mono hS_sub)
  refine ⟨f, hf_lip, hf_supp, hbd_pos,
    strict_coneSlice_functional_stability (by norm_num) hpos hle hf_lip hf_supp
      ⟨0, h0_clos, hf0_ne⟩⟩

/-- **Lower-right second variation formula in slice
dimensions `n ≥ 3` (`2 ≤ d`).** For `2 ≤ d`, `0 < lam`, and every compactly supported Lipschitz
deformation `f` on `closure (coneSlice d lam)`, the weighted boundary trace quotient is
automatically integrable by Kato's inequality and
`\lowDs 𝒜[f](0⁺) = (1 / 2) * (∫_Σ ‖∇ f‖² - lam * ∫_{ℝ^d} f(x', lam ‖x'‖)² / ‖x'‖)`. -/
theorem lowerRightDeriv_squaredArea_cone_eq {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    lowerRightDeriv (squaredArea (coneProfile lam) f) =
      (((1 / 2 : ℝ) *
        ((∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2) -
          lam * ∫ x' : EuclideanSpace ℝ (Fin d),
            f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖) : ℝ) : EReal) :=
  lowerRightDeriv_squaredArea_cone_eq_of_integrable (by omega) hlam hf_lip hf_supp
    (integrable_boundary_of_lipschitz_coneSlice hd hlam.le hf_lip hf_supp)

/-- **Vanishing of the first lower-right variation `\lowD A[f](0⁺) = 0` (`2 ≤ d`, `0 < lam`).**
For `2 ≤ d` (`n = d + 1 ≥ 3`), `0 < lam`, and every compactly supported Lipschitz deformation `f`
on `closure (coneSlice d lam)`, `lowerRightDeriv (deformedArea (coneProfile lam) f) = 0`. -/
theorem lowerRightDeriv_deformedArea_cone_eq_zero {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    lowerRightDeriv (deformedArea (coneProfile lam) f) = 0 :=
  lowerRightDeriv_deformedArea_cone_eq_zero_of_integrable (by omega) hlam hf_lip hf_supp
    (integrable_boundary_of_lipschitz_coneSlice hd hlam.le hf_lip hf_supp)

/-- **Explicit lower-right second variation `\lowDd A[f](0⁺)` (`2 ≤ d`, `0 < lam`).**
For `2 ≤ d` (`n = d + 1 ≥ 3`), `0 < lam`, and every compactly supported Lipschitz deformation `f`
on `closure (coneSlice d lam)`,
`\lowDd A[f](0⁺) = ∫_Σ ‖∇ f‖² - lam * ∫_{ℝ^d} f(x', lam ‖x'‖)² / ‖x'‖`. -/
theorem lowerRightSecondDeriv_deformedArea_cone_eq {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    lowerRightSecondDeriv (deformedArea (coneProfile lam) f) =
      (((∫ x in coneSlice d lam, ‖∇ f x‖ ^ 2) -
        lam * ∫ x' : EuclideanSpace ℝ (Fin d),
          f (mkSlice x' (lam * ‖x'‖)) ^ 2 / ‖x'‖ : ℝ) : EReal) :=
  lowerRightSecondDeriv_deformedArea_cone_eq_of_integrable (by omega) hlam hf_lip hf_supp
    (integrable_boundary_of_lipschitz_coneSlice hd hlam.le hf_lip hf_supp)

/-- **Nonnegative second variation in circular cones.**
For `2 ≤ d` (`n = d + 1 ≥ 3`), `0 < lam ≤ apertureThreshold (d + 1)`, and every compactly
supported Lipschitz deformation `f` on `closure (coneSlice d lam)`,
`(0 : EReal) ≤ lowerRightDeriv (squaredArea (coneProfile lam) f)`. -/
theorem lowerRightDeriv_squaredArea_cone_nonneg {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    (0 : EReal) ≤ lowerRightDeriv (squaredArea (coneProfile lam) f) := by
  rw [lowerRightDeriv_squaredArea_cone_eq hd hlam_pos hf_lip hf_supp,
    show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
  exact coneSlice_quadratic_variation_nonneg hd hlam_pos hlam_le hf_lip hf_supp

/-- **Strict stability in circular cones.**
For `2 ≤ d` (`n = d + 1 ≥ 3`), `0 < lam ≤ apertureThreshold (d + 1)`, and every compactly
supported Lipschitz deformation `f` on `closure (coneSlice d lam)` that is not identically zero on
`closure (coneSlice d lam)`, `(0 : EReal) < lowerRightDeriv (squaredArea (coneProfile lam) f)`. -/
theorem lowerRightDeriv_squaredArea_cone_pos {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hne : ∃ x ∈ closure (coneSlice d lam), f x ≠ 0) :
    (0 : EReal) < lowerRightDeriv (squaredArea (coneProfile lam) f) := by
  rw [lowerRightDeriv_squaredArea_cone_eq hd hlam_pos hf_lip hf_supp,
    show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
  exact coneSlice_quadratic_variation_pos hd hlam_pos hlam_le hf_lip hf_supp hne

/-- Nonnegativity of the lower-right second variation of deformed area
`(0 : EReal) ≤ lowerRightSecondDeriv (deformedArea (coneProfile lam) f)` for `2 ≤ d` and
`0 < lam ≤ apertureThreshold (d + 1)`. -/
theorem lowerRightSecondDeriv_deformedArea_cone_nonneg {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x)) :
    (0 : EReal) ≤ lowerRightSecondDeriv (deformedArea (coneProfile lam) f) := by
  rw [lowerRightSecondDeriv_deformedArea_eq_two_mul_lowerRightDeriv_squaredArea]
  exact EReal.mul_nonneg (by norm_num)
    (lowerRightDeriv_squaredArea_cone_nonneg hd hlam_pos hlam_le hf_lip hf_supp)

/-- Strict positivity of the lower-right second variation of deformed area
`(0 : EReal) < lowerRightSecondDeriv (deformedArea (coneProfile lam) f)` for `2 ≤ d`,
`0 < lam ≤ apertureThreshold (d + 1)`, and every nonzero compactly supported Lipschitz
deformation `f` on `closure (coneSlice d lam)`. -/
theorem lowerRightSecondDeriv_deformedArea_cone_pos {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ apertureThreshold (d + 1)) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    (hf_supp : HasCompactSupport (fun x : closure (coneSlice d lam) ↦ f x))
    (hne : ∃ x ∈ closure (coneSlice d lam), f x ≠ 0) :
    (0 : EReal) < lowerRightSecondDeriv (deformedArea (coneProfile lam) f) := by
  rw [lowerRightSecondDeriv_deformedArea_cone_eq hd hlam_pos hf_lip hf_supp,
    show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
  have := coneSlice_quadratic_variation_pos hd hlam_pos hlam_le hf_lip hf_supp hne
  linarith

/-- Concrete non-vacuous active area-variation stability witness at slice dimension `n = 4`
(`d = 3`, `lam = 1 / 4 < apertureThreshold 4`): there exists a `1`-Lipschitz compactly supported
deformation `f` on `closure (coneSlice 3 (1 / 4))` with non-vanishing boundary trace such that
`lowerRightDeriv (deformedArea (coneProfile (1 / 4)) f) = 0`,
`(0 : EReal) < lowerRightDeriv (squaredArea (coneProfile (1 / 4)) f)`, and
`(0 : EReal) < lowerRightSecondDeriv (deformedArea (coneProfile (1 / 4)) f)`. -/
theorem exists_coneSlice_strict_area_stability_witness :
    (0 : ℝ) < 1 / 4 ∧
      (1 / 4 : ℝ) ≤ apertureThreshold 4 ∧
      ∃ f : EuclideanSpace ℝ (Fin 4) → ℝ,
        LipschitzOnWith 1 f (closure (coneSlice 3 (1 / 4))) ∧
        HasCompactSupport (fun x : closure (coneSlice 3 (1 / 4)) ↦ f x) ∧
        0 < (∫ x' : EuclideanSpace ℝ (Fin 3),
          f (mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)) ^ 2 / ‖x'‖) ∧
        lowerRightDeriv (deformedArea (coneProfile (1 / 4)) f) = 0 ∧
        (0 : EReal) < lowerRightDeriv (squaredArea (coneProfile (1 / 4)) f) ∧
        (0 : EReal) < lowerRightSecondDeriv (deformedArea (coneProfile (1 / 4)) f) := by
  obtain ⟨hpos, hle, f, hf_lip, hf_supp, hbd_pos, hstrict⟩ :=
    exists_coneSlice_strict_stability_witness
  have hne : ∃ x ∈ closure (coneSlice 3 (1 / 4)), f x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbd0 : ∫ x' : EuclideanSpace ℝ (Fin 3),
        f (mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)) ^ 2 / ‖x'‖ = 0 := by
      have hzero : (fun x' : EuclideanSpace ℝ (Fin 3) ↦
          f (mkSlice x' ((1 / 4 : ℝ) * ‖x'‖)) ^ 2 / ‖x'‖) = 0 := by
        ext x'
        have hmem : mkSlice x' ((1 / 4 : ℝ) * ‖x'‖) ∈ closure (coneSlice 3 (1 / 4)) := by
          rw [closure_coneSlice_eq]; simp
        simp only [Pi.zero_apply]
        rw [hall _ hmem]
        simp
      rw [hzero]
      simp
    linarith
  exact ⟨hpos, hle, f, hf_lip, hf_supp, hbd_pos,
    lowerRightDeriv_deformedArea_cone_eq_zero (by norm_num) hpos hf_lip hf_supp,
    lowerRightDeriv_squaredArea_cone_pos (by norm_num) hpos hle hf_lip hf_supp hne,
    lowerRightSecondDeriv_deformedArea_cone_pos (by norm_num) hpos hle hf_lip hf_supp hne⟩

end StabilityTheorems

end Papers.arxiv_2502_21205

end
