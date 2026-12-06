module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03069.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuous Radon and Backprojection Operators on $L^2$ Spaces

This module defines the canonical $L^2$ Hilbert spaces on the planar image domain and on the
full-angle, limited-angle, and sparse-angle sinogram domains, constructs the continuous Radon and
backprojection operators as bounded linear maps, and proves their Hilbert-space adjointness and
basic consistency identities.

All results in this module are proved under standard Lean axioms.

## Main declarations

- **$L^2$ spaces and plane extension**: `ImageL2`, `LimitedSinogramL2`, `SinogramL2`,
  `SparseSinogramL2`, `liftToPlane`.
- **Bounded linear operators**: `limitedRadonCLM`, `radonCLM`, `limitedBackprojectionCLM`,
  `backprojectionCLM`, `sparseRadonCLM`, `sparseBackprojectionCLM`.
- **Adjointness and consistency**: `inner_limitedRadonCLM_eq`, `adjoint_limitedRadonCLM`,
  `inner_radonCLM_eq`, `adjoint_radonCLM`, `inner_sparseRadonCLM_eq`, `adjoint_sparseRadonCLM`,
  `integral_radonFn_eq_setIntegral_spatialDomain`, `backprojectionFn_const_one`.

## Source correspondence

From `balanced_resolutions.tex`:
- `\label{section_Radon_notation}`, `\label{equ_def_radon_transform}`,
  `\label{equ_def_backprojection}`: $L^2$ spaces, continuous Radon transform, backprojection,
  continuity, and Hilbert-space adjointness.
- `\label{Cor_limited_angle}` and `\label{thm_convergence_sparse_angle}`: limited-angle and
  sparse-angle $L^2$ spaces, operators, and adjointness.
- `\label{section_proofs}` and `\label{section_numerics}`: zero-order angular integral consistency
  and constant-sinogram backprojection identity.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section L2Spaces

/-- Canonical $L^2(\Omega)$ Hilbert space on the open unit disk $\Omega = B(0, 1)$. -/
abbrev ImageL2 : Type := Lp ℝ 2 (volume.restrict radonSpatialDomain)
/-- Canonical limited-angle sinogram Hilbert space $L^2([a, b) \times (-1, 1))$. -/
abbrev LimitedSinogramL2 (a b : ℝ) : Type :=
  Lp ℝ 2 (volume.restrict (limitedSinogramDomain a b))
/-- Canonical full-angle sinogram Hilbert space $L^2([0, \pi) \times (-1, 1))$. -/
abbrev SinogramL2 : Type := LimitedSinogramL2 0 Real.pi
/-- Canonical sparse-angle sinogram Hilbert space $L^2(\mathcal{S}_{\mathbb{F}})$. -/
abbrev SparseSinogramL2 (F : SparseAngleSet) : Type := Lp ℝ 2 (sparseSinogramMeasure F)

/-- Restricted Lebesgue measure on `radonSpatialDomain` is finite. -/
instance instIsFiniteMeasureRestrictRadonSpatialDomain :
    IsFiniteMeasure (volume.restrict radonSpatialDomain) :=
  ⟨by rw [Measure.restrict_apply_univ, radonSpatialDomain_def]; exact measure_ball_lt_top⟩

/-- Restricted Lebesgue measure on `limitedSinogramDomain a b` is finite. -/
instance instIsFiniteMeasureRestrictLimitedSinogramDomain (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (limitedSinogramDomain a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, limitedSinogramDomain_def, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-- Squared norm in `Lp ℝ 2 μ` equals the integral of the squared function. -/
theorem norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])

/-- Squared norm of `MemLp.toLp` in `Lp ℝ 2 μ` equals the integral of the squared function. -/
theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    (hh : MemLp h 2 μ) : ‖hh.toLp h‖ ^ 2 = ∫ x, (h x) ^ 2 ∂μ := by
  rw [norm_sq_eq_integral_sq]
  exact integral_congr_ae (hh.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Zero-extension of an element of `ImageL2` to $\mathbb{R}^2$. -/
noncomputable def liftToPlane (f : ImageL2) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  Set.indicator radonSpatialDomain f
/-- Definitional unfolding of `liftToPlane`. -/
lemma liftToPlane_def (f : ImageL2) : liftToPlane f = Set.indicator radonSpatialDomain f := by rfl
/-- Pointwise evaluation of `liftToPlane`. -/
@[simp, grind =] theorem liftToPlane_apply (f : ImageL2) (x : EuclideanSpace ℝ (Fin 2)) :
    liftToPlane f x = Set.indicator radonSpatialDomain f x := by rfl

/-- `liftToPlane f` vanishes outside `radonSpatialDomain`. -/
theorem liftToPlane_of_notMem (f : ImageL2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ radonSpatialDomain) : liftToPlane f x = 0 := by
  rw [liftToPlane_apply, Set.indicator_of_notMem hx]

/-- `liftToPlane f` belongs to $L^2(\mathbb{R}^2)$. -/
theorem memLp_liftToPlane (f : ImageL2) : MemLp (liftToPlane f) 2 volume := by
  rw [liftToPlane_def, memLp_indicator_iff_restrict
    measurableSet_radonSpatialDomain.nullMeasurableSet]
  exact Lp.memLp f

/-- `liftToPlane f` is Lebesgue integrable on $\mathbb{R}^2$. -/
theorem integrable_liftToPlane (f : ImageL2) : Integrable (liftToPlane f) volume := by
  rw [liftToPlane_def, integrable_indicator_iff measurableSet_radonSpatialDomain]
  exact (Lp.memLp f).integrable one_le_two

/-- The squared $L^2(\mathbb{R}^2)$ integral of `liftToPlane f` equals `‖f‖ ^ 2`. -/
theorem norm_liftToPlane_sq (f : ImageL2) : ∫ x, (liftToPlane f x) ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_integral_sq f, ← integral_indicator measurableSet_radonSpatialDomain]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ radonSpatialDomain <;> simp [liftToPlane_apply, hx]

/-- Almost-everywhere congruence for `liftToPlane`. -/
theorem liftToPlane_congr_ae (f : ImageL2) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : (f : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict radonSpatialDomain] g) :
    liftToPlane f =ᵐ[volume] Set.indicator radonSpatialDomain g :=
  (ae_eq_restrict_iff_indicator_ae_eq measurableSet_radonSpatialDomain).mp hg

end L2Spaces

section SliceEstimatesAndContinuousOperators

private lemma continuous_radonDir : Continuous radonDir := by
  rw [show radonDir = fun φ ↦ (unitCircleMap φ).1 from funext radonDir_def]
  exact continuous_subtype_val.comp continuous_unitCircleMap

private lemma continuous_radonPerp : Continuous radonPerp := by
  rw [show radonPerp = fun φ ↦ perpUnit2 (radonDir φ) from funext radonPerp_def]
  exact continuous_perpUnit2.comp continuous_radonDir

private lemma planarFrameEquiv_unitCircleMap_apply (φ : ℝ) (p : ℝ × ℝ) :
    planarFrameEquiv (unitCircleMap φ) p = p.1 • radonDir φ + p.2 • radonPerp φ := by
  rw [radonDir_def, radonPerp_def, radonDir_def]; rfl

private lemma inner_planarFrameEquiv_radonDir (φ : ℝ) (p : ℝ × ℝ) :
    ⟪planarFrameEquiv (unitCircleMap φ) p, radonDir φ⟫_ℝ = p.1 := by
  rw [planarFrameEquiv_unitCircleMap_apply, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_radonDir,
    one_pow, mul_one, inner_radonPerp_radonDir, mul_zero, add_zero]

private lemma mem_Ioo_of_radonLineParam_mem {φ s t : ℝ}
    (h : s • radonDir φ + t • radonPerp φ ∈ radonSpatialDomain) :
    s ∈ Set.Ioo (-1 : ℝ) 1 ∧ t ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [mem_radonSpatialDomain_iff, ← sq_lt_one_iff₀ (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right] at h
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_radonDir, norm_radonPerp, inner_radonDir_radonPerp, inner_radonPerp_radonDir] at h
  have hs : |s| < 1 := (sq_lt_one_iff₀ (abs_nonneg s)).mp (by rw [sq_abs]; nlinarith [sq_nonneg t])
  have ht : |t| < 1 := (sq_lt_one_iff₀ (abs_nonneg t)).mp (by rw [sq_abs]; nlinarith [sq_nonneg s])
  exact ⟨abs_lt.mp hs, abs_lt.mp ht⟩

private lemma inner_radonDir_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ radonSpatialDomain) (φ : ℝ) : ⟪x, radonDir φ⟫_ℝ ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [mem_radonSpatialDomain_iff] at hx
  exact abs_lt.mp ((abs_real_inner_le_norm x (radonDir φ)).trans_lt (by simpa using hx))

private lemma radonFn_eq_zero_of_notMem_Ioo {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : ∀ x ∉ radonSpatialDomain, h x = 0) (φ : ℝ) {s : ℝ}
    (hs : s ∉ Set.Ioo (-1 : ℝ) 1) : radonFn h φ s = 0 := by
  rw [radonFn_eq_integral_lineParam]
  rw [show (fun t : ℝ ↦ h (s • radonDir φ + t • radonPerp φ)) = 0 from funext fun _ ↦
    hsupp _ fun hm ↦ hs (mem_Ioo_of_radonLineParam_mem hm).1]; simp

private lemma radonFn_eq_setIntegral_Ioo {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : ∀ x ∉ radonSpatialDomain, h x = 0) (φ s : ℝ) :
    radonFn h φ s = ∫ t in Set.Ioo (-1 : ℝ) 1, h (s • radonDir φ + t • radonPerp φ) := by
  rw [radonFn_eq_integral_lineParam, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]; exact hsupp _ fun hm ↦ ht (mem_Ioo_of_radonLineParam_mem hm).2

private lemma sq_setIntegral_le_mul_setIntegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : μ S ≠ ⊤) {u : α → ℝ}
    (hu2 : IntegrableOn (fun x ↦ (u x) ^ 2) S μ) :
    (∫ x in S, u x ∂μ) ^ 2 ≤ μ.real S * ∫ x in S, (u x) ^ 2 ∂μ := by
  by_cases hu : IntegrableOn u S μ
  · by_cases hμ0 : μ.real S = 0
    · have hnull : μ S = 0 := by simpa [Measure.real_def, ENNReal.toReal_eq_zero_iff, hS] using hμ0
      rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, hμ0]; norm_num
    · have hμpos : 0 < μ.real S := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
      let I := ∫ x in S, u x ∂μ; let c := I / μ.real S
      have hc2 : IntegrableOn (fun _ : α ↦ c ^ 2) S μ := integrableOn_const (hs := hS)
      have h12 : IntegrableOn (fun x ↦ (u x) ^ 2 - (2 * c) * u x) S μ :=
        hu2.sub (hu.const_mul (2 * c))
      have hnonneg : 0 ≤ ∫ x in S, (((u x) ^ 2 - (2 * c) * u x) + c ^ 2) ∂μ :=
        integral_nonneg fun x ↦ by
          rw [show (u x) ^ 2 - (2 * c) * u x + c ^ 2 = (u x - c) ^ 2 by ring]; exact sq_nonneg _
      rw [integral_add h12 hc2, integral_sub hu2 (hu.const_mul (2 * c)), integral_const_mul,
        setIntegral_const, smul_eq_mul] at hnonneg
      have hmul := mul_nonneg hμpos.le hnonneg
      have hsimp : μ.real S * ((∫ x in S, (u x) ^ 2 ∂μ) - (2 * c) * I + μ.real S * c ^ 2) =
          μ.real S * (∫ x in S, (u x) ^ 2 ∂μ) - I ^ 2 := by
        have hne : μ.real S ≠ 0 := hμpos.ne'; dsimp [c]; field_simp; ring
      linarith
  · rw [integral_undef hu, zero_pow two_ne_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma memLp_two_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → ℝ} (hv : AEStronglyMeasurable v μ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫⁻ x, ‖(hv.mk v x) ^ 2‖ₑ ∂μ ≤ ENNReal.ofReal B) :
    MemLp v 2 μ ∧ ∫ x, (v x) ^ 2 ∂μ ≤ B := by
  have hc : ∫⁻ x, ‖(v x) ^ 2‖ₑ ∂μ = ∫⁻ x, ‖(hv.mk v x) ^ 2‖ₑ ∂μ :=
    lintegral_congr_ae (hv.ae_eq_mk.mono fun _ hx ↦ congrArg (fun r : ℝ ↦ ‖r ^ 2‖ₑ) hx)
  have hint : Integrable (fun x ↦ (v x) ^ 2) μ :=
    ⟨hv.pow 2, hc.trans_lt (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hv).mpr hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB]
  have heq : ENNReal.ofReal (∫ x, (v x) ^ 2 ∂μ) = ∫⁻ x, ‖(hv.mk v x) ^ 2‖ₑ ∂μ := by
    rw [← hc, ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      (Real.norm_of_nonneg (sq_nonneg _)).symm)
  rw [heq]; exact hle

/-- Fixed-angle slice almost-everywhere congruence for `radonFn`. -/
theorem radonFn_congr_ae {h₁ h₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : h₁ =ᵐ[volume] h₂) (φ : ℝ) :
    (fun s ↦ radonFn h₁ φ s) =ᵐ[volume] (fun s ↦ radonFn h₂ φ s) := by
  have hcomp : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      h₁ (planarFrameEquiv (unitCircleMap φ) p) = h₂ (planarFrameEquiv (unitCircleMap φ) p) :=
    (measurePreserving_planarFrameEquiv (unitCircleMap φ)).quasiMeasurePreserving.ae_eq_comp hh
  filter_upwards [Measure.ae_ae_of_ae_prod hcomp] with s hs
  rw [radonFn_eq_integral_lineParam, radonFn_eq_integral_lineParam]
  exact integral_congr_ae
    (hs.mono fun _ ht ↦ by simpa [planarFrameEquiv_unitCircleMap_apply] using ht)

/-- Fixed-angle slice measurability of `s ↦ radonFn h φ s`. -/
theorem aestronglyMeasurable_radonFn_slice {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : AEStronglyMeasurable h volume) (φ : ℝ) :
    AEStronglyMeasurable (fun s ↦ radonFn h φ s) volume := by
  have hqmp := (measurePreserving_planarFrameEquiv (unitCircleMap φ)).quasiMeasurePreserving
  simpa only [radonFn_eq_integral_lineParam, Function.comp_apply,
    planarFrameEquiv_unitCircleMap_apply] using
    (hh.comp_quasiMeasurePreserving hqmp).integral_prod_right'

/-- Single-angle slice $L^2$ estimate $\int_{-1}^1 (R h(\phi, s))^2\,ds \le 2 \int_{\mathbb{R}^2}
h(x)^2\,dx$ for functions supported in $\Omega$. -/
theorem integral_radonFn_sq_le {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : MemLp h 2 volume) (hsupp : ∀ x ∉ radonSpatialDomain, h x = 0) (φ : ℝ) :
    Integrable (fun s ↦ (radonFn h φ s) ^ 2) volume ∧
      ∫ s in Set.Ioo (-1 : ℝ) 1, (radonFn h φ s) ^ 2 ≤ 2 * ∫ x, (h x) ^ 2 := by
  have hmp := measurePreserving_planarFrameEquiv (unitCircleMap φ)
  have hprod_sq : Integrable (fun p : ℝ × ℝ ↦ (h (planarFrameEquiv (unitCircleMap φ) p)) ^ 2)
      (volume.prod volume) :=
    (hmp.integrable_comp_emb (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding).mpr
      ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh)
  have hdom_int : Integrable
      (fun s : ℝ ↦ 2 * ∫ t : ℝ, (h (s • radonDir φ + t • radonPerp φ)) ^ 2) volume := by
    simpa only [planarFrameEquiv_unitCircleMap_apply] using hprod_sq.integral_prod_left.const_mul 2
  have hvol : (volume : Measure ℝ) (Set.Ioo (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hae_le : ∀ᵐ s : ℝ ∂volume,
      (radonFn h φ s) ^ 2 ≤ 2 * ∫ t : ℝ, (h (s • radonDir φ + t • radonPerp φ)) ^ 2 := by
    filter_upwards [hprod_sq.prod_right_ae] with s hs
    have hs' : Integrable (fun t : ℝ ↦ (h (s • radonDir φ + t • radonPerp φ)) ^ 2) volume := by
      simpa only [planarFrameEquiv_unitCircleMap_apply] using hs
    rw [radonFn_eq_setIntegral_Ioo hsupp]
    refine (sq_setIntegral_le_mul_setIntegral_sq hvol hs'.integrableOn).trans ?_
    rw [Measure.real_def, Real.volume_Ioo, show ENNReal.toReal (ENNReal.ofReal (1 - -1)) = 2 by
      norm_num]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hs' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)) zero_le_two
  have hint := hdom_int.mono' ((aestronglyMeasurable_radonFn_slice hh.aestronglyMeasurable φ).pow 2)
    (hae_le.mono fun _ hs ↦ by
      dsimp only [Pi.pow_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs)
  refine ⟨hint, (setIntegral_le_integral hint
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans <|
    (integral_mono_ae hint hdom_int hae_le).trans_eq ?_⟩
  rw [integral_const_mul, ← hmp.integral_comp
    (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding (fun x ↦ (h x) ^ 2),
    integral_prod _ hprod_sq]
  simp only [planarFrameEquiv_unitCircleMap_apply]

private lemma radonFn_uncurry_congr_ae {h₁ h₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : h₁ =ᵐ[volume] h₂) :
    (fun ps : ℝ × ℝ ↦ radonFn h₁ ps.1 ps.2) =ᵐ[volume] fun ps ↦ radonFn h₂ ps.1 ps.2 := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hh
  let indN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have h_lint_meas : Measurable (fun ps : ℝ × ℝ ↦
      ∫⁻ t : ℝ, indN (ps.2 • radonDir ps.1 + t • radonPerp ps.1)) := by
    have hpar : Measurable fun p : (ℝ × ℝ) × ℝ ↦
        p.1.2 • radonDir p.1.1 + p.2 • radonPerp p.1.1 :=
      ((continuous_fst.snd.smul (continuous_radonDir.comp continuous_fst.fst)).add
        (continuous_snd.smul (continuous_radonPerp.comp continuous_fst.fst))).measurable
    exact (hindN.comp hpar).lintegral_prod_right'
  have h_zero :
      ∫⁻ ps : ℝ × ℝ, (∫⁻ t : ℝ, indN (ps.2 • radonDir ps.1 + t • radonPerp ps.1)) = 0 := by
    rw [Measure.volume_eq_prod, lintegral_prod _ h_lint_meas.aemeasurable]
    refine (lintegral_eq_zero_iff h_lint_meas.lintegral_prod_right').mpr (.of_forall fun φ ↦ ?_)
    change (∫⁻ s : ℝ, ∫⁻ t : ℝ, indN (s • radonDir φ + t • radonPerp φ)) = 0
    have hm_frame : Measurable (fun p : ℝ × ℝ ↦ indN (planarFrameEquiv (unitCircleMap φ) p)) :=
      hindN.comp (planarFrameEquiv (unitCircleMap φ)).measurable
    rw [show (∫⁻ s : ℝ, ∫⁻ t : ℝ, indN (s • radonDir φ + t • radonPerp φ)) =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, indN (planarFrameEquiv (unitCircleMap φ) (s, t)) from
        lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by
          rw [planarFrameEquiv_unitCircleMap_apply],
      ← lintegral_prod _ hm_frame.aemeasurable,
      (measurePreserving_planarFrameEquiv (unitCircleMap φ)).lintegral_comp_emb
        (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding indN,
      lintegral_indicator_one hN_meas, hN_zero]
  refine ((lintegral_eq_zero_iff h_lint_meas).mp h_zero).mono fun ps hps ↦ ?_
  have hae := (lintegral_eq_zero_iff (hindN.comp
    (measurable_const.add (measurable_id.smul_const (radonPerp ps.1))))).mp hps
  dsimp only; rw [radonFn_eq_integral_lineParam, radonFn_eq_integral_lineParam]
  exact integral_congr_ae (hae.mono fun _ ht ↦ by_contra fun hne ↦ by
    simp [indN, Set.indicator_of_mem (hN_sub hne)] at ht)

/-- Joint measurability of `ps ↦ radonFn h ps.1 ps.2` on `limitedSinogramDomain a b`. -/
theorem aestronglyMeasurable_radonFn {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : AEStronglyMeasurable h volume) (a b : ℝ) :
    AEStronglyMeasurable (fun ps : ℝ × ℝ ↦ radonFn h ps.1 ps.2)
      (volume.restrict (limitedSinogramDomain a b)) := by
  have hmap : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      q.1.2 • radonDir q.1.1 + q.2 • radonPerp q.1.1) :=
    ((continuous_fst.snd.smul (continuous_radonDir.comp continuous_fst.fst)).add
      (continuous_snd.smul (continuous_radonPerp.comp continuous_fst.fst))).measurable
  have h_joint := hh.stronglyMeasurable_mk.comp_measurable hmap
  have h_mk : AEStronglyMeasurable (fun ps : ℝ × ℝ ↦ radonFn (hh.mk h) ps.1 ps.2) volume := by
    simpa only [radonFn_eq_integral_lineParam, Function.comp_apply] using
      h_joint.aestronglyMeasurable.integral_prod_right'
  exact (h_mk.congr (radonFn_uncurry_congr_ae hh.ae_eq_mk.symm)).restrict

private lemma sparseSinogram_ae_iff (F : SparseAngleSet) {p : ℝ × ℝ → Prop}
    (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂(sparseSinogramMeasure F), p x) ↔
      ∀ q : Fin F.nphi, ∀ᵐ s ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), p (F.phi q, s) := by
  have hc : Measurable ({x : ℝ × ℝ | p x}ᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hp.compl
  rw [ae_iff, show {x : ℝ × ℝ | ¬ p x} = {x | p x}ᶜ from rfl,
    ← lintegral_indicator_one hp.compl, lintegral_sparseSinogramMeasure F _ hc,
    Finset.sum_eq_zero_iff]
  refine ⟨fun h q ↦ ?_, fun h q _ ↦ ?_⟩
  · have h0 := (mul_eq_zero.mp (h q (Finset.mem_univ q))).resolve_left
      (ENNReal.ofReal_pos.mpr (F.angleCellLength_pos q)).ne'
    filter_upwards [(lintegral_eq_zero_iff (hc.comp (measurable_const.prodMk measurable_id))).mp h0]
      with s hs
    by_contra hn
    have hmem : (F.phi q, s) ∈ {x : ℝ × ℝ | p x}ᶜ := hn
    simp [Set.indicator_of_mem hmem] at hs
  · suffices ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ({x : ℝ × ℝ | p x}ᶜ.indicator 1) (F.phi q, s) = 0 by
      rw [this, mul_zero]
    refine (lintegral_eq_zero_iff (hc.comp (measurable_const.prodMk measurable_id))).mpr ?_
    filter_upwards [h q] with s hs
    simp [Set.indicator_of_notMem (show (F.phi q, s) ∉ {x : ℝ × ℝ | p x}ᶜ from fun hc' ↦ hc' hs)]

private lemma sparseSinogram_slice_ae_eq {F : SparseAngleSet} {h₁ h₂ : ℝ × ℝ → ℝ}
    (hh : h₁ =ᵐ[sparseSinogramMeasure F] h₂) (q : Fin F.nphi) :
    (fun s ↦ h₁ (F.phi q, s)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun s ↦ h₂ (F.phi q, s) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hh
  have hN_ae : ∀ᵐ x ∂(sparseSinogramMeasure F), x ∉ N := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hN_zero
  filter_upwards [((sparseSinogram_ae_iff F hN_meas.compl).mp hN_ae) q] with _ hs
  by_contra hne; exact hs (hN_sub hne)

/-- Joint measurability of `sparseRadonFn F h` with respect to `sparseSinogramMeasure F`. -/
theorem aestronglyMeasurable_sparseRadonFn (F : SparseAngleSet)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (sparseRadonFn F h) (sparseSinogramMeasure F) := by
  let hs := fun q : Fin F.nphi ↦
    aestronglyMeasurable_radonFn_slice (hh.indicator measurableSet_radonSpatialDomain) (F.phi q)
  let G : ℝ × ℝ → ℝ := fun ps ↦ ∑ q : Fin F.nphi, Set.indicator ({F.phi q} ×ˢ Set.Ioo (-1 : ℝ) 1)
    (fun p ↦ (hs q).mk (fun s ↦ radonFn (Set.indicator radonSpatialDomain h) (F.phi q) s) p.2) ps
  have hG_meas : Measurable G := Finset.measurable_sum _ fun q _ ↦
    ((hs q).stronglyMeasurable_mk.measurable.comp measurable_snd).indicator
      ((measurableSet_singleton _).prod measurableSet_Ioo)
  refine hG_meas.aestronglyMeasurable.congr ?_
  choose N hN_sub hN_meas hN_zero using fun q ↦ exists_measurable_superset_of_null (hs q).ae_eq_mk
  let B : Set (ℝ × ℝ) := (sparseSinogramDomain F)ᶜ ∪ ⋃ q : Fin F.nphi, {F.phi q} ×ˢ N q
  have hB_meas : MeasurableSet B := (measurableSet_sparseSinogramDomain F).compl.union
    (MeasurableSet.iUnion fun q ↦ (measurableSet_singleton _).prod (hN_meas q))
  have hB_ae : ∀ᵐ ps ∂(sparseSinogramMeasure F), ps ∉ B := by
    refine (sparseSinogram_ae_iff F hB_meas.compl).mpr fun q ↦ ?_
    have hnot : ∀ᵐ s : ℝ ∂volume, s ∉ N q := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hN_zero q
    filter_upwards [ae_restrict_of_ae hnot, ae_restrict_mem measurableSet_Ioo] with s hsN hsIoo
    rintro (hnotdom | hmemU)
    · exact hnotdom ((mem_sparseSinogramDomain_iff F _).mpr ⟨⟨q, rfl⟩, hsIoo⟩)
    · rcases Set.mem_iUnion.mp hmemU with ⟨q', hq'⟩
      rcases F.phi_strictMono.injective hq'.1.symm with rfl; exact hsN hq'.2
  filter_upwards [hB_ae] with ps hnotB
  have hdom : ps ∈ sparseSinogramDomain F := by_contra fun hn ↦ hnotB (Or.inl hn)
  rcases (mem_sparseSinogramDomain_iff F ps).mp hdom with ⟨⟨q, hq⟩, hsIoo⟩
  have heq : radonFn (Set.indicator radonSpatialDomain h) (F.phi q) ps.2 =
      (hs q).mk (fun u ↦ radonFn (Set.indicator radonSpatialDomain h) (F.phi q) u) ps.2 :=
    by_contra fun hne ↦ hnotB (Or.inr (Set.mem_iUnion.mpr ⟨q, hq.symm, hN_sub q hne⟩))
  have hps_eq : ps = (F.phi q, ps.2) := Prod.ext hq.symm rfl
  rw [hps_eq, sparseRadonFn_phi_eq F h q hsIoo]
  dsimp only [G]; rw [Finset.sum_eq_single q]
  · rw [Set.indicator_of_mem (show (F.phi q, ps.2) ∈ ({F.phi q} : Set ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1
      from ⟨rfl, hsIoo⟩), heq]
  · intro q' _ hne
    refine Set.indicator_of_notMem (fun hm ↦ hne ?_) _
    exact F.phi_strictMono.injective hm.1.symm
  · exact fun hm ↦ absurd (Finset.mem_univ q) hm

private lemma memLp_limitedRadon (a b : ℝ) (hab : a ≤ b) (f : ImageL2) :
    MemLp (fun ps : ℝ × ℝ ↦ radonFn (liftToPlane f) ps.1 ps.2) 2
      (volume.restrict (limitedSinogramDomain a b)) ∧
    ∫ ps in limitedSinogramDomain a b, (radonFn (liftToPlane f) ps.1 ps.2) ^ 2 ≤
      2 * (b - a) * ‖f‖ ^ 2 := by
  have hmeas := aestronglyMeasurable_radonFn (memLp_liftToPlane f).aestronglyMeasurable a b
  let rmk := hmeas.mk (fun ps : ℝ × ℝ ↦ radonFn (liftToPlane f) ps.1 ps.2)
  have hrmk_meas : Measurable rmk := hmeas.stronglyMeasurable_mk.measurable
  refine memLp_two_of_lintegral_le hmeas (by positivity) ?_
  change (∫⁻ x in limitedSinogramDomain a b, ‖(rmk x) ^ 2‖ₑ) ≤
    ENNReal.ofReal (2 * (b - a) * ‖f‖ ^ 2)
  have hm_eq : volume.restrict (limitedSinogramDomain a b) =
      (volume.restrict (Set.Ico a b)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    rw [limitedSinogramDomain_def, Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hm_eq, lintegral_prod _ ((hrmk_meas.pow_const 2).eNorm).aemeasurable]
  have hae_prod : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Set.Ico a b)).prod
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)), radonFn (liftToPlane f) z.1 z.2 = rmk z := by
    rw [← hm_eq]; exact hmeas.ae_eq_mk
  have hbound : ∀ᵐ φ : ℝ ∂(volume.restrict (Set.Ico a b)),
      (∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖(rmk (φ, s)) ^ 2‖ₑ) ≤ ENNReal.ofReal (2 * ‖f‖ ^ 2) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with φ hφ
    have hslice := integral_radonFn_sq_le (memLp_liftToPlane f)
      (fun _ hx ↦ liftToPlane_of_notMem f hx) φ
    rw [lintegral_congr_ae (hφ.mono fun _ hs ↦ congrArg (fun r : ℝ ↦ ‖r ^ 2‖ₑ) hs.symm),
      ← ofReal_integral_norm_eq_lintegral_eNorm hslice.1.integrableOn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)),
      ← norm_liftToPlane_sq f]
    exact hslice.2
  refine (lintegral_mono_ae hbound).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma radonFn_liftToPlane_add_ae (f₁ f₂ : ImageL2) (φ : ℝ) :
    (fun s ↦ radonFn (liftToPlane (f₁ + f₂)) φ s) =ᵐ[volume]
      fun s ↦ radonFn (liftToPlane f₁) φ s + radonFn (liftToPlane f₂) φ s := by
  have hsum : liftToPlane (f₁ + f₂) =ᵐ[volume] fun x ↦ liftToPlane f₁ x + liftToPlane f₂ x := by
    filter_upwards [liftToPlane_congr_ae (f₁ + f₂) (Lp.coeFn_add f₁ f₂)] with x hx
    rw [hx]; by_cases hmem : x ∈ radonSpatialDomain <;> simp [liftToPlane_apply, hmem]
  have hmp := measurePreserving_planarFrameEquiv (unitCircleMap φ)
  have hi : ∀ f : ImageL2, Integrable (fun p : ℝ × ℝ ↦
      liftToPlane f (planarFrameEquiv (unitCircleMap φ) p)) (volume.prod volume) := fun f ↦
    (hmp.integrable_comp_emb (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding).mpr
      (integrable_liftToPlane f)
  filter_upwards [radonFn_congr_ae hsum φ, (hi f₁).prod_right_ae, (hi f₂).prod_right_ae]
    with s hs h1 h2
  rw [hs, radonFn_eq_integral_lineParam, radonFn_eq_integral_lineParam,
    radonFn_eq_integral_lineParam]
  exact integral_add (by simpa only [planarFrameEquiv_unitCircleMap_apply] using h1)
    (by simpa only [planarFrameEquiv_unitCircleMap_apply] using h2)

/-- Bounded continuous limited-angle Radon operator
$\mathcal{R}_{\mathcal{A}} : L^2(\Omega) \to L^2([a, b) \times (-1, 1))$. -/
noncomputable def limitedRadonCLM (a b : ℝ) (hab : a ≤ b) :
    ImageL2 →L[ℝ] LimitedSinogramL2 a b :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_limitedRadon a b hab f).1.toLp
        (fun ps : ℝ × ℝ ↦ radonFn (liftToPlane f) ps.1 ps.2)
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add (memLp_limitedRadon a b hab f₁).1 (memLp_limitedRadon a b hab f₂).1]
        refine MemLp.toLp_congr _ _ ?_
        let hm1 := (memLp_limitedRadon a b hab (f₁ + f₂)).1.aestronglyMeasurable
        let hm2 := ((memLp_limitedRadon a b hab f₁).1.add
          (memLp_limitedRadon a b hab f₂).1).aestronglyMeasurable
        have hm_eq : volume.restrict (limitedSinogramDomain a b) =
            (volume.restrict (Set.Ico a b)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
          rw [limitedSinogramDomain_def, Measure.volume_eq_prod, Measure.prod_restrict]
        have h_ae_iff : ∀ {P : ℝ × ℝ → Prop},
            (∀ᵐ z ∂volume.restrict (limitedSinogramDomain a b), P z) ↔
              ∀ᵐ z ∂(volume.restrict (Set.Ico a b)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1)),
                P z := by rw [hm_eq]
        have hae1 := h_ae_iff.mp hm1.ae_eq_mk
        have hae2 := h_ae_iff.mp hm2.ae_eq_mk
        have hprod := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
          hm1.stronglyMeasurable_mk.measurable hm2.stronglyMeasurable_mk.measurable)).mpr <| by
          filter_upwards [Measure.ae_ae_of_ae_prod hae1, Measure.ae_ae_of_ae_prod hae2]
            with φ hφ1 hφ2
          filter_upwards [hφ1, hφ2, ae_restrict_of_ae (radonFn_liftToPlane_add_ae f₁ f₂ φ)]
            with _ hs1 hs2 hadd
          rw [← hs1, ← hs2]; exact hadd
        exact Filter.EventuallyEq.trans hm1.ae_eq_mk (Filter.EventuallyEq.trans
          (h_ae_iff.mpr hprod) hm2.ae_eq_mk.symm)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_limitedRadon a b hab f).1]
        refine MemLp.toLp_congr _ _ ?_
        have hsmul : liftToPlane (c • f) =ᵐ[volume] fun x ↦ c * liftToPlane f x := by
          filter_upwards [liftToPlane_congr_ae (c • f) (Lp.coeFn_smul c f)] with x hx
          rw [hx]; by_cases hmem : x ∈ radonSpatialDomain <;> simp [liftToPlane_apply, hmem]
        filter_upwards [ae_restrict_of_ae (radonFn_uncurry_congr_ae hsmul)] with _ hps
        rw [hps, Pi.smul_apply, smul_eq_mul, radonFn_eq_integral_lineParam,
          radonFn_eq_integral_lineParam, integral_const_mul] }
    (Real.sqrt (2 * (b - a)))
    (fun f ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_toLp_sq, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (sub_nonneg.mpr hab))]
      exact (memLp_limitedRadon a b hab f).2)

/-- Almost-everywhere evaluation of `limitedRadonCLM`. -/
theorem coeFn_limitedRadonCLM (a b : ℝ) (hab : a ≤ b) (f : ImageL2) :
    limitedRadonCLM a b hab f =ᵐ[volume.restrict (limitedSinogramDomain a b)]
      fun ps ↦ radonFn (Set.indicator radonSpatialDomain f) ps.1 ps.2 :=
  (memLp_limitedRadon a b hab f).1.coeFn_toLp

/-- Operator norm bound `‖limitedRadonCLM a b hab‖ ≤ √(2(b - a))`. -/
theorem norm_limitedRadonCLM_le (a b : ℝ) (hab : a ≤ b) :
    ‖limitedRadonCLM a b hab‖ ≤ Real.sqrt (2 * (b - a)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Full-angle continuous Radon operator $\mathcal{R} : L^2(\Omega) \to L^2(\mathcal{S})$. -/
noncomputable def radonCLM : ImageL2 →L[ℝ] SinogramL2 := limitedRadonCLM 0 Real.pi Real.pi_pos.le
/-- Definitional unfolding of `radonCLM`. -/
lemma radonCLM_def : radonCLM = limitedRadonCLM 0 Real.pi Real.pi_pos.le := by rfl

/-- Almost-everywhere evaluation of `radonCLM`. -/
theorem coeFn_radonCLM (f : ImageL2) :
    radonCLM f =ᵐ[volume.restrict sinogramDomain]
      fun ps ↦ radonFn (Set.indicator radonSpatialDomain f) ps.1 ps.2 := by
  rw [radonCLM_def, sinogramDomain_def]; exact coeFn_limitedRadonCLM 0 Real.pi Real.pi_pos.le f

/-- Operator norm bound `‖radonCLM‖ ≤ √(2π)`. -/
theorem norm_radonCLM_le : ‖radonCLM‖ ≤ Real.sqrt (2 * Real.pi) := by
  rw [radonCLM_def]; simpa using norm_limitedRadonCLM_le 0 Real.pi Real.pi_pos.le

private lemma setLIntegral_radonSpatialDomain_comp_inner_le {F : ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) (φ : ℝ) :
    (∫⁻ x in radonSpatialDomain, F (φ, ⟪x, radonDir φ⟫_ℝ)) ≤
      2 * ∫⁻ s in Set.Ioo (-1 : ℝ) 1, F (φ, s) := by
  rw [← lintegral_indicator measurableSet_radonSpatialDomain,
    ← (measurePreserving_planarFrameEquiv (unitCircleMap φ)).lintegral_comp_emb
      (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding
      (radonSpatialDomain.indicator fun x ↦ F (φ, ⟪x, radonDir φ⟫_ℝ))]
  refine (lintegral_mono fun p : ℝ × ℝ ↦ show _ ≤
      (Set.Ioo (-1 : ℝ) 1).indicator (fun s ↦ F (φ, s)) p.1 *
        (Set.Ioo (-1 : ℝ) 1).indicator 1 p.2 from ?_).trans_eq ?_
  · by_cases hp : planarFrameEquiv (unitCircleMap φ) p ∈ radonSpatialDomain
    · have hp' := hp; rw [planarFrameEquiv_unitCircleMap_apply] at hp'
      rcases mem_Ioo_of_radonLineParam_mem hp' with ⟨hs, ht⟩
      rw [Set.indicator_of_mem hp, inner_planarFrameEquiv_radonDir, Set.indicator_of_mem hs,
        Set.indicator_of_mem ht, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  · have hf1 : Measurable ((Set.Ioo (-1 : ℝ) 1).indicator (fun s : ℝ ↦ F (φ, s))) :=
      (hF.comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioo
    have hf2 : Measurable ((Set.Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_const.indicator measurableSet_Ioo
    rw [lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable,
      lintegral_indicator measurableSet_Ioo, lintegral_indicator_one measurableSet_Ioo,
      Real.volume_Ioo, mul_comm]; norm_num

private lemma quasiMeasurePreserving_bpMap (a b : ℝ) :
    QuasiMeasurePreserving (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (q.2, ⟪q.1, radonDir q.2⟫_ℝ))
      ((volume.restrict radonSpatialDomain).prod (volume.restrict (Set.Ico a b))) volume := by
  have hmap : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) :=
    measurable_snd.prodMk
      ((continuous_fst.inner (continuous_radonDir.comp continuous_snd)).measurable)
  refine ⟨hmap.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_⟩
  let indN : ℝ × ℝ → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN
  have hcomp_meas : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      indN (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) := hindN.comp hmap
  rw [Measure.map_apply hmap hN, ← lintegral_indicator_one (hmap hN),
    show ((fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) ⁻¹' N).indicator
      (1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞) =
      fun q ↦ indN (q.2, ⟪q.1, radonDir q.2⟫_ℝ)
      from funext fun q ↦ by by_cases hq : (q.2, ⟪q.1, radonDir q.2⟫_ℝ) ∈ N <;> simp [indN, hq],
    lintegral_prod_symm _ hcomp_meas.aemeasurable]
  refine le_antisymm ((setLIntegral_le_lintegral _ _).trans <| (lintegral_mono fun φ ↦
    (setLIntegral_radonSpatialDomain_comp_inner_le hindN φ).trans
      (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)).trans_eq ?_) zero_le
  rw [lintegral_const_mul _ hindN.lintegral_prod_right',
    ← lintegral_prod _ hindN.aemeasurable, ← Measure.volume_eq_prod,
    lintegral_indicator_one hN, hN0, mul_zero]

private lemma quasiMeasurePreserving_inner_radonDir (φ : ℝ) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ)
      (volume.restrict radonSpatialDomain) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_⟩
  rw [Measure.map_apply hm hN, Measure.restrict_apply (hm hN), Set.inter_comm]
  refine measure_mono_null
    (t := radonSpatialDomain ∩ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) ⁻¹'
      (Set.Ioo (-1 : ℝ) 1 ∩ N))
    (fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, inner_radonDir_mem_Ioo hx1 φ, hx2⟩) ?_
  let ind1 : ℝ → ℝ≥0∞ := (Set.Ioo (-1 : ℝ) 1 ∩ N).indicator 1
  have hind1 : Measurable ind1 := measurable_const.indicator (measurableSet_Ioo.inter hN)
  let indN : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ind1 p.2
  rw [Set.inter_comm, ← Measure.restrict_apply (hm (measurableSet_Ioo.inter hN)),
    ← lintegral_indicator_one (hm (measurableSet_Ioo.inter hN)),
    show ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) ⁻¹'
      (Set.Ioo (-1 : ℝ) 1 ∩ N)).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) =
      fun x ↦ indN (φ, ⟪x, radonDir φ⟫_ℝ) from
      funext fun x ↦ by
        by_cases hx : ⟪x, radonDir φ⟫_ℝ ∈ Set.Ioo (-1 : ℝ) 1 ∩ N
        · have hx' : x ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) ⁻¹'
              (Set.Ioo (-1 : ℝ) 1 ∩ N) := hx
          rw [Set.indicator_of_mem hx', Pi.one_apply]
          dsimp only [indN, ind1]; rw [Set.indicator_of_mem hx, Pi.one_apply]
        · have hx' : x ∉ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, radonDir φ⟫_ℝ) ⁻¹'
              (Set.Ioo (-1 : ℝ) 1 ∩ N) := hx
          rw [Set.indicator_of_notMem hx']
          dsimp only [indN, ind1]; rw [Set.indicator_of_notMem hx]]
  refine le_antisymm ((setLIntegral_radonSpatialDomain_comp_inner_le
    (hind1.comp measurable_snd) φ).trans ?_) zero_le
  dsimp only [Function.comp_apply, ind1]
  rw [lintegral_indicator_one (measurableSet_Ioo.inter hN)]
  have hnull : (volume.restrict (Set.Ioo (-1 : ℝ) 1)) (Set.Ioo (-1 : ℝ) 1 ∩ N) = 0 :=
    measure_mono_null Set.inter_subset_right hN0
  rw [hnull, mul_zero]

private lemma limitedBackprojectionFn_congr_ae (a b : ℝ) {h₁ h₂ : ℝ × ℝ → ℝ}
    (hh : h₁ =ᵐ[volume] h₂) :
    limitedBackprojectionFn a b h₁ =ᵐ[volume.restrict radonSpatialDomain]
      limitedBackprojectionFn a b h₂ := by
  have hp : ∀ᵐ q : EuclideanSpace ℝ (Fin 2) × ℝ ∂(volume.restrict radonSpatialDomain).prod
      (volume.restrict (Set.Ico a b)), _ := (quasiMeasurePreserving_bpMap a b).ae_eq_comp hh
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with _ hx
  rw [limitedBackprojectionFn_apply, limitedBackprojectionFn_apply]; exact integral_congr_ae hx

private lemma integrable_backproj_pullback (a b : ℝ) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 volume) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (h (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) ^ 2)
      ((volume.restrict radonSpatialDomain).prod (volume.restrict (Set.Ico a b))) ∧
    ∫ q, (h (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) ^ 2
        ∂((volume.restrict radonSpatialDomain).prod (volume.restrict (Set.Ico a b))) ≤
      2 * ∫ ps in limitedSinogramDomain a b, (h ps) ^ 2 := by
  let μp := (volume.restrict radonSpatialDomain).prod (volume.restrict (Set.Ico a b))
  have haesm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ h (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) μp :=
    hh.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_bpMap a b)
  let hmk := hh.aestronglyMeasurable.mk h
  have hmk_meas : Measurable hmk := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmk_sq : Integrable (fun ps : ℝ × ℝ ↦ (hmk ps) ^ 2) volume :=
    ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh).congr
      (hh.aestronglyMeasurable.ae_eq_mk.mono fun _ hps ↦ congrArg (· ^ 2) hps)
  have hp := memLp_two_of_lintegral_le haesm
    (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)) <| by
    have hae_mk := (quasiMeasurePreserving_bpMap a b).ae_eq_comp hh.aestronglyMeasurable.ae_eq_mk
    have hc : (∫⁻ q, ‖(haesm.mk _ q) ^ 2‖ₑ ∂μp) =
        ∫⁻ q : EuclideanSpace ℝ (Fin 2) × ℝ, ‖(hmk (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) ^ 2‖ₑ ∂μp :=
      lintegral_congr_ae ((haesm.ae_eq_mk.symm.trans hae_mk).mono fun _ hq ↦
        congrArg (fun r : ℝ ↦ ‖r ^ 2‖ₑ) hq)
    have hmap_meas :
        Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) :=
      measurable_snd.prodMk
        ((continuous_fst.inner (continuous_radonDir.comp continuous_snd)).measurable)
    have hm_pull : Measurable
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖(hmk (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) ^ 2‖ₑ) :=
      ((hmk_meas.comp hmap_meas).pow_const 2).eNorm
    rw [hc, lintegral_prod_symm _ hm_pull.aemeasurable]
    refine (lintegral_mono fun φ ↦ setLIntegral_radonSpatialDomain_comp_inner_le
      ((hmk_meas.pow_const 2).eNorm) φ).trans_eq ?_
    rw [lintegral_const_mul _ (((hmk_meas.pow_const 2).eNorm).lintegral_prod_right'),
      ← lintegral_prod _ ((hmk_meas.pow_const 2).eNorm).aemeasurable,
      Measure.prod_restrict, ← Measure.volume_eq_prod, ← limitedSinogramDomain_def,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ← ofReal_integral_norm_eq_lintegral_eNorm hmk_sq.integrableOn]
    congr 2; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hh.aestronglyMeasurable.ae_eq_mk] with _ hps
    dsimp only [hmk]; rw [← hps, Real.norm_of_nonneg (sq_nonneg _)]
  exact ⟨(memLp_two_iff_integrable_sq haesm).mp hp.1, hp.2⟩

private lemma memLp_limitedBackprojection (a b : ℝ) (hab : a ≤ b) (g : LimitedSinogramL2 a b) :
    MemLp (limitedBackprojectionFn a b (Set.indicator (limitedSinogramDomain a b) g)) 2
      (volume.restrict radonSpatialDomain) ∧
    ∫ x in radonSpatialDomain,
        (limitedBackprojectionFn a b (Set.indicator (limitedSinogramDomain a b) g) x) ^ 2 ≤
      2 * (b - a) * ‖g‖ ^ 2 := by
  let hg := Set.indicator (limitedSinogramDomain a b) g
  have hmem_g : MemLp hg 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_limitedSinogramDomain a b).nullMeasurableSet).mpr
      (Lp.memLp g)
  have hmeas : AEStronglyMeasurable (limitedBackprojectionFn a b hg)
      (volume.restrict radonSpatialDomain) := by
    simpa only [limitedBackprojectionFn_def, Function.comp_apply] using
      (hmem_g.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_bpMap a b)).integral_prod_right'
  rcases integrable_backproj_pullback a b hmem_g with ⟨hpull, hpull_le⟩
  have hvol_ab : (volume : Measure ℝ) (Set.Ico a b) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
  have hae_cs : ∀ᵐ x ∂(volume.restrict radonSpatialDomain),
      (limitedBackprojectionFn a b hg x) ^ 2 ≤
        (b - a) * ∫ φ in Set.Ico a b, (hg (φ, ⟪x, radonDir φ⟫_ℝ)) ^ 2 := by
    filter_upwards [hpull.prod_right_ae] with x hx
    rw [limitedBackprojectionFn_apply, show b - a = (volume : Measure ℝ).real (Set.Ico a b) by
      rw [Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]]
    exact sq_setIntegral_le_mul_setIntegral_sq hvol_ab hx
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (b - a) * ∫ φ in Set.Ico a b, (hg (φ, ⟪x, radonDir φ⟫_ℝ)) ^ 2)
      (volume.restrict radonSpatialDomain) := hpull.integral_prod_left.const_mul (b - a)
  have hint_sq := hdom.mono' (hmeas.pow 2)
    (hae_cs.mono fun _ hx ↦ by
      dsimp only [Pi.pow_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hint_sq, ?_⟩
  have hg_norm : ∫ ps in limitedSinogramDomain a b, (hg ps) ^ 2 = ‖g‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq g]
    exact integral_congr_ae ((ae_restrict_mem (measurableSet_limitedSinogramDomain a b)).mono
      fun _ hps ↦ by simp [hg, Set.indicator_of_mem hps])
  refine (integral_mono_ae hint_sq hdom hae_cs).trans ?_
  rw [integral_const_mul,
    ← integral_prod (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (hg (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) ^ 2)
      hpull]
  exact (mul_le_mul_of_nonneg_left hpull_le (sub_nonneg.mpr hab)).trans_eq (by rw [hg_norm]; ring)

/-- Bounded continuous limited-angle backprojection operator
$\mathcal{R}_{\mathcal{A}}^* : L^2([a, b) \times (-1, 1)) \to L^2(\Omega)$. -/
noncomputable def limitedBackprojectionCLM (a b : ℝ) (hab : a ≤ b) :
    LimitedSinogramL2 a b →L[ℝ] ImageL2 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_limitedBackprojection a b hab g).1.toLp
        (limitedBackprojectionFn a b (Set.indicator (limitedSinogramDomain a b) g))
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add (memLp_limitedBackprojection a b hab g₁).1
          (memLp_limitedBackprojection a b hab g₂).1]
        refine MemLp.toLp_congr _ _ ?_
        have hsum : Set.indicator (limitedSinogramDomain a b) (g₁ + g₂ : LimitedSinogramL2 a b)
            =ᵐ[volume] Set.indicator (limitedSinogramDomain a b) g₁ +
              Set.indicator (limitedSinogramDomain a b) g₂ := by
          filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq
            (measurableSet_limitedSinogramDomain a b)).mp (Lp.coeFn_add g₁ g₂)] with ps hps
          rw [hps]; by_cases hm : ps ∈ limitedSinogramDomain a b <;> simp [hm]
        have hi_pull : ∀ g : LimitedSinogramL2 a b, ∀ᵐ x ∂(volume.restrict radonSpatialDomain),
            IntegrableOn
              (fun φ ↦ Set.indicator (limitedSinogramDomain a b) g (φ, ⟪x, radonDir φ⟫_ℝ))
              (Set.Ico a b) volume := fun g ↦ by
          have hm := (memLp_indicator_iff_restrict
            (measurableSet_limitedSinogramDomain a b).nullMeasurableSet).mpr (Lp.memLp g)
          refine (((integrable_backproj_pullback a b hm).1.add (integrable_const 1)).mono'
            (hm.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_bpMap a b))
            (Filter.Eventually.of_forall fun q ↦ ?_)).prod_right_ae
          let v := Set.indicator (limitedSinogramDomain a b) g (q.2, ⟪q.1, radonDir q.2⟫_ℝ)
          rw [Real.norm_eq_abs]; change |v| ≤ v ^ 2 + 1
          nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
        filter_upwards [limitedBackprojectionFn_congr_ae a b hsum, hi_pull g₁, hi_pull g₂]
          with _ hx hi1 hi2
        rw [hx, limitedBackprojectionFn_apply, Pi.add_apply, limitedBackprojectionFn_apply,
          limitedBackprojectionFn_apply]
        simp only [Pi.add_apply]; exact integral_add hi1 hi2
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply,
          ← MemLp.toLp_const_smul c (memLp_limitedBackprojection a b hab g).1]
        refine MemLp.toLp_congr _ _ ?_
        have hsmul : Set.indicator (limitedSinogramDomain a b) (c • g : LimitedSinogramL2 a b)
            =ᵐ[volume] fun ps ↦ c * Set.indicator (limitedSinogramDomain a b) g ps := by
          filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq
            (measurableSet_limitedSinogramDomain a b)).mp (Lp.coeFn_smul c g)] with ps hps
          rw [hps]; by_cases hm : ps ∈ limitedSinogramDomain a b <;> simp [hm]
        filter_upwards [limitedBackprojectionFn_congr_ae a b hsmul] with _ hx
        rw [hx, Pi.smul_apply, smul_eq_mul, limitedBackprojectionFn_apply,
          limitedBackprojectionFn_apply, integral_const_mul] }
    (Real.sqrt (2 * (b - a)))
    (fun g ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_toLp_sq, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (sub_nonneg.mpr hab))]
      exact (memLp_limitedBackprojection a b hab g).2)

/-- Almost-everywhere evaluation of `limitedBackprojectionCLM`. -/
theorem coeFn_limitedBackprojectionCLM (a b : ℝ) (hab : a ≤ b) (g : LimitedSinogramL2 a b) :
    limitedBackprojectionCLM a b hab g =ᵐ[volume.restrict radonSpatialDomain]
      limitedBackprojectionFn a b (Set.indicator (limitedSinogramDomain a b) g) :=
  (memLp_limitedBackprojection a b hab g).1.coeFn_toLp

/-- Operator norm bound `‖limitedBackprojectionCLM a b hab‖ ≤ √(2(b - a))`. -/
theorem norm_limitedBackprojectionCLM_le (a b : ℝ) (hab : a ≤ b) :
    ‖limitedBackprojectionCLM a b hab‖ ≤ Real.sqrt (2 * (b - a)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Full-angle continuous backprojection operator
$\mathcal{R}^* : L^2(\mathcal{S}) \to L^2(\Omega)$. -/
noncomputable def backprojectionCLM : SinogramL2 →L[ℝ] ImageL2 :=
  limitedBackprojectionCLM 0 Real.pi Real.pi_pos.le
/-- Definitional unfolding of `backprojectionCLM`. -/
lemma backprojectionCLM_def :
    backprojectionCLM = limitedBackprojectionCLM 0 Real.pi Real.pi_pos.le := by rfl

/-- Almost-everywhere evaluation of `backprojectionCLM`. -/
theorem coeFn_backprojectionCLM (g : SinogramL2) :
    backprojectionCLM g =ᵐ[volume.restrict radonSpatialDomain]
      backprojectionFn (Set.indicator sinogramDomain g) := by
  rw [backprojectionCLM_def, backprojectionFn_def, sinogramDomain_def]
  exact coeFn_limitedBackprojectionCLM 0 Real.pi Real.pi_pos.le g

/-- Operator norm bound `‖backprojectionCLM‖ ≤ √(2π)`. -/
theorem norm_backprojectionCLM_le : ‖backprojectionCLM‖ ≤ Real.sqrt (2 * Real.pi) := by
  rw [backprojectionCLM_def]; simpa using norm_limitedBackprojectionCLM_le 0 Real.pi Real.pi_pos.le

/-- Slice $L^2((-1, 1))$ membership and Parseval identity for elements of `SparseSinogramL2 F`. -/
theorem memLp_sparseSinogram_slice (F : SparseAngleSet) (g : SparseSinogramL2 F) :
    (∀ q : Fin F.nphi, MemLp (fun s ↦ g (F.phi q, s)) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) ∧
    (∑ q : Fin F.nphi, F.angleCellLength q *
      ∫ s in Set.Ioo (-1 : ℝ) 1, (g (F.phi q, s)) ^ 2) = ‖g‖ ^ 2 := by
  have hg_mem := Lp.memLp g
  have hg_sq := (memLp_two_iff_integrable_sq hg_mem.aestronglyMeasurable).mp hg_mem
  let gmk := hg_mem.aestronglyMeasurable.mk g
  have hgmk_meas : Measurable gmk := hg_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfin_sum : (∑ q : Fin F.nphi, ENNReal.ofReal (F.angleCellLength q) *
      ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖(gmk (F.phi q, s)) ^ 2‖ₑ) < ⊤ := by
    rw [← lintegral_sparseSinogramMeasure F _ ((hgmk_meas.pow_const 2).eNorm),
      lintegral_congr_ae (hg_mem.aestronglyMeasurable.ae_eq_mk.symm.mono fun _ hps ↦
        congrArg (fun v : ℝ ↦ ‖v ^ 2‖ₑ) hps)]
    exact hg_sq.2
  refine ⟨fun q ↦ ?_, ?_⟩
  · have hae_q := sparseSinogram_slice_ae_eq hg_mem.aestronglyMeasurable.ae_eq_mk q
    have hmeas_q :=
      ((hgmk_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).congr
        hae_q.symm
    refine (memLp_two_iff_integrable_sq hmeas_q).mpr ⟨hmeas_q.pow 2, ?_⟩
    change (∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖(g (F.phi q, s)) ^ 2‖ₑ) < ⊤
    rw [lintegral_congr_ae (hae_q.mono fun _ hs ↦ congrArg (fun v : ℝ ↦ ‖v ^ 2‖ₑ) hs)]
    have hlt := (Finset.single_le_sum
      (f := fun i ↦ ENNReal.ofReal (F.angleCellLength i) *
        ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖(gmk (F.phi i, s)) ^ 2‖ₑ)
      (fun _ _ ↦ zero_le) (Finset.mem_univ q)).trans_lt hfin_sum
    by_contra htop
    rw [eq_top_iff.mpr (not_lt.mp htop),
      ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (F.angleCellLength_pos q)).ne')] at hlt
    exact lt_irrefl _ hlt
  · rw [norm_sq_eq_integral_sq g, integral_sparseSinogramMeasure F hg_sq]; simp only [smul_eq_mul]

private lemma memLp_sparseRadon (F : SparseAngleSet) (f : ImageL2) :
    MemLp (sparseRadonFn F f) 2 (sparseSinogramMeasure F) ∧
    ∫ ps, (sparseRadonFn F f ps) ^ 2 ∂(sparseSinogramMeasure F) ≤ 2 * Real.pi * ‖f‖ ^ 2 := by
  have h_eq : sparseRadonFn F f = sparseRadonFn F (liftToPlane f) := by
    ext ps; simp [sparseRadonFn_apply, liftToPlane_def, Set.indicator_indicator]
  have hmeas : AEStronglyMeasurable (sparseRadonFn F f) (sparseSinogramMeasure F) := by
    rw [h_eq]; exact aestronglyMeasurable_sparseRadonFn F (memLp_liftToPlane f).aestronglyMeasurable
  refine memLp_two_of_lintegral_le hmeas (by positivity) ?_
  rw [lintegral_sparseSinogramMeasure F _
    ((hmeas.stronglyMeasurable_mk.measurable.pow_const 2).eNorm)]
  refine (Finset.sum_le_sum
    (g := fun q ↦ ENNReal.ofReal (F.angleCellLength q) * ENNReal.ofReal (2 * ‖f‖ ^ 2))
    fun q _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq ?_
  · have hslice := integral_radonFn_sq_le (memLp_liftToPlane f)
      (fun _ hx ↦ liftToPlane_of_notMem f hx) (F.phi q)
    have hc : (∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖(hmeas.mk (sparseRadonFn F f) (F.phi q, s)) ^ 2‖ₑ) =
        ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖(radonFn (liftToPlane f) (F.phi q) s) ^ 2‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [sparseSinogram_slice_ae_eq hmeas.ae_eq_mk q,
        ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      rw [← hs, sparseRadonFn_phi_eq F f q hsIoo, ← liftToPlane_def]
    rw [hc, ← ofReal_integral_norm_eq_lintegral_eNorm hslice.1.integrableOn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)),
      ← norm_liftToPlane_sq f]
    exact hslice.2
  · simp_rw [← ENNReal.ofReal_mul (F.angleCellLength_pos _).le]
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦
      mul_nonneg (F.angleCellLength_pos q).le (by positivity),
      ← Finset.sum_mul, F.sum_angleCellLength]
    congr 1; ring

private lemma sparseRadon_map_add (F : SparseAngleSet) (f₁ f₂ : ImageL2) :
    (memLp_sparseRadon F (f₁ + f₂)).1.toLp (sparseRadonFn F (f₁ + f₂ : ImageL2)) =
      (memLp_sparseRadon F f₁).1.toLp (sparseRadonFn F f₁) +
        (memLp_sparseRadon F f₂).1.toLp (sparseRadonFn F f₂) := by
  rw [← MemLp.toLp_add (memLp_sparseRadon F f₁).1 (memLp_sparseRadon F f₂).1]
  refine MemLp.toLp_congr _ _ ?_
  let hm1 := (memLp_sparseRadon F (f₁ + f₂)).1.aestronglyMeasurable
  let hm2 := ((memLp_sparseRadon F f₁).1.add (memLp_sparseRadon F f₂).1).aestronglyMeasurable
  have hmk_eq := (sparseSinogram_ae_iff F (measurableSet_eq_fun
    hm1.stronglyMeasurable_mk.measurable hm2.stronglyMeasurable_mk.measurable)).mpr fun q ↦ by
    have hae_Ioo : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), s ∈ Set.Ioo (-1 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [sparseSinogram_slice_ae_eq hm1.ae_eq_mk q,
      sparseSinogram_slice_ae_eq hm2.ae_eq_mk q,
      ae_restrict_of_ae (radonFn_liftToPlane_add_ae f₁ f₂ (F.phi q)), hae_Ioo]
      with _ hs1 hs2 hadd hsIoo
    rw [← hs1, ← hs2, Pi.add_apply, sparseRadonFn_phi_eq F _ q hsIoo,
      sparseRadonFn_phi_eq F _ q hsIoo, sparseRadonFn_phi_eq F _ q hsIoo,
      ← liftToPlane_def, ← liftToPlane_def, ← liftToPlane_def, hadd]
  exact Filter.EventuallyEq.trans hm1.ae_eq_mk
    (Filter.EventuallyEq.trans hmk_eq hm2.ae_eq_mk.symm)

private lemma sparseRadon_map_smul (F : SparseAngleSet) (c : ℝ) (f : ImageL2) :
    (memLp_sparseRadon F (c • f)).1.toLp (sparseRadonFn F (c • f : ImageL2)) =
      c • (memLp_sparseRadon F f).1.toLp (sparseRadonFn F f) := by
  rw [← MemLp.toLp_const_smul c (memLp_sparseRadon F f).1]
  refine MemLp.toLp_congr _ _ ?_
  have hsmul : liftToPlane (c • f) =ᵐ[volume] fun x ↦ c * liftToPlane f x := by
    filter_upwards [liftToPlane_congr_ae (c • f) (Lp.coeFn_smul c f)] with x hx
    rw [hx]; by_cases hmem : x ∈ radonSpatialDomain <;> simp [liftToPlane_apply, hmem]
  let hm1 := (memLp_sparseRadon F (c • f)).1.aestronglyMeasurable
  let hm2 := ((memLp_sparseRadon F f).1.const_smul c).aestronglyMeasurable
  have hmk_eq := (sparseSinogram_ae_iff F (measurableSet_eq_fun
    hm1.stronglyMeasurable_mk.measurable hm2.stronglyMeasurable_mk.measurable)).mpr fun q ↦ by
    have hae_Ioo : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), s ∈ Set.Ioo (-1 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [sparseSinogram_slice_ae_eq hm1.ae_eq_mk q,
      sparseSinogram_slice_ae_eq hm2.ae_eq_mk q,
      ae_restrict_of_ae (radonFn_congr_ae hsmul (F.phi q)), hae_Ioo]
      with _ hs1 hs2 hsc hsIoo
    rw [← hs1, ← hs2, Pi.smul_apply, smul_eq_mul, sparseRadonFn_phi_eq F _ q hsIoo,
      sparseRadonFn_phi_eq F _ q hsIoo, ← liftToPlane_def, ← liftToPlane_def, hsc,
      radonFn_eq_integral_lineParam, radonFn_eq_integral_lineParam, integral_const_mul]
  exact Filter.EventuallyEq.trans hm1.ae_eq_mk
    (Filter.EventuallyEq.trans hmk_eq hm2.ae_eq_mk.symm)

/-- Bounded continuous sparse-angle Radon operator
$\mathcal{R}_{\mathbb{F}} : L^2(\Omega) \to L^2(\mathcal{S}_{\mathbb{F}})$. -/
noncomputable def sparseRadonCLM (F : SparseAngleSet) : ImageL2 →L[ℝ] SparseSinogramL2 F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_sparseRadon F f).1.toLp (sparseRadonFn F f)
      map_add' := sparseRadon_map_add F
      map_smul' := fun c f ↦ by simp only [RingHom.id_apply]; exact sparseRadon_map_smul F c f }
    (Real.sqrt (2 * Real.pi))
    (fun f ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_toLp_sq, mul_pow, Real.sq_sqrt (by positivity)]; exact (memLp_sparseRadon F f).2)

/-- Almost-everywhere evaluation of `sparseRadonCLM`. -/
theorem coeFn_sparseRadonCLM (F : SparseAngleSet) (f : ImageL2) :
    sparseRadonCLM F f =ᵐ[sparseSinogramMeasure F] sparseRadonFn F f :=
  (memLp_sparseRadon F f).1.coeFn_toLp

/-- Operator norm bound `‖sparseRadonCLM F‖ ≤ √(2π)`. -/
theorem norm_sparseRadonCLM_le (F : SparseAngleSet) :
    ‖sparseRadonCLM F‖ ≤ Real.sqrt (2 * Real.pi) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

private lemma memLp_sparseSlice_pullback (φ : ℝ) {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ u ⟪x, radonDir φ⟫_ℝ) 2
      (volume.restrict radonSpatialDomain) ∧
    ∫ x in radonSpatialDomain, (u ⟪x, radonDir φ⟫_ℝ) ^ 2 ≤
      2 * ∫ s in Set.Ioo (-1 : ℝ) 1, (u s) ^ 2 := by
  have hqmp := quasiMeasurePreserving_inner_radonDir φ
  have hmeas := hu.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  let umk := hu.aestronglyMeasurable.mk u
  have humk_meas : Measurable umk := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have humk_sq : IntegrableOn (fun s ↦ (umk s) ^ 2) (Set.Ioo (-1 : ℝ) 1) volume :=
    ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu).congr
      (hu.aestronglyMeasurable.ae_eq_mk.mono fun _ hs ↦ congrArg (· ^ 2) hs)
  refine memLp_two_of_lintegral_le hmeas
    (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)) ?_
  have hc : (∫⁻ x in radonSpatialDomain, ‖(hmeas.mk _ x) ^ 2‖ₑ) =
      ∫⁻ x in radonSpatialDomain, ‖(umk ⟪x, radonDir φ⟫_ℝ) ^ 2‖ₑ :=
    lintegral_congr_ae
      ((hmeas.ae_eq_mk.symm.trans (hqmp.ae_eq_comp hu.aestronglyMeasurable.ae_eq_mk)).mono
        fun _ hx ↦ congrArg (fun r : ℝ ↦ ‖r ^ 2‖ₑ) hx)
  rw [hc]; refine (setLIntegral_radonSpatialDomain_comp_inner_le
    (((humk_meas.pow_const 2).eNorm).comp measurable_snd) φ).trans_eq ?_
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ← ofReal_integral_norm_eq_lintegral_eNorm humk_sq]
  congr 2; exact integral_congr_ae (hu.aestronglyMeasurable.ae_eq_mk.mono fun _ hs ↦ by
    dsimp only [umk]; rw [← hs, Real.norm_of_nonneg (sq_nonneg _)])

private lemma memLp_sparseBackprojection (F : SparseAngleSet) (g : SparseSinogramL2 F) :
    MemLp (sparseBackprojectionFn F g) 2 (volume.restrict radonSpatialDomain) ∧
    ∫ x in radonSpatialDomain, (sparseBackprojectionFn F g x) ^ 2 ≤ 2 * Real.pi * ‖g‖ ^ 2 := by
  rcases memLp_sparseSinogram_slice F g with ⟨hslice, hsum_norm⟩
  have hmem : MemLp (sparseBackprojectionFn F g) 2 (volume.restrict radonSpatialDomain) := by
    rw [sparseBackprojectionFn_def]
    exact memLp_finsetSum Finset.univ fun q _ ↦
      (memLp_sparseSlice_pullback (F.phi q) (hslice q)).1.const_mul (F.angleCellLength q)
  refine ⟨hmem, ?_⟩
  have hcs : ∀ x : EuclideanSpace ℝ (Fin 2), (sparseBackprojectionFn F g x) ^ 2 ≤
      Real.pi * ∑ q : Fin F.nphi, F.angleCellLength q *
        (g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)) ^ 2 := fun x ↦ by
    rw [sparseBackprojectionFn_apply, ← F.sum_angleCellLength,
      show (∑ q : Fin F.nphi, F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)) =
        ∑ q : Fin F.nphi, Real.sqrt (F.angleCellLength q) *
          (Real.sqrt (F.angleCellLength q) * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)) from
        Finset.sum_congr rfl fun q _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (F.angleCellLength_pos q).le]]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun q _ ↦ Real.sq_sqrt (F.angleCellLength_pos q).le
    · exact Finset.sum_congr rfl fun q _ ↦ by
        rw [mul_pow, Real.sq_sqrt (F.angleCellLength_pos q).le]
  have hint_rhs : ∀ q : Fin F.nphi, Integrable
      (fun x ↦ F.angleCellLength q * (g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)) ^ 2)
      (volume.restrict radonSpatialDomain) := fun q ↦
    ((memLp_two_iff_integrable_sq
      (memLp_sparseSlice_pullback (F.phi q) (hslice q)).1.aestronglyMeasurable).mp
      (memLp_sparseSlice_pullback (F.phi q) (hslice q)).1).const_mul (F.angleCellLength q)
  refine (integral_mono ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem)
    ((integrable_finsetSum Finset.univ fun q _ ↦ hint_rhs q).const_mul Real.pi) hcs).trans ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ hint_rhs q,
    show (∑ q : Fin F.nphi, ∫ x in radonSpatialDomain, F.angleCellLength q *
      (g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)) ^ 2) = ∑ q : Fin F.nphi, F.angleCellLength q *
      ∫ x in radonSpatialDomain, (g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
    (memLp_sparseSlice_pullback (F.phi q) (hslice q)).2 (F.angleCellLength_pos q).le)
    Real.pi_pos.le).trans_eq ?_
  rw [show (∑ q : Fin F.nphi,
        F.angleCellLength q * (2 * ∫ s in Set.Ioo (-1 : ℝ) 1, (g (F.phi q, s)) ^ 2)) =
      2 * ∑ q : Fin F.nphi,
        F.angleCellLength q * ∫ s in Set.Ioo (-1 : ℝ) 1, (g (F.phi q, s)) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_norm]; ring

/-- Bounded continuous sparse-angle backprojection operator
$\mathcal{R}_{\mathbb{F}}^* : L^2(\mathcal{S}_{\mathbb{F}}) \to L^2(\Omega)$. -/
noncomputable def sparseBackprojectionCLM (F : SparseAngleSet) :
    SparseSinogramL2 F →L[ℝ] ImageL2 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_sparseBackprojection F g).1.toLp (sparseBackprojectionFn F g)
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add (memLp_sparseBackprojection F g₁).1
          (memLp_sparseBackprojection F g₂).1]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_all_iff.mpr fun q : Fin F.nphi ↦
          (quasiMeasurePreserving_inner_radonDir (F.phi q)).ae_eq_comp
            (sparseSinogram_slice_ae_eq (Lp.coeFn_add g₁ g₂) q)] with _ hx
        simp only [sparseBackprojectionFn_apply, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by
          have hxq := hx q; dsimp only [Function.comp_apply, Pi.add_apply] at hxq
          rw [hxq, mul_add]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_sparseBackprojection F g).1]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_all_iff.mpr fun q : Fin F.nphi ↦
          (quasiMeasurePreserving_inner_radonDir (F.phi q)).ae_eq_comp
            (sparseSinogram_slice_ae_eq (Lp.coeFn_smul c g) q)] with _ hx
        simp only [sparseBackprojectionFn_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by
          have hxq := hx q; dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hxq
          rw [hxq]; ring }
    (Real.sqrt (2 * Real.pi))
    (fun g ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_toLp_sq, mul_pow, Real.sq_sqrt (by positivity)]
      exact (memLp_sparseBackprojection F g).2)

/-- Almost-everywhere evaluation of `sparseBackprojectionCLM`. -/
theorem coeFn_sparseBackprojectionCLM (F : SparseAngleSet) (g : SparseSinogramL2 F) :
    sparseBackprojectionCLM F g =ᵐ[volume.restrict radonSpatialDomain] sparseBackprojectionFn F g :=
  (memLp_sparseBackprojection F g).1.coeFn_toLp

/-- Operator norm bound `‖sparseBackprojectionCLM F‖ ≤ √(2π)`. -/
theorem norm_sparseBackprojectionCLM_le (F : SparseAngleSet) :
    ‖sparseBackprojectionCLM F‖ ≤ Real.sqrt (2 * Real.pi) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end SliceEstimatesAndContinuousOperators

section AdjointnessAndConsistency

private lemma single_angle_duality {f : ImageL2} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (φ : ℝ) :
    ∫ s in Set.Ioo (-1 : ℝ) 1, radonFn (liftToPlane f) φ s * u s =
      ∫ x in radonSpatialDomain, f x * u ⟪x, radonDir φ⟫_ℝ := by
  let u₀ : ℝ → ℝ := Set.indicator (Set.Ioo (-1 : ℝ) 1) u
  have hpull_mem : MemLp (Set.indicator radonSpatialDomain (fun x ↦ u₀ ⟪x, radonDir φ⟫_ℝ)) 2
      volume := by
    have hind_eq : Set.indicator radonSpatialDomain (fun x ↦ u₀ ⟪x, radonDir φ⟫_ℝ) =
        Set.indicator radonSpatialDomain (fun x ↦ u ⟪x, radonDir φ⟫_ℝ) := by
      ext x; by_cases hx : x ∈ radonSpatialDomain
      · simp [Set.indicator_of_mem hx, u₀, Set.indicator_of_mem (inner_radonDir_mem_Ioo hx φ)]
      · simp [Set.indicator_of_notMem hx]
    rw [hind_eq, memLp_indicator_iff_restrict measurableSet_radonSpatialDomain.nullMeasurableSet]
    exact (memLp_sparseSlice_pullback φ hu).1
  have hprod_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ liftToPlane f x * u₀ ⟪x, radonDir φ⟫_ℝ) volume := by
    refine ((memLp_liftToPlane f).integrable_mul hpull_mem).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ radonSpatialDomain <;> simp [liftToPlane_apply, hx]
  have hmp := measurePreserving_planarFrameEquiv (unitCircleMap φ)
  have hframe_int : Integrable
      (fun p : ℝ × ℝ ↦ liftToPlane f (planarFrameEquiv (unitCircleMap φ) p) * u₀ p.1)
      (volume.prod volume) := by
    rw [show (fun p : ℝ × ℝ ↦ liftToPlane f (planarFrameEquiv (unitCircleMap φ) p) * u₀ p.1) =
        (fun x ↦ liftToPlane f x * u₀ ⟪x, radonDir φ⟫_ℝ) ∘ planarFrameEquiv (unitCircleMap φ) from
      funext fun _ ↦ by simp only [Function.comp_apply, inner_planarFrameEquiv_radonDir]]
    exact (hmp.integrable_comp_emb (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding).mpr
      hprod_int
  have hrhs : ∫ x in radonSpatialDomain, f x * u ⟪x, radonDir φ⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin 2), liftToPlane f x * u₀ ⟪x, radonDir φ⟫_ℝ := by
    rw [← integral_indicator measurableSet_radonSpatialDomain]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ radonSpatialDomain
    · simp [liftToPlane_apply, Set.indicator_of_mem hx, u₀,
        Set.indicator_of_mem (inner_radonDir_mem_Ioo hx φ)]
    · simp [liftToPlane_apply, Set.indicator_of_notMem hx]
  have hlhs : ∫ s in Set.Ioo (-1 : ℝ) 1, radonFn (liftToPlane f) φ s * u s =
      ∫ s : ℝ, radonFn (liftToPlane f) φ s * u₀ s := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [u₀, hs]
  rw [hrhs, hlhs, ← hmp.integral_comp (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding
    (fun x ↦ liftToPlane f x * u₀ ⟪x, radonDir φ⟫_ℝ)]
  simp only [inner_planarFrameEquiv_radonDir]; rw [integral_prod _ hframe_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [planarFrameEquiv_unitCircleMap_apply, integral_mul_const,
      radonFn_eq_integral_lineParam])

/-- Inner product duality
$\langle \mathcal{R}_{\mathcal{A}} f, g \rangle_{L^2(\mathcal{S}_{\mathcal{A}})} =
\langle f, \mathcal{R}_{\mathcal{A}}^* g \rangle_{L^2(\Omega)}$. -/
theorem inner_limitedRadonCLM_eq {a b : ℝ} (hab : a ≤ b) (f : ImageL2)
    (g : LimitedSinogramL2 a b) :
    ⟪limitedRadonCLM a b hab f, g⟫_ℝ = ⟪f, limitedBackprojectionCLM a b hab g⟫_ℝ := by
  let G₀ : ℝ × ℝ → ℝ := g; let hg := Set.indicator (limitedSinogramDomain a b) G₀
  have hmem_g : MemLp hg 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_limitedSinogramDomain a b).nullMeasurableSet).mpr
      (Lp.memLp g)
  have hlhs_eq : ⟪limitedRadonCLM a b hab f, g⟫_ℝ =
      ∫ ps in limitedSinogramDomain a b, radonFn (liftToPlane f) ps.1 ps.2 * G₀ ps := by
    rw [L2.inner_def]
    exact integral_congr_ae ((coeFn_limitedRadonCLM a b hab f).mono fun _ hps ↦ by
      dsimp only; rw [hps, ← liftToPlane_def, RCLike.inner_apply, conj_trivial, mul_comm])
  have hrhs_eq : ⟪f, limitedBackprojectionCLM a b hab g⟫_ℝ =
      ∫ x in radonSpatialDomain, f x * limitedBackprojectionFn a b hg x := by
    rw [L2.inner_def]
    exact integral_congr_ae ((coeFn_limitedBackprojectionCLM a b hab g).mono fun _ hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
  have hprod_left : IntegrableOn (fun ps : ℝ × ℝ ↦ radonFn (liftToPlane f) ps.1 ps.2 * G₀ ps)
      (Set.Ico a b ×ˢ Set.Ioo (-1 : ℝ) 1) (volume.prod volume) := by
    have h0 : IntegrableOn (fun ps : ℝ × ℝ ↦ radonFn (liftToPlane f) ps.1 ps.2 * G₀ ps)
        (limitedSinogramDomain a b) volume :=
      (memLp_limitedRadon a b hab f).1.integrable_mul (Lp.memLp g)
    simpa only [limitedSinogramDomain_def, Measure.volume_eq_prod] using h0
  have hprod_right : Integrable
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f q.1 * hg (q.2, ⟪q.1, radonDir q.2⟫_ℝ))
      ((volume.restrict radonSpatialDomain).prod (volume.restrict (Set.Ico a b))) := by
    refine ((((memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable).mp
      (Lp.memLp f)).mul_prod (integrable_const (1 : ℝ))).add
      (integrable_backproj_pullback a b hmem_g).1).mono'
      (((Lp.memLp f).aestronglyMeasurable.comp_fst).mul
        (hmem_g.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_bpMap a b)))
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |f q.1| * |hg (q.2, ⟪q.1, radonDir q.2⟫_ℝ)| ≤
      (f q.1) ^ 2 * 1 + (hg (q.2, ⟪q.1, radonDir q.2⟫_ℝ)) ^ 2
    nlinarith [sq_abs (f q.1), sq_abs (hg (q.2, ⟪q.1, radonDir q.2⟫_ℝ)),
      sq_nonneg (|f q.1| - |hg (q.2, ⟪q.1, radonDir q.2⟫_ℝ)|)]
  have hg_slice : ∀ᵐ φ ∂(volume.restrict (Set.Ico a b)),
      MemLp (fun s ↦ G₀ (φ, s)) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    have hg_prod : Integrable (fun ps : ℝ × ℝ ↦ (G₀ ps) ^ 2)
        ((volume.restrict (Set.Ico a b)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
      have h0 : IntegrableOn (fun ps ↦ (G₀ ps) ^ 2) (limitedSinogramDomain a b) volume :=
        (memLp_two_iff_integrable_sq (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
      simpa only [IntegrableOn, limitedSinogramDomain_def, Measure.volume_eq_prod,
        ← Measure.prod_restrict] using h0
    have haesm_prod : AEStronglyMeasurable G₀
        ((volume.restrict (Set.Ico a b)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
      have h0 : AEStronglyMeasurable G₀ (volume.restrict (limitedSinogramDomain a b)) :=
        (Lp.memLp g).aestronglyMeasurable
      simpa only [limitedSinogramDomain_def, Measure.volume_eq_prod,
        ← Measure.prod_restrict] using h0
    have hae_mk : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Set.Ico a b)).prod
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)), G₀ z = haesm_prod.mk G₀ z := haesm_prod.ae_eq_mk
    filter_upwards [hg_prod.prod_right_ae, Measure.ae_ae_of_ae_prod hae_mk] with φ hφ_int hφ_mk
    exact (memLp_two_iff_integrable_sq (((haesm_prod.stronglyMeasurable_mk.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).congr
      (Filter.EventuallyEq.symm hφ_mk))).mpr hφ_int
  have hrhs_swap : (∫ x in radonSpatialDomain, f x * limitedBackprojectionFn a b hg x) =
      ∫ φ in Set.Ico a b, ∫ x in radonSpatialDomain, f x * hg (φ, ⟪x, radonDir φ⟫_ℝ) := by
    have hcongr : (∫ x in radonSpatialDomain, f x * limitedBackprojectionFn a b hg x) =
        ∫ x in radonSpatialDomain, ∫ φ in Set.Ico a b, f x * hg (φ, ⟪x, radonDir φ⟫_ℝ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [limitedBackprojectionFn_apply, integral_const_mul])
    rw [hcongr, ← integral_prod
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f q.1 * hg (q.2, ⟪q.1, radonDir q.2⟫_ℝ))
      hprod_right, integral_prod_symm _ hprod_right]
  rw [hlhs_eq, hrhs_eq, limitedSinogramDomain_def, Measure.volume_eq_prod,
    setIntegral_prod _ hprod_left, hrhs_swap]
  refine integral_congr_ae ?_
  filter_upwards [hg_slice, ae_restrict_mem measurableSet_Ico] with φ hφ_mem hφ_Ico
  rw [single_angle_duality hφ_mem φ]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_radonSpatialDomain).mono fun x hx ↦ ?_)
  have hmem_sino : (φ, ⟪x, radonDir φ⟫_ℝ) ∈ limitedSinogramDomain a b :=
    (mem_limitedSinogramDomain_iff a b _).mpr ⟨hφ_Ico, inner_radonDir_mem_Ioo hx φ⟩
  dsimp only [hg, G₀]; rw [Set.indicator_of_mem hmem_sino]

/-- Hilbert-space adjointness $\mathcal{R}_{\mathcal{A}}^\dagger = \mathcal{R}_{\mathcal{A}}^*$. -/
theorem adjoint_limitedRadonCLM {a b : ℝ} (hab : a ≤ b) :
    ContinuousLinearMap.adjoint (limitedRadonCLM a b hab) = limitedBackprojectionCLM a b hab := by
  ext g : 1; exact ext_inner_left ℝ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_limitedRadonCLM_eq]

/-- Full-angle inner product duality $\langle \mathcal{R} f, g \rangle_{L^2(\mathcal{S})} =
\langle f, \mathcal{R}^* g \rangle_{L^2(\Omega)}$. -/
theorem inner_radonCLM_eq (f : ImageL2) (g : SinogramL2) :
    ⟪radonCLM f, g⟫_ℝ = ⟪f, backprojectionCLM g⟫_ℝ := by
  rw [radonCLM_def, backprojectionCLM_def]; exact inner_limitedRadonCLM_eq Real.pi_pos.le f g

/-- Full-angle Hilbert-space adjointness $\mathcal{R}^\dagger = \mathcal{R}^*$. -/
theorem adjoint_radonCLM : ContinuousLinearMap.adjoint radonCLM = backprojectionCLM := by
  rw [radonCLM_def, backprojectionCLM_def]; exact adjoint_limitedRadonCLM Real.pi_pos.le

/-- Sparse-angle inner product duality $\langle \mathcal{R}_{\mathbb{F}} f, g \rangle =
\langle f, \mathcal{R}_{\mathbb{F}}^* g \rangle$. -/
theorem inner_sparseRadonCLM_eq (F : SparseAngleSet) (f : ImageL2) (g : SparseSinogramL2 F) :
    ⟪sparseRadonCLM F f, g⟫_ℝ = ⟪f, sparseBackprojectionCLM F g⟫_ℝ := by
  rcases memLp_sparseSinogram_slice F g with ⟨hslice, _⟩
  have hprod_int := (memLp_sparseRadon F f).1.integrable_mul (Lp.memLp g)
  have hterm_int : ∀ q : Fin F.nphi, Integrable
      (fun x ↦ f x * (F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)))
      (volume.restrict radonSpatialDomain) := fun q ↦
    (Lp.memLp f).integrable_mul
      ((memLp_sparseSlice_pullback (F.phi q) (hslice q)).1.const_mul (F.angleCellLength q))
  have hlhs : ⟪sparseRadonCLM F f, g⟫_ℝ =
      ∫ ps, sparseRadonFn F f ps * g ps ∂(sparseSinogramMeasure F) := by
    rw [L2.inner_def]
    exact integral_congr_ae ((coeFn_sparseRadonCLM F f).mono fun _ hps ↦ by
      dsimp only; rw [hps, RCLike.inner_apply, conj_trivial, mul_comm])
  have hrhs : ⟪f, sparseBackprojectionCLM F g⟫_ℝ =
      ∫ x in radonSpatialDomain, f x * sparseBackprojectionFn F g x := by
    rw [L2.inner_def]
    exact integral_congr_ae ((coeFn_sparseBackprojectionCLM F g).mono fun _ hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
  have hprod_int' : Integrable (fun ps : ℝ × ℝ ↦ sparseRadonFn F f ps * g ps)
      (sparseSinogramMeasure F) := hprod_int
  rw [hlhs, hrhs, integral_sparseSinogramMeasure F hprod_int']; simp only [smul_eq_mul]
  rw [show (fun x ↦ f x * sparseBackprojectionFn F g x) = fun x ↦ ∑ q : Fin F.nphi,
      f x * (F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)) from
      funext fun _ ↦ by rw [sparseBackprojectionFn_apply, Finset.mul_sum],
    integral_finsetSum Finset.univ fun q _ ↦ hterm_int q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show (fun x ↦ f x * (F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ))) =
      fun x ↦ F.angleCellLength q * (f x * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)) from
      funext fun _ ↦ by ring, integral_const_mul, ← single_angle_duality (hslice q) (F.phi q)]
  exact congrArg (F.angleCellLength q * ·)
    (integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun _ hsIoo ↦ by dsimp only; rw [sparseRadonFn_phi_eq F f q hsIoo, ← liftToPlane_def]))

/-- Sparse-angle Hilbert-space adjointness
$\mathcal{R}_{\mathbb{F}}^\dagger = \mathcal{R}_{\mathbb{F}}^*$. -/
theorem adjoint_sparseRadonCLM (F : SparseAngleSet) :
    ContinuousLinearMap.adjoint (sparseRadonCLM F) = sparseBackprojectionCLM F := by
  ext g : 1; exact ext_inner_left ℝ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sparseRadonCLM_eq]

/-- Zero-order angular consistency: for every integrable $f$ on $\Omega$ and angle $\phi$,
$\int_{-1}^1 R(\chi_\Omega f)(\phi, s)\,ds = \int_\Omega f(x)\,dx$. -/
theorem integral_radonFn_eq_setIntegral_spatialDomain {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f radonSpatialDomain volume) (φ : ℝ) :
    ∫ s in Set.Ioo (-1 : ℝ) 1, radonFn (Set.indicator radonSpatialDomain f) φ s =
      ∫ x in radonSpatialDomain, f x := by
  let h := Set.indicator radonSpatialDomain f
  have hmp := measurePreserving_planarFrameEquiv (unitCircleMap φ)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ h (planarFrameEquiv (unitCircleMap φ) p))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding).mpr
      ((integrable_indicator_iff measurableSet_radonSpatialDomain).mpr hf)
  have hlhs : (∫ s in Set.Ioo (-1 : ℝ) 1, radonFn h φ s) = ∫ s : ℝ, radonFn h φ s := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs,
        radonFn_eq_zero_of_notMem_Ioo (fun _ hx ↦ Set.indicator_of_notMem hx _) φ hs]
  rw [hlhs, ← integral_indicator measurableSet_radonSpatialDomain,
    ← hmp.integral_comp (planarFrameEquiv (unitCircleMap φ)).measurableEmbedding h,
    integral_prod _ hprod]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [radonFn_eq_integral_lineParam, planarFrameEquiv_unitCircleMap_apply])

/-- Zero-order data consistency across projection angles:
$\int_{-1}^1 R(\chi_\Omega f)(\phi_1, s)\,ds = \int_{-1}^1 R(\chi_\Omega f)(\phi_2, s)\,ds$. -/
theorem integral_radonFn_angle_invariant {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f radonSpatialDomain volume) (φ₁ φ₂ : ℝ) :
    ∫ s in Set.Ioo (-1 : ℝ) 1, radonFn (Set.indicator radonSpatialDomain f) φ₁ s =
      ∫ s in Set.Ioo (-1 : ℝ) 1, radonFn (Set.indicator radonSpatialDomain f) φ₂ s := by
  rw [integral_radonFn_eq_setIntegral_spatialDomain hf φ₁,
    integral_radonFn_eq_setIntegral_spatialDomain hf φ₂]

/-- Backprojection of the constant unit sinogram on $\mathcal{S}$ equals $\pi$ on $\Omega$. -/
theorem backprojectionFn_const_one (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ radonSpatialDomain) :
    backprojectionFn (Set.indicator sinogramDomain 1) x = Real.pi := by
  rw [backprojectionFn_apply, integral_congr_ae ((ae_restrict_mem measurableSet_Ico).mono
    fun φ hφ ↦ show Set.indicator sinogramDomain (1 : ℝ × ℝ → ℝ) (φ, ⟪x, radonDir φ⟫_ℝ) = 1 from
      Set.indicator_of_mem ((mem_sinogramDomain_iff _).mpr ⟨hφ, inner_radonDir_mem_Ioo hx φ⟩) _),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal Real.pi_pos.le]

end AdjointnessAndConsistency

end Papers.arxiv_2503_03069
