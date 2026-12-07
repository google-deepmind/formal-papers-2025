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

public import Papers.arxiv_2512_23807.WaveBoxSpace

import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spectral Duhamel Modal Calculus and Modal $L^2(Q)$ Projections

This module develops the global $C^1(\mathbb{R})$ extension of Duhamel harmonic-oscillator modes
and the orthogonal modal decomposition of source terms $f \in L^2(Q)$ for Marco Zank
(`arXiv:2512.23807v2`, Sections 1 and 3):

1. **Zero-extended temporal coefficients (`extTimeCoeff`)**: extends $s \mapsto \langle
   f(\cdot, s), \psi \rangle_{L^2(\Omega)}$ by zero outside $(0, T)$ so that `duhamelMode` and
   `duhamelDeriv` are globally $C^1(\mathbb{R})$ and $C^0(\mathbb{R})$ while agreeing with the
   $L^2(0, T)$ Duhamel formulas on $[0, T]$.
2. **Modal right-hand sides (`modalRhs`)**: projects $f \in L^2(Q)$ onto $\phi_k(x) \langle
   f(\cdot, t), \phi_k \rangle_{L^2(\Omega)}$ and proves Parseval series convergence
   $\sum_{k=0}^{M-1} \text{modalRhs}(f, \phi_k) \to f$ in $L^2(Q)$.

## Main declarations

* `Papers.«arxiv-2512.23807».extTimeCoeff`,
  `Papers.«arxiv-2512.23807».continuous_duhamelMode_ext`,
  `Papers.«arxiv-2512.23807».contDiff_duhamelMode_ext`,
  `Papers.«arxiv-2512.23807».deriv_duhamelMode_ext`,
  `Papers.«arxiv-2512.23807».hasWeakLineDerivOn_duhamelDeriv_ext`: global $C^1$ regularity and
  weak second derivative of extended Duhamel modes.
* `Papers.«arxiv-2512.23807».modalRhs`, `Papers.«arxiv-2512.23807».modalRhs_ae`,
  `Papers.«arxiv-2512.23807».inner_modalRhs_left`, `Papers.«arxiv-2512.23807».norm_sq_modalRhs`,
  `Papers.«arxiv-2512.23807».inner_modalRhs_eq_zero_of_ne`,
  `Papers.«arxiv-2512.23807».tendsto_sum_modalRhs`: orthogonal modal projection and Parseval
  series convergence in $L^2(Q)$.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 1, `zank:einf:VFH1` and `zank:einf:stab` (lines 64–74)
* Section 3, distributional wave operator $\square = \partial_{tt} - \Delta_x$ (lines 124–134)

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section SpectralCalculus

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Zero-extended temporal coefficient $s \mapsto \mathbf{1}_{(0, T)}(s) \langle f(\cdot, s),
\psi \rangle_{L^2(\Omega)}$ integrable on all of $\mathbb{R}$. -/
def extTimeCoeff (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) (s : ℝ) : ℝ :=
  Set.indicator (Ioo 0 T) (cylTimeCoeff f ψ) s

theorem extTimeCoeff_def (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) (s : ℝ) :
    extTimeCoeff f ψ s = Set.indicator (Ioo 0 T) (cylTimeCoeff f ψ) s := by
  rw [extTimeCoeff]

private lemma integrable_extTimeCoeff (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    Integrable (extTimeCoeff f ψ) volume :=
  (integrableOn_cylTimeCoeff f ψ).integrable_indicator measurableSet_Ioo

private lemma extTimeCoeff_eq_on_Ioo (f : L2Cylinder Omega T) (ψ : L2Spatial Omega)
    {s : ℝ} (hs : s ∈ Ioo 0 T) :
    extTimeCoeff f ψ s = cylTimeCoeff f ψ s :=
  Set.indicator_of_mem hs _

private lemma continuous_duhamelCosInt_ext (ω : ℝ) (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    Continuous (duhamelCosInt ω (extTimeCoeff f ψ)) := by
  have hint : Integrable (fun s ↦ Real.cos (ω * s) * extTimeCoeff f ψ s) volume :=
    (integrable_extTimeCoeff f ψ).bdd_mul (by fun_prop)
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have heq : duhamelCosInt ω (extTimeCoeff f ψ) =
      fun t ↦ ∫ s in (0 : ℝ)..t, Real.cos (ω * s) * extTimeCoeff f ψ s :=
    funext fun t ↦ duhamelCosInt_def ω (extTimeCoeff f ψ) t
  rw [heq]
  exact intervalIntegral.continuous_primitive (fun _ _ ↦ hint.intervalIntegrable) 0

private lemma continuous_duhamelSinInt_ext (ω : ℝ) (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    Continuous (duhamelSinInt ω (extTimeCoeff f ψ)) := by
  have hint : Integrable (fun s ↦ Real.sin (ω * s) * extTimeCoeff f ψ s) volume :=
    (integrable_extTimeCoeff f ψ).bdd_mul (by fun_prop)
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have heq : duhamelSinInt ω (extTimeCoeff f ψ) =
      fun t ↦ ∫ s in (0 : ℝ)..t, Real.sin (ω * s) * extTimeCoeff f ψ s :=
    funext fun t ↦ duhamelSinInt_def ω (extTimeCoeff f ψ) t
  rw [heq]
  exact intervalIntegral.continuous_primitive (fun _ _ ↦ hint.intervalIntegrable) 0

/-- Global continuity of the extended Duhamel harmonic-oscillator mode on $\mathbb{R}$. -/
theorem continuous_duhamelMode_ext (ω : ℝ) (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    Continuous (duhamelMode ω (extTimeCoeff f ψ)) := by
  have heq : duhamelMode ω (extTimeCoeff f ψ) =
      fun t ↦ (Real.sin (ω * t) / ω) * duhamelCosInt ω (extTimeCoeff f ψ) t -
        (Real.cos (ω * t) / ω) * duhamelSinInt ω (extTimeCoeff f ψ) t :=
    funext fun t ↦ duhamelMode_def ω (extTimeCoeff f ψ) t
  rw [heq]
  exact (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const ω).mul
    (continuous_duhamelCosInt_ext ω f ψ)).sub
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const ω).mul
      (continuous_duhamelSinInt_ext ω f ψ))

/-- Global continuity of the extended Duhamel velocity `duhamelDeriv` on $\mathbb{R}$. -/
theorem continuous_duhamelDeriv_ext (ω : ℝ) (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    Continuous (duhamelDeriv ω (extTimeCoeff f ψ)) := by
  have heq : duhamelDeriv ω (extTimeCoeff f ψ) =
      fun t ↦ Real.cos (ω * t) * duhamelCosInt ω (extTimeCoeff f ψ) t +
        Real.sin (ω * t) * duhamelSinInt ω (extTimeCoeff f ψ) t :=
    funext fun t ↦ duhamelDeriv_def ω (extTimeCoeff f ψ) t
  rw [heq]
  exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
    (continuous_duhamelCosInt_ext ω f ψ)).add
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (continuous_duhamelSinInt_ext ω f ψ))

private lemma hasWeakLineDerivOn_mul_of_contDiff_ext {Ω : Opens ℝ} {ψ ψ' u u' : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ' : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hu : HasWeakLineDerivOn volume Ω u u' 1) :
    HasWeakLineDerivOn volume Ω (fun t ↦ ψ t * u t) (fun t ↦ ψ t * u' t + ψ' t * u t) 1 := by
  refine (hu.contDiff_smul hψ).congr_ae_deriv (Eventually.of_forall fun t ↦ ?_)
  simp [(hψ' t).hasFDerivAt.fderiv]

private lemma duhamelMode_ext_eq_integral_duhamelDeriv {ω : ℝ} (hω : 0 < ω)
    (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) (t : ℝ) :
    duhamelMode ω (extTimeCoeff f ψ) t =
      ∫ s in (0 : ℝ)..t, duhamelDeriv ω (extTimeCoeff f ψ) s := by
  let a := min 0 t - 1
  let b := max 0 t + 1
  have h0_mem : (0 : ℝ) ∈ Ioo a b := ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
  have ht_mem : t ∈ Ioo a b := ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  have hcos_int : IntegrableOn (fun s ↦ Real.cos (ω * s) * extTimeCoeff f ψ s) (Ioo a b) volume :=
    ((integrable_extTimeCoeff f ψ).bdd_mul (by fun_prop)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).integrableOn
  have hsin_int : IntegrableOn (fun s ↦ Real.sin (ω * s) * extTimeCoeff f ψ s) (Ioo a b) volume :=
    ((integrable_extTimeCoeff f ψ).bdd_mul (by fun_prop)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).integrableOn
  have hC : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (duhamelCosInt ω (extTimeCoeff f ψ))
      (fun s ↦ Real.cos (ω * s) * extTimeCoeff f ψ s) 1 := by
    have heq : duhamelCosInt ω (extTimeCoeff f ψ) =
        fun r ↦ ∫ s in (0 : ℝ)..r, Real.cos (ω * s) * extTimeCoeff f ψ s :=
      funext fun r ↦ duhamelCosInt_def ω (extTimeCoeff f ψ) r
    rw [heq]
    exact hasWeakLineDerivOn_intervalIntegral hcos_int.locallyIntegrableOn h0_mem
  have hS : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (duhamelSinInt ω (extTimeCoeff f ψ))
      (fun s ↦ Real.sin (ω * s) * extTimeCoeff f ψ s) 1 := by
    have heq : duhamelSinInt ω (extTimeCoeff f ψ) =
        fun r ↦ ∫ s in (0 : ℝ)..r, Real.sin (ω * s) * extTimeCoeff f ψ s :=
      funext fun r ↦ duhamelSinInt_def ω (extTimeCoeff f ψ) r
    rw [heq]
    exact hasWeakLineDerivOn_intervalIntegral hsin_int.locallyIntegrableOn h0_mem
  have h1 := hasWeakLineDerivOn_mul_of_contDiff_ext (ψ := fun s ↦ Real.sin (ω * s) / ω)
    (ψ' := fun s ↦ Real.cos (ω * s)) (by fun_prop)
    (fun s ↦ by
      simpa [mul_div_cancel_right₀ _ hω.ne'] using
        (((hasDerivAt_id s).const_mul ω).sin).div_const ω) hC
  have h2 := hasWeakLineDerivOn_mul_of_contDiff_ext (ψ := fun s ↦ Real.cos (ω * s) / ω)
    (ψ' := fun s ↦ -Real.sin (ω * s)) (by fun_prop)
    (fun s ↦ by
      simpa [neg_div, mul_div_cancel_right₀ _ hω.ne'] using
        (((hasDerivAt_id s).const_mul ω).cos).div_const ω) hS
  have hweak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (duhamelMode ω (extTimeCoeff f ψ)) (duhamelDeriv ω (extTimeCoeff f ψ)) 1 := by
    have heq_m : duhamelMode ω (extTimeCoeff f ψ) =
        fun r ↦ (Real.sin (ω * r) / ω) * duhamelCosInt ω (extTimeCoeff f ψ) r -
          (Real.cos (ω * r) / ω) * duhamelSinInt ω (extTimeCoeff f ψ) r :=
      funext fun r ↦ duhamelMode_def ω (extTimeCoeff f ψ) r
    rw [heq_m]
    refine (h1.sub h2).congr_ae_deriv (Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.sub_apply, duhamelDeriv_def]
    ring
  have heq := hweak.integral_eq_sub
    ((continuous_duhamelDeriv_ext ω f ψ).integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
    (continuous_duhamelMode_ext ω f ψ).continuousOn EventuallyEq.rfl
    (Ioo_subset_Icc_self h0_mem) (Ioo_subset_Icc_self ht_mem)
  rw [duhamelMode_zero, sub_zero] at heq
  exact heq.symm

/-- Pointwise classical derivative of the zero-extended Duhamel mode everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_duhamelMode_ext {ω : ℝ} (hω : 0 < ω)
    (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) (t : ℝ) :
    HasDerivAt (duhamelMode ω (extTimeCoeff f ψ))
      (duhamelDeriv ω (extTimeCoeff f ψ) t) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((continuous_duhamelDeriv_ext ω f ψ).intervalIntegrable 0 t)
    ((continuous_duhamelDeriv_ext ω f ψ).stronglyMeasurableAtFilter _ _)
    (continuous_duhamelDeriv_ext ω f ψ).continuousAt
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact duhamelMode_ext_eq_integral_duhamelDeriv hω f ψ s

/-- Global $C^1(\mathbb{R})$ regularity of the zero-extended Duhamel mode for $\omega > 0$. -/
theorem contDiff_duhamelMode_ext {ω : ℝ} (hω : 0 < ω)
    (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    ContDiff ℝ 1 (duhamelMode ω (extTimeCoeff f ψ)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_duhamelMode_ext hω f ψ t).differentiableAt, ?_⟩
  have hderiv_eq : deriv (duhamelMode ω (extTimeCoeff f ψ)) =
      duhamelDeriv ω (extTimeCoeff f ψ) :=
    funext fun t ↦ (hasDerivAt_duhamelMode_ext hω f ψ t).deriv
  rw [hderiv_eq]
  exact continuous_duhamelDeriv_ext ω f ψ

/-- Pointwise identity `deriv (duhamelMode ω (extTimeCoeff f ψ)) t = duhamelDeriv ... t`. -/
theorem deriv_duhamelMode_ext {ω : ℝ} (hω : 0 < ω)
    (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) (t : ℝ) :
    deriv (duhamelMode ω (extTimeCoeff f ψ)) t = duhamelDeriv ω (extTimeCoeff f ψ) t :=
  (hasDerivAt_duhamelMode_ext hω f ψ t).deriv

private lemma duhamelTrigInt_ext_eq_lp (trig : ℝ → ℝ) (ω : ℝ) (f : L2Cylinder Omega T)
    (ψ : L2Spatial Omega) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, trig (ω * s) * extTimeCoeff f ψ s) =
      ∫ s in (0 : ℝ)..t,
        trig (ω * s) * ((memLp_cylTimeCoeff_and_sq_le f ψ).1.toLp (cylTimeCoeff f ψ)) s := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
    (memLp_cylTimeCoeff_and_sq_le f ψ).1.coeFn_toLp
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
  rw [extTimeCoeff_eq_on_Ioo f ψ (Ioo_subset_Ioo_right ht.2 hsIoo), hs]

/-- On $t \in [0, T]$, the zero-extended Duhamel mode agrees with the $L^2(0, T)$ Duhamel
representation. -/
theorem duhamelMode_ext_eq_lp {ω : ℝ} (f : L2Cylinder Omega T) (ψ : L2Spatial Omega)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    duhamelMode ω (extTimeCoeff f ψ) t =
      duhamelMode ω ((memLp_cylTimeCoeff_and_sq_le f ψ).1.toLp (cylTimeCoeff f ψ)) t := by
  rw [duhamelMode_def, duhamelMode_def, duhamelCosInt_def, duhamelCosInt_def,
    duhamelSinInt_def, duhamelSinInt_def,
    duhamelTrigInt_ext_eq_lp Real.cos ω f ψ ht, duhamelTrigInt_ext_eq_lp Real.sin ω f ψ ht]

/-- On $t \in [0, T]$, the zero-extended Duhamel velocity agrees with the $L^2(0, T)$ Duhamel
velocity representation. -/
theorem duhamelDeriv_ext_eq_lp {ω : ℝ} (f : L2Cylinder Omega T) (ψ : L2Spatial Omega)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    duhamelDeriv ω (extTimeCoeff f ψ) t =
      duhamelDeriv ω ((memLp_cylTimeCoeff_and_sq_le f ψ).1.toLp (cylTimeCoeff f ψ)) t := by
  rw [duhamelDeriv_def, duhamelDeriv_def, duhamelCosInt_def, duhamelCosInt_def,
    duhamelSinInt_def, duhamelSinInt_def,
    duhamelTrigInt_ext_eq_lp Real.cos ω f ψ ht, duhamelTrigInt_ext_eq_lp Real.sin ω f ψ ht]

/-- Weak derivative of `duhamelDeriv ω (extTimeCoeff f ψ)` on $(0, T)$ solving the forced
harmonic-oscillator equation $z'' + \omega^2 z = \langle f(\cdot, t), \psi \rangle_{L^2(\Omega)}$.
-/
theorem hasWeakLineDerivOn_duhamelDeriv_ext {ω : ℝ} (hω : 0 < ω)
    (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (duhamelDeriv ω (extTimeCoeff f ψ))
      (fun t ↦ -(ω ^ 2) * duhamelMode ω (extTimeCoeff f ψ) t + cylTimeCoeff f ψ t) 1 := by
  let gLp := (memLp_cylTimeCoeff_and_sq_le f ψ).1.toLp (cylTimeCoeff f ψ)
  have h := hasWeakLineDerivOn_duhamelDeriv (T := T) hω gLp
  refine (h.congr_ae ?_).congr_ae_deriv ?_
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
    exact (duhamelDeriv_ext_eq_lp f ψ (Ioo_subset_Icc_self ht)).symm
  · filter_upwards [(memLp_cylTimeCoeff_and_sq_le f ψ).1.coeFn_toLp,
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ht)] with t hgt ht
    rw [hgt, ← duhamelMode_ext_eq_lp f ψ (Ioo_subset_Icc_self ht)]

end SpectralCalculus

section ModalRhsProjection

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

private lemma measurePreserving_cylCoord_restrict :
    MeasurePreserving (cylCoordMeasurableEquiv d)
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T)))
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp

/-- Pullback of integrability on $Q = \Omega \times (0, T)$ to the product measure on
$\Omega \times (0, T)$ under almost-everywhere identification `F p = G (cylSpacePart p)
(cylTimePart p)`. -/
theorem integrable_prod_of_cyl_ae
    {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF : Integrable F
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hae : F =ᵐ[volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ G (cylSpacePart p) (cylTimePart p)) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G q.1 q.2)
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  have hmp := measurePreserving_cylCoord_restrict (Omega := Omega) (T := T)
  refine ((hmp.integrable_comp_emb (cylCoordMeasurableEquiv d).measurableEmbedding).2 hF).congr ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hae] with q hq
  simpa only [Function.comp_apply, cylCoordMeasurableEquiv_apply,
    cylSpacePart_cylCoord, cylTimePart_cylCoord] using hq

private def modalRhsFn (f : L2Cylinder Omega T) (b : L2Spatial Omega)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ((memLp_cylTimeCoeff_and_sq_le f b).1.toLp (cylTimeCoeff f b)) (cylTimePart p) *
    b (cylSpacePart p)

private lemma memLp_modalRhsFn (f : L2Cylinder Omega T) (b : L2Spatial Omega) :
    MemLp (modalRhsFn f b) 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let gLp := (memLp_cylTimeCoeff_and_sq_le f b).1.toLp (cylTimeCoeff f b)
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hmp := measurePreserving_cylCoord_restrict (Omega := Omega) (T := T)
  have hprod : MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ gLp q.2 * b q.1) 2 (μΩ.prod μT) := by
    have hae : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ gLp q.2 * b q.1) (μΩ.prod μT) :=
      ((Lp.aestronglyMeasurable gLp).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((Lp.aestronglyMeasurable b).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)
    rw [memLp_two_iff_integrable_sq_norm hae]
    refine (Integrable.mul_prod (Lp.memLp b).norm.integrable_sq
      (Lp.memLp gLp).norm.integrable_sq).congr (Eventually.of_forall fun ⟨x, t⟩ ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  refine (hprod.comp_measurePreserving hmp.symm).ae_eq (Eventually.of_forall fun p ↦ ?_)
  have hsymm : (cylCoordMeasurableEquiv d).symm p = (cylSpacePart p, cylTimePart p) := by
    apply (cylCoordMeasurableEquiv d).injective
    rw [MeasurableEquiv.apply_symm_apply, cylCoordMeasurableEquiv_apply,
      cylCoord_cylSpacePart_cylTimePart]
  simp only [Function.comp_apply, hsymm, modalRhsFn, gLp]

/-- Modal $L^2(Q)$ projection $(x, t) \mapsto \langle f(\cdot, t), b \rangle_{L^2(\Omega)} b(x)$. -/
def modalRhs (f : L2Cylinder Omega T) (b : L2Spatial Omega) : L2Cylinder Omega T :=
  (memLp_modalRhsFn f b).toLp (modalRhsFn f b)

/-- Almost-everywhere evaluation of the modal projection `modalRhs f b` on $Q$. -/
theorem modalRhs_ae (f : L2Cylinder Omega T) (b : L2Spatial Omega) :
    (modalRhs f b : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ ((memLp_cylTimeCoeff_and_sq_le f b).1.toLp (cylTimeCoeff f b)) (cylTimePart p) *
        b (cylSpacePart p) :=
  (memLp_modalRhsFn f b).coeFn_toLp

/-- Inner product identity $\langle \text{modalRhs}(f, b), g \rangle_{L^2(Q)} =
\int_0^T \langle f(\cdot, t), b \rangle_{L^2(\Omega)}
\langle g(\cdot, t), b \rangle_{L^2(\Omega)} \, \mathrm{d}t$. -/
theorem inner_modalRhs_left (f : L2Cylinder Omega T) (b : L2Spatial Omega)
    (g : L2Cylinder Omega T) :
    ⟪modalRhs f b, g⟫_ℝ = ∫ t in Ioo 0 T, cylTimeCoeff f b t * cylTimeCoeff g b t := by
  let gLp := (memLp_cylTimeCoeff_and_sq_le f b).1.toLp (cylTimeCoeff f b)
  rw [L2.inner_def]
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪modalRhs f b p, g p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ gLp (cylTimePart p) *
        (b (cylSpacePart p) * g (cylCoord (cylSpacePart p) (cylTimePart p))) := by
    filter_upwards [(memLp_modalRhsFn f b).coeFn_toLp] with p hp
    change modalRhs f b p = modalRhsFn f b p at hp
    rw [hp, modalRhsFn, RCLike.inner_apply, conj_trivial, cylCoord_cylSpacePart_cylTimePart]
    ring
  rw [integral_congr_ae hae, setIntegral_spaceTimeCylinder_eq_prod, parabolicCylinderMeasure_def]
  simp only [cylTimePart_cylCoord, cylSpacePart_cylCoord]
  have hprod_int := integrable_prod_of_cyl_ae (Omega := Omega) (T := T)
    (G := fun x t ↦ gLp t * (b x * g (cylCoord x t)))
    (L2.integrable_inner (𝕜 := ℝ) (modalRhs f b) g) hae
  rw [MeasureTheory.integral_prod_symm _ hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cylTimeCoeff_and_sq_le f b).1.coeFn_toLp] with t ht
  rw [integral_const_mul, ht, cylTimeCoeff_def (f := g) (ψ := b) (t := t)]
  exact congrArg (cylTimeCoeff f b t * ·)
    (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (b x) (g (cylCoord x t))))

private lemma cylTimeCoeff_modalRhs_ae (f : L2Cylinder Omega T) (b₁ b₂ : L2Spatial Omega) :
    cylTimeCoeff (modalRhs f b₁) b₂ =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ cylTimeCoeff f b₁ t * ⟪b₁, b₂⟫_ℝ := by
  let gLp := (memLp_cylTimeCoeff_and_sq_le f b₁).1.toLp (cylTimeCoeff f b₁)
  have hmp := measurePreserving_cylCoord_restrict (Omega := Omega) (T := T)
  have hae_prod : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      modalRhs f b₁ (cylCoord q.1 q.2)) =ᵐ[
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))]
      fun q ↦ gLp q.2 * b₁ q.1 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (memLp_modalRhsFn f b₁).coeFn_toLp]
      with q hq
    change modalRhs f b₁ _ = modalRhsFn f b₁ _ at hq
    simpa only [Function.comp_apply, cylCoordMeasurableEquiv_apply, modalRhsFn,
      cylTimePart_cylCoord, cylSpacePart_cylCoord, gLp] using hq
  have hslice := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    hae_prod)
  filter_upwards [hslice, (memLp_cylTimeCoeff_and_sq_le f b₁).1.coeFn_toLp] with t ht hgt
  rw [cylTimeCoeff_def]
  have h1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
      modalRhs f b₁ (cylCoord x t) * b₂ x =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), gLp t * (b₁ x * b₂ x) := by
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp only [Prod.swap_prod_mk] at hx
    rw [hx]
    ring
  rw [h1, integral_const_mul, hgt, L2.inner_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Exact $L^2(Q)$ norm squared of `modalRhs f b` for a unit vector $\|b\|_{L^2(\Omega)} = 1$. -/
theorem norm_sq_modalRhs (f : L2Cylinder Omega T) {b : L2Spatial Omega} (hb : ‖b‖ = 1) :
    ‖modalRhs f b‖ ^ 2 = ∫ t in Ioo 0 T, (cylTimeCoeff f b t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_modalRhs_left]
  refine integral_congr_ae ?_
  filter_upwards [cylTimeCoeff_modalRhs_ae f b b] with t ht
  rw [ht, real_inner_self_eq_norm_sq, hb, one_pow, mul_one, sq]

/-- Orthogonality in $L^2(Q)$ of modal projections onto distinct elements of an orthonormal basis
of $L^2(\Omega)$. -/
theorem inner_modalRhs_eq_zero_of_ne (f : L2Cylinder Omega T)
    (basis : HilbertBasis ℕ ℝ (L2Spatial Omega)) {j k : ℕ} (hjk : j ≠ k) :
    ⟪modalRhs f (basis j), modalRhs f (basis k)⟫_ℝ = 0 := by
  rw [inner_modalRhs_left]
  have hae : (fun t ↦
      cylTimeCoeff f (basis j) t * cylTimeCoeff (modalRhs f (basis k)) (basis j) t) =ᵐ[
      volume.restrict (Ioo 0 T)] fun _ ↦ 0 := by
    filter_upwards [cylTimeCoeff_modalRhs_ae f (basis k) (basis j)] with t ht
    rw [ht, basis.orthonormal.inner_eq_zero hjk.symm, mul_zero, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

/-- Convergence of the finite-rank modal Fourier partial sums $\sum_{k=0}^{M-1}
\text{modalRhs}(f, e_k) \to f$ in $L^2(Q)$. -/
theorem tendsto_sum_modalRhs (basis : HilbertBasis ℕ ℝ (L2Spatial Omega))
    (f : L2Cylinder Omega T) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, modalRhs f (basis k)) atTop (nhds f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ M : ℕ,
      ‖(∑ k ∈ Finset.range M, modalRhs f (basis k)) - f‖ ^ 2 =
        ‖f‖ ^ 2 - ∑ k ∈ Finset.range M, ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2 := by
    intro M
    let S := ∑ k ∈ Finset.range M, modalRhs f (basis k)
    have hS_sq : ‖S‖ ^ 2 = ∑ k ∈ Finset.range M, ‖modalRhs f (basis k)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · exact real_inner_self_eq_norm_sq _
      · intro k _ hkj; exact inner_modalRhs_eq_zero_of_ne f basis hkj.symm
      · intro hj_not; exact (hj_not hj).elim
    have hSf : ⟪S, f⟫_ℝ = ∑ k ∈ Finset.range M, ‖modalRhs f (basis k)‖ ^ 2 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_modalRhs_left, norm_sq_modalRhs f (basis.orthonormal.1 k)]
      simp only [sq]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm S f, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hSf, hS_sq]
    have hsum_eq : ∑ k ∈ Finset.range M, ‖modalRhs f (basis k)‖ ^ 2 =
        ∑ k ∈ Finset.range M, ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ norm_sq_modalRhs f (basis.orthonormal.1 k)
    rw [hsum_eq]
    ring
  obtain ⟨hsumm, hparseval⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis f
  have hlim_sq : Tendsto (fun M : ℕ ↦ ‖(∑ k ∈ Finset.range M, modalRhs f (basis k)) - f‖ ^ 2)
      atTop (nhds 0) := by
    simp_rw [hnorm_eq]
    have hlim2 : Tendsto (fun M : ℕ ↦
        ‖f‖ ^ 2 - ∑ k ∈ Finset.range M, ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2)
        atTop (nhds (‖f‖ ^ 2 - ‖f‖ ^ 2)) :=
      tendsto_const_nhds.sub (by rw [hparseval]; exact hsumm.hasSum.tendsto_sum_nat)
    rwa [sub_self] at hlim2
  have hlim_sqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim_sqrt

end ModalRhsProjection

end Papers.arxiv_2512_23807

end
