module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05547.Defs

import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Spatial Translation Group Action on Periodic Sobolev and Energy Spaces (`arXiv:2506.05547`)

This module formalizes the spatial translation group $\mathrm{T}_s u(x) = u(x + s)$ on
$H^m_{\mathrm{per}}([0, L])$ and on the zero-mean energy phase space
$Y = H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$ from Section 1 and
Section 4 (`line 796`) of `klein-gordon-cubic4.tex`, under
standard Lean axioms:

1. Group identity, additivity, and $L$-periodicity (`translateHPer_zero`, `translateHPer_add`,
   `translateHPer_L`, `translateHPer_periodic`, and `translateEnergySpace_*`).
2. Isometric preservation of Sobolev norms, $L^2_{\mathrm{per}}$ inner product, and
   `l4Integral`, and commutation with `PeriodicSobolev.toLower` and `dxCLM`.
3. Almost-everywhere spatial-shift identification (`translateHPer_val_ae_eq`) and invariance of
   $\mathcal{E}$, $\mathcal{F}$, and $\mathcal{G}_c$.
4. Strong continuity of $s \mapsto \mathrm{T}_s u$ in $H^m_{\mathrm{per}}([0, L])$ and $Y$, and
   strong differentiability `hasDerivAt_translateHPer` for $u \in H^{m+1}_{\mathrm{per}}([0, L])$.

## Main declarations

* `Papers.«arxiv-2506.05547».translateHPer_zero`, `translateHPer_add`, `translateHPer_L`,
  `translateHPer_periodic`, `norm_translateHPer`, `l2Inner_translateHPer`,
  `toLower_translateHPer`, `dxCLM_translateHPer`, `translateHPer_val_ae_eq`,
  `l4Integral_translateHPer`: group laws, commutation, and isometry of `translateHPer`.
* `Papers.«arxiv-2506.05547».translateEnergySpace_zero`, `translateEnergySpace_add`,
  `translateEnergySpace_L`, `translateEnergySpace_periodic`, `dist_translateEnergySpace`,
  `energyFunctional_translateEnergySpace`, `momentumFunctional_translateEnergySpace`,
  `actionFunctional_translateEnergySpace`: translation invariance of $\mathcal{E}$, $\mathcal{F}$,
  and $\mathcal{G}_c$ on $Y$.
* `Papers.«arxiv-2506.05547».continuous_translateHPer_apply`,
  `continuous_translateEnergySpace_apply`, `hasDerivAt_translateHPer`: strong continuity and
  differentiability in $s$.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 1 (`\eqref{E}`, `\eqref{F}`) and Section 4 (`\label{section5}`, line 796):
    `energyFunctional_translateEnergySpace`, `momentumFunctional_translateEnergySpace`,
    `actionFunctional_translateEnergySpace`, `continuous_translateEnergySpace_apply`,
    `hasDerivAt_translateHPer`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Translation Group Laws, Commutation, and Isometries -/

section Translation

private def transAngle (L s : ℝ) (k : Fin 1 → ℤ) : ℝ :=
  2 * Real.pi * (k 0 : ℝ) * s / L

private theorem torusCosCoeff_transAngle {L : ℝ} [Fact (0 < L)] {m : ℕ} (s : ℝ)
    (u : HPer L m) (k : Fin 1 → ℤ) :
    torusCosCoeff (translateHPer L m s u).val k =
      Real.cos (transAngle L s k) * torusCosCoeff u.val k -
        Real.sin (transAngle L s k) * torusSinCoeff u.val k :=
  torusCosCoeff_translateHPer s u k

private theorem torusSinCoeff_transAngle {L : ℝ} [Fact (0 < L)] {m : ℕ} (s : ℝ)
    (u : HPer L m) (k : Fin 1 → ℤ) :
    torusSinCoeff (translateHPer L m s u).val k =
      Real.sin (transAngle L s k) * torusCosCoeff u.val k +
        Real.cos (transAngle L s k) * torusSinCoeff u.val k :=
  torusSinCoeff_translateHPer s u k

/-- Identity `translateHPer L m 0 u = u`. -/
@[simp]
theorem translateHPer_zero {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (u : HPer L m) :
    translateHPer L m 0 u = u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_transAngle]; simp [transAngle]
  · rw [torusSinCoeff_transAngle]; simp [transAngle]

/-- Group law `translateHPer L m (s₁ + s₂) u = translateHPer L m s₁ (translateHPer L m s₂ u)`. -/
theorem translateHPer_add {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (s₁ s₂ : ℝ) (u : HPer L m) :
    translateHPer L m (s₁ + s₂) u = translateHPer L m s₁ (translateHPer L m s₂ u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_transAngle, torusSinCoeff_transAngle]
    have hθ : transAngle L (s₁ + s₂) k = transAngle L s₁ k + transAngle L s₂ k := by
      dsimp only [transAngle]; ring
    rw [hθ, Real.cos_add, Real.sin_add]; ring
  · simp only [torusCosCoeff_transAngle, torusSinCoeff_transAngle]
    have hθ : transAngle L (s₁ + s₂) k = transAngle L s₁ k + transAngle L s₂ k := by
      dsimp only [transAngle]; ring
    rw [hθ, Real.cos_add, Real.sin_add]; ring

/-- Periodicity at step $L$: `translateHPer L m L u = u`. -/
@[simp]
theorem translateHPer_L {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (u : HPer L m) :
    translateHPer L m L u = u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_transAngle]
    have hθ : transAngle L L k = 0 + (k 0 : ℤ) * (2 * Real.pi) := by
      dsimp only [transAngle]; field_simp [hL.out.ne']; ring
    rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_zero,
      Real.sin_zero]
    ring
  · rw [torusSinCoeff_transAngle]
    have hθ : transAngle L L k = 0 + (k 0 : ℤ) * (2 * Real.pi) := by
      dsimp only [transAngle]; field_simp [hL.out.ne']; ring
    rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_zero,
      Real.sin_zero]
    ring

/-- Periodicity of translation: `translateHPer L m (s + L) u = translateHPer L m s u`. -/
theorem translateHPer_periodic {L : ℝ} [Fact (0 < L)] {m : ℕ} (s : ℝ) (u : HPer L m) :
    translateHPer L m (s + L) u = translateHPer L m s u := by
  rw [translateHPer_add, translateHPer_L]

/-- Translation `translateHPer L m s` is an isometry on `HPer L m`. -/
@[simp]
theorem norm_translateHPer {L : ℝ} [Fact (0 < L)] {m : ℕ} (s : ℝ) (u : HPer L m) :
    ‖translateHPer L m s u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · have h1 := (translateHPer L m s).le_opNorm u
    have h2 := mul_le_mul_of_nonneg_right (opNorm_translateHPer_le (L := L) (m := m) s)
      (norm_nonneg u)
    linarith
  · have h0 : u = translateHPer L m (-s) (translateHPer L m s u) := by
      rw [← translateHPer_add, neg_add_cancel, translateHPer_zero]
    conv_lhs => rw [h0]
    have h1 := (translateHPer L m (-s)).le_opNorm (translateHPer L m s u)
    have h2 := mul_le_mul_of_nonneg_right (opNorm_translateHPer_le (L := L) (m := m) (-s))
      (norm_nonneg (translateHPer L m s u))
    linarith

/-- Translation `translateHPer L 0 s` preserves the $L^2_{\mathrm{per}}$ inner product. -/
theorem l2Inner_translateHPer {L : ℝ} [hL : Fact (0 < L)] (s : ℝ) (u v : L2Per L) :
    l2Inner L (translateHPer L 0 s u) (translateHPer L 0 s v) = l2Inner L u v := by
  simp only [l2Inner_def, PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure hL.out (translateHPer L 0 s u).val
    (translateHPer L 0 s v).val
  have h2 := hasSum_inner_periodicBoxMeasure hL.out u.val v.val
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  rw [torusCosCoeff_transAngle, torusSinCoeff_transAngle,
    torusCosCoeff_transAngle, torusSinCoeff_transAngle]
  have hcs := Real.cos_sq_add_sin_sq (transAngle L s k)
  have hid :
      (Real.cos (transAngle L s k) * torusCosCoeff u.val k -
          Real.sin (transAngle L s k) * torusSinCoeff u.val k) *
        (Real.cos (transAngle L s k) * torusCosCoeff v.val k -
          Real.sin (transAngle L s k) * torusSinCoeff v.val k) +
      (Real.sin (transAngle L s k) * torusCosCoeff u.val k +
          Real.cos (transAngle L s k) * torusSinCoeff u.val k) *
        (Real.sin (transAngle L s k) * torusCosCoeff v.val k +
          Real.cos (transAngle L s k) * torusSinCoeff v.val k) =
      (Real.cos (transAngle L s k) ^ 2 + Real.sin (transAngle L s k) ^ 2) *
        (torusCosCoeff u.val k * torusCosCoeff v.val k +
          torusSinCoeff u.val k * torusSinCoeff v.val k) := by ring
  rw [hid, hcs, one_mul]

/-- `translateHPer` commutes with `PeriodicSobolev.toLower`. -/
theorem toLower_translateHPer {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (s : ℝ) (u : HPer L m₂) :
    PeriodicSobolev.toLower hm (translateHPer L m₂ s u) =
      translateHPer L m₁ s (PeriodicSobolev.toLower hm u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower, torusCosCoeff_transAngle, torusSinCoeff_transAngle]

/-- `translateHPer` commutes with `dxCLM`. -/
theorem dxCLM_translateHPer {L : ℝ} [hL : Fact (0 < L)] (m : ℕ) (s : ℝ) (u : HPer L (m + 1)) :
    dxCLM L m (translateHPer L (m + 1) s u) = translateHPer L m s (dxCLM L m u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_dxCLM, torusSinCoeff_transAngle, torusCosCoeff_transAngle,
      torusSinCoeff_dxCLM]
    ring
  · simp only [torusSinCoeff_dxCLM, torusCosCoeff_transAngle, torusSinCoeff_transAngle,
      torusCosCoeff_dxCLM]
    ring

private theorem mFourier_sub_torus (n : Fin 1 → ℤ) (y σ : UnitAddTorus (Fin 1)) :
    mFourier (-n) (y - σ) = mFourier (-n) y * mFourier n σ := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y 0)
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (σ 0)
  have hy : y = fun _ : Fin 1 ↦ (r : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0, hr]
  have hσ : σ = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0, ht]
  have hsub : y - σ = fun _ : Fin 1 ↦ ((r - t : ℝ) : UnitAddCircle) := by
    ext i; simp [hy, hσ, QuotientAddGroup.mk_sub]
  rw [hsub, hy, hσ, TauCeti.UnitAddTorus.mFourier_coe_apply,
    TauCeti.UnitAddTorus.mFourier_coe_apply, TauCeti.UnitAddTorus.mFourier_coe_apply,
    ← Complex.exp_add]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Complex.ofReal_sub]
  ring

private theorem mFourier_shift_re_im {L : ℝ} (s : ℝ) (n : Fin 1 → ℤ) :
    let σ : UnitAddTorus (Fin 1) := fun _ ↦ ((s / L : ℝ) : UnitAddCircle)
    (mFourier n σ).re = Real.cos (transAngle L s n) ∧
      (mFourier n σ).im = Real.sin (transAngle L s n) := by
  intro σ
  have hσ : (mFourier n σ) = Complex.exp ((transAngle L s n : ℝ) * Complex.I) := by
    dsimp only [σ, transAngle]
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
    congr 1; ring
  rw [hσ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  exact ⟨by ring, by ring⟩

/-- Almost-everywhere spatial-shift characterization of `translateHPer L m s u`:
`(translateHPer L m s u).val z = u.val (z + (s / L))` for `periodicBoxMeasure`-a.e. `z`. -/
theorem translateHPer_val_ae_eq {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (s : ℝ) (u : HPer L m) :
    let σ : UnitAddTorus (Fin 1) := fun _ ↦ ((s / L : ℝ) : UnitAddCircle)
    ((translateHPer L m s u).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun z ↦ (u.val : UnitAddTorus (Fin 1) → ℝ) (z + σ) := by
  intro σ
  have hmp_vol : MeasurePreserving (fun z : UnitAddTorus (Fin 1) ↦ z + σ) volume volume :=
    measurePreserving_add_right volume σ
  have hmp : MeasurePreserving (fun z : UnitAddTorus (Fin 1) ↦ z + σ)
      (periodicBoxMeasure 1 L) (periodicBoxMeasure 1 L) := by
    rw [periodicBoxMeasure_def]
    exact hmp_vol.smul_measure (ENNReal.ofReal (L ^ 1))
  let w : Lp ℝ 2 (periodicBoxMeasure 1 L) :=
    MeasureTheory.Lp.compMeasurePreserving (fun z ↦ z + σ) hmp u.val
  have hw_ae : (w : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun z ↦ (u.val : UnitAddTorus (Fin 1) → ℝ) (z + σ) :=
    MeasureTheory.Lp.coeFn_compMeasurePreserving u.val hmp
  have hu_vol : Integrable (u.val : UnitAddTorus (Fin 1) → ℝ) volume := by
    have hmem := (Lp.memLp u.val).integrable one_le_two
    have h1 : ENNReal.ofReal (L ^ 1) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hL.out 1)).ne'
    have h2 : ENNReal.ofReal (L ^ 1) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (integrable_smul_measure h1 h2).1 (by rwa [← periodicBoxMeasure_def])
  have hval : (translateHPer L m s u).val = w := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_transAngle,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hw_ae),
        torusCosCoeff_def, torusCosCoeff_def, torusSinCoeff_def]
      let f : UnitAddTorus (Fin 1) → ℝ := fun y ↦
        (mFourier (-n) (y - σ)).re * (u.val : UnitAddTorus (Fin 1) → ℝ) y
      have hsub_int : ∫ z : UnitAddTorus (Fin 1), (mFourier (-n) z).re *
            (u.val : UnitAddTorus (Fin 1) → ℝ) (z + σ) =
          ∫ y : UnitAddTorus (Fin 1), f y := by
        rw [← integral_add_right_eq_self f σ]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [f, add_sub_cancel_right]
      simp_rw [smul_eq_mul] at hsub_int ⊢
      rw [hsub_int]
      have hf_eq : f = fun y : UnitAddTorus (Fin 1) ↦
          (mFourier n σ).re * ((mFourier (-n) y).re * (u.val : UnitAddTorus (Fin 1) → ℝ) y) -
          (mFourier n σ).im * ((mFourier (-n) y).im * (u.val : UnitAddTorus (Fin 1) → ℝ) y) := by
        ext y; dsimp only [f]; rw [mFourier_sub_torus n y σ, Complex.mul_re]; ring
      have hint1 : Integrable (fun y : UnitAddTorus (Fin 1) ↦
          (mFourier (-n) y).re * (u.val : UnitAddTorus (Fin 1) → ℝ) y) :=
        hu_vol.bdd_mul
          (by fun_prop : Continuous fun y : UnitAddTorus (Fin 1) ↦
            (mFourier (-n) y).re).aestronglyMeasurable
          (ae_of_all _ fun y ↦ (Complex.abs_re_le_norm _).trans
            (UnitAddTorus.norm_mFourier_apply (-n) y).le)
      have hint2 : Integrable (fun y : UnitAddTorus (Fin 1) ↦
          (mFourier (-n) y).im * (u.val : UnitAddTorus (Fin 1) → ℝ) y) :=
        hu_vol.bdd_mul
          (by fun_prop : Continuous fun y : UnitAddTorus (Fin 1) ↦
            (mFourier (-n) y).im).aestronglyMeasurable
          (ae_of_all _ fun y ↦ (Complex.abs_im_le_norm _).trans
            (UnitAddTorus.norm_mFourier_apply (-n) y).le)
      rw [hf_eq, integral_sub (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul, (mFourier_shift_re_im s n).1,
        (mFourier_shift_re_im s n).2]
    · rw [torusSinCoeff_transAngle,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hw_ae),
        torusSinCoeff_def, torusCosCoeff_def, torusSinCoeff_def]
      let f : UnitAddTorus (Fin 1) → ℝ := fun y ↦
        (mFourier (-n) (y - σ)).im * (u.val : UnitAddTorus (Fin 1) → ℝ) y
      have hsub_int : ∫ z : UnitAddTorus (Fin 1), (mFourier (-n) z).im *
            (u.val : UnitAddTorus (Fin 1) → ℝ) (z + σ) =
          ∫ y : UnitAddTorus (Fin 1), f y := by
        rw [← integral_add_right_eq_self f σ]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [f, add_sub_cancel_right]
      simp_rw [smul_eq_mul] at hsub_int ⊢
      rw [hsub_int]
      have hf_eq : f = fun y : UnitAddTorus (Fin 1) ↦
          (mFourier n σ).im * ((mFourier (-n) y).re * (u.val : UnitAddTorus (Fin 1) → ℝ) y) +
          (mFourier n σ).re * ((mFourier (-n) y).im * (u.val : UnitAddTorus (Fin 1) → ℝ) y) := by
        ext y; dsimp only [f]; rw [mFourier_sub_torus n y σ, Complex.mul_im]; ring
      have hint1 : Integrable (fun y : UnitAddTorus (Fin 1) ↦
          (mFourier (-n) y).re * (u.val : UnitAddTorus (Fin 1) → ℝ) y) :=
        hu_vol.bdd_mul
          (by fun_prop : Continuous fun y : UnitAddTorus (Fin 1) ↦
            (mFourier (-n) y).re).aestronglyMeasurable
          (ae_of_all _ fun y ↦ (Complex.abs_re_le_norm _).trans
            (UnitAddTorus.norm_mFourier_apply (-n) y).le)
      have hint2 : Integrable (fun y : UnitAddTorus (Fin 1) ↦
          (mFourier (-n) y).im * (u.val : UnitAddTorus (Fin 1) → ℝ) y) :=
        hu_vol.bdd_mul
          (by fun_prop : Continuous fun y : UnitAddTorus (Fin 1) ↦
            (mFourier (-n) y).im).aestronglyMeasurable
          (ae_of_all _ fun y ↦ (Complex.abs_im_le_norm _).trans
            (UnitAddTorus.norm_mFourier_apply (-n) y).le)
      rw [hf_eq, integral_add (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul, (mFourier_shift_re_im s n).1,
        (mFourier_shift_re_im s n).2]
  rw [hval]; exact hw_ae

/-- Translation `translateHPer L 1 s` preserves `l4Integral L`. -/
theorem l4Integral_translateHPer {L : ℝ} [Fact (0 < L)] (s : ℝ) (u : HPer L 1) :
    l4Integral L (translateHPer L 1 s u) = l4Integral L u := by
  let σ : UnitAddTorus (Fin 1) := fun _ ↦ ((s / L : ℝ) : UnitAddCircle)
  have hmp_vol : MeasurePreserving (MeasurableEquiv.addRight σ) volume volume :=
    measurePreserving_add_right volume σ
  have hmp : MeasurePreserving (MeasurableEquiv.addRight σ)
      (periodicBoxMeasure 1 L) (periodicBoxMeasure 1 L) := by
    rw [periodicBoxMeasure_def]
    exact hmp_vol.smul_measure (ENNReal.ofReal (L ^ 1))
  rw [l4Integral_def, l4Integral_def]
  have h1 : ∫ z, ((translateHPer L 1 s u).val : UnitAddTorus (Fin 1) → ℝ) z ^ 4
        ∂(periodicBoxMeasure 1 L) =
      ∫ z, ((u.val : UnitAddTorus (Fin 1) → ℝ) (z + σ)) ^ 4 ∂(periodicBoxMeasure 1 L) := by
    refine integral_congr_ae ?_
    filter_upwards [translateHPer_val_ae_eq s u] with z hz
    rw [hz]
  rw [h1]
  exact hmp.integral_comp' (fun z ↦ (u.val : UnitAddTorus (Fin 1) → ℝ) z ^ 4)

end Translation

/-! ### 2. Energy-Space Translation Group and Invariance of Conserved Functionals -/

section EnergyTranslation

/-- Identity `translateEnergySpace L 0 U = U`. -/
@[simp]
theorem translateEnergySpace_zero {L : ℝ} [Fact (0 < L)] (U : EnergySpace L) :
    translateEnergySpace L 0 U = U := by
  ext1 <;> apply Subtype.ext
  · rw [(translateEnergySpace_apply 0 U).1]; exact translateHPer_zero _
  · rw [(translateEnergySpace_apply 0 U).2]; exact translateHPer_zero _

/-- Group law on `translateEnergySpace`. -/
theorem translateEnergySpace_add {L : ℝ} [Fact (0 < L)] (s₁ s₂ : ℝ) (U : EnergySpace L) :
    translateEnergySpace L (s₁ + s₂) U =
      translateEnergySpace L s₁ (translateEnergySpace L s₂ U) := by
  ext1 <;> apply Subtype.ext
  · rw [(translateEnergySpace_apply (s₁ + s₂) U).1, (translateEnergySpace_apply s₁ _).1,
      (translateEnergySpace_apply s₂ U).1]
    exact translateHPer_add s₁ s₂ _
  · rw [(translateEnergySpace_apply (s₁ + s₂) U).2, (translateEnergySpace_apply s₁ _).2,
      (translateEnergySpace_apply s₂ U).2]
    exact translateHPer_add s₁ s₂ _

/-- Periodicity at step $L$ for `translateEnergySpace`. -/
@[simp]
theorem translateEnergySpace_L {L : ℝ} [Fact (0 < L)] (U : EnergySpace L) :
    translateEnergySpace L L U = U := by
  ext1 <;> apply Subtype.ext
  · rw [(translateEnergySpace_apply L U).1]; exact translateHPer_L _
  · rw [(translateEnergySpace_apply L U).2]; exact translateHPer_L _

/-- Periodicity `translateEnergySpace L (s + L) U = translateEnergySpace L s U`. -/
theorem translateEnergySpace_periodic {L : ℝ} [Fact (0 < L)] (s : ℝ) (U : EnergySpace L) :
    translateEnergySpace L (s + L) U = translateEnergySpace L s U := by
  rw [translateEnergySpace_add, translateEnergySpace_L]

/-- `translateEnergySpace L s` is an isometry on `EnergySpace L`. -/
@[simp]
theorem dist_translateEnergySpace {L : ℝ} [Fact (0 < L)] (s : ℝ) (U V : EnergySpace L) :
    dist (translateEnergySpace L s U) (translateEnergySpace L s V) = dist U V := by
  rw [Prod.dist_eq, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Subtype.dist_eq, (translateEnergySpace_apply s U).1, (translateEnergySpace_apply s V).1,
    (translateEnergySpace_apply s U).2, (translateEnergySpace_apply s V).2,
    dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub,
    norm_translateHPer, norm_translateHPer]

/-- Translation invariance of `energyFunctional` on `EnergySpace L`. -/
@[simp]
theorem energyFunctional_translateEnergySpace {L : ℝ} [Fact (0 < L)] (s : ℝ)
    (U : EnergySpace L) :
    energyFunctional L ((translateEnergySpace L s U).1.1, (translateEnergySpace L s U).2.1) =
      energyFunctional L (U.1.1, U.2.1) := by
  rw [(translateEnergySpace_apply s U).1, (translateEnergySpace_apply s U).2]
  simp only [energyFunctional_def, dxCLM_translateHPer, toLower_translateHPer,
    ← PeriodicSobolev.norm_zero_order, norm_translateHPer, l4Integral_translateHPer]

/-- Translation invariance of `momentumFunctional` on `EnergySpace L`. -/
@[simp]
theorem momentumFunctional_translateEnergySpace {L : ℝ} [Fact (0 < L)] (s : ℝ)
    (U : EnergySpace L) :
    momentumFunctional L ((translateEnergySpace L s U).1.1, (translateEnergySpace L s U).2.1) =
      momentumFunctional L (U.1.1, U.2.1) := by
  rw [(translateEnergySpace_apply s U).1, (translateEnergySpace_apply s U).2,
    momentumFunctional_def, momentumFunctional_def, dxCLM_translateHPer, l2Inner_translateHPer]

/-- Translation invariance of `actionFunctional` on `EnergySpace L`. -/
@[simp]
theorem actionFunctional_translateEnergySpace {L c : ℝ} [Fact (0 < L)] (s : ℝ)
    (U : EnergySpace L) :
    actionFunctional L c ((translateEnergySpace L s U).1.1, (translateEnergySpace L s U).2.1) =
      actionFunctional L c (U.1.1, U.2.1) := by
  simp only [actionFunctional_def, energyFunctional_translateEnergySpace,
    momentumFunctional_translateEnergySpace]

end EnergyTranslation

/-! ### 3. Strong Continuity and Differentiability in the Translation Parameter $s$ -/

section TranslationRegularity

private theorem tsum_ite_compl_eq {α : Type*} [DecidableEq α] {f : α → ℝ} {v : ℝ}
    (hf : HasSum f v) (S : Finset α) :
    ∑' k : α, (if k ∈ S then 0 else f k) = v - ∑ k ∈ S, f k := by
  have h1 : Summable (fun k ↦ if k ∈ S then f k else 0) :=
    summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
  have hsub : (fun k ↦ if k ∈ S then 0 else f k) = fun k ↦ f k - (if k ∈ S then f k else 0) := by
    ext k; split_ifs <;> ring
  rw [hsub, hf.summable.tsum_sub h1, hf.tsum_eq,
    tsum_eq_sum (s := S) fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk,
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.2 fun h ↦ absurd hk h]

private theorem cos_sub_one_sq_add_sin_sq_le (θ : ℝ) :
    (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 ≤ θ ^ 2 ∧
      (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 ≤ 4 := by
  have hid : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have h1 : 2 * (1 - Real.cos θ) ≤ θ ^ 2 := by
    rw [hhalf]
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have h2 : 2 * (1 - Real.cos θ) ≤ 4 := by linarith [Real.neg_one_le_cos θ]
  exact ⟨hid ▸ h1, hid ▸ h2⟩

/-- Strong continuity of `s ↦ translateHPer L m s u` in `HPer L m`. -/
theorem continuous_translateHPer_apply {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (u : HPer L m) :
    Continuous (fun s : ℝ ↦ translateHPer L m s u) := by
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  let a : (Fin 1 → ℤ) → ℝ := fun k ↦
    L ^ 1 * (1 + periodicFreqSq L k) ^ m *
      (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg (mul_nonneg (pow_nonneg hL.out.le 1) (one_add_periodicFreqSq_pow_pos L m k).le)
      (by positivity)
  have has : HasSum a (‖u‖ ^ 2) := PeriodicSobolev.hasSum_norm_sq u
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 has (ε ^ 2 / 8) (by positivity)
  have hS_bd : ∑ k ∈ S, a k ≤ ‖u‖ ^ 2 := sum_le_hasSum S (fun k _ ↦ ha_nn k) has
  have htail : ‖u‖ ^ 2 - ∑ k ∈ S, a k < ε ^ 2 / 8 := by
    have hd := hS S Subset.rfl
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hS_bd)] at hd
  let K : ℝ := ∑ k ∈ S, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k + 1
  have hK_pos : 0 < K := by
    have hsum_nn : 0 ≤ ∑ k ∈ S, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (ha_nn k)
    dsimp only [K]; linarith
  let δ : ℝ := Real.sqrt (ε ^ 2 / (2 * K))
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (div_pos (sq_pos_of_pos hε) (by positivity))
  refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
  have hsplit : translateHPer L m s u - translateHPer L m s₀ u =
      translateHPer L m s₀ (translateHPer L m (s - s₀) u - u) := by
    rw [map_sub, ← translateHPer_add, add_sub_cancel]
  rw [dist_eq_norm, hsplit, norm_translateHPer]
  let h := s - s₀
  have hh_sq : h ^ 2 < ε ^ 2 / (2 * K) := by
    have habs : |h| < δ := by simpa [Real.dist_eq, h] using hs
    have h1 := pow_lt_pow_left₀ habs (abs_nonneg h) (by norm_num : 2 ≠ 0)
    rwa [sq_abs, Real.sq_sqrt (div_nonneg (sq_nonneg _) (by positivity))] at h1
  let w := translateHPer L m h u - u
  have hw_sum := PeriodicSobolev.hasSum_norm_sq w
  have hw_term (k : Fin 1 → ℤ) :
      L ^ 1 * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff w.val k ^ 2 + torusSinCoeff w.val k ^ 2) =
        ((Real.cos (transAngle L h k) - 1) ^ 2 + Real.sin (transAngle L h k) ^ 2) * a k := by
    have hc : torusCosCoeff w.val k =
        (Real.cos (transAngle L h k) - 1) * torusCosCoeff u.val k -
          Real.sin (transAngle L h k) * torusSinCoeff u.val k := by
      dsimp only [w]
      rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic hL.out, torusCosCoeff_transAngle]
      ring
    have hs' : torusSinCoeff w.val k =
        Real.sin (transAngle L h k) * torusCosCoeff u.val k +
          (Real.cos (transAngle L h k) - 1) * torusSinCoeff u.val k := by
      dsimp only [w]
      rw [PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic hL.out, torusSinCoeff_transAngle]
      ring
    rw [hc, hs']; dsimp only [a]; ring
  let g : (Fin 1 → ℤ) → ℝ := fun k ↦
    (if k ∈ S then h ^ 2 * ((2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k) else 0) +
      (if k ∈ S then 0 else 4 * a k)
  have hle_g (k : Fin 1 → ℤ) :
      ((Real.cos (transAngle L h k) - 1) ^ 2 + Real.sin (transAngle L h k) ^ 2) * a k ≤ g k := by
    have hbd := cos_sub_one_sq_add_sin_sq_le (transAngle L h k)
    have hθ : transAngle L h k ^ 2 * a k = h ^ 2 * ((2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k) := by
      dsimp only [transAngle]; ring
    dsimp only [g]
    split_ifs
    · rw [add_zero, ← hθ]; exact mul_le_mul_of_nonneg_right hbd.1 (ha_nn k)
    · rw [zero_add]; exact mul_le_mul_of_nonneg_right hbd.2 (ha_nn k)
  have hg_sum1 : Summable fun k ↦
      if k ∈ S then h ^ 2 * ((2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k) else 0 :=
    summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
  have hg_sum2 : Summable fun k ↦ if k ∈ S then 0 else 4 * a k := by
    have h4 : Summable (fun k ↦ 4 * a k) := has.summable.mul_left 4
    refine h4.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (ha_nn k)])
      fun k ↦ by split_ifs <;> [exact mul_nonneg (by norm_num) (ha_nn k); exact le_rfl]
  have hnorm_sq : ‖w‖ ^ 2 ≤ ∑' k, g k :=
    hasSum_le hle_g (hw_sum.congr_fun fun k ↦ (hw_term k).symm) (hg_sum1.add hg_sum2).hasSum
  have hg_eq : ∑' k, g k =
      h ^ 2 * ∑ k ∈ S, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k +
        4 * (‖u‖ ^ 2 - ∑ k ∈ S, a k) := by
    dsimp only [g]
    rw [hg_sum1.tsum_add hg_sum2,
      tsum_eq_sum (s := S) fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk,
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.2 fun h ↦ absurd hk h,
      ← Finset.mul_sum]
    congr 1
    have h4fun : (fun k ↦ if k ∈ S then (0 : ℝ) else 4 * a k) =
        fun k ↦ 4 * (if k ∈ S then (0 : ℝ) else a k) := by
      ext k; split_ifs <;> simp
    rw [h4fun, tsum_mul_left, tsum_ite_compl_eq has S]
  have h1_lt : h ^ 2 * ∑ k ∈ S, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k < ε ^ 2 / 2 := by
    have hk_lt : ∑ k ∈ S, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k < K := by dsimp only [K]; linarith
    have h1 : h ^ 2 * ∑ k ∈ S, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * a k ≤ h ^ 2 * K :=
      mul_le_mul_of_nonneg_left hk_lt.le (sq_nonneg _)
    have h2 : h ^ 2 * K < (ε ^ 2 / (2 * K)) * K := mul_lt_mul_of_pos_right hh_sq hK_pos
    have h3 : (ε ^ 2 / (2 * K)) * K = ε ^ 2 / 2 := by field_simp [hK_pos.ne']
    linarith
  have h2_lt : 4 * (‖u‖ ^ 2 - ∑ k ∈ S, a k) < ε ^ 2 / 2 := by linarith
  have hw_sq_lt : ‖w‖ ^ 2 < ε ^ 2 := by linarith [hnorm_sq, hg_eq]
  nlinarith [norm_nonneg w, hε]

/-- Strong continuity of `s ↦ translateEnergySpace L s U` in `EnergySpace L`. -/
theorem continuous_translateEnergySpace_apply {L : ℝ} [Fact (0 < L)] (U : EnergySpace L) :
    Continuous (fun s : ℝ ↦ translateEnergySpace L s U) := by
  rw [continuous_prodMk]
  refine ⟨continuous_induced_rng.2 ?_, continuous_induced_rng.2 ?_⟩
  · simpa only [Function.comp_def, (translateEnergySpace_apply _ U).1] using
      continuous_translateHPer_apply U.1.1
  · simpa only [Function.comp_def, (translateEnergySpace_apply _ U).2] using
      continuous_translateHPer_apply U.2.1

private theorem sin_sub_self_abs_le (θ : ℝ) : |Real.sin θ - θ| ≤ θ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t
  have hderiv : ∀ t ∈ Set.uIcc 0 θ, HasDerivWithinAt f (Real.cos t - 1) (Set.uIcc 0 θ) t :=
    fun t _ ↦ ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.uIcc 0 θ, ‖Real.cos t - 1‖ ≤ |θ| := fun t ht ↦ by
    have hcos : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 ≤ t ^ 2 :=
      (cos_sub_one_sq_add_sin_sq_le t).1
    have h1 : |Real.cos t - 1| ≤ |t| := by
      have hsq : |Real.cos t - 1| ^ 2 ≤ |t| ^ 2 := by
        rw [sq_abs, sq_abs]; linarith [sq_nonneg (Real.sin t)]
      nlinarith [abs_nonneg (Real.cos t - 1), abs_nonneg t]
    have h2 : |t| ≤ |θ| := by
      rcases le_total 0 θ with h0θ | hθ0
      · rw [Set.uIcc_of_le h0θ] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0θ]; exact ht.2
      · rw [Set.uIcc_of_ge hθ0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hθ0]; linarith [ht.1]
    simpa only [Real.norm_eq_abs] using h1.trans h2
  have hm := (convex_uIcc 0 θ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [f, Real.sin_zero, sub_zero, Real.norm_eq_abs, ← sq_abs θ, sq] using hm

private theorem deriv_coeff_bounds {ω h : ℝ} (hh : h ≠ 0) :
    (((Real.cos (ω * h) - 1) / h) ^ 2 + (Real.sin (ω * h) / h - ω) ^ 2 ≤ 5 * ω ^ 2) ∧
      (((Real.cos (ω * h) - 1) / h) ^ 2 + (Real.sin (ω * h) / h - ω) ^ 2 ≤ 2 * ω ^ 4 * h ^ 2) := by
  have hcos_abs_le_1 : |Real.cos (ω * h) - 1| ≤ |ω * h| := by
    have h1 := (cos_sub_one_sq_add_sin_sq_le (ω * h)).1
    have h2 : |Real.cos (ω * h) - 1| ^ 2 ≤ |ω * h| ^ 2 := by
      rw [sq_abs, sq_abs]; linarith [sq_nonneg (Real.sin (ω * h))]
    nlinarith [abs_nonneg (Real.cos (ω * h) - 1), abs_nonneg (ω * h)]
  have hcos_sq_1 : ((Real.cos (ω * h) - 1) / h) ^ 2 ≤ ω ^ 2 := by
    have hdiv : |(Real.cos (ω * h) - 1) / h| ≤ |ω| := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hh)]
      calc |Real.cos (ω * h) - 1| ≤ |ω * h| := hcos_abs_le_1
        _ = |ω| * |h| := abs_mul ω h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  have hsin_sq_1 : (Real.sin (ω * h) / h - ω) ^ 2 ≤ 4 * ω ^ 2 := by
    have h1 : |Real.sin (ω * h) / h| ≤ |ω| := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hh)]
      exact (Real.abs_sin_le_abs).trans (by rw [abs_mul])
    have h2 : |Real.sin (ω * h) / h - ω| ≤ 2 * |ω| :=
      (abs_sub _ _).trans (by linarith)
    have h3 : |Real.sin (ω * h) / h - ω| ^ 2 ≤ (2 * |ω|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, sq_abs] at h3
    linarith
  have hcos_abs_le_2 : |Real.cos (ω * h) - 1| ≤ (ω * h) ^ 2 / 2 := by
    have hhalf : 1 - Real.cos (ω * h) = 2 * Real.sin (ω * h / 2) ^ 2 := by
      have hc := Real.cos_two_mul (ω * h / 2)
      rw [show 2 * (ω * h / 2) = ω * h by ring] at hc
      nlinarith [Real.sin_sq_add_cos_sq (ω * h / 2)]
    have hsin : Real.sin (ω * h / 2) ^ 2 ≤ (ω * h / 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg (Real.sin (ω * h / 2)))
        (Real.abs_sin_le_abs (x := ω * h / 2)) 2
      rwa [sq_abs, sq_abs] at h1
    rw [show |Real.cos (ω * h) - 1| = 1 - Real.cos (ω * h) by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]]
    linarith
  have hcos_sq_2 : ((Real.cos (ω * h) - 1) / h) ^ 2 ≤ ω ^ 4 * h ^ 2 := by
    have hdiv : |(Real.cos (ω * h) - 1) / h| ≤ ω ^ 2 * |h| := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hh)]
      calc |Real.cos (ω * h) - 1| ≤ (ω * h) ^ 2 / 2 := hcos_abs_le_2
        _ ≤ (ω * h) ^ 2 := by linarith [sq_nonneg (ω * h)]
        _ = (ω ^ 2 * |h|) * |h| := by rw [mul_pow, ← sq_abs h]; ring
    simpa only [sq_abs, mul_pow, ← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  have hsin_sq_2 : (Real.sin (ω * h) / h - ω) ^ 2 ≤ ω ^ 4 * h ^ 2 := by
    have hdiv : |Real.sin (ω * h) / h - ω| ≤ ω ^ 2 * |h| := by
      have heq : Real.sin (ω * h) / h - ω = (Real.sin (ω * h) - ω * h) / h := by
        field_simp [hh]
      rw [heq, abs_div, div_le_iff₀ (abs_pos.2 hh)]
      calc |Real.sin (ω * h) - ω * h| ≤ (ω * h) ^ 2 := sin_sub_self_abs_le (ω * h)
        _ = (ω ^ 2 * |h|) * |h| := by rw [mul_pow, ← sq_abs h]; ring
    simpa only [sq_abs, mul_pow, ← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  exact ⟨by linarith, by linarith⟩

private theorem hasDerivAt_translateHPer_zero {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : HPer L (m + 1)) :
    HasDerivAt (fun s : ℝ ↦ translateHPer L m s (PeriodicSobolev.toLower (Nat.le_succ m) u))
      (dxCLM L m u) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let b : (Fin 1 → ℤ) → ℝ := fun k ↦
    L ^ 1 * (1 + periodicFreqSq L k) ^ (m + 1) *
      (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
  let a : (Fin 1 → ℤ) → ℝ := fun k ↦
    L ^ 1 * (1 + periodicFreqSq L k) ^ m *
      (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg (mul_nonneg (pow_nonneg hL.out.le 1) (one_add_periodicFreqSq_pow_pos L m k).le)
      (by positivity)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    mul_nonneg (mul_nonneg (pow_nonneg hL.out.le 1)
      (one_add_periodicFreqSq_pow_pos L (m + 1) k).le) (by positivity)
  have hbs : HasSum b (‖u‖ ^ 2) := PeriodicSobolev.hasSum_norm_sq u
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 hbs (ε ^ 2 / 10) (by positivity)
  have hS_bd : ∑ k ∈ S, b k ≤ ‖u‖ ^ 2 := sum_le_hasSum S (fun k _ ↦ hb_nn k) hbs
  have htail : ‖u‖ ^ 2 - ∑ k ∈ S, b k < ε ^ 2 / 10 := by
    have hd := hS S Subset.rfl
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hS_bd)] at hd
  let ω_fn : (Fin 1 → ℤ) → ℝ := fun k ↦ 2 * Real.pi * (k 0 : ℝ) / L
  let K : ℝ := ∑ k ∈ S, 2 * ω_fn k ^ 4 * a k + 1
  have hK_pos : 0 < K := by
    have hsum_nn : 0 ≤ ∑ k ∈ S, 2 * ω_fn k ^ 4 * a k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (ha_nn k)
    dsimp only [K]; linarith
  let δ : ℝ := Real.sqrt (ε ^ 2 / (2 * K))
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (div_pos (sq_pos_of_pos hε) (by positivity))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun h hh_dist hh0 ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh0
  rw [zero_add, translateHPer_zero, dist_eq_norm]
  let w : HPer L m := h⁻¹ • (translateHPer L m h (PeriodicSobolev.toLower (Nat.le_succ m) u) -
      PeriodicSobolev.toLower (Nat.le_succ m) u) - dxCLM L m u
  have hw_sum := PeriodicSobolev.hasSum_norm_sq w
  have hw_term (k : Fin 1 → ℤ) :
      L ^ 1 * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff w.val k ^ 2 + torusSinCoeff w.val k ^ 2) =
        (((Real.cos (ω_fn k * h) - 1) / h) ^ 2 + (Real.sin (ω_fn k * h) / h - ω_fn k) ^ 2) *
          a k := by
    have hθ : transAngle L h k = ω_fn k * h := by dsimp only [transAngle, ω_fn]; ring
    have hc : torusCosCoeff w.val k =
        ((Real.cos (ω_fn k * h) - 1) / h) * torusCosCoeff u.val k -
          (Real.sin (ω_fn k * h) / h - ω_fn k) * torusSinCoeff u.val k := by
      dsimp only [w]
      rw [PeriodicSobolev.val_sub, PeriodicSobolev.val_smul, PeriodicSobolev.val_sub,
        torusCosCoeff_sub_periodic hL.out, torusCosCoeff_smul_periodic hL.out,
        torusCosCoeff_sub_periodic hL.out, torusCosCoeff_transAngle, torusCosCoeff_dxCLM,
        PeriodicSobolev.val_toLower, hθ]
      dsimp only [ω_fn]; field_simp [hh0]; ring
    have hs' : torusSinCoeff w.val k =
        (Real.sin (ω_fn k * h) / h - ω_fn k) * torusCosCoeff u.val k +
          ((Real.cos (ω_fn k * h) - 1) / h) * torusSinCoeff u.val k := by
      dsimp only [w]
      rw [PeriodicSobolev.val_sub, PeriodicSobolev.val_smul, PeriodicSobolev.val_sub,
        torusSinCoeff_sub_periodic hL.out, torusSinCoeff_smul_periodic hL.out,
        torusSinCoeff_sub_periodic hL.out, torusSinCoeff_transAngle, torusSinCoeff_dxCLM,
        PeriodicSobolev.val_toLower, hθ]
      dsimp only [ω_fn]; field_simp [hh0]; ring
    rw [hc, hs']; dsimp only [a]; ring
  let g : (Fin 1 → ℤ) → ℝ := fun k ↦
    (if k ∈ S then h ^ 2 * (2 * ω_fn k ^ 4 * a k) else 0) + (if k ∈ S then 0 else 5 * b k)
  have hle_g (k : Fin 1 → ℤ) :
      (((Real.cos (ω_fn k * h) - 1) / h) ^ 2 + (Real.sin (ω_fn k * h) / h - ω_fn k) ^ 2) * a k ≤
        g k := by
    have hbd := deriv_coeff_bounds (ω := ω_fn k) hh0
    have hωsq : ω_fn k ^ 2 * a k ≤ b k := by
      have hfreq : ω_fn k ^ 2 = periodicFreqSq L k := by
        dsimp only [ω_fn]; rw [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
      have h1 : ω_fn k ^ 2 ≤ 1 + periodicFreqSq L k := by linarith [hfreq]
      dsimp only [a, b]
      rw [pow_succ]
      calc ω_fn k ^ 2 * (L ^ 1 * (1 + periodicFreqSq L k) ^ m *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
          = (L ^ 1 * (1 + periodicFreqSq L k) ^ m *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) * ω_fn k ^ 2 := by ring
        _ ≤ (L ^ 1 * (1 + periodicFreqSq L k) ^ m *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) *
              (1 + periodicFreqSq L k) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (pow_nonneg hL.out.le 1)
              (one_add_periodicFreqSq_pow_pos L m k).le) (by positivity))
        _ = L ^ 1 * ((1 + periodicFreqSq L k) ^ m * (1 + periodicFreqSq L k)) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
    dsimp only [g]
    split_ifs
    · rw [add_zero]
      calc (((Real.cos (ω_fn k * h) - 1) / h) ^ 2 + (Real.sin (ω_fn k * h) / h - ω_fn k) ^ 2) *
              a k
          ≤ (2 * ω_fn k ^ 4 * h ^ 2) * a k := mul_le_mul_of_nonneg_right hbd.2 (ha_nn k)
        _ = h ^ 2 * (2 * ω_fn k ^ 4 * a k) := by ring
    · rw [zero_add]
      calc (((Real.cos (ω_fn k * h) - 1) / h) ^ 2 + (Real.sin (ω_fn k * h) / h - ω_fn k) ^ 2) *
              a k
          ≤ (5 * ω_fn k ^ 2) * a k := mul_le_mul_of_nonneg_right hbd.1 (ha_nn k)
        _ = 5 * (ω_fn k ^ 2 * a k) := by ring
        _ ≤ 5 * b k := mul_le_mul_of_nonneg_left hωsq (by norm_num)
  have hg_sum1 : Summable fun k ↦ if k ∈ S then h ^ 2 * (2 * ω_fn k ^ 4 * a k) else 0 :=
    summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
  have hg_sum2 : Summable fun k ↦ if k ∈ S then 0 else 5 * b k := by
    have h5 : Summable (fun k ↦ 5 * b k) := hbs.summable.mul_left 5
    refine h5.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (hb_nn k)])
      fun k ↦ by split_ifs <;> [exact mul_nonneg (by norm_num) (hb_nn k); exact le_rfl]
  have hnorm_sq : ‖w‖ ^ 2 ≤ ∑' k, g k :=
    hasSum_le hle_g (hw_sum.congr_fun fun k ↦ (hw_term k).symm) (hg_sum1.add hg_sum2).hasSum
  have hg_eq : ∑' k, g k =
      h ^ 2 * ∑ k ∈ S, 2 * ω_fn k ^ 4 * a k + 5 * (‖u‖ ^ 2 - ∑ k ∈ S, b k) := by
    dsimp only [g]
    rw [hg_sum1.tsum_add hg_sum2,
      tsum_eq_sum (s := S) fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk,
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.2 fun h ↦ absurd hk h,
      ← Finset.mul_sum]
    congr 1
    have h5fun : (fun k ↦ if k ∈ S then (0 : ℝ) else 5 * b k) =
        fun k ↦ 5 * (if k ∈ S then (0 : ℝ) else b k) := by
      ext k; split_ifs <;> simp
    rw [h5fun, tsum_mul_left, tsum_ite_compl_eq hbs S]
  have hh_sq : h ^ 2 < ε ^ 2 / (2 * K) := by
    have habs : |h| < δ := by simpa [Real.dist_eq] using hh_dist
    have h1 := pow_lt_pow_left₀ habs (abs_nonneg h) (by norm_num : 2 ≠ 0)
    rwa [sq_abs, Real.sq_sqrt (div_nonneg (sq_nonneg _) (by positivity))] at h1
  have h1_lt : h ^ 2 * ∑ k ∈ S, 2 * ω_fn k ^ 4 * a k < ε ^ 2 / 2 := by
    have hk_lt : ∑ k ∈ S, 2 * ω_fn k ^ 4 * a k < K := by dsimp only [K]; linarith
    have h1 : h ^ 2 * ∑ k ∈ S, 2 * ω_fn k ^ 4 * a k ≤ h ^ 2 * K :=
      mul_le_mul_of_nonneg_left hk_lt.le (sq_nonneg _)
    have h2 : h ^ 2 * K < (ε ^ 2 / (2 * K)) * K := mul_lt_mul_of_pos_right hh_sq hK_pos
    have h3 : (ε ^ 2 / (2 * K)) * K = ε ^ 2 / 2 := by field_simp [hK_pos.ne']
    linarith
  have h2_lt : 5 * (‖u‖ ^ 2 - ∑ k ∈ S, b k) < ε ^ 2 / 2 := by linarith
  have hw_sq_lt : ‖w‖ ^ 2 < ε ^ 2 := by linarith [hnorm_sq, hg_eq]
  nlinarith [norm_nonneg w, hε]

/-- Strong differentiability of translation $s \mapsto \mathrm{T}_s u \in
H^m_{\mathrm{per}}([0, L])$ with derivative $\mathrm{T}_s(\partial_x u)$ for any
$u \in H^{m+1}_{\mathrm{per}}([0, L])$. -/
theorem hasDerivAt_translateHPer {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : HPer L (m + 1)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ translateHPer L m t (PeriodicSobolev.toLower (Nat.le_succ m) u))
      (translateHPer L m s (dxCLM L m u)) s := by
  have h0 : HasDerivAt (fun t : ℝ ↦ translateHPer L m t
        (PeriodicSobolev.toLower (Nat.le_succ m) u)) (dxCLM L m u) (s - s) := by
    simpa only [sub_self] using hasDerivAt_translateHPer_zero u
  have h1 := HasDerivAt.comp_sub_const s s h0
  exact ((translateHPer L m s).hasFDerivAt.comp_hasDerivAt s h1).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_def]; rw [← translateHPer_add, add_sub_cancel])

end TranslationRegularity

end Papers.arxiv_2506_05547
