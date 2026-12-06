module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v1), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2510_01211.OneSidedMellin
public import Papers.arxiv_2510_01211.PricingFramework

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.Analysis.SpecialFunctions.WhittakerMellin
import PaperLib.Analysis.SpecialFunctions.WhittakerConnection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2510_01211.OneSidedSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Double-Sided Tempered Stable Mellin–Barnes Representation and Series Coefficients

Formalization of Section 3.2 (`sections/3_series_ts_new_notations.tex`, lines 250–452) and the
first part of Section 3.3 (Assumption 1 and coefficients `\eqref{eq:serie-gts-density}`) of
Agazzotti and Aguilar (`arXiv:2510.01211v1`) under standard Lean axioms:

- **Proposition 3.2** (`tsDensity_eq_mellinBarnes`, `tsDensity_eq_mellinBarnesIntegral`, and
  explicit canonical contour specialization `tsDensity_eq_mellinBarnes_sub_one_fourth`):
  3D Mellin–Barnes representation of $f_{\mathrm{TS}}(x)$ for $x > 0$ via `U_TS`, `u_TS`, `D_TS`,
  `d_TS`, characteristic vector `tsDensity_mbCharVec`, and admissible contour predicate
  `IsTsDensityContour`.
- **Assumption 1, non-resonance, and Diophantine conditions** (`IsIrrationalBetaPair`,
  `IsNonResonantBetaPair`, `IsDiophantineBetaPair`,
  `isDiophantineBetaPair_sqrt_two_sqrt_three`):
  hierarchy separating single-pole cancellation from absolute triple-series convergence.
- **Series coefficients** (`tsDensityCoeffOne`, `tsDensityCoeffTwo`, `tsDensitySeriesTerm`,
  `tsDensityCoeffOne_eq_gamma_ratio_of_pos`, `tsDensityCoeffOne_n3_zero`) used in the series
  expansion of $f_{\mathrm{TS}}(x)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Mellin–Barnes matrices, characteristic vector, and admissible contours -/

/-- Numerator matrix $U_{\mathrm{TS}}$ in Proposition 3.2. -/
def tsDensityMatrixU (βPos βNeg : ℝ) : Matrix (Fin 5) (Fin 3) ℝ :=
  !![-1 / 2, -1 / 2, 1;
      1 / 2,  1 / 2, 1;
      1 / 2, -1 / 2, -1;
     -βPos⁻¹, 0, 0;
      0, -βNeg⁻¹, 0]

theorem tsDensityMatrixU_def (βPos βNeg : ℝ) :
    tsDensityMatrixU βPos βNeg =
      !![-1 / 2, -1 / 2, 1;
          1 / 2,  1 / 2, 1;
          1 / 2, -1 / 2, -1;
         -βPos⁻¹, 0, 0;
          0, -βNeg⁻¹, 0] := by
  delta tsDensityMatrixU; rfl

/-- Numerator shift vector $\bm{u}_{\mathrm{TS}} = (0, 1, 0, 0, 0)^\top$ in Proposition 3.2. -/
def tsDensityVecU : Fin 5 → ℝ := ![0, 1, 0, 0, 0]

theorem tsDensityVecU_def : tsDensityVecU = ![0, 1, 0, 0, 0] := by
  delta tsDensityVecU; rfl

/-- Denominator matrix $D_{\mathrm{TS}}$ in Proposition 3.2. -/
def tsDensityMatrixD : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; -1, 0; 0, -1]

theorem tsDensityMatrixD_def : tsDensityMatrixD = !![1, 0; -1, 0; 0, -1] := by
  delta tsDensityMatrixD; rfl

/-- Denominator shift vector $\bm{d}_{\mathrm{TS}} = (1, 0, 0)^\top$ in Proposition 3.2. -/
def tsDensityVecD : Fin 3 → ℝ := ![1, 0, 0]

theorem tsDensityVecD_def : tsDensityVecD = ![1, 0, 0] := by
  delta tsDensityVecD; rfl

/-- Characteristic vector $\bm{\Delta} = (1/2 - \beta_+^{-1}, 1/2 - \beta_-^{-1}, 1)^\top$
associated to Proposition 3.2 (`\eqref{eq:def_Delta}`). -/
theorem tsDensity_mbCharVec (βPos βNeg : ℝ) :
    mbCharVec (n := 3) le_rfl (by decide : 2 ≤ 3) (tsDensityMatrixU βPos βNeg)
        tsDensityMatrixD =
      ![1 / 2 - βPos⁻¹, 1 / 2 - βNeg⁻¹, 1] := by
  ext k
  rw [mbCharVec_def]
  fin_cases k
  · simp [tsDensityMatrixU_def, tsDensityMatrixD_def, Fin.sum_univ_five, Fin.sum_univ_three]
    ring
  · simp [tsDensityMatrixU_def, tsDensityMatrixD_def, Fin.sum_univ_five, Fin.sum_univ_three]
    ring
  · simp [tsDensityMatrixU_def, Fin.sum_univ_five]

/-- Admissible vertical contour condition $U_{\mathrm{TS}} \bm{c} + \bm{u}_{\mathrm{TS}} > 0$
for Proposition 3.2. -/
def IsTsDensityContour (βPos βNeg : ℝ) (c : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 5,
    0 < (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) i).re

theorem isTsDensityContour_def (βPos βNeg : ℝ) (c : Fin 3 → ℝ) :
    IsTsDensityContour βPos βNeg c =
      ∀ i : Fin 5,
        0 < (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) i).re :=
  by delta IsTsDensityContour; rfl

private lemma affGammaArg_tsDensityU_re (βPos βNeg : ℝ) (c : Fin 3 → ℝ) :
    (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 0).re =
        -(c 0 + c 1) / 2 + c 2 ∧
      (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 1).re =
        1 + (c 0 + c 1) / 2 + c 2 ∧
      (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 2).re =
        (c 0 - c 1) / 2 - c 2 ∧
      (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 3).re =
        -βPos⁻¹ * c 0 ∧
      (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 4).re =
        -βNeg⁻¹ * c 1 := by
  simp only [Fin.isValue, affGammaArg_apply, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Fin.sum_univ_three,
    tsDensityMatrixU_def, tsDensityVecU_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add, one_mul, neg_mul]
  exact ⟨by ring, by ring, by ring, trivial, trivial⟩

/-- Explicit componentwise inequalities characterizing `IsTsDensityContour` for
$\beta_+ > 0$ and $\beta_- > 0$. -/
theorem isTsDensityContour_iff {βPos βNeg : ℝ} (hβPos : 0 < βPos) (hβNeg : 0 < βNeg)
    (c : Fin 3 → ℝ) :
    IsTsDensityContour βPos βNeg c ↔
      c 0 < 0 ∧ c 1 < 0 ∧
        max ((c 0 + c 1) / 2) (-1 - (c 0 + c 1) / 2) < c 2 ∧ c 2 < (c 0 - c 1) / 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := affGammaArg_tsDensityU_re βPos βNeg c
  rw [isTsDensityContour_def]
  constructor
  · intro h
    have hc0 : 0 < -βPos⁻¹ * c 0 := h3 ▸ h 3
    have hc1 : 0 < -βNeg⁻¹ * c 1 := h4 ▸ h 4
    have hc0_neg : c 0 < 0 := by
      have hmul : 0 < βPos⁻¹ * (-c 0) := by linarith
      exact neg_pos.mp (pos_of_mul_pos_right hmul (inv_pos.mpr hβPos).le)
    have hc1_neg : c 1 < 0 := by
      have hmul : 0 < βNeg⁻¹ * (-c 1) := by linarith
      exact neg_pos.mp (pos_of_mul_pos_right hmul (inv_pos.mpr hβNeg).le)
    have h0' : 0 < -(c 0 + c 1) / 2 + c 2 := h0 ▸ h 0
    have h1' : 0 < 1 + (c 0 + c 1) / 2 + c 2 := h1 ▸ h 1
    have h2' : 0 < (c 0 - c 1) / 2 - c 2 := h2 ▸ h 2
    exact ⟨hc0_neg, hc1_neg, max_lt (by linarith) (by linarith), by linarith⟩
  · rintro ⟨hc0, hc1, hmax, hc2⟩ i
    obtain ⟨hmax1, hmax2⟩ := max_lt_iff.mp hmax
    fin_cases i
    · change 0 < (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 0).re
      rw [h0]; linarith
    · change 0 < (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 1).re
      rw [h1]; linarith
    · change 0 < (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 2).re
      rw [h2]; linarith
    · change 0 < (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 3).re
      rw [h3]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hβPos)) hc0
    · change 0 < (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU (fun j ↦ (c j : ℂ)) 4).re
      rw [h4]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hβNeg)) hc1

/-- Every admissible contour satisfies $-1 < c_0$. -/
theorem isTsDensityContour_neg_one_lt {βPos βNeg : ℝ} (hβPos : 0 < βPos) (hβNeg : 0 < βNeg)
    {c : Fin 3 → ℝ} (hc : IsTsDensityContour βPos βNeg c) : -1 < c 0 := by
  obtain ⟨_, _, hmax, hup⟩ := (isTsDensityContour_iff hβPos hβNeg c).mp hc
  linarith [(max_lt_iff.mp hmax).2]

/-- Admissibility of the canonical contour $\bm{c} = (-1/2, -1/4, -1/4)^\top$. -/
theorem isTsDensityContour_sub_one_fourth {βPos βNeg : ℝ} (hβPos : 0 < βPos)
    (hβNeg : 0 < βNeg) :
    IsTsDensityContour βPos βNeg ![-1 / 2, -1 / 4, -1 / 4] := by
  rw [isTsDensityContour_iff hβPos hβNeg]
  norm_num

/-! ### Part 2: Proposition 3.2 (3D Mellin–Barnes representation) -/

private lemma tsScalePos_eq_tsOneSidedScale (α β : ℝ) :
    tsScalePos α β = tsOneSidedScale α β := by
  rw [tsScalePos_def, tsOneSidedScale_def]

private lemma tsScaleNeg_eq_tsOneSidedScale (α β : ℝ) :
    tsScaleNeg α β = tsOneSidedScale α β := by
  rw [tsScaleNeg_def, tsOneSidedScale_def]

private lemma tsPlusDensity_mb_kernel_integrable {α β c : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : c < 0) :
    Integrable (fun y : ℝ ↦
      (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
          Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
        (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ))) := by
  simpa using integrable_tsOneSided_mbIntegrand hα hβ0 hβ1 one_pos hc

private lemma continuous_tsOneSided_mb_kernel {α β c : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : c < 0) :
    Continuous (fun y : ℝ ↦
      (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
          Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
        (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ))) := by
  refine continuous_iff_continuousAt.mpr fun y : ℝ ↦ ?_
  have hc' :=
    ((tsOneSided_mbIntegrand_diffAt hα hβ0 hβ1 one_pos (s := (c : ℂ) + (y : ℂ) * Complex.I)
      (ne_neg_nat_div_of_re_or_im hβ0 (Or.inr fun k hk ↦ by
        linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) hβ0.le]))).continuousAt).comp
      (f := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)
  have hfn : ((fun w : ℂ ↦ (Complex.Gamma (-w / (β : ℂ)) / Complex.Gamma (-w)) *
        (tsOneSidedScale α β : ℂ) ^ (w / (β : ℂ)) * (1 : ℂ) ^ (-w - 1)) ∘
      fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I) =
      fun y : ℝ ↦ (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
        (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) := by
    ext t; simp
  rw [← hfn]; simpa only [Complex.ofReal_one] using hc'

private lemma exp_neg_mul_rpow_sum_integrableOn {lam x c₀ c₁ : ℝ} (hlam : 0 < lam) (hx : 0 < x)
    (hc₁ : c₁ < 0) :
    IntegrableOn
      (fun y : ℝ ↦ Real.exp (-lam * y) * (x + y) ^ (-c₀ - 1) * y ^ (-c₁ - 1)) (Ioi 0) := by
  have hint := Complex.integrableOn_Ioi_exp_neg_mul_cpow_add_cpow hlam hx (c₀ : ℂ)
    (s₂ := (c₁ : ℂ)) (by simpa using hc₁)
  refine hint.re.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  change (Complex.exp (-(lam : ℂ) * (y : ℂ)) * ((x : ℂ) + (y : ℂ)) ^ (-(c₀ : ℂ) - 1) *
    (y : ℂ) ^ (-(c₁ : ℂ) - 1)).re = _
  rw [show -(lam : ℂ) * (y : ℂ) = ((-lam * y : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    show (x : ℂ) + (y : ℂ) = ((x + y : ℝ) : ℂ) by push_cast; rfl,
    show -(c₀ : ℂ) - 1 = ((-c₀ - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by linarith : 0 ≤ x + y),
    show -(c₁ : ℂ) - 1 = ((-c₁ - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_tsDensity_y_s0_s1_prod {αPos βPos lamPos αNeg βNeg lamNeg x c₀ c₁ : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hx : 0 < x)
    (hc₀ : c₀ < 0) (hc₁ : c₁ < 0) :
    let ubarLam : ℝ := tsLamSum lamPos lamNeg
    let K₀ : ℝ → ℂ := fun y₀ ↦
      let s₀ : ℂ := (c₀ : ℂ) + (y₀ : ℂ) * Complex.I
      (Complex.Gamma (-s₀ / (βPos : ℂ)) / Complex.Gamma (-s₀)) *
        (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ))
    let K₁ : ℝ → ℂ := fun y₁ ↦
      let s₁ : ℂ := (c₁ : ℂ) + (y₁ : ℂ) * Complex.I
      (Complex.Gamma (-s₁ / (βNeg : ℂ)) / Complex.Gamma (-s₁)) *
        (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ))
    Integrable (fun p : ℝ × (ℝ × ℝ) ↦
      Complex.exp (-(ubarLam : ℂ) * (p.1 : ℂ)) *
        (((x : ℂ) + (p.1 : ℂ)) ^ (-((c₀ : ℂ) + (p.2.1 : ℂ) * Complex.I) - 1) *
          (p.1 : ℂ) ^ (-((c₁ : ℂ) + (p.2.2 : ℂ) * Complex.I) - 1)) *
        (K₀ p.2.1 * K₁ p.2.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
  intro ubarLam K₀ K₁
  have hubar : 0 < ubarLam := tsLamSum_pos hlamPos hlamNeg
  have hy_int : Integrable (fun y : ℝ ↦
      Real.exp (-ubarLam * y) * (x + y) ^ (-c₀ - 1) * y ^ (-c₁ - 1))
      (volume.restrict (Ioi (0 : ℝ))) :=
    exp_neg_mul_rpow_sum_integrableOn hubar hx hc₁
  have hK0_int : Integrable (fun y₀ : ℝ ↦ ‖K₀ y₀‖) volume := by
    simpa only [K₀, tsScalePos_eq_tsOneSidedScale] using
      (tsPlusDensity_mb_kernel_integrable hαPos hβPos0 hβPos1 hc₀).norm
  have hK1_int : Integrable (fun y₁ : ℝ ↦ ‖K₁ y₁‖) volume := by
    simpa only [K₁, tsScaleNeg_eq_tsOneSidedScale] using
      (tsPlusDensity_mb_kernel_integrable hαNeg hβNeg0 hβNeg1 hc₁).norm
  have hprod_dom : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
      (Real.exp (-ubarLam * p.1) * (x + p.1) ^ (-c₀ - 1) * p.1 ^ (-c₁ - 1)) *
        (‖K₀ p.2.1‖ * ‖K₁ p.2.2‖))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) :=
    hy_int.mul_prod (hK0_int.mul_prod hK1_int)
  have hK0c : Continuous K₀ := by
    simpa only [K₀, tsScalePos_eq_tsOneSidedScale] using
      continuous_tsOneSided_mb_kernel hαPos hβPos0 hβPos1 hc₀
  have hK1c : Continuous K₁ := by
    simpa only [K₁, tsScaleNeg_eq_tsOneSidedScale] using
      continuous_tsOneSided_mb_kernel hαNeg hβNeg0 hβNeg1 hc₁
  have hcontOn : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
      Complex.exp (-(ubarLam : ℂ) * (p.1 : ℂ)) *
        (((x : ℂ) + (p.1 : ℂ)) ^ (-((c₀ : ℂ) + (p.2.1 : ℂ) * Complex.I) - 1) *
          (p.1 : ℂ) ^ (-((c₁ : ℂ) + (p.2.2 : ℂ) * Complex.I) - 1)) *
        (K₀ p.2.1 * K₁ p.2.2)) (Ioi (0 : ℝ) ×ˢ univ) := by
    refine (((Complex.continuous_exp.comp (by fun_prop)).continuousOn).mul
      (((continuousOn_const.add
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn).cpow
        (by fun_prop) fun p hp ↦ Or.inl (by
          simp only [Pi.add_apply, Function.comp_apply, Complex.add_re, Complex.ofReal_re]
          linarith [hx, mem_Ioi.mp hp.1])).mul
        ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.cpow (by fun_prop)
          fun p hp ↦ Or.inl (by
            simpa only [Function.comp_apply, Complex.ofReal_re] using mem_Ioi.mp hp.1)))).mul
      ((hK0c.comp (continuous_fst.comp continuous_snd)).mul
        (hK1c.comp (continuous_snd.comp continuous_snd))).continuousOn
  have hmeas : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) ↦
      Complex.exp (-(ubarLam : ℂ) * (p.1 : ℂ)) *
        (((x : ℂ) + (p.1 : ℂ)) ^ (-((c₀ : ℂ) + (p.2.1 : ℂ) * Complex.I) - 1) *
          (p.1 : ℂ) ^ (-((c₁ : ℂ) + (p.2.2 : ℂ) * Complex.I) - 1)) *
        (K₀ p.2.1 * K₁ p.2.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
    rw [← Measure.restrict_univ (μ := volume.prod volume), Measure.prod_restrict]
    exact hcontOn.aestronglyMeasurable (measurableSet_Ioi.prod .univ)
  refine hprod_dom.mono' hmeas ?_
  have hae : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume),
      p.1 ∈ Ioi (0 : ℝ) := by
    rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi)]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ae_of_all _ fun _ ↦ hy
  filter_upwards [hae] with p (hy : 0 < p.1)
  have hre0 : (-((c₀ : ℂ) + (p.2.1 : ℂ) * Complex.I) - 1).re = -c₀ - 1 := by simp
  have hre1 : (-((c₁ : ℂ) + (p.2.2 : ℂ) * Complex.I) - 1).re = -c₁ - 1 := by simp
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
    show (-(ubarLam : ℂ) * (p.1 : ℂ)).re = -(ubarLam * p.1) by simp,
    show (x : ℂ) + (p.1 : ℂ) = ((x + p.1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.norm_cpow_eq_rpow_re_of_pos hy, hre0, hre1, neg_mul]
  exact le_of_eq (by ring)

private lemma tsDensity_inner_whittaker_step {ubarLam x : ℝ} (hubar : 0 < ubarLam)
    (hx : 0 < x) {s₀ s₁ : ℂ} {c₂ : ℝ} (hc₂₁ : ((s₀ + s₁) / 2).re < c₂)
    (hc₂₂ : (-1 - (s₀ + s₁) / 2).re < c₂) (hc₂₃ : c₂ < ((s₀ - s₁) / 2).re)
    (hs₁ : s₁.re < 0) :
    ∫ y in Ioi (0 : ℝ),
        Complex.exp (-(ubarLam : ℂ) * y) * ((x : ℂ) + y) ^ (-s₀ - 1) * (y : ℂ) ^ (-s₁ - 1) =
      Complex.Gamma (-s₁) * (ubarLam : ℂ) ^ ((s₀ + s₁) / 2) * (x : ℂ) ^ (-(s₀ + s₁) / 2 - 1) *
        Complex.verticalIntegral c₂ fun s₂ : ℂ ↦
          (Complex.Gamma (-(s₀ + s₁) / 2 + s₂) * Complex.Gamma (1 + (s₀ + s₁) / 2 + s₂) *
            Complex.Gamma ((s₀ - s₁) / 2 - s₂) /
            (Complex.Gamma (-s₁) * Complex.Gamma (1 + s₀))) *
            ((ubarLam * x : ℝ) : ℂ) ^ (-s₂) := by
  have hwh := Complex.integral_Ioi_exp_neg_mul_cpow_add_cpow hubar hx s₀ hs₁
  let κ : ℂ := (s₁ - s₀) / 2
  let μ : ℂ := -(1 + s₀ + s₁) / 2
  have h1 : -(1 / 2 + μ).re < c₂ := by
    rw [show 1 / 2 + μ = -((s₀ + s₁) / 2) by dsimp [μ]; ring, Complex.neg_re, neg_neg]
    exact hc₂₁
  have h2 : -(1 / 2 - μ).re < c₂ := by
    rw [show 1 / 2 - μ = -(-1 - (s₀ + s₁) / 2) by dsimp [μ]; ring, Complex.neg_re, neg_neg]
    exact hc₂₂
  have h3 : c₂ < (-κ).re := by
    rw [show -κ = (s₀ - s₁) / 2 by dsimp [κ]; ring]
    exact hc₂₃
  have hmb := Complex.exp_half_mul_whittakerW_eq_mellinBarnes h1 h2 h3 (mul_pos hubar hx)
  rw [Complex.ofReal_mul] at hmb
  rw [hwh, mul_assoc _ (Complex.exp ((ubarLam : ℂ) * x / 2)) _, hmb, Complex.verticalIntegral_def]
  have hcongr : ∀ y : ℝ,
      (Complex.Gamma (1 / 2 + μ + ((c₂ : ℂ) + y * Complex.I)) *
          Complex.Gamma (1 / 2 - μ + ((c₂ : ℂ) + y * Complex.I)) *
          Complex.Gamma (-κ - ((c₂ : ℂ) + y * Complex.I)) /
          (Complex.Gamma (1 / 2 + μ - κ) * Complex.Gamma (1 / 2 - μ - κ))) *
        ((ubarLam : ℂ) * (x : ℂ)) ^ (-((c₂ : ℂ) + y * Complex.I)) =
      (Complex.Gamma (-(s₀ + s₁) / 2 + ((c₂ : ℂ) + y * Complex.I)) *
          Complex.Gamma (1 + (s₀ + s₁) / 2 + ((c₂ : ℂ) + y * Complex.I)) *
          Complex.Gamma ((s₀ - s₁) / 2 - ((c₂ : ℂ) + y * Complex.I)) /
          (Complex.Gamma (-s₁) * Complex.Gamma (1 + s₀))) *
        ((ubarLam * x : ℝ) : ℂ) ^ (-((c₂ : ℂ) + y * Complex.I)) := fun y ↦ by
    rw [← Complex.ofReal_mul]
    congr 2
    · congr 1
      · congr 1
        · congr 1; dsimp [μ]; ring
        · congr 1; dsimp [μ]; ring
      · congr 1; dsimp [κ]; ring
    · congr 1
      · congr 1; dsimp [μ, κ]; ring
      · congr 1; dsimp [μ, κ]; ring
  simp_rw [hcongr]

private lemma tsDensity_mb_integrand_eq {ubarLam x : ℝ} (hubar : 0 < ubarLam) (hx : 0 < x)
    (αPos βPos αNeg βNeg : ℝ) (s₀ s₁ s₂ : ℂ) (hs₁ : s₁.re < 0) :
    (Complex.Gamma (-s₀ / (βPos : ℂ)) / Complex.Gamma (-s₀)) *
        (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
      ((Complex.Gamma (-s₁ / (βNeg : ℂ)) / Complex.Gamma (-s₁)) *
        (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ))) *
      (Complex.Gamma (-s₁) * (ubarLam : ℂ) ^ ((s₀ + s₁) / 2) * (x : ℂ) ^ (-(s₀ + s₁) / 2 - 1) *
        ((Complex.Gamma (-(s₀ + s₁) / 2 + s₂) * Complex.Gamma (1 + (s₀ + s₁) / 2 + s₂) *
          Complex.Gamma ((s₀ - s₁) / 2 - s₂) /
          (Complex.Gamma (-s₁) * Complex.Gamma (1 + s₀))) *
          ((ubarLam * x : ℝ) : ℂ) ^ (-s₂))) =
      gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂])
          (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) *
        (ubarLam : ℂ) ^ ((s₀ + s₁) / 2 - s₂) *
        (x : ℂ) ^ (-1 - (s₀ + s₁) / 2 - s₂) *
        (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
        (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ)) := by
  have hGs1 : Complex.Gamma (-s₁) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hs₁])
  have hubarC : (ubarLam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hubar.ne'
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hux_pow : ((ubarLam * x : ℝ) : ℂ) ^ (-s₂) =
      (ubarLam : ℂ) ^ (-s₂) * (x : ℂ) ^ (-s₂) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hubar.le hx.le]
  have hu_comb : (ubarLam : ℂ) ^ ((s₀ + s₁) / 2) * (ubarLam : ℂ) ^ (-s₂) =
      (ubarLam : ℂ) ^ ((s₀ + s₁) / 2 - s₂) := by
    rw [← Complex.cpow_add _ _ hubarC, sub_eq_add_neg]
  have hx_comb : (x : ℂ) ^ (-(s₀ + s₁) / 2 - 1) * (x : ℂ) ^ (-s₂) =
      (x : ℂ) ^ (-1 - (s₀ + s₁) / 2 - s₂) := by
    rw [← Complex.cpow_add _ _ hxC]; congr 1; ring
  have hprod_eq :
      gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂])
          (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) =
        (Complex.Gamma (-(s₀ + s₁) / 2 + s₂) * Complex.Gamma (1 + (s₀ + s₁) / 2 + s₂) *
          Complex.Gamma ((s₀ - s₁) / 2 - s₂) * Complex.Gamma (-s₀ / (βPos : ℂ)) *
          Complex.Gamma (-s₁ / (βNeg : ℂ))) /
          (Complex.Gamma (1 + s₀) * Complex.Gamma (-s₀) * Complex.Gamma (-s₁)) := by
    rw [gammaProdRatio_def, Fin.prod_univ_five, Fin.prod_univ_three]
    have hrow0 : affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂] 0 =
        -(s₀ + s₁) / 2 + s₂ := by
      simp [tsDensityMatrixU_def, tsDensityVecU_def, Fin.sum_univ_three]; ring
    have hrow1 : affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂] 1 =
        1 + (s₀ + s₁) / 2 + s₂ := by
      simp [tsDensityMatrixU_def, tsDensityVecU_def, Fin.sum_univ_three]; ring
    have hrow2 : affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂] 2 =
        (s₀ - s₁) / 2 - s₂ := by
      simp [tsDensityMatrixU_def, tsDensityVecU_def, Fin.sum_univ_three]; ring
    have hrow3 : affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂] 3 =
        -s₀ / (βPos : ℂ) := by
      simp [tsDensityMatrixU_def, tsDensityVecU_def, Fin.sum_univ_three, div_eq_mul_inv]; ring
    have hrow4 : affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂] 4 =
        -s₁ / (βNeg : ℂ) := by
      simp [tsDensityMatrixU_def, tsDensityVecU_def, Fin.sum_univ_three, div_eq_mul_inv]; ring
    have hd0 : affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁] 0 = 1 + s₀ := by
      simp [tsDensityMatrixD_def, tsDensityVecD_def, Fin.sum_univ_two]; ring
    have hd1 : affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁] 1 = -s₀ := by
      simp [tsDensityMatrixD_def, tsDensityVecD_def, Fin.sum_univ_two]
    have hd2 : affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁] 2 = -s₁ := by
      simp [tsDensityMatrixD_def, tsDensityVecD_def, Fin.sum_univ_two]
    rw [hrow0, hrow1, hrow2, hrow3, hrow4, hd0, hd1, hd2]
  rw [hprod_eq, hux_pow]
  calc (Complex.Gamma (-s₀ / (βPos : ℂ)) / Complex.Gamma (-s₀)) *
        (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
      ((Complex.Gamma (-s₁ / (βNeg : ℂ)) / Complex.Gamma (-s₁)) *
        (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ))) *
      (Complex.Gamma (-s₁) * (ubarLam : ℂ) ^ ((s₀ + s₁) / 2) * (x : ℂ) ^ (-(s₀ + s₁) / 2 - 1) *
        ((Complex.Gamma (-(s₀ + s₁) / 2 + s₂) * Complex.Gamma (1 + (s₀ + s₁) / 2 + s₂) *
          Complex.Gamma ((s₀ - s₁) / 2 - s₂) /
          (Complex.Gamma (-s₁) * Complex.Gamma (1 + s₀))) *
          ((ubarLam : ℂ) ^ (-s₂) * (x : ℂ) ^ (-s₂))))
      = ((Complex.Gamma (-(s₀ + s₁) / 2 + s₂) * Complex.Gamma (1 + (s₀ + s₁) / 2 + s₂) *
          Complex.Gamma ((s₀ - s₁) / 2 - s₂) * Complex.Gamma (-s₀ / (βPos : ℂ)) *
          Complex.Gamma (-s₁ / (βNeg : ℂ))) /
          (Complex.Gamma (1 + s₀) * Complex.Gamma (-s₀) * Complex.Gamma (-s₁))) *
        (Complex.Gamma (-s₁) / Complex.Gamma (-s₁)) *
        ((ubarLam : ℂ) ^ ((s₀ + s₁) / 2) * (ubarLam : ℂ) ^ (-s₂)) *
        ((x : ℂ) ^ (-(s₀ + s₁) / 2 - 1) * (x : ℂ) ^ (-s₂)) *
        (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
        (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ)) := by ring
    _ = _ := by rw [div_self hGs1, mul_one, hu_comb, hx_comb]

/-- **Proposition 3.2** (`\label{prop:density-Mellin-GTS}`, `\eqref{eq:density-Mellin-GTS}`),
iterated `Complex.verticalIntegral` form: for $x > 0$ and any admissible contour $\bm{c}$ with
$U_{\mathrm{TS}}\bm{c} + \bm{u}_{\mathrm{TS}} > 0$,
$$f_{\mathrm{TS}}(x) = \frac{e^{\gamma - \lambda_+ x}}{\beta_+ \beta_-}
  \int_{\bm{c} + \mathrm{i}\mathbb{R}^3}
  \Gamma\binom{U_{\mathrm{TS}}\bm{s} + \bm{u}_{\mathrm{TS}}}
    {D_{\mathrm{TS}}\bm{s}_{\le 2} + \bm{d}_{\mathrm{TS}}}
  \underline{\lambda}^{\frac{s_1+s_2}{2}-s_3} x^{-1-\frac{s_1+s_2}{2}-s_3}
  a_+^{s_1/\beta_+} a_-^{s_2/\beta_-}\,\frac{d\bm{s}}{(\mathrm{i} 2\pi)^3}.$$ -/
theorem tsDensity_eq_mellinBarnes {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    {c : Fin 3 → ℝ} (hc : IsTsDensityContour βPos βNeg c) {x : ℝ} (hx : 0 < x) :
    (tsDensity αPos βPos lamPos αNeg βNeg lamNeg x : ℂ) =
      (Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) /
          (βPos * βNeg) : ℂ) *
        Complex.verticalIntegral (c 0) fun s₀ : ℂ ↦
          Complex.verticalIntegral (c 1) fun s₁ : ℂ ↦
            Complex.verticalIntegral (c 2) fun s₂ : ℂ ↦
              gammaProdRatio
                  (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂])
                  (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) *
                (tsLamSum lamPos lamNeg : ℂ) ^ ((s₀ + s₁) / 2 - s₂) *
                (x : ℂ) ^ (-1 - (s₀ + s₁) / 2 - s₂) *
                (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
                (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ)) := by
  obtain ⟨hc0, hc1, hc2_lo, hc2_hi⟩ := (isTsDensityContour_iff hβPos0 hβNeg0 c).mp hc
  obtain ⟨hc2_lo1, hc2_lo2⟩ := max_lt_iff.mp hc2_lo
  have hubar : 0 < tsLamSum lamPos lamNeg := tsLamSum_pos hlamPos hlamNeg
  rw [tsDensity_eq_integral_Ioi hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg x]
  have hofReal : ((∫ y in Ioi (0 : ℝ),
        tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y : ℝ) : ℂ) =
      ∫ y in Ioi (0 : ℝ),
        (tsPlusDensity αPos βPos lamPos (x + y) : ℂ) *
          (tsPlusDensity αNeg βNeg lamNeg y : ℂ) := by
    refine (integral_ofReal (f := fun y : ℝ ↦
      tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y)).symm.trans ?_
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ Complex.ofReal_mul _ _
  rw [hofReal]
  let K₀ : ℝ → ℂ := fun y₀ ↦
    let s₀ : ℂ := (c 0 : ℂ) + (y₀ : ℂ) * Complex.I
    (Complex.Gamma (-s₀ / (βPos : ℂ)) / Complex.Gamma (-s₀)) *
      (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ))
  let K₁ : ℝ → ℂ := fun y₁ ↦
    let s₁ : ℂ := (c 1 : ℂ) + (y₁ : ℂ) * Complex.I
    (Complex.Gamma (-s₁ / (βNeg : ℂ)) / Complex.Gamma (-s₁)) *
      (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ))
  let G : ℝ → ℝ × ℝ → ℂ := fun y q ↦
    Complex.exp (-(tsLamSum lamPos lamNeg : ℂ) * (y : ℂ)) *
      (((x : ℂ) + (y : ℂ)) ^ (-((c 0 : ℂ) + (q.1 : ℂ) * Complex.I) - 1) *
        (y : ℂ) ^ (-((c 1 : ℂ) + (q.2 : ℂ) * Complex.I) - 1)) *
      (K₀ q.1 * K₁ q.2)
  let C₀ : ℂ := (Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) /
    (βPos * βNeg) : ℂ) * ((2 * Real.pi : ℂ) ^ 2)⁻¹
  have hpoint : ∀ y ∈ Ioi (0 : ℝ),
      (tsPlusDensity αPos βPos lamPos (x + y) : ℂ) *
          (tsPlusDensity αNeg βNeg lamNeg y : ℂ) =
        C₀ * ∫ q : ℝ × ℝ, G y q := fun y (hy : 0 < y) ↦ by
    have hmb1 := tsPlusDensity_eq_mellinBarnes (x := x + y) hαPos hβPos0 hβPos1 hlamPos hc0
      (by linarith)
    have hmb2 := tsPlusDensity_eq_mellinBarnes (x := y) hαNeg hβNeg0 hβNeg1 hlamNeg hc1 hy
    rw [hmb1, hmb2, Complex.verticalIntegral_def, Complex.verticalIntegral_def]
    rw [← tsScalePos_eq_tsOneSidedScale αPos βPos, ← tsScaleNeg_eq_tsOneSidedScale αNeg βNeg]
    have hmul_prod :
        (∫ y₀ : ℝ, K₀ y₀ * ((x : ℂ) + (y : ℂ)) ^ (-((c 0 : ℂ) + (y₀ : ℂ) * Complex.I) - 1)) *
            (∫ y₁ : ℝ, K₁ y₁ * (y : ℂ) ^ (-((c 1 : ℂ) + (y₁ : ℂ) * Complex.I) - 1)) =
          ∫ q : ℝ × ℝ,
            (K₀ q.1 * ((x : ℂ) + (y : ℂ)) ^ (-((c 0 : ℂ) + (q.1 : ℂ) * Complex.I) - 1)) *
              (K₁ q.2 * (y : ℂ) ^ (-((c 1 : ℂ) + (q.2 : ℂ) * Complex.I) - 1)) :=
      (integral_prod_mul _ _).symm
    have hexp_eq :
        ((Real.exp (-lamPos * (x + y) + tsScalePos αPos βPos * lamPos ^ βPos) / βPos : ℝ) : ℂ) *
            (2 * Real.pi : ℂ)⁻¹ *
          (((Real.exp (-lamNeg * y + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) / βNeg : ℝ) : ℂ) *
            (2 * Real.pi : ℂ)⁻¹) =
          C₀ * Complex.exp (-(tsLamSum lamPos lamNeg : ℂ) * (y : ℂ)) := by
      have harg : -lamPos * (x + y) + tsScalePos αPos βPos * lamPos ^ βPos +
            (-lamNeg * y + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) =
          (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) +
            (-(tsLamSum lamPos lamNeg * y)) := by
        rw [tsGammaParam_def, tsLamSum_def]; ring
      dsimp only [C₀]
      rw [show -(tsLamSum lamPos lamNeg : ℂ) * (y : ℂ) =
          ((-(tsLamSum lamPos lamNeg * y) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      have hE : Real.exp (-lamPos * (x + y) + tsScalePos αPos βPos * lamPos ^ βPos) *
            Real.exp (-lamNeg * y + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) =
          Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) *
            Real.exp (-(tsLamSum lamPos lamNeg * y)) := by
        rw [← Real.exp_add, ← Real.exp_add, harg]
      calc ((Real.exp (-lamPos * (x + y) + tsScalePos αPos βPos * lamPos ^ βPos) / βPos : ℝ) : ℂ) *
              (2 * Real.pi : ℂ)⁻¹ *
            (((Real.exp (-lamNeg * y + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) / βNeg : ℝ) : ℂ) *
              (2 * Real.pi : ℂ)⁻¹)
          = ((Real.exp (-lamPos * (x + y) + tsScalePos αPos βPos * lamPos ^ βPos) *
                Real.exp (-lamNeg * y + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) : ℝ) : ℂ) /
              ((βPos * βNeg : ℝ) : ℂ) * ((2 * Real.pi : ℂ) ^ 2)⁻¹ := by
            push_cast; ring
        _ = _ := by rw [hE]; push_cast; ring
    rw [show (∫ y₀ : ℝ,
          (Complex.Gamma (-((c 0 : ℂ) + (y₀ : ℂ) * Complex.I) / (βPos : ℂ)) /
              Complex.Gamma (-((c 0 : ℂ) + (y₀ : ℂ) * Complex.I))) *
            (tsScalePos αPos βPos : ℂ) ^ (((c 0 : ℂ) + (y₀ : ℂ) * Complex.I) / (βPos : ℂ)) *
            ((x + y : ℝ) : ℂ) ^ (-((c 0 : ℂ) + (y₀ : ℂ) * Complex.I) - 1)) =
        ∫ y₀ : ℝ, K₀ y₀ * ((x : ℂ) + (y : ℂ)) ^ (-((c 0 : ℂ) + (y₀ : ℂ) * Complex.I) - 1) by
        refine integral_congr_ae (.of_forall fun y₀ ↦ ?_); dsimp [K₀]; push_cast; rfl]
    rw [show (∫ y₁ : ℝ,
          (Complex.Gamma (-((c 1 : ℂ) + (y₁ : ℂ) * Complex.I) / (βNeg : ℂ)) /
              Complex.Gamma (-((c 1 : ℂ) + (y₁ : ℂ) * Complex.I))) *
            (tsScaleNeg αNeg βNeg : ℂ) ^ (((c 1 : ℂ) + (y₁ : ℂ) * Complex.I) / (βNeg : ℂ)) *
            (y : ℂ) ^ (-((c 1 : ℂ) + (y₁ : ℂ) * Complex.I) - 1)) =
        ∫ y₁ : ℝ, K₁ y₁ * (y : ℂ) ^ (-((c 1 : ℂ) + (y₁ : ℂ) * Complex.I) - 1) by
        refine integral_congr_ae (.of_forall fun y₁ ↦ ?_); dsimp [K₁]]
    calc ((Real.exp (-lamPos * (x + y) + tsScalePos αPos βPos * lamPos ^ βPos) / βPos : ℂ) *
            ((2 * Real.pi : ℂ)⁻¹ * ∫ y₀, K₀ y₀ * ((x : ℂ) + y) ^
              (-((c 0 : ℂ) + (y₀ : ℂ) * Complex.I) - 1))) *
          ((Real.exp (-lamNeg * y + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) / βNeg : ℂ) *
            ((2 * Real.pi : ℂ)⁻¹ * ∫ y₁, K₁ y₁ * (y : ℂ) ^
              (-((c 1 : ℂ) + (y₁ : ℂ) * Complex.I) - 1)))
        = (((Real.exp (-lamPos * (x + y) + tsScalePos αPos βPos * lamPos ^ βPos) / βPos : ℝ) : ℂ) *
              (2 * Real.pi : ℂ)⁻¹ *
            (((Real.exp (-lamNeg * y + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) / βNeg : ℝ) : ℂ) *
              (2 * Real.pi : ℂ)⁻¹)) *
          ((∫ y₀, K₀ y₀ * ((x : ℂ) + y) ^ (-((c 0 : ℂ) + (y₀ : ℂ) * Complex.I) - 1)) *
            (∫ y₁, K₁ y₁ * (y : ℂ) ^ (-((c 1 : ℂ) + (y₁ : ℂ) * Complex.I) - 1))) := by
          push_cast; ring
      _ = C₀ * Complex.exp (-(tsLamSum lamPos lamNeg : ℂ) * (y : ℂ)) *
            ∫ q : ℝ × ℝ,
              (K₀ q.1 * ((x : ℂ) + (y : ℂ)) ^ (-((c 0 : ℂ) + (q.1 : ℂ) * Complex.I) - 1)) *
                (K₁ q.2 * (y : ℂ) ^ (-((c 1 : ℂ) + (q.2 : ℂ) * Complex.I) - 1)) := by
          rw [hexp_eq, hmul_prod]
      _ = C₀ * ∫ q : ℝ × ℝ, G y q := by
          rw [mul_assoc, ← integral_const_mul]
          congr 1; refine integral_congr_ae (.of_forall fun q ↦ ?_); dsimp [G]; ring
  have hint_prod : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
    simpa only [Function.uncurry_def, G, K₀, K₁] using
      integrable_tsDensity_y_s0_s1_prod hαPos hβPos0 hβPos1 hαNeg hβNeg0 hβNeg1
        hlamPos hlamNeg hx hc0 hc1
  have hswap := MeasureTheory.integral_integral_swap hint_prod
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul, Measure.volume_eq_prod,
    hswap]
  have hinner_pt : ∀ q : ℝ × ℝ, ∫ y in Ioi (0 : ℝ), G y q =
      Complex.verticalIntegral (c 2) fun s₂ : ℂ ↦
        gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
            ![(c 0 : ℂ) + (q.1 : ℂ) * Complex.I, (c 1 : ℂ) + (q.2 : ℂ) * Complex.I, s₂])
          (affGammaArg tsDensityMatrixD tsDensityVecD
            ![(c 0 : ℂ) + (q.1 : ℂ) * Complex.I, (c 1 : ℂ) + (q.2 : ℂ) * Complex.I]) *
        (tsLamSum lamPos lamNeg : ℂ) ^
          (((c 0 : ℂ) + (q.1 : ℂ) * Complex.I + ((c 1 : ℂ) + (q.2 : ℂ) * Complex.I)) / 2 - s₂) *
        (x : ℂ) ^
          (-1 - ((c 0 : ℂ) + (q.1 : ℂ) * Complex.I + ((c 1 : ℂ) + (q.2 : ℂ) * Complex.I)) / 2 -
            s₂) *
        (tsScalePos αPos βPos : ℂ) ^ (((c 0 : ℂ) + (q.1 : ℂ) * Complex.I) / (βPos : ℂ)) *
        (tsScaleNeg αNeg βNeg : ℂ) ^
          (((c 1 : ℂ) + (q.2 : ℂ) * Complex.I) / (βNeg : ℂ)) := fun q ↦ by
    set s₀ : ℂ := (c 0 : ℂ) + (q.1 : ℂ) * Complex.I
    set s₁ : ℂ := (c 1 : ℂ) + (q.2 : ℂ) * Complex.I
    have hrew_y : (fun y : ℝ ↦ G y q) = fun y : ℝ ↦
        (Complex.exp (-(tsLamSum lamPos lamNeg : ℂ) * (y : ℂ)) *
          ((x : ℂ) + (y : ℂ)) ^ (-s₀ - 1) * (y : ℂ) ^ (-s₁ - 1)) * (K₀ q.1 * K₁ q.2) := by
      ext y; dsimp [G, s₀, s₁]; ring
    rw [hrew_y, integral_mul_const]
    have hre_s01 : ((s₀ + s₁) / 2).re = (c 0 + c 1) / 2 := by simp [s₀, s₁]
    have hre_s01' : (-1 - (s₀ + s₁) / 2).re = -1 - (c 0 + c 1) / 2 := by simp [s₀, s₁]
    have hre_s01_sub : ((s₀ - s₁) / 2).re = (c 0 - c 1) / 2 := by simp [s₀, s₁]
    have hs1_re : s₁.re < 0 := by simpa [s₁] using hc1
    have hwh := tsDensity_inner_whittaker_step hubar hx (c₂ := c 2)
      (hre_s01.symm ▸ hc2_lo1) (hre_s01'.symm ▸ hc2_lo2) (hre_s01_sub.symm ▸ hc2_hi) hs1_re
    rw [hwh, mul_comm _ (K₀ q.1 * K₁ q.2),
      ← mul_assoc (K₀ q.1 * K₁ q.2) _ (Complex.verticalIntegral _ _),
      ← Complex.verticalIntegral_const_mul]
    refine Complex.verticalIntegral_congr fun y₂ ↦ ?_
    set s₂ : ℂ := (c 2 : ℂ) + (y₂ : ℂ) * Complex.I
    have hmb_id := tsDensity_mb_integrand_eq hubar hx αPos βPos αNeg βNeg s₀ s₁ s₂ hs1_re
    simpa [K₀, K₁, s₀, s₁, mul_assoc] using hmb_id
  have hint_q : Integrable (fun q : ℝ × ℝ ↦
      Complex.verticalIntegral (c 2) fun s₂ : ℂ ↦
        gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
            ![(c 0 : ℂ) + (q.1 : ℂ) * Complex.I, (c 1 : ℂ) + (q.2 : ℂ) * Complex.I, s₂])
          (affGammaArg tsDensityMatrixD tsDensityVecD
            ![(c 0 : ℂ) + (q.1 : ℂ) * Complex.I, (c 1 : ℂ) + (q.2 : ℂ) * Complex.I]) *
        (tsLamSum lamPos lamNeg : ℂ) ^
          (((c 0 : ℂ) + (q.1 : ℂ) * Complex.I + ((c 1 : ℂ) + (q.2 : ℂ) * Complex.I)) / 2 - s₂) *
        (x : ℂ) ^
          (-1 - ((c 0 : ℂ) + (q.1 : ℂ) * Complex.I + ((c 1 : ℂ) + (q.2 : ℂ) * Complex.I)) / 2 -
            s₂) *
        (tsScalePos αPos βPos : ℂ) ^ (((c 0 : ℂ) + (q.1 : ℂ) * Complex.I) / (βPos : ℂ)) *
        (tsScaleNeg αNeg βNeg : ℂ) ^ (((c 1 : ℂ) + (q.2 : ℂ) * Complex.I) / (βNeg : ℂ))) :=
    hint_prod.integral_prod_right.congr (.of_forall fun q ↦ hinner_pt q)
  rw [integral_congr_ae (.of_forall fun q ↦ hinner_pt q), integral_prod _ hint_q]
  dsimp only [C₀]
  rw [Complex.verticalIntegral_def (c 0)]
  simp_rw [Complex.verticalIntegral_def (c 1), integral_const_mul]
  rw [show ((2 * Real.pi : ℂ) ^ 2)⁻¹ = (2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹ by ring]
  ring

private lemma ofReal_rpow_cpow {a : ℝ} (ha : 0 < a) (b : ℝ) (s : ℂ) :
    ((a ^ b : ℝ) : ℂ) ^ s = (a : ℂ) ^ (s * (b : ℂ)) := by
  have him : (Complex.log (a : ℂ) * (b : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log ha.le, ← Complex.ofReal_mul]; simp
  rw [Complex.ofReal_cpow ha.le, ← Complex.cpow_mul s (by rw [him]; linarith [Real.pi_pos])
    (by rw [him]; exact Real.pi_pos.le)]
  congr 1; ring

private lemma ofReal_inv_cpow {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ((a⁻¹ : ℝ) : ℂ) ^ s = (a : ℂ) ^ (-s) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (inv_ne_zero haC),
    Complex.cpow_def_of_ne_zero haC, ← Complex.ofReal_log ha.le,
    Complex.log_inv _ (by rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_ne_zero.symm),
    ← Complex.ofReal_log ha.le, neg_mul, mul_neg]

private lemma integrable_fin3_exp_neg_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : Fin 3 → ℝ ↦ Real.exp (-δ * (|y 0| + |y 1| + |y 2|))) := by
  refine (TauCeti.integrable_exp_neg_mul_norm (E := Fin 3 → ℝ) volume hδ).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  have hnorm : ‖y‖ ≤ |y 0| + |y 1| + |y 2| := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i ↦ by fin_cases i <;> simp [Real.norm_eq_abs] <;>
      linarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma exists_global_vertical_Gamma_bounds {a : ℝ} (ha : 0 < a) :
    ∃ c₁ c₂ P : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ P ∧ ∀ b : ℝ,
      c₁ * (1 + |b|) ^ (-P) * Real.exp (-(Real.pi / 2) * |b|) ≤
        ‖Complex.Gamma ((a : ℂ) + (b : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        c₂ * (1 + |b|) ^ P * Real.exp (-(Real.pi / 2) * |b|) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hbd⟩ := Complex.exists_vertical_Gamma_bounds a
  let P : ℝ := |a - 1 / 2|
  let g : ℝ → ℝ := fun b ↦ ‖Complex.Gamma ((a : ℂ) + (b : ℂ) * Complex.I)‖
  have hcont : Continuous g := Continuous.norm (continuous_iff_continuousAt.mpr fun b ↦
    (Complex.differentiableAt_Gamma _ fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
        Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt.comp (by fun_prop))
  obtain ⟨bmin, -, hbmin⟩ := isCompact_Icc.exists_isMinOn (⟨0, by norm_num⟩ :
    (Icc (-1 : ℝ) 1).Nonempty) hcont.continuousOn
  obtain ⟨bmax, hbmax_mem, hbmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num⟩ :
    (Icc (-1 : ℝ) 1).Nonempty) hcont.continuousOn
  have hm₁ : 0 < g bmin := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [ha]))
  have hm₂ : 0 < g bmax := lt_of_lt_of_le hm₁ (hbmin hbmax_mem)
  refine ⟨min k₁ (g bmin), max k₂ (g bmax * Real.exp (Real.pi / 2)), P,
    lt_min hk₁ hm₁, lt_max_of_lt_left hk₂, abs_nonneg _, fun b ↦ ?_⟩
  rcases le_or_gt 1 |b| with hb | hb
  · obtain ⟨hlo, hhi⟩ := hbd b hb
    have hP : -P ≤ a - 1 / 2 ∧ a - 1 / 2 ≤ P := ⟨neg_abs_le _, le_abs_self _⟩
    have hexp_eq : -Real.pi * |b| / 2 = -(Real.pi / 2) * |b| := by ring
    refine ⟨le_trans ?_ hlo, hhi.trans ?_⟩
    · rw [hexp_eq]
      have h1 : (1 + |b|) ^ (-P) ≤ |b| ^ (-P) := Real.rpow_le_rpow_of_nonpos
        (by linarith) (by linarith) (neg_nonpos.mpr (abs_nonneg _))
      have h2 : |b| ^ (-P) ≤ |b| ^ (a - 1 / 2) := Real.rpow_le_rpow_of_exponent_le hb hP.1
      have h3 : min k₁ (g bmin) ≤ k₁ := min_le_left _ _
      gcongr; exact h1.trans h2
    · rw [hexp_eq]
      have h1 : |b| ^ (a - 1 / 2) ≤ |b| ^ P := Real.rpow_le_rpow_of_exponent_le hb hP.2
      have h2 : |b| ^ P ≤ (1 + |b|) ^ P :=
        Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)
      have h3 : k₂ ≤ max k₂ (g bmax * Real.exp (Real.pi / 2)) := le_max_left _ _
      gcongr; exact h1.trans h2
  · have hbI : b ∈ Icc (-1 : ℝ) 1 := abs_le.mp hb.le
    refine ⟨le_trans ?_ (hbmin hbI), (hbmax hbI).trans ?_⟩
    · have h1 : (1 + |b|) ^ (-P) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [abs_nonneg b]) (neg_nonpos.mpr (abs_nonneg _))
      have h2 : Real.exp (-(Real.pi / 2) * |b|) ≤ 1 := Real.exp_le_one_iff.mpr
        (by nlinarith [Real.pi_pos, abs_nonneg b])
      calc min k₁ (g bmin) * (1 + |b|) ^ (-P) * Real.exp (-(Real.pi / 2) * |b|)
          ≤ g bmin * 1 * 1 := by gcongr; exact min_le_right _ _
        _ = g bmin := by ring
    · have h1 : 1 ≤ (1 + |b|) ^ P := Real.one_le_rpow (by linarith [abs_nonneg b]) (abs_nonneg _)
      have h2 : Real.exp (-Real.pi / 2) ≤ Real.exp (-(Real.pi / 2) * |b|) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hb.le])
      calc g bmax = g bmax * Real.exp (Real.pi / 2) * 1 * Real.exp (-Real.pi / 2) := by
            rw [mul_one, mul_assoc (g bmax), ← Real.exp_add,
              show Real.pi / 2 + -Real.pi / 2 = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ max k₂ (g bmax * Real.exp (Real.pi / 2)) * (1 + |b|) ^ P *
              Real.exp (-(Real.pi / 2) * |b|) := by
            gcongr; exact le_max_right _ _

private lemma integrable_tsDensity_mb_fin3 {βPos βNeg : ℝ} (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) {c q : Fin 3 → ℝ}
    (hc : IsTsDensityContour βPos βNeg c) (hq : ∀ i : Fin 3, 0 < q i) :
    Integrable (fun y : Fin 3 → ℝ ↦
      gammaProdRatio
          (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
            (vecPrefix 3 le_rfl (mbContourPoint c y)))
          (affGammaArg tsDensityMatrixD tsDensityVecD
            (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y))) *
        ∏ i : Fin 3, (q i : ℂ) ^ (mbContourPoint c y i)) := by
  obtain ⟨hc0, hc1, hc2_lo, hc2_hi⟩ := (isTsDensityContour_iff hβPos0 hβNeg0 c).mp hc
  obtain ⟨hc2_lo1, hc2_lo2⟩ := max_lt_iff.mp hc2_lo
  have hcm1 : -1 < c 0 := isTsDensityContour_neg_one_lt hβPos0 hβNeg0 hc
  let u : Fin 5 → ℝ := ![-(c 0 + c 1) / 2 + c 2, 1 + (c 0 + c 1) / 2 + c 2,
    (c 0 - c 1) / 2 - c 2, -βPos⁻¹ * c 0, -βNeg⁻¹ * c 1]
  let d : Fin 3 → ℝ := ![1 + c 0, -c 0, -c 1]
  have hu_pos : ∀ i : Fin 5, 0 < u i := fun i ↦ by
    fin_cases i <;> dsimp [u]
    · linarith
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hβPos0)) hc0
    · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hβNeg0)) hc1
  have hd_pos : ∀ j : Fin 3, 0 < d j := fun j ↦ by fin_cases j <;> dsimp [d] <;> linarith
  let v : (Fin 3 → ℝ) → Fin 5 → ℝ := fun y ↦
    ![-(y 0 + y 1) / 2 + y 2, (y 0 + y 1) / 2 + y 2, (y 0 - y 1) / 2 - y 2,
      -βPos⁻¹ * y 0, -βNeg⁻¹ * y 1]
  let w : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y ↦ ![y 0, -y 0, -y 1]
  have hu_eq : ∀ (y : Fin 3 → ℝ) (i : Fin 5),
      affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
          (vecPrefix 3 le_rfl (mbContourPoint c y)) i =
        (u i : ℂ) + (v y i : ℂ) * Complex.I := fun y i ↦ by
    fin_cases i <;> simp [affGammaArg_apply, vecPrefix_apply, mbContourPoint_apply,
      Fin.sum_univ_three, tsDensityMatrixU_def, tsDensityVecU_def, u, v] <;> ring
  have hd_eq : ∀ (y : Fin 3 → ℝ) (j : Fin 3),
      affGammaArg tsDensityMatrixD tsDensityVecD
          (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y)) j =
        (d j : ℂ) + (w y j : ℂ) * Complex.I := fun y j ↦ by
    fin_cases j <;> simp [affGammaArg_apply, vecPrefix_apply, mbContourPoint_apply,
      Fin.sum_univ_two, tsDensityMatrixD_def, tsDensityVecD_def, d, w] <;> ring
  have hv_cont : ∀ i : Fin 5, Continuous (fun y : Fin 3 → ℝ ↦ v y i) := fun i ↦ by
    fin_cases i <;> dsimp [v] <;> fun_prop
  have hw_cont : ∀ j : Fin 3, Continuous (fun y : Fin 3 → ℝ ↦ w y j) := fun j ↦ by
    fin_cases j <;> dsimp [w] <;> fun_prop
  have hcont : Continuous (fun y : Fin 3 → ℝ ↦
      gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
          (vecPrefix 3 le_rfl (mbContourPoint c y)))
        (affGammaArg tsDensityMatrixD tsDensityVecD
          (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y))) *
        ∏ i : Fin 3, (q i : ℂ) ^ (mbContourPoint c y i)) := by
    have hu_c : ∀ i : Fin 5, Continuous fun y : Fin 3 → ℝ ↦
        Complex.Gamma (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
          (vecPrefix 3 le_rfl (mbContourPoint c y)) i) := fun i ↦ by
      simp_rw [hu_eq]
      exact continuous_iff_continuousAt.mpr fun y ↦ (Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have hre := congrArg Complex.re hk
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
          Complex.natCast_re] at hre
        linarith [hu_pos i, Nat.cast_nonneg (α := ℝ) k]).continuousAt.comp
        ((continuous_const.add ((Complex.continuous_ofReal.comp (hv_cont i)).mul
          continuous_const)).continuousAt)
    have hd_c : ∀ j : Fin 3, Continuous fun y : Fin 3 → ℝ ↦
        Complex.Gamma (affGammaArg tsDensityMatrixD tsDensityVecD
          (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y)) j) := fun j ↦ by
      simp_rw [hd_eq]
      exact continuous_iff_continuousAt.mpr fun y ↦ (Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have hre := congrArg Complex.re hk
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
          Complex.natCast_re] at hre
        linarith [hd_pos j, Nat.cast_nonneg (α := ℝ) k]).continuousAt.comp
        ((continuous_const.add ((Complex.continuous_ofReal.comp (hw_cont j)).mul
          continuous_const)).continuousAt)
    have hq_c : ∀ i : Fin 3, Continuous fun y : Fin 3 → ℝ ↦
        (q i : ℂ) ^ (mbContourPoint c y i) := fun i ↦ by
      have hqC : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq i).ne'
      simp_rw [mbContourPoint_apply, Complex.cpow_def_of_ne_zero hqC]; fun_prop
    have hd_nz : ∀ y : Fin 3 → ℝ, ∏ j : Fin 3, Complex.Gamma (affGammaArg tsDensityMatrixD
        tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y)) j) ≠ 0 :=
      fun y ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [hd_eq]; exact Complex.Gamma_ne_zero_of_re_pos (by simp [hd_pos j])
    simp_rw [gammaProdRatio_def]
    exact Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) hd_nz) (by fun_prop)
  choose Cu_lo Cu_hi Pu _ hCu_hi hPu hbd_u using fun i : Fin 5 ↦
    exists_global_vertical_Gamma_bounds (hu_pos i)
  choose Cd_lo Cd_hi Qd hCd_lo _ hQd hbd_d using fun j : Fin 3 ↦
    exists_global_vertical_Gamma_bounds (hd_pos j)
  let α : ℝ := min (1 / 2) ((βPos⁻¹ - 1) / 2)
  have hβPos_inv : 1 < βPos⁻¹ := (one_lt_inv₀ hβPos0).mpr hβPos1
  have hβNeg_inv : 1 < βNeg⁻¹ := (one_lt_inv₀ hβNeg0).mpr hβNeg1
  have hα_pos : 0 < α := lt_min (by norm_num) (half_pos (sub_pos.mpr hβPos_inv))
  let δ₀ : ℝ := min ((βPos⁻¹ - 1) / 2) (min (βNeg⁻¹ - 1) (2 * α))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos (sub_pos.mpr hβPos_inv))
    (lt_min (sub_pos.mpr hβNeg_inv) (by linarith))
  let ε : ℝ := (Real.pi / 4) * δ₀
  have hε : 0 < ε := mul_pos (div_pos Real.pi_pos (by norm_num)) hδ₀
  let P_tot : ℝ := (∑ i : Fin 5, Pu i) + (∑ j : Fin 3, Qd j)
  have hP_tot : 0 ≤ P_tot := add_nonneg (Finset.sum_nonneg fun i _ ↦ hPu i)
    (Finset.sum_nonneg fun j _ ↦ hQd j)
  let M : ℕ := ⌈P_tot⌉₊
  let K : ℝ := max 1 (max βPos⁻¹ βNeg⁻¹)
  have hK1 : 1 ≤ K := le_max_left _ _
  let C_prod : ℝ := (∏ i : Fin 5, Cu_hi i) * (∏ j : Fin 3, (Cd_lo j)⁻¹) *
    (∏ i : Fin 3, (q i) ^ (c i)) * K ^ P_tot * ((M.factorial : ℝ) / ε ^ M) * Real.exp ε
  refine ((integrable_fin3_exp_neg_abs hε).const_mul C_prod).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  let S : ℝ := |y 0| + |y 1| + |y 2|
  have hS : 0 ≤ S := by positivity
  have hv_le : ∀ i : Fin 5, 1 + |v y i| ≤ K * (1 + S) := fun i ↦ by
    have hK_p : βPos⁻¹ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK_n : βNeg⁻¹ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hy01 : |y 0| ≤ S ∧ |y 1| ≤ S := by
      dsimp [S]
      exact ⟨by linarith [abs_nonneg (y 1), abs_nonneg (y 2)],
        by linarith [abs_nonneg (y 0), abs_nonneg (y 2)]⟩
    have hvi : |v y i| ≤ K * S := by
      fin_cases i <;> dsimp [v]
      · refine (le_trans (abs_add_le _ _) ?_).trans (le_mul_of_one_le_left hS hK1)
        rw [abs_div, abs_neg, abs_two]; dsimp [S]
        linarith [abs_add_le (y 0) (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
      · refine (le_trans (abs_add_le _ _) ?_).trans (le_mul_of_one_le_left hS hK1)
        rw [abs_div, abs_two]; dsimp [S]
        linarith [abs_add_le (y 0) (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
      · refine (le_trans (abs_sub_le _ 0 _) ?_).trans (le_mul_of_one_le_left hS hK1)
        have h01 : |y 0 - y 1| ≤ |y 0| + |y 1| := by simpa using abs_sub_le (y 0) 0 (y 1)
        rw [sub_zero, zero_sub, abs_neg, abs_div, abs_two]; dsimp [S]
        linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      · rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβPos0)]
        exact (mul_le_mul_of_nonneg_right hK_p (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hy01.1 (by positivity))
      · rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβNeg0)]
        exact (mul_le_mul_of_nonneg_right hK_n (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hy01.2 (by positivity))
    nlinarith
  have hw_le : ∀ j : Fin 3, 1 + |w y j| ≤ K * (1 + S) := fun j ↦ by
    have hwj : |w y j| ≤ S := by
      fin_cases j <;> dsimp [w, S] <;> try rw [abs_neg]
      all_goals linarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
    nlinarith
  have hE_bal : δ₀ * S ≤ (∑ i : Fin 5, |v y i|) - (∑ j : Fin 3, |w y j|) := by
    let A : ℝ := |v y 0| + |v y 1| + |v y 2|
    have h2y2 : 2 * |y 2| ≤ A := by
      rw [← abs_two, ← abs_mul, show (2 : ℝ) * y 2 = v y 0 + v y 1 by dsimp [v]; ring]
      exact (abs_add_le _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hy0 : |y 0| ≤ A := by
      rw [show y 0 = v y 1 + v y 2 by dsimp [v]; ring]
      dsimp [A]; linarith [abs_add_le (v y 1) (v y 2), abs_nonneg (v y 0)]
    have hA_split : (1 - α) * |y 0| + (2 * α) * |y 2| ≤ A := by
      have h1a : 0 ≤ 1 - α := by linarith [min_le_left (1 / 2) ((βPos⁻¹ - 1) / 2)]
      nlinarith
    have hv3 : |v y 3| = βPos⁻¹ * |y 0| := by
      dsimp [v]; rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβPos0)]
    have hv4 : |v y 4| = βNeg⁻¹ * |y 1| := by
      dsimp [v]; rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβNeg0)]
    have hw_sum : ∑ j : Fin 3, |w y j| = 2 * |y 0| + |y 1| := by
      simp [Fin.sum_univ_three, w]; ring
    have hv_sum : ∑ i : Fin 5, |v y i| = A + βPos⁻¹ * |y 0| + βNeg⁻¹ * |y 1| := by
      simp [Fin.sum_univ_five, A, hv3, hv4]
    have hc1 : δ₀ ≤ βPos⁻¹ - 1 - α :=
      le_trans (min_le_left _ _) (by linarith [min_le_right (1 / 2) ((βPos⁻¹ - 1) / 2)])
    have hc2 : δ₀ ≤ βNeg⁻¹ - 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hc3 : δ₀ ≤ 2 * α := le_trans (min_le_right _ _) (min_le_right _ _)
    rw [hv_sum, hw_sum]
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  have hnum : ∏ i : Fin 5, ‖Complex.Gamma (affGammaArg (tsDensityMatrixU βPos βNeg)
        tsDensityVecU (vecPrefix 3 le_rfl (mbContourPoint c y)) i)‖ ≤
      (∏ i : Fin 5, Cu_hi i) * (K * (1 + S)) ^ (∑ i : Fin 5, Pu i) *
        Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) := by
    calc ∏ i : Fin 5, ‖Complex.Gamma (affGammaArg (tsDensityMatrixU βPos βNeg)
            tsDensityVecU (vecPrefix 3 le_rfl (mbContourPoint c y)) i)‖
        ≤ ∏ i : Fin 5, Cu_hi i * (K * (1 + S)) ^ Pu i * Real.exp (-(Real.pi / 2) * |v y i|) := by
          gcongr with i _
          rw [hu_eq y i]; refine (hbd_u i (v y i)).2.trans ?_
          gcongr; exacts [(hCu_hi i).le, hPu i, hv_le i]
      _ = (∏ i : Fin 5, Cu_hi i) * (K * (1 + S)) ^ (∑ i : Fin 5, Pu i) *
            Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) := by
          simp only [Finset.prod_mul_distrib]
          rw [← Real.rpow_sum_of_pos (by positivity), ← Real.exp_sum, Finset.mul_sum]
  have hden : (∏ j : Fin 3, ‖Complex.Gamma (affGammaArg tsDensityMatrixD tsDensityVecD
        (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y)) j)‖)⁻¹ ≤
      (∏ j : Fin 3, (Cd_lo j)⁻¹) * (K * (1 + S)) ^ (∑ j : Fin 3, Qd j) *
        Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|) := by
    rw [← Finset.prod_inv_distrib]
    calc ∏ j : Fin 3, ‖Complex.Gamma (affGammaArg tsDensityMatrixD tsDensityVecD
            (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y)) j)‖⁻¹
        ≤ ∏ j : Fin 3, (Cd_lo j)⁻¹ * (K * (1 + S)) ^ Qd j *
            Real.exp ((Real.pi / 2) * |w y j|) := by
          gcongr with j _
          rw [hd_eq y j]
          have hlow : Cd_lo j * (K * (1 + S)) ^ (-Qd j) * Real.exp (-(Real.pi / 2) * |w y j|) ≤
              ‖Complex.Gamma ((d j : ℂ) + (w y j : ℂ) * Complex.I)‖ := by
            refine le_trans ?_ (hbd_d j (w y j)).1
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hCd_lo j).le)
              (Real.exp_nonneg _)
            exact Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg (w y j)]) (hw_le j)
              (neg_nonpos.mpr (hQd j))
          refine (inv_anti₀ (mul_pos (mul_pos (hCd_lo j) (by positivity))
            (Real.exp_pos _)) hlow).trans_eq ?_
          rw [mul_inv, mul_inv, ← Real.rpow_neg (by positivity), neg_neg, ← Real.exp_neg,
            neg_mul, neg_neg, mul_assoc]
      _ = (∏ j : Fin 3, (Cd_lo j)⁻¹) * (K * (1 + S)) ^ (∑ j : Fin 3, Qd j) *
            Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|) := by
          simp only [Finset.prod_mul_distrib]
          rw [← Real.rpow_sum_of_pos (by positivity), ← Real.exp_sum, Finset.mul_sum]
  have hq_norm : ‖∏ i : Fin 3, (q i : ℂ) ^ (mbContourPoint c y i)‖ = ∏ i : Fin 3, q i ^ c i := by
    rw [norm_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mbContourPoint_apply, Complex.norm_cpow_eq_rpow_re_of_pos (hq i)]; simp
  have hpoly : (1 + S) ^ P_tot ≤ ((M.factorial : ℝ) / ε ^ M) * Real.exp (ε * (1 + S)) := by
    have hle1 : (1 + S) ^ P_tot ≤ (1 + S) ^ M := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by linarith)
        (Nat.le_ceil P_tot)
    have hfac := Real.pow_div_factorial_le_exp (ε * (1 + S)) (by positivity) M
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr M.factorial_pos)] at hfac
    exact hle1.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε M)]; linarith)
  have hexp_comb : Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) *
        Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|) * Real.exp (ε * (1 + S)) ≤
      Real.exp ε * Real.exp (-ε * S) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpi_le : -(Real.pi / 2) * ((∑ i : Fin 5, |v y i|) - ∑ j : Fin 3, |w y j|) ≤
        -(Real.pi / 2) * (δ₀ * S) := by nlinarith [Real.pi_pos]
    dsimp [ε] at hpi_le ⊢; linarith
  have hCu_nn : 0 ≤ ∏ i : Fin 5, Cu_hi i := Finset.prod_nonneg fun i _ ↦ (hCu_hi i).le
  have hCd_nn : 0 ≤ ∏ j : Fin 3, (Cd_lo j)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hCd_lo j).le
  have hq_nn : 0 ≤ ∏ i : Fin 3, q i ^ c i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hq i).le _
  rw [norm_mul, gammaProdRatio_def, norm_div, norm_prod, norm_prod, hq_norm, div_eq_mul_inv]
  have hK_add : K ^ (∑ i : Fin 5, Pu i) * K ^ (∑ j : Fin 3, Qd j) = K ^ P_tot :=
    (Real.rpow_add (by positivity) _ _).symm
  have hS_add : (1 + S) ^ (∑ i : Fin 5, Pu i) * (1 + S) ^ (∑ j : Fin 3, Qd j) = (1 + S) ^ P_tot :=
    (Real.rpow_add (by positivity) _ _).symm
  calc _ ≤ ((∏ i : Fin 5, Cu_hi i) * (K * (1 + S)) ^ (∑ i : Fin 5, Pu i) *
          Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|)) *
          ((∏ j : Fin 3, (Cd_lo j)⁻¹) * (K * (1 + S)) ^ (∑ j : Fin 3, Qd j) *
            Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|)) * ∏ i : Fin 3, q i ^ c i := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hnum hden (by positivity) (by positivity))
          hq_nn
    _ = (∏ i : Fin 5, Cu_hi i) * (∏ j : Fin 3, (Cd_lo j)⁻¹) * (∏ i : Fin 3, q i ^ c i) *
          K ^ P_tot * (1 + S) ^ P_tot * (Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) *
            Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← hK_add, ← hS_add]; ring
    _ ≤ (∏ i : Fin 5, Cu_hi i) * (∏ j : Fin 3, (Cd_lo j)⁻¹) * (∏ i : Fin 3, q i ^ c i) *
          K ^ P_tot * (((M.factorial : ℝ) / ε ^ M) * Real.exp (ε * (1 + S))) *
          (Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) *
            Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|)) := by gcongr
    _ ≤ C_prod * Real.exp (-ε * S) := by
        dsimp [C_prod]
        calc _ = (∏ i : Fin 5, Cu_hi i) * (∏ j : Fin 3, (Cd_lo j)⁻¹) * (∏ i : Fin 3, q i ^ c i) *
                K ^ P_tot * ((M.factorial : ℝ) / ε ^ M) *
                (Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) *
                  Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|) * Real.exp (ε * (1 + S))) := by
              ring
          _ ≤ (∏ i : Fin 5, Cu_hi i) * (∏ j : Fin 3, (Cd_lo j)⁻¹) * (∏ i : Fin 3, q i ^ c i) *
                K ^ P_tot * ((M.factorial : ℝ) / ε ^ M) * (Real.exp ε * Real.exp (-ε * S)) := by
              gcongr
          _ = _ := by rw [neg_mul]; ring

/-- **Proposition 3.2**,
`mellinBarnesIntegral` form ($n = 3$). -/
theorem tsDensity_eq_mellinBarnesIntegral {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    {c : Fin 3 → ℝ} (hc : IsTsDensityContour βPos βNeg c) {x : ℝ} (hx : 0 < x) :
    let ubarLam : ℝ := tsLamSum lamPos lamNeg
    let q : Fin 3 → ℝ :=
      ![tsScalePos αPos βPos ^ βPos⁻¹ * (ubarLam / x) ^ (1 / 2 : ℝ),
        tsScaleNeg αNeg βNeg ^ βNeg⁻¹ * (ubarLam / x) ^ (1 / 2 : ℝ),
        (ubarLam * x)⁻¹]
    (tsDensity αPos βPos lamPos αNeg βNeg lamNeg x : ℂ) =
      (Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) /
          (βPos * βNeg * x) : ℂ) *
        mellinBarnesIntegral (n := 3) (mu := 5) (md := 3) (lu := 3) (ld := 2)
          le_rfl (by decide : 2 ≤ 3) (tsDensityMatrixU βPos βNeg) tsDensityVecU
          tsDensityMatrixD tsDensityVecD c q := by
  intro ubarLam q
  have hubar : 0 < ubarLam := tsLamSum_pos hlamPos hlamNeg
  have haPos : 0 < tsScalePos αPos βPos := tsScalePos_pos hαPos hβPos0 hβPos1
  have haNeg : 0 < tsScaleNeg αNeg βNeg := tsScaleNeg_pos hαNeg hβNeg0 hβNeg1
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hubarC : (ubarLam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hubar.ne'
  have hq_pos : ∀ i : Fin 3, 0 < q i := fun i ↦ by fin_cases i <;> dsimp [q] <;> positivity
  have hint : Integrable (fun y : Fin 3 → ℝ ↦
      gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
          (vecPrefix 3 le_rfl (mbContourPoint c y)))
        (affGammaArg tsDensityMatrixD tsDensityVecD
          (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y))) *
        ∏ i : Fin 3, (q i : ℂ) ^ (mbContourPoint c y i)) :=
    integrable_tsDensity_mb_fin3 hβPos0 hβPos1 hβNeg0 hβNeg1 hc hq_pos
  have hsplit : ∀ {a β : ℝ} (ha : 0 < a) (s : ℂ),
      ((a ^ β⁻¹ * (ubarLam / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ s =
        (a : ℂ) ^ (s * (β⁻¹ : ℂ)) * (ubarLam : ℂ) ^ (s / 2) * (x : ℂ) ^ (-s / 2) := fun ha s ↦ by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      ofReal_rpow_cpow ha, ofReal_rpow_cpow (div_pos hubar hx), div_eq_mul_inv,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hubar.le (inv_pos.mpr hx).le,
      ofReal_inv_cpow hx]
    simp only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [show s * (1 / 2 : ℂ) = s / 2 by ring, show -(s / 2) = -s / 2 by ring]
    ring
  have hmb : mellinBarnesIntegral (n := 3) (mu := 5) (md := 3) (lu := 3) (ld := 2)
        le_rfl (by decide : 2 ≤ 3) (tsDensityMatrixU βPos βNeg) tsDensityVecU
        tsDensityMatrixD tsDensityVecD c q =
      (x : ℂ) * Complex.verticalIntegral (c 0) fun s₀ : ℂ ↦
        Complex.verticalIntegral (c 1) fun s₁ : ℂ ↦
          Complex.verticalIntegral (c 2) fun s₂ : ℂ ↦
            gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU ![s₀, s₁, s₂])
                (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) *
              (ubarLam : ℂ) ^ ((s₀ + s₁) / 2 - s₂) * (x : ℂ) ^ (-1 - (s₀ + s₁) / 2 - s₂) *
              (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
              (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ)) := by
    rw [mellinBarnesIntegral_eq, multiVerticalIntegral_fin_three _ _ hint,
      ← Complex.verticalIntegral_const_mul]
    refine Complex.verticalIntegral_congr fun y₀ ↦ ?_
    rw [← Complex.verticalIntegral_const_mul]
    refine Complex.verticalIntegral_congr fun y₁ ↦ ?_
    rw [← Complex.verticalIntegral_const_mul]
    refine Complex.verticalIntegral_congr fun y₂ ↦ ?_
    set s₀ : ℂ := (c 0 : ℂ) + (y₀ : ℂ) * Complex.I
    set s₁ : ℂ := (c 1 : ℂ) + (y₁ : ℂ) * Complex.I
    set s₂ : ℂ := (c 2 : ℂ) + (y₂ : ℂ) * Complex.I
    have hv3 : vecPrefix 3 le_rfl ![s₀, s₁, s₂] = ![s₀, s₁, s₂] := by
      ext i; fin_cases i <;> simp [vecPrefix_apply]
    have hv2 : vecPrefix 2 (by decide : 2 ≤ 3) ![s₀, s₁, s₂] = ![s₀, s₁] := by
      ext i; fin_cases i <;> simp [vecPrefix_apply]
    have hq0 : (q 0 : ℂ) ^ s₀ = (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
        (ubarLam : ℂ) ^ (s₀ / 2) * (x : ℂ) ^ (-s₀ / 2) := by
      dsimp [q]; simpa [div_eq_mul_inv] using hsplit (β := βPos) haPos s₀
    have hq1 : (q 1 : ℂ) ^ s₁ = (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ)) *
        (ubarLam : ℂ) ^ (s₁ / 2) * (x : ℂ) ^ (-s₁ / 2) := by
      dsimp [q]; simpa [div_eq_mul_inv] using hsplit (β := βNeg) haNeg s₁
    have hq2 : (q 2 : ℂ) ^ s₂ = (ubarLam : ℂ) ^ (-s₂) * (x : ℂ) ^ (-s₂) := by
      dsimp [q]
      rw [ofReal_inv_cpow (mul_pos hubar hx), Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hubar.le hx.le]
    have hprod : ∏ i : Fin 3, (q i : ℂ) ^ (![s₀, s₁, s₂] i) =
        (ubarLam : ℂ) ^ ((s₀ + s₁) / 2 - s₂) * (x : ℂ) ^ (-(s₀ + s₁) / 2 - s₂) *
          (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
          (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ)) := by
      rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hq0, hq1, hq2]
      have hu : (ubarLam : ℂ) ^ (s₀ / 2) * (ubarLam : ℂ) ^ (s₁ / 2) * (ubarLam : ℂ) ^ (-s₂) =
          (ubarLam : ℂ) ^ ((s₀ + s₁) / 2 - s₂) := by
        rw [← Complex.cpow_add _ _ hubarC, ← Complex.cpow_add _ _ hubarC]; congr 1; ring
      have hxp : (x : ℂ) ^ (-s₀ / 2) * (x : ℂ) ^ (-s₁ / 2) * (x : ℂ) ^ (-s₂) =
          (x : ℂ) ^ (-(s₀ + s₁) / 2 - s₂) := by
        rw [← Complex.cpow_add _ _ hxC, ← Complex.cpow_add _ _ hxC]; congr 1; ring
      rw [← hu, ← hxp]; ring
    have hx_split : (x : ℂ) * (x : ℂ) ^ (-1 - (s₀ + s₁) / 2 - s₂) =
        (x : ℂ) ^ (-(s₀ + s₁) / 2 - s₂) := by
      nth_rw 1 [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hxC]; congr 1; ring
    rw [hv3, hv2, hprod]
    linear_combination gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
        ![s₀, s₁, s₂]) (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) *
      (ubarLam : ℂ) ^ ((s₀ + s₁) / 2 - s₂) *
      (tsScalePos αPos βPos : ℂ) ^ (s₀ / (βPos : ℂ)) *
      (tsScaleNeg αNeg βNeg : ℂ) ^ (s₁ / (βNeg : ℂ)) * hx_split.symm
  rw [tsDensity_eq_mellinBarnes hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg hc hx,
    hmb, ← mul_assoc]
  congr 1; push_cast; field_simp [hxC]

/-- Explicit admissible contour specialization $\bm{c} = (-1/2, -1/4, -1/4)^\top$ of
Proposition 3.2. -/
theorem tsDensity_eq_mellinBarnes_sub_one_fourth {αPos βPos lamPos αNeg βNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hx : 0 < x) :
    (tsDensity αPos βPos lamPos αNeg βNeg lamNeg x : ℂ) =
      (Real.exp (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - lamPos * x) /
          (βPos * βNeg * x) : ℂ) *
        mellinBarnesIntegral (n := 3) (mu := 5) (md := 3) (lu := 3) (ld := 2)
          le_rfl (by decide : 2 ≤ 3) (tsDensityMatrixU βPos βNeg) tsDensityVecU
          tsDensityMatrixD tsDensityVecD ![-1 / 2, -1 / 4, -1 / 4]
          ![tsScalePos αPos βPos ^ βPos⁻¹ * (tsLamSum lamPos lamNeg / x) ^ (1 / 2 : ℝ),
            tsScaleNeg αNeg βNeg ^ βNeg⁻¹ * (tsLamSum lamPos lamNeg / x) ^ (1 / 2 : ℝ),
            (tsLamSum lamPos lamNeg * x)⁻¹] :=
  tsDensity_eq_mellinBarnesIntegral hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
    (isTsDensityContour_sub_one_fourth hβPos0 hβNeg0) hx

/-! ### Part 3: Assumption 1, non-resonance, and Diophantine conditions (Section 3.3) -/

/-- **Assumption 1**:
$\beta_+, \beta_- \in (0, 1) \setminus \mathbb{Q}$. -/
def IsIrrationalBetaPair (βPos βNeg : ℝ) : Prop :=
  βPos ∈ Ioo 0 1 ∧ Irrational βPos ∧ βNeg ∈ Ioo 0 1 ∧ Irrational βNeg

theorem isIrrationalBetaPair_iff {βPos βNeg : ℝ} :
    IsIrrationalBetaPair βPos βNeg ↔
      βPos ∈ Ioo 0 1 ∧ Irrational βPos ∧ βNeg ∈ Ioo 0 1 ∧ Irrational βNeg := Iff.rfl

/-- Non-resonance condition preventing pole collisions $n_2\beta_+ + n_3\beta_- \in \mathbb{Z}$
for $(n_2, n_3) \in \mathbb{N}^2 \setminus \{(0, 0)\}$. -/
def IsNonResonantBetaPair (βPos βNeg : ℝ) : Prop :=
  βPos ∈ Ioo 0 1 ∧ βNeg ∈ Ioo 0 1 ∧
    ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ, (n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg ≠ m

theorem isNonResonantBetaPair_iff {βPos βNeg : ℝ} :
    IsNonResonantBetaPair βPos βNeg ↔
      βPos ∈ Ioo 0 1 ∧ βNeg ∈ Ioo 0 1 ∧
        ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ, (n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg ≠ m := Iff.rfl

/-- Simultaneous Diophantine non-resonance condition guaranteeing absolute convergence of the
unrolled triple series over $\mathbb{N}^3$. -/
def IsDiophantineBetaPair (βPos βNeg : ℝ) : Prop :=
  βPos ∈ Ioo 0 1 ∧ βNeg ∈ Ioo 0 1 ∧ ∃ C > 0, ∃ τ : ℕ, ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ,
    C / ((n₂ + n₃ : ℝ) ^ τ) ≤ |(n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - m|

theorem isDiophantineBetaPair_iff {βPos βNeg : ℝ} :
    IsDiophantineBetaPair βPos βNeg ↔
      βPos ∈ Ioo 0 1 ∧ βNeg ∈ Ioo 0 1 ∧ ∃ C > 0, ∃ τ : ℕ, ∀ n₂ n₃ : ℕ, 0 < n₂ + n₃ → ∀ m : ℤ,
        C / ((n₂ + n₃ : ℝ) ^ τ) ≤ |(n₂ : ℝ) * βPos + (n₃ : ℝ) * βNeg - m| := Iff.rfl

theorem IsDiophantineBetaPair.isNonResonant {βPos βNeg : ℝ}
    (h : IsDiophantineBetaPair βPos βNeg) : IsNonResonantBetaPair βPos βNeg := by
  rcases h with ⟨hPos, hNeg, C, hC, τ, hbd⟩
  refine ⟨hPos, hNeg, fun n₂ n₃ hn m hm ↦ ?_⟩
  have hle := hbd n₂ n₃ hn m
  rw [hm, sub_self, abs_zero] at hle
  have hS : (0 : ℝ) < (n₂ : ℝ) + n₃ := by exact_mod_cast hn
  have hden : 0 < ((n₂ + n₃ : ℝ) ^ τ) := by positivity
  linarith [div_pos hC hden]

theorem IsNonResonantBetaPair.isIrrational {βPos βNeg : ℝ}
    (h : IsNonResonantBetaPair βPos βNeg) : IsIrrationalBetaPair βPos βNeg := by
  rcases h with ⟨hPos, hNeg, hnr⟩
  refine ⟨hPos, fun ⟨q, hq⟩ ↦ ?_, hNeg, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hm := hnr q.den 0 (Nat.add_zero _ ▸ q.pos) q.num
    apply hm
    rw [← hq, Nat.cast_zero, zero_mul, add_zero, mul_comm]
    exact_mod_cast q.mul_den_eq_num
  · have hm := hnr 0 q.den (Nat.zero_add _ ▸ q.pos) q.num
    apply hm
    rw [← hq, Nat.cast_zero, zero_mul, zero_add, mul_comm]
    exact_mod_cast q.mul_den_eq_num

/-- Concrete Diophantine pair $(\sqrt{2} - 1, \sqrt{3} - 1)$ via the degree-4 norm form over
$\mathbb{Q}(\sqrt{2}, \sqrt{3})$. -/
theorem isDiophantineBetaPair_sqrt_two_sqrt_three :
    IsDiophantineBetaPair (Real.sqrt 2 - 1) (Real.sqrt 3 - 1) := by
  have h2_lo : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2_hi : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3_lo : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3_hi : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, 1 / 125, by norm_num, 3,
    fun n₂ n₃ hn m ↦ ?_⟩
  let S : ℝ := (n₂ : ℝ) + n₃
  have hS1 : 1 ≤ S := by dsimp [S]; exact_mod_cast (hn : 1 ≤ n₂ + n₃)
  have h125 : (1 / 125 : ℝ) / S ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [pow_nonneg (by linarith : 0 ≤ S) 2]
  let k : ℤ := m + n₂ + n₃
  have heq : (n₂ : ℝ) * (Real.sqrt 2 - 1) + (n₃ : ℝ) * (Real.sqrt 3 - 1) - m =
      (n₂ : ℝ) * Real.sqrt 2 + (n₃ : ℝ) * Real.sqrt 3 - k := by
    push_cast [k]; ring
  rw [heq]
  by_cases hk0 : k ≤ 0
  · have hge : S ≤ |(n₂ : ℝ) * Real.sqrt 2 + (n₃ : ℝ) * Real.sqrt 3 - k| := by
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have hpos : S ≤ (n₂ : ℝ) * Real.sqrt 2 + (n₃ : ℝ) * Real.sqrt 3 - k := by
        dsimp [S]; nlinarith
      exact hpos.trans (le_abs_self _)
    linarith
  · push Not at hk0
    have hkR0 : (0 : ℝ) < k := by exact_mod_cast hk0
    by_cases hk3 : (3 * (n₂ + n₃ : ℤ)) < k
    · have hkR : 3 * S < k := by
        have h : ((3 * (n₂ + n₃ : ℤ) : ℤ) : ℝ) < k := by exact_mod_cast hk3
        dsimp [S]; push_cast at h; linarith
      have hpos : S ≤ (k : ℝ) - ((n₂ : ℝ) * Real.sqrt 2 + (n₃ : ℝ) * Real.sqrt 3) := by
        dsimp [S] at hkR ⊢; nlinarith
      have hge : S ≤ |(n₂ : ℝ) * Real.sqrt 2 + (n₃ : ℝ) * Real.sqrt 3 - k| :=
        hpos.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      linarith
    · push Not at hk3
      have hk3R : (k : ℝ) ≤ 3 * S := by
        have h : (k : ℝ) ≤ ((3 * (n₂ + n₃ : ℤ) : ℤ) : ℝ) := by exact_mod_cast hk3
        dsimp [S]; push_cast at h; linarith
      let A : ℤ := k ^ 2 + 3 * (n₃ : ℤ) ^ 2 - 2 * (n₂ : ℤ) ^ 2
      let N : ℤ := A ^ 2 - 12 * k ^ 2 * (n₃ : ℤ) ^ 2
      have hN_ne : N ≠ 0 := fun hN ↦ by
        have hsq : A ^ 2 = 3 * (2 * k * (n₃ : ℤ)) ^ 2 := by dsimp [N] at hN; linarith
        by_cases hn₃ : n₃ = 0
        · subst hn₃
          have hn₂ : 0 < n₂ := by omega
          have hA2 : (k ^ 2 - 2 * (n₂ : ℤ) ^ 2) ^ 2 = 0 := by simpa [A] using hsq
          have hk2 : k ^ 2 = 2 * (n₂ : ℤ) ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hA2)
          have hrat : Real.sqrt 2 = ((k / (n₂ : ℤ) : ℚ) : ℝ) := by
            have hn2R : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
            have hkR : 0 ≤ (k : ℝ) / n₂ := div_nonneg hkR0.le (Nat.cast_nonneg _)
            rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_natCast,
              ← Real.sqrt_sq hkR, div_pow, show ((k : ℝ) ^ 2 / (n₂ : ℝ) ^ 2) = 2 by
                have hk2R : (k : ℝ) ^ 2 = 2 * (n₂ : ℝ) ^ 2 := by exact_mod_cast hk2
                rw [hk2R]; field_simp [hn2R]]
          exact irrational_sqrt_two ⟨k / n₂, hrat.symm⟩
        · have hirr3 : Irrational (Real.sqrt 3) := irrational_sqrt_ofNat_iff.mpr (by
            rintro ⟨r, hr⟩
            have hr2 : r < 2 := by nlinarith
            interval_cases r <;> omega)
          have hden0 : (2 * k * (n₃ : ℤ) : ℤ) ≠ 0 := by positivity
          have hdenR : (2 : ℝ) * k * n₃ ≠ 0 := by exact_mod_cast hden0
          have hrat : Real.sqrt 3 = (((|A| : ℚ) / (2 * (k : ℚ) * (n₃ : ℚ)) : ℚ) : ℝ) := by
            push_cast
            have hq_nn : 0 ≤ |(A : ℝ)| / (2 * (k : ℝ) * n₃) :=
              div_nonneg (abs_nonneg _) (by positivity)
            have hsqR : |(A : ℝ)| ^ 2 = 3 * (2 * (k : ℝ) * n₃) ^ 2 := by
              rw [sq_abs]; exact_mod_cast hsq
            rw [← Real.sqrt_sq hq_nn, div_pow, hsqR]
            congr 1; field_simp [hdenR]
          exact hirr3 ⟨(|A| : ℚ) / (2 * (k : ℚ) * (n₃ : ℚ)), hrat.symm⟩
      have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN_ne
      let D := (n₂ : ℝ) * Real.sqrt 2 + (n₃ : ℝ) * Real.sqrt 3 - k
      let F₁ := (k : ℝ) + (n₂ : ℝ) * Real.sqrt 2 + (n₃ : ℝ) * Real.sqrt 3
      let F₂ := (k : ℝ) - (n₂ : ℝ) * Real.sqrt 2 + (n₃ : ℝ) * Real.sqrt 3
      let F₃ := (k : ℝ) + (n₂ : ℝ) * Real.sqrt 2 - (n₃ : ℝ) * Real.sqrt 3
      have hN_fac : (N : ℝ) = -D * F₁ * F₂ * F₃ := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h1 : -D * F₃ = ((k : ℝ) - (n₃ : ℝ) * Real.sqrt 3) ^ 2 - 2 * (n₂ : ℝ) ^ 2 := by
          dsimp [D, F₃]; linear_combination -((n₂ : ℝ) ^ 2) * hsq2
        have h2 : F₁ * F₂ = ((k : ℝ) + (n₃ : ℝ) * Real.sqrt 3) ^ 2 - 2 * (n₂ : ℝ) ^ 2 := by
          dsimp [F₁, F₂]; linear_combination -((n₂ : ℝ) ^ 2) * hsq2
        have h3 : ((k : ℝ) - (n₃ : ℝ) * Real.sqrt 3) ^ 2 - 2 * (n₂ : ℝ) ^ 2 =
            (A : ℝ) - 2 * (k : ℝ) * (n₃ : ℝ) * Real.sqrt 3 := by
          push_cast [A]; linear_combination (n₃ : ℝ) ^ 2 * hsq3
        have h4 : ((k : ℝ) + (n₃ : ℝ) * Real.sqrt 3) ^ 2 - 2 * (n₂ : ℝ) ^ 2 =
            (A : ℝ) + 2 * (k : ℝ) * (n₃ : ℝ) * Real.sqrt 3 := by
          push_cast [A]; linear_combination (n₃ : ℝ) ^ 2 * hsq3
        calc (N : ℝ) = (A : ℝ) ^ 2 - 12 * (k : ℝ) ^ 2 * (n₃ : ℝ) ^ 2 := by push_cast [N]; rfl
          _ = (A : ℝ) ^ 2 - (2 * (k : ℝ) * (n₃ : ℝ)) ^ 2 * Real.sqrt 3 ^ 2 := by
              rw [hsq3]; ring
          _ = ((A : ℝ) - 2 * (k : ℝ) * (n₃ : ℝ) * Real.sqrt 3) *
                ((A : ℝ) + 2 * (k : ℝ) * (n₃ : ℝ) * Real.sqrt 3) := by ring
          _ = (-D * F₃) * (F₁ * F₂) := by rw [← h3, ← h4, ← h1, ← h2]
          _ = -D * F₁ * F₂ * F₃ := by ring
      have hn20 : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
      have hn30 : (0 : ℝ) ≤ n₃ := Nat.cast_nonneg _
      have hF_bd : ∀ z ∈ ({F₁, F₂, F₃} : Finset ℝ), |z| ≤ 5 * S := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (abs_of_nonneg (by positivity)).trans_le (by dsimp [F₁, S] at *; nlinarith)
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact abs_le.mpr ⟨by dsimp [F₂, S] at *; nlinarith, by dsimp [F₂, S] at *; nlinarith⟩
          · rw [Finset.mem_singleton] at hz; subst hz
            exact abs_le.mpr ⟨by dsimp [F₃, S] at *; nlinarith, by dsimp [F₃, S] at *; nlinarith⟩
      have hF1 : |F₁| ≤ 5 * S := hF_bd F₁ (by simp)
      have hF2 : |F₂| ≤ 5 * S := hF_bd F₂ (by simp)
      have hF3 : |F₃| ≤ 5 * S := hF_bd F₃ (by simp)
      have hprod_le : |(N : ℝ)| ≤ |D| * (125 * S ^ 3) := by
        rw [hN_fac, abs_mul, abs_mul, abs_mul, abs_neg]
        calc |D| * |F₁| * |F₂| * |F₃| ≤ |D| * (5 * S) * (5 * S) * (5 * S) := by gcongr
          _ = |D| * (125 * S ^ 3) := by ring
      rw [div_le_iff₀ (by positivity)]
      linarith

/-! ### Part 4: Series coefficients $d_{\bm{n}}^{(1)}(x)$ and $d_{\bm{n}}^{(2)}(x)$
(`\eqref{eq:serie-gts-density}`) -/

/-- First series coefficient $d_{\bm{n}}^{(1)}(x)$ in Proposition 3.4
(`\eqref{eq:serie-gts-density}`), expressed via `(ascPochhammer ℝ n₁).eval (-βNeg * n₃)` so the
$n_3 = 0$ slice preserves the analytic continuation
$\Gamma(n_1 - \beta_- n_3)/\Gamma(-\beta_- n_3) = \delta_{n_1, 0}$. -/
def tsDensityCoeffOne (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x : ℝ) : ℝ :=
  (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
    (Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) /
      (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂))) *
    ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - βPos * n₂ - βNeg * n₃)

theorem tsDensityCoeffOne_def (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x : ℝ) :
    tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ x =
      (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
        (Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) /
          (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂))) *
        ubarLam ^ n₁ * x ^ (-1 + (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) := by
  delta tsDensityCoeffOne; rfl

/-- Second series coefficient $d_{\bm{n}}^{(2)}(x)$ in Proposition 3.4
(`\eqref{eq:serie-gts-density}`). -/
def tsDensityCoeffTwo (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x : ℝ) : ℝ :=
  (Real.Gamma (-1 - (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) * Real.Gamma (1 + (n₁ : ℝ) + βPos * n₂) /
      (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
    ubarLam ^ (1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) * x ^ n₁

theorem tsDensityCoeffTwo_def (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x : ℝ) :
    tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ x =
      (Real.Gamma (-1 - (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) *
          Real.Gamma (1 + (n₁ : ℝ) + βPos * n₂) /
          (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
        ubarLam ^ (1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) * x ^ n₁ := by
  delta tsDensityCoeffTwo; rfl

/-- Full $(n_1, n_2, n_3)$-summand of the double-sided tempered stable series expansion
(without the outer prefactor $e^{\gamma - \lambda_+ x}$). -/
def tsDensitySeriesTerm (αPos βPos αNeg βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ (n₁ + n₂ + n₃) * tsScalePos αPos βPos ^ n₂ * tsScaleNeg αNeg βNeg ^ n₃ /
      ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
    (tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ x +
      tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ x)

theorem tsDensitySeriesTerm_def (αPos βPos αNeg βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x : ℝ) :
    tsDensitySeriesTerm αPos βPos αNeg βNeg ubarLam n₁ n₂ n₃ x =
      ((-1 : ℝ) ^ (n₁ + n₂ + n₃) * tsScalePos αPos βPos ^ n₂ * tsScaleNeg αNeg βNeg ^ n₃ /
          ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        (tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ x +
          tsDensityCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ x) := by
  delta tsDensitySeriesTerm; rfl

/-- On $n_3 \ge 1$ with $-\beta_- n_3 \notin -\mathbb{N}$, the Pochhammer factor in
`tsDensityCoeffOne` equals the literal source Gamma ratio
$\Gamma(n_1 - \beta_- n_3) / \Gamma(-\beta_- n_3)$. -/
theorem tsDensityCoeffOne_eq_gamma_ratio_of_pos {βNeg : ℝ} (n₁ n₃ : ℕ)
    (h_ne : ∀ k : ℕ, -βNeg * (n₃ : ℝ) ≠ -(k : ℝ)) :
    (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) =
      Real.Gamma ((n₁ : ℝ) - βNeg * n₃) / Real.Gamma (-βNeg * n₃) := by
  rw [← Real.Gamma_add_nat_div_Gamma_eq (-βNeg * (n₃ : ℝ)) h_ne,
    show -βNeg * (n₃ : ℝ) + n₁ = (n₁ : ℝ) - βNeg * n₃ by ring]

/-- Behavior of `tsDensityCoeffOne` on the $n_3 = 0$ boundary slice: it vanishes for $n_1 \ge 1$
and reduces at $n_1 = 0$ to $x^{-1 - \beta_+ n_2} / \Gamma(-\beta_+ n_2)$. -/
theorem tsDensityCoeffOne_n3_zero {βPos βNeg ubarLam x : ℝ} (hβPos : 0 < βPos) (n₂ : ℕ) :
    (∀ n₁ : ℕ, 1 ≤ n₁ → tsDensityCoeffOne βPos βNeg ubarLam n₁ n₂ 0 x = 0) ∧
      tsDensityCoeffOne βPos βNeg ubarLam 0 n₂ 0 x =
        x ^ (-1 - βPos * n₂) / Real.Gamma (-βPos * n₂) := by
  refine ⟨fun n₁ hn₁ ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn₁)
    simp [tsDensityCoeffOne_def, ascPochhammer_succ_left]
  · have hG : Real.Gamma (1 + βPos * n₂) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    simp only [tsDensityCoeffOne_def, ascPochhammer_zero, Polynomial.eval_one, Nat.cast_zero,
      mul_zero, sub_zero, add_zero, pow_zero, one_mul]
    rw [div_mul_eq_div_div, div_self hG, one_div, mul_one, inv_mul_eq_div]

end Papers.arxiv_2510_01211
