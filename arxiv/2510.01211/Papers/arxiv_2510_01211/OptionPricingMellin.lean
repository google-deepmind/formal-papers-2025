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

public import Papers.arxiv_2510_01211.DoubleSidedDensity
public import Papers.arxiv_2510_01211.MellinBarnes
public import Papers.arxiv_2510_01211.PricingFramework

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2510_01211.OneSidedSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Double-Sided Tempered Stable Option Pricing: Mellin–Barnes Representations

Formalization of Section 4.2.1 (`sections/4_option_pricing_ts.tex`, lines 104–241) of Agazzotti
and Aguilar (`arXiv:2510.01211v1`) under standard Lean axioms:

- **Pricing Mellin–Barnes matrices, contours, and integrability**: `tsPricingMatrixU`,
  `tsPricingVecU`, `IsTsPricingContour`, `isTsPricingContour_iff`, `isTsPricingContour_canonical`,
  `tsPricing_mbCharVec`, and `integrable_tsPricing_mb_fin4`.
- **Proposition 4.1** (`\label{prop:CN-Mellin-GTS}`, `\eqref{eq:CN-Mellin-GTS}`):
  `tsCNPrice_eq_mellinBarnes`, `tsCNPrice_eq_multiVerticalIntegral`, and
  `tsCNPrice_eq_mellinBarnesIntegral` for cash-or-nothing calls with $k < 0$.
- **Proposition 4.2** (`\label{prop:AN-Mellin-GTS}`, `\eqref{eq:AN-Mellin-GTS}`):
  `tsANPrice_eq_mellinBarnes`, `tsANPrice_eq_multiVerticalIntegral`, and
  `tsANPrice_eq_mellinBarnesIntegral` for asset-or-nothing calls with $k < 0$ and $\lambda_+ > 1$.

## Source correspondence

- `sections/4_option_pricing_ts.tex`: `\label{prop:CN-Mellin-GTS}`, and `\eqref{eq:integral-x}`
  (lines 104–241).

## Formalization Notes

- In `sections/4_option_pricing_ts.tex` (`\eqref{eq:integral-x}`, line 205, `arXiv:2510.01211v1`),
  the evaluation of $\int_{-k}^\infty x^{-1-(s_1+s_2)/2-s_3-s_4}\,\mathrm{d}x$ prints the
  positive exponent $(-k)^{+(s_1+s_2)/2+s_3+s_4}$ in the numerator rather than
  $(-k)^{-(s_1+s_2)/2-s_3-s_4}$. `integral_Ioi_cpow_eq_neg_sign_ne_source_typo` disproves
  `\eqref{eq:integral-x}` directly at $k = -2$, and
  `tsCNPrice_mellinBarnes_ne_source_positive_exp` exhibits a concrete market-parameter
  counterexample showing that substituting the positive exponent into Proposition 4.1 produces a
  wrong option price.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Pricing Mellin–Barnes matrices, contours, and characteristic vector -/

/-- Numerator matrix $U$ in Propositions 4.1–4.2, obtained by
bordering $U_{\mathrm{TS}}$ with a zero column and row $(0, 0, 0, 1)$. -/
def tsPricingMatrixU (βPos βNeg : ℝ) : Matrix (Fin 6) (Fin 4) ℝ :=
  !![-1 / 2, -1 / 2, 1, 0;
      1 / 2,  1 / 2, 1, 0;
      1 / 2, -1 / 2, -1, 0;
     -βPos⁻¹, 0, 0, 0;
      0, -βNeg⁻¹, 0, 0;
      0, 0, 0, 1]

theorem tsPricingMatrixU_def (βPos βNeg : ℝ) :
    tsPricingMatrixU βPos βNeg =
      !![-1 / 2, -1 / 2, 1, 0;
          1 / 2,  1 / 2, 1, 0;
          1 / 2, -1 / 2, -1, 0;
         -βPos⁻¹, 0, 0, 0;
          0, -βNeg⁻¹, 0, 0;
          0, 0, 0, 1] := by
  delta tsPricingMatrixU; rfl

/-- Numerator shift vector $\bm{u} = (0, 1, 0, 0, 0, 0)^\top$ in Propositions 4.1–4.2. -/
def tsPricingVecU : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]

theorem tsPricingVecU_def : tsPricingVecU = ![0, 1, 0, 0, 0, 0] := by
  delta tsPricingVecU; rfl

/-- Characteristic vector $\bm{\Delta} = (1/2 - \beta_+^{-1}, 1/2 - \beta_-^{-1}, 1, 1)^\top$
associated to Propositions 4.1–4.2 (`\eqref{eq:def_Delta}`). -/
theorem tsPricing_mbCharVec (βPos βNeg : ℝ) :
    mbCharVec (n := 4) le_rfl (by decide : 2 ≤ 4) (tsPricingMatrixU βPos βNeg)
        tsDensityMatrixD =
      ![1 / 2 - βPos⁻¹, 1 / 2 - βNeg⁻¹, 1, 1] := by
  ext k; rw [mbCharVec_def]
  fin_cases k <;>
    simp [tsPricingMatrixU_def, tsDensityMatrixD_def, Fin.sum_univ_six, Fin.sum_univ_three] <;>
    ring

/-- Admissible vertical contour condition for Propositions 4.1–4.2:
$U\bm{c} + \bm{u} > 0$ and $\langle \bm{c}, (1/2, 1/2, 1, 1)\rangle > 0$. -/
def IsTsPricingContour (βPos βNeg : ℝ) (c : Fin 4 → ℝ) : Prop :=
  (∀ i : Fin 6,
    0 < (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU (fun j ↦ (c j : ℂ)) i).re) ∧
  0 < (c 0 + c 1) / 2 + c 2 + c 3

theorem isTsPricingContour_def (βPos βNeg : ℝ) (c : Fin 4 → ℝ) :
    IsTsPricingContour βPos βNeg c =
      ((∀ i : Fin 6,
        0 < (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU
          (fun j ↦ (c j : ℂ)) i).re) ∧
      0 < (c 0 + c 1) / 2 + c 2 + c 3) := by
  delta IsTsPricingContour; rfl

private lemma affGammaArg_tsPricingU_head (βPos βNeg : ℝ) (s : Fin 4 → ℂ) (i : Fin 5) :
    affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s i.castSucc =
      affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
        (vecPrefix 3 (by decide : 3 ≤ 4) s) i := by
  fin_cases i <;>
    simp [affGammaArg_apply, vecPrefix_apply, tsPricingMatrixU_def, tsPricingVecU_def,
      tsDensityMatrixU_def, tsDensityVecU_def, Fin.sum_univ_four, Fin.sum_univ_three]

private lemma affGammaArg_tsPricingU_last (βPos βNeg : ℝ) (s : Fin 4 → ℂ) :
    affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s 5 = s 3 := by
  simp [affGammaArg_apply, tsPricingMatrixU_def, tsPricingVecU_def, Fin.sum_univ_four]

private lemma vecPrefix3_ofReal (c : Fin 4 → ℝ) :
    vecPrefix 3 (by decide : 3 ≤ 4) (fun j ↦ (c j : ℂ)) =
      fun j : Fin 3 ↦ ((![c 0, c 1, c 2] j : ℝ) : ℂ) := by
  ext j; fin_cases j <;> simp [vecPrefix_apply]

/-- Characterization of `IsTsPricingContour` in terms of the 3D density contour condition on
$(c_0, c_1, c_2)$, $c_3 > 0$, and $(c_0 + c_1)/2 + c_2 + c_3 > 0$. -/
theorem isTsPricingContour_iff (βPos βNeg : ℝ) (c : Fin 4 → ℝ) :
    IsTsPricingContour βPos βNeg c ↔
      IsTsDensityContour βPos βNeg ![c 0, c 1, c 2] ∧
        0 < c 3 ∧ 0 < (c 0 + c 1) / 2 + c 2 + c 3 := by
  rw [isTsPricingContour_def, isTsDensityContour_def]
  constructor
  · rintro ⟨hU, hsum⟩
    refine ⟨fun i ↦ ?_, ?_, hsum⟩
    · have hi := hU i.castSucc; rwa [affGammaArg_tsPricingU_head, vecPrefix3_ofReal] at hi
    · have h5 := hU 5; rw [affGammaArg_tsPricingU_last] at h5; simpa using h5
  · rintro ⟨hc3, hc_last, hsum⟩
    refine ⟨fun i ↦ ?_, hsum⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · change 0 < (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU
        (fun j ↦ (c j : ℂ)) 5).re
      rw [affGammaArg_tsPricingU_last]; simpa using hc_last
    · rw [affGammaArg_tsPricingU_head, vecPrefix3_ofReal]; exact hc3 i

/-- Admissibility of the canonical 4D pricing contour $\bm{c} = (-1/2, -1/4, -1/4, 1)^\top$
for all $\beta_+, \beta_- > 0$. -/
theorem isTsPricingContour_canonical {βPos βNeg : ℝ} (hβPos : 0 < βPos) (hβNeg : 0 < βNeg) :
    IsTsPricingContour βPos βNeg ![-1 / 2, -1 / 4, -1 / 4, 1] := by
  rw [isTsPricingContour_iff]
  refine ⟨?_, by norm_num, by norm_num⟩
  simpa using isTsDensityContour_sub_one_fourth hβPos hβNeg

/-! ### Part 2: Four-dimensional vertical integrability -/

private lemma continuous_Gamma_affine {a : ℝ} (ha : 0 < a) {α : Type*} [TopologicalSpace α]
    {v : α → ℝ} (hv : Continuous v) :
    Continuous fun y : α ↦ Complex.Gamma ((a : ℂ) + (v y : ℂ) * Complex.I) :=
  continuous_iff_continuousAt.mpr fun y ↦
    (Complex.differentiableAt_Gamma _ fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
        Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt.comp
      ((continuous_const.add
        ((Complex.continuous_ofReal.comp hv).mul continuous_const)).continuousAt)

private lemma exists_global_vertical_Gamma_bounds {a : ℝ} (ha : 0 < a) :
    ∃ c₁ c₂ P : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ P ∧ ∀ b : ℝ,
      c₁ * (1 + |b|) ^ (-P) * Real.exp (-(Real.pi / 2) * |b|) ≤
        ‖Complex.Gamma ((a : ℂ) + (b : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        c₂ * (1 + |b|) ^ P * Real.exp (-(Real.pi / 2) * |b|) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hbd⟩ := Complex.exists_vertical_Gamma_bounds a
  let P : ℝ := |a - 1 / 2|
  have hP : 0 ≤ P := abs_nonneg _
  let g : ℝ → ℝ := fun b ↦ ‖Complex.Gamma ((a : ℂ) + (b : ℂ) * Complex.I)‖
  have hcont : Continuous g := (continuous_Gamma_affine ha continuous_id).norm
  obtain ⟨bmin, -, hbmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty) hcont.continuousOn
  obtain ⟨bmax, hbmax_mem, hbmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty) hcont.continuousOn
  have hm₁ : 0 < g bmin := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [ha]))
  refine ⟨min k₁ (g bmin), max k₂ (g bmax * Real.exp (Real.pi / 2)), P,
    lt_min hk₁ hm₁, lt_max_of_lt_left hk₂, hP, fun b ↦ ?_⟩
  rcases le_or_gt 1 |b| with hb | hb
  · obtain ⟨hlo, hhi⟩ := hbd b hb
    have hexp : -Real.pi * |b| / 2 = -(Real.pi / 2) * |b| := by ring
    refine ⟨le_trans ?_ hlo, hhi.trans ?_⟩ <;> rw [hexp]
    · have h1 := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < |b|)
        (by linarith : |b| ≤ 1 + |b|) (neg_nonpos.mpr hP)
      have h2 := Real.rpow_le_rpow_of_exponent_le hb (neg_abs_le (a - 1 / 2))
      have h3 : min k₁ (g bmin) ≤ k₁ := min_le_left _ _
      gcongr; exact h1.trans h2
    · have h1 := Real.rpow_le_rpow_of_exponent_le hb (le_abs_self (a - 1 / 2))
      have h2 := Real.rpow_le_rpow (by positivity) (by linarith : |b| ≤ 1 + |b|) hP
      have h3 : k₂ ≤ max k₂ (g bmax * Real.exp (Real.pi / 2)) := le_max_left _ _
      gcongr; exact h1.trans h2
  · have hbI : b ∈ Icc (-1 : ℝ) 1 := abs_le.mp hb.le
    refine ⟨le_trans ?_ (hbmin hbI), (hbmax hbI).trans ?_⟩
    · have h1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg b] : 1 ≤ 1 + |b|)
        (neg_nonpos.mpr hP)
      have h2 : Real.exp (-(Real.pi / 2) * |b|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg b])
      calc min k₁ (g bmin) * (1 + |b|) ^ (-P) * Real.exp (-(Real.pi / 2) * |b|)
          ≤ g bmin * 1 * 1 := by gcongr; exact min_le_right _ _
        _ = g bmin := by ring
    · have h1 := Real.one_le_rpow (by linarith [abs_nonneg b] : 1 ≤ 1 + |b|) hP
      have h2 : Real.exp (-Real.pi / 2) ≤ Real.exp (-(Real.pi / 2) * |b|) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hb.le])
      calc g bmax = g bmax * Real.exp (Real.pi / 2) * 1 * Real.exp (-Real.pi / 2) := by
            rw [mul_one, mul_assoc (g bmax), ← Real.exp_add,
              show Real.pi / 2 + -Real.pi / 2 = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ max k₂ (g bmax * Real.exp (Real.pi / 2)) * (1 + |b|) ^ P *
              Real.exp (-(Real.pi / 2) * |b|) := by gcongr; exact le_max_right _ _

private lemma integrable_fin3_exp_neg_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : Fin 3 → ℝ ↦ Real.exp (-δ * (|y 0| + |y 1| + |y 2|))) := by
  refine (TauCeti.integrable_exp_neg_mul_norm (E := Fin 3 → ℝ) volume hδ).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  have hnorm : ‖y‖ ≤ |y 0| + |y 1| + |y 2| := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i ↦ by fin_cases i <;> simp [Real.norm_eq_abs] <;>
      linarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (by nlinarith)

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
      exact continuous_Gamma_affine (hu_pos i) (by fin_cases i <;> dsimp [v] <;> fun_prop)
    have hd_c : ∀ j : Fin 3, Continuous fun y : Fin 3 → ℝ ↦
        Complex.Gamma (affGammaArg tsDensityMatrixD tsDensityVecD
          (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y)) j) := fun j ↦ by
      simp_rw [hd_eq]
      exact continuous_Gamma_affine (hd_pos j) (by fin_cases j <;> dsimp [w] <;> fun_prop)
    have hq_c : ∀ i : Fin 3, Continuous fun y : Fin 3 → ℝ ↦ (q i : ℂ) ^ (mbContourPoint c y i) :=
      fun i ↦ by
        simp_rw [mbContourPoint_apply, Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr (hq i).ne')]
        fun_prop
    have hd_nz : ∀ y : Fin 3 → ℝ, ∏ j : Fin 3, Complex.Gamma (affGammaArg tsDensityMatrixD
        tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y)) j) ≠ 0 :=
      fun y ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [hd_eq]; exact Complex.Gamma_ne_zero_of_re_pos (by simp [hd_pos j])
    simp_rw [gammaProdRatio_def]
    exact (Continuous.div (by fun_prop) (by fun_prop) hd_nz).mul (by fun_prop)
  choose _ Cu_hi Pu _ hCu_hi hPu hbd_u using fun i : Fin 5 ↦
    exists_global_vertical_Gamma_bounds (hu_pos i)
  choose Cd_lo _ Qd hCd_lo _ hQd hbd_d using fun j : Fin 3 ↦
    exists_global_vertical_Gamma_bounds (hd_pos j)
  let α : ℝ := min (1 / 2) ((βPos⁻¹ - 1) / 2)
  have hβPos_inv : 1 < βPos⁻¹ := (one_lt_inv₀ hβPos0).mpr hβPos1
  have hβNeg_inv : 1 < βNeg⁻¹ := (one_lt_inv₀ hβNeg0).mpr hβNeg1
  have hα0 : 0 ≤ α := le_min (by norm_num) (by linarith)
  let δ₀ : ℝ := min ((βPos⁻¹ - 1) / 2) (min (βNeg⁻¹ - 1) (2 * α))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos (sub_pos.mpr hβPos_inv))
    (lt_min (sub_pos.mpr hβNeg_inv) (by dsimp [α]; positivity [sub_pos.mpr hβPos_inv]))
  let ε : ℝ := (Real.pi / 4) * δ₀
  have hε : 0 < ε := mul_pos (div_pos Real.pi_pos (by norm_num)) hδ₀
  let P_tot : ℝ := (∑ i : Fin 5, Pu i) + (∑ j : Fin 3, Qd j)
  have hP_tot : 0 ≤ P_tot := add_nonneg (Finset.sum_nonneg fun i _ ↦ hPu i)
    (Finset.sum_nonneg fun j _ ↦ hQd j)
  let M : ℕ := ⌈P_tot⌉₊
  let K : ℝ := max 1 (max βPos⁻¹ βNeg⁻¹)
  have hK1 : 1 ≤ K := le_max_left _ _
  let B : ℝ := (∏ i : Fin 5, Cu_hi i) * (∏ j : Fin 3, (Cd_lo j)⁻¹) *
    (∏ i : Fin 3, q i ^ c i) * K ^ P_tot
  let C_prod : ℝ := B * ((M.factorial : ℝ) / ε ^ M) * Real.exp ε
  refine ((integrable_fin3_exp_neg_abs hε).const_mul C_prod).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  let S : ℝ := |y 0| + |y 1| + |y 2|
  have hS : 0 ≤ S := by positivity
  have hK_pos : 0 < K := by linarith
  have h1S_pos : 0 < 1 + S := by linarith
  have hv_le : ∀ i : Fin 5, 1 + |v y i| ≤ K * (1 + S) := fun i ↦ by
    have hK_p : βPos⁻¹ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK_n : βNeg⁻¹ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hvi : |v y i| ≤ K * S := by
      fin_cases i <;> dsimp [v]
      · refine (le_trans (abs_add_le _ _) ?_).trans (le_mul_of_one_le_left hS hK1)
        rw [abs_div, abs_neg, abs_two]; dsimp [S]
        linarith [abs_add_le (y 0) (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
      · refine (le_trans (abs_add_le _ _) ?_).trans (le_mul_of_one_le_left hS hK1)
        rw [abs_div, abs_two]; dsimp [S]
        linarith [abs_add_le (y 0) (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
      · refine (le_trans (abs_sub _ _) ?_).trans (le_mul_of_one_le_left hS hK1)
        rw [abs_div, abs_two]; dsimp [S]
        linarith [abs_sub (y 0) (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
      · rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβPos0)]
        exact (mul_le_mul_of_nonneg_right hK_p (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (by dsimp [S]; linarith [abs_nonneg (y 1), abs_nonneg (y 2)])
            hK_pos.le)
      · rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβNeg0)]
        exact (mul_le_mul_of_nonneg_right hK_n (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (by dsimp [S]; linarith [abs_nonneg (y 0), abs_nonneg (y 2)])
            hK_pos.le)
    calc 1 + |v y i| ≤ K * 1 + K * S := add_le_add (by linarith [hK1]) hvi
      _ = K * (1 + S) := by ring
  have hw_le : ∀ j : Fin 3, 1 + |w y j| ≤ K * (1 + S) := fun j ↦ by
    have hwj : |w y j| ≤ S := by
      fin_cases j <;> dsimp [w, S] <;> try rw [abs_neg]
      all_goals linarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
    calc 1 + |w y j| ≤ K * 1 + K * S :=
          add_le_add (by linarith [hK1]) (hwj.trans (le_mul_of_one_le_left hS hK1))
      _ = K * (1 + S) := by ring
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
      linarith [mul_le_mul_of_nonneg_left hy0 h1a, mul_le_mul_of_nonneg_left h2y2 hα0]
    have hv3 : |v y 3| = βPos⁻¹ * |y 0| := by
      dsimp [v]; rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβPos0)]
    have hv4 : |v y 4| = βNeg⁻¹ * |y 1| := by
      dsimp [v]; rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβNeg0)]
    have hw_sum : ∑ j : Fin 3, |w y j| = 2 * |y 0| + |y 1| := by
      simp [Fin.sum_univ_three, w]; ring
    have hv_sum : ∑ i : Fin 5, |v y i| = A + βPos⁻¹ * |y 0| + βNeg⁻¹ * |y 1| := by
      simp [Fin.sum_univ_five, A, hv3, hv4]
    have hδ1 : δ₀ ≤ βPos⁻¹ - 1 - α :=
      le_trans (min_le_left _ _) (by linarith [min_le_right (1 / 2) ((βPos⁻¹ - 1) / 2)])
    have hδ2 : δ₀ ≤ βNeg⁻¹ - 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ3 : δ₀ ≤ 2 * α := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_right hδ1 (abs_nonneg (y 0))
    have h2 := mul_le_mul_of_nonneg_right hδ2 (abs_nonneg (y 1))
    have h3 := mul_le_mul_of_nonneg_right hδ3 (abs_nonneg (y 2))
    dsimp [S]; rw [hv_sum, hw_sum]; linarith
  have hnum : ∏ i : Fin 5, ‖Complex.Gamma (affGammaArg (tsDensityMatrixU βPos βNeg)
        tsDensityVecU (vecPrefix 3 le_rfl (mbContourPoint c y)) i)‖ ≤
      (∏ i : Fin 5, Cu_hi i) * (K * (1 + S)) ^ (∑ i : Fin 5, Pu i) *
        Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) := by
    calc _ ≤ ∏ i : Fin 5,
          Cu_hi i * (K * (1 + S)) ^ Pu i * Real.exp (-(Real.pi / 2) * |v y i|) := by
          gcongr with i _; rw [hu_eq y i]
          refine (hbd_u i (v y i)).2.trans ?_; gcongr; exacts [(hCu_hi i).le, hPu i, hv_le i]
      _ = _ := by
          simp only [Finset.prod_mul_distrib]
          rw [← Real.rpow_sum_of_pos (mul_pos hK_pos h1S_pos), ← Real.exp_sum, Finset.mul_sum]
  have hden : (∏ j : Fin 3, ‖Complex.Gamma (affGammaArg tsDensityMatrixD tsDensityVecD
        (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c y)) j)‖)⁻¹ ≤
      (∏ j : Fin 3, (Cd_lo j)⁻¹) * (K * (1 + S)) ^ (∑ j : Fin 3, Qd j) *
        Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|) := by
    rw [← Finset.prod_inv_distrib]
    calc _ ≤ ∏ j : Fin 3, (Cd_lo j)⁻¹ * (K * (1 + S)) ^ Qd j *
            Real.exp ((Real.pi / 2) * |w y j|) := by
          gcongr with j _; rw [hd_eq y j]
          have hlow : Cd_lo j * (K * (1 + S)) ^ (-Qd j) * Real.exp (-(Real.pi / 2) * |w y j|) ≤
              ‖Complex.Gamma ((d j : ℂ) + (w y j : ℂ) * Complex.I)‖ :=
            le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg (w y j)]) (hw_le j)
                (neg_nonpos.mpr (hQd j))) (hCd_lo j).le) (Real.exp_nonneg _))
              (hbd_d j (w y j)).1
          refine (inv_anti₀ (mul_pos (mul_pos (hCd_lo j)
            (Real.rpow_pos_of_pos (mul_pos hK_pos h1S_pos) _)) (Real.exp_pos _)) hlow).trans_eq ?_
          rw [mul_inv, mul_inv, ← Real.rpow_neg (mul_pos hK_pos h1S_pos).le, neg_neg,
            ← Real.exp_neg, neg_mul, neg_neg, mul_assoc]
      _ = _ := by
          simp only [Finset.prod_mul_distrib]
          rw [← Real.rpow_sum_of_pos (mul_pos hK_pos h1S_pos), ← Real.exp_sum, Finset.mul_sum]
  have hq_norm : ‖∏ i : Fin 3, (q i : ℂ) ^ (mbContourPoint c y i)‖ = ∏ i : Fin 3, q i ^ c i := by
    rw [norm_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mbContourPoint_apply, Complex.norm_cpow_eq_rpow_re_of_pos (hq i)]; simp
  have hpoly : (1 + S) ^ P_tot ≤ ((M.factorial : ℝ) / ε ^ M) * Real.exp (ε * (1 + S)) := by
    have hle1 : (1 + S) ^ P_tot ≤ (1 + S) ^ M := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by linarith)
        (Nat.le_ceil P_tot)
    have hfac := Real.pow_div_factorial_le_exp (ε * (1 + S)) (mul_pos hε h1S_pos).le M
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr M.factorial_pos)] at hfac
    exact hle1.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε M)]; linarith)
  have hexp_comb : Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) *
        Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|) * Real.exp (ε * (1 + S)) ≤
      Real.exp ε * Real.exp (-ε * S) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpi_le : -(Real.pi / 2) * ((∑ i : Fin 5, |v y i|) - ∑ j : Fin 3, |w y j|) ≤
        -(Real.pi / 2) * (δ₀ * S) :=
      mul_le_mul_of_nonpos_left hE_bal (neg_nonpos.mpr (half_pos Real.pi_pos).le)
    dsimp [ε] at hpi_le ⊢; linarith
  have hCu_nn : 0 ≤ ∏ i : Fin 5, Cu_hi i := Finset.prod_nonneg fun i _ ↦ (hCu_hi i).le
  have hq_nn : 0 ≤ ∏ i : Fin 3, q i ^ c i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hq i).le _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg hCu_nn
    (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hCd_lo j).le)) hq_nn)
    (Real.rpow_nonneg hK_pos.le _)
  rw [norm_mul, gammaProdRatio_def, norm_div, norm_prod, norm_prod, hq_norm, div_eq_mul_inv]
  have hK_add : K ^ (∑ i : Fin 5, Pu i) * K ^ (∑ j : Fin 3, Qd j) = K ^ P_tot :=
    (Real.rpow_add hK_pos _ _).symm
  have hS_add : (1 + S) ^ (∑ i : Fin 5, Pu i) * (1 + S) ^ (∑ j : Fin 3, Qd j) = (1 + S) ^ P_tot :=
    (Real.rpow_add h1S_pos _ _).symm
  have hnum_nn : 0 ≤ (∏ i : Fin 5, Cu_hi i) * (K * (1 + S)) ^ (∑ i : Fin 5, Pu i) *
      Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) :=
    mul_nonneg (mul_nonneg hCu_nn (Real.rpow_nonneg (mul_pos hK_pos h1S_pos).le _))
      (Real.exp_nonneg _)
  calc _ ≤ ((∏ i : Fin 5, Cu_hi i) * (K * (1 + S)) ^ (∑ i : Fin 5, Pu i) *
          Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|)) *
          ((∏ j : Fin 3, (Cd_lo j)⁻¹) * (K * (1 + S)) ^ (∑ j : Fin 3, Qd j) *
            Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|)) * ∏ i : Fin 3, q i ^ c i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hnum hden (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            hnum_nn)
          hq_nn
    _ = B * (1 + S) ^ P_tot * (Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) *
          Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|)) := by
        dsimp [B]; rw [Real.mul_rpow hK_pos.le h1S_pos.le,
          Real.mul_rpow hK_pos.le h1S_pos.le, ← hK_add, ← hS_add]; ring
    _ ≤ B * (((M.factorial : ℝ) / ε ^ M) * Real.exp (ε * (1 + S))) *
          (Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) *
            Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|)) := by gcongr
    _ = B * ((M.factorial : ℝ) / ε ^ M) *
          (Real.exp (-(Real.pi / 2) * ∑ i : Fin 5, |v y i|) *
            Real.exp ((Real.pi / 2) * ∑ j : Fin 3, |w y j|) * Real.exp (ε * (1 + S))) := by ring
    _ ≤ B * ((M.factorial : ℝ) / ε ^ M) * (Real.exp ε * Real.exp (-ε * S)) := by gcongr
    _ = C_prod * Real.exp (-ε * S) := by dsimp [C_prod, B]; rw [neg_mul]; ring

private lemma tsPricing_gammaProdRatio_split {βPos βNeg : ℝ} (s : Fin 4 → ℂ) :
    gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
        (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) =
      gammaProdRatio
          (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
            (vecPrefix 3 (by decide : 3 ≤ 4) s))
          (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) *
        Complex.Gamma (s 3) := by
  rw [gammaProdRatio_def, gammaProdRatio_def, Fin.prod_univ_castSucc]
  have hprod : ∏ i : Fin 5, Complex.Gamma
        (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s i.castSucc) =
      ∏ i : Fin 5, Complex.Gamma (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
        (vecPrefix 3 (by decide : 3 ≤ 4) s) i) :=
    Finset.prod_congr rfl fun i _ ↦
      congrArg Complex.Gamma (affGammaArg_tsPricingU_head βPos βNeg s i)
  rw [hprod, show (Fin.last 5 : Fin 6) = 5 from rfl, affGammaArg_tsPricingU_last]; ring

private lemma mbContourPoint_piFinSuccAbove_last (c : Fin 4 → ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    let e : (ℝ × (Fin 3 → ℝ)) ≃ᵐ (Fin 4 → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
    let c' : Fin 3 → ℝ := ![c 0, c 1, c 2]
    mbContourPoint c (e p) 0 = mbContourPoint c' p.2 0 ∧
      mbContourPoint c (e p) 1 = mbContourPoint c' p.2 1 ∧
      mbContourPoint c (e p) 2 = mbContourPoint c' p.2 2 ∧
      mbContourPoint c (e p) 3 = (c 3 : ℂ) + (p.1 : ℂ) * Complex.I ∧
      vecPrefix 3 (by decide : 3 ≤ 4) (mbContourPoint c (e p)) =
        vecPrefix 3 le_rfl (mbContourPoint c' p.2) ∧
      vecPrefix 2 (by decide : 2 ≤ 4) (mbContourPoint c (e p)) =
        vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c' p.2) := by
  intro e c'
  have he_lt : ∀ i : Fin 3, e p i.castSucc = p.2 i := fun i ↦ by
    dsimp only [e]
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)).symm p
      (Fin.castSucc i) = p.2 i
    rw [← Fin.succAbove_last, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 ↦ ℝ) (Fin.last 3) p.1 p.2 i
  have he3 : e p 3 = p.1 := by
    dsimp only [e]
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)).symm p
      (Fin.last 3) = p.1
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_apply_same (α := fun _ : Fin 4 ↦ ℝ) (Fin.last 3) p.1 p.2
  have h_eq : ∀ i : Fin 3, mbContourPoint c (e p) i.castSucc = mbContourPoint c' p.2 i :=
    fun i ↦ by
      have hc_eq : c i.castSucc = c' i := by fin_cases i <;> rfl
      simp [mbContourPoint_apply, hc_eq, he_lt i]
  have h3 : mbContourPoint c (e p) 3 = (c 3 : ℂ) + (p.1 : ℂ) * Complex.I := by
    simp [mbContourPoint_apply, he3]
  refine ⟨h_eq 0, h_eq 1, h_eq 2, h3, ?_, ?_⟩
  · ext i; simp only [vecPrefix_apply]; exact h_eq i
  · ext i; simp only [vecPrefix_apply]; exact h_eq i.castSucc

private lemma integrable_tsPricing_mb_fin4_aux {βPos βNeg : ℝ} (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) {c q : Fin 4 → ℝ}
    (hc : IsTsPricingContour βPos βNeg c) (hq : ∀ i : Fin 4, 0 < q i) :
    Integrable (fun y : Fin 4 → ℝ ↦
      gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU (mbContourPoint c y))
          (affGammaArg tsDensityMatrixD tsDensityVecD
            (vecPrefix 2 (by decide : 2 ≤ 4) (mbContourPoint c y))) *
        ∏ i : Fin 4, (q i : ℂ) ^ (mbContourPoint c y i)) := by
  obtain ⟨hc3, hc_last, _⟩ := (isTsPricingContour_iff βPos βNeg c).mp hc
  let c' : Fin 3 → ℝ := ![c 0, c 1, c 2]
  let q' : Fin 3 → ℝ := ![q 0, q 1, q 2]
  let e : (ℝ × (Fin 3 → ℝ)) ≃ᵐ (Fin 4 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
  have hF3 : Integrable (fun y' : Fin 3 → ℝ ↦
      gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
          (vecPrefix 3 le_rfl (mbContourPoint c' y')))
        (affGammaArg tsDensityMatrixD tsDensityVecD
          (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c' y'))) *
        ∏ i : Fin 3, (q' i : ℂ) ^ (mbContourPoint c' y' i)) :=
    integrable_tsDensity_mb_fin3 hβPos0 hβPos1 hβNeg0 hβNeg1 hc3
      (fun i ↦ by fin_cases i <;> [exact hq 0; exact hq 1; exact hq 2])
  have hG3 : Integrable (fun y₃ : ℝ ↦
      Complex.Gamma ((c 3 : ℂ) + (y₃ : ℂ) * Complex.I) *
        (q 3 : ℂ) ^ ((c 3 : ℂ) + (y₃ : ℂ) * Complex.I)) :=
    ((Complex.verticalIntegrable_Gamma (σ := c 3) fun n h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]).norm.const_mul (q 3 ^ c 3)).mono'
      (((continuous_Gamma_affine hc_last continuous_id).mul (by
        simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hq 3).ne')]
        fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun y₃ ↦ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hq 3)]
        simp [mul_comm])
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  refine (hG3.mul_prod hF3).congr (ae_of_all _ fun p ↦ ?_)
  obtain ⟨h0, h1, h2, h3, hpre3, hpre2⟩ := mbContourPoint_piFinSuccAbove_last c p
  have hprod : ∏ i : Fin 4, (q i : ℂ) ^ (mbContourPoint c (e p) i) =
      (∏ i : Fin 3, (q' i : ℂ) ^ (mbContourPoint c' p.2 i)) *
        (q 3 : ℂ) ^ ((c 3 : ℂ) + (p.1 : ℂ) * Complex.I) := by
    rw [Fin.prod_univ_four, Fin.prod_univ_three, h0, h1, h2, h3]; rfl
  dsimp only [Function.comp_apply]
  rw [tsPricing_gammaProdRatio_split, hpre3, hpre2, hprod, h3]
  ring

/-- Four-dimensional vertical integrability of the Mellin–Barnes pricing integrand of
Propositions 4.1–4.2 for every admissible contour `IsTsPricingContour βPos βNeg c` and positive
base vector `q : Fin 4 → ℝ`. -/
theorem integrable_tsPricing_mb_fin4 {βPos βNeg : ℝ} (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) {c q : Fin 4 → ℝ}
    (hc : IsTsPricingContour βPos βNeg c) (hq : ∀ i : Fin 4, 0 < q i) :
    Integrable (fun y : Fin 4 → ℝ ↦
      (gammaProdRatio
          (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU (mbContourPoint c y))
          (affGammaArg tsDensityMatrixD tsDensityVecD
            (vecPrefix 2 (by decide : 2 ≤ 4) (mbContourPoint c y))) /
        ((mbContourPoint c y 0 + mbContourPoint c y 1) / 2 +
          mbContourPoint c y 2 + mbContourPoint c y 3)) *
        ∏ i : Fin 4, (q i : ℂ) ^ (mbContourPoint c y i)) := by
  have hκ : 0 < (c 0 + c 1) / 2 + c 2 + c 3 := ((isTsPricingContour_iff βPos βNeg c).mp hc).2.2
  have hnum := integrable_tsPricing_mb_fin4_aux hβPos0 hβPos1 hβNeg0 hβNeg1 hc hq
  have hden_meas : AEStronglyMeasurable (fun y : Fin 4 → ℝ ↦
      ((mbContourPoint c y 0 + mbContourPoint c y 1) / 2 +
        mbContourPoint c y 2 + mbContourPoint c y 3)⁻¹) volume := by
    have hcont : Continuous fun y : Fin 4 → ℝ ↦
        (mbContourPoint c y 0 + mbContourPoint c y 1) / 2 +
          mbContourPoint c y 2 + mbContourPoint c y 3 := by
      simp_rw [mbContourPoint_apply]; fun_prop
    exact (hcont.inv₀ fun y h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.div_ofNat_re, mbContourPoint_apply, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.zero_re] at hre
      linarith).aestronglyMeasurable
  refine (hnum.norm.const_mul (((c 0 + c 1) / 2 + c 2 + c 3)⁻¹)).mono'
    ((hnum.aestronglyMeasurable.mul hden_meas).congr (ae_of_all _ fun y ↦ by
      simp only [Pi.mul_apply, div_eq_mul_inv]; ring))
    (ae_of_all _ fun y ↦ ?_)
  set s := mbContourPoint c y
  have hre : ((s 0 + s 1) / 2 + s 2 + s 3).re = (c 0 + c 1) / 2 + c 2 + c 3 := by
    simp [s, mbContourPoint_apply]
  have hinv : ‖((s 0 + s 1) / 2 + s 2 + s 3)⁻¹‖ ≤ ((c 0 + c 1) / 2 + c 2 + c 3)⁻¹ :=
    (norm_inv _).trans_le (inv_anti₀ hκ (hre ▸ Complex.re_le_norm _))
  rw [div_eq_mul_inv, show ∀ a b c : ℂ, a * b * c = b * (a * c) by intros; ring, norm_mul]
  exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

/-! ### Part 3: Propositions 4.1 and 4.2 (4D Mellin–Barnes option pricing formulas) -/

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

private lemma ofReal_pow_inv_sqrt_div_cpow {a u x β : ℝ} (ha : 0 < a) (hu : 0 < u) (hx : 0 < x)
    (z : ℂ) :
    ((a ^ β⁻¹ * (u / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ z =
      (a : ℂ) ^ (z / (β : ℂ)) * (u : ℂ) ^ (z / 2) * (x : ℂ) ^ (-z / 2) := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    ofReal_rpow_cpow ha, ofReal_rpow_cpow (div_pos hu hx), div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hu.le (inv_pos.mpr hx).le, ofReal_inv_cpow hx, ← mul_assoc]
  simp only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [show z * (β : ℂ)⁻¹ = z / (β : ℂ) from (div_eq_mul_inv z (β : ℂ)).symm,
    show z * (1 / 2 : ℂ) = z / 2 by ring, show -(z / 2) = -z / 2 by ring]

private lemma tsDensity_q_eq {aPos aNeg ubarLam x : ℝ} (haPos : 0 < aPos) (haNeg : 0 < aNeg)
    (hubar : 0 < ubarLam) (hx : 0 < x) (βPos βNeg : ℝ) (s : Fin 3 → ℂ) :
    (∏ i : Fin 3,
      ((![aPos ^ βPos⁻¹ * (ubarLam / x) ^ (1 / 2 : ℝ),
          aNeg ^ βNeg⁻¹ * (ubarLam / x) ^ (1 / 2 : ℝ), (ubarLam * x)⁻¹] i : ℝ) : ℂ) ^
        (s i)) * (x : ℂ)⁻¹ =
      (ubarLam : ℂ) ^ ((s 0 + s 1) / 2 - s 2) * (aPos : ℂ) ^ (s 0 / (βPos : ℂ)) *
        (aNeg : ℂ) ^ (s 1 / (βNeg : ℂ)) * (x : ℂ) ^ (-1 - (s 0 + s 1) / 2 - s 2) := by
  have hubarC : (ubarLam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hubar.ne'
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [ofReal_pow_inv_sqrt_div_cpow haPos hubar hx, ofReal_pow_inv_sqrt_div_cpow haNeg hubar hx,
    ofReal_inv_cpow (mul_pos hubar hx), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hubar.le hx.le, ← Complex.cpow_neg_one]
  have hu : (ubarLam : ℂ) ^ (s 0 / 2) * (ubarLam : ℂ) ^ (s 1 / 2) * (ubarLam : ℂ) ^ (-s 2) =
      (ubarLam : ℂ) ^ ((s 0 + s 1) / 2 - s 2) := by
    rw [← Complex.cpow_add _ _ hubarC, ← Complex.cpow_add _ _ hubarC]; congr 1; ring
  have hxp : (x : ℂ) ^ (-s 0 / 2) * (x : ℂ) ^ (-s 1 / 2) * (x : ℂ) ^ (-s 2) *
      (x : ℂ) ^ (-1 : ℂ) = (x : ℂ) ^ (-1 - (s 0 + s 1) / 2 - s 2) := by
    rw [← Complex.cpow_add _ _ hxC, ← Complex.cpow_add _ _ hxC, ← Complex.cpow_add _ _ hxC]
    congr 1; ring
  rw [← hu, ← hxp]; ring

private lemma tsPricing_integrand_eq_q {αPos βPos lamPos αNeg βNeg lamNeg T lam k : ℝ}
    (haPos : 0 < tsScalePos αPos βPos * T) (haNeg : 0 < tsScaleNeg αNeg βNeg * T)
    (hubar : 0 < tsLamSum lamPos lamNeg) (hlam : 0 < lam) (hk_pos : 0 < -k)
    (s : Fin 4 → ℂ) :
    ∏ i : Fin 4,
      ((![(tsScalePos αPos βPos * T) ^ βPos⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
          (tsScaleNeg αNeg βNeg * T) ^ βNeg⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
          (tsLamSum lamPos lamNeg * (-k))⁻¹, (lam * (-k))⁻¹] i : ℝ) : ℂ) ^ (s i) =
      (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) * (lam : ℂ) ^ (-s 3) *
        ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s 0 / (βPos : ℂ)) *
        ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s 1 / (βNeg : ℂ)) *
        ((-k : ℝ) : ℂ) ^ (-(s 0 + s 1) / 2 - s 2 - s 3) := by
  have hubarC : (tsLamSum lamPos lamNeg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hubar.ne'
  have hkC : ((-k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [ofReal_pow_inv_sqrt_div_cpow haPos hubar hk_pos,
    ofReal_pow_inv_sqrt_div_cpow haNeg hubar hk_pos,
    ofReal_inv_cpow (mul_pos hubar hk_pos), ofReal_inv_cpow (mul_pos hlam hk_pos),
    Complex.ofReal_mul (tsLamSum lamPos lamNeg), Complex.ofReal_mul lam,
    Complex.mul_cpow_ofReal_nonneg hubar.le hk_pos.le,
    Complex.mul_cpow_ofReal_nonneg hlam.le hk_pos.le]
  have hu : (tsLamSum lamPos lamNeg : ℂ) ^ (s 0 / 2) * (tsLamSum lamPos lamNeg : ℂ) ^ (s 1 / 2) *
      (tsLamSum lamPos lamNeg : ℂ) ^ (-s 2) =
      (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) := by
    rw [← Complex.cpow_add _ _ hubarC, ← Complex.cpow_add _ _ hubarC]; congr 1; ring
  have hxp : ((-k : ℝ) : ℂ) ^ (-s 0 / 2) * ((-k : ℝ) : ℂ) ^ (-s 1 / 2) *
      ((-k : ℝ) : ℂ) ^ (-s 2) * ((-k : ℝ) : ℂ) ^ (-s 3) =
      ((-k : ℝ) : ℂ) ^ (-(s 0 + s 1) / 2 - s 2 - s 3) := by
    rw [← Complex.cpow_add _ _ hkC, ← Complex.cpow_add _ _ hkC, ← Complex.cpow_add _ _ hkC]
    congr 1; ring
  rw [← hu, ← hxp]; ring

private lemma integrable_tsPricing_exp_sub_mul_tsDensity_prod
    {αPos βPos lamPos αNeg βNeg lamNeg T lam k : ℝ} {c : Fin 4 → ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hlam : 0 < lam) (hk : k < 0) (hc : IsTsPricingContour βPos βNeg c) :
    let K : (Fin 4 → ℝ) → ℂ := fun y ↦
      let s := mbContourPoint c y
      gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
          (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) *
        (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) * (lam : ℂ) ^ (-s 3) *
        ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s 0 / (βPos : ℂ)) *
        ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s 1 / (βNeg : ℂ))
    Integrable K volume ∧
      Integrable (fun p : ℝ × (Fin 4 → ℝ) ↦
        K p.2 * (p.1 : ℂ) ^ (-1 - (mbContourPoint c p.2 0 + mbContourPoint c p.2 1) / 2 -
          mbContourPoint c p.2 2 - mbContourPoint c p.2 3))
        ((volume.restrict (Set.Ioi (-k))).prod volume) := by
  intro K
  have hk_pos : 0 < -k := neg_pos.mpr hk
  have haPos : 0 < tsScalePos αPos βPos * T := mul_pos (tsScalePos_pos hαPos hβPos0 hβPos1) hT
  have haNeg : 0 < tsScaleNeg αNeg βNeg * T := mul_pos (tsScaleNeg_pos hαNeg hβNeg0 hβNeg1) hT
  have hubar : 0 < tsLamSum lamPos lamNeg := tsLamSum_pos hlamPos hlamNeg
  let q₁ : Fin 4 → ℝ :=
    ![(tsScalePos αPos βPos * T) ^ βPos⁻¹ * (tsLamSum lamPos lamNeg) ^ (1 / 2 : ℝ),
      (tsScaleNeg αNeg βNeg * T) ^ βNeg⁻¹ * (tsLamSum lamPos lamNeg) ^ (1 / 2 : ℝ),
      (tsLamSum lamPos lamNeg)⁻¹, lam⁻¹]
  have hq₁_pos : ∀ i : Fin 4, 0 < q₁ i := fun i ↦ by fin_cases i <;> dsimp [q₁] <;> positivity
  have hK_eq : ∀ y : Fin 4 → ℝ, K y =
      gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU (mbContourPoint c y))
          (affGammaArg tsDensityMatrixD tsDensityVecD
            (vecPrefix 2 (by decide : 2 ≤ 4) (mbContourPoint c y))) *
        ∏ i : Fin 4, (q₁ i : ℂ) ^ (mbContourPoint c y i) := fun y ↦ by
    have hq_id := tsPricing_integrand_eq_q haPos haNeg hubar hlam (k := -1) (by norm_num)
      (mbContourPoint c y)
    simp only [neg_neg, div_one, mul_one, Complex.ofReal_one, Complex.one_cpow] at hq_id
    dsimp [K, q₁]; rw [hq_id]; ring
  have hK_int : Integrable K volume :=
    (integrable_tsPricing_mb_fin4_aux hβPos0 hβPos1 hβNeg0 hβNeg1 hc hq₁_pos).congr
      (ae_of_all _ fun y ↦ (hK_eq y).symm)
  refine ⟨hK_int, ?_⟩
  have hre : 0 < (c 0 + c 1) / 2 + c 2 + c 3 := ((isTsPricingContour_iff βPos βNeg c).mp hc).2.2
  have hx_int : Integrable (fun x : ℝ ↦ x ^ (-1 - (c 0 + c 1) / 2 - c 2 - c 3))
      (volume.restrict (Set.Ioi (-k))) :=
    (integrableOn_Ioi_rpow_iff hk_pos).mpr (by linarith)
  have hcp_meas : Measurable (fun p : ℝ × (Fin 4 → ℝ) ↦
      (p.1 : ℂ) ^ (-1 - (mbContourPoint c p.2 0 + mbContourPoint c p.2 1) / 2 -
        mbContourPoint c p.2 2 - mbContourPoint c p.2 3)) := by
    simp_rw [Complex.cpow_def]
    exact Measurable.ite
      (measurableSet_eq_fun (Complex.continuous_ofReal.measurable.comp measurable_fst)
        measurable_const)
      (Measurable.ite
        (measurableSet_eq_fun (by simp_rw [mbContourPoint_apply]; fun_prop) measurable_const)
        measurable_const measurable_const)
      (Complex.measurable_exp.comp ((Complex.measurable_log.comp
        (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
        (by simp_rw [mbContourPoint_apply]; fun_prop)))
  refine (hx_int.mul_prod hK_int.norm).mono'
    ((hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul hcp_meas.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
    with p (hx : -k < p.1)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hk_pos.trans hx), mul_comm ‖K p.2‖]
  simp only [mbContourPoint_apply, Complex.sub_re, Complex.neg_re, Complex.one_re,
    Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]
  exact le_rfl

private lemma integral_Ioi_exp_sub_mul_tsDensity_mellinBarnes
    {αPos βPos lamPos αNeg βNeg lamNeg T lam k : ℝ} {c : Fin 4 → ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hlam : 0 < lam) (hk : k < 0) (hc : IsTsPricingContour βPos βNeg c) :
    ((∫ x in Set.Ioi (-k), Real.exp ((lamPos - lam) * x) *
        tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x : ℝ) : ℂ) =
      (Complex.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) * T) /
          (βPos * βNeg : ℂ)) *
        multiVerticalIntegral c fun s : Fin 4 → ℂ ↦
          (gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
              (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) /
            ((s 0 + s 1) / 2 + s 2 + s 3)) *
          (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) *
          (lam : ℂ) ^ (-s 3) *
          ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s 0 / (βPos : ℂ)) *
          ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s 1 / (βNeg : ℂ)) *
          ((-k : ℝ) : ℂ) ^ (-(s 0 + s 1) / 2 - s 2 - s 3) := by
  have hk_pos : 0 < -k := neg_pos.mpr hk
  obtain ⟨hc3, hc_last, hre⟩ := (isTsPricingContour_iff βPos βNeg c).mp hc
  let c' : Fin 3 → ℝ := ![c 0, c 1, c 2]
  have haPos : 0 < tsScalePos αPos βPos * T := mul_pos (tsScalePos_pos hαPos hβPos0 hβPos1) hT
  have haNeg : 0 < tsScaleNeg αNeg βNeg * T := mul_pos (tsScaleNeg_pos hαNeg hβNeg0 hβNeg1) hT
  have hubar : 0 < tsLamSum lamPos lamNeg := tsLamSum_pos hlamPos hlamNeg
  let K : (Fin 4 → ℝ) → ℂ := fun y ↦
    let s := mbContourPoint c y
    gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
        (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) *
      (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) * (lam : ℂ) ^ (-s 3) *
      ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s 0 / (βPos : ℂ)) *
      ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s 1 / (βNeg : ℂ))
  let e : (ℝ × (Fin 3 → ℝ)) ≃ᵐ (Fin 4 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3).symm
  have hcongr_x : ∀ x ∈ Set.Ioi (-k),
      ((Real.exp ((lamPos - lam) * x) *
          tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x : ℝ) : ℂ) =
        (Complex.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) * T) /
            (βPos * βNeg : ℂ)) * ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ y : Fin 4 → ℝ, K y *
            (x : ℂ) ^ (-1 - (mbContourPoint c y 0 + mbContourPoint c y 1) / 2 -
              mbContourPoint c y 2 - mbContourPoint c y 3) := fun x hx ↦ by
    have hx_pos : 0 < x := hk_pos.trans hx
    have hts := tsDensity_eq_mellinBarnesIntegral (mul_pos hαPos hT) hβPos0 hβPos1 hlamPos
      (mul_pos hαNeg hT) hβNeg0 hβNeg1 hlamNeg hc3 hx_pos
    dsimp only at hts
    rw [mellinBarnesIntegral_def] at hts
    have hcahen := (Complex.verticalIntegral_Gamma_mul_cpow_neg hc_last
      (mul_pos hlam hx_pos)).symm
    rw [Complex.verticalIntegral_def] at hcahen
    have hexp_eq : ((Real.exp ((lamPos - lam) * x) : ℝ) : ℂ) *
        (((Real.exp (tsGammaParam (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg -
            lamPos * x) : ℝ) : ℂ) /
          ((βPos : ℂ) * (βNeg : ℂ) * (x : ℂ))) =
        (Complex.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) * T) /
          (βPos * βNeg : ℂ)) * (Real.exp (-(lam * x)) : ℂ) * (x : ℂ)⁻¹ := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      rw [mul_div_assoc', ← Complex.ofReal_mul, ← Real.exp_add, tsGammaParam_mul_time,
        show (lamPos - lam) * x + (T * tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg -
          lamPos * x) = tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg * T + -(lam * x) by ring,
        Real.exp_add]
      simp only [Complex.ofReal_mul, Complex.ofReal_exp]
      field_simp [hxC]
    have hmul_prod : (∫ y₃ : ℝ, Complex.Gamma ((c 3 : ℂ) + (y₃ : ℂ) * Complex.I) *
          ((lam * x : ℝ) : ℂ) ^ (-((c 3 : ℂ) + (y₃ : ℂ) * Complex.I))) *
        ((x : ℂ)⁻¹ * ∫ y' : Fin 3 → ℝ,
          gammaProdRatio (affGammaArg (tsDensityMatrixU βPos βNeg) tsDensityVecU
              (vecPrefix 3 le_rfl (mbContourPoint c' y')))
            (affGammaArg tsDensityMatrixD tsDensityVecD
              (vecPrefix 2 (by decide : 2 ≤ 3) (mbContourPoint c' y'))) *
            ∏ i : Fin 3,
              ((![tsScalePos (αPos * T) βPos ^ βPos⁻¹ *
                    (tsLamSum lamPos lamNeg / x) ^ (1 / 2 : ℝ),
                  tsScaleNeg (αNeg * T) βNeg ^ βNeg⁻¹ *
                    (tsLamSum lamPos lamNeg / x) ^ (1 / 2 : ℝ),
                  (tsLamSum lamPos lamNeg * x)⁻¹] i : ℝ) : ℂ) ^
                (mbContourPoint c' y' i)) =
        ∫ y : Fin 4 → ℝ, K y *
          (x : ℂ) ^ (-1 - (mbContourPoint c y 0 + mbContourPoint c y 1) / 2 -
            mbContourPoint c y 2 - mbContourPoint c y 3) := by
      rw [← integral_const_mul, ← integral_prod_mul, ← hmp.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      obtain ⟨h0, h1, h2, h3, hpre3, hpre2⟩ := mbContourPoint_piFinSuccAbove_last c p
      have hq3 := tsDensity_q_eq haPos haNeg hubar hx_pos βPos βNeg
        (fun i ↦ mbContourPoint c' p.2 i)
      have hx_comb : (x : ℂ) ^ (-((c 3 : ℂ) + (p.1 : ℂ) * Complex.I)) *
          (x : ℂ) ^ (-1 - (mbContourPoint c' p.2 0 + mbContourPoint c' p.2 1) / 2 -
            mbContourPoint c' p.2 2) =
          (x : ℂ) ^ (-1 - (mbContourPoint c' p.2 0 + mbContourPoint c' p.2 1) / 2 -
            mbContourPoint c' p.2 2 - ((c 3 : ℂ) + (p.1 : ℂ) * Complex.I)) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]; congr 1; ring
      dsimp only [K, Function.comp_apply]
      simp only [tsScalePos_mul_left, tsScaleNeg_mul_left, mul_comm T]
      rw [tsPricing_gammaProdRatio_split, hpre3, hpre2, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hlam.le hx_pos.le, h0, h1, h2, h3]
      rw [show ∀ a b c d e f : ℂ, a * (b * c) * (d * (e * f)) = e * a * b * (f * d) * c
          by intros; ring, hq3, ← hx_comb]
      ring
    have h2pi4 : ((2 * Real.pi : ℂ) ^ 4)⁻¹ =
        (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℂ) ^ 3)⁻¹ := by
      rw [← mul_inv]; congr 1; ring
    rw [Complex.ofReal_mul, hts, ← mul_assoc, hexp_eq, hcahen, h2pi4, ← hmul_prod]
    ring
  have hfub := (integrable_tsPricing_exp_sub_mul_tsDensity_prod hαPos hβPos0 hβPos1 hlamPos
    hαNeg hβNeg0 hβNeg1 hlamNeg hT hlam hk hc).2
  have hcast : ((∫ x in Set.Ioi (-k), Real.exp ((lamPos - lam) * x) *
        tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x : ℝ) : ℂ) =
      ∫ x in Set.Ioi (-k), ((Real.exp ((lamPos - lam) * x) *
        tsDensity (αPos * T) βPos lamPos (αNeg * T) βNeg lamNeg x : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hcast, setIntegral_congr_fun measurableSet_Ioi hcongr_x, integral_const_mul]
  change _ * ∫ x in Set.Ioi (-k), ∫ y : Fin 4 → ℝ, _ = _
  rw [MeasureTheory.integral_integral_swap hfub, multiVerticalIntegral_def, mul_assoc]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  set s := mbContourPoint c y
  set z : ℂ := (s 0 + s 1) / 2 + s 2 + s 3
  have hz_re : z.re = (c 0 + c 1) / 2 + c 2 + c 3 := by simp [z, s, mbContourPoint_apply]
  have hint := integral_Ioi_cpow_of_lt (a := -1 - (s 0 + s 1) / 2 - s 2 - s 3)
    (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.add_re, s, mbContourPoint_apply, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]; linarith) hk_pos
  have hexp1 : -1 - (s 0 + s 1) / 2 - s 2 - s 3 + 1 = -z := by dsimp [z]; ring
  have hexp2 : -(mbContourPoint c y 0 + mbContourPoint c y 1) / 2 - mbContourPoint c y 2 -
      mbContourPoint c y 3 = -z := by dsimp [z, s]; ring
  rw [integral_const_mul, hint, hexp1, hexp2]
  change K y * (-((-k : ℝ) : ℂ) ^ (-z) / (-z)) = _
  rw [neg_div, div_neg, neg_neg]; dsimp only [K, z]; ring

private lemma tsPricing_ext_gammaProdRatio_eq {βPos βNeg : ℝ} (s : Fin 4 → ℂ)
    (hs_re : 0 < ((s 0 + s 1) / 2 + s 2 + s 3).re) :
    gammaProdRatio
        (affGammaArg
          !![-1 / 2, -1 / 2, 1, 0; 1 / 2, 1 / 2, 1, 0; 1 / 2, -1 / 2, -1, 0;
            -βPos⁻¹, 0, 0, 0; 0, -βNeg⁻¹, 0, 0; 0, 0, 0, 1; 1 / 2, 1 / 2, 1, 1]
          ![0, 1, 0, 0, 0, 0, 0] (vecPrefix 4 le_rfl s))
        (affGammaArg
          !![1, 0, 0, 0; -1, 0, 0, 0; 0, -1, 0, 0; 1 / 2, 1 / 2, 1, 1]
          ![1, 0, 0, 1] (vecPrefix 4 le_rfl s)) =
      gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
          (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) /
        ((s 0 + s 1) / 2 + s 2 + s 3) := by
  set z : ℂ := (s 0 + s 1) / 2 + s 2 + s 3
  set U7 : Matrix (Fin 7) (Fin 4) ℝ :=
    !![-1 / 2, -1 / 2, 1, 0; 1 / 2, 1 / 2, 1, 0; 1 / 2, -1 / 2, -1, 0;
      -βPos⁻¹, 0, 0, 0; 0, -βNeg⁻¹, 0, 0; 0, 0, 0, 1; 1 / 2, 1 / 2, 1, 1]
  set D4 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; -1, 0, 0, 0; 0, -1, 0, 0; 1 / 2, 1 / 2, 1, 1]
  have hz_ne : z ≠ 0 := Complex.ne_zero_of_re_pos hs_re
  have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_re
  have hnum_head : (∏ i : Fin 6, Complex.Gamma (affGammaArg U7 ![0, 1, 0, 0, 0, 0, 0]
        (vecPrefix 4 le_rfl s) i.castSucc)) =
      ∏ i : Fin 6, Complex.Gamma (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s i) :=
    Finset.prod_congr rfl fun i _ ↦ congrArg Complex.Gamma (by
      fin_cases i <;> simp [U7, affGammaArg_apply, vecPrefix_apply, tsPricingMatrixU_def,
        tsPricingVecU_def, Fin.sum_univ_four])
  have hden_head : (∏ j : Fin 3, Complex.Gamma (affGammaArg D4 ![1, 0, 0, 1]
        (vecPrefix 4 le_rfl s) j.castSucc)) =
      ∏ j : Fin 3, Complex.Gamma (affGammaArg tsDensityMatrixD tsDensityVecD
        (vecPrefix 2 (by decide : 2 ≤ 4) s) j) :=
    Finset.prod_congr rfl fun j _ ↦ congrArg Complex.Gamma (by
      fin_cases j <;> simp [D4, affGammaArg_apply, vecPrefix_apply, tsDensityMatrixD_def,
        tsDensityVecD_def, Fin.sum_univ_four, Fin.sum_univ_two])
  have hnum_last : affGammaArg U7 ![0, 1, 0, 0, 0, 0, 0] (vecPrefix 4 le_rfl s) (Fin.last 6) =
      z := by simp [U7, affGammaArg_apply, vecPrefix_apply, Fin.sum_univ_four, z]; ring
  have hden_last : affGammaArg D4 ![1, 0, 0, 1] (vecPrefix 4 le_rfl s) (Fin.last 3) = z + 1 := by
    simp [D4, affGammaArg_apply, vecPrefix_apply, Fin.sum_univ_four, z]; ring
  rw [gammaProdRatio_def, gammaProdRatio_def, Fin.prod_univ_castSucc (n := 6),
    Fin.prod_univ_castSucc (n := 3), hnum_head, hden_head, hnum_last, hden_last,
    Complex.Gamma_add_one z hz_ne]
  field_simp [hz_ne, hG_ne]

private lemma tsPricing_multiVerticalIntegral_eq_mellinBarnesIntegral
    {αPos βPos lamPos αNeg βNeg lamNeg T lam k : ℝ} {c : Fin 4 → ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hlam : 0 < lam) (hk : k < 0) (hc : IsTsPricingContour βPos βNeg c) :
    multiVerticalIntegral c (fun s : Fin 4 → ℂ ↦
        (gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
            (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) /
          ((s 0 + s 1) / 2 + s 2 + s 3)) *
        (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) *
        (lam : ℂ) ^ (-s 3) *
        ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s 0 / (βPos : ℂ)) *
        ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s 1 / (βNeg : ℂ)) *
        ((-k : ℝ) : ℂ) ^ (-(s 0 + s 1) / 2 - s 2 - s 3)) =
      mellinBarnesIntegral (n := 4) (mu := 7) (md := 4) (lu := 4) (ld := 4) le_rfl le_rfl
        !![-1 / 2, -1 / 2, 1, 0; 1 / 2, 1 / 2, 1, 0; 1 / 2, -1 / 2, -1, 0;
          -βPos⁻¹, 0, 0, 0; 0, -βNeg⁻¹, 0, 0; 0, 0, 0, 1; 1 / 2, 1 / 2, 1, 1]
        ![0, 1, 0, 0, 0, 0, 0]
        !![1, 0, 0, 0; -1, 0, 0, 0; 0, -1, 0, 0; 1 / 2, 1 / 2, 1, 1]
        ![1, 0, 0, 1] c
        ![(tsScalePos αPos βPos * T) ^ βPos⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
          (tsScaleNeg αNeg βNeg * T) ^ βNeg⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
          (tsLamSum lamPos lamNeg * (-k))⁻¹, (lam * (-k))⁻¹] := by
  have hk_pos : 0 < -k := neg_pos.mpr hk
  have haPos : 0 < tsScalePos αPos βPos * T := mul_pos (tsScalePos_pos hαPos hβPos0 hβPos1) hT
  have haNeg : 0 < tsScaleNeg αNeg βNeg * T := mul_pos (tsScaleNeg_pos hαNeg hβNeg0 hβNeg1) hT
  have hubar : 0 < tsLamSum lamPos lamNeg := tsLamSum_pos hlamPos hlamNeg
  have hre : 0 < (c 0 + c 1) / 2 + c 2 + c 3 := ((isTsPricingContour_iff βPos βNeg c).mp hc).2.2
  rw [mellinBarnesIntegral_eq, multiVerticalIntegral_def, multiVerticalIntegral_def]
  congr 1; congr 1; funext y
  set s := mbContourPoint c y
  rw [tsPricing_ext_gammaProdRatio_eq s (by simpa [s, mbContourPoint_apply] using hre),
    tsPricing_integrand_eq_q haPos haNeg hubar hlam hk_pos s]
  ring

private lemma tsPricing_multiVerticalIntegral_eq_iterated
    {αPos βPos lamPos αNeg βNeg lamNeg T lam k : ℝ} {c : Fin 4 → ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hlam : 0 < lam) (hk : k < 0) (hc : IsTsPricingContour βPos βNeg c) :
    multiVerticalIntegral c (fun s : Fin 4 → ℂ ↦
        (gammaProdRatio (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
            (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) /
          ((s 0 + s 1) / 2 + s 2 + s 3)) *
        (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) *
        (lam : ℂ) ^ (-s 3) *
        ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s 0 / (βPos : ℂ)) *
        ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s 1 / (βNeg : ℂ)) *
        ((-k : ℝ) : ℂ) ^ (-(s 0 + s 1) / 2 - s 2 - s 3)) =
      Complex.verticalIntegral (c 0) fun s₀ : ℂ ↦
        Complex.verticalIntegral (c 1) fun s₁ : ℂ ↦
          Complex.verticalIntegral (c 2) fun s₂ : ℂ ↦
            Complex.verticalIntegral (c 3) fun s₃ : ℂ ↦
              (gammaProdRatio
                  (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU ![s₀, s₁, s₂, s₃])
                  (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) /
                ((s₀ + s₁) / 2 + s₂ + s₃)) *
              (tsLamSum lamPos lamNeg : ℂ) ^ ((s₀ + s₁) / 2 - s₂) *
              (lam : ℂ) ^ (-s₃) *
              ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s₀ / (βPos : ℂ)) *
              ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s₁ / (βNeg : ℂ)) *
              ((-k : ℝ) : ℂ) ^ (-(s₀ + s₁) / 2 - s₂ - s₃) := by
  have hk_pos : 0 < -k := neg_pos.mpr hk
  have haPos : 0 < tsScalePos αPos βPos * T := mul_pos (tsScalePos_pos hαPos hβPos0 hβPos1) hT
  have haNeg : 0 < tsScaleNeg αNeg βNeg * T := mul_pos (tsScaleNeg_pos hαNeg hβNeg0 hβNeg1) hT
  have hubar : 0 < tsLamSum lamPos lamNeg := tsLamSum_pos hlamPos hlamNeg
  let q : Fin 4 → ℝ :=
    ![(tsScalePos αPos βPos * T) ^ βPos⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
      (tsScaleNeg αNeg βNeg * T) ^ βNeg⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
      (tsLamSum lamPos lamNeg * (-k))⁻¹, (lam * (-k))⁻¹]
  have hq_pos : ∀ i : Fin 4, 0 < q i := fun i ↦ by fin_cases i <;> dsimp [q] <;> positivity
  rw [multiVerticalIntegral_fin_four c _ ?_]
  · refine Complex.verticalIntegral_congr fun y₀ ↦ Complex.verticalIntegral_congr fun y₁ ↦
      Complex.verticalIntegral_congr fun y₂ ↦ Complex.verticalIntegral_congr fun y₃ ↦ ?_
    have hv2 : vecPrefix 2 (by decide : 2 ≤ 4)
        ![(c 0 : ℂ) + y₀ * Complex.I, (c 1 : ℂ) + y₁ * Complex.I,
          (c 2 : ℂ) + y₂ * Complex.I, (c 3 : ℂ) + y₃ * Complex.I] =
        ![(c 0 : ℂ) + y₀ * Complex.I, (c 1 : ℂ) + y₁ * Complex.I] := by
      ext i; fin_cases i <;> simp [vecPrefix_apply]
    simp only [hv2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · refine (integrable_tsPricing_mb_fin4 hβPos0 hβPos1 hβNeg0 hβNeg1 hc hq_pos).congr
      (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [tsPricing_integrand_eq_q haPos haNeg hubar hlam hk_pos (mbContourPoint c y)]
    ring

/-- **Proposition 4.1** (`\label{prop:CN-Mellin-GTS}`, `\eqref{eq:CN-Mellin-GTS}`),
`multiVerticalIntegral` form: for a cash-or-nothing call with $k < 0$ and any admissible contour
`IsTsPricingContour βPos βNeg c`,
$$C_{\mathrm{CN}} = \frac{e^{(\gamma - r) T}}{\beta_+ \beta_-}
\int_{\bm{c} + \mathrm{i}\mathbb{R}^4}
\frac{\bm{\Gamma}^\pi[U \bm{s} + \bm{u} \mid
  D_{\mathrm{TS}} \bm{s}_{\le 2} + \bm{d}_{\mathrm{TS}}]}
{\frac{s_0 + s_1}{2} + s_2 + s_3} \underline{\lambda}^{(s_0+s_1)/2 - s_2} \lambda_+^{-s_3}
(a_+ T)^{s_0/\beta_+} (a_- T)^{s_1/\beta_-} (-k)^{-(s_0+s_1)/2 - s_2 - s_3}
\frac{\mathrm{d}\bm{s}}{(\mathrm{i}2\pi)^4}.$$ -/
theorem tsCNPrice_eq_multiVerticalIntegral {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    {c : Fin 4 → ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) (hc : IsTsPricingContour βPos βNeg c) :
    let k := logForwardMoneyness S₀ K r q ζ T
    (tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℂ) =
      (Complex.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) /
          (βPos * βNeg : ℂ)) *
        multiVerticalIntegral c fun s : Fin 4 → ℂ ↦
          (gammaProdRatio
              (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
              (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) /
            ((s 0 + s 1) / 2 + s 2 + s 3)) *
          (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) *
          (lamPos : ℂ) ^ (-s 3) *
          ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s 0 / (βPos : ℂ)) *
          ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s 1 / (βNeg : ℂ)) *
          ((-k : ℝ) : ℂ) ^ (-(s 0 + s 1) / 2 - s 2 - s 3) := by
  intro k
  have h1 := congrArg Complex.ofReal
    (tsCNPrice_eq_integral_Ioi (r := r) (q := q) (ζ := ζ) hS₀ hK hαPos hβPos0.le hβPos1 hlamPos
      hαNeg hβNeg0.le hβNeg1 hlamNeg hT)
  have h2 := integral_Ioi_exp_sub_mul_tsDensity_mellinBarnes hαPos hβPos0 hβPos1 hlamPos
    hαNeg hβNeg0 hβNeg1 hlamNeg hT hlamPos hk hc
  simp only [sub_self, zero_mul, Real.exp_zero, one_mul] at h2
  rw [Complex.ofReal_mul, show logForwardMoneyness S₀ K r q ζ T = k from rfl] at h1
  rw [h1, h2, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, ← mul_div_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Proposition 4.1** (`\label{prop:CN-Mellin-GTS}`, `\eqref{eq:CN-Mellin-GTS}`),
iterated `Complex.verticalIntegral` form. -/
theorem tsCNPrice_eq_mellinBarnes {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    {c : Fin 4 → ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) (hc : IsTsPricingContour βPos βNeg c) :
    let k := logForwardMoneyness S₀ K r q ζ T
    (tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℂ) =
      (Complex.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) /
          (βPos * βNeg : ℂ)) *
        Complex.verticalIntegral (c 0) fun s₀ : ℂ ↦
          Complex.verticalIntegral (c 1) fun s₁ : ℂ ↦
            Complex.verticalIntegral (c 2) fun s₂ : ℂ ↦
              Complex.verticalIntegral (c 3) fun s₃ : ℂ ↦
                (gammaProdRatio
                    (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU ![s₀, s₁, s₂, s₃])
                    (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) /
                  ((s₀ + s₁) / 2 + s₂ + s₃)) *
                (tsLamSum lamPos lamNeg : ℂ) ^ ((s₀ + s₁) / 2 - s₂) *
                (lamPos : ℂ) ^ (-s₃) *
                ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s₀ / (βPos : ℂ)) *
                ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s₁ / (βNeg : ℂ)) *
                ((-k : ℝ) : ℂ) ^ (-(s₀ + s₁) / 2 - s₂ - s₃) := by
  intro k
  rw [tsCNPrice_eq_multiVerticalIntegral hS₀ hK hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
      hlamNeg hT hk hc,
    tsPricing_multiVerticalIntegral_eq_iterated hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
      hlamNeg hT hlamPos hk hc]

/-- **Proposition 4.1** (`\label{prop:CN-Mellin-GTS}`, `\eqref{eq:CN-Mellin-GTS}`),
`mellinBarnesIntegral` form. -/
theorem tsCNPrice_eq_mellinBarnesIntegral {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    {c : Fin 4 → ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) (hc : IsTsPricingContour βPos βNeg c) :
    let k := logForwardMoneyness S₀ K r q ζ T
    (tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℂ) =
      (Complex.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) /
          (βPos * βNeg : ℂ)) *
        mellinBarnesIntegral (n := 4) (mu := 7) (md := 4) (lu := 4) (ld := 4) le_rfl le_rfl
          !![-1 / 2, -1 / 2, 1, 0; 1 / 2, 1 / 2, 1, 0; 1 / 2, -1 / 2, -1, 0;
            -βPos⁻¹, 0, 0, 0; 0, -βNeg⁻¹, 0, 0; 0, 0, 0, 1; 1 / 2, 1 / 2, 1, 1]
          ![0, 1, 0, 0, 0, 0, 0]
          !![1, 0, 0, 0; -1, 0, 0, 0; 0, -1, 0, 0; 1 / 2, 1 / 2, 1, 1]
          ![1, 0, 0, 1] c
          ![(tsScalePos αPos βPos * T) ^ βPos⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
            (tsScaleNeg αNeg βNeg * T) ^ βNeg⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
            (tsLamSum lamPos lamNeg * (-k))⁻¹, (lamPos * (-k))⁻¹] := by
  intro k
  rw [tsCNPrice_eq_multiVerticalIntegral hS₀ hK hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
      hlamNeg hT hk hc,
    tsPricing_multiVerticalIntegral_eq_mellinBarnesIntegral hαPos hβPos0 hβPos1 hlamPos
      hαNeg hβNeg0 hβNeg1 hlamNeg hT hlamPos hk hc]

/-- **Proposition 4.2** (`\label{prop:AN-Mellin-GTS}`, `\eqref{eq:AN-Mellin-GTS}`),
`multiVerticalIntegral` form: for an asset-or-nothing call with $\lambda_+ > 1$, $k < 0$, and any
admissible contour `IsTsPricingContour βPos βNeg c`,
$$C_{\mathrm{AN}} = \frac{K e^{k + (\gamma - r) T}}{\beta_+ \beta_-}
\int_{\bm{c} + \mathrm{i}\mathbb{R}^4}
\frac{\bm{\Gamma}^\pi[U \bm{s} + \bm{u} \mid
  D_{\mathrm{TS}} \bm{s}_{\le 2} + \bm{d}_{\mathrm{TS}}]}
{\frac{s_0 + s_1}{2} + s_2 + s_3} \underline{\lambda}^{(s_0+s_1)/2 - s_2} (\lambda_+ - 1)^{-s_3}
(a_+ T)^{s_0/\beta_+} (a_- T)^{s_1/\beta_-} (-k)^{-(s_0+s_1)/2 - s_2 - s_3}
\frac{\mathrm{d}\bm{s}}{(\mathrm{i}2\pi)^4}.$$ -/
theorem tsANPrice_eq_multiVerticalIntegral {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    {c : Fin 4 → ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) (hc : IsTsPricingContour βPos βNeg c) :
    let k := logForwardMoneyness S₀ K r q ζ T
    (tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℂ) =
      (K * Complex.exp (k + (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) /
          (βPos * βNeg : ℂ)) *
        multiVerticalIntegral c fun s : Fin 4 → ℂ ↦
          (gammaProdRatio
              (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU s)
              (affGammaArg tsDensityMatrixD tsDensityVecD (vecPrefix 2 (by decide : 2 ≤ 4) s)) /
            ((s 0 + s 1) / 2 + s 2 + s 3)) *
          (tsLamSum lamPos lamNeg : ℂ) ^ ((s 0 + s 1) / 2 - s 2) *
          ((lamPos - 1 : ℝ) : ℂ) ^ (-s 3) *
          ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s 0 / (βPos : ℂ)) *
          ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s 1 / (βNeg : ℂ)) *
          ((-k : ℝ) : ℂ) ^ (-(s 0 + s 1) / 2 - s 2 - s 3) := by
  intro k
  have h1 := congrArg Complex.ofReal
    (tsANPrice_eq_integral_Ioi (r := r) (q := q) (ζ := ζ) hS₀ hK hαPos hβPos0.le hβPos1
      hlamPos hαNeg hβNeg0.le hβNeg1 hlamNeg hT)
  have h2 := integral_Ioi_exp_sub_mul_tsDensity_mellinBarnes hαPos hβPos0 hβPos1
    (zero_lt_one.trans hlamPos) hαNeg hβNeg0 hβNeg1 hlamNeg hT (sub_pos.mpr hlamPos) hk hc
  simp only [sub_sub_cancel, one_mul] at h2
  rw [Complex.ofReal_mul, Complex.ofReal_mul,
    show logForwardMoneyness S₀ K r q ζ T = k from rfl] at h1
  rw [h1, h2, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, mul_assoc (K : ℂ), mul_div_assoc', ← Complex.exp_add, mul_div_assoc',
    show ((k - r * T : ℝ) : ℂ) + (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg : ℂ) * T =
      (k : ℂ) + ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg : ℂ) - r) * T by
        push_cast; ring]

/-- **Proposition 4.2** (`\label{prop:AN-Mellin-GTS}`, `\eqref{eq:AN-Mellin-GTS}`),
iterated `Complex.verticalIntegral` form. -/
theorem tsANPrice_eq_mellinBarnes {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    {c : Fin 4 → ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) (hc : IsTsPricingContour βPos βNeg c) :
    let k := logForwardMoneyness S₀ K r q ζ T
    (tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℂ) =
      (K * Complex.exp (k + (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) /
          (βPos * βNeg : ℂ)) *
        Complex.verticalIntegral (c 0) fun s₀ : ℂ ↦
          Complex.verticalIntegral (c 1) fun s₁ : ℂ ↦
            Complex.verticalIntegral (c 2) fun s₂ : ℂ ↦
              Complex.verticalIntegral (c 3) fun s₃ : ℂ ↦
                (gammaProdRatio
                    (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU ![s₀, s₁, s₂, s₃])
                    (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) /
                  ((s₀ + s₁) / 2 + s₂ + s₃)) *
                (tsLamSum lamPos lamNeg : ℂ) ^ ((s₀ + s₁) / 2 - s₂) *
                ((lamPos - 1 : ℝ) : ℂ) ^ (-s₃) *
                ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s₀ / (βPos : ℂ)) *
                ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s₁ / (βNeg : ℂ)) *
                ((-k : ℝ) : ℂ) ^ (-(s₀ + s₁) / 2 - s₂ - s₃) := by
  intro k
  rw [tsANPrice_eq_multiVerticalIntegral hS₀ hK hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
      hlamNeg hT hk hc,
    tsPricing_multiVerticalIntegral_eq_iterated hαPos hβPos0 hβPos1 (zero_lt_one.trans hlamPos)
      hαNeg hβNeg0 hβNeg1 hlamNeg hT (sub_pos.mpr hlamPos) hk hc]

/-- **Proposition 4.2** (`\label{prop:AN-Mellin-GTS}`, `\eqref{eq:AN-Mellin-GTS}`),
`mellinBarnesIntegral` form. -/
theorem tsANPrice_eq_mellinBarnesIntegral {S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℝ}
    {c : Fin 4 → ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hβPos0 : 0 < βPos)
    (hβPos1 : βPos < 1) (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q ζ T < 0) (hc : IsTsPricingContour βPos βNeg c) :
    let k := logForwardMoneyness S₀ K r q ζ T
    (tsANPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℂ) =
      (K * Complex.exp (k + (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) /
          (βPos * βNeg : ℂ)) *
        mellinBarnesIntegral (n := 4) (mu := 7) (md := 4) (lu := 4) (ld := 4) le_rfl le_rfl
          !![-1 / 2, -1 / 2, 1, 0; 1 / 2, 1 / 2, 1, 0; 1 / 2, -1 / 2, -1, 0;
            -βPos⁻¹, 0, 0, 0; 0, -βNeg⁻¹, 0, 0; 0, 0, 0, 1; 1 / 2, 1 / 2, 1, 1]
          ![0, 1, 0, 0, 0, 0, 0]
          !![1, 0, 0, 0; -1, 0, 0, 0; 0, -1, 0, 0; 1 / 2, 1 / 2, 1, 1]
          ![1, 0, 0, 1] c
          ![(tsScalePos αPos βPos * T) ^ βPos⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
            (tsScaleNeg αNeg βNeg * T) ^ βNeg⁻¹ * (tsLamSum lamPos lamNeg / (-k)) ^ (1 / 2 : ℝ),
            (tsLamSum lamPos lamNeg * (-k))⁻¹, ((lamPos - 1) * (-k))⁻¹] := by
  intro k
  rw [tsANPrice_eq_multiVerticalIntegral hS₀ hK hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
      hlamNeg hT hk hc,
    tsPricing_multiVerticalIntegral_eq_mellinBarnesIntegral hαPos hβPos0 hβPos1
      (zero_lt_one.trans hlamPos) hαNeg hβNeg0 hβNeg1 hlamNeg hT (sub_pos.mpr hlamPos) hk hc]

/-! ### Part 4: Discrepancy witnesses for `\eqref{eq:integral-x}` -/

/-- Direct counterexample refuting `\eqref{eq:integral-x}` (line 205 of
`sections/4_option_pricing_ts.tex`, `arXiv:2510.01211v1`), which prints positive exponent
$+(s_1 + s_2)/2 + s_3 + s_4$ instead of $-(s_1 + s_2)/2 - s_3 - s_4$: at $k = -2$ and
$\bm{s} = (-1/2, -1/4, -1/4, 13/8)^\top$ (so $z = (s_1+s_2)/2 + s_3 + s_4 = 1$), the integral
equals $1/2$ rather than $2$. -/
theorem integral_Ioi_cpow_eq_neg_sign_ne_source_typo :
    let k : ℝ := -2
    let s : Fin 4 → ℂ := ![-1 / 2, -1 / 4, -1 / 4, 13 / 8]
    let z : ℂ := (s 0 + s 1) / 2 + s 2 + s 3
    (∫ x in Set.Ioi (-k), (x : ℂ) ^ (-1 - z)) = ((-k : ℝ) : ℂ) ^ (-z) / z ∧
      (∫ x in Set.Ioi (-k), (x : ℂ) ^ (-1 - z)) ≠ ((-k : ℝ) : ℂ) ^ z / z := by
  intro k s z
  have hz : z = 1 := by dsimp [z, s]; norm_num
  have hint : (∫ x in Set.Ioi (-k), (x : ℂ) ^ (-1 - z)) = ((-k : ℝ) : ℂ) ^ (-z) / z := by
    rw [hz, show (-1 - (1 : ℂ)) = -2 by norm_num,
      integral_Ioi_cpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < -k)]
    norm_num
  refine ⟨hint, ?_⟩
  rw [hint, hz]
  norm_num [k, Complex.cpow_neg_one, Complex.cpow_one]

private lemma gamma_neg_one_half_eq : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.sqrt Real.pi := by
  have hrec := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hrec; linarith

private lemma odd_factorial_mul_abs_Gamma_ge (j : ℕ) :
    2 * Real.sqrt Real.pi ≤
      (((2 * j + 1).factorial : ℝ) * |Real.Gamma (-(((2 * j + 1 : ℕ) : ℝ) * (1 / 2)))|) := by
  induction j with
  | zero =>
    rw [show -(((2 * 0 + 1 : ℕ) : ℝ) * (1 / 2)) = -1 / 2 by norm_num, gamma_neg_one_half_eq]
    simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  | succ j ih =>
    let r : ℝ := -(((2 * (j + 1) + 1 : ℕ) : ℝ) * (1 / 2))
    have hr0 : r ≠ 0 := by dsimp [r]; exact neg_ne_zero.mpr (by positivity)
    have hrec := Real.Gamma_add_one hr0
    have hr1 : r + 1 = -(((2 * j + 1 : ℕ) : ℝ) * (1 / 2)) := by dsimp [r]; push_cast; ring
    have hrec_abs : |Real.Gamma (r + 1)| = (j + 3 / 2 : ℝ) * |Real.Gamma r| := by
      rw [hrec, abs_mul, show |r| = (j + 3 / 2 : ℝ) by
        dsimp [r]; push_cast; rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) j])]; ring]
    have hfac : ((2 * (j + 1) + 1).factorial : ℝ) =
        (2 * j + 3 : ℝ) * (2 * j + 2 : ℝ) * ((2 * j + 1).factorial : ℝ) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]; push_cast; ring
    have hstep : (((2 * (j + 1) + 1).factorial : ℝ) * |Real.Gamma r|) =
        2 * (2 * j + 2 : ℝ) *
          (((2 * j + 1).factorial : ℝ) * |Real.Gamma (-(((2 * j + 1 : ℕ) : ℝ) * (1 / 2)))|) := by
      rw [← hr1, hrec_abs, hfac, show (2 * j + 3 : ℝ) = 2 * (j + 3 / 2 : ℝ) by ring]; ring
    rw [show -(((2 * (j + 1) + 1 : ℕ) : ℝ) * (1 / 2)) = r from rfl, hstep]
    have h4 : (4 : ℝ) ≤ 2 * (2 * j + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [Real.sqrt_nonneg Real.pi]

private lemma tsPlusDensity_small_alpha_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < tsPlusDensity (1 / 100) (1 / 2) 2 x := by
  obtain ⟨hp0, hb0, hb1, hl0⟩ :
      (0 : ℝ) < 1 / 100 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 2 := by norm_num
  have hx0 : 0 < x := by linarith
  have hts := tsPlusDensity_eq_tsum hp0 hb0 hb1 hl0 hx0
  set a : ℝ := tsOneSidedScale (1 / 100) (1 / 2)
  have ha_eq : a = Real.sqrt Real.pi / 50 := by
    dsimp [a]; rw [tsOneSidedScale_def, show -(1 / 2 : ℝ) = -1 / 2 by norm_num,
      gamma_neg_one_half_eq]; ring
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_lt : Real.sqrt Real.pi < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have ha_lt : a < 1 / 25 := by rw [ha_eq]; linarith
  let term : ℕ → ℝ := fun k ↦
    (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * (1 / 2)) - 1) /
      (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * (1 / 2))))
  have hsum : Summable term := (hasSum_tsPlusDensity_series hp0 hb0 hb1 hl0 hx0).summable
  have hterm0 : term 0 = (a / (2 * Real.sqrt Real.pi)) * x ^ (-(3 / 2 : ℝ)) := by
    dsimp [term]
    simp only [pow_one, Nat.cast_one, one_mul, show -(1 / 2 : ℝ) = -1 / 2 by norm_num,
      gamma_neg_one_half_eq]
    rw [show -1 / 2 - 1 = -(3 / 2 : ℝ) by norm_num]; field_simp [hsqrt_pos.ne']
  have hbound : ∀ m : ℕ, ‖term (m + 1)‖ ≤
      (a ^ 2 * x ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt Real.pi)) * a ^ m := fun m ↦ by
    dsimp only [term]
    have hx_pow : x ^ (-(((m + 1 + 1 : ℕ) : ℝ) * (1 / 2)) - 1) ≤ x ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
    rcases Nat.even_or_odd (m + 2) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj' : ((m + 1 + 1 : ℕ) : ℝ) = 2 * (j : ℝ) := by
        exact_mod_cast (by omega : m + 1 + 1 = 2 * j)
      rw [show -(((m + 1 + 1 : ℕ) : ℝ) * (1 / 2)) = -((j : ℕ) : ℝ) by rw [hj']; ring,
        Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero, norm_zero]; positivity
    · have hG_ge := odd_factorial_mul_abs_Gamma_ge j
      rw [← show m + 1 + 1 = 2 * j + 1 by omega] at hG_ge
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos ha_pos,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc a ^ (m + 1 + 1) * x ^ (-(((m + 1 + 1 : ℕ) : ℝ) * (1 / 2)) - 1) /
            (((m + 1 + 1).factorial : ℝ) * |Real.Gamma (-(((m + 1 + 1 : ℕ) : ℝ) * (1 / 2)))|)
          ≤ a ^ (m + 1 + 1) * x ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt Real.pi) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hx_pow (by positivity)) (by positivity) hG_ge
        _ = (a ^ 2 * x ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt Real.pi)) * a ^ m := by
            rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring
  have hgeom : Summable (fun m : ℕ ↦
      (a ^ 2 * x ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt Real.pi)) * a ^ m) :=
    (summable_geometric_of_lt_one ha_pos.le (by linarith)).mul_left _
  have htail_norm : ‖∑' m : ℕ, term (m + 1)‖ ≤
      (a ^ 2 * x ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt Real.pi)) * (1 - a)⁻¹ :=
    (norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective 1)).norm).trans
      ((Summable.tsum_le_tsum hbound (hsum.comp_injective (add_left_injective 1)).norm
        hgeom).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one ha_pos.le (by linarith)]))
  have htail_lt : |∑' m : ℕ, term (m + 1)| < term 0 := by
    rw [← Real.norm_eq_abs]; refine htail_norm.trans_lt ?_; rw [hterm0]
    rw [show a ^ 2 * x ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt Real.pi) * (1 - a)⁻¹ =
      (a / (2 * Real.sqrt Real.pi) * x ^ (-(3 / 2 : ℝ))) * (a * (1 - a)⁻¹) by ring]
    conv_rhs => rw [← mul_one (a / (2 * Real.sqrt Real.pi) * x ^ (-(3 / 2 : ℝ)))]
    exact mul_lt_mul_of_pos_left
      (by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith) (by positivity)
  rw [hts]
  exact mul_pos (Real.exp_pos _) (by
    rw [hsum.tsum_eq_zero_add]; linarith [neg_abs_le (∑' m : ℕ, term (m + 1))])

/-- Concrete market-parameter counterexample showing that substituting the positive exponent
`+(s₀ + s₁)/2 + s₂ + s₃` from `\eqref{eq:integral-x}` (line 205 of
`sections/4_option_pricing_ts.tex`, `arXiv:2510.01211v1`) into Proposition 4.1 (`(4.7)`)
disagrees with `tsCNPrice`: at $k = -2$, the wrong positive-exponent integral evaluates to the
strictly larger price at $k' = -1/2$. -/
theorem tsCNPrice_mellinBarnes_ne_source_positive_exp :
    let αPos : ℝ := 1 / 100
    let βPos : ℝ := 1 / 2
    let lamPos : ℝ := 2
    let αNeg : ℝ := 1 / 100
    let βNeg : ℝ := 1 / 2
    let lamNeg : ℝ := 2
    let ζ : ℝ := tsCompensator αPos βPos lamPos αNeg βNeg lamNeg
    let S₀ : ℝ := Real.exp (-2 - ζ)
    let K : ℝ := 1
    let r : ℝ := 0
    let q : ℝ := 0
    let T : ℝ := 1
    let c : Fin 4 → ℝ := ![-1 / 2, -1 / 4, -1 / 4, 1]
    let k : ℝ := logForwardMoneyness S₀ K r q ζ T
    (tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T : ℂ) ≠
      (Complex.exp ((tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r) * T) /
          (βPos * βNeg : ℂ)) *
        Complex.verticalIntegral (c 0) fun s₀ : ℂ ↦ Complex.verticalIntegral (c 1) fun s₁ : ℂ ↦
          Complex.verticalIntegral (c 2) fun s₂ : ℂ ↦ Complex.verticalIntegral (c 3) fun s₃ : ℂ ↦
            (gammaProdRatio
                (affGammaArg (tsPricingMatrixU βPos βNeg) tsPricingVecU ![s₀, s₁, s₂, s₃])
                (affGammaArg tsDensityMatrixD tsDensityVecD ![s₀, s₁]) /
              ((s₀ + s₁) / 2 + s₂ + s₃)) *
            (tsLamSum lamPos lamNeg : ℂ) ^ ((s₀ + s₁) / 2 - s₂) * (lamPos : ℂ) ^ (-s₃) *
            ((tsScalePos αPos βPos * T : ℝ) : ℂ) ^ (s₀ / (βPos : ℂ)) *
            ((tsScaleNeg αNeg βNeg * T : ℝ) : ℂ) ^ (s₁ / (βNeg : ℂ)) *
            ((-k : ℝ) : ℂ) ^ ((s₀ + s₁) / 2 + s₂ + s₃) := by
  intro αPos βPos lamPos αNeg βNeg lamNeg ζ S₀ K r q T c k heq
  let S₀' : ℝ := Real.exp (-1 / 2 - ζ)
  obtain ⟨ha0, hb0, hb1, hl0⟩ :
      (0 : ℝ) < αPos ∧ (0 : ℝ) < βPos ∧ βPos < 1 ∧ (0 : ℝ) < lamPos := by norm_num
  have hk_eq : logForwardMoneyness S₀ K r q ζ T = -2 := by
    dsimp [S₀, K, r, q, T]; rw [logForwardMoneyness_def, div_one, Real.log_exp]; ring
  have hk'_eq : logForwardMoneyness S₀' K r q ζ T = -1 / 2 := by
    dsimp [S₀', K, r, q, T]; rw [logForwardMoneyness_def, div_one, Real.log_exp]; ring
  have htrue' := tsCNPrice_eq_mellinBarnes (S₀ := S₀') (K := K) (r := r) (q := q) (ζ := ζ)
    (αPos := αPos) (βPos := βPos) (lamPos := lamPos) (αNeg := αNeg) (βNeg := βNeg)
    (lamNeg := lamNeg) (T := T) (c := c) (Real.exp_pos _) (by norm_num) ha0 hb0 hb1 hl0
    ha0 hb0 hb1 hl0 (by norm_num) (hk'_eq ▸ by norm_num) (isTsPricingContour_canonical hb0 hb0)
  have hcongr_k : ∀ s₀ s₁ s₂ s₃ : ℂ,
      ((-k : ℝ) : ℂ) ^ ((s₀ + s₁) / 2 + s₂ + s₃) =
        ((-logForwardMoneyness S₀' K r q ζ T : ℝ) : ℂ) ^ (-(s₀ + s₁) / 2 - s₂ - s₃) := by
    intro s₀ s₁ s₂ s₃; dsimp only [k]
    rw [hk_eq, hk'_eq, show -(-2 : ℝ) = 2 by norm_num, show -(-1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ofReal_inv_cpow (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  simp_rw [hcongr_k] at heq; rw [← htrue'] at heq
  have hprice_eq : tsCNPrice S₀ K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T =
      tsCNPrice S₀' K r q ζ αPos βPos lamPos αNeg βNeg lamNeg T :=
    Complex.ofReal_injective heq
  have hI₁ := tsCNPrice_eq_integral_Ioi (r := r) (q := q) (ζ := ζ) (Real.exp_pos _)
    (by norm_num : (0 : ℝ) < K) ha0 hb0.le hb1 hl0 ha0 hb0.le hb1 hl0 (by norm_num : (0 : ℝ) < T)
    (S₀ := S₀)
  have hI₂ := tsCNPrice_eq_integral_Ioi (r := r) (q := q) (ζ := ζ) (Real.exp_pos _)
    (by norm_num : (0 : ℝ) < K) ha0 hb0.le hb1 hl0 ha0 hb0.le hb1 hl0 (by norm_num : (0 : ℝ) < T)
    (S₀ := S₀')
  rw [hk_eq] at hI₁; rw [hk'_eq] at hI₂
  dsimp only [r, T] at hI₁ hI₂
  norm_num [mul_one] at hI₁ hI₂
  let f : ℝ → ℝ := tsDensity αPos βPos lamPos αNeg βNeg lamNeg
  have hf_nn : ∀ x, 0 ≤ f x := tsDensity_nonneg ha0 hb0.le hb1 hl0 ha0 hb0.le hb1 hl0
  have hf_int : Integrable f := integrable_tsDensity ha0 hb0.le hb1 hl0 ha0 hb0.le hb1 hl0
  have hf_cont : Continuous f := continuous_tsDensity ha0 hb0 hb1 hl0 ha0 hb0 hb1 hl0
  have hf1_pos : 0 < f 1 := by
    rw [show f 1 = ∫ y in Set.Ioi (0 : ℝ),
        tsPlusDensity αPos βPos lamPos (1 + y) * tsPlusDensity αPos βPos lamPos y from
      tsDensity_eq_integral_Ioi ha0 hb0.le hb1 hl0 ha0 hb0.le hb1 hl0 1]
    have hg_cont : Continuous (fun y : ℝ ↦
        tsPlusDensity αPos βPos lamPos (1 + y) * tsPlusDensity αPos βPos lamPos y) :=
      ((continuous_tsPlusDensity ha0 hb0 hb1 hl0).comp (continuous_const.add continuous_id)).mul
        (continuous_tsPlusDensity ha0 hb0 hb1 hl0)
    have hnn : ∀ z, 0 ≤ tsPlusDensity αPos βPos lamPos z := tsPlusDensity_nonneg ha0 hb0.le hb1 hl0
    have hg_int : IntegrableOn (fun y : ℝ ↦ tsPlusDensity αPos βPos lamPos (1 + y) *
        tsPlusDensity αPos βPos lamPos y) (Set.Ioi 0) := by
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : ℝ, tsPlusDensity αPos βPos lamPos z ≤ M := by
        refine ⟨(2 * Real.pi)⁻¹ * ∫ t, ‖charFun (tsPlusMeasure αPos βPos lamPos) t‖,
          fun z ↦ ?_⟩
        rw [tsPlusDensity_of_ne_zero hb0.ne']; exact Measure.charFunDensity_le _ z
      refine ((integrable_tsPlusDensity ha0 hb0.le hb1 hl0).const_mul M).integrableOn.mono'
        hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hnn _) (hnn _))]
      exact mul_le_mul_of_nonneg_right (hM _) (hnn _)
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun y ↦ mul_nonneg (hnn _) (hnn _)) hg_int).mpr ?_
    have hg1 : 0 < tsPlusDensity αPos βPos lamPos (1 + 1) * tsPlusDensity αPos βPos lamPos 1 :=
      mul_pos (tsPlusDensity_small_alpha_pos (by norm_num))
        (tsPlusDensity_small_alpha_pos (by norm_num))
    exact ((isOpen_Ioi.inter (hg_cont.isOpen_preimage (Set.Ioi 0) isOpen_Ioi)).measure_pos
      volume ⟨1, by norm_num, hg1⟩).trans_le (measure_mono fun y ⟨hy0, hy_pos⟩ ↦
        ⟨ne_of_gt hy_pos, hy0⟩)
  have hmid_pos : 0 < ∫ x in Set.Ioo (1 / 2 : ℝ) 2, f x :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hf_nn) hf_int.integrableOn).mpr
      (((isOpen_Ioo.inter (hf_cont.isOpen_preimage (Set.Ioi 0) isOpen_Ioi)).measure_pos
        volume ⟨1, ⟨by norm_num, by norm_num⟩, hf1_pos⟩).trans_le
        (measure_mono fun x ⟨hx0, hx_pos⟩ ↦ ⟨ne_of_gt hx_pos, hx0⟩))
  have hstrict : ∫ x in Set.Ioi (2 : ℝ), f x < ∫ x in Set.Ioi (1 / 2 : ℝ), f x := by
    have hunion : (∫ x in Set.Ioo (1 / 2 : ℝ) 2 ∪ Set.Ioi 2, f x) =
        (∫ x in Set.Ioo (1 / 2 : ℝ) 2, f x) + (∫ x in Set.Ioi (2 : ℝ), f x) :=
      setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [Set.mem_Ioo, Set.mem_Ioi] at hx1 hx2; linarith)
        measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn
    have hmono : ∫ x in Set.Ioo (1 / 2 : ℝ) 2 ∪ Set.Ioi 2, f x ≤
        ∫ x in Set.Ioi (1 / 2 : ℝ), f x :=
      setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn)
        (Filter.Eventually.of_forall (Set.union_subset
          (fun _ hx ↦ hx.1) (fun _ hx ↦ lt_trans (by norm_num) hx)))
    linarith
  have h_eq' : ∫ x in Set.Ioi (2 : ℝ), f x = ∫ x in Set.Ioi (1 / 2 : ℝ), f x :=
    hI₁.symm.trans (hprice_eq.trans hI₂)
  linarith

end Papers.arxiv_2510_01211
