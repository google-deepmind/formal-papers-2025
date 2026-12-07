module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Paul G. Beckman,
   "Fast nonparametric spectral density estimation from irregularly sampled data",
   arXiv:2503.00492 (v3), https://arxiv.org/abs/2503.00492v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00492.Defs
public import PaperLib.Analysis.Fourier.KaiserBessel.Window
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Kaiser Window Fourier Pair and GPSS Sinc Kernel Quadratic Forms

This module formalizes the closed-form Kaiser window Fourier transform pair (`\eqref{eq:kaiser}`)
and the generalized prolate sinc-kernel matrix positivity and monotonicity properties
(`\eqref{eq:GPSS-optimization}`–`\eqref{eq:GEP-matrices}`) from Section 2.3 of Geoga and Beckman
(`arXiv:2503.00492v3`):

- Exact Fourier transform of the Kaiser window on `[-1/2, 1/2]` via
  `PaperLib.Analysis.KaiserBessel.Window`, both uniformly in `Real.sincSq` and in the
  piecewise `sinh` / `sinc` form with argument `π * ω` (not `2 * π * ω`).
- Existence of an $L^2([-1/2, 1/2])$-normalized constant $c_0 > 0$ for every shape parameter
  $\beta$, and explicit counterexamples refuting the literal `2 * π * ω` argument written in
  `\eqref{eq:kaiser}` (both at $\beta = 0, \omega = 1/2$ and for $L^2$-normalized $\beta = 1$).
- Exact quadratic-form identity, positive semidefiniteness (`sincKernelMatrix_posSemidef`),
  spectral-band monotonicity (`sincKernelMatrix_quadForm_mono`), and a counterexample to the
  missing exponent `2` on the $L^2$ norm in `main.tex:1222-1225`.

## Source correspondence

- `main.tex` (`arXiv:2503.00492v3`):
  - Section 2.3: `\label{eq:kaiser}`, and `main.tex:1222-1225`.
- See `README.md#formalization-notes` for the discrepancies in `\eqref{eq:kaiser}`
  and `main.tex:1222-1225`.
-/

public section

namespace Papers.arxiv_2503_00492

open scoped Matrix
open MeasureTheory Complex PaperLib

/-! ### Kaiser Window and Exact Fourier Transform (`\eqref{eq:kaiser}`) -/

/-- The Kaiser window supported on `[-1/2, 1/2]` with amplitude $c_0$ and shape parameter $\beta$:
$g(x) = \mathbf{1}_{[-1/2, 1/2]}(x)\,c_0 I_0\bigl(\beta\sqrt{1 - (2x)^2}\bigr)$. -/
noncomputable def kaiserWindow (c₀ β x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (fun t ↦ c₀ * Real.besselI 0 (β * Real.sqrt (1 - (2 * t) ^ 2))) x

/-- Definitional formula for `kaiserWindow`. -/
theorem kaiserWindow_def (c₀ β x : ℝ) :
    kaiserWindow c₀ β x =
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2))
        (fun t ↦ c₀ * Real.besselI 0 (β * Real.sqrt (1 - (2 * t) ^ 2))) x := by rfl

/-- Evaluation of `kaiserWindow` inside `[-1/2, 1/2]`. -/
theorem kaiserWindow_of_mem {c₀ β x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    kaiserWindow c₀ β x = c₀ * Real.besselI 0 (β * Real.sqrt (1 - (2 * x) ^ 2)) := by
  rw [kaiserWindow_def, Set.indicator_of_mem hx]

/-- Evaluation of `kaiserWindow` outside `[-1/2, 1/2]`. -/
theorem kaiserWindow_of_notMem {c₀ β x : ℝ} (hx : x ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    kaiserWindow c₀ β x = 0 := by
  rw [kaiserWindow_def, Set.indicator_of_notMem hx]

/-- Continuity of the uncropped Kaiser kernel `c₀ * I_0(β * √(1 - (2 * x)^2))` on `ℝ`. -/
theorem continuous_kaiserKernel (c₀ β : ℝ) :
    Continuous (fun x : ℝ ↦ c₀ * Real.besselI 0 (β * Real.sqrt (1 - (2 * x) ^ 2))) := by
  have h1 : Continuous (fun x : ℝ ↦ 1 - (2 * x) ^ 2) := by fun_prop
  have h2 : Continuous (fun x : ℝ ↦ β * Real.sqrt (1 - (2 * x) ^ 2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp h1)
  have hbes : Continuous (Real.besselI (0 : ℝ)) := by
    simpa only [Nat.cast_zero] using Real.continuous_besselI_natCast 0
  exact continuous_const.mul (hbes.comp h2)

/-- Integrability of `kaiserWindow` on `[-1/2, 1/2]`. -/
theorem integrableOn_kaiserWindow (c₀ β : ℝ) :
    IntegrableOn (kaiserWindow c₀ β) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  refine ((continuous_kaiserKernel c₀ β).integrableOn_Icc).congr_fun ?_ measurableSet_Icc
  intro x hx; exact (kaiserWindow_of_mem hx).symm

/-- For every shape parameter $\beta \in \mathbb{R}$, there exists $c_0 > 0$ normalizing
`kaiserWindow c₀ β` to unit $L^2([-1/2, 1/2])$ norm. -/
theorem kaiserWindow_exists_l2_normalized (β : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), |kaiserWindow c₀ β x| ^ 2 = 1 := by
  let f : ℝ → ℝ := fun x ↦ Real.besselI 0 (β * Real.sqrt (1 - (2 * x) ^ 2))
  let I : ℝ := ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), f x ^ 2
  have hf_cont : Continuous f := by
    simpa only [f, one_mul] using continuous_kaiserKernel 1 β
  have hf_sq_int : IntegrableOn (fun x : ℝ ↦ f x ^ 2) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (hf_cont.pow 2).integrableOn_Icc
  have hI_ge : 1 ≤ I := by
    calc (1 : ℝ) = ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; norm_num
      _ ≤ I := setIntegral_mono_on continuousOn_const.integrableOn_Icc hf_sq_int
          measurableSet_Icc fun x _ ↦ by
            have hb := Real.one_le_besselI_zero_left (β * Real.sqrt (1 - (2 * x) ^ 2))
            change 1 ≤ f x ^ 2; nlinarith
  have hI_pos : 0 < I := lt_of_lt_of_le zero_lt_one hI_ge
  let c₀ : ℝ := (Real.sqrt I)⁻¹
  refine ⟨c₀, inv_pos.mpr (Real.sqrt_pos.mpr hI_pos), ?_⟩
  have heq : Set.EqOn (fun x : ℝ ↦ |kaiserWindow c₀ β x| ^ 2)
      (fun x : ℝ ↦ c₀ ^ 2 * f x ^ 2) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := fun x hx ↦ by
    dsimp; rw [kaiserWindow_of_mem hx, sq_abs, mul_pow]
  rw [setIntegral_congr_fun measurableSet_Icc heq, integral_const_mul]
  change c₀ ^ 2 * I = 1
  dsimp only [c₀]
  rw [inv_pow, Real.sq_sqrt hI_pos.le, inv_mul_cancel₀ hI_pos.ne']

/-- Exact Fourier transform of `kaiserWindow c₀ β` on `[-1/2, 1/2]`:
`windowFourier (fun x ↦ (kaiserWindow c₀ β x : ℂ)) (-1/2) (1/2) ω` equals
`c₀ * sincSq ((π * ω)^2 - β^2)`. -/
theorem windowFourier_kaiserWindow (c₀ β ω : ℝ) :
    windowFourier (fun x ↦ (kaiserWindow c₀ β x : ℂ)) (-1 / 2) (1 / 2) ω =
      (c₀ * Real.sincSq ((Real.pi * ω) ^ 2 - β ^ 2) : ℂ) := by
  rw [windowFourier_eq_intervalIntegral (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hcongr :
      ∫ x in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) *
          (kaiserWindow c₀ β x : ℂ) =
      (c₀ : ℂ) * ∫ x in (-1 / 2 : ℝ)..(1 / 2),
        (Real.besselI 0 (β * Real.sqrt (1 - (2 * x) ^ 2)) : ℂ) *
          Complex.exp (Complex.I * ((-Real.pi * ω : ℝ) : ℂ) * ((2 * x : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx_mem : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
      exact hx
    rw [kaiserWindow_of_mem hx_mem]
    push_cast
    have hexp : (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x : ℂ)) =
        Complex.I * (-(Real.pi : ℂ) * (ω : ℂ)) * (2 * (x : ℂ)) := by ring
    rw [hexp]; ring
  rw [hcongr]
  let g : ℝ → ℂ := fun u ↦ (Real.besselI 0 (β * Real.sqrt (1 - u ^ 2)) : ℂ) *
    Complex.exp (Complex.I * ((-Real.pi * ω : ℝ) : ℂ) * (u : ℂ))
  have hscale := intervalIntegral.integral_comp_mul_left g (by norm_num : (2 : ℝ) ≠ 0)
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
  have hsub :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), g (2 * x)) =
        (2⁻¹ : ℂ) * ∫ u in (-1 : ℝ)..1, g u := by
    rw [show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] at hscale
    exact hscale
  change (c₀ : ℂ) * (∫ x in (-1 / 2 : ℝ)..(1 / 2), g (2 * x)) = _
  rw [hsub]
  have hbes := Real.integral_besselI_zero_sqrt_one_sub_sq_cexp β (-Real.pi * ω)
  have heq_bes :
      (∫ u in (-1 : ℝ)..1, g u) =
        ∫ u in (-1 : ℝ)..1,
          (Real.besselI 0 (β * Real.sqrt (1 - u ^ 2)) : ℂ) *
            Complex.exp (Complex.I * ((-Real.pi * ω : ℝ) : ℂ) * (u : ℂ)) := rfl
  rw [heq_bes, hbes]
  have hsq : (-Real.pi * ω) ^ 2 - β ^ 2 = (Real.pi * ω) ^ 2 - β ^ 2 := by ring
  rw [hsq]
  ring

/-- Repaired piecewise formula for the Kaiser window Fourier transform pair:
using `π * ω` (not `2 * π * ω`) for `0 ≤ β`, the integral equals
`c₀ * sinh(√(β² - (π ω)²)) / √(β² - (π ω)²)` when `|π ω| < β`, and
`c₀ * sinc(√((π ω)² - β²))` when `β ≤ |π ω|`. -/
theorem windowFourier_kaiserWindow_cases (c₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    windowFourier (fun x ↦ (kaiserWindow c₀ β x : ℂ)) (-1 / 2) (1 / 2) ω =
      if |Real.pi * ω| < β then
        ((c₀ * Real.sinh (Real.sqrt (β ^ 2 - (Real.pi * ω) ^ 2)) /
          Real.sqrt (β ^ 2 - (Real.pi * ω) ^ 2) : ℝ) : ℂ)
      else
        ((c₀ * Real.sinc (Real.sqrt ((Real.pi * ω) ^ 2 - β ^ 2)) : ℝ) : ℂ) := by
  rw [windowFourier_kaiserWindow]
  split_ifs with hlt
  · have hdiff : 0 < β ^ 2 - (Real.pi * ω) ^ 2 := by
      have : (Real.pi * ω) ^ 2 < β ^ 2 := by
        rw [← sq_abs (Real.pi * ω), ← sq_abs β, abs_of_nonneg hβ]
        exact sq_lt_sq' (by linarith [abs_nonneg (Real.pi * ω)]) hlt
      linarith
    let y : ℝ := Real.sqrt (β ^ 2 - (Real.pi * ω) ^ 2)
    have hy : y ≠ 0 := (Real.sqrt_pos.mpr hdiff).ne'
    have harg : (Real.pi * ω) ^ 2 - β ^ 2 = -y ^ 2 := by
      dsimp only [y]; rw [Real.sq_sqrt hdiff.le]; ring
    rw [harg, Real.sincSq_neg_sq hy, mul_div_assoc]
    dsimp only [y]; push_cast; rfl
  · have hge : β ≤ |Real.pi * ω| := not_lt.mp hlt
    have hdiff : 0 ≤ (Real.pi * ω) ^ 2 - β ^ 2 := by
      have : β ^ 2 ≤ (Real.pi * ω) ^ 2 := by
        rw [← sq_abs (Real.pi * ω), ← sq_abs β, abs_of_nonneg hβ]
        exact pow_le_pow_left₀ hβ hge 2
      linarith
    rw [Real.sincSq_of_nonneg hdiff]
    push_cast; rfl

/-- Counterexample refuting the literal `2 * π * ω` argument in the published Kaiser transform
formula, both at `β = 0, ω = 1/2` (where the exact transform is `2 * c₀ / π ≠ 0` vs `0`) and for
the $L^2$-normalized window at `β = 1 > 0` (`ω = √(π² + 1) / (2π)`). -/
theorem kaiserWindow_paper_formula_false :
    (∀ c₀ : ℝ, c₀ ≠ 0 →
      let ω : ℝ := 1 / 2
      let paperRHS : ℝ :=
        if |2 * Real.pi * ω| < 0 then
          c₀ * Real.sinh (Real.sqrt (0 ^ 2 - (2 * Real.pi * ω) ^ 2)) /
            Real.sqrt (0 ^ 2 - (2 * Real.pi * ω) ^ 2)
        else c₀ * Real.sinc (Real.sqrt ((2 * Real.pi * ω) ^ 2 - 0 ^ 2))
      paperRHS = 0 ∧
        windowFourier (fun x ↦ (kaiserWindow c₀ 0 x : ℂ)) (-1 / 2) (1 / 2) ω =
          ((2 * c₀ / Real.pi : ℝ) : ℂ) ∧
        windowFourier (fun x ↦ (kaiserWindow c₀ 0 x : ℂ)) (-1 / 2) (1 / 2) ω ≠
          (paperRHS : ℂ)) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧
      (∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), |kaiserWindow c₀ 1 x| ^ 2 = 1) ∧
      let β : ℝ := 1
      let ω : ℝ := Real.sqrt (Real.pi ^ 2 + 1) / (2 * Real.pi)
      let paperRHS : ℝ :=
        if |2 * Real.pi * ω| < β then
          c₀ * Real.sinh (Real.sqrt (β ^ 2 - (2 * Real.pi * ω) ^ 2)) /
            Real.sqrt (β ^ 2 - (2 * Real.pi * ω) ^ 2)
        else c₀ * Real.sinc (Real.sqrt ((2 * Real.pi * ω) ^ 2 - β ^ 2))
      paperRHS = 0 ∧
        (windowFourier (fun x ↦ (kaiserWindow c₀ β x : ℂ)) (-1 / 2) (1 / 2) ω).re > 0 ∧
        windowFourier (fun x ↦ (kaiserWindow c₀ β x : ℂ)) (-1 / 2) (1 / 2) ω ≠
          (paperRHS : ℂ)) := by
  refine ⟨fun c₀ hc₀ ↦ ?_, ?_⟩
  · dsimp only
    have hnot : ¬ |2 * Real.pi * (1 / 2 : ℝ)| < 0 := not_lt.mpr (abs_nonneg _)
    have hp : (if |2 * Real.pi * (1 / 2 : ℝ)| < 0 then
        c₀ * Real.sinh (Real.sqrt (0 ^ 2 - (2 * Real.pi * (1 / 2 : ℝ)) ^ 2)) /
          Real.sqrt (0 ^ 2 - (2 * Real.pi * (1 / 2 : ℝ)) ^ 2)
        else c₀ * Real.sinc (Real.sqrt ((2 * Real.pi * (1 / 2 : ℝ)) ^ 2 - 0 ^ 2))) = 0 := by
      rw [ite_eq_right hnot, show (2 * Real.pi * (1 / 2 : ℝ)) ^ 2 - (0 : ℝ) ^ 2 = Real.pi ^ 2 by
        ring, Real.sqrt_sq Real.pi_pos.le, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi,
        zero_div, mul_zero]
    have hexact : windowFourier (fun x ↦ (kaiserWindow c₀ 0 x : ℂ)) (-1 / 2) (1 / 2) (1 / 2) =
        ((2 * c₀ / Real.pi : ℝ) : ℂ) := by
      rw [windowFourier_kaiserWindow_cases c₀ le_rfl (1 / 2),
        ite_eq_right (not_lt.mpr (abs_nonneg _)),
        show (Real.pi * (1 / 2 : ℝ)) ^ 2 - (0 : ℝ) ^ 2 = (Real.pi / 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity), Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
      congr 1; field_simp [Real.pi_ne_zero]
    refine ⟨hp, hexact, ?_⟩
    rw [hp, hexact, Complex.ofReal_zero, ne_eq, Complex.ofReal_eq_zero]
    exact div_ne_zero (mul_ne_zero two_ne_zero hc₀) Real.pi_ne_zero
  · obtain ⟨c₀, hc₀_pos, hc₀_norm⟩ := kaiserWindow_exists_l2_normalized 1
    refine ⟨c₀, hc₀_pos, hc₀_norm, ?_⟩
    dsimp only
    let ω : ℝ := Real.sqrt (Real.pi ^ 2 + 1) / (2 * Real.pi)
    have h2piω : 2 * Real.pi * ω = Real.sqrt (Real.pi ^ 2 + 1) := by
      dsimp only [ω]; field_simp [Real.pi_ne_zero]
    have hsq1 : (2 * Real.pi * ω) ^ 2 = Real.pi ^ 2 + 1 := by
      rw [h2piω, Real.sq_sqrt (by positivity)]
    have hge1 : 1 ≤ |2 * Real.pi * ω| := by
      rw [h2piω, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.one_le_sqrt).mpr (by linarith [sq_nonneg Real.pi])
    have hp : (if |2 * Real.pi * ω| < 1 then
        c₀ * Real.sinh (Real.sqrt (1 ^ 2 - (2 * Real.pi * ω) ^ 2)) /
          Real.sqrt (1 ^ 2 - (2 * Real.pi * ω) ^ 2)
        else c₀ * Real.sinc (Real.sqrt ((2 * Real.pi * ω) ^ 2 - 1 ^ 2))) = 0 := by
      rw [ite_eq_right (not_lt.mpr hge1), hsq1, one_pow, add_sub_cancel_right,
        Real.sqrt_sq Real.pi_pos.le, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi,
        zero_div, mul_zero]
    have hpiω_gt : 1 < |Real.pi * ω| := by
      have hsq : (Real.pi * ω) ^ 2 = (Real.pi ^ 2 + 1) / 4 := by
        rw [show Real.pi * ω = (2 * Real.pi * ω) / 2 by ring, div_pow, hsq1]; norm_num
      have hgt1 : 1 < (Real.pi * ω) ^ 2 := by nlinarith [Real.pi_gt_d4]
      nlinarith [sq_abs (Real.pi * ω), abs_nonneg (Real.pi * ω)]
    have hexact : windowFourier (fun x ↦ (kaiserWindow c₀ 1 x : ℂ)) (-1 / 2) (1 / 2) ω =
        ((c₀ * Real.sinc (Real.sqrt ((Real.pi ^ 2 - 3) / 4)) : ℝ) : ℂ) := by
      rw [windowFourier_kaiserWindow_cases c₀ zero_le_one ω, ite_eq_right (not_lt.mpr hpiω_gt.le)]
      congr 3
      rw [show Real.pi * ω = (2 * Real.pi * ω) / 2 by ring, div_pow, hsq1]; ring
    have harg_pos : 0 < Real.sqrt ((Real.pi ^ 2 - 3) / 4) :=
      Real.sqrt_pos.mpr (by nlinarith [Real.pi_gt_d4])
    have harg_lt : Real.sqrt ((Real.pi ^ 2 - 3) / 4) < Real.pi := by
      rw [Real.sqrt_lt' Real.pi_pos]
      nlinarith [Real.pi_gt_d4]
    have hsinc_pos : 0 < Real.sinc (Real.sqrt ((Real.pi ^ 2 - 3) / 4)) := by
      rw [Real.sinc_of_ne_zero harg_pos.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt) harg_pos
    refine ⟨hp, ?_, ?_⟩
    · rw [hexact, Complex.ofReal_re]; exact mul_pos hc₀_pos hsinc_pos
    · rw [hp, hexact, Complex.ofReal_zero, ne_eq, Complex.ofReal_eq_zero]
      exact (mul_pos hc₀_pos hsinc_pos).ne'

/-! ### GPSS Sinc Kernel Positivity and Monotonicity (`\eqref{eq:GPSS-optimization}`) -/

/-- Quadratic form identity `β ⬝ᵥ (A *ᵥ β) = ∫_{-W}^W |H_β(ω)|^2 dω` for `sincKernelMatrix`. -/
theorem sincKernelMatrix_quadForm (W : ℝ) (n : ℕ) (x β : Fin n → ℝ) :
    star β ⬝ᵥ (sincKernelMatrix W n x *ᵥ β) =
      ∫ ω in (-W)..W, ‖weightedFourierSum n x β ω‖ ^ 2 := by
  rw [integral_norm_sq_weightedFourierSum_eq_sincKernel]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For `0 ≤ W`, `sincKernelMatrix W n x` is symmetric and positive semidefinite. -/
theorem sincKernelMatrix_posSemidef {W : ℝ} (hW : 0 ≤ W) (n : ℕ) (x : Fin n → ℝ) :
    (sincKernelMatrix W n x).PosSemidef := by
  have hHerm : (sincKernelMatrix W n x).IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, sincKernelMatrix_apply]
    rw [show 2 * Real.pi * W * (x k - x j) = -(2 * Real.pi * W * (x j - x k)) by ring,
      Real.sinc_neg]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun β ↦ ?_⟩
  rw [sincKernelMatrix_quadForm]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

/-- Monotonicity of the sinc kernel quadratic form with respect to band radius `0 ≤ W ≤ Ω`
(giving $\beta^* A \beta \le \beta^* B \beta$). -/
theorem sincKernelMatrix_quadForm_mono {W Ω : ℝ} (hW : 0 ≤ W) (hWΩ : W ≤ Ω) (n : ℕ)
    (x β : Fin n → ℝ) :
    star β ⬝ᵥ (sincKernelMatrix W n x *ᵥ β) ≤
      star β ⬝ᵥ (sincKernelMatrix Ω n x *ᵥ β) := by
  rw [sincKernelMatrix_quadForm, sincKernelMatrix_quadForm]
  have hcont : Continuous (fun ω : ℝ ↦ ‖weightedFourierSum n x β ω‖ ^ 2) := by
    simp_rw [weightedFourierSum_apply]; fun_prop
  rw [intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.setIntegral_mono_set hcont.integrableOn_Icc (.of_forall fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun ω hω ↦ ⟨by linarith [hω.1], by linarith [hω.2]⟩)

/-- Counterexample showing that the unsquared $L^2([-W, W])$ norm need not equal
$\beta^* A \beta$, failing at `n = 1, x = ![0], β = ![1], W = 1` (since $\sqrt{2} \neq 2$). -/
theorem gpss_text_missing_sq_counterexample :
    let x : Fin 1 → ℝ := ![0]
    let β : Fin 1 → ℝ := ![1]
    Real.sqrt (∫ ω in (-1 : ℝ)..1, ‖weightedFourierSum 1 x β ω‖ ^ 2) = Real.sqrt 2 ∧
      star β ⬝ᵥ (sincKernelMatrix 1 1 x *ᵥ β) = 2 ∧
      Real.sqrt (∫ ω in (-1 : ℝ)..1, ‖weightedFourierSum 1 x β ω‖ ^ 2) ≠
        star β ⬝ᵥ (sincKernelMatrix 1 1 x *ᵥ β) := by
  have hint : ∫ ω in (-1 : ℝ)..1, ‖weightedFourierSum 1 ![0] ![1] ω‖ ^ 2 = 2 := by
    have hpt : ∀ ω : ℝ, ‖weightedFourierSum 1 ![0] ![1] ω‖ ^ 2 = 1 := fun ω ↦ by
      simp [weightedFourierSum_apply]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hq : star ![1] ⬝ᵥ (sincKernelMatrix 1 1 ![0] *ᵥ ![1]) = 2 := by
    rw [sincKernelMatrix_quadForm, hint]
  have hne : Real.sqrt 2 ≠ 2 := by
    intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨by rw [hint], hq, by rw [hint, hq]; exact hne⟩

end Papers.arxiv_2503_00492
