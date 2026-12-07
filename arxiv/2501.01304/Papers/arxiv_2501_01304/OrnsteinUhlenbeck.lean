/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved diffusions", arXiv:2501.01304 (v2), https://arxiv.org/abs/2501.01304v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
public import PaperLib.Probability.MarkovProcess.OrnsteinUhlenbeckL2
public import Papers.arxiv_2501_01304.Main

/-!
# Non-Degenerate 1D Ornstein–Uhlenbeck Realization (`arXiv:2501.01304v2`)

Explicit non-degenerate realization of `IsPositivelyCurvedDiffusion`, `th_main`, `co_main`,
`th_positive`, and `cutoff_positive` on the 1D Ornstein–Uhlenbeck semigroup
`ProbabilityTheory.mehlerL2Semigroup` with stationary Gaussian law
$\gamma = \mathcal{N}(0, 1)$ (`arXiv:2501.01304v2`, Section 1, Example `ex:1`):

1. **`ouDensity` / `ouDensityLp`**: the exact Mehler transition density
   $f_t^{(x_0)} = \frac{d\mathcal{N}(e^{-t} x_0, 1 - e^{-2t})}{d\gamma}$ starting from a
   deterministic initial point $x_0 \in \mathbb{R}$.
2. **`isPositivelyCurvedDiffusion_ou`**: for every $x_0 \in \mathbb{R}$,
   `IsPositivelyCurvedDiffusion (gaussianReal 0 1) mehlerL2Semigroup (ouDensityLp x₀) 1`,
   witnessing every hypothesis of `IsNonnegCurvedDiffusion` and `IsPositivelyCurvedDiffusion`
   (including `cdPos_core` on `ProbabilityTheory.gaussianPolyCore` and spectral gap $\lambda = 1$).
3. **`tmix_ou_pos`**: for every $x_0 \in \mathbb{R}$ and $\varepsilon \in (0, 1/2)$, strict
   positivity $\mathrm{t}_{\mathrm{mix}}(1 - \varepsilon) > 0$, certifying that the main $t_0 > 0$
   branch of `th_main` is genuinely exercised, alongside the concrete window bound
   $\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le 3 / \varepsilon^2$.
4. **`tendsto_tmix_ou_atTop` & `hasCutoff_ou_seq`**: along initial states $x_n = n + 1 \to \infty$,
   $\mathrm{t}_{\mathrm{mix}}^{(n)}(1/2) \to \infty$ and total-variation cutoff `HasCutoff` holds
   via `cutoff_positive` and `co_main`.
-/

public section

open MeasureTheory Filter Set Polynomial
open scoped Topology ENNReal NNReal ProbabilityTheory ContDiff

namespace Papers.arxiv_2501_01304

section OrnsteinUhlenbeckRealization

private noncomputable abbrev γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

private lemma one_sub_exp_neg_two_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * t) := by
  have hexp : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private noncomputable def ouVar (t : ℝ) : ℝ≥0 :=
  (1 - Real.exp (-2 * t)).toNNReal

private lemma coe_ouVar {t : ℝ} (ht : 0 < t) :
    (ouVar t : ℝ) = 1 - Real.exp (-2 * t) :=
  Real.coe_toNNReal _ (one_sub_exp_neg_two_pos ht).le

private lemma ouVar_ne_zero {t : ℝ} (ht : 0 < t) :
    ouVar t ≠ 0 := by
  intro h0
  have hpos := one_sub_exp_neg_two_pos ht
  rw [← coe_ouVar ht, h0, NNReal.coe_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Explicit Mehler density
$f_t^{(x_0)}(y) = \frac{d\mathcal{N}(e^{-t} x_0, 1 - e^{-2t})}{d\gamma}(y)$ on
$\gamma = \mathcal{N}(0, 1)$ starting from $x_0 \in \mathbb{R}$ at time $t > 0$ (and equal to $1$
for $t \le 0$). -/
noncomputable def ouDensity (x₀ t y : ℝ) : ℝ :=
  if 0 < t then
    (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ *
      Real.exp
        (-(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
            Real.exp (-2 * t) * x₀ ^ 2) /
          (2 * (1 - Real.exp (-2 * t))))
  else 1

/-- Definitional unfolding of `ouDensity`. -/
lemma ouDensity_def (x₀ t y : ℝ) :
    ouDensity x₀ t y =
      if 0 < t then
        (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ *
          Real.exp
            (-(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
                Real.exp (-2 * t) * x₀ ^ 2) /
              (2 * (1 - Real.exp (-2 * t))))
      else 1 := by rfl

private lemma ouDensity_of_pos {x₀ t : ℝ} (ht : 0 < t) (y : ℝ) :
    ouDensity x₀ t y =
      (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ *
        Real.exp
          (-(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
              Real.exp (-2 * t) * x₀ ^ 2) /
            (2 * (1 - Real.exp (-2 * t)))) := by
  simp [ouDensity_def, ht]

private lemma ouDensity_pos {x₀ t : ℝ} (ht : 0 < t) (y : ℝ) :
    0 < ouDensity x₀ t y := by
  rw [ouDensity_of_pos ht]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_exp_neg_two_pos ht))) (Real.exp_pos _)

private lemma gaussianPDFReal_one_mul_ouDensity {x₀ t : ℝ} (ht : 0 < t) (y : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 y * ouDensity x₀ t y =
      ProbabilityTheory.gaussianPDFReal (Real.exp (-t) * x₀) (ouVar t) y := by
  have hv_pos := one_sub_exp_neg_two_pos ht
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
    ouDensity_of_pos ht, coe_ouVar ht]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ =
      (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
  have hexp_arg : -y ^ 2 / 2 +
      -(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
          Real.exp (-2 * t) * x₀ ^ 2) /
        (2 * (1 - Real.exp (-2 * t))) =
      -(y - Real.exp (-t) * x₀) ^ 2 / (2 * (1 - Real.exp (-2 * t))) := by
    have het2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hne : 2 * (1 - Real.exp (-t) ^ 2) ≠ 0 := het2 ▸ (by positivity)
    rw [het2, div_add_div _ _ two_ne_zero hne, div_eq_div_iff (mul_ne_zero two_ne_zero hne) hne]
    ring
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
        ((Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ *
          Real.exp
            (-(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
                Real.exp (-2 * t) * x₀ ^ 2) /
              (2 * (1 - Real.exp (-2 * t)))))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹) *
          (Real.exp (-y ^ 2 / 2) *
            Real.exp
              (-(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
                  Real.exp (-2 * t) * x₀ ^ 2) /
                (2 * (1 - Real.exp (-2 * t))))) := by ring
    _ = (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹ *
          Real.exp (-(y - Real.exp (-t) * x₀) ^ 2 / (2 * (1 - Real.exp (-2 * t)))) := by
        rw [hsqrt, ← Real.exp_add, hexp_arg]

private lemma withDensity_ouDensity {x₀ t : ℝ} (ht : 0 < t) :
    γ.withDensity (fun y ↦ ENNReal.ofReal (ouDensity x₀ t y)) =
      ProbabilityTheory.gaussianReal (Real.exp (-t) * x₀) (ouVar t) := by
  have hv_ne := ouVar_ne_zero ht
  have h1_ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hm_ou : Measurable (fun y ↦ ENNReal.ofReal (ouDensity x₀ t y)) := by
    have hcont : Continuous (ouDensity x₀ t) := by
      rw [funext (ouDensity_of_pos ht)]; fun_prop
    exact hcont.measurable.ennreal_ofReal
  change (ProbabilityTheory.gaussianReal 0 1).withDensity _ = _
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 h1_ne,
    ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv_ne,
    ← withDensity_mul volume (ProbabilityTheory.measurable_gaussianPDF 0 1) hm_ou]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.mul_apply, ProbabilityTheory.gaussianPDF]
  rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y),
    gaussianPDFReal_one_mul_ouDensity ht y]

private lemma integral_ouDensity_mul {x₀ t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    ∫ y, ouDensity x₀ t y * g y ∂γ =
      ∫ y, g y ∂ProbabilityTheory.gaussianReal (Real.exp (-t) * x₀) (ouVar t) := by
  rw [← withDensity_ouDensity ht]
  have hm : Measurable (fun y ↦ ENNReal.ofReal (ouDensity x₀ t y)) := by
    have hcont : Continuous (ouDensity x₀ t) := by
      rw [funext (ouDensity_of_pos ht)]; fun_prop
    exact hcont.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (ouDensity_pos ht y).le, smul_eq_mul]

private lemma hasPolyGrowthC3_ouDensity (x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ProbabilityTheory.HasPolyGrowthC3 (ouDensity x₀ t) := by
  set α := Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))
  set β := Real.exp (-t) * x₀ / (1 - Real.exp (-2 * t))
  set c₀ := -Real.exp (-2 * t) * x₀ ^ 2 / (2 * (1 - Real.exp (-2 * t)))
  set A := (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹
  have hα : 0 < α := div_pos (Real.exp_pos _) (mul_pos zero_lt_two (one_sub_exp_neg_two_pos ht))
  let q : ℝ[X] := C c₀ + C β * X - C α * X ^ 2
  have hq_eval : ∀ y : ℝ, q.eval y =
      -(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
          Real.exp (-2 * t) * x₀ ^ 2) /
        (2 * (1 - Real.exp (-2 * t))) := fun y ↦ by
    dsimp [q, α, β, c₀]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have hne : 1 - Real.exp (-2 * t) ≠ 0 := (one_sub_exp_neg_two_pos ht).ne'
    have h2ne : 2 * (1 - Real.exp (-2 * t)) ≠ 0 := mul_ne_zero two_ne_zero hne
    rw [eq_div_iff h2ne]
    have hc0 : -Real.exp (-2 * t) * x₀ ^ 2 / (2 * (1 - Real.exp (-2 * t))) *
        (2 * (1 - Real.exp (-2 * t))) = -Real.exp (-2 * t) * x₀ ^ 2 := div_mul_cancel₀ _ h2ne
    have hb1 : Real.exp (-t) * x₀ / (1 - Real.exp (-2 * t)) * (1 - Real.exp (-2 * t)) =
        Real.exp (-t) * x₀ := div_mul_cancel₀ _ hne
    have ha1 : Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t))) *
        (2 * (1 - Real.exp (-2 * t))) = Real.exp (-2 * t) := div_mul_cancel₀ _ h2ne
    linear_combination hc0 + 2 * y * hb1 - y ^ 2 * ha1
  have hfun : ouDensity x₀ t = fun y ↦ A * Real.exp (q.eval y) := by
    ext y; rw [ouDensity_of_pos ht, hq_eval y]
  have hcd : ContDiff ℝ 3 (ouDensity x₀ t) := by
    rw [hfun]
    exact contDiff_const.mul (Real.contDiff_exp.comp (Polynomial.contDiff_eval q 3))
  have hexp_poly : ∀ j : ℕ, ∃ P : ℝ[X], ∀ y : ℝ,
      iteratedDeriv j (ouDensity x₀ t) y = P.eval y * (A * Real.exp (q.eval y)) := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, fun y ↦ ?_⟩
      rw [iteratedDeriv_zero, hfun, eval_one, one_mul]
    | succ j ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨P.derivative + P * q.derivative, fun y ↦ ?_⟩
      rw [iteratedDeriv_succ, (funext hP : iteratedDeriv j (ouDensity x₀ t) = _)]
      have hdP : HasDerivAt (fun z ↦ P.eval z) (P.derivative.eval y) y := P.hasDerivAt y
      have hdq : HasDerivAt (fun z ↦ q.eval z) (q.derivative.eval y) y := q.hasDerivAt y
      have hde : HasDerivAt (fun z ↦ A * Real.exp (q.eval z))
          (A * (Real.exp (q.eval y) * q.derivative.eval y)) y :=
        HasDerivAt.const_mul A hdq.exp
      change deriv ((fun z ↦ P.eval z) * fun z ↦ A * Real.exp (q.eval z)) y = _
      rw [(hdP.mul hde).deriv]
      simp only [eval_add, eval_mul]
      ring
  have hbounded : ∀ P : ℝ[X], ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ,
      |P.eval y * (A * Real.exp (q.eval y))| ≤ M := fun P ↦ by
    obtain ⟨_, C_P, k, hCP, hbP⟩ := (ProbabilityTheory.hasPolyGrowthC3_def _).mp
      (ProbabilityTheory.hasPolyGrowthC3_eval_poly P)
    have hq_upper : ∀ y : ℝ, q.eval y ≤ c₀ + |β| ^ 2 / (2 * α) - (α / 2) * y ^ 2 := fun y ↦ by
      have hqe : q.eval y = c₀ + β * y - α * y ^ 2 := by
        dsimp [q]; simp [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      rw [hqe]
      have hsq : 0 ≤ (Real.sqrt (α / 2) * |y| - |β| / (2 * Real.sqrt (α / 2))) ^ 2 := sq_nonneg _
      have hby : β * y ≤ |β| * |y| := (le_abs_self _).trans_eq (abs_mul β y)
      have hsq_exp : (Real.sqrt (α / 2) * |y| - |β| / (2 * Real.sqrt (α / 2))) ^ 2 =
          (α / 2) * y ^ 2 - |β| * |y| + |β| ^ 2 / (2 * α) := by
        have hs2 : Real.sqrt (α / 2) ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
        have hs_ne : Real.sqrt (α / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        calc (Real.sqrt (α / 2) * |y| - |β| / (2 * Real.sqrt (α / 2))) ^ 2
            = Real.sqrt (α / 2) ^ 2 * |y| ^ 2 -
                2 * (Real.sqrt (α / 2) * (|β| / (2 * Real.sqrt (α / 2)))) * |y| +
                |β| ^ 2 / (4 * Real.sqrt (α / 2) ^ 2) := by ring
          _ = (α / 2) * y ^ 2 - |β| * |y| + |β| ^ 2 / (2 * α) := by
              rw [hs2, sq_abs]
              have hmid : 2 * (Real.sqrt (α / 2) * (|β| / (2 * Real.sqrt (α / 2)))) = |β| := by
                calc 2 * (Real.sqrt (α / 2) * (|β| / (2 * Real.sqrt (α / 2))))
                    = (2 * Real.sqrt (α / 2)) * (|β| / (2 * Real.sqrt (α / 2))) := by ring
                  _ = |β| := mul_div_cancel₀ |β| (mul_ne_zero two_ne_zero hs_ne)
              have hlast : 4 * (α / 2) = 2 * α := by ring
              rw [hmid, hlast]
      linarith
    have hpow_exp : ∀ y : ℝ, (1 + |y|) ^ k * Real.exp (-(α / 2) * y ^ 2) ≤
        (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / (α / 2) ^ k) := fun y ↦ by
      have h1 : (1 + |y|) ^ k ≤ (2 : ℝ) ^ k * (1 + (y ^ 2) ^ k) := by
        rcases le_or_gt |y| 1 with hy | hy
        · have ha : (1 + |y|) ^ k ≤ (2 : ℝ) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
          have hb : 0 ≤ (y ^ 2) ^ k := by positivity
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
        · have ha : (1 + |y|) ^ k ≤ (2 * |y|) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
          have hb : |y| ^ k ≤ (y ^ 2) ^ k := by
            rw [← sq_abs, pow_right_comm]
            have hp : 1 ≤ |y| ^ k := one_le_pow₀ hy.le
            nlinarith
          rw [mul_pow] at ha
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      have h2 : (y ^ 2) ^ k * Real.exp (-(α / 2) * y ^ 2) ≤ (k.factorial : ℝ) / (α / 2) ^ k := by
        have hterm := Real.pow_div_factorial_le_exp ((α / 2) * y ^ 2) (by positivity) k
        have hpos_ak : 0 < (α / 2) ^ k := pow_pos (by positivity) k
        have hpos_fac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
        rw [mul_pow, div_le_iff₀ hpos_fac] at hterm
        rw [le_div_iff₀ hpos_ak]
        calc (y ^ 2) ^ k * Real.exp (-(α / 2) * y ^ 2) * (α / 2) ^ k
            = ((α / 2) ^ k * (y ^ 2) ^ k) * Real.exp (-(α / 2) * y ^ 2) := by ring
          _ ≤ (Real.exp ((α / 2) * y ^ 2) * (k.factorial : ℝ)) *
                Real.exp (-(α / 2) * y ^ 2) :=
              mul_le_mul_of_nonneg_right hterm (Real.exp_nonneg _)
          _ = (k.factorial : ℝ) *
                (Real.exp ((α / 2) * y ^ 2) * Real.exp (-(α / 2) * y ^ 2)) := by ring
          _ = (k.factorial : ℝ) := by rw [← Real.exp_add]; simp
      calc (1 + |y|) ^ k * Real.exp (-(α / 2) * y ^ 2)
          ≤ ((2 : ℝ) ^ k * (1 + (y ^ 2) ^ k)) * Real.exp (-(α / 2) * y ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = (2 : ℝ) ^ k * (Real.exp (-(α / 2) * y ^ 2) +
              (y ^ 2) ^ k * Real.exp (-(α / 2) * y ^ 2)) := by ring
        _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / (α / 2) ^ k) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ h2) (by positivity)
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
              (sq_nonneg y))
    let B := C_P * |A| * Real.exp (c₀ + |β| ^ 2 / (2 * α)) *
      ((2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / (α / 2) ^ k))
    refine ⟨B, by positivity, fun y ↦ ?_⟩
    have hPy : |P.eval y| ≤ C_P * (1 + |y|) ^ k := by
      simpa only [iteratedDeriv_zero] using hbP 0 (by omega) y
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (q.eval y) ≤
        Real.exp (c₀ + |β| ^ 2 / (2 * α)) * Real.exp (-(α / 2) * y ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hq_upper y])
    calc |P.eval y| * (|A| * Real.exp (q.eval y))
        ≤ (C_P * (1 + |y|) ^ k) *
            (|A| * (Real.exp (c₀ + |β| ^ 2 / (2 * α)) * Real.exp (-(α / 2) * y ^ 2))) :=
          mul_le_mul hPy (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg A))
            (by positivity) (by positivity)
      _ = C_P * |A| * Real.exp (c₀ + |β| ^ 2 / (2 * α)) *
            ((1 + |y|) ^ k * Real.exp (-(α / 2) * y ^ 2)) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left (hpow_exp y) (by positivity)
  obtain ⟨P₀, hP₀⟩ := hexp_poly 0
  obtain ⟨P₁, hP₁⟩ := hexp_poly 1
  obtain ⟨P₂, hP₂⟩ := hexp_poly 2
  obtain ⟨P₃, hP₃⟩ := hexp_poly 3
  obtain ⟨M₀, hM₀, hb₀⟩ := hbounded P₀
  obtain ⟨M₁, hM₁, hb₁⟩ := hbounded P₁
  obtain ⟨M₂, hM₂, hb₂⟩ := hbounded P₂
  obtain ⟨M₃, hM₃, hb₃⟩ := hbounded P₃
  refine (ProbabilityTheory.hasPolyGrowthC3_def _).mpr
    ⟨hcd, M₀ + M₁ + M₂ + M₃, 0, by positivity, fun j hj y ↦ ?_⟩
  rw [pow_zero, mul_one]
  interval_cases j
  · linarith [hP₀ y ▸ hb₀ y]
  · linarith [hP₁ y ▸ hb₁ y]
  · linarith [hP₂ y ▸ hb₂ y]
  · linarith [hP₃ y ▸ hb₃ y]

private lemma memLp_ouDensity (x₀ t : ℝ) :
    MemLp (ouDensity x₀ t) 2 (ProbabilityTheory.gaussianReal 0 1) := by
  by_cases ht : 0 < t
  · exact ProbabilityTheory.memLp_of_hasPolyGrowthC3 (hasPolyGrowthC3_ouDensity x₀ ht)
  · have heq : ouDensity x₀ t = fun _ ↦ (1 : ℝ) := by ext y; simp [ouDensity_def, ht]
    rw [heq]; exact memLp_const 1

/-- $L^2(\gamma)$ family of Ornstein–Uhlenbeck transition densities starting from
$x_0 \in \mathbb{R}$. -/
noncomputable def ouDensityLp (x₀ t : ℝ) : Lp ℝ 2 (ProbabilityTheory.gaussianReal 0 1) :=
  (memLp_ouDensity x₀ t).toLp (ouDensity x₀ t)

/-- Almost-everywhere evaluation of `ouDensityLp`. -/
lemma coeFn_ouDensityLp (x₀ t : ℝ) :
    (ouDensityLp x₀ t : ℝ → ℝ) =ᵐ[ProbabilityTheory.gaussianReal 0 1] ouDensity x₀ t :=
  (memLp_ouDensity x₀ t).coeFn_toLp

private noncomputable def ouLogPoly (x₀ t : ℝ) : ℝ[X] :=
  C (Real.log ((Real.sqrt (1 - Real.exp (-2 * t)))⁻¹) -
      Real.exp (-2 * t) * x₀ ^ 2 / (2 * (1 - Real.exp (-2 * t)))) +
    C (Real.exp (-t) * x₀ / (1 - Real.exp (-2 * t))) * X -
    C (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) * X ^ 2

private lemma eval_ouLogPoly {x₀ t : ℝ} (ht : 0 < t) (y : ℝ) :
    (ouLogPoly x₀ t).eval y = Real.log (ouDensity x₀ t y) := by
  have hv_pos := one_sub_exp_neg_two_pos ht
  have hsqrt_pos : 0 < (Real.sqrt (1 - Real.exp (-2 * t)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hv_pos)
  rw [ouDensity_of_pos ht, Real.log_mul hsqrt_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  dsimp [ouLogPoly]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hne : 1 - Real.exp (-2 * t) ≠ 0 := hv_pos.ne'
  have h2ne : 2 * (1 - Real.exp (-2 * t)) ≠ 0 := mul_ne_zero two_ne_zero hne
  have hc0 : Real.exp (-2 * t) * x₀ ^ 2 / (2 * (1 - Real.exp (-2 * t))) *
      (2 * (1 - Real.exp (-2 * t))) = Real.exp (-2 * t) * x₀ ^ 2 := div_mul_cancel₀ _ h2ne
  have hb1 : Real.exp (-t) * x₀ / (1 - Real.exp (-2 * t)) * (1 - Real.exp (-2 * t)) =
      Real.exp (-t) * x₀ := div_mul_cancel₀ _ hne
  have ha1 : Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t))) *
      (2 * (1 - Real.exp (-2 * t))) = Real.exp (-2 * t) := div_mul_cancel₀ _ h2ne
  have hrhs : -(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
        Real.exp (-2 * t) * x₀ ^ 2) / (2 * (1 - Real.exp (-2 * t))) *
      (2 * (1 - Real.exp (-2 * t))) =
      -(Real.exp (-2 * t) * y ^ 2 - 2 * Real.exp (-t) * x₀ * y +
        Real.exp (-2 * t) * x₀ ^ 2) := div_mul_cancel₀ _ h2ne
  refine mul_right_cancel₀ h2ne ?_
  linear_combination -hc0 + 2 * y * hb1 - y ^ 2 * ha1 - hrhs

private lemma mehler_ouDensity {x₀ δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    TauCeti.Probability.mehler r (ouDensity x₀ δ) x = ouDensity x₀ (r + δ) x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [TauCeti.Probability.mehler_zero, zero_add]
  · have h1_ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    have hrδ : 0 < r + δ := add_pos hr_pos hδ
    have hvδ : 0 < 1 - Real.exp (-2 * δ) := one_sub_exp_neg_two_pos hδ
    have hvr : 0 < 1 - Real.exp (-2 * r) := one_sub_exp_neg_two_pos hr_pos
    have hvrδ : 0 < 1 - Real.exp (-2 * (r + δ)) := one_sub_exp_neg_two_pos hrδ
    set a := Real.exp (-r)
    set b := Real.sqrt (1 - Real.exp (-2 * r))
    have ha2 : a ^ 2 = Real.exp (-2 * r) := by
      dsimp [a]; rw [sq, ← Real.exp_add]; ring_nf
    have hb2 : b ^ 2 = 1 - Real.exp (-2 * r) := Real.sq_sqrt hvr.le
    have hab_sum : Real.exp (-2 * (r + δ)) = a ^ 2 * Real.exp (-2 * δ) := by
      rw [ha2, ← Real.exp_add]; ring_nf
    have herδ : Real.exp (-(r + δ)) = a * Real.exp (-δ) := by
      dsimp [a]; rw [← Real.exp_add]; ring_nf
    have hσ_pos : 0 < (1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))) :=
      div_pos hvδ hvrδ
    let σ : ℝ≥0 := ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ)))).toNNReal
    have hσ_coe : (σ : ℝ) = (1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))) :=
      Real.coe_toNNReal _ hσ_pos.le
    have hσ_ne : σ ≠ 0 := by
      intro h0
      rw [← hσ_coe, h0, NNReal.coe_zero] at hσ_pos
      exact lt_irrefl 0 hσ_pos
    let μ_z : ℝ :=
      b * Real.exp (-δ) * (x₀ - a * Real.exp (-δ) * x) / (1 - Real.exp (-2 * (r + δ)))
    have hpoint : ∀ z : ℝ,
        ProbabilityTheory.gaussianPDFReal 0 1 z * ouDensity x₀ δ (a * x + b * z) =
          ouDensity x₀ (r + δ) x * ProbabilityTheory.gaussianPDFReal μ_z σ z := fun z ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
        ouDensity_of_pos hδ, ouDensity_of_pos hrδ, hσ_coe]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hpre : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 - Real.exp (-2 * δ)))⁻¹ =
          (Real.sqrt (1 - Real.exp (-2 * (r + δ))))⁻¹ *
            (Real.sqrt (2 * Real.pi *
              ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))))))⁻¹ := by
        rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_mul hvrδ.le]
        congr 2
        calc 2 * Real.pi * (1 - Real.exp (-2 * δ))
            = 2 * Real.pi * ((1 - Real.exp (-2 * (r + δ))) *
                ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))))) := by
              rw [mul_div_cancel₀ _ hvrδ.ne']
          _ = (1 - Real.exp (-2 * (r + δ))) *
                (2 * Real.pi * ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))))) := by
              ring
      have hexp_eq :
          -z ^ 2 / 2 +
              -(Real.exp (-2 * δ) * (a * x + b * z) ^ 2 -
                  2 * Real.exp (-δ) * x₀ * (a * x + b * z) +
                  Real.exp (-2 * δ) * x₀ ^ 2) /
                (2 * (1 - Real.exp (-2 * δ))) =
            -(Real.exp (-2 * (r + δ)) * x ^ 2 - 2 * Real.exp (-(r + δ)) * x₀ * x +
                  Real.exp (-2 * (r + δ)) * x₀ ^ 2) /
                (2 * (1 - Real.exp (-2 * (r + δ)))) +
              -(z - μ_z) ^ 2 /
                (2 * ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))))) := by
        dsimp only [μ_z]
        have h_ed2 : Real.exp (-2 * δ) = Real.exp (-δ) ^ 2 := by
          rw [sq, ← Real.exp_add]; ring_nf
        have hb2a : b ^ 2 = 1 - a ^ 2 := by rw [hb2, ha2]
        rw [hab_sum, herδ, h_ed2]
        set ed := Real.exp (-δ)
        set u := 1 - ed ^ 2
        set v := 1 - a ^ 2 * ed ^ 2
        have hu_pos : 0 < u := by dsimp [u, ed]; rwa [← h_ed2]
        have hv_pos : 0 < v := by
          dsimp [v]; rw [← h_ed2, ← hab_sum]; exact hvrδ
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have hv_ne : v ≠ 0 := hv_pos.ne'
        have h2uv_ne : 2 * u * v ≠ 0 := by positivity
        suffices hmul :
            (-z ^ 2 / 2 + -(ed ^ 2 * (a * x + b * z) ^ 2 - 2 * ed * x₀ * (a * x + b * z) +
                ed ^ 2 * x₀ ^ 2) / (2 * u)) * (2 * u * v) =
              (-(a ^ 2 * ed ^ 2 * x ^ 2 - 2 * (a * ed) * x₀ * x + a ^ 2 * ed ^ 2 * x₀ ^ 2) /
                (2 * v) + -(z - b * ed * (x₀ - a * ed * x) / v) ^ 2 / (2 * (u / v))) *
                (2 * u * v) from
          mul_right_cancel₀ h2uv_ne hmul
        have hl1 : -z ^ 2 / 2 * (2 * u * v) = -z ^ 2 * u * v := by ring
        have hl2 : -(ed ^ 2 * (a * x + b * z) ^ 2 - 2 * ed * x₀ * (a * x + b * z) +
              ed ^ 2 * x₀ ^ 2) / (2 * u) * (2 * u * v) =
            -(ed ^ 2 * (a * x + b * z) ^ 2 - 2 * ed * x₀ * (a * x + b * z) +
              ed ^ 2 * x₀ ^ 2) * v := by
          rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hu_ne)]
        have hr1 :
            -(a ^ 2 * ed ^ 2 * x ^ 2 - 2 * (a * ed) * x₀ * x + a ^ 2 * ed ^ 2 * x₀ ^ 2) /
              (2 * v) * (2 * u * v) =
            -(a ^ 2 * ed ^ 2 * x ^ 2 - 2 * (a * ed) * x₀ * x + a ^ 2 * ed ^ 2 * x₀ ^ 2) * u := by
          calc -(a ^ 2 * ed ^ 2 * x ^ 2 - 2 * (a * ed) * x₀ * x + a ^ 2 * ed ^ 2 * x₀ ^ 2) /
                (2 * v) * (2 * u * v)
              = (-(a ^ 2 * ed ^ 2 * x ^ 2 - 2 * (a * ed) * x₀ * x + a ^ 2 * ed ^ 2 * x₀ ^ 2) /
                  (2 * v) * (2 * v)) * u := by ring
            _ = -(a ^ 2 * ed ^ 2 * x ^ 2 - 2 * (a * ed) * x₀ * x +
                  a ^ 2 * ed ^ 2 * x₀ ^ 2) * u := by
                rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hv_ne)]
        set w := z * v - b * ed * (x₀ - a * ed * x)
        have hr2 : -(z - b * ed * (x₀ - a * ed * x) / v) ^ 2 / (2 * (u / v)) * (2 * u * v) =
            -w ^ 2 := by
          have hz_sub : z - b * ed * (x₀ - a * ed * x) / v = w / v := by
            dsimp [w]; rw [sub_div, mul_div_cancel_right₀ z hv_ne]
          have hden_ne : 2 * (u / v) ≠ 0 := by positivity
          rw [hz_sub, div_pow, div_mul_eq_mul_div, div_eq_iff hden_ne]
          refine mul_right_cancel₀ (pow_ne_zero 2 hv_ne) ?_
          have h_lhs : -(w ^ 2 / v ^ 2) * (2 * u * v) * v ^ 2 = -w ^ 2 * (2 * u * v) := by
            calc -(w ^ 2 / v ^ 2) * (2 * u * v) * v ^ 2
                = -(w ^ 2 / v ^ 2 * v ^ 2) * (2 * u * v) := by ring
              _ = -w ^ 2 * (2 * u * v) := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hv_ne)]
          have h_rhs : -w ^ 2 * (2 * (u / v)) * v ^ 2 = -w ^ 2 * (2 * u * v) := by
            calc -w ^ 2 * (2 * (u / v)) * v ^ 2
                = -w ^ 2 * (2 * (u / v * v) * v) := by ring
              _ = -w ^ 2 * (2 * u * v) := by rw [div_mul_cancel₀ _ hv_ne]
          rw [h_lhs, h_rhs]
        rw [add_mul, add_mul, hl1, hl2, hr1, hr2]
        dsimp only [u, v, w]
        ring_nf
        simp only [hb2a]
        ring
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
            ((Real.sqrt (1 - Real.exp (-2 * δ)))⁻¹ *
              Real.exp (-(Real.exp (-2 * δ) * (a * x + b * z) ^ 2 -
                  2 * Real.exp (-δ) * x₀ * (a * x + b * z) +
                  Real.exp (-2 * δ) * x₀ ^ 2) /
                (2 * (1 - Real.exp (-2 * δ)))))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 - Real.exp (-2 * δ)))⁻¹) *
              (Real.exp (-z ^ 2 / 2) *
                Real.exp (-(Real.exp (-2 * δ) * (a * x + b * z) ^ 2 -
                    2 * Real.exp (-δ) * x₀ * (a * x + b * z) +
                    Real.exp (-2 * δ) * x₀ ^ 2) /
                  (2 * (1 - Real.exp (-2 * δ))))) := by ring
        _ = ((Real.sqrt (1 - Real.exp (-2 * (r + δ))))⁻¹ *
              (Real.sqrt (2 * Real.pi *
                ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))))))⁻¹) *
              Real.exp (-(Real.exp (-2 * (r + δ)) * x ^ 2 -
                  2 * Real.exp (-(r + δ)) * x₀ * x +
                  Real.exp (-2 * (r + δ)) * x₀ ^ 2) /
                (2 * (1 - Real.exp (-2 * (r + δ)))) +
                -(z - μ_z) ^ 2 /
                  (2 * ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ)))))) := by
            rw [hpre, ← Real.exp_add, hexp_eq]
        _ = (Real.sqrt (1 - Real.exp (-2 * (r + δ))))⁻¹ *
              Real.exp (-(Real.exp (-2 * (r + δ)) * x ^ 2 -
                  2 * Real.exp (-(r + δ)) * x₀ * x +
                  Real.exp (-2 * (r + δ)) * x₀ ^ 2) /
                (2 * (1 - Real.exp (-2 * (r + δ))))) *
              ((Real.sqrt (2 * Real.pi *
                ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))))))⁻¹ *
                Real.exp (-(z - μ_z) ^ 2 /
                  (2 * ((1 - Real.exp (-2 * δ)) / (1 - Real.exp (-2 * (r + δ))))))) := by
            rw [Real.exp_add]; ring
    rw [TauCeti.Probability.mehler_def,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul h1_ne]
    simp only [smul_eq_mul]
    have hfun_eq : (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 z *
        ouDensity x₀ δ (a * x + b * z)) =
        fun z : ℝ ↦ ouDensity x₀ (r + δ) x * ProbabilityTheory.gaussianPDFReal μ_z σ z :=
      funext hpoint
    change ∫ z, ProbabilityTheory.gaussianPDFReal 0 1 z * ouDensity x₀ δ (a * x + b * z) = _
    rw [hfun_eq, integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one μ_z hσ_ne,
      mul_one]

private lemma logRealLp_ouDensity_mem_gaussianPolyCore (x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t) ∈ ProbabilityTheory.gaussianPolyCore := by
  have hlog_ae : (fun y ↦ Real.log (ouDensityLp x₀ t y)) =ᵐ[γ]
      fun y ↦ (ouLogPoly x₀ t).eval y :=
    (coeFn_ouDensityLp x₀ t).mono fun y hy ↦ by dsimp only; rw [hy, eval_ouLogPoly ht y]
  have hlog_mem : MemLp (fun y ↦ Real.log (ouDensityLp x₀ t y)) 2 γ :=
    (TauCeti.memLp_two_eval_gaussianReal 0 1 (ouLogPoly x₀ t)).ae_eq hlog_ae.symm
  exact (ProbabilityTheory.mem_gaussianPolyCore_iff _).mpr
    ⟨ouLogPoly x₀ t, (ProbabilityTheory.coeFn_logRealLp hlog_mem).trans hlog_ae⟩

private lemma variance_quad_gaussianReal (a₁ a₂ m : ℝ) (v : ℝ≥0) :
    Var[fun y : ℝ ↦ a₁ * y + a₂ * y ^ 2; ProbabilityTheory.gaussianReal m v] =
      a₁ ^ 2 * (v : ℝ) + 4 * a₁ * a₂ * m * (v : ℝ) +
        a₂ ^ 2 * (2 * (v : ℝ) ^ 2 + 4 * m ^ 2 * (v : ℝ)) := by
  let ν := ProbabilityTheory.gaussianReal m v
  set c₀ := a₁ * m + a₂ * m ^ 2
  set b₁ := a₁ + 2 * a₂ * m
  have hshift : (fun y : ℝ ↦ a₁ * y + a₂ * y ^ 2) =
      fun y : ℝ ↦ (b₁ * (y - m) + a₂ * (y - m) ^ 2) + c₀ := by
    ext y; dsimp [c₀, b₁]; ring
  have hm1 : MemLp (fun y : ℝ ↦ y - m) 2 ν :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const m)
  have hm2 : MemLp (fun y : ℝ ↦ (y - m) ^ 2) 2 ν := by
    have h4 : Integrable (fun y : ℝ ↦ ((y - m) ^ 2) ^ 2) ν := by
      have hm4 : MemLp (fun y : ℝ ↦ y - m) (4 : ℝ≥0) ν :=
        (ProbabilityTheory.memLp_id_gaussianReal 4).sub (memLp_const m)
      have hi4 := hm4.integrable_norm_rpow (by simp) (by simp)
      refine hi4.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      simp only [ENNReal.coe_ofNat, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs]
      rw [← pow_mul, ← Even.pow_abs (by decide : Even 4), abs_of_nonneg (by positivity)]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr h4
  have hmem_lin : MemLp (fun y : ℝ ↦ b₁ * (y - m) + a₂ * (y - m) ^ 2) 2 ν :=
    (hm1.const_mul b₁).add (hm2.const_mul a₂)
  rw [hshift, ProbabilityTheory.variance_add_const hmem_lin.aestronglyMeasurable c₀,
    ProbabilityTheory.variance_eq_sub hmem_lin]
  have hint_z1 : ∫ y, (y - m) ∂ν = 0 := by
    have hi_y : Integrable (fun y : ℝ ↦ y) ν :=
      (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
    rw [integral_sub hi_y (integrable_const m), ProbabilityTheory.integral_id_gaussianReal,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hint_z2 : ∫ y, (y - m) ^ 2 ∂ν = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v 1
  have hint_z3 : ∫ y, (y - m) ^ 3 ∂ν = 0 := by
    have h3 := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 1
    simpa [ProbabilityTheory.centralMoment, ProbabilityTheory.integral_id_gaussianReal] using h3
  have hint_z4 : ∫ y, (y - m) ^ 4 ∂ν = 3 * (v : ℝ) ^ 2 :=
    TauCeti.Probability.integral_sub_pow_four_gaussianReal m v
  have hmean : ∫ y, (b₁ * (y - m) + a₂ * (y - m) ^ 2) ∂ν = a₂ * (v : ℝ) := by
    rw [integral_add (hm1.integrable one_le_two |>.const_mul b₁)
      (hm2.integrable one_le_two |>.const_mul a₂),
      integral_const_mul, integral_const_mul, hint_z1, hint_z2]
    ring
  have hsq_int : ∫ y, ((fun z ↦ b₁ * (z - m) + a₂ * (z - m) ^ 2) ^ 2) y ∂ν =
      b₁ ^ 2 * (v : ℝ) + 3 * a₂ ^ 2 * (v : ℝ) ^ 2 := by
    have hexp2 : ∀ y : ℝ, ((fun z ↦ b₁ * (z - m) + a₂ * (z - m) ^ 2) ^ 2) y =
        (b₁ ^ 2 * (y - m) ^ 2 + 2 * b₁ * a₂ * (y - m) ^ 3) + a₂ ^ 2 * (y - m) ^ 4 := fun y ↦ by
      simp only [Pi.pow_apply]; ring
    have hi_z2 : Integrable (fun y : ℝ ↦ (y - m) ^ 2) ν := hm1.integrable_sq
    have hi_z4 : Integrable (fun y : ℝ ↦ (y - m) ^ 4) ν := by
      simpa [← pow_mul] using hm2.integrable_sq
    have hi_z3 : Integrable (fun y : ℝ ↦ (y - m) ^ 3) ν := by
      refine (hi_z2.add hi_z4).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      rcases le_or_gt |y - m| 1 with h1 | h1
      · have ha : |y - m| ^ 3 ≤ |y - m| ^ 2 := by
          have h0 : 0 ≤ |y - m| ^ 2 := sq_nonneg _
          nlinarith
        have hb : 0 ≤ (y - m) ^ 4 := by positivity
        rw [sq_abs] at ha
        simpa using by linarith
      · have ha : |y - m| ^ 3 ≤ |y - m| ^ 4 := by
          have h0 : 0 ≤ |y - m| ^ 3 := pow_nonneg (abs_nonneg _) 3
          nlinarith
        have hb : 0 ≤ (y - m) ^ 2 := sq_nonneg _
        rw [Even.pow_abs (by decide : Even 4)] at ha
        simpa using by linarith
    have hi12 : Integrable (fun y ↦ b₁ ^ 2 * (y - m) ^ 2 + 2 * b₁ * a₂ * (y - m) ^ 3) ν :=
      Integrable.add (hi_z2.const_mul _) (hi_z3.const_mul _)
    simp_rw [hexp2]
    rw [integral_add hi12 (hi_z4.const_mul _),
      integral_add (hi_z2.const_mul _) (hi_z3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hint_z2, hint_z3, hint_z4]
    ring
  change ∫ y, ((fun z ↦ b₁ * (z - m) + a₂ * (z - m) ^ 2) ^ 2) y ∂ν -
      (∫ y, (b₁ * (y - m) + a₂ * (y - m) ^ 2) ∂ν) ^ 2 = _
  rw [hsq_int, hmean]
  dsimp [b₁]
  ring

private lemma mehler_congr_ae_of_nonneg {r : ℝ} (hr : 0 ≤ r) {f g : ℝ → ℝ} (hfg : f =ᵐ[γ] g) :
    TauCeti.Probability.mehler r f =ᵐ[γ] TauCeti.Probability.mehler r g := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · filter_upwards [hfg] with x hx
    simpa only [TauCeti.Probability.mehler_zero] using hx
  · have hb_ne : Real.sqrt (1 - Real.exp (-2 * r)) ≠ 0 :=
      (Real.sqrt_pos.mpr (one_sub_exp_neg_two_pos hr_pos)).ne'
    refine ae_of_all _ fun y ↦ ?_
    rw [TauCeti.Probability.mehler_def, TauCeti.Probability.mehler_def]
    refine integral_congr_ae ?_
    let φ : ℝ → ℝ := fun z ↦ Real.exp (-r) * y + Real.sqrt (1 - Real.exp (-2 * r)) * z
    have hmap : γ.map φ = ProbabilityTheory.gaussianReal (Real.exp (-r) * y)
        (Real.sqrt (1 - Real.exp (-2 * r)) ^ 2).toNNReal := by
      have hlin : φ = (Real.exp (-r) * y + ·) ∘
          (Real.sqrt (1 - Real.exp (-2 * r)) * ·) := rfl
      rw [hlin, ← Measure.map_map (by fun_prop) (by fun_prop),
        ProbabilityTheory.gaussianReal_map_const_mul,
        ProbabilityTheory.gaussianReal_map_const_add]
      simp [Real.toNNReal_of_nonneg (sq_nonneg _)]
    have hv_ne : (Real.sqrt (1 - Real.exp (-2 * r)) ^ 2).toNNReal ≠ 0 := by
      intro h0
      have hsq_pos : 0 < Real.sqrt (1 - Real.exp (-2 * r)) ^ 2 := sq_pos_of_ne_zero hb_ne
      rw [← Real.coe_toNNReal _ hsq_pos.le, h0, NNReal.coe_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
    have hac : γ.map φ ≪ γ := by
      rw [hmap]
      exact (ProbabilityTheory.gaussianReal_absolutelyContinuous _ hv_ne).trans
        (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero)
    exact ae_eq_comp (by fun_prop) (hac.ae_eq hfg)

/-- **1D Ornstein–Uhlenbeck realization of `IsPositivelyCurvedDiffusion`**:
for every deterministic starting point $x_0 \in \mathbb{R}$, the Mehler transition density family
`ouDensityLp x₀` on $\gamma = \mathcal{N}(0, 1)$ satisfies `IsPositivelyCurvedDiffusion` with
curvature $\kappa = 1$. -/
theorem isPositivelyCurvedDiffusion_ou (x₀ : ℝ) :
    IsPositivelyCurvedDiffusion (ProbabilityTheory.gaussianReal 0 1)
      ProbabilityTheory.mehlerL2Semigroup (ouDensityLp x₀) 1 := by
  let P := ProbabilityTheory.mehlerL2Semigroup
  have hlog_core : ∀ {t : ℝ}, 0 < t →
      ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t) ∈ ProbabilityTheory.gaussianPolyCore :=
    fun ht ↦ logRealLp_ouDensity_mem_gaussianPolyCore x₀ ht
  have hlog_ae_poly : ∀ {t : ℝ} (ht : 0 < t),
      (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t) : ℝ → ℝ) =ᵐ[γ]
        fun y ↦ (ouLogPoly x₀ t).eval y := fun {t} ht ↦ by
    have hlog_ae : (fun y ↦ Real.log (ouDensityLp x₀ t y)) =ᵐ[γ]
        fun y ↦ (ouLogPoly x₀ t).eval y :=
      (coeFn_ouDensityLp x₀ t).mono fun y hy ↦ by dsimp only; rw [hy, eval_ouLogPoly ht y]
    have hlog_mem : MemLp (fun y ↦ Real.log (ouDensityLp x₀ t y)) 2 γ :=
      (TauCeti.memLp_two_eval_gaussianReal 0 1 (ouLogPoly x₀ t)).ae_eq hlog_ae.symm
    exact (ProbabilityTheory.coeFn_logRealLp hlog_mem).trans hlog_ae
  have hcdPos_log : ∀ {δ t : ℝ}, 0 < δ → δ < t → ∀ r ∈ Set.Icc 0 (t - δ),
      ProbabilityTheory.l2CarreDuChamp P
          (P.realOperator r (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)))
          (P.realOperator r (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))) ≤ᵐ[γ]
        fun y ↦ Real.exp (-2 * 1 * r) *
          ProbabilityTheory.markovL1Op P r
            (ProbabilityTheory.l2CarreDuChampLp P
              (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))
              (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))) y := fun {δ t} hδ hδt r hr ↦ by
    have ht : 0 < t := lt_trans hδ hδt
    have hr_eq : P.realOperator r (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)) =
        P r.toNNReal (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)) := by
      rw [← TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
        Real.coe_toNNReal r hr.1]
    have hcd := ProbabilityTheory.cd_mehlerL2Semigroup_of_mem_gaussianPolyCore
      (hlog_core ht) r.toNNReal
    rw [hr_eq]
    simpa only [Real.coe_toNNReal r hr.1] using hcd
  have hnonneg : IsNonnegCurvedDiffusion γ P (ouDensityLp x₀) :=
    { isSelfAdjoint := ProbabilityTheory.isSelfAdjointSemigroup_mehlerL2Semigroup
      isMarkov := ProbabilityTheory.isMarkovL2Semigroup_mehlerL2Semigroup
      density_nonneg := fun {t} ht ↦
        (coeFn_ouDensityLp x₀ t).mono fun y hy ↦ by rw [hy]; exact (ouDensity_pos ht y).le
      density_integral_one := fun {t} ht ↦ by
        rw [integral_congr_ae (coeFn_ouDensityLp x₀ t)]
        simpa using integral_ouDensity_mul (x₀ := x₀) ht (fun _ ↦ (1 : ℝ))
      semigroup_evolve := fun {δ t} hδ hδt ↦ by
        have hsub : 0 ≤ t - δ := sub_nonneg.mpr hδt
        ext1
        refine (ProbabilityTheory.mehlerL2Semigroup_realOperator_ae hsub (ouDensityLp x₀ δ)).trans
          ?_
        refine (mehler_congr_ae_of_nonneg hsub (coeFn_ouDensityLp x₀ δ)).trans ?_
        have hpt : TauCeti.Probability.mehler (t - δ) (ouDensity x₀ δ) = ouDensity x₀ t := by
          ext x; rw [mehler_ouDensity hδ hsub x, sub_add_cancel]
        rw [hpt]
        exact (coeFn_ouDensityLp x₀ t).symm
      density_mem_domain := fun {t} ht ↦
        ProbabilityTheory.mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3
          (hasPolyGrowthC3_ouDensity x₀ ht) (coeFn_ouDensityLp x₀ t)
      density_sq_mem_domain := fun {t} ht ↦ by
        have hgrow2 := ProbabilityTheory.hasPolyGrowthC3_mul
          (hasPolyGrowthC3_ouDensity x₀ ht) (hasPolyGrowthC3_ouDensity x₀ ht)
        let h := (ProbabilityTheory.memLp_of_hasPolyGrowthC3 hgrow2).toLp
          (fun y ↦ ouDensity x₀ t y * ouDensity x₀ t y)
        refine ⟨h, ProbabilityTheory.mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 hgrow2
          (ProbabilityTheory.memLp_of_hasPolyGrowthC3 hgrow2).coeFn_toLp, ?_⟩
        filter_upwards [(ProbabilityTheory.memLp_of_hasPolyGrowthC3 hgrow2).coeFn_toLp,
          coeFn_ouDensityLp x₀ t] with y hy1 hy2
        rw [hy1, hy2, sq]
      density_pos := fun {t} ht ↦
        (coeFn_ouDensityLp x₀ t).mono fun y hy ↦ by rw [hy]; exact ouDensity_pos ht y
      log_memLp := fun {t} ht ↦ by
        have hlog_ae : (fun y ↦ Real.log (ouDensityLp x₀ t y)) =ᵐ[γ]
            fun y ↦ (ouLogPoly x₀ t).eval y :=
          (coeFn_ouDensityLp x₀ t).mono fun y hy ↦ by dsimp only; rw [hy, eval_ouLogPoly ht y]
        exact (TauCeti.memLp_two_eval_gaussianReal 0 1 (ouLogPoly x₀ t)).ae_eq hlog_ae.symm
      log_mem_domain := fun {t} ht ↦
        (ProbabilityTheory.mem_domain_and_sq_of_mem_gaussianPolyCore (hlog_core ht)).1
      log_sq_mem_domain := fun {t} ht ↦
        (ProbabilityTheory.mem_domain_and_sq_of_mem_gaussianPolyCore (hlog_core ht)).2
      density_mul_log_mem_domain := fun {t} ht ↦ by
        have hgrow := ProbabilityTheory.hasPolyGrowthC3_mul
          (hasPolyGrowthC3_ouDensity x₀ ht)
          (ProbabilityTheory.hasPolyGrowthC3_eval_poly (ouLogPoly x₀ t))
        let h := (ProbabilityTheory.memLp_of_hasPolyGrowthC3 hgrow).toLp
          (fun y ↦ ouDensity x₀ t y * (ouLogPoly x₀ t).eval y)
        refine ⟨h, ProbabilityTheory.mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 hgrow
          (ProbabilityTheory.memLp_of_hasPolyGrowthC3 hgrow).coeFn_toLp, ?_⟩
        filter_upwards [(ProbabilityTheory.memLp_of_hasPolyGrowthC3 hgrow).coeFn_toLp,
          coeFn_ouDensityLp x₀ t, hlog_ae_poly ht] with y hy1 hy2 hy3
        rw [hy1, hy2, hy3]
      realOperator_log_sq_mem_domain := fun {δ t} hδ hδt r hr ↦ by
        have ht : 0 < t := lt_trans hδ hδt
        have hr_eq : P.realOperator r (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)) =
            P r.toNNReal (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)) := by
          rw [← TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
            Real.coe_toNNReal r hr.1]
        rw [hr_eq]
        exact (ProbabilityTheory.mem_domain_and_sq_of_mem_gaussianPolyCore
          (ProbabilityTheory.mehlerL2Semigroup_mem_gaussianPolyCore r.toNNReal (hlog_core ht))).2
      chain_rule_log := fun {t} ht ↦ by
        have hgam_ll := ProbabilityTheory.l2CarreDuChamp_mehlerL2Semigroup_of_hasPolyGrowthC3
          (ProbabilityTheory.hasPolyGrowthC3_eval_poly (ouLogPoly x₀ t))
          (ProbabilityTheory.hasPolyGrowthC3_eval_poly (ouLogPoly x₀ t))
          (hlog_ae_poly ht) (hlog_ae_poly ht)
        have hgam_fl := ProbabilityTheory.l2CarreDuChamp_mehlerL2Semigroup_of_hasPolyGrowthC3
          (hasPolyGrowthC3_ouDensity x₀ ht)
          (ProbabilityTheory.hasPolyGrowthC3_eval_poly (ouLogPoly x₀ t))
          (coeFn_ouDensityLp x₀ t) (hlog_ae_poly ht)
        filter_upwards [hgam_ll, hgam_fl, coeFn_ouDensityLp x₀ t] with y h1 h2 hy
        rw [h1, h2, hy]
        have hfun_eq : ouDensity x₀ t = fun z ↦ Real.exp ((ouLogPoly x₀ t).eval z) := by
          ext z; rw [eval_ouLogPoly ht z, Real.exp_log (ouDensity_pos ht z)]
        have hdf : deriv (ouDensity x₀ t) y =
            ouDensity x₀ t y * deriv (fun z ↦ (ouLogPoly x₀ t).eval z) y := by
          have hd_poly := (ouLogPoly x₀ t).hasDerivAt y
          have hd_exp := HasDerivAt.comp y
            (Real.hasDerivAt_exp (x := (ouLogPoly x₀ t).eval y)) hd_poly
          change HasDerivAt (fun z ↦ Real.exp ((ouLogPoly x₀ t).eval z)) _ y at hd_exp
          rw [← hfun_eq] at hd_exp
          rw [hd_exp.deriv, hd_poly.deriv, hfun_eq]
        have hf_ne : ouDensity x₀ t y ≠ 0 := (ouDensity_pos ht y).ne'
        rw [hdf]
        field_simp [hf_ne]
      cdZero_log := fun {δ t} hδ hδt r hr ↦ by
        have ht : 0 < t := lt_trans hδ hδt
        have hcd := hcdPos_log hδ hδt r hr
        have hgam_nn : 0 ≤ᵐ[γ] ProbabilityTheory.l2CarreDuChampLp P
            (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))
            (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)) := by
          filter_upwards [ProbabilityTheory.coeFn_l2CarreDuChampLp P
            (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))
            (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)),
            ProbabilityTheory.l2CarreDuChamp_mehlerL2Semigroup_of_hasPolyGrowthC3
              (ProbabilityTheory.hasPolyGrowthC3_eval_poly (ouLogPoly x₀ t))
              (ProbabilityTheory.hasPolyGrowthC3_eval_poly (ouLogPoly x₀ t))
              (hlog_ae_poly ht) (hlog_ae_poly ht)] with y hy1 hy2
          rw [Pi.zero_apply, hy1, hy2]
          exact mul_self_nonneg _
        have hnn := ProbabilityTheory.markovL1Op_nonneg
          ProbabilityTheory.isSelfAdjointSemigroup_mehlerL2Semigroup
          ProbabilityTheory.isMarkovL2Semigroup_mehlerL2Semigroup (t := r) hgam_nn
        filter_upwards [hcd, hnn] with y hy1 hy2
        have hexp1 : Real.exp (-2 * 1 * r) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hr.1])
        calc ProbabilityTheory.l2CarreDuChamp P
              (P.realOperator r (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)))
              (P.realOperator r (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))) y
            ≤ Real.exp (-2 * 1 * r) *
                ProbabilityTheory.markovL1Op P r
                  (ProbabilityTheory.l2CarreDuChampLp P
                    (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))
                    (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))) y := hy1
          _ ≤ 1 * ProbabilityTheory.markovL1Op P r
                (ProbabilityTheory.l2CarreDuChampLp P
                  (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))
                  (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t))) y :=
              mul_le_mul_of_nonneg_right hexp1 hy2
          _ = _ := one_mul _
      tendsto_var_deterministic := fun {t} ht ↦ by
        set c₁ := Real.exp (-t) * x₀ / (1 - Real.exp (-2 * t))
        set c₂ := -Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))
        set c₀ := Real.log ((Real.sqrt (1 - Real.exp (-2 * t)))⁻¹) -
          Real.exp (-2 * t) * x₀ ^ 2 / (2 * (1 - Real.exp (-2 * t)))
        let V : ℝ → ℝ := fun δ ↦
          (Real.exp (-(t - δ)) * c₁) ^ 2 * (1 - Real.exp (-2 * δ)) +
            4 * (Real.exp (-(t - δ)) * c₁) * (Real.exp (-2 * (t - δ)) * c₂) *
              (Real.exp (-δ) * x₀) * (1 - Real.exp (-2 * δ)) +
            (Real.exp (-2 * (t - δ)) * c₂) ^ 2 *
              (2 * (1 - Real.exp (-2 * δ)) ^ 2 +
                4 * (Real.exp (-δ) * x₀) ^ 2 * (1 - Real.exp (-2 * δ)))
        have hV_cont : Continuous V := by dsimp [V]; fun_prop
        have hV0 : V 0 = 0 := by dsimp [V]; simp [Real.exp_zero]
        have hV_tendsto : Tendsto V (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto V (𝓝[>] 0) (𝓝 (V 0)) :=
            hV_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rwa [hV0] at h1
        refine hV_tendsto.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
        have hδ0 : 0 < δ := hδ.1
        have hsub : 0 ≤ t - δ := sub_nonneg.mpr hδ.2.le
        have hmeas_eq : γ.withDensity (fun y ↦ ENNReal.ofReal (ouDensityLp x₀ δ y)) =
            ProbabilityTheory.gaussianReal (Real.exp (-δ) * x₀) (ouVar δ) := by
          rw [← withDensity_ouDensity hδ0]
          exact withDensity_congr_ae ((coeFn_ouDensityLp x₀ δ).mono fun y hy ↦ by
            dsimp only; rw [hy])
        let r := t - δ
        have hmeh_poly : ∀ y : ℝ,
            TauCeti.Probability.mehler r (fun z ↦ (ouLogPoly x₀ t).eval z) y =
              (c₀ + c₂ * (1 - Real.exp (-2 * r))) +
                (Real.exp (-r) * c₁) * y + (Real.exp (-2 * r) * c₂) * y ^ 2 := fun y ↦ by
          rw [TauCeti.Probability.mehler_def]
          set k₀ := c₀ + Real.exp (-r) * c₁ * y + Real.exp (-2 * r) * c₂ * y ^ 2
          set k₁ := c₁ * Real.sqrt (1 - Real.exp (-2 * r)) +
            2 * c₂ * Real.exp (-r) * y * Real.sqrt (1 - Real.exp (-2 * r))
          set k₂ := c₂ * (1 - Real.exp (-2 * r))
          have hpoly_eq : ∀ z : ℝ,
              (ouLogPoly x₀ t).eval (Real.exp (-r) * y + Real.sqrt (1 - Real.exp (-2 * r)) * z) =
                (k₀ + k₁ * z) + k₂ * z ^ 2 := fun z ↦ by
            dsimp [ouLogPoly, k₀, k₁, k₂, c₀, c₁, c₂]
            simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
            have hsr : Real.sqrt (1 - Real.exp (-2 * r)) ^ 2 = 1 - Real.exp (-2 * r) :=
              Real.sq_sqrt (by
                have hexp : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
                linarith)
            have her2 : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by
              rw [sq, ← Real.exp_add]; ring_nf
            linear_combination (c₂ * z ^ 2) * hsr + (c₂ * y ^ 2) * her2
          simp_rw [hpoly_eq]
          have hi1 : Integrable (fun z : ℝ ↦ z) γ :=
            (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
          have hi2 : Integrable (fun z : ℝ ↦ z ^ 2) γ :=
            (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
          have hi01 : Integrable (fun z : ℝ ↦ k₀ + k₁ * z) γ :=
            Integrable.add (integrable_const k₀) (hi1.const_mul k₁)
          rw [integral_add hi01 (hi2.const_mul k₂),
            integral_add (integrable_const k₀) (hi1.const_mul k₁),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul, ProbabilityTheory.integral_id_gaussianReal, mul_zero, add_zero,
            integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]
          simp only [NNReal.coe_one, k₀, k₂]
          ring
        have hae_γ : (P.realOperator r (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)) : ℝ → ℝ)
            =ᵐ[γ] fun y ↦ ((Real.exp (-r) * c₁) * y + (Real.exp (-2 * r) * c₂) * y ^ 2) +
              (c₀ + c₂ * (1 - Real.exp (-2 * r))) := by
          filter_upwards [ProbabilityTheory.mehlerL2Semigroup_realOperator_ae hsub
            (ProbabilityTheory.logRealLp γ (ouDensityLp x₀ t)),
            mehler_congr_ae_of_nonneg hsub (hlog_ae_poly ht)] with y h1 h2
          rw [h1, h2, hmeh_poly y]; ring
        have hac_δ : ProbabilityTheory.gaussianReal (Real.exp (-δ) * x₀) (ouVar δ) ≪ γ :=
          (ProbabilityTheory.gaussianReal_absolutelyContinuous _ (ouVar_ne_zero hδ0)).trans
            (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero)
        symm
        rw [hmeas_eq, ProbabilityTheory.variance_congr (hac_δ.ae_eq hae_γ)]
        have hquad_meas : AEStronglyMeasurable
            (fun y : ℝ ↦ (Real.exp (-r) * c₁) * y + (Real.exp (-2 * r) * c₂) * y ^ 2)
            (ProbabilityTheory.gaussianReal (Real.exp (-δ) * x₀) (ouVar δ)) := by fun_prop
        rw [ProbabilityTheory.variance_add_const hquad_meas _,
          variance_quad_gaussianReal _ _ _ _, coe_ouVar hδ0] }
  exact
    { toIsNonnegCurvedDiffusion := hnonneg
      curvature_pos := zero_lt_one
      cdPos_log := hcdPos_log
      cdPos_core := ⟨ProbabilityTheory.gaussianPolyCore,
        ProbabilityTheory.dense_gaussianPolyCore,
        fun s _ hg ↦ ProbabilityTheory.mehlerL2Semigroup_mem_gaussianPolyCore s hg,
        fun _ hg ↦ ProbabilityTheory.mem_domain_and_sq_of_mem_gaussianPolyCore hg,
        fun _ hg s ↦ ProbabilityTheory.cd_mehlerL2Semigroup_of_mem_gaussianPolyCore hg s,
        fun g _ ↦ ProbabilityTheory.tendsto_mehlerL2Semigroup_atTop g⟩ }

private lemma measureReal_sub_le_tvProfile_ou {x₀ t : ℝ} (ht : 0 < t) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (ProbabilityTheory.gaussianReal (Real.exp (-t) * x₀) (ouVar t)).real A - γ.real A ≤
      tvProfile γ (ouDensityLp x₀) t := by
  rw [tvProfile_def, tvDistProb_withDensity_eq_densityTV]
  have hmeas_eq : γ.withDensity (fun y ↦ ENNReal.ofReal (ouDensityLp x₀ t y)) =
      ProbabilityTheory.gaussianReal (Real.exp (-t) * x₀) (ouVar t) := by
    rw [← withDensity_ouDensity ht]
    exact withDensity_congr_ae ((coeFn_ouDensityLp x₀ t).mono fun y hy ↦ by dsimp only; rw [hy])
  rw [← hmeas_eq]
  have hf0 : 0 ≤ᵐ[γ] (ouDensityLp x₀ t : ℝ → ℝ) :=
    (coeFn_ouDensityLp x₀ t).mono fun y hy ↦ by rw [hy]; exact (ouDensity_pos ht y).le
  have hf_int : Integrable (ouDensityLp x₀ t : ℝ → ℝ) γ :=
    (Lp.memLp (ouDensityLp x₀ t)).integrable one_le_two
  have hf1 : ∫ y, ouDensityLp x₀ t y ∂γ = 1 :=
    (isPositivelyCurvedDiffusion_ou x₀).density_integral_one ht
  exact InformationTheory.measureReal_withDensity_sub_le_densityTV hf0 hf_int hf1 hA

private lemma nonempty_tmix_set_ou (x₀ : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    { t : ℝ | 0 < t ∧ tvProfile γ (ouDensityLp x₀) t ≤ ε }.Nonempty := by
  have hpos_diff := isPositivelyCurvedDiffusion_ou x₀
  refine mixingLevelSet_nonempty hpos_diff.isSelfAdjoint hpos_diff.isMarkov one_pos
    hpos_diff.isSpectralGap hpos_diff.density_nonneg hpos_diff.density_integral_one
    (fun {s} hs ↦ ?_) hpos_diff.semigroup_evolve hε0 hε1
  obtain ⟨h, _, hh_ae⟩ := hpos_diff.density_mul_log_mem_domain hs
  have hlog_ae := ProbabilityTheory.coeFn_logRealLp (hpos_diff.log_memLp hs)
  refine ((Lp.memLp h).integrable one_le_two).congr ?_
  filter_upwards [hh_ae, hlog_ae] with y hy1 hy2
  rw [hy1, hy2]

private lemma gaussianReal_real_Icc_le_length {a b : ℝ} (hab : a ≤ b) :
    γ.real (Set.Icc a b) ≤ b - a := by
  rw [Measure.real, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero]
  have hint_nn : 0 ≤ ∫ y in Set.Icc a b, ProbabilityTheory.gaussianPDFReal 0 1 y :=
    setIntegral_nonneg measurableSet_Icc fun y _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y
  rw [ENNReal.toReal_ofReal hint_nn]
  have hpdf_le : ∀ y ∈ Set.Icc a b, ProbabilityTheory.gaussianPDFReal 0 1 y ≤ 1 := fun y _ ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
      linarith [Real.two_le_pi]
    have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi
    have hexp_le : Real.exp (-y ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
        zero_le_two)
    exact (mul_le_mul hinv_le hexp_le (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hle_const := setIntegral_mono_on
    ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn)
    (integrableOn_const (hs := Real.volume_Icc ▸ ENNReal.ofReal_ne_top))
    measurableSet_Icc hpdf_le
  refine hle_const.trans_eq ?_
  simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma gaussianReal_real_ball_ge_one_sub_var (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    1 - (v : ℝ) / δ ^ 2 ≤ (ProbabilityTheory.gaussianReal m v).real (Set.Icc (m - δ) (m + δ)) := by
  let ν := ProbabilityTheory.gaussianReal m v
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := ν) (ProbabilityTheory.memLp_id_gaussianReal 2) hδ
  rw [ProbabilityTheory.variance_id_gaussianReal] at hcheb
  simp only [id_eq] at hcheb
  rw [ProbabilityTheory.integral_id_gaussianReal] at hcheb
  have hcompl_sub : (Set.Icc (m - δ) (m + δ))ᶜ ⊆ {y : ℝ | δ ≤ |y - m|} := fun y hy ↦ by
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
    change δ ≤ |y - m|
    rcases hy with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hcompl_le : ν.real (Set.Icc (m - δ) (m + δ))ᶜ ≤ (v : ℝ) / δ ^ 2 := by
    have hm_le := (measure_mono hcompl_sub).trans hcheb
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hprob := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Icc (a := m - δ) (b := m + δ))
  linarith

/-- **Strict positivity of the Ornstein–Uhlenbeck mixing time (`tmix_ou_pos`)**:
for every starting point $x_0 \in \mathbb{R}$ and every $\varepsilon \in (0, 1/2)$,
$0 < \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$ and
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{\varepsilon^2}$, certifying that the main
$t_0 > 0$ branch of `th_main` and `th_positive` is genuinely exercised. -/
theorem tmix_ou_pos (x₀ : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    0 < tmix (ProbabilityTheory.gaussianReal 0 1) (ouDensityLp x₀) (1 - ε) ∧
      wmix (ProbabilityTheory.gaussianReal 0 1) (ouDensityLp x₀) ε ≤ 3 / ε ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [tmix_def]
    let δ := ε / 6
    have hδ_pos : 0 < δ := by positivity
    let η := ε * δ ^ 2 / 4
    have hη_pos : 0 < η := by positivity
    have hlb : ∀ s ∈ { t : ℝ | 0 < t ∧ tvProfile γ (ouDensityLp x₀) t ≤ 1 - ε }, η ≤ s := by
      intro s ⟨hs0, hstv⟩
      by_contra hlt
      push Not at hlt
      set m := Real.exp (-s) * x₀
      have hν_ge := gaussianReal_real_ball_ge_one_sub_var m (ouVar s) hδ_pos
      rw [coe_ouVar hs0] at hν_ge
      have h1_sub_le : 1 - Real.exp (-2 * s) ≤ 2 * s := by
        linarith [Real.add_one_le_exp (-2 * s)]
      have hvar_lt : (1 - Real.exp (-2 * s)) / δ ^ 2 < ε / 2 := by
        have h2s : 2 * s < ε * δ ^ 2 / 2 := by dsimp [η] at hlt; linarith
        calc (1 - Real.exp (-2 * s)) / δ ^ 2 ≤ (2 * s) / δ ^ 2 :=
              div_le_div_of_nonneg_right h1_sub_le (sq_nonneg δ)
          _ < (ε * δ ^ 2 / 2) / δ ^ 2 :=
              div_lt_div_of_pos_right h2s (sq_pos_of_pos hδ_pos)
          _ = ε / 2 := by field_simp [hδ_pos.ne']
      have hγ_le : γ.real (Set.Icc (m - δ) (m + δ)) ≤ ε / 3 := by
        calc γ.real (Set.Icc (m - δ) (m + δ)) ≤ (m + δ) - (m - δ) :=
              gaussianReal_real_Icc_le_length (by linarith)
          _ = ε / 3 := by dsimp [δ]; ring
      have hdiff_le := measureReal_sub_le_tvProfile_ou (x₀ := x₀) hs0
        (measurableSet_Icc (a := m - δ) (b := m + δ))
      linarith
    exact lt_of_lt_of_le hη_pos
      (le_csInf (nonempty_tmix_set_ou x₀ (by linarith) (by linarith)) hlb)
  · simpa only [one_mul] using th_positive (isPositivelyCurvedDiffusion_ou x₀) hε0 hε_half

/-- **Divergence of mixing times along $x_n = n + 1 \to \infty$ (`tendsto_tmix_ou_atTop`)**:
as the deterministic starting state $x_n = n + 1 \to \infty$, the Ornstein–Uhlenbeck mixing time
$\mathrm{t}_{\mathrm{mix}}^{(n)}(1/2)$ diverges to $+\infty$. -/
theorem tendsto_tmix_ou_atTop :
    Tendsto
      (fun n : ℕ ↦ tmix (ProbabilityTheory.gaussianReal 0 1) (ouDensityLp ((n : ℝ) + 1)) (1 / 2))
      atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let M := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (8 * Real.exp M)
  refine ⟨N, fun n hn ↦ ?_⟩
  let x₀ : ℝ := (n : ℝ) + 1
  have hx₀_ge : 8 * Real.exp M ≤ x₀ := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    dsimp [x₀]; linarith
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  rw [tmix_def]
  refine (le_max_left B 1).trans (le_csInf (nonempty_tmix_set_ou x₀ hhalf_pos hhalf_lt) ?_)
  intro t ⟨ht0, httv⟩
  by_contra hlt
  push Not at hlt
  set m := Real.exp (-t) * x₀
  have hm_gt : 8 < m := by
    have hexp_gt : Real.exp (-M) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
    calc (8 : ℝ) = Real.exp (-M) * (8 * Real.exp M) := by
          rw [← mul_left_comm, ← Real.exp_add]; simp
      _ ≤ Real.exp (-M) * x₀ := mul_le_mul_of_nonneg_left hx₀_ge (Real.exp_nonneg _)
      _ < Real.exp (-t) * x₀ := mul_lt_mul_of_pos_right hexp_gt (by positivity)
  have hν_ge := gaussianReal_real_ball_ge_one_sub_var m (ouVar t) (δ := 2) two_pos
  rw [coe_ouVar ht0] at hν_ge
  have hvar_le_one : 1 - Real.exp (-2 * t) ≤ 1 := by linarith [Real.exp_pos (-2 * t)]
  have hν_three_fourths : 3 / 4 ≤
      (ProbabilityTheory.gaussianReal m (ouVar t)).real (Set.Icc (m - 2) (m + 2)) := by
    have hdiv : (1 - Real.exp (-2 * t)) / (2 : ℝ) ^ 2 ≤ 1 / 4 := by
      calc (1 - Real.exp (-2 * t)) / (2 : ℝ) ^ 2 ≤ 1 / (2 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hvar_le_one (by positivity)
        _ = 1 / 4 := by norm_num
    linarith
  have hγ_cheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := γ) (ProbabilityTheory.memLp_id_gaussianReal 2) (c := 6) (by positivity)
  rw [ProbabilityTheory.variance_id_gaussianReal] at hγ_cheb
  simp only [id_eq] at hγ_cheb
  rw [ProbabilityTheory.integral_id_gaussianReal] at hγ_cheb
  simp only [sub_zero, NNReal.coe_one] at hγ_cheb
  have hsub_tail : Set.Icc (m - 2) (m + 2) ⊆ {y : ℝ | 6 ≤ |y|} := fun y hy ↦ by
    rw [Set.mem_Icc] at hy
    change 6 ≤ |y|
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hγ_le : γ.real (Set.Icc (m - 2) (m + 2)) ≤ 1 / 36 := by
    have hm_le := (measure_mono hsub_tail).trans hγ_cheb
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_le
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    norm_num at htr
    exact htr
  have hdiff_le := measureReal_sub_le_tvProfile_ou (x₀ := x₀) ht0
    (measurableSet_Icc (a := m - 2) (b := m + 2))
  linarith

/-- **Total-variation cutoff for the 1D Ornstein–Uhlenbeck process (`hasCutoff_ou_seq`)**:
along deterministic initial states $x_n = n + 1 \to \infty$, the Ornstein–Uhlenbeck diffusion
exhibits total-variation cutoff (`HasCutoff`), exercising both `cutoff_positive` and `co_main`. -/
theorem hasCutoff_ou_seq :
    HasCutoff (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1)
      (fun n : ℕ ↦ ouDensityLp ((n : ℝ) + 1)) := by
  refine cutoff_positive (κ := fun _ ↦ 1) (fun n ↦ isPositivelyCurvedDiffusion_ou ((n : ℝ) + 1)) ?_
  exact ⟨1 / 2, by norm_num, by simpa only [one_mul] using tendsto_tmix_ou_atTop⟩

end OrnsteinUhlenbeckRealization

end Papers.arxiv_2501_01304
