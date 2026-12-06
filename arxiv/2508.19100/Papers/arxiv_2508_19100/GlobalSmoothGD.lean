/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Iannelli, "Adaptive control
   mechanisms in gradient descent algorithms", arXiv:2508.19100,
   https://arxiv.org/abs/2508.19100. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19100.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.FirstOrder.DescentRecurrence

/-!
# Lyapunov Analysis of Gradient Descent for Globally Smooth Convex Functions

Formalization of the Euclidean Pythagoras identity (`main.tex:134`), Beck's Bregman cocoercivity
lower bound, gradient norm monotonicity along gradient descent
(`main.tex:522`), and the time-varying stepsize Lyapunov and $\mathcal{O}(1/k)$ convergence rate
theorems from Andrea Iannelli, "Adaptive control mechanisms in
gradient descent algorithms" (`arXiv:2508.19100`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_19100.pythagoras_identity`: Euclidean Pythagoras identity
  $\|u\|^2 = \|u - v\|^2 - \|v\|^2 + 2\langle u, v \rangle$.
* `Papers.arxiv_2508_19100.bregman_lower_bound_of_hasLipschitzGrad`: Bregman cocoercivity lower
  bound (Lemma 4, `main.tex:478-485`, Beck 2017 Theorem 5.8).
* `Papers.arxiv_2508_19100.norm_gradient_gd_succ_sq_le`: gradient norm monotonicity along GD for
  stepsizes $0 \le \alpha_k \le 2 / L_{\mathrm{s}}$ (Teboulle–Vaisbourd 2022 Lemma 2).
* `Papers.arxiv_2508_19100.lyapunovSmooth_sub_le_of_mem_Ioo`,
  `Papers.arxiv_2508_19100.lyapunovSmooth_sub_le_golden`: one-step quadratic distance Lyapunov
  decrease for $L_{\mathrm{s}} \alpha_k \in (0, 2)$ and the strengthened
  $(1 + \alpha_k L_{\mathrm{s}})$ factor on $L_{\mathrm{s}} \alpha_k \in (0, (1 + \sqrt{5})/2]$.
* `Papers.arxiv_2508_19100.lyapunovSmooth_antitone`,
  `Papers.arxiv_2508_19100.norm_sub_minimizer_le_of_hasLipschitzGrad`: monotonicity of
  $V^{\mathrm{s}}_k(x^\star)$ and uniform iterate boundedness
  $\|x_k - x^\star\| \le \|x_0 - x^\star\|$.
* `Papers.arxiv_2508_19100.exists_stepsize_bounds_of_limsup_liminf`: extraction of uniform
  bounds $\alpha_{\min} \le \alpha_k$ and $L_{\mathrm{s}} \alpha_k \le \beta_{\max} < 2$ from
  $L_{\mathrm{s}} \alpha_k \in (0, 2)$, $\limsup_{k\to\infty} L_{\mathrm{s}} \alpha_k \ne 2$, and
  $\liminf_{k\to\infty} \alpha_k \ne 0$.
* `Papers.arxiv_2508_19100.optGap_le_of_hasLipschitzGrad`: $\mathcal{O}(1/k)$ optimality gap
  rate.
* `Papers.arxiv_2508_19100.norm_gradient_le_of_hasLipschitzGrad`: $\mathcal{O}(1/k)$ gradient
  norm convergence rate.
* `Papers.arxiv_2508_19100.norm_gradient_le_sqrt_of_hasLipschitzGrad`: $\mathcal{O}(1/\sqrt{k})$
  gradient norm bound from Appendix Eq. `(42)` (`main.tex:581`).
* `Papers.arxiv_2508_19100.globalSmoothGD_nonvacuous`: joint non-vacuity witness on
  $\mathbb{R}$.

## Source correspondence

From `main.tex` (`arXiv:2508.19100v1`):

* `main.tex:134`: `pythagoras_identity`.
* Lemma 4 (`main.tex:478-485`, citing Beck 2017 Theorem 5.8):
  `bregman_lower_bound_of_hasLipschitzGrad`.
* `main.tex:522-524` (citing Teboulle–Vaisbourd 2022 Lemma 2): `norm_gradient_gd_succ_sq_le`.
* Theorem 1 (`main.tex:189-207`, Eqs. `(8a)`–`(8c)`): `lyapunovSmooth_sub_le_of_mem_Ioo`,
  `lyapunovSmooth_sub_le_golden`, `lyapunovSmooth_antitone`,
  `norm_sub_minimizer_le_of_hasLipschitzGrad`, `optGap_le_of_hasLipschitzGrad`,
  `norm_gradient_le_of_hasLipschitzGrad`, `norm_gradient_le_sqrt_of_hasLipschitzGrad`.

## Formalization Notes

1. In Eq. `(8a)` (`main.tex:198`), the step from `main.tex:511` to `main.tex:528`
   replaces $-\frac{\alpha_k}{L_{\mathrm{s}}}(1 + \alpha_k L_{\mathrm{s}} -
   (\alpha_k L_{\mathrm{s}})^2)\|\nabla f(x_k)\|^2$ with $-\frac{\alpha_k}{L_{\mathrm{s}}}
   (1 + \alpha_k L_{\mathrm{s}} - (\alpha_k L_{\mathrm{s}})^2)\|\nabla f(x_{k+1})\|^2$, which
   holds when $1 + \alpha_k L_{\mathrm{s}} - (\alpha_k L_{\mathrm{s}})^2 \ge 0$ (i.e.
   $L_{\mathrm{s}}\alpha_k \in (0, (1+\sqrt{5})/2]$), whereas for
   $L_{\mathrm{s}}\alpha_k \in ((1+\sqrt{5})/2, 2)$ the universal decrease bound holds with
   coefficient $-\frac{\alpha_k}{L_{\mathrm{s}}}(2 - \alpha_k L_{\mathrm{s}})$ (see
   `README.md#formalization-notes`).
2. In the Appendix proof of Eq. `(8c)` (`main.tex:200`), the bound at
   `main.tex:581` (Eq. `(42)`) gives $\|\nabla f(x_n)\|^2 \le \frac{L_{\mathrm{s}}^2
   \|x_0 - x^\star\|^2}{c_2^2 n}$, which implies only $\mathcal{O}(1/\sqrt{k})$ decay
   (`norm_gradient_le_sqrt_of_hasLipschitzGrad`) rather than the claimed $\mathcal{O}(1/k)$ rate.
   `norm_gradient_le_of_hasLipschitzGrad` establishes the full $\mathcal{O}(1/k)$ rate via a
   weighted telescoping Lyapunov-objective argument.
3. In Eq. `(8c)` (`main.tex:200`), $k \ge 1$ is required so that division by $k$ is
   well-posed, and the rate bounds rely on
   the asymptotic non-degeneracy hypotheses stated at `main.tex:187`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_19100

section GlobalSmoothAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Euclidean Pythagoras identity** (`main.tex:134`):
$\|u\|^2 = \|u - v\|^2 - \|v\|^2 + 2 \langle u, v \rangle$. -/
theorem pythagoras_identity (u v : E) :
    ‖u‖ ^ 2 = ‖u - v‖ ^ 2 - ‖v‖ ^ 2 + 2 * ⟪u, v⟫ := by
  rw [norm_sub_sq_real]
  ring

/-- **Bregman cocoercivity lower bound** (Lemma 4, `main.tex:478-485`, Beck 2017 Theorem 5.8):
for any convex and $L_{\mathrm{s}}$-smooth function $f$ ($L_{\mathrm{s}} > 0$),
$f(y) \ge f(x) + \langle \nabla f(x), y - x \rangle +
\frac{1}{2L_{\mathrm{s}}}\|\nabla f(y) - \nabla f(x)\|^2$. -/
theorem bregman_lower_bound_of_hasLipschitzGrad {L_s : ℝ} {f : E → ℝ}
    (hLs : 0 < L_s) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_s f (gradient f)) (x y : E) :
    f x + ⟪gradient f x, y - x⟫ + (1 / (2 * L_s)) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y := by
  have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLs hf
    (fun z ↦ hsmooth.hasFDerivAt z)
    (fun u v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq u v) x y
  linarith

/-- **Gradient norm monotonicity along gradient descent** (Teboulle–Vaisbourd 2022 Lemma 2,
`main.tex:522`): for a convex $L_{\mathrm{s}}$-smooth function $f$ ($L_{\mathrm{s}} > 0$) and a
gradient descent sequence with $0 \le \alpha_k \le 2 / L_{\mathrm{s}}$,
$\|\nabla f(x_{k+1})\|^2 \le \|\nabla f(x_k)\|^2$. -/
theorem norm_gradient_gd_succ_sq_le {L_s : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    (hLs : 0 < L_s) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_s f (gradient f))
    (hgd : IsGDSeq f α x) {k : ℕ} (hα0 : 0 ≤ α k) (hα2 : α k ≤ 2 / L_s) :
    ‖gradient f (x (k + 1))‖ ^ 2 ≤ ‖gradient f (x k)‖ ^ 2 := by
  rcases hα0.eq_or_lt with h0 | hpos
  · have hxeq : x (k + 1) = x k := by simp [isGDSeq_iff.mp hgd k, ← h0]
    rw [hxeq]
  · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLs hf
      (fun z ↦ hsmooth.hasFDerivAt z)
      (fun u v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq u v) (x k) (x (k + 1))
    have hdiff : x k - x (k + 1) = α k • gradient f (x k) := by
      rw [isGDSeq_iff.mp hgd k]; abel
    have hinner_eq : ⟪gradient f (x k) - gradient f (x (k + 1)), x k - x (k + 1)⟫ =
        α k * ⟪gradient f (x k) - gradient f (x (k + 1)), gradient f (x k)⟫ := by
      rw [hdiff, inner_smul_right]
    rw [hinner_eq] at hbh
    have hexp : ‖gradient f (x (k + 1))‖ ^ 2 =
        ‖gradient f (x k)‖ ^ 2 -
          2 * ⟪gradient f (x k) - gradient f (x (k + 1)), gradient f (x k)⟫ +
          ‖gradient f (x k) - gradient f (x (k + 1))‖ ^ 2 := by
      have hsub : gradient f (x (k + 1)) =
          gradient f (x k) - (gradient f (x k) - gradient f (x (k + 1))) := by abel
      calc
        ‖gradient f (x (k + 1))‖ ^ 2
            = ‖gradient f (x k) - (gradient f (x k) - gradient f (x (k + 1)))‖ ^ 2 := by
                rw [← hsub]
        _ = ‖gradient f (x k)‖ ^ 2 -
              2 * ⟪gradient f (x k), gradient f (x k) - gradient f (x (k + 1))⟫ +
              ‖gradient f (x k) - gradient f (x (k + 1))‖ ^ 2 := norm_sub_sq_real _ _
        _ = ‖gradient f (x k)‖ ^ 2 -
              2 * ⟪gradient f (x k) - gradient f (x (k + 1)), gradient f (x k)⟫ +
              ‖gradient f (x k) - gradient f (x (k + 1))‖ ^ 2 := by
                rw [real_inner_comm (gradient f (x k))]
    have hmul : α k * L_s ≤ 2 := (le_div_iff₀ hLs).mp hα2
    have hprod_pos : 0 < α k * L_s := mul_pos hpos hLs
    have hinner_nonneg :
        0 ≤ ⟪gradient f (x k) - gradient f (x (k + 1)), gradient f (x k)⟫ := by
      have hsq :
          0 ≤ α k * L_s * ⟪gradient f (x k) - gradient f (x (k + 1)), gradient f (x k)⟫ := by
        linarith [sq_nonneg ‖gradient f (x k) - gradient f (x (k + 1))‖]
      exact nonneg_of_mul_nonneg_right hsq hprod_pos
    have hkey : ‖gradient f (x k) - gradient f (x (k + 1))‖ ^ 2 ≤
        2 * ⟪gradient f (x k) - gradient f (x (k + 1)), gradient f (x k)⟫ := by
      nlinarith
    linarith

/-- One-step quadratic distance Lyapunov identity along gradient descent (`main.tex:494`). -/
private lemma lyapunovSmooth_sub_eq {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    (hgd : IsGDSeq f α x) (xstar : E) (k : ℕ) :
    lyapunovSmooth x xstar (k + 1) - lyapunovSmooth x xstar k =
      -2 * α k * ⟪gradient f (x k), x k - xstar⟫ + (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
  have hstep : x (k + 1) - xstar = (x k - xstar) - α k • gradient f (x k) := by
    rw [isGDSeq_iff.mp hgd k]; abel
  rw [lyapunovSmooth_apply, lyapunovSmooth_apply, hstep, norm_sub_sq_real,
    inner_smul_right, real_inner_comm (x k - xstar), norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- **One-step Lyapunov decrease on $L_{\mathrm{s}}\alpha_k \in (0, 2)$**: for any convex
$L_{\mathrm{s}}$-smooth function $f$ ($L_{\mathrm{s}} > 0$), minimizer $x^\star \in X^\star$, and
gradient descent sequence with $L_{\mathrm{s}} \alpha_k \in (0, 2)$,
$V^{\mathrm{s}}_{k+1}(x^\star) - V^{\mathrm{s}}_k(x^\star) \le
-\frac{\alpha_k}{L_{\mathrm{s}}}(2 - \alpha_k L_{\mathrm{s}})\|\nabla f(x_{k+1})\|^2$. -/
theorem lyapunovSmooth_sub_le_of_mem_Ioo {L_s : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hLs : 0 < L_s) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_s f (gradient f))
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) {k : ℕ}
    (hα : L_s * α k ∈ Ioo (0 : ℝ) 2) :
    lyapunovSmooth x xstar (k + 1) - lyapunovSmooth x xstar k ≤
      -(α k / L_s) * (2 - α k * L_s) * ‖gradient f (x (k + 1))‖ ^ 2 := by
  have hα_pos : 0 < α k := (mul_pos_iff_of_pos_left hLs).mp hα.1
  have hα_le : α k ≤ 2 / L_s := (le_div_iff₀' hLs).mpr hα.2.le
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLs hf
    (fun z ↦ hsmooth.hasFDerivAt z)
    (fun u v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq u v) (x k) xstar
  rw [gradient_eq_zero_of_mem_minimizerSet hxstar, sub_zero] at hbh
  have hmon := norm_gradient_gd_succ_sq_le hLs hf hsmooth hgd hα_pos.le hα_le
  have hid := lyapunovSmooth_sub_eq hgd xstar k
  have hcoeff_nonneg : 0 ≤ (α k / L_s) * (2 - α k * L_s) := by
    have : 0 < 2 - α k * L_s := by linarith [hα.2]
    positivity
  have hstep1 : -2 * α k * ⟪gradient f (x k), x k - xstar⟫ ≤
      -(2 * α k / L_s) * ‖gradient f (x k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 2 * α k / L_s)
    have hcancel : (2 * α k / L_s) * (L_s * ⟪gradient f (x k), x k - xstar⟫) =
        2 * α k * ⟪gradient f (x k), x k - xstar⟫ := by
      field_simp [hLs.ne']
    linarith
  have hstep2 : -(2 * α k / L_s) * ‖gradient f (x k)‖ ^ 2 + (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 =
      -((α k / L_s) * (2 - α k * L_s)) * ‖gradient f (x k)‖ ^ 2 := by
    field_simp [hLs.ne']
    ring
  have hstep3 : -((α k / L_s) * (2 - α k * L_s)) * ‖gradient f (x k)‖ ^ 2 ≤
      -((α k / L_s) * (2 - α k * L_s)) * ‖gradient f (x (k + 1))‖ ^ 2 :=
    mul_le_mul_of_nonpos_left hmon (neg_nonpos.mpr hcoeff_nonneg)
  linarith

/-- **Strengthened one-step Lyapunov decrease**: whenever
$L_{\mathrm{s}}\alpha_k \in (0, 2)$ and
$0 \le 1 + \alpha_k L_{\mathrm{s}} - (\alpha_k L_{\mathrm{s}})^2$
(in particular for $L_{\mathrm{s}}\alpha_k \in (0, (1 + \sqrt{5})/2]$),
$V^{\mathrm{s}}_{k+1}(x^\star) - V^{\mathrm{s}}_k(x^\star) \le
-\frac{\alpha_k}{L_{\mathrm{s}}}(2 - \alpha_k L_{\mathrm{s}})
(1 + \alpha_k L_{\mathrm{s}})\|\nabla f(x_{k+1})\|^2$. -/
theorem lyapunovSmooth_sub_le_golden {L_s : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hLs : 0 < L_s) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_s f (gradient f))
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) {k : ℕ}
    (hα : L_s * α k ∈ Ioo (0 : ℝ) 2)
    (hgold : 0 ≤ 1 + α k * L_s - (α k * L_s) ^ 2) :
    lyapunovSmooth x xstar (k + 1) - lyapunovSmooth x xstar k ≤
      -(α k / L_s) * (2 - α k * L_s) * (1 + α k * L_s) * ‖gradient f (x (k + 1))‖ ^ 2 := by
  have hα_pos : 0 < α k := (mul_pos_iff_of_pos_left hLs).mp hα.1
  have hα_le : α k ≤ 2 / L_s := (le_div_iff₀' hLs).mpr hα.2.le
  have hbreg1 := bregman_lower_bound_of_hasLipschitzGrad hLs hf hsmooth (x k) xstar
  rw [gradient_eq_zero_of_mem_minimizerSet hxstar, zero_sub, norm_neg] at hbreg1
  have hstar_sub : xstar - x k = -(x k - xstar) := by abel
  rw [hstar_sub, inner_neg_right] at hbreg1
  have hbreg2 := bregman_lower_bound_of_hasLipschitzGrad hLs hf hsmooth xstar (x (k + 1))
  rw [gradient_eq_zero_of_mem_minimizerSet hxstar, inner_zero_left, sub_zero, add_zero] at hbreg2
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))
  have hstep_x : x (k + 1) - x k = -(α k • gradient f (x k)) := by
    rw [isGDSeq_iff.mp hgd k]; abel
  have hinner_step : ⟪gradient f (x k), x (k + 1) - x k⟫ = -α k * ‖gradient f (x k)‖ ^ 2 := by
    rw [hstep_x, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_step : ‖x (k + 1) - x k‖ ^ 2 = (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
    rw [hstep_x, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hinner_step, hnorm_step] at hdesc
  have hid := lyapunovSmooth_sub_eq hgd xstar k
  have hmon := norm_gradient_gd_succ_sq_le hLs hf hsmooth hgd hα_pos.le hα_le
  have h1 : -2 * α k * ⟪gradient f (x k), x k - xstar⟫ ≤
      -2 * α k * (f (x k) - f xstar) - (α k / L_s) * ‖gradient f (x k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbreg1 (by positivity : 0 ≤ 2 * α k)
    have hcancel : 2 * α k * (1 / (2 * L_s) * ‖gradient f (x k)‖ ^ 2) =
        (α k / L_s) * ‖gradient f (x k)‖ ^ 2 := by field_simp [hLs.ne']
    linarith
  have h2 : -2 * α k * (f (x k) - f xstar) ≤
      -2 * α k * (f (x (k + 1)) - f xstar) -
        2 * α k * (α k - L_s / 2 * (α k) ^ 2) * ‖gradient f (x k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdesc (by positivity : 0 ≤ 2 * α k)
    linarith
  have h3 : -2 * α k * (f (x (k + 1)) - f xstar) ≤
      -(α k / L_s) * ‖gradient f (x (k + 1))‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbreg2 (by positivity : 0 ≤ 2 * α k)
    have hcancel : 2 * α k * (1 / (2 * L_s) * ‖gradient f (x (k + 1))‖ ^ 2) =
        (α k / L_s) * ‖gradient f (x (k + 1))‖ ^ 2 := by field_simp [hLs.ne']
    linarith
  have halg1 : -(α k / L_s) * ‖gradient f (x k)‖ ^ 2 -
      2 * α k * (α k - L_s / 2 * (α k) ^ 2) * ‖gradient f (x k)‖ ^ 2 +
      (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 =
      -((α k / L_s) * (1 + α k * L_s - (α k * L_s) ^ 2)) * ‖gradient f (x k)‖ ^ 2 := by
    field_simp [hLs.ne']
    ring
  have hcoeff_gold : 0 ≤ (α k / L_s) * (1 + α k * L_s - (α k * L_s) ^ 2) := by positivity
  have h4 : -((α k / L_s) * (1 + α k * L_s - (α k * L_s) ^ 2)) * ‖gradient f (x k)‖ ^ 2 ≤
      -((α k / L_s) * (1 + α k * L_s - (α k * L_s) ^ 2)) * ‖gradient f (x (k + 1))‖ ^ 2 :=
    mul_le_mul_of_nonpos_left hmon (neg_nonpos.mpr hcoeff_gold)
  have halg2 : -(α k / L_s) * ‖gradient f (x (k + 1))‖ ^ 2 -
      ((α k / L_s) * (1 + α k * L_s - (α k * L_s) ^ 2)) * ‖gradient f (x (k + 1))‖ ^ 2 =
      -(α k / L_s) * (2 - α k * L_s) * (1 + α k * L_s) * ‖gradient f (x (k + 1))‖ ^ 2 := by
    field_simp [hLs.ne']
    ring
  linarith

/-- Monotonicity of $V^{\mathrm{s}}_k(x^\star)$ along gradient descent with
$L_{\mathrm{s}}\alpha_k \in (0, 2)$. -/
theorem lyapunovSmooth_antitone {L_s : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hLs : 0 < L_s) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_s f (gradient f))
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hα : ∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2) :
    Antitone (lyapunovSmooth x xstar) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hsub := lyapunovSmooth_sub_le_of_mem_Ioo hLs hf hsmooth hxstar hgd (hα k)
  have hα_pos : 0 < α k := (mul_pos_iff_of_pos_left hLs).mp (hα k).1
  have h2_pos : 0 < 2 - α k * L_s := by linarith [(hα k).2]
  have hrhs_nonpos :
      -(α k / L_s) * (2 - α k * L_s) * ‖gradient f (x (k + 1))‖ ^ 2 ≤ 0 := by
    have : 0 ≤ (α k / L_s) * (2 - α k * L_s) * ‖gradient f (x (k + 1))‖ ^ 2 := by positivity
    linarith
  linarith

/-- Uniform iterate distance bound $\|x_k - x^\star\| \le \|x_0 - x^\star\|$. -/
theorem norm_sub_minimizer_le_of_hasLipschitzGrad {L_s : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hLs : 0 < L_s) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_s f (gradient f))
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hα : ∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2) (k : ℕ) :
    ‖x k - xstar‖ ≤ ‖x 0 - xstar‖ := by
  have hle := lyapunovSmooth_antitone hLs hf hsmooth hxstar hgd hα (Nat.zero_le k)
  rw [lyapunovSmooth_apply, lyapunovSmooth_apply] at hle
  nlinarith [norm_nonneg (x k - xstar), norm_nonneg (x 0 - xstar)]

/-- **Stepsize non-degeneracy bridge (`main.tex:187`)**: if $L_{\mathrm{s}} > 0$,
$L_{\mathrm{s}}\alpha_k \in (0, 2)$ for all $k$,
$\limsup_{k\to\infty} L_{\mathrm{s}}\alpha_k \ne 2$, and $\liminf_{k\to\infty} \alpha_k \ne 0$,
then $(\alpha_k)$ is uniformly bounded below by some $\alpha_{\min} > 0$ and
$(L_{\mathrm{s}}\alpha_k)$ is uniformly bounded above by some $\beta_{\max} < 2$. -/
theorem exists_stepsize_bounds_of_limsup_liminf {L_s : ℝ} {α : ℕ → ℝ} (hLs : 0 < L_s)
    (hα : ∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2)
    (hlimsup : Filter.limsup (fun k ↦ L_s * α k) atTop ≠ 2)
    (hliminf : Filter.liminf α atTop ≠ 0) :
    (∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k) ∧
      (∃ β_max : ℝ, β_max < 2 ∧ ∀ k : ℕ, L_s * α k ≤ β_max) := by
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ L_s * α k) :=
    Filter.isBoundedUnder_of ⟨2, fun k ↦ (hα k).2.le⟩
  have hcobdd_above : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ L_s * α k) :=
    Filter.isCoboundedUnder_le_of_le atTop fun k ↦ (hα k).1.le
  have hlimsup_le : Filter.limsup (fun k ↦ L_s * α k) atTop ≤ 2 :=
    limsup_le_of_le hcobdd_above (Filter.Eventually.of_forall fun k : ℕ ↦ (hα k).2.le)
  have hlimsup_lt : Filter.limsup (fun k ↦ L_s * α k) atTop < 2 :=
    lt_of_le_of_ne hlimsup_le hlimsup
  obtain ⟨u, hu_gt, hu_lt⟩ := exists_between hlimsup_lt
  have hev_lt : ∀ᶠ k in atTop, L_s * α k < u :=
    eventually_lt_of_limsup_lt hu_gt
  rw [eventually_atTop] at hev_lt
  obtain ⟨N₁, hN₁⟩ := hev_lt
  let s₁ : Finset ℝ := (Finset.range (N₁ + 1)).image (fun k ↦ L_s * α k)
  have hs₁_ne : s₁.Nonempty :=
    ⟨L_s * α 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  let β_max : ℝ := max u (s₁.max' hs₁_ne)
  have hβ_lt : β_max < 2 := by
    refine max_lt hu_lt ?_
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact (hα k).2
  have hβ_bound : ∀ k : ℕ, L_s * α k ≤ β_max := by
    intro k
    by_cases hk : N₁ ≤ k
    · exact (hN₁ k hk).le.trans (le_max_left _ _)
    · have hmem : L_s * α k ∈ s₁ :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      exact (Finset.le_max' s₁ _ hmem).trans (le_max_right _ _)
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ (mul_pos_iff_of_pos_left hLs).mp (hα k).1
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop α :=
    Filter.isBoundedUnder_of ⟨0, fun k ↦ (hα_pos k).le⟩
  have hcobdd_below : IsCoboundedUnder (· ≥ ·) atTop α :=
    (Filter.isBoundedUnder_of
      ⟨2 / L_s, fun k ↦ (le_div_iff₀' hLs).mpr (hα k).2.le⟩).isCoboundedUnder_flip
  have hliminf_ge : 0 ≤ Filter.liminf α atTop :=
    le_liminf_of_le hcobdd_below (Filter.Eventually.of_forall fun k : ℕ ↦ (hα_pos k).le)
  have hliminf_pos : 0 < Filter.liminf α atTop :=
    lt_of_le_of_ne hliminf_ge (Ne.symm hliminf)
  obtain ⟨v, hv_pos, hv_lt⟩ := exists_between hliminf_pos
  have hev_gt : ∀ᶠ k in atTop, v < α k :=
    eventually_lt_of_lt_liminf hv_lt
  rw [eventually_atTop] at hev_gt
  obtain ⟨N₂, hN₂⟩ := hev_gt
  let s₂ : Finset ℝ := (Finset.range (N₂ + 1)).image α
  have hs₂_ne : s₂.Nonempty :=
    ⟨α 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  let α_min : ℝ := min v (s₂.min' hs₂_ne)
  have hα_min_pos : 0 < α_min := by
    refine lt_min hv_pos ?_
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact hα_pos k
  have hα_min_bound : ∀ k : ℕ, α_min ≤ α k := by
    intro k
    by_cases hk : N₂ ≤ k
    · exact (min_le_left _ _).trans (hN₂ k hk).le
    · have hmem : α k ∈ s₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      exact (min_le_right _ _).trans (Finset.min'_le s₂ _ hmem)
  exact ⟨⟨α_min, hα_min_pos, hα_min_bound⟩, ⟨β_max, hβ_lt, hβ_bound⟩⟩

private lemma optGap_succ_le_of_hasLipschitzGrad {L_s : ℝ} {f : E → ℝ} {α : ℕ → ℝ}
    {x : ℕ → E} (hsmooth : TauCeti.HasLipschitzGrad L_s f (gradient f))
    (hgd : IsGDSeq f α x) (k : ℕ) :
    optGap f x (k + 1) ≤
      optGap f x k - (2 - L_s * α k) * (α k / 2) * ‖gradient f (x k)‖ ^ 2 := by
  have hq := hsmooth.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))
  have hstep_x : x (k + 1) - x k = -(α k • gradient f (x k)) := by
    rw [isGDSeq_iff.mp hgd k]; abel
  have hinner : ⟪gradient f (x k), x (k + 1) - x k⟫ = -α k * ‖gradient f (x k)‖ ^ 2 := by
    rw [hstep_x, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖x (k + 1) - x k‖ ^ 2 = (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
    rw [hstep_x, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hinner, hnorm] at hq
  rw [optGap_apply, optGap_apply]
  linarith

/-- **$\mathcal{O}(1/k)$ optimality gap convergence rate**: on any real
Hilbert space `E`, given `0 < L_s` and a stepsize sequence `α : ℕ → ℝ` with `L_s * α k ∈ (0, 2)`
for all `k`, `Filter.limsup (fun k ↦ L_s * α k) atTop ≠ 2`, and `Filter.liminf α atTop ≠ 0`,
there exists a problem-independent constant $c_1 > 0$ (depending only on $L_{\mathrm{s}}$ and
$\alpha$) such that for every convex `L_s`-smooth function `f : E → ℝ`, minimizer
`xstar ∈ minimizerSet f`, gradient descent sequence `x`, and `k : ℕ`,
$F_k \le \frac{2 F_0 V^{\mathrm{s}}_0(x^\star)}{2 V^{\mathrm{s}}_0(x^\star) +
\frac{c_1}{L_{\mathrm{s}}} F_0 k}$. -/
theorem optGap_le_of_hasLipschitzGrad {L_s : ℝ} {α : ℕ → ℝ} (hLs : 0 < L_s)
    (hα : ∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2)
    (hlimsup : Filter.limsup (fun k ↦ L_s * α k) atTop ≠ 2)
    (hliminf : Filter.liminf α atTop ≠ 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {f : E → ℝ} {x : ℕ → E} {xstar : E},
      ConvexOn ℝ univ f → TauCeti.HasLipschitzGrad L_s f (gradient f) →
      xstar ∈ minimizerSet f → IsGDSeq f α x → ∀ k : ℕ,
        optGap f x k ≤
          (2 * optGap f x 0 * lyapunovSmooth x xstar 0) /
            (2 * lyapunovSmooth x xstar 0 + (c₁ / L_s) * optGap f x 0 * (k : ℝ)) := by
  obtain ⟨⟨α_min, hα_min_pos, hα_min⟩, ⟨β_max, hβ_max_lt, hβ_max⟩⟩ :=
    exists_stepsize_bounds_of_limsup_liminf hLs hα hlimsup hliminf
  have h2β_pos : 0 < 2 - β_max := by linarith
  set c₁ : ℝ := L_s * α_min * (2 - β_max)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₁, hc₁_pos, ?_⟩
  intro f x xstar hf hsmooth hxstar hgd
  have hgap_nonneg : ∀ k : ℕ, 0 ≤ optGap f x k := fun k ↦ optGap_nonneg ⟨xstar, hxstar⟩ x k
  have hdesc_obj : ∀ k : ℕ,
      optGap f x (k + 1) ≤ optGap f x k - (2 - L_s * α k) * (α k / 2) * ‖gradient f (x k)‖ ^ 2 :=
    optGap_succ_le_of_hasLipschitzGrad hsmooth hgd
  have hgap_antitone : Antitone (optGap f x) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have h2 : 0 ≤ 2 - L_s * α k := by linarith [(hα k).2]
    have hα0 : 0 ≤ α k := (hα_min_pos.trans_le (hα_min k)).le
    have hsub : 0 ≤ (2 - L_s * α k) * (α k / 2) * ‖gradient f (x k)‖ ^ 2 := by positivity
    linarith [hdesc_obj k]
  by_cases hV0 : lyapunovSmooth x xstar 0 = 0
  · have hx0 : x 0 = xstar := by
      rw [lyapunovSmooth_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hV0
      exact hV0
    have hF0 : optGap f x 0 = 0 := by
      rw [optGap_eq_sub_of_mem_minimizerSet hxstar, hx0, sub_self]
    intro k
    have hFk : optGap f x k = 0 :=
      le_antisymm (hF0 ▸ hgap_antitone (Nat.zero_le k)) (hgap_nonneg k)
    rw [hFk, hF0]
    simp
  · have hV0_pos : 0 < lyapunovSmooth x xstar 0 :=
      lt_of_le_of_ne (lyapunovSmooth_nonneg x xstar 0) (Ne.symm hV0)
    have hquad : ∀ k : ℕ,
        (c₁ / (2 * L_s * lyapunovSmooth x xstar 0)) * (optGap f x k) ^ 2 ≤
          optGap f x k - optGap f x (k + 1) := by
      intro k
      have hconv_star := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x k)) xstar
      have hstar_sub : xstar - x k = -(x k - xstar) := by abel
      rw [hstar_sub, inner_neg_right] at hconv_star
      have hgap_le : optGap f x k ≤ ‖gradient f (x k)‖ * ‖x k - xstar‖ := by
        rw [optGap_eq_sub_of_mem_minimizerSet hxstar]
        exact (by linarith : f (x k) - f xstar ≤ ⟪gradient f (x k), x k - xstar⟫).trans
          (real_inner_le_norm _ _)
      have hnorm_le : ‖x k - xstar‖ ≤ ‖x 0 - xstar‖ :=
        norm_sub_minimizer_le_of_hasLipschitzGrad hLs hf hsmooth hxstar hgd hα k
      have hgap_sq : (optGap f x k) ^ 2 ≤ lyapunovSmooth x xstar 0 * ‖gradient f (x k)‖ ^ 2 := by
        have h1 : optGap f x k ≤ ‖gradient f (x k)‖ * ‖x 0 - xstar‖ :=
          hgap_le.trans (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
        rw [lyapunovSmooth_apply]
        calc
          (optGap f x k) ^ 2 ≤ (‖gradient f (x k)‖ * ‖x 0 - xstar‖) ^ 2 := by
            nlinarith [hgap_nonneg k]
          _ = ‖x 0 - xstar‖ ^ 2 * ‖gradient f (x k)‖ ^ 2 := by ring
      have hcoeff_ge : c₁ / (2 * L_s) ≤ (2 - L_s * α k) * (α k / 2) := by
        have h1 : 2 - β_max ≤ 2 - L_s * α k := by linarith [hβ_max k]
        have h2 : α_min / 2 ≤ α k / 2 := by linarith [hα_min k]
        have h3 : (2 - β_max) * (α_min / 2) ≤ (2 - L_s * α k) * (α k / 2) :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
        have heq : c₁ / (2 * L_s) = (2 - β_max) * (α_min / 2) := by
          dsimp only [c₁]
          field_simp [hLs.ne']
        linarith
      have hstep_sq :
          (c₁ / (2 * L_s)) * (optGap f x k) ^ 2 ≤
            (2 - L_s * α k) * (α k / 2) * ‖gradient f (x k)‖ ^ 2 * lyapunovSmooth x xstar 0 := by
        calc
          (c₁ / (2 * L_s)) * (optGap f x k) ^ 2
              ≤ (c₁ / (2 * L_s)) * (lyapunovSmooth x xstar 0 * ‖gradient f (x k)‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hgap_sq (by positivity)
          _ = ((c₁ / (2 * L_s)) * ‖gradient f (x k)‖ ^ 2) * lyapunovSmooth x xstar 0 := by ring
          _ ≤ ((2 - L_s * α k) * (α k / 2) * ‖gradient f (x k)‖ ^ 2) *
                lyapunovSmooth x xstar 0 := by
                  gcongr
      have hdiv := (div_le_iff₀ hV0_pos).mpr hstep_sq
      have hdiv_eq :
          (c₁ / (2 * L_s)) * (optGap f x k) ^ 2 / lyapunovSmooth x xstar 0 =
            (c₁ / (2 * L_s * lyapunovSmooth x xstar 0)) * (optGap f x k) ^ 2 := by
        field_simp [hLs.ne', hV0_pos.ne']
      linarith [hdesc_obj k]
    intro k
    have hqd := Optimization.quad_descent_le_anchored
      (by positivity : 0 ≤ c₁ / (2 * L_s * lyapunovSmooth x xstar 0))
      (fun j _ ↦ hgap_nonneg j) (fun j _ ↦ hquad j) (Nat.zero_le k)
    simp only [Nat.sub_zero] at hqd
    refine hqd.trans_eq ?_
    have hden_ne : 2 * lyapunovSmooth x xstar 0 + (c₁ / L_s) * optGap f x 0 * (k : ℝ) ≠ 0 := by
      have : 0 ≤ (c₁ / L_s) * optGap f x 0 * (k : ℝ) := by
        have := hgap_nonneg 0
        positivity
      linarith
    have hden_ne2 :
        1 + c₁ / (2 * L_s * lyapunovSmooth x xstar 0) * optGap f x 0 * (k : ℝ) ≠ 0 := by
      have : 0 ≤ c₁ / (2 * L_s * lyapunovSmooth x xstar 0) * optGap f x 0 * (k : ℝ) := by
        have := hgap_nonneg 0
        positivity
      linarith
    field_simp [hLs.ne', hV0_pos.ne', hden_ne, hden_ne2]

private lemma norm_gradient_gd_le_of_le {L_s : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    (hLs : 0 < L_s) (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L_s f (gradient f))
    (hgd : IsGDSeq f α x) (hα : ∀ m : ℕ, L_s * α m ∈ Ioo (0 : ℝ) 2)
    {j k : ℕ} (hjk : j ≤ k) :
    ‖gradient f (x k)‖ ^ 2 ≤ ‖gradient f (x j)‖ ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simp
  | succ d ih =>
    have hαm_pos : 0 ≤ α (j + d) := ((mul_pos_iff_of_pos_left hLs).mp (hα (j + d)).1).le
    have hαm_le : α (j + d) ≤ 2 / L_s := (le_div_iff₀' hLs).mpr (hα (j + d)).2.le
    rw [← add_assoc]
    exact (norm_gradient_gd_succ_sq_le hLs hf hsmooth hgd hαm_pos hαm_le).trans ih

private lemma sum_range_add_one_eq (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **$\mathcal{O}(1/k)$ gradient norm convergence rate**: on any real
Hilbert space `E`, given `0 < L_s` and a stepsize sequence `α : ℕ → ℝ` with `L_s * α k ∈ (0, 2)`
for all `k`, `Filter.limsup (fun k ↦ L_s * α k) atTop ≠ 2`, and `Filter.liminf α atTop ≠ 0`,
there exists a problem-independent constant $c_2 > 0$ (depending only on $L_{\mathrm{s}}$ and
$\alpha$) such that for every convex `L_s`-smooth function `f : E → ℝ`, minimizer
`xstar ∈ minimizerSet f`, gradient descent sequence `x`, and `k ≥ 1`,
$\|\nabla f(x_k)\| \le \frac{L_{\mathrm{s}}}{c_2}\frac{\|x_0 - x^\star\|}{k}$. -/
theorem norm_gradient_le_of_hasLipschitzGrad {L_s : ℝ} {α : ℕ → ℝ} (hLs : 0 < L_s)
    (hα : ∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2)
    (hlimsup : Filter.limsup (fun k ↦ L_s * α k) atTop ≠ 2)
    (hliminf : Filter.liminf α atTop ≠ 0) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ {f : E → ℝ} {x : ℕ → E} {xstar : E},
      ConvexOn ℝ univ f → TauCeti.HasLipschitzGrad L_s f (gradient f) →
      xstar ∈ minimizerSet f → IsGDSeq f α x → ∀ k : ℕ, 1 ≤ k →
        ‖gradient f (x k)‖ ≤ (L_s / c₂) * (‖x 0 - xstar‖ / (k : ℝ)) := by
  obtain ⟨⟨α_min, hα_min_pos, hα_min⟩, ⟨β_max, hβ_max_lt, hβ_max⟩⟩ :=
    exists_stepsize_bounds_of_limsup_liminf hLs hα hlimsup hliminf
  have hβ_pos : 0 < β_max := (hα 0).1.trans_le (hβ_max 0)
  have h2β_pos : 0 < 2 - β_max := by linarith
  have h4β_pos : 0 < 4 - β_max := by linarith
  let δ : ℝ := α_min * (1 - β_max / 2)
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - β_max / 2 := by linarith
    dsimp only [δ]
    positivity
  let M : ℝ := 4 / (L_s * (2 - β_max))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let κ : ℝ := (L_s * α_min) ^ 2 * (2 - β_max) ^ 2 / (2 * (4 - β_max))
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  refine ⟨Real.sqrt κ, Real.sqrt_pos.mpr hκ_pos, ?_⟩
  intro f x xstar hf hsmooth hxstar hgd k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap_nonneg : ∀ j : ℕ, 0 ≤ optGap f x j := fun j ↦ optGap_nonneg ⟨xstar, hxstar⟩ x j
  have hV_nonneg : ∀ j : ℕ, 0 ≤ lyapunovSmooth x xstar j :=
    fun j ↦ lyapunovSmooth_nonneg x xstar j
  have hdesc_obj : ∀ j : ℕ,
      optGap f x (j + 1) ≤ optGap f x j - (2 - L_s * α j) * (α j / 2) * ‖gradient f (x j)‖ ^ 2 :=
    optGap_succ_le_of_hasLipschitzGrad hsmooth hgd
  have hsum_F_step : ∀ j : ℕ,
      2 * α_min * optGap f x j ≤
        (lyapunovSmooth x xstar j - lyapunovSmooth x xstar (j + 1)) +
          M * (optGap f x j - optGap f x (j + 1)) := by
    intro j
    have hαj_pos : 0 < α j := hα_min_pos.trans_le (hα_min j)
    have hconv_star := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x j)) xstar
    have hstar_sub : xstar - x j = -(x j - xstar) := by abel
    rw [hstar_sub, inner_neg_right] at hconv_star
    have hgap_le_in : optGap f x j ≤ ⟪gradient f (x j), x j - xstar⟫ := by
      rw [optGap_eq_sub_of_mem_minimizerSet hxstar]
      linarith
    have hid := lyapunovSmooth_sub_eq hgd xstar j
    have hlyap_F :
        2 * α j * optGap f x j ≤
          (lyapunovSmooth x xstar j - lyapunovSmooth x xstar (j + 1)) +
            (α j) ^ 2 * ‖gradient f (x j)‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hgap_le_in (by positivity : 0 ≤ 2 * α j)
      linarith
    have hαj_le_M : α j ≤ M * ((2 - L_s * α j) / 2) := by
      have h1 : α j * (L_s * (2 - β_max)) ≤ 2 * (2 - L_s * α j) := by
        have ha : (L_s * α j) * (2 - β_max) ≤ 2 * (2 - β_max) :=
          mul_le_mul_of_nonneg_right (hα j).2.le h2β_pos.le
        have hb : 2 * (2 - β_max) ≤ 2 * (2 - L_s * α j) := by linarith [hβ_max j]
        linarith
      have hdiv := (le_div_iff₀ (by positivity : 0 < L_s * (2 - β_max))).mpr h1
      refine hdiv.trans_eq ?_
      dsimp only [M]
      field_simp [hLs.ne', h2β_pos.ne']
      ring
    have hgrad_sq_le :
        (α j) ^ 2 * ‖gradient f (x j)‖ ^ 2 ≤ M * (optGap f x j - optGap f x (j + 1)) := by
      have hscaled :
          (α j) ^ 2 * ‖gradient f (x j)‖ ^ 2 ≤
            M * ((2 - L_s * α j) * (α j / 2) * ‖gradient f (x j)‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hαj_le_M
          (mul_nonneg hαj_pos.le (sq_nonneg ‖gradient f (x j)‖))
        linarith
      have hdesc := mul_le_mul_of_nonneg_left (show (2 - L_s * α j) * (α j / 2) *
          ‖gradient f (x j)‖ ^ 2 ≤ optGap f x j - optGap f x (j + 1) by linarith [hdesc_obj j])
        hM_pos.le
      exact hscaled.trans hdesc
    have hmin_F : 2 * α_min * optGap f x j ≤ 2 * α j * optGap f x j := by
      have := mul_le_mul_of_nonneg_right (show 2 * α_min ≤ 2 * α j by linarith [hα_min j])
        (hgap_nonneg j)
      exact this
    linarith
  have hsum_F_le :
      ∑ j ∈ Finset.range k, optGap f x j ≤
        ((1 + 2 / (2 - β_max)) / (2 * α_min)) * lyapunovSmooth x xstar 0 := by
    have hsum_all := Finset.sum_le_sum fun j (_ : j ∈ Finset.range k) ↦ hsum_F_step j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
    rw [Finset.sum_range_sub' (lyapunovSmooth x xstar) k,
      Finset.sum_range_sub' (optGap f x) k] at hsum_all
    have hV0_F0 : optGap f x 0 ≤ (L_s / 2) * lyapunovSmooth x xstar 0 := by
      rw [optGap_eq_sub_of_mem_minimizerSet hxstar, lyapunovSmooth_apply]
      exact hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hxstar (x 0)
    have hMF0 : M * optGap f x 0 ≤ (2 / (2 - β_max)) * lyapunovSmooth x xstar 0 := by
      have hmul := mul_le_mul_of_nonneg_left hV0_F0 hM_pos.le
      refine hmul.trans_eq ?_
      dsimp only [M]
      field_simp [hLs.ne', h2β_pos.ne']
      ring
    have hFk_nonneg : 0 ≤ optGap f x k := hgap_nonneg k
    have hVk_nonneg : 0 ≤ lyapunovSmooth x xstar k := hV_nonneg k
    have hbound :
        2 * α_min * ∑ j ∈ Finset.range k, optGap f x j ≤
          (1 + 2 / (2 - β_max)) * lyapunovSmooth x xstar 0 := by
      have hM_sub : M * (optGap f x 0 - optGap f x k) ≤ M * optGap f x 0 := by
        nlinarith [hM_pos]
      linarith
    have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * α_min)).mpr hbound
    refine hdiv.trans_eq ?_
    ring
  have hstep_weighted : ∀ j ∈ Finset.range k,
      (((j + 1 : ℕ) : ℝ) * optGap f x (j + 1) - (j : ℝ) * optGap f x j) +
        ((j : ℝ) + 1) * δ * ‖gradient f (x k)‖ ^ 2 ≤ optGap f x j := by
    intro j hj
    have hj_le : j ≤ k := (Finset.mem_range.mp hj).le
    have hδ_le : δ ≤ (2 - L_s * α j) * (α j / 2) := by
      have h1 : 2 - β_max ≤ 2 - L_s * α j := by linarith [hβ_max j]
      have h2 : α_min / 2 ≤ α j / 2 := by linarith [hα_min j]
      have h3 := mul_le_mul h1 h2 (by positivity) (by linarith [(hα j).2])
      refine (le_of_eq ?_).trans h3
      dsimp only [δ]
      ring
    have hdesc_δ : optGap f x (j + 1) + δ * ‖gradient f (x j)‖ ^ 2 ≤ optGap f x j := by
      have := mul_le_mul_of_nonneg_right hδ_le (sq_nonneg ‖gradient f (x j)‖)
      linarith [hdesc_obj j]
    have hgrad_le : ‖gradient f (x k)‖ ^ 2 ≤ ‖gradient f (x j)‖ ^ 2 :=
      norm_gradient_gd_le_of_le hLs hf hsmooth hgd hα hj_le
    have hdesc_k : optGap f x (j + 1) + δ * ‖gradient f (x k)‖ ^ 2 ≤ optGap f x j := by
      have := mul_le_mul_of_nonneg_left hgrad_le hδ_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdesc_k (by positivity : 0 ≤ (j : ℝ) + 1)
    push_cast
    linarith
  have hsum_weighted :
      ((k : ℝ) ^ 2 / 2) * δ * ‖gradient f (x k)‖ ^ 2 ≤ ∑ j ∈ Finset.range k, optGap f x j := by
    have hsum := Finset.sum_le_sum hstep_weighted
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j ↦ (j : ℝ) * optGap f x j) k] at hsum
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hsum
    have hsum_coeff :
        ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * δ * ‖gradient f (x k)‖ ^ 2 =
          ((k : ℝ) * ((k : ℝ) + 1) / 2) * δ * ‖gradient f (x k)‖ ^ 2 := by
      have heq :
          (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * δ * ‖gradient f (x k)‖ ^ 2) =
            (∑ j ∈ Finset.range k, ((j : ℝ) + 1)) * (δ * ‖gradient f (x k)‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, sum_range_add_one_eq]
      ring
    have hge_half :
        ((k : ℝ) ^ 2 / 2) * δ * ‖gradient f (x k)‖ ^ 2 ≤
          ((k : ℝ) * ((k : ℝ) + 1) / 2) * δ * ‖gradient f (x k)‖ ^ 2 := by
      have hquad_le : (k : ℝ) ^ 2 / 2 ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by
        nlinarith [hk_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hquad_le hδ_pos.le)
        (sq_nonneg _)
    have hkFk_nonneg : 0 ≤ (k : ℝ) * optGap f x k := mul_nonneg hk_pos.le (hgap_nonneg k)
    linarith
  have hV0 : lyapunovSmooth x xstar 0 = ‖x 0 - xstar‖ ^ 2 := lyapunovSmooth_apply x xstar 0
  have hcomb :
      ((k : ℝ) ^ 2 / 2) * δ * ‖gradient f (x k)‖ ^ 2 ≤
        ((1 + 2 / (2 - β_max)) / (2 * α_min)) * ‖x 0 - xstar‖ ^ 2 := by
    calc
      ((k : ℝ) ^ 2 / 2) * δ * ‖gradient f (x k)‖ ^ 2
          ≤ ∑ j ∈ Finset.range k, optGap f x j := hsum_weighted
      _ ≤ ((1 + 2 / (2 - β_max)) / (2 * α_min)) * lyapunovSmooth x xstar 0 := hsum_F_le
      _ = ((1 + 2 / (2 - β_max)) / (2 * α_min)) * ‖x 0 - xstar‖ ^ 2 := by rw [hV0]
  have hsq_bound :
      ‖gradient f (x k)‖ ^ 2 ≤
        ((L_s / Real.sqrt κ) * (‖x 0 - xstar‖ / (k : ℝ))) ^ 2 := by
    have hcoeff_pos : 0 < ((k : ℝ) ^ 2 / 2) * δ := by positivity
    have hdiv := (le_div_iff₀' hcoeff_pos).mpr hcomb
    refine hdiv.trans_eq ?_
    have hsq_κ : (Real.sqrt κ) ^ 2 = κ := Real.sq_sqrt hκ_pos.le
    calc
      ((1 + 2 / (2 - β_max)) / (2 * α_min) * ‖x 0 - xstar‖ ^ 2) / (((k : ℝ) ^ 2 / 2) * δ)
          = (L_s ^ 2 / κ) * (‖x 0 - xstar‖ ^ 2 / (k : ℝ) ^ 2) := by
              dsimp only [δ, κ]
              field_simp [hLs.ne', hα_min_pos.ne', h2β_pos.ne', h4β_pos.ne', hk_pos.ne']
              ring
      _ = (L_s ^ 2 / (Real.sqrt κ) ^ 2) * (‖x 0 - xstar‖ ^ 2 / (k : ℝ) ^ 2) := by rw [hsq_κ]
      _ = ((L_s / Real.sqrt κ) * (‖x 0 - xstar‖ / (k : ℝ))) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ (L_s / Real.sqrt κ) * (‖x 0 - xstar‖ / (k : ℝ)) := by positivity
  nlinarith [norm_nonneg (gradient f (x k))]

/-- **$\mathcal{O}(1/\sqrt{k})$ gradient norm bound** (`main.tex:581`): on any real Hilbert space
`E`, given `0 < L_s` and a stepsize sequence `α : ℕ → ℝ` with `L_s * α k ∈ (0, 2)` for all `k`,
`Filter.limsup (fun k ↦ L_s * α k) atTop ≠ 2`, and `Filter.liminf α atTop ≠ 0`, there exists a
problem-independent constant $c_2 > 0$ such that for every convex `L_s`-smooth function
`f : E → ℝ`, minimizer `xstar ∈ minimizerSet f`, gradient descent sequence `x`, and `k ≥ 1`,
$\|\nabla f(x_k)\| \le \frac{L_{\mathrm{s}}}{c_2}\frac{\|x_0 - x^\star\|}{\sqrt{k}}$. -/
theorem norm_gradient_le_sqrt_of_hasLipschitzGrad {L_s : ℝ} {α : ℕ → ℝ} (hLs : 0 < L_s)
    (hα : ∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2)
    (hlimsup : Filter.limsup (fun k ↦ L_s * α k) atTop ≠ 2)
    (hliminf : Filter.liminf α atTop ≠ 0) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ {f : E → ℝ} {x : ℕ → E} {xstar : E},
      ConvexOn ℝ univ f → TauCeti.HasLipschitzGrad L_s f (gradient f) →
      xstar ∈ minimizerSet f → IsGDSeq f α x → ∀ k : ℕ, 1 ≤ k →
        ‖gradient f (x k)‖ ≤ (L_s / c₂) * (‖x 0 - xstar‖ / Real.sqrt (k : ℝ)) := by
  obtain ⟨⟨α_min, hα_min_pos, hα_min⟩, ⟨β_max, hβ_max_lt, hβ_max⟩⟩ :=
    exists_stepsize_bounds_of_limsup_liminf hLs hα hlimsup hliminf
  have h2β_pos : 0 < 2 - β_max := by linarith
  let κ : ℝ := L_s * α_min * (2 - β_max)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  refine ⟨Real.sqrt κ, Real.sqrt_pos.mpr hκ_pos, ?_⟩
  intro f x xstar hf hsmooth hxstar hgd k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep_sum : ∀ j ∈ Finset.range k,
      (κ / (L_s ^ 2)) * ‖gradient f (x k)‖ ^ 2 ≤
        lyapunovSmooth x xstar j - lyapunovSmooth x xstar (j + 1) := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hlyap := lyapunovSmooth_sub_le_of_mem_Ioo hLs hf hsmooth hxstar hgd (hα j)
    have hcoeff_ge : κ / (L_s ^ 2) ≤ (α j / L_s) * (2 - α j * L_s) := by
      have hαj_pos : 0 < α j := hα_min_pos.trans_le (hα_min j)
      have h1 : α_min ≤ α j := hα_min j
      have h2 : 2 - β_max ≤ 2 - α j * L_s := by linarith [hβ_max j]
      have h3 : (α_min / L_s) * (2 - β_max) ≤ (α j / L_s) * (2 - α j * L_s) :=
        mul_le_mul (div_le_div_of_nonneg_right h1 hLs.le) h2 h2β_pos.le (by positivity)
      have heq : κ / (L_s ^ 2) = (α_min / L_s) * (2 - β_max) := by
        dsimp only [κ]
        field_simp [hLs.ne']
      linarith
    have hgrad_ge : ‖gradient f (x k)‖ ^ 2 ≤ ‖gradient f (x (j + 1))‖ ^ 2 :=
      norm_gradient_gd_le_of_le hLs hf hsmooth hgd hα (by omega)
    have hprod : (κ / (L_s ^ 2)) * ‖gradient f (x k)‖ ^ 2 ≤
        (α j / L_s) * (2 - α j * L_s) * ‖gradient f (x (j + 1))‖ ^ 2 := by
      calc
        (κ / (L_s ^ 2)) * ‖gradient f (x k)‖ ^ 2
            ≤ (κ / (L_s ^ 2)) * ‖gradient f (x (j + 1))‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hgrad_ge (by positivity)
        _ ≤ (α j / L_s) * (2 - α j * L_s) * ‖gradient f (x (j + 1))‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg _)
    linarith
  have hsum_le :
      (k : ℝ) * ((κ / (L_s ^ 2)) * ‖gradient f (x k)‖ ^ 2) ≤
        lyapunovSmooth x xstar 0 - lyapunovSmooth x xstar k := by
    have hsum := Finset.sum_le_sum hstep_sum
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have htele :
        ∑ j ∈ Finset.range k, (lyapunovSmooth x xstar j - lyapunovSmooth x xstar (j + 1)) =
          lyapunovSmooth x xstar 0 - lyapunovSmooth x xstar k :=
      Finset.sum_range_sub' (lyapunovSmooth x xstar) k
    linarith
  have hVk_nonneg : 0 ≤ lyapunovSmooth x xstar k := lyapunovSmooth_nonneg x xstar k
  have hV0 : lyapunovSmooth x xstar 0 = ‖x 0 - xstar‖ ^ 2 := lyapunovSmooth_apply x xstar 0
  have hsq_bound :
      ‖gradient f (x k)‖ ^ 2 ≤
        ((L_s / Real.sqrt κ) * (‖x 0 - xstar‖ / Real.sqrt (k : ℝ))) ^ 2 := by
    have h1 : (k : ℝ) * ((κ / (L_s ^ 2)) * ‖gradient f (x k)‖ ^ 2) ≤ ‖x 0 - xstar‖ ^ 2 := by
      linarith
    have hsq_κ : (Real.sqrt κ) ^ 2 = κ := Real.sq_sqrt hκ_pos.le
    have hsq_k : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hrhs :
        ((L_s / Real.sqrt κ) * (‖x 0 - xstar‖ / Real.sqrt (k : ℝ))) ^ 2 =
          (L_s ^ 2 / (κ * (k : ℝ))) * ‖x 0 - xstar‖ ^ 2 := by
      calc
        ((L_s / Real.sqrt κ) * (‖x 0 - xstar‖ / Real.sqrt (k : ℝ))) ^ 2
            = (L_s ^ 2 / (Real.sqrt κ) ^ 2) *
                (‖x 0 - xstar‖ ^ 2 / (Real.sqrt (k : ℝ)) ^ 2) := by ring
        _ = (L_s ^ 2 / κ) * (‖x 0 - xstar‖ ^ 2 / (k : ℝ)) := by rw [hsq_κ, hsq_k]
        _ = (L_s ^ 2 / (κ * (k : ℝ))) * ‖x 0 - xstar‖ ^ 2 := by
              field_simp [hκ_pos.ne', hk_pos.ne']
    rw [hrhs]
    have hpos_factor : 0 < (k : ℝ) * (κ / L_s ^ 2) := by positivity
    have hdiv := (le_div_iff₀' hpos_factor).mpr
      (by linarith : (k : ℝ) * (κ / L_s ^ 2) * ‖gradient f (x k)‖ ^ 2 ≤ ‖x 0 - xstar‖ ^ 2)
    refine hdiv.trans_eq ?_
    field_simp [hLs.ne', hκ_pos.ne', hk_pos.ne']
  have hrhs_nonneg :
      0 ≤ (L_s / Real.sqrt κ) * (‖x 0 - xstar‖ / Real.sqrt (k : ℝ)) := by positivity
  nlinarith [norm_nonneg (gradient f (x k))]

end GlobalSmoothAnalysis

/-- **Joint non-vacuity witness** on `ℝ` for the smooth gradient-descent convergence hypotheses
(`main.tex:187, 189–206`), with `f x = x ^ 2 / 2`, `L_s = 1`, `α _ = 1`, `x 0 = 1`, and
`xstar = 0`. -/
theorem globalSmoothGD_nonvacuous :
    (0 : ℝ) < 1 ∧
      ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2 / 2) ∧
      TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2)
        (gradient (fun t : ℝ ↦ t ^ 2 / 2)) ∧
      IsStandingAssumption (fun t : ℝ ↦ t ^ 2 / 2) ∧
      (0 : ℝ) ∈ minimizerSet (fun t : ℝ ↦ t ^ 2 / 2) ∧
      IsGDSeq (fun t : ℝ ↦ t ^ 2 / 2) (fun _ ↦ 1) (fun k ↦ if k = 0 then 1 else 0) ∧
      (∀ k : ℕ, (1 : ℝ) * (fun _ : ℕ ↦ (1 : ℝ)) k ∈ Ioo (0 : ℝ) 2) ∧
      Filter.limsup (fun k : ℕ ↦ (1 : ℝ) * (fun _ : ℕ ↦ (1 : ℝ)) k) atTop ≠ 2 ∧
      Filter.liminf (fun _ : ℕ ↦ (1 : ℝ)) atTop ≠ 0 ∧
      (fun k ↦ if k = 0 then (1 : ℝ) else 0) 0 = 1 := by
  have hf_eq : (fun t : ℝ ↦ t ^ 2 / 2) = fun t : ℝ ↦ ‖t‖ ^ 2 / 2 := by
    ext t
    simp [Real.norm_eq_abs, sq_abs]
  have hbase : TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2) id := by
    rw [hf_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hgrad : ∀ t : ℝ, gradient (fun s : ℝ ↦ s ^ 2 / 2) t = t := fun t ↦
    ((hbase.hasFDerivAt t).hasGradientAt.gradient).trans
      ((InnerProductSpace.toDual ℝ ℝ).symm_apply_apply t)
  have hsmooth :
      TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2)
        (gradient (fun t : ℝ ↦ t ^ 2 / 2)) := by
    refine ⟨hbase.nonneg, fun t ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · rw [hgrad t]
      exact hbase.hasFDerivAt t
    · rw [hgrad t₁, hgrad t₂]
      exact hbase.lipschitz t₁ t₂
  have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hmin : (0 : ℝ) ∈ minimizerSet (fun t : ℝ ↦ t ^ 2 / 2) := by
    rw [mem_minimizerSet_iff]
    intro y _
    norm_num
    positivity
  have hstand : IsStandingAssumption (fun t : ℝ ↦ t ^ 2 / 2) :=
    ⟨isLocallySmooth_of_hasLipschitzGrad one_pos hsmooth, hconv, ⟨0, hmin⟩⟩
  have hgd : IsGDSeq (fun t : ℝ ↦ t ^ 2 / 2) (fun _ ↦ 1) (fun k ↦ if k = 0 then 1 else 0) := by
    intro k
    cases k <;> simp [hgrad]
  refine ⟨one_pos, hconv, hsmooth, hstand, hmin, hgd, fun _ ↦ by norm_num, ?_, ?_, rfl⟩
  · simp [Filter.limsup_const]
  · simp [Filter.liminf_const]

end Papers.arxiv_2508_19100
