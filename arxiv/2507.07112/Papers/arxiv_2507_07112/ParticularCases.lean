module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "A $\mathcal
   C^\infty$-structure-based approach to traveling wave solutions of the gKdV equation",
   arXiv:2507.07112, https://arxiv.org/abs/2507.07112. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07112.TravelingWave

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Classical KdV Traveling-Wave Solutions and First-Integral ODE Bridge

This file formalizes the first-integral differential-equation verification bridge and Subsection 4.1
of Antonio J. Pan-Collantes, *A $\mathcal{C}^\infty$-structures approach to finding traveling wave
solutions of the gKdV equation* (`arXiv:2507.07112`), under standard Lean axioms.

For the classical Korteweg--de Vries equation $u_t + u_{xxx} + 6 u u_x = 0$ ($a(u) = 6u$), the
reduced Pfaffian $1$-form on $\Sigma_{(C_2, C_3)}$ is
$-\sqrt{-2 y^3 + c y^2 + C_2 y - 2 C_3}\,dz + dy$. At $C_2 = C_3 = 0$, this produces the
$\mathrm{sech}^2$ soliton family for $c > 0$ and the $\mathrm{sec}^2$ periodic traveling-wave
family for $c < 0$.

## Main declarations

* `Papers.arxiv_2507_07112.realArctanh`: real inverse hyperbolic tangent on $(-1, 1)$.
* `Papers.arxiv_2507_07112.ode_of_sq_deriv_eq_two_mul_H2`: verification that $(y')^2 = 2 y H_2(y)$
  on a dense non-stationary locus implies $-c y' + y''' + a(y) y' = 0$.
* `Papers.arxiv_2507_07112.kdvA`, `Papers.arxiv_2507_07112.kdvH1`,
  `Papers.arxiv_2507_07112.kdvH2`, `Papers.arxiv_2507_07112.kdv_pfaffianForm_omega1`:
  classical KdV primitives and reduced Pfaffian $1$-form.
* `Papers.arxiv_2507_07112.kdv_arctan_firstIntegral_counterexample`,
  `Papers.arxiv_2507_07112.kdv_arctanh_firstIntegral_deriv`,
  `Papers.arxiv_2507_07112.kdv_arctanh_implicit_solution`: counterexample and sharp repair for
  the $c > 0$ implicit first integral in Subsection 4.1.
* `Papers.arxiv_2507_07112.kdvSechSqODE`, `Papers.arxiv_2507_07112.kdvSechSqPDE`,
  `Papers.arxiv_2507_07112.kdvSechSqPDE_isGKdVSolOn`,
  `Papers.arxiv_2507_07112.kdvSecSqODE`, `Papers.arxiv_2507_07112.kdvSecSqPDE`,
  `Papers.arxiv_2507_07112.kdvSecSqPDE_isGKdVSolOn`: explicit $\mathrm{sech}^2$ ($c > 0$) and
  $\mathrm{sec}^2$ ($c < 0$) traveling-wave solutions.

## Source correspondence

* `main_arxiv.tex`, Section 4 (lines 444–494): Subsection 4.1 (Eq. (17)–(18), lines 451–490).

## Formalization Notes

* Subsection 4.1 (line 464): for $c > 0$, $I_1$ is written with
  $+\frac{2}{\sqrt{c}}\arctan\sqrt{(c-2y)/c}$, whose $y$-derivative is
  $((c-y)\sqrt{c-2y})^{-1} \neq (-2y^3 + c y^2)^{-1/2}$; replacing $\arctan$ by
  $\mathrm{arctanh}$ yields the exact primitive and $\mathrm{sech}^2$ profile.
-/

public section

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Papers.arxiv_2507_07112

/-! ### 1. Real `arctanh` and first-integral ODE verification bridge -/

/-- Real inverse hyperbolic tangent $\mathrm{arctanh}(x) = \frac{1}{2}\ln\frac{1+x}{1-x}$
on $(-1, 1)$. -/
def realArctanh (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))

theorem realArctanh_def :
    realArctanh = fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := by rfl

@[simp, grind =]
theorem realArctanh_apply (x : ℝ) :
    realArctanh x = (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := by rfl

/-- Derivative $\frac{d}{dx}\mathrm{arctanh}(x) = \frac{1}{1 - x^2}$ for $x \in (-1, 1)$. -/
theorem hasDerivAt_realArctanh {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt realArctanh (1 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have h12 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hq : HasDerivAt (fun t : ℝ ↦ (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h2.ne'
  have hl : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)))
      ((1 / 2 : ℝ) * (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) /
        ((1 + x) / (1 - x)))) x :=
    (hq.log (div_pos h1 h2).ne').const_mul (1 / 2 : ℝ)
  convert hl using 1
  · ext t; simp [realArctanh_apply]
  · field_simp [h1.ne', h2.ne', h12]; ring

/-- Left inverse property $\mathrm{arctanh}(\tanh \theta) = \theta$. -/
theorem realArctanh_tanh (θ : ℝ) : realArctanh (Real.tanh θ) = θ := by
  rw [realArctanh_apply, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hnum : 1 + Real.sinh θ / Real.cosh θ = Real.exp θ / Real.cosh θ := by
    rw [one_add_div hc, add_comm, Real.sinh_add_cosh]
  have hden : 1 - Real.sinh θ / Real.cosh θ = Real.exp (-θ) / Real.cosh θ := by
    rw [one_sub_div hc, Real.cosh_sub_sinh]
  rw [hnum, hden, div_div_div_cancel_right₀ hc, ← Real.exp_sub, Real.log_exp]; ring

/-- If $y \in \mathcal{C}^3(J)$ maps open $J$ into open $I_y \subseteq \mathbb{R} \setminus \{0\}$,
satisfies $y'(z)^2 = 2 y(z) H_2(y(z))$ on $J$ where $H_1'(w) = w(c - a(w))$ and
$H_2'(w) = H_1(w)/w^2$ on $I_y$, and $\{z \in J \mid y'(z) \neq 0\}$ is dense in $J$, then
$-c y'(z) + y'''(z) + a(y(z)) y'(z) = 0$ on $J$. -/
theorem ode_of_sq_deriv_eq_two_mul_H2 {a H1 H2 y : ℝ → ℝ} {c : ℝ} {J Iy : Set ℝ}
    (hJ : IsOpen J) (ha : ContinuousOn a Iy) (hy_cd : ContDiffOn ℝ 3 y J)
    (hy_mem : ∀ z ∈ J, y z ∈ Iy) (hIy_ne : ∀ w ∈ Iy, w ≠ 0)
    (hH1 : ∀ w ∈ Iy, HasDerivAt H1 (w * (c - a w)) w)
    (hH2 : ∀ w ∈ Iy, HasDerivAt H2 (H1 w / w ^ 2) w)
    (hsq : ∀ z ∈ J, deriv y z ^ 2 = 2 * y z * H2 (y z))
    (hdense : ∀ z ∈ J, ∀ ε > 0, ∃ z' ∈ J, |z' - z| < ε ∧ deriv y z' ≠ 0) :
    ∀ z ∈ J, -c * deriv y z + iteratedDeriv 3 y z + a (y z) * deriv y z = 0 := by
  have hy_cd1 : ContDiffOn ℝ 1 y J := hy_cd.of_le (by decide)
  have hy_cd2 : ContDiffOn ℝ 2 y J := hy_cd.of_le (by decide)
  have hd1_cd1 : ContDiffOn ℝ 1 (deriv y) J := by
    have h2 : ContDiffOn ℝ ((1 : ℕ) + 1) y J := hy_cd2
    exact ((contDiffOn_succ_iff_deriv_of_isOpen hJ).mp h2).2.2
  have hd2_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 2 y) J := by
    have h3 : ContDiffOn ℝ ((2 : ℕ) + 1) y J := hy_cd
    have hd1_cd2 : ContDiffOn ℝ ((1 : ℕ) + 1) (deriv y) J :=
      ((contDiffOn_succ_iff_deriv_of_isOpen hJ).mp h3).2.2
    have hd2_eq : Set.EqOn (iteratedDeriv 2 y) (deriv (deriv y)) J := fun s _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((contDiffOn_succ_iff_deriv_of_isOpen hJ).mp hd1_cd2).2.2).congr hd2_eq
  have hd1_cont : ContinuousOn (deriv y) J := by
    refine (hy_cd1.continuousOn_iteratedDerivWithin (m := 1) le_rfl hJ.uniqueDiffOn).congr ?_
    intro z hz; rw [iteratedDerivWithin_of_isOpen hJ hz, iteratedDeriv_one]
  have hd3_cont : ContinuousOn (iteratedDeriv 3 y) J :=
    (hy_cd.continuousOn_iteratedDerivWithin (m := 3) le_rfl hJ.uniqueDiffOn).congr
      fun z hz ↦ (iteratedDerivWithin_of_isOpen hJ hz).symm
  have hres_cont : ContinuousOn
      (fun z ↦ -c * deriv y z + iteratedDeriv 3 y z + a (y z) * deriv y z) J :=
    ((continuousOn_const.mul hd1_cont).add hd3_cont).add
      ((ha.comp hy_cd.continuousOn hy_mem).mul hd1_cont)
  have hd2_formula : ∀ t ∈ J, deriv y t ≠ 0 → y t ≠ 0 →
      iteratedDeriv 2 y t = H2 (y t) + H1 (y t) / y t := by
    intro t ht hdyt hyt
    have hyt1 : DifferentiableAt ℝ y t :=
      (hy_cd.differentiableOn (by decide) t ht).differentiableAt (hJ.mem_nhds ht)
    have hdt1_diff : DifferentiableAt ℝ (deriv y) t :=
      (hd1_cd1.differentiableOn (by decide) t ht).differentiableAt (hJ.mem_nhds ht)
    have hH2t : HasDerivAt H2 (H1 (y t) / y t ^ 2) (y t) := hH2 (y t) (hy_mem t ht)
    have hd_sq_t : HasDerivAt (fun s ↦ deriv y s ^ 2) (2 * deriv y t * iteratedDeriv 2 y t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      convert hdt1_diff.hasDerivAt.pow 2 using 1; ring
    have hd_rhs_t : HasDerivAt (fun s ↦ 2 * y s * H2 (y s))
        (2 * deriv y t * H2 (y t) + 2 * y t * ((H1 (y t) / y t ^ 2) * deriv y t)) t := by
      convert (hyt1.hasDerivAt.const_mul 2).mul (hH2t.comp t hyt1.hasDerivAt) using 1
      · rfl
      · dsimp only [Function.comp_apply]
    have heq_t : deriv y ^ 2 =ᶠ[𝓝 t] fun s ↦ 2 * y s * H2 (y s) := by
      filter_upwards [hJ.mem_nhds ht] with s hs; exact hsq s hs
    have hrel_t := (hd_sq_t.congr_of_eventuallyEq heq_t.symm).unique hd_rhs_t
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hdyt)
    rw [hrel_t]; field_simp [hyt]
  have hpt : ∀ z ∈ J, deriv y z ≠ 0 →
      -c * deriv y z + iteratedDeriv 3 y z + a (y z) * deriv y z = 0 := by
    intro z hz hdy0
    have hy1_diff : DifferentiableAt ℝ y z :=
      (hy_cd.differentiableOn (by decide) z hz).differentiableAt (hJ.mem_nhds hz)
    have hd2_diff : DifferentiableAt ℝ (iteratedDeriv 2 y) z :=
      (hd2_cd1.differentiableOn (by decide) z hz).differentiableAt (hJ.mem_nhds hz)
    have hH1z : HasDerivAt H1 (y z * (c - a (y z))) (y z) := hH1 (y z) (hy_mem z hz)
    have hH2z : HasDerivAt H2 (H1 (y z) / y z ^ 2) (y z) := hH2 (y z) (hy_mem z hz)
    have hy0 : y z ≠ 0 := hIy_ne (y z) (hy_mem z hz)
    have hev_d2 : iteratedDeriv 2 y =ᶠ[𝓝 z] fun t ↦ H2 (y t) + H1 (y t) / y t := by
      have hdy_nhds : ∀ᶠ t in 𝓝 z, deriv y t ≠ 0 :=
        (hd1_cont.continuousAt (hJ.mem_nhds hz)).eventually_ne hdy0
      filter_upwards [hJ.mem_nhds hz, hdy_nhds] with t ht hdyt
      exact hd2_formula t ht hdyt (hIy_ne (y t) (hy_mem t ht))
    have hd3_rhs : HasDerivAt (fun t ↦ H2 (y t) + H1 (y t) / y t)
        ((H1 (y z) / y z ^ 2) * deriv y z +
          ((y z * (c - a (y z)) * deriv y z * y z - H1 (y z) * deriv y z) / y z ^ 2)) z := by
      refine (hH2z.comp z hy1_diff.hasDerivAt).add ?_
      exact (hH1z.comp z hy1_diff.hasDerivAt).div hy1_diff.hasDerivAt hy0
    have hd3_eq : iteratedDeriv 3 y z =
        (H1 (y z) / y z ^ 2) * deriv y z +
          ((y z * (c - a (y z)) * deriv y z * y z - H1 (y z) * deriv y z) / y z ^ 2) := by
      rw [iteratedDeriv_succ]
      exact (hd2_diff.hasDerivAt.congr_of_eventuallyEq hev_d2.symm).unique hd3_rhs
    rw [hd3_eq]; field_simp; ring
  intro z hz
  rw [Metric.continuousOn_iff] at hres_cont
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := hres_cont z hz _ (abs_pos.mpr hne)
  obtain ⟨z', hz', hdist, hdy'⟩ := hdense z hz δ hδ
  have hlt := hball z' hz' hdist
  rw [hpt z' hz' hdy', Real.dist_eq, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

/-- Density on an open set `J` of points where `f` is nonzero whenever `f` vanishes at most at a
single point `z₀`. -/
theorem dense_ne_of_ne_single {J : Set ℝ} (hJ : IsOpen J) (z₀ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ z ∈ J, z ≠ z₀ → f z ≠ 0) :
    ∀ z ∈ J, ∀ ε > 0, ∃ z' ∈ J, |z' - z| < ε ∧ f z' ≠ 0 := by
  intro z hz ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hJ z hz
  set r : ℝ := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hr_ε : r < ε := by dsimp [r]; linarith [min_le_left ε δ]
  have hr_δ : r < δ := by dsimp [r]; linarith [min_le_right ε δ]
  have h1 : z + r ∈ J := hsub (by
    simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]; exact hr_δ)
  have h2 : z + r / 2 ∈ J := hsub (by
    simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith)
  by_cases hne1 : z + r = z₀
  · refine ⟨z + r / 2, h2, ?_, hf _ h2 (by linarith)⟩
    simp only [add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith
  · refine ⟨z + r, h1, ?_, hf _ h1 hne1⟩
    simp only [add_sub_cancel_left, abs_of_pos hr]; exact hr_ε

/-- Density on an open set `J` of points where `f` is nonzero whenever `f` only vanishes when
`exp(freq * (C1 - z))^2 = K` (`freq ≠ 0`). -/
theorem dense_exp_sq_ne {J : Set ℝ} (hJ : IsOpen J) {freq C1 K : ℝ} (hfreq : freq ≠ 0)
    {f : ℝ → ℝ} (hf : ∀ z ∈ J, Real.exp (freq * (C1 - z)) ^ 2 ≠ K → f z ≠ 0) :
    ∀ z ∈ J, ∀ ε > 0, ∃ z' ∈ J, |z' - z| < ε ∧ f z' ≠ 0 := by
  intro z hz ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hJ z hz
  set r : ℝ := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hr_ε : r < ε := by dsimp [r]; linarith [min_le_left ε δ]
  have hr_δ : r < δ := by dsimp [r]; linarith [min_le_right ε δ]
  have h1 : z + r ∈ J := hsub (by
    simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]; exact hr_δ)
  have h2 : z + r / 2 ∈ J := hsub (by
    simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith)
  have hnot_both : Real.exp (freq * (C1 - (z + r))) ^ 2 ≠ K ∨
      Real.exp (freq * (C1 - (z + r / 2))) ^ 2 ≠ K := by
    by_contra hboth
    push Not at hboth
    have heq : Real.exp (freq * (C1 - (z + r))) ^ 2 =
        Real.exp (freq * (C1 - (z + r / 2))) ^ 2 := hboth.1.trans hboth.2.symm
    have hexp_eq : Real.exp ((2 : ℝ) * (freq * (C1 - (z + r)))) =
        Real.exp ((2 : ℝ) * (freq * (C1 - (z + r / 2)))) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_nat_mul]
      exact heq
    have hlog : (2 : ℝ) * (freq * (C1 - (z + r))) = (2 : ℝ) * (freq * (C1 - (z + r / 2))) :=
      Real.exp_injective hexp_eq
    have hprod : (2 : ℝ) * (freq * (r / 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | h0
    · norm_num at h0
    · rcases mul_eq_zero.mp h0 with h0' | h0'
      · exact hfreq h0'
      · linarith
  rcases hnot_both with hne1 | hne2
  · refine ⟨z + r, h1, ?_, hf _ h1 hne1⟩
    simp only [add_sub_cancel_left, abs_of_pos hr]; exact hr_ε
  · refine ⟨z + r / 2, h2, ?_, hf _ h2 hne2⟩
    simp only [add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith

/-- Density of points where `sin(freq * (C1 - z)) ≠ 0` inside `{t | cos(freq * (C1 - t)) ≠ 0}`
(`freq > 0`). -/
theorem dense_sin_ne_of_cos_ne {freq C1 : ℝ} (hfreq : 0 < freq) :
    ∀ z ∈ ({t : ℝ | Real.cos (freq * (C1 - t)) ≠ 0} : Set ℝ), ∀ ε > 0,
      ∃ z' ∈ ({t : ℝ | Real.cos (freq * (C1 - t)) ≠ 0} : Set ℝ), |z' - z| < ε ∧
        Real.sin (freq * (C1 - z')) ≠ 0 := by
  intro z hz ε hε
  let J : Set ℝ := {t : ℝ | Real.cos (freq * (C1 - t)) ≠ 0}
  have hJ : IsOpen J := isOpen_ne.preimage
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hJ z hz
  by_cases hsin : Real.sin (freq * (C1 - z)) ≠ 0
  · exact ⟨z, hz, by simpa using hε, hsin⟩
  · push Not at hsin
    set r : ℝ := min (min ε δ / 2) (Real.pi / (2 * freq))
    have hr : 0 < r :=
      lt_min (half_pos (lt_min hε hδ)) (div_pos Real.pi_pos (mul_pos two_pos hfreq))
    have hr_lt : r < ε := lt_of_le_of_lt (min_le_left _ _)
      (by linarith [min_le_left ε δ, half_pos (lt_min hε hδ)])
    have hz' : z + r ∈ J := hsub (by
      simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
      exact lt_of_le_of_lt (min_le_left _ _)
        (by linarith [min_le_right ε δ, half_pos (lt_min hε hδ)]))
    refine ⟨z + r, hz', by simpa [abs_of_pos hr] using hr_lt, ?_⟩
    have hfr_pos : 0 < freq * r := mul_pos hfreq hr
    have hfr_le : freq * r ≤ Real.pi / 2 := by
      have h1 : r ≤ Real.pi / (2 * freq) := min_le_right _ _
      calc freq * r ≤ freq * (Real.pi / (2 * freq)) := mul_le_mul_of_nonneg_left h1 hfreq.le
        _ = Real.pi / 2 := by field_simp [hfreq.ne']
    have hdiff : freq * (C1 - (z + r)) = freq * (C1 - z) - freq * r := by ring
    rw [hdiff, Real.sin_sub, hsin, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero (hz : Real.cos (freq * (C1 - z)) ≠ 0) (Real.sin_pos_of_pos_of_lt_pi hfr_pos
      (lt_of_le_of_lt hfr_le (by linarith [Real.pi_pos]))).ne'

/-! ### 2. Subsection 4.1: Classical KdV equation $a(u) = 6u$ -/

/-- Classical KdV nonlinearity $a(u) = 6u$. -/
def kdvA (u : ℝ) : ℝ := 6 * u

theorem kdvA_def : kdvA = fun u : ℝ ↦ 6 * u := by rfl

@[simp, grind =]
theorem kdvA_apply (u : ℝ) : kdvA u = 6 * u := by rfl

/-- First primitive $H_1(y) = \frac{c}{2} y^2 - 2 y^3$ for classical KdV. -/
def kdvH1 (c y : ℝ) : ℝ := (c / 2) * y ^ 2 - 2 * y ^ 3

theorem kdvH1_def (c : ℝ) : kdvH1 c = fun y : ℝ ↦ (c / 2) * y ^ 2 - 2 * y ^ 3 := by rfl

@[simp, grind =]
theorem kdvH1_apply (c y : ℝ) : kdvH1 c y = (c / 2) * y ^ 2 - 2 * y ^ 3 := by rfl

/-- Second primitive $H_2(y) = \frac{c}{2} y - y^2$ for classical KdV. -/
def kdvH2 (c y : ℝ) : ℝ := (c / 2) * y - y ^ 2

theorem kdvH2_def (c : ℝ) : kdvH2 c = fun y : ℝ ↦ (c / 2) * y - y ^ 2 := by rfl

@[simp, grind =]
theorem kdvH2_apply (c y : ℝ) : kdvH2 c y = (c / 2) * y - y ^ 2 := by rfl

/-- Verification of $H_1'(y) = y(c - 6y)$ for classical KdV. -/
theorem hasDerivAt_kdvH1 (c y : ℝ) : HasDerivAt (kdvH1 c) (y * (c - kdvA y)) y := by
  convert ((hasDerivAt_pow 2 y).const_mul (c / 2)).sub ((hasDerivAt_pow 3 y).const_mul 2) using 1
  · ext t; simp [kdvH1_apply]
  · rw [kdvA_apply]; ring

/-- Verification of $H_2'(y) = H_1(y) / y^2$ ($y \neq 0$) for classical KdV. -/
theorem hasDerivAt_kdvH2 (c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (kdvH2 c) (kdvH1 c y / y ^ 2) y := by
  convert ((hasDerivAt_id y).const_mul (c / 2)).sub (hasDerivAt_pow 2 y) using 1
  · ext t; simp [kdvH2_apply]
  · rw [kdvH1_apply]; field_simp; ring

/-- Reduced radicand $y(C_2 + 2 H_2(y)) - 2 C_3 = -2y^3 + c y^2 + C_2 y - 2 C_3$. -/
theorem kdv_radicand_eq (c C2 C3 y : ℝ) :
    y * (C2 + 2 * kdvH2 c y) - 2 * C3 = -2 * y ^ 3 + c * y ^ 2 + C2 * y - 2 * C3 := by
  simp [kdvH2_apply]; ring

/-- Reduced Pfaffian $1$-form $\omega_1|_{\Sigma_{(C_2, C_3)}} =
-\sqrt{-2y^3 + c y^2 + C_2 y - 2 C_3}\,dz + dy$. -/
theorem kdv_pfaffianForm_omega1 (c C2 C3 : ℝ) {r : Fin 2 → ℝ} (hr1 : r 1 ≠ 0)
    (hpos : 0 < -2 * r 1 ^ 3 + c * r 1 ^ 2 + C2 * r 1 - 2 * C3) :
    pullbackForm (gKdVIota2 (kdvH2 c) C2 C3)
        (pullbackForm (gKdVIota3 (kdvH1 c) C3)
          (cinfPfaffianForm (gKdVODERhs kdvA c) gKdVCInfStructure 0)) r =
      (-Real.sqrt (-2 * r 1 ^ 3 + c * r 1 ^ 2 + C2 * r 1 - 2 * C3)) • coordOneForm 0 r +
        coordOneForm 1 r := by
  have hrad := kdv_radicand_eq c C2 C3 (r 1)
  rw [pullbackForm_gKdVIota2_omega1 kdvA c C2 C3 hr1 (hrad ▸ hpos)
    (hasDerivAt_kdvH1 c (r 1)).differentiableAt (hasDerivAt_kdvH2 c hr1).differentiableAt, hrad]

/-- Source formula $H_{3,\arctan}(c, y) = -\frac{2}{\sqrt{c}}\arctan\sqrt{\frac{c - 2y}{c}}$
printed in line 464 of `main_arxiv.tex` for $c > 0$. -/
def kdvH3Arctan (c y : ℝ) : ℝ :=
  -(2 / Real.sqrt c) * Real.arctan (Real.sqrt ((c - 2 * y) / c))

@[simp, grind =]
theorem kdvH3Arctan_apply (c y : ℝ) :
    kdvH3Arctan c y = -(2 / Real.sqrt c) * Real.arctan (Real.sqrt ((c - 2 * y) / c)) := by rfl

/-- **Erratum 1 counterexample (Subsection 4.1, line 464)**: at $c = 4$, $y = 1$,
$H_{3,\arctan}'(4, 1) = (3\sqrt{2})^{-1} \neq (-2 y^3 + c y^2)^{-1/2} = (\sqrt{2})^{-1}$. -/
theorem kdv_arctan_firstIntegral_counterexample :
    HasDerivAt (kdvH3Arctan 4) (1 / (3 * Real.sqrt 2)) 1 ∧
      1 / (3 * Real.sqrt 2) ≠ 1 / Real.sqrt (-2 * (1 : ℝ) ^ 3 + 4 * 1 ^ 2) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hhalf : (4 - 2 * (1 : ℝ)) / 4 = 1 / 2 := by norm_num
  have hq : HasDerivAt (fun t : ℝ ↦ (4 - 2 * t) / 4) (-2 / 4) 1 := by
    convert ((hasDerivAt_const (1 : ℝ) (4 : ℝ)).sub ((hasDerivAt_id (1 : ℝ)).const_mul 2)).div_const
      (4 : ℝ) using 1
    · ext t; simp
    · ring
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((4 - 2 * t) / 4))
      ((-2 / 4) / (2 * Real.sqrt ((4 - 2 * (1 : ℝ)) / 4))) 1 :=
    hq.sqrt (by rw [hhalf]; norm_num)
  have hat : HasDerivAt (Real.arctan ∘ fun t : ℝ ↦ Real.sqrt ((4 - 2 * t) / 4))
      ((1 / (1 + Real.sqrt ((4 - 2 * (1 : ℝ)) / 4) ^ 2)) *
        ((-2 / 4) / (2 * Real.sqrt ((4 - 2 * (1 : ℝ)) / 4)))) 1 :=
    (Real.hasDerivAt_arctan _).comp 1 hsq
  have hd : HasDerivAt (kdvH3Arctan 4) (1 / (3 * Real.sqrt 2)) 1 := by
    convert hat.const_mul (-(2 / Real.sqrt 4)) using 1
    · rfl
    · rw [h4, hhalf, Real.sq_sqrt (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
      field_simp [h2pos.ne']; rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨hd, ?_⟩
  rw [show -2 * (1 : ℝ) ^ 3 + 4 * 1 ^ 2 = 2 by norm_num]
  intro heq
  have h1 := congrArg (· * (3 * Real.sqrt 2)) heq
  field_simp [h2pos.ne'] at h1; linarith

/-- Sharp repair for $c > 0$: $H_{3,\mathrm{arctanh}}(c, y) =
-\frac{2}{\sqrt{c}}\mathrm{arctanh}\sqrt{\frac{c - 2y}{c}}$. -/
def kdvH3Arctanh (c y : ℝ) : ℝ :=
  -(2 / Real.sqrt c) * realArctanh (Real.sqrt ((c - 2 * y) / c))

@[simp, grind =]
theorem kdvH3Arctanh_apply (c y : ℝ) :
    kdvH3Arctanh c y = -(2 / Real.sqrt c) * realArctanh (Real.sqrt ((c - 2 * y) / c)) := by rfl

/-- **Erratum 1 sharp repair**: for $c > 0$ and $0 < y < c / 2$,
$H_{3,\mathrm{arctanh}}'(c, y) = (-2 y^3 + c y^2)^{-1/2}$. -/
theorem kdv_arctanh_firstIntegral_deriv {c y : ℝ} (hc : 0 < c) (hy0 : 0 < y) (hyc : y < c / 2) :
    HasDerivAt (kdvH3Arctanh c) (1 / Real.sqrt (-2 * y ^ 3 + c * y ^ 2)) y := by
  have hc2y : 0 < c - 2 * y := by linarith
  have hratio_pos : 0 < (c - 2 * y) / c := div_pos hc2y hc
  have hratio_lt : (c - 2 * y) / c < 1 := by rw [div_lt_one hc]; linarith
  have hsqrt_pos : 0 < Real.sqrt ((c - 2 * y) / c) := Real.sqrt_pos.mpr hratio_pos
  have hsqrt_lt : Real.sqrt ((c - 2 * y) / c) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hq : HasDerivAt (fun t : ℝ ↦ (c - 2 * t) / c) (-2 / c) y := by
    convert ((hasDerivAt_const y c).sub ((hasDerivAt_id y).const_mul 2)).div_const c using 1
    · ext t; simp
    · ring
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((c - 2 * t) / c))
      ((-2 / c) / (2 * Real.sqrt ((c - 2 * y) / c))) y := hq.sqrt hratio_pos.ne'
  have hat : HasDerivAt (realArctanh ∘ fun t : ℝ ↦ Real.sqrt ((c - 2 * t) / c))
      ((1 / (1 - Real.sqrt ((c - 2 * y) / c) ^ 2)) *
        ((-2 / c) / (2 * Real.sqrt ((c - 2 * y) / c)))) y :=
    (hasDerivAt_realArctanh (by linarith) hsqrt_lt).comp y hsq
  convert hat.const_mul (-(2 / Real.sqrt c)) using 1
  · rfl
  · have hrad : -2 * y ^ 3 + c * y ^ 2 = y ^ 2 * (c - 2 * y) := by ring
    rw [Real.sq_sqrt hratio_pos.le, Real.sqrt_div hc2y.le, hrad,
      Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy0.le]
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hsc2y : Real.sqrt (c - 2 * y) ≠ 0 := (Real.sqrt_pos.mpr hc2y).ne'
    field_simp [hsc, hsc2y, hy0.ne']; ring

/-- **Erratum 1 inversion**: for $c > 0$, $0 < y < c / 2$, and $z \le C_1$,
$z - H_{3,\mathrm{arctanh}}(c, y) = C_1 \iff
y = \frac{c}{2}\mathrm{sech}^2\left(\frac{\sqrt{c}}{2}(C_1 - z)\right)$. -/
theorem kdv_arctanh_implicit_solution {c C1 y z : ℝ} (hc : 0 < c) (hy0 : 0 < y) (hyc : y < c / 2)
    (hz : z ≤ C1) :
    z - kdvH3Arctanh c y = C1 ↔
      y = (c / 2) * (Real.cosh ((Real.sqrt c / 2) * (C1 - z)))⁻¹ ^ 2 := by
  set θ : ℝ := (Real.sqrt c / 2) * (C1 - z)
  have hθ : 0 ≤ θ := mul_nonneg (div_nonneg (Real.sqrt_nonneg c) zero_le_two) (sub_nonneg.mpr hz)
  have hc2y : 0 < c - 2 * y := by linarith
  have hratio_pos : 0 < (c - 2 * y) / c := div_pos hc2y hc
  have hratio_lt : (c - 2 * y) / c < 1 := by rw [div_lt_one hc]; linarith
  have hsqrt_pos : 0 < Real.sqrt ((c - 2 * y) / c) := Real.sqrt_pos.mpr hratio_pos
  have hsqrt_lt : Real.sqrt ((c - 2 * y) / c) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hcosh_ne : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hsech_sq : 1 - Real.tanh θ ^ 2 = (Real.cosh θ)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have h1 := Real.cosh_sq_sub_sinh_sq θ
    field_simp [hcosh_ne]; linarith
  constructor
  · intro himp
    have hat_eq : realArctanh (Real.sqrt ((c - 2 * y) / c)) = θ := by
      simp only [kdvH3Arctanh_apply, θ] at himp ⊢
      have hmul := congrArg (fun r ↦ (Real.sqrt c / 2) * r) himp
      field_simp [hsc] at hmul ⊢; linarith
    have h1 : 0 < 1 + Real.sqrt ((c - 2 * y) / c) := by linarith
    have h2 : 0 < 1 - Real.sqrt ((c - 2 * y) / c) := by linarith
    have hexp : (1 + Real.sqrt ((c - 2 * y) / c)) / (1 - Real.sqrt ((c - 2 * y) / c)) =
        Real.exp (2 * θ) := by
      have hlog := congrArg (fun r ↦ 2 * r) hat_eq
      simp only [realArctanh_apply] at hlog
      rw [← show Real.log ((1 + Real.sqrt ((c - 2 * y) / c)) /
          (1 - Real.sqrt ((c - 2 * y) / c))) = 2 * θ by linarith, Real.exp_log (div_pos h1 h2)]
    have hsqrt_eq : Real.sqrt ((c - 2 * y) / c) = Real.tanh θ := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hexp_pos : 0 < Real.exp θ := Real.exp_pos θ
      have hexp2 : Real.exp (2 * θ) = Real.exp θ ^ 2 := by rw [two_mul, Real.exp_add, sq]
      rw [hexp2] at hexp
      have hcross : (1 + Real.sqrt ((c - 2 * y) / c)) * 1 =
          Real.exp θ ^ 2 * (1 - Real.sqrt ((c - 2 * y) / c)) := by
        rw [← hexp, div_mul_cancel₀ _ h2.ne', mul_one]
      have hne : Real.exp θ + Real.exp (-θ) ≠ 0 := by positivity
      rw [Real.exp_neg θ]; field_simp [hexp_pos.ne', hne]; linarith
    have hsq_eq : (c - 2 * y) / c = Real.tanh θ ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt hratio_pos.le]
    have hsub : 2 * y / c = (Real.cosh θ)⁻¹ ^ 2 := by
      calc 2 * y / c = 1 - (c - 2 * y) / c := by field_simp [hc.ne']; ring
        _ = 1 - Real.tanh θ ^ 2 := by rw [hsq_eq]
        _ = (Real.cosh θ)⁻¹ ^ 2 := hsech_sq
    field_simp [hc.ne', hcosh_ne] at hsub ⊢; linarith
  · intro hy_eq
    have hratio_eq : (c - 2 * y) / c = Real.tanh θ ^ 2 := by
      rw [hy_eq, ← hsech_sq]; field_simp [hc.ne']; ring
    have htanh_nonneg : 0 ≤ Real.tanh θ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hθ) (Real.cosh_pos θ).le
    rw [kdvH3Arctanh_apply, hratio_eq, Real.sqrt_sq htanh_nonneg, realArctanh_tanh]
    dsimp only [θ]; field_simp [hsc]; ring

/-- Explicit $\mathrm{sech}^2$ traveling-wave ODE profile for classical KdV ($c > 0$,
line 474). -/
def kdvSechSqODE (c C1 z : ℝ) : ℝ :=
  (c / 2) * (Real.cosh ((Real.sqrt c / 2) * (C1 - z)))⁻¹ ^ 2

@[simp, grind =]
theorem kdvSechSqODE_apply (c C1 z : ℝ) :
    kdvSechSqODE c C1 z = (c / 2) * (Real.cosh ((Real.sqrt c / 2) * (C1 - z)))⁻¹ ^ 2 := by rfl

/-- Explicit $\mathrm{sech}^2$ traveling-wave PDE solution for classical KdV ($c > 0$,
line 484). -/
def kdvSechSqPDE (c C1 x t : ℝ) : ℝ :=
  (c / 2) * (Real.cosh ((Real.sqrt c / 2) * (-x + c * t + C1)))⁻¹ ^ 2

@[simp, grind =]
theorem kdvSechSqPDE_apply (c C1 x t : ℝ) :
    kdvSechSqPDE c C1 x t = (c / 2) * (Real.cosh ((Real.sqrt c / 2) * (-x + c * t + C1)))⁻¹ ^ 2 :=
  by rfl

theorem kdvSechSqPDE_eq_travelingWaveAnsatz (c C1 : ℝ) :
    kdvSechSqPDE c C1 = travelingWaveAnsatz c (kdvSechSqODE c C1) := by
  ext x t
  simp only [kdvSechSqPDE_apply, travelingWaveAnsatz_apply, kdvSechSqODE_apply]
  ring_nf

private theorem hasDerivAt_kdvSechSqODE (c C1 z : ℝ) :
    HasDerivAt (kdvSechSqODE c C1)
      (kdvSechSqODE c C1 z * Real.sqrt c * Real.tanh ((Real.sqrt c / 2) * (C1 - z))) z := by
  set θ : ℝ → ℝ := fun t ↦ (Real.sqrt c / 2) * (C1 - t)
  have hθ : HasDerivAt θ (-(Real.sqrt c / 2)) z := by
    convert ((hasDerivAt_const z C1).sub (hasDerivAt_id z)).const_mul (Real.sqrt c / 2) using 1
    · ext t; simp [θ]
    · ring
  have hcosh : HasDerivAt (fun t ↦ Real.cosh (θ t)) (Real.sinh (θ z) * (-(Real.sqrt c / 2))) z :=
    (Real.hasDerivAt_cosh (θ z)).comp z hθ
  convert ((hcosh.inv (Real.cosh_pos (θ z)).ne').pow 2).const_mul (c / 2) using 1
  · ext t; simp [kdvSechSqODE_apply, θ]
  · rw [kdvSechSqODE_apply, Real.tanh_eq_sinh_div_cosh]
    simp only [Pi.inv_apply]
    have hc0 : Real.cosh (θ z) ≠ 0 := (Real.cosh_pos _).ne'
    have hθz : (Real.sqrt c / 2) * (C1 - z) = θ z := rfl
    rw [hθz]
    field_simp [hc0]; ring
    rw [mul_assoc _ (Real.cosh (θ z)) _, mul_inv_cancel₀ hc0, mul_one]

private theorem contDiff_kdvSechSqODE (c C1 : ℝ) : ContDiff ℝ 3 (kdvSechSqODE c C1) := by
  have hθ : ContDiff ℝ 3 (fun t : ℝ ↦ (Real.sqrt c / 2) * (C1 - t)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  have hinv : ContDiff ℝ 3 (fun t : ℝ ↦ (Real.cosh ((Real.sqrt c / 2) * (C1 - t)))⁻¹) :=
    ((Real.contDiff_cosh.of_le le_top).comp hθ).inv fun t ↦ (Real.cosh_pos _).ne'
  exact contDiff_const.mul (hinv.pow 2)

/-- For $c > 0$, `kdvSechSqODE c C1` solves $-c y' + y''' + 6 y y' = 0$ on $\mathbb{R}$. -/
theorem kdvSechSqODE_solves_ode {c : ℝ} (hc : 0 < c) (C1 z : ℝ) :
    -c * deriv (kdvSechSqODE c C1) z + iteratedDeriv 3 (kdvSechSqODE c C1) z +
      6 * kdvSechSqODE c C1 z * deriv (kdvSechSqODE c C1) z = 0 := by
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq : ∀ t ∈ (Set.univ : Set ℝ),
      deriv (kdvSechSqODE c C1) t ^ 2 =
        2 * kdvSechSqODE c C1 t * kdvH2 c (kdvSechSqODE c C1 t) := by
    intro t _
    rw [(hasDerivAt_kdvSechSqODE c C1 t).deriv, kdvSechSqODE_apply, kdvH2_apply]
    set θ : ℝ := (Real.sqrt c / 2) * (C1 - t)
    have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
    have hsech : 1 - Real.tanh θ ^ 2 = (Real.cosh θ)⁻¹ ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have h1 := Real.cosh_sq_sub_sinh_sq θ
      field_simp [hcosh]; linarith
    have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    calc ((c / 2) * (Real.cosh θ)⁻¹ ^ 2 * Real.sqrt c * Real.tanh θ) ^ 2
        = (c / 2) ^ 2 * (Real.cosh θ)⁻¹ ^ 4 * Real.sqrt c ^ 2 * Real.tanh θ ^ 2 := by ring
      _ = (c / 2) ^ 2 * (Real.cosh θ)⁻¹ ^ 4 * c * (1 - (Real.cosh θ)⁻¹ ^ 2) := by
          rw [hsc2, ← hsech]; ring
      _ = 2 * ((c / 2) * (Real.cosh θ)⁻¹ ^ 2) *
            ((c / 2) * ((c / 2) * (Real.cosh θ)⁻¹ ^ 2) - ((c / 2) * (Real.cosh θ)⁻¹ ^ 2) ^ 2) := by
          ring
  have hdense := dense_ne_of_ne_single isOpen_univ C1
    (f := deriv (kdvSechSqODE c C1)) fun t _ ht ↦ by
      rw [(hasDerivAt_kdvSechSqODE c C1 t).deriv]
      have hy0 : kdvSechSqODE c C1 t ≠ 0 := by rw [kdvSechSqODE_apply]; positivity
      have hθ0 : (Real.sqrt c / 2) * (C1 - t) ≠ 0 :=
        mul_ne_zero (div_ne_zero hsc two_ne_zero) (sub_ne_zero.mpr ht.symm)
      have htanh0 : Real.tanh ((Real.sqrt c / 2) * (C1 - t)) ≠ 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_ne_zero (Real.sinh_ne_zero.mpr hθ0) (Real.cosh_pos _).ne'
      exact mul_ne_zero (mul_ne_zero hy0 hsc) htanh0
  have h := ode_of_sq_deriv_eq_two_mul_H2 (a := kdvA) (H1 := kdvH1 c) (H2 := kdvH2 c)
    (y := kdvSechSqODE c C1) (Iy := {w : ℝ | w ≠ 0}) isOpen_univ
    (continuous_const.mul continuous_id).continuousOn (contDiff_kdvSechSqODE c C1).contDiffOn
    (fun t _ ↦ by rw [kdvSechSqODE_apply]; change _ ≠ 0; positivity) (fun _ hw ↦ hw)
    (fun w _ ↦ hasDerivAt_kdvH1 c w) (fun _ hw ↦ hasDerivAt_kdvH2 c hw) hsq hdense z trivial
  rw [kdvA_apply] at h; exact h

/-- For $c > 0$, `kdvSechSqPDE c C1` is a global classical solution to the KdV PDE on
$\mathbb{R}^2$ (line 484). -/
theorem kdvSechSqPDE_isGKdVSolOn {c : ℝ} (hc : 0 < c) (C1 : ℝ) :
    IsGKdVSolOn kdvA (kdvSechSqPDE c C1) Set.univ := by
  rw [kdvSechSqPDE_eq_travelingWaveAnsatz]
  have h := (isGKdVSolOn_travelingWaveAnsatz_iff isOpen_univ
    (contDiff_kdvSechSqODE c C1).contDiffOn).mpr fun z _ ↦ kdvSechSqODE_solves_ode hc C1 z
  simpa [show (fun y : ℝ ↦ 6 * y) = kdvA from funext fun y ↦ (kdvA_apply y).symm] using h

/-- Source formula $H_{3,\arctan,-}(c, y) = \frac{2}{\sqrt{-c}}\arctan\sqrt{\frac{2y - c}{c}}$
for $c < 0$ and $y < c / 2$ (line 468). -/
def kdvH3ArctanNeg (c y : ℝ) : ℝ :=
  (2 / Real.sqrt (-c)) * Real.arctan (Real.sqrt ((2 * y - c) / c))

@[simp, grind =]
theorem kdvH3ArctanNeg_apply (c y : ℝ) :
    kdvH3ArctanNeg c y = (2 / Real.sqrt (-c)) * Real.arctan (Real.sqrt ((2 * y - c) / c)) := by rfl

/-- Derivative of $H_{3,\arctan,-}(c, y)$ for $c < 0$ and $y < c / 2$ (along the negative branch
$y_1 = -\sqrt{-2y^3 + c y^2}$). -/
theorem kdv_neg_arctan_firstIntegral_deriv {c y : ℝ} (hc : c < 0) (hyc : y < c / 2) :
    HasDerivAt (kdvH3ArctanNeg c) (-1 / Real.sqrt (-2 * y ^ 3 + c * y ^ 2)) y := by
  have hnc : 0 < -c := neg_pos.mpr hc
  have hy0 : y < 0 := by linarith
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy0.ne
  have hc2y : 0 < c - 2 * y := by linarith
  have hratio_eq : (2 * y - c) / c = (c - 2 * y) / (-c) := by field_simp [hc.ne', hnc.ne']; ring
  have hratio_pos : 0 < (2 * y - c) / c := by rw [hratio_eq]; exact div_pos hc2y hnc
  have hq : HasDerivAt (fun t : ℝ ↦ (2 * t - c) / c) (2 / c) y := by
    convert (((hasDerivAt_id y).const_mul 2).sub_const c).div_const c using 1
    · ext t; simp
    · ring
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((2 * t - c) / c))
      ((2 / c) / (2 * Real.sqrt ((2 * y - c) / c))) y := hq.sqrt hratio_pos.ne'
  have hat : HasDerivAt (Real.arctan ∘ fun t : ℝ ↦ Real.sqrt ((2 * t - c) / c))
      ((1 / (1 + Real.sqrt ((2 * y - c) / c) ^ 2)) *
        ((2 / c) / (2 * Real.sqrt ((2 * y - c) / c)))) y :=
    (Real.hasDerivAt_arctan _).comp y hsq
  convert hat.const_mul (2 / Real.sqrt (-c)) using 1
  · rfl
  · rw [Real.sq_sqrt hratio_pos.le, hratio_eq, Real.sqrt_div hc2y.le]
    have hrad : -2 * y ^ 3 + c * y ^ 2 = (-y) ^ 2 * (c - 2 * y) := by ring
    rw [hrad, Real.sqrt_mul (sq_nonneg (-y)), Real.sqrt_sq (neg_nonneg.mpr hy0.le)]
    have hsnc : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.mpr hnc).ne'
    have hsc2y : Real.sqrt (c - 2 * y) ≠ 0 := (Real.sqrt_pos.mpr hc2y).ne'
    field_simp [hc.ne, hsnc, hsc2y, hy0.ne, hny]; ring

/-- Explicit $\mathrm{sec}^2$ traveling-wave ODE profile for classical KdV ($c < 0$, line 479). -/
def kdvSecSqODE (c C1 z : ℝ) : ℝ :=
  (c / 2) * (Real.cos ((Real.sqrt (-c) / 2) * (C1 - z)))⁻¹ ^ 2

@[simp, grind =]
theorem kdvSecSqODE_apply (c C1 z : ℝ) :
    kdvSecSqODE c C1 z = (c / 2) * (Real.cos ((Real.sqrt (-c) / 2) * (C1 - z)))⁻¹ ^ 2 := by rfl

/-- Explicit $\mathrm{sec}^2$ traveling-wave PDE solution for classical KdV ($c < 0$, line 488). -/
def kdvSecSqPDE (c C1 x t : ℝ) : ℝ :=
  (c / 2) * (Real.cos ((Real.sqrt (-c) / 2) * (-x + c * t + C1)))⁻¹ ^ 2

@[simp, grind =]
theorem kdvSecSqPDE_apply (c C1 x t : ℝ) :
    kdvSecSqPDE c C1 x t = (c / 2) * (Real.cos ((Real.sqrt (-c) / 2) * (-x + c * t + C1)))⁻¹ ^ 2 :=
  by rfl

theorem kdvSecSqPDE_eq_travelingWaveAnsatz (c C1 : ℝ) :
    kdvSecSqPDE c C1 = travelingWaveAnsatz c (kdvSecSqODE c C1) := by
  ext x t
  simp only [kdvSecSqPDE_apply, travelingWaveAnsatz_apply, kdvSecSqODE_apply]
  ring_nf

private theorem hasDerivAt_kdvSecSqODE {c C1 z : ℝ}
    (hcos : Real.cos ((Real.sqrt (-c) / 2) * (C1 - z)) ≠ 0) :
    HasDerivAt (kdvSecSqODE c C1)
      (-kdvSecSqODE c C1 z * Real.sqrt (-c) *
        (Real.sin ((Real.sqrt (-c) / 2) * (C1 - z)) /
          Real.cos ((Real.sqrt (-c) / 2) * (C1 - z)))) z := by
  set θ : ℝ → ℝ := fun t ↦ (Real.sqrt (-c) / 2) * (C1 - t)
  have hθ : HasDerivAt θ (-(Real.sqrt (-c) / 2)) z := by
    convert ((hasDerivAt_const z C1).sub (hasDerivAt_id z)).const_mul (Real.sqrt (-c) / 2) using 1
    · ext t; simp [θ]
    · ring
  have hcos_d : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ z) * (-(Real.sqrt (-c) / 2))) z :=
    (Real.hasDerivAt_cos (θ z)).comp z hθ
  convert ((hcos_d.inv hcos).pow 2).const_mul (c / 2) using 1
  · ext t; simp [kdvSecSqODE_apply, θ]
  · rw [kdvSecSqODE_apply]; simp only [Pi.inv_apply, θ]; field_simp [hcos]; ring

private theorem contDiffOn_kdvSecSqODE (c C1 : ℝ) :
    ContDiffOn ℝ 3 (kdvSecSqODE c C1) {z : ℝ | Real.cos ((Real.sqrt (-c) / 2) * (C1 - z)) ≠ 0} := by
  let S : Set ℝ := {z : ℝ | Real.cos ((Real.sqrt (-c) / 2) * (C1 - z)) ≠ 0}
  have hθ : ContDiffOn ℝ 3 (fun t : ℝ ↦ (Real.sqrt (-c) / 2) * (C1 - t)) S :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hinv : ContDiffOn ℝ 3 (fun t : ℝ ↦ (Real.cos ((Real.sqrt (-c) / 2) * (C1 - t)))⁻¹) S :=
    ((Real.contDiff_cos.of_le le_top).comp_contDiffOn hθ).inv fun _ hz ↦ hz
  exact contDiffOn_const.mul (hinv.pow 2)

/-- For $c < 0$, `kdvSecSqODE c C1` solves $-c y' + y''' + 6 y y' = 0$ wherever
$\cos\left(\frac{\sqrt{-c}}{2}(C_1 - z)\right) \neq 0$ (line 479). -/
theorem kdvSecSqODE_solves_ode {c C1 z : ℝ} (hc : c < 0)
    (hcos : Real.cos ((Real.sqrt (-c) / 2) * (C1 - z)) ≠ 0) :
    -c * deriv (kdvSecSqODE c C1) z + iteratedDeriv 3 (kdvSecSqODE c C1) z +
      6 * kdvSecSqODE c C1 z * deriv (kdvSecSqODE c C1) z = 0 := by
  have hnc : 0 < -c := neg_pos.mpr hc
  have hsnc : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.mpr hnc).ne'
  let J : Set ℝ := {t : ℝ | Real.cos ((Real.sqrt (-c) / 2) * (C1 - t)) ≠ 0}
  have hJ : IsOpen J := isOpen_ne.preimage
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hsq : ∀ t ∈ J,
      deriv (kdvSecSqODE c C1) t ^ 2 = 2 * kdvSecSqODE c C1 t * kdvH2 c (kdvSecSqODE c C1 t) := by
    intro t ht
    rw [(hasDerivAt_kdvSecSqODE ht).deriv, kdvSecSqODE_apply, kdvH2_apply]
    set θ : ℝ := (Real.sqrt (-c) / 2) * (C1 - t)
    have htcos : Real.cos θ ≠ 0 := ht
    have hsnc2 : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt hnc.le
    have hsc_id : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    change (-((c / 2) * (Real.cos θ)⁻¹ ^ 2) * Real.sqrt (-c) * (Real.sin θ / Real.cos θ)) ^ 2 =
      2 * ((c / 2) * (Real.cos θ)⁻¹ ^ 2) *
        ((c / 2) * ((c / 2) * (Real.cos θ)⁻¹ ^ 2) - ((c / 2) * (Real.cos θ)⁻¹ ^ 2) ^ 2)
    field_simp [htcos]; rw [hsnc2, hsc_id]; ring
  have hdense : ∀ t ∈ J, ∀ ε > 0, ∃ t' ∈ J, |t' - t| < ε ∧ deriv (kdvSecSqODE c C1) t' ≠ 0 := by
    intro t ht ε hε
    obtain ⟨t', ht', hdist, hsin⟩ :=
      dense_sin_ne_of_cos_ne (div_pos (Real.sqrt_pos.mpr hnc) two_pos) t ht ε hε
    refine ⟨t', ht', hdist, ?_⟩
    rw [(hasDerivAt_kdvSecSqODE ht').deriv]
    have hy0 : kdvSecSqODE c C1 t' ≠ 0 := by
      rw [kdvSecSqODE_apply]
      exact mul_ne_zero (div_ne_zero hc.ne two_ne_zero) (pow_ne_zero 2 (inv_ne_zero ht'))
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy0) hsnc) (div_ne_zero hsin ht')
  have h := ode_of_sq_deriv_eq_two_mul_H2 (a := kdvA) (H1 := kdvH1 c) (H2 := kdvH2 c)
    (y := kdvSecSqODE c C1) (Iy := {w : ℝ | w ≠ 0}) hJ
    (continuous_const.mul continuous_id).continuousOn (contDiffOn_kdvSecSqODE c C1)
    (fun t ht ↦ by
      rw [kdvSecSqODE_apply]
      exact mul_ne_zero (div_ne_zero hc.ne two_ne_zero) (pow_ne_zero 2 (inv_ne_zero ht)))
    (fun _ hw ↦ hw) (fun w _ ↦ hasDerivAt_kdvH1 c w) (fun _ hw ↦ hasDerivAt_kdvH2 c hw)
    hsq hdense z hcos
  rw [kdvA_apply] at h; exact h

/-- For $c < 0$, `kdvSecSqPDE c C1` is a classical KdV solution on the open set where
$\cos\left(\frac{\sqrt{-c}}{2}(-x + c t + C_1)\right) \neq 0$ (line 488). -/
theorem kdvSecSqPDE_isGKdVSolOn {c : ℝ} (hc : c < 0) (C1 : ℝ) :
    IsGKdVSolOn kdvA (kdvSecSqPDE c C1)
      {q : ℝ × ℝ | Real.cos ((Real.sqrt (-c) / 2) * (-q.1 + c * q.2 + C1)) ≠ 0} := by
  rw [kdvSecSqPDE_eq_travelingWaveAnsatz]
  let J : Set ℝ := {t : ℝ | Real.cos ((Real.sqrt (-c) / 2) * (C1 - t)) ≠ 0}
  have hJ : IsOpen J := isOpen_ne.preimage
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have h := (isGKdVSolOn_travelingWaveAnsatz_iff hJ (contDiffOn_kdvSecSqODE c C1)).mpr
    fun z hz ↦ kdvSecSqODE_solves_ode hc hz
  have hdom : {q : ℝ × ℝ | q.1 - c * q.2 ∈ J} =
      {q : ℝ × ℝ | Real.cos ((Real.sqrt (-c) / 2) * (-q.1 + c * q.2 + C1)) ≠ 0} := by
    ext q; simp only [J, Set.mem_ofPred_eq]; ring_nf
  rwa [hdom] at h

attribute [nolint defsWithUnderscore] realArctanh kdvA kdvH1 kdvH2 kdvH3Arctan kdvH3Arctanh
  kdvSechSqODE kdvSechSqPDE kdvH3ArctanNeg kdvSecSqODE kdvSecSqPDE

end Papers.arxiv_2507_07112
