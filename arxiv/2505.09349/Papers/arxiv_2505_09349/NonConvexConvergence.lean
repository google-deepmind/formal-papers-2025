/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2505_09349.Defs
public import Papers.arxiv_2505_09349.DualProperties
public import Papers.arxiv_2505_09349.NonConvexRegularized

/-!
# Potential Descent, Outer Convergence, and Sample Complexity for Non-Convex SafePD

Convergence, sample-complexity, and high-probability safety analysis for the Safe Primal-Dual
method (SafePD) on smooth non-convex single-constraint optimization over arbitrary complete real
inner product spaces `E`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_09349.safePDPotential`, `safePDPotential_def`, `safePDPotential_apply`,
  `safePDPotential_ge`: moving-anchor potential function and lower bound.
* `Papers.arxiv_2505_09349.pot_term1_le`, `pot_term2_eq`, `pot_term3_le`,
  `safePDPotential_step_diff_le`, `safePDPotential_step_progress_ge`: three-term decomposition
  and completing-the-square per-step potential progress.
* `Papers.arxiv_2505_09349.safepd_telescoping_sum_le`, `safepd_outer_iter_bound`,
  `safepd_outer_iter_bound_eps`, `safepd_termination_isApproxKKT`: exact telescoping,
  `O(max (1/ε_p^2) (1/ε_c))` and `O(1/ε^2)` outer iteration bounds, and KKT stopping transfer.
* `Papers.arxiv_2505_09349.safepd_inv_beta_le`, `safepd_inv_mud_le`,
  `safepd_total_sample_complexity`, `safepd_total_sample_complexity_theta`: inverse Slater margin
  and dual strong-concavity bounds yielding `O(1 / (θ * ε^6))` total sample complexity.
* `Papers.arxiv_2505_09349.safepd_prob_safety_and_kkt`: high-probability safety and `(ε, ε)`-KKT
  convergence across `K` outer rounds with failure probability at most `K * δ`.
* `Papers.arxiv_2505_09349.nonconvex_convergence_planar_witness`: planar non-vacuity witness.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`, Section 5 (`main.tex:1311`), Theorem 17 (`main.tex:1416`),
Theorem 26 (`main.tex:2303`), and Appendix proof (`main.tex:2266-2492`):

* Potential function & lower bound: `Papers.arxiv_2505_09349.safePDPotential`,
  `Papers.arxiv_2505_09349.safePDPotential_ge`.
* Three-term decomposition Eq. (13)–(15) (`main.tex:2310`):
  `Papers.arxiv_2505_09349.pot_term1_le`, `Papers.arxiv_2505_09349.pot_term2_eq`,
  `Papers.arxiv_2505_09349.pot_term3_le`,
  `Papers.arxiv_2505_09349.safePDPotential_step_diff_le`,
  `Papers.arxiv_2505_09349.safePDPotential_step_progress_ge`.
* Outer iteration complexity `K = O(1 / ε^2)` & KKT termination:
  `Papers.arxiv_2505_09349.safepd_telescoping_sum_le`,
  `Papers.arxiv_2505_09349.safepd_outer_iter_bound`,
  `Papers.arxiv_2505_09349.safepd_outer_iter_bound_eps`,
  `Papers.arxiv_2505_09349.safepd_termination_isApproxKKT`.
* Total sample complexity `O(1 / (θ * ε^6))` via Lemma 28 (`main.tex:2454`) and
  Lemma 27 (`main.tex:2430`):
  `Papers.arxiv_2505_09349.safepd_inv_beta_le`,
  `Papers.arxiv_2505_09349.safepd_inv_mud_le`,
  `Papers.arxiv_2505_09349.safepd_total_sample_complexity`,
  `Papers.arxiv_2505_09349.safepd_total_sample_complexity_theta`.
* High-probability safety and KKT convergence (`1 - δ K`):
  `Papers.arxiv_2505_09349.safepd_prob_safety_and_kkt`.

## Formalization Notes

None in this module; `safePDPotential_step_progress_ge` eliminates boundary index shifts by
completing the square, and `safepd_inv_mud_le` uses the regularized smoothness constants
`M_f + ρ_f` and `M_g + ρ_g`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Potential function and lower bound -/

section PotentialDefs

variable {E : Type*}

/-- SafePD potential function `φ_k = K_{xPrev}(x, lam) = regLagrangian f g ρ_f ρ_g xPrev x lam`. -/
def safePDPotential [SeminormedAddCommGroup E] (f g : E → ℝ) (ρ_f ρ_g : ℝ)
    (xPrev x : E) (lam : ℝ) : ℝ :=
  regLagrangian f g ρ_f ρ_g xPrev x lam

/-- Definitional formula for `Papers.arxiv_2505_09349.safePDPotential`. -/
theorem safePDPotential_def [SeminormedAddCommGroup E] (f g : E → ℝ) (ρ_f ρ_g : ℝ)
    (xPrev x : E) (lam : ℝ) :
    safePDPotential f g ρ_f ρ_g xPrev x lam = regLagrangian f g ρ_f ρ_g xPrev x lam := by
  rw [safePDPotential]

/-- Evaluation simplification for `Papers.arxiv_2505_09349.safePDPotential`. -/
@[simp, grind =]
theorem safePDPotential_apply [SeminormedAddCommGroup E] (f g : E → ℝ) (ρ_f ρ_g : ℝ)
    (xPrev x : E) (lam : ℝ) :
    safePDPotential f g ρ_f ρ_g xPrev x lam =
      (f x + (ρ_f / 2) * ‖x - xPrev‖ ^ 2) + lam * (g x + (ρ_g / 2) * ‖x - xPrev‖ ^ 2) := by
  rw [safePDPotential_def, regLagrangian_apply]

/-- **Potential lower bound**: if `fMin ≤ f x`, `0 ≤ ρ_f`, and the subproblem complementarity
error satisfies `-(lam * regFun g ρ_g xPrev x) ≤ epsC`, then
`fMin - epsC ≤ safePDPotential f g ρ_f ρ_g xPrev x lam`. -/
theorem safePDPotential_ge [SeminormedAddCommGroup E] {f g : E → ℝ}
    {ρ_f ρ_g fMin epsC lam : ℝ} {xPrev x : E}
    (hfMin : fMin ≤ f x) (hρf : 0 ≤ ρ_f)
    (hcompl : -(lam * regFun g ρ_g xPrev x) ≤ epsC) :
    fMin - epsC ≤ safePDPotential f g ρ_f ρ_g xPrev x lam := by
  rw [safePDPotential_def, regLagrangian_def, lagrangian_apply, regFun_apply]
  have hquad : 0 ≤ (ρ_f / 2) * ‖x - xPrev‖ ^ 2 := by positivity
  linarith

end PotentialDefs

/-! ### Three-term potential decomposition and per-step descent -/

section StepDescent

variable {E : Type*}

/-- **Second potential term (exact anchor-shift identity)**: shifting the proximal anchor from
`xPrev` to `xCurr` at `(xCurr, lamNext)` decreases `regLagrangian` by exactly
`((ρ_f + lamNext * ρ_g) / 2) * ‖xCurr - xPrev‖ ^ 2`. -/
theorem pot_term2_eq [SeminormedAddCommGroup E] (f g : E → ℝ) (ρ_f ρ_g lamNext : ℝ)
    (xPrev xCurr : E) :
    regLagrangian f g ρ_f ρ_g xCurr xCurr lamNext -
        regLagrangian f g ρ_f ρ_g xPrev xCurr lamNext =
      -((ρ_f + lamNext * ρ_g) / 2) * ‖xCurr - xPrev‖ ^ 2 := by
  simp only [regLagrangian_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]
  ring

/-- **Third potential term (dual multiplier shift)**: linearity of `regLagrangian` in `lam` and
subproblem complementarity `-(lamCurr * regFun g ρ_g xPrev xCurr) ≤ epsC` bound the dual shift
by `lamNext * regFun g ρ_g xPrev xCurr + epsC`. -/
theorem pot_term3_le [SeminormedAddCommGroup E] {f g : E → ℝ}
    {ρ_f ρ_g lamCurr lamNext epsC : ℝ} {xPrev xCurr : E}
    (hcompl : -(lamCurr * regFun g ρ_g xPrev xCurr) ≤ epsC) :
    regLagrangian f g ρ_f ρ_g xPrev xCurr lamNext -
        regLagrangian f g ρ_f ρ_g xPrev xCurr lamCurr ≤
      lamNext * regFun g ρ_g xPrev xCurr + epsC := by
  simp only [regLagrangian_def, lagrangian_apply]
  linarith

/-- **First potential term (primal strong-convexity move)**: under `0 ≤ lamNext`, `M_f`-smooth
`f`, `M_g`-smooth `g`, and approximate primal stationarity
`‖regGrad gf ρ_f xCurr xNext + lamNext • regGrad gg ρ_g xCurr xNext‖ ≤ epsP_next`,
`regLagrangian xCurr xNext lamNext - regLagrangian xCurr xCurr lamNext` is bounded above by
`epsP_next * ‖xNext - xCurr‖ - (((ρ_f - M_f) + lamNext * (ρ_g - M_g)) / 2) * ‖xNext - xCurr‖ ^ 2`.
-/
theorem pot_term1_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M_f M_g ρ_f ρ_g lamNext epsP_next : ℝ} {f g : E → ℝ} {gf gg : E → E} {xCurr xNext : E}
    (hlamNext : 0 ≤ lamNext) (hf : TauCeti.HasLipschitzGrad M_f f gf)
    (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hgrad : ‖regGrad gf ρ_f xCurr xNext + lamNext • regGrad gg ρ_g xCurr xNext‖ ≤ epsP_next) :
    regLagrangian f g ρ_f ρ_g xCurr xNext lamNext -
        regLagrangian f g ρ_f ρ_g xCurr xCurr lamNext ≤
      epsP_next * ‖xNext - xCurr‖ -
        (((ρ_f - M_f) + lamNext * (ρ_g - M_g)) / 2) * ‖xNext - xCurr‖ ^ 2 := by
  let gL : E → E := fun y ↦ regGrad gf ρ_f xCurr y + lamNext • regGrad gg ρ_g xCurr y
  have hsc := strongConvexOn_regLagrangian (ρ_f := ρ_f) (ρ_g := ρ_g) xCurr hlamNext hf hg
  have hfd : HasFDerivAt (fun y ↦ regLagrangian f g ρ_f ρ_g xCurr y lamNext)
      (innerSL ℝ (gL xNext)) xNext :=
    hasFDerivAt_lagrangian (hasFDerivAt_regFun (hf.hasFDerivAt xNext))
      (hasFDerivAt_regFun (hg.hasFDerivAt xNext))
  have htan := hsc.add_inner_add_half_le_of_hasFDerivAt (g := gL) hfd xCurr
  rw [norm_sub_rev xCurr xNext, show xCurr - xNext = -(xNext - xCurr) by abel,
    inner_neg_right] at htan
  have hcs : ⟪gL xNext, xNext - xCurr⟫ ≤ epsP_next * ‖xNext - xCurr‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _))
  linarith

/-- **Combined three-term potential difference inequality**: cancelling the matching
`± lamNext * (ρ_g / 2) * ‖xCurr - xPrev‖ ^ 2` terms across `pot_term2_eq` and `pot_term3_le`
gives the per-step potential change bound. -/
theorem safePDPotential_step_diff_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M_f M_g ρ_f ρ_g lamCurr lamNext epsP_next epsC : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {xPrev xCurr xNext : E} (hlamNext : 0 ≤ lamNext)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hgrad : ‖regGrad gf ρ_f xCurr xNext + lamNext • regGrad gg ρ_g xCurr xNext‖ ≤ epsP_next)
    (hcompl : -(lamCurr * regFun g ρ_g xPrev xCurr) ≤ epsC) :
    safePDPotential f g ρ_f ρ_g xCurr xNext lamNext -
        safePDPotential f g ρ_f ρ_g xPrev xCurr lamCurr ≤
      epsC + epsP_next * ‖xNext - xCurr‖ - (ρ_f / 2) * ‖xCurr - xPrev‖ ^ 2 -
        (((ρ_f - M_f) + lamNext * (ρ_g - M_g)) / 2) * ‖xNext - xCurr‖ ^ 2 -
        lamNext * (-g xCurr) := by
  have h1 := pot_term1_le (ρ_f := ρ_f) (ρ_g := ρ_g) hlamNext hf hg hgrad
  have h2 := pot_term2_eq f g ρ_f ρ_g lamNext xPrev xCurr
  have h3 := pot_term3_le (f := f) (ρ_f := ρ_f) (lamNext := lamNext) hcompl
  rw [regFun_apply] at h3
  rw [safePDPotential_def, safePDPotential_def]
  linarith

/-- **Per-step potential progress inequality (completing-the-square form)**: under `M_f < ρ_f`,
`M_g ≤ ρ_g`, `0 ≤ ρ_g`, `0 ≤ lamNext`, and regularized feasibility
`regFun g ρ_g xPrev xCurr ≤ 0`, absorbing the primal gradient error via completing the square
yields an index-aligned progress lower bound on `φ_k - φ_{k+1}`. -/
theorem safePDPotential_step_progress_ge [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M_f M_g ρ_f ρ_g lamCurr lamNext epsP_next epsC : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {xPrev xCurr xNext : E} (hρf : M_f < ρ_f) (hρg : M_g ≤ ρ_g) (hρg_nn : 0 ≤ ρ_g)
    (hlamNext : 0 ≤ lamNext) (hf : TauCeti.HasLipschitzGrad M_f f gf)
    (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hfeas : regFun g ρ_g xPrev xCurr ≤ 0)
    (hgrad : ‖regGrad gf ρ_f xCurr xNext + lamNext • regGrad gg ρ_g xCurr xNext‖ ≤ epsP_next)
    (hcompl : -(lamCurr * regFun g ρ_g xPrev xCurr) ≤ epsC) :
    ((ρ_f + lamNext * ρ_g) / 2) * ‖xCurr - xPrev‖ ^ 2 -
        (epsP_next ^ 2 / (2 * (ρ_f - M_f)) + epsC) ≤
      safePDPotential f g ρ_f ρ_g xPrev xCurr lamCurr -
        safePDPotential f g ρ_f ρ_g xCurr xNext lamNext := by
  have hdiff := safePDPotential_step_diff_le hlamNext hf hg hgrad hcompl
  have hμf : 0 < ρ_f - M_f := sub_pos.2 hρf
  have hμ_mono : ((ρ_f - M_f) / 2) * ‖xNext - xCurr‖ ^ 2 ≤
      (((ρ_f - M_f) + lamNext * (ρ_g - M_g)) / 2) * ‖xNext - xCurr‖ ^ 2 := by
    have : 0 ≤ lamNext * (ρ_g - M_g) := mul_nonneg hlamNext (sub_nonneg.2 hρg)
    nlinarith [sq_nonneg ‖xNext - xCurr‖]
  have hcomp_sq : epsP_next * ‖xNext - xCurr‖ - ((ρ_f - M_f) / 2) * ‖xNext - xCurr‖ ^ 2 ≤
      epsP_next ^ 2 / (2 * (ρ_f - M_f)) := by
    have hnn : 0 ≤ ((ρ_f - M_f) / 2) * (‖xNext - xCurr‖ - epsP_next / (ρ_f - M_f)) ^ 2 := by
      positivity
    have hid : ((ρ_f - M_f) / 2) * (‖xNext - xCurr‖ - epsP_next / (ρ_f - M_f)) ^ 2 =
        ((ρ_f - M_f) / 2) * ‖xNext - xCurr‖ ^ 2 - epsP_next * ‖xNext - xCurr‖ +
          epsP_next ^ 2 / (2 * (ρ_f - M_f)) := by
      field_simp [hμf.ne']; ring
    linarith
  have hlam_quad := mul_le_mul_of_nonneg_left (feasible_of_regFun_nonpos hρg_nn hfeas).2 hlamNext
  linarith

end StepDescent

/-! ### Telescoping outer iteration bound and KKT termination -/

section OuterIterationBound

variable {E : Type*}

private lemma sum_Ico_sub_succ (φ : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Ico 1 (K + 1), (φ k - φ (k + 1)) = φ 1 - φ (K + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ih]
    ring

private lemma inv_min_sq_eq_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (min a b) ^ 2 = max (1 / a ^ 2) (1 / b ^ 2) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left]
    exact one_div_le_one_div_of_le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hab 2)
  · rw [min_eq_right hba, max_eq_right]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hba 2)

/-- **Telescoping potential sum**: summing `safePDPotential_step_progress_ge` across outer steps
`k ∈ Finset.Ico 1 (K + 1)` telescopes cleanly to `φ_1 - φ_{K+1}`. -/
theorem safepd_telescoping_sum_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M_f M_g ρ_f ρ_g epsP_in epsC_in : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {x : ℕ → E} {lam : ℕ → ℝ} {K : ℕ}
    (hρf : M_f < ρ_f) (hρg : M_g ≤ ρ_g) (hρg_nn : 0 ≤ ρ_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hkkt : ∀ k ∈ Finset.Ico 1 (K + 2),
      IsApproxKKT (regGrad gf ρ_f (x (k - 1))) (regGrad gg ρ_g (x (k - 1)))
        (regFun g ρ_g (x (k - 1))) (x k) (lam k) epsP_in epsC_in) :
    ∑ k ∈ Finset.Ico 1 (K + 1),
        (((ρ_f + lam (k + 1) * ρ_g) / 2) * ‖x k - x (k - 1)‖ ^ 2 -
          (epsP_in ^ 2 / (2 * (ρ_f - M_f)) + epsC_in)) ≤
      safePDPotential f g ρ_f ρ_g (x 0) (x 1) (lam 1) -
        safePDPotential f g ρ_f ρ_g (x K) (x (K + 1)) (lam (K + 1)) := by
  let φ : ℕ → ℝ := fun k ↦ safePDPotential f g ρ_f ρ_g (x (k - 1)) (x k) (lam k)
  have hstep : ∀ k ∈ Finset.Ico 1 (K + 1),
      ((ρ_f + lam (k + 1) * ρ_g) / 2) * ‖x k - x (k - 1)‖ ^ 2 -
          (epsP_in ^ 2 / (2 * (ρ_f - M_f)) + epsC_in) ≤
        φ k - φ (k + 1) := by
    intro k hk
    have hk_mem : k ∈ Finset.Ico 1 (K + 2) := Finset.mem_Ico.2
      ⟨(Finset.mem_Ico.1 hk).1, by have := (Finset.mem_Ico.1 hk).2; omega⟩
    have hk1_mem : k + 1 ∈ Finset.Ico 1 (K + 2) := Finset.mem_Ico.2
      ⟨by have := (Finset.mem_Ico.1 hk).1; omega, by have := (Finset.mem_Ico.1 hk).2; omega⟩
    have hcur := hkkt k hk_mem
    have hnxt := hkkt (k + 1) hk1_mem
    rw [Nat.add_sub_cancel] at hnxt
    have hcompl : -(lam k * regFun g ρ_g (x (k - 1)) (x k)) ≤ epsC_in := by
      linarith [hcur.compl_le]
    simpa [φ] using safePDPotential_step_progress_ge hρf hρg hρg_nn hnxt.lam_nonneg hf hg
      hcur.feasible hnxt.grad_norm_le hcompl
  have hsum := Finset.sum_le_sum hstep
  rw [sum_Ico_sub_succ] at hsum
  simpa [φ] using hsum

/-- **Outer iteration bound `K = O(max (1 / ε_p^2) (1 / ε_c))`**: if the stopping criterion with
radius `δStop = min (epsP / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * epsC / (Λ * ρ_g)))` has not
triggered on `k ∈ Finset.Ico 1 (K + 1)`, while inner subproblems satisfy
`epsP_in ^ 2 / (2 * (ρ_f - M_f)) + epsC_in ≤ (ρ_f / 4) * δStop ^ 2`, then `K` is explicitly
bounded by `(4 * (φ₁ - φMin)) / (ρ_f * δStop ^ 2)`. -/
theorem safepd_outer_iter_bound [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M_f M_g ρ_f ρ_g Λ epsP epsC epsP_in epsC_in φMin : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {x : ℕ → E} {lam : ℕ → ℝ} {K : ℕ}
    (hρf_pos : 0 < ρ_f) (hρg_pos : 0 < ρ_g) (hρf : M_f < ρ_f) (hρg : M_g ≤ ρ_g)
    (hΛ : 0 < Λ) (hepsP : 0 < epsP) (hepsC : 0 < epsC)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hacc : epsP_in ^ 2 / (2 * (ρ_f - M_f)) + epsC_in ≤
      (ρ_f / 4) * (min (epsP / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * epsC / (Λ * ρ_g)))) ^ 2)
    (hφMin : φMin ≤ safePDPotential f g ρ_f ρ_g (x K) (x (K + 1)) (lam (K + 1)))
    (hkkt : ∀ k ∈ Finset.Ico 1 (K + 2),
      IsApproxKKT (regGrad gf ρ_f (x (k - 1))) (regGrad gg ρ_g (x (k - 1)))
        (regFun g ρ_g (x (k - 1))) (x k) (lam k) epsP_in epsC_in)
    (hnostop : ∀ k ∈ Finset.Ico 1 (K + 1),
      min (epsP / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * epsC / (Λ * ρ_g))) ≤ ‖x k - x (k - 1)‖) :
    let δStop : ℝ := min (epsP / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * epsC / (Λ * ρ_g)))
    let φ₁ : ℝ := safePDPotential f g ρ_f ρ_g (x 0) (x 1) (lam 1)
    (K : ℝ) ≤ (4 * (φ₁ - φMin)) / (ρ_f * δStop ^ 2) ∧
      (4 * (φ₁ - φMin)) / (ρ_f * δStop ^ 2) =
        (4 * (φ₁ - φMin) / ρ_f) *
          max ((ρ_f + Λ * ρ_g) ^ 2 / epsP ^ 2) (Λ * ρ_g / (2 * epsC)) := by
  intro δStop φ₁
  have hden_p : 0 < ρ_f + Λ * ρ_g := by positivity
  have hden_c : 0 < Λ * ρ_g := mul_pos hΛ hρg_pos
  have ha_pos : 0 < epsP / (ρ_f + Λ * ρ_g) := div_pos hepsP hden_p
  have hb_pos : 0 < Real.sqrt (2 * epsC / (Λ * ρ_g)) := Real.sqrt_pos.2 (by positivity)
  have hδ_pos : 0 < δStop := lt_min ha_pos hb_pos
  have htel := safepd_telescoping_sum_le hρf hρg hρg_pos.le hf hg hkkt
  have hterm_ge : ∀ k ∈ Finset.Ico 1 (K + 1),
      (ρ_f / 4) * δStop ^ 2 ≤
        ((ρ_f + lam (k + 1) * ρ_g) / 2) * ‖x k - x (k - 1)‖ ^ 2 -
          (epsP_in ^ 2 / (2 * (ρ_f - M_f)) + epsC_in) := by
    intro k hk
    have hk1_mem : k + 1 ∈ Finset.Ico 1 (K + 2) := Finset.mem_Ico.2
      ⟨by have := (Finset.mem_Ico.1 hk).1; omega, by have := (Finset.mem_Ico.1 hk).2; omega⟩
    have hlam_nn : 0 ≤ lam (k + 1) := (hkkt (k + 1) hk1_mem).lam_nonneg
    have hstep_sq : δStop ^ 2 ≤ ‖x k - x (k - 1)‖ ^ 2 :=
      pow_le_pow_left₀ hδ_pos.le (hnostop k hk) 2
    have hcoef_le : ρ_f / 2 ≤ (ρ_f + lam (k + 1) * ρ_g) / 2 := by
      have : 0 ≤ lam (k + 1) * ρ_g := mul_nonneg hlam_nn hρg_pos.le
      linarith
    have hquad : (ρ_f / 2) * δStop ^ 2 ≤
        ((ρ_f + lam (k + 1) * ρ_g) / 2) * ‖x k - x (k - 1)‖ ^ 2 := by
      calc (ρ_f / 2) * δStop ^ 2
          ≤ (ρ_f / 2) * ‖x k - x (k - 1)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hstep_sq (by positivity)
        _ ≤ ((ρ_f + lam (k + 1) * ρ_g) / 2) * ‖x k - x (k - 1)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
    linarith
  have hsum_ge : (K : ℝ) * ((ρ_f / 4) * δStop ^ 2) ≤ φ₁ - φMin := by
    have hconst : ∑ _k ∈ Finset.Ico 1 (K + 1), (ρ_f / 4) * δStop ^ 2 =
        (K : ℝ) * ((ρ_f / 4) * δStop ^ 2) := by
      rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
    have hle := (Finset.sum_le_sum hterm_ge).trans htel
    rw [hconst] at hle
    linarith
  have hK_le : (K : ℝ) ≤ (4 * (φ₁ - φMin)) / (ρ_f * δStop ^ 2) := by
    rw [le_div_iff₀ (mul_pos hρf_pos (sq_pos_of_pos hδ_pos))]
    linarith
  refine ⟨hK_le, ?_⟩
  have hinv := inv_min_sq_eq_max ha_pos hb_pos
  have ha_inv : 1 / (epsP / (ρ_f + Λ * ρ_g)) ^ 2 = (ρ_f + Λ * ρ_g) ^ 2 / epsP ^ 2 := by
    field_simp [hden_p.ne', hepsP.ne']
  have hb_inv : 1 / (Real.sqrt (2 * epsC / (Λ * ρ_g))) ^ 2 = Λ * ρ_g / (2 * epsC) := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hden_c.ne', hepsC.ne']
  rw [ha_inv, hb_inv] at hinv
  calc (4 * (φ₁ - φMin)) / (ρ_f * δStop ^ 2)
      = (4 * (φ₁ - φMin) / ρ_f) * (1 / δStop ^ 2) := by ring
    _ = (4 * (φ₁ - φMin) / ρ_f) *
          max ((ρ_f + Λ * ρ_g) ^ 2 / epsP ^ 2) (Λ * ρ_g / (2 * epsC)) := by rw [hinv]

/-- **Outer iteration bound `K = O(1 / ε^2)`**: specializing `safepd_outer_iter_bound` to
`epsP = eps / 2` and `epsC = eps / 2` in the regime
`0 < eps ≤ 4 * (ρ_f + Λ * ρ_g) ^ 2 / (Λ * ρ_g)` yields
`(K : ℝ) ≤ (16 * (φ₁ - φMin) * (ρ_f + Λ * ρ_g) ^ 2) / (ρ_f * eps ^ 2)`. -/
theorem safepd_outer_iter_bound_eps [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M_f M_g ρ_f ρ_g Λ eps epsP_in epsC_in φMin : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {x : ℕ → E} {lam : ℕ → ℝ} {K : ℕ}
    (hρf_pos : 0 < ρ_f) (hρg_pos : 0 < ρ_g) (hρf : M_f < ρ_f) (hρg : M_g ≤ ρ_g)
    (hΛ : 0 < Λ) (heps : 0 < eps)
    (heps_le : eps ≤ 4 * (ρ_f + Λ * ρ_g) ^ 2 / (Λ * ρ_g))
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hacc : epsP_in ^ 2 / (2 * (ρ_f - M_f)) + epsC_in ≤
      (ρ_f / 4) *
        (min ((eps / 2) / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * (eps / 2) / (Λ * ρ_g)))) ^ 2)
    (hφMin : φMin ≤ safePDPotential f g ρ_f ρ_g (x K) (x (K + 1)) (lam (K + 1)))
    (hkkt : ∀ k ∈ Finset.Ico 1 (K + 2),
      IsApproxKKT (regGrad gf ρ_f (x (k - 1))) (regGrad gg ρ_g (x (k - 1)))
        (regFun g ρ_g (x (k - 1))) (x k) (lam k) epsP_in epsC_in)
    (hnostop : ∀ k ∈ Finset.Ico 1 (K + 1),
      min ((eps / 2) / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * (eps / 2) / (Λ * ρ_g))) ≤
        ‖x k - x (k - 1)‖) :
    let φ₁ : ℝ := safePDPotential f g ρ_f ρ_g (x 0) (x 1) (lam 1)
    (K : ℝ) ≤ (16 * (φ₁ - φMin) * (ρ_f + Λ * ρ_g) ^ 2) / (ρ_f * eps ^ 2) := by
  intro φ₁
  obtain ⟨hK_le, heq⟩ := safepd_outer_iter_bound hρf_pos hρg_pos hρf hρg hΛ (half_pos heps)
    (half_pos heps) hf hg hacc hφMin hkkt hnostop
  have hden_c : 0 < Λ * ρ_g := mul_pos hΛ hρg_pos
  have hmax_le : Λ * ρ_g / (2 * (eps / 2)) ≤ (ρ_f + Λ * ρ_g) ^ 2 / (eps / 2) ^ 2 := by
    have hmul : Λ * ρ_g * eps ≤ 4 * (ρ_f + Λ * ρ_g) ^ 2 := by
      have h1 := (le_div_iff₀ hden_c).1 heps_le
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [max_eq_left hmax_le] at heq
  have hsim : (4 * (φ₁ - φMin) / ρ_f) * ((ρ_f + Λ * ρ_g) ^ 2 / (eps / 2) ^ 2) =
      (16 * (φ₁ - φMin) * (ρ_f + Λ * ρ_g) ^ 2) / (ρ_f * eps ^ 2) := by
    field_simp [hρf_pos.ne', heps.ne']
    ring
  linarith

/-- **KKT stationarity at SafePD termination**: at any outer step `k` whose anchor step satisfies
`‖x k - x (k - 1)‖ ≤ min ((eps / 2) / (ρ_f + checkLam k * ρ_g))`
`(Real.sqrt (eps / (checkLam k * ρ_g)))` with `lam k ≤ checkLam k`, inner
`(epsP_in, epsC_in)`-KKT accuracy (`epsP_in, epsC_in ≤ eps / 2`) transfers to
`(eps, eps)`-approximate KKT stationarity for the original non-convex problem. -/
theorem safepd_termination_isApproxKKT [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gf gg : E → E} {g : E → ℝ} {x : ℕ → E} {lam checkLam : ℕ → ℝ}
    {ρ_f ρ_g eps epsP_in epsC_in : ℝ} {k : ℕ}
    (hρf : 0 < ρ_f) (hρg : 0 < ρ_g) (hcheck : 0 < checkLam k) (hlam_le : lam k ≤ checkLam k)
    (hepsP : epsP_in ≤ eps / 2) (hepsC : epsC_in ≤ eps / 2)
    (hkkt : IsApproxKKT (regGrad gf ρ_f (x (k - 1))) (regGrad gg ρ_g (x (k - 1)))
      (regFun g ρ_g (x (k - 1))) (x k) (lam k) epsP_in epsC_in)
    (hstep : ‖x k - x (k - 1)‖ ≤
      min ((eps / 2) / (ρ_f + checkLam k * ρ_g)) (Real.sqrt (eps / (checkLam k * ρ_g)))) :
    IsApproxKKT gf gg g (x k) (lam k) eps eps := by
  have hkkt_half : IsApproxKKT (regGrad gf ρ_f (x (k - 1))) (regGrad gg ρ_g (x (k - 1)))
      (regFun g ρ_g (x (k - 1))) (x k) (lam k) (eps / 2) (eps / 2) :=
    ⟨hkkt.grad_norm_le.trans hepsP, hkkt.compl_le.trans hepsC, hkkt.lam_nonneg, hkkt.2.2.2⟩
  have hstep' : ‖x k - x (k - 1)‖ ≤
      min ((eps / 2) / (ρ_f + checkLam k * ρ_g))
        (Real.sqrt (2 * (eps / 2) / (checkLam k * ρ_g))) := by
    simpa [mul_div_cancel₀ eps two_ne_zero] using hstep
  simpa [add_halves] using isApproxKKT_of_reg_isApproxKKT hρf hρg hcheck hlam_le hkkt_half hstep'

end OuterIterationBound

/-! ### Per-step Slater/curvature reciprocals and total sample complexity -/

section SampleComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Reciprocal Slater-margin bound under extended MFCQ**: at any feasible anchor `z`
(`g z ≤ 0`), `1 / regSlaterMargin g ρ_g z ≤ max (1 / θ) (2 * ρ_g ^ 2 / ((ρ_g - M_g) * l ^ 2))`.
-/
theorem safepd_inv_beta_le {M_g ρ_g θ l : ℝ} {g : E → ℝ} {gg : E → E} {z : E}
    (hρg : M_g < ρ_g) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hmfcq : HasExtendedMFCQ g gg θ l) (hz : g z ≤ 0) :
    1 / regSlaterMargin g ρ_g z ≤ max (1 / θ) (2 * ρ_g ^ 2 / ((ρ_g - M_g) * l ^ 2)) := by
  have hμg : 0 < ρ_g - M_g := sub_pos.2 hρg
  have hρg_pos : 0 < ρ_g := hg.nonneg.trans_lt hρg
  have hθ : 0 < θ := hmfcq.1
  have hl : 0 < l := hmfcq.2.1
  have hb_pos : 0 < (ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2) := by positivity
  have hinv_le := one_div_le_one_div_of_le (lt_min hθ hb_pos)
    (regSlaterMargin_ge_of_hasExtendedMFCQ hρg hg hmfcq hz)
  refine hinv_le.trans_eq ?_
  have hb_inv : 1 / ((ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2)) =
      2 * ρ_g ^ 2 / ((ρ_g - M_g) * l ^ 2) := by field_simp [hμg.ne', hl.ne', hρg_pos.ne']
  rcases le_total θ ((ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2)) with hle | hge
  · rw [min_eq_left hle, max_eq_left]; rw [← hb_inv]; exact one_div_le_one_div_of_le hθ hle
  · rw [min_eq_right hge, hb_inv, max_eq_right]; rw [← hb_inv]
    exact one_div_le_one_div_of_le hb_pos hge

/-- **Reciprocal local dual strong-concavity bound**: pairs `strongConvexOn_neg_dualFun_reg_Icc`
on `Icc lamLo Λ` with the reciprocal bound
`1 / μ_{d,k} ≤ 32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) / ((ρ_g - M_g) * regSlaterMargin g ρ_g z)`.
-/
theorem safepd_inv_mud_le {M_f M_g ρ_f ρ_g lamLo Λ : ℝ} {f g : E → ℝ} {gf gg : E → E} {z : E}
    (hρf : M_f < ρ_f) (hρg : M_g < ρ_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hβ : 0 < regSlaterMargin g ρ_g z) (hlo : 0 ≤ lamLo) (hloΛ : lamLo ≤ Λ)
    (hband : ∀ lam ∈ Icc lamLo Λ,
      -(regSlaterMargin g ρ_g z) / 2 ≤
        regFun g ρ_g z (primalOpt (regFun f ρ_f z) (regFun g ρ_g z) lam))
    (hfeas : ∀ lam ∈ Icc lamLo Λ,
      primalOpt (regFun f ρ_f z) (regFun g ρ_g z) lam ∈ feasibleSet (regFun g ρ_g z)) :
    let μ_d : ℝ :=
      regSlaterMargin g ρ_g z * (ρ_g - M_g) / (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)))
    StrongConvexOn (Icc lamLo Λ) μ_d
        (fun lam ↦ -dualFun (regFun f ρ_f z) (regFun g ρ_g z) lam) ∧
      1 / μ_d ≤
        32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) / ((ρ_g - M_g) * regSlaterMargin g ρ_g z) := by
  intro μ_d
  have hμg : 0 < ρ_g - M_g := sub_pos.2 hρg
  have hML : 0 < (M_f + ρ_f) + Λ * (M_g + ρ_g) := by
    have : 0 ≤ Λ * (M_g + ρ_g) := mul_nonneg (hlo.trans hloΛ) (by linarith [hg.nonneg])
    linarith [hf.nonneg]
  refine ⟨strongConvexOn_neg_dualFun_reg_Icc hρf hρg hf hg hβ hlo hloΛ hband hfeas, le_of_eq ?_⟩
  dsimp only [μ_d]; field_simp [hβ.ne', hμg.ne', hML.ne']

/-- **End-to-end SafePD total sample complexity `O(max (1/θ) (2*ρ_g^2/((ρ_g-M_g)*l^2)) / ε^6)`**:
wires `safepd_outer_iter_bound_eps` (`K = O(1 / ε^2)` from potential telescoping and inner accuracy
`hacc`), `safepd_inv_mud_le` (local dual strong concavity `μ_d k` and `1 / μ_d k` for each
regularized subproblem), and `safepd_inv_beta_le` (uniform inverse Slater margin under extended
MFCQ) directly on the SafePD trajectory `(f, g, x, lam)` to prove both per-subproblem dual strong
concavity and an explicit `O(1 / ε^6)` bound on `∑ k ∈ Ico 1 (K + 1), N k`. -/
theorem safepd_total_sample_complexity
    {M_f M_g ρ_f ρ_g θ l lamLo Λ eps epsMax c_c c_p φMin C_ph1 C_ph2 C_inner C_grad : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {x : ℕ → E} {lam : ℕ → ℝ} {N : ℕ → ℝ} {K : ℕ}
    (hρf : M_f < ρ_f) (hρg : M_g < ρ_g)
    (hlo : 0 ≤ lamLo) (hloΛ : lamLo ≤ Λ) (hΛ : 0 < Λ)
    (heps : 0 < eps) (hepsMax : eps ≤ epsMax)
    (heps_le : eps ≤ 4 * (ρ_f + Λ * ρ_g) ^ 2 / (Λ * ρ_g))
    (hcc : 0 < c_c) (hcp : 0 < c_p)
    (hCph1 : 0 ≤ C_ph1) (hCph2 : 0 ≤ C_ph2) (hCinner : 0 ≤ C_inner) (hCgrad : 0 ≤ C_grad)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hmfcq : HasExtendedMFCQ g gg θ l)
    (hacc : (c_p * eps) ^ 2 / (2 * (ρ_f - M_f)) + c_c * eps ^ 2 ≤
      (ρ_f / 4) *
        (min ((eps / 2) / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * (eps / 2) / (Λ * ρ_g)))) ^ 2)
    (hφMin : φMin ≤ safePDPotential f g ρ_f ρ_g (x K) (x (K + 1)) (lam (K + 1)))
    (hkkt : ∀ k ∈ Finset.Ico 1 (K + 2),
      IsApproxKKT (regGrad gf ρ_f (x (k - 1))) (regGrad gg ρ_g (x (k - 1)))
        (regFun g ρ_g (x (k - 1))) (x k) (lam k) (c_p * eps) (c_c * eps ^ 2))
    (hnostop : ∀ k ∈ Finset.Ico 1 (K + 1),
      min ((eps / 2) / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * (eps / 2) / (Λ * ρ_g))) ≤
        ‖x k - x (k - 1)‖)
    (hfeas : ∀ k ∈ Finset.Ico 1 (K + 1), g (x (k - 1)) ≤ 0)
    (hband : ∀ k ∈ Finset.Ico 1 (K + 1), ∀ mu ∈ Icc lamLo Λ,
      -(regSlaterMargin g ρ_g (x (k - 1))) / 2 ≤
        regFun g ρ_g (x (k - 1)) (primalOpt (regFun f ρ_f (x (k - 1)))
          (regFun g ρ_g (x (k - 1))) mu))
    (hfeas_opt : ∀ k ∈ Finset.Ico 1 (K + 1), ∀ mu ∈ Icc lamLo Λ,
      primalOpt (regFun f ρ_f (x (k - 1))) (regFun g ρ_g (x (k - 1))) mu ∈
        feasibleSet (regFun g ρ_g (x (k - 1))))
    (hN : ∀ k ∈ Finset.Ico 1 (K + 1),
      N k ≤ (C_ph1 / regSlaterMargin g ρ_g (x (k - 1)) +
          C_ph2 / (regSlaterMargin g ρ_g (x (k - 1)) * (ρ_g - M_g) /
            (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g))))) *
        (C_inner / (c_c * eps ^ 2) ^ 2 + C_grad / (c_p * eps) ^ 2)) :
    let φ₁ : ℝ := safePDPotential f g ρ_f ρ_g (x 0) (x 1) (lam 1)
    let μ_d : ℕ → ℝ := fun k ↦
      regSlaterMargin g ρ_g (x (k - 1)) * (ρ_g - M_g) / (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)))
    (∀ k ∈ Finset.Ico 1 (K + 1),
      StrongConvexOn (Icc lamLo Λ) (μ_d k)
        (fun mu ↦ -dualFun (regFun f ρ_f (x (k - 1))) (regFun g ρ_g (x (k - 1))) mu)) ∧
    ∑ k ∈ Finset.Ico 1 (K + 1), N k ≤
      (16 * (φ₁ - φMin) * (ρ_f + Λ * ρ_g) ^ 2 / ρ_f) *
        (C_ph1 + C_ph2 * (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) / (ρ_g - M_g))) *
        (C_inner / c_c ^ 2 + C_grad * epsMax ^ 2 / c_p ^ 2) *
        max (1 / θ) (2 * ρ_g ^ 2 / ((ρ_g - M_g) * l ^ 2)) / eps ^ 6 := by
  intro φ₁ μ_d
  have hρf_pos : 0 < ρ_f := hf.nonneg.trans_lt hρf
  have hρg_pos : 0 < ρ_g := hg.nonneg.trans_lt hρg
  have hμg : 0 < ρ_g - M_g := sub_pos.2 hρg
  have hθ : 0 < θ := hmfcq.1
  have hl : 0 < l := hmfcq.2.1
  have hK : (K : ℝ) ≤ (16 * (φ₁ - φMin) * (ρ_f + Λ * ρ_g) ^ 2) / (ρ_f * eps ^ 2) :=
    safepd_outer_iter_bound_eps hρf_pos hρg_pos hρf hρg.le hΛ heps heps_le hf hg hacc hφMin hkkt
      hnostop
  have hβ_pos : ∀ k ∈ Finset.Ico 1 (K + 1), 0 < regSlaterMargin g ρ_g (x (k - 1)) := fun k hk ↦ by
    have hlb := regSlaterMargin_ge_of_hasExtendedMFCQ hρg hg hmfcq (hfeas k hk)
    have hmin_pos : 0 < min θ ((ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2)) :=
      lt_min hθ (by positivity)
    exact hmin_pos.trans_le hlb
  have hmud : ∀ k ∈ Finset.Ico 1 (K + 1),
      StrongConvexOn (Icc lamLo Λ) (μ_d k)
          (fun mu ↦ -dualFun (regFun f ρ_f (x (k - 1))) (regFun g ρ_g (x (k - 1))) mu) ∧
        1 / μ_d k ≤ 32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) /
          ((ρ_g - M_g) * regSlaterMargin g ρ_g (x (k - 1))) := fun k hk ↦
    safepd_inv_mud_le hρf hρg hf hg (hβ_pos k hk) hlo hloΛ (hband k hk) (hfeas_opt k hk)
  refine ⟨fun k hk ↦ (hmud k hk).1, ?_⟩
  let invB : ℝ := max (1 / θ) (2 * ρ_g ^ 2 / ((ρ_g - M_g) * l ^ 2))
  let C_sc : ℝ := C_ph1 + C_ph2 * (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) / (ρ_g - M_g))
  let C_in : ℝ := C_inner / c_c ^ 2 + C_grad * epsMax ^ 2 / c_p ^ 2
  have hinvB_nn : 0 ≤ invB := le_trans (by positivity) (le_max_left _ _)
  have hML_pos : 0 < (M_f + ρ_f) + Λ * (M_g + ρ_g) := by
    have : 0 ≤ Λ * (M_g + ρ_g) := mul_nonneg hΛ.le (by linarith [hg.nonneg])
    linarith [hf.nonneg]
  have hCsc_nn : 0 ≤ C_sc := by positivity
  have hinner_le : C_inner / (c_c * eps ^ 2) ^ 2 + C_grad / (c_p * eps) ^ 2 ≤ C_in / eps ^ 4 := by
    have hsq : eps ^ 2 ≤ epsMax ^ 2 := pow_le_pow_left₀ heps.le hepsMax 2
    have h1 : C_inner / (c_c * eps ^ 2) ^ 2 = (C_inner / c_c ^ 2) / eps ^ 4 := by
      field_simp [hcc.ne', heps.ne']
    have h2 : C_grad / (c_p * eps) ^ 2 = (C_grad * eps ^ 2 / c_p ^ 2) / eps ^ 4 := by
      field_simp [hcp.ne', heps.ne']
    rw [h1, h2, ← add_div]
    dsimp only [C_in]; gcongr
  have hinner_nn : 0 ≤ C_inner / (c_c * eps ^ 2) ^ 2 + C_grad / (c_p * eps) ^ 2 := by positivity
  have hN_step : ∀ k ∈ Finset.Ico 1 (K + 1), N k ≤ C_sc * invB * (C_in / eps ^ 4) := by
    intro k hk
    have hinv_k : 1 / regSlaterMargin g ρ_g (x (k - 1)) ≤ invB :=
      safepd_inv_beta_le hρg hg hmfcq (hfeas k hk)
    have hterm1 : C_ph1 / regSlaterMargin g ρ_g (x (k - 1)) ≤ C_ph1 * invB := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv_k hCph1
    have hterm2 : C_ph2 / μ_d k ≤
        C_ph2 * (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) / (ρ_g - M_g)) * invB := by
      have hmud_k := (hmud k hk).2
      have hsplit : 32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) /
            ((ρ_g - M_g) * regSlaterMargin g ρ_g (x (k - 1))) =
          (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) / (ρ_g - M_g)) *
            (1 / regSlaterMargin g ρ_g (x (k - 1))) := by
        rw [div_mul_eq_div_div, div_eq_mul_one_div]
      rw [hsplit] at hmud_k
      have h1 : 1 / μ_d k ≤ (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) / (ρ_g - M_g)) * invB :=
        hmud_k.trans (mul_le_mul_of_nonneg_left hinv_k (by positivity))
      rw [div_eq_mul_one_div, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hCph2
    have hcoef_k : C_ph1 / regSlaterMargin g ρ_g (x (k - 1)) + C_ph2 / μ_d k ≤ C_sc * invB := by
      dsimp only [C_sc]; linarith
    exact (hN k hk).trans ((mul_le_mul_of_nonneg_right hcoef_k hinner_nn).trans
      (mul_le_mul_of_nonneg_left hinner_le (mul_nonneg hCsc_nn hinvB_nn)))
  have hsum : ∑ k ∈ Finset.Ico 1 (K + 1), N k ≤ (K : ℝ) * (C_sc * invB * (C_in / eps ^ 4)) := by
    refine (Finset.sum_le_sum hN_step).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
  have hper_nn : 0 ≤ C_sc * invB * (C_in / eps ^ 4) := by
    have : 0 ≤ epsMax := heps.le.trans hepsMax
    positivity
  calc ∑ k ∈ Finset.Ico 1 (K + 1), N k
      ≤ (K : ℝ) * (C_sc * invB * (C_in / eps ^ 4)) := hsum
    _ ≤ ((16 * (φ₁ - φMin) * (ρ_f + Λ * ρ_g) ^ 2) / (ρ_f * eps ^ 2)) *
          (C_sc * invB * (C_in / eps ^ 4)) := mul_le_mul_of_nonneg_right hK hper_nn
    _ = (16 * (φ₁ - φMin) * (ρ_f + Λ * ρ_g) ^ 2 / ρ_f) * C_sc * C_in * invB / eps ^ 6 := by
          field_simp [hρf_pos.ne', heps.ne']

/-- **Exact `O(1 / (θ * ε^6))` SafePD sample complexity regime**: specializes the wired
`safepd_total_sample_complexity` bound to `θ ≤ (ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2)`, where the
`1 / θ` branch dominates. -/
theorem safepd_total_sample_complexity_theta
    {M_f M_g ρ_f ρ_g θ l lamLo Λ eps epsMax c_c c_p φMin C_ph1 C_ph2 C_inner C_grad : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {x : ℕ → E} {lam : ℕ → ℝ} {N : ℕ → ℝ} {K : ℕ}
    (hρf : M_f < ρ_f) (hρg : M_g < ρ_g)
    (hlo : 0 ≤ lamLo) (hloΛ : lamLo ≤ Λ) (hΛ : 0 < Λ)
    (hθ_small : θ ≤ (ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2))
    (heps : 0 < eps) (hepsMax : eps ≤ epsMax)
    (heps_le : eps ≤ 4 * (ρ_f + Λ * ρ_g) ^ 2 / (Λ * ρ_g))
    (hcc : 0 < c_c) (hcp : 0 < c_p)
    (hCph1 : 0 ≤ C_ph1) (hCph2 : 0 ≤ C_ph2) (hCinner : 0 ≤ C_inner) (hCgrad : 0 ≤ C_grad)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hmfcq : HasExtendedMFCQ g gg θ l)
    (hacc : (c_p * eps) ^ 2 / (2 * (ρ_f - M_f)) + c_c * eps ^ 2 ≤
      (ρ_f / 4) *
        (min ((eps / 2) / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * (eps / 2) / (Λ * ρ_g)))) ^ 2)
    (hφMin : φMin ≤ safePDPotential f g ρ_f ρ_g (x K) (x (K + 1)) (lam (K + 1)))
    (hkkt : ∀ k ∈ Finset.Ico 1 (K + 2),
      IsApproxKKT (regGrad gf ρ_f (x (k - 1))) (regGrad gg ρ_g (x (k - 1)))
        (regFun g ρ_g (x (k - 1))) (x k) (lam k) (c_p * eps) (c_c * eps ^ 2))
    (hnostop : ∀ k ∈ Finset.Ico 1 (K + 1),
      min ((eps / 2) / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * (eps / 2) / (Λ * ρ_g))) ≤
        ‖x k - x (k - 1)‖)
    (hfeas : ∀ k ∈ Finset.Ico 1 (K + 1), g (x (k - 1)) ≤ 0)
    (hband : ∀ k ∈ Finset.Ico 1 (K + 1), ∀ mu ∈ Icc lamLo Λ,
      -(regSlaterMargin g ρ_g (x (k - 1))) / 2 ≤
        regFun g ρ_g (x (k - 1)) (primalOpt (regFun f ρ_f (x (k - 1)))
          (regFun g ρ_g (x (k - 1))) mu))
    (hfeas_opt : ∀ k ∈ Finset.Ico 1 (K + 1), ∀ mu ∈ Icc lamLo Λ,
      primalOpt (regFun f ρ_f (x (k - 1))) (regFun g ρ_g (x (k - 1))) mu ∈
        feasibleSet (regFun g ρ_g (x (k - 1))))
    (hN : ∀ k ∈ Finset.Ico 1 (K + 1),
      N k ≤ (C_ph1 / regSlaterMargin g ρ_g (x (k - 1)) +
          C_ph2 / (regSlaterMargin g ρ_g (x (k - 1)) * (ρ_g - M_g) /
            (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g))))) *
        (C_inner / (c_c * eps ^ 2) ^ 2 + C_grad / (c_p * eps) ^ 2)) :
    let φ₁ : ℝ := safePDPotential f g ρ_f ρ_g (x 0) (x 1) (lam 1)
    let μ_d : ℕ → ℝ := fun k ↦
      regSlaterMargin g ρ_g (x (k - 1)) * (ρ_g - M_g) / (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)))
    (∀ k ∈ Finset.Ico 1 (K + 1),
      StrongConvexOn (Icc lamLo Λ) (μ_d k)
        (fun mu ↦ -dualFun (regFun f ρ_f (x (k - 1))) (regFun g ρ_g (x (k - 1))) mu)) ∧
    ∑ k ∈ Finset.Ico 1 (K + 1), N k ≤
      (16 * (φ₁ - φMin) * (ρ_f + Λ * ρ_g) ^ 2 / ρ_f) *
        (C_ph1 + C_ph2 * (32 * ((M_f + ρ_f) + Λ * (M_g + ρ_g)) / (ρ_g - M_g))) *
        (C_inner / c_c ^ 2 + C_grad * epsMax ^ 2 / c_p ^ 2) / (θ * eps ^ 6) := by
  intro φ₁ μ_d
  obtain ⟨hstrong, hbase⟩ := safepd_total_sample_complexity hρf hρg hlo hloΛ hΛ heps hepsMax
    heps_le hcc hcp hCph1 hCph2 hCinner hCgrad hf hg hmfcq hacc hφMin hkkt hnostop hfeas hband
    hfeas_opt hN
  have hμg : 0 < ρ_g - M_g := sub_pos.2 hρg
  have hρg_pos : 0 < ρ_g := hg.nonneg.trans_lt hρg
  have hθ : 0 < θ := hmfcq.1
  have hl : 0 < l := hmfcq.2.1
  have hmax_eq : max (1 / θ) (2 * ρ_g ^ 2 / ((ρ_g - M_g) * l ^ 2)) = 1 / θ := by
    apply max_eq_left
    have h1 := one_div_le_one_div_of_le hθ hθ_small
    have h2 : 1 / ((ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2)) =
        2 * ρ_g ^ 2 / ((ρ_g - M_g) * l ^ 2) := by field_simp [hμg.ne', hl.ne', hρg_pos.ne']
    linarith
  rw [hmax_eq] at hbase
  exact ⟨hstrong, hbase.trans_eq (by dsimp only [φ₁]; field_simp [hθ.ne', heps.ne'])⟩

end SampleComplexity

/-! ### High-probability safety and KKT convergence across `K` outer rounds -/

section HighProbability

variable {E Ω ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

/-- **High-probability safety and `(ε, ε)`-KKT convergence across `K` outer rounds**:
if each outer round `k : Fin K` has failure event `Bad k` of probability `μ.real (Bad k) ≤ delta`,
and outside `Bad k` round `k`'s inner SCSA and warm-start queries remain feasible while outputting
an `(epsP_in, epsC_in)`-KKT subproblem solution with multiplier bound `checkLam (k + 1) ω ≤ Λ`,
then whenever `K` exceeds the `O(1 / ε^2)` deterministic outer bound, the joint failure event
(either some outer iterate or inner query violates `feasibleSet g`, or no round achieves
`IsApproxKKT gf gg g (x (k + 1) ω) (lam (k + 1) ω) eps eps`) has probability at most
`(K : ℝ) * delta`. -/
theorem safepd_prob_safety_and_kkt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M_f M_g ρ_f ρ_g Λ eps epsP_in epsC_in fMin φ₁ delta : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {K : ℕ}
    {x : ℕ → Ω → E} {lam checkLam : ℕ → Ω → ℝ}
    {innerQueries : Fin K → ι → Ω → E} {Bad : Fin K → Set Ω}
    (hρf_pos : 0 < ρ_f) (hρg_pos : 0 < ρ_g) (hρf : M_f < ρ_f) (hρg : M_g ≤ ρ_g)
    (hΛ : 0 < Λ) (heps : 0 < eps)
    (heps_le : eps ≤ 4 * (ρ_f + Λ * ρ_g) ^ 2 / (Λ * ρ_g))
    (hepsP_in : epsP_in ≤ eps / 2) (hepsC_in : epsC_in ≤ eps / 2)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hfMin : ∀ y ∈ feasibleSet g, fMin ≤ f y)
    (hacc : epsP_in ^ 2 / (2 * (ρ_f - M_f)) + epsC_in ≤
      (ρ_f / 4) *
        (min ((eps / 2) / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * (eps / 2) / (Λ * ρ_g)))) ^ 2)
    (hK_large :
      (16 * (φ₁ - (fMin - epsC_in)) * (ρ_f + Λ * ρ_g) ^ 2) / (ρ_f * eps ^ 2) + 1 < (K : ℝ))
    (hK_ge : 1 ≤ K)
    (hBad_prob : ∀ k : Fin K, μ.real (Bad k) ≤ delta)
    (hφ₁ : ∀ ω : Ω, (∀ k : Fin K, ω ∉ Bad k) →
      safePDPotential f g ρ_f ρ_g (x 0 ω) (x 1 ω) (lam 1 ω) ≤ φ₁)
    (hround : ∀ (k : Fin K) (ω : Ω), ω ∉ Bad k →
      (∀ τ : ι, innerQueries k τ ω ∈ feasibleSet g) ∧
      0 < checkLam (k.1 + 1) ω ∧
      lam (k.1 + 1) ω ≤ checkLam (k.1 + 1) ω ∧
      checkLam (k.1 + 1) ω ≤ Λ ∧
      IsApproxKKT (regGrad gf ρ_f (x k.1 ω)) (regGrad gg ρ_g (x k.1 ω))
        (regFun g ρ_g (x k.1 ω)) (x (k.1 + 1) ω) (lam (k.1 + 1) ω) epsP_in epsC_in) :
    μ.real {ω : Ω | ¬ (
      (∀ k : Fin K, x (k.1 + 1) ω ∈ feasibleSet g) ∧
      (∀ (k : Fin K) (τ : ι), innerQueries k τ ω ∈ feasibleSet g) ∧
      (∃ k : Fin K, IsApproxKKT gf gg g (x (k.1 + 1) ω) (lam (k.1 + 1) ω) eps eps))} ≤
      (K : ℝ) * delta := by
  have hsub :
      {ω : Ω | ¬ (
        (∀ k : Fin K, x (k.1 + 1) ω ∈ feasibleSet g) ∧
        (∀ (k : Fin K) (τ : ι), innerQueries k τ ω ∈ feasibleSet g) ∧
        (∃ k : Fin K, IsApproxKKT gf gg g (x (k.1 + 1) ω) (lam (k.1 + 1) ω) eps eps))} ⊆
      ⋃ k : Fin K, Bad k := by
    intro ω hfail
    by_contra hnot_union
    have hgood : ∀ k : Fin K, ω ∉ Bad k := fun k hk ↦ hnot_union (mem_iUnion.2 ⟨k, hk⟩)
    have houter_feas : ∀ k : Fin K, x (k.1 + 1) ω ∈ feasibleSet g := fun k ↦ by
      have hkkt_k := (hround k ω (hgood k)).2.2.2.2
      exact mem_feasibleSet_iff.2 (feasible_of_regFun_nonpos hρg_pos.le hkkt_k.feasible).1
    have hinner_feas : ∀ (k : Fin K) (τ : ι), innerQueries k τ ω ∈ feasibleSet g := fun k ↦
      (hround k ω (hgood k)).1
    have hex_kkt : ∃ k : Fin K, IsApproxKKT gf gg g (x (k.1 + 1) ω) (lam (k.1 + 1) ω) eps eps := by
      let m : ℕ := K - 1
      have hm_add : m + 1 = K := Nat.sub_add_cancel hK_ge
      let δStop : ℝ :=
        min ((eps / 2) / (ρ_f + Λ * ρ_g)) (Real.sqrt (2 * (eps / 2) / (Λ * ρ_g)))
      have hnot_all : ¬ ∀ j ∈ Finset.Ico 1 (m + 1), δStop ≤ ‖x j ω - x (j - 1) ω‖ := by
        intro hall
        have hkkt_all : ∀ j ∈ Finset.Ico 1 (m + 2),
            IsApproxKKT (regGrad gf ρ_f (x (j - 1) ω)) (regGrad gg ρ_g (x (j - 1) ω))
              (regFun g ρ_g (x (j - 1) ω)) (x j ω) (lam j ω) epsP_in epsC_in := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
          have hj2 : j < m + 2 := (Finset.mem_Ico.1 hj).2
          let kf : Fin K := ⟨j - 1, by omega⟩
          have hkf : kf.1 + 1 = j := Nat.sub_add_cancel hj1
          simpa [kf, hkf] using (hround kf ω (hgood kf)).2.2.2.2
        have hlast_fin : m < K := by omega
        let kLast : Fin K := ⟨m, hlast_fin⟩
        have hkLast_eq : kLast.1 + 1 = m + 1 := rfl
        have hkkt_last := (hround kLast ω (hgood kLast)).2.2.2.2
        have hcompl_last : -(lam (m + 1) ω * regFun g ρ_g (x m ω) (x (m + 1) ω)) ≤ epsC_in := by
          linarith [hkkt_last.compl_le]
        have hφMin_last : fMin - epsC_in ≤
            safePDPotential f g ρ_f ρ_g (x m ω) (x (m + 1) ω) (lam (m + 1) ω) :=
          safePDPotential_ge (hfMin (x (m + 1) ω) (hkLast_eq ▸ houter_feas kLast)) hρf_pos.le
            hcompl_last
        have hm_le := safepd_outer_iter_bound_eps hρf_pos hρg_pos hρf hρg hΛ heps heps_le hf hg
          hacc hφMin_last hkkt_all hall
        have hφ1_le : safePDPotential f g ρ_f ρ_g (x 0 ω) (x 1 ω) (lam 1 ω) ≤ φ₁ := hφ₁ ω hgood
        have hmono : (16 * (safePDPotential f g ρ_f ρ_g (x 0 ω) (x 1 ω) (lam 1 ω) -
              (fMin - epsC_in)) * (ρ_f + Λ * ρ_g) ^ 2) / (ρ_f * eps ^ 2) ≤
            (16 * (φ₁ - (fMin - epsC_in)) * (ρ_f + Λ * ρ_g) ^ 2) / (ρ_f * eps ^ 2) := by
          gcongr
        have hm_cast : (m : ℝ) + 1 = (K : ℝ) := by
          exact_mod_cast hm_add
        linarith
      push Not at hnot_all
      obtain ⟨j, hj_mem, hj_lt⟩ := hnot_all
      have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj_mem).1
      have hj2 : j < m + 1 := (Finset.mem_Ico.1 hj_mem).2
      let kf : Fin K := ⟨j - 1, by omega⟩
      have hkf : kf.1 + 1 = j := Nat.sub_add_cancel hj1
      obtain ⟨_, hcheck_pos, hlam_le, hcheck_le, hkkt_kf⟩ := hround kf ω (hgood kf)
      have hden_p : 0 < ρ_f + checkLam (kf.1 + 1) ω * ρ_g := by positivity
      have hden_c : 0 < checkLam (kf.1 + 1) ω * ρ_g := mul_pos hcheck_pos hρg_pos
      have hδ_le_p : (eps / 2) / (ρ_f + Λ * ρ_g) ≤
          (eps / 2) / (ρ_f + checkLam (kf.1 + 1) ω * ρ_g) :=
        div_le_div_of_nonneg_left (half_pos heps).le hden_p (by nlinarith)
      have hδ_le_c : Real.sqrt (2 * (eps / 2) / (Λ * ρ_g)) ≤
          Real.sqrt (eps / (checkLam (kf.1 + 1) ω * ρ_g)) := by
        apply Real.sqrt_le_sqrt
        rw [mul_div_cancel₀ eps two_ne_zero]
        exact div_le_div_of_nonneg_left heps.le hden_c (by nlinarith)
      have hstep_kf : ‖x (kf.1 + 1) ω - x (kf.1 + 1 - 1) ω‖ ≤
          min ((eps / 2) / (ρ_f + checkLam (kf.1 + 1) ω * ρ_g))
            (Real.sqrt (eps / (checkLam (kf.1 + 1) ω * ρ_g))) := by
        rw [hkf] at hδ_le_p hδ_le_c ⊢
        exact hj_lt.le.trans (le_min ((min_le_left _ _).trans hδ_le_p)
          ((min_le_right _ _).trans hδ_le_c))
      refine ⟨kf, safepd_termination_isApproxKKT (x := fun n ↦ x n ω) (lam := fun n ↦ lam n ω)
        (checkLam := fun n ↦ checkLam n ω) (k := kf.1 + 1) hρf_pos hρg_pos hcheck_pos hlam_le
        hepsP_in hepsC_in ?_ hstep_kf⟩
      simpa using hkkt_kf
    exact hfail ⟨houter_feas, hinner_feas, hex_kkt⟩
  have hunion := measureReal_iUnion_fintype_le (μ := μ) Bad
  have hsum : ∑ k : Fin K, μ.real (Bad k) ≤ (K : ℝ) * delta := by
    calc ∑ k : Fin K, μ.real (Bad k)
        ≤ ∑ _k : Fin K, delta := Finset.sum_le_sum fun k _ ↦ hBad_prob k
      _ = (K : ℝ) * delta := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact (measureReal_mono hsub).trans (hunion.trans hsum)

end HighProbability

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the genuinely non-convex
indefinite quadratic objective `f(x) = -x₀^2 + x₁^2` and hyperbolic constraint
`g(x) = x₀^2 - x₁^2 / 4 - 1`: simultaneously instantiates `safePDPotential_step_progress_ge`
(with strict positive potential drop `1 / 2`), `safepd_inv_beta_le` (`1 / β ≤ 16`), and
`safepd_termination_isApproxKKT` (`IsApproxKKT gf gg g xNext 1 2 2`). -/
theorem nonconvex_convergence_planar_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0) ^ 2 + (x 1) ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2 / 4 - 1
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-2 * x 0, 2 * x 1]
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, -(1 / 2) * x 1]
    let xPrev : EuclideanSpace ℝ (Fin 2) := 0
    let xCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ) / 2, 0]
    let xNext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ) / 8, 0]
    (¬ ConvexOn ℝ univ f) ∧ (¬ ConvexOn ℝ univ g) ∧
      (1 / 2 : ℝ) ≤
        safePDPotential f g 4 4 xPrev xCurr 1 - safePDPotential f g 4 4 xCurr xNext 1 ∧
      1 / regSlaterMargin g 4 xCurr ≤ 16 ∧
      IsApproxKKT gf gg g xNext 1 2 2 := by
  intro f g gf gg xPrev xCurr xNext
  obtain ⟨hf_nc, hg_nc, _⟩ := nonconvex_regularized_planar_witness
  have hcoord0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])) x := fun x ↦
    ((innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
  have hcoord1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (innerSL ℝ (WithLp.toLp 2 ![(0 : ℝ), 1])) x := fun x ↦
    ((innerSL ℝ (WithLp.toLp 2 ![(0 : ℝ), 1])).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
  have hf_sm : TauCeti.HasLipschitzGrad 2 f gf := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h0 := ((hcoord0 x).fun_mul (hcoord0 x)).neg
      have h1 := (hcoord1 x).fun_mul (hcoord1 x)
      have hfd : HasFDerivAt f _ x :=
        (h0.fun_add h1).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp only [Pi.neg_apply]; dsimp only [f]; ring)
      refine hfd.congr_fderiv ?_
      ext v
      simp [gf, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [gf, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      nlinarith
  have hg_sm : TauCeti.HasLipschitzGrad 2 g gg := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h0 := (hcoord0 x).fun_mul (hcoord0 x)
      have h1 := ((hcoord1 x).fun_mul (hcoord1 x)).const_smul (1 / 4 : ℝ)
      have hfd : HasFDerivAt g _ x :=
        ((h0.fun_sub h1).sub_const (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [g]; ring)
      refine hfd.congr_fderiv ?_
      ext v
      simp [gg, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [gg, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 1 - y 1)]
  have hmfcq : HasExtendedMFCQ g gg (1 / 2) 1 := by
    refine ⟨by norm_num, by norm_num, fun x _ hxlo ↦ ?_⟩
    have hx0_sq : 1 / 2 ≤ (x 0) ^ 2 := by
      dsimp only [g] at hxlo
      nlinarith [sq_nonneg (x 1)]
    have hnorm_sq : 1 ^ 2 ≤ ‖gg x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [gg, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 1)]
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 hnorm_sq
  have hnorm_curr : ‖xCurr - xPrev‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [xCurr, xPrev, Fin.sum_univ_two]
    norm_num
  have hnorm_next_sq : ‖xNext - xCurr‖ ^ 2 = 1 / 64 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [xNext, xCurr, Fin.sum_univ_two]
    norm_num
  have hnorm_next : ‖xNext - xCurr‖ = 1 / 8 := by
    have hsq : ‖xNext - xCurr‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by linarith [hnorm_next_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  have hg_curr : g xCurr = -3 / 4 := by
    simp only [g, show xCurr 0 = 1 / 2 from rfl, show xCurr 1 = 0 from rfl]; norm_num
  have hg_next : g xNext = -55 / 64 := by
    simp only [g, show xNext 0 = 3 / 8 from rfl, show xNext 1 = 0 from rfl]; norm_num
  have hreg_curr : regFun g 4 xPrev xCurr = -1 / 4 := by
    rw [regFun_apply, hg_curr, hnorm_curr]; norm_num
  have hreg_next : regFun g 4 xCurr xNext = -53 / 64 := by
    rw [regFun_apply, hg_next, hnorm_next_sq]; norm_num
  have hgrad_next : ‖regGrad gf 4 xCurr xNext + (1 : ℝ) • regGrad gg 4 xCurr xNext‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp only [regGrad_apply, gf, gg, xCurr, xNext, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    norm_num
  have hprog := safePDPotential_step_progress_ge (M_f := 2) (M_g := 2) (ρ_f := 4) (ρ_g := 4)
    (lamCurr := 1) (lamNext := 1) (epsP_next := 1) (epsC := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf_sm hg_sm
    (by linarith [hreg_curr]) hgrad_next (by rw [hreg_curr]; norm_num)
  rw [hnorm_curr] at hprog
  have hdrop : (1 / 2 : ℝ) ≤
      safePDPotential f g 4 4 xPrev xCurr 1 - safePDPotential f g 4 4 xCurr xNext 1 := by
    linarith
  have hinv_beta : 1 / regSlaterMargin g 4 xCurr ≤ 16 := by
    have hb := safepd_inv_beta_le (M_g := 2) (ρ_g := 4) (z := xCurr) (by norm_num) hg_sm hmfcq
      (by linarith [hg_curr])
    norm_num at hb
    simpa [one_div] using hb
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ match n with
    | 0 => xPrev
    | 1 => xCurr
    | _ => xNext
  have hkkt_in : IsApproxKKT (regGrad gf 4 (xSeq (2 - 1))) (regGrad gg 4 (xSeq (2 - 1)))
      (regFun g 4 (xSeq (2 - 1))) (xSeq 2) 1 1 1 := by
    refine ⟨hgrad_next, ?_, zero_le_one, ?_⟩
    · change -regFun g 4 xCurr xNext * 1 ≤ 1
      rw [hreg_next]; norm_num
    · change 0 ≤ -regFun g 4 xCurr xNext
      rw [hreg_next]; norm_num
  have hstep_stop : ‖xSeq 2 - xSeq (2 - 1)‖ ≤
      min ((2 / 2 : ℝ) / (4 + 1 * 4)) (Real.sqrt ((2 : ℝ) / (1 * 4))) := by
    change ‖xNext - xCurr‖ ≤ min ((2 / 2 : ℝ) / (4 + 1 * 4)) (Real.sqrt ((2 : ℝ) / (1 * 4)))
    rw [hnorm_next]
    refine le_min (by norm_num) ?_
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hkkt_out : IsApproxKKT gf gg g xNext 1 2 2 :=
    safepd_termination_isApproxKKT (x := xSeq) (lam := fun _ ↦ 1) (checkLam := fun _ ↦ 1)
      (k := 2) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      hkkt_in hstep_stop
  exact ⟨hf_nc, hg_nc, hdrop, hinv_beta, hkkt_out⟩

end Witness

end Papers.arxiv_2505_09349

end
