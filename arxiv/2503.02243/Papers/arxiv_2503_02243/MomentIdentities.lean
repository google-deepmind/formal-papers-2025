module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.Moments

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Moments and Asymptotics of Verma-Sucu and Boas-Buck-Durrmeyer Operators

This module proves the explicit zeroth, first, and second moments of the Verma-Sucu and
Boas-Buck-Durrmeyer operators (Lemmas 2.1–2.3), the concave power/Hölder inequality for
`boasBuckDurrmeyerOp`, and the central-moment asymptotics (Lemma 2.4) under `IsConvergentBoasBuck`
and `HasCentralMomentLimits`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_02243.vermaSucuOp_one`, `Papers.arxiv_2503_02243.vermaSucuOp_id`,
  `Papers.arxiv_2503_02243.vermaSucuOp_sq`: discrete moment formulas (Lemma 2.1).
* `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_one`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_id`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_id_eq_vermaSucuOp`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_sq_eq_vermaSucuOp`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_sq`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_central_one`,
  `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_central_two`: Baskakov-Durrmeyer moments and
  central moments (Lemmas 2.2 and 2.3).
* `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_rpow_le`: concave power / Hölder inequality.
* `Papers.arxiv_2503_02243.IsConvergentBoasBuck`,
  `Papers.arxiv_2503_02243.HasCentralMomentLimits`,
  `Papers.arxiv_2503_02243.eta1`,
  `Papers.arxiv_2503_02243.tendsto_mul_boasBuckDurrmeyerOp_central_one`,
  `Papers.arxiv_2503_02243.tendsto_mul_boasBuckDurrmeyerOp_central_two`,
  `Papers.arxiv_2503_02243.exists_quad_bound_boasBuckDurrmeyerOp_central_two`: asymptotic regime
  and central-moment limits (Lemma 2.4).

## Source correspondence

* Section 2, Lemma 2.1 (lines 88-102): `vermaSucuOp_one`, `vermaSucuOp_id`, `vermaSucuOp_sq`.
* Section 2, Lemma 2.2 (lines 103-120): `boasBuckDurrmeyerOp_one`, `boasBuckDurrmeyerOp_id`,
  `boasBuckDurrmeyerOp_id_eq_vermaSucuOp`, `boasBuckDurrmeyerOp_sq_eq_vermaSucuOp`,
  `boasBuckDurrmeyerOp_sq` (repaired `(deriv B.V 1)^2` and `2 + U''(1)` / `2 S'(1)` / `2 V'(1)`).
* Section 2, Lemma 2.3 (lines 121-137): `boasBuckDurrmeyerOp_central_one`,
  `boasBuckDurrmeyerOp_central_two`, `boasBuckDurrmeyerOp_central_two_eq_vermaSucuOp_add`.
* Section 2, asymptotic assumptions and Lemma 2.4 (lines 138-164): `IsConvergentBoasBuck`,
  `HasCentralMomentLimits`, `eta1`, `tendsto_mul_boasBuckDurrmeyerOp_central_one`,
  `tendsto_mul_boasBuckDurrmeyerOp_central_two`, `mul_one_add_le_eta1`,
  `eventually_boasBuckDurrmeyerOp_central_two_le`,
  `eventually_boasBuckDurrmeyerOp_central_two_le_mul_one_add`,
  `exists_quad_bound_boasBuckDurrmeyerOp_central_two`.

## Formalization Notes

* Section 2, Lemma 2.2, line 111 (`arXiv:2503.02243v1`): the $1 / (n(n-1))$ coefficient writes
  $(\mathcal{V}''(1))^2 \xi''(p(x)) / \xi(p(x))$ instead of
  $(\mathcal{V}'(1))^2 \xi''(p(x)) / \xi(p(x))$; disproved in `Korovkin.lean`.
* Section 2, line 144 (`arXiv:2503.02243v1`): the printed $-n\,\xi'(p(x))/\xi(p(x))$ inside
  the limit for $\ell_2(x)$ replaces the $-2$ from Lemma 2.3 and diverges to $-\infty$.
* Section 2, Lemma 2.4, lines 158-163 (`arXiv:2503.02243v1`): the finite-$n$ bound
  $\tilde{\mathcal{B}}_n((s-x)^2; x) \le \mathcal{M} x(x+1)/n$ fails at $x = 0$ because the
  $O(n^{-2})$ constant term can be strictly positive; repaired pointwise in $x$ with
  $x^2 + x + 1$ on $[0, \infty)$ and eventually with a $(B, M)$-uniform constant times
  $x(x+1)/n$ for $x > 0$.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Generating-Function Derivatives and Moments of Verma-Sucu Operators (Lemma 2.1) -/

private lemma tsum_boasBuckPoly_nx (B : BoasBuckSetup) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑' j : ℕ, B.boasBuckPoly j ((n : ℝ) * x) = B.S 1 * B.ξ (B.quadArg n x) := by
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have h := B.hasSum_boasBuckPoly_one hnx
  have hquad : B.S 1 * B.ξ (((n : ℝ) * x) ^ 2 * B.T 1 + ((n : ℝ) * x) * B.U 1 + B.V 1) =
      B.S 1 * B.ξ (B.quadArg n x) := by
    rw [BoasBuckSetup.quadArg_def]
    ring_nf
  rw [hquad] at h
  exact h.tsum_eq

private lemma contDiffOn_real_of_complex_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    ContDiffOn ℝ 2 (fun u : ℝ ↦ (f u).re) (Metric.ball 0 r) := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hana : ContDiffOn ℂ 2 f (Metric.ball 0 r) :=
    (hf.analyticOn hopen).contDiffOn hopen.uniqueDiffOn
  have hre : ContDiff ℝ 2 (Complex.reCLM : ℂ → ℝ) := Complex.reCLM.contDiff
  have hof : ContDiff ℝ 2 (Complex.ofRealCLM : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hf_real : ContDiffOn ℝ 2 f (Metric.ball 0 r) := hana.restrict_scalars ℝ
  have hsub : Set.MapsTo (Complex.ofRealCLM : ℝ → ℂ) (Metric.ball (0 : ℝ) r)
      (Metric.ball (0 : ℂ) r) := by
    intro x hx
    simpa [Complex.ofRealCLM_apply, Complex.norm_real] using hx
  exact hre.comp_contDiffOn (hf_real.comp hof.contDiffOn hsub)

private lemma differentiableAt_real_of_complex_ball (B : BoasBuckSetup) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 B.ρ)) {s : ℝ} (hs : |s| < B.ρ) :
    DifferentiableAt ℝ (fun u : ℝ ↦ (f u).re) s :=
  ((contDiffOn_real_of_complex_ball hf).contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simpa [Real.norm_eq_abs] using hs))).differentiableAt
    (by norm_num)

private lemma contDiffAt_real_of_complex_ball (B : BoasBuckSetup) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 B.ρ)) {s : ℝ} (hs : |s| < B.ρ) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ (f u).re) s :=
  (contDiffOn_real_of_complex_ball hf).contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simpa [Real.norm_eq_abs] using hs))

private lemma hasDerivAt_real_ξ (B : BoasBuckSetup) (t : ℝ) :
    HasDerivAt B.ξ (deriv B.ξ t) t :=
  (B.contDiff_ξ.differentiable (by norm_num) t).hasDerivAt

private lemma hasDerivAt_real_ξ_deriv (B : BoasBuckSetup) (t : ℝ) :
    HasDerivAt (deriv B.ξ) (iteratedDeriv 2 B.ξ t) t := by
  have hcd : ContDiff ℝ 1 (deriv B.ξ) :=
    (contDiff_succ_iff_deriv.mp (B.contDiff_ξ : ContDiff ℝ (1 + 1 : ℕ) B.ξ)).2.2
  rw [show iteratedDeriv 2 B.ξ t = deriv (deriv B.ξ) t from by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact (hcd.differentiable one_ne_zero t).hasDerivAt

private lemma deriv_real_T_one (B : BoasBuckSetup) : deriv B.T 1 = 0 :=
  B.deriv_T_one

private lemma deriv_real_U_one (B : BoasBuckSetup) : deriv B.U 1 = 1 :=
  B.deriv_U_one

private lemma iteratedDeriv_two_real_T_one (B : BoasBuckSetup) :
    iteratedDeriv 2 B.T 1 = 0 :=
  B.iteratedDeriv_two_T_one

private lemma deriv_genFun_at_one (B : BoasBuckSetup) (t : ℝ) :
    deriv (B.genFun t) 1 =
      deriv B.S 1 * B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1) +
        B.S 1 * ((t + deriv B.V 1) * deriv B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1)) := by
  have h1ρ : |(1 : ℝ)| < B.ρ := by simpa using B.one_lt_ρ
  have hS : HasDerivAt B.S (deriv B.S 1) 1 :=
    (differentiableAt_real_of_complex_ball B B.diffOn_Sc h1ρ).hasDerivAt
  have hT : HasDerivAt B.T 0 1 := by
    have hd := (differentiableAt_real_of_complex_ball B B.diffOn_Tc h1ρ).hasDerivAt
    change HasDerivAt B.T (deriv B.T 1) 1 at hd
    rwa [deriv_real_T_one B] at hd
  have hU : HasDerivAt B.U 1 1 := by
    have hd := (differentiableAt_real_of_complex_ball B B.diffOn_Uc h1ρ).hasDerivAt
    change HasDerivAt B.U (deriv B.U 1) 1 at hd
    rwa [deriv_real_U_one B] at hd
  have hV : HasDerivAt B.V (deriv B.V 1) 1 :=
    (differentiableAt_real_of_complex_ball B B.diffOn_Vc h1ρ).hasDerivAt
  have harg : HasDerivAt (fun s : ℝ ↦ t ^ 2 * B.T s + t * B.U s + B.V s) (t + deriv B.V 1) 1 :=
    (((hT.const_mul (t ^ 2)).add (hU.const_mul t)).add hV).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun s : ℝ ↦ B.ξ (t ^ 2 * B.T s + t * B.U s + B.V s))
      (deriv B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1) * (t + deriv B.V 1)) 1 :=
    (hasDerivAt_real_ξ B _).comp 1 harg
  have hprod : HasDerivAt (B.genFun t)
      (deriv B.S 1 * B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1) +
        B.S 1 * (deriv B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1) * (t + deriv B.V 1))) 1 :=
    hS.mul hcomp
  rw [hprod.deriv]; ring

private lemma iteratedDeriv_two_genFun_at_one (B : BoasBuckSetup) (t : ℝ) :
    iteratedDeriv 2 (B.genFun t) 1 =
      iteratedDeriv 2 B.S 1 * B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1) +
        2 * deriv B.S 1 * ((t + deriv B.V 1) * deriv B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1)) +
        B.S 1 *
          ((t * iteratedDeriv 2 B.U 1 + iteratedDeriv 2 B.V 1) *
              deriv B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1) +
            (t + deriv B.V 1) ^ 2 * iteratedDeriv 2 B.ξ (t ^ 2 * B.T 1 + t * B.U 1 + B.V 1)) := by
  have h1ρ : |(1 : ℝ)| < B.ρ := by simpa using B.one_lt_ρ
  have hnhds : Metric.ball (0 : ℝ) B.ρ ∈ 𝓝 (1 : ℝ) :=
    Metric.isOpen_ball.mem_nhds (by simpa using h1ρ)
  let p : ℝ → ℝ := fun s ↦ t ^ 2 * B.T s + t * B.U s + B.V s
  let q : ℝ → ℝ := fun s ↦ B.ξ (p s)
  have hS_cd : ContDiffAt ℝ 2 B.S 1 := contDiffAt_real_of_complex_ball B B.diffOn_Sc h1ρ
  have hT_cd : ContDiffAt ℝ 2 B.T 1 := contDiffAt_real_of_complex_ball B B.diffOn_Tc h1ρ
  have hU_cd : ContDiffAt ℝ 2 B.U 1 := contDiffAt_real_of_complex_ball B B.diffOn_Uc h1ρ
  have hV_cd : ContDiffAt ℝ 2 B.V 1 := contDiffAt_real_of_complex_ball B B.diffOn_Vc h1ρ
  have hp_cd : ContDiffAt ℝ 2 p 1 :=
    ((contDiffAt_const.mul hT_cd).add (contDiffAt_const.mul hU_cd)).add hV_cd
  have hξ_cd : ContDiffAt ℝ 2 B.ξ (p 1) := B.contDiff_ξ.contDiffAt
  have hq_cd : ContDiffAt ℝ 2 q 1 := hξ_cd.comp 1 hp_cd
  have hgen_eq : B.genFun t = fun s : ℝ ↦ B.S s * q s := rfl
  rw [hgen_eq, iteratedDeriv_fun_mul hS_cd hq_cd]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    one_mul, iteratedDeriv_zero, iteratedDeriv_one]
  have hT_d1 : deriv B.T 1 = 0 := deriv_real_T_one B
  have hU_d1 : deriv B.U 1 = 1 := deriv_real_U_one B
  have hT_d2 : iteratedDeriv 2 B.T 1 = 0 := iteratedDeriv_two_real_T_one B
  have hp_d1 : deriv p 1 = t + deriv B.V 1 := by
    have hT := (hT_cd.differentiableAt (by norm_num)).hasDerivAt
    have hU := (hU_cd.differentiableAt (by norm_num)).hasDerivAt
    have hV := (hV_cd.differentiableAt (by norm_num)).hasDerivAt
    have hp_ha : HasDerivAt p (t + deriv B.V 1) 1 :=
      (((hT.const_mul (t ^ 2)).add (hU.const_mul t)).add hV).congr_deriv
        (by rw [hT_d1, hU_d1]; ring)
    exact hp_ha.deriv
  have hp_d2 : iteratedDeriv 2 p 1 = t * iteratedDeriv 2 B.U 1 + iteratedDeriv 2 B.V 1 := by
    have hT2 : ContDiffAt ℝ 2 (fun s ↦ t ^ 2 * B.T s) 1 := contDiffAt_const.mul hT_cd
    have hU2 : ContDiffAt ℝ 2 (fun s ↦ t * B.U s) 1 := contDiffAt_const.mul hU_cd
    have hp1 : p = fun s ↦ (t ^ 2 * B.T s + t * B.U s) + B.V s := rfl
    rw [hp1, iteratedDeriv_fun_add (hT2.add hU2) hV_cd, iteratedDeriv_fun_add hT2 hU2,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hT_d2]
    ring
  have hq_d1 : deriv q 1 = (t + deriv B.V 1) * deriv B.ξ (p 1) := by
    have hp_diff : DifferentiableAt ℝ p 1 := hp_cd.differentiableAt (by norm_num)
    have hξ_diff : DifferentiableAt ℝ B.ξ (p 1) := hξ_cd.differentiableAt (by norm_num)
    change deriv (B.ξ ∘ p) 1 = _
    rw [deriv_comp 1 hξ_diff hp_diff, hp_d1, mul_comm]
  have hq_d2 : iteratedDeriv 2 q 1 =
      (t * iteratedDeriv 2 B.U 1 + iteratedDeriv 2 B.V 1) * deriv B.ξ (p 1) +
        (t + deriv B.V 1) ^ 2 * iteratedDeriv 2 B.ξ (p 1) := by
    have hp_on : ContDiffOn ℝ 2 p (Metric.ball 0 B.ρ) := by
      have hT_on := contDiffOn_real_of_complex_ball B.diffOn_Tc
      have hU_on := contDiffOn_real_of_complex_ball B.diffOn_Uc
      have hV_on := contDiffOn_real_of_complex_ball B.diffOn_Vc
      exact ((contDiffOn_const.mul hT_on).add (contDiffOn_const.mul hU_on)).add hV_on
    have hq_ev : deriv q =ᶠ[𝓝 (1 : ℝ)] fun s ↦ deriv B.ξ (p s) * deriv p s := by
      filter_upwards [hnhds] with s hs
      have hp_diff : DifferentiableAt ℝ p s :=
        (hp_on.contDiffAt (Metric.isOpen_ball.mem_nhds hs)).differentiableAt (by norm_num)
      have hξ_diff : DifferentiableAt ℝ B.ξ (p s) := (hasDerivAt_real_ξ B (p s)).differentiableAt
      change deriv (B.ξ ∘ p) s = _
      exact deriv_comp s hξ_diff hp_diff
    have hdξp : HasDerivAt (fun s : ℝ ↦ deriv B.ξ (p s))
        (iteratedDeriv 2 B.ξ (p 1) * deriv p 1) 1 :=
      (hasDerivAt_real_ξ_deriv B (p 1)).comp 1 (hp_cd.differentiableAt (by norm_num)).hasDerivAt
    have hdp : HasDerivAt (deriv p) (iteratedDeriv 2 p 1) 1 := by
      have hp_deriv_on : ContDiffOn ℝ 1 (deriv p) (Metric.ball 0 B.ρ) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mp
          (hp_on : ContDiffOn ℝ (1 + 1 : ℕ) p (Metric.ball 0 B.ρ))).2.2
      have hp1 : ContDiffAt ℝ 1 (deriv p) 1 := hp_deriv_on.contDiffAt hnhds
      rw [show iteratedDeriv 2 p 1 = deriv (deriv p) 1 from by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hp1.differentiableAt one_ne_zero).hasDerivAt
    have hd_prod : HasDerivAt (fun s : ℝ ↦ deriv B.ξ (p s) * deriv p s)
        (iteratedDeriv 2 B.ξ (p 1) * deriv p 1 * deriv p 1 +
          deriv B.ξ (p 1) * iteratedDeriv 2 p 1) 1 := hdξp.mul hdp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hq_ev.deriv_eq, hd_prod.deriv, hp_d1, hp_d2]
    ring
  rw [show (2 - 0 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl,
    show (2 - 2 : ℕ) = 0 by rfl, iteratedDeriv_zero, iteratedDeriv_one, hq_d2, hq_d1]
  dsimp only [q, p]
  ring

/-- Zeroth moment of the Verma-Sucu operator: `B_n(1; x) = 1` for `n ≥ 1`, `x ≥ 0`
(Lemma 2.1, `e_0(s) = 1`). -/
theorem vermaSucuOp_one (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    vermaSucuOp B n (fun _ : ℝ ↦ 1) x = 1 := by
  have hden := B.denom_pos hn hx
  rw [vermaSucuOp_def]
  simp_rw [mul_one]
  rw [tsum_boasBuckPoly_nx B n hx, one_div_mul_cancel hden.ne']

private lemma moment_setup (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (0 : ℝ) < (n : ℝ) ∧ 0 ≤ (n : ℝ) * x ∧ B.S 1 ≠ 0 ∧ B.ξ (B.quadArg n x) ≠ 0 ∧
      ((n : ℝ) * x) ^ 2 * B.T 1 + ((n : ℝ) * x) * B.U 1 + B.V 1 = B.quadArg n x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨hn_pos, mul_nonneg hn_pos.le hx, B.S_one_pos.ne', (B.ξ_quadArg_pos n x hn hx).ne', ?_⟩
  rw [BoasBuckSetup.quadArg_def]; ring

/-- First moment of the Verma-Sucu operator (Lemma 2.1, `e_1(s) = s`). -/
theorem vermaSucuOp_id (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    vermaSucuOp B n (fun s : ℝ ↦ s) x =
      (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) * x +
        (1 / (n : ℝ)) *
          (deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
  obtain ⟨hn_pos, hnx, hS1, hξp, hquad_eq⟩ := moment_setup B hn hx
  rw [vermaSucuOp_def]
  have hsum_eq : (∑' j : ℕ, B.boasBuckPoly j ((n : ℝ) * x) * ((j : ℝ) / (n : ℝ))) =
      (1 / (n : ℝ)) * ∑' j : ℕ, (j : ℝ) * B.boasBuckPoly j ((n : ℝ) * x) := by
    have hs1 : Summable (fun j : ℕ ↦ (j : ℝ) * B.boasBuckPoly j ((n : ℝ) * x)) := by
      simpa using B.summable_pow_mul_boasBuckPoly 1 hnx
    rw [← hs1.tsum_mul_left (1 / (n : ℝ))]
    exact tsum_congr fun j ↦ by ring
  rw [hsum_eq, (B.hasSum_mul_boasBuckPoly_one hnx).tsum_eq, deriv_genFun_at_one, hquad_eq]
  change (1 / (B.S 1 * B.ξ (B.quadArg n x))) * _ = _
  field_simp [hS1, hξp, hn_pos.ne']
  ring

/-- Second moment of the Verma-Sucu operator (Lemma 2.1, `e_2(s) = s^2`), including the exact
`iteratedDeriv 2 B.U 1` term. -/
theorem vermaSucuOp_sq (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    vermaSucuOp B n (fun s : ℝ ↦ s ^ 2) x =
      (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) * x ^ 2 +
        (1 / (n : ℝ)) *
          ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (1 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) +
        (1 / ((n : ℝ) ^ 2)) *
          ((iteratedDeriv 2 B.S 1 + deriv B.S 1) / B.S 1 +
            (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + deriv B.V 1 + iteratedDeriv 2 B.V 1) *
              (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
  obtain ⟨hn_pos, hnx, hS1, hξp, hquad_eq⟩ := moment_setup B hn hx
  have h1 := (B.hasSum_mul_boasBuckPoly_one hnx).tsum_eq
  have h2 := (B.hasSum_mul_sub_one_boasBuckPoly_one hnx).tsum_eq
  have hs1 : Summable (fun j : ℕ ↦ (j : ℝ) * B.boasBuckPoly j ((n : ℝ) * x)) := by
    simpa using B.summable_pow_mul_boasBuckPoly 1 hnx
  have hs2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * B.boasBuckPoly j ((n : ℝ) * x)) := by
    simpa using B.summable_pow_mul_boasBuckPoly 2 hnx
  have hsum_sq : (∑' j : ℕ, (j : ℝ) ^ 2 * B.boasBuckPoly j ((n : ℝ) * x)) =
      iteratedDeriv 2 (B.genFun ((n : ℝ) * x)) 1 + deriv (B.genFun ((n : ℝ) * x)) 1 := by
    have hsplit : (fun j : ℕ ↦ (j : ℝ) ^ 2 * B.boasBuckPoly j ((n : ℝ) * x)) =
        fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * B.boasBuckPoly j ((n : ℝ) * x) +
          (j : ℝ) * B.boasBuckPoly j ((n : ℝ) * x) := by
      ext j; ring
    have hs_fall := (B.hasSum_mul_sub_one_boasBuckPoly_one hnx).summable
    rw [hsplit, hs_fall.tsum_add hs1, h1, h2]
  rw [vermaSucuOp_def]
  have hsum_op :
      (∑' j : ℕ, B.boasBuckPoly j ((n : ℝ) * x) * ((j : ℝ) / (n : ℝ)) ^ 2) =
        (1 / (n : ℝ) ^ 2) * ∑' j : ℕ, (j : ℝ) ^ 2 * B.boasBuckPoly j ((n : ℝ) * x) := by
    rw [← hs2.tsum_mul_left (1 / (n : ℝ) ^ 2)]
    exact tsum_congr fun j ↦ by ring
  rw [hsum_op, hsum_sq, iteratedDeriv_two_genFun_at_one, deriv_genFun_at_one, hquad_eq]
  change (1 / (B.S 1 * B.ξ (B.quadArg n x))) * _ = _
  field_simp [hS1, hξp, hn_pos.ne']
  ring

/-! ### Moments and Central Moments of `boasBuckDurrmeyerOp` (Lemmas 2.2 and 2.3) -/

/-- Exact zeroth moment of `boasBuckDurrmeyerOp` (`e_0(s) = 1`) for `n ≥ 1`, `x ≥ 0`
(Lemma 2.2, first identity). -/
theorem boasBuckDurrmeyerOp_one (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun _ : ℝ ↦ 1) x = 1 := by
  have hden := B.denom_pos hn hx
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  rw [boasBuckDurrmeyerOp_def, mul_one]
  have hterm :
      (fun j : ℕ ↦
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * (1 : ℝ)) =
      fun j : ℕ ↦ B.boasBuckPoly (j + 1) ((n : ℝ) * x) := by
    ext j
    have h0 := beta_prime_moment_zero n j
    calc B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
            ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * 1
        = B.boasBuckPoly (j + 1) ((n : ℝ) * x) *
            ((1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
              ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * 1) := by ring
      _ = B.boasBuckPoly (j + 1) ((n : ℝ) * x) * 1 := by rw [h0]
      _ = B.boasBuckPoly (j + 1) ((n : ℝ) * x) := mul_one _
  rw [hterm]
  have hs0 : Summable (fun j : ℕ ↦ B.boasBuckPoly j ((n : ℝ) * x)) :=
    B.summable_boasBuckPoly hnx
  have hsplit := hs0.tsum_eq_zero_add
  rw [← hsplit, tsum_boasBuckPoly_nx B n hx, one_div_mul_cancel hden.ne']

/-- Public concave power / Hölder inequality for `boasBuckDurrmeyerOp`. -/
theorem boasBuckDurrmeyerOp_rpow_le (B : BoasBuckSetup) {n : ℕ} {g : ℝ → ℝ}
    (hn : 1 ≤ n) (hg : DurrmeyerAdmissible n g) (hg_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ g s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s ↦ (g s) ^ α) x ≤ (boasBuckDurrmeyerOp B n g x) ^ α :=
  boasBuckDurrmeyerOp_rpow_le_aux B hn hg hg_nn hα0 hα1 hx (boasBuckDurrmeyerOp_one B hn hx)

/-- First moment of `boasBuckDurrmeyerOp` (`e_1(s) = s`) for `n ≥ 1`, `x ≥ 0`
(Lemma 2.2, second identity). -/
theorem boasBuckDurrmeyerOp_id (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x =
      (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) * x +
        (1 / (n : ℝ)) *
          (deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
  obtain ⟨hn_pos, hnx, hS1, hξp, hquad_eq⟩ := moment_setup B hn hx
  rw [boasBuckDurrmeyerOp_def, mul_zero, zero_add]
  have hterm :
      (fun j : ℕ ↦
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s) =
      fun j : ℕ ↦
        (1 / (n : ℝ)) * (((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) := by
    ext j
    have h1 := beta_prime_moment_one hn j
    calc B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
            ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s
        = B.boasBuckPoly (j + 1) ((n : ℝ) * x) *
            ((1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
              ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s) := by ring
      _ = B.boasBuckPoly (j + 1) ((n : ℝ) * x) * (((j : ℝ) + 1) / (n : ℝ)) := by rw [h1]
      _ = (1 / (n : ℝ)) * (((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) := by
          rw [Nat.cast_add, Nat.cast_one]; ring
  have hs1 : Summable (fun j : ℕ ↦ (j : ℝ) * B.boasBuckPoly j ((n : ℝ) * x)) := by
    simpa using B.summable_pow_mul_boasBuckPoly 1 hnx
  have hs1_succ : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) :=
    (summable_nat_add_iff 1).mpr hs1
  have h1_succ :
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) ((n : ℝ) * x) =
        deriv (B.genFun ((n : ℝ) * x)) 1 := by
    have hsplit := hs1.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_mul, zero_add] at hsplit
    rw [← hsplit, (B.hasSum_mul_boasBuckPoly_one hnx).tsum_eq]
  rw [hterm, hs1_succ.tsum_mul_left (1 / (n : ℝ)), h1_succ, deriv_genFun_at_one, hquad_eq]
  change (1 / (B.S 1 * B.ξ (B.quadArg n x))) * _ = _
  field_simp [hS1, hξp, hn_pos.ne']
  ring

/-- Exact equality `tilde{B}_n(s; x) = B_n(s; x)` (Lemma 2.2, second identity). -/
theorem boasBuckDurrmeyerOp_id_eq_vermaSucuOp (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x = vermaSucuOp B n (fun s : ℝ ↦ s) x := by
  rw [boasBuckDurrmeyerOp_id B hn hx, vermaSucuOp_id B hn hx]

/-- Exact bridge identity relating `tilde{B}_n(s^2; x)` to `B_n(s^2; x)` and `B_n(s; x)` for
`n ≥ 2`, `x ≥ 0`. -/
theorem boasBuckDurrmeyerOp_sq_eq_vermaSucuOp (B : BoasBuckSetup) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x =
      ((n : ℝ) / ((n : ℝ) - 1)) * vermaSucuOp B n (fun s : ℝ ↦ s ^ 2) x +
        (1 / ((n : ℝ) - 1)) * vermaSucuOp B n (fun s : ℝ ↦ s) x := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg hn_pos.le hx
  have hS1 : B.S 1 ≠ 0 := B.S_one_pos.ne'
  have hξp : B.ξ (B.quadArg n x) ≠ 0 := (B.ξ_quadArg_pos n x hn1 hx).ne'
  have hs1 : Summable (fun j : ℕ ↦ (j : ℝ) * B.boasBuckPoly j ((n : ℝ) * x)) := by
    simpa using B.summable_pow_mul_boasBuckPoly 1 hnx
  have hs2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * B.boasBuckPoly j ((n : ℝ) * x)) := by
    simpa using B.summable_pow_mul_boasBuckPoly 2 hnx
  have hs1_s : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) :=
    (summable_nat_add_iff 1).mpr hs1
  have hs2_s :
      Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2) * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) :=
    (summable_nat_add_iff 1).mpr hs2
  have htsum1 :
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) ((n : ℝ) * x) =
        ∑' j : ℕ, (j : ℝ) * B.boasBuckPoly j ((n : ℝ) * x) := by
    have h := hs1.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_mul, zero_add] at h
    exact h.symm
  have htsum2 :
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * B.boasBuckPoly (j + 1) ((n : ℝ) * x) =
        ∑' j : ℕ, (j : ℝ) ^ 2 * B.boasBuckPoly j ((n : ℝ) * x) := by
    have h := hs2.tsum_eq_zero_add
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_add] at h
    exact h.symm
  have hterm :
      (fun j : ℕ ↦
        (B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
          ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ 2) =
      fun j : ℕ ↦
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((((j + 1 : ℕ) : ℝ) ^ 2 * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) +
            (((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) ((n : ℝ) * x))) := by
    ext j
    have h2 := beta_prime_moment_two hn j
    calc B.boasBuckPoly (j + 1) ((n : ℝ) * x) /
            ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1) *
          ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ 2
        = B.boasBuckPoly (j + 1) ((n : ℝ) * x) *
            ((1 / ProbabilityTheory.beta ((j : ℝ) + 1) ((n : ℝ) + 1)) *
              ∫ s in Ioi (0 : ℝ), (s ^ j / (1 + s) ^ (n + j + 2)) * s ^ 2) := by ring
      _ = B.boasBuckPoly (j + 1) ((n : ℝ) * x) *
            (((j : ℝ) + 1) * ((j : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) - 1))) := by rw [h2]
      _ = (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((((j + 1 : ℕ) : ℝ) ^ 2 * B.boasBuckPoly (j + 1) ((n : ℝ) * x)) +
              (((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) ((n : ℝ) * x))) := by
          rw [Nat.cast_add, Nat.cast_one]; ring
  rw [boasBuckDurrmeyerOp_def, zero_pow two_ne_zero, mul_zero, zero_add, hterm]
  have hsum_all := hs2_s.add hs1_s
  rw [hsum_all.tsum_mul_left (1 / ((n : ℝ) * ((n : ℝ) - 1))), hs2_s.tsum_add hs1_s,
    htsum2, htsum1]
  have hVS1 : vermaSucuOp B n (fun s : ℝ ↦ s) x =
      (1 / (B.S 1 * B.ξ (B.quadArg n x))) *
        ((1 / (n : ℝ)) * ∑' j : ℕ, (j : ℝ) * B.boasBuckPoly j ((n : ℝ) * x)) := by
    rw [vermaSucuOp_def]
    congr 1
    rw [← hs1.tsum_mul_left (1 / (n : ℝ))]
    exact tsum_congr fun j ↦ by ring
  have hVS2 : vermaSucuOp B n (fun s : ℝ ↦ s ^ 2) x =
      (1 / (B.S 1 * B.ξ (B.quadArg n x))) *
        ((1 / (n : ℝ) ^ 2) * ∑' j : ℕ, (j : ℝ) ^ 2 * B.boasBuckPoly j ((n : ℝ) * x)) := by
    rw [vermaSucuOp_def]
    congr 1
    rw [← hs2.tsum_mul_left (1 / (n : ℝ) ^ 2)]
    exact tsum_congr fun j ↦ by ring
  rw [hVS1, hVS2]
  change (1 / (B.S 1 * B.ξ (B.quadArg n x))) * _ = _
  field_simp [hS1, hξp, hn_pos.ne', hn_sub1.ne']

/-- Second moment of `boasBuckDurrmeyerOp` (`e_2(s) = s^2`) for `n ≥ 2`, `x ≥ 0`
(repaired Lemma 2.2 with `(deriv B.V 1) ^ 2` instead of `(iteratedDeriv 2 B.V 1) ^ 2`). -/
theorem boasBuckDurrmeyerOp_sq (B : BoasBuckSetup) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x =
      ((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) * x ^ 2 +
        (1 / ((n : ℝ) - 1)) *
          ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) +
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
            (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
              2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
              (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hS1 : B.S 1 ≠ 0 := B.S_one_pos.ne'
  have hξp : B.ξ (B.quadArg n x) ≠ 0 := (B.ξ_quadArg_pos n x hn1 hx).ne'
  rw [boasBuckDurrmeyerOp_sq_eq_vermaSucuOp B hn hx, vermaSucuOp_sq B hn1 hx,
    vermaSucuOp_id B hn1 hx]
  field_simp [hn_pos.ne', hn_sub1.ne', hS1, hξp]
  ring

/-- Repaired Lemma 2.3 first central moment `tilde{B}_n(s - x; x)` for `n ≥ 1`, `x ≥ 0`. -/
theorem boasBuckDurrmeyerOp_central_one (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s - x) x =
      (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1) * x +
        (1 / (n : ℝ)) *
          (deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
  rw [boasBuckDurrmeyerOp_sub B (durrmeyerAdmissible_id hn) (durrmeyerAdmissible_const n x) hx,
    show (fun _ : ℝ ↦ x) = (fun _ : ℝ ↦ x * 1) by ext; ring,
    boasBuckDurrmeyerOp_const_mul B x (durrmeyerAdmissible_const n 1) hx,
    boasBuckDurrmeyerOp_one B hn hx, boasBuckDurrmeyerOp_id B hn hx]
  ring

/-- Algebraic expansion of the second central moment `tilde{B}_n((s - x)^2; x)` in terms of
`tilde{B}_n(s^2; x)` and `tilde{B}_n(s; x)` for `n ≥ 2`, `x ≥ 0`. -/
theorem boasBuckDurrmeyerOp_central_two_eq_vermaSucuOp_add (B : BoasBuckSetup) {n : ℕ}
    (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x =
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x -
        2 * x * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x + x ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hadm1 : DurrmeyerAdmissible n (fun s : ℝ ↦ 2 * x * s) :=
    (durrmeyerAdmissible_id hn1).const_mul (2 * x)
  have hadm_rhs : DurrmeyerAdmissible n (fun s : ℝ ↦ 2 * x * s - x ^ 2) :=
    hadm1.sub (durrmeyerAdmissible_const n (x ^ 2))
  have hfun : (fun s : ℝ ↦ (s - x) ^ 2) = fun s : ℝ ↦ s ^ 2 - (2 * x * s - x ^ 2) := by
    ext s; ring
  rw [hfun, boasBuckDurrmeyerOp_sub B (durrmeyerAdmissible_sq hn) hadm_rhs hx,
    boasBuckDurrmeyerOp_sub B hadm1 (durrmeyerAdmissible_const n (x ^ 2)) hx,
    boasBuckDurrmeyerOp_const_mul B (2 * x) (durrmeyerAdmissible_id hn1) hx,
    show (fun _ : ℝ ↦ x ^ 2) = (fun _ : ℝ ↦ x ^ 2 * 1) by ext; ring,
    boasBuckDurrmeyerOp_const_mul B (x ^ 2) (durrmeyerAdmissible_const n 1) hx,
    boasBuckDurrmeyerOp_one B hn1 hx]
  ring

/-- Repaired Lemma 2.3 second central moment `tilde{B}_n((s - x)^2; x)` for `n ≥ 2`, `x ≥ 0`. -/
theorem boasBuckDurrmeyerOp_central_two (B : BoasBuckSetup) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x =
      (((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) -
        2 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) + 1) * x ^ 2 +
      (1 / ((n : ℝ) - 1)) *
        ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) -
      (2 / (n : ℝ)) *
        ((deriv B.S 1 / B.S 1 +
          deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) +
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
          (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
            2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
            (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hS1 : B.S 1 ≠ 0 := B.S_one_pos.ne'
  have hξp : B.ξ (B.quadArg n x) ≠ 0 := (B.ξ_quadArg_pos n x hn1 hx).ne'
  rw [boasBuckDurrmeyerOp_central_two_eq_vermaSucuOp_add B hn hx,
    boasBuckDurrmeyerOp_sq B hn hx, boasBuckDurrmeyerOp_id B hn1 hx]
  field_simp [hn_pos.ne', hn_sub1.ne', hS1, hξp]
  ring

/-! ### Asymptotics (Lemma 2.4), Weighted Monomials, Korovkin Convergence, and Errata -/

/-- Standing asymptotic regime of Section 2 (lines 138-145), requiring the logarithmic-derivative
ratios `ξ'(p_n(x))/ξ(p_n(x)) -> 1` and `ξ''(p_n(x))/ξ(p_n(x)) -> 1` pointwise on `[0, ∞)`,
with the printed `n * (...)` slip in line 144 repaired to the true coefficient `-2`. -/
structure IsConvergentBoasBuck (B : BoasBuckSetup) (l₁ l₂ : ℝ → ℝ) : Prop where
  tendsto_deriv_div : ∀ x : ℝ, 0 ≤ x →
    Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1)
  tendsto_iteratedDeriv_two_div : ∀ x : ℝ, 0 ≤ x →
    Tendsto (fun n : ℕ ↦ iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1)
  tendsto_l₁ : ∀ x : ℝ, 0 ≤ x →
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1))
      atTop (𝓝 (l₁ x))
  tendsto_l₂ : ∀ x : ℝ, 0 ≤ x →
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) -
        2 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) + 1))
      atTop (𝓝 (l₂ x))

/-- Uniform quadratic central-moment hypothesis class `HasCentralMomentLimits B l₁ l₂ M`
(repairing Lemma 2.4 with `x^2 + x + 1` in place of `x(x+1)` at $x = 0$). -/
structure HasCentralMomentLimits (B : BoasBuckSetup) (l₁ l₂ : ℝ → ℝ) (M : ℝ) : Prop where
  toIsConvergent : IsConvergentBoasBuck B l₁ l₂
  M_pos : 0 < M
  l₂_le_M : ∀ x : ℝ, 0 ≤ x → l₂ x ≤ M
  U_second_deriv_nonneg : 0 ≤ 2 + iteratedDeriv 2 B.U 1

/-- Asymptotic coefficient `η_1(x) = l₂(x) x^2 + (2 + U''(1)) x` of `n * tilde{B}_n((s-x)^2; x)`
from Lemma 2.4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eta1 (B : BoasBuckSetup) (l₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  l₂ x * x ^ 2 + (2 + iteratedDeriv 2 B.U 1) * x

@[simp, grind =]
lemma eta1_apply (B : BoasBuckSetup) (l₂ : ℝ → ℝ) (x : ℝ) :
    eta1 B l₂ x = l₂ x * x ^ 2 + (2 + iteratedDeriv 2 B.U 1) * x := rfl

lemma mul_one_add_le_eta1 (B : BoasBuckSetup) {l₁ l₂ : ℝ → ℝ} {M : ℝ}
    (h : HasCentralMomentLimits B l₁ l₂ M) {x : ℝ} (hx : 0 ≤ x) :
    eta1 B l₂ x ≤ max M (2 + iteratedDeriv 2 B.U 1) * x * (x + 1) := by
  rw [eta1_apply]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : l₂ x * x ^ 2 ≤ max M (2 + iteratedDeriv 2 B.U 1) * x ^ 2 :=
    mul_le_mul_of_nonneg_right ((h.l₂_le_M x hx).trans (le_max_left _ _)) hx2
  have h2 : (2 + iteratedDeriv 2 B.U 1) * x ≤ max M (2 + iteratedDeriv 2 B.U 1) * x :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hx
  nlinarith

/-- Repaired Lemma 2.4 first central-moment limit:
`n * tilde{B}_n(s - x; x) -> l_1(x) * x + S'(1)/S(1) + V'(1)` as `n -> ∞` for `x ≥ 0`. -/
theorem tendsto_mul_boasBuckDurrmeyerOp_central_one (B : BoasBuckSetup) {l₁ l₂ : ℝ → ℝ}
    (h : IsConvergentBoasBuck B l₁ l₂) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s - x) x)
      atTop (𝓝 (l₁ x * x + deriv B.S 1 / B.S 1 + deriv B.V 1)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s - x) x =
        ((n : ℝ) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1)) * x +
          (deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [boasBuckDurrmeyerOp_central_one B hn hx]
    field_simp [hn0]
  have hlim :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x) - 1)) * x +
          (deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))))
        atTop (𝓝 (l₁ x * x + deriv B.S 1 / B.S 1 + deriv B.V 1)) := by
    have ht := ((h.tendsto_l₁ x hx).mul_const x).add
      ((tendsto_const_nhds (x := deriv B.S 1 / B.S 1)).add
        ((tendsto_const_nhds (x := deriv B.V 1)).mul (h.tendsto_deriv_div x hx)))
    simpa [mul_one, add_assoc] using ht
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_natCast_div_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n : ℝ) - 1) = (1 - 1 / (n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    field_simp [hn0, hn1]
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have := hinv.inv₀ (by norm_num)
    simpa using this
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Repaired Lemma 2.4 second central-moment limit:
`n * tilde{B}_n((s - x)^2; x) -> l_2(x) * x^2 + (2 + U''(1)) * x` as `n -> ∞` for `x ≥ 0`. -/
theorem tendsto_mul_boasBuckDurrmeyerOp_central_two (B : BoasBuckSetup) {l₁ l₂ : ℝ → ℝ}
    (h : IsConvergentBoasBuck B l₁ l₂) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x)
      atTop (𝓝 (eta1 B l₂ x)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x =
        ((n : ℝ) * (((n : ℝ) / ((n : ℝ) - 1)) *
            (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) -
          2 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) + 1)) * x ^ 2 +
        ((n : ℝ) / ((n : ℝ) - 1)) *
          ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) -
        2 * ((deriv B.S 1 / B.S 1 +
            deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x) +
        (1 / ((n : ℝ) - 1)) *
          ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
            (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
              2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
              (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    rw [boasBuckDurrmeyerOp_central_two B hn hx]
    field_simp [hn0, hn1]
  have hd1 := h.tendsto_deriv_div x hx
  have hd2 := h.tendsto_iteratedDeriv_two_div x hx
  have hsub1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht1 : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * (((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) -
        2 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) + 1)) * x ^ 2)
      atTop (𝓝 (l₂ x * x ^ 2)) :=
    (h.tendsto_l₂ x hx).mul_const (x ^ 2)
  have ht2 : Tendsto (fun n : ℕ ↦
      ((n : ℝ) / ((n : ℝ) - 1)) *
        ((2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x))
      atTop (𝓝 (1 * ((2 * (deriv B.S 1 / B.S 1) * 1 +
          (2 + iteratedDeriv 2 B.U 1) * 1 + 2 * deriv B.V 1 * 1) * x))) :=
    tendsto_natCast_div_sub_one.mul
      ((((tendsto_const_nhds.mul hd1).add (tendsto_const_nhds.mul hd1)).add
        (tendsto_const_nhds.mul hd2)).mul_const x)
  have ht3 : Tendsto (fun n : ℕ ↦
      2 * ((deriv B.S 1 / B.S 1 +
          deriv B.V 1 * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))) * x))
      atTop (𝓝 (2 * ((deriv B.S 1 / B.S 1 + deriv B.V 1 * 1) * x))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul hd1)).mul_const x)
  have ht4 : Tendsto (fun n : ℕ ↦
      (1 / ((n : ℝ) - 1)) *
        ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
          (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
            2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
            (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
          (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x))))
      atTop (𝓝 (0 * ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
          (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 +
            2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) * 1 +
          (deriv B.V 1) ^ 2 * 1))) :=
    hsub1.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul hd1)).add
      (tendsto_const_nhds.mul hd2))
  have hcomb := ((ht1.add ht2).sub ht3).add ht4
  have hlim_eq :
      l₂ x * x ^ 2 +
          1 * ((2 * (deriv B.S 1 / B.S 1) * 1 + (2 + iteratedDeriv 2 B.U 1) * 1 +
            2 * deriv B.V 1 * 1) * x) -
          2 * ((deriv B.S 1 / B.S 1 + deriv B.V 1 * 1) * x) +
          0 * ((iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
            (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
              1 + (deriv B.V 1) ^ 2 * 1) = eta1 B l₂ x := by
    rw [eta1_apply]; ring
  rw [hlim_eq] at hcomb
  exact hcomb.congr' (hev.mono fun _ h ↦ h.symm)

/-- Eventual pointwise upper bound `tilde{B}_n((s - x)^2; x) <= (eta1 B l₂ x + ε) / n`
for every `ε > 0` (correcting the unconditional finite-`n` bound of Lemma 2.4). -/
lemma eventually_boasBuckDurrmeyerOp_central_two_le (B : BoasBuckSetup) {l₁ l₂ : ℝ → ℝ}
    (h : IsConvergentBoasBuck B l₁ l₂) {x : ℝ} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ (eta1 B l₂ x + ε) / (n : ℝ) := by
  have hlim := tendsto_mul_boasBuckDurrmeyerOp_central_two B h hx
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x < eta1 B l₂ x + ε :=
    hlim.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h1
  exact (le_div_iff₀ hn0).mpr (by linarith)

/-- Pointwise eventual upper bound on `(0, ∞)` with a `(B, M)`-uniform constant: for `x > 0`,
eventually in `n` (with threshold depending on `x`),
`tilde{B}_n((s - x)^2; x) <= (max M (2 + U''(1)) + 1) * x * (x + 1) / n`. -/
lemma eventually_boasBuckDurrmeyerOp_central_two_le_mul_one_add (B : BoasBuckSetup)
    {l₁ l₂ : ℝ → ℝ} {M : ℝ} (h : HasCentralMomentLimits B l₁ l₂ M) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop,
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤
        (max M (2 + iteratedDeriv 2 B.U 1) + 1) * x * (x + 1) / (n : ℝ) := by
  have hε : 0 < x * (x + 1) := by positivity
  filter_upwards [eventually_boasBuckDurrmeyerOp_central_two_le B h.toIsConvergent hx.le hε]
    with n hn
  have h1 := mul_one_add_le_eta1 B h hx.le
  have hsum : eta1 B l₂ x + x * (x + 1) ≤
      (max M (2 + iteratedDeriv 2 B.U 1) + 1) * x * (x + 1) := by linarith
  exact hn.trans (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n))

/-- Repaired Lemma 2.4 pointwise quadratic bound: for each `x ≥ 0`, there exists `C > 0` such
that for all `n ≥ 2`, `tilde{B}_n((s - x)^2; x) <= C * (x^2 + x + 1) / n` (replacing `x(x+1)`
with `x^2 + x + 1` because the `O(n^{-2})` constant term at `x = 0` can be strictly positive). -/
theorem exists_quad_bound_boasBuckDurrmeyerOp_central_two (B : BoasBuckSetup) {l₁ l₂ : ℝ → ℝ}
    {M : ℝ} (h : HasCentralMomentLimits B l₁ l₂ M) {x : ℝ} (hx : 0 ≤ x) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ C * (x ^ 2 + x + 1) / (n : ℝ) := by
  have hlim := eventually_boasBuckDurrmeyerOp_central_two_le B h.toIsConvergent hx zero_lt_one
  rw [eventually_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim
  let S₀ : Finset ℕ := Finset.Ico 2 (max N 3)
  let B₀ : ℝ :=
    max (eta1 B l₂ x + 1)
      (S₀.sup' ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ fun n ↦
        (n : ℝ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x)
  have hB₀ : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ B₀ := by
    intro n hn2
    by_cases hnN : N ≤ n
    · have hle := hN n hnN
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul := (le_div_iff₀ hn0).mp hle
      have hle_max : eta1 B l₂ x + 1 ≤ B₀ := le_max_left _ _
      linarith
    · have hmem : n ∈ S₀ := Finset.mem_Ico.mpr ⟨hn2, lt_max_of_lt_left (Nat.lt_of_not_le hnN)⟩
      exact (Finset.le_sup' (fun k : ℕ ↦
        (k : ℝ) * boasBuckDurrmeyerOp B k (fun s : ℝ ↦ (s - x) ^ 2) x) hmem).trans
        (le_max_right _ _)
  have hB₀_pos : 0 < max B₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max B₀ 1, hB₀_pos, fun n hn2 ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 1 ≤ x ^ 2 + x + 1 := by nlinarith [sq_nonneg x]
  refine (le_div_iff₀ hn0).mpr ?_
  calc boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x * (n : ℝ)
      = (n : ℝ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x := mul_comm _ _
    _ ≤ B₀ := hB₀ n hn2
    _ ≤ max B₀ 1 := le_max_left _ _
    _ ≤ max B₀ 1 * (x ^ 2 + x + 1) := le_mul_of_one_le_right hB₀_pos.le hq

end Papers.arxiv_2503_02243
