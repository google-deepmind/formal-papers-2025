module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.RenormalizedLift

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroCountBound
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Exact Symmetric Explicit Formula via the Adapter Lift

This module proves Proposition `prop:adapter-explicit` from Section 3.4 (Track 1) of
`arXiv:2509.12297v1` (`fejer_kernel_lift.tex`, lines 461--486)
in full exact generality for every real $x > 1$, directly connected to the renormalized
Fejér--Dirichlet adapter lift `renormalizedMuLambdaLift`:
$$\psi_{\mathrm{sym}}(x) = x -
  \lim_{T \to \infty} \sum_{|\Im \rho| \le T} m_\rho \frac{x^\rho}{\rho} -
  \log(2\pi) - \frac{1}{2}\log(1 - x^{-2}).$$

## Main declarations

* `Papers.arxiv_2509_12297.psiSymmetric`, `Papers.arxiv_2509_12297.psiSymmetric_def`,
  `Papers.arxiv_2509_12297.psiSymmetric_eq_psi_of_not_nat`,
  `Papers.arxiv_2509_12297.psiSymmetric_natCast`: Chebyshev's function $\psi_{\mathrm{sym}}(x)$
  in the symmetric sense (with half-weight $\Lambda(N)/2$ at positive integers $x = N$).
* `Papers.arxiv_2509_12297.tendsto_truncatedPerron_renormalizedMuLambdaLift`,
  `Papers.arxiv_2509_12297.tendsto_truncatedPerron_neg_logDeriv_riemannZeta`: symmetric
  truncated Perron limit of $L(\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}, s)$ to
  $\psi_{\mathrm{sym}}(x)$ for all $x > 0$ and $c > 1$.
* `Papers.arxiv_2509_12297.exists_contour_shift_zeta_all_T`,
  `Papers.arxiv_2509_12297.tendsto_zetaZeroSum_explicit_formula`,
  `Papers.arxiv_2509_12297.tendsto_explicit_formula_rhs_psiSymmetric`,
  `Papers.arxiv_2509_12297.tendsto_re_explicit_formula_psiSymmetric`,
  `Papers.arxiv_2509_12297.tendsto_explicit_formula_rhs_psi_of_not_nat`,
  `Papers.arxiv_2509_12297.adapter_perron_and_explicit_formula`: exact symmetric von Mangoldt
  explicit formula (`prop:adapter-explicit`) for all real $x > 1$.

## Source correspondence (`arXiv:2509.12297v1`)

* Section 3.4 (Track 1): Proposition `prop:adapter-explicit` and accompanying Remark/Proof
  (`fejer_kernel_lift.tex`, lines 461--486).

## Formalization Notes

None. (In the intermediate residue bullet at `fejer_kernel_lift.tex` line 483, the author writes
$-x^{-2k}/(-2k) = -\frac{1}{2} x^{-2k}/k$ and equates its sum over $k \ge 1$ to
$-\frac{1}{2}\log(1 - x^{-2})$; the two sign slips cancel because $-x^{-2k}/(-2k) =
+\frac{1}{2} x^{-2k}/k$ and $\sum_{k \ge 1} (x^{-2})^k / k = -\log(1 - x^{-2})$, so the stated
formula in Proposition `prop:adapter-explicit` holds verbatim.)
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

/-! ### Section 1: Symmetric Chebyshev Function and Adapter Perron Limit -/

/-- Chebyshev's function $\psi_{\mathrm{sym}}(x)$ in the symmetric sense, assigning half-weight
$\Lambda(n)/2$ at the endpoint when $x = n \in \mathbb{N}_{>0}$ and full weight $\Lambda(n)$ for
$1 \le n < x$. -/
noncomputable def psiSymmetric (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if (n : ℝ) = x then (Λ n : ℝ) / 2 else (Λ n : ℝ)

/-- Definitional unfolding of `psiSymmetric`. -/
theorem psiSymmetric_def (x : ℝ) :
    psiSymmetric x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if (n : ℝ) = x then (Λ n : ℝ) / 2 else (Λ n : ℝ) := by
  unfold psiSymmetric; rfl

/-- Vanishing of `psiSymmetric x` for $x < 1$. -/
theorem psiSymmetric_of_lt_one {x : ℝ} (hx : x < 1) : psiSymmetric x = 0 := by
  rw [psiSymmetric_def, Nat.floor_eq_zero.mpr hx]; simp

/-- At any non-natural-number $x \in \mathbb{R}$, `psiSymmetric x` coincides with `Chebyshev.psi x`
without half-weights. -/
theorem psiSymmetric_eq_psi_of_not_nat {x : ℝ} (hx : ∀ n : ℕ, x ≠ (n : ℝ)) :
    psiSymmetric x = Chebyshev.psi x := by
  rw [psiSymmetric_def, Chebyshev.psi]
  exact Finset.sum_congr rfl fun n _ ↦ ite_eq_right (fun h ↦ hx n h.symm)

/-- At any positive integer $N \ge 1$,
$\psi_{\mathrm{sym}}(N) = \sum_{1 \le n < N} \Lambda(n) + \Lambda(N) / 2$. -/
theorem psiSymmetric_natCast {N : ℕ} (hN : 1 ≤ N) :
    psiSymmetric (N : ℝ) = (∑ n ∈ Finset.Ico 1 N, Λ n) + Λ N / 2 := by
  rw [psiSymmetric_def, Nat.floor_natCast]
  have hset : Finset.Ioc 0 N = insert N (Finset.Ico 1 N) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_insert (by simp), ite_eq_left rfl, add_comm]
  refine congrArg (· + Λ N / 2) (Finset.sum_congr rfl fun n hn ↦ ?_)
  exact ite_eq_right (by exact_mod_cast (Finset.mem_Ico.mp hn).2.ne)

/-- Pointwise agreement $\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(n) = \Lambda(n)$ for all
$n \in \mathbb{N}$ (including $n = 0$). -/
theorem renormalizedMuLambdaLift_natCast_eq_vonMangoldt (n : ℕ) :
    renormalizedMuLambdaLift (n : ℂ) = (Λ n : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · exact renormalizedMuLambdaLift_natCast hn

/-- Perron step-function series representation of `psiSymmetric x` for all $x > 0$. -/
theorem tsum_vonMangoldt_mul_perronStep {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, (Λ n : ℂ) * TauCeti.perronStep (x / n)) = (psiSymmetric x : ℂ) := by
  by_cases hnat : ∃ N : ℕ, x = (N : ℝ)
  · obtain ⟨N, rfl⟩ := hnat
    have hN_pos : 0 < N := by exact_mod_cast hx
    rw [TauCeti.tsum_mul_perronStep_natCast hN_pos (fun n ↦ (Λ n : ℂ)),
      psiSymmetric_natCast hN_pos]
    push_cast; rfl
  · push Not at hnat
    rw [TauCeti.tsum_mul_perronStep_div (fun n ↦ (Λ n : ℂ)) (fun n _ ↦ hnat n),
      psiSymmetric_eq_psi_of_not_nat hnat, Chebyshev.psi, Complex.ofReal_sum]
    have hset : Finset.Ico 1 ⌈x⌉₊ = Finset.Ioc 0 ⌊x⌋₊ := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Ioc, Nat.lt_ceil, Nat.le_floor_iff hx.le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 (hnat n).symm⟩⟩
    rw [hset]

/-- Perron step-function series representation of `psiSymmetric x` via `renormalizedMuLambdaLift`
for all $x > 0$. -/
theorem tsum_renormalizedMuLambdaLift_mul_perronStep {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, renormalizedMuLambdaLift (n : ℂ) * TauCeti.perronStep (x / n)) =
      (psiSymmetric x : ℂ) := by
  simp_rw [renormalizedMuLambdaLift_natCast_eq_vonMangoldt]
  exact tsum_vonMangoldt_mul_perronStep hx

/-- Symmetric Perron integral limit for the renormalized adapter lift: for all $x > 0$ and $c > 1$,
the truncated Perron integral of $L(\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}, c + it)$ converges
to $\psi_{\mathrm{sym}}(x)$ as $T \to \infty$. -/
theorem tendsto_truncatedPerron_renormalizedMuLambdaLift {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Tendsto (fun T : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ t in -T..T, LSeries (fun n ↦ renormalizedMuLambdaLift (n : ℂ)) ((c : ℂ) + t * I) *
        TauCeti.perronIntegrand x c t) atTop (𝓝 (psiSymmetric x : ℂ)) := by
  have hper := TauCeti.tendsto_truncatedPerron_LSeries hx (by linarith)
    (LSeriesSummable_renormalizedMuLambdaLift (by simpa using hc))
  rwa [tsum_renormalizedMuLambdaLift_mul_perronStep hx] at hper

/-- Symmetric Perron integral limit written directly with $-\zeta'(s)/\zeta(s)$ for all $x > 0$
and $c > 1$. -/
theorem tendsto_truncatedPerron_neg_logDeriv_riemannZeta {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Tendsto (fun T : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ t in -T..T, (-logDeriv riemannZeta ((c : ℂ) + t * I)) *
        TauCeti.perronIntegrand x c t) atTop (𝓝 (psiSymmetric x : ℂ)) :=
  (tendsto_truncatedPerron_renormalizedMuLambdaLift hx hc).congr fun T ↦ congrArg (_ * ·) <|
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [LSeries_renormalizedMuLambdaLift (by simpa using hc)]

/-! ### Section 2: Residues and Trivial Zeros in $\Re s \le 0$ -/

private lemma analyticAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
  (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
    (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s

private lemma meromorphicAt_riemannZeta_all (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

private lemma meromorphicAt_explicitIntegrand {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) s := by
  have hm := meromorphicAt_riemannZeta_all s
  have hld : MeromorphicAt (logDeriv riemannZeta) s := by
    rw [funext (logDeriv_apply riemannZeta)]; exact hm.deriv.div hm
  exact (hld.neg.mul (analyticAt_ofReal_cpow hx s).meromorphicAt).div analyticAt_id.meromorphicAt

private lemma residue_neg_logDeriv_mul_cpow_div {x : ℝ} (hx : 0 < x) {z₀ w : ℂ} (hz₀ : z₀ ≠ 0)
    (hlim : Tendsto (fun z : ℂ ↦ (z - z₀) * (-logDeriv riemannZeta z)) (𝓝[≠] z₀) (𝓝 w)) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) z₀ =
      w * (x : ℂ) ^ z₀ / z₀ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx z₀) ?_
  have hpow : Tendsto (fun z : ℂ ↦ (x : ℂ) ^ z / z) (𝓝[≠] z₀) (𝓝 ((x : ℂ) ^ z₀ / z₀)) :=
    (((analyticAt_ofReal_cpow hx z₀).continuousAt.div continuousAt_id hz₀).tendsto).mono_left
      nhdsWithin_le_nhds
  exact ((hlim.mul hpow).congr fun z ↦ by ring).trans (le_of_eq (congrArg 𝓝 (by ring)))

private lemma residue_explicitIntegrand_zero {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 0 =
      -(Real.log (2 * π) : ℂ) := by
  have h0_val : -logDeriv riemannZeta 0 = -(Real.log (2 * π) : ℂ) := by
    rw [logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero,
      show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * π)]
    ring
  refine (TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_explicitIntegrand hx 0) ?_).trans h0_val
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hcont : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) 0 :=
    ((AnalyticAt.logDeriv (analyticOn_riemannZeta 0 zero_ne_one)
      hζ0).neg.mul (analyticAt_ofReal_cpow hx 0)).continuousAt
  have h0_lim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) (𝓝[≠] 0)
      (𝓝 (-logDeriv riemannZeta 0)) := by
    simpa only [Complex.cpow_zero, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine h0_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero]; field_simp [hz]

private lemma residue_explicitIntegrand_one {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 1 =
      (x : ℂ) := by
  have hlog1 : ContinuousAt (logDeriv riemannZeta₁) 1 :=
    (AnalyticAt.logDeriv (RiemannZeta.analyticAt_riemannZeta₁ 1)
      (by rw [riemannZeta₁_one]; exact one_ne_zero)).continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ (z - 1) * (-logDeriv riemannZeta z)) (𝓝[≠] 1) (𝓝 1) := by
    have hc : Tendsto (fun z : ℂ ↦ 1 - (z - 1) * logDeriv riemannZeta₁ z) (𝓝[≠] 1) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub
        ((tendsto_id.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul hlog1.tendsto)).mono_left
        nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds] with z (hz1 : z ≠ 1) hζ₁
    have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
      riemannZeta_eq_inv_sub_mul hz1]
    field_simp [hsub1, hζ₁]; ring
  simpa using residue_neg_logDeriv_mul_cpow_div hx one_ne_zero hlim

private lemma residue_explicitIntegrand_nontrivial {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) ρ =
      -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
  have hord :
      meromorphicOrderAt riemannZeta ρ = ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr hgerm, meromorphicOrderAt_mul hinv_an.meromorphicAt
      (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt]
    simp [hinv_an.meromorphicOrderAt_eq,
      hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1)),
      RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta_all ρ) hord
  have hlogg : ContinuousAt (logDeriv g) ρ :=
    (AnalyticAt.logDeriv hg_an hg_ne).continuousAt
  refine residue_neg_logDeriv_mul_cpow_div hx hρ0 ?_
  have hc : Tendsto (fun z : ℂ ↦ -((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z))
      (𝓝[≠] ρ) (𝓝 (-(RiemannZeta.zetaZeroOrder ρ : ℂ))) := by
    simpa using (((tendsto_const_nhds (x := (RiemannZeta.zetaZeroOrder ρ : ℂ))).add
      ((tendsto_id.sub (tendsto_const_nhds (x := ρ))).mul hlogg.tendsto)).neg).mono_left
      nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hgz' : logDeriv riemannZeta z =
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_natCast] using hgz
  rw [hgz']; field_simp [sub_ne_zero.mpr hzρ]

private lemma eq_neg_two_mul_of_riemannZeta_eq_zero_of_re_nonpos {s : ℂ}
    (hζ : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ s = -(2 * (k : ℂ)) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, riemannZeta_zero] at hζ; norm_num at hζ
  have h1s_re : 1 ≤ (1 - s).re := by simp only [sub_re, one_re]; linarith
  have h1s_ne0 : 1 - s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have hΛs : completedRiemannZeta s ≠ 0 := by
    rw [← completedRiemannZeta_one_sub]
    intro h0; have hdef := riemannZeta_def_of_ne_zero h1s_ne0
    rw [h0, zero_div] at hdef; exact riemannZeta_ne_zero_of_one_le_re h1s_re hdef
  have hΓR_zero : Complex.Gammaℝ s = 0 := by
    by_contra hΓR; rw [riemannZeta_def_of_ne_zero hs0] at hζ; exact div_ne_zero hΛs hΓR hζ
  rw [Complex.Gammaℝ_def] at hΓR_zero
  have hpi_ne : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have hΓ_zero : Complex.Gamma (s / 2) = 0 := (mul_eq_zero.mp hΓR_zero).resolve_left hpi_ne
  by_contra hnot; push Not at hnot
  refine Complex.Gamma_ne_zero (fun k hk ↦ ?_) hΓ_zero
  have hseq : s = -(2 * (k : ℂ)) := by linear_combination 2 * hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, mul_zero, neg_zero] at hseq; exact hs0 hseq
  · exact hnot k hk_pos hseq

private lemma neg_logDeriv_riemannZeta_of_re_lt_zero {z : ℂ} (hz_re : z.re < 0)
    (hz_even : ∀ k : ℕ, z ≠ -(2 * (k : ℂ))) :
    -logDeriv riemannZeta z =
      logDeriv riemannZeta (1 - z) - (Real.log (2 * π) : ℂ) + Complex.digamma (1 - z) -
        (π : ℂ) / 2 * (Complex.cos (π * z / 2) / Complex.sin (π * z / 2)) := by
  have hnonint : ∀ u : ℂ, u.re ≤ 0 → (∀ n : ℤ, u ≠ (n : ℂ)) →
      -logDeriv riemannZeta u =
        logDeriv riemannZeta (1 - u) - (Real.log (2 * π) : ℂ) + Complex.digamma (1 - u) -
          (π : ℂ) / 2 * (Complex.cos (π * u / 2) / Complex.sin (π * u / 2)) := by
    intro u hu_re hu_int
    have h1u_int : ∀ n : ℤ, 1 - u ≠ (n : ℂ) := fun n h ↦
      hu_int (1 - n) (by push_cast; linear_combination -h)
    have h1u_re : 1 ≤ (1 - u).re := by simp only [sub_re, one_re]; linarith
    have hfe := logDeriv_riemannZeta_one_sub h1u_int (riemannZeta_ne_zero_of_one_le_re h1u_re)
    rw [show 1 - (1 - u) = u by ring, show Complex.log (2 * (π : ℂ)) = (Real.log (2 * π) : ℂ) by
        rw [show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * π)],
      show Complex.tan (π * (1 - u) / 2) = Complex.cos (π * u / 2) / Complex.sin (π * u / 2) by
        rw [show (π : ℂ) * (1 - u) / 2 = (π : ℂ) / 2 - (π : ℂ) * u / 2 by ring,
          Complex.tan_eq_sin_div_cos, Complex.sin_pi_div_two_sub, Complex.cos_pi_div_two_sub]]
      at hfe
    linear_combination -hfe
  by_cases him : z.im ≠ 0
  · exact hnonint z hz_re.le fun n hn ↦ him (by rw [hn, intCast_im])
  · push Not at him
    have hζ_z : riemannZeta z ≠ 0 := fun h0 ↦ by
      obtain ⟨k, _, hk⟩ := eq_neg_two_mul_of_riemannZeta_eq_zero_of_re_nonpos h0 hz_re.le
      exact hz_even k hk
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz_re; linarith
    have h1z_re : 1 < (1 - z).re := by simp only [sub_re, one_re]; linarith
    have hsin_ne : Complex.sin (π * z / 2) ≠ 0 := fun h0 ↦ by
      obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp h0
      have hzeq : z = 2 * (m : ℂ) := mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
        (by linear_combination 2 * hm)
      rcases le_or_gt m 0 with hm0 | hm0
      · lift (-m) to ℕ using (by omega) with k hk
        exact hz_even k (by
          rw [hzeq, show (m : ℂ) = -(k : ℂ) by exact_mod_cast (by omega : m = -(k : ℤ))]; ring)
      · have hre := congrArg Complex.re hzeq
        simp only [mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im, mul_zero, sub_zero] at hre
        linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm0]
    have hlhs_cont : ContinuousAt (fun u : ℂ ↦ -logDeriv riemannZeta u) z :=
      (AnalyticAt.logDeriv
        (analyticOn_riemannZeta z hz1) hζ_z).continuousAt.neg
    have hc_sub : ContinuousAt (fun u : ℂ ↦ 1 - u) z := continuousAt_const.sub continuousAt_id
    have hc_arg : ContinuousAt (fun u : ℂ ↦ (π : ℂ) * u / 2) z :=
      ((continuous_const.mul continuous_id).div_const 2).continuousAt
    have hrhs_cont : ContinuousAt (fun u : ℂ ↦
        logDeriv riemannZeta (1 - u) - (Real.log (2 * π) : ℂ) + Complex.digamma (1 - u) -
          (π : ℂ) / 2 * (Complex.cos (π * u / 2) / Complex.sin (π * u / 2))) z :=
      ((((Nat.ExplicitPrimeAbundancy.differentiableAt_logDeriv_riemannZeta_of_one_lt_re
          h1z_re).continuousAt.comp hc_sub).sub continuousAt_const).add
        ((Nat.ExplicitPrimeAbundancy.differentiableAt_digamma_of_re_pos
          (by linarith)).continuousAt.comp hc_sub)).sub
        (continuousAt_const.mul ((Complex.continuous_cos.continuousAt.comp hc_arg).div
          (Complex.continuous_sin.continuousAt.comp hc_arg) hsin_ne))
    have hseq : Tendsto (fun ε : ℝ ↦ z + (ε : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    refine tendsto_nhds_unique (hlhs_cont.tendsto.comp hseq)
      ((hrhs_cont.tendsto.comp hseq).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine (hnonint (z + (ε : ℂ) * I) (by simp [hz_re.le]) fun n hn ↦ ?_).symm
    have him_eq := congrArg Complex.im hn
    simp only [add_im, him, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add, intCast_im] at him_eq
    exact hε.ne' him_eq

private lemma nat_eq_of_neg_two_mul_eq {a b : ℕ} (h : -(2 * (a : ℂ)) = -(2 * (b : ℂ))) :
    a = b := by
  have hre := congrArg Complex.re h
  simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at hre
  exact_mod_cast (by linarith : (a : ℝ) = b)

private lemma residue_explicitIntegrand_neg_two_mul {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z)
      (-(2 * (k : ℂ))) =
      (1 / 2 : ℂ) * (((x ^ (-2 : ℝ)) ^ k / (k : ℝ) : ℝ) : ℂ) := by
  set z₀ : ℂ := -(2 * (k : ℂ))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz₀_re : z₀.re = -2 * (k : ℝ) := by simp [z₀]
  have hz₀_ne0 : z₀ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hz₀_re, zero_re] at this; linarith
  have h1z₀_re : 1 < (1 - z₀).re := by simp only [sub_re, one_re, hz₀_re]; linarith
  set H : ℂ → ℂ := fun z ↦
    logDeriv riemannZeta (1 - z) - (Real.log (2 * π) : ℂ) + Complex.digamma (1 - z)
  have hc_sub : ContinuousAt (fun z : ℂ ↦ 1 - z) z₀ := continuousAt_const.sub continuousAt_id
  have hH_cont : ContinuousAt H z₀ :=
    (((Nat.ExplicitPrimeAbundancy.differentiableAt_logDeriv_riemannZeta_of_one_lt_re
        h1z₀_re).continuousAt.comp hc_sub).sub continuousAt_const).add
      ((Nat.ExplicitPrimeAbundancy.differentiableAt_digamma_of_re_pos
        (by linarith)).continuousAt.comp hc_sub)
  have hsin₀ : Complex.sin (π * z₀ / 2) = 0 := by
    rw [show (π : ℂ) * z₀ / 2 = -((k : ℂ) * π) by dsimp [z₀]; ring, Complex.sin_neg,
      show (k : ℂ) * π = (((k : ℝ) * π : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_nat_mul_pi, ofReal_zero, neg_zero]
  have hcos₀_ne : Complex.cos (π * z₀ / 2) ≠ 0 := fun h0 ↦ by
    have hid := Complex.sin_sq_add_cos_sq (π * z₀ / 2); rw [hsin₀, h0] at hid; norm_num at hid
  have hd_sin : HasDerivAt (fun z : ℂ ↦ Complex.sin (π * z / 2))
      (Complex.cos (π * z₀ / 2) * ((π : ℂ) / 2)) z₀ :=
    (((hasDerivAt_id z₀).const_mul (π : ℂ)).div_const 2 |>.congr_deriv (by ring)).csin
  have hd_ne : Complex.cos (π * z₀ / 2) * ((π : ℂ) / 2) ≠ 0 :=
    mul_ne_zero hcos₀_ne (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
  have hinv_slope : Tendsto (fun z : ℂ ↦ (z - z₀) / Complex.sin (π * z / 2)) (𝓝[≠] z₀)
      (𝓝 ((Complex.cos (π * z₀ / 2) * ((π : ℂ) / 2))⁻¹)) := by
    have hslope : Tendsto (fun z : ℂ ↦ Complex.sin (π * z / 2) / (z - z₀)) (𝓝[≠] z₀)
        (𝓝 (Complex.cos (π * z₀ / 2) * ((π : ℂ) / 2))) :=
      (hasDerivAt_iff_tendsto_slope.mp hd_sin).congr fun z ↦ by
        rw [slope_def_field, hsin₀, sub_zero]
    simpa only [inv_div] using hslope.inv₀ hd_ne
  have hcos_lim : Tendsto (fun z : ℂ ↦ (π : ℂ) / 2 * Complex.cos (π * z / 2)) (𝓝[≠] z₀)
      (𝓝 ((π : ℂ) / 2 * Complex.cos (π * z₀ / 2))) :=
    ((continuousAt_const.mul (Complex.continuous_cos.continuousAt.comp
      (((continuous_const.mul continuous_id).div_const 2).continuousAt))).tendsto).mono_left
      nhdsWithin_le_nhds
  have hcot_lim : Tendsto (fun z : ℂ ↦
      (z - z₀) * ((π : ℂ) / 2 * (Complex.cos (π * z / 2) / Complex.sin (π * z / 2))))
      (𝓝[≠] z₀) (𝓝 1) := by
    have hval : ((π : ℂ) / 2 * Complex.cos (π * z₀ / 2)) *
        (Complex.cos (π * z₀ / 2) * ((π : ℂ) / 2))⁻¹ = 1 := by
      rw [mul_comm ((π : ℂ) / 2) (Complex.cos (π * z₀ / 2))]; exact mul_inv_cancel₀ hd_ne
    rw [← hval]; exact (hcos_lim.mul hinv_slope).congr fun z ↦ by ring
  have hH_lim : Tendsto (fun z : ℂ ↦ (z - z₀) * H z) (𝓝[≠] z₀) (𝓝 0) := by
    simpa using ((tendsto_id.sub (tendsto_const_nhds (x := z₀))).mul hH_cont.tendsto).mono_left
      nhdsWithin_le_nhds
  have hld_lim : Tendsto (fun z : ℂ ↦ (z - z₀) * (-logDeriv riemannZeta z)) (𝓝[≠] z₀) (𝓝 (-1)) := by
    have hc : Tendsto (fun z : ℂ ↦ (z - z₀) * H z -
        (z - z₀) * ((π : ℂ) / 2 * (Complex.cos (π * z / 2) / Complex.sin (π * z / 2))))
        (𝓝[≠] z₀) (𝓝 (-1)) := by simpa using hH_lim.sub hcot_lim
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ zero_lt_one)] with z (hz_ne : z ≠ z₀) hz_ball
    rw [Metric.mem_ball, Complex.dist_eq] at hz_ball
    have hz_re_lt : z.re < 0 := by
      have hre := (Complex.abs_re_le_norm (z - z₀)).trans_lt hz_ball
      rw [sub_re, hz₀_re] at hre; linarith [(abs_lt.mp hre).2]
    have hz_even : ∀ m : ℕ, z ≠ -(2 * (m : ℂ)) := fun m hm ↦ by
      rcases eq_or_ne m k with rfl | hmk
      · exact hz_ne hm
      · have hre := Complex.abs_re_le_norm (-(2 * (m : ℂ)) - z₀)
        rw [show (-(2 * (m : ℂ)) - z₀).re = 2 * ((k : ℝ) - (m : ℝ)) by simp [z₀]; ring,
          abs_mul, abs_of_pos zero_lt_two] at hre
        have h1 : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
          rcases lt_or_gt_of_ne hmk with hlt | hgt
          · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            rw [abs_of_pos (by linarith)]; linarith
          · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
            rw [abs_of_neg (by linarith)]; linarith
        rw [hm] at hz_ball; linarith
    rw [neg_logDeriv_riemannZeta_of_re_lt_zero hz_re_lt hz_even]; dsimp only [H]; ring
  rw [residue_neg_logDeriv_mul_cpow_div hx hz₀_ne0 hld_lim]
  have hpow_eq : (x : ℂ) ^ z₀ = (((x ^ (-2 : ℝ)) ^ k : ℝ) : ℂ) := by
    rw [← Real.rpow_natCast (x ^ (-2 : ℝ)) k, ← Real.rpow_mul hx.le, Complex.ofReal_cpow hx.le]
    congr 1; dsimp [z₀]; push_cast; ring
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (k : ℝ) ≠ 0)
  rw [hpow_eq]; dsimp [z₀]; push_cast; field_simp [hk_ne]

/-! ### Section 3: Uniform Left Half-Plane Bound on `logDeriv riemannZeta` -/

private lemma one_eighth_le_abs_sin_real {θ : ℝ}
    (hθ : ∀ k : ℤ, π / 16 ≤ |θ - (k : ℝ) * π|) :
    (1 / 8 : ℝ) ≤ |Real.sin θ| := by
  set k : ℤ := round (θ / π)
  set r : ℝ := θ - (k : ℝ) * π
  have hr_abs : |r| ≤ π / 2 := by
    have h := abs_sub_round (θ / π)
    rw [show r = (θ / π - (k : ℝ)) * π by dsimp only [r, k]; field_simp [Real.pi_ne_zero],
      abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  rw [show θ = r + (k : ℝ) * π by dsimp only [r]; ring, Real.sin_add_int_mul_pi, abs_mul,
    show |((-1 : ℝ) ^ k)| = 1 by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, show m + m = 2 * m by ring, zpow_mul]; norm_num
      · rw [hm, zpow_add₀ (by norm_num), zpow_mul]; norm_num,
    one_mul, show |Real.sin r| = Real.sin |r| by
      rcases le_or_gt 0 r with hr | hr
      · rw [abs_of_nonneg hr, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr
          (by linarith [abs_of_nonneg hr ▸ hr_abs, Real.pi_pos]))]
      · rw [abs_of_neg hr, Real.sin_neg, abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -r) (by linarith)
            (by linarith [abs_of_neg hr ▸ hr_abs, Real.pi_pos])
          rw [Real.sin_neg] at this; linarith)]]
  calc (1 / 8 : ℝ) = (2 / π) * (π / 16) := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ (2 / π) * |r| := by gcongr; exact hθ k
    _ ≤ Real.sin |r| := Real.mul_le_sin (abs_nonneg r) hr_abs

private lemma norm_cos_div_sin_le {z : ℂ}
    (hz : ∀ k : ℤ, π / 8 ≤ ‖z - (k : ℂ) * π‖) :
    Complex.sin z ≠ 0 ∧ ‖Complex.cos z / Complex.sin z‖ ≤ 9 := by
  set a : ℝ := z.re; set b : ℝ := z.im
  have hz_eq : z = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im z).symm
  have hnorm_sin_sq : ‖Complex.sin z‖ ^ 2 = (Real.sin a) ^ 2 + (Real.sinh b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.sin z =
      (Real.sin a * Real.cosh b : ℝ) + (Real.cos a * Real.sinh b : ℝ) * I by
      rw [hz_eq, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a]
  have hnorm_cos_sq : ‖Complex.cos z‖ ^ 2 = (Real.cos a) ^ 2 + (Real.sinh b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.cos z =
      (Real.cos a * Real.cosh b : ℝ) + (-(Real.sin a * Real.sinh b) : ℝ) * I by
      rw [hz_eq, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a]
  have hsinh_ge : |b| ≤ |Real.sinh b| := by
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb)]
      exact Real.self_le_sinh_iff.mpr hb
    · rw [abs_of_neg hb, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb.le), ← Real.sinh_neg]
      exact Real.self_le_sinh_iff.mpr (by linarith)
  have hsin_lb : (1 / 8 : ℝ) ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    by_cases hb : 1 / 8 ≤ |b|
    · have : (1 / 8 : ℝ) ^ 2 ≤ (Real.sinh b) ^ 2 := by rw [← sq_abs (Real.sinh b)]; nlinarith
      linarith [sq_nonneg (Real.sin a)]
    · push Not at hb
      have hsin_a := one_eighth_le_abs_sin_real (θ := a) fun k ↦ by
        have htri : ‖z - (k : ℂ) * π‖ ≤ |a - (k : ℝ) * π| + |b| := by
          rw [show z - (k : ℂ) * π = ((a - (k : ℝ) * π : ℝ) : ℂ) + (b : ℂ) * I by
            rw [hz_eq]; push_cast; ring]
          exact (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_I, mul_one])
        linarith [hz k, Real.two_le_pi]
      have : (1 / 8 : ℝ) ^ 2 ≤ (Real.sin a) ^ 2 := by rw [← sq_abs (Real.sin a)]; nlinarith
      linarith [sq_nonneg (Real.sinh b)]
  have hsin_ne : Complex.sin z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsin_lb; norm_num at hsin_lb
  refine ⟨hsin_ne, ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hsin_ne)]
  have hcos_le : ‖Complex.cos z‖ ^ 2 ≤ 81 * ‖Complex.sin z‖ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.sin a)]
  nlinarith [norm_nonneg (Complex.cos z), norm_nonneg (Complex.sin z)]

private lemma norm_logDeriv_riemannZeta_le_of_three_halves_le_re {w : ℂ} (hw : (3 / 2 : ℝ) ≤ w.re) :
    ‖logDeriv riemannZeta w‖ ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hw1 : 1 < w.re := by linarith
  rw [← norm_neg, show -logDeriv riemannZeta w = LSeries (fun n ↦ (Λ n : ℂ)) w by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw1, logDeriv_apply,
      neg_div], LSeries]
  have hsum_w : Summable fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (Λ k : ℂ)) w n‖ :=
    (by simpa only [LSeriesSummable, LSeries.term] using
      ArithmeticFunction.LSeriesSummable_vonMangoldt hw1 : LSeriesSummable _ w).norm
  have hsum_32 : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    refine (by simpa only [LSeriesSummable, LSeries.term] using
      ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by norm_num) :
      LSeriesSummable _ _).norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; norm_num
  refine (norm_tsum_le_tsum_norm hsum_w).trans (hsum_w.tsum_le_tsum (fun n ↦ ?_) hsum_32)
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · simp only [hn.ne', ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact div_le_div₀ ArithmeticFunction.vonMangoldt_nonneg le_rfl (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hw)

private lemma exists_norm_logDeriv_riemannZeta_left_halfPlane_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ≤ -1 / 2 →
      (∀ k : ℕ, (1 / 4 : ℝ) ≤ ‖z + 2 * (k : ℂ)‖) →
      ‖logDeriv riemannZeta z‖ ≤ C * Real.log (‖z‖ + 4) := by
  set C_dir : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hC_dir_nn : 0 ≤ C_dir :=
    tsum_nonneg fun n ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  set C_abs : ℝ := C_dir + |Real.log (2 * π)| + (5 + π) + 9 * (π / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C_abs / Real.log 2 + 2, by positivity, fun z hz_re hdist ↦ ?_⟩
  have hz_even : ∀ k : ℕ, z ≠ -(2 * (k : ℂ)) := fun k hk ↦ by
    have h := hdist k; rw [hk, neg_add_cancel, norm_zero] at h; linarith
  set w : ℂ := 1 - z
  have hw_re : (3 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
  have hw_pos : 0 < w.re := by linarith
  have hw_norm_ge : (3 / 2 : ℝ) ≤ ‖w‖ :=
    hw_re.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hw_norm_le : ‖w‖ ≤ ‖z‖ + 4 := (norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
  have hdig_bd : ‖Complex.digamma w‖ ≤ Real.log (‖z‖ + 4) + (5 + π) := by
    have hsect := Complex.norm_digamma_sub_log_le_of_abs_arg_le (by positivity : (0 : ℝ) < π / 2)
      (by linarith [Real.pi_pos])
      (by linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)] : |w.arg| ≤ π - π / 2)
    rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hsect
    have hsect' : ‖Complex.digamma w - Complex.log w‖ ≤ 5 :=
      hsect.trans ((div_le_iff₀ (by linarith : (0 : ℝ) < ‖w‖)).mpr (by linarith))
    have hlogw : ‖Complex.log w‖ ≤ Real.log ‖w‖ + π :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (by rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))]
            linarith [abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩])
    have htri := norm_add_le (Complex.digamma w - Complex.log w) (Complex.log w)
    rw [sub_add_cancel] at htri; linarith [Real.log_le_log (by linarith) hw_norm_le]
  obtain ⟨_, hcot_le⟩ := norm_cos_div_sin_le (z := π * z / 2) fun m ↦ by
    rw [show (π * z / 2) - (m : ℂ) * π = ((π : ℂ) / 2) * (z - 2 * (m : ℂ)) by ring,
      norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_ofNat]
    have hm_dist : (1 / 4 : ℝ) ≤ ‖z - 2 * (m : ℂ)‖ := by
      rcases le_or_gt m 0 with hm0 | hm0
      · lift (-m) to ℕ using (by omega) with k hk
        rw [show (m : ℂ) = -(k : ℂ) by exact_mod_cast (by omega : m = -(k : ℤ)),
          mul_neg, sub_neg_eq_add]; exact hdist k
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
        have hre := Complex.abs_re_le_norm (z - 2 * (m : ℂ))
        rw [show (z - 2 * (m : ℂ)).re = z.re - 2 * (m : ℝ) by simp,
          abs_of_neg (by linarith)] at hre; linarith
    exact (by ring : π / 8 = (π / 2) * (1 / 4)).trans_le
      (mul_le_mul_of_nonneg_left hm_dist (by positivity))
  have hcot_term : ‖(π : ℂ) / 2 * (Complex.cos (π * z / 2) / Complex.sin (π * z / 2))‖ ≤
      9 * (π / 2) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_ofNat]; nlinarith [Real.pi_pos]
  have hdir_bd : ‖logDeriv riemannZeta w‖ ≤ C_dir :=
    norm_logDeriv_riemannZeta_le_of_three_halves_le_re hw_re
  rw [← norm_neg (logDeriv riemannZeta z),
    neg_logDeriv_riemannZeta_of_re_lt_zero (by linarith) hz_even]
  have h1 := norm_sub_le (logDeriv riemannZeta w - (Real.log (2 * π) : ℂ) + Complex.digamma w)
    ((π : ℂ) / 2 * (Complex.cos (π * z / 2) / Complex.sin (π * z / 2)))
  have h2 := norm_add_le (logDeriv riemannZeta w - (Real.log (2 * π) : ℂ)) (Complex.digamma w)
  have h3 := norm_sub_le (logDeriv riemannZeta w) (Real.log (2 * π) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  have hlog_ge : Real.log 2 ≤ Real.log (‖z‖ + 4) :=
    Real.log_le_log zero_lt_two (by linarith [norm_nonneg z])
  have hC_nn : 0 ≤ C_abs := by dsimp only [C_abs]; positivity
  have hmul : C_abs ≤ (C_abs / Real.log 2) * Real.log (‖z‖ + 4) :=
    ((mul_one C_abs).symm.trans_le
      (mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlog_ge) hC_nn)).trans_eq (by ring)
  have hlog_nn : 0 ≤ Real.log (‖z‖ + 4) := hlog2.le.trans hlog_ge
  have hadd_lin : Real.log (‖z‖ + 4) + (C_abs / Real.log 2) * Real.log (‖z‖ + 4) ≤
      (C_abs / Real.log 2 + 2) * Real.log (‖z‖ + 4) := by linarith
  dsimp only [C_abs, w] at hmul hadd_lin h1 h2 h3 hdir_bd hdig_bd ⊢
  linarith

/-! ### Section 4: Rectangular Contour Shift on `[-(2M + 1), 2] × [-T', T']` and `M → ∞` -/

private noncomputable def zetaTrivialZeroFinset (M : ℕ) : Finset ℂ :=
  (Finset.Icc 1 M).image (fun k : ℕ ↦ -(2 * (k : ℂ)))

private lemma rect_contour_shift_zeta {x T' : ℝ} (hx_pos : 0 < x) (hT'_pos : 0 < T')
    (hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') (M : ℕ) :
    let F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
    let a : ℝ := -(2 * (M : ℝ) + 1)
    ((2 * π : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T')..T', (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
          TauCeti.perronIntegrand x 2 t) =
      ((x : ℂ) - (Real.log (2 * π) : ℂ) +
        (∑ s ∈ zetaTrivialZeroFinset M, TauCeti.Contour.residue F s) -
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ σ in a..(2 : ℝ), F ((σ : ℂ) + (T' : ℂ) * I)) -
         (∫ σ in a..(2 : ℝ), F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
         I * ∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) := by
  classical
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set a : ℝ := -(2 * (M : ℝ) + 1)
  have ha_lt : a < 0 := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
  set z_bl : ℂ := (a : ℂ) - (T' : ℂ) * I; set w_tr : ℂ := (2 : ℂ) + (T' : ℂ) * I
  obtain ⟨hz_re, hz_im, hw_re, hw_im⟩ :
      z_bl.re = a ∧ z_bl.im = -T' ∧ w_tr.re = 2 ∧ w_tr.im = T' := by simp [z_bl, w_tr]
  set U : Set ℂ := Set.Ioo (-(2 * (M : ℝ) + 3 / 2)) 3 ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    exact ⟨⟨by dsimp only [a] at hz_re; linarith [hs.1.1, hz_re],
      by linarith [hs.1.2, hw_re]⟩, ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_real : Finset ℂ := insert (1 : ℂ) (insert (0 : ℂ) (zetaTrivialZeroFinset M))
  set S_nontriv : Finset ℂ := RiemannZeta.zetaZerosInBox (-1 / 2) (T' + 1)
  set S_all : Finset ℂ := S_real ∪ S_nontriv
  have htriv_mem : ∀ s ∈ zetaTrivialZeroFinset M, a < s.re ∧ s.re ≤ -2 ∧ s.im = 0 := fun s hs ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact ⟨by simp [a]; linarith,
      by simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
        sub_zero]; linarith,
      by simp⟩
  have hnt_strip : ∀ ρ ∈ S_nontriv, 0 < ρ.re ∧ ρ.re < 1 := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    refine ⟨by by_contra h; push Not at h
               exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ,
      by by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζ⟩
  have hdisj : Disjoint S_real S_nontriv := Finset.disjoint_left.mpr fun s hs_r hs_nt ↦ by
    obtain ⟨hgt0, hlt1⟩ := hnt_strip s hs_nt
    rcases Finset.mem_insert.mp hs_r with rfl | hs_r2
    · simp at hlt1
    · rcases Finset.mem_insert.mp hs_r2 with rfl | hs_tr
      · simp at hgt0
      · linarith [(htriv_mem s hs_tr).2.1]
  have h1_not : (1 : ℂ) ∉ insert (0 : ℂ) (zetaTrivialZeroFinset M) := by
    simp only [Finset.mem_insert, one_ne_zero, false_or]
    intro hmem; have := (htriv_mem 1 hmem).2.1; norm_num at this
  have h0_not : (0 : ℂ) ∉ zetaTrivialZeroFinset M := fun hmem ↦ by
    have := (htriv_mem 0 hmem).2.1; norm_num at this
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs1 : s ≠ 1 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_self _ _
    have hs0 : s ≠ 0 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      Finset.mem_insert_of_mem <| by rw [h]; exact Finset.mem_insert_self _ _
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hsS <| Finset.mem_coe.mpr <| by
      by_cases hre0 : s.re ≤ 0
      · obtain ⟨k, hk1, hseq⟩ := eq_neg_two_mul_of_riemannZeta_eq_zero_of_re_nonpos h0 hre0
        refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
        rw [zetaTrivialZeroFinset, Finset.mem_image]
        have h1 := hsU.1.1; rw [hseq] at h1
        simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
          sub_zero] at h1
        have hkM : k ≤ M := by
          by_contra hgt; push Not at hgt
          have : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          linarith
        exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkM⟩, hseq.symm⟩
      · push Not at hre0
        have hre1 : s.re ≤ 1 := by
          by_contra hgt; push Not at hgt; exact riemannZeta_ne_zero_of_one_le_re hgt.le h0
        exact Finset.mem_union_right _ (RiemannZeta.mem_zetaZerosInBox.mpr
          ⟨h0, by linarith, hre1, abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩⟩)
    exact (((AnalyticAt.logDeriv
      (analyticOn_riemannZeta s hs1) hζs).differentiableAt.neg.mul
      (analyticAt_ofReal_cpow hx_pos s).differentiableAt).div
      differentiableAt_id hs0).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with hreal | hnt
    · rcases Finset.mem_insert.mp hreal with rfl | hreal2
      · simp only [one_re, one_im] at hs
        rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
      · rcases Finset.mem_insert.mp hreal2 with rfl | htriv
        · simp only [zero_re, zero_im] at hs
          rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
        · obtain ⟨hlo, hhi, him0⟩ := htriv_mem s htriv
          rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · obtain ⟨hgt0, hlt1⟩ := hnt_strip s hnt
      obtain ⟨hζ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hnt
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno_zero s hζ (by rw [him, abs_neg, abs_of_pos hT'_pos])
      · exact hno_zero s hζ (by rw [him, abs_of_pos hT'_pos])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (fun s _ _ ↦ meromorphicAt_explicitIntegrand hx_pos s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  set R_rhs : ℂ := (x : ℂ) - (Real.log (2 * π) : ℂ) +
      (∑ s ∈ zetaTrivialZeroFinset M, TauCeti.Contour.residue F s) -
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s = R_rhs := by
    rw [Finset.sum_union hdisj, Finset.sum_insert h1_not, Finset.sum_insert h0_not]
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [one_re, one_im, Set.mem_Ioo]
        exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩)
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [zero_re, zero_im, Set.mem_Ioo]
        exact ⟨⟨ha_lt, by norm_num⟩, ⟨by linarith, by linarith⟩⟩)
    have htriv_sum : ∑ s ∈ zetaTrivialZeroFinset M,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue F s =
        ∑ s ∈ zetaTrivialZeroFinset M, TauCeti.Contour.residue F s :=
      Finset.sum_congr rfl fun s hs ↦ by
        obtain ⟨h1, h2, h3⟩ := htriv_mem s hs
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, h3]
          exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩), one_mul]
    have hsub_box : RiemannZeta.zetaZerosInBox 0 T' ⊆ S_nontriv := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hhi, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ S_nontriv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue F ρ =
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          -((RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne him (hno_zero ρ hζ)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩), one_mul,
          residue_explicitIntegrand_nontrivial hx_pos
            (fun h ↦ by rw [h, zero_re] at hgt0; linarith)
            (fun h ↦ by rw [h, one_re] at hlt1; linarith)]; ring
      · intro ρ hρ hnot
        obtain ⟨hgt0, _⟩ := hnt_strip ρ hρ
        obtain ⟨hζ, _, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        have him_gt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hnot (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hgt0.le, hhi, hle⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero fun hmem ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          linarith [abs_le.mpr hmem.2], zero_mul]
    rw [hw1, hw0, one_mul, one_mul, residue_explicitIntegrand_one hx_pos,
      residue_explicitIntegrand_zero hx_pos, htriv_sum, hsum_zeros, Finset.sum_neg_distrib]
    dsimp only [R_rhs]; ring
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hsum_res] at hres
  rw [intervalIntegral.integral_congr
    (g := fun y : ℝ ↦ F ((2 : ℂ) + (y : ℂ) * I)) fun t _ ↦ by
      simp only [F, TauCeti.perronIntegrand_def, ofReal_ofNat, mul_div_assoc]]
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hres' : (∫ σ in a..(2 : ℝ), F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
      (∫ σ in a..(2 : ℝ), F ((σ : ℂ) + (T' : ℂ) * I)) +
      I * (∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) = 2 * (π : ℂ) * I * R_rhs := by
    simpa only [smul_eq_mul, ofReal_neg, ofReal_ofNat] using hres
  have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) (show
      I * (∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I)) =
        2 * (π : ℂ) * I * R_rhs + ((∫ σ in a..(2 : ℝ), F ((σ : ℂ) + (T' : ℂ) * I)) -
          (∫ σ in a..(2 : ℝ), F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
          I * ∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) by linear_combination hres')
  have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * ∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I) := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  exact hmul

private lemma tendsto_sum_zetaTrivialZeroFinset {x : ℝ} (hx : 1 < x) :
    Tendsto (fun M : ℕ ↦ ∑ s ∈ zetaTrivialZeroFinset M,
        TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) s)
      atTop (𝓝 (-(1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ))) := by
  have hx_pos : 0 < x := by linarith
  set u : ℝ := x ^ (-2 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos (-2)
  have hu_lt1 : u < 1 := by
    rw [show u = (x ^ (2 : ℕ))⁻¹ by
      dsimp [u]; rw [Real.rpow_neg hx_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hsum_real :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hu_pos] : |u| < 1)).tendsto_sum_nat
  have hlim_c : Tendsto
      (fun M : ℕ ↦ (1 / 2 : ℂ) *
        (((∑ k ∈ Finset.range M, u ^ (k + 1) / ((k : ℝ) + 1)) : ℝ) : ℂ))
      atTop (𝓝 (-(1 / 2 : ℂ) * (Real.log (1 - u) : ℂ))) :=
    ((tendsto_const_nhds (x := (1 / 2 : ℂ))).mul
      ((Complex.continuous_ofReal.tendsto _).comp hsum_real)).trans
      (le_of_eq (congrArg 𝓝 (by push_cast; ring)))
  refine hlim_c.congr fun M ↦ ?_
  unfold zetaTrivialZeroFinset
  rw [Finset.sum_image (fun a _ b _ hab ↦ nat_eq_of_neg_two_mul_eq hab),
    show Finset.Icc 1 M = (Finset.range M).image (· + 1) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun _ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩,
    Finset.sum_image (fun a _ b _ hab ↦ by omega), Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [residue_explicitIntegrand_neg_two_mul hx_pos (by omega : 1 ≤ k + 1)]
  dsimp [u]; push_cast; rfl

private lemma tendsto_left_vertical_zeta_zero {x T' : ℝ} (hx : 1 < x) (hT'_pos : 0 < T') :
    Tendsto (fun M : ℕ ↦ ∫ y in (-T')..T',
        (-logDeriv riemannZeta (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  obtain ⟨C_lhs, hC_lhs, hlhs⟩ := exists_norm_logDeriv_riemannZeta_left_halfPlane_le
  have hx_pos : 0 < x := by linarith
  have hbd : ∀ M : ℕ, 1 ≤ M →
      ‖∫ y in (-T')..T', F (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        (2 * T' * C_lhs) * ((T' + 5) + 2 * (M : ℝ)) * x ^ (-(2 * (M : ℝ))) := fun M hM1 ↦ by
    set a : ℝ := -(2 * (M : ℝ) + 1)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have ha_neg : a ≤ -3 := by dsimp only [a]; linarith
    have hpt : ∀ y ∈ Set.uIoc (-T') T', ‖F ((a : ℂ) + (y : ℂ) * I)‖ ≤
        C_lhs * ((T' + 5) + 2 * (M : ℝ)) * x ^ (-(2 * (M : ℝ))) := fun y hy ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hy
      set z : ℂ := (a : ℂ) + (y : ℂ) * I
      have hz_re : z.re = a := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hdist : ∀ k : ℕ, (1 / 4 : ℝ) ≤ ‖z + 2 * (k : ℂ)‖ := fun k ↦ by
        have hre := Complex.abs_re_le_norm (z + 2 * (k : ℂ))
        rw [show (z + 2 * (k : ℂ)).re = 2 * (k : ℝ) - 2 * (M : ℝ) - 1 by simp [z, a]; ring] at hre
        refine (?_ : (1 / 4 : ℝ) ≤ |2 * (k : ℝ) - 2 * (M : ℝ) - 1|).trans hre
        by_cases hle : k ≤ M
        · have hle_r : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
          rw [abs_of_neg (by linarith)]; linarith
        · have hge_r : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ k)
          rw [abs_of_pos (by linarith)]; linarith
      have hld := hlhs z (by rw [hz_re]; linarith) hdist
      have hnorm_z_le : ‖z‖ + 4 ≤ (T' + 5) + 2 * (M : ℝ) := by
        have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq (by rw [hz_re, hz_im])
        have ha_abs : |a| = 2 * (M : ℝ) + 1 := by
          dsimp only [a]; rw [abs_neg, abs_of_pos (by positivity)]
        linarith [abs_le.mpr ⟨hy.1.le, hy.2⟩]
      have hlog_le : Real.log (‖z‖ + 4) ≤ (T' + 5) + 2 * (M : ℝ) :=
        (Real.log_le_self (by positivity)).trans hnorm_z_le
      have hpow_le : ‖(x : ℂ) ^ z‖ ≤ x ^ (-(2 * (M : ℝ))) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hz_re]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by dsimp only [a]; linarith)
      have hden_ge : (1 : ℝ) ≤ ‖z‖ := by
        have hre := Complex.abs_re_le_norm z; rw [hz_re, abs_of_neg (by linarith)] at hre; linarith
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg]
      exact (div_le_div₀ (by positivity)
        (mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_le hC_lhs.le)) hpow_le
          (norm_nonneg _) (by positivity)) zero_lt_one hden_ge).trans_eq (div_one _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [show |T' - (-T')| = 2 * T' by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring]
    exact le_of_eq (by ring)
  set r : ℝ := (x ^ (2 : ℕ))⁻¹
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by dsimp only [r]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hrpow : ∀ M : ℕ, x ^ (-(2 * (M : ℝ))) = r ^ M := fun M ↦ by
    rw [Real.rpow_neg hx_pos.le, show 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, inv_pow]
  have hlim_rhs : Tendsto (fun M : ℕ ↦
      (2 * T' * C_lhs) * ((T' + 5) + 2 * (M : ℝ)) * x ^ (-(2 * (M : ℝ)))) atTop (𝓝 0) := by
    simp_rw [hrpow]
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    have h2 : Tendsto (fun M : ℕ ↦ (M : ℝ) * r ^ M) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_pos.le hr_lt1
    have hcomb := ((tendsto_const_nhds (x := (2 * T' * C_lhs) * (T' + 5))).mul h1).add
      ((tendsto_const_nhds (x := (2 * T' * C_lhs) * 2)).mul h2)
    simp only [mul_zero, add_zero] at hcomb; exact hcomb.congr fun M ↦ by ring
  refine squeeze_zero_norm' ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop 1] with M hM; exact hbd M hM

private lemma log_T_aux {T : ℝ} (hT : 2 ≤ T) :
    Real.log (T + 5) ≤ 3 * Real.log T ∧ Real.log (T + 2) ≤ 3 * Real.log T ∧
      Real.log T ≤ (1 / Real.log 2) * (Real.log T) ^ 2 ∧
      (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * (Real.log T) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT_ge
  have hT2 : 4 ≤ T ^ (2 : ℕ) := by nlinarith
  have hT3 : T + 5 ≤ T ^ (3 : ℕ) := by
    have : T ^ (3 : ℕ) = T * T ^ (2 : ℕ) := by ring
    nlinarith
  have h5 : Real.log (T + 5) ≤ 3 * Real.log T :=
    (Real.log_le_log (by linarith) hT3).trans_eq (by rw [Real.log_pow]; ring)
  have h2 : Real.log (T + 2) ≤ 3 * Real.log T :=
    (Real.log_le_log (by linarith) (by linarith : T + 2 ≤ T + 5)).trans h5
  have hrat1 : Real.log T ≤ (1 / Real.log 2) * (Real.log T) ^ 2 := by
    have h1 : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2).mpr hlogT_ge
    calc Real.log T = Real.log T * 1 := (mul_one _).symm
      _ ≤ Real.log T * (Real.log T / Real.log 2) := by gcongr
      _ = (1 / Real.log 2) * (Real.log T) ^ 2 := by ring
  have hrat2 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * (Real.log T) ^ 2 := by
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log T) ^ 2 := by gcongr
    exact ((div_self (ne_of_gt (sq_pos_of_pos hlog2))).symm.trans_le
      (div_le_div_of_nonneg_right hsq (by positivity))).trans_eq (by ring)
  exact ⟨h5, h2, hrat1, hrat2⟩

private lemma integral_rpow_line {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (a b : ℝ) :
    ∫ σ in a..b, r ^ σ = (r ^ b - r ^ a) / Real.log r := by
  have hlog : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
  have hcont : Continuous fun σ : ℝ ↦ r ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hr.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun σ : ℝ ↦ r ^ σ / Real.log r) (f' := fun σ : ℝ ↦ r ^ σ)
    (fun σ _ ↦ (((hasDerivAt_id σ).const_rpow hr).div_const (Real.log r)).congr_deriv
      (by dsimp; field_simp [hlog])) (hcont.intervalIntegrable a b), sub_div]

private lemma integral_neg_mul_rpow_le {x : ℝ} (hx : 1 < x) {a : ℝ} (ha : a ≤ -1 / 2) :
    ∫ σ in a..(-1 / 2 : ℝ), (-σ) * x ^ σ ≤
      ((1 / 2 : ℝ) * Real.log x + 1) / (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hcont : Continuous fun σ : ℝ ↦ x ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hx_pos.ne'
  set G : ℝ → ℝ := fun σ ↦ ((-σ) * Real.log x + 1) * x ^ σ / (Real.log x) ^ 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (f' := fun σ : ℝ ↦ (-σ) * x ^ σ) (a := a) (b := -1 / 2)
    (fun σ _ ↦ by
      dsimp only [G]
      have hd1 : HasDerivAt (fun u : ℝ ↦ (-u) * Real.log x + 1) (-Real.log x) σ := by
        simpa using ((hasDerivAt_id σ).neg.mul_const (Real.log x)).add_const 1
      have hd2 : HasDerivAt (fun u : ℝ ↦ x ^ u) (x ^ σ * Real.log x) σ :=
        ((hasDerivAt_id σ).const_rpow hx_pos).congr_deriv (by dsimp; ring)
      exact ((hd1.mul hd2).div_const ((Real.log x) ^ 2)).congr_deriv
        (by field_simp [hlogx.ne']; ring))
    ((continuous_id.neg.mul hcont).intervalIntegrable _ _)]
  have hGa_nn : 0 ≤ G a := by
    dsimp only [G]
    have : 0 ≤ (-a) * Real.log x + 1 := add_nonneg (mul_nonneg (by linarith) hlogx.le) zero_le_one
    positivity
  have hG_top : G (-1 / 2) ≤ ((1 / 2 : ℝ) * Real.log x + 1) / (Real.log x) ^ 2 := by
    dsimp only [G]
    have hpow_le1 : x ^ (-1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left hpow_le1 (by positivity)).trans_eq (by ring)
  linarith

private lemma norm_horizontal_zeta_le {x T y C_hor C_lhs : ℝ}
    (hx : 1 < x) (hT : 2 ≤ T) (hy_lo : T ≤ |y|) (hy_hi : |y| ≤ T + 1)
    (hno_y : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ y) (hC_hor : 0 < C_hor) (hC_lhs : 0 < C_lhs)
    (hhor_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2)
    (hlhs_bd : ∀ z : ℂ, z.re ≤ -1 / 2 → (∀ k : ℕ, (1 / 4 : ℝ) ≤ ‖z + 2 * (k : ℂ)‖) →
      ‖logDeriv riemannZeta z‖ ≤ C_lhs * Real.log (‖z‖ + 4)) (M : ℕ) :
    ‖∫ σ in (-(2 * (M : ℝ) + 1))..(2 : ℝ),
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      ((5 / 2 : ℝ) * C_hor * x ^ 2 +
        C_lhs * (3 / (Real.log 2 * Real.log x) +
          ((1 / 2 : ℝ) * Real.log x + 1) / ((Real.log 2) ^ 2 * (Real.log x) ^ 2))) *
        ((Real.log T) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hlog_T5, _, hrat1, hrat2⟩ := log_T_aux hT
  set a : ℝ := -(2 * (M : ℝ) + 1)
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  have ha_le : a ≤ -1 / 2 := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hy_ne0 : y ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hy_lo; linarith
  have hcont_line : Continuous fun σ : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun σ ↦ ?_
    set z : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hz0 : z ≠ 0 := fun h0 ↦ hy_ne0 (by simpa [z] using congrArg Complex.im h0)
    have hz1 : z ≠ 1 := fun h1 ↦ hy_ne0 (by simpa [z] using congrArg Complex.im h1)
    exact ContinuousAt.comp (g := F) (f := fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * I)
      (((AnalyticAt.logDeriv (analyticOn_riemannZeta z hz1)
        (fun h0 ↦ hno_y z h0 (by simp [z]))).continuousAt.neg.mul
        (analyticAt_ofReal_cpow hx_pos z).continuousAt).div continuousAt_id hz0)
      ((Complex.continuous_ofReal.add continuous_const).continuousAt (x := σ))
  change ‖∫ σ in a..(2 : ℝ), F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_line.intervalIntegrable a (-1 / 2)) (hcont_line.intervalIntegrable (-1 / 2) 2)]
  have hpart_right : ‖∫ σ in (-1 / 2 : ℝ)..(2 : ℝ), F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      ((5 / 2 : ℝ) * C_hor * x ^ 2) * ((Real.log T) ^ 2 / T) := by
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) 2,
        ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * x ^ 2 * ((Real.log T) ^ 2 / T) := fun σ hσ ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      have hld := hhor_bd σ hσ.1.le (by linarith [hσ.2])
      have hpow : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ x ^ 2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        exact (Real.rpow_le_rpow_of_exponent_le hx.le hσ.2).trans_eq
          (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
      have hden : T ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ :=
        hy_lo.trans (by simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * I))
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg]
      exact (div_le_div₀ (by positivity)
        (mul_le_mul hld hpow (norm_nonneg _) (by positivity)) (by linarith) hden).trans_eq (by ring)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [show |(2 : ℝ) - (-1 / 2)| = 5 / 2 by norm_num]; exact le_of_eq (by ring)
  have hpart_left : ‖∫ σ in a..(-1 / 2 : ℝ), F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      C_lhs * (3 / (Real.log 2 * Real.log x) +
        ((1 / 2 : ℝ) * Real.log x + 1) / ((Real.log 2) ^ 2 * (Real.log x) ^ 2)) *
        ((Real.log T) ^ 2 / T) := by
    have hcont_x : Continuous fun σ : ℝ ↦ x ^ σ :=
      Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hx_pos.ne'
    have hcont_g1 : Continuous fun u : ℝ ↦ 3 * Real.log T * x ^ u := continuous_const.mul hcont_x
    have hcont_g2 : Continuous fun u : ℝ ↦ (-u) * x ^ u := continuous_id.neg.mul hcont_x
    have hle_int : ‖∫ σ in a..(-1 / 2 : ℝ), F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ σ in a..(-1 / 2 : ℝ), (C_lhs / T) * (3 * Real.log T * x ^ σ + (-σ) * x ^ σ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ha_le ?_
        ((continuous_const.mul (hcont_g1.add hcont_g2)).intervalIntegrable _ _)
      filter_upwards with σ hσ
      set z : ℂ := (σ : ℂ) + (y : ℂ) * I
      have hz_re : z.re = σ := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hdist : ∀ k : ℕ, (1 / 4 : ℝ) ≤ ‖z + 2 * (k : ℂ)‖ := fun k ↦ by
        have him := Complex.abs_im_le_norm (z + 2 * (k : ℂ))
        rw [show (z + 2 * (k : ℂ)).im = y by simp [z]] at him; linarith
      have hld := hlhs_bd z (by rw [hz_re]; exact hσ.2) hdist
      have hσ_neg : σ < 0 := by linarith [hσ.2]
      have hnorm_z_le : ‖z‖ + 4 ≤ (T + 5) * (1 + (-σ)) := by
        have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq (by rw [hz_re, hz_im])
        rw [abs_of_neg hσ_neg] at htri; nlinarith [hy_hi]
      have hlog_z : Real.log (‖z‖ + 4) ≤ 3 * Real.log T + (-σ) := by
        have h1 := (Real.log_le_log (by positivity) hnorm_z_le).trans_eq
          (Real.log_mul (by linarith) (by linarith))
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (-σ))]
      have hpow : ‖(x : ℂ) ^ z‖ = x ^ σ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hz_re]
      have hden : T ≤ ‖z‖ := hy_lo.trans (by simpa [z] using Complex.abs_im_le_norm z)
      have hfac_nn : 0 ≤ C_lhs * (3 * Real.log T + (-σ)) :=
        mul_nonneg hC_lhs.le (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)])
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg, hpow]
      exact (div_le_div₀ (mul_nonneg hfac_nn (Real.rpow_nonneg hx_pos.le σ))
        (mul_le_mul_of_nonneg_right (hld.trans (mul_le_mul_of_nonneg_left hlog_z hC_lhs.le))
          (by positivity)) (by linarith) hden).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcont_g1.intervalIntegrable a (-1 / 2))
        (hcont_g2.intervalIntegrable a (-1 / 2)),
      intervalIntegral.integral_const_mul,
      integral_rpow_line hx_pos hx.ne' a (-1 / 2)] at hle_int
    have hint1 : (x ^ (-1 / 2 : ℝ) - x ^ a) / Real.log x ≤ 1 / Real.log x :=
      div_le_div_of_nonneg_right
        (by linarith [Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num : (-1 / 2 : ℝ) ≤ 0),
          Real.rpow_pos_of_pos hx_pos a]) hlogx.le
    have hint2 := integral_neg_mul_rpow_le hx ha_le
    have hsub_nn : 0 ≤ (x ^ (-1 / 2 : ℝ) - x ^ a) / Real.log x :=
      div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx.le ha_le)) hlogx.le
    have h3log : 3 * Real.log T ≤ (3 / Real.log 2) * (Real.log T) ^ 2 :=
      (mul_le_mul_of_nonneg_left hrat1 (by positivity)).trans_eq (by ring)
    have hterm1 : 3 * Real.log T * ((x ^ (-1 / 2 : ℝ) - x ^ a) / Real.log x) ≤
        (3 / (Real.log 2 * Real.log x)) * (Real.log T) ^ 2 :=
      (mul_le_mul h3log hint1 hsub_nn (by positivity)).trans_eq (by ring)
    have hterm2 : ∫ σ in a..(-1 / 2 : ℝ), (-σ) * x ^ σ ≤
        (((1 / 2 : ℝ) * Real.log x + 1) / ((Real.log 2) ^ 2 * (Real.log x) ^ 2)) *
          (Real.log T) ^ 2 :=
      (hint2.trans_eq (mul_one _).symm).trans
        ((mul_le_mul_of_nonneg_left hrat2 (by positivity)).trans_eq (by ring))
    exact hle_int.trans ((mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
      (by positivity)).trans_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add hpart_left hpart_right).trans_eq (by ring))

private lemma norm_zetaZeroSum_sdiff_le {x T T' C_cnt : ℝ}
    (hx : 1 < x) (hT : 2 ≤ T) (_hT'lo : T ≤ T') (hT'hi : T' ≤ T + 1) (hC_cnt : 0 < C_cnt)
    (hcnt : ∀ U : ℝ, 0 ≤ U →
      ((RiemannZeta.zetaZeroCount 0 (U + 1) - RiemannZeta.zetaZeroCount 0 U : ℕ) : ℝ) ≤
        C_cnt * Real.log (U + 2)) :
    ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      (3 * C_cnt * x / Real.log 2) * ((Real.log T) ^ 2 / T) := by
  classical
  have hx_pos : 0 < x := by linarith
  obtain ⟨_, hlog_T2, hrat1, _⟩ := log_T_aux hT
  set S_diff : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T
  have hsub_T : RiemannZeta.zetaZerosInBox 0 T ⊆ RiemannZeta.zetaZerosInBox 0 T' := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
  have hcnt_nat : ∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ ≤
      RiemannZeta.zetaZeroCount 0 (T + 1) - RiemannZeta.zetaZeroCount 0 T := by
    have hadd : ∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ + RiemannZeta.zetaZeroCount 0 T =
        RiemannZeta.zetaZeroCount 0 T' := Finset.sum_sdiff hsub_T
    have hmono := RiemannZeta.zetaZeroCount_mono_right (σ := 0) hT'hi
    omega
  have hcnt_real : ((∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
      (3 * C_cnt / Real.log 2) * (Real.log T) ^ 2 := by
    have h1 : ((∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
        ((RiemannZeta.zetaZeroCount 0 (T + 1) - RiemannZeta.zetaZeroCount 0 T : ℕ) : ℝ) := by
      exact_mod_cast hcnt_nat
    calc ((∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ)
        ≤ C_cnt * Real.log (T + 2) := h1.trans (hcnt T (by linarith))
      _ ≤ C_cnt * (3 * Real.log T) := by gcongr
      _ ≤ C_cnt * (3 * ((1 / Real.log 2) * (Real.log T) ^ 2)) := by gcongr
      _ = (3 * C_cnt / Real.log 2) * (Real.log T) ^ 2 := by ring
  calc ‖∑ ρ ∈ S_diff, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
      ≤ ∑ ρ ∈ S_diff, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x / T) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ by
          obtain ⟨hT', hnotT⟩ := Finset.mem_sdiff.mp hρ
          obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hT'
          obtain ⟨_, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hT'
          have him_gt : T < |ρ.im| := by
            by_contra hle; push Not at hle
            exact hnotT (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
          have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
            exact (Real.rpow_le_rpow_of_exponent_le hx.le hlt1.le).trans_eq (Real.rpow_one x)
          rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ hx_pos.le hpow (by linarith)
              (him_gt.le.trans (Complex.abs_im_le_norm ρ))) (Nat.cast_nonneg _))
    _ = ((∑ ρ ∈ S_diff, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) * (x / T) := by
        rw [← Finset.sum_mul]; push_cast; rfl
    _ ≤ ((3 * C_cnt / Real.log 2) * (Real.log T) ^ 2) * (x / T) := by gcongr
    _ = (3 * C_cnt * x / Real.log 2) * ((Real.log T) ^ 2 / T) := by ring

/-! ### Section 5: All-`T` Contour Shift and Exact Symmetric Explicit Formula (`x > 1`) -/

/-- All-$T \ge 2$ contour-shift bound for `riemannZeta` at any fixed $x > 1$: there exists a
constant $C_x > 0$ such that for every $T \ge 2$, some good height $T' \in [T, T + 1]$ satisfies
$$\Bigl\| I_{T'}(x) - \Bigl(x - \sum_{|\Im \rho| \le T} m_\rho \frac{x^\rho}{\rho} - \log(2\pi) -
  \frac{1}{2}\log(1 - x^{-2})\Bigr)\Bigr\| \le C_x \frac{(\log T)^2}{T}.$$ -/
theorem exists_contour_shift_zeta_all_T {x : ℝ} (hx : 1 < x) :
    ∃ C_x : ℝ, 0 < C_x ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        ‖((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ t in (-T')..T', (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
              TauCeti.perronIntegrand x 2 t) -
          ((x : ℂ) -
            (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
            (Real.log (2 * π) : ℂ) -
            (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ))‖ ≤
          C_x * ((Real.log T) ^ 2 / T) := by
  classical
  obtain ⟨C_hor, hC_hor, hhor⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨C_lhs, hC_lhs, hlhs⟩ := exists_norm_logDeriv_riemannZeta_left_halfPlane_le
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_edge : ℝ := (5 / 2 : ℝ) * C_hor * x ^ 2 +
    C_lhs * (3 / (Real.log 2 * Real.log x) +
      ((1 / 2 : ℝ) * Real.log x + 1) / ((Real.log 2) ^ 2 * (Real.log x) ^ 2))
  set C_tot : ℝ := (2 * C_edge) / (2 * π) + 3 * C_cnt * x / Real.log 2
  refine ⟨C_tot, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor T hT
  have hT'_pos : 0 < T' := by linarith
  refine ⟨T', hT'lo, hT'hi, ?_⟩
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set I_per : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    (∫ t in (-T')..T', (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x 2 t)
  set Z_T : ℂ :=
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ
  set Z_main : ℂ := (x : ℂ) - Z_T - (Real.log (2 * π) : ℂ) -
    (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ)
  have hsub_T : RiemannZeta.zetaZerosInBox 0 T ⊆ RiemannZeta.zetaZerosInBox 0 T' := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
  have hsplit_Z : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ = Z_T +
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ :=
    (Finset.sum_sdiff hsub_T).symm.trans (add_comm _ _)
  have hshift_bd := norm_zetaZeroSum_sdiff_le hx hT hT'lo hT'hi hC_cnt hcnt
  set R_triv : ℕ → ℂ := fun M ↦ ∑ s ∈ zetaTrivialZeroFinset M, TauCeti.Contour.residue F s
  set I_left : ℕ → ℂ := fun M ↦
    ∫ y in (-T')..T', F (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  set E_seq : ℕ → ℂ := fun M ↦
    I_per - ((x : ℂ) - (Real.log (2 * π) : ℂ) + R_triv M - Z_T) -
      (2 * (π : ℂ) * I)⁻¹ * (I * I_left M)
  have hE_lim : Tendsto E_seq atTop (𝓝 (I_per - Z_main)) :=
    (((tendsto_const_nhds (x := I_per)).sub
      (((tendsto_const_nhds (x := (x : ℂ) - (Real.log (2 * π) : ℂ))).add
        (tendsto_sum_zetaTrivialZeroFinset hx)).sub (tendsto_const_nhds (x := Z_T)))).sub
      ((tendsto_const_nhds (x := (2 * (π : ℂ) * I)⁻¹)).mul
        ((tendsto_const_nhds (x := (I : ℂ))).mul
          (tendsto_left_vertical_zeta_zero hx hT'_pos)))).trans
      (le_of_eq (congrArg 𝓝 (by dsimp only [Z_main]; ring)))
  refine le_of_tendsto hE_lim.norm (Eventually.of_forall fun M ↦ ?_)
  have hrect := rect_contour_shift_zeta hx_pos hT'_pos hno_zero M
  set a : ℝ := -(2 * (M : ℝ) + 1)
  set I_top : ℂ := ∫ σ in a..(2 : ℝ), F ((σ : ℂ) + (T' : ℂ) * I)
  set I_bot : ℂ := ∫ σ in a..(2 : ℝ), F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  have hE_eq : E_seq M = (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot) -
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
    dsimp only [E_seq, I_per, R_triv, I_left, I_top, I_bot, a]
    linear_combination hrect - hsplit_Z
  have hI_top : ‖I_top‖ ≤ C_edge * ((Real.log T) ^ 2 / T) :=
    norm_horizontal_zeta_le hx hT (by rwa [abs_of_pos hT'_pos]) (by rwa [abs_of_pos hT'_pos])
      (fun ρ hρ hEq ↦ hno_zero ρ hρ (by rw [hEq, abs_of_pos hT'_pos])) hC_hor hC_lhs
      (fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1) hlhs M
  have hI_bot : ‖I_bot‖ ≤ C_edge * ((Real.log T) ^ 2 / T) :=
    norm_horizontal_zeta_le hx hT (by rwa [abs_neg, abs_of_pos hT'_pos])
      (by rwa [abs_neg, abs_of_pos hT'_pos])
      (fun ρ hρ hEq ↦ hno_zero ρ hρ (by rw [hEq, abs_neg, abs_of_pos hT'_pos])) hC_hor hC_lhs
      (fun σ h1 h2 ↦ by
        have heq : (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I := by push_cast; ring
        rw [heq]; exact (hhor_bd σ h1 h2).2) hlhs M
  rw [hE_eq]
  have htri1 := norm_sub_le ((2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot))
    (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T' \ RiemannZeta.zetaZerosInBox 0 T,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
  rw [norm_mul, hnorm_2piI] at htri1
  have htri2 : (2 * π)⁻¹ * ‖I_top - I_bot‖ ≤ (2 * C_edge) / (2 * π) * ((Real.log T) ^ 2 / T) :=
    ((mul_le_mul_of_nonneg_left ((norm_sub_le I_top I_bot).trans (add_le_add hI_top hI_bot))
      (by positivity))).trans_eq (by ring)
  dsimp only [C_tot]; linarith

/-- **Proposition `prop:adapter-explicit` (zero-sum convergence form)**: for every real $x > 1$,
the symmetric nontrivial-zero sum $\sum_{|\Im \rho| \le T} m_\rho x^\rho / \rho$ converges as
$T \to \infty$ to $x - \psi_{\mathrm{sym}}(x) - \log(2\pi) - \frac{1}{2}\log(1 - x^{-2})$. -/
theorem tendsto_zetaZeroSum_explicit_formula {x : ℝ} (hx : 1 < x) :
    Tendsto (fun T : ℝ ↦ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) atTop
      (𝓝 ((x : ℂ) - (psiSymmetric x : ℂ) - (Real.log (2 * π) : ℂ) -
        (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ))) := by
  classical
  have hx_pos : 0 < x := by linarith
  obtain ⟨C_x, _, hshift⟩ := exists_contour_shift_zeta_all_T hx
  set I_per : ℝ → ℂ := fun U ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ t in (-U)..U, (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x 2 t
  set Z_sum : ℝ → ℂ := fun T ↦
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ
  set c_const : ℂ :=
    (x : ℂ) - (Real.log (2 * π) : ℂ) - (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ)
  let τ : ℝ → ℝ := fun T ↦ if h : 2 ≤ T then (hshift T h).choose else T
  have hτ_atTop : Tendsto τ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    simp only [τ, dite_eq_left hT, id_eq]; exact (hshift T hT).choose_spec.1
  have hI_lim : Tendsto (fun T : ℝ ↦ I_per (τ T)) atTop (𝓝 (psiSymmetric x : ℂ)) :=
    (tendsto_truncatedPerron_neg_logDeriv_riemannZeta hx_pos one_lt_two).comp hτ_atTop
  have herr_lim : Tendsto (fun T : ℝ ↦ C_x * ((Real.log T) ^ 2 / T)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun T : ℝ ↦ (Real.log T) ^ 2 / T) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).congr fun T ↦ by simp
    simpa only [mul_zero] using (tendsto_const_nhds (x := C_x)).mul hlog
  have hdiff_lim : Tendsto (fun T : ℝ ↦ Z_sum T - (c_const - I_per (τ T))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_lim
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    have hspec : ‖I_per (τ T) - ((x : ℂ) - Z_sum T - (Real.log (2 * π) : ℂ) -
        (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ))‖ ≤ C_x * ((Real.log T) ^ 2 / T) := by
      simp only [τ, dite_eq_left hT]; exact (hshift T hT).choose_spec.2.2
    rwa [show Z_sum T - (c_const - I_per (τ T)) = I_per (τ T) - ((x : ℂ) - Z_sum T -
      (Real.log (2 * π) : ℂ) - (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ)) by
      dsimp only [c_const]; ring]
  have hZ : Tendsto Z_sum atTop (𝓝 (c_const - (psiSymmetric x : ℂ))) := by
    have h := hdiff_lim.add ((tendsto_const_nhds (x := c_const)).sub hI_lim)
    rw [zero_add] at h; exact h.congr fun T ↦ by ring
  exact hZ.trans (le_of_eq (congrArg 𝓝 (by dsimp only [c_const]; ring)))

/-- **Proposition `prop:adapter-explicit` (`fejer_kernel_lift.tex`, lines 461--467)**: for every
real $x > 1$,
$$\lim_{T \to \infty} \Bigl(x - \sum_{|\Im \rho| \le T} m_\rho \frac{x^\rho}{\rho} - \log(2\pi) -
  \frac{1}{2}\log(1 - x^{-2})\Bigr) = \psi_{\mathrm{sym}}(x).$$ -/
theorem tendsto_explicit_formula_rhs_psiSymmetric {x : ℝ} (hx : 1 < x) :
    Tendsto (fun T : ℝ ↦ (x : ℂ) -
        (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
        (Real.log (2 * π) : ℂ) -
        (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ))
      atTop (𝓝 (psiSymmetric x : ℂ)) :=
  ((((tendsto_const_nhds (x := (x : ℂ))).sub (tendsto_zetaZeroSum_explicit_formula hx)).sub
    (tendsto_const_nhds (x := (Real.log (2 * π) : ℂ)))).sub
    (tendsto_const_nhds (x := (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ)))).trans
    (le_of_eq (congrArg 𝓝 (by ring)))

/-- Real-part form of Proposition `prop:adapter-explicit` in $\mathbb{R}$ for every $x > 1$. -/
theorem tendsto_re_explicit_formula_psiSymmetric {x : ℝ} (hx : 1 < x) :
    Tendsto (fun T : ℝ ↦ x -
        (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ).re -
        Real.log (2 * π) - (1 / 2 : ℝ) * Real.log (1 - x ^ (-2 : ℝ)))
      atTop (𝓝 (psiSymmetric x)) := by
  have h := (Complex.continuous_re.tendsto (psiSymmetric x : ℂ)).comp
    (tendsto_explicit_formula_rhs_psiSymmetric hx)
  rw [ofReal_re] at h
  exact h.congr fun T ↦ by
    simp only [Function.comp_apply, sub_re, ofReal_re, mul_re, div_ofNat_re, one_re, div_ofNat_im,
      one_im, zero_div, ofReal_im, mul_zero, sub_zero]

/-- Non-integer specialization of Proposition `prop:adapter-explicit`: for every real $x > 1$ with
$x \notin \mathbb{N}$, the symmetric explicit formula RHS converges to `Chebyshev.psi x` without
half-weights. -/
theorem tendsto_explicit_formula_rhs_psi_of_not_nat {x : ℝ} (hx : 1 < x)
    (hx_nat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    Tendsto (fun T : ℝ ↦ (x : ℂ) -
        (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
        (Real.log (2 * π) : ℂ) -
        (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ))
      atTop (𝓝 (Chebyshev.psi x : ℂ)) := by
  rw [← psiSymmetric_eq_psi_of_not_nat hx_nat]
  exact tendsto_explicit_formula_rhs_psiSymmetric hx

/-- Adapter-lift explicit formula (`prop:adapter-explicit`, Section 3.4 Track 1): for every real
$x > 1$ and abscissa $c > 1$, both the truncated Perron integral of
$L(\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}, c + it)$ and the symmetric zero-sum explicit formula
converge to $\psi_{\mathrm{sym}}(x)$ as $T \to \infty$. -/
theorem adapter_perron_and_explicit_formula {x c : ℝ} (hx : 1 < x) (hc : 1 < c) :
    Tendsto (fun T : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, LSeries (fun n ↦ renormalizedMuLambdaLift (n : ℂ)) ((c : ℂ) + t * I) *
          TauCeti.perronIntegrand x c t) atTop (𝓝 (psiSymmetric x : ℂ)) ∧
      Tendsto (fun T : ℝ ↦ (x : ℂ) -
          (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) -
          (Real.log (2 * π) : ℂ) -
          (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ))
        atTop (𝓝 (psiSymmetric x : ℂ)) :=
  ⟨tendsto_truncatedPerron_renormalizedMuLambdaLift (by linarith) hc,
    tendsto_explicit_formula_rhs_psiSymmetric hx⟩

end Papers.arxiv_2509_12297
