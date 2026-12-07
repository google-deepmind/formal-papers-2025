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

public import Papers.arxiv_2509_12297.FDLift
public import Papers.arxiv_2509_12297.FejerKernelBounds
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
public import PaperLib.NumberTheory.LFunctions.GranvilleSoundararajan
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Track 1: The Renormalized Adapter Lift for $\Lambda(n)$ and Explicit Formula

This module formalizes Track 1 from Section 3.4 and Appendix B of `arXiv:2509.12297v1`
(`fejer_kernel_lift.tex`), constructing the renormalized
Fejér--Dirichlet lift for the convolution weight $\mu * \Lambda$, establishing its local integer
interpolation and spectral Dirichlet identity, analyzing its Abel regularization, and connecting
its Perron integral to the truncated explicit formula and the error bound for $\psi(x)$.

## Main declarations

* `Papers.arxiv_2509_12297.muLambda`, `Papers.arxiv_2509_12297.muLambdaC`,
  `Papers.arxiv_2509_12297.abs_muLambda_le_log`: the adapter weight $(\mu * \Lambda)(i)$ and
  its $O(\log i)$ bound.
* `Papers.arxiv_2509_12297.renormalizedMuLambdaLift`,
  `Papers.arxiv_2509_12297.tendstoUniformlyOn_renormalizedMuLambdaLift`,
  `Papers.arxiv_2509_12297.differentiable_renormalizedMuLambdaLift`,
  `Papers.arxiv_2509_12297.renormalizedMuLambdaLift_natCast`: absolute and locally uniform
  convergence, entireness, and $\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(n) = \Lambda(n)$
  (`thm:renormalized-muLambda`).
* `Papers.arxiv_2509_12297.LSeriesSummable_muLambdaC`,
  `Papers.arxiv_2509_12297.LSeries_muLambdaC_eq`,
  `Papers.arxiv_2509_12297.LSeries_renormalizedMuLambdaLift`: spectral adapter identities
  $L(\mu * \Lambda, s) = -\zeta'(s)/\zeta(s)^2$ and
  $\sum_{n \ge 1} \mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(n) n^{-s} = -\zeta'(s)/\zeta(s)$
  on $\Re s > 1$.
* `Papers.arxiv_2509_12297.abelMuLambdaLift`,
  `Papers.arxiv_2509_12297.differentiable_abelMuLambdaLift`,
  `Papers.arxiv_2509_12297.abelMuLambdaLift_eq_renormalized_add`,
  `Papers.arxiv_2509_12297.tendsto_abelMuLambdaLift_natCast`: Abel-regularized lift for
  $|r| < 1$ and stabilization to $\Lambda(n)$ as $r \uparrow 1$.
* `Papers.arxiv_2509_12297.tendsto_truncatedPerron_renormalizedMuLambdaLift_natCast`,
  `Papers.arxiv_2509_12297.tendsto_truncatedPerron_renormalizedMuLambdaLift_of_not_nat`,
  `Papers.arxiv_2509_12297.exists_psi_truncated_explicit_formula_via_adapter`,
  `Papers.arxiv_2509_12297.abs_psi_sub_self_le_of_riemannHypothesis`,
  `Papers.arxiv_2509_12297.abs_psi_sub_self_le`: Perron bridge to symmetric $\psi$, truncated
  explicit formula (`prop:adapter-explicit`), 0-axiom conditional `Corollary 3.10`
  (`Corollary (RH)`) companion, and unconditional `Corollary 3.10` discharging
  `_root_.RiemannHypothesis` via the registered `RH` megatheorem
  `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (Levent Alpöge, Nov 20, 2026).

## Source correspondence (`arXiv:2509.12297v1`)

* Section 3.4 (Track 1): `prop:adapter-explicit`, Adapter Mechanism, `thm:renormalized-muLambda`,
  Abel regularization remark/formula, and `Corollary 3.10` (`Corollary (RH)`, full all-$x > 1$
  symmetric explicit formula proved in `ExplicitFormula.lean`).
* Appendix C (`app:fdlift-proofs`): full proof of `thm:renormalized-muLambda`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set ArithmeticFunction
open scoped Topology LSeries.notation ArithmeticFunction ArithmeticFunction.zeta
open scoped ArithmeticFunction.Moebius

/-! ### Adapter Weights $(\mu * \Lambda)(i)$ and Growth Bounds -/

/-- The real-valued adapter weight sequence $b(i) = (\mu * \Lambda)(i)$. -/
@[expose] noncomputable def muLambda (i : ℕ) : ℝ :=
  ((μ : ArithmeticFunction ℝ) * Λ) i

/-- Definitional unfolding of `muLambda`. -/
theorem muLambda_def (i : ℕ) : muLambda i = ((μ : ArithmeticFunction ℝ) * Λ) i := rfl

@[simp] theorem muLambda_zero : muLambda 0 = 0 := by
  simp [muLambda]

/-- Antidiagonal-divisor sum expansion of `muLambda i`. -/
theorem muLambda_eq_sum_divisorsAntidiagonal (i : ℕ) :
    muLambda i = ∑ p ∈ i.divisorsAntidiagonal, (μ p.1 : ℝ) * Λ p.2 := by
  rw [muLambda_def, ArithmeticFunction.mul_apply]
  simp

/-- Divisor-sum expansion $(\mu * \Lambda)(i) = \sum_{d \mid i} \mu(d)\,\Lambda(i/d)$. -/
theorem muLambda_eq_sum_divisors (i : ℕ) :
    muLambda i = ∑ d ∈ i.divisors, (μ d : ℝ) * Λ (i / d) := by
  rw [muLambda_eq_sum_divisorsAntidiagonal,
    Nat.sum_divisorsAntidiagonal (f := fun d e ↦ (μ d : ℝ) * Λ e)]

/-- The complex-valued adapter weight sequence $b(i) = ((\mu * \Lambda)(i) : \mathbb{C})$. -/
@[expose] noncomputable def muLambdaC (i : ℕ) : ℂ :=
  (muLambda i : ℂ)

/-- Definitional unfolding of `muLambdaC`. -/
theorem muLambdaC_def (i : ℕ) : muLambdaC i = (muLambda i : ℂ) := rfl

@[simp] theorem muLambdaC_zero : muLambdaC 0 = 0 := by
  simp [muLambdaC]

/-- The complex-valued von Mangoldt arithmetic function $\Lambda_{\mathbb{C}}$. -/
@[expose] noncomputable def vonMangoldtAF : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (Λ n : ℂ), by simp⟩

/-- Evaluation of `vonMangoldtAF` at any `n : ℕ`. -/
@[simp] theorem vonMangoldtAF_apply (n : ℕ) : vonMangoldtAF n = (Λ n : ℂ) := rfl

/-- Equivalence between `muLambdaC` and the product `(μ * vonMangoldtAF)` in
`ArithmeticFunction ℂ`. -/
theorem muLambdaC_eq_coe_mul (i : ℕ) :
    muLambdaC i = ((μ : ArithmeticFunction ℂ) * vonMangoldtAF) i := by
  rw [muLambdaC_def, muLambda_eq_sum_divisorsAntidiagonal, ArithmeticFunction.mul_apply]
  push_cast
  simp [vonMangoldtAF]

/-- Equivalence between `muLambdaC` and the Dirichlet convolution `↗μ ⍟ ↗Λ`. -/
theorem muLambdaC_eq_convolution (i : ℕ) :
    muLambdaC i = ((fun n : ℕ ↦ (μ n : ℂ)) ⍟ (fun n : ℕ ↦ (Λ n : ℂ))) i := by
  rw [muLambdaC_def, muLambda_eq_sum_divisorsAntidiagonal, LSeries.convolution_def]
  push_cast
  rfl

/-- Functional equality `muLambdaC = ↗μ ⍟ ↗Λ`. -/
theorem muLambdaC_eq_convolution_fun :
    muLambdaC = (fun n : ℕ ↦ (μ n : ℂ)) ⍟ (fun n : ℕ ↦ (Λ n : ℂ)) :=
  funext muLambdaC_eq_convolution

/-- Growth bound $|(\mu * \Lambda)(i)| \le \log i$ for $i \ge 0$. -/
theorem abs_muLambda_le_log (i : ℕ) : |muLambda i| ≤ Real.log (i : ℝ) := by
  rw [muLambda_eq_sum_divisorsAntidiagonal]
  have h1 : |∑ p ∈ i.divisorsAntidiagonal, (μ p.1 : ℝ) * Λ p.2| ≤
      ∑ p ∈ i.divisorsAntidiagonal, |(μ p.1 : ℝ) * Λ p.2| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ p ∈ i.divisorsAntidiagonal, |(μ p.1 : ℝ) * Λ p.2| ≤
      ∑ p ∈ i.divisorsAntidiagonal, (ζ p.1 : ℝ) * Λ p.2 := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp1 : p.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1
    have hmu : |(μ p.1 : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hzeta : (ζ p.1 : ℝ) = 1 := by simp [hp1]
    rw [hzeta, one_mul]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hmu
  have h3 : ∑ p ∈ i.divisorsAntidiagonal, (ζ p.1 : ℝ) * Λ p.2 = Real.log (i : ℝ) := by
    have hmul : ((ζ : ArithmeticFunction ℝ) * Λ) i =
        ∑ p ∈ i.divisorsAntidiagonal, (ζ p.1 : ℝ) * Λ p.2 := by
      rw [ArithmeticFunction.mul_apply]
      rfl
    rw [← hmul, ArithmeticFunction.zeta_mul_vonMangoldt, ArithmeticFunction.log_apply]
  exact h1.trans (h2.trans_eq h3)

/-- Complex norm bound $\|(\mu * \Lambda)(i)\| \le \log i$ for $i \ge 0$. -/
theorem norm_muLambdaC_le_log (i : ℕ) : ‖muLambdaC i‖ ≤ Real.log (i : ℝ) := by
  rw [muLambdaC_def, Complex.norm_real, Real.norm_eq_abs]
  exact abs_muLambda_le_log i

/-- Subpolynomial bound $\|(\mu * \Lambda)(i)\| \le i^\varepsilon / \varepsilon$ for $i \ge 0$ and
$\varepsilon > 0$. -/
theorem norm_muLambdaC_le_rpow_div (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ‖muLambdaC i‖ ≤ (i : ℝ) ^ ε / ε :=
  (norm_muLambdaC_le_log i).trans (Real.log_natCast_le_rpow_div i hε)

/-- Divisor-sum Möbius inversion identity $\sum_{d \mid n} (\mu * \Lambda)(d) = \Lambda(n)$ for
all $n \in \mathbb{N}$ (combining $(\Lambda * 1)(n) = \log n$ and $\mu * \log = \Lambda$). -/
theorem sum_divisors_muLambda (n : ℕ) : ∑ d ∈ n.divisors, muLambda d = Λ n := by
  have hconv : (((μ : ArithmeticFunction ℝ) * Λ) * (ζ : ArithmeticFunction ℝ)) n = Λ n := by
    rw [mul_assoc, ArithmeticFunction.mul_apply]
    have hlog : ((μ : ArithmeticFunction ℝ) * (Λ * (ζ : ArithmeticFunction ℝ))) n =
        ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) * Λ) n := by
      rw [mul_assoc, mul_comm Λ (ζ : ArithmeticFunction ℝ), ← mul_assoc]
    rw [← ArithmeticFunction.mul_apply, hlog, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hconv
  exact hconv

/-! ### Renormalized FD-Lift (`thm:renormalized-muLambda`) -/

/-- The renormalized Fejér--Dirichlet lift for the adapter weights $\mu * \Lambda$:
$\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(z) =
\sum_{i=1}^{\infty} (\mu * \Lambda)(i)\,\bigl(\phi_i(z) - \phi_\infty(z)\bigr)$. -/
@[expose] noncomputable def renormalizedMuLambdaLift (z : ℂ) : ℂ :=
  ∑' i : ℕ, if i = 0 then 0 else muLambdaC i * (fejerTerm z i - fejerInf z)

/-- Definitional unfolding of `renormalizedMuLambdaLift`. -/
theorem renormalizedMuLambdaLift_def (z : ℂ) :
    renormalizedMuLambdaLift z =
      ∑' i : ℕ, if i = 0 then 0 else muLambdaC i * (fejerTerm z i - fejerInf z) := rfl

/-- Equivalent `tsum` over all `i : ℕ` using `muLambdaC 0 = 0`. -/
theorem renormalizedMuLambdaLift_eq_tsum (z : ℂ) :
    renormalizedMuLambdaLift z =
      ∑' i : ℕ, muLambdaC i * (fejerTerm z i - fejerInf z) := by
  rw [renormalizedMuLambdaLift_def]
  refine tsum_congr fun i ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [hi]

private noncomputable def renormalizedMajorantConst (R : ℝ) : ℝ :=
  2 * (Real.cosh (2 * π * R) * (Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2)

private lemma renormalizedMajorantConst_nonneg {R : ℝ} (_hR : 0 ≤ R) :
    0 ≤ renormalizedMajorantConst R := by
  dsimp [renormalizedMajorantConst]
  positivity

private lemma norm_renormalizedMuLambdaTerm_le {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
    (i : ℕ) :
    ‖if i = 0 then 0 else muLambdaC i * (fejerTerm z i - fejerInf z)‖ ≤
      renormalizedMajorantConst R * ((i : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [↓reduceIte, norm_zero]
    exact mul_nonneg (renormalizedMajorantConst_nonneg hR) (by positivity)
  · have hi0 : i ≠ 0 := by omega
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
    rw [ite_eq_right hi0, norm_mul]
    have hlog : ‖muLambdaC i‖ ≤ 2 * (i : ℝ) ^ (1 / 2 : ℝ) := by
      have h := norm_muLambdaC_le_rpow_div i (ε := 1 / 2) (by norm_num)
      linarith
    have hker := norm_fejerTerm_sub_fejerInf_le hR hz hi
    have hrpow : (i : ℝ) ^ (1 / 2 : ℝ) / (i : ℝ) ^ 2 = ((i : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast (i : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_sub hi_pos,
        ← Real.rpow_neg hi_pos.le]
      congr 1
      norm_num
    calc ‖muLambdaC i‖ * ‖fejerTerm z i - fejerInf z‖
      _ ≤ (2 * (i : ℝ) ^ (1 / 2 : ℝ)) *
            ((Real.cosh (2 * π * R) * (Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2) / (i : ℝ) ^ 2) :=
          mul_le_mul hlog hker (norm_nonneg _) (by positivity)
      _ = renormalizedMajorantConst R * ((i : ℝ) ^ (1 / 2 : ℝ) / (i : ℝ) ^ 2) := by
          dsimp [renormalizedMajorantConst]; ring
      _ = renormalizedMajorantConst R * ((i : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hrpow]

/-- Uniform Weierstrass $M$-test majorant on `‖z‖ ≤ R` for the renormalized series
(`thm:renormalized-muLambda`). -/
theorem summable_norm_renormalizedMuLambdaTerm_ball {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (i : ℕ) (z : ℂ), ‖z‖ ≤ R →
      ‖if i = 0 then 0 else muLambdaC i * (fejerTerm z i - fejerInf z)‖ ≤ u i := by
  refine ⟨fun i ↦ renormalizedMajorantConst R * ((i : ℝ) ^ (3 / 2 : ℝ))⁻¹, ?_,
    fun i z hz ↦ norm_renormalizedMuLambdaTerm_le hR hz i⟩
  exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _

/-- Locally uniform convergence on every closed ball `Metric.closedBall 0 R`
(`thm:renormalized-muLambda`). -/
theorem tendstoUniformlyOn_renormalizedMuLambdaLift {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦
        ∑ i ∈ Finset.range N, if i = 0 then 0 else muLambdaC i * (fejerTerm z i - fejerInf z))
      renormalizedMuLambdaLift atTop (Metric.closedBall 0 R) := by
  obtain ⟨u, hu, hle⟩ := summable_norm_renormalizedMuLambdaTerm_ball hR
  exact tendstoUniformlyOn_tsum_nat hu fun i z hz ↦
    hle i z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)

/-- Pointwise absolute summability of the renormalized series at every $z \in \mathbb{C}$. -/
theorem summable_norm_renormalizedMuLambdaTerm (z : ℂ) :
    Summable (fun i : ℕ ↦
      ‖if i = 0 then 0 else muLambdaC i * (fejerTerm z i - fejerInf z)‖) := by
  obtain ⟨u, hu, hle⟩ := summable_norm_renormalizedMuLambdaTerm_ball (R := ‖z‖) (norm_nonneg z)
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ hle i z le_rfl

/-- Pointwise summability of the renormalized series at every $z \in \mathbb{C}$. -/
theorem summable_renormalizedMuLambdaTerm (z : ℂ) :
    Summable (fun i : ℕ ↦ if i = 0 then 0 else muLambdaC i * (fejerTerm z i - fejerInf z)) :=
  (summable_norm_renormalizedMuLambdaTerm z).of_norm

/-- Entireness of $\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}$ on $\mathbb{C}$
(`thm:renormalized-muLambda`). -/
theorem differentiable_renormalizedMuLambdaLift :
    Differentiable ℂ renormalizedMuLambdaLift := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨u, hu, hle⟩ := summable_norm_renormalizedMuLambdaTerm_ball hR
  let U : Set ℂ := Metric.ball 0 R
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    simp only [U, Metric.mem_ball, dist_zero_right, R]
    linarith
  have hdiff_on : DifferentiableOn ℂ renormalizedMuLambdaLift U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun i w _ ↦ ?_) hU_open
      (fun i w hw ↦ ?_)
    · by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact differentiableWithinAt_const (0 : ℂ)
      · simp only [hi, ↓reduceIte]
        exact (((differentiable_const (muLambdaC i)).mul
          ((differentiable_fejerTerm i).sub differentiable_fejerInf)) w).differentiableWithinAt
    · rw [Metric.mem_ball, dist_zero_right] at hw
      exact hle i w hw.le
  exact hdiff_on.differentiableAt (hU_open.mem_nhds hzU)

/-- Vanishing at zero: $\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(0) = 0$. -/
@[simp] theorem renormalizedMuLambdaLift_zero : renormalizedMuLambdaLift 0 = 0 := by
  rw [renormalizedMuLambdaLift_def]
  have h0 : ∀ i : ℕ,
      (if i = 0 then (0 : ℂ) else muLambdaC i * (fejerTerm 0 i - fejerInf 0)) = 0 := fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [hi.ne', fejerTerm_zero_left hi, fejerInf_zero]
  simp only [h0, tsum_zero]

/-- Local integer anchor for nonzero integers $n \in \mathbb{Z} \setminus \{0\}$:
$\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(n) = \Lambda(|n|)$. -/
theorem renormalizedMuLambdaLift_intCast_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    renormalizedMuLambdaLift (n : ℂ) = (Λ n.natAbs : ℂ) := by
  rw [renormalizedMuLambdaLift_def]
  have hcongr : (fun i : ℕ ↦
        if i = 0 then (0 : ℂ) else muLambdaC i * (fejerTerm (n : ℂ) i - fejerInf (n : ℂ))) =
      fun i : ℕ ↦ if i ∈ n.natAbs.divisors then muLambdaC i else 0 := by
    ext i
    rw [fejerInf_intCast hn, sub_zero, fejerTerm_intCast]
    by_cases hi : i ∈ n.natAbs.divisors
    · rw [Nat.mem_divisors] at hi
      have hdvd : (i : ℤ) ∣ n := Int.natCast_dvd.mpr hi.1
      have hi0 : i ≠ 0 := by
        rintro rfl
        simp only [zero_dvd_iff] at hi
        exact hn (Int.natAbs_eq_zero.mp hi.1)
      simp [hi0, hdvd, Nat.mem_divisors.mpr hi]
    · have hnot : ¬ (i ≠ 0 ∧ (i : ℤ) ∣ n) := fun ⟨hi0, hdvd⟩ ↦ hi (Nat.mem_divisors.mpr
        ⟨Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hn⟩)
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [hi]
      · have hndvd : ¬ (i : ℤ) ∣ n := fun h ↦ hnot ⟨hi0, h⟩
        simp [hi0, hndvd, hi]
  rw [hcongr, tsum_eq_sum (s := n.natAbs.divisors) (fun i hi ↦ by simp [hi])]
  have hsum : ∑ i ∈ n.natAbs.divisors, (if i ∈ n.natAbs.divisors then muLambdaC i else 0) =
      ∑ i ∈ n.natAbs.divisors, muLambdaC i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  rw [hsum]
  simp only [muLambdaC_def, ← Complex.ofReal_sum, sum_divisors_muLambda]

/-- Local integer interpolation (`thm:renormalized-muLambda`):
$\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(n) = \Lambda(n)$ for every integer $n \ge 1$. -/
theorem renormalizedMuLambdaLift_natCast {n : ℕ} (hn : 1 ≤ n) :
    renormalizedMuLambdaLift (n : ℂ) = (Λ n : ℂ) := by
  have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  simpa [Int.natAbs_natCast] using renormalizedMuLambdaLift_intCast_of_ne_zero hn0

/-! ### Spectral Adapter Identities ($\Re s > 1$) -/

/-- Absolute convergence of the Dirichlet series $L(\mu * \Lambda, s)$ on $\Re s > 1$. -/
theorem LSeriesSummable_muLambdaC {s : ℂ} (hs : 1 < s.re) : LSeriesSummable muLambdaC s := by
  let eps : ℝ := (s.re - 1) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  have hp : 1 < s.re - eps := by dsimp [eps]; linarith
  have hmaj : Summable (fun n : ℕ ↦ eps⁻¹ * ((n : ℝ) ^ (s.re - eps))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp).mul_left eps⁻¹
  rw [LSeriesSummable, ← summable_norm_iff]
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [LSeries.term_zero, norm_zero]
    positivity
  · have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [LSeries.norm_term_eq, ite_eq_right hn0]
    have hbd := norm_muLambdaC_le_rpow_div n heps
    have hrpow : (n : ℝ) ^ eps / (n : ℝ) ^ s.re = ((n : ℝ) ^ (s.re - eps))⁻¹ := by
      rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1
      ring
    calc ‖muLambdaC n‖ / (n : ℝ) ^ s.re
      _ ≤ ((n : ℝ) ^ eps / eps) / (n : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right hbd (Real.rpow_nonneg hn_pos.le _)
      _ = eps⁻¹ * ((n : ℝ) ^ eps / (n : ℝ) ^ s.re) := by ring
      _ = eps⁻¹ * ((n : ℝ) ^ (s.re - eps))⁻¹ := by rw [hrpow]

/-- Spectral identity for the adapter weights on $\Re s > 1$:
$L(\mu * \Lambda, s) = -\frac{\zeta'(s)}{\zeta(s)^2}$. -/
theorem LSeries_muLambdaC_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries muLambdaC s = -logDeriv riemannZeta s / riemannZeta s := by
  have hmu := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hlam := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  rw [muLambdaC_eq_convolution_fun, LSeries_convolution' hmu hlam]
  have hzeta_mu : riemannZeta s * L ↗μ s = 1 := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hmu_eq : L ↗μ s = (riemannZeta s)⁻¹ := eq_inv_of_mul_eq_one_right hzeta_mu
  have hlam_eq : L ↗Λ s = -logDeriv riemannZeta s := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply, neg_div]
  rw [hmu_eq, hlam_eq]
  ring

/-- Product form of the adapter mechanism on $\Re s > 1$:
$L(\mu * \Lambda, s) \, \zeta(s) = -\zeta'(s)/\zeta(s)$. -/
theorem LSeries_muLambdaC_mul_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries muLambdaC s * riemannZeta s = -logDeriv riemannZeta s := by
  rw [LSeries_muLambdaC_eq hs, div_mul_cancel₀ _ (riemannZeta_ne_zero_of_one_lt_re hs)]

/-- Absolute convergence of the $L$-series of $\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(n)$
on $\Re s > 1$. -/
theorem LSeriesSummable_renormalizedMuLambdaLift {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ renormalizedMuLambdaLift (n : ℂ)) s := by
  refine (LSeriesSummable_congr (s := s) (fun {n} hn ↦ ?_)).mpr
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  exact renormalizedMuLambdaLift_natCast (Nat.pos_of_ne_zero hn)

/-- Spectral identity of the renormalized adapter lift on $\Re s > 1$:
$\sum_{n \ge 1} \mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(n)\,n^{-s} = -\zeta'(s)/\zeta(s)$. -/
theorem LSeries_renormalizedMuLambdaLift {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ renormalizedMuLambdaLift (n : ℂ)) s = -logDeriv riemannZeta s := by
  have hcongr : LSeries (fun n : ℕ ↦ renormalizedMuLambdaLift (n : ℂ)) s = L ↗Λ s :=
    LSeries_congr (fun {n} hn ↦ renormalizedMuLambdaLift_natCast (Nat.pos_of_ne_zero hn)) s
  rw [hcongr, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_apply, neg_div]

/-- $\zeta$-factorization identity on $\Re s > 1$:
$\sum_{n \ge 1} \mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}(n)\,n^{-s} =
\zeta(s)\,L(\mu * \Lambda, s)$. -/
theorem LSeries_renormalizedMuLambdaLift_eq_riemannZeta_mul {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ renormalizedMuLambdaLift (n : ℂ)) s =
      riemannZeta s * LSeries muLambdaC s := by
  rw [LSeries_renormalizedMuLambdaLift hs, mul_comm, LSeries_muLambdaC_mul_riemannZeta hs]

/-! ### Abel Regularization $\mathcal{T}^{(\mathrm{Ab})}_{(\mu*\Lambda)}(z; r)$ -/

/-- The Abel-regularized lift
$\mathcal{T}^{(\mathrm{Ab})}_{(\mu*\Lambda)}(z; r) =
\sum_{i=1}^{\infty} (\mu * \Lambda)(i)\,\phi_i(z)\,r^i$. -/
@[expose] noncomputable def abelMuLambdaLift (r : ℝ) (z : ℂ) : ℂ :=
  ∑' i : ℕ, if i = 0 then 0 else muLambdaC i * fejerTerm z i * (r : ℂ) ^ i

/-- Definitional unfolding of `abelMuLambdaLift`. -/
theorem abelMuLambdaLift_def (r : ℝ) (z : ℂ) :
    abelMuLambdaLift r z =
      ∑' i : ℕ, if i = 0 then 0 else muLambdaC i * fejerTerm z i * (r : ℂ) ^ i := rfl

private lemma summable_abel_majorant (C : ℝ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun i : ℕ ↦ C * ((i : ℝ) ^ 1 * |r| ^ i)) := by
  have hnorm : ‖|r|‖ < 1 := by simpa using hr
  exact (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left C

private lemma norm_abelTerm_le {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (r : ℝ) (i : ℕ) :
    ‖if i = 0 then 0 else muLambdaC i * fejerTerm z i * (r : ℂ) ^ i‖ ≤
      Real.cosh (2 * π * R) * ((i : ℝ) ^ 1 * |r| ^ i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [↓reduceIte, norm_zero]
    positivity
  · have hi0 : i ≠ 0 := by omega
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
    simp only [hi0, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hmu : ‖muLambdaC i‖ ≤ (i : ℝ) ^ 1 := by
      have hlog := norm_muLambdaC_le_log i
      have hlin := Real.log_le_sub_one_of_pos hi_pos
      simp only [pow_one]
      linarith
    have hker : ‖fejerTerm z i‖ ≤ Real.cosh (2 * π * R) := by
      refine (norm_fejerTerm_le z i).trans ?_
      have him : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)),
        abs_of_nonneg (mul_nonneg (by positivity) hR)]
      exact mul_le_mul_of_nonneg_left him (by positivity)
    calc ‖muLambdaC i‖ * ‖fejerTerm z i‖ * |r| ^ i
      _ ≤ (i : ℝ) ^ 1 * Real.cosh (2 * π * R) * |r| ^ i := by gcongr
      _ = Real.cosh (2 * π * R) * ((i : ℝ) ^ 1 * |r| ^ i) := by ring

/-- Termwise absolute summability of `abelMuLambdaLift r z` for $|r| < 1$. -/
theorem summable_abelMuLambdaTerm {r : ℝ} (hr : |r| < 1) (z : ℂ) :
    Summable (fun i : ℕ ↦ if i = 0 then 0 else muLambdaC i * fejerTerm z i * (r : ℂ) ^ i) := by
  refine (summable_abel_majorant (Real.cosh (2 * π * ‖z‖)) hr).of_norm_bounded fun i ↦ ?_
  exact norm_abelTerm_le (norm_nonneg z) le_rfl r i

/-- Entireness of $\mathcal{T}^{(\mathrm{Ab})}_{(\mu*\Lambda)}(\cdot; r)$ for each fixed
$|r| < 1$. -/
theorem differentiable_abelMuLambdaLift {r : ℝ} (hr : |r| < 1) :
    Differentiable ℂ (abelMuLambdaLift r) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let U : Set ℂ := Metric.ball 0 R
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    simp only [U, Metric.mem_ball, dist_zero_right, R]
    linarith
  have hu := summable_abel_majorant (Real.cosh (2 * π * R)) hr
  have hdiff_on : DifferentiableOn ℂ (abelMuLambdaLift r) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun i w _ ↦ ?_) hU_open
      (fun i w hw ↦ ?_)
    · by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact differentiableWithinAt_const (0 : ℂ)
      · simp only [hi, ↓reduceIte]
        exact ((((differentiable_const (muLambdaC i)).mul
          (differentiable_fejerTerm i)).mul_const ((r : ℂ) ^ i)) w).differentiableWithinAt
    · rw [Metric.mem_ball, dist_zero_right] at hw
      exact norm_abelTerm_le hR hw.le r i
  exact hdiff_on.differentiableAt (hU_open.mem_nhds hzU)

/-- Renormalized splitting of the Abel sum for $|r| < 1$:
$\mathcal{T}^{(\mathrm{Ab})}_{(\mu*\Lambda)}(z; r) =
\sum_{i=1}^{\infty} (\mu*\Lambda)(i)(\phi_i(z) - \phi_\infty(z)) r^i +
\phi_\infty(z) \sum_{i=1}^{\infty} (\mu*\Lambda)(i) r^i$. -/
theorem abelMuLambdaLift_eq_renormalized_add {r : ℝ} (hr : |r| < 1) (z : ℂ) :
    abelMuLambdaLift r z =
      (∑' i : ℕ, if i = 0 then 0 else muLambdaC i * (fejerTerm z i - fejerInf z) * (r : ℂ) ^ i) +
        fejerInf z * ∑' i : ℕ, if i = 0 then 0 else muLambdaC i * (r : ℂ) ^ i := by
  have h_scalar : Summable (fun i : ℕ ↦ if i = 0 then (0 : ℂ) else muLambdaC i * (r : ℂ) ^ i) := by
    refine (summable_abel_majorant 1 hr).of_norm_bounded fun i ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have hi0 : i ≠ 0 := by omega
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
      simp only [hi0, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        one_mul, pow_one]
      have hmu : ‖muLambdaC i‖ ≤ (i : ℝ) := by
        have hlog := norm_muLambdaC_le_log i
        have hlin := Real.log_le_sub_one_of_pos hi_pos
        linarith
      exact mul_le_mul_of_nonneg_right hmu (pow_nonneg (abs_nonneg r) i)
  have h_inf : Summable (fun i : ℕ ↦
      fejerInf z * (if i = 0 then (0 : ℂ) else muLambdaC i * (r : ℂ) ^ i)) :=
    h_scalar.mul_left _
  have h_ab := summable_abelMuLambdaTerm hr z
  have h_ren : Summable (fun i : ℕ ↦
      if i = 0 then (0 : ℂ) else muLambdaC i * (fejerTerm z i - fejerInf z) * (r : ℂ) ^ i) := by
    refine (h_ab.sub h_inf).congr fun i ↦ ?_
    by_cases hi : i = 0 <;> simp [hi]
    ring
  rw [abelMuLambdaLift_def, ← tsum_mul_left, ← h_ren.tsum_add h_inf]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i = 0 <;> simp [hi]
  ring

/-- Finite divisor-sum evaluation of `abelMuLambdaLift` at integer $n \ge 1$ for any
$r \in \mathbb{R}$. -/
theorem abelMuLambdaLift_natCast (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    abelMuLambdaLift r (n : ℂ) = ∑ d ∈ n.divisors, muLambdaC d * (r : ℂ) ^ d := by
  rw [abelMuLambdaLift_def]
  have hn0 : n ≠ 0 := by omega
  have hcongr : (fun i : ℕ ↦
        if i = 0 then (0 : ℂ) else muLambdaC i * fejerTerm (n : ℂ) i * (r : ℂ) ^ i) =
      fun i : ℕ ↦ if i ∈ n.divisors then muLambdaC i * (r : ℂ) ^ i else 0 := by
    ext i
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      simp only [hi0, ↓reduceIte, fejerTerm_natCast n hi1]
      by_cases hdvd : i ∣ n
      · have hmem : i ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd, hn0⟩
        simp [hdvd, hmem]
      · have hnot : i ∉ n.divisors := fun h ↦ hdvd (Nat.dvd_of_mem_divisors h)
        simp [hdvd, hnot]
  rw [hcongr, tsum_eq_sum (s := n.divisors) (fun i hi ↦ by simp [hi])]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- Abel stabilization at integers $n \ge 1$:
$\lim_{r \to 1^-} \mathcal{T}^{(\mathrm{Ab})}_{(\mu*\Lambda)}(n; r) = \Lambda(n)$. -/
theorem tendsto_abelMuLambdaLift_natCast {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r : ℝ ↦ abelMuLambdaLift r (n : ℂ)) (𝓝[<] 1) (𝓝 (Λ n : ℂ)) := by
  have hfn : (fun r : ℝ ↦ abelMuLambdaLift r (n : ℂ)) =
      fun r : ℝ ↦ ∑ d ∈ n.divisors, muLambdaC d * (r : ℂ) ^ d :=
    funext fun r ↦ abelMuLambdaLift_natCast r hn
  rw [hfn]
  have hcont : Continuous (fun r : ℝ ↦ ∑ d ∈ n.divisors, muLambdaC d * (r : ℂ) ^ d) := by
    fun_prop
  have hlim : ∑ d ∈ n.divisors, muLambdaC d * ((1 : ℝ) : ℂ) ^ d = (Λ n : ℂ) := by
    simp [muLambdaC_def, ← Complex.ofReal_sum, sum_divisors_muLambda]
  rw [← hlim]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Perron Bridge, Explicit Formula (`prop:adapter-explicit`), and RH Corollary -/

/-- Perron integral limit of the renormalized adapter lift at integer endpoints $N \ge 1$
(`1 < c`), recovering Chebyshev's $\psi$ with the symmetric half-weight $\Lambda(N)/2$. -/
theorem tendsto_truncatedPerron_renormalizedMuLambdaLift_natCast {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, LSeries (fun n ↦ renormalizedMuLambdaLift (n : ℂ)) ((c : ℂ) + t * I) *
          TauCeti.perronIntegrand N c t) atTop
      (𝓝 ((∑ n ∈ Finset.Ico 1 N, (Λ n : ℂ)) + (Λ N : ℂ) / 2)) := by
  have hc_pos : 0 < c := by linarith
  have hc_re : 1 < (c : ℂ).re := by simpa using hc
  have hsum := LSeriesSummable_renormalizedMuLambdaLift hc_re
  have hper := TauCeti.tendsto_truncatedPerron_LSeries_natCast hN hc_pos hsum
  have hlim : (∑ n ∈ Finset.Ico 1 N, renormalizedMuLambdaLift (n : ℂ)) +
        renormalizedMuLambdaLift (N : ℂ) / 2 =
      (∑ n ∈ Finset.Ico 1 N, (Λ n : ℂ)) + (Λ N : ℂ) / 2 := by
    rw [renormalizedMuLambdaLift_natCast hN]
    refine congrArg (· + (Λ N : ℂ) / 2) (Finset.sum_congr rfl fun n hn ↦ ?_)
    exact renormalizedMuLambdaLift_natCast (Finset.mem_Ico.mp hn).1
  rwa [hlim] at hper

/-- Symmetric Perron integral limit written directly with $-\zeta'(s)/\zeta(s)$ at integers
$N \ge 1$ (`1 < c`). -/
theorem tendsto_truncatedPerron_neg_logDeriv_natCast {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, (-logDeriv riemannZeta ((c : ℂ) + t * I)) *
          TauCeti.perronIntegrand N c t) atTop
      (𝓝 ((∑ n ∈ Finset.Ico 1 N, (Λ n : ℂ)) + (Λ N : ℂ) / 2)) := by
  refine (tendsto_truncatedPerron_renormalizedMuLambdaLift_natCast hN hc).congr fun T ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc
  rw [LSeries_renormalizedMuLambdaLift hre]

/-- Perron integral limit of the renormalized adapter lift at non-integer $x > 0$ (`1 < c`),
recovering $\psi(x)$ without half-weights. -/
theorem tendsto_truncatedPerron_renormalizedMuLambdaLift_of_not_nat {x c : ℝ} (hx : 0 < x)
    (hx_nat : ∀ n : ℕ, x ≠ (n : ℝ)) (hc : 1 < c) :
    Tendsto (fun T : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, LSeries (fun n ↦ renormalizedMuLambdaLift (n : ℂ)) ((c : ℂ) + t * I) *
          TauCeti.perronIntegrand x c t) atTop
      (𝓝 (Chebyshev.psi x : ℂ)) := by
  have hc_pos : 0 < c := by linarith
  have hc_re : 1 < (c : ℂ).re := by simpa using hc
  have hsum := LSeriesSummable_renormalizedMuLambdaLift hc_re
  have hper := TauCeti.tendsto_truncatedPerron_LSeries
    (f := fun n ↦ renormalizedMuLambdaLift (n : ℂ)) hx hc_pos hsum
  have hoff : ∀ n : ℕ, renormalizedMuLambdaLift (n : ℂ) ≠ 0 → x ≠ (n : ℝ) := fun n _ ↦ hx_nat n
  rw [TauCeti.tsum_mul_perronStep_div _ hoff] at hper
  have hset : Finset.Ico 1 ⌈x⌉₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc, Nat.lt_ceil, Nat.le_floor_iff hx.le]
    constructor
    · rintro ⟨hn1, hlt⟩
      exact ⟨hn1, hlt.le⟩
    · rintro ⟨hn0, hle⟩
      exact ⟨hn0, lt_of_le_of_ne hle (hx_nat n).symm⟩
  have hlim : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, renormalizedMuLambdaLift (n : ℂ) =
      (Chebyshev.psi x : ℂ) := by
    rw [hset, Chebyshev.psi, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    exact renormalizedMuLambdaLift_natCast (Finset.mem_Ioc.mp hn).1
  rwa [hlim] at hper

/-- Adapter truncated explicit formula (`prop:adapter-explicit`, truncated Perron contour form):
at every half-integer $x = m + 1/2$ ($m \ge 2$, $m \ge T + 1$), the Perron integral of
$L(\mathcal{T}^{(\mathrm{ren})}_{\mu*\Lambda}, c + it)$ at $c = 1 + 1 / \log x$ converges to
$\psi(x)$, and $\psi(x)$ satisfies the truncated explicit formula over nontrivial zeros in
`RiemannZeta.zetaZerosInBox 0 T'`. -/
theorem exists_psi_truncated_explicit_formula_via_adapter :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        ∀ m : ℕ, 2 ≤ m → T + 1 ≤ (m : ℝ) →
          let x : ℝ := (m : ℝ) + 1 / 2
          let c : ℝ := 1 + 1 / Real.log x
          Tendsto (fun U : ℝ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
              ∫ t in -U..U, LSeries (fun n ↦ renormalizedMuLambdaLift (n : ℂ)) ((c : ℂ) + t * I) *
                TauCeti.perronIntegrand x c t) atTop (𝓝 (Chebyshev.psi x : ℂ)) ∧
            ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
              ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
                (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
              C * (x * (Real.log x) ^ 2 / T + Real.log x) := by
  obtain ⟨C, hC, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨T', hT'lo, hT'hi, hform⟩ := hexp T hT
  refine ⟨T', hT'lo, hT'hi, fun m hm hmT ↦ ?_⟩
  let x : ℝ := (m : ℝ) + 1 / 2
  have hx2 : 2 ≤ x := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [x]
    linarith
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : 1 < 1 + 1 / Real.log x := by linarith [div_pos one_pos hlog_pos]
  have hx_nat : ∀ n : ℕ, x ≠ (n : ℝ) := by
    intro n hEq
    have h1 : (m : ℝ) < x := by dsimp [x]; linarith
    have h2 : x < ((m + 1 : ℕ) : ℝ) := by dsimp [x]; push_cast; linarith
    rw [hEq] at h1 h2
    have h1' : m < n := Nat.cast_lt.mp h1
    have h2' : n < m + 1 := Nat.cast_lt.mp h2
    omega
  exact ⟨tendsto_truncatedPerron_renormalizedMuLambdaLift_of_not_nat hx_pos hx_nat hc,
    hform m hm hmT⟩

/-- Corollary (`Corollary (RH)` of Section 3.4 Track 1): under the Riemann Hypothesis,
$|\psi(x) - x| \le C\,x^{1/2}(\log x)^2$ for all $x \ge 2$. -/
theorem abs_psi_sub_self_le_of_riemannHypothesis :
    ∃ C : ℝ, 0 < C ∧ (_root_.RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2) := by
  obtain ⟨C₀, hC₀, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_of_riemannHypothesis
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ + 2 / Real.log 2, by positivity, fun hRH x hx2 ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hth := htheta hRH x hx2
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  rw [Real.sqrt_eq_rpow] at hdiff
  have hlog_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlog_le : Real.log x ≤ (1 / Real.log 2) * (Real.log x) ^ 2 := by
    have h1 : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    have hlog_nn : 0 ≤ Real.log x := hlog2.le.trans hlog_ge
    calc Real.log x = Real.log x * 1 := (mul_one _).symm
      _ ≤ Real.log x * (Real.log x / Real.log 2) := by gcongr
      _ = (1 / Real.log 2) * (Real.log x) ^ 2 := by ring
  have hdiff2 : |Chebyshev.psi x - Chebyshev.theta x| ≤
      (2 / Real.log 2) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
    have hx_half_nn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc |Chebyshev.psi x - Chebyshev.theta x|
      _ ≤ 2 * x ^ (1 / 2 : ℝ) * Real.log x := hdiff
      _ ≤ 2 * x ^ (1 / 2 : ℝ) * ((1 / Real.log 2) * (Real.log x) ^ 2) := by gcongr
      _ = (2 / Real.log 2) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by ring
  have htri : |Chebyshev.psi x - x| ≤
      |Chebyshev.psi x - Chebyshev.theta x| + |Chebyshev.theta x - x| := by
    rw [show Chebyshev.psi x - x = (Chebyshev.psi x - Chebyshev.theta x) + (Chebyshev.theta x - x)
      by ring]
    exact abs_add_le _ _
  linarith

/-- Unconditional Corollary 3.10 (`Corollary (RH)` of Section 3.4 Track 1,
`fejer_kernel_lift.tex:554-559`): $|\psi(x) - x| \le C\,x^{1/2}(\log x)^2$ for all $x \ge 2$,
discharging `_root_.RiemannHypothesis` in `abs_psi_sub_self_le_of_riemannHypothesis` via the
registered `RH` megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (formally proved in
Lean 4 by Levent Alpöge, Nov 20, 2026). -/
theorem abs_psi_sub_self_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, h⟩ := abs_psi_sub_self_le_of_riemannHypothesis
  exact ⟨C, hC, h PaperLib.RiemannZeta.re_eq_half_of_eq_zero⟩

end Papers.arxiv_2509_12297
