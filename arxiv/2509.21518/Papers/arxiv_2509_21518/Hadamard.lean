module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "Some series equivalent to
   the extended Riemann hypothesis for Dedekind zeta functions", arXiv:2509.21518 (v3),
   https://arxiv.org/abs/2509.21518. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HadamardFactorization.LogDeriv
public import Papers.arxiv_2509_21518.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Hadamard Factorization and Logarithmic Derivatives of $\mathscr{X}_K$

This module establishes the genus-`1` Hadamard factorization of $\mathscr{X}_K$ and its locally
uniform convergence on $\mathbb{C}$ (Eq. `\eqref{XiProduct}` of `arXiv:2509.21518v3`), its
logarithmic-derivative expansions away from zeros, and the closed-form evaluation of
$\mathscr{X}_K''(\frac{1}{2}) / \mathscr{X}_K(\frac{1}{2})$ as an absolutely convergent real series
over the nontrivial zeros $\rho_K \neq \frac{1}{2}$ (counted with multiplicity).

## Main declarations

* `Papers.arxiv_2509_21518.scrX_hadamard_factorization`: Hadamard product representation
  $\mathscr{X}_K(s) = \mathscr{X}_K(0) e^{B s}
  \prod_{\rho_K \neq 1/2} (1 - s / \rho_K) e^{s/\rho_K}$ (Eq. `\eqref{XiProduct}`).
* `Papers.arxiv_2509_21518.scrX_hadamard_hasProdLocallyUniformlyOn`: locally uniform convergence
  of the genus-`1` Hadamard canonical product of $\mathscr{X}_K$ on $\mathbb{C}$ (`Set.univ`,
  and hence on $\{s \in \mathbb{C} \mid \mathscr{X}_K(s) \neq 0\}$).
* `Papers.arxiv_2509_21518.summable_scrX_inv_norm_sq`: absolute convergence of
  $\sum_{\rho_K \neq 1/2} m(\rho_K) \|\rho_K\|^{-2}$.
* `Papers.arxiv_2509_21518.summable_scrX_inv_half_sub_sq`: absolute convergence of
  $\sum_{\rho_K \neq 1/2} m(\rho_K) |\frac{1}{2} - \rho_K|^{-2}$.
* `Papers.arxiv_2509_21518.exists_hasSum_logDeriv_scrX`: partial-fraction expansion of
  $\mathscr{X}_K'(s) / \mathscr{X}_K(s)$ away from zeros.
* `Papers.arxiv_2509_21518.exists_tendstoLocallyUniformlyOn_logDeriv_scrX`: locally uniform
  convergence of the partial-fraction series of $\mathscr{X}_K'(s) / \mathscr{X}_K(s)$ on
  $\{s \in \mathbb{C} \mid \mathscr{X}_K(s) \neq 0\}$.
* `Papers.arxiv_2509_21518.hasSum_deriv_logDeriv_scrX`: second logarithmic derivative
  $(\mathscr{X}_K' / \mathscr{X}_K)'(s) = -\sum_{\rho_K \neq 1/2} m(\rho_K) / (s - \rho_K)^2$.
* `Papers.arxiv_2509_21518.tendstoLocallyUniformlyOn_deriv_logDeriv_scrX`: locally uniform
  convergence of $-\sum_{\rho_K \neq 1/2} m(\rho_K) / (s - \rho_K)^2$ to
  $(\mathscr{X}_K' / \mathscr{X}_K)'$ on $\{s \in \mathbb{C} \mid \mathscr{X}_K(s) \neq 0\}$.
* `Papers.arxiv_2509_21518.deriv_logDeriv_scrX_eq`: quotient-rule expansion
  $(\mathscr{X}_K''(s)\mathscr{X}_K(s) - \mathscr{X}_K'(s)^2) / \mathscr{X}_K(s)^2 =
  -\sum_{\rho_K \neq 1/2} m(\rho_K) / (s - \rho_K)^2$ away from zeros.
* `Papers.arxiv_2509_21518.deriv_logDeriv_scrX_half`: specialization of
  $(\mathscr{X}_K' / \mathscr{X}_K)'(\frac{1}{2})$ using $\mathscr{X}_K'(\frac{1}{2}) = 0$.
* `Papers.arxiv_2509_21518.deriv_deriv_scrX_half_div_eq_neg_tsum`: evaluation at $s = 1/2$ using
  $\mathscr{X}_K'(1/2) = 0$.
* `Papers.arxiv_2509_21518.deriv_deriv_scrX_half_div_re_eq_tsum`: key real-part identity
  expressing $\mathscr{X}_K''(\frac{1}{2}) / \mathscr{X}_K(\frac{1}{2})$ in terms of
  $|\frac{1}{2} - \rho_K|^2 - (1 - 2\mathrm{Re}\,\rho_K)^2 / 2$.
* `Papers.arxiv_2509_21518.summable_scrX_off_critical_error`: summability of the non-negative
  off-critical-line error terms
  $m(\rho_K) (1 - 2\mathrm{Re}\,\rho_K)^2 / (2 |\frac{1}{2} - \rho_K|^4)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.21518v3`, dated
`2025-10-21`):

* Eq. `\eqref{XiProduct}`: `scrX_hadamard_factorization`,
  `scrX_hadamard_hasProdLocallyUniformlyOn`.
* Section 3 logarithmic-derivative calculations: `exists_hasSum_logDeriv_scrX`,
  `exists_tendstoLocallyUniformlyOn_logDeriv_scrX`, `hasSum_deriv_logDeriv_scrX`,
  `tendstoLocallyUniformlyOn_deriv_logDeriv_scrX`, `deriv_logDeriv_scrX_eq`,
  `deriv_logDeriv_scrX_half`, `deriv_deriv_scrX_half_div_eq_neg_tsum`,
  `deriv_deriv_scrX_half_div_re_eq_tsum`.

## Formalization notes

None (`arXiv:2509.21518v3`).
-/

public section

open Complex Filter NumberField Set TauCeti TauCeti.LFunctions
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2509_21518

section Hadamard

variable (K : Type*) [Field K] [NumberField K]

/-- **Hadamard factorization of $\mathscr{X}_K$**: there exists $B \in \mathbb{C}$ such that
for all $s \in \mathbb{C}$,
$\mathscr{X}_K(s) = \mathscr{X}_K(0) e^{B s} \Pi_1(\mathscr{X}_K)(s)$, where
$\Pi_1(\mathscr{X}_K)(s) =
\prod_{\rho_K \neq 1/2} (1 - s / \rho_K)^{m(\rho_K)} e^{m(\rho_K) s / \rho_K}$
runs over the zeros of $\mathscr{X}_K$ (the nontrivial zeros of $\zeta_K$ not equal to $1/2$,
counted with multiplicity). -/
theorem scrX_hadamard_factorization :
    ∃ B : ℂ, ∀ s : ℂ,
      scrX K s = scrX K 0 * Complex.exp (B * s) * canonicalProduct 1 (scrX K) s := by
  obtain ⟨P, hP_deg, hfac⟩ := exists_hadamard_factorization_of_orderLE zero_le_one
    (differentiable_scrX (K := K)) (scrX_ne_zero_fn (K := K)) (orderLE_scrX_one (K := K))
  rw [Nat.floor_one] at hP_deg hfac
  have hm0 : analyticOrderNatAt (scrX K) 0 = 0 := by
    rw [analyticOrderNatAt,
      (differentiable_scrX.analyticAt 0).analyticOrderAt_eq_zero.mpr (scrX_zero_ne_zero (K := K))]
    simp
  have hP0 : Complex.exp (P.eval 0) = scrX K 0 := by
    have h0 := hfac 0
    simpa [hm0] using h0.symm
  have hP_eval (s : ℂ) : P.eval s = P.eval 0 + P.coeff 1 * s := by
    have hPeq : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
      ext n
      rcases n with _ | _ | k
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2)]
    conv_lhs => rw [hPeq]
    conv_rhs => arg 1; rw [hPeq]
    simp
  refine ⟨P.coeff 1, fun s ↦ ?_⟩
  have hs := hfac s
  rw [hm0, pow_zero, one_mul, hP_eval s, Complex.exp_add, hP0] at hs
  exact hs

/-- Absolute convergence of $\sum_{\rho_K \neq 1/2} m(\rho_K) \|\rho_K\|^{-2}$. -/
theorem summable_scrX_inv_norm_sq :
    Summable (fun ρ : Function.support (nonzeroZeroDivisor (scrX K)) ↦
      (nonzeroZeroDivisor (scrX K) ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)) :=
  summable_nonzeroZeroDivisor_mul_norm_rpow differentiable_scrX scrX_ne_zero_fn
    orderLE_scrX_one one_lt_two

private lemma hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ {D : ℂ → ℕ}
    (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ))) :
    HasProdLocallyUniformlyOn
      (fun (ρ : Function.support D) (s : ℂ) ↦
        weierstrassFactorWeierstrassFactor 1 (s / (ρ : ℂ)) ^ D ρ)
      (divisorCanonicalProduct 1 D) Set.univ := by
  have hsum2 :
      Summable (fun ρ : Function.support D ↦
        (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((1 : ℕ) + 1 : ℝ))) := by
    convert hsum using 2
    norm_num
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro C _ hC
  obtain ⟨R, hCR⟩ := hC.isBounded.subset_ball (0 : ℂ)
  have hball := Complex.hasProdLocallyUniformlyOn_divisorCanonicalProduct hD hsum2 R
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball] at hball
  exact hball C hCR hC

/-- **Locally uniform convergence of the Hadamard product of $\mathscr{X}_K$**: the genus-`1`
canonical product $\prod_{\rho_K \neq 1/2} (1 - s / \rho_K)^{m(\rho_K)} e^{m(\rho_K) s / \rho_K}$
converges locally uniformly on $\mathbb{C}$ (`Set.univ`), and hence on any subset such as
$U = \{s \in \mathbb{C} \mid \mathscr{X}_K(s) \neq 0\}$ via `HasProdLocallyUniformlyOn.mono`
(Eq. `\eqref{XiProduct}`). -/
theorem scrX_hadamard_hasProdLocallyUniformlyOn :
    HasProdLocallyUniformlyOn
      (fun (ρ : Function.support (nonzeroZeroDivisor (scrX K))) (s : ℂ) ↦
        weierstrassFactorWeierstrassFactor 1 (s / (ρ : ℂ)) ^ nonzeroZeroDivisor (scrX K) ρ)
      (canonicalProduct 1 (scrX K)) Set.univ := by
  have hprod_eq :
      canonicalProduct 1 (scrX K) = divisorCanonicalProduct 1 (nonzeroZeroDivisor (scrX K)) :=
    funext (canonicalProduct_def 1 (scrX K))
  rw [hprod_eq]
  exact hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
    (isCanonicalDivisor_nonzeroZeroDivisor (scrX K)) (summable_scrX_inv_norm_sq K)

/-- Absolute convergence of $\sum_{\rho_K \neq 1/2} m(\rho_K) |1/2 - \rho_K|^{-2}$ and its
summands in `ℂ`. -/
theorem summable_scrX_inv_half_sub_sq :
    Summable (fun ρ : Function.support (nonzeroZeroDivisor (scrX K)) ↦
      (nonzeroZeroDivisor (scrX K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2) := by
  have hsum2 := summable_scrX_inv_norm_sq K
  have hD : IsCanonicalDivisor (nonzeroZeroDivisor (scrX K)) :=
    isCanonicalDivisor_nonzeroZeroDivisor (scrX K)
  refine Summable.of_norm_bounded_eventually (hsum2.mul_left 4) ?_
  filter_upwards [(hD.finite_support_norm_le 1).eventually_cofinite_notMem] with ρ hρ
  have hρ_gt : 1 < ‖(ρ : ℂ)‖ := lt_of_not_ge hρ
  have hρ_pos : 0 < ‖(ρ : ℂ)‖ := by linarith
  have hdist_ge : ‖(ρ : ℂ)‖ / 2 ≤ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ := by
    have htri := norm_sub_norm_le (ρ : ℂ) (1 / 2 : ℂ)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_sub_rev, hhalf] at htri
    linarith
  have hden_ge : ‖(ρ : ℂ)‖ ^ 2 / 4 ≤ ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hdist_ge 2
    linarith
  have hpos_den : 0 < ‖(ρ : ℂ)‖ ^ 2 / 4 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
  calc (nonzeroZeroDivisor (scrX K) ρ : ℝ) * (‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2)⁻¹
      ≤ (nonzeroZeroDivisor (scrX K) ρ : ℝ) * (‖(ρ : ℂ)‖ ^ 2 / 4)⁻¹ := by
        gcongr
    _ = 4 * ((nonzeroZeroDivisor (scrX K) ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)) := by
        rw [Real.rpow_neg hρ_pos.le, Real.rpow_two, inv_div]
        ring

/-- **First logarithmic derivative of $\mathscr{X}_K$**: there exists $B \in \mathbb{C}$ such that
for all $s \in \mathbb{C}$ with $\mathscr{X}_K(s) \neq 0$,
$\mathscr{X}_K'(s) / \mathscr{X}_K(s) =
B + \sum_{\rho_K \neq 1/2} m(\rho_K) ((s - \rho_K)^{-1} + \rho_K^{-1})$. -/
theorem exists_hasSum_logDeriv_scrX :
    ∃ B : ℂ, ∀ s : ℂ, scrX K s ≠ 0 →
      HasSum (fun ρ : Function.support (nonzeroZeroDivisor (scrX K)) ↦
          (nonzeroZeroDivisor (scrX K) ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹))
        (logDeriv (scrX K) s - B) := by
  obtain ⟨B, hB⟩ := exists_logDeriv_hasSum_of_orderLE_one
    (differentiable_scrX (K := K)) (scrX_ne_zero_fn (K := K)) (orderLE_scrX_one (K := K))
  have hm0 : analyticOrderNatAt (scrX K) 0 = 0 := by
    rw [analyticOrderNatAt,
      (differentiable_scrX.analyticAt 0).analyticOrderAt_eq_zero.mpr (scrX_zero_ne_zero (K := K))]
    simp
  refine ⟨B, fun s hs ↦ ?_⟩
  simpa [hm0] using hB s hs

/-- **Locally uniform convergence of the first logarithmic derivative of $\mathscr{X}_K$**:
there exists $B \in \mathbb{C}$ such that the finite partial sums of
$B + \sum_{\rho_K \neq 1/2} m(\rho_K) ((s - \rho_K)^{-1} + \rho_K^{-1})$ converge locally
uniformly on the open zero-complement $U = \{s \in \mathbb{C} \mid \mathscr{X}_K(s) \neq 0\}$ to
$\mathscr{X}_K'(s) / \mathscr{X}_K(s)$. -/
theorem exists_tendstoLocallyUniformlyOn_logDeriv_scrX :
    ∃ B : ℂ, TendstoLocallyUniformlyOn
      (fun (F : Finset (Function.support (nonzeroZeroDivisor (scrX K)))) (s : ℂ) ↦
        B + ∑ ρ ∈ F, (nonzeroZeroDivisor (scrX K) ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹))
      (logDeriv (scrX K)) atTop {s : ℂ | scrX K s ≠ 0} := by
  obtain ⟨B, hfac⟩ := scrX_hadamard_factorization K
  let U : Set ℂ := {s : ℂ | scrX K s ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (continuous_scrX (K := K))
  have hprod : HasProdLocallyUniformlyOn
      (fun (ρ : Function.support (nonzeroZeroDivisor (scrX K))) (s : ℂ) ↦
        weierstrassFactorWeierstrassFactor 1 (s / (ρ : ℂ)) ^ nonzeroZeroDivisor (scrX K) ρ)
      (canonicalProduct 1 (scrX K)) U :=
    (scrX_hadamard_hasProdLocallyUniformlyOn K).mono (Set.subset_univ U)
  have hf_diff : ∀ ρ : Function.support (nonzeroZeroDivisor (scrX K)),
      DifferentiableOn ℂ
        (fun s : ℂ ↦ weierstrassFactorWeierstrassFactor 1 (s / (ρ : ℂ)) ^
          nonzeroZeroDivisor (scrX K) ρ) U :=
    fun ρ ↦
      (((differentiable_weierstrassFactor_weierstrass_factor 1).comp
        (differentiable_id.div_const (ρ : ℂ))).pow
        (nonzeroZeroDivisor (scrX K) ρ)).differentiableOn
  have hf_ne : ∀ ρ : Function.support (nonzeroZeroDivisor (scrX K)), ∀ s ∈ U,
      weierstrassFactorWeierstrassFactor 1 (s / (ρ : ℂ)) ^ nonzeroZeroDivisor (scrX K) ρ ≠ 0 := by
    intro ρ s hs
    have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
      (scrX_ne_zero_fn (K := K))).mp ρ.2
    have hne : s ≠ (ρ : ℂ) := fun h ↦ hs (h ▸ hmem.2)
    have hdiv1 : s / (ρ : ℂ) ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hmem.1).mp h1)
    exact pow_ne_zero _ (weierstrassFactor_eq_zero_iff_weierstrass_factor.not.mpr hdiv1)
  have hg_ne : ∀ s ∈ U, canonicalProduct 1 (scrX K) s ≠ 0 := by
    intro s hs h0
    have hs0 := hfac s
    rw [h0, mul_zero] at hs0
    exact hs hs0
  have hloc :=
    Complex.tendstoLocallyUniformlyOn_logDeriv_tprod hU_open hprod hf_diff hf_ne hg_ne
  have hterm (ρ : Function.support (nonzeroZeroDivisor (scrX K))) {s : ℂ} (hs : s ∈ U) :
      logDeriv (fun w : ℂ ↦ weierstrassFactorWeierstrassFactor 1 (w / (ρ : ℂ)) ^
          nonzeroZeroDivisor (scrX K) ρ) s =
        (nonzeroZeroDivisor (scrX K) ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹) := by
    have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
      (scrX_ne_zero_fn (K := K))).mp ρ.2
    have hne : s ≠ (ρ : ℂ) := fun h ↦ hs (h ▸ hmem.2)
    have hdiv1 : s / (ρ : ℂ) ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hmem.1).mp h1)
    have hdiff : DifferentiableAt ℂ
        (fun w : ℂ ↦ weierstrassFactorWeierstrassFactor 1 (w / (ρ : ℂ))) s :=
      ((differentiable_weierstrassFactor_weierstrass_factor 1).comp
        (differentiable_id.div_const (ρ : ℂ))) s
    rw [logDeriv_fun_pow hdiff,
      logDeriv_fun_comp (f := weierstrassFactorWeierstrassFactor 1)
        (g := fun w : ℂ ↦ w / (ρ : ℂ))
        ((differentiable_weierstrassFactor_weierstrass_factor 1) _)
        (differentiableAt_id.div_const (ρ : ℂ)),
      Complex.logDeriv_weierstrassFactor_one hdiv1,
      show deriv (fun w : ℂ ↦ w / (ρ : ℂ)) s = (ρ : ℂ)⁻¹ by simp [div_eq_mul_inv]]
    have hsρ : s - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hdiv1' : s / (ρ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hdiv1
    congr 1
    field_simp [hmem.1, hsρ, hdiv1']
  have hloc_sum : TendstoLocallyUniformlyOn
      (fun (F : Finset (Function.support (nonzeroZeroDivisor (scrX K)))) (s : ℂ) ↦
        ∑ ρ ∈ F, (nonzeroZeroDivisor (scrX K) ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹))
      (logDeriv (canonicalProduct 1 (scrX K))) atTop U :=
    hloc.congr fun F s hs ↦ Finset.sum_congr rfl fun ρ _ ↦ hterm ρ hs
  have hB_const : TendstoLocallyUniformlyOn
      (fun (_ : Finset (Function.support (nonzeroZeroDivisor (scrX K)))) (_ : ℂ) ↦ B)
      (fun _ : ℂ ↦ B) atTop U :=
    ((tendsto_const_nhds (x := B)).tendstoUniformlyOn_const U).tendstoLocallyUniformlyOn
  have hadd := hB_const.add hloc_sum
  have hcan_diff : Differentiable ℂ (canonicalProduct 1 (scrX K)) := by
    have h := differentiable_canonicalProduct (differentiable_scrX (K := K))
      (scrX_ne_zero_fn (K := K)) (orderLE_scrX_one (K := K))
    rwa [Nat.floor_one] at h
  have hscrX_eq : scrX K = fun z : ℂ ↦
      (scrX K 0 * Complex.exp (B * z)) * canonicalProduct 1 (scrX K) z := funext hfac
  have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ scrX K 0 * Complex.exp (B * z)) := by fun_prop
  have hexp_ne (s : ℂ) : scrX K 0 * Complex.exp (B * s) ≠ 0 :=
    mul_ne_zero (scrX_zero_ne_zero (K := K)) (Complex.exp_ne_zero _)
  have hexp_logDeriv (s : ℂ) :
      logDeriv (fun z : ℂ ↦ scrX K 0 * Complex.exp (B * z)) s = B := by
    have hlin : HasDerivAt (fun z : ℂ ↦ B * z) B s := by
      simpa using (hasDerivAt_id s).const_mul B
    rw [logDeriv_apply, (hlin.cexp.const_mul (scrX K 0)).deriv]
    have hne0 : scrX K 0 ≠ 0 := scrX_zero_ne_zero (K := K)
    have hexp0 : Complex.exp (B * s) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hne0, hexp0]
  have hlog_eq : EqOn (fun s : ℂ ↦ B + logDeriv (canonicalProduct 1 (scrX K)) s)
      (logDeriv (scrX K)) U := fun s hs ↦ by
    conv_rhs => rw [hscrX_eq]
    rw [logDeriv_fun_mul (f := fun z : ℂ ↦ scrX K 0 * Complex.exp (B * z))
      (g := canonicalProduct 1 (scrX K)) s (hexp_ne s) (hg_ne s hs)
      (hexp_diff s) (hcan_diff s), hexp_logDeriv s]
  exact ⟨B, hadd.congr_right hlog_eq⟩

/-- **Second logarithmic derivative of $\mathscr{X}_K$**: for every $s \in \mathbb{C}$ with
$\mathscr{X}_K(s) \neq 0$,
$(\mathscr{X}_K' / \mathscr{X}_K)'(s) = -\sum_{\rho_K \neq 1/2} m(\rho_K) / (s - \rho_K)^2$. -/
theorem hasSum_deriv_logDeriv_scrX {s : ℂ} (hs : scrX K s ≠ 0) :
    HasSum (fun ρ : Function.support (nonzeroZeroDivisor (scrX K)) ↦
        -(nonzeroZeroDivisor (scrX K) ρ : ℂ) / (s - (ρ : ℂ)) ^ 2)
      (deriv (logDeriv (scrX K)) s) :=
  hasSum_deriv_logDeriv_of_orderLE_one_of_ne_zero
    differentiable_scrX scrX_zero_ne_zero orderLE_scrX_one hs

/-- **Locally uniform convergence of the second logarithmic derivative of $\mathscr{X}_K$**:
the finite partial sums of $-\sum_{\rho_K \neq 1/2} m(\rho_K) / (s - \rho_K)^2$ converge locally
uniformly on the open zero-complement $\{s \in \mathbb{C} \mid \mathscr{X}_K(s) \neq 0\}$ to
`deriv (logDeriv (scrX K))` (obtained via termwise differentiation of
`exists_tendstoLocallyUniformlyOn_logDeriv_scrX` and matching `hasSum_deriv_logDeriv_scrX`). -/
theorem tendstoLocallyUniformlyOn_deriv_logDeriv_scrX :
    TendstoLocallyUniformlyOn
      (fun (F : Finset (Function.support (nonzeroZeroDivisor (scrX K)))) (s : ℂ) ↦
        ∑ ρ ∈ F, -(nonzeroZeroDivisor (scrX K) ρ : ℂ) / (s - (ρ : ℂ)) ^ 2)
      (deriv (logDeriv (scrX K))) atTop {s : ℂ | scrX K s ≠ 0} := by
  obtain ⟨B, hloc⟩ := exists_tendstoLocallyUniformlyOn_logDeriv_scrX K
  let U : Set ℂ := {s : ℂ | scrX K s ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (continuous_scrX (K := K))
  have hterm_diff (ρ : Function.support (nonzeroZeroDivisor (scrX K))) :
      DifferentiableOn ℂ
        (fun s : ℂ ↦ (nonzeroZeroDivisor (scrX K) ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹)) U :=
    fun s hs ↦ by
      have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
        (scrX_ne_zero_fn (K := K))).mp ρ.2
      have hsρ : s - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hs (h ▸ hmem.2)
      exact (((differentiableAt_id.sub_const (ρ : ℂ)).inv hsρ).add_const (ρ : ℂ)⁻¹).const_mul
        _ |>.differentiableWithinAt
  have hF_diff : ∀ F : Finset (Function.support (nonzeroZeroDivisor (scrX K))),
      DifferentiableOn ℂ
        (fun s : ℂ ↦ B + ∑ ρ ∈ F,
          (nonzeroZeroDivisor (scrX K) ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹)) U :=
    fun F ↦ (differentiableOn_const B).add (DifferentiableOn.fun_sum fun ρ _ ↦ hterm_diff ρ)
  have hderiv := hloc.deriv (Eventually.of_forall hF_diff) hU_open
  refine hderiv.congr fun F s hs ↦ ?_
  have hdiff_at (ρ : Function.support (nonzeroZeroDivisor (scrX K))) :
      DifferentiableAt ℂ
        (fun z : ℂ ↦ (nonzeroZeroDivisor (scrX K) ρ : ℂ) * ((z - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹)) s :=
    (hterm_diff ρ s hs).differentiableAt (hU_open.mem_nhds hs)
  dsimp only [Function.comp_apply]
  rw [deriv_const_add', deriv_fun_sum fun ρ _ ↦ hdiff_at ρ]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
    (scrX_ne_zero_fn (K := K))).mp ρ.2
  have hsρ : s - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hs (h ▸ hmem.2)
  have hsub : HasDerivAt (fun z : ℂ ↦ z - (ρ : ℂ)) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (ρ : ℂ)
  have hinv : HasDerivAt (fun z : ℂ ↦ (z - (ρ : ℂ))⁻¹) (-(1 : ℂ) / (s - (ρ : ℂ)) ^ 2) s :=
    hsub.inv hsρ
  have hfull : HasDerivAt
      (fun z : ℂ ↦ (nonzeroZeroDivisor (scrX K) ρ : ℂ) * ((z - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹))
      ((nonzeroZeroDivisor (scrX K) ρ : ℂ) * (-(1 : ℂ) / (s - (ρ : ℂ)) ^ 2)) s :=
    (hinv.add_const (ρ : ℂ)⁻¹).const_mul (nonzeroZeroDivisor (scrX K) ρ : ℂ)
  rw [hfull.deriv]
  ring

private lemma deriv_logDeriv_scrX_apply {s : ℂ} (hs : scrX K s ≠ 0) :
    deriv (logDeriv (scrX K)) s =
      (deriv (deriv (scrX K)) s * scrX K s - deriv (scrX K) s ^ 2) / scrX K s ^ 2 := by
  have hdiff_s : DifferentiableAt ℂ (scrX K) s := differentiable_scrX s
  have hdiff_d : DifferentiableAt ℂ (deriv (scrX K)) s :=
    (differentiable_scrX.analyticAt s).deriv.differentiableAt
  have hquot : HasDerivAt (fun z : ℂ ↦ deriv (scrX K) z / scrX K z)
      ((deriv (deriv (scrX K)) s * scrX K s -
        deriv (scrX K) s * deriv (scrX K) s) / scrX K s ^ 2) s :=
    hdiff_d.hasDerivAt.div hdiff_s.hasDerivAt hs
  change deriv (fun z : ℂ ↦ deriv (scrX K) z / scrX K z) s = _
  rw [hquot.deriv]
  ring

/-- **Quotient-rule expansion of the second logarithmic derivative of $\mathscr{X}_K$**: for every
$s \in \mathbb{C}$ with $\mathscr{X}_K(s) \neq 0$,
$$\frac{\mathscr{X}_K''(s)\mathscr{X}_K(s) - \mathscr{X}_K'(s)^2}{\mathscr{X}_K(s)^2} =
  -\sum_{\rho_K \neq 1/2} \frac{m(\rho_K)}{(s - \rho_K)^2}.$$ -/
theorem deriv_logDeriv_scrX_eq {s : ℂ} (hs : scrX K s ≠ 0) :
    (deriv (deriv (scrX K)) s * scrX K s - deriv (scrX K) s ^ 2) / scrX K s ^ 2 =
      - ∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
          (nonzeroZeroDivisor (scrX K) ρ : ℂ) / (s - (ρ : ℂ)) ^ 2 := by
  rw [← deriv_logDeriv_scrX_apply K hs]
  exact deriv_logDeriv_eq_neg_tsum_of_orderLE_one_of_ne_zero
    differentiable_scrX scrX_zero_ne_zero orderLE_scrX_one hs

/-- Relating `deriv (logDeriv (scrX K)) (1 / 2)` to
`deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2)` via
`deriv_scrX_half : deriv (scrX K) (1 / 2) = 0`. -/
theorem deriv_logDeriv_scrX_half :
    deriv (logDeriv (scrX K)) (1 / 2) = deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2) := by
  have hne : scrX K (1 / 2) ≠ 0 := scrX_half_ne_zero
  rw [deriv_logDeriv_scrX_apply K hne, deriv_scrX_half]
  have hzero : (0 : ℂ) ^ 2 = 0 := by norm_num
  rw [hzero, sub_zero, sq, mul_div_mul_right _ _ hne]

/-- **Evaluation at $s = 1/2$**:
$\mathscr{X}_K''(\frac{1}{2}) / \mathscr{X}_K(\frac{1}{2}) =
-\sum_{\rho_K \neq 1/2} m(\rho_K) (\frac{1}{2} - \rho_K)^{-2}$. -/
theorem deriv_deriv_scrX_half_div_eq_neg_tsum :
    deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2) =
      - ∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
          (nonzeroZeroDivisor (scrX K) ρ : ℂ) / ((1 / 2 : ℂ) - (ρ : ℂ)) ^ 2 := by
  rw [← deriv_logDeriv_scrX_half]
  exact deriv_logDeriv_eq_neg_tsum_of_orderLE_one_of_ne_zero
    differentiable_scrX scrX_zero_ne_zero orderLE_scrX_one scrX_half_ne_zero

private lemma re_neg_nat_div_half_sub_sq (m : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1 / 2) :
    (-(m : ℂ) / ((1 / 2 : ℂ) - ρ) ^ 2).re =
      (m : ℝ) / ‖(1 / 2 : ℂ) - ρ‖ ^ 2 -
        (m : ℝ) * ((1 - 2 * ρ.re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - ρ‖ ^ 4)) := by
  set z : ℂ := (1 / 2 : ℂ) - ρ
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hz_re : z.re = (1 - 2 * ρ.re) / 2 := by
    simp [z]
    ring
  have hnorm_sq' : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hnorm4 : 0 < ‖z‖ ^ 4 := by positivity
  have hdiv_eq : (-(1 : ℂ) / z ^ 2) = (-(conj z) ^ 2) / ((‖z‖ ^ 4 : ℝ) : ℂ) := by
    have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    have hsq : z ^ 2 * (conj z) ^ 2 = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
      calc z ^ 2 * (conj z) ^ 2 = (z * conj z) ^ 2 := by ring
        _ = (((‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [hzz]
        _ = ((‖z‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hnorm4.ne')]
    calc (-(1 : ℂ) / z ^ 2) * ((‖z‖ ^ 4 : ℝ) : ℂ)
        = (-(1 : ℂ) / z ^ 2) * (z ^ 2 * (conj z) ^ 2) := by rw [hsq]
      _ = -(conj z) ^ 2 := by field_simp [pow_ne_zero 2 hz_ne]
  have hre_formula : (-(1 : ℂ) / z ^ 2).re =
      (1 : ℝ) / ‖z‖ ^ 2 - (1 - 2 * ρ.re) ^ 2 / (2 * ‖z‖ ^ 4) := by
    rw [hdiv_eq, Complex.div_ofReal_re, Complex.neg_re]
    have hcz_sq : ((conj z) ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
      rw [sq, Complex.mul_re]
      simp
      ring
    have him_sq : z.im ^ 2 = ‖z‖ ^ 2 - z.re ^ 2 := by linarith
    rw [hcz_sq, him_sq, hz_re]
    have hnorm2_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne)
    field_simp [hnorm2_ne]
    ring
  have hcast : (-(m : ℂ) / z ^ 2).re = (m : ℝ) * (-(1 : ℂ) / z ^ 2).re := by
    have hmul : -(m : ℂ) / z ^ 2 = ((m : ℝ) : ℂ) * (-(1 : ℂ) / z ^ 2) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hcast, hre_formula, mul_sub, mul_one_div, mul_div_assoc']

/-- **Core algebraic and real-part identity**:
$\frac{\mathscr{X}_K''(\frac{1}{2})}{\mathscr{X}_K(\frac{1}{2})} =
\sum_{\rho_K \neq 1/2} m(\rho_K) \left(
  \frac{1}{|\frac{1}{2} - \rho_K|^2} -
  \frac{(1 - 2 \mathrm{Re}\,\rho_K)^2}{2 |\frac{1}{2} - \rho_K|^4} \right)$,
with the left-hand side real (implying real-part equality). -/
theorem deriv_deriv_scrX_half_div_re_eq_tsum :
    (deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2)).re =
      ∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
        ((nonzeroZeroDivisor (scrX K) ρ : ℝ) / ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 2 -
          (nonzeroZeroDivisor (scrX K) ρ : ℝ) *
            ((1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4))) := by
  have hhs := (hasSum_deriv_logDeriv_scrX (K := K) scrX_half_ne_zero).map
    Complex.reCLM Complex.reCLM.continuous
  have hderiv : deriv (logDeriv (scrX K)) (1 / 2) =
      deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2) :=
    deriv_logDeriv_scrX_half K
  rw [hderiv] at hhs
  have htsum_re : (deriv (deriv (scrX K)) (1 / 2) / scrX K (1 / 2)).re =
      ∑' ρ : Function.support (nonzeroZeroDivisor (scrX K)),
        (-(nonzeroZeroDivisor (scrX K) ρ : ℂ) / ((1 / 2 : ℂ) - (ρ : ℂ)) ^ 2).re := by
    rw [← Complex.reCLM_apply, ← hhs.tsum_eq]
    rfl
  rw [htsum_re]
  refine tsum_congr fun ρ ↦ ?_
  have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
    (scrX_ne_zero_fn (K := K))).mp ρ.2
  have hρ_ne : (ρ : ℂ) ≠ 1 / 2 := fun h ↦ scrX_half_ne_zero (h ▸ hmem.2)
  exact re_neg_nat_div_half_sub_sq (nonzeroZeroDivisor (scrX K) ρ) hρ_ne

/-- Summability of the non-negative off-critical-line error terms
$m(\rho_K) \frac{(1 - 2\mathrm{Re}\,\rho_K)^2}{2 |\frac{1}{2} - \rho_K|^4}$. -/
theorem summable_scrX_off_critical_error :
    Summable (fun ρ : Function.support (nonzeroZeroDivisor (scrX K)) ↦
      (nonzeroZeroDivisor (scrX K) ρ : ℝ) *
        ((1 - 2 * (ρ : ℂ).re) ^ 2 / (2 * ‖(1 / 2 : ℂ) - (ρ : ℂ)‖ ^ 4))) := by
  have hsum_re : Summable (fun ρ : Function.support (nonzeroZeroDivisor (scrX K)) ↦
      (-(nonzeroZeroDivisor (scrX K) ρ : ℂ) / ((1 / 2 : ℂ) - (ρ : ℂ)) ^ 2).re) :=
    ((hasSum_deriv_logDeriv_scrX (K := K) scrX_half_ne_zero).map
      Complex.reCLM Complex.reCLM.continuous).summable
  refine (summable_scrX_inv_half_sub_sq K |>.sub hsum_re).congr fun ρ ↦ ?_
  have hmem := (mem_support_nonzeroZeroDivisor_iff (differentiable_scrX (K := K))
    (scrX_ne_zero_fn (K := K))).mp ρ.2
  have hρ_ne : (ρ : ℂ) ≠ 1 / 2 := fun h ↦ scrX_half_ne_zero (h ▸ hmem.2)
  rw [re_neg_nat_div_half_sub_sq (nonzeroZeroDivisor (scrX K) ρ) hρ_ne]
  ring

end Hadamard

end Papers.arxiv_2509_21518
