module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. K. Kazemi, S. M. Taheri, "Entropy of
   spatial network with applications to non-extensive statistical mechanics", arXiv:2502.13225
   (v1), https://arxiv.org/abs/2502.13225. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.BinaryTsallis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Variational Maximization of Conditional Tsallis Entropy for Spatial Networks

Formalization of the constrained Tsallis entropy maximization for soft random geometric graphs
(Section 4 of Kazemi–Taheri, `arXiv:2502.13225v1`):

- Lagrange multiplier profile `lagrangePsi`, maximizing Tsallis connection probability
  `maxTsallisConnectionProb`, Shannon limit `maxShannonConnectionProb`, and measurable
  unit-interval realization `maxTsallisConnectionProbUnit`.
- Positivity, $(0, 1)$-range, and half-bound estimates across all valid multiplier profiles.
- Exact Euler–Lagrange first-order stationarity (`hasDerivAt_tsallisLagrangianIntegrand`,
  `hasDerivAt_shannonLagrangianIntegrand`) and interior uniqueness
  (`eq_maxTsallisConnectionProb_of_hasDerivAt_zero`).
- Pointwise Lagrangian concavity bound (`tsallisLagrangianIntegrand_le`), global constrained
  interval-integral optimality (`integral_binTsallisEntropy_le_of_constraints`) for $q > 1$,
  and convergence to the Shannon-maximizing connection probability as $q \to 1$
  (`tendsto_maxTsallisConnectionProb_one`, `tendsto_rawMaxTsallisConnectionProb_one`).

## Main declarations

- `Papers.arxiv_2502_13225.lagrangePsi`,
  `Papers.arxiv_2502_13225.lagrangePsi_def`,
  `Papers.arxiv_2502_13225.lagrangePsi_apply`.
- `Papers.arxiv_2502_13225.maxShannonConnectionProb`,
  `Papers.arxiv_2502_13225.maxShannonConnectionProb_def`.
- `Papers.arxiv_2502_13225.maxTsallisConnectionProb`,
  `Papers.arxiv_2502_13225.maxTsallisConnectionProb_def`,
  `Papers.arxiv_2502_13225.maxTsallisConnectionProb_one`,
  `Papers.arxiv_2502_13225.maxTsallisConnectionProb_of_ne_one`.
- `Papers.arxiv_2502_13225.maxTsallisConnectionProbUnit`,
  `Papers.arxiv_2502_13225.coe_maxTsallisConnectionProbUnit`,
  `Papers.arxiv_2502_13225.measurable_maxTsallisConnectionProbUnit`.
- `Papers.arxiv_2502_13225.maxTsallisConnectionProb_pos`,
  `Papers.arxiv_2502_13225.maxTsallisConnectionProb_lt_one`,
  `Papers.arxiv_2502_13225.maxTsallisConnectionProb_le_half`,
  `Papers.arxiv_2502_13225.maxShannonConnectionProb_pos`,
  `Papers.arxiv_2502_13225.maxShannonConnectionProb_lt_one`.
- `Papers.arxiv_2502_13225.hasDerivAt_tsallisLagrangianIntegrand`,
  `Papers.arxiv_2502_13225.eq_maxTsallisConnectionProb_of_hasDerivAt_zero`,
  `Papers.arxiv_2502_13225.hasDerivAt_shannonLagrangianIntegrand`.
- `Papers.arxiv_2502_13225.tsallisLagrangianIntegrand_le`,
  `Papers.arxiv_2502_13225.integral_binTsallisEntropy_le_of_constraints`,
  `Papers.arxiv_2502_13225.tendsto_rawMaxTsallisConnectionProb_one`,
  `Papers.arxiv_2502_13225.tendsto_maxTsallisConnectionProb_one`.

## Source correspondence

In `manu.tex` (Section 4):
- Equations (17)–(20) (Remark 6, `manu.tex:275-293`): `lagrangePsi`,
  `maxTsallisConnectionProb`, `maxShannonConnectionProb`, `maxTsallisConnectionProbUnit`,
  `hasDerivAt_tsallisLagrangianIntegrand`, `eq_maxTsallisConnectionProb_of_hasDerivAt_zero`,
  `hasDerivAt_shannonLagrangianIntegrand`, `tsallisLagrangianIntegrand_le`,
  `integral_binTsallisEntropy_le_of_constraints`, `tendsto_maxTsallisConnectionProb_one`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2502_13225

/-! ### 1. Lagrange multiplier profile and maximizing connection probabilities -/

section Definitions

/-- Effective Lagrange multiplier profile
$\psi(x) = \frac{1}{c_N f(x)} \sum_{\ell=1}^L \lambda_\ell \theta_\ell(x)$
associated with a pair-distance density $f$, edge-count factor $c_N$, multipliers $\lambda_\ell$,
and constraint kernels $\theta_\ell$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lagrangePsi (cN : ℝ) (f : ℝ → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (theta : Fin L → ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (cN * f x)) * ∑ l : Fin L, lam l * theta l x

/-- Definitional unfolding of `lagrangePsi`. -/
lemma lagrangePsi_def (cN : ℝ) (f : ℝ → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (theta : Fin L → ℝ → ℝ) (x : ℝ) :
    lagrangePsi cN f lam theta x = (1 / (cN * f x)) * ∑ l : Fin L, lam l * theta l x :=
  rfl

/-- Evaluation simp-lemma for `lagrangePsi`. -/
@[simp, grind =]
lemma lagrangePsi_apply (cN : ℝ) (f : ℝ → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (theta : Fin L → ℝ → ℝ) (x : ℝ) :
    lagrangePsi cN f lam theta x = (1 / (cN * f x)) * ∑ l : Fin L, lam l * theta l x :=
  rfl

/-- Maximum-entropy binary connection probability
$\tilde{g}(x) = \frac{1}{e^{\psi(x)} + 1}$ in the Shannon limit $q = 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxShannonConnectionProb (psi : ℝ) : ℝ :=
  1 / (Real.exp psi + 1)

/-- Definitional unfolding of `maxShannonConnectionProb`. -/
lemma maxShannonConnectionProb_def (psi : ℝ) :
    maxShannonConnectionProb psi = 1 / (Real.exp psi + 1) :=
  rfl

/-- Maximum-entropy binary connection probability of Tsallis order $q$ at multiplier value
$\psi$, equal to $\frac{1}{e^{\psi} + 1}$ when $q = 1$ and
$\frac{1}{(1 - (1 - q)\psi)^{1/(q - 1)} + 1}$ when $q \ne 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxTsallisConnectionProb (q psi : ℝ) : ℝ :=
  if q = 1 then maxShannonConnectionProb psi
  else 1 / ((1 - (1 - q) * psi) ^ (1 / (q - 1)) + 1)

/-- Definitional unfolding of `maxTsallisConnectionProb`. -/
lemma maxTsallisConnectionProb_def (q psi : ℝ) :
    maxTsallisConnectionProb q psi =
      if q = 1 then maxShannonConnectionProb psi
      else 1 / ((1 - (1 - q) * psi) ^ (1 / (q - 1)) + 1) :=
  rfl

/-- Evaluation of `maxTsallisConnectionProb` at the Shannon limit $q = 1$. -/
@[simp, grind =]
lemma maxTsallisConnectionProb_one (psi : ℝ) :
    maxTsallisConnectionProb 1 psi = maxShannonConnectionProb psi := by
  simp [maxTsallisConnectionProb_def]

/-- Explicit algebraic formula for `maxTsallisConnectionProb` when $q \ne 1$. -/
@[simp, grind =]
lemma maxTsallisConnectionProb_of_ne_one {q : ℝ} (hq : q ≠ 1) (psi : ℝ) :
    maxTsallisConnectionProb q psi = 1 / ((1 - (1 - q) * psi) ^ (1 / (q - 1)) + 1) := by
  simp [maxTsallisConnectionProb_def, hq]

end Definitions

/-! ### 2. Positivity, $(0, 1)$-range bounds, and unit-interval profile -/

section Bounds

/-- Positivity of the Shannon-maximizing connection probability $\frac{1}{e^\psi + 1} > 0$. -/
theorem maxShannonConnectionProb_pos (psi : ℝ) : 0 < maxShannonConnectionProb psi := by
  rw [maxShannonConnectionProb_def]
  exact one_div_pos.mpr (by positivity)

/-- Strict upper bound $\frac{1}{e^\psi + 1} < 1$ on the Shannon-maximizing connection
probability. -/
theorem maxShannonConnectionProb_lt_one (psi : ℝ) : maxShannonConnectionProb psi < 1 := by
  rw [maxShannonConnectionProb_def]
  exact (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos psi])

/-- Positivity of the Tsallis-maximizing connection probability whenever
$1 - (1 - q)\psi > 0$. -/
theorem maxTsallisConnectionProb_pos {q psi : ℝ} (hpos : 0 < 1 - (1 - q) * psi) :
    0 < maxTsallisConnectionProb q psi := by
  by_cases hq : q = 1
  · subst hq
    rw [maxTsallisConnectionProb_one]
    exact maxShannonConnectionProb_pos psi
  · rw [maxTsallisConnectionProb_of_ne_one hq]
    have hr : 0 < (1 - (1 - q) * psi) ^ (1 / (q - 1)) :=
      Real.rpow_pos_of_pos hpos (1 / (q - 1))
    exact one_div_pos.mpr (by linarith)

/-- Strict upper bound $\tilde{g} < 1$ on the Tsallis-maximizing connection probability whenever
$1 - (1 - q)\psi > 0$. -/
theorem maxTsallisConnectionProb_lt_one {q psi : ℝ} (hpos : 0 < 1 - (1 - q) * psi) :
    maxTsallisConnectionProb q psi < 1 := by
  by_cases hq : q = 1
  · subst hq
    rw [maxTsallisConnectionProb_one]
    exact maxShannonConnectionProb_lt_one psi
  · rw [maxTsallisConnectionProb_of_ne_one hq]
    have hr : 0 < (1 - (1 - q) * psi) ^ (1 / (q - 1)) :=
      Real.rpow_pos_of_pos hpos (1 / (q - 1))
    exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Half-bound $\tilde{g} \le 1/2$ for $q > 1$ and nonnegative multiplier profile
$\psi \ge 0$. -/
theorem maxTsallisConnectionProb_le_half {q psi : ℝ} (hq : 1 < q) (hpsi : 0 ≤ psi) :
    maxTsallisConnectionProb q psi ≤ 1 / 2 := by
  rw [maxTsallisConnectionProb_of_ne_one hq.ne']
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hbase : 1 ≤ 1 - (1 - q) * psi := by
    have hmul : 0 ≤ (q - 1) * psi := mul_nonneg hq1.le hpsi
    linarith
  have hexp : 0 ≤ 1 / (q - 1) := div_nonneg zero_le_one hq1.le
  have hr : 1 ≤ (1 - (1 - q) * psi) ^ (1 / (q - 1)) := Real.one_le_rpow hbase hexp
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Unit-interval-valued maximizing connection probability profile $x \mapsto \tilde{g}(x)$ for
any Tsallis order $q$ and multiplier profile satisfying $1 - (1 - q)\psi(x) > 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxTsallisConnectionProbUnit (q cN : ℝ) (f : ℝ → ℝ) {L : ℕ}
    (lam : Fin L → ℝ) (theta : Fin L → ℝ → ℝ)
    (hpos : ∀ x, 0 < 1 - (1 - q) * lagrangePsi cN f lam theta x) : ℝ → unitInterval :=
  fun x ↦
    ⟨maxTsallisConnectionProb q (lagrangePsi cN f lam theta x),
      (maxTsallisConnectionProb_pos (hpos x)).le,
      (maxTsallisConnectionProb_lt_one (hpos x)).le⟩

/-- Real coercion of `maxTsallisConnectionProbUnit`. -/
theorem coe_maxTsallisConnectionProbUnit (q cN : ℝ) (f : ℝ → ℝ) {L : ℕ} (lam : Fin L → ℝ)
    (theta : Fin L → ℝ → ℝ)
    (hpos : ∀ x, 0 < 1 - (1 - q) * lagrangePsi cN f lam theta x) (x : ℝ) :
    (maxTsallisConnectionProbUnit q cN f lam theta hpos x : ℝ) =
      maxTsallisConnectionProb q (lagrangePsi cN f lam theta x) :=
  rfl

/-- Measurability of the unit-interval connection probability profile
`maxTsallisConnectionProbUnit` when $f$ and all constraint kernels $\theta_\ell$ are
measurable. -/
theorem measurable_maxTsallisConnectionProbUnit (q cN : ℝ) (f : ℝ → ℝ) {L : ℕ}
    (lam : Fin L → ℝ) (theta : Fin L → ℝ → ℝ)
    (hpos : ∀ x, 0 < 1 - (1 - q) * lagrangePsi cN f lam theta x)
    (hf_meas : Measurable f) (htheta_meas : ∀ l, Measurable (theta l)) :
    Measurable (maxTsallisConnectionProbUnit q cN f lam theta hpos) := by
  refine Measurable.subtype_mk ?_
  have hsum : Measurable (fun x : ℝ ↦ ∑ l : Fin L, lam l * theta l x) :=
    Finset.measurable_sum Finset.univ fun l _ ↦ (htheta_meas l).const_mul (lam l)
  have hpsi : Measurable (fun x : ℝ ↦ (1 / (cN * f x)) * ∑ l : Fin L, lam l * theta l x) :=
    (measurable_const.div (hf_meas.const_mul cN)).mul hsum
  by_cases hq : q = 1
  · subst hq
    simp_rw [maxTsallisConnectionProb_one, maxShannonConnectionProb_def, lagrangePsi_def]
    exact measurable_const.div ((Real.measurable_exp.comp hpsi).add_const 1)
  · simp_rw [maxTsallisConnectionProb_of_ne_one hq, lagrangePsi_def]
    have hbase : Measurable
        (fun x : ℝ ↦ 1 - (1 - q) * ((1 / (cN * f x)) * ∑ l : Fin L, lam l * theta l x)) :=
      measurable_const.sub (hpsi.const_mul (1 - q))
    exact measurable_const.div ((hbase.pow_const (1 / (q - 1))).add_const 1)

end Bounds

/-! ### 3. Euler–Lagrange first-order stationarity and uniqueness -/

section EulerLagrange

private lemma ratio_rpow_eq_of_pos {q u : ℝ} (hq : q ≠ 1) (hu : 0 < u) :
    let p₀ := maxTsallisConnectionProb q ((1 - u) / (1 - q))
    0 < p₀ ∧ p₀ < 1 ∧ ((1 - p₀) / p₀) ^ (q - 1) = u := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hu' : 1 - (1 - q) * ((1 - u) / (1 - q)) = u := by
    rw [mul_div_cancel₀ _ h1q]
    ring
  have hpos : 0 < 1 - (1 - q) * ((1 - u) / (1 - q)) := hu'.symm ▸ hu
  set p₀ := maxTsallisConnectionProb q ((1 - u) / (1 - q))
  have hp0 : 0 < p₀ := maxTsallisConnectionProb_pos hpos
  have hp1 : p₀ < 1 := maxTsallisConnectionProb_lt_one hpos
  refine ⟨hp0, hp1, ?_⟩
  set r : ℝ := u ^ (1 / (q - 1))
  have hr : 0 < r := Real.rpow_pos_of_pos hu _
  have hp₀_eq : p₀ = 1 / (r + 1) := by
    dsimp only [p₀, r]
    rw [maxTsallisConnectionProb_of_ne_one hq, hu']
  have hratio : (1 - p₀) / p₀ = r := by
    rw [hp₀_eq]
    have hr1 : r + 1 ≠ 0 := by linarith
    field_simp [hr1]
    ring
  rw [hratio]
  dsimp only [r]
  rw [← Real.rpow_mul hu.le, one_div_mul_cancel hq1, Real.rpow_one]

private lemma ratio_rpow_eq {q a b : ℝ} (hq : q ≠ 1) (ha : a ≠ 0)
    (hpos : 0 < 1 - (1 - q) * (b / a)) :
    let p₀ := maxTsallisConnectionProb q (b / a)
    0 < p₀ ∧ p₀ < 1 ∧ ((1 - p₀) / p₀) ^ (q - 1) = 1 - (1 - q) * (b / a) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hpsi : b / a = (1 - (1 - (1 - q) * (b / a))) / (1 - q) := by
    field_simp [h1q]
    ring
  have h := ratio_rpow_eq_of_pos hq hpos
  rwa [← hpsi] at h

private lemma hasDerivAt_tsallisLagrangianIntegrand_factor {q a b t : ℝ} (hq1 : q ≠ 1)
    (ha : a ≠ 0) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun p : ℝ ↦ a * InformationTheory.binTsallisEntropy q p - b * p ^ q)
      ((a * q / (q - 1)) * t ^ (q - 1) *
        (((1 - t) / t) ^ (q - 1) - (1 - (1 - q) * (b / a)))) t := by
  have hd_ent := (InformationTheory.hasDerivAt_binTsallisEntropy hq1 ht0 ht1).const_mul a
  have hd_pow := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht0.ne')).const_mul b
  have hd := hd_ent.fun_sub hd_pow
  convert hd using 1
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have htpow : t ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos ht0 (q - 1)).ne'
  rw [Real.div_rpow (sub_pos.mpr ht1).le ht0.le (q - 1)]
  field_simp [ha, hq1', htpow]
  ring

/-- **Euler–Lagrange stationarity for Tsallis entropy**: at
$p_0 = \tilde{g}(b / a)$, the derivative of the pointwise Lagrangian
$p \mapsto a\,h_q(p) - b\,p^q$ vanishes. -/
theorem hasDerivAt_tsallisLagrangianIntegrand {q a b : ℝ} (hq1 : q ≠ 1)
    (ha : a ≠ 0) (hpos : 0 < 1 - (1 - q) * (b / a)) :
    HasDerivAt (fun p : ℝ ↦ a * InformationTheory.binTsallisEntropy q p - b * p ^ q) 0
      (maxTsallisConnectionProb q (b / a)) := by
  obtain ⟨hp0, hp1, hratio⟩ := ratio_rpow_eq hq1 ha hpos
  have hd := hasDerivAt_tsallisLagrangianIntegrand_factor (b := b) hq1 ha hp0 hp1
  rwa [hratio, sub_self, mul_zero] at hd

/-- **Interior uniqueness of the Tsallis Euler–Lagrange solution**: any interior critical point
$p \in (0, 1)$ of $t \mapsto a\,h_q(t) - b\,t^q$ satisfies $1 - (1 - q)(b/a) > 0$ and coincides
with $\tilde{g}(b/a)$. -/
theorem eq_maxTsallisConnectionProb_of_hasDerivAt_zero {q a b p : ℝ} (hq1 : q ≠ 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) (hp0 : 0 < p) (hp1 : p < 1)
    (hd : HasDerivAt (fun t : ℝ ↦ a * InformationTheory.binTsallisEntropy q t - b * t ^ q) 0 p) :
    0 < 1 - (1 - q) * (b / a) ∧ p = maxTsallisConnectionProb q (b / a) := by
  have hderiv := hasDerivAt_tsallisLagrangianIntegrand_factor (b := b) hq1 ha hp0 hp1
  have heq : (a * q / (q - 1)) * p ^ (q - 1) *
      (((1 - p) / p) ^ (q - 1) - (1 - (1 - q) * (b / a))) = 0 :=
    hderiv.unique hd
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hppow : p ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hp0 (q - 1)).ne'
  have hpref : (a * q / (q - 1)) * p ^ (q - 1) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero ha hq0) hq1') hppow
  have hsub : ((1 - p) / p) ^ (q - 1) - (1 - (1 - q) * (b / a)) = 0 :=
    (mul_eq_zero.mp heq).resolve_left hpref
  have hpow_eq : ((1 - p) / p) ^ (q - 1) = 1 - (1 - q) * (b / a) := sub_eq_zero.mp hsub
  have hratio_pos : 0 < (1 - p) / p := div_pos (sub_pos.mpr hp1) hp0
  have hpos : 0 < 1 - (1 - q) * (b / a) := by
    rw [← hpow_eq]
    exact Real.rpow_pos_of_pos hratio_pos (q - 1)
  refine ⟨hpos, ?_⟩
  have hrpow_inv : (1 - (1 - q) * (b / a)) ^ (1 / (q - 1)) = (1 - p) / p := by
    rw [← hpow_eq, ← Real.rpow_mul hratio_pos.le, mul_one_div_cancel hq1', Real.rpow_one]
  rw [maxTsallisConnectionProb_of_ne_one hq1, hrpow_inv]
  field_simp [hp0.ne']
  ring

private lemma hasDerivAt_binShannonEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt InformationTheory.binShannonEntropy (Real.log (1 - p) - Real.log p) p := by
  have hfun : InformationTheory.binShannonEntropy =
      fun x : ℝ ↦ -(x * Real.log x + (1 - x) * Real.log (1 - x)) :=
    funext InformationTheory.binShannonEntropy_def
  rw [hfun]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log p + p * p⁻¹) p :=
    (hasDerivAt_id p).mul (Real.hasDerivAt_log hp0.ne')
  have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1))) p :=
    hd_sub.mul ((Real.hasDerivAt_log (sub_pos.mpr hp1).ne').comp p hd_sub)
  have hd_neg := (hd1.fun_add hd2).fun_neg
  convert hd_neg using 1
  have hp1_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp [hp0.ne', hp1_ne]
  ring

/-- **Euler–Lagrange stationarity for Shannon entropy**: at
$p_0 = \frac{1}{e^{b / a} + 1}$, the derivative of the pointwise Shannon Lagrangian
$p \mapsto a\,h(p) - b\,p$ vanishes. -/
theorem hasDerivAt_shannonLagrangianIntegrand {a b : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun p : ℝ ↦ a * InformationTheory.binShannonEntropy p - b * p) 0
      (maxShannonConnectionProb (b / a)) := by
  set p₀ := maxShannonConnectionProb (b / a)
  have hp0 : 0 < p₀ := maxShannonConnectionProb_pos (b / a)
  have hp1 : p₀ < 1 := maxShannonConnectionProb_lt_one (b / a)
  have hd1 := (hasDerivAt_binShannonEntropy hp0 hp1).const_mul a
  have hd2 : HasDerivAt (fun p : ℝ ↦ b * p) b p₀ := by
    simpa using (hasDerivAt_id p₀).const_mul b
  have hd := hd1.fun_sub hd2
  convert hd using 1
  have hratio : (1 - p₀) / p₀ = Real.exp (b / a) := by
    dsimp only [p₀]
    rw [maxShannonConnectionProb_def]
    have hexp : Real.exp (b / a) + 1 ≠ 0 := by positivity
    field_simp [hexp]
    ring
  rw [← Real.log_div (sub_pos.mpr hp1).ne' hp0.ne', hratio, Real.log_exp, mul_div_cancel₀ _ ha,
    sub_self]

end EulerLagrange

/-! ### 4. Global constrained optimization and Shannon limit $q \to 1$ -/

section OptimizationAndLimit

/-- **Pointwise Lagrangian global maximality**: for $q > 0$, $a > 0$, any $b \in \mathbb{R}$
satisfying $1 - (1 - q)(b / a) > 0$, and $p \in [0, 1]$,
$a\,h_q(p) - b\,p^q \le a\,h_q(p_0) - b\,p_0^q$ at $p_0 = \tilde{g}(b / a)$. -/
theorem tsallisLagrangianIntegrand_le {q a b p : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hpos : 0 < 1 - (1 - q) * (b / a)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    a * InformationTheory.binTsallisEntropy q p - b * p ^ q ≤
      a * InformationTheory.binTsallisEntropy q (maxTsallisConnectionProb q (b / a)) -
        b * (maxTsallisConnectionProb q (b / a)) ^ q := by
  let F : ℝ → ℝ := fun t ↦ a * InformationTheory.binTsallisEntropy q t - b * t ^ q
  change F p ≤ F (maxTsallisConnectionProb q (b / a))
  have hcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ a * InformationTheory.binTsallisEntropy q t)
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (InformationTheory.continuousOn_binTsallisEntropy hq)
    have h2 : ContinuousOn (fun t : ℝ ↦ b * t ^ q) (Set.Icc (0 : ℝ) 1) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hq.le)).continuousOn
    exact h1.sub h2
  by_cases hq1 : q = 1
  · subst hq1
    set p₀ := maxShannonConnectionProb (b / a)
    have hp₀0 : 0 < p₀ := maxShannonConnectionProb_pos (b / a)
    have hp₀1 : p₀ < 1 := maxShannonConnectionProb_lt_one (b / a)
    have hratio_eq : (1 - p₀) / p₀ = Real.exp (b / a) := by
      dsimp only [p₀]
      rw [maxShannonConnectionProb_def]
      have hexp : Real.exp (b / a) + 1 ≠ 0 := by positivity
      field_simp [hexp]
      ring
    have hba_eq : b / a = Real.log ((1 - p₀) / p₀) := by
      rw [hratio_eq, Real.log_exp]
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F (a * (Real.log ((1 - t) / t) - Real.log ((1 - p₀) / p₀))) t := by
      intro t ht
      have hd1 := (hasDerivAt_binShannonEntropy ht.1 ht.2).const_mul a
      have hd2 : HasDerivAt (fun x : ℝ ↦ b * x) b t := by
        simpa using (hasDerivAt_id t).const_mul b
      have hFun : F = fun x : ℝ ↦ a * InformationTheory.binShannonEntropy x - b * x := by
        ext x
        simp [F]
      rw [hFun]
      refine (hd1.fun_sub hd2).congr_deriv ?_
      rw [← hba_eq, Real.log_div (sub_pos.mpr ht.2).ne' ht.1.ne']
      field_simp [ha.ne']
    rw [maxTsallisConnectionProb_one]
    rcases lt_trichotomy p p₀ with hlt | rfl | hgt
    · have hsub : Set.Icc p p₀ ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hp0 hp₀1.le
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
        (fun t ↦ a * (Real.log ((1 - t) / t) - Real.log ((1 - p₀) / p₀)))
        hlt (hcont.mono hsub) fun t ht ↦ hF_deriv t ⟨hp0.trans_lt ht.1, ht.2.trans hp₀1⟩
      have hc0 : 0 < c := hp0.trans_lt hc.1
      have hratio_lt : (1 - p₀) / p₀ < (1 - c) / c := by
        rw [div_lt_div_iff₀ hp₀0 hc0]
        linarith [hc.2]
      have hlog_lt : Real.log ((1 - p₀) / p₀) < Real.log ((1 - c) / c) :=
        Real.log_lt_log (div_pos (sub_pos.mpr hp₀1) hp₀0) hratio_lt
      have hslope_pos : 0 < (F p₀ - F p) / (p₀ - p) := by
        rw [← hslope]
        exact mul_pos ha (sub_pos.mpr hlog_lt)
      have hnum_pos : 0 < F p₀ - F p := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hslope_pos
      linarith
    · exact le_rfl
    · have hsub : Set.Icc p₀ p ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hp₀0.le hp1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
        (fun t ↦ a * (Real.log ((1 - t) / t) - Real.log ((1 - p₀) / p₀)))
        hgt (hcont.mono hsub) fun t ht ↦ hF_deriv t ⟨hp₀0.trans ht.1, ht.2.trans_le hp1⟩
      have hc0 : 0 < c := hp₀0.trans hc.1
      have hc1 : c < 1 := hc.2.trans_le hp1
      have hratio_lt : (1 - c) / c < (1 - p₀) / p₀ := by
        rw [div_lt_div_iff₀ hc0 hp₀0]
        linarith [hc.1]
      have hlog_lt : Real.log ((1 - c) / c) < Real.log ((1 - p₀) / p₀) :=
        Real.log_lt_log (div_pos (sub_pos.mpr hc1) hc0) hratio_lt
      have hslope_neg : (F p - F p₀) / (p - p₀) < 0 := by
        rw [← hslope]
        exact mul_neg_of_pos_of_neg ha (sub_neg.mpr hlog_lt)
      have hnum_neg : F p - F p₀ < 0 := (div_neg_iff.mp hslope_neg).elim
        (fun h ↦ absurd h.2 (sub_pos.mpr hgt).not_gt) (fun h ↦ h.1)
      linarith
  · obtain ⟨hp₀0, hp₀1, hratio₀⟩ := ratio_rpow_eq hq1 ha.ne' hpos
    set p₀ := maxTsallisConnectionProb q (b / a)
    rcases lt_or_gt_of_ne hq1 with hq_lt | hq_gt
    · have hq1_neg : q - 1 < 0 := sub_neg.mpr hq_lt
      rcases lt_trichotomy p p₀ with hlt | rfl | hgt
      · have hsub : Set.Icc p p₀ ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hp0 hp₀1.le
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
          (fun t ↦ (a * q / (q - 1)) * t ^ (q - 1) *
            (((1 - t) / t) ^ (q - 1) - (1 - (1 - q) * (b / a))))
          hlt (hcont.mono hsub) fun t ht ↦
            hasDerivAt_tsallisLagrangianIntegrand_factor hq1 ha.ne'
              (hp0.trans_lt ht.1) (ht.2.trans hp₀1)
        have hc0 : 0 < c := hp0.trans_lt hc.1
        have hratio_lt : (1 - p₀) / p₀ < (1 - c) / c := by
          rw [div_lt_div_iff₀ hp₀0 hc0]
          linarith [hc.2]
        have hrpow_lt : ((1 - c) / c) ^ (q - 1) < ((1 - p₀) / p₀) ^ (q - 1) :=
          Real.rpow_lt_rpow_of_neg (div_pos (sub_pos.mpr hp₀1) hp₀0) hratio_lt hq1_neg
        have hdiff_neg : ((1 - c) / c) ^ (q - 1) - (1 - (1 - q) * (b / a)) < 0 := by
          linarith [hratio₀]
        have hpref_neg : (a * q / (q - 1)) * c ^ (q - 1) < 0 :=
          mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (mul_pos ha hq) hq1_neg)
            (Real.rpow_pos_of_pos hc0 (q - 1))
        have hslope_pos : 0 < (F p₀ - F p) / (p₀ - p) := by
          rw [← hslope]
          exact mul_pos_of_neg_of_neg hpref_neg hdiff_neg
        have hnum_pos : 0 < F p₀ - F p := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hslope_pos
        linarith
      · exact le_rfl
      · have hsub : Set.Icc p₀ p ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hp₀0.le hp1
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
          (fun t ↦ (a * q / (q - 1)) * t ^ (q - 1) *
            (((1 - t) / t) ^ (q - 1) - (1 - (1 - q) * (b / a))))
          hgt (hcont.mono hsub) fun t ht ↦
            hasDerivAt_tsallisLagrangianIntegrand_factor hq1 ha.ne'
              (hp₀0.trans ht.1) (ht.2.trans_le hp1)
        have hc0 : 0 < c := hp₀0.trans hc.1
        have hc1 : c < 1 := hc.2.trans_le hp1
        have hratio_lt : (1 - c) / c < (1 - p₀) / p₀ := by
          rw [div_lt_div_iff₀ hc0 hp₀0]
          linarith [hc.1]
        have hrpow_lt : ((1 - p₀) / p₀) ^ (q - 1) < ((1 - c) / c) ^ (q - 1) :=
          Real.rpow_lt_rpow_of_neg (div_pos (sub_pos.mpr hc1) hc0) hratio_lt hq1_neg
        have hdiff_pos : 0 < ((1 - c) / c) ^ (q - 1) - (1 - (1 - q) * (b / a)) := by
          linarith [hratio₀]
        have hpref_neg : (a * q / (q - 1)) * c ^ (q - 1) < 0 :=
          mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (mul_pos ha hq) hq1_neg)
            (Real.rpow_pos_of_pos hc0 (q - 1))
        have hslope_neg : (F p - F p₀) / (p - p₀) < 0 := by
          rw [← hslope]
          exact mul_neg_of_neg_of_pos hpref_neg hdiff_pos
        have hnum_neg : F p - F p₀ < 0 := (div_neg_iff.mp hslope_neg).elim
          (fun h ↦ absurd h.2 (sub_pos.mpr hgt).not_gt) (fun h ↦ h.1)
        linarith
    · have hq1_pos : 0 < q - 1 := sub_pos.mpr hq_gt
      rcases lt_trichotomy p p₀ with hlt | rfl | hgt
      · have hsub : Set.Icc p p₀ ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hp0 hp₀1.le
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
          (fun t ↦ (a * q / (q - 1)) * t ^ (q - 1) *
            (((1 - t) / t) ^ (q - 1) - (1 - (1 - q) * (b / a))))
          hlt (hcont.mono hsub) fun t ht ↦
            hasDerivAt_tsallisLagrangianIntegrand_factor hq1 ha.ne'
              (hp0.trans_lt ht.1) (ht.2.trans hp₀1)
        have hc0 : 0 < c := hp0.trans_lt hc.1
        have hratio_lt : (1 - p₀) / p₀ < (1 - c) / c := by
          rw [div_lt_div_iff₀ hp₀0 hc0]
          linarith [hc.2]
        have hrpow_lt : ((1 - p₀) / p₀) ^ (q - 1) < ((1 - c) / c) ^ (q - 1) :=
          Real.rpow_lt_rpow (div_pos (sub_pos.mpr hp₀1) hp₀0).le hratio_lt hq1_pos
        have hdiff_pos : 0 < ((1 - c) / c) ^ (q - 1) - (1 - (1 - q) * (b / a)) := by
          linarith [hratio₀]
        have hpref_pos : 0 < (a * q / (q - 1)) * c ^ (q - 1) :=
          mul_pos (div_pos (mul_pos ha hq) hq1_pos) (Real.rpow_pos_of_pos hc0 (q - 1))
        have hslope_pos : 0 < (F p₀ - F p) / (p₀ - p) := by
          rw [← hslope]
          exact mul_pos hpref_pos hdiff_pos
        have hnum_pos : 0 < F p₀ - F p := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hslope_pos
        linarith
      · exact le_rfl
      · have hsub : Set.Icc p₀ p ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hp₀0.le hp1
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
          (fun t ↦ (a * q / (q - 1)) * t ^ (q - 1) *
            (((1 - t) / t) ^ (q - 1) - (1 - (1 - q) * (b / a))))
          hgt (hcont.mono hsub) fun t ht ↦
            hasDerivAt_tsallisLagrangianIntegrand_factor hq1 ha.ne'
              (hp₀0.trans ht.1) (ht.2.trans_le hp1)
        have hc0 : 0 < c := hp₀0.trans hc.1
        have hc1 : c < 1 := hc.2.trans_le hp1
        have hratio_lt : (1 - c) / c < (1 - p₀) / p₀ := by
          rw [div_lt_div_iff₀ hc0 hp₀0]
          linarith [hc.1]
        have hrpow_lt : ((1 - c) / c) ^ (q - 1) < ((1 - p₀) / p₀) ^ (q - 1) :=
          Real.rpow_lt_rpow (div_pos (sub_pos.mpr hc1) hc0).le hratio_lt hq1_pos
        have hdiff_neg : ((1 - c) / c) ^ (q - 1) - (1 - (1 - q) * (b / a)) < 0 := by
          linarith [hratio₀]
        have hpref_pos : 0 < (a * q / (q - 1)) * c ^ (q - 1) :=
          mul_pos (div_pos (mul_pos ha hq) hq1_pos) (Real.rpow_pos_of_pos hc0 (q - 1))
        have hslope_neg : (F p - F p₀) / (p - p₀) < 0 := by
          rw [← hslope]
          exact mul_neg_of_pos_of_neg hpref_pos hdiff_neg
        have hnum_neg : F p - F p₀ < 0 := (div_neg_iff.mp hslope_neg).elim
          (fun h ↦ absurd h.2 (sub_pos.mpr hgt).not_gt) (fun h ↦ h.1)
        linarith

/-- **Global constrained maximization of conditional Tsallis entropy**: for any $q > 0$,
$c_N > 0$, $D \ge 0$, pair-distance density $f$ positive a.e. on $[0, D]$ (including densities
vanishing at the endpoints such as the 3D unit-ball density), and any $[0, 1]$-valued connection
function $g$ satisfying the $L$ power-moment constraints
$\int_0^D \theta_\ell(x) g(x)^q\,dx = k_\ell$ shared by the Euler–Lagrange profile
$\tilde{g}(x) = \tilde{g}(\psi(x))$ with $1 - (1 - q)\psi(x) > 0$ a.e. on $[0, D]$, we have
$c_N \int_0^D f(x) h_q(g(x))\,dx \le c_N \int_0^D f(x) h_q(\tilde{g}(x))\,dx$. -/
theorem integral_binTsallisEntropy_le_of_constraints
    {q cN D : ℝ} (hq : 0 < q) (hcN : 0 < cN) (hD : 0 ≤ D)
    {f : ℝ → ℝ} (hf_pos : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 D)), 0 < f x)
    {L : ℕ} (lam : Fin L → ℝ) (theta : Fin L → ℝ → ℝ)
    (hpos : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 D)),
      0 < 1 - (1 - q) * lagrangePsi cN f lam theta x)
    (k : Fin L → ℝ)
    {g gTilde : ℝ → ℝ}
    (hg_range : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 D)), g x ∈ Set.Icc (0 : ℝ) 1)
    (hgTilde_eq : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 D)),
      gTilde x = maxTsallisConnectionProb q (lagrangePsi cN f lam theta x))
    (hg_constr : ∀ l : Fin L, ∫ x in (0 : ℝ)..D, theta l x * g x ^ q = k l)
    (hgTilde_constr : ∀ l : Fin L, ∫ x in (0 : ℝ)..D, theta l x * gTilde x ^ q = k l)
    (hint_g : IntervalIntegrable (fun x ↦ f x * InformationTheory.binTsallisEntropy q (g x))
      MeasureTheory.volume 0 D)
    (hint_gTilde : IntervalIntegrable
      (fun x ↦ f x * InformationTheory.binTsallisEntropy q (gTilde x))
      MeasureTheory.volume 0 D)
    (hint_th_g : ∀ l, IntervalIntegrable (fun x ↦ theta l x * g x ^ q)
      MeasureTheory.volume 0 D)
    (hint_th_gTilde : ∀ l, IntervalIntegrable (fun x ↦ theta l x * gTilde x ^ q)
      MeasureTheory.volume 0 D) :
    cN * ∫ x in (0 : ℝ)..D, f x * InformationTheory.binTsallisEntropy q (g x) ≤
      cN * ∫ x in (0 : ℝ)..D, f x * InformationTheory.binTsallisEntropy q (gTilde x) := by
  let Φ₁ : ℝ → ℝ := fun x ↦
    cN * (f x * InformationTheory.binTsallisEntropy q (g x)) -
      ∑ l : Fin L, lam l * (theta l x * g x ^ q)
  let Φ₂ : ℝ → ℝ := fun x ↦
    cN * (f x * InformationTheory.binTsallisEntropy q (gTilde x)) -
      ∑ l : Fin L, lam l * (theta l x * gTilde x ^ q)
  have hint_sum₁ : IntervalIntegrable (fun x ↦ ∑ l : Fin L, lam l * (theta l x * g x ^ q))
      MeasureTheory.volume 0 D := by
    convert IntervalIntegrable.sum Finset.univ fun l _ ↦ (hint_th_g l).const_mul (lam l) using 1
    ext x
    simp
  have hint_sum₂ : IntervalIntegrable (fun x ↦ ∑ l : Fin L, lam l * (theta l x * gTilde x ^ q))
      MeasureTheory.volume 0 D := by
    convert IntervalIntegrable.sum Finset.univ
      fun l _ ↦ (hint_th_gTilde l).const_mul (lam l) using 1
    ext x
    simp
  have hint_Φ₁ : IntervalIntegrable Φ₁ MeasureTheory.volume 0 D :=
    (hint_g.const_mul cN).sub hint_sum₁
  have hint_Φ₂ : IntervalIntegrable Φ₂ MeasureTheory.volume 0 D :=
    (hint_gTilde.const_mul cN).sub hint_sum₂
  have hmono : ∫ x in (0 : ℝ)..D, Φ₁ x ≤ ∫ x in (0 : ℝ)..D, Φ₂ x := by
    refine intervalIntegral.integral_mono_ae_restrict hD hint_Φ₁ hint_Φ₂ ?_
    filter_upwards [hf_pos, hpos, hg_range, hgTilde_eq] with x hfx hxpos hgx hgt
    have ha : 0 < cN * f x := mul_pos hcN hfx
    have hpsi : (∑ l : Fin L, lam l * theta l x) / (cN * f x) =
        lagrangePsi cN f lam theta x := by
      rw [lagrangePsi_def]
      ring
    have hxpos' : 0 < 1 - (1 - q) * ((∑ l : Fin L, lam l * theta l x) / (cN * f x)) := by
      rwa [hpsi]
    have hpt := tsallisLagrangianIntegrand_le hq ha hxpos' hgx.1 hgx.2
    rw [hpsi, ← hgt] at hpt
    have h1 : Φ₁ x = (cN * f x) * InformationTheory.binTsallisEntropy q (g x) -
        (∑ l : Fin L, lam l * theta l x) * g x ^ q := by
      dsimp only [Φ₁]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    have h2 : Φ₂ x = (cN * f x) * InformationTheory.binTsallisEntropy q (gTilde x) -
        (∑ l : Fin L, lam l * theta l x) * gTilde x ^ q := by
      dsimp only [Φ₂]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    linarith
  have hint_eq₁ : ∫ x in (0 : ℝ)..D, Φ₁ x =
      cN * (∫ x in (0 : ℝ)..D, f x * InformationTheory.binTsallisEntropy q (g x)) -
        ∑ l : Fin L, lam l * k l := by
    dsimp only [Φ₁]
    rw [intervalIntegral.integral_sub (hint_g.const_mul cN) hint_sum₁,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun l _ ↦ (hint_th_g l).const_mul (lam l)]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hg_constr l]
  have hint_eq₂ : ∫ x in (0 : ℝ)..D, Φ₂ x =
      cN * (∫ x in (0 : ℝ)..D, f x * InformationTheory.binTsallisEntropy q (gTilde x)) -
        ∑ l : Fin L, lam l * k l := by
    dsimp only [Φ₂]
    rw [intervalIntegral.integral_sub (hint_gTilde.const_mul cN) hint_sum₂,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun l _ ↦ (hint_th_gTilde l).const_mul (lam l)]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hgTilde_constr l]
  linarith

private lemma tendsto_rpow_one_sub_div_sub_one (psi : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ (1 - (1 - q) * psi) ^ (1 / (q - 1)))
      (nhdsWithin 1 {1}ᶜ) (nhds (Real.exp psi)) := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t * psi)
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 + t * psi) (0 + 1 * psi) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id 0).mul_const psi)
  rw [zero_add, one_mul] at hd_inner
  have hd_log : HasDerivAt φ (1⁻¹ * psi) 0 :=
    (Real.hasDerivAt_log one_ne_zero).comp_of_eq 0 hd_inner (by ring)
  rw [inv_one, one_mul] at hd_log
  have hslope : Filter.Tendsto (fun t : ℝ ↦ Real.log (1 + t * psi) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds psi) := by
    have hs := hd_log.tendsto_slope_zero
    convert hs using 2 with t
    simp [φ, div_eq_inv_mul]
  have hsub : Filter.Tendsto (fun q : ℝ ↦ q - 1) (nhdsWithin 1 {1}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun q : ℝ ↦ q - 1) 1 :=
        (continuous_id.sub continuous_const).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sub_ne_zero.mpr hq
  have hexp : Filter.Tendsto
      (fun q : ℝ ↦ Real.exp (Real.log (1 + (q - 1) * psi) / (q - 1)))
      (nhdsWithin 1 {1}ᶜ) (nhds (Real.exp psi)) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hslope.comp hsub)
  refine hexp.congr' ?_
  have hcont : ContinuousAt (fun q : ℝ ↦ 1 - (1 - q) * psi) 1 :=
    (continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)).continuousAt
  have hpos_ev : ∀ᶠ q in nhdsWithin (1 : ℝ) {1}ᶜ, 0 < 1 - (1 - q) * psi := by
    have h1 : (0 : ℝ) < 1 - (1 - 1) * psi := by norm_num
    exact nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds h1))
  filter_upwards [hpos_ev] with q hq
  rw [Real.rpow_def_of_pos hq]
  congr 1
  have h1q : 1 - (1 - q) * psi = 1 + (q - 1) * psi := by ring
  rw [h1q]
  ring

/-- **Punctured Shannon limit of the algebraic Tsallis connection probability**: as $q \to 1$
through $q \ne 1$, $\frac{1}{(1 - (1 - q)\psi)^{1/(q - 1)} + 1} \to \frac{1}{e^{\psi} + 1}$. -/
theorem tendsto_rawMaxTsallisConnectionProb_one (psi : ℝ) :
    Filter.Tendsto
      (fun q : ℝ ↦ 1 / ((1 - (1 - q) * psi) ^ (1 / (q - 1)) + 1))
      (nhdsWithin 1 {1}ᶜ) (nhds (maxShannonConnectionProb psi)) := by
  rw [maxShannonConnectionProb_def]
  have hadd : Filter.Tendsto (fun q : ℝ ↦ (1 - (1 - q) * psi) ^ (1 / (q - 1)) + 1)
      (nhdsWithin 1 {1}ᶜ) (nhds (Real.exp psi + 1)) :=
    (tendsto_rpow_one_sub_div_sub_one psi).add tendsto_const_nhds
  exact tendsto_const_nhds.div hadd (by positivity)

/-- **Shannon limit of the maximizing Tsallis connection probability**: for every
$\psi \in \mathbb{R}$, $\lim_{q \to 1} \tilde{g}_q(\psi) = \frac{1}{e^{\psi} + 1}$. -/
theorem tendsto_maxTsallisConnectionProb_one (psi : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ maxTsallisConnectionProb q psi) (nhds 1)
      (nhds (maxShannonConnectionProb psi)) := by
  have hwithin : ContinuousWithinAt (fun q : ℝ ↦ maxTsallisConnectionProb q psi) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, maxTsallisConnectionProb_one]
    refine (tendsto_rawMaxTsallisConnectionProb_one psi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (maxTsallisConnectionProb_of_ne_one hq psi).symm
  simpa [ContinuousAt, maxTsallisConnectionProb_one] using continuousWithinAt_compl_self.mp hwithin

end OptimizationAndLimit

end Papers.arxiv_2502_13225
