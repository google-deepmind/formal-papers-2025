module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Shyntar, Thomas Hillen, "First
   and Second Moments and Fractional Anisotropy of General von Mises-Fisher and Peanut
   Distributions", arXiv:2503.09851 (v1), https://arxiv.org/abs/2503.09851. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMisesFisher.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import TauCeti.Probability.Distributions.VonMisesFisher.Moments
import TauCeti.Probability.Distributions.VonMisesFisher.Normalizer
import TauCeti.Probability.Distributions.VonMisesFisher.OneDimensional

/-!
# Moments of Unimodal and Bimodal von Mises–Fisher Distributions

This module formalizes the first and second moments, covariance matrices, bimodal mixtures, and
three-dimensional hyperbolic-cotangent specializations of the $n$-dimensional von Mises–Fisher
distribution on the unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2503_09851.integral_coe_vmf`: expectation of the unimodal von Mises–Fisher
  distribution in any positive dimension $n \ge 1$ and concentration $k > 0$.
* `Papers.arxiv_2503_09851.covMatrix_vmf`: variance-covariance matrix of the unimodal von
  Mises–Fisher distribution in dimension $n \ge 1$ and concentration $k > 0$.
* `Papers.arxiv_2503_09851.bimodalVonMisesFisherMeasure`: symmetric two-component mixture
  $\frac{1}{2}\mu_{\mathrm{vMF}}(u, k) + \frac{1}{2}\mu_{\mathrm{vMF}}(-u, k)$ on the unit sphere.
* `Papers.arxiv_2503_09851.integral_coe_bimodalVonMisesFisherMeasure` and
  `Papers.arxiv_2503_09851.covMatrix_bimodalVonMisesFisherMeasure`: vanishing expectation and
  variance-covariance matrix of the bimodal von Mises–Fisher distribution.
* `Papers.arxiv_2503_09851.besselI_three_halves_div_one_half`,
  `Papers.arxiv_2503_09851.besselI_five_halves_div_one_half_sub_sq`,
  `Papers.arxiv_2503_09851.integral_coe_vmf_three`, and
  `Papers.arxiv_2503_09851.covMatrix_vmf_three`: half-integer Bessel identities and
  three-dimensional $\coth$ moment formulas.

## Source correspondence

Compiled source `main.tex` (`arXiv:2503.09851v1`), Section 2:
* Density Eq. (2) (`main.tex:185-187`) via
  `TauCeti.Probability.vonMisesFisherMeasure_eq_withDensity_besselI`.
* Theorem 2.1, Eqs. (9)–(10) (`main.tex:232-238`).
* Lemma 2.2, Eq. (22) (`main.tex:329-339`).
* Three-dimensional example Eqs. (23)–(24) (`main.tex:346-361`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2503_09851

section BesselHelpers

private lemma sinh_pos_of_pos {k : ℝ} (hk : 0 < k) : 0 < Real.sinh k := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-k) < Real.exp k := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Adjacent modified Bessel ratio identity
`I_{ν+1}(k) / I_{ν-1}(k) = 1 - (2 ν / k) * (I_ν(k) / I_{ν-1}(k))` for `k ≠ 0` and
`I_{ν-1}(k) ≠ 0`. -/
theorem besselI_add_one_div_sub_one (ν k : ℝ) (hk : k ≠ 0) (hI : besselI (ν - 1) k ≠ 0) :
    besselI (ν + 1) k / besselI (ν - 1) k =
      1 - 2 * ν / k * (besselI ν k / besselI (ν - 1) k) := by
  have hrec := besselI_sub_besselI ν hk
  have h1 : besselI (ν + 1) k = besselI (ν - 1) k - 2 * ν / k * besselI ν k := by linarith
  rw [h1, sub_div, div_self hI, mul_div_assoc]

/-- Half-integer Bessel ratio identity `I_{3/2}(k) / I_{1/2}(k) = coth k - 1 / k` for `k > 0`. -/
theorem besselI_three_halves_div_one_half {k : ℝ} (hk : 0 < k) :
    besselI (3 / 2 : ℝ) k / besselI (1 / 2 : ℝ) k = Real.cosh k / Real.sinh k - 1 / k := by
  have hsinh : Real.sinh k ≠ 0 := (sinh_pos_of_pos hk).ne'
  have hsqrt : Real.sqrt (2 / (Real.pi * k)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrec := besselI_sub_besselI (1 / 2 : ℝ) hk.ne'
  have h32 : besselI (3 / 2 : ℝ) k = besselI (-1 / 2 : ℝ) k - (1 / k) * besselI (1 / 2 : ℝ) k := by
    have hsub : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
    have hadd : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [hsub, hadd] at hrec
    linarith
  rw [h32, sub_div, mul_div_cancel_right₀ _ ((besselI_pos (by norm_num) hk).ne'),
    besselI_neg_one_half hk, besselI_one_half hk]
  field_simp

/-- Half-integer Bessel identity
`I_{5/2}(k) / I_{1/2}(k) - (I_{3/2}(k) / I_{1/2}(k))^2 = 1 - coth k / k + 2 / k^2 - coth^2 k`
for `k > 0`. -/
theorem besselI_five_halves_div_one_half_sub_sq {k : ℝ} (hk : 0 < k) :
    besselI (5 / 2 : ℝ) k / besselI (1 / 2 : ℝ) k -
        (besselI (3 / 2 : ℝ) k / besselI (1 / 2 : ℝ) k) ^ 2 =
      1 - (Real.cosh k / Real.sinh k) / k + 2 / k ^ 2 -
        (Real.cosh k / Real.sinh k) ^ 2 := by
  have hI : besselI (1 / 2 : ℝ) k ≠ 0 := (besselI_pos (by norm_num) hk).ne'
  have hrec : besselI (5 / 2 : ℝ) k = besselI (1 / 2 : ℝ) k - (3 / k) * besselI (3 / 2 : ℝ) k := by
    have h := besselI_sub_besselI (3 / 2 : ℝ) hk.ne'
    have hsub : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    have hadd : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
    rw [hsub, hadd] at h
    linarith
  rw [hrec, sub_div, div_self hI, mul_div_assoc, besselI_three_halves_div_one_half hk]
  ring

private lemma besselI_half_ratio_eq_tanh {k : ℝ} (hk : 0 < k) :
    besselI ((1 : ℕ) / 2 : ℝ) k / besselI ((1 : ℕ) / 2 - 1 : ℝ) k = Real.tanh k := by
  have hsinh : Real.sinh k ≠ 0 := (sinh_pos_of_pos hk).ne'
  have hcosh : Real.cosh k ≠ 0 := (Real.cosh_pos k).ne'
  have hsqrt : Real.sqrt (2 / (Real.pi * k)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hm : (1 : ℝ) / 2 - 1 = -1 / 2 := by norm_num
  rw [Nat.cast_one, hm, besselI_one_half hk, besselI_neg_one_half hk, Real.tanh_eq_sinh_div_cosh]
  field_simp

end BesselHelpers

section UnimodalVMF

/-- The expectation of the $n$-dimensional unimodal von Mises–Fisher distribution
`TauCeti.Probability.vonMisesFisherMeasure u k` for `1 ≤ n` and `0 < k` equals
`(I_{n/2}(k) / I_{n/2 - 1}(k)) • u`. -/
theorem integral_coe_vmf {n : ℕ} (hn : 1 ≤ n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {k : ℝ} (hk : 0 < k) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (x : EuclideanSpace ℝ (Fin n))
        ∂TauCeti.Probability.vonMisesFisherMeasure u k =
      (besselI ((n : ℝ) / 2) k / besselI ((n : ℝ) / 2 - 1) k) •
        (u : EuclideanSpace ℝ (Fin n)) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have hu0 : (u : EuclideanSpace ℝ (Fin 1)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hspan : Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin 1))} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu0).trans hdim.symm)
    have hdecomp (w : EuclideanSpace ℝ (Fin 1)) :
        w = ⟪(u : EuclideanSpace ℝ (Fin 1)), w⟫ • (u : EuclideanSpace ℝ (Fin 1)) := by
      have hwmem : w ∈ Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin 1))} :=
        hspan ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hwmem with ⟨c, hc⟩
      rw [← hc]
      simp [real_inner_smul_right, hu1]
    apply ext_inner_left ℝ
    intro w
    have hint : Integrable ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
        EuclideanSpace ℝ (Fin 1)) (TauCeti.Probability.vonMisesFisherMeasure u k) :=
      Continuous.integrable_of_hasCompactSupport continuous_subtype_val
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_inner hint, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg u hk.le]
    conv_lhs => rw [hdecomp w]
    simp_rw [real_inner_smul_left]
    rw [integral_const_mul,
      TauCeti.Probability.integral_inner_vonMisesFisherNaturalMeasure_of_finrank_eq_one hdim _ u]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one,
      real_inner_smul_right, besselI_half_ratio_eq_tanh hk]
    rw [real_inner_comm w (u : EuclideanSpace ℝ (Fin 1))]
    ring
  · have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]
      omega
    simpa [finrank_euclideanSpace_fin] using
      TauCeti.Probability.integral_coe_vonMisesFisherMeasure hd u hk

/-- Bilinear covariance of two linear observables under the $n$-dimensional unimodal von
Mises–Fisher distribution (`1 ≤ n`, `0 < k`): `cov(⟪a, X⟫, ⟪b, X⟫) =
(I_{n/2}(k) / (k I_{n/2-1}(k))) ⟪a, b⟫ +
(I_{n/2+1}(k) / I_{n/2-1}(k) - (I_{n/2}(k) / I_{n/2-1}(k))^2) ⟪u, a⟫ ⟪u, b⟫`. -/
theorem covariance_inner_vmf {n : ℕ} (hn : 1 ≤ n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {k : ℝ} (hk : 0 < k)
    (a b : EuclideanSpace ℝ (Fin n)) :
    cov[fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ⟪a, (x : EuclideanSpace ℝ (Fin n))⟫,
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ⟪b, (x : EuclideanSpace ℝ (Fin n))⟫;
        TauCeti.Probability.vonMisesFisherMeasure u k] =
      besselI ((n : ℝ) / 2) k / (k * besselI ((n : ℝ) / 2 - 1) k) * ⟪a, b⟫ +
        (besselI ((n : ℝ) / 2 + 1) k / besselI ((n : ℝ) / 2 - 1) k -
          (besselI ((n : ℝ) / 2) k / besselI ((n : ℝ) / 2 - 1) k) ^ 2) *
          ⟪(u : EuclideanSpace ℝ (Fin n)), a⟫ * ⟪(u : EuclideanSpace ℝ (Fin n)), b⟫ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hI : besselI ((n : ℝ) / 2 - 1) k ≠ 0 :=
    (besselI_pos (by linarith) hk).ne'
  have hrec := besselI_add_one_div_sub_one ((n : ℝ) / 2) k hk.ne' hI
  have h2nu : 2 * ((n : ℝ) / 2) / k = (n : ℝ) / k := by ring
  rw [h2nu] at hrec
  by_cases hn1 : n = 1
  · subst hn1
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have hu0 : (u : EuclideanSpace ℝ (Fin 1)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hspan : Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin 1))} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu0).trans hdim.symm)
    have hdecomp (w : EuclideanSpace ℝ (Fin 1)) :
        w = ⟪(u : EuclideanSpace ℝ (Fin 1)), w⟫ • (u : EuclideanSpace ℝ (Fin 1)) := by
      have hwmem : w ∈ Submodule.span ℝ {(u : EuclideanSpace ℝ (Fin 1))} :=
        hspan ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hwmem with ⟨c, hc⟩
      rw [← hc]
      simp [real_inner_smul_right, hu1]
    have hvar := TauCeti.Probability.variance_inner_vonMisesFisherNaturalMeasure_of_finrank_eq_one
      hdim (k • (u : EuclideanSpace ℝ (Fin 1))) u
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one] at hvar
    have : IsProbabilityMeasure (TauCeti.Probability.vonMisesFisherMeasure u k) :=
      TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure u hk.le
    have hcov_u :
        cov[fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
              ⟪(u : EuclideanSpace ℝ (Fin 1)), (x : EuclideanSpace ℝ (Fin 1))⟫,
            fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
              ⟪(u : EuclideanSpace ℝ (Fin 1)), (x : EuclideanSpace ℝ (Fin 1))⟫;
            TauCeti.Probability.vonMisesFisherMeasure u k] = 1 - Real.tanh k ^ 2 := by
      rw [TauCeti.Probability.vonMisesFisherMeasure_of_nonneg u hk.le,
        covariance_self (by fun_prop)]
      exact hvar
    have hab : ⟪a, b⟫ =
        ⟪(u : EuclideanSpace ℝ (Fin 1)), a⟫ * ⟪(u : EuclideanSpace ℝ (Fin 1)), b⟫ := by
      conv_lhs => rw [hdecomp a, hdecomp b]
      simp [real_inner_smul_left, real_inner_smul_right, hu1]
      ring
    have hm (w : EuclideanSpace ℝ (Fin 1)) :
        MemLp (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
          ⟪w, (x : EuclideanSpace ℝ (Fin 1))⟫) 2
          (TauCeti.Probability.vonMisesFisherMeasure u k) :=
      Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    have hcov_ab :
        cov[fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ ⟪a, (x : EuclideanSpace ℝ (Fin 1))⟫,
            fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ ⟪b, (x : EuclideanSpace ℝ (Fin 1))⟫;
            TauCeti.Probability.vonMisesFisherMeasure u k] =
          ⟪(u : EuclideanSpace ℝ (Fin 1)), a⟫ * ⟪(u : EuclideanSpace ℝ (Fin 1)), b⟫ *
            (1 - Real.tanh k ^ 2) := by
      rw [covariance_eq_sub (hm a) (hm b)]
      rw [covariance_eq_sub (hm _) (hm _)] at hcov_u
      have h1 : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
          ⟪a, (x : EuclideanSpace ℝ (Fin 1))⟫ * ⟪b, (x : EuclideanSpace ℝ (Fin 1))⟫) =
          fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
            (⟪(u : EuclideanSpace ℝ (Fin 1)), a⟫ * ⟪(u : EuclideanSpace ℝ (Fin 1)), b⟫) *
              (⟪(u : EuclideanSpace ℝ (Fin 1)), (x : EuclideanSpace ℝ (Fin 1))⟫ *
                ⟪(u : EuclideanSpace ℝ (Fin 1)), (x : EuclideanSpace ℝ (Fin 1))⟫) := by
        funext x
        conv_lhs => rw [hdecomp a, hdecomp b]
        simp only [real_inner_smul_left]
        ring
      have h2 (w : EuclideanSpace ℝ (Fin 1)) :
          ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
              ⟪w, (x : EuclideanSpace ℝ (Fin 1))⟫
              ∂TauCeti.Probability.vonMisesFisherMeasure u k =
            ⟪(u : EuclideanSpace ℝ (Fin 1)), w⟫ *
              ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
                ⟪(u : EuclideanSpace ℝ (Fin 1)), (x : EuclideanSpace ℝ (Fin 1))⟫
                ∂TauCeti.Probability.vonMisesFisherMeasure u k := by
        have hw : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
            ⟪w, (x : EuclideanSpace ℝ (Fin 1))⟫) =
            fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
              ⟪(u : EuclideanSpace ℝ (Fin 1)), w⟫ *
                ⟪(u : EuclideanSpace ℝ (Fin 1)), (x : EuclideanSpace ℝ (Fin 1))⟫ := by
          funext x
          conv_lhs => rw [hdecomp w]
          rw [real_inner_smul_left]
        rw [hw, integral_const_mul]
      simp only [Pi.mul_apply] at hcov_u ⊢
      rw [h1, integral_const_mul, h2 a, h2 b]
      linear_combination (⟪(u : EuclideanSpace ℝ (Fin 1)), a⟫ *
        ⟪(u : EuclideanSpace ℝ (Fin 1)), b⟫) * hcov_u
    have hm' : ((1 : ℝ) - 2) / 2 = -1 / 2 := by norm_num
    have hratio1 : besselI (1 / 2 : ℝ) k / besselI (-1 / 2 : ℝ) k = Real.tanh k := by
      convert besselI_half_ratio_eq_tanh hk using 2 <;> norm_num
    rw [hcov_ab, hab, hrec, besselI_half_ratio_eq_tanh hk, Nat.cast_one]
    field_simp [hk.ne']
    rw [hm', hratio1]
    ring
  · have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]
      omega
    have hcov := TauCeti.Probability.covariance_inner_vonMisesFisherMeasure hd u hk a b
    simp only [finrank_euclideanSpace_fin] at hcov
    rw [hcov, hrec]
    field_simp [hk.ne']

/-- The variance-covariance matrix of the $n$-dimensional unimodal von Mises–Fisher distribution
(`1 ≤ n`, `0 < k`) is `(I_{n/2}(k) / (k I_{n/2-1}(k))) • 1 +
(I_{n/2+1}(k) / I_{n/2-1}(k) - (I_{n/2}(k) / I_{n/2-1}(k))^2) • vecMulVec u u`. -/
theorem covMatrix_vmf {n : ℕ} (hn : 1 ≤ n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {k : ℝ} (hk : 0 < k) :
    TauCeti.covMatrix ((TauCeti.Probability.vonMisesFisherMeasure u k).map
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))) =
      (besselI ((n : ℝ) / 2) k / (k * besselI ((n : ℝ) / 2 - 1) k)) •
          (1 : Matrix (Fin n) (Fin n) ℝ) +
        (besselI ((n : ℝ) / 2 + 1) k / besselI ((n : ℝ) / 2 - 1) k -
          (besselI ((n : ℝ) / 2) k / besselI ((n : ℝ) / 2 - 1) k) ^ 2) •
          Matrix.vecMulVec (u : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) := by
  classical
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  have hi : ((fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ∘
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪EuclideanSpace.single i (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫ := by
    funext x
    simp [EuclideanSpace.inner_single_left]
  have hj : ((fun z : EuclideanSpace ℝ (Fin n) ↦ z j) ∘
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪EuclideanSpace.single j (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫ := by
    funext x
    simp [EuclideanSpace.inner_single_left]
  rw [hi, hj, covariance_inner_vmf hn u hk]
  simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
    PiLp.single_apply, one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, eq_comm]
  ring

end UnimodalVMF

section BimodalVMF

section MeasureDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The bimodal von Mises–Fisher distribution on the unit sphere with axis `u` and concentration
`k`, defined as the symmetric two-component mixture
`(1 / 2) • vonMisesFisherMeasure u k + (1 / 2) • vonMisesFisherMeasure (-u) k`. -/
@[nolint defsWithUnderscore]
def bimodalVonMisesFisherMeasure (u : sphere (0 : E) 1) (k : ℝ) : Measure (sphere (0 : E) 1) :=
  (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure u k +
    (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure (-u) k

/-- Unfolding lemma for `bimodalVonMisesFisherMeasure`. -/
theorem bimodalVonMisesFisherMeasure_def (u : sphere (0 : E) 1) (k : ℝ) :
    bimodalVonMisesFisherMeasure u k =
      (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure u k +
        (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure (-u) k := by
  rw [bimodalVonMisesFisherMeasure]

instance isFiniteMeasure_bimodalVonMisesFisherMeasure (u : sphere (0 : E) 1) (k : ℝ) :
    IsFiniteMeasure (bimodalVonMisesFisherMeasure u k) := by
  refine ⟨?_⟩
  rw [bimodalVonMisesFisherMeasure_def, add_apply, smul_apply, smul_apply]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _),
      ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)⟩

/-- For nonnegative concentration `0 ≤ k`, `bimodalVonMisesFisherMeasure u k` is a probability
measure on the unit sphere. -/
theorem isProbabilityMeasure_bimodalVonMisesFisherMeasure (u : sphere (0 : E) 1) {k : ℝ}
    (hk : 0 ≤ k) : IsProbabilityMeasure (bimodalVonMisesFisherMeasure u k) where
  measure_univ := by
    have : IsProbabilityMeasure (TauCeti.Probability.vonMisesFisherMeasure u k) :=
      TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure u hk
    have : IsProbabilityMeasure (TauCeti.Probability.vonMisesFisherMeasure (-u) k) :=
      TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure (-u) hk
    simp [bimodalVonMisesFisherMeasure_def, ENNReal.inv_two_add_inv_two]

private lemma smul_withDensity_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0∞)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    c • μ.withDensity f = μ.withDensity (fun x ↦ c * f x) := by
  ext s hs
  rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    lintegral_const_mul _ hf]

/-- In dimension `d ≥ 2` and `k > 0`, `bimodalVonMisesFisherMeasure u k` has density
`(k^(d/2 - 1) / (2 * (2π)^(d/2) * I_{d/2-1}(k))) * (exp(k ⟪u, x⟫) + exp(-k ⟪u, x⟫))`
with respect to the spherical surface measure `(volume : Measure E).toSphere`. -/
theorem bimodalVonMisesFisherMeasure_eq_withDensity_toSphere
    (hd : 2 ≤ Module.finrank ℝ E) (u : sphere (0 : E) 1) {k : ℝ} (hk : 0 < k) :
    bimodalVonMisesFisherMeasure u k = (volume : Measure E).toSphere.withDensity fun x ↦
      ENNReal.ofReal (k ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) /
        (2 * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          besselI ((Module.finrank ℝ E : ℝ) / 2 - 1) k) *
        (Real.exp (k * ⟪(u : E), (x : E)⟫) + Real.exp (-k * ⟪(u : E), (x : E)⟫))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hGb : 0 < Gamma ((Module.finrank ℝ E : ℝ) / 2) := Gamma_pos_of_pos (by linarith)
  have hI : 0 < besselI ((Module.finrank ℝ E : ℝ) / 2 - 1) k := besselI_pos (by linarith) hk
  have hunif : TauCeti.Probability.uniformSphereMeasure E =
      ENNReal.ofReal (Gamma ((Module.finrank ℝ E : ℝ) / 2) /
        (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2))) • (volume : Measure E).toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, TauCeti.toSphere_volume_apply_univ,
      ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  have hcomp (v : sphere (0 : E) 1) :
      (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure v k =
        (volume : Measure E).toSphere.withDensity fun x ↦
          ENNReal.ofReal (k ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) /
            (2 * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
              besselI ((Module.finrank ℝ E : ℝ) / 2 - 1) k) *
            Real.exp (k * ⟪(v : E), (x : E)⟫)) := by
    rw [TauCeti.Probability.vonMisesFisherMeasure_eq_withDensity_besselI hd v hk, hunif,
      withDensity_smul_measure, smul_withDensity_eq _ _ (by fun_prop),
      smul_withDensity_eq _ _ (by fun_prop)]
    congr 1 with x
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hzero : (2 - (Module.finrank ℝ E : ℝ)) / 2 +
        ((Module.finrank ℝ E : ℝ) - 2) / 2 = 0 := by ring
    have hrpow : k ^ ((2 - (Module.finrank ℝ E : ℝ)) / 2) *
        k ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) = 1 := by
      rw [← Real.rpow_add hk, hzero, Real.rpow_zero]
    rw [div_rpow hk.le zero_le_two, mul_rpow zero_le_two Real.pi_pos.le, rpow_sub two_pos,
      rpow_one]
    field_simp
    rw [hrpow]
  rw [bimodalVonMisesFisherMeasure_def, hcomp u, hcomp (-u),
    ← withDensity_add_left (by fun_prop)]
  congr 1 with x
  dsimp only [Pi.add_apply]
  have hneg : ((-u : sphere (0 : E) 1) : E) = -(u : E) := rfl
  have h1 : 0 ≤ k ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) /
      (2 * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        besselI ((Module.finrank ℝ E : ℝ) / 2 - 1) k) *
      Real.exp (k * ⟪(u : E), (x : E)⟫) := by positivity
  have h2' : 0 ≤ k ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) /
      (2 * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        besselI ((Module.finrank ℝ E : ℝ) / 2 - 1) k) *
      Real.exp (k * ⟪(-(u : E)), (x : E)⟫) := by positivity
  simp only [hneg]
  rw [← ENNReal.ofReal_add h1 h2']
  congr 1
  simp only [inner_neg_left, mul_neg, neg_mul]
  ring

end MeasureDefs

/-- The expectation of the $n$-dimensional bimodal von Mises–Fisher distribution vanishes for all
`1 ≤ n` and `0 ≤ k`. -/
theorem integral_coe_bimodalVonMisesFisherMeasure {n : ℕ} (hn : 1 ≤ n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {k : ℝ} (hk : 0 ≤ k) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (x : EuclideanSpace ℝ (Fin n))
        ∂bimodalVonMisesFisherMeasure u k = 0 := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · let f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.neg ℝ
    set g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Subtype.map f fun x hx ↦ by simpa using hx
    have hg : Measurable g := f.continuous.measurable.subtype_map _
    have hmeas_eq :
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map g =
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
      f.map_uniformSphereMeasure
    have hunif : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (x : EuclideanSpace ℝ (Fin n))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 0 := by
      have hint : Integrable ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n))
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
        Continuous.integrable_of_hasCompactSupport continuous_subtype_val
          (HasCompactSupport.of_compactSpace _)
      have hint_map : Integrable ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n))
          ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map g) := by
        rwa [hmeas_eq]
      have h1 := integral_map
        (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
        hg.aemeasurable hint_map.aestronglyMeasurable
      rw [hmeas_eq] at h1
      have hg_val (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          (g x : EuclideanSpace ℝ (Fin n)) = -(x : EuclideanSpace ℝ (Fin n)) := rfl
      simp_rw [hg_val, integral_neg] at h1
      have h2 : (2 : ℝ) • ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (x : EuclideanSpace ℝ (Fin n))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have hzero (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        TauCeti.Probability.vonMisesFisherMeasure v 0 =
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      rw [TauCeti.Probability.vonMisesFisherMeasure_of_nonneg v le_rfl, zero_smul]
      exact TauCeti.Probability.vonMisesFisherNaturalMeasure_zero
    have hint : Integrable ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin n))
        ((1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
      (Continuous.integrable_of_hasCompactSupport continuous_subtype_val
        (HasCompactSupport.of_compactSpace _)).smul_measure (by norm_num)
    rw [bimodalVonMisesFisherMeasure_def, hzero u, hzero (-u),
      integral_add_measure hint hint, integral_smul_measure, hunif, smul_zero, add_zero]
  · have hint (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        Integrable ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))
          ((1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure v k) := by
      refine Integrable.smul_measure ?_ (by norm_num)
      rw [TauCeti.Probability.vonMisesFisherMeasure_of_nonneg v hk_pos.le]
      exact (TauCeti.Probability.memLp_coe_vonMisesFisherNaturalMeasure _ 1).integrable le_rfl
    rw [bimodalVonMisesFisherMeasure_def, integral_add_measure (hint u) (hint (-u)),
      integral_smul_measure, integral_smul_measure, integral_coe_vmf hn u hk_pos,
      integral_coe_vmf hn (-u) hk_pos]
    have hneg : ((-u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) =
        -(u : EuclideanSpace ℝ (Fin n)) := rfl
    rw [hneg]
    simp [smul_neg]

/-- The variance-covariance matrix of the $n$-dimensional bimodal von Mises–Fisher distribution
(`1 ≤ n`, `0 < k`) is
`(I_{n/2}(k) / (k I_{n/2-1}(k))) • 1 + (I_{n/2+1}(k) / I_{n/2-1}(k)) • vecMulVec u u`. -/
theorem covMatrix_bimodalVonMisesFisherMeasure {n : ℕ} (hn : 1 ≤ n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {k : ℝ} (hk : 0 < k) :
    TauCeti.covMatrix ((bimodalVonMisesFisherMeasure u k).map
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))) =
      (besselI ((n : ℝ) / 2) k / (k * besselI ((n : ℝ) / 2 - 1) k)) •
          (1 : Matrix (Fin n) (Fin n) ℝ) +
        (besselI ((n : ℝ) / 2 + 1) k / besselI ((n : ℝ) / 2 - 1) k) •
          Matrix.vecMulVec (u : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) := by
  classical
  have : IsProbabilityMeasure (bimodalVonMisesFisherMeasure u k) :=
    isProbabilityMeasure_bimodalVonMisesFisherMeasure u hk.le
  have hmean0 : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (x : EuclideanSpace ℝ (Fin n)) ∂bimodalVonMisesFisherMeasure u k = 0 :=
    integral_coe_bimodalVonMisesFisherMeasure hn u hk.le
  have hmean_coord (i : Fin n) :
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (x : EuclideanSpace ℝ (Fin n)) i ∂bimodalVonMisesFisherMeasure u k = 0 := by
    have hint : Integrable ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin n)) (bimodalVonMisesFisherMeasure u k) :=
      Continuous.integrable_of_hasCompactSupport continuous_subtype_val
        (HasCompactSupport.of_compactSpace _)
    have h := congrArg (EuclideanSpace.proj i) hmean0
    rw [← ContinuousLinearMap.integral_comp_comm _ hint, map_zero] at h
    exact h
  have hsec_vmf (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i j : Fin n) :
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j
        ∂TauCeti.Probability.vonMisesFisherMeasure v k =
      ((besselI ((n : ℝ) / 2) k / (k * besselI ((n : ℝ) / 2 - 1) k)) •
          (1 : Matrix (Fin n) (Fin n) ℝ) +
        (besselI ((n : ℝ) / 2 + 1) k / besselI ((n : ℝ) / 2 - 1) k) •
          Matrix.vecMulVec (v : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n))) i j := by
    have : IsProbabilityMeasure (TauCeti.Probability.vonMisesFisherMeasure v k) :=
      TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure v hk.le
    have hcov := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) (covMatrix_vmf hn v hk)
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
      covariance_eq_sub
        (Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
        (Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))]
      at hcov
    have hmean_v : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (x : EuclideanSpace ℝ (Fin n)) ∂TauCeti.Probability.vonMisesFisherMeasure v k =
        (besselI ((n : ℝ) / 2) k / besselI ((n : ℝ) / 2 - 1) k) •
          (v : EuclideanSpace ℝ (Fin n)) := integral_coe_vmf hn v hk
    have hcoord_v (r : Fin n) :
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (x : EuclideanSpace ℝ (Fin n)) r ∂TauCeti.Probability.vonMisesFisherMeasure v k =
        (besselI ((n : ℝ) / 2) k / besselI ((n : ℝ) / 2 - 1) k) *
          (v : EuclideanSpace ℝ (Fin n)) r := by
      have hint : Integrable ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n)) (TauCeti.Probability.vonMisesFisherMeasure v k) :=
        Continuous.integrable_of_hasCompactSupport continuous_subtype_val
          (HasCompactSupport.of_compactSpace _)
      have h := congrArg (EuclideanSpace.proj r) hmean_v
      rw [← ContinuousLinearMap.integral_comp_comm _ hint] at h
      simpa using h
    simp only [Function.comp_def, Pi.mul_apply, hcoord_v, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul] at hcov ⊢
    linarith
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
    covariance_eq_sub
      (Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
      (Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))]
  simp only [Function.comp_def, Pi.mul_apply, hmean_coord, mul_zero, sub_zero]
  have hint_sq (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j)
        ((1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure v k) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)).smul_measure (by norm_num)
  have hneg : ((-u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) =
      -(u : EuclideanSpace ℝ (Fin n)) := rfl
  rw [bimodalVonMisesFisherMeasure_def, integral_add_measure (hint_sq u) (hint_sq (-u)),
    integral_smul_measure, integral_smul_measure, hsec_vmf u i j, hsec_vmf (-u) i j, hneg]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.neg_apply, neg_mul_neg]
  ring

end BimodalVMF

section ThreeDimSpecialization

/-- Three-dimensional specialization of the unimodal von Mises–Fisher expectation (`k > 0`):
`E[q] = (coth k - 1 / k) • u`. -/
theorem integral_coe_vmf_three (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {k : ℝ} (hk : 0 < k) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (x : EuclideanSpace ℝ (Fin 3))
        ∂TauCeti.Probability.vonMisesFisherMeasure u k =
      (Real.cosh k / Real.sinh k - 1 / k) • (u : EuclideanSpace ℝ (Fin 3)) := by
  rw [integral_coe_vmf (by norm_num) u hk]
  norm_num [besselI_three_halves_div_one_half hk]

/-- Three-dimensional specialization of the unimodal von Mises–Fisher covariance matrix (`k > 0`):
`Var[q] = (coth k / k - 1 / k^2) • 1 + (1 - coth k / k + 2 / k^2 - coth^2 k) • vecMulVec u u`. -/
theorem covMatrix_vmf_three (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {k : ℝ} (hk : 0 < k) :
    TauCeti.covMatrix ((TauCeti.Probability.vonMisesFisherMeasure u k).map
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))) =
      ((Real.cosh k / Real.sinh k) / k - 1 / k ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (1 - (Real.cosh k / Real.sinh k) / k + 2 / k ^ 2 - (Real.cosh k / Real.sinh k) ^ 2) •
          Matrix.vecMulVec (u : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) := by
  rw [covMatrix_vmf (by norm_num) u hk]
  norm_num [div_mul_eq_div_div, sub_div]
  rw [div_right_comm, besselI_five_halves_div_one_half_sub_sq hk,
    besselI_three_halves_div_one_half hk]
  congr 1
  congr 1
  field_simp

end ThreeDimSpecialization

end Papers.arxiv_2503_09851
