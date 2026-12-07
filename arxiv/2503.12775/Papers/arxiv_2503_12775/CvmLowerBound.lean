module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Narimatsu, Tomoki Yamagami, "A
   study of the Antlion Random Walk", arXiv:2503.12775v3, https://arxiv.org/abs/2503.12775v3, DOI:
   https://doi.org/10.1088/1742-5468/ae0560. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12775.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2503_12775.GaussianDeviation
import Papers.arxiv_2503_12775.GaussianTail
import Papers.arxiv_2503_12775.QuarticComparison
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Antlion Random Walk: Unconditional Symmetric Cramér–von Mises Lower Bound (`arXiv:2503.12775`)

Complete proof (under standard Lean axioms) of Section 4's literal Cramér–von Mises lower bound for
the symmetric
Antlion Random Walk (`p = 1 / 2`) across the entire parameter range `0 < α < 1` and all positive
times `t > 0`:
`2 * ∫ u in Set.Iic (-1 / √(1 - α)), cdf (gaussianReal 0 1) u ^ 2 <`
`measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1)`.

As shown in `Papers.«arxiv-2503.12775».GaussianDeviation` (`erratum_susono_counterexample`), the
paper's original rationale that `(-∞, -1 / √(1 - α))` lies outside the support of `A_t^(α)` is
false in general (for instance at `α = 1 / 2`, `t = 3`). Nevertheless, the literal numerical
inequality in Section 4 (`00_paper_antlion.tex`, lines 763–765) holds unconditionally for all
symmetric Antlion Random Walks `(p : ℝ) = 1 / 2`, proved here by combining:

1. A direct support-gap Cramér–von Mises lower bound for `0 ≤ α < 1 / 2` (valid for arbitrary
   `p : unitInterval`) via `|A_t^(α)| ≥ (1 - 2α) * √((1 + α) / (1 - α))`.
2. Certified rational verification across `0 < α ≤ 3 / 10` (3 gap intervals) and
   `3 / 10 ≤ α ≤ 93 / 100` (94 truncated-quartic cells via
   `ProbabilityTheory.arwStandardized_cvmDist_ge_quartic_ratio`).
3. An analytic asymptotic comparison for `93 / 100 ≤ α < 1`.

## Main declarations

- `ProbabilityTheory.arw_gap_cvmDist_ge`
- `ProbabilityTheory.arwStandardized_cvmDist_gt_two_mul_integral_symm`

## Source correspondence

Specification file: `00_paper_antlion.tex`:
- Section 4 (`\label{discussions}`, lines 762–765), symmetric ARW (`(p : ℝ) = 1 / 2` from Sec. 3.5):
  `ProbabilityTheory.arw_gap_cvmDist_ge`,
  `ProbabilityTheory.arwStandardized_cvmDist_gt_two_mul_integral_symm`.

-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology unitInterval

namespace Papers.arxiv_2503_12775

namespace ProbabilityTheory

/-! ### 1. Small-`α` Support-Gap Lower Bound -/

section SmallAlphaGap

private theorem arwStandardized_ae_abs_ge_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) {t : ℕ} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (1 - 2 * α) * √((1 + α) / (1 - α)) ≤ |arwStandardized X α t ω| := by
  have h1a : 0 < 1 - α := by linarith
  have h1a2 : 0 < 1 - α ^ 2 := by nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  filter_upwards [h.ae_abs_walk_le hα₀ (by linarith) m,
    h.ae_step_mem ⟨m + 1, Nat.succ_pos m⟩] with ω hXm hξ
  have hξ1 : ξ (m + 1) ω = -1 ∨ ξ (m + 1) ω = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hξ
  have hξ_abs : |ξ (m + 1) ω| = 1 := by rcases hξ1 with h1 | h1 <;> simp [h1]
  have hpow_m : 0 ≤ α ^ m := pow_nonneg hα₀ m
  have hXm_le : |X m ω| ≤ 1 / (1 - α) :=
    hXm.trans (div_le_div_of_nonneg_right (by linarith) h1a.le)
  have hX_lb : (1 - 2 * α) / (1 - α) ≤ |X (m + 1) ω| := by
    rw [h.step_recurrence m ω]
    have htri : |ξ (m + 1) ω| - |α * X m ω| ≤ |α * X m ω + ξ (m + 1) ω| := by
      have h0 := abs_sub_abs_le_abs_sub (ξ (m + 1) ω) (-(α * X m ω))
      simpa [sub_neg_eq_add, add_comm] using h0
    rw [hξ_abs, abs_mul, abs_of_nonneg hα₀] at htri
    have haXm : α * |X m ω| ≤ α / (1 - α) := by
      calc
        α * |X m ω| ≤ α * (1 / (1 - α)) := mul_le_mul_of_nonneg_left hXm_le hα₀
        _ = α / (1 - α) := by ring
    have hid : 1 - α / (1 - α) = (1 - 2 * α) / (1 - α) := by
      field_simp [h1a.ne']
      ring
    linarith
  have hpow_2t : 0 ≤ α ^ (2 * (m + 1)) := pow_nonneg hα₀ _
  have hpow_2t_lt : α ^ (2 * (m + 1)) < 1 := pow_lt_one₀ hα₀ (by linarith) (by omega)
  have hc_lb : √(1 - α ^ 2) ≤ √((1 - α ^ 2) / (1 - α ^ (2 * (m + 1)))) :=
    Real.sqrt_le_sqrt (le_div_self h1a2.le (by linarith) (by linarith))
  have hsqrt_id : √((1 + α) / (1 - α)) = √(1 - α ^ 2) / (1 - α) := by
    have hrat : (1 + α) / (1 - α) = (1 - α ^ 2) / (1 - α) ^ 2 := by
      field_simp [h1a.ne']
      ring
    rw [hrat, Real.sqrt_div h1a2.le, Real.sqrt_sq h1a.le]
  rw [arwStandardized_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsqrt_id]
  calc
    (1 - 2 * α) * (√(1 - α ^ 2) / (1 - α))
        = √(1 - α ^ 2) * ((1 - 2 * α) / (1 - α)) := by ring
    _ ≤ √((1 - α ^ 2) / (1 - α ^ (2 * (m + 1)))) * |X (m + 1) ω| :=
        mul_le_mul hc_lb hX_lb (div_nonneg (by linarith) h1a.le) (Real.sqrt_nonneg _)

/-- Quantitative Cramér–von Mises lower bound for `0 ≤ α < 1 / 2` and `0 < t`: because
`|A_t^(α)| ≥ (1 - 2α) * √((1 + α) / (1 - α))` almost surely, `cdf μ` is constant on the
symmetric gap around `0`, yielding `(4 / (15 * π)) * g ^ 3 ≤ measureCvmDist μ (gaussianReal 0 1)`
for every `p : unitInterval`. -/
theorem arw_gap_cvmDist_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) {t : ℕ} (ht : 0 < t) :
    let g : ℝ := (1 - 2 * α) * √((1 + α) / (1 - α))
    (4 / (15 * Real.pi)) * g ^ 3 ≤
      measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
  intro g
  have h1a : 0 < 1 - α := by linarith
  have h12a : 0 < 1 - 2 * α := by linarith
  have hg_pos : 0 < g := mul_pos h12a (Real.sqrt_pos.mpr (div_pos (by linarith) h1a))
  have hg_sq : g ^ 2 = (1 - 2 * α) ^ 2 * ((1 + α) / (1 - α)) := by
    simp only [g]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1a.le)]
  have hg_le_one : g ≤ 1 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one ?_
    rw [one_pow, hg_sq]
    have hdiff : (1 - α) - (1 - 2 * α) ^ 2 * (1 + α) = 2 * α * (1 - 2 * α ^ 2) := by ring
    have h2a2 : 0 ≤ 2 * α * (1 - 2 * α ^ 2) := by nlinarith
    rw [mul_div_assoc', div_le_one h1a]
    linarith
  let μ : Measure ℝ := P.map (arwStandardized X α t)
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hprobμ : IsProbabilityMeasure μ := h.isProbabilityMeasure_map_arwStandardized t
  have hm : AEMeasurable (arwStandardized X α t) P :=
    aemeasurable_arwStandardized (h.aemeasurable_walk t) α
  have hae_gap := arwStandardized_ae_abs_ge_gap h hα₀ hα₁ ht
  have hnull_gap : μ {x : ℝ | |x| < g} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hm (measurableSet_lt continuous_abs.measurable
      measurable_const)]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_gap)
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    rw [Set.mem_ofPred_eq]
    exact not_le.mpr hω
  have hcdf_eq : ∀ u ∈ Set.Ioo 0 g, cdf μ (-u) = cdf μ u := by
    intro u hu
    have hsub : Set.Ioc (-u) u ⊆ {x : ℝ | |x| < g} := fun x hx ↦ by
      rw [Set.mem_Ioc] at hx
      rw [Set.mem_ofPred_eq, abs_lt]
      exact ⟨by linarith [hu.2], by linarith [hu.2]⟩
    have hIoc0 : μ.real (Set.Ioc (-u) u) = 0 := by
      have h0 : μ (Set.Ioc (-u) u) = 0 := measure_mono_null hsub hnull_gap
      simp [measureReal_def, h0]
    rw [μ.measureReal_Ioc_eq_cdf_sub (by linarith [hu.1])] at hIoc0
    linarith
  let F : ℝ → ℝ := fun u ↦ (cdf μ u - cdf (gaussianReal 0 1) u) ^ 2
  have hF_int : Integrable F :=
    integrable_cdf_sub_sq_of_integrable (arwStandardized_integrable h t)
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hdisj : Disjoint (Set.Ioo (-g) 0) (Set.Ioo 0 g) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    linarith [hu1.2, hu2.1]
  have hunion : (∫ u in Set.Ioo (-g) 0, F u) + (∫ u in Set.Ioo 0 g, F u) ≤
      measureCvmDist μ (gaussianReal 0 1) := by
    rw [← setIntegral_union hdisj measurableSet_Ioo hF_int.integrableOn hF_int.integrableOn,
      measureCvmDist_def]
    exact setIntegral_le_integral hF_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hpre : Neg.neg ⁻¹' Set.Ioo (-g) 0 = Set.Ioo 0 g := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun h0 ↦ ⟨by linarith, by linarith⟩, fun h0 ↦ ⟨by linarith, by linarith⟩⟩
  have hneg_eq : ∫ u in Set.Ioo (-g) 0, F u = ∫ u in Set.Ioo 0 g, F (-u) := by
    have h0 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      hemb F (Set.Ioo (-g) 0)
    rw [hpre] at h0
    exact h0.symm
  have hFneg_int : IntegrableOn (fun u ↦ F (-u)) (Set.Ioo 0 g) := by
    have h0 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      hemb (s := Set.Ioo (-g) 0) (f := F)).mpr hF_int.integrableOn
    rw [hpre] at h0
    exact h0
  have hsum_eq : (∫ u in Set.Ioo 0 g, F (-u)) + (∫ u in Set.Ioo 0 g, F u) =
      ∫ u in Set.Ioo 0 g, F (-u) + F u :=
    (integral_add hFneg_int hF_int.integrableOn).symm
  let low : ℝ → ℝ := fun u ↦ (u ^ 2 - u ^ 4 / 3) / Real.pi
  have hlow_int : IntegrableOn low (Set.Ioo 0 g) :=
    ((by fun_prop : Continuous low).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hpoint : ∀ u ∈ Set.Ioo 0 g, low u ≤ F (-u) + F u := fun u hu ↦ by
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 := hu.2.le.trans hg_le_one
    have h1 : 0 ≤ u - u ^ 3 / 6 := by nlinarith [sq_nonneg u]
    have hcdf_sub := cdf_gaussianReal_zero_one_sub_half_ge hu0
    have hsq_half : (u ^ 2 - u ^ 4 / 3) / (2 * Real.pi) ≤
        (cdf (gaussianReal 0 1) u - 1 / 2) ^ 2 := by
      have hsq1 : ((Real.sqrt (2 * Real.pi))⁻¹ * (u - u ^ 3 / 6)) ^ 2 ≤
          (cdf (gaussianReal 0 1) u - 1 / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcdf_sub 2
      have hid1 : ((Real.sqrt (2 * Real.pi))⁻¹ * (u - u ^ 3 / 6)) ^ 2 =
          (u - u ^ 3 / 6) ^ 2 / (2 * Real.pi) := by
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
      have hpoly : u ^ 2 - u ^ 4 / 3 ≤ (u - u ^ 3 / 6) ^ 2 := by
        have h0 : 0 ≤ u ^ 6 / 36 := by positivity
        linarith
      have hdiv : (u ^ 2 - u ^ 4 / 3) / (2 * Real.pi) ≤ (u - u ^ 3 / 6) ^ 2 / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hpoly (by positivity)
      linarith
    have hsym_id : F (-u) + F u =
        2 * (cdf μ u - 1 / 2) ^ 2 + 2 * (cdf (gaussianReal 0 1) u - 1 / 2) ^ 2 := by
      simp only [F, hcdf_eq u hu, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      ring
    have hnonneg_sq : 0 ≤ 2 * (cdf μ u - 1 / 2) ^ 2 := by positivity
    rw [hsym_id]
    have hlow_eq : low u = 2 * ((u ^ 2 - u ^ 4 / 3) / (2 * Real.pi)) := by
      simp only [low]; ring
    linarith
  have hmono_int : ∫ u in Set.Ioo 0 g, low u ≤ ∫ u in Set.Ioo 0 g, F (-u) + F u :=
    setIntegral_mono_on hlow_int (hFneg_int.add hF_int.integrableOn) measurableSet_Ioo hpoint
  have hlow_val : ∫ u in Set.Ioo 0 g, low u = (g ^ 3 / 3 - g ^ 5 / 15) / Real.pi := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hg_pos.le]
    have hderiv : ∀ u ∈ Set.uIcc 0 g,
        HasDerivAt (fun x : ℝ ↦ (x ^ 3 / 3 - x ^ 5 / 15) / Real.pi) (low u) u := fun u _ ↦ by
      have h0 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 - x ^ 5 / 15) (u ^ 2 - u ^ 4 / 3) u :=
        (((hasDerivAt_pow 3 u).div_const 3).sub
          ((hasDerivAt_pow 5 u).div_const 15)).congr_deriv (by ring)
      exact (h0.div_const Real.pi).congr_deriv (by simp only [low])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous low).intervalIntegrable 0 g)
    simpa using hftc
  have hg5 : g ^ 5 ≤ g ^ 3 := by
    have h0 : g ^ 2 ≤ 1 := by nlinarith
    calc
      g ^ 5 = g ^ 3 * g ^ 2 := by ring
      _ ≤ g ^ 3 * 1 := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = g ^ 3 := mul_one _
  have hfinal : (4 / (15 * Real.pi)) * g ^ 3 ≤ (g ^ 3 / 3 - g ^ 5 / 15) / Real.pi := by
    have h1 : (4 / 15 : ℝ) * g ^ 3 ≤ g ^ 3 / 3 - g ^ 5 / 15 := by linarith
    have h2 := div_le_div_of_nonneg_right h1 Real.pi_pos.le
    linarith [show (4 / 15 : ℝ) * g ^ 3 / Real.pi = (4 / (15 * Real.pi)) * g ^ 3 by ring]
  linarith

end SmallAlphaGap

/-! ### 2. Certified Rational Evaluators and Tail Helper -/

section RationalCertified

private def qMillsWStar (u : ℚ) : ℚ :=
  (2 * u ^ 2 + 7) / (4 * u ^ 5 + 27 * u ^ 3 + 27 * u)

private def qQuarticE (u : ℚ) : ℚ :=
  (6 * u ^ 5 + 68 * u ^ 3 + 90 * u) / (5 * (u ^ 4 + 6 * u ^ 2 + 1))

private def qExpLoop : ℕ → ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, _, acc => acc
  | n + 1, k, x, term, acc => qExpLoop n (k + 1) x (term * x / ((k : ℚ) + 1)) (acc + term)

private def qExpTaylor (x : ℚ) (n : ℕ) : ℚ :=
  qExpLoop n 0 x 1 0

private theorem qExpLoop_eq_sum (n k : ℕ) (x acc : ℚ) :
    (qExpLoop n k x (x ^ k / (Nat.factorial k : ℚ)) acc : ℝ) =
      (acc : ℝ) + ∑ j ∈ Finset.range n, (x : ℝ) ^ (k + j) / (Nat.factorial (k + j) : ℝ) := by
  induction n generalizing k acc with
  | zero =>
    simp [qExpLoop]
  | succ n ih =>
    have hstep :
        (x ^ k / (Nat.factorial k : ℚ)) * x / ((k : ℚ) + 1) =
          x ^ (k + 1) / (Nat.factorial (k + 1) : ℚ) := by
      have hk1 : (Nat.factorial (k + 1) : ℚ) = ((k : ℚ) + 1) * (Nat.factorial k : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : (k : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [pow_succ, hk1]
      field_simp [hfac_ne, hk1_ne]
    rw [qExpLoop, hstep, ih (k + 1) (acc + x ^ k / (Nat.factorial k : ℚ))]
    push_cast
    rw [Finset.sum_range_succ']
    simp only [add_zero]
    have hcongr :
        ∑ j ∈ Finset.range n, (x : ℝ) ^ (k + 1 + j) / (Nat.factorial (k + 1 + j) : ℝ) =
          ∑ j ∈ Finset.range n, (x : ℝ) ^ (k + (j + 1)) / (Nat.factorial (k + (j + 1)) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show k + 1 + j = k + (j + 1) by omega]
    rw [hcongr]
    ring

private theorem qExpTaylor_le_exp {x : ℚ} (hx : 0 ≤ x) (n : ℕ) :
    (qExpTaylor x n : ℝ) ≤ Real.exp (x : ℝ) := by
  have hsum :
      (qExpTaylor x n : ℝ) = ∑ j ∈ Finset.range n, (x : ℝ) ^ j / (Nat.factorial j : ℝ) := by
    simpa [qExpTaylor, Nat.factorial] using qExpLoop_eq_sum n 0 x 0
  rw [hsum]
  exact Real.sum_le_exp_of_nonneg (Rat.cast_nonneg.mpr hx) n

private theorem qExpTaylor_pos {x : ℚ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    0 < qExpTaylor x n := by
  have hreal : (0 : ℝ) < (qExpTaylor x n : ℝ) := by
    have hsum :
        (qExpTaylor x n : ℝ) = ∑ j ∈ Finset.range n, (x : ℝ) ^ j / (Nat.factorial j : ℝ) := by
      simpa [qExpTaylor, Nat.factorial] using qExpLoop_eq_sum n 0 x 0
    rw [hsum]
    have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    have h1 : (1 : ℝ) = (x : ℝ) ^ 0 / (Nat.factorial 0 : ℝ) := by simp
    calc
      (0 : ℝ) < 1 := zero_lt_one
      _ = (x : ℝ) ^ 0 / (Nat.factorial 0 : ℝ) := h1
      _ ≤ ∑ j ∈ Finset.range n, (x : ℝ) ^ j / (Nat.factorial j : ℝ) :=
          Finset.single_le_sum (f := fun j ↦ (x : ℝ) ^ j / (Nat.factorial j : ℝ))
            (fun j _ ↦ div_nonneg (pow_nonneg (Rat.cast_nonneg.mpr hx) j)
              (Nat.cast_nonneg _)) hmem
  exact Rat.cast_pos.mp hreal

private theorem qMillsWStar_cast (u : ℚ) : (qMillsWStar u : ℝ) = millsWStar (u : ℝ) := by
  simp only [qMillsWStar]
  rw [millsWStar_def]
  push_cast
  rfl

private theorem qQuarticE_cast (u : ℚ) : (qQuarticE u : ℝ) = quarticErrFactor (u : ℝ) := by
  simp only [qQuarticE]
  rw [quarticErrFactor_def]
  push_cast
  rfl

private theorem two_mul_integral_cvmTail_le_qMillsWStar {α : ℝ} (hα₁ : α < 1)
    {aLo sLo : ℚ} (hlo : (aLo : ℝ) ≤ α) (hs1 : 1 ≤ sLo)
    (hs2_le : sLo ^ 2 ≤ 1 / (1 - aLo)) {n : ℕ} (hn : 0 < n) :
    2 * ∫ u in Set.Iic (-1 / √(1 - α)), cdf (gaussianReal 0 1) u ^ 2 ≤
      ((qMillsWStar sLo / ((31415 / 10000 : ℚ) * qExpTaylor (sLo ^ 2) n) : ℚ) : ℝ) := by
  have haLo_lt1 : (aLo : ℝ) < 1 := hlo.trans_lt hα₁
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁
  have hS_ge1 : (1 : ℝ) ≤ (sLo : ℝ) := by exact_mod_cast hs1
  have hS_le : (sLo : ℝ) ≤ 1 / √(1 - α) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ (sLo : ℝ)),
      show 1 / √(1 - α) = √(1 / (1 - α)) from by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    refine Real.sqrt_le_sqrt ?_
    have hs2_r : ((sLo : ℝ)) ^ 2 ≤ 1 / (1 - (aLo : ℝ)) := by exact_mod_cast hs2_le
    exact hs2_r.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hneg_eq : -1 / √(1 - α) = -(1 / √(1 - α)) := by ring
  rw [hneg_eq]
  have htail := two_mul_integral_cdf_gaussianReal_sq_le (hS_ge1.trans hS_le)
  have hW_anti : millsWStar (1 / √(1 - α)) ≤ millsWStar (sLo : ℝ) :=
    millsWStar_antitoneOn (by linarith : (0 : ℝ) < (sLo : ℝ))
      (div_pos zero_lt_one (Real.sqrt_pos.mpr h1a)) hS_le
  have hexp_le : Real.exp (-(1 / √(1 - α)) ^ 2) ≤ Real.exp (-(sLo : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_tay : ((qExpTaylor (sLo ^ 2) n : ℚ) : ℝ) ≤ Real.exp ((sLo : ℝ) ^ 2) := by
    simpa using qExpTaylor_le_exp (sq_nonneg sLo) n
  have htay_pos : (0 : ℝ) < ((qExpTaylor (sLo ^ 2) n : ℚ) : ℝ) := by
    exact_mod_cast qExpTaylor_pos (sq_nonneg sLo) hn
  have hinv_exp : Real.exp (-(sLo : ℝ) ^ 2) ≤ (((qExpTaylor (sLo ^ 2) n : ℚ) : ℝ))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ htay_pos hexp_tay
  have hW_nn : 0 ≤ millsWStar (sLo : ℝ) := millsWStar_nonneg (by positivity)
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_inv : 1 / Real.pi ≤ 1 / (31415 / 10000 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hpi_lo.le
  calc
    2 * ∫ u in Set.Iic (-(1 / √(1 - α))), cdf (gaussianReal 0 1) u ^ 2
        ≤ (1 / Real.pi) * Real.exp (-(1 / √(1 - α)) ^ 2) * millsWStar (1 / √(1 - α)) := htail
    _ ≤ (1 / (31415 / 10000 : ℝ)) * Real.exp (-(sLo : ℝ) ^ 2) * millsWStar (sLo : ℝ) :=
        mul_le_mul (mul_le_mul hpi_inv hexp_le (Real.exp_nonneg _) (by positivity))
          hW_anti (millsWStar_nonneg (by positivity)) (by positivity)
    _ ≤ (1 / (31415 / 10000 : ℝ)) * (((qExpTaylor (sLo ^ 2) n : ℚ) : ℝ))⁻¹ *
          millsWStar (sLo : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_exp (by positivity)) hW_nn
    _ = ((qMillsWStar sLo / ((31415 / 10000 : ℚ) * qExpTaylor (sLo ^ 2) n) : ℚ) : ℝ) := by
        push_cast
        rw [qMillsWStar_cast]
        field_simp [htay_pos.ne']

end RationalCertified

/-! ### 3. Certified Parameter Cells (`0 < α ≤ 93 / 100`) -/

section CertifiedCells

private theorem gap_sq_antitoneOn :
    AntitoneOn (fun α : ℝ ↦ (1 - 2 * α) ^ 2 * ((1 + α) / (1 - α))) (Set.Ico 0 (1 / 2)) := by
  let g2 : ℝ → ℝ := fun α ↦ (1 - 2 * α) ^ 2 * ((1 + α) / (1 - α))
  let g2' : ℝ → ℝ := fun α ↦ -2 * (1 - 2 * α) * (1 + 2 * α - 2 * α ^ 2) / (1 - α) ^ 2
  have hderiv : ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), HasDerivAt g2 (g2' α) α := fun α hα ↦ by
    have h1a_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (by linarith [hα.2])
    have hf : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) ^ 2) (-4 * (1 - 2 * α)) α := by
      have h0 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) α :=
        (((hasDerivAt_id' α).const_mul 2).const_sub 1).congr_deriv (by ring)
      exact (h0.pow 2).congr_deriv (by ring)
    have hg : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x)) (2 / (1 - α) ^ 2) α := by
      have hnum : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 α := (hasDerivAt_id' α).const_add 1
      have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) α := (hasDerivAt_id' α).const_sub 1
      refine (hnum.div hden h1a_ne).congr_deriv ?_
      field_simp
      ring
    refine (hf.mul hg).congr_deriv ?_
    simp only [g2']
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 (1 / 2))
    (fun α hα ↦ (hderiv α hα).continuousAt.continuousWithinAt)
    (fun α hα ↦ (hderiv α (interior_subset hα)).hasDerivWithinAt) (fun α hα ↦ ?_)
  rw [interior_Ico, Set.mem_Ioo] at hα
  have h1 : 0 ≤ 1 - 2 * α := by linarith [hα.2]
  have h2 : 0 ≤ 1 + 2 * α - 2 * α ^ 2 := by nlinarith [hα.1, hα.2]
  dsimp only [g2']
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)

private def checkGapCell (aLo aHi sLo gLo : ℚ) : Bool :=
  decide (0 ≤ aLo ∧ aLo < aHi ∧ aHi ≤ 3 / 10 ∧ 1 ≤ sLo ∧ sLo ^ 2 ≤ 1 / (1 - aLo) ∧
    0 < gLo ∧ gLo ^ 2 ≤ (1 - 2 * aHi) ^ 2 * ((1 + aHi) / (1 - aHi)) ∧
    qMillsWStar sLo / ((31415 / 10000 : ℚ) * qExpTaylor (sLo ^ 2) 8) <
      (4 : ℚ) / (15 * (31416 / 10000 : ℚ)) * gLo ^ 3)

private theorem gapCells_ok :
    checkGapCell 0 (1 / 6) 1 (39 / 50) = true ∧
      checkGapCell (1 / 6) (1 / 4) (109 / 100) (16 / 25) = true ∧
      checkGapCell (1 / 4) (3 / 10) (115 / 100) (27 / 50) = true := by
  decide +kernel

private theorem cvm_gap_cell_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    {t : ℕ} (ht : 0 < t) (hα₀ : 0 ≤ α) {aLo aHi sLo gLo : ℚ}
    (hchk : checkGapCell aLo aHi sLo gLo = true) (hlo : (aLo : ℝ) ≤ α) (hhi : α ≤ (aHi : ℝ)) :
    2 * ∫ u in Set.Iic (-1 / √(1 - α)), cdf (gaussianReal 0 1) u ^ 2 <
      measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
  simp only [checkGapCell, decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, _, ha_310, hs1, hs2_le, hg0, hg2_le, hineq⟩
  have haHi_lt_half : (aHi : ℝ) < 1 / 2 := by
    have h0 :=
      (Rat.cast_lt (K := ℝ)).mpr (lt_of_le_of_lt ha_310 (by norm_num : (3 / 10 : ℚ) < 1 / 2))
    push_cast at h0
    exact h0
  have hα_lt_half : α < 1 / 2 := hhi.trans_lt haHi_lt_half
  have hrhs_le := two_mul_integral_cvmTail_le_qMillsWStar (by linarith) hlo hs1 hs2_le
    (n := 8) (by omega)
  have hg_le : (gLo : ℝ) ≤ (1 - 2 * α) * √((1 + α) / (1 - α)) := by
    have hα_mem : α ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨hα₀, hα_lt_half⟩
    have haHi_mem : (aHi : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) :=
      ⟨by exact_mod_cast (by linarith : 0 ≤ aHi), haHi_lt_half⟩
    have hanti := gap_sq_antitoneOn hα_mem haHi_mem hhi
    have hg2_r : ((gLo : ℝ)) ^ 2 ≤
        (1 - 2 * (aHi : ℝ)) ^ 2 * ((1 + (aHi : ℝ)) / (1 - (aHi : ℝ))) := by exact_mod_cast hg2_le
    have hsq_le : (gLo : ℝ) ^ 2 ≤ ((1 - 2 * α) * √((1 + α) / (1 - α))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
      exact hg2_r.trans hanti
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
      (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hsq_le
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hlhs_ge :
      (((4 : ℚ) / (15 * (31416 / 10000 : ℚ)) * gLo ^ 3 : ℚ) : ℝ) ≤
        measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
    have hgap := arw_gap_cvmDist_ge h hα₀ hα_lt_half ht
    have hpi_inv : (4 : ℝ) / (15 * (31416 / 10000 : ℝ)) ≤ 4 / (15 * Real.pi) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
    have hg3_le : (gLo : ℝ) ^ 3 ≤ ((1 - 2 * α) * √((1 + α) / (1 - α))) ^ 3 :=
      pow_le_pow_left₀ (by exact_mod_cast hg0.le) hg_le 3
    have hprod_le :
        (4 : ℝ) / (15 * (31416 / 10000 : ℝ)) * (gLo : ℝ) ^ 3 ≤
          (4 / (15 * Real.pi)) * ((1 - 2 * α) * √((1 + α) / (1 - α))) ^ 3 :=
      mul_le_mul hpi_inv hg3_le (by positivity) (by positivity)
    refine le_trans ?_ (hprod_le.trans hgap)
    push_cast
    rfl
  have hineq_r :
      ((qMillsWStar sLo / ((31415 / 10000 : ℚ) * qExpTaylor (sLo ^ 2) 8) : ℚ) : ℝ) <
        (((4 : ℚ) / (15 * (31416 / 10000 : ℚ)) * gLo ^ 3 : ℚ) : ℝ) := by
    exact_mod_cast hineq
  linarith

private def checkQuarticCell (aLo aHi sLo bLo bHi : ℚ) : Bool :=
  let mainLo : ℚ := (1 - aHi ^ 2) / (2 * (1 + aHi ^ 2))
  let errHi : ℚ := qQuarticE bLo / (5 * qExpTaylor (bLo ^ 2 / 2) 12)
  let diffLo : ℚ := mainLo - errHi
  let lhsLo : ℚ := diffLo ^ 2 / ((11 / 210 : ℚ) * ((1 + aHi) / (1 - aHi)) ^ 3 * bHi)
  let rhsHi : ℚ := qMillsWStar sLo / ((31415 / 10000 : ℚ) * qExpTaylor (sLo ^ 2) 12)
  decide (aLo < aHi ∧ 3 / 10 ≤ aLo ∧ aHi ≤ 93 / 100 ∧
    1 ≤ sLo ∧ sLo ^ 2 ≤ 1 / (1 - aLo) ∧
    1 ≤ bLo ∧ bLo ^ 2 ≤ (1 + aLo) / (1 - aLo) ∧
    0 < bHi ∧ (1 + aHi) / (1 - aHi) ≤ bHi ^ 2 ∧
    0 < diffLo ∧ rhsHi < lhsLo)

private def checkCellsChain (start target : ℚ) : List (ℚ × ℚ × ℚ × ℚ × ℚ) → Bool
  | [] => decide (start = target)
  | (aLo, aHi, sLo, bLo, bHi) :: rest =>
      decide (aLo = start) && checkQuarticCell aLo aHi sLo bLo bHi &&
        checkCellsChain aHi target rest

private theorem mem_cell_of_checkCellsChain {start target : ℚ} (hlt : start < target)
    (L : List (ℚ × ℚ × ℚ × ℚ × ℚ)) (hchain : checkCellsChain start target L = true)
    {α : ℝ} (hstart : (start : ℝ) ≤ α) (htarget : α ≤ (target : ℝ)) :
    ∃ c ∈ L, (c.1 : ℝ) ≤ α ∧ α ≤ (c.2.1 : ℝ) ∧
      checkQuarticCell c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 = true := by
  induction L generalizing start with
  | nil =>
    simp only [checkCellsChain, decide_eq_true_eq] at hchain
    exact False.elim (hlt.ne hchain)
  | cons c rest ih =>
    rcases c with ⟨aLo, aHi, sLo, bLo, bHi⟩
    simp only [checkCellsChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
    rcases hchain with ⟨⟨rfl, hcell⟩, hrest⟩
    by_cases hα : α ≤ (aHi : ℝ)
    · exact ⟨(aLo, aHi, sLo, bLo, bHi), by simp, hstart, hα, hcell⟩
    · push Not at hα
      have haHi_lt : aHi < target := by exact_mod_cast hα.trans_le htarget
      obtain ⟨c', hc'_mem, hc'⟩ := ih haHi_lt hrest hα.le
      exact ⟨c', List.mem_cons_of_mem _ hc'_mem, hc'⟩

private theorem quartic_cell_err_le {B : ℝ} {bLo : ℚ} (hb1 : 1 ≤ bLo) (hb_le : (bLo : ℝ) ≤ B) :
    (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B ≤
      ((qQuarticE bLo / (5 * qExpTaylor (bLo ^ 2 / 2) 12) : ℚ) : ℝ) := by
  have hB1 : (1 : ℝ) ≤ (bLo : ℝ) := by exact_mod_cast hb1
  have hanti := gaussianPDFReal_mul_quarticErrFactor_antitoneOn hB1 (hB1.trans hb_le) hb_le
  have hb2_nn : 0 ≤ bLo ^ 2 / 2 := div_nonneg (sq_nonneg bLo) (by norm_num)
  have htay_pos : (0 : ℝ) < ((qExpTaylor (bLo ^ 2 / 2) 12 : ℚ) : ℝ) := by
    exact_mod_cast qExpTaylor_pos hb2_nn (by omega)
  have hphi_le : gaussianPDFReal 0 1 (bLo : ℝ) ≤
      ((2 : ℝ) / 5) * (((qExpTaylor (bLo ^ 2 / 2) 12 : ℚ) : ℝ))⁻¹ := by
    have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hsqrt_ge : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hinv_sqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 / 5 := by
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ ≤ (5 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt_ge
        _ = 2 / 5 := by norm_num
    have hexp_tay :
        ((qExpTaylor (bLo ^ 2 / 2) 12 : ℚ) : ℝ) ≤ Real.exp (((bLo : ℝ)) ^ 2 / 2) := by
      have h0 := qExpTaylor_le_exp hb2_nn 12
      push_cast at h0
      exact h0
    have hinv_exp : Real.exp (-(((bLo : ℝ)) ^ 2 / 2)) ≤
        (((qExpTaylor (bLo ^ 2 / 2) 12 : ℚ) : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ htay_pos hexp_tay
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_mul hinv_sqrt hinv_exp (Real.exp_nonneg _) (by norm_num)
  have hq_nn : 0 ≤ quarticErrFactor (bLo : ℝ) := quarticErrFactor_nonneg (by linarith)
  calc
    (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B
        = (1 / 2 : ℝ) * (gaussianPDFReal 0 1 B * quarticErrFactor B) := mul_assoc _ _ _
    _ ≤ (1 / 2 : ℝ) * (gaussianPDFReal 0 1 (bLo : ℝ) * quarticErrFactor (bLo : ℝ)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((((2 : ℝ) / 5) * (((qExpTaylor (bLo ^ 2 / 2) 12 : ℚ) : ℝ))⁻¹) *
          quarticErrFactor (bLo : ℝ)) := by gcongr
    _ = ((qQuarticE bLo / (5 * qExpTaylor (bLo ^ 2 / 2) 12) : ℚ) : ℝ) := by
        push_cast
        rw [qQuarticE_cast]
        field_simp [htay_pos.ne']

private theorem cvm_quartic_cell_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hp : (p : ℝ) = 1 / 2) {t : ℕ} (ht : 0 < t)
    {aLo aHi sLo bLo bHi : ℚ} (hchk : checkQuarticCell aLo aHi sLo bLo bHi = true)
    (hlo : (aLo : ℝ) ≤ α) (hhi : α ≤ (aHi : ℝ)) :
    2 * ∫ u in Set.Iic (-1 / √(1 - α)), cdf (gaussianReal 0 1) u ^ 2 <
      measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
  simp only [checkQuarticCell, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨_, ha_lo, ha_hi, hs1, hs2_le, hb_lo1, hb_lo2_le, hb_hi0, hb_hi2_ge, hdiff_pos, hineq⟩
  have hα₀ : 0 ≤ α := le_trans (by exact_mod_cast (by linarith : (0 : ℚ) ≤ aLo)) hlo
  have hα₁ : α < 1 := lt_of_le_of_lt hhi (by exact_mod_cast (by linarith : aHi < 1))
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁
  have haLo_lt1 : (aLo : ℝ) < 1 := by exact_mod_cast (by linarith : aLo < 1)
  have haHi_lt1 : (aHi : ℝ) < 1 := by exact_mod_cast (by linarith : aHi < 1)
  let B : ℝ := √((1 + α) / (1 - α))
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hb_lo0 : (0 : ℝ) ≤ (bLo : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ bLo)
  have hb_hi0_r : (0 : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hb_hi0.le
  have hB_ge : (bLo : ℝ) ≤ B := by
    rw [← Real.sqrt_sq hb_lo0]
    refine Real.sqrt_le_sqrt ?_
    have h0 : ((bLo : ℝ)) ^ 2 ≤ (1 + (aLo : ℝ)) / (1 - (aLo : ℝ)) := by exact_mod_cast hb_lo2_le
    refine h0.trans ?_
    rw [div_le_div_iff₀ (by linarith) h1a]
    nlinarith
  have hB_le : B ≤ (bHi : ℝ) := by
    rw [← Real.sqrt_sq hb_hi0_r]
    refine Real.sqrt_le_sqrt ?_
    have h0 : (1 + (aHi : ℝ)) / (1 - (aHi : ℝ)) ≤ ((bHi : ℝ)) ^ 2 := by exact_mod_cast hb_hi2_ge
    refine le_trans ?_ h0
    rw [div_le_div_iff₀ h1a (by linarith)]
    nlinarith
  have hB2_le : B ^ 2 ≤ (1 + (aHi : ℝ)) / (1 - (aHi : ℝ)) := by
    rw [show B ^ 2 = (1 + α) / (1 - α) from Real.sq_sqrt (div_nonneg (by linarith) h1a.le),
      div_le_div_iff₀ h1a (by linarith)]
    nlinarith
  have hmain_ge :
      (((1 - aHi ^ 2) / (2 * (1 + aHi ^ 2)) : ℚ) : ℝ) ≤ (1 - α ^ 2) / (2 * (1 + α ^ 2)) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_le : α ^ 2 ≤ (aHi : ℝ) ^ 2 := by nlinarith
    nlinarith
  have herr_le := quartic_cell_err_le hb_lo1 hB_ge
  let mainLo : ℚ := (1 - aHi ^ 2) / (2 * (1 + aHi ^ 2))
  let errHi : ℚ := qQuarticE bLo / (5 * qExpTaylor (bLo ^ 2 / 2) 12)
  let diffLo : ℚ := mainLo - errHi
  have hdiff_r_pos : (0 : ℝ) < (diffLo : ℝ) := by exact_mod_cast hdiff_pos
  have hdiff_le : (diffLo : ℝ) ≤ (1 - α ^ 2) / (2 * (1 + α ^ 2)) -
      (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B := by
    have : (diffLo : ℝ) = (mainLo : ℝ) - (errHi : ℝ) := by
      simp only [diffLo]
      push_cast
      rfl
    linarith
  have herr_main : (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B ≤
      (1 - α ^ 2) / (2 * (1 + α ^ 2)) := by linarith
  have herr_val :
      (1 / 2 : ℝ) * gaussianPDFReal 0 1 B *
          ((6 * B ^ 5 + 68 * B ^ 3 + 90 * B) / (5 * (B ^ 4 + 6 * B ^ 2 + 1))) =
        (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B := by
    rw [← quarticErrFactor_def]
  have hquart :=
    arwStandardized_cvmDist_ge_quartic_ratio h hp hα₀ hα₁ ht (herr_val.le.trans herr_main)
  have hlhs_ge :
      (((diffLo ^ 2 / ((11 / 210 : ℚ) * ((1 + aHi) / (1 - aHi)) ^ 3 * bHi) : ℚ) : ℝ)) ≤
        measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
    have hnum_le : ((diffLo : ℝ)) ^ 2 ≤
        ((1 - α ^ 2) / (2 * (1 + α ^ 2)) -
          (1 / 2 : ℝ) * gaussianPDFReal 0 1 B *
            ((6 * B ^ 5 + 68 * B ^ 3 + 90 * B) / (5 * (B ^ 4 + 6 * B ^ 2 + 1)))) ^ 2 := by
      rw [herr_val]
      exact pow_le_pow_left₀ hdiff_r_pos.le hdiff_le 2
    have hden_le : (11 / 210 : ℝ) * B ^ 7 ≤
        (11 / 210 : ℝ) * ((1 + (aHi : ℝ)) / (1 - (aHi : ℝ))) ^ 3 * (bHi : ℝ) := by
      have hB2_3 : (B ^ 2) ^ 3 ≤ ((1 + (aHi : ℝ)) / (1 - (aHi : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (sq_nonneg B) hB2_le 3
      have hB_prod : B ^ 7 ≤ ((1 + (aHi : ℝ)) / (1 - (aHi : ℝ))) ^ 3 * (bHi : ℝ) := by
        rw [show B ^ 7 = (B ^ 2) ^ 3 * B by ring]
        have haHi_nn : (0 : ℝ) ≤ (aHi : ℝ) := hα₀.trans hhi
        exact mul_le_mul hB2_3 hB_le hB0
          (pow_nonneg (div_nonneg (by linarith) (by linarith)) 3)
      linarith
    have hfrac_le := div_le_div₀ (by positivity) hnum_le
      (by have : 0 < B := hB_ge.trans_lt' (by exact_mod_cast (by linarith : 0 < bLo)); positivity)
      hden_le
    refine le_trans ?_ (hfrac_le.trans hquart)
    push_cast
    rfl
  have hrhs_le := two_mul_integral_cvmTail_le_qMillsWStar hα₁ hlo hs1 hs2_le (n := 12) (by omega)
  have hineq_r :
      ((qMillsWStar sLo / ((31415 / 10000 : ℚ) * qExpTaylor (sLo ^ 2) 12) : ℚ) : ℝ) <
        ((diffLo ^ 2 / ((11 / 210 : ℚ) * ((1 + aHi) / (1 - aHi)) ^ 3 * bHi) : ℚ) : ℝ) := by
    exact_mod_cast hineq
  linarith

private def quarticCellsLow : List (ℚ × ℚ × ℚ × ℚ × ℚ) := [
  (3 / 10, 33 / 100, 49 / 41, 79 / 58, 31 / 22), (33 / 100, 9 / 25, 72 / 59, 69 / 49, 35 / 24),
  (9 / 25, 77 / 200, 5 / 4, 86 / 59, 89 / 59), (77 / 200, 41 / 100, 51 / 40, 3 / 2, 82 / 53),
  (41 / 100, 43 / 100, 69 / 53, 17 / 11, 84 / 53), (43 / 100, 9 / 20, 49 / 37, 19 / 12, 13 / 8),
  (9 / 20, 93 / 200, 31 / 23, 86 / 53, 48 / 29), (93 / 200, 12 / 25, 41 / 30, 91 / 55, 27 / 16),
  (12 / 25, 99 / 200, 61 / 44, 86 / 51, 74 / 43),
  (99 / 200, 101 / 200, 83 / 59, 43 / 25, 75 / 43),
  (101 / 200, 103 / 200, 27 / 19, 68 / 39, 76 / 43),
  (103 / 200, 21 / 40, 56 / 39, 53 / 30, 95 / 53),
  (21 / 40, 107 / 200, 29 / 20, 43 / 24, 20 / 11),
  (107 / 200, 109 / 200, 85 / 58, 109 / 60, 94 / 51),
  (109 / 200, 111 / 200, 83 / 56, 35 / 19, 43 / 23),
  (111 / 200, 14 / 25, 88 / 59, 71 / 38, 113 / 60),
  (14 / 25, 113 / 200, 3 / 2, 32 / 17, 74 / 39),
  (113 / 200, 57 / 100, 47 / 31, 55 / 29, 86 / 45),
  (57 / 100, 23 / 40, 32 / 21, 107 / 56, 52 / 27), (23 / 40, 29 / 50, 23 / 15, 77 / 40, 97 / 50),
  (29 / 50, 117 / 200, 54 / 35, 64 / 33, 43 / 22),
  (117 / 200, 59 / 100, 45 / 29, 84 / 43, 65 / 33), (59 / 100, 119 / 200, 89 / 57, 63 / 32, 2),
  (119 / 200, 3 / 5, 91 / 58, 119 / 60, 2), (3 / 5, 121 / 200, 49 / 31, 2, 121 / 60),
  (121 / 200, 243 / 400, 35 / 22, 2, 85 / 42), (243 / 400, 49 / 80, 83 / 52, 87 / 43, 51 / 25),
  (49 / 80, 247 / 400, 53 / 33, 104 / 51, 109 / 53),
  (247 / 400, 249 / 400, 97 / 60, 37 / 18, 85 / 41),
  (249 / 400, 251 / 400, 83 / 51, 114 / 55, 23 / 11),
  (251 / 400, 253 / 400, 77 / 47, 117 / 56, 78 / 37),
  (253 / 400, 51 / 80, 94 / 57, 59 / 28, 117 / 55),
  (51 / 80, 257 / 400, 93 / 56, 17 / 8, 118 / 55),
  (257 / 400, 259 / 400, 97 / 58, 15 / 7, 80 / 37),
  (259 / 400, 13 / 20, 32 / 19, 67 / 31, 76 / 35)
]

private def quarticCellsMid : List (ℚ × ℚ × ℚ × ℚ × ℚ) := [
  (13 / 20, 261 / 400, 49 / 29, 89 / 41, 24 / 11),
  (261 / 400, 131 / 200, 39 / 23, 109 / 50, 46 / 21),
  (131 / 200, 263 / 400, 80 / 47, 127 / 58, 11 / 5),
  (263 / 400, 33 / 50, 41 / 24, 123 / 56, 42 / 19), (33 / 50, 53 / 80, 12 / 7, 95 / 43, 91 / 41),
  (53 / 80, 133 / 200, 74 / 43, 71 / 32, 29 / 13),
  (133 / 200, 267 / 400, 19 / 11, 107 / 48, 56 / 25),
  (267 / 400, 67 / 100, 26 / 15, 103 / 46, 9 / 4),
  (67 / 100, 269 / 400, 47 / 27, 128 / 57, 113 / 50),
  (269 / 400, 27 / 40, 103 / 59, 61 / 27, 84 / 37),
  (27 / 40, 271 / 400, 7 / 4, 59 / 26, 130 / 57),
  (271 / 400, 17 / 25, 81 / 46, 57 / 25, 55 / 24),
  (17 / 25, 273 / 400, 76 / 43, 126 / 55, 99 / 43),
  (273 / 400, 137 / 200, 55 / 31, 122 / 53, 118 / 51),
  (137 / 200, 11 / 16, 57 / 32, 37 / 16, 86 / 37),
  (11 / 16, 69 / 100, 93 / 52, 79 / 34, 138 / 59),
  (69 / 100, 277 / 400, 88 / 49, 7 / 3, 61 / 26),
  (277 / 400, 139 / 200, 9 / 5, 129 / 55, 125 / 53),
  (139 / 200, 279 / 400, 105 / 58, 33 / 14, 109 / 46),
  (279 / 400, 7 / 10, 20 / 11, 45 / 19, 50 / 21),
  (7 / 10, 281 / 400, 73 / 40, 119 / 50, 67 / 28),
  (281 / 400, 141 / 200, 11 / 6, 122 / 51, 113 / 47),
  (141 / 200, 283 / 400, 81 / 44, 125 / 52, 29 / 12),
  (283 / 400, 71 / 100, 61 / 33, 128 / 53, 17 / 7),
  (71 / 100, 57 / 80, 102 / 55, 131 / 54, 144 / 59),
  (57 / 80, 143 / 200, 69 / 37, 61 / 25, 27 / 11),
  (143 / 200, 287 / 400, 103 / 55, 130 / 53, 37 / 15),
  (287 / 400, 18 / 25, 111 / 59, 143 / 58, 119 / 48),
  (18 / 25, 289 / 400, 17 / 9, 57 / 23, 147 / 59),
  (289 / 400, 29 / 40, 112 / 59, 142 / 57, 148 / 59)
]

private def quarticCellsHigh : List (ℚ × ℚ × ℚ × ℚ × ℚ) := [
  (29 / 40, 291 / 400, 61 / 32, 5 / 2, 141 / 56),
  (291 / 400, 73 / 100, 113 / 59, 73 / 29, 119 / 47),
  (73 / 100, 293 / 400, 25 / 13, 81 / 32, 28 / 11),
  (293 / 400, 147 / 200, 29 / 15, 145 / 57, 87 / 34),
  (147 / 200, 59 / 80, 101 / 52, 110 / 43, 139 / 54),
  (59 / 80, 37 / 50, 80 / 41, 18 / 7, 119 / 46),
  (37 / 50, 297 / 400, 100 / 51, 75 / 29, 151 / 58),
  (297 / 400, 299 / 400, 67 / 34, 13 / 5, 50 / 19),
  (299 / 400, 3 / 4, 119 / 60, 121 / 46, 127 / 48), (3 / 4, 151 / 200, 2, 82 / 31, 91 / 34),
  (151 / 200, 19 / 25, 101 / 50, 99 / 37, 65 / 24),
  (19 / 25, 153 / 200, 100 / 49, 111 / 41, 74 / 27),
  (153 / 200, 77 / 100, 33 / 16, 137 / 50, 86 / 31),
  (77 / 100, 31 / 40, 98 / 47, 147 / 53, 59 / 21),
  (31 / 40, 39 / 50, 78 / 37, 132 / 47, 165 / 58),
  (39 / 50, 157 / 200, 81 / 38, 128 / 45, 49 / 17),
  (157 / 200, 79 / 100, 69 / 32, 170 / 59, 73 / 25),
  (79 / 100, 159 / 200, 24 / 11, 108 / 37, 145 / 49), (159 / 200, 4 / 5, 53 / 24, 71 / 24, 3),
  (4 / 5, 161 / 200, 38 / 17, 3, 143 / 47), (161 / 200, 81 / 100, 120 / 53, 73 / 24, 71 / 23),
  (81 / 100, 41 / 50, 39 / 17, 179 / 58, 159 / 50),
  (41 / 50, 83 / 100, 139 / 59, 124 / 39, 105 / 32),
  (83 / 100, 21 / 25, 97 / 40, 187 / 57, 78 / 23),
  (21 / 25, 171 / 200, 5 / 2, 139 / 41, 93 / 26),
  (171 / 200, 87 / 100, 21 / 8, 211 / 59, 110 / 29),
  (87 / 100, 89 / 100, 61 / 22, 201 / 53, 228 / 55), (89 / 100, 91 / 100, 3, 29 / 7, 129 / 28),
  (91 / 100, 93 / 100, 10 / 3, 152 / 33, 310 / 59)
]

private theorem quarticCellsLow_ok :
    checkCellsChain (3 / 10) (13 / 20) quarticCellsLow = true := by
  decide +kernel

private theorem quarticCellsMid_ok :
    checkCellsChain (13 / 20) (29 / 40) quarticCellsMid = true := by
  decide +kernel

private theorem quarticCellsHigh_ok :
    checkCellsChain (29 / 40) (93 / 100) quarticCellsHigh = true := by
  decide +kernel

end CertifiedCells

/-! ### 4. Asymptotic Tail (`93 / 100 ≤ α < 1`) and Full Section 4 Lower Bound -/

section AsymptoticAndMain

private theorem quartic_tail_err_le_of_alpha_ge {α : ℝ} (hα₀ : 93 / 100 ≤ α) (hα₁ : α < 1) :
    let B : ℝ := √((1 + α) / (1 - α))
    let S2 : ℝ := 1 / (1 - α)
    (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B ≤ 1 / (20 * S2) := by
  intro B S2
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁
  have hS2_ge : (100 / 7 : ℝ) ≤ S2 := by
    rw [le_div_iff₀ h1a]
    linarith
  have hB2_eq : B ^ 2 = (1 + α) * S2 := by
    rw [show B ^ 2 = (1 + α) / (1 - α) from Real.sq_sqrt (div_nonneg (by linarith) h1a.le)]
    simp only [S2]
    ring
  have hB2_ge_95 : (9 / 5 : ℝ) * S2 ≤ B ^ 2 := by
    rw [hB2_eq]
    nlinarith
  have hB_pos : 0 < B := by positivity
  have hB_ge5 : 5 ≤ B := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by linarith [Real.sq_sqrt (by positivity : 0 ≤ (1 + α) / (1 - α))])
  have hE_le : quarticErrFactor B ≤ 2 * B :=
    quarticErrFactor_le_two_mul (by linarith) hB_pos.le
  have hexp_ge : B ^ 10 / 3840 ≤ Real.exp (B ^ 2 / 2) := by
    have hpow := Real.pow_div_factorial_le_exp (x := B ^ 2 / 2) (by positivity) 5
    calc
      B ^ 10 / 3840 = (B ^ 2 / 2) ^ 5 / (Nat.factorial 5 : ℝ) := by
        norm_num [Nat.factorial]; ring
      _ ≤ Real.exp (B ^ 2 / 2) := hpow
  have hphi_le : gaussianPDFReal 0 1 B ≤ (1 / 2 : ℝ) * (3840 / B ^ 10) := by
    have hsqrt_ge : 2 ≤ Real.sqrt (2 * Real.pi) := by
      calc
        (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hinv1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt_ge
        _ = 1 / 2 := by norm_num
    have hinv2 : Real.exp (-(B ^ 2 / 2)) ≤ 3840 / B ^ 10 := by
      rw [Real.exp_neg]
      calc
        (Real.exp (B ^ 2 / 2))⁻¹ ≤ (B ^ 10 / 3840)⁻¹ := inv_anti₀ (by positivity) hexp_ge
        _ = 3840 / B ^ 10 := by field_simp
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_mul hinv1 hinv2 (Real.exp_nonneg _) (by norm_num)
  have herr_B9 : (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B ≤ 1920 / B ^ 9 := by
    calc
      (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B
          ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (3840 / B ^ 10)) * (2 * B) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hphi_le (by norm_num)) hE_le
              (quarticErrFactor_nonneg hB_pos.le) (by positivity)
      _ = 1920 / B ^ 9 := by
            field_simp [hB_pos.ne']
            ring
  have hB9_ge : 5 * (9 / 5 : ℝ) ^ 4 * S2 ^ 4 ≤ B ^ 9 := by
    have hB8 : (9 / 5 : ℝ) ^ 4 * S2 ^ 4 ≤ B ^ 8 := by
      calc
        (9 / 5 : ℝ) ^ 4 * S2 ^ 4 = ((9 / 5 : ℝ) * S2) ^ 4 := by ring
        _ ≤ (B ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hB2_ge_95 4
        _ = B ^ 8 := by ring
    calc
      5 * (9 / 5 : ℝ) ^ 4 * S2 ^ 4 = 5 * ((9 / 5 : ℝ) ^ 4 * S2 ^ 4) := by ring
      _ ≤ B * B ^ 8 := mul_le_mul hB_ge5 hB8 (by positivity) hB_pos.le
      _ = B ^ 9 := by ring
  have herr_S8 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1920) (by positivity) hB9_ge
  have hS2_3 : (100 / 7 : ℝ) ^ 3 ≤ S2 ^ 3 := pow_le_pow_left₀ (by norm_num) hS2_ge 3
  have htail_small : 1920 / (5 * (9 / 5 : ℝ) ^ 4 * S2 ^ 4) ≤ 1 / (20 * S2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hS2_3]
  exact herr_B9.trans (herr_S8.trans htail_small)

private theorem cvm_tail_ge_93_100 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hp : (p : ℝ) = 1 / 2) (hα₀ : 93 / 100 ≤ α) (hα₁ : α < 1) {t : ℕ} (ht : 0 < t) :
    2 * ∫ u in Set.Iic (-1 / √(1 - α)), cdf (gaussianReal 0 1) u ^ 2 <
      measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
  let S : ℝ := 1 / √(1 - α)
  let B : ℝ := √((1 + α) / (1 - α))
  let S2 : ℝ := 1 / (1 - α)
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁
  have hS_pos : 0 < S := by positivity
  have hB_pos : 0 < B := by positivity
  have hS2_eq : S ^ 2 = S2 := by simp only [S, S2, div_pow, one_pow, Real.sq_sqrt h1a.le]
  have hS2_ge : (100 / 7 : ℝ) ≤ S2 := by rw [le_div_iff₀ h1a]; linarith
  have hS2_pos : 0 < S2 := by linarith
  have hB2_le_2 : B ^ 2 ≤ 2 * S2 := by
    have hB2_eq : B ^ 2 = (1 + α) * S2 := by
      rw [show B ^ 2 = (1 + α) / (1 - α) from Real.sq_sqrt (div_nonneg (by linarith) h1a.le)]
      simp only [S2]
      ring
    rw [hB2_eq]
    nlinarith
  have hS_ge1 : 1 ≤ S :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hS_pos.le (by rw [one_pow, hS2_eq]; linarith)
  have hmain_ge : 1 / (2 * S2) ≤ (1 - α ^ 2) / (2 * (1 + α ^ 2)) := by
    have h1pa : 1 + α ^ 2 ≤ 1 + α := by nlinarith
    have h1aS2 : (1 - α) * S2 = 1 := by simp only [S2]; field_simp [h1a.ne']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h1pa, h1aS2]
  have herr_le := quartic_tail_err_le_of_alpha_ge hα₀ hα₁
  change (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B ≤ 1 / (20 * S2) at herr_le
  have herr_main : (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B ≤
      (1 - α ^ 2) / (2 * (1 + α ^ 2)) :=
    herr_le.trans ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hmain_ge)
  have herr_val :
      (1 / 2 : ℝ) * gaussianPDFReal 0 1 B *
          ((6 * B ^ 5 + 68 * B ^ 3 + 90 * B) / (5 * (B ^ 4 + 6 * B ^ 2 + 1))) =
        (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B := by
    rw [← quarticErrFactor_def]
  have hquart := arwStandardized_cvmDist_ge_quartic_ratio h hp (by linarith) hα₁ ht
    (herr_val.le.trans herr_main)
  let err : ℝ := (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B
  let lb : ℝ := ((1 - α ^ 2) / (2 * (1 + α ^ 2)) - err) ^ 2 / ((11 / 210 : ℝ) * B ^ 7)
  have hlb_le : lb ≤ measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
    simpa only [lb, err, ← herr_val] using hquart
  have hdiff_ge : (9 : ℝ) / (20 * S2) ≤ (1 - α ^ 2) / (2 * (1 + α ^ 2)) - err := by
    have h1 : (9 : ℝ) / (20 * S2) = 1 / (2 * S2) - 1 / (20 * S2) := by
      field_simp [hS2_pos.ne']
      ring
    rw [h1]
    exact sub_le_sub hmain_ge herr_le
  have hB14_le : B ^ 14 ≤ 128 * S2 ^ 7 := by
    have h7 : (B ^ 2) ^ 7 ≤ (2 * S2) ^ 7 := pow_le_pow_left₀ (sq_nonneg B) hB2_le_2 7
    calc
      B ^ 14 = (B ^ 2) ^ 7 := by ring
      _ ≤ (2 * S2) ^ 7 := h7
      _ = 128 * S2 ^ 7 := by ring
  have hlb_sq :
      (6561 : ℝ) / (160000 * (11 / 210 : ℝ) ^ 2 * 128 * S2 ^ 11) ≤ lb ^ 2 := by
    have hnum_ge : (6561 : ℝ) / (160000 * S2 ^ 4) ≤
        ((1 - α ^ 2) / (2 * (1 + α ^ 2)) - err) ^ 4 := by
      have h1 : (6561 : ℝ) / (160000 * S2 ^ 4) = ((9 : ℝ) / (20 * S2)) ^ 4 := by ring
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) hdiff_ge 4
    have hden_le : ((11 / 210 : ℝ) * B ^ 7) ^ 2 ≤ (11 / 210 : ℝ) ^ 2 * 128 * S2 ^ 7 := by
      rw [mul_pow, show (B ^ 7) ^ 2 = B ^ 14 by ring]
      nlinarith
    have hfrac := div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
    refine le_trans ?_ (hfrac.trans_eq ?_)
    · rw [div_div]
      refine le_of_eq ?_
      ring
    · simp only [lb, div_pow, ← pow_mul]
  let rhs : ℝ := 2 * ∫ u in Set.Iic (-1 / √(1 - α)), cdf (gaussianReal 0 1) u ^ 2
  have hrhs_nn : 0 ≤ rhs :=
    mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ sq_nonneg _)
  have hrhs_le : rhs ≤ 8960 / (S2 ^ 8 * S ^ 3) := by
    have hneg_eq : -1 / √(1 - α) = -S := by ring
    have htail := two_mul_integral_cdf_gaussianReal_sq_le hS_ge1
    have hpi_inv : 1 / Real.pi ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
    have hexp_ge : S2 ^ 8 / 40320 ≤ Real.exp S2 := by
      have hpow := Real.pow_div_factorial_le_exp (x := S2) hS2_pos.le 8
      calc
        S2 ^ 8 / 40320 = S2 ^ 8 / (Nat.factorial 8 : ℝ) := by norm_num [Nat.factorial]
        _ ≤ Real.exp S2 := hpow
    have hexp_inv : Real.exp (-S ^ 2) ≤ 40320 / S2 ^ 8 := by
      rw [hS2_eq, Real.exp_neg]
      calc
        (Real.exp S2)⁻¹ ≤ (S2 ^ 8 / 40320)⁻¹ := inv_anti₀ (by positivity) hexp_ge
        _ = 40320 / S2 ^ 8 := by field_simp
    have hW_le := millsWStar_le_two_div_three_cube hS_pos
    calc
      rhs = 2 * ∫ u in Set.Iic (-S), cdf (gaussianReal 0 1) u ^ 2 := by
            dsimp only [rhs]
            rw [hneg_eq]
      _ ≤ (1 / Real.pi) * Real.exp (-S ^ 2) * millsWStar S := htail
      _ ≤ (1 / 3 : ℝ) * (40320 / S2 ^ 8) * (2 / (3 * S ^ 3)) := by
            have hW_nn : 0 ≤ millsWStar S := millsWStar_nonneg hS_pos.le
            exact mul_le_mul (mul_le_mul hpi_inv hexp_inv (Real.exp_nonneg _) (by positivity))
              hW_le hW_nn (by positivity)
      _ = 8960 / (S2 ^ 8 * S ^ 3) := by
            field_simp [hS2_pos.ne', hS_pos.ne']
            norm_num
  have hrhs_sq : rhs ^ 2 ≤ 8960 ^ 2 / S2 ^ 19 := by
    have hsq := pow_le_pow_left₀ hrhs_nn hrhs_le 2
    refine hsq.trans_eq ?_
    rw [div_pow, mul_pow, show (S ^ 3) ^ 2 = (S ^ 2) ^ 3 by ring, hS2_eq]
    ring
  have hS2_8 : (100 / 7 : ℝ) ^ 8 ≤ S2 ^ 8 := pow_le_pow_left₀ (by norm_num) hS2_ge 8
  have hnum_cmp : (8960 : ℝ) ^ 2 * (160000 * (11 / 210 : ℝ) ^ 2 * 128) < 6561 * S2 ^ 8 := by
    have hlit : (8960 : ℝ) ^ 2 * (160000 * (11 / 210 : ℝ) ^ 2 * 128) <
        6561 * (100 / 7 : ℝ) ^ 8 := by norm_num
    nlinarith [hS2_8]
  have hsq_lt : rhs ^ 2 < lb ^ 2 := by
    refine hrhs_sq.trans_lt (lt_of_lt_of_le ?_ hlb_sq)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h11 : S2 ^ 19 = S2 ^ 11 * S2 ^ 8 := by ring
    rw [h11]
    nlinarith [pow_pos hS2_pos 11]
  exact (lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ lb) hsq_lt).trans_le hlb_le

/-- Section 4 Cramér–von Mises lower bound for the symmetric Antlion Random Walk (`p = 1 / 2`):
for every `0 < α < 1` and every `t > 0`,
`2 * ∫ u in Set.Iic (-1 / √(1 - α)), cdf (gaussianReal 0 1) u ^ 2 <`
`measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1)`. -/
theorem arwStandardized_cvmDist_gt_two_mul_integral_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hp : (p : ℝ) = 1 / 2)
    (hα₀ : 0 < α) (hα₁ : α < 1) {t : ℕ} (ht : 0 < t) :
    2 * ∫ u in Set.Iic (-1 / √(1 - α)), cdf (gaussianReal 0 1) u ^ 2 <
      measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
  by_cases h1 : α ≤ 1 / 6
  · exact cvm_gap_cell_sound h ht hα₀.le gapCells_ok.1 (by push_cast; exact hα₀.le)
      (by push_cast; exact h1)
  · push Not at h1
    by_cases h2 : α ≤ 1 / 4
    · exact cvm_gap_cell_sound h ht hα₀.le gapCells_ok.2.1 (by push_cast; exact h1.le)
        (by push_cast; exact h2)
    · push Not at h2
      by_cases h3 : α ≤ 3 / 10
      · exact cvm_gap_cell_sound h ht hα₀.le gapCells_ok.2.2 (by push_cast; exact h2.le)
          (by push_cast; exact h3)
      · push Not at h3
        by_cases h4 : α ≤ 13 / 20
        · obtain ⟨⟨aLo, aHi, sLo, bLo, bHi⟩, _, hlo, hhi, hcell⟩ :=
            mem_cell_of_checkCellsChain (by norm_num) quarticCellsLow quarticCellsLow_ok
              (by push_cast; exact h3.le) (by push_cast; exact h4)
          exact cvm_quartic_cell_sound h hp ht hcell hlo hhi
        · push Not at h4
          by_cases h5 : α ≤ 29 / 40
          · obtain ⟨⟨aLo, aHi, sLo, bLo, bHi⟩, _, hlo, hhi, hcell⟩ :=
              mem_cell_of_checkCellsChain (by norm_num) quarticCellsMid quarticCellsMid_ok
                (by push_cast; exact h4.le) (by push_cast; exact h5)
            exact cvm_quartic_cell_sound h hp ht hcell hlo hhi
          · push Not at h5
            by_cases h6 : α ≤ 93 / 100
            · obtain ⟨⟨aLo, aHi, sLo, bLo, bHi⟩, _, hlo, hhi, hcell⟩ :=
                mem_cell_of_checkCellsChain (by norm_num) quarticCellsHigh quarticCellsHigh_ok
                  (by push_cast; exact h5.le) (by push_cast; exact h6)
              exact cvm_quartic_cell_sound h hp ht hcell hlo hhi
            · push Not at h6
              exact cvm_tail_ge_93_100 h hp h6.le hα₁ ht

end AsymptoticAndMain

end ProbabilityTheory

end Papers.arxiv_2503_12775
