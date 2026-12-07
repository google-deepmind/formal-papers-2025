module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18617.FluctuationDissipation
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Averaged Autocorrelations and Generalized Harmonic Asymptotics

This module formalizes the first part of Appendix C.2 (`\label{app_weakMixing}`) of Karve, Rose,
and Campbell:

1. **Averaged autocorrelation and summation by parts** (`main.tex:787, 791`):
   - `Papers.arxiv_2507_18617.abs_averagedAutocorrelation_le`
   - `Papers.arxiv_2507_18617.fdr_eq_averagedAutocorrelation`
2. **Generalized harmonic numbers (`Harmonic.genHarmonic`) and asymptotics** (`main.tex:796, 800`):
   - `Papers.arxiv_2507_18617.weaklyMixing_poly_decay_bound`
   - `Papers.arxiv_2507_18617.genHarmonic_tendsto_tsum_of_one_lt` ($\beta > 1$ convergence)
   - `Papers.arxiv_2507_18617.genHarmonic_one_div_log_tendsto_one`
     ($\beta = 1$ logarithmic growth)
   - `Papers.arxiv_2507_18617.genHarmonic_tendsto_rpow_of_lt_one` ($\beta < 1$ power growth)

## Source correspondence

- `main.tex`, Appendix C.2 (`\label{app_weakMixing}`, `main.tex:787–800`).
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2507_18617

public section

private lemma sum_Icc_int_split (g : ℤ → ℝ) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g r =
      g 0 + ∑ r ∈ Finset.Icc 1 N, (g (r : ℤ) + g (-(r : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset :
        Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ))
            (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma sum_Icc_int_even (g : ℤ → ℝ) (hg : ∀ r : ℤ, g (-r) = g r) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g r =
      g 0 + 2 * ∑ r ∈ Finset.Icc 1 N, g (r : ℤ) := by
  rw [sum_Icc_int_split]
  simp only [hg, ← two_mul, Finset.mul_sum]

/-- The averaged autocorrelation satisfies
$|\bar{C}_r(O, O)| \le \frac{1}{r} \sum_{s=1}^r |C_s(O, O)|$. -/
theorem abs_averagedAutocorrelation_le {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O : M → ℝ) (r : ℕ) :
    |averagedAutocorrelation μ f O r| ≤
      (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, |observableAutocorrelation μ f O O (s : ℤ)| := by
  rw [averagedAutocorrelation_def, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma sum_Icc_two_mul_succ {s N : ℕ} (hs : s ≤ N) :
    ∑ r ∈ Finset.Icc s N, 2 * ((N : ℝ) + 1 - (r : ℝ)) =
      ((N : ℝ) + 1 - (s : ℝ)) * ((N : ℝ) + 2 - (s : ℝ)) := by
  induction N, hs using Nat.le_induction with
  | base => simp
  | succ k hk ihk =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk)]
    have hstep :
        ∑ r ∈ Finset.Icc s k, 2 * (((k + 1 : ℕ) : ℝ) + 1 - (r : ℝ)) =
          (∑ r ∈ Finset.Icc s k, 2 * ((k : ℝ) + 1 - (r : ℝ))) +
            2 * ((k : ℝ) + 1 - (s : ℝ)) := by
      have hterm : ∀ r : ℕ,
          2 * (((k + 1 : ℕ) : ℝ) + 1 - (r : ℝ)) =
            2 * ((k : ℝ) + 1 - (r : ℝ)) + 2 := fun r ↦ by push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((k + 1 - s : ℕ) : ℝ) = (k : ℝ) + 1 - (s : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcard]; ring
    rw [hstep, ihk]; push_cast; ring

/-- Closed-form polynomial sum
$\sum_{r=s}^N (N - r)(N + 1 - r) = \frac{1}{3}(N-s)(N+1-s)(N+2-s)$. -/
theorem sum_Icc_sub_mul_succ {s N : ℕ} (hs : s ≤ N) :
    ∑ r ∈ Finset.Icc s N, (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) =
      (((N : ℝ) - (s : ℝ)) * ((N : ℝ) + 1 - (s : ℝ)) * ((N : ℝ) + 2 - (s : ℝ))) / 3 := by
  induction N, hs using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have htop : (((N + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) *
        (((N + 1 : ℕ) : ℝ) + 1 - ((N + 1 : ℕ) : ℝ)) = 0 := by simp
    have hshift :
        ∑ r ∈ Finset.Icc s N,
            ((((N + 1 : ℕ) : ℝ) - (r : ℝ)) * (((N + 1 : ℕ) : ℝ) + 1 - (r : ℝ))) =
          (∑ r ∈ Finset.Icc s N, (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ)))) +
            ∑ r ∈ Finset.Icc s N, 2 * ((N : ℝ) + 1 - (r : ℝ)) := by
      have h1 : ∀ r : ℕ,
          (((N + 1 : ℕ) : ℝ) - (r : ℝ)) * (((N + 1 : ℕ) : ℝ) + 1 - (r : ℝ)) =
            (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) + 2 * ((N : ℝ) + 1 - (r : ℝ)) :=
        fun r ↦ by push_cast; ring
      simp_rw [h1, Finset.sum_add_distrib]
    rw [htop, add_zero, hshift, ih, sum_Icc_two_mul_succ hN]; push_cast; ring

private lemma sum_fdrWeight_even (c : ℤ → ℝ) (hc : ∀ r, c (-r) = c r) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * c r =
      ((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * c 0 +
        ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            ((r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, c (s : ℤ)) := by
  rw [sum_Icc_int_even (fun r ↦ fdrWeight N r * c r) (fun r ↦ by simp [hc r]) N, fdrWeight_zero]
  congr 1
  have hcancel :
      ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            ((r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, c (s : ℤ)) =
        ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 r,
          ((((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) * c (s : ℤ)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_Icc] at hr
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun (s : ℕ) _ ↦ ?_
    calc
      ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
          (r : ℝ)⁻¹ * c (s : ℤ)
        = ((r : ℝ) * (r : ℝ)⁻¹) *
            ((((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) /
              (((N : ℝ) + 1) ^ 2) * c (s : ℤ)) := by
          ring
      _ = (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) /
            (((N : ℝ) + 1) ^ 2) * c (s : ℤ) := by
          rw [mul_inv_cancel₀ hr0, one_mul]
  rw [hcancel]
  have hswap : ∀ M : ℕ,
      ∑ r ∈ Finset.Icc 1 M, ∑ s ∈ Finset.Icc 1 r,
          ((((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) * c (s : ℤ)) =
        ∑ s ∈ Finset.Icc 1 M,
          ((∑ r ∈ Finset.Icc s M, (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ)))) /
            (((N : ℝ) + 1) ^ 2)) * c (s : ℤ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih,
        Finset.sum_Icc_succ_top (by omega), Finset.Icc_self (M + 1), Finset.sum_singleton]
      have hsplit :
          ∑ s ∈ Finset.Icc 1 M,
              ((∑ r ∈ Finset.Icc s (M + 1), (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ)))) /
                (((N : ℝ) + 1) ^ 2)) * c (s : ℤ) =
            (∑ s ∈ Finset.Icc 1 M,
                ((∑ r ∈ Finset.Icc s M, (((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ)))) /
                  (((N : ℝ) + 1) ^ 2)) * c (s : ℤ)) +
              ∑ s ∈ Finset.Icc 1 M,
                ((((N : ℝ) - ((M + 1 : ℕ) : ℝ)) * ((N : ℝ) + 1 - ((M + 1 : ℕ) : ℝ))) /
                  (((N : ℝ) + 1) ^ 2)) * c (s : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_Icc] at hs
        rw [Finset.sum_Icc_succ_top (by omega)]
        ring
      rw [hsplit]
      ring
  rw [hswap N, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hr ↦ ?_
  simp only [Finset.mem_Icc] at hr
  rw [sum_Icc_sub_mul_succ hr.2, fdrWeight_def]
  have habs : |((s : ℤ) : ℝ)| = (s : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg s)]
  rw [habs]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Summation-by-parts identity rewriting the fluctuation-dissipation sum in terms of the
averaged autocorrelation $\bar{C}_r(O, O)$. -/
theorem fdr_eq_averagedAutocorrelation {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O : M → ℝ) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * observableAutocorrelation μ f O O r =
      ((N : ℝ) * ((N : ℝ) + 2)) / (6 * ((N : ℝ) + 1)) * observableAutocorrelation μ f O O 0 +
        ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            averagedAutocorrelation μ f O r := by
  simp_rw [averagedAutocorrelation_def]
  exact sum_fdrWeight_even (fun r ↦ observableAutocorrelation μ f O O r)
    (fun r ↦ observableAutocorrelation_neg μ f O O r) N

/-- **Generalized harmonic asymptotics ($\beta > 1$)**: `Harmonic.genHarmonic N β` converges to the
finite Riemann zeta value $\sum_{r=1}^\infty r^{-\beta}$. -/
theorem genHarmonic_tendsto_tsum_of_one_lt {β : ℝ} (hβ : 1 < β) :
    Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ β)⁻¹) ∧
      Tendsto (fun N : ℕ ↦ Harmonic.genHarmonic N β) atTop
        (𝓝 (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ β)⁻¹)) := by
  have hs0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ β)⁻¹) := Real.summable_nat_rpow_inv.mpr hβ
  have hs : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ β)⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs0
  refine ⟨hs, ?_⟩
  have heq : (fun N : ℕ ↦ Harmonic.genHarmonic N β) =
      fun N ↦ ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) ^ β)⁻¹ := by
    ext N
    rw [Harmonic.genHarmonic_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  rw [heq]
  exact hs.hasSum.tendsto_sum_nat

/-- **Generalized harmonic asymptotics ($\beta = 1$)**: `Harmonic.genHarmonic N 1` satisfies
$H_N^{(1)} \sim \ln N$ as $N \to \infty$. -/
theorem genHarmonic_one_div_log_tendsto_one :
    Tendsto (fun N : ℕ ↦ Harmonic.genHarmonic N 1 / Real.log (N : ℝ)) atTop (𝓝 1) := by
  have hlower : ∀ N : ℕ, Real.log ((N + 1 : ℕ) : ℝ) ≤ Harmonic.genHarmonic N 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Harmonic.genHarmonic_succ, Real.rpow_neg_one]
      have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hN2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hlog :
          Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) ≤
            (((N + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Real.log_div hN2.ne' hN1.ne']
        have h1 : Real.log (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤
            ((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hN2 hN1)
        have h2 : ((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = (((N + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio_log :
      Tendsto (fun N : ℕ ↦ Real.log ((N + 1 : ℕ) : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        Real.log ((N + 1 : ℕ) : ℝ) / Real.log (N : ℝ) =
          1 + Real.log (1 + ((N : ℝ))⁻¹) / Real.log (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      have hprod : ((N + 1 : ℕ) : ℝ) = (N : ℝ) * (1 + ((N : ℝ))⁻¹) := by
        push_cast; field_simp
      rw [hprod, Real.log_mul hNpos.ne' (by positivity), add_div, div_self hlog_ne]
    have hlog1 : Tendsto (fun N : ℕ ↦ Real.log (1 + ((N : ℝ))⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 + ((N : ℝ))⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have hcomp : Tendsto (fun N : ℕ ↦ Real.log (1 + ((N : ℝ))⁻¹)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa [Real.log_one] using hcomp
    rw [tendsto_congr' heq]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog1.div_atTop hlogN)
  have hupper_lim :
      Tendsto (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) = (Real.log (N : ℝ))⁻¹ + 1 := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      field_simp
    rw [tendsto_congr' heq]
    have hinv : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlogN
    simpa only [zero_add] using hinv.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hratio_log hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact div_le_div_of_nonneg_right (hlower N) hlog_pos.le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact div_le_div_of_nonneg_right (Harmonic.genHarmonic_one_le_one_add_log (by omega))
      hlog_pos.le

private lemma mvt_rpow_step (β : ℝ) (hβ : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      (((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β) = c ^ (-β) := by
  have hp : 0 < 1 - β := sub_pos.mpr hβ
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  let g : ℝ → ℝ := fun t ↦ t ^ (1 - β) / (1 - β)
  have hg_cont : ContinuousOn g (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have htpos : 0 < t := lt_of_lt_of_le hkpos ht.1
    exact (Real.continuousAt_rpow_const t (1 - β) (Or.inl htpos.ne')).div_const _
  have hg_deriv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt g (t ^ (-β)) t := by
    intro t ht
    have htpos : 0 < t := lt_trans hkpos ht.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl htpos.ne')).div_const (1 - β)
    refine hd.congr_deriv ?_
    have h1β : 1 - β ≠ 0 := hp.ne'
    have hexp : 1 - β - 1 = -β := by ring
    rw [hexp]; field_simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t ^ (-β)) hlt hg_cont hg_deriv
  refine ⟨c, hc, ?_⟩
  have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  dsimp [g] at hslope
  rw [hdiff1, div_one] at hslope
  rw [sub_div, ← hslope]

/-- **Generalized harmonic asymptotics ($\beta < 1$)**:
$H_N^{(\beta)} \sim \frac{N^{1-\beta}}{1-\beta}$ as $N \to \infty$. -/
theorem genHarmonic_tendsto_rpow_of_lt_one {β : ℝ} (hβ : β < 1) :
    Tendsto (fun N : ℕ ↦ Harmonic.genHarmonic N β / ((N : ℝ) ^ (1 - β) / (1 - β)))
      atTop (𝓝 1) := by
  have hp : 0 < 1 - β := sub_pos.mpr hβ
  have hstep : ∀ k : ℕ, 1 ≤ k →
      min ((k : ℝ) ^ (-β)) (((k + 1 : ℕ) : ℝ) ^ (-β)) ≤
          (((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β) ∧
        (((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β) ≤
          max ((k : ℝ) ^ (-β)) (((k + 1 : ℕ) : ℝ) ^ (-β)) := by
    intro k hk
    obtain ⟨c, hc, hdiff⟩ := mvt_rpow_step β hβ hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcpos : 0 < c := lt_trans hkpos hc.1
    rw [hdiff]
    by_cases hβ0 : 0 ≤ -β
    · have h1 : (k : ℝ) ^ (-β) ≤ c ^ (-β) := Real.rpow_le_rpow hkpos.le hc.1.le hβ0
      have h2 : c ^ (-β) ≤ ((k + 1 : ℕ) : ℝ) ^ (-β) :=
        Real.rpow_le_rpow hcpos.le hc.2.le hβ0
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
    · push Not at hβ0
      have h1 : ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ c ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hcpos hc.2.le hβ0.le
      have h2 : c ^ (-β) ≤ (k : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hkpos hc.1.le hβ0.le
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
  have htelescope : ∀ a b : ℕ, a ≤ b →
      ∑ k ∈ Finset.Icc a b, ((((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β)) =
        (((b + 1 : ℕ) : ℝ) ^ (1 - β) - (a : ℝ) ^ (1 - β)) / (1 - β) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  have hlower : ∀ N : ℕ, 2 ≤ N →
      ((N : ℝ) ^ (1 - β) - 1) / (1 - β) ≤ Harmonic.genHarmonic N β := by
    intro N hN
    by_cases hβ0 : 0 ≤ -β
    · have hsum :
          ∑ k ∈ Finset.Icc 1 (N - 1),
              ((((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β)) ≤
            ∑ k ∈ Finset.Icc 1 (N - 1), ((k + 1 : ℕ) : ℝ) ^ (-β) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hs := (hstep k hk1).2
        have hmax : max ((k : ℝ) ^ (-β)) (((k + 1 : ℕ) : ℝ) ^ (-β)) =
            ((k + 1 : ℕ) : ℝ) ^ (-β) := by
          refine max_eq_right (Real.rpow_le_rpow (Nat.cast_nonneg k) ?_ hβ0)
          push_cast; linarith
        rwa [hmax] at hs
      have hsub : N - 1 + 1 = N := by omega
      rw [htelescope 1 (N - 1) (by omega), hsub, Nat.cast_one, Real.one_rpow] at hsum
      have hle_gen :
          ∑ k ∈ Finset.Icc 1 (N - 1), ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ Harmonic.genHarmonic N β := by
        have hbij :
            ∑ k ∈ Finset.Icc 1 (N - 1), ((k + 1 : ℕ) : ℝ) ^ (-β) =
              ∑ r ∈ Finset.Icc 2 N, (r : ℝ) ^ (-β) := by
          refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
            (fun r hr ↦ ?_) (fun k _ ↦ rfl)
          · simp only [Finset.mem_Icc] at hk ⊢; omega
          · simp only [Finset.mem_Icc] at hr
            exact ⟨r - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        rw [hbij, Harmonic.genHarmonic_def]
        have hIcc : Finset.Icc 2 N ⊆ Finset.Icc 1 N := fun r hr ↦ by
          simp only [Finset.mem_Icc] at hr ⊢; omega
        exact Finset.sum_le_sum_of_subset_of_nonneg hIcc fun _ _ _ ↦ by positivity
      exact hsum.trans hle_gen
    · push Not at hβ0
      have hsum :
          ∑ k ∈ Finset.Icc 1 (N - 1),
              ((((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β)) ≤
            ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) ^ (-β) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hs := (hstep k hk1).2
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmax : max ((k : ℝ) ^ (-β)) (((k + 1 : ℕ) : ℝ) ^ (-β)) = (k : ℝ) ^ (-β) := by
          refine max_eq_left (Real.rpow_le_rpow_of_nonpos hkpos ?_ hβ0.le)
          push_cast; linarith
        rwa [hmax] at hs
      have hsub : N - 1 + 1 = N := by omega
      rw [htelescope 1 (N - 1) (by omega), hsub, Nat.cast_one, Real.one_rpow] at hsum
      have hle_gen : ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) ^ (-β) ≤ Harmonic.genHarmonic N β := by
        rw [Harmonic.genHarmonic_def]
        have hIcc : Finset.Icc 1 (N - 1) ⊆ Finset.Icc 1 N := fun r hr ↦ by
          simp only [Finset.mem_Icc] at hr ⊢; omega
        exact Finset.sum_le_sum_of_subset_of_nonneg hIcc fun _ _ _ ↦ by positivity
      exact hsum.trans hle_gen
  have hupper : ∀ N : ℕ, 2 ≤ N →
      Harmonic.genHarmonic N β ≤ 1 + (((N + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) := by
    intro N hN
    by_cases hβ0 : 0 ≤ -β
    · have hsum :
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β) ≤
            ∑ k ∈ Finset.Icc 1 N,
              ((((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hs := (hstep k hk1).1
        have hmin : min ((k : ℝ) ^ (-β)) (((k + 1 : ℕ) : ℝ) ^ (-β)) = (k : ℝ) ^ (-β) := by
          refine min_eq_left (Real.rpow_le_rpow (Nat.cast_nonneg k) ?_ hβ0)
          push_cast; linarith
        rwa [hmin] at hs
      rw [htelescope 1 N (by omega), Nat.cast_one, Real.one_rpow] at hsum
      rw [Harmonic.genHarmonic_def]
      linarith
    · push Not at hβ0
      have hsum :
          ∑ k ∈ Finset.Icc 1 (N - 1), ((k + 1 : ℕ) : ℝ) ^ (-β) ≤
            ∑ k ∈ Finset.Icc 1 (N - 1),
              ((((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hs := (hstep k hk1).1
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmin : min ((k : ℝ) ^ (-β)) (((k + 1 : ℕ) : ℝ) ^ (-β)) =
            ((k + 1 : ℕ) : ℝ) ^ (-β) := by
          refine min_eq_right (Real.rpow_le_rpow_of_nonpos hkpos ?_ hβ0.le)
          push_cast; linarith
        rwa [hmin] at hs
      have hsub : N - 1 + 1 = N := by omega
      rw [htelescope 1 (N - 1) (by omega), hsub, Nat.cast_one, Real.one_rpow] at hsum
      have hsplit : Harmonic.genHarmonic N β =
          1 + ∑ k ∈ Finset.Icc 1 (N - 1), ((k + 1 : ℕ) : ℝ) ^ (-β) := by
        have hsplit_set : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1not : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
        rw [Harmonic.genHarmonic_def, hsplit_set, Finset.sum_insert h1not]
        have h1 : ((1 : ℕ) : ℝ) ^ (-β) = 1 := by simp
        rw [h1]
        congr 1
        refine Finset.sum_bij (fun r _ ↦ r - 1) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
          (fun k hk ↦ ?_) (fun r hr ↦ ?_)
        · simp only [Finset.mem_Icc] at hr ⊢; omega
        · simp only [Finset.mem_Icc] at hr₁ hr₂; omega
        · simp only [Finset.mem_Icc] at hk
          exact ⟨k + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · simp only [Finset.mem_Icc] at hr
          have heq : r - 1 + 1 = r := by omega
          rw [heq]
      have hmono : ((N : ℝ) ^ (1 - β) - 1) / (1 - β) ≤
          (((N + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) := by
        gcongr; linarith
      linarith
  have hp_top : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hinv_top : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (1 - β))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hp_top
  have hratio_pow :
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (1 - β) / (N : ℝ) ^ (1 - β)) atTop (𝓝 1) := by
    have hr : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have heq : ∀ᶠ N : ℕ in atTop,
          ((N + 1 : ℕ) : ℝ) / (N : ℝ) = 1 + ((N : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
      rw [tendsto_congr' heq]
      have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have hpow : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (1 - β))
        atTop (𝓝 ((1 : ℝ) ^ (1 - β))) :=
      (Real.continuousAt_rpow_const 1 (1 - β) (Or.inl one_ne_zero)).tendsto.comp hr
    rw [Real.one_rpow] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [Real.div_rpow (by positivity) hN0]
  have hlo : Tendsto (fun N : ℕ ↦ (((N : ℝ) ^ (1 - β) - 1) / (1 - β)) /
      ((N : ℝ) ^ (1 - β) / (1 - β))) atTop (𝓝 1) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        (((N : ℝ) ^ (1 - β) - 1) / (1 - β)) / ((N : ℝ) ^ (1 - β) / (1 - β)) =
          1 - ((N : ℝ) ^ (1 - β))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow0 : (N : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      have hp0 : 1 - β ≠ 0 := hp.ne'
      field_simp
    rw [tendsto_congr' heq]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_top
  have hhi : Tendsto (fun N : ℕ ↦ (1 + (((N + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β)) /
      ((N : ℝ) ^ (1 - β) / (1 - β))) atTop (𝓝 1) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        (1 + (((N + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β)) / ((N : ℝ) ^ (1 - β) / (1 - β)) =
          (1 - β) * ((N : ℝ) ^ (1 - β))⁻¹ +
            (((N + 1 : ℕ) : ℝ) ^ (1 - β) / (N : ℝ) ^ (1 - β) - ((N : ℝ) ^ (1 - β))⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow0 : (N : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      have hp0 : 1 - β ≠ 0 := hp.ne'
      field_simp
    rw [tendsto_congr' heq]
    have ht1 : Tendsto (fun N : ℕ ↦ (1 - β) * ((N : ℝ) ^ (1 - β))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv_top.const_mul (1 - β)
    have ht2 : Tendsto (fun N : ℕ ↦
        ((N + 1 : ℕ) : ℝ) ^ (1 - β) / (N : ℝ) ^ (1 - β) - ((N : ℝ) ^ (1 - β))⁻¹)
        atTop (𝓝 1) := by
      simpa only [sub_zero] using hratio_pow.sub hinv_top
    simpa only [zero_add] using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hden : 0 < (N : ℝ) ^ (1 - β) / (1 - β) :=
      div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hp
    exact div_le_div_of_nonneg_right (hlower N hN) hden.le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hden : 0 < (N : ℝ) ^ (1 - β) / (1 - β) :=
      div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hp
    exact div_le_div_of_nonneg_right (hupper N hN) hden.le

/-- Polynomial decay bound on the averaged-autocorrelation remainder term in terms of generalized
harmonic numbers `Harmonic.genHarmonic`. -/
theorem weaklyMixing_poly_decay_bound {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O : M → ℝ) (N : ℕ) {K α : ℝ}
    (hdecay : ∀ r ∈ Finset.Icc 1 N, |averagedAutocorrelation μ f O r| ≤ K / ((r : ℝ) ^ α)) :
    |∑ r ∈ Finset.Icc 1 N,
      ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
        averagedAutocorrelation μ f O r| ≤
      K * ((N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (α - 1) -
        (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 2) +
        1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)) := by
  have hle :
      |∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            averagedAutocorrelation μ f O r| ≤
        ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            (K / ((r : ℝ) ^ α)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr' ↦ ?_)
    have hr := Finset.mem_Icc.mp hr'
    have hw :
        0 ≤ ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) := by
      have h1 : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr.2
      have h2 : (r : ℝ) ≤ (N : ℝ) + 1 := by linarith
      have h1' : 0 ≤ (N : ℝ) - (r : ℝ) := by linarith
      have h2' : 0 ≤ (N : ℝ) + 1 - (r : ℝ) := by linarith
      positivity
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hdecay r hr') hw
  have hid :
      ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) * ((N : ℝ) - (r : ℝ)) * ((N : ℝ) + 1 - (r : ℝ))) / (((N : ℝ) + 1) ^ 2) *
            (K / ((r : ℝ) ^ α)) =
        K * ((N : ℝ) / ((N : ℝ) + 1) * Harmonic.genHarmonic N (α - 1) -
          (2 * (N : ℝ) + 1) / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 2) +
          1 / (((N : ℝ) + 1) ^ 2) * Harmonic.genHarmonic N (α - 3)) := by
    simp only [Harmonic.genHarmonic_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_Icc] at hr
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrne : (r : ℝ) ≠ 0 := hrpos.ne'
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hr1 : (r : ℝ) ^ (-(α - 1)) = (r : ℝ) * ((r : ℝ) ^ α)⁻¹ := by
      rw [Real.rpow_neg hrpos.le, Real.rpow_sub_one hrne, inv_div, div_eq_mul_inv, mul_comm]
    have hr2 : (r : ℝ) ^ (-(α - 2)) = (r : ℝ) ^ 2 * ((r : ℝ) ^ α)⁻¹ := by
      have : α - 2 = (α - 1) - 1 := by ring
      rw [Real.rpow_neg hrpos.le, this, Real.rpow_sub_one hrne, inv_div, div_eq_mul_inv,
        ← Real.rpow_neg hrpos.le, hr1]
      ring
    have hr3 : (r : ℝ) ^ (-(α - 3)) = (r : ℝ) ^ 3 * ((r : ℝ) ^ α)⁻¹ := by
      have : α - 3 = (α - 2) - 1 := by ring
      rw [Real.rpow_neg hrpos.le, this, Real.rpow_sub_one hrne, inv_div, div_eq_mul_inv,
        ← Real.rpow_neg hrpos.le, hr2]
      ring
    rw [hr1, hr2, hr3, div_eq_mul_inv]
    field_simp
    ring
  exact hle.trans_eq hid

theorem tendsto_genHarmonic_div_self_of_pos {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ Harmonic.genHarmonic N β / (N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun r : ℕ ↦ ((r : ℝ) ^ β)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨R₀, hR₀⟩ := hpow (ε / 2) (half_pos hε)
  let R := max R₀ 1
  let C := Harmonic.genHarmonic R β
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max R N₀, fun N hN ↦ ?_⟩
  have hNR : R ≤ N := (le_max_left R N₀).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right R N₀).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : Harmonic.genHarmonic N β ≤ C + (N : ℝ) * (ε / 2) := by
    have hunion : Finset.Icc 1 N = Finset.Icc 1 R ∪ Finset.Icc (R + 1) N := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 R) (Finset.Icc (R + 1) N) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [Harmonic.genHarmonic_def, hunion, Finset.sum_union hdisj]
    have htail : ∑ r ∈ Finset.Icc (R + 1) N, (r : ℝ) ^ (-β) ≤ (N : ℝ) * (ε / 2) := by
      have hterm : ∀ r ∈ Finset.Icc (R + 1) N, (r : ℝ) ^ (-β) ≤ ε / 2 := by
        intro r hr
        simp only [Finset.mem_Icc] at hr
        have hdist := hR₀ r (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        rw [Real.rpow_neg (Nat.cast_nonneg r)]
        exact hdist.le
      calc
        ∑ r ∈ Finset.Icc (R + 1) N, (r : ℝ) ^ (-β)
          ≤ ∑ _r ∈ Finset.Icc (R + 1) N, (ε / 2) := Finset.sum_le_sum hterm
        _ = ((N - R : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Icc, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (ε / 2) := by gcongr; exact Nat.sub_le N R
    exact add_le_add_right htail _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Harmonic.genHarmonic_nonneg N β) hNpos.le)]
  have hC : C / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    have hgt : 2 * C / ε < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hNN₀)
    rw [div_lt_iff₀ hε] at hgt
    linarith
  calc
    Harmonic.genHarmonic N β / (N : ℝ) ≤ (C + (N : ℝ) * (ε / 2)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hsplit hNpos.le
    _ = C / (N : ℝ) + ε / 2 := by field_simp
    _ < ε / 2 + ε / 2 := add_lt_add_left hC _
    _ = ε := add_halves ε

theorem genHarmonic_le_of_nonpos {β : ℝ} (hβ : β ≤ 0) (N : ℕ) :
    Harmonic.genHarmonic N β ≤ (N : ℝ) ^ (1 - β) := by
  have hterm : ∀ r ∈ Finset.Icc 1 N, (r : ℝ) ^ (-β) ≤ (N : ℝ) ^ (-β) := fun r hr ↦
    Real.rpow_le_rpow (Nat.cast_nonneg r) (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2) (by linarith)
  calc
    Harmonic.genHarmonic N β ≤ ∑ _r ∈ Finset.Icc 1 N, (N : ℝ) ^ (-β) := by
      rw [Harmonic.genHarmonic_def]; exact Finset.sum_le_sum hterm
    _ = (N : ℝ) * (N : ℝ) ^ (-β) := by simp [Nat.card_Icc, nsmul_eq_mul]
    _ = (N : ℝ) ^ (1 - β) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp [Real.zero_rpow (by linarith : (1 - β : ℝ) ≠ 0)]
        · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have : (1 - β : ℝ) = 1 + (-β) := by ring
          rw [this, Real.rpow_add hNpos, Real.rpow_one]

theorem genHarmonic_le_self_of_nonneg {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    Harmonic.genHarmonic N β ≤ (N : ℝ) := by
  have hterm : ∀ r ∈ Finset.Icc 1 N, (r : ℝ) ^ (-β) ≤ 1 := fun r hr ↦
    Real.rpow_le_one_of_one_le_of_nonpos
      (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1) (by linarith)
  calc
    Harmonic.genHarmonic N β ≤ ∑ _r ∈ Finset.Icc 1 N, (1 : ℝ) := by
      rw [Harmonic.genHarmonic_def]; exact Finset.sum_le_sum hterm
    _ = (N : ℝ) := by simp [Nat.card_Icc, nsmul_eq_mul]

end

end Papers.arxiv_2507_18617
