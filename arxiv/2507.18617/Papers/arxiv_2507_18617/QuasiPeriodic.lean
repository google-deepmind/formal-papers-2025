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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quasi-Periodic Ergodic Non-Mixing Systems and `main.tex:770` Counterexample

This module formalizes Appendix C.1 (`\label{app_ergodicNotMixing}`) of Karve, Rose, and
Campbell, analyzing the fluctuation-dissipation sum when the autocorrelation has a finite
quasi-periodic spectral expansion $C_r(O, O) = \sum_{\omega \in \Omega} A_\omega \cos(\omega r)$
with non-resonant frequencies ($\sin(\omega/2) \ne 0$). It also supplies a concrete ergodic,
non-weakly-mixing system witness on `(Bool, Bool.not, uniformBoolMeasure)` exhibiting the exact
mode $\omega = \pi$, simultaneously establishing non-vacuity of the main hypotheses and refuting the
literal $\mathcal{O}(1/N^3)$ remainder with phase $N\omega$ claimed in `main.tex:770`.

## Main declarations

- `Papers.arxiv_2507_18617.quasiPeriodic_driftVar_exact`: exact closed form for a single
  non-resonant cosine mode with denominator $(N+1)^2$ and phase $(N+1)\omega$.
- `Papers.arxiv_2507_18617.quasiPeriodic_driftVar_asymptotics`: repaired
  $\mathcal{O}(N^{-3})$ asymptotic expansion (retaining phase $(N+1)\omega$).
- `Papers.arxiv_2507_18617.quasiPeriodic_driftVar_asymptotics_sq`:
  $\mathcal{O}(N^{-2})$ asymptotic bound matching the literal $N\omega$ phase in `main.tex:770`.
- `Papers.arxiv_2507_18617.quasiPeriodic_driftVar_tendsto`,
  `Papers.arxiv_2507_18617.quasiPeriodic_meanDriftVar_tendsto`, and
  `Papers.arxiv_2507_18617.quasiPeriodic_diffusionExponent_tendsto_zero`: saturation of
  $\langle \sigma_N^2 \rangle$ at $\sum_\omega A_\omega / (4 \sin^2(\omega/2))$ and regular
  diffusion exponent $\gamma(N) \to 0$.
- `Papers.arxiv_2507_18617.boolFlipObservable`,
  `Papers.arxiv_2507_18617.boolFlip_ergodic_not_weaklyMixing`,
  `Papers.arxiv_2507_18617.boolFlip_autocorrelation`,
  `Papers.arxiv_2507_18617.boolFlip_meanDriftVar_tendsto`, and
  `Papers.arxiv_2507_18617.quasiPeriodic_eq770_counterexample`: concrete ergodic non-mixing
  witness and disproof showing that the literal `main.tex:770` remainder fails to be
  $\mathcal{O}(N^{-3})$.

## Source correspondence

- `main.tex`, Section 3 (`\label{tab_class}`, regular regime
  $\gamma = 0$) and Appendix C.1 (`\label{app_ergodicNotMixing}`, `main.tex:766–772`).

## Formalization Notes

- In `main.tex:770` (Appendix C.1), the oscillatory numerator
  $1 - \cos(N\omega)$ uses $N$ instead of $N+1$ (from summing $n = 0, \dots, N$); shifting $N+1$
  to $N$ inside $\cos$ leaves a $\Theta(N^{-2})$ discrepancy whenever $\sin(\omega/2) \ne 0$ and
  $\sin\omega$ or alternating parity differs (`quasiPeriodic_eq770_counterexample`), so literal
  `main.tex:770` is only $\mathcal{O}(N^{-2})$ (`quasiPeriodic_driftVar_asymptotics_sq`), while
  retaining $\cos((N+1)\omega)$ restores $\mathcal{O}(N^{-3})$
  (`quasiPeriodic_driftVar_asymptotics`).
-/

open Asymptotics Filter MeasureTheory Topology

namespace Papers.arxiv_2507_18617

public section

private lemma abs_nat_cast_real (n : ℕ) : |(n : ℝ)| = (n : ℝ) :=
  abs_of_nonneg (Nat.cast_nonneg n)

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

private lemma sum_Icc_neg_succ (g : ℤ → ℝ) (M : ℕ) :
    ∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ), g r =
      (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g r) +
        g ((M + 1 : ℕ) : ℤ) + g (-((M + 1 : ℕ) : ℤ)) := by
  rw [sum_Icc_int_split g (M + 1), sum_Icc_int_split g M, Finset.sum_Icc_succ_top (by omega)]
  ring

private lemma sum_Icc_cos_mul_sin_half (ω : ℝ) (M : ℕ) :
    (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.cos (ω * (r : ℝ))) * Real.sin (ω / 2) =
      Real.sin (((M : ℝ) + 1 / 2) * ω) := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, Int.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      mul_zero, Real.cos_zero, one_mul, zero_add]
    ring_nf
  | succ M ih =>
    rw [sum_Icc_neg_succ _ M]
    simp only [Int.cast_neg, Int.cast_natCast, mul_neg, Real.cos_neg]
    have hstep :
        2 * Real.cos (ω * ((M + 1 : ℕ) : ℝ)) * Real.sin (ω / 2) =
          Real.sin ((((M + 1 : ℕ) : ℝ) + 1 / 2) * ω) - Real.sin (((M : ℝ) + 1 / 2) * ω) := by
      have ha : (((M + 1 : ℕ) : ℝ) + 1 / 2) * ω = ω * ((M + 1 : ℕ) : ℝ) + ω / 2 := by ring
      have hb : ((M : ℝ) + 1 / 2) * ω = ω * ((M + 1 : ℕ) : ℝ) - ω / 2 := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
    calc
      ((∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.cos (ω * (r : ℝ))) +
          Real.cos (ω * ((M + 1 : ℕ) : ℝ)) +
          Real.cos (ω * ((M + 1 : ℕ) : ℝ))) * Real.sin (ω / 2)
        = (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.cos (ω * (r : ℝ))) * Real.sin (ω / 2) +
            2 * Real.cos (ω * ((M + 1 : ℕ) : ℝ)) * Real.sin (ω / 2) := by ring
      _ = Real.sin ((((M + 1 : ℕ) : ℝ) + 1 / 2) * ω) := by rw [ih, hstep]; ring

private lemma cos_eq_one_sub_two_sin_sq_half (ω : ℝ) :
    Real.cos ω = 1 - 2 * Real.sin (ω / 2) ^ 2 := by
  have h1 : Real.cos ω = Real.cos (ω / 2) ^ 2 - Real.sin (ω / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (ω / 2)
  have h2 := Real.sin_sq_add_cos_sq (ω / 2)
  linarith

private lemma sum_Icc_lin_cos (ω : ℝ) (M : ℕ) :
    (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((M : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ))) * (2 * Real.sin (ω / 2) ^ 2) =
      1 - Real.cos (((M + 1 : ℕ) : ℝ) * ω) := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, Int.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      abs_zero, sub_zero, zero_add, mul_zero, Real.cos_zero, mul_one, one_mul, Nat.cast_one]
    linarith [cos_eq_one_sub_two_sin_sq_half ω]
  | succ M ih =>
    have hdiff :
        (∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            (((M + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ))) -
          (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((M : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ))) =
          ∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            Real.cos (ω * (r : ℝ)) := by
      rw [sum_Icc_neg_succ _ M, sum_Icc_neg_succ (fun r ↦ Real.cos (ω * (r : ℝ))) M]
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_nat_cast_real, mul_neg,
        Real.cos_neg, add_sub_cancel_left, one_mul]
      rw [add_assoc, add_assoc, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast; ring
    have hstep :
        (∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            Real.cos (ω * (r : ℝ))) * (2 * Real.sin (ω / 2) ^ 2) =
          Real.cos (((M + 1 : ℕ) : ℝ) * ω) - Real.cos (((M + 2 : ℕ) : ℝ) * ω) := by
      calc
        (∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            Real.cos (ω * (r : ℝ))) * (2 * Real.sin (ω / 2) ^ 2)
          = 2 * ((∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
              Real.cos (ω * (r : ℝ))) * Real.sin (ω / 2)) * Real.sin (ω / 2) := by ring
        _ = 2 * Real.sin ((((M + 1 : ℕ) : ℝ) + 1 / 2) * ω) * Real.sin (ω / 2) := by
              rw [sum_Icc_cos_mul_sin_half]
        _ = Real.cos (((M + 1 : ℕ) : ℝ) * ω) - Real.cos (((M + 2 : ℕ) : ℝ) * ω) := by
              have ha : (((M + 2 : ℕ) : ℝ) * ω) = (((M + 1 : ℕ) : ℝ) + 1 / 2) * ω + ω / 2 := by
                push_cast; ring
              have hb : (((M + 1 : ℕ) : ℝ) * ω) = (((M + 1 : ℕ) : ℝ) + 1 / 2) * ω - ω / 2 := by
                push_cast; ring
              rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    have hsum :
        (∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            (((M + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ))) =
          (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              ((M : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ))) +
            ∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
              Real.cos (ω * (r : ℝ)) := by linarith
    rw [hsum, add_mul, ih, hstep]; ring

private lemma sum_Icc_quad_cos (ω : ℝ) (M : ℕ) :
    (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (((M : ℝ) - |(r : ℝ)|) * ((M : ℝ) + 1 - |(r : ℝ)|)) / 2 * Real.cos (ω * (r : ℝ))) *
      (4 * Real.sin (ω / 2) ^ 4) =
      (2 * (M : ℝ) + 1) * Real.sin (ω / 2) ^ 2 -
        (Real.cos ((M : ℝ) * ω) - Real.cos (((M + 1 : ℕ) : ℝ) * ω)) / 2 := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, Int.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      abs_zero, sub_zero, zero_mul, zero_div, zero_add, Nat.cast_one, one_mul, Real.cos_zero]
    linarith [cos_eq_one_sub_two_sin_sq_half ω]
  | succ M ih =>
    have hdiff :
        (∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            ((((M + 1 : ℕ) : ℝ) - |(r : ℝ)|) * (((M + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|)) / 2 *
              Real.cos (ω * (r : ℝ))) -
          (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (((M : ℝ) - |(r : ℝ)|) * ((M : ℝ) + 1 - |(r : ℝ)|)) / 2 * Real.cos (ω * (r : ℝ))) =
          ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((M : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ)) := by
      rw [sum_Icc_neg_succ _ M]
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_nat_cast_real, sub_self, zero_mul,
        zero_div, add_zero]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast; ring
    have hsum :
        (∑ r ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            ((((M + 1 : ℕ) : ℝ) - |(r : ℝ)|) * (((M + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|)) / 2 *
              Real.cos (ω * (r : ℝ))) =
          (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              (((M : ℝ) - |(r : ℝ)|) * ((M : ℝ) + 1 - |(r : ℝ)|)) / 2 * Real.cos (ω * (r : ℝ))) +
            ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              ((M : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ)) := by linarith
    have hstep :
        (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((M : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ))) * (4 * Real.sin (ω / 2) ^ 4) =
          (1 - Real.cos (((M + 1 : ℕ) : ℝ) * ω)) * (2 * Real.sin (ω / 2) ^ 2) := by
      calc
        (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((M : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ))) * (4 * Real.sin (ω / 2) ^ 4)
          = ((∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              ((M : ℝ) + 1 - |(r : ℝ)|) * Real.cos (ω * (r : ℝ))) * (2 * Real.sin (ω / 2) ^ 2)) *
              (2 * Real.sin (ω / 2) ^ 2) := by ring
        _ = (1 - Real.cos (((M + 1 : ℕ) : ℝ) * ω)) * (2 * Real.sin (ω / 2) ^ 2) := by
              rw [sum_Icc_lin_cos]
    have htrig :
        Real.cos ((M : ℝ) * ω) + Real.cos (((M + 2 : ℕ) : ℝ) * ω) =
          2 * Real.cos (((M + 1 : ℕ) : ℝ) * ω) * Real.cos ω := by
      have ha : ((M + 2 : ℕ) : ℝ) * ω = ((M + 1 : ℕ) : ℝ) * ω + ω := by push_cast; ring
      have hb : (M : ℝ) * ω = ((M + 1 : ℕ) : ℝ) * ω - ω := by push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    have hcos_prod :
        Real.cos (((M + 1 : ℕ) : ℝ) * ω) * (2 * Real.sin (ω / 2) ^ 2) =
          Real.cos (((M + 1 : ℕ) : ℝ) * ω) * (1 - Real.cos ω) := by
      rw [cos_eq_one_sub_two_sin_sq_half ω]; ring
    have hlin : (2 * ((M + 1 : ℕ) : ℝ) + 1) = (2 * (M : ℝ) + 1) + 2 := by push_cast; ring
    have hM2 : (((M + 1 + 1 : ℕ) : ℝ)) = ((M + 2 : ℕ) : ℝ) := rfl
    rw [hsum, add_mul, ih, hstep, hlin, hM2]
    linarith

/-- Exact fluctuation-dissipation sum for a single non-resonant cosine mode
$C_r = \cos(\omega r)$ with $\sin(\omega / 2) \ne 0$. -/
theorem quasiPeriodic_driftVar_exact {ω : ℝ} (hω : Real.sin (ω / 2) ≠ 0) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * Real.cos (ω * (r : ℝ)) =
      1 / (4 * (Real.sin (ω / 2)) ^ 2) -
        (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) /
          (8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω / 2)) ^ 4) := by
  have hs2 : (Real.sin (ω / 2)) ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hs4 : (Real.sin (ω / 2)) ^ 4 ≠ 0 := pow_ne_zero 4 hω
  have hscaled :
      (((N + 1 : ℕ) : ℝ) ^ 2) *
          (∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * Real.cos (ω * (r : ℝ))) =
        (((N + 1 : ℕ) : ℝ) ^ 2) / (4 * (Real.sin (ω / 2)) ^ 2) -
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) / (8 * (Real.sin (ω / 2)) ^ 4) := by
    induction N with
    | zero =>
      simp only [Nat.cast_zero, Int.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
        fdrWeight_zero, zero_mul, zero_div, mul_zero, zero_add, Nat.cast_one, one_pow,
        one_mul, Real.cos_zero]
      have hcos := cos_eq_one_sub_two_sin_sq_half ω
      field_simp
      linarith
    | succ N ih =>
      have hdiff :
          (((N + 2 : ℕ) : ℝ) ^ 2) *
              (∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
                fdrWeight (N + 1) r * Real.cos (ω * (r : ℝ))) -
            (((N + 1 : ℕ) : ℝ) ^ 2) *
              (∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * Real.cos (ω * (r : ℝ))) =
            ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              ((((N + 1 : ℕ) : ℝ) - |(r : ℝ)|) * (((N + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|)) / 2 *
                Real.cos (ω * (r : ℝ)) := by
        rw [sum_Icc_neg_succ _ N, sum_Icc_neg_succ _ N]
        have h0a : fdrWeight (N + 1) ((N + 1 : ℕ) : ℤ) = 0 := fdrWeight_self (N + 1)
        have h0b : fdrWeight (N + 1) (-((N + 1 : ℕ) : ℤ)) = 0 := by
          rw [fdrWeight_neg]; exact h0a
        rw [h0a, h0b]
        simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_nat_cast_real, sub_self, zero_mul,
          zero_div, add_zero, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [fdrWeight_def, fdrWeight_def]
        push_cast
        have hne1 : (N : ℝ) + 1 ≠ 0 := by positivity
        have hne2 : (N : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      have hquad' :
          (∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              ((((N + 1 : ℕ) : ℝ) - |(r : ℝ)|) * (((N + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|)) / 2 *
                Real.cos (ω * (r : ℝ))) =
            ((2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.sin (ω / 2) ^ 2 -
              (Real.cos (((N + 1 : ℕ) : ℝ) * ω) - Real.cos (((N + 2 : ℕ) : ℝ) * ω)) / 2) /
              (4 * Real.sin (ω / 2) ^ 4) := by
        rw [eq_div_iff (by positivity)]
        exact sum_Icc_quad_cos ω (N + 1)
      have hsum :
          (((N + 2 : ℕ) : ℝ) ^ 2) *
              (∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
                fdrWeight (N + 1) r * Real.cos (ω * (r : ℝ))) =
            (((N + 1 : ℕ) : ℝ) ^ 2) *
                (∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * Real.cos (ω * (r : ℝ))) +
              ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
                ((((N + 1 : ℕ) : ℝ) - |(r : ℝ)|) * (((N + 1 : ℕ) : ℝ) + 1 - |(r : ℝ)|)) / 2 *
                  Real.cos (ω * (r : ℝ)) := by linarith
      have hN12 : (((N + 1 + 1 : ℕ) : ℝ)) = ((N + 2 : ℕ) : ℝ) := rfl
      rw [hN12, hsum, ih, hquad']
      push_cast
      field_simp
      ring
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * Real.cos (ω * (r : ℝ))
      = ((((N + 1 : ℕ) : ℝ) ^ 2) *
          (∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fdrWeight N r * Real.cos (ω * (r : ℝ)))) /
          (((N + 1 : ℕ) : ℝ) ^ 2) := by field_simp
    _ = 1 / (4 * (Real.sin (ω / 2)) ^ 2) -
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) /
            (8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω / 2)) ^ 4) := by
          rw [hscaled]; field_simp

private lemma sum_fdrWeight_quasiPeriodic {Ω : Finset ℝ} (A : ℝ → ℝ)
    (hΩ : ∀ ω ∈ Ω, Real.sin (ω / 2) ≠ 0) (N : ℕ) :
    ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fdrWeight N r * (∑ ω ∈ Ω, A ω * Real.cos (ω * (r : ℝ))) =
      ∑ ω ∈ Ω, A ω * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
        (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) /
          (8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω / 2)) ^ 4)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  have hfactor :
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fdrWeight N r * (A ω * Real.cos (ω * (r : ℝ))) =
        A ω * ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fdrWeight N r * Real.cos (ω * (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfactor, quasiPeriodic_driftVar_exact (hΩ ω hω) N]

private lemma abs_one_sub_cos_le_two (x : ℝ) : |1 - Real.cos x| ≤ 2 := by
  calc
    |1 - Real.cos x| ≤ |1| + |Real.cos x| := abs_sub _ _
    _ ≤ 1 + 1 := by simp [Real.abs_cos_le_one]
    _ = 2 := by norm_num

private lemma sin_half_pow_four_pos {ω : ℝ} (hω : Real.sin (ω / 2) ≠ 0) :
    0 < (Real.sin (ω / 2)) ^ 4 := by
  have : (Real.sin (ω / 2)) ^ 4 = ((Real.sin (ω / 2)) ^ 2) ^ 2 := by ring
  rw [this]
  exact sq_pos_of_ne_zero (pow_ne_zero 2 hω)

/-- Repaired asymptotic expansion up to $\mathcal{O}(N^{-3})$ for a finite superposition of
non-resonant cosine modes $C_r = \sum_{\omega \in \Omega} A_\omega \cos(\omega r)$ (retaining phase
$(N+1)\omega$). -/
theorem quasiPeriodic_driftVar_asymptotics {Ω : Finset ℝ} (A : ℝ → ℝ)
    (hΩ : ∀ ω ∈ Ω, Real.sin (ω / 2) ≠ 0) :
    (fun N : ℕ ↦
      (∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fdrWeight N r * (∑ ω ∈ Ω, A ω * Real.cos (ω * (r : ℝ)))) -
      ∑ ω ∈ Ω, A ω * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
        (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) /
          (8 * (N : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 4))) =O[atTop]
      (fun N : ℕ ↦ ((N : ℝ) ^ 3)⁻¹) := by
  refine IsBigO.of_bound (∑ ω ∈ Ω, |A ω| / (8 * (Real.sin (ω / 2)) ^ 4) * 6) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : 0 ≤ ((N : ℝ) ^ 3)⁻¹ := by positivity
  rw [sum_fdrWeight_quasiPeriodic A hΩ N, ← Finset.sum_sub_distrib, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hinv_nn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω hω ↦ ?_
  have hs4 := sin_half_pow_four_pos (hΩ ω hω)
  have hterm :
      A ω * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) /
            (8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω / 2)) ^ 4)) -
        A ω * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) /
            (8 * (N : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 4)) =
      A ω * (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) / (8 * (Real.sin (ω / 2)) ^ 4) *
        ((2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2)) := by
    push_cast; field_simp; ring
  have hden1 : 0 < 8 * (Real.sin (ω / 2)) ^ 4 := by positivity
  have hden2 : 0 < (2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2) := by positivity
  rw [hterm, abs_mul, abs_div, abs_mul, abs_of_pos hden1, abs_of_pos hden2]
  have hfrac_le :
      (2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2) ≤ 3 * ((N : ℝ) ^ 3)⁻¹ := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hden : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 := by
      have : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
      calc (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
        _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    have h3eq : (3 * (N : ℝ)) / ((N : ℝ) ^ 4) = 3 * ((N : ℝ) ^ 3)⁻¹ := by
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp
    calc
      (2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2)
        ≤ (3 * (N : ℝ)) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2) := by gcongr; linarith
      _ ≤ (3 * (N : ℝ)) / ((N : ℝ) ^ 4) := by gcongr
      _ = 3 * ((N : ℝ) ^ 3)⁻¹ := h3eq
  calc
    |A ω| * |1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)| / (8 * (Real.sin (ω / 2)) ^ 4) *
        ((2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2))
      ≤ (|A ω| * 2 / (8 * (Real.sin (ω / 2)) ^ 4)) * (3 * ((N : ℝ) ^ 3)⁻¹) := by
        have := abs_one_sub_cos_le_two (((N + 1 : ℕ) : ℝ) * ω); gcongr
    _ = |A ω| / (8 * (Real.sin (ω / 2)) ^ 4) * 6 * ((N : ℝ) ^ 3)⁻¹ := by ring

/-- Asymptotic expansion up to $\mathcal{O}(N^{-2})$ with $N\omega$ in the oscillatory numerator,
matching the convergence rate stated after `main.tex:770` of the source paper. -/
theorem quasiPeriodic_driftVar_asymptotics_sq {Ω : Finset ℝ} (A : ℝ → ℝ)
    (hΩ : ∀ ω ∈ Ω, Real.sin (ω / 2) ≠ 0) :
    (fun N : ℕ ↦
      (∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fdrWeight N r * (∑ ω ∈ Ω, A ω * Real.cos (ω * (r : ℝ)))) -
      ∑ ω ∈ Ω, A ω * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
        (1 - Real.cos ((N : ℝ) * ω)) /
          (8 * (N : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 4))) =O[atTop]
      (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound (∑ ω ∈ Ω, |A ω| / (8 * (Real.sin (ω / 2)) ^ 4) * 4) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  rw [sum_fdrWeight_quasiPeriodic A hΩ N, ← Finset.sum_sub_distrib, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hinv_nn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω hω ↦ ?_
  have hs4 := sin_half_pow_four_pos (hΩ ω hω)
  have hterm :
      A ω * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) /
            (8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω / 2)) ^ 4)) -
        A ω * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
          (1 - Real.cos ((N : ℝ) * ω)) /
            (8 * (N : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 4)) =
      (A ω / (8 * (Real.sin (ω / 2)) ^ 4)) *
        ((1 - Real.cos ((N : ℝ) * ω)) / (N : ℝ) ^ 2 -
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) / (((N + 1 : ℕ) : ℝ) ^ 2)) := by
    field_simp; ring
  have hden1 : 0 < 8 * (Real.sin (ω / 2)) ^ 4 := by positivity
  rw [hterm, abs_mul, abs_div, abs_of_pos hden1]
  have hdiff_le :
      |(1 - Real.cos ((N : ℝ) * ω)) / (N : ℝ) ^ 2 -
        (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) / (((N + 1 : ℕ) : ℝ) ^ 2)| ≤
      4 * ((N : ℝ) ^ 2)⁻¹ := by
    have hN2pos : 0 < (N : ℝ) ^ 2 := by positivity
    have hN12pos : 0 < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h1 : |(1 - Real.cos ((N : ℝ) * ω)) / (N : ℝ) ^ 2| ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
      rw [abs_div, abs_of_pos hN2pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (abs_one_sub_cos_le_two _) hinv_nn
    have h2 :
        |(1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) / (((N + 1 : ℕ) : ℝ) ^ 2)| ≤
          2 * ((N : ℝ) ^ 2)⁻¹ := by
      rw [abs_div, abs_of_pos hN12pos, div_eq_mul_inv]
      have hinv : ((((N + 1 : ℕ) : ℝ) ^ 2))⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := by
        gcongr; exact le_add_of_nonneg_right zero_le_one
      exact mul_le_mul (abs_one_sub_cos_le_two _) hinv (by positivity) (by positivity)
    calc
      |(1 - Real.cos ((N : ℝ) * ω)) / (N : ℝ) ^ 2 -
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) / (((N + 1 : ℕ) : ℝ) ^ 2)|
        ≤ |(1 - Real.cos ((N : ℝ) * ω)) / (N : ℝ) ^ 2| +
            |(1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) / (((N + 1 : ℕ) : ℝ) ^ 2)| := abs_sub _ _
      _ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ + 2 * ((N : ℝ) ^ 2)⁻¹ := add_le_add h1 h2
      _ = 4 * ((N : ℝ) ^ 2)⁻¹ := by ring
  calc
    |A ω| / (8 * (Real.sin (ω / 2)) ^ 4) *
        |(1 - Real.cos ((N : ℝ) * ω)) / (N : ℝ) ^ 2 -
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω)) / (((N + 1 : ℕ) : ℝ) ^ 2)|
      ≤ |A ω| / (8 * (Real.sin (ω / 2)) ^ 4) * (4 * ((N : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = |A ω| / (8 * (Real.sin (ω / 2)) ^ 4) * 4 * ((N : ℝ) ^ 2)⁻¹ := by ring

/-- For a finite superposition of non-resonant cosine modes
$C_r = \sum_{\omega \in \Omega} A_\omega \cos(\omega r)$, the weighted autocorrelation sum
converges to the finite plateau $\sum_{\omega \in \Omega} \frac{A_\omega}{4 \sin^2(\omega/2)}$. -/
theorem quasiPeriodic_driftVar_tendsto {Ω : Finset ℝ} (A : ℝ → ℝ)
    (hΩ : ∀ ω ∈ Ω, Real.sin (ω / 2) ≠ 0) :
    Tendsto (fun N : ℕ ↦
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fdrWeight N r * (∑ ω ∈ Ω, A ω * Real.cos (ω * (r : ℝ))))
      atTop (𝓝 (∑ ω ∈ Ω, A ω / (4 * (Real.sin (ω / 2)) ^ 2))) := by
  simp_rw [sum_fdrWeight_quasiPeriodic A hΩ]
  classical
  induction Ω using Finset.induction_on with
  | empty => simp
  | @insert ω₀ s hnotmem ih =>
    simp only [Finset.sum_insert hnotmem]
    refine Tendsto.add ?_ (ih fun ω hω ↦ hΩ ω (Finset.mem_insert_of_mem hω))
    have hω₀ := hΩ ω₀ (Finset.mem_insert_self ω₀ s)
    have hs4 := sin_half_pow_four_pos hω₀
    have hlim0 :
        Tendsto (fun N : ℕ ↦
          (1 - Real.cos (((N + 1 : ℕ) : ℝ) * ω₀)) /
            (8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω₀ / 2)) ^ 4)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (g := fun N : ℕ ↦
          2 / (8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω₀ / 2)) ^ 4))
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      · have hden : 0 < 8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω₀ / 2)) ^ 4 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
        exact div_le_div_of_nonneg_right (abs_one_sub_cos_le_two _) hden.le
      · have hsq : Tendsto (fun N : ℕ ↦ (8 * (((N + 1 : ℕ) : ℝ) ^ 2) * (Real.sin (ω₀ / 2)) ^ 4))
            atTop atTop :=
          Tendsto.atTop_mul_const (by positivity) (Tendsto.const_mul_atTop (by positivity)
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
        simpa using tendsto_const_nhds.div_atTop hsq
    have hterm := (tendsto_const_nhds (x := 1 / (4 * (Real.sin (ω₀ / 2)) ^ 2))).sub hlim0
    have heq : A ω₀ * (1 / (4 * (Real.sin (ω₀ / 2)) ^ 2) - 0) =
        A ω₀ / (4 * (Real.sin (ω₀ / 2)) ^ 2) := by ring
    rw [← heq]
    exact hterm.const_mul (A ω₀)

/-- Under an ergodic invariant probability measure with quasi-periodic autocorrelation
$C_r(O, O) = \sum_{\omega \in \Omega} A_\omega \cos(\omega r)$ ($\sin(\omega/2) \ne 0$), the
ensemble-averaged drift variance $\langle \sigma_N^2 \rangle$ converges to
$\sum_{\omega \in \Omega} \frac{A_\omega}{4 \sin^2(\omega/2)}$. -/
theorem quasiPeriodic_meanDriftVar_tendsto {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ) {O : M → ℝ} (hO : MemLp O 2 μ)
    {Ω : Finset ℝ} (A : ℝ → ℝ) (hΩ : ∀ ω ∈ Ω, Real.sin (ω / 2) ≠ 0)
    (hC : ∀ r : ℤ,
      observableAutocorrelation μ f O O r = ∑ ω ∈ Ω, A ω * Real.cos (ω * (r : ℝ))) :
    Tendsto (fun N : ℕ ↦ meanDriftVar μ f O N) atTop
      (𝓝 (∑ ω ∈ Ω, A ω / (4 * (Real.sin (ω / 2)) ^ 2))) := by
  have heq : ∀ N : ℕ,
      meanDriftVar μ f O N =
        ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fdrWeight N r * (∑ ω ∈ Ω, A ω * Real.cos (ω * (r : ℝ))) := by
    intro N
    rw [fluctuation_dissipation_relation hf hO N]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [fdrWeight_def, hC r]
  simp_rw [heq]
  exact quasiPeriodic_driftVar_tendsto A hΩ

/-- If the quasi-periodic saturation plateau $L = \sum_\omega \frac{A_\omega}{4 \sin^2(\omega/2)}$
is positive, then the diffusion exponent $\gamma(N)$ converges to $0$ (regular regime). -/
theorem quasiPeriodic_diffusionExponent_tendsto_zero {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ) {O : M → ℝ}
    (hO : MemLp O 2 μ) {Ω : Finset ℝ} (A : ℝ → ℝ) (hΩ : ∀ ω ∈ Ω, Real.sin (ω / 2) ≠ 0)
    (hC : ∀ r : ℤ,
      observableAutocorrelation μ f O O r = ∑ ω ∈ Ω, A ω * Real.cos (ω * (r : ℝ)))
    (hL : 0 < ∑ ω ∈ Ω, A ω / (4 * (Real.sin (ω / 2)) ^ 2)) :
    Tendsto (fun N : ℕ ↦ diffusionExponent μ f O N) atTop (𝓝 0) := by
  have hvar := quasiPeriodic_meanDriftVar_tendsto hf hO A hΩ hC
  have hlog_var :
      Tendsto (fun N : ℕ ↦ Real.log (meanDriftVar μ f O N)) atTop
        (𝓝 (Real.log (∑ ω ∈ Ω, A ω / (4 * (Real.sin (ω / 2)) ^ 2)))) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hvar
  have hlog_N : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa [diffusionExponent_def] using hlog_var.div_atTop hlog_N

/-! ### Concrete Ergodic Non-Mixing Witness and `main.tex:770` Counterexample -/

/-- Centered observable $O(\mathrm{true}) = 1$, $O(\mathrm{false}) = -1$ on the 2-state flip
system `(Bool, Bool.not, uniformBoolMeasure)`. -/
def boolFlipObservable (b : Bool) : ℝ :=
  if b then 1 else -1

theorem boolFlipObservable_def (b : Bool) :
    boolFlipObservable b = if b then 1 else -1 := by
  rfl

@[simp]
theorem boolFlipObservable_true : boolFlipObservable true = 1 := by
  simp [boolFlipObservable]

@[simp]
theorem boolFlipObservable_false : boolFlipObservable false = -1 := by
  simp [boolFlipObservable]

/-- The 2-state flip `(Bool, Bool.not, uniformBoolMeasure)` is an ergodic probability-preserving
system that is not weakly mixing. -/
theorem boolFlip_ergodic_not_weaklyMixing :
    Ergodic Bool.not uniformBoolMeasure ∧ ¬ IsWeaklyMixing Bool.not uniformBoolMeasure :=
  ⟨ergodic_not_uniformBoolMeasure, not_isWeaklyMixing_not_uniformBoolMeasure⟩

/-- The observable `boolFlipObservable` belongs to $L^2(\mathrm{uniformBoolMeasure})$ and has
mean $0$. -/
theorem boolFlip_memLp_and_integral :
    MemLp boolFlipObservable 2 uniformBoolMeasure ∧
      ∫ b, boolFlipObservable b ∂uniformBoolMeasure = 0 := by
  refine ⟨MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
    (Eventually.of_forall fun b ↦ ?_), ?_⟩
  · cases b <;> simp
  · rw [uniformBoolMeasure_def, integral_smul_measure,
      integral_add_measure (integrable_dirac (by norm_num)) (integrable_dirac (by norm_num))]
    simp

private lemma bool_not_iterate (k : ℕ) (b : Bool) :
    (Bool.not^[k]) b = if k % 2 = 0 then b else !b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have h1 : (2 * m) % 2 = 0 := by omega
      have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
      simp [h1]
    · have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
      cases b <;> simp [h2]

/-- Exact autocorrelation $C_r = \cos(\pi r) = (-1)^{|r|}$ on the ergodic 2-state flip system. -/
theorem boolFlip_autocorrelation (r : ℤ) :
    observableAutocorrelation uniformBoolMeasure Bool.not boolFlipObservable boolFlipObservable r =
      Real.cos (Real.pi * (r : ℝ)) := by
  have hint0 := boolFlip_memLp_and_integral.2
  rw [observableAutocorrelation_def, hint0, mul_zero, sub_zero]
  have hpoint : ∀ b : Bool,
      boolFlipObservable ((Bool.not^[r.natAbs]) b) * boolFlipObservable b =
        (-1 : ℝ) ^ r.natAbs := by
    intro b
    rw [bool_not_iterate]
    rcases Nat.even_or_odd' r.natAbs with ⟨m, hm | hm⟩
    · have hmod : r.natAbs % 2 = 0 := by omega
      have hpow : (-1 : ℝ) ^ r.natAbs = 1 := by rw [hm, pow_mul]; norm_num
      cases b <;> simp [hmod, hpow]
    · have hmod : r.natAbs % 2 ≠ 0 := by omega
      have hpow : (-1 : ℝ) ^ r.natAbs = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      cases b <;> simp [hmod, hpow]
  simp_rw [hpoint, integral_const, probReal_univ, one_smul]
  have hcos : Real.cos (Real.pi * (r : ℝ)) = (-1 : ℝ) ^ r.natAbs := by
    obtain hnonneg | hneg := Int.natAbs_eq r
    · conv_lhs => rw [hnonneg]
      rw [Int.cast_natCast, mul_comm, Real.cos_nat_mul_pi]
    · conv_lhs => rw [hneg]
      rw [Int.cast_neg, Int.cast_natCast, mul_neg, Real.cos_neg, mul_comm,
        Real.cos_nat_mul_pi]
  exact hcos.symm

/-- For the 2-state flip system, $\langle \sigma_N^2 \rangle \to 1/4$ and $\gamma(N) \to 0$. -/
theorem boolFlip_meanDriftVar_tendsto :
    Tendsto (fun N : ℕ ↦ meanDriftVar uniformBoolMeasure Bool.not boolFlipObservable N)
      atTop (𝓝 (1 / 4 : ℝ)) ∧
    Tendsto (fun N : ℕ ↦ diffusionExponent uniformBoolMeasure Bool.not boolFlipObservable N)
      atTop (𝓝 0) := by
  have hΩ : ∀ ω ∈ ({Real.pi} : Finset ℝ), Real.sin (ω / 2) ≠ 0 := by
    intro ω hω
    rw [Finset.mem_singleton] at hω
    subst hω
    simp [Real.sin_pi_div_two]
  have hC : ∀ r : ℤ,
      observableAutocorrelation uniformBoolMeasure Bool.not boolFlipObservable
        boolFlipObservable r =
        ∑ ω ∈ ({Real.pi} : Finset ℝ), (1 : ℝ) * Real.cos (ω * (r : ℝ)) := by
    intro r
    simp [boolFlip_autocorrelation r]
  have hlim := quasiPeriodic_meanDriftVar_tendsto ergodic_not_uniformBoolMeasure
    boolFlip_memLp_and_integral.1 (fun _ ↦ 1) hΩ hC
  have hval : (∑ ω ∈ ({Real.pi} : Finset ℝ), (1 : ℝ) / (4 * Real.sin (ω / 2) ^ 2)) = 1 / 4 := by
    simp [Real.sin_pi_div_two]
  rw [hval] at hlim
  have hexp := quasiPeriodic_diffusionExponent_tendsto_zero ergodic_not_uniformBoolMeasure
    boolFlip_memLp_and_integral.1 (fun _ ↦ 1) hΩ hC (by rw [hval]; norm_num)
  exact ⟨hlim, hexp⟩

/-- **Counterexample to literal `main.tex:770`**: on the ergodic non-mixing probability system
`(Bool, Bool.not, uniformBoolMeasure)` with `boolFlipObservable` ($\Omega = \{\pi\}$,
$A_\pi = 1$, $C_r = \cos(\pi r)$), the discrepancy between $\langle \sigma_N^2 \rangle$ and the
literal `main.tex:770` approximation using $1 - \cos(N \omega)$ is $\Theta(N^{-2})$ rather than
$\mathcal{O}(N^{-3})$. -/
theorem quasiPeriodic_eq770_counterexample :
    ∃ (Ω : Finset ℝ) (A : ℝ → ℝ),
      (∀ ω ∈ Ω, Real.sin (ω / 2) ≠ 0) ∧
      (∀ r : ℤ,
        observableAutocorrelation uniformBoolMeasure Bool.not boolFlipObservable
          boolFlipObservable r = ∑ ω ∈ Ω, A ω * Real.cos (ω * (r : ℝ))) ∧
      ¬ ((fun N : ℕ ↦
          meanDriftVar uniformBoolMeasure Bool.not boolFlipObservable N -
            ∑ ω ∈ Ω, A ω * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
              (1 - Real.cos ((N : ℝ) * ω)) /
                (8 * (N : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 4))) =O[atTop]
          (fun N : ℕ ↦ ((N : ℝ) ^ 3)⁻¹)) := by
  refine ⟨{Real.pi}, fun _ ↦ 1, ?_, ?_, ?_⟩
  · intro ω hω
    rw [Finset.mem_singleton] at hω
    subst hω
    simp [Real.sin_pi_div_two]
  · intro r
    simp [boolFlip_autocorrelation r]
  · intro hbigO
    rw [Asymptotics.isBigO_iff] at hbigO
    obtain ⟨C, hC⟩ := hbigO
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N₀, hN₀⟩ := hC
    obtain ⟨M, hM⟩ := exists_nat_gt (16 * |C| + 1)
    let N : ℕ := 2 * max N₀ (max M 1)
    have hN_ge : N₀ ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := by omega
      exact Nat.cast_pos.mpr this
    have hN_gt : 16 * |C| + 1 < (N : ℝ) := by
      have : M ≤ N := by omega
      exact hM.trans_le (Nat.cast_le.mpr this)
    have hbound := hN₀ N hN_ge
    have hexact :
        meanDriftVar uniformBoolMeasure Bool.not boolFlipObservable N =
          1 / 4 - (1 - Real.cos (((N + 1 : ℕ) : ℝ) * Real.pi)) /
            (8 * (((N + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [fluctuation_dissipation_relation ergodic_not_uniformBoolMeasure
        boolFlip_memLp_and_integral.1 N]
      have heq :
          ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              fdrWeight N r * Real.cos (Real.pi * (r : ℝ)) =
            ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (((N : ℝ) - |(r : ℝ)|) * ((N : ℝ) + 1 - |(r : ℝ)|) *
                ((N : ℝ) + 2 - |(r : ℝ)|)) / (6 * ((N : ℝ) + 1) ^ 2) *
                observableAutocorrelation uniformBoolMeasure Bool.not
                  boolFlipObservable boolFlipObservable r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [fdrWeight_def, boolFlip_autocorrelation r]
      rw [← heq, quasiPeriodic_driftVar_exact (by simp [Real.sin_pi_div_two]) N]
      simp [Real.sin_pi_div_two]
    have heq770 :
        ∑ ω ∈ ({Real.pi} : Finset ℝ), (1 : ℝ) * (1 / (4 * (Real.sin (ω / 2)) ^ 2) -
          (1 - Real.cos ((N : ℝ) * ω)) / (8 * (N : ℝ) ^ 2 * (Real.sin (ω / 2)) ^ 4)) =
          1 / 4 - (1 - Real.cos ((N : ℝ) * Real.pi)) / (8 * (N : ℝ) ^ 2) := by
      simp [Real.sin_pi_div_two]
    have hcos_even : Real.cos ((N : ℝ) * Real.pi) = 1 := by
      have hN2 : (N : ℝ) * Real.pi = ((2 * max N₀ (max M 1) : ℕ) : ℝ) * Real.pi := rfl
      rw [hN2, Real.cos_nat_mul_pi]
      simp [pow_mul]
    have hcos_odd : Real.cos (((N + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
      rw [Real.cos_nat_mul_pi]
      have : (-1 : ℝ) ^ (N + 1) = -1 := by
        rw [show N + 1 = 2 * max N₀ (max M 1) + 1 by rfl, pow_add, pow_mul]
        norm_num
      exact this
    rw [hexact, heq770, hcos_even, hcos_odd] at hbound
    have hdiff_val :
        ‖(1 / 4 - (1 - (-1 : ℝ)) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2)) -
          (1 / 4 - (1 - (1 : ℝ)) / (8 * (N : ℝ) ^ 2))‖ =
          1 / (4 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Real.norm_eq_abs]
      have hsq_pos : 0 < 4 * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have halg :
          (1 / 4 - (1 - (-1 : ℝ)) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2)) -
            (1 / 4 - (1 - (1 : ℝ)) / (8 * (N : ℝ) ^ 2)) =
            -(1 / (4 * ((N + 1 : ℕ) : ℝ) ^ 2)) := by
        ring
      rw [halg, abs_neg, abs_of_pos (one_div_pos.mpr hsq_pos)]
    rw [hdiff_val, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbound
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by
        have : 1 ≤ N := by omega
        exact Nat.one_le_cast.mpr this
      push_cast; linarith
    have hlower : 1 / (16 * (N : ℝ) ^ 2) ≤ 1 / (4 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      have : 4 * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) this
    have hstep : 1 / (16 * (N : ℝ) ^ 2) ≤ |C| * ((N : ℝ) ^ 3)⁻¹ := by
      calc 1 / (16 * (N : ℝ) ^ 2) ≤ 1 / (4 * ((N + 1 : ℕ) : ℝ) ^ 2) := hlower
        _ ≤ C * ((N : ℝ) ^ 3)⁻¹ := hbound
        _ ≤ |C| * ((N : ℝ) ^ 3)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have hmul : (N : ℝ) ≤ 16 * |C| := by
      have := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ 16 * (N : ℝ) ^ 3)
      have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hl : (1 / (16 * (N : ℝ) ^ 2)) * (16 * (N : ℝ) ^ 3) = (N : ℝ) := by field_simp
      have hr : (|C| * ((N : ℝ) ^ 3)⁻¹) * (16 * (N : ℝ) ^ 3) = 16 * |C| := by field_simp
      linarith
    linarith

end

end Papers.arxiv_2507_18617
