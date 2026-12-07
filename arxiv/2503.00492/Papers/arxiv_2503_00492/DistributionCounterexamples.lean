module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Paul G. Beckman,
   "Fast nonparametric spectral density estimation from irregularly sampled data",
   arXiv:2503.00492 (v3), https://arxiv.org/abs/2503.00492v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00492.Defs
public import Papers.arxiv_2503_00492.DistributionMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Distributional Convergence and MGF of Weighted Fourier Sums

This module formalizes counterexamples demonstrating the necessity of the regularity and
frequency-growth hypotheses in Lemma `\ref{lemma:dist}` and `\eqref{eq:H_mgf}` of Geoga and
Beckman (`arXiv:2503.00492v3`), together with the decay lemma showing why uniform $\ell^1$
boundedness and the Lindeberg/Feller condition force $\|\alpha_n\|_2 \to 0$.

## Main declarations

- `Papers.arxiv_2503_00492.lemma_dist_literal_false_without_lyapunov`: failure of
  `\eqref{eq:H_mgf}` at `t = 1/2` when `(A2)` and `(A5)` hold without Lyapunov regularity.
- `Papers.arxiv_2503_00492.lemma_dist_standardized_mgf_three_spike_blowup`: three-spike
  counterexample showing that the $|\omega_n| \to \infty$ hypothesis cannot be omitted or weakened
  to a fixed frequency $\omega = 1$ with $\varphi(1) = \varphi(2) = 0$: at $\omega = 1$, even
  under `(A2)`, `(A5)`, and the Lyapunov condition, the standardized MGF at `t = 19/20 < 1`
  diverges to `+∞`.
- `Papers.arxiv_2503_00492.norm_l2_tendsto_zero_of_l1_bounded_lyapunov`: proof that
  $\|\alpha_n\|_1 \le C$ and $\max_j \|\alpha_{n,j}\| / \|\alpha_n\|_2 \to 0$ imply
  $\|\alpha_n\|_2 \to 0$.

## Source correspondence

- `main.tex` (`arXiv:2503.00492v3`):
  - Appendix `\label{app:proofs}`: `\label{lemma:dist}`, `\label{eq:H_mgf}`.
-/

public section

namespace Papers.arxiv_2503_00492

open scoped Topology NNReal ENNReal
open MeasureTheory Complex Filter

/-- Counterexample showing that the exponential MGF limit `(1 - t)⁻¹` fails without a
Lyapunov/Lindeberg condition: with `p = (1/2) 1_{[-1, 1]}` and `α_n = (1, 0, …, 0)`, `(A2)` and
`(A5)` (`‖α_n‖₁ = 1`) hold, yet `|H_{α_n}(ω)|^2 = 1` identically so at `t = 1/2` its MGF is
`exp(1/2) ≠ 2 = (1 - (1/2) ‖α_n‖₂^2)⁻¹`. -/
theorem lemma_dist_literal_false_without_lyapunov :
    ∃ (p : ℝ → ℝ), IsSymmetricSamplingPDF p 1 ∧
      ∃ (α : (n : ℕ) → Fin n → ℂ),
        (∀ n, 1 ≤ n → ∑ j : Fin n, ‖α n j‖ = 1) ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ (ω : ℝ),
          (∫ x : Fin n → ℝ,
              Real.exp ((1 / 2 : ℝ) * ‖weightedFourierSumPos n x (α n) ω‖ ^ 2)
              ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y)) =
            Real.exp (1 / 2)) ∧
          (1 - (1 / 2 : ℝ) * ∑ j : Fin n, ‖α n j‖ ^ 2)⁻¹ = 2 ∧
          Real.exp (1 / 2) ≠ 2 := by
  let p : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ))
  have hp : IsSymmetricSamplingPDF p 1 :=
    (isSymmetricSamplingPDF_iff p 1).mpr
      ⟨by norm_num, continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc,
        fun x ↦ by simp only [p, Set.indicator_apply]; split_ifs <;> norm_num,
        by rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num,
        fun x ↦ by
          by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
          · have hx' : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
            simp [p, Set.indicator_of_mem hx, Set.indicator_of_mem hx']
          · have hx' : -x ∉ Set.Icc (-1 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
            simp [p, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx'],
        fun x hx ↦ Set.indicator_of_notMem hx _⟩
  let α : (n : ℕ) → Fin n → ℂ := fun _ j ↦ if j.1 = 0 then 1 else 0
  refine ⟨p, hp, α, fun n hn ↦ ?_, fun n hn ω ↦ ?_⟩
  · have hsum : ∑ j : Fin n, ‖α n j‖ = ∑ j : Fin n, if j = ⟨0, hn⟩ then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp [α]
        · have hj1 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [α, hj, hj1]
    simp [hsum]
  · have : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) :=
      isProbabilityMeasure_samplingPDF hp
    have hnorm1 (x : Fin n → ℝ) : ‖weightedFourierSumPos n x (α n) ω‖ = 1 := by
      rw [weightedFourierSumPos_def]
      have hterm : (∑ j : Fin n, α n j * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) *
            (x j : ℂ))) =
          ∑ j : Fin n, if j = ⟨0, hn⟩ then
            Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x ⟨0, hn⟩ : ℂ)) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j = ⟨0, hn⟩
          · subst hj; simp [α]
          · have hj1 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [α, hj, hj1]
      rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
        show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x ⟨0, hn⟩ : ℂ) =
          ((2 * Real.pi * ω * x ⟨0, hn⟩ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hl2 : ∑ j : Fin n, ‖α n j‖ ^ 2 = 1 := by
      have hsum : ∑ j : Fin n, ‖α n j‖ ^ 2 = ∑ j : Fin n, if j = ⟨0, hn⟩ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j = ⟨0, hn⟩
          · subst hj; simp [α]
          · have hj1 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [α, hj, hj1]
      simp [hsum]
    have hne : Real.exp (1 / 2) ≠ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      exact (by nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_three] :
        Real.exp (1 / 2) < 2).ne
    refine ⟨?_, by rw [hl2]; norm_num, hne⟩
    simp_rw [hnorm1, one_pow, mul_one, integral_const, probReal_univ, one_smul]

private lemma binomial_two_thirds_mode_le (m k : ℕ) (hk : k ≤ 3 * (m + 1)) :
    (Nat.choose (3 * (m + 1)) k : ℝ) * (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (3 * (m + 1) - k) ≤
      (Nat.choose (3 * (m + 1)) (2 * (m + 1)) : ℝ) *
        (2 / 3 : ℝ) ^ (2 * (m + 1)) * (1 / 3 : ℝ) ^ (m + 1) := by
  let N := 3 * (m + 1)
  let T : ℕ → ℝ := fun j ↦ (Nat.choose N j : ℝ) * (2 / 3 : ℝ) ^ j * (1 / 3 : ℝ) ^ (N - j)
  have hratio : ∀ j < N, T (j + 1) * ((j : ℝ) + 1) = T j * (2 * (N - j : ℝ)) := by
    intro j hjN
    have hch : (Nat.choose N (j + 1) : ℝ) * ((j : ℝ) + 1) = (Nat.choose N j : ℝ) * (N - j : ℝ) := by
      have : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN.le
      rw [← this]; exact_mod_cast Nat.choose_succ_right_eq N j
    dsimp [T]
    have hpow1 : (1 / 3 : ℝ) ^ (N - j) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (N - (j + 1)) := by
      rw [← pow_succ', show N - j = N - (j + 1) + 1 by omega]
    rw [pow_succ, hpow1, show (j + 1 : ℕ) = 1 + j by omega]
    calc (Nat.choose N (1 + j) : ℝ) * ((2 / 3 : ℝ) ^ j * (2 / 3 : ℝ)) *
          (1 / 3 : ℝ) ^ (N - (1 + j)) * ((j : ℝ) + 1)
        = ((Nat.choose N (j + 1) : ℝ) * ((j : ℝ) + 1)) *
            ((2 / 3 : ℝ) ^ j * (1 / 3 : ℝ) ^ (N - (j + 1)) * (2 / 3 : ℝ)) := by
              rw [show 1 + j = j + 1 by omega]; ring
      _ = ((Nat.choose N j : ℝ) * ((N : ℝ) - (j : ℝ))) *
            ((2 / 3 : ℝ) ^ j * (1 / 3 : ℝ) ^ (N - (j + 1)) * (2 / 3 : ℝ)) := by rw [hch]
      _ = _ := by rw [show 1 + j = j + 1 by omega]; ring
  have hstep_up : ∀ j < 2 * (m + 1), T j ≤ T (j + 1) := fun j hj ↦ by
    have h1 : (j : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast hj
    have h2 : (N : ℝ) = 3 * ((m : ℝ) + 1) := by push_cast [N]; ring
    have h3 : (j : ℝ) ≤ 2 * ((m : ℝ) + 1) - 1 := by
      have : j ≤ 2 * (m + 1) - 1 := by omega
      have hcast : (j : ℝ) ≤ ((2 * (m + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at hcast; push_cast at hcast; exact hcast
    have hle : T j * ((j : ℝ) + 1) ≤ T j * (2 * ((N : ℝ) - (j : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp [T]; positivity)
    exact le_of_mul_le_mul_right (hle.trans_eq (hratio j (lt_of_lt_of_le hj (by omega))).symm)
      (by positivity)
  have hstep_down : ∀ j, 2 * (m + 1) ≤ j → j < N → T (j + 1) ≤ T j := fun j hj hjN ↦ by
    have h1 : 2 * ((m : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hj
    have h2 : (N : ℝ) = 3 * ((m : ℝ) + 1) := by push_cast [N]; ring
    have hle : T j * (2 * ((N : ℝ) - (j : ℝ))) ≤ T j * ((j : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp [T]; positivity)
    exact le_of_mul_le_mul_right ((hratio j hjN).trans_le hle) (by positivity)
  have h1 : ∀ d, k + d ≤ 2 * (m + 1) → T k ≤ T (k + d) := fun d hd ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc]; exact (ih (by omega)).trans (hstep_up _ (by omega))
  have h2 : ∀ d, 2 * (m + 1) + d ≤ N → T (2 * (m + 1) + d) ≤ T (2 * (m + 1)) := fun d hd ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← add_assoc]
        exact (hstep_down _ (by omega) (by omega)).trans (ih (by omega))
  have hres : T k ≤ T (2 * (m + 1)) := by
    rcases le_total k (2 * (m + 1)) with hle | hge
    · simpa [Nat.add_sub_cancel' hle] using h1 (2 * (m + 1) - k) (by omega)
    · simpa [Nat.add_sub_cancel' hge] using h2 (k - 2 * (m + 1)) (by omega)
  simpa [T, N, show 3 * (m + 1) - 2 * (m + 1) = m + 1 by omega] using hres

/-- Three-spike counterexample showing that the $|\omega_n| \to \infty$ hypothesis cannot be
omitted or weakened to a fixed frequency $\omega = 1$ with $\varphi(1) = \varphi(2) = 0$: at
$\omega = 1$, even when `(A2)`, `(A5)` (`‖α_m‖₁ = 1`), and the Lyapunov condition
(`‖α_m‖₂⁻³ ∑ ‖α_m j‖³ → 0`) all hold, the standardized MGF at `t = 19 / 20 < 1` diverges to `+∞`
instead of converging to `(1 - 19 / 20)⁻¹ = 20`. -/
theorem lemma_dist_standardized_mgf_three_spike_blowup :
    ∃ (p : ℝ → ℝ), IsSymmetricSamplingPDF p 1 ∧
      samplingCharFun p 1 = 0 ∧
      samplingCharFun p 2 = 0 ∧
      ∃ (α : (m : ℕ) → Fin (3 * (m + 1)) → ℂ),
        (∀ m, ∑ j : Fin (3 * (m + 1)), ‖α m j‖ = 1) ∧
        (∀ m, 0 < ∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 2) ∧
        Tendsto (fun m ↦ (∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
          ∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 3) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∫ x : Fin (3 * (m + 1)) → ℝ,
          Real.exp ((19 / 20 : ℝ) * (∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 2)⁻¹ *
            ‖weightedFourierSumPos (3 * (m + 1)) x (α m) 1‖ ^ 2)
          ∂(Measure.pi fun _ : Fin (3 * (m + 1)) ↦
            volume.withDensity fun y ↦ ENNReal.ofReal (p y))) atTop atTop := by
  let δ : ℝ := 1 / 1000
  let B₀ : Set ℝ := Set.Icc (-δ) δ
  let B_neg : Set ℝ := Set.Icc (-1 / 3 - δ) (-1 / 3 + δ)
  let B_pos : Set ℝ := Set.Icc (1 / 3 - δ) (1 / 3 + δ)
  let c : ℝ := 1 / (6 * δ)
  let p : ℝ → ℝ := fun x ↦
    B_neg.indicator (fun _ ↦ c) x + B₀.indicator (fun _ ↦ c) x + B_pos.indicator (fun _ ↦ c) x
  have hc_pos : 0 < c := by norm_num [c, δ]
  have hdisj_0m : Disjoint B₀ B_neg := Set.disjoint_left.mpr fun x h0 hm ↦ by
    dsimp [B₀, B_neg, δ] at h0 hm; linarith [h0.1, hm.2]
  have hdisj_0p : Disjoint B₀ B_pos := Set.disjoint_left.mpr fun x h0 hp' ↦ by
    dsimp [B₀, B_pos, δ] at h0 hp'; linarith [h0.2, hp'.1]
  have hdisj_mp : Disjoint B_neg B_pos := Set.disjoint_left.mpr fun x hm hp' ↦ by
    dsimp [B_neg, B_pos, δ] at hm hp'; linarith [hm.2, hp'.1]
  have hint_m : Integrable (B_neg.indicator fun _ ↦ c) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hint_0 : Integrable (B₀.indicator fun _ ↦ c) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hint_p : Integrable (B_pos.indicator fun _ ↦ c) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hint_m0 : Integrable (fun x ↦ B_neg.indicator (fun _ ↦ c) x + B₀.indicator (fun _ ↦ c) x) :=
    hint_m.add hint_0
  have hp_tot : ∫ x : ℝ, p x = 1 := by
    dsimp [p]
    rw [integral_add hint_m0 hint_p, integral_add hint_m hint_0,
      integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Icc]
    simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
    norm_num [c, δ]
  have hp_symm : ∀ x, p (-x) = p x := fun x ↦ by
    have h0 : (-x ∈ B₀) ↔ (x ∈ B₀) := ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp : (-x ∈ B_neg) ↔ (x ∈ B_pos) := ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hpm : (-x ∈ B_pos) ↔ (x ∈ B_neg) := ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp only [p, Set.indicator_apply, h0, hmp, hpm]; ring
  have hp : IsSymmetricSamplingPDF p 1 :=
    (isSymmetricSamplingPDF_iff p 1).mpr
      ⟨by norm_num, (hint_m.add hint_0).add hint_p, fun x ↦ by
          dsimp [p]
          exact add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hc_pos.le) x)
            (Set.indicator_nonneg (fun _ _ ↦ hc_pos.le) x))
            (Set.indicator_nonneg (fun _ _ ↦ hc_pos.le) x),
        hp_tot, hp_symm, fun x hx ↦ by
          have hm : x ∉ B_neg := fun h ↦ by
            dsimp [B_neg, δ] at h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
          have h0 : x ∉ B₀ := fun h ↦ by
            dsimp [B₀, δ] at h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
          have hp' : x ∉ B_pos := fun h ↦ by
            dsimp [B_pos, δ] at h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [p, Set.indicator_of_notMem hm, Set.indicator_of_notMem h0,
            Set.indicator_of_notMem hp']⟩
  have hchar_zero : ∀ k : ℕ, k = 1 ∨ k = 2 → samplingCharFun p (k : ℝ) = 0 := fun k hk ↦ by
    rw [samplingCharFun_def]
    let f_k : ℝ → ℝ := fun y ↦ c * Real.cos (2 * Real.pi * (k : ℝ) * y)
    have hsplit : (fun x : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * x) * p x) =
        fun x : ℝ ↦ B_neg.indicator f_k x + B₀.indicator f_k x + B_pos.indicator f_k x := by
      ext x; simp only [p, f_k, Set.indicator_apply]
      by_cases h1 : x ∈ B_neg <;> by_cases h2 : x ∈ B₀ <;> by_cases h3 : x ∈ B_pos <;>
        simp [h1, h2, h3] <;> ring
    have hi : ∀ a₀ b₀ : ℝ, Integrable ((Set.Icc a₀ b₀).indicator f_k) := fun a₀ b₀ ↦
      (Continuous.integrableOn_Icc (f := f_k) (by fun_prop)).integrable_indicator measurableSet_Icc
    have hi2 : Integrable (fun x ↦ B_neg.indicator f_k x + B₀.indicator f_k x) :=
      (hi _ _).add (hi _ _)
    rw [hsplit, integral_add hi2 (hi _ _), integral_add (hi _ _) (hi _ _),
      integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Icc]
    simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by norm_num [δ] : (-1 / 3 - δ) ≤ -1 / 3 + δ),
      ← intervalIntegral.integral_of_le (by norm_num [δ] : -δ ≤ δ),
      ← intervalIntegral.integral_of_le (by norm_num [δ] : (1 / 3 - δ) ≤ 1 / 3 + δ)]
    rw [show (-1 / 3 - δ : ℝ) = -δ - 1 / 3 by ring,
      show (-1 / 3 + δ : ℝ) = δ - 1 / 3 by ring,
      ← intervalIntegral.integral_comp_sub_right f_k (1 / 3 : ℝ),
      show (1 / 3 - δ : ℝ) = -δ + 1 / 3 by ring,
      show (1 / 3 + δ : ℝ) = δ + 1 / 3 by ring,
      ← intervalIntegral.integral_comp_add_right f_k (1 / 3 : ℝ)]
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcos_k : Real.cos (2 * Real.pi * (k : ℝ) / 3) = -(1 / 2 : ℝ) := by
      rcases hk with rfl | rfl
      · rw [show (2 * Real.pi * ((1 : ℕ) : ℝ) / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
      · rw [show (2 * Real.pi * ((2 : ℕ) : ℝ) / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
          Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]; ring
    have hzero : (fun u : ℝ ↦ f_k (u - 1 / 3) + f_k u + f_k (u + 1 / 3)) = fun _ ↦ 0 := by
      ext u
      dsimp [f_k]
      rw [show 2 * Real.pi * (k : ℝ) * (u - 1 / 3) =
          2 * Real.pi * (k : ℝ) * u - 2 * Real.pi * (k : ℝ) / 3 by ring,
        show 2 * Real.pi * (k : ℝ) * (u + 1 / 3) =
          2 * Real.pi * (k : ℝ) * u + 2 * Real.pi * (k : ℝ) / 3 by ring,
        Real.cos_sub, Real.cos_add, hcos_k]; ring
    rw [hzero, intervalIntegral.integral_zero]
  let α : (m : ℕ) → Fin (3 * (m + 1)) → ℂ := fun m _ ↦ ((1 / (3 * (m + 1) : ℝ) : ℝ) : ℂ)
  have hα_norm (m : ℕ) (j : Fin (3 * (m + 1))) : ‖α m j‖ = (3 * ((m : ℝ) + 1))⁻¹ := by
    dsimp [α]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
  have hα_l2 (m : ℕ) : ∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 2 = (3 * ((m : ℝ) + 1))⁻¹ := by
    simp_rw [hα_norm]; simp [Finset.sum_const]; field_simp
  refine ⟨p, hp, by simpa using hchar_zero 1 (Or.inl rfl),
    by simpa using hchar_zero 2 (Or.inr rfl), α, ?_, ?_, ?_, ?_⟩
  · intro m; simp_rw [hα_norm]; simp [Finset.sum_const]; field_simp
  · intro m; rw [hα_l2]; positivity
  · have hfn : (fun m : ℕ ↦ (∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
        ∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 3) = fun m : ℕ ↦ (√(3 * ((m : ℝ) + 1)))⁻¹ := by
      ext m; have hm : (0 : ℝ) < 3 * ((m : ℝ) + 1) := by positivity
      have h3 : ∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 3 = (3 * ((m : ℝ) + 1))⁻¹ ^ 2 := by
        simp_rw [hα_norm]; simp [Finset.sum_const]; field_simp
      rw [hα_l2, h3, Real.inv_rpow hm.le, ← Real.rpow_neg hm.le, neg_neg,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hsq : √(3 * ((m : ℝ) + 1)) ^ 2 = 3 * ((m : ℝ) + 1) := Real.sq_sqrt hm.le
      field_simp [hm.ne']
      nlinarith [hsq]
    rw [hfn]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 3)))
  · let μ := volume.withDensity fun y ↦ ENNReal.ofReal (p y)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
    have hμ_box : ∀ S ∈ ({B₀, B_neg, B_pos} : Set (Set ℝ)),
        μ S = ENNReal.ofReal (1 / 3) := by
      intro S hS
      have hS_icc : ∃ a b, b - a = 2 * δ ∧ S = Set.Icc a b := by
        rcases hS with rfl | rfl | rfl
        · exact ⟨-δ, δ, by ring, rfl⟩
        · exact ⟨-1 / 3 - δ, -1 / 3 + δ, by ring, rfl⟩
        · exact ⟨1 / 3 - δ, 1 / 3 + δ, by ring, rfl⟩
      rcases hS_icc with ⟨a₀, b₀, hba, rfl⟩
      rw [withDensity_apply _ measurableSet_Icc]
      have hconst : ∀ x ∈ Set.Icc a₀ b₀, ENNReal.ofReal (p x) = ENNReal.ofReal c := fun x hx ↦ by
        rcases hS with h | h | h
        · rw [h] at hx
          simp [p, Set.indicator_of_mem hx,
            Set.indicator_of_notMem (fun hm ↦ (Set.disjoint_left.mp hdisj_0m) hx hm),
            Set.indicator_of_notMem (fun hp' ↦ (Set.disjoint_left.mp hdisj_0p) hx hp')]
        · rw [h] at hx
          simp [p, Set.indicator_of_mem hx,
            Set.indicator_of_notMem (fun h0 ↦ (Set.disjoint_left.mp hdisj_0m) h0 hx),
            Set.indicator_of_notMem (fun hp' ↦ (Set.disjoint_left.mp hdisj_mp) hx hp')]
        · rw [h] at hx
          simp [p, Set.indicator_of_mem hx,
            Set.indicator_of_notMem (fun h0 ↦ (Set.disjoint_left.mp hdisj_0p) h0 hx),
            Set.indicator_of_notMem (fun hm ↦ (Set.disjoint_left.mp hdisj_mp) hm hx)]
      rw [setLIntegral_congr_fun measurableSet_Icc hconst, setLIntegral_const, Real.volume_Icc,
        hba, ← ENNReal.ofReal_mul hc_pos.le]
      norm_num [c, δ]
    have hμB0 : μ B₀ = ENNReal.ofReal (1 / 3) := hμ_box B₀ (Or.inl rfl)
    have hμBmp : μ (B_neg ∪ B_pos) = ENNReal.ofReal (2 / 3) := by
      rw [measure_union hdisj_mp measurableSet_Icc, hμ_box B_neg (Or.inr (Or.inl rfl)),
        hμ_box B_pos (Or.inr (Or.inr rfl)), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hcos_B0 : ∀ x ∈ B₀, 1 - 2 * Real.pi * δ ≤ Real.cos (2 * Real.pi * x) := fun x hx ↦ by
      have hlip := Real.abs_cos_sub_cos_le (2 * Real.pi * x) 0
      rw [Real.cos_zero, sub_zero, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos] at hlip
      linarith [(abs_sub_le_iff.mp hlip).2,
        mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity : 0 ≤ 2 * Real.pi)]
    have hcos_Bmp : ∀ x ∈ B_neg ∪ B_pos,
        -(1 / 2 : ℝ) - 2 * Real.pi * δ ≤ Real.cos (2 * Real.pi * x) := fun x hx ↦ by
      have hcos_third : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      rcases hx with hm | hp'
      · have hlip := Real.abs_cos_sub_cos_le (2 * Real.pi * x) (-(2 * Real.pi / 3))
        rw [Real.cos_neg, hcos_third] at hlip
        have harg : |2 * Real.pi * x - -(2 * Real.pi / 3)| ≤ 2 * Real.pi * δ := by
          rw [show 2 * Real.pi * x - -(2 * Real.pi / 3) = 2 * Real.pi * (x - (-1 / 3)) by ring,
            abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
            (by positivity)
        linarith [(abs_sub_le_iff.mp hlip).2]
      · have hlip := Real.abs_cos_sub_cos_le (2 * Real.pi * x) (2 * Real.pi / 3)
        rw [hcos_third] at hlip
        have harg : |2 * Real.pi * x - 2 * Real.pi / 3| ≤ 2 * Real.pi * δ := by
          rw [show 2 * Real.pi * x - 2 * Real.pi / 3 = 2 * Real.pi * (x - 1 / 3) by ring,
            abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hp'.1], by linarith [hp'.2]⟩)
            (by positivity)
        linarith [(abs_sub_le_iff.mp hlip).2]
    let r : ℝ := Real.exp 0.694 / 2
    have hr1 : 1 < r := by
      have hexp2 : (2 : ℝ) < Real.exp 0.694 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_lt_exp.mpr (Real.log_two_lt_d9.trans (by norm_num))
      dsimp [r]; linarith
    have hlower (m : ℕ) : r ^ (m + 1) / (3 * (m + 1 : ℝ) + 1) ≤
        ∫ x : Fin (3 * (m + 1)) → ℝ,
          Real.exp ((19 / 20 : ℝ) * (∑ j : Fin (3 * (m + 1)), ‖α m j‖ ^ 2)⁻¹ *
            ‖weightedFourierSumPos (3 * (m + 1)) x (α m) 1‖ ^ 2)
          ∂(Measure.pi fun _ : Fin (3 * (m + 1)) ↦ μ) := by
      let N := 3 * (m + 1)
      let Pm : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ μ
      let A : Finset (Fin N) → Set (Fin N → ℝ) := fun S ↦
        Set.univ.pi fun j ↦ if j ∈ S then B₀ else B_neg ∪ B_pos
      let Sfam : Finset (Finset (Fin N)) := Finset.univ.powersetCard (2 * (m + 1))
      let Em : Set (Fin N → ℝ) := ⋃ S ∈ Sfam, A S
      have hA_meas (S : Finset (Fin N)) : MeasurableSet (A S) :=
        MeasurableSet.univ_pi fun j ↦ by
          split_ifs
          · exact measurableSet_Icc
          · exact measurableSet_Icc.union measurableSet_Icc
      have hEm_meas : MeasurableSet Em := Finset.measurableSet_biUnion Sfam fun S _ ↦ hA_meas S
      have hA_disj : Set.PairwiseDisjoint (Sfam : Set (Finset (Fin N))) A := by
        have hnot (S T : Finset (Fin N)) (x : Fin N → ℝ) (hxS : x ∈ A S) (hxT : x ∈ A T)
            (j : Fin N) (hjS : j ∈ S) (hjT : j ∉ T) : False := by
          have h1 := hxS j (Set.mem_univ j); have h2 := hxT j (Set.mem_univ j)
          dsimp only at h1 h2
          rw [ite_eq_left hjS] at h1; rw [ite_eq_right hjT] at h2
          rcases h2 with h2m | h2p
          · exact (Set.disjoint_left.mp hdisj_0m) h1 h2m
          · exact (Set.disjoint_left.mp hdisj_0p) h1 h2p
        intro S _ T _ hST; rw [Function.onFun, Set.disjoint_left]; intro x hxS hxT
        have hsymm : ∃ j : Fin N, (j ∈ S ∧ j ∉ T) ∨ (j ∈ T ∧ j ∉ S) := by
          by_contra hnone; push Not at hnone
          exact hST (Finset.ext fun j ↦ ⟨fun hj ↦ (hnone j).1 hj, fun hj ↦ (hnone j).2 hj⟩)
        rcases hsymm with ⟨j, ⟨hjS, hjT⟩ | ⟨hjT, hjS⟩⟩
        · exact hnot S T x hxS hxT j hjS hjT
        · exact hnot T S x hxT hxS j hjT hjS
      have hA_val (S : Finset (Fin N)) (hS : S ∈ Sfam) :
          Pm (A S) = ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (m + 1)) * (2 / 3 : ℝ) ^ (m + 1)) := by
        have hScard : S.card = 2 * (m + 1) := (Finset.mem_powersetCard.mp hS).2
        have hScard_c : (Finset.univ \ S).card = m + 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hScard]; omega
        rw [Measure.pi_pi]
        have hprod : (∏ j : Fin N, μ (if j ∈ S then B₀ else B_neg ∪ B_pos)) =
            (∏ _ ∈ S, μ B₀) * (∏ _ ∈ Finset.univ \ S, μ (B_neg ∪ B_pos)) := by
          classical
          rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j ↦ j ∈ S)]
          congr 1
          · refine Finset.prod_congr (by ext j; simp) fun j hj ↦ ?_
            rw [ite_eq_left hj]
          · refine Finset.prod_congr (by ext j; simp) fun j hj ↦ ?_
            rw [ite_eq_right (Finset.mem_sdiff.mp hj).2]
        rw [hprod, Finset.prod_const, Finset.prod_const, hScard, hScard_c, hμB0, hμBmp,
          ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
      have hEm_prob : (2 : ℝ)⁻¹ ^ (m + 1) / (3 * (m + 1 : ℝ) + 1) ≤ Pm.real Em := by
        have hPm_Em : Pm Em = ∑ S ∈ Sfam, Pm (A S) :=
          measure_biUnion_finset hA_disj fun S _ ↦ hA_meas S
        have hsum_binom : (1 : ℝ) = ∑ k ∈ Finset.range (N + 1),
            (Nat.choose N k : ℝ) * (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (N - k) := by
          calc (1 : ℝ) = (2 / 3 + 1 / 3 : ℝ) ^ N := by norm_num
            _ = ∑ k ∈ Finset.range (N + 1),
                (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (N - k) * (Nat.choose N k : ℝ) :=
              add_pow (2 / 3 : ℝ) (1 / 3 : ℝ) N
            _ = _ := Finset.sum_congr rfl fun k _ ↦ by ring
        have hmode_lb : (1 : ℝ) / ((N : ℝ) + 1) ≤
            (Nat.choose N (2 * (m + 1)) : ℝ) *
              (2 / 3 : ℝ) ^ (2 * (m + 1)) * (1 / 3 : ℝ) ^ (m + 1) := by
          have hle : (1 : ℝ) ≤ ((N : ℝ) + 1) * ((Nat.choose N (2 * (m + 1)) : ℝ) *
              (2 / 3 : ℝ) ^ (2 * (m + 1)) * (1 / 3 : ℝ) ^ (m + 1)) := by
            calc (1 : ℝ) = ∑ k ∈ Finset.range (N + 1),
                  (Nat.choose N k : ℝ) * (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (N - k) := hsum_binom
              _ ≤ ∑ _ ∈ Finset.range (N + 1),
                  (Nat.choose N (2 * (m + 1)) : ℝ) * (2 / 3 : ℝ) ^ (2 * (m + 1)) *
                    (1 / 3 : ℝ) ^ (m + 1) := Finset.sum_le_sum fun k hk ↦
                    binomial_two_thirds_mode_le m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
              _ = _ := by simp [Finset.sum_const, Finset.card_range]
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by linarith)
        have hPm_val : Pm.real Em = (Nat.choose N (2 * (m + 1)) : ℝ) *
            ((1 / 3 : ℝ) ^ (2 * (m + 1)) * (2 / 3 : ℝ) ^ (m + 1)) := by
          rw [Measure.real, hPm_Em]
          have hsum_eq : ∑ S ∈ Sfam, Pm (A S) = (Sfam.card : ℝ≥0∞) *
              ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (m + 1)) * (2 / 3 : ℝ) ^ (m + 1)) := by
            rw [Finset.sum_congr rfl fun S hS ↦ hA_val S hS, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_eq, show Sfam.card = Nat.choose N (2 * (m + 1)) by
              simp [Sfam, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin],
            ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
        have hpow_id : (1 / 3 : ℝ) ^ (2 * (m + 1)) * (2 / 3 : ℝ) ^ (m + 1) =
            (2 : ℝ)⁻¹ ^ (m + 1) * ((2 / 3 : ℝ) ^ (2 * (m + 1)) * (1 / 3 : ℝ) ^ (m + 1)) := by
          calc (1 / 3 : ℝ) ^ (2 * (m + 1)) * (2 / 3) ^ (m + 1)
              = ((1 / 3 : ℝ) ^ 2 * (2 / 3)) ^ (m + 1) := by rw [pow_mul, ← mul_pow]
            _ = ((2 : ℝ)⁻¹ * ((2 / 3 : ℝ) ^ 2 * (1 / 3))) ^ (m + 1) := by norm_num
            _ = (2 : ℝ)⁻¹ ^ (m + 1) * ((2 / 3 : ℝ) ^ (2 * (m + 1)) * (1 / 3 : ℝ) ^ (m + 1)) := by
                rw [mul_pow, mul_pow, ← pow_mul]
        rw [hPm_val, hpow_id, show 3 * (m + 1 : ℝ) + 1 = (N : ℝ) + 1 by push_cast [N]; ring,
          div_eq_mul_inv]
        simpa [one_div, mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_left hmode_lb (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ (m + 1))
      have hl2_inv : (∑ j : Fin N, ‖α m j‖ ^ 2)⁻¹ = 3 * ((m : ℝ) + 1) := by
        rw [hα_l2 m, inv_inv]
      have hpt_Em : ∀ x ∈ Em, Real.exp (0.694 * ((m : ℝ) + 1)) ≤
          Real.exp ((19 / 20 : ℝ) * (∑ j : Fin N, ‖α m j‖ ^ 2)⁻¹ *
            ‖weightedFourierSumPos N x (α m) 1‖ ^ 2) := by
        intro x hx
        simp only [Em, Set.mem_iUnion] at hx; rcases hx with ⟨S, hS, hxS⟩
        have hScard : S.card = 2 * (m + 1) := (Finset.mem_powersetCard.mp hS).2
        have hScard_c : (Finset.univ \ S).card = m + 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hScard]; omega
        have hsum_cos : (3 * (m + 1 : ℝ) / 2) * (1 - 4 * Real.pi * δ) ≤
            ∑ j : Fin N, Real.cos (2 * Real.pi * x j) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S)]
          have hS_lb : (2 * ((m : ℝ) + 1)) * (1 - 2 * Real.pi * δ) ≤
              ∑ j ∈ S, Real.cos (2 * Real.pi * x j) := by
            calc (2 * ((m : ℝ) + 1)) * (1 - 2 * Real.pi * δ)
                = ∑ _ ∈ S, (1 - 2 * Real.pi * δ) := by simp [Finset.sum_const, hScard]; ring
              _ ≤ ∑ j ∈ S, Real.cos (2 * Real.pi * x j) := Finset.sum_le_sum fun j hj ↦
                  hcos_B0 (x j) (by simpa [ite_eq_left hj] using hxS j (Set.mem_univ j))
          have hSc_lb : ((m : ℝ) + 1) * (-(1 / 2 : ℝ) - 2 * Real.pi * δ) ≤
              ∑ j ∈ Finset.univ \ S, Real.cos (2 * Real.pi * x j) := by
            calc ((m : ℝ) + 1) * (-(1 / 2 : ℝ) - 2 * Real.pi * δ)
                = ∑ _ ∈ Finset.univ \ S, (-(1 / 2 : ℝ) - 2 * Real.pi * δ) := by
                    simp [Finset.sum_const, hScard_c]; ring
              _ ≤ ∑ j ∈ Finset.univ \ S, Real.cos (2 * Real.pi * x j) :=
                  Finset.sum_le_sum fun j hj ↦ hcos_Bmp (x j) (by
                    simpa [ite_eq_right (Finset.mem_sdiff.mp hj).2] using hxS j (Set.mem_univ j))
          have hlin : ((m : ℝ) + 1) * (-(1 / 2 : ℝ) - 2 * Real.pi * δ) +
              (2 * ((m : ℝ) + 1)) * (1 - 2 * Real.pi * δ) =
              (3 * (m + 1 : ℝ) / 2) * (1 - 4 * Real.pi * δ) := by ring
          exact hlin.symm.trans_le (add_le_add hSc_lb hS_lb)
        have hre_lb : (1 / 2 : ℝ) * (1 - 4 * Real.pi * δ) ≤
            (weightedFourierSumPos N x (α m) 1).re := by
          rw [weightedFourierSumPos_re, show (∑ j : Fin N,
              (Real.cos (2 * Real.pi * 1 * x j) * (α m j).re -
                Real.sin (2 * Real.pi * 1 * x j) * (α m j).im)) =
              (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (2 * Real.pi * x j) by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hre : (α m j).re = (N : ℝ)⁻¹ := by
                  dsimp [α, N]; push_cast; rw [one_div]
                have him : (α m j).im = 0 := by simp [α]
                rw [hre, him]; ring]
          have hNcast : (N : ℝ) = 3 * ((m : ℝ) + 1) := by push_cast [N]; ring
          calc (1 / 2 : ℝ) * (1 - 4 * Real.pi * δ)
              = (N : ℝ)⁻¹ * ((3 * (m + 1 : ℝ) / 2) * (1 - 4 * Real.pi * δ)) := by
                  rw [hNcast]; field_simp
            _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (2 * Real.pi * x j) :=
                mul_le_mul_of_nonneg_left hsum_cos (by positivity)
        have hpos_val : 0 < (1 / 2 : ℝ) * (1 - 4 * Real.pi * δ) := by
          nlinarith [Real.pi_lt_d4, show (δ : ℝ) = 1 / 1000 by rfl]
        have hnorm_lb := pow_le_pow_left₀ hpos_val.le (hre_lb.trans (Complex.re_le_norm _)) 2
        refine Real.exp_le_exp.mpr ?_
        rw [hl2_inv]
        have hcoeff : 0.694 ≤ (19 / 20 : ℝ) * 3 * ((1 / 2 : ℝ) * (1 - 4 * Real.pi * δ)) ^ 2 := by
          nlinarith [Real.pi_lt_d4, show (δ : ℝ) = 1 / 1000 by rfl]
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]
      let f : (Fin N → ℝ) → ℝ := fun x ↦ Real.exp ((19 / 20 : ℝ) *
        (∑ j : Fin N, ‖α m j‖ ^ 2)⁻¹ * ‖weightedFourierSumPos N x (α m) 1‖ ^ 2)
      have hf_int : Integrable f Pm := by
        have hbd : ∀ x, ‖f x‖ ≤ Real.exp ((19 / 20 : ℝ) * (3 * ((m : ℝ) + 1))) := fun x ↦ by
          have hH : ‖weightedFourierSumPos N x (α m) 1‖ ≤ 1 := by
            rw [weightedFourierSumPos_def]
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            calc ∑ j : Fin N, ‖α m j * Complex.exp (2 * Real.pi * Complex.I * 1 * (x j : ℂ))‖
                = ∑ j : Fin N, ‖α m j‖ := Finset.sum_congr rfl fun j _ ↦ by
                    rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * 1 * (x j : ℂ) =
                        ((2 * Real.pi * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I, mul_one]
              _ = 1 := by simp_rw [hα_norm]; simp [N, Finset.sum_const]; field_simp
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.mpr ?_; rw [hl2_inv]
          have hsq1 : ‖weightedFourierSumPos N x (α m) 1‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg (weightedFourierSumPos N x (α m) 1)]
          nlinarith [sq_nonneg ‖weightedFourierSumPos N x (α m) 1‖]
        exact Integrable.of_bound (Continuous.aestronglyMeasurable
          (by simp_rw [f, weightedFourierSumPos_def]; fun_prop)) _ (.of_forall hbd)
      calc r ^ (m + 1) / (3 * (m + 1 : ℝ) + 1)
          = Real.exp (0.694 * ((m : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ (m + 1) / (3 * (m + 1 : ℝ) + 1)) := by
              dsimp [r]; rw [div_pow, ← Real.exp_nat_mul, div_eq_mul_inv, inv_pow, div_eq_mul_inv]
              push_cast; ring
        _ ≤ Real.exp (0.694 * ((m : ℝ) + 1)) * Pm.real Em :=
            mul_le_mul_of_nonneg_left hEm_prob (Real.exp_pos _).le
        _ = ∫ _ in Em, Real.exp (0.694 * ((m : ℝ) + 1)) ∂Pm := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Em, f x ∂Pm :=
            setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn hEm_meas
              hpt_Em
        _ ≤ ∫ x, f x ∂Pm := setIntegral_le_integral hf_int (.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hpow_div : Tendsto (fun m : ℕ ↦ r ^ (m + 1) / (3 * (m + 1 : ℝ) + 1)) atTop atTop := by
      let η := r - 1
      have hη : 0 < η := sub_pos.mpr hr1
      have hpoly : ∀ m : ℕ, 1 ≤ m →
          (m : ℝ) * (η ^ 2 / 8) ≤ r ^ (m + 1) / (3 * (m + 1 : ℝ) + 1) := by
        intro m hm
        have hbinom : ((m : ℝ) + 1) * (m : ℝ) * η ^ 2 / 2 ≤ r ^ (m + 1) := by
          have hpow := add_pow η 1 (m + 1)
          rw [show η + 1 = r by dsimp [η]; ring] at hpow
          have hsingle := Finset.single_le_sum (f := fun j ↦ η ^ j * (1 : ℝ) ^ (m + 1 - j) *
              ((m + 1).choose j : ℝ)) (fun j _ ↦ by positivity)
            (Finset.mem_range.mpr (by omega : 2 < m + 2))
          have hchoose : ((m + 1).choose 2 : ℝ) = ((m : ℝ) + 1) * (m : ℝ) / 2 := by
            have hd : 2 ∣ (m + 1) * m := by
              rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
              · exact ⟨(m + 1) * k, by rw [hk]; ring⟩
              · exact ⟨(k + 1) * m, by rw [hk]; ring⟩
            have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
              rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' hd
            have hnatR : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m : ℝ) + 1) * (m : ℝ) := by
              exact_mod_cast hnat
            linarith
          have hterm : ((m : ℝ) + 1) * (m : ℝ) * η ^ 2 / 2 = η ^ 2 * (1 : ℝ) ^ (m + 1 - 2) *
              ((m + 1).choose 2 : ℝ) := by
            rw [one_pow, mul_one, hchoose]; ring
          exact hterm ▸ hsingle.trans hpow.symm.le
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h8 : (m : ℝ) * (3 * ((m : ℝ) + 1) + 1) ≤ 4 * ((m : ℝ) + 1) * (m : ℝ) := by nlinarith
        rw [le_div_iff₀ (by positivity)]
        calc (m : ℝ) * (η ^ 2 / 8) * (3 * ((m : ℝ) + 1) + 1)
            = ((m : ℝ) * (3 * ((m : ℝ) + 1) + 1)) * (η ^ 2 / 8) := by ring
          _ ≤ (4 * ((m : ℝ) + 1) * (m : ℝ)) * (η ^ 2 / 8) :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = ((m : ℝ) + 1) * (m : ℝ) * η ^ 2 / 2 := by ring
          _ ≤ r ^ (m + 1) := hbinom
      exact tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono hpoly)
        ((tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop).atTop_mul_const
          (by positivity))
    exact tendsto_atTop_mono hlower hpow_div

/-- If `‖α n‖₁ ≤ C` and `max_j ‖α n j‖ / ‖α n‖₂ → 0`, then `‖α n‖₂ → 0`. -/
theorem norm_l2_tendsto_zero_of_l1_bounded_lyapunov {k : ℕ → ℕ}
    {α : (n : ℕ) → Fin (k n) → ℂ} {C : ℝ} (hl1 : ∀ n, ∑ j : Fin (k n), ‖α n j‖ ≤ C)
    (hmax : Tendsto (fun n ↦
      (Finset.univ.fold max (0 : ℝ) fun j : Fin (k n) ↦ ‖α n j‖) /
        √(∑ j : Fin (k n), ‖α n j‖ ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ √(∑ j : Fin (k n), ‖α n j‖ ^ 2)) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (Finset.sum_nonneg fun j _ ↦ norm_nonneg (α 0 j)).trans (hl1 0)
  have hbound : ∀ n : ℕ, √(∑ j : Fin (k n), ‖α n j‖ ^ 2) ≤
      ((Finset.univ.fold max (0 : ℝ) fun j : Fin (k n) ↦ ‖α n j‖) /
        √(∑ j : Fin (k n), ‖α n j‖ ^ 2)) * C := fun n ↦ by
    have hfold_bd (s : Finset (Fin (k n))) :
        0 ≤ s.fold max (0 : ℝ) (fun j ↦ ‖α n j‖) ∧
          ∀ j ∈ s, ‖α n j‖ ≤ s.fold max (0 : ℝ) (fun j ↦ ‖α n j‖) := by
      induction s using Finset.induction with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        refine ⟨le_max_of_le_right ih.1, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact le_max_left _ _
        · exact (ih.2 j hjs).trans (le_max_right _ _)
    obtain ⟨hM_nn, hle_M⟩ := hfold_bd Finset.univ
    let M := Finset.univ.fold max (0 : ℝ) fun j : Fin (k n) ↦ ‖α n j‖
    let s2 := ∑ j : Fin (k n), ‖α n j‖ ^ 2
    have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hs2_nn with hs0 | hs_pos
    · change √s2 ≤ (M / √s2) * C
      rw [← hs0, Real.sqrt_zero, div_zero, zero_mul]
    · have hs2_le : s2 ≤ M * C := by
        calc s2 = ∑ j : Fin (k n), ‖α n j‖ * ‖α n j‖ := Finset.sum_congr rfl fun _ _ ↦ sq _
          _ ≤ ∑ j : Fin (k n), M * ‖α n j‖ := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hle_M j (Finset.mem_univ j)) (norm_nonneg _)
          _ = M * ∑ j : Fin (k n), ‖α n j‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ M * C := mul_le_mul_of_nonneg_left (hl1 n) hM_nn
      change √s2 ≤ (M / √s2) * C
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hs_pos), Real.mul_self_sqrt hs2_nn]
      exact hs2_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hmax.mul_const C) (fun _ ↦ Real.sqrt_nonneg _) hbound

end Papers.arxiv_2503_00492
