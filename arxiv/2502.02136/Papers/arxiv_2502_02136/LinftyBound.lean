module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02136.Defs

import Papers.arxiv_2502_02136.AprioriBounds
import Papers.arxiv_2502_02136.SteadyStateFlat
import Papers.arxiv_2502_02136.FourierEstimates
import Papers.arxiv_2502_02136.MandelReichelTail
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Steady-State $L^\infty$ A Priori Bound for the FP-LLE

This module formalizes Proposition `prop:2219` of the paper unconditionally under standard Lean
axioms, proving the Mandel–Reichel (2017) uniform $L^\infty$ estimate for the ring-shaped LLE
($\sigma = 0$) and deducing the general steady-state FP-LLE $L^\infty$ bound for all
$\sigma \in \mathbb{R}$:

1. **Fourier $L^2$ and finite-subset Cauchy–Schwarz bounds**: Parseval's identity and the
   steady-state energy identity yield $\sum_{n \in \mathbb{Z}} |c_n|^2 \le F |c_0| \le F^2$,
   from which any finite set of modes satisfies $\sum_{n \in S} |c_n| \le \sqrt{|S| F |c_0|}$.
2. **Regime-by-regime $L^\infty$ bound for $\sigma = 0$**: splitting on
   $\kappa = F^2 / |\beta| \le 1/40$ versus $\kappa > 1/40$ and across non-resonant/resonant
   normalized detunings $\mu = 2\alpha_{RS}/\beta$ yields
   $\|\psi\|_\infty \le F (1 + 216 \kappa) \le F + \frac{24\pi^2}{|\beta|} F^3$.
3. **General FP-LLE Proposition `prop:2219`**: reducing general $\sigma \in \mathbb{R}$ via
   `IsSteadyStateLLE.to_rs_lle` yields both the pointwise bound `steady_state_linfty_bound` and
   the supremum bounds `steady_state_linfty_sSup_bound` and `steady_state_linfty_sSup_Icc_bound`.

## Main declarations

- `rs_linfty_bound_mandel_reichel`: unconditional Mandel–Reichel $L^\infty$ bound
  $\|\psi(\theta)\| \le F + \frac{24\pi^2}{|\beta|} F^3$ for the ring-shaped LLE ($\sigma = 0$).
- `steady_state_linfty_bound`: Proposition `prop:2219` for general $\sigma \in \mathbb{R}$,
  $\|\psi(\theta)\| \le F + \frac{24\pi^2}{|\beta|} F^3$.
- `steady_state_linfty_sSup_bound`: supremum bound over $\mathbb{R}$ for Proposition `prop:2219`.
- `steady_state_linfty_sSup_Icc_bound`: supremum bound over $[-\pi, \pi]$ for Proposition
  `prop:2219`.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Section 2.4,
  Proposition `prop:2219` (and Mandel–Reichel 2017, Section 3).
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory Set

/-! ### 1. Fourier $L^2$, Cauchy–Schwarz, and Mode-Wise Estimates -/

private lemma rs_fourier_l2_le_F_mul_c0 {β α_RS F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) :
    Summable (fun n : ℤ ↦ ‖fourierCoeffOnPeriodic ψ n‖ ^ 2) ∧
      ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖ ^ 2 ≤ F * ‖fourierCoeffOnPeriodic ψ 0‖ := by
  have hsum := hasSum_sq_fourierCoeffOnPeriodic hψ.2.1.continuous
  refine ⟨hsum.summable, ?_⟩
  have hid := steady_state_energy_identity hψ
  have hc0 : fourierCoeffOnPeriodic ψ 0 =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (-Real.pi)..Real.pi, ψ θ := by
    rw [fourierCoeffOnPeriodic_eq_integral]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [neg_zero, fourier_zero, one_mul]
  have hc0_re : (fourierCoeffOnPeriodic ψ 0).re =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, (ψ θ).re := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
      (hψ.2.1.continuous.intervalIntegrable (-Real.pi) Real.pi)
    rw [hc0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_div]
    simpa only [Function.comp_apply, Complex.reCLM_apply] using congrArg ((2 * Real.pi)⁻¹ * ·)
      hcomm.symm
  have htsum_eq : ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖ ^ 2 =
      F * (fourierCoeffOnPeriodic ψ 0).re := by
    rw [hsum.tsum_eq, hid, hc0_re]
    ring
  rw [htsum_eq]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hF.le

private lemma finset_sum_fourier_le_sqrt {β α_RS F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (s : Finset ℤ) :
    ∑ n ∈ s, ‖fourierCoeffOnPeriodic ψ n‖ ≤
      Real.sqrt ((s.card : ℝ) * (F * ‖fourierCoeffOnPeriodic ψ 0‖)) ∧
    ∑ n ∈ s, ‖fourierCoeffOnPeriodic ψ n‖ ≤ Real.sqrt (s.card : ℝ) * F := by
  obtain ⟨hl2_sum, hl2_le⟩ := rs_fourier_l2_le_F_mul_c0 hF hψ
  have hcs : (∑ n ∈ s, ‖fourierCoeffOnPeriodic ψ n‖) ^ 2 ≤
      (s.card : ℝ) * ∑ n ∈ s, ‖fourierCoeffOnPeriodic ψ n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsub := hl2_sum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
  have hsq1 : (∑ n ∈ s, ‖fourierCoeffOnPeriodic ψ n‖) ^ 2 ≤
      (s.card : ℝ) * (F * ‖fourierCoeffOnPeriodic ψ 0‖) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hsub.trans hl2_le) (Nat.cast_nonneg _))
  have h1 := Real.le_sqrt_of_sq_le hsq1
  have hc0_F := fourierCoeffOnPeriodic_norm_le_F hF hψ 0
  have hsq2 : (s.card : ℝ) * (F * ‖fourierCoeffOnPeriodic ψ 0‖) ≤ (s.card : ℝ) * F ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hF, hc0_F]) (Nat.cast_nonneg _)
  have h2 : Real.sqrt ((s.card : ℝ) * (F * ‖fourierCoeffOnPeriodic ψ 0‖)) ≤
      Real.sqrt (s.card : ℝ) * F :=
    (Real.sqrt_le_sqrt hsq2).trans_eq
      ((Real.sqrt_mul (Nat.cast_nonneg _) (F ^ 2)).trans (by rw [Real.sqrt_sq hF.le]))
  exact ⟨h1, h1.trans h2⟩

private lemma two_mode_sum_le {β α_RS F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) {n₀ : ℤ} (hn₀ : n₀ ≠ 0) :
    ‖fourierCoeffOnPeriodic ψ n₀‖ + ‖fourierCoeffOnPeriodic ψ (-n₀)‖ ≤
      Real.sqrt (2 * (F * ‖fourierCoeffOnPeriodic ψ 0‖)) := by
  have hne : n₀ ≠ -n₀ := by omega
  have h := (finset_sum_fourier_le_sqrt hF hψ ({n₀, -n₀} : Finset ℤ)).1
  rw [Finset.card_pair hne, Finset.sum_pair hne] at h
  norm_cast at h

private lemma three_mode_sum_le {β α_RS F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) {n₀ : ℤ} (hn₀ : n₀ ≠ 0) :
    ‖fourierCoeffOnPeriodic ψ 0‖ +
      (‖fourierCoeffOnPeriodic ψ n₀‖ + ‖fourierCoeffOnPeriodic ψ (-n₀)‖) ≤
      Real.sqrt 3 * F := by
  have h0 : (0 : ℤ) ∉ ({n₀, -n₀} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h1 : n₀ ≠ -n₀ := by omega
  have h := (finset_sum_fourier_le_sqrt hF hψ ({0, n₀, -n₀} : Finset ℤ)).2
  rw [Finset.card_insert_of_notMem h0, Finset.card_pair h1, Finset.sum_insert h0,
    Finset.sum_pair h1] at h
  norm_num at h
  linarith only [h]

private lemma Icc_mode_sum_le {β α_RS F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖fourierCoeffOnPeriodic ψ n‖ ≤
      Real.sqrt (2 * (N : ℝ) + 1) * F := by
  have h := (finset_sum_fourier_le_sqrt hF hψ (Finset.Icc (-(N : ℤ)) (N : ℤ))).2
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  rw [hcard] at h
  push_cast at h
  exact h

private lemma fourier_nz_le_M_F_sq {β α_RS F M_sup : ℝ} (hF : 0 < F) (hM : 0 ≤ M_sup)
    {ψ : ℝ → ℂ} (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOnPeriodic ψ n‖ ≤ M_sup * F ^ 2 :=
  ((fourierCoeffOnPeriodic_rs_lle_norm_bounds hF hM hψ hbound).1 n hn).trans
    (div_le_self (by positivity) (norm_one_add_I_mul_ge _).1)

private lemma fourier_nonres_scaled_bound {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM : 0 ≤ M_sup) {ψ : ℝ → ℂ} (hψ : IsSteadyStateLLE β α_RS 0 F ψ)
    (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup) {n : ℤ} (hn : n ≠ 0)
    (hμ : 2 * α_RS / β ≠ (n : ℝ) ^ 2) :
    ‖fourierCoeffOnPeriodic ψ n‖ ≤
      (2 * (F ^ 2 / |β|) * M_sup) * (1 / |2 * α_RS / β - (n : ℝ) ^ 2|) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hdiff : α_RS - β / 2 * (n : ℝ) ^ 2 = (β / 2) * (2 * α_RS / β - (n : ℝ) ^ 2) := by
    field_simp [hβ]
  have habs : |α_RS - β / 2 * (n : ℝ) ^ 2| = (|β| / 2) * |2 * α_RS / β - (n : ℝ) ^ 2| := by
    rw [hdiff, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hμ_ne : 2 * α_RS / β - (n : ℝ) ^ 2 ≠ 0 := sub_ne_zero.mpr hμ
  have hden : (|β| / 2) * |2 * α_RS / β - (n : ℝ) ^ 2| ≤
      ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ :=
    habs ▸ (norm_one_add_I_mul_ge _).2
  have h1 := (fourierCoeffOnPeriodic_rs_lle_norm_bounds hF hM hψ hbound).1 n hn
  calc
    ‖fourierCoeffOnPeriodic ψ n‖ ≤
        M_sup * F ^ 2 /
          ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ := h1
    _ ≤ M_sup * F ^ 2 / ((|β| / 2) * |2 * α_RS / β - (n : ℝ) ^ 2|) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos (by positivity) (abs_pos.mpr hμ_ne)) hden
    _ = (2 * (F ^ 2 / |β|) * M_sup) * (1 / |2 * α_RS / β - (n : ℝ) ^ 2|) := by
        field_simp [hβ_pos.ne', hμ_ne]

private lemma tsum_compl_zero_add {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' n : ℤ, (if n = 0 then 0 else f n) := by
  have hfin : Summable (fun n : ℤ ↦ if n = 0 then f n else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [hn]
  have htail : Summable (fun n : ℤ ↦ if n = 0 then 0 else f n) := by
    rw [show (fun n : ℤ ↦ if n = 0 then 0 else f n) =
        fun n ↦ f n - (if n = 0 then f n else 0) by ext n; split_ifs <;> ring]
    exact hf.sub hfin
  conv_lhs => rw [show f = fun n ↦ (if n = 0 then f n else 0) + (if n = 0 then 0 else f n) by
    ext n; split_ifs <;> ring]
  rw [hfin.tsum_add htail]
  congr 1
  rw [tsum_eq_sum (s := {0}) fun n hn ↦ by simp only [Finset.mem_singleton] at hn; simp [hn],
    Finset.sum_singleton]
  simp only [↓reduceIte]

private lemma tsum_compl_three_add {f : ℤ → ℝ} (hf : Summable f) {n₀ : ℤ} (hn₀ : n₀ ≠ 0) :
    ∑' n : ℤ, f n = f 0 + (f n₀ + f (-n₀)) +
      ∑' n : ℤ, (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else f n) := by
  have hfin : Summable (fun n : ℤ ↦ if n = 0 ∨ n = n₀ ∨ n = -n₀ then f n else 0) :=
    summable_of_ne_finset_zero (s := {0, n₀, -n₀}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2.1, hn.2.2]
  have htail : Summable (fun n : ℤ ↦ if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else f n) := by
    rw [show (fun n : ℤ ↦ if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else f n) =
        fun n ↦ f n - (if n = 0 ∨ n = n₀ ∨ n = -n₀ then f n else 0) by
      ext n; split_ifs <;> ring]
    exact hf.sub hfin
  conv_lhs => rw [show f = fun n ↦ (if n = 0 ∨ n = n₀ ∨ n = -n₀ then f n else 0) +
      (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else f n) by ext n; split_ifs <;> ring]
  rw [hfin.tsum_add htail]
  congr 1
  rw [tsum_eq_sum (s := {0, n₀, -n₀}) fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2.1, hn.2.2]]
  have h01 : (0 : ℤ) ∉ ({n₀, -n₀} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [Finset.sum_insert h01, Finset.sum_pair (by omega : n₀ ≠ -n₀)]
  simp only [true_or, or_true, ↓reduceIte]

private lemma sqrt_two_mul_le {F x u : ℝ} (hF : 0 ≤ F) (hx : 0 ≤ x) (hu : 0 < u) :
    Real.sqrt (2 * F * x) ≤ (u / 2) * F + (1 / u) * x := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcross : (u / 2) * F * ((1 / u) * x) = (1 / 2) * F * x := by field_simp [hu.ne']
  nlinarith [sq_nonneg ((u / 2) * F - (1 / u) * x), hcross]

private lemma mul_km_le {a b κ M_sup : ℝ} (h : a ≤ b) (hκ : 0 ≤ κ) (hM : 0 ≤ M_sup) :
    a * (κ * M_sup) ≤ b * (κ * M_sup) :=
  mul_le_mul_of_nonneg_right h (mul_nonneg hκ hM)

/-! ### 2. Tail Wrappers from `MandelReichelTail.lean` -/

private lemma mu_nonpos_of_mul_nonpos {β α_RS : ℝ} (hβ : β ≠ 0) (h : β * α_RS ≤ 0) :
    2 * α_RS / β ≤ 0 := by
  rcases lt_or_gt_of_ne hβ with hβn | hβp
  · exact div_nonpos_of_nonneg_of_nonpos (by nlinarith only [h, hβn]) hβn.le
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [h, hβp]) hβp.le

private lemma mu_pos_of_mul_pos {β α_RS : ℝ} (hβ : β ≠ 0) (h : 0 < β * α_RS) :
    0 < 2 * α_RS / β := by
  rcases lt_or_gt_of_ne hβ with hβn | hβp
  · exact div_pos_of_neg_of_neg (by nlinarith only [h, hβn]) hβn
  · exact div_pos (by nlinarith only [h, hβp]) hβp

private lemma int_sq_ge_one {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  nlinarith only [sq_abs (n : ℝ), h1]

private lemma int_sq_eq_natAbs_sq (n : ℤ) : (n : ℝ) ^ 2 = (Int.natAbs n : ℝ) ^ 2 := by
  rw [← sq_abs (n : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs]; rfl

private lemma nonres_tail_le_of_coeff {β α_RS F M_sup c : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hc : 0 < c)
    (habs : ∀ n : ℤ, n ≠ 0 → c * (n : ℝ) ^ 2 ≤ |2 * α_RS / β - (n : ℝ) ^ 2| ∧
      2 * α_RS / β ≠ (n : ℝ) ^ 2)
    {ψ : ℝ → ℂ} (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup) :
    ∑' n : ℤ, (if n = 0 then 0 else ‖fourierCoeffOnPeriodic ψ n‖) ≤
      (8 / c) * (F ^ 2 / |β|) * M_sup := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  set C : ℝ := (2 / c) * (F ^ 2 / |β|) * M_sup
  have hC_pos : 0 < C := by positivity
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hbd : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeffOnPeriodic ψ n‖ / C ≤ ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    obtain ⟨habs_n, hμ_ne⟩ := habs n hn
    have hn_sq : 0 < (n : ℝ) ^ 2 := by linarith only [int_sq_ge_one hn]
    have hsc := fourier_nonres_scaled_bound hβ hF hM_pos.le hψ hbound hn hμ_ne
    have hdiv : 1 / |2 * α_RS / β - (n : ℝ) ^ 2| ≤ c⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by nlinarith only [habs_n, hn_sq, hc])]
      calc
        (1 : ℝ) = c⁻¹ * ((n : ℝ) ^ 2)⁻¹ * (c * (n : ℝ) ^ 2) := by
          field_simp [hc.ne', hn_sq.ne']
        _ ≤ c⁻¹ * ((n : ℝ) ^ 2)⁻¹ * |2 * α_RS / β - (n : ℝ) ^ 2| :=
          mul_le_mul_of_nonneg_left habs_n (by positivity)
    rw [div_le_iff₀ hC_pos]
    calc
      ‖fourierCoeffOnPeriodic ψ n‖
        ≤ (2 * (F ^ 2 / |β|) * M_sup) * (1 / |2 * α_RS / β - (n : ℝ) ^ 2|) := hsc
      _ ≤ (2 * (F ^ 2 / |β|) * M_sup) * (c⁻¹ * ((n : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = ((n : ℝ) ^ 2)⁻¹ * C := by dsimp only [C]; ring
  have hnr := nonres_sum_all_le_four (g := fun n ↦ ‖fourierCoeffOnPeriodic ψ n‖ / C)
    (fun _ ↦ by positivity) (hsumm.div_const C) hbd
  have hif : (fun n : ℤ ↦ if n = 0 then 0 else ‖fourierCoeffOnPeriodic ψ n‖ / C) =
      fun n ↦ (if n = 0 then 0 else ‖fourierCoeffOnPeriodic ψ n‖) / C := by
    ext n; split_ifs <;> ring
  rw [hif, tsum_div_const, div_le_iff₀ hC_pos] at hnr
  calc
    ∑' n : ℤ, (if n = 0 then 0 else ‖fourierCoeffOnPeriodic ψ n‖) ≤ 4 * C := hnr
    _ = (8 / c) * (F ^ 2 / |β|) * M_sup := by dsimp only [C]; ring

private lemma nonres_tail_le_of_mid_mu {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hμ_lo : 1 / 2 < 2 * α_RS / β) (hμ_hi : 2 * α_RS / β < 4)
    {ψ : ℝ → ℂ} (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup) :
    let n₀ : ℤ := if 2 * α_RS / β ≤ 5 / 2 then 1 else 2
    (n₀ = 1 ∨ n₀ = 2) ∧
      ∑' n : ℤ, (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖) ≤
        8 * (F ^ 2 / |β|) * M_sup := by
  intro n₀
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  obtain ⟨hn₀_cases, hmid⟩ := nonres_sum_mid_mu_le_four hμ_lo hμ_hi
  refine ⟨hn₀_cases, ?_⟩
  set C : ℝ := 2 * (F ^ 2 / |β|) * M_sup
  have hC_pos : 0 < C := by positivity
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hbd : ∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ →
      ‖fourierCoeffOnPeriodic ψ n‖ / C ≤ 1 / |2 * α_RS / β - (n : ℝ) ^ 2| := by
    intro n hn0 hnp hnm
    have hμ_ne : 2 * α_RS / β ≠ (n : ℝ) ^ 2 := by
      set k : ℕ := Int.natAbs n
      rw [int_sq_eq_natAbs_sq n]
      dsimp only [n₀] at hnp hnm
      split_ifs at hnp hnm with hle
      · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        nlinarith only [hle, hk2]
      · have hgt : 5 / 2 < 2 * α_RS / β := lt_of_not_ge hle
        by_cases hk1 : k = 1
        · have hk1' : n.natAbs = 1 := hk1
          rw [hk1']; norm_num; linarith only [hgt]
        · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
          nlinarith only [hμ_hi, hk3]
    rw [div_le_iff₀ hC_pos]
    calc
      ‖fourierCoeffOnPeriodic ψ n‖ ≤ C * (1 / |2 * α_RS / β - (n : ℝ) ^ 2|) :=
        fourier_nonres_scaled_bound hβ hF hM_pos.le hψ hbound hn0 hμ_ne
      _ = (1 / |2 * α_RS / β - (n : ℝ) ^ 2|) * C := mul_comm _ _
  have hnr := hmid (fun n ↦ ‖fourierCoeffOnPeriodic ψ n‖ / C) (fun _ ↦ by positivity)
    (hsumm.div_const C) hbd
  have hif : (fun n : ℤ ↦
      if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖ / C) =
      fun n ↦ (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖) / C := by
    ext n; split_ifs <;> ring
  rw [hif, tsum_div_const, div_le_iff₀ hC_pos] at hnr
  linarith only [hnr]

private lemma nonres_tail_le_of_large_mu {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hμ : 4 ≤ 2 * α_RS / β) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup) :
    let m : ℕ := Nat.floor (Real.sqrt (2 * α_RS / β))
    let n₀ : ℤ :=
      if 2 * α_RS / β ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 then (m : ℤ) else (m + 1 : ℤ)
    2 ≤ m ∧ 2 ≤ n₀ ∧
      ∑' n : ℤ, (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖) ≤
        (30 / Real.sqrt (m : ℝ)) * (F ^ 2 / |β|) * M_sup := by
  intro m n₀
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  obtain ⟨hm_ge2, hn₀_ge2, _, hsharp⟩ := resonant_nonres_sum_bound_sharp hμ
  refine ⟨hm_ge2, hn₀_ge2, ?_⟩
  set C : ℝ := 2 * (F ^ 2 / |β|) * M_sup
  have hC_pos : 0 < C := by positivity
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hμ_pos : 0 < 2 * α_RS / β := by linarith only [hμ]
  have hbd : ∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ →
      ‖fourierCoeffOnPeriodic ψ n‖ / C ≤ 1 / |2 * α_RS / β - (n : ℝ) ^ 2| := by
    intro n hn0 hnp hnm
    have hμ_ne : 2 * α_RS / β ≠ (n : ℝ) ^ 2 := by
      intro heq
      have hm_fl : (m : ℝ) ≤ Real.sqrt (2 * α_RS / β) := Nat.floor_le (Real.sqrt_nonneg _)
      have hlt_fl : Real.sqrt (2 * α_RS / β) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsqrt_sq : Real.sqrt (2 * α_RS / β) ^ 2 = 2 * α_RS / β := Real.sq_sqrt hμ_pos.le
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      set k : ℕ := Int.natAbs n
      have hnk : (n : ℝ) ^ 2 = (k : ℝ) ^ 2 := int_sq_eq_natAbs_sq n
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hm1 : (m : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith only [hm_fl, hsqrt_sq, heq, hm_nn, hnk]
      have hm2 : (k : ℝ) ^ 2 < ((m : ℝ) + 1) ^ 2 := by
        nlinarith only [hlt_fl, hsqrt_sq, heq, Real.sqrt_nonneg (2 * α_RS / β), hm_nn, hnk]
      have hlo : m ≤ k := by
        exact_mod_cast (by nlinarith only [hm1, hm_nn, hk_nn] : (m : ℝ) ≤ (k : ℝ))
      have hhi : k < m + 2 := by
        exact_mod_cast (by nlinarith only [hm2, hm_nn, hk_nn] : (k : ℝ) < (m : ℝ) + 2)
      have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      dsimp only [n₀] at hnp hnm
      split_ifs at hnp hnm with hle
      · have hkm : k = m + 1 := by omega
        have hsq' : (n : ℝ) ^ 2 = ((m : ℝ) + 1) ^ 2 := by rw [hnk, hkm]; push_cast; ring
        nlinarith only [hle, heq, hsq', hm2_r]
      · have hkm : k = m := by omega
        have hsq' : (n : ℝ) ^ 2 = (m : ℝ) ^ 2 := by rw [hnk, hkm]
        linarith only [hle, heq, hsq', hm2_r]
    rw [div_le_iff₀ hC_pos]
    calc
      ‖fourierCoeffOnPeriodic ψ n‖ ≤ C * (1 / |2 * α_RS / β - (n : ℝ) ^ 2|) :=
        fourier_nonres_scaled_bound hβ hF hM_pos.le hψ hbound hn0 hμ_ne
      _ = (1 / |2 * α_RS / β - (n : ℝ) ^ 2|) * C := mul_comm _ _
  have hnr := hsharp (fun n ↦ ‖fourierCoeffOnPeriodic ψ n‖ / C) (fun _ ↦ by positivity)
    (hsumm.div_const C) hbd
  have hif : (fun n : ℤ ↦
      if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖ / C) =
      fun n ↦ (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖) / C := by
    ext n; split_ifs <;> ring
  rw [hif, tsum_div_const, div_le_iff₀ hC_pos] at hnr
  calc
    ∑' n : ℤ, (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖)
      ≤ 15 / Real.sqrt (m : ℝ) * C := hnr
    _ = (30 / Real.sqrt (m : ℝ)) * (F ^ 2 / |β|) * M_sup := by dsimp only [C]; ring

/-! ### 3. Regime A: $\kappa = F^2 / |\beta| \le 1/40$ -/

private lemma rs_linfty_regime_A1 {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hκ : F ^ 2 / |β| ≤ 1 / 40)
    (hA1 : β * α_RS ≤ 0 ∨ |α_RS| ≤ |β| / 4) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  set κ : ℝ := F ^ 2 / |β|
  have hκ_pos : 0 < κ := by positivity
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hsplit := hpt.trans_eq (tsum_compl_zero_add hsumm)
  have hc0 : ‖fourierCoeffOnPeriodic ψ 0‖ ≤ F := fourierCoeffOnPeriodic_norm_le_F hF hψ 0
  rcases hA1 with hopp | hsmall
  · have hμ_le : 2 * α_RS / β ≤ 0 := mu_nonpos_of_mul_nonpos hβ hopp
    have htail := nonres_tail_le_of_coeff hβ hF hM_pos one_pos (fun n hn ↦ by
      have hn_sq := int_sq_ge_one hn
      refine ⟨?_, by linarith only [hμ_le, hn_sq]⟩
      rw [one_mul, abs_sub_comm, abs_of_pos (by linarith only [hμ_le, hn_sq])]
      linarith only [hμ_le]) hψ hbound
    rw [div_one] at htail
    have hlin : (1 - 8 * κ) * M_sup ≤ F := by linarith only [hsplit, hc0, htail]
    have hquad : 1 ≤ (1 - 8 * κ) * (1 + 10 * κ) := by nlinarith only [hκ, hκ_pos]
    have h10 : M_sup ≤ F * (1 + 10 * κ) :=
      le_of_mul_le_mul_left (by nlinarith only [hlin, hquad, hF]) (by linarith only [hκ])
    exact h10.trans (by nlinarith only [hF, hκ_pos])
  · have hμ_abs : |2 * α_RS / β| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hβ_pos]
      linarith only [hsmall]
    have hμ_le : 2 * α_RS / β ≤ 1 / 2 := (le_abs_self _).trans hμ_abs
    have htail := nonres_tail_le_of_coeff hβ hF hM_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (fun n hn ↦ by
      have hn_sq := int_sq_ge_one hn
      refine ⟨?_, by linarith only [hμ_le, hn_sq]⟩
      rw [abs_sub_comm, abs_of_pos (by linarith only [hμ_le, hn_sq])]
      linarith only [hμ_le, hn_sq]) hψ hbound
    norm_num at htail
    have hlin : (1 - 16 * κ) * M_sup ≤ F := by linarith only [hsplit, hc0, htail]
    have hquad : 1 ≤ (1 - 16 * κ) * (1 + 27 * κ) := by nlinarith only [hκ, hκ_pos]
    have h27 : M_sup ≤ F * (1 + 27 * κ) :=
      le_of_mul_le_mul_left (by nlinarith only [hlin, hquad, hF]) (by linarith only [hκ])
    exact h27.trans (by nlinarith only [hF, hκ_pos])

private lemma rs_linfty_regime_A2 {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hκ : F ^ 2 / |β| ≤ 1 / 40)
    (hsame : 0 < β * α_RS) (hmid_lo : |β| / 4 < |α_RS|) (hμ_hi : 2 * α_RS / β < 4)
    {ψ : ℝ → ℂ} (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  set κ : ℝ := F ^ 2 / |β|
  have hκ_pos : 0 < κ := by positivity
  have hμ_pos : 0 < 2 * α_RS / β := mu_pos_of_mul_pos hβ hsame
  have hμ_lo : 1 / 2 < 2 * α_RS / β := by
    rw [← abs_of_pos hμ_pos, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      lt_div_iff₀ hβ_pos]
    linarith only [hmid_lo]
  set n₀ : ℤ := if 2 * α_RS / β ≤ 5 / 2 then 1 else 2
  obtain ⟨hn₀_cases, htail⟩ := nonres_tail_le_of_mid_mu hβ hF hM_pos hμ_lo hμ_hi hψ hbound
  have hn₀_ne : n₀ ≠ 0 := by rcases hn₀_cases with h | h <;> omega
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hsplit := hpt.trans_eq (tsum_compl_three_add hsumm hn₀_ne)
  have hMF2 : M_sup * F ^ 2 = |β| * (κ * M_sup) := by dsimp only [κ]; field_simp [hβ_pos.ne']
  have hres_pair : ‖fourierCoeffOnPeriodic ψ n₀‖ + ‖fourierCoeffOnPeriodic ψ (-n₀)‖ ≤
      2 * (|β| * (κ * M_sup)) := by
    have h1 := fourier_nz_le_M_F_sq hF hM_pos.le hψ hbound hn₀_ne
    have h2 := fourier_nz_le_M_F_sq hF hM_pos.le hψ hbound (neg_ne_zero.mpr hn₀_ne)
    linarith only [h1, h2, hMF2]
  have hα_ne : α_RS ≠ 0 := abs_pos.mp (by linarith only [hβ_pos, hmid_lo])
  have hc0_div : ‖fourierCoeffOnPeriodic ψ 0‖ ≤ F / |α_RS| + 4 * κ * M_sup := by
    have h0 := (fourierCoeffOnPeriodic_rs_lle_norm_bounds hF hM_pos.le hψ hbound).2 hα_ne
    have hα_pos : 0 < |α_RS| := abs_pos.mpr hα_ne
    have hM_term : M_sup * F ^ 2 / |α_RS| ≤ 4 * κ * M_sup := by
      have hmul := mul_km_le (by linarith only [hmid_lo] : |β| ≤ 4 * |α_RS|) hκ_pos.le hM_pos.le
      rw [hMF2, div_le_iff₀ hα_pos]
      linarith only [hmul]
    calc
      ‖fourierCoeffOnPeriodic ψ 0‖ ≤ (M_sup * F ^ 2 + F) / |α_RS| := h0
      _ = F / |α_RS| + M_sup * F ^ 2 / |α_RS| := by ring
      _ ≤ F / |α_RS| + 4 * κ * M_sup := by linarith only [hM_term]
  have hsqrt3_lt_2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hthree_2F : ‖fourierCoeffOnPeriodic ψ 0‖ +
      (‖fourierCoeffOnPeriodic ψ n₀‖ + ‖fourierCoeffOnPeriodic ψ (-n₀)‖) ≤ 2 * F :=
    (three_mode_sum_le hF hψ hn₀_ne).trans (mul_le_mul_of_nonneg_right hsqrt3_lt_2 hF.le)
  by_cases hβ8 : |β| ≤ 8
  · have hc0 := fourierCoeffOnPeriodic_norm_le_F hF hψ 0
    have hmul := mul_km_le hβ8 hκ_pos.le hM_pos.le
    have hlin : (1 - 24 * κ) * M_sup ≤ F := by linarith only [hsplit, hc0, hres_pair, hmul, htail]
    have hquad : 1 ≤ (1 - 24 * κ) * (1 + 216 * κ) := by nlinarith only [hκ, hκ_pos]
    exact le_of_mul_le_mul_left (by nlinarith only [hlin, hquad, hF]) (by linarith only [hκ])
  · push Not at hβ8
    by_cases hβ12 : |β| ≤ 12
    · have hc0 : ‖fourierCoeffOnPeriodic ψ 0‖ ≤ F / 2 + 4 * κ * M_sup := by
        have h1 : F / |α_RS| ≤ F / 2 :=
          div_le_div_of_nonneg_left hF.le (by norm_num) (by linarith only [hmid_lo, hβ8])
        linarith only [hc0_div, h1]
      have hmul := mul_km_le hβ12 hκ_pos.le hM_pos.le
      have hlin : (1 - 36 * κ) * M_sup ≤ F / 2 := by
        linarith only [hsplit, hc0, hres_pair, hmul, htail]
      have hquad : 1 / 2 ≤ (1 - 36 * κ) * (1 + 216 * κ) := by nlinarith only [hκ, hκ_pos]
      exact le_of_mul_le_mul_left (a := 1 - 36 * κ)
        (by nlinarith only [hlin, hquad, hF]) (by linarith only [hκ])
    · push Not at hβ12
      by_cases hκ_lo : κ ≤ 1 / 120
      · by_cases hβ20 : |β| ≤ 20
        · have hc0 : ‖fourierCoeffOnPeriodic ψ 0‖ ≤ F / 3 + 4 * κ * M_sup := by
            have h1 : F / |α_RS| ≤ F / 3 :=
              div_le_div_of_nonneg_left hF.le (by norm_num) (by linarith only [hmid_lo, hβ12])
            linarith only [hc0_div, h1]
          have hmul := mul_km_le hβ20 hκ_pos.le hM_pos.le
          have hlin : (1 - 52 * κ) * M_sup ≤ F / 3 := by
            linarith only [hsplit, hc0, hres_pair, hmul, htail]
          have hle : M_sup ≤ F :=
            le_of_mul_le_mul_left (by nlinarith only [hlin, hκ_lo, hF]) (by linarith only [hκ_lo])
          exact hle.trans (by nlinarith only [hF, hκ_pos])
        · push Not at hβ20
          have hc0 : ‖fourierCoeffOnPeriodic ψ 0‖ ≤ F / 5 + 4 * κ * M_sup := by
            have h1 : F / |α_RS| ≤ F / 5 :=
              div_le_div_of_nonneg_left hF.le (by norm_num) (by linarith only [hmid_lo, hβ20])
            linarith only [hc0_div, h1]
          have hpair_cs := two_mode_sum_le hF hψ hn₀_ne
          have hsq_le : Real.sqrt (2 * (F * ‖fourierCoeffOnPeriodic ψ 0‖)) ≤
              Real.sqrt (2 * F * (F / 5 + 4 * κ * M_sup)) := by
            rw [mul_assoc 2 F (F / 5 + 4 * κ * M_sup)]
            exact Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc0 hF.le) (by norm_num))
          have ham := sqrt_two_mul_le hF.le (by positivity : 0 ≤ F / 5 + 4 * κ * M_sup)
            (by norm_num : (0 : ℝ) < 2 / 3)
          have hlin : (1 - 18 * κ) * M_sup ≤ (5 / 6) * F := by
            linarith only [hsplit, hc0, hpair_cs, hsq_le, ham, htail]
          have hle : M_sup ≤ F :=
            le_of_mul_le_mul_left (by nlinarith only [hlin, hκ_lo, hF]) (by linarith only [hκ_lo])
          exact hle.trans (by nlinarith only [hF, hκ_pos])
      · push Not at hκ_lo
        have hlin : (1 - 8 * κ) * M_sup ≤ 2 * F := by linarith only [hsplit, hthree_2F, htail]
        have hinterp : 0 ≤ (κ - 1 / 120) * (1 / 40 - κ) :=
          mul_nonneg (by linarith only [hκ_lo]) (by linarith only [hκ])
        have hquad : 2 ≤ (1 - 8 * κ) * (1 + 216 * κ) := by nlinarith only [hinterp, hκ_lo]
        exact le_of_mul_le_mul_left (by nlinarith only [hlin, hquad, hF]) (by linarith only [hκ])

private lemma rs_linfty_regime_A3 {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hκ : F ^ 2 / |β| ≤ 1 / 40)
    (_hsame : 0 < β * α_RS) (hμ : 4 ≤ 2 * α_RS / β) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  set κ : ℝ := F ^ 2 / |β|
  have hκ_pos : 0 < κ := by positivity
  set m : ℕ := Nat.floor (Real.sqrt (2 * α_RS / β))
  set n₀ : ℤ := if 2 * α_RS / β ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 then (m : ℤ) else (m + 1 : ℤ)
  obtain ⟨hm_ge2, hn₀_ge2, htail_m⟩ := nonres_tail_le_of_large_mu hβ hF hM_pos hμ hψ hbound
  have hn₀_ne : n₀ ≠ 0 := by omega
  have htail : ∑' n : ℤ,
      (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖) ≤
      22 * κ * M_sup := by
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hsqrt2 : Real.sqrt 2 ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm_r
    have h15 : 15 ≤ 11 * Real.sqrt (m : ℝ) := by
      have h1 : (15 : ℝ) ≤ 11 * Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15),
          show (11 : ℝ) * Real.sqrt 2 = Real.sqrt (11 ^ 2 * 2) by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [h1, hsqrt2]
    have hfrac : 30 / Real.sqrt (m : ℝ) ≤ 22 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith only [hm_r]))]
      linarith only [h15]
    have hmul := mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ κ * M_sup)
    linarith only [htail_m, hmul]
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hsplit := hpt.trans_eq (tsum_compl_three_add hsumm hn₀_ne)
  have hMF2 : M_sup * F ^ 2 = |β| * (κ * M_sup) := by dsimp only [κ]; field_simp [hβ_pos.ne']
  have hμ_pos : 0 < 2 * α_RS / β := by linarith only [hμ]
  have hα_ge : 2 * |β| ≤ |α_RS| := by
    have heq : |α_RS| = |β| * (2 * α_RS / β) / 2 := by
      rw [← abs_of_pos hμ_pos, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp [hβ_pos.ne']
    nlinarith only [heq, hμ, hβ_pos]
  have hα_ne : α_RS ≠ 0 := abs_pos.mp (by linarith only [hα_ge, hβ_pos])
  by_cases hβ5 : |β| ≤ 5
  · have hc0 := fourierCoeffOnPeriodic_norm_le_F hF hψ 0
    have h1 := fourier_nz_le_M_F_sq hF hM_pos.le hψ hbound hn₀_ne
    have h2 := fourier_nz_le_M_F_sq hF hM_pos.le hψ hbound (neg_ne_zero.mpr hn₀_ne)
    have hmul := mul_km_le hβ5 hκ_pos.le hM_pos.le
    have hlin : (1 - 32 * κ) * M_sup ≤ F := by
      linarith only [hsplit, hc0, h1, h2, hMF2, hmul, htail]
    have hquad : 1 ≤ (1 - 32 * κ) * (1 + 216 * κ) := by nlinarith only [hκ, hκ_pos]
    exact le_of_mul_le_mul_left (by nlinarith only [hlin, hquad, hF]) (by linarith only [hκ])
  · push Not at hβ5
    by_cases hκ_lo : κ ≤ 1 / 80
    · have hc0 : ‖fourierCoeffOnPeriodic ψ 0‖ ≤ F / 10 + (1 / 2) * κ * M_sup := by
        have h0 := (fourierCoeffOnPeriodic_rs_lle_norm_bounds hF hM_pos.le hψ hbound).2 hα_ne
        have hα_pos : 0 < |α_RS| := abs_pos.mpr hα_ne
        have h1 : F / |α_RS| ≤ F / 10 :=
          div_le_div_of_nonneg_left hF.le (by norm_num) (by linarith only [hα_ge, hβ5])
        have h2 : M_sup * F ^ 2 / |α_RS| ≤ (1 / 2) * κ * M_sup := by
          have hmul := mul_km_le hα_ge hκ_pos.le hM_pos.le
          rw [hMF2, div_le_iff₀ hα_pos]
          linarith only [hmul]
        calc
          ‖fourierCoeffOnPeriodic ψ 0‖ ≤ (M_sup * F ^ 2 + F) / |α_RS| := h0
          _ = F / |α_RS| + M_sup * F ^ 2 / |α_RS| := by ring
          _ ≤ F / 10 + (1 / 2) * κ * M_sup := by linarith only [h1, h2]
      have hpair_cs := two_mode_sum_le hF hψ hn₀_ne
      have hsq_le : Real.sqrt (2 * (F * ‖fourierCoeffOnPeriodic ψ 0‖)) ≤
          Real.sqrt (2 * F * (F / 10 + (1 / 2) * κ * M_sup)) := by
        rw [mul_assoc 2 F (F / 10 + (1 / 2) * κ * M_sup)]
        exact Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc0 hF.le) (by norm_num))
      have ham := sqrt_two_mul_le hF.le (by positivity : 0 ≤ F / 10 + (1 / 2) * κ * M_sup) one_pos
      have hlin : (1 - 23 * κ) * M_sup ≤ (7 / 10) * F := by
        linarith only [hsplit, hc0, hpair_cs, hsq_le, ham, htail]
      have hle : M_sup ≤ F :=
        le_of_mul_le_mul_left (by nlinarith only [hlin, hκ_lo, hF]) (by linarith only [hκ_lo])
      exact hle.trans (by nlinarith only [hF, hκ_pos])
    · push Not at hκ_lo
      have hsqrt3_lt_2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hthree_2F : ‖fourierCoeffOnPeriodic ψ 0‖ +
          (‖fourierCoeffOnPeriodic ψ n₀‖ + ‖fourierCoeffOnPeriodic ψ (-n₀)‖) ≤ 2 * F :=
        (three_mode_sum_le hF hψ hn₀_ne).trans (mul_le_mul_of_nonneg_right hsqrt3_lt_2 hF.le)
      have hlin : (1 - 22 * κ) * M_sup ≤ 2 * F := by linarith only [hsplit, hthree_2F, htail]
      have hinterp : 0 ≤ (κ - 1 / 80) * (1 / 40 - κ) :=
        mul_nonneg (by linarith only [hκ_lo]) (by linarith only [hκ])
      have hquad : 2 ≤ (1 - 22 * κ) * (1 + 216 * κ) := by nlinarith only [hinterp, hκ_lo]
      exact le_of_mul_le_mul_left (by nlinarith only [hlin, hquad, hF]) (by linarith only [hκ])

private lemma rs_linfty_regime_A {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hκ : F ^ 2 / |β| ≤ 1 / 40) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
  by_cases hA1 : β * α_RS ≤ 0 ∨ |α_RS| ≤ |β| / 4
  · exact rs_linfty_regime_A1 hβ hF hM_pos hκ hA1 hψ hbound hpt
  · push Not at hA1
    by_cases hμ : 2 * α_RS / β < 4
    · exact rs_linfty_regime_A2 hβ hF hM_pos hκ hA1.1 hA1.2 hμ hψ hbound hpt
    · exact rs_linfty_regime_A3 hβ hF hM_pos hκ hA1.1 (le_of_not_gt hμ) hψ hbound hpt

/-! ### 4. Regime B: $\kappa = F^2 / |\beta| > 1/40$ -/

private lemma outside_Icc_tail_sum_le {β α_RS F M_sup c : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    (hdiff : ∀ k : ℕ,
      c * ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤ ((N + 1 + k : ℕ) : ℝ) ^ 2 - 2 * α_RS / β)
    {ψ : ℝ → ℂ} (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup) :
    (∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ ((N + 1 + k : ℕ) : ℤ)‖) +
      (∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ (-((N + 1 + k : ℕ) : ℤ))‖) ≤
      4 * (F ^ 2 / |β|) * M_sup / (c * (N : ℝ)) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set C : ℝ := 2 * (F ^ 2 / |β|) * M_sup / c
  have hC_nn : 0 ≤ C := by positivity
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have htail_pt : ∀ k : ℕ,
      ‖fourierCoeffOnPeriodic ψ ((N + 1 + k : ℕ) : ℤ)‖ ≤ C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ∧
      ‖fourierCoeffOnPeriodic ψ (-((N + 1 + k : ℕ) : ℤ))‖ ≤
        C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_sq : 0 < ((N + 1 + k : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hk_pos
    have hk_diff := hdiff k
    have habs : c * ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
        |2 * α_RS / β - ((N + 1 + k : ℕ) : ℝ) ^ 2| := by
      rw [abs_sub_comm, abs_of_pos (by nlinarith only [hk_diff, hk_sq, hc])]
      exact hk_diff
    have hμ_pos_ne : 2 * α_RS / β ≠ (((N + 1 + k : ℕ) : ℤ) : ℝ) ^ 2 := by
      intro h; rw [Int.cast_natCast] at h; nlinarith only [h, hk_diff, hk_sq, hc]
    have hμ_neg_ne : 2 * α_RS / β ≠ (((-((N + 1 + k : ℕ) : ℤ) : ℤ) : ℝ) ^ 2) := by
      simpa only [Int.cast_neg, neg_sq] using hμ_pos_ne
    have hn_pos : ((N + 1 + k : ℕ) : ℤ) ≠ 0 := by omega
    have hn_neg : -((N + 1 + k : ℕ) : ℤ) ≠ 0 := neg_ne_zero.mpr hn_pos
    have h1 := fourier_nonres_scaled_bound hβ hF hM_pos.le hψ hbound hn_pos hμ_pos_ne
    have h2 := fourier_nonres_scaled_bound hβ hF hM_pos.le hψ hbound hn_neg hμ_neg_ne
    simp only [Int.cast_natCast, Int.cast_neg, neg_sq] at h1 h2
    have hinv : 1 / |2 * α_RS / β - ((N + 1 + k : ℕ) : ℝ) ^ 2| ≤
        c⁻¹ * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by nlinarith only [habs, hk_sq, hc])]
      calc
        (1 : ℝ) = c⁻¹ * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ * (c * ((N + 1 + k : ℕ) : ℝ) ^ 2) := by
          field_simp [hc.ne', hk_sq.ne']
        _ ≤ c⁻¹ * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ *
            |2 * α_RS / β - ((N + 1 + k : ℕ) : ℝ) ^ 2| :=
          mul_le_mul_of_nonneg_left habs (by positivity)
    have hmul : (2 * (F ^ 2 / |β|) * M_sup) * (c⁻¹ * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) =
        C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by dsimp only [C]; ring
    exact ⟨h1.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq hmul),
      h2.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq hmul)⟩
  have hsingle : ∀ (f : ℕ → ℤ), Function.Injective f →
      (∀ k : ℕ, ‖fourierCoeffOnPeriodic ψ (f k)‖ ≤ C * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) →
      ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ (f k)‖ ≤ C * (1 / (N : ℝ)) := fun f hf hbd ↦
    ((hsumm.comp_injective hf).tsum_le_tsum hbd ((summable_inv_nat_sq_tail N).mul_left C)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (tsum_inv_nat_sq_tail_le N hN) hC_nn)
  have ht1 := hsingle _ (fun a b (hab : ((N + 1 + a : ℕ) : ℤ) =
    ((N + 1 + b : ℕ) : ℤ)) ↦ by omega) fun k ↦ (htail_pt k).1
  have ht2 := hsingle _ (fun a b (hab : -((N + 1 + a : ℕ) : ℤ) =
    -((N + 1 + b : ℕ) : ℤ)) ↦ by omega) fun k ↦ (htail_pt k).2
  have heq : 2 * (C * (1 / (N : ℝ))) = 4 * (F ^ 2 / |β|) * M_sup / (c * (N : ℝ)) := by
    dsimp only [C]; field_simp [hc.ne', hN_pos.ne']; ring
  linarith only [ht1, ht2, heq]

private lemma rs_linfty_regime_B1 {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hκ : 1 / 40 < F ^ 2 / |β|) (hopp : β * α_RS ≤ 0) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
  set κ : ℝ := F ^ 2 / |β|
  set N₁ : ℕ := max 1 (Nat.ceil (16 * κ))
  have hN₁_ge1 : 1 ≤ N₁ := le_max_left _ _
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁_lo : 16 * κ ≤ (N₁ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hN₁_hi : (N₁ : ℝ) < 16 * κ + 1 := by
    have hthis : 1 ≤ Nat.ceil (16 * κ) := Nat.one_le_ceil_iff.mpr (by linarith only [hκ])
    rw [show N₁ = Nat.ceil (16 * κ) from max_eq_right hthis]
    exact Nat.ceil_lt_add_one (by positivity)
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hsplit := hpt.trans (tsum_int_outside_Icc_le hsumm N₁)
  have hhead := Icc_mode_sum_le hF hψ N₁
  have hμ_le : 2 * α_RS / β ≤ 0 := mu_nonpos_of_mul_nonpos hβ hopp
  have htail_sum := outside_Icc_tail_sum_le hβ hF hM_pos one_pos hN₁_ge1
    (fun _ ↦ by rw [one_mul]; linarith only [hμ_le]) hψ hbound
  have htail_le : 4 * κ * M_sup / (1 * (N₁ : ℝ)) ≤ (1 / 4) * M_sup := by
    rw [one_mul, div_le_iff₀ hN₁_pos]
    nlinarith only [hN₁_lo, hM_pos]
  have hM_le : (3 / 4) * M_sup ≤ Real.sqrt (2 * (N₁ : ℝ) + 1) * F := by
    linarith only [hsplit, hhead, htail_sum, htail_le]
  have hsq : 16 * (2 * (N₁ : ℝ) + 1) ≤ (3 * (1 + 216 * κ)) ^ 2 := by nlinarith only [hN₁_hi, hκ]
  have hsqrt : (4 / 3) * Real.sqrt (2 * (N₁ : ℝ) + 1) ≤ 1 + 216 * κ := by
    have hle : Real.sqrt (16 * (2 * (N₁ : ℝ) + 1)) ≤ 3 * (1 + 216 * κ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hκ], hsq⟩
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 16 = 4 from by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hle
    linarith only [hle]
  calc
    M_sup ≤ (4 / 3) * Real.sqrt (2 * (N₁ : ℝ) + 1) * F := by linarith only [hM_le]
    _ ≤ (1 + 216 * κ) * F := mul_le_mul_of_nonneg_right hsqrt hF.le
    _ = F * (1 + 216 * κ) := mul_comm _ _

private lemma rs_linfty_regime_B2 {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hκ : 1 / 40 < F ^ 2 / |β|) {m_cut : ℕ}
    (hm_eq : m_cut = Nat.ceil ((60 * (F ^ 2 / |β|)) ^ 2)) (hm_ge3 : 3 ≤ m_cut)
    (hμ_lt : 2 * α_RS / β < (m_cut : ℝ) ^ 2) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
  set κ : ℝ := F ^ 2 / |β|
  have hκ_pos : 0 < κ := by positivity
  have hm_r : (3 : ℝ) ≤ (m_cut : ℝ) := by exact_mod_cast hm_ge3
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  set N₀ : ℕ := Nat.ceil (2 * (m_cut : ℝ) / Real.sqrt 3)
  have hN₀_lo : 2 * (m_cut : ℝ) / Real.sqrt 3 ≤ (N₀ : ℝ) := Nat.le_ceil _
  have hN₀_ge_mcut : (m_cut : ℝ) ≤ (N₀ : ℝ) := by
    have h1 : (m_cut : ℝ) ≤ 2 * (m_cut : ℝ) / Real.sqrt 3 := by
      rw [le_div_iff₀ hsqrt3_pos]; nlinarith only [hsqrt3_lt2, hm_r]
    exact h1.trans hN₀_lo
  have hN₀_ge1 : 1 ≤ N₀ := by
    exact_mod_cast (by linarith only [hm_r, hN₀_ge_mcut] : (1 : ℝ) ≤ (N₀ : ℝ))
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_sq_lo : (60 * κ) ^ 2 ≤ (m_cut : ℝ) := hm_eq ▸ Nat.le_ceil _
  have hN₀_kappa : 32 * κ ≤ (N₀ : ℝ) := by
    have h1 : 32 * κ ≤ (60 * κ) ^ 2 := by nlinarith only [hκ]
    linarith only [h1, hm_sq_lo, hN₀_ge_mcut]
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hsplit := hpt.trans (tsum_int_outside_Icc_le hsumm N₀)
  have hhead := Icc_mode_sum_le hF hψ N₀
  have htail_sum := outside_Icc_tail_sum_le hβ hF hM_pos (by norm_num : (0 : ℝ) < 1 / 4) hN₀_ge1
    (fun k ↦ by
      have hk_gt_m : 2 * (m_cut : ℝ) / Real.sqrt 3 < ((N₀ + 1 + k : ℕ) : ℝ) :=
        hN₀_lo.trans_lt (by push_cast; linarith)
      have h1 : 2 * (m_cut : ℝ) < ((N₀ + 1 + k : ℕ) : ℝ) * Real.sqrt 3 :=
        (div_lt_iff₀ hsqrt3_pos).mp hk_gt_m
      have h2 : (2 * (m_cut : ℝ)) ^ 2 < (((N₀ + 1 + k : ℕ) : ℝ) * Real.sqrt 3) ^ 2 :=
        pow_lt_pow_left₀ h1 (by positivity) (by decide)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h2
      have hk_sq_m : (4 / 3) * (m_cut : ℝ) ^ 2 < ((N₀ + 1 + k : ℕ) : ℝ) ^ 2 := by linarith only [h2]
      linarith only [hk_sq_m, hμ_lt]) hψ hbound
  have htail_le : 4 * κ * M_sup / ((1 / 4) * (N₀ : ℝ)) ≤ (1 / 2) * M_sup := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hN₀_kappa, hM_pos]
  have hM_le : (1 / 2) * M_sup ≤ Real.sqrt (2 * (N₀ : ℝ) + 1) * F := by
    linarith only [hsplit, hhead, htail_sum, htail_le]
  have hsq : 4 * (2 * (N₀ : ℝ) + 1) ≤ (1 + 216 * κ) ^ 2 := by
    by_cases hm3 : m_cut = 3
    · have hN₀_le4 : N₀ ≤ 4 := by
        rw [Nat.ceil_le, hm3, div_le_iff₀ hsqrt3_pos]
        have h1 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
        push_cast; linarith only [h1]
      have hN₀_r : (N₀ : ℝ) ≤ 4 := by exact_mod_cast hN₀_le4
      nlinarith only [hN₀_r, hκ]
    · have hm_ge4 : 4 ≤ m_cut := by omega
      have h3_lt : 3 < (60 * κ) ^ 2 := by
        by_contra hle; push Not at hle
        have hle' : (60 * κ) ^ 2 ≤ ((3 : ℕ) : ℝ) := by norm_num; exact hle
        have hceil := Nat.ceil_le.mpr hle'
        rw [← hm_eq] at hceil
        omega
      have hκ_sq : 1 / 1200 < κ ^ 2 := by linarith only [h3_lt]
      have hκ_35 : 1 / 35 < κ := by nlinarith only [hκ_sq, hκ_pos]
      have hsqrt3_lo : 17 / 10 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hm_hi : (m_cut : ℝ) < (60 * κ) ^ 2 + 1 := by
        rw [hm_eq]; exact Nat.ceil_lt_add_one (by positivity)
      have hN₀_hi : (N₀ : ℝ) < 2 * (m_cut : ℝ) / Real.sqrt 3 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmul : 2 * (m_cut : ℝ) / Real.sqrt 3 < 2 * ((60 * κ) ^ 2 + 1) / (17 / 10) := by
        rw [div_lt_div_iff₀ hsqrt3_pos (by norm_num)]
        nlinarith only [hm_hi, hsqrt3_lo, hκ_pos]
      have hN₀_17 : 17 * (N₀ : ℝ) < 72000 * κ ^ 2 + 37 := by linarith only [hN₀_hi, hmul]
      nlinarith only [hN₀_17, hκ_sq, hκ_35]
  have hsqrt : 2 * Real.sqrt (2 * (N₀ : ℝ) + 1) ≤ 1 + 216 * κ := by
    have hle : Real.sqrt (4 * (2 * (N₀ : ℝ) + 1)) ≤ 1 + 216 * κ :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hκ], hsq⟩
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 from by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hle
    linarith only [hle]
  calc
    M_sup ≤ 2 * Real.sqrt (2 * (N₀ : ℝ) + 1) * F := by linarith only [hM_le]
    _ ≤ (1 + 216 * κ) * F := mul_le_mul_of_nonneg_right hsqrt hF.le
    _ = F * (1 + 216 * κ) := mul_comm _ _

private lemma rs_linfty_regime_B3 {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hκ : 1 / 40 < F ^ 2 / |β|) {m_cut : ℕ}
    (hm_eq : m_cut = Nat.ceil ((60 * (F ^ 2 / |β|)) ^ 2)) (hm_ge3 : 3 ≤ m_cut)
    (hμ_ge : (m_cut : ℝ) ^ 2 ≤ 2 * α_RS / β) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
  set κ : ℝ := F ^ 2 / |β|
  have hm_r : (3 : ℝ) ≤ (m_cut : ℝ) := by exact_mod_cast hm_ge3
  have hμ_ge4 : 4 ≤ 2 * α_RS / β := by nlinarith only [hm_r, hμ_ge]
  set m : ℕ := Nat.floor (Real.sqrt (2 * α_RS / β))
  set n₀ : ℤ := if 2 * α_RS / β ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 then (m : ℤ) else (m + 1 : ℤ)
  obtain ⟨_, hn₀_ge2, htail_m⟩ := nonres_tail_le_of_large_mu hβ hF hM_pos hμ_ge4 hψ hbound
  have hn₀_ne : n₀ ≠ 0 := by omega
  have hm_ge_mcut : m_cut ≤ m := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hμ_ge)
  have hsqrtm_ge : 60 * κ ≤ Real.sqrt (m : ℝ) := by
    have hm_ge_sq : (60 * κ) ^ 2 ≤ (m : ℝ) :=
      (hm_eq ▸ Nat.le_ceil _).trans (Nat.cast_le.mpr hm_ge_mcut)
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hm_ge_sq)
  have htail : ∑' n : ℤ,
      (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖) ≤
      (1 / 2) * M_sup := by
    have hcoeff : (30 / Real.sqrt (m : ℝ)) * κ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hκ, hsqrtm_ge])]
      linarith only [hsqrtm_ge]
    exact htail_m.trans (mul_le_mul_of_nonneg_right hcoeff hM_pos.le)
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hsplit := hpt.trans_eq (tsum_compl_three_add hsumm hn₀_ne)
  have hsqrt3_lt2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hthree_2F : ‖fourierCoeffOnPeriodic ψ 0‖ +
      (‖fourierCoeffOnPeriodic ψ n₀‖ + ‖fourierCoeffOnPeriodic ψ (-n₀)‖) ≤ 2 * F :=
    (three_mode_sum_le hF hψ hn₀_ne).trans (mul_le_mul_of_nonneg_right hsqrt3_lt2 hF.le)
  have hM_le4F : M_sup ≤ 4 * F := by linarith only [hsplit, hthree_2F, htail]
  exact hM_le4F.trans (by nlinarith only [hF, hκ])

private lemma rs_linfty_regime_B {β α_RS F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_pos : 0 < M_sup) (hκ : 1 / 40 < F ^ 2 / |β|) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
  set κ : ℝ := F ^ 2 / |β|
  set m_cut : ℕ := max 2 (Nat.ceil ((60 * κ) ^ 2))
  have hm_ceil_ge3 : 3 ≤ Nat.ceil ((60 * κ) ^ 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.add_one_le_ceil_iff]
    push_cast
    nlinarith only [hκ]
  have hm_eq : m_cut = Nat.ceil ((60 * κ) ^ 2) := max_eq_right (by omega)
  have hm_ge3 : 3 ≤ m_cut := by omega
  by_cases hopp : β * α_RS ≤ 0
  · exact rs_linfty_regime_B1 hβ hF hM_pos hκ hopp hψ hbound hpt
  · by_cases hμ_lt : 2 * α_RS / β < (m_cut : ℝ) ^ 2
    · exact rs_linfty_regime_B2 hβ hF hM_pos hκ hm_eq hm_ge3 hμ_lt hψ hbound hpt
    · exact rs_linfty_regime_B3 hβ hF hM_pos hκ hm_eq hm_ge3 (le_of_not_gt hμ_lt) hψ hbound hpt

/-! ### 5. Unconditional Mandel–Reichel Bound and Proposition `prop:2219` -/

/-- Unconditional Mandel–Reichel (2017) uniform $L^\infty$ a priori bound for steady-state
solutions to the ring-shaped LLE ($\sigma = 0$, $\beta \ne 0$, $F > 0$):
$\|\psi(\theta)\| \le F + \frac{24\pi^2}{|\beta|} F^3$ for all $\theta \in \mathbb{R}$. -/
theorem rs_linfty_bound_mandel_reichel {β α_RS F : ℝ} (hβ : β ≠ 0) (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (θ : ℝ) :
    ‖ψ θ‖ ≤ F + 24 * Real.pi ^ 2 / |β| * F ^ 3 := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hcont_norm : Continuous (fun ζ : ℝ ↦ ‖ψ ζ‖) := continuous_norm.comp hψ.2.1.continuous
  obtain ⟨θ_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩ : (Set.Icc (-Real.pi) Real.pi).Nonempty)
    hcont_norm.continuousOn
  set M_sup : ℝ := ‖ψ θ_max‖
  have hbound : ∀ ζ : ℝ, ‖ψ ζ‖ ≤ M_sup := fun ζ ↦ by
    obtain ⟨ζ₀, hζ₀, hsh⟩ := periodic_shift_Icc hψ.1 ζ
    rw [hsh]; exact hmax hζ₀
  have hM_pos : 0 < M_sup := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
    have he0 : energyNormSq ψ = 0 := by
      rw [energyNormSq_def]
      refine le_antisymm ?_ (by rw [← energyNormSq_def]; exact energyNormSq_nonneg ψ)
      have hz : (∫ ζ in (-Real.pi)..Real.pi, ‖ψ ζ‖ ^ 2) ≤
          ∫ _ in (-Real.pi)..Real.pi, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((hcont_norm.pow 2).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun ζ _ ↦ ?_
        have hnz : ‖ψ ζ‖ = 0 := le_antisymm ((hbound ζ).trans_eq h0.symm) (norm_nonneg _)
        simp [hnz]
      simpa only [intervalIntegral.integral_zero] using hz
    exact (steady_state_nonzero_energy hF hψ).ne' he0
  have hpt : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖ :=
    norm_le_tsum_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two) θ_max
  have hM_kappa : M_sup ≤ F * (1 + 216 * (F ^ 2 / |β|)) := by
    by_cases hκ : F ^ 2 / |β| ≤ 1 / 40
    · exact rs_linfty_regime_A hβ hF hM_pos hκ hψ hbound hpt
    · exact rs_linfty_regime_B hβ hF hM_pos (lt_of_not_ge hκ) hψ hbound hpt
  have hpi2 : (216 : ℝ) ≤ 24 * Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hfinal : F * (1 + 216 * (F ^ 2 / |β|)) ≤ F + 24 * Real.pi ^ 2 / |β| * F ^ 3 := by
    have hcoeff : 216 / |β| * F ^ 3 ≤ 24 * Real.pi ^ 2 / |β| * F ^ 3 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpi2 hβ_pos.le) (by positivity)
    have hid : F * (1 + 216 * (F ^ 2 / |β|)) = F + 216 / |β| * F ^ 3 := by ring
    linarith only [hid, hcoeff]
  exact (hbound θ).trans (hM_kappa.trans hfinal)

/-- Proposition `prop:2219` (pointwise form): unconditionally under standard Lean axioms, every
steady-state solution $\psi$ to the FP-LLE ($\beta \ne 0$, $F > 0$, $\sigma \in \mathbb{R}$)
satisfies $\|\psi(\theta)\| \le F + \frac{24\pi^2}{|\beta|} F^3$ for all $\theta \in \mathbb{R}$.
-/
theorem steady_state_linfty_bound {β α σ F : ℝ} (hβ : β ≠ 0) (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α σ F ψ) (θ : ℝ) :
    ‖ψ θ‖ ≤ F + 24 * Real.pi ^ 2 / |β| * F ^ 3 :=
  rs_linfty_bound_mandel_reichel hβ hF hψ.to_rs_lle θ

/-- Proposition `prop:2219` (supremum form over $\mathbb{R}$): unconditionally under standard Lean
axioms, every steady-state solution $\psi$ to the FP-LLE ($\beta \ne 0$, $F > 0$,
$\sigma \in \mathbb{R}$) satisfies
$\sup_{\theta \in \mathbb{R}} \|\psi(\theta)\| \le F + \frac{24\pi^2}{|\beta|} F^3$. -/
theorem steady_state_linfty_sSup_bound {β α σ F : ℝ} (hβ : β ≠ 0) (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α σ F ψ) :
    sSup (Set.range (fun θ : ℝ ↦ ‖ψ θ‖)) ≤ F + 24 * Real.pi ^ 2 / |β| * F ^ 3 :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun θ ↦ steady_state_linfty_bound hβ hF hψ θ)

/-- Proposition `prop:2219` (supremum form over $[-\pi, \pi]$): unconditionally under standard Lean
axioms, every steady-state solution $\psi$ to the FP-LLE ($\beta \ne 0$, $F > 0$,
$\sigma \in \mathbb{R}$) satisfies
$\sup_{\theta \in [-\pi, \pi]} \|\psi(\theta)\| \le F + \frac{24\pi^2}{|\beta|} F^3$. -/
theorem steady_state_linfty_sSup_Icc_bound {β α σ F : ℝ} (hβ : β ≠ 0) (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α σ F ψ) :
    sSup {‖ψ θ‖ | θ ∈ Set.Icc (-Real.pi) Real.pi} ≤ F + 24 * Real.pi ^ 2 / |β| * F ^ 3 :=
  csSup_le ⟨‖ψ 0‖, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩
    fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ steady_state_linfty_bound hβ hF hψ θ

/-- Unconditional non-degenerate witness check for Proposition `prop:2219` at
$(\beta, \alpha, \sigma, F) = (-1/5, 12, 1, 2)$ with constant solution $\psi(\theta) = 2$. -/
example :
    ∃ ψ : ℝ → ℂ, IsSteadyStateLLE (-1 / 5 : ℝ) 12 1 2 ψ ∧ ψ 0 = (2 : ℂ) ∧
      sSup (Set.range (fun θ : ℝ ↦ ‖ψ θ‖)) ≤ 2 + 24 * Real.pi ^ 2 / |(-1 / 5 : ℝ)| * 2 ^ 3 := by
  have hψ : IsSteadyStateLLE (-1 / 5 : ℝ) 12 1 2 (fun _ ↦ (2 : ℂ)) := by
    refine ⟨fun _ ↦ rfl, contDiff_const, fun θ ↦ ?_⟩
    simp only [lleSpatialOperator_def, deriv_const', mul_zero, zero_sub, Complex.norm_ofNat,
      energyNormSq_def, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  exact ⟨fun _ ↦ (2 : ℂ), hψ, rfl,
    steady_state_linfty_sSup_bound (by norm_num) (by norm_num) hψ⟩

end Papers.arxiv_2502_02136
