module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2510_01211.OneSidedPricingMellin

import PaperLib.Analysis.SpecialFunctions.AnalyticIncompleteGamma
import Papers.arxiv_2510_01211.OneSidedSeries

/-!
# One-Sided Negative Tempered Stable Option Pricing: Series Expansions

Formalization of Section 6.2 (`sections/5_option_pricing_one_sided_ts.tex`, lines 83–177) of
Agazzotti and Aguilar (`arXiv:2510.01211v2`) under standard Lean axioms:
- **Proposition 6.2 & European call series** (`\label{prop:digital-series-one-sided-ts}`,
  `sections/5_option_pricing_one_sided_ts.tex`, compiled Section 6.2, lines 88, 170, 176):
  `tsMinusCoeff`, `tsMinusEURCoeff`, `tsMinus_mbCharVec`, pole admissibility, `HasSum`/`tsum`
  series for `CN`/`AN`/`EUR`, `tsMinus_upperIncompleteGamma_eq_gamma_sub_tsum`, and
  `tsMinus_joint_domain_witness`.
- **Formalization notes**: line 86 (`tsMinusCoeff_source_domain_degenerate`),
  line 160 (`tsMinusCoeff_residue_source_typo_ne`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ProbabilityTheory Real Topology

/-! ### Part 3: Series expansion (Proposition 6.2 and compiled Section 6.2) -/

/-- Series expansion coefficient $c_n^-(x_1; x_2) = x_2^{\beta n}
\Gamma_{\mathrm{inc}}(-n\beta, x_1 x_2)$ (compiled Section 6.2,
`sections/5_option_pricing_one_sided_ts.tex`, line 88). -/
def tsMinusCoeff (β x₁ x₂ : ℝ) (n : ℕ) : ℝ :=
  x₂ ^ (β * (n : ℝ)) * Real.upperIncompleteGamma (-β * (n : ℝ)) (x₁ * x₂)

theorem tsMinusCoeff_def (β x₁ x₂ : ℝ) (n : ℕ) :
    tsMinusCoeff β x₁ x₂ n =
      x₂ ^ (β * (n : ℝ)) * Real.upperIncompleteGamma (-β * (n : ℝ)) (x₁ * x₂) := by
  delta tsMinusCoeff; rfl

/-- Positivity of $c_n^-(x_1; x_2)$ on the valid domain $(x_1, x_2) \in (0, \infty)^2$
(in particular at $x_1 = k > 0$ in Proposition 6.2). -/
theorem tsMinusCoeff_pos {β x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (n : ℕ) :
    0 < tsMinusCoeff β x₁ x₂ n := by
  rw [tsMinusCoeff_def]
  exact mul_pos (Real.rpow_pos_of_pos hx₂ _)
    (Real.upperIncompleteGamma_pos_of_pos_right (mul_pos hx₁ hx₂))

/-- Integral identity for `tsMinusCoeff` on $(0, \infty)^2$:
$c_n^-(x_1; x_2) = \int_{x_1}^\infty e^{-x_2 y} y^{-n\beta - 1}\,\mathrm{d}y$. -/
theorem tsMinusCoeff_integral_eq {β x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (n : ℕ) :
    tsMinusCoeff β x₁ x₂ n =
      ∫ y in Set.Ioi x₁, y ^ (-β * (n : ℝ) - 1) * Real.exp (-(x₂ * y)) := by
  rw [Real.integral_Ioi_rpow_mul_exp_neg_mul (-β * (n : ℝ)) hx₂ hx₁.le, tsMinusCoeff_def,
    show -(-β * (n : ℝ)) = β * (n : ℝ) by ring, mul_comm x₂ x₁]

/-- Discrepancy witness for line 86 of `sections/5_option_pricing_one_sided_ts.tex`:
on the source-printed domain $(x_1, x_2) \in (-\infty, 0) \times (0, \infty)$, $x_1 x_2 < 0$, so
for $-n\beta \le 0$ the real upper incomplete Gamma integral diverges at $0$ and its Bochner
integral value vanishes. -/
theorem tsMinusCoeff_source_domain_degenerate {β x₁ x₂ : ℝ} (hβ : 0 ≤ β) (hx₁ : x₁ < 0)
    (hx₂ : 0 < x₂) (n : ℕ) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-β * (n : ℝ) - 1) * Real.exp (-t)) (Set.Ioi 0) ∧
      tsMinusCoeff β x₁ x₂ n = 0 := by
  have hle : -β * (n : ℝ) ≤ 0 := by linarith [mul_nonneg hβ (Nat.cast_nonneg n)]
  refine ⟨Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero hle, ?_⟩
  rw [tsMinusCoeff_def,
    Real.upperIncompleteGamma_eq_zero_of_nonpos hle (mul_neg_of_neg_of_pos hx₁ hx₂).le, mul_zero]

/-- European call series coefficient
$c_{\mathrm{EUR}, n}^-(k; \lambda) = e^k c_n^-(k; \lambda + 1) - c_n^-(k; \lambda)$
(compiled Section 6.2, `sections/5_option_pricing_one_sided_ts.tex`, line 176). -/
def tsMinusEURCoeff (β k lam : ℝ) (n : ℕ) : ℝ :=
  Real.exp k * tsMinusCoeff β k (lam + 1) n - tsMinusCoeff β k lam n

theorem tsMinusEURCoeff_def (β k lam : ℝ) (n : ℕ) :
    tsMinusEURCoeff β k lam n =
      Real.exp k * tsMinusCoeff β k (lam + 1) n - tsMinusCoeff β k lam n := by
  delta tsMinusEURCoeff; rfl

/-- Characteristic vector $\bm{\Delta} = (-\beta^{-1}, 1)$ for Proposition 6.1's Mellin–Barnes
integrals (line 110 of `sections/5_option_pricing_one_sided_ts.tex`). -/
theorem tsMinus_mbCharVec (β : ℝ) :
    mbCharVec (n := 2) le_rfl le_rfl !![-β⁻¹, 0; -1, 1; 0, 1] !![-1, 0; 0, 1] = ![-β⁻¹, 1] := by
  ext i; fin_cases i <;> simp [mbCharVec_def, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]

/-- Admissibility of the two pole families
$(\mathrm{P}1)_{\mathrm{TS}_-} = (n_1\beta, -n_2 + n_1\beta)$ and
$(\mathrm{P}2)_{\mathrm{TS}_-} = (n_1\beta, 0)$ (lines 135–139) in `mbAdmissibleHalfSpace` when
$c_0 < 0 < c_1$ and $0 < \beta < 1$. -/
theorem tsMinus_poles_mem_mbAdmissibleHalfSpace {β : ℝ} {c : Fin 2 → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc0 : c 0 < 0) (hc1 : 0 < c 1) (n₁ n₂ : ℕ) :
    ![(n₁ : ℂ) * (β : ℂ), -(n₂ : ℂ) + (n₁ : ℂ) * (β : ℂ)] ∈
        mbAdmissibleHalfSpace ![-β⁻¹, 1] c ∧
      ![(n₁ : ℂ) * (β : ℂ), 0] ∈ mbAdmissibleHalfSpace ![-β⁻¹, 1] c := by
  have hc_pos : 0 < -(β⁻¹ * c 0) + c 1 :=
    add_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hβ0) hc0)) hc1
  simp only [mem_mbAdmissibleHalfSpace_iff, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_one, one_mul]
  constructor
  · rw [show ((-((β : ℂ)⁻¹) * ((n₁ : ℂ) * (β : ℂ)) + (-(n₂ : ℂ) + (n₁ : ℂ) * (β : ℂ))).re) =
        -(n₁ : ℝ) * (1 - β) - (n₂ : ℝ) from by
      simp [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; field_simp [hβ0.ne']; ring]
    nlinarith [mul_nonneg (Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁) (sub_pos.mpr hβ1).le,
      (Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂)]
  · rw [show ((-((β : ℂ)⁻¹) * ((n₁ : ℂ) * (β : ℂ)) + 0).re) = -(n₁ : ℝ) from by
      simp [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; field_simp [hβ0.ne']]
    linarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]

private lemma summable_norm_tsPlusDensity_series {a β k : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hk : 0 < k) :
    Summable fun m : ℕ ↦
      ‖(-a) ^ (m + 1) * k ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1) /
        (((m + 1).factorial : ℝ) * Real.Gamma (-(((m + 1 : ℕ) : ℝ) * β)))‖ := by
  have hGn : Real.Gamma (-β) < 0 := by
    have hpos : 0 < Real.Gamma (-β + 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [Real.Gamma_add_one (neg_ne_zero.mpr hβ0.ne')] at hpos; nlinarith
  have hs_half := (hasSum_tsPlusDensity_series
    (neg_pos.mpr (div_neg_of_pos_of_neg ha hGn)) hβ0 hβ1 one_pos (half_pos hk)).summable
  rw [show tsOneSidedScale (-(a / Real.Gamma (-β))) β = a from by
    rw [tsOneSidedScale_def]; field_simp [hGn.ne]] at hs_half
  have hlim := hs_half.tendsto_atTop_zero.norm; rw [norm_zero] at hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds one_pos))
  refine Summable.of_norm_bounded_eventually_nat
    (((summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ0))).comp_injective
      Nat.succ_injective).mul_left (2⁻¹ : ℝ)) ?_
  filter_upwards [eventually_ge_atTop N₀] with m hm
  have hk_pow : k ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1) =
      2⁻¹ * ((2 : ℝ) ^ (-β)) ^ (m + 1) * (k / 2) ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1) := by
    conv_lhs =>
      rw [show k = 2 * (k / 2) by ring, Real.mul_rpow two_pos.le (half_pos hk).le]
      arg 1; rw [show -(((m + 1 : ℕ) : ℝ) * β) - 1 = -1 + (-β) * ((m + 1 : ℕ) : ℝ) by ring,
        Real.rpow_add two_pos, Real.rpow_neg_one, Real.rpow_mul two_pos.le, Real.rpow_natCast]
  rw [norm_norm, hk_pow, show (-a) ^ (m + 1) * (2⁻¹ * ((2 : ℝ) ^ (-β)) ^ (m + 1) *
        (k / 2) ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1)) /
        (((m + 1).factorial : ℝ) * Real.Gamma (-(((m + 1 : ℕ) : ℝ) * β))) =
      2⁻¹ * ((2 : ℝ) ^ (-β)) ^ (m + 1) * ((-a) ^ (m + 1) * (k / 2) ^ (-(((m + 1 : ℕ) : ℝ) * β)
        - 1) / (((m + 1).factorial : ℝ) * Real.Gamma (-(((m + 1 : ℕ) : ℝ) * β)))) by ring,
    norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hN₀ m hm).le

private lemma hasSum_integral_Ioi_exp_neg_mul_tsPlusDensity {α β lam q' k : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hlam' : 0 < lam + q')
    (hk : 0 < k) :
    let a := tsOneSidedScale α β
    let γ := tsMinusGammaParam α β lam
    HasSum (fun n : ℕ ↦ Real.exp γ *
        ((-1 : ℝ) ^ n * a ^ n / ((n.factorial : ℝ) * Real.Gamma (-((n : ℝ) * β))) *
          tsMinusCoeff β k (lam + q') n))
      (∫ y in Set.Ioi k, Real.exp (-(q' * y)) * tsPlusDensity α β lam y) := by
  intro a γ; have ha : 0 < a := tsOneSidedScale_pos hα hβ0 hβ1
  set lam' : ℝ := lam + q'; let μ : Measure ℝ := volume.restrict (Set.Ioi k)
  let c : ℕ → ℝ := fun m ↦
    (-a) ^ (m + 1) / (((m + 1).factorial : ℝ) * Real.Gamma (-(((m + 1 : ℕ) : ℝ) * β)))
  let F : ℕ → ℝ → ℝ := fun m y ↦
    Real.exp γ * c m * (y ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1) * Real.exp (-(lam' * y)))
  let bound : ℕ → ℝ → ℝ := fun m y ↦
    Real.exp γ * ‖c m * k ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1)‖ * Real.exp (-(lam' * y))
  have hle : ∀ m : ℕ, ∀ᵐ y ∂μ, ‖F m y‖ ≤ bound m y := fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : k < y)
    have hrpow : y ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1) ≤ k ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1) :=
      Real.rpow_le_rpow_of_nonpos hk hy.le
        (by linarith [mul_nonneg (Nat.cast_nonneg (m + 1) : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) hβ0.le])
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hk.trans hy).le _), abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hk.le _)]
    linarith [mul_le_mul_of_nonneg_left hrpow
      (by positivity : 0 ≤ Real.exp γ * |c m| * Real.exp (-(lam' * y)))]
  have hs_norm' : Summable fun m : ℕ ↦
      Real.exp γ * ‖c m * k ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1)‖ :=
    ((summable_norm_tsPlusDensity_series ha hβ0 hβ1 hk).mul_left (Real.exp γ)).congr fun m ↦ by
      dsimp only [c]; congr 1; ring_nf
  have hint_bound : Integrable (fun y ↦ ∑' m : ℕ, bound m y) μ := by
    simp_rw [show ∀ y, (∑' m : ℕ, bound m y) =
      (∑' m : ℕ, Real.exp γ * ‖c m * k ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1)‖) *
        Real.exp (-(lam' * y)) from fun y ↦ tsum_mul_right]
    exact (by simpa [IntegrableOn, μ, neg_mul] using
      integrableOn_exp_mul_Ioi (a := -lam') (neg_lt_zero.mpr hlam') k :
      Integrable (fun y : ℝ ↦ Real.exp (-(lam' * y))) μ).const_mul _
  have hsum_f : ∀ᵐ y ∂μ,
      HasSum (fun m : ℕ ↦ F m y) (Real.exp (-(q' * y)) * tsPlusDensity α β lam y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : k < y)
    have hhs := (hasSum_tsPlusDensity_series hα hβ0 hβ1 hlam (hk.trans hy)).mul_left
      (Real.exp (γ - lam' * y))
    rw [show (fun m : ℕ ↦ Real.exp (γ - lam' * y) *
          ((-a) ^ (m + 1) * y ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1) /
            (((m + 1).factorial : ℝ) * Real.Gamma (-(((m + 1 : ℕ) : ℝ) * β))))) =
        fun m ↦ F m y from funext fun m ↦ by
          dsimp only [F, c]; rw [sub_eq_add_neg, Real.exp_add]; ring,
      show Real.exp (γ - lam' * y) *
          (Real.exp (lam * y - a * lam ^ β) * tsPlusDensity α β lam y) =
        Real.exp (-(q' * y)) * tsPlusDensity α β lam y from by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; simp only [γ, a, lam', tsMinusGammaParam_def]
          ring] at hhs
    exact hhs
  have hint_sum := hasSum_integral_of_dominated_convergence bound
    (fun m ↦ (by fun_prop : Measurable (F m)).aestronglyMeasurable) hle
    (ae_of_all _ fun y ↦ hs_norm'.mul_right (Real.exp (-(lam' * y)))) hint_bound hsum_f
  have hterm : ∀ m : ℕ, (∫ y, F m y ∂μ) = Real.exp γ * ((-1 : ℝ) ^ (m + 1) * a ^ (m + 1) /
      (((m + 1).factorial : ℝ) * Real.Gamma (-(((m + 1 : ℕ) : ℝ) * β))) *
        tsMinusCoeff β k lam' (m + 1)) := fun m ↦ by
    dsimp only [F, c, μ]
    rw [integral_const_mul, show (∫ y in Set.Ioi k, y ^ (-(((m + 1 : ℕ) : ℝ) * β) - 1) *
        Real.exp (-(lam' * y))) = tsMinusCoeff β k lam' (m + 1) from by
      rw [tsMinusCoeff_integral_eq hk hlam' (m + 1)]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring_nf,
      show (-a) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * a ^ (m + 1) by rw [← mul_pow, neg_one_mul]]; ring
  simp_rw [hterm] at hint_sum; rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.range_one, Real.Gamma_zero] using hint_sum

/-- **Proposition 6.2**, cash-or-nothing `HasSum` form:
$e^{-r T} - C_{\mathrm{CN}}^- = e^{(\gamma - r) T} \sum_{n=0}^\infty
\frac{(-1)^n (a T)^n}{n!\,\Gamma(-n\beta)} c_n^-(k; \lambda)$ for $k > 0$. -/
theorem hasSum_tsMinusCNPrice_series {S₀ K r q α β lam T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T) :
    let a := tsOneSidedScale α β
    let γ := tsMinusGammaParam α β lam
    let k := logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T
    HasSum (fun n : ℕ ↦
        Real.exp ((γ - r) * T) *
          ((-1 : ℝ) ^ n * (a * T) ^ n / ((n.factorial : ℝ) * Real.Gamma (-((n : ℝ) * β))) *
            tsMinusCoeff β k lam n))
      (Real.exp (-r * T) - tsMinusCNPrice S₀ K r q α β lam T) := by
  intro a γ k
  have h1 := (hasSum_integral_Ioi_exp_neg_mul_tsPlusDensity (mul_pos hα hT) hβ0 hβ1 hlam
    (q' := 0) (by linarith) hk).mul_left (Real.exp (-r * T))
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero, tsOneSidedScale_mul_left,
    tsMinusGammaParam_mul_time] at h1
  have hcn := tsMinusCNPrice_eq_one_sub_integral_Ioi (r := r) (q := q) hS₀ hK hα hβ0.le hβ1 hlam hT
  rw [show Real.exp (-r * T) - tsMinusCNPrice S₀ K r q α β lam T =
      Real.exp (-r * T) * ∫ y in Set.Ioi k, tsPlusDensity (α * T) β lam y by
    dsimp only at hcn; linarith]
  refine h1.congr_fun fun n ↦ ?_
  rw [show Real.exp ((γ - r) * T) = Real.exp (-r * T) * Real.exp (T * γ) by
    rw [← Real.exp_add]; congr 1; ring, mul_comm T a]; ring

/-- **Proposition 6.2**, cash-or-nothing `tsum` form:
$C_{\mathrm{CN}}^- = e^{-r T}\left(1 - e^{\gamma T}\sum_{n=0}^\infty
\frac{(-1)^n (a T)^n}{n!\,\Gamma(-n\beta)} c_n^-(k; \lambda)\right)$ for $k > 0$. -/
theorem tsMinusCNPrice_eq_tsum {S₀ K r q α β lam T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T) :
    let a := tsOneSidedScale α β
    let γ := tsMinusGammaParam α β lam
    let k := logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T
    tsMinusCNPrice S₀ K r q α β lam T =
      Real.exp (-r * T) * (1 - Real.exp (γ * T) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * (a * T) ^ n /
          ((n.factorial : ℝ) * Real.Gamma (-((n : ℝ) * β))) *
          tsMinusCoeff β k lam n) := by
  intro a γ k
  have htsum := (hasSum_tsMinusCNPrice_series hS₀ hK hα hβ0 hβ1 hlam hT hk).tsum_eq
  rw [tsum_mul_left, show Real.exp ((γ - r) * T) = Real.exp (-r * T) * Real.exp (γ * T) by
    rw [← Real.exp_add]; congr 1; ring] at htsum; linarith

/-- **Proposition 6.2**, asset-or-nothing `HasSum` form:
$K e^{k - (r + \zeta) T} - C_{\mathrm{AN}}^- = K e^{k + (\gamma - r) T} \sum_{n=0}^\infty
\frac{(-1)^n (a T)^n}{n!\,\Gamma(-n\beta)} c_n^-(k; \lambda + 1)$ for $k > 0$. -/
theorem hasSum_tsMinusANPrice_series {S₀ K r q α β lam T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T) :
    let a := tsOneSidedScale α β
    let γ := tsMinusGammaParam α β lam
    let ζ := tsMinusCompensator α β lam
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n : ℕ ↦
        K * Real.exp (k + (γ - r) * T) *
          ((-1 : ℝ) ^ n * (a * T) ^ n / ((n.factorial : ℝ) * Real.Gamma (-((n : ℝ) * β))) *
            tsMinusCoeff β k (lam + 1) n))
      (K * Real.exp (k - (r + ζ) * T) - tsMinusANPrice S₀ K r q α β lam T) := by
  intro a γ ζ k
  have h1 := (hasSum_integral_Ioi_exp_neg_mul_tsPlusDensity (mul_pos hα hT) hβ0 hβ1 hlam
    (q' := 1) (by linarith) hk).mul_left (K * Real.exp (k - r * T))
  simp only [one_mul, tsOneSidedScale_mul_left, tsMinusGammaParam_mul_time] at h1
  have han := tsMinusANPrice_eq_sub_integral_Ioi (r := r) (q := q) hS₀ hK hα hβ0 hβ1 hlam hT
  rw [show K * Real.exp (k - (r + ζ) * T) - tsMinusANPrice S₀ K r q α β lam T =
      K * Real.exp (k - r * T) * ∫ y in Set.Ioi k, Real.exp (-y) * tsPlusDensity (α * T) β lam y
    by dsimp only at han; linarith]
  refine h1.congr_fun fun n ↦ ?_
  rw [show Real.exp (k + (γ - r) * T) = Real.exp (k - r * T) * Real.exp (T * γ) by
    rw [← Real.exp_add]; congr 1; ring, mul_comm T a]; ring

/-- **Proposition 6.2**, asset-or-nothing `tsum` form:
$C_{\mathrm{AN}}^- = K e^{k - r T}\left(e^{-\zeta T} - e^{\gamma T}\sum_{n=0}^\infty
\frac{(-1)^n (a T)^n}{n!\,\Gamma(-n\beta)} c_n^-(k; \lambda + 1)\right)$ for $k > 0$. -/
theorem tsMinusANPrice_eq_tsum {S₀ K r q α β lam T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T) :
    let a := tsOneSidedScale α β
    let γ := tsMinusGammaParam α β lam
    let ζ := tsMinusCompensator α β lam
    let k := logForwardMoneyness S₀ K r q ζ T
    tsMinusANPrice S₀ K r q α β lam T =
      K * Real.exp (k - r * T) * (Real.exp (-ζ * T) - Real.exp (γ * T) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * (a * T) ^ n /
          ((n.factorial : ℝ) * Real.Gamma (-((n : ℝ) * β))) *
          tsMinusCoeff β k (lam + 1) n) := by
  intro a γ ζ k
  have htsum := (hasSum_tsMinusANPrice_series hS₀ hK hα hβ0 hβ1 hlam hT hk).tsum_eq
  rw [tsum_mul_left, show Real.exp (k + (γ - r) * T) = Real.exp (k - r * T) * Real.exp (γ * T) by
      rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (k - (r + ζ) * T) = Real.exp (k - r * T) * Real.exp (-ζ * T) by
      rw [← Real.exp_add]; congr 1; ring] at htsum; linarith

/-- European call series `HasSum` form (compiled Section 6.2,
`sections/5_option_pricing_one_sided_ts.tex`, lines 170–176):
$(S_0 e^{-q T} - K e^{-r T}) - C_{\mathrm{EUR}}^- = K e^{(\gamma - r) T} \sum_{n=0}^\infty
\frac{(-1)^n (a T)^n}{n!\,\Gamma(-n\beta)} c_{\mathrm{EUR}, n}^-(k; \lambda)$ for $k > 0$. -/
theorem hasSum_tsMinusEURPrice_series {S₀ K r q α β lam T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T) :
    let a := tsOneSidedScale α β
    let γ := tsMinusGammaParam α β lam
    let k := logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T
    HasSum (fun n : ℕ ↦
        K * Real.exp ((γ - r) * T) *
          ((-1 : ℝ) ^ n * (a * T) ^ n / ((n.factorial : ℝ) * Real.Gamma (-((n : ℝ) * β))) *
            tsMinusEURCoeff β k lam n))
      ((S₀ * Real.exp (-q * T) - K * Real.exp (-r * T)) -
        tsMinusEURPrice S₀ K r q α β lam T) := by
  intro a γ k
  have hdiff := (hasSum_tsMinusANPrice_series hS₀ hK hα hβ0 hβ1 hlam hT hk).sub
    ((hasSum_tsMinusCNPrice_series hS₀ hK hα hβ0 hβ1 hlam hT hk).mul_left K)
  rw [show (K * Real.exp (k - (r + tsMinusCompensator α β lam) * T) -
        tsMinusANPrice S₀ K r q α β lam T) -
      K * (Real.exp (-r * T) - tsMinusCNPrice S₀ K r q α β lam T) =
      (S₀ * Real.exp (-q * T) - K * Real.exp (-r * T)) - tsMinusEURPrice S₀ K r q α β lam T by
    rw [tsMinusEURPrice_eq_tsMinusANPrice_sub hα hβ0 hβ1 hlam hT,
      mul_exp_logForwardMoneyness_sub_eq hS₀ hK]; ring] at hdiff
  refine hdiff.congr_fun fun n ↦ ?_; rw [tsMinusEURCoeff_def, Real.exp_add k _]; ring

/-- European call series `tsum` form (compiled Section 6.2,
`sections/5_option_pricing_one_sided_ts.tex`, lines 170–176):
$C_{\mathrm{EUR}}^- = S_0 e^{-q T} - K e^{-r T} - K e^{(\gamma - r) T} \sum_{n=0}^\infty
\frac{(-1)^n (a T)^n}{n!\,\Gamma(-n\beta)} c_{\mathrm{EUR}, n}^-(k; \lambda)$ for $k > 0$. -/
theorem tsMinusEURPrice_eq_tsum {S₀ K r q α β lam T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T) :
    let a := tsOneSidedScale α β
    let γ := tsMinusGammaParam α β lam
    let k := logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T
    tsMinusEURPrice S₀ K r q α β lam T =
      S₀ * Real.exp (-q * T) - K * Real.exp (-r * T) -
        K * Real.exp ((γ - r) * T) *
          ∑' n : ℕ, (-1 : ℝ) ^ n * (a * T) ^ n /
            ((n.factorial : ℝ) * Real.Gamma (-((n : ℝ) * β))) *
            tsMinusEURCoeff β k lam n := by
  intro a γ k
  have htsum := (hasSum_tsMinusEURPrice_series hS₀ hK hα hβ0 hβ1 hlam hT hk).tsum_eq
  rw [tsum_mul_left] at htsum; linarith

/-- Residue-series identification matching lines 142–163 of
`sections/5_option_pricing_one_sided_ts.tex`: whenever $n_1 \beta \notin \mathbb{N}$ and
$k, \lambda > 0$,
$\Gamma(-n_1\beta) - \sum_{n_2 = 0}^\infty \frac{(-1)^{n_2} (k\lambda)^{-n_1\beta + n_2}}
{n_2!\,(n_2 - n_1\beta)} = \Gamma_{\mathrm{inc}}(-n_1\beta, k\lambda)$. -/
theorem tsMinus_upperIncompleteGamma_eq_gamma_sub_tsum {β k lam : ℝ} {n₁ : ℕ}
    (hnonres : ∀ n₂ : ℕ, -(n₁ : ℝ) * β + (n₂ : ℝ) ≠ 0) (hk : 0 < k) (hlam : 0 < lam) :
    Real.Gamma (-(n₁ : ℝ) * β) -
        ∑' n₂ : ℕ, (-1 : ℝ) ^ n₂ * (k * lam) ^ (-(n₁ : ℝ) * β + (n₂ : ℝ)) /
          ((n₂.factorial : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ) * β)) =
      Real.upperIncompleteGamma (-(n₁ : ℝ) * β) (k * lam) := by
  have hkl : 0 < k * lam := mul_pos hk hlam
  have hcomp := Real.analyticLowerGamma_eq_gamma_sub_upperIncompleteGamma hnonres hkl
  rw [← (Real.hasSum_analyticLowerGamma (-(n₁ : ℝ) * β) hkl).tsum_eq,
    show (∑' n₂ : ℕ, (k * lam) ^ (-(n₁ : ℝ) * β) *
        ((-(k * lam)) ^ n₂ / ((n₂.factorial : ℝ) * (-(n₁ : ℝ) * β + (n₂ : ℝ))))) =
      ∑' n₂ : ℕ, (-1 : ℝ) ^ n₂ * (k * lam) ^ (-(n₁ : ℝ) * β + (n₂ : ℝ)) /
        ((n₂.factorial : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ) * β)) from tsum_congr fun n₂ ↦ by
      rw [show (-(k * lam)) ^ n₂ = (-1 : ℝ) ^ n₂ * (k * lam) ^ n₂ by rw [← mul_pow, neg_one_mul],
        Real.rpow_add hkl, Real.rpow_natCast, show (n₂ : ℝ) - (n₁ : ℝ) * β =
        -(n₁ : ℝ) * β + (n₂ : ℝ) by ring]; ring] at hcomp; linarith

/-- Counterexample refuting the spurious $\Gamma(-n_1 \beta)$ denominator factor printed inside
the inner $n_2$-sum on line 160 of `sections/5_option_pricing_one_sided_ts.tex`: at $n_1 = 1$,
$\beta = 1/2$, $k = 1$, $\lambda = 1$, dividing the $n_2$-series by $\Gamma(-1/2)$ disagrees
with $\Gamma_{\mathrm{inc}}(-1/2, 1)$. -/
theorem tsMinusCoeff_residue_source_typo_ne :
    Real.Gamma (-((1 : ℕ) : ℝ) * (1 / 2)) -
        ∑' n₂ : ℕ, (-1 : ℝ) ^ n₂ * ((1 : ℝ) * 1) ^ (-((1 : ℕ) : ℝ) * (1 / 2) + (n₂ : ℝ)) /
          ((n₂.factorial : ℝ) * Real.Gamma (-((1 : ℕ) : ℝ) * (1 / 2)) *
            ((n₂ : ℝ) - ((1 : ℕ) : ℝ) * (1 / 2))) ≠
      Real.upperIncompleteGamma (-((1 : ℕ) : ℝ) * (1 / 2)) ((1 : ℝ) * 1) := by
  have hnonres : ∀ n₂ : ℕ, -((1 : ℕ) : ℝ) * (1 / 2) + (n₂ : ℝ) ≠ 0 := fun n₂ h ↦ by
    have h2 : ((2 * n₂ : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast at h ⊢; linarith
    have hk := Nat.cast_injective h2; omega
  have htrue := tsMinus_upperIncompleteGamma_eq_gamma_sub_tsum (β := 1 / 2) (k := 1) (lam := 1)
    hnonres one_pos one_pos
  have hG : Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi := by
    have hrec := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hrec; linarith
  have hpi : 1 < Real.sqrt Real.pi := by rw [Real.lt_sqrt zero_le_one]; linarith [Real.two_le_pi]
  have hG_ne0 : Real.Gamma (-1 / 2) ≠ 0 := by linarith
  have hlow := (Real.hasSum_analyticLowerGamma (-1 / 2) one_pos).tsum_eq
  rw [show (∑' n₂ : ℕ, (-1 : ℝ) ^ n₂ * ((1 : ℝ) * 1) ^ (-((1 : ℕ) : ℝ) * (1 / 2) + (n₂ : ℝ)) /
        ((n₂.factorial : ℝ) * Real.Gamma (-((1 : ℕ) : ℝ) * (1 / 2)) *
          ((n₂ : ℝ) - ((1 : ℕ) : ℝ) * (1 / 2)))) =
      (Real.Gamma (-1 / 2))⁻¹ * Real.analyticLowerGamma (-1 / 2) 1 from by
    rw [← hlow, ← tsum_mul_left]; refine tsum_congr fun n₂ ↦ ?_
    simp only [Nat.cast_one, one_mul, Real.one_rpow]
    rw [show -(1 : ℝ) * (1 / 2) = (-1 / 2 : ℝ) by ring, show (n₂ : ℝ) - (1 / 2 : ℝ) =
      (-1 / 2 : ℝ) + (n₂ : ℝ) by ring, show (-1 : ℝ) ^ n₂ = (-(1 : ℝ)) ^ n₂ by rfl]
    field_simp [hG_ne0]]; intro heq
  simp only [Nat.cast_one, neg_mul, one_mul] at htrue heq
  rw [show ∑' n₂ : ℕ, (-1 : ℝ) ^ n₂ * (1 : ℝ) ^ (-(1 / 2 : ℝ) + (n₂ : ℝ)) /
        ((n₂.factorial : ℝ) * ((n₂ : ℝ) - 1 / 2)) = Real.analyticLowerGamma (-1 / 2) 1 from by
    rw [← hlow]; refine tsum_congr fun n₂ ↦ ?_; simp only [Real.one_rpow, mul_one]
    rw [show (-1 : ℝ) ^ n₂ = (-(1 : ℝ)) ^ n₂ by rfl,
      show (n₂ : ℝ) - (1 / 2 : ℝ) = -(1 / 2 : ℝ) + (n₂ : ℝ) by ring]; ring] at htrue
  rcases mul_eq_zero.mp (by linarith :
      (1 - (Real.Gamma (-1 / 2))⁻¹) * Real.analyticLowerGamma (-1 / 2) 1 = 0) with h1 | h2
  · have : Real.Gamma (-1 / 2) = 1 := inv_eq_one.mp (sub_eq_zero.mp h1).symm; linarith
  · exact Real.analyticLowerGamma_neg_half_one_lt_zero.ne h2

/-- Concrete joint intended-domain non-vacuity witness showing all hypotheses of
Propositions 6.1, 6.2, and the European call series (`sections/5_option_pricing_one_sided_ts.tex`,
compiled Section 6.2, line 170) are simultaneously satisfied (with $S_0 = 2, K = 1, r = 0,
q = 0, \alpha = 1, \beta = 1/2, \lambda = 1, T = 1$, and $\bm{c} = (-1, 1)$). -/
theorem tsMinus_joint_domain_witness :
    let S₀ : ℝ := 2; let K : ℝ := 1; let r : ℝ := 0; let q : ℝ := 0
    let α : ℝ := 1; let β : ℝ := 1 / 2; let lam : ℝ := 1; let T : ℝ := 1
    let c : Fin 2 → ℝ := ![-1, 1]
    0 < S₀ ∧ 0 < K ∧ 0 < α ∧ 0 < β ∧ β < 1 ∧ 0 < lam ∧ 0 < T ∧
      0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T ∧
      c 0 < 0 ∧ 0 < c 1 := by
  have hζ := tsMinusCompensator_pos one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) one_pos
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2 / 1)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by norm_num, by norm_num⟩
  rw [logForwardMoneyness_def]; linarith

end Papers.arxiv_2510_01211

end
end
