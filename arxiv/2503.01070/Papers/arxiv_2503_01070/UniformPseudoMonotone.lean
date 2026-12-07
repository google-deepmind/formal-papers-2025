module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01070.StepsizeChoice1

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2503_01070.StepAnalysis

/-!
# Adaptive Forward-Backward-Forward Splitting: Uniform Pseudo-Monotonicity Rates

Formalization of Subsection 4.2.2 and the Appendix recurrence lemma of Chorobura, Necoara, and
Pesquet (`arXiv:2503.01070v1`), proved under standard Lean axioms:

1. **Appendix sublinear scalar recurrence**: Lagrange mean-value proof of
   `sublinear_recurrence_bound` establishing antitonicity, exact sublinear decay
   $\Delta_k \le \Delta_0 / (\zeta \Delta_0^\zeta k + 1)^{1/\zeta} \le (1 / (\zeta k))^{1/\zeta}$
   (for $k > 0$), and $\Delta_k \to 0$ whenever $\Delta_k \ge 0$ and
   $\Delta_k - \Delta_{k+1} \ge \Delta_k^{\zeta + 1}$ ($\zeta > 0$).
2. **Power-uniform monotonicity bridges and Euclidean examples**: bridges from
   `MonotoneOperator.IsPowerUniformlyMonotone`, `MonotoneOperator.IsPowerUniformlyPseudoMonotone`,
   and `MonotoneOperator.SatisfiesStarPowerMonotoneOn` to `threeOpSum A B C`, Euclidean uniformly
   convex subdifferential specialization
   (`isPowerUniformlyMonotone_subdifferential_euclideanSpace`) with quadratic energy witness, and
   explicit unit-ball non-monotone strongly pseudo-monotone witness
   (`radialPseudoMonotoneMap_unitBall_witness_euclideanSpace`).
3. **Statement discrepancy counterexamples**: operator-level 1D counterexamples showing that
   nonemptiness of $\mathrm{zer}(A + B + C)$ is required for zero existence under power-uniform
   pseudo-monotonicity (`uniformPseudoMonotone_empty_zeroSet_counterexample`) and that the
   $q > 2$ sublinear rate requires the envelope $R > 0$ to bound $\|x_k - p_k\|$ in addition to
   $\|p_k - \bar{z}\|$ (`uniformPseudoMonotone_sup_pSeq_counterexample`).
4. **Linear and sublinear convergence rates**: master one-step descent and trajectory rates under
   star-power monotonicity on $\mathrm{zer}(A + B + C)$ and $(q, \nu)$-power-uniform
   pseudo-monotonicity on complete, proper, and finite-dimensional Euclidean spaces for both
   $q \in [1, 2]$ (linear rate) and $q > 2$ (sublinear rate).

## Main declarations

- **Appendix scalar recurrence**: `sublinear_recurrence_bound`.
- **Generalized monotonicity bridges & examples**:
  `IsAFBFBaseSplitting.toStanding_of_isPowerUniformlyPseudoMonotone`,
  `IsAFBFBaseSplitting.toStanding_of_isPowerUniformlyMonotone`,
  `existsUnique_mem_zeroSet_of_satisfiesStarPowerMonotoneOn`,
  `existsUnique_mem_zeroSet_of_isPowerUniformlyPseudoMonotone`,
  `isPowerUniformlyMonotone_subdifferential_euclideanSpace`,
  `isPowerUniformlyMonotone_subdifferential_half_norm_sq_euclideanSpace`,
  `radialPseudoMonotoneMap_unitBall_witness_euclideanSpace`.
- **Rate constants & counterexamples**: `uniformRateR`, `uniformRateR_pos`, `uniformRateR_lt_one`,
  `uniformSublinearBarR`, `uniformSublinearBarR_pos`, `uniformSublinearBarR_eq_div_min`,
  `uniformPseudoMonotone_empty_zeroSet_counterexample`,
  `uniformPseudoMonotone_sup_pSeq_counterexample`.
- **Linear & sublinear rate theorems**:
  `norm_afbfIter_succ_sub_sq_le_of_starPowerMonotone`,
  `norm_afbfIter_succ_sub_sq_le_of_isPowerUniformlyPseudoMonotone`,
  `norm_afbfIter_sub_le_linear_of_starPowerMonotone`,
  `norm_afbfIter_sub_le_linear_of_isPowerUniformlyPseudoMonotone`,
  `norm_afbfIter_sub_le_sublinear_of_starPowerMonotone`,
  `norm_afbfIter_sub_le_sublinear_of_isPowerUniformlyPseudoMonotone`,
  `bddAbove_range_norm_afbfPSeq_sub_and_iter_sub`,
  `afbfStepsize1_starPowerMonotone_linear_rate`,
  `afbfStepsize1_linear_rate_of_isPowerUniformlyPseudoMonotone`,
  `afbfStepsize1_uniform_linear_rate_euclideanSpace`,
  `afbfStepsize1_starPowerMonotone_linear_rate_euclideanSpace`,
  `afbfStepsize1_starPowerMonotone_sublinear_rate`,
  `afbfStepsize1_sublinear_rate_of_isPowerUniformlyPseudoMonotone`,
  `afbfStepsize1_uniform_sublinear_rate_euclideanSpace`,
  `afbfStepsize1_starPowerMonotone_sublinear_rate_euclideanSpace`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Appendix (`[NecCho:21, Lemma 8(i)]`, lines 1985–1996): `sublinear_recurrence_bound`.
- Subsection 4.2.2 Definition and Examples 4–5 (lines 1401–1452):
  `IsAFBFBaseSplitting.toStanding_of_isPowerUniformlyPseudoMonotone`,
  `existsUnique_mem_zeroSet_of_isPowerUniformlyPseudoMonotone`,
  `isPowerUniformlyMonotone_subdifferential_euclideanSpace`,
  `isPowerUniformlyMonotone_subdifferential_half_norm_sq_euclideanSpace`,
  `radialPseudoMonotoneMap_unitBall_witness_euclideanSpace`.
- Theorem 3, Eq. (67) (lines 1468–1583): `uniformRateR`,
  `uniformSublinearBarR`, `uniformPseudoMonotone_empty_zeroSet_counterexample`,
  `uniformPseudoMonotone_sup_pSeq_counterexample`,
  `norm_afbfIter_succ_sub_sq_le_of_isPowerUniformlyPseudoMonotone`,
  `norm_afbfIter_sub_le_linear_of_isPowerUniformlyPseudoMonotone`,
  `norm_afbfIter_sub_le_sublinear_of_isPowerUniformlyPseudoMonotone`,
  `afbfStepsize1_linear_rate_of_isPowerUniformlyPseudoMonotone`,
  `afbfStepsize1_uniform_linear_rate_euclideanSpace`,
  `afbfStepsize1_sublinear_rate_of_isPowerUniformlyPseudoMonotone`,
  `afbfStepsize1_uniform_sublinear_rate_euclideanSpace`.
- Remark 5, Eq. (68) (lines 1585–1592):
  `norm_afbfIter_succ_sub_sq_le_of_starPowerMonotone`,
  `norm_afbfIter_sub_le_linear_of_starPowerMonotone`,
  `norm_afbfIter_sub_le_sublinear_of_starPowerMonotone`,
  `afbfStepsize1_starPowerMonotone_linear_rate`,
  `afbfStepsize1_starPowerMonotone_linear_rate_euclideanSpace`,
  `afbfStepsize1_starPowerMonotone_sublinear_rate`,
  `afbfStepsize1_starPowerMonotone_sublinear_rate_euclideanSpace`.

## Formalization Notes

- **Zero-set nonemptiness in Theorem 3 (`MOR_feb25_vers1.tex`, lines 1468–1474,
  `arXiv:2503.01070v1`)**: Unlike Subsection 4.2.1, which assumes
  $\mathrm{zer}(A + B + C) \neq \emptyset$ via Assumption 1, Theorem 3 omits explicit
  nonemptiness of $\mathrm{zer}(A + B + C)$ before asserting existence of
  $\bar{z} \in \mathrm{zer}(A + B + C)$. On `EuclideanSpace ℝ (Fin 1)` with constant unit map
  $A(x) = e_0$, $B = 0$, and $C = N_{\mathrm{univ}} = \{0\}$,
  `uniformPseudoMonotone_empty_zeroSet_counterexample` verifies that all standing splitting,
  stepsize, and $(1, 2)$-power-uniform pseudo-monotonicity assumptions hold while
  $\mathrm{zer}(A + B + C) = \emptyset$. Making `(zeroSet (threeOpSum A B C)).Nonempty` explicit
  yields a unique solution $\bar{z} \in \mathrm{zer}(A + B + C)$.
- **Envelope radius $R$ for $q > 2$ in Theorem 3(ii) (`MOR_feb25_vers1.tex`, lines 1476,
  1490–1496, 1559, `arXiv:2503.01070v1`)**: Eq. (65) sets
  $R = \sup_{k \in \mathbb{N}} \|p_k - \bar{z}\|$, while line 1559 bounds
  $(1 - \alpha_{\max}) \|x_k - p_k\|^2 \ge ((1 - \alpha_{\max}) / R^{q - 2}) \|x_k - p_k\|^q$,
  which requires $\|x_k - p_k\| \le R$ when $q > 2$. On `EuclideanSpace ℝ (Fin 1)` with
  $D = \overline{B}(0, 10)$, $A = 0$, $B = \mathrm{id}$, and $C(x) = N_D(x) + \{1998 x\}$,
  `uniformPseudoMonotone_sup_pSeq_counterexample` shows that $A + B + C$ is $(4, 1999 / 200)$
  power-uniformly monotone with unique zero $\bar{z} = 0$ and strictly positive finite supremum
  $R = \sup_k \|p_k - \bar{z}\| = 1 / 200$, yet at $k = 1$ the printed sublinear bound evaluates
  strictly below $2$ while $\|x_1 - \bar{z}\| = 2001 / 400 > 5$. Requiring $R > 0$ to bound both
  $\|p_k - \bar{z}\|$ and $\|x_k - p_k\|$ (canonically
  $R = \max(1, \|x_0 - \bar{z}\| + \sup_k \|p_k - \bar{z}\|)$) repairs the $q > 2$ rate.
-/

public section

namespace Papers.arxiv_2503_01070

open Filter Finset MonotoneOperator Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Appendix Sublinear Scalar Recurrence Lemma -/

section AppendixSublinearRecurrence

private lemma neg_rpow_step_ge {ζ a b : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hab : a < b)
    (hstep : b ^ (ζ + 1) ≤ b - a) : ζ ≤ a ^ (-ζ) - b ^ (-ζ) := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (fun x : ℝ ↦ x ^ (-ζ)) ((-ζ) * t ^ (-ζ - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht.1).ne')
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-ζ))
    (fun t ↦ (-ζ) * t ^ (-ζ - 1)) hab
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hc_pos : 0 < c := ha.trans hc_mem.1
  have hdiff : a ^ (-ζ) - b ^ (-ζ) = ζ * c ^ (-ζ - 1) * (b - a) := by
    have hm := congrArg (· * (b - a)) hc_eq
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hm; linarith
  have hc_pow_ge : (b ^ (ζ + 1))⁻¹ ≤ c ^ (-ζ - 1) := by
    rw [show -ζ - 1 = -(ζ + 1) by ring, Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
      (Real.rpow_le_rpow hc_pos.le hc_mem.2.le (by positivity))
  have hb_pow_pos : 0 < b ^ (ζ + 1) := Real.rpow_pos_of_pos (ha.trans hab) _
  calc ζ = ζ * ((b ^ (ζ + 1))⁻¹ * b ^ (ζ + 1)) := by rw [inv_mul_cancel₀ hb_pow_pos.ne', mul_one]
    _ ≤ ζ * (c ^ (-ζ - 1) * (b - a)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hc_pow_ge hstep hb_pow_pos.le ((inv_pos.mpr hb_pow_pos).le.trans hc_pow_ge))
        hζ.le
    _ = a ^ (-ζ) - b ^ (-ζ) := by rw [hdiff]; ring

/-- Sublinear decay for scalar recurrences $\Delta_k - \Delta_{k+1} \ge \Delta_k^{\zeta + 1}$ with
$\zeta > 0$ and $\Delta_k \ge 0$: $(\Delta_k)$ is antitone, satisfies
$\Delta_k \le \Delta_0 / (\zeta \Delta_0^\zeta k + 1)^{1/\zeta}$ for all $k \in \mathbb{N}$ and
$\Delta_0 / (\zeta \Delta_0^\zeta k + 1)^{1/\zeta} \le (1 / (\zeta k))^{1/\zeta}$ for all $k > 0$,
and converges to $0$. -/
theorem sublinear_recurrence_bound {ζ : ℝ} (hζ : 0 < ζ) {Δ : ℕ → ℝ} (hΔ_nn : ∀ k, 0 ≤ Δ k)
    (hrec : ∀ k, Δ k ^ (ζ + 1) ≤ Δ k - Δ (k + 1)) :
    Antitone Δ ∧ (∀ k : ℕ, Δ k ≤ Δ 0 / (ζ * Δ 0 ^ ζ * (k : ℝ) + 1) ^ (1 / ζ)) ∧
      (∀ ⦃k : ℕ⦄, 0 < k →
        Δ 0 / (ζ * Δ 0 ^ ζ * (k : ℝ) + 1) ^ (1 / ζ) ≤ (1 / (ζ * (k : ℝ))) ^ (1 / ζ)) ∧
      Tendsto Δ atTop (𝓝 0) := by
  have hanti : Antitone Δ :=
    antitone_nat_of_succ_le fun k ↦ by linarith [hrec k, Real.rpow_nonneg (hΔ_nn k) (ζ + 1)]
  have hinv_pos : 0 < 1 / ζ := one_div_pos.mpr hζ
  have hmain : ∀ k : ℕ, Δ k ≤ Δ 0 / (ζ * Δ 0 ^ ζ * (k : ℝ) + 1) ^ (1 / ζ) := fun k ↦ by
    have hΔ0_pow_nn : 0 ≤ Δ 0 ^ ζ := Real.rpow_nonneg (hΔ_nn 0) ζ
    have hden_base_pos : 0 < ζ * Δ 0 ^ ζ * (k : ℝ) + 1 := by positivity
    rcases eq_or_lt_of_le (hΔ_nn k) with hk0 | hk_pos
    · rw [← hk0]; exact div_nonneg (hΔ_nn 0) (Real.rpow_pos_of_pos hden_base_pos _).le
    · have hΔ0_pos : 0 < Δ 0 := hk_pos.trans_le (hanti (Nat.zero_le k))
      have hstep_j : ∀ j ∈ Finset.range k, ζ ≤ Δ (j + 1) ^ (-ζ) - Δ j ^ (-ζ) := fun j hj ↦ by
        have hj_lt := Finset.mem_range.mp hj
        have hj1_pos : 0 < Δ (j + 1) := hk_pos.trans_le (hanti (Nat.succ_le_of_lt hj_lt))
        have hj_pos : 0 < Δ j := hk_pos.trans_le (hanti hj_lt.le)
        exact neg_rpow_step_ge hζ hj1_pos
          (by linarith [hrec j, Real.rpow_pos_of_pos hj_pos (ζ + 1)]) (hrec j)
      have hsum : (k : ℝ) * ζ ≤ Δ k ^ (-ζ) - Δ 0 ^ (-ζ) := by
        calc (k : ℝ) * ζ = ∑ _ ∈ Finset.range k, ζ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range k, (Δ (j + 1) ^ (-ζ) - Δ j ^ (-ζ)) := Finset.sum_le_sum hstep_j
          _ = Δ k ^ (-ζ) - Δ 0 ^ (-ζ) := Finset.sum_range_sub (fun j ↦ Δ j ^ (-ζ)) k
      have hΔ0_pow_pos : 0 < Δ 0 ^ ζ := Real.rpow_pos_of_pos hΔ0_pos ζ
      have hinv_ineq : (ζ * Δ 0 ^ ζ * (k : ℝ) + 1) / Δ 0 ^ ζ ≤ (Δ k ^ ζ)⁻¹ := by
        have h1 : (ζ * Δ 0 ^ ζ * (k : ℝ) + 1) / Δ 0 ^ ζ = (Δ 0 ^ ζ)⁻¹ + (k : ℝ) * ζ := by
          field_simp [hΔ0_pow_pos.ne']; ring
        rw [h1, ← Real.rpow_neg hΔ0_pos.le, ← Real.rpow_neg hk_pos.le]; linarith
      have hpow_le : Δ k ^ ζ ≤ Δ 0 ^ ζ / (ζ * Δ 0 ^ ζ * (k : ℝ) + 1) := by
        have hi := inv_anti₀ (div_pos hden_base_pos hΔ0_pow_pos) hinv_ineq
        rwa [inv_inv, inv_div] at hi
      have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hk_pos ζ).le hpow_le hinv_pos.le
      rwa [← Real.rpow_mul hk_pos.le, mul_one_div_cancel hζ.ne', Real.rpow_one,
        Real.div_rpow hΔ0_pow_pos.le hden_base_pos.le, ← Real.rpow_mul hΔ0_pos.le,
        mul_one_div_cancel hζ.ne', Real.rpow_one] at hrpow
  have huniv : ∀ ⦃k : ℕ⦄, 0 < k →
      Δ 0 / (ζ * Δ 0 ^ ζ * (k : ℝ) + 1) ^ (1 / ζ) ≤ (1 / (ζ * (k : ℝ))) ^ (1 / ζ) := by
    intro k hk
    have hζk_pos : 0 < ζ * (k : ℝ) := mul_pos hζ (Nat.cast_pos.mpr hk)
    rcases eq_or_lt_of_le (hΔ_nn 0) with h0 | hΔ0_pos
    · rw [← h0, zero_div]; positivity
    · have hΔ0_pow_pos : 0 < Δ 0 ^ ζ := Real.rpow_pos_of_pos hΔ0_pos ζ
      have hden_base_pos : 0 < ζ * Δ 0 ^ ζ * (k : ℝ) + 1 := by positivity
      have hrpow := Real.rpow_le_rpow (mul_pos hζk_pos hΔ0_pow_pos).le
        (by linarith : (ζ * (k : ℝ)) * Δ 0 ^ ζ ≤ ζ * Δ 0 ^ ζ * (k : ℝ) + 1) hinv_pos.le
      rw [Real.mul_rpow hζk_pos.le hΔ0_pow_pos.le, ← Real.rpow_mul hΔ0_pos.le,
        mul_one_div_cancel hζ.ne', Real.rpow_one] at hrpow
      rw [Real.div_rpow zero_le_one hζk_pos.le, Real.one_rpow,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hden_base_pos _) (Real.rpow_pos_of_pos hζk_pos _)]
      linarith
  have hlim : Tendsto Δ atTop (𝓝 0) := by
    have hbase_lim : Tendsto (fun k : ℕ ↦ 1 / (ζ * (k : ℝ))) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop hζ tendsto_natCast_atTop_atTop)
    have hcont0 := (Real.continuousAt_rpow_const 0 (1 / ζ) (Or.inr hinv_pos.le)).tendsto
    rw [Real.zero_rpow hinv_pos.ne'] at hcont0
    refine squeeze_zero' (Eventually.of_forall hΔ_nn) ?_ (hcont0.comp hbase_lim)
    filter_upwards [eventually_gt_atTop 0] with k hk using (hmain k).trans (huniv hk)
  exact ⟨hanti, hmain, huniv, hlim⟩

end AppendixSublinearRecurrence

/-! ### Generalized Monotonicity Bridges and Euclidean Examples -/

section MonotonicityBridgesAndExamples

section HilbertBridges
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Upgrading `IsAFBFBaseSplitting` to `IsAFBFStandingSplitting` whenever `threeOpSum A B C` is
$(q, \nu)$-power-uniformly pseudo-monotone. -/
theorem IsAFBFBaseSplitting.toStanding_of_isPowerUniformlyPseudoMonotone {A B : H → H}
    {C : H → Set H} {LB ζ τ μ θ β q ν : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C)) :
    IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c :=
  { toIsAFBFBaseSplitting := hBase, pseudoMonotone_sum := hupm.isSetPseudoMonotone }

/-- Upgrading `IsAFBFBaseSplitting` to `IsAFBFStandingSplitting` whenever `threeOpSum A B C` is
$(q, \nu)$-power-uniformly monotone. -/
theorem IsAFBFBaseSplitting.toStanding_of_isPowerUniformlyMonotone {A B : H → H}
    {C : H → Set H} {LB ζ τ μ θ β q ν : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c)
    (hum : IsPowerUniformlyMonotone q ν (threeOpSum A B C)) :
    IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c :=
  hBase.toStanding_of_isPowerUniformlyPseudoMonotone hum.isPowerUniformlyPseudoMonotone

/-- Existence and uniqueness of $\bar{z} \in \mathrm{zer}(A + B + C)$ whenever
`zeroSet (threeOpSum A B C)` is nonempty and `threeOpSum A B C` satisfies $(q, \nu)$-star-power
monotonicity on its zero set. -/
theorem existsUnique_mem_zeroSet_of_satisfiesStarPowerMonotoneOn {A B : H → H} {C : H → Set H}
    {q ν : ℝ}
    (hstar : SatisfiesStarPowerMonotoneOn q ν (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) :
    ∃! zBar : H, zBar ∈ zeroSet (threeOpSum A B C) := by
  obtain ⟨zBar, hzBar⟩ := hne
  exact ⟨zBar, hzBar, fun y hy ↦ hstar.subsingleton_zeroSet hy hzBar⟩

/-- Existence and uniqueness of $\bar{z} \in \mathrm{zer}(A + B + C)$ whenever
`zeroSet (threeOpSum A B C)` is nonempty and `threeOpSum A B C` is $(q, \nu)$-power-uniformly
pseudo-monotone. -/
theorem existsUnique_mem_zeroSet_of_isPowerUniformlyPseudoMonotone {A B : H → H} {C : H → Set H}
    {q ν : ℝ} (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) :
    ∃! zBar : H, zBar ∈ zeroSet (threeOpSum A B C) :=
  existsUnique_mem_zeroSet_of_satisfiesStarPowerMonotoneOn
    hupm.satisfiesStarPowerMonotoneOn_zeroSet hne

end HilbertBridges

section EuclideanExamples

/-- On `EuclideanSpace ℝ (Fin n)`, the convex subdifferential of any potential $f$ that is
uniformly convex with modulus $t \mapsto (\nu / 4) |t|^q$ ($q \ge 1$, $\nu > 0$) is both
$(q, \nu)$-power-uniformly monotone and $(q, \nu)$-power-uniformly pseudo-monotone. -/
theorem isPowerUniformlyMonotone_subdifferential_euclideanSpace {n : ℕ} {q ν : ℝ}
    (hq : 1 ≤ q) (hν : 0 < ν) {f : EuclideanSpace ℝ (Fin n) → EReal}
    (huc : VariationalAnalysis.IsUniformlyConvexWith
      (fun t ↦ ENNReal.ofReal ((ν / 4) * |t| ^ q)) f) :
    IsPowerUniformlyMonotone q ν
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) ∧
      IsPowerUniformlyPseudoMonotone q ν
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) := by
  have hum := isPowerUniformlyMonotone_subdifferential_of_isUniformlyConvexWith_rpow hq hν huc
  exact ⟨hum, hum.isPowerUniformlyPseudoMonotone⟩

/-- Concrete uniformly convex potential witness on `EuclideanSpace ℝ (Fin n)`: the quadratic
energy $f(x) = \|x\|^2 / 2$ is a proper uniformly convex potential whose subdifferential is
$(2, 2)$-power-uniformly monotone and $(2, 2)$-power-uniformly pseudo-monotone. -/
theorem isPowerUniformlyMonotone_subdifferential_half_norm_sq_euclideanSpace (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let f : E → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
    VariationalAnalysis.IsProperPotential f ∧ VariationalAnalysis.IsUniformlyConvex f ∧
      IsPowerUniformlyMonotone 2 2 (TauCeti.subdifferential (innerₗ E) f) ∧
      IsPowerUniformlyPseudoMonotone 2 2 (TauCeti.subdifferential (innerₗ E) f) := by
  intro E f
  have huc_quad : VariationalAnalysis.IsUniformlyConvexWith
      (fun t : ℝ ↦ ENNReal.ofReal (((2 : ℝ) / 4) * |t| ^ (2 : ℝ))) f := by
    have heq : (fun t : ℝ ↦ ENNReal.ofReal (((2 : ℝ) / 4) * |t| ^ (2 : ℝ))) =
        fun t : ℝ ↦ ENNReal.ofReal (t ^ 2 / 2) := by ext t; rw [Real.rpow_two, sq_abs]; ring_nf
    rw [heq]; exact VariationalAnalysis.isUniformlyConvexWith_half_norm_sq
  have hpair := isPowerUniformlyMonotone_subdifferential_euclideanSpace (by norm_num) zero_lt_two
    huc_quad
  exact ⟨VariationalAnalysis.isUniformlyConvex_half_norm_sq.1,
    VariationalAnalysis.isUniformlyConvex_half_norm_sq, hpair.1, hpair.2⟩

private lemma ofLp_eq_inner_single {n : ℕ} (j : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp j = ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ := by
  rw [EuclideanSpace.inner_single_left]; simp

private lemma single_eq_smul_basis {n : ℕ} (i : Fin n) (c : ℝ) :
    EuclideanSpace.single i c = c • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [ofLp_eq_inner_single, ofLp_eq_inner_single, real_inner_smul_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  ring

private lemma norm_single_unit {n : ℕ} (i : Fin n) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i

/-- Explicit unit-ball separation witness on `EuclideanSpace ℝ (Fin n)` ($n > 0$): for
$U = \overline{B}(0, 1)$, $F(x) = (2 / \|x\| - 1) x$, $y = e_0$, and $w = (1/2) e_0$, both $y$ and
$w$ lie in $U \setminus \{0\}$ with $\langle F(y) - F(w), y - w \rangle = -1/4$, so $F$ is not
monotone on $U \setminus \{0\}$, while $F$ is strongly pseudo-monotone on $U \setminus \{0\}$ and
$F + N_U$ is $(2, 2)$-power-uniformly pseudo-monotone yet not set-valued monotone. -/
theorem radialPseudoMonotoneMap_unitBall_witness_euclideanSpace {n : ℕ} [NeZero n] :
    let E := EuclideanSpace ℝ (Fin n)
    let U : Set E := Metric.closedBall 0 1
    let y : E := EuclideanSpace.single 0 1
    let w : E := EuclideanSpace.single 0 (1 / 2)
    y ∈ U \ {0} ∧ w ∈ U \ {0} ∧
      ⟪radialPseudoMonotoneMap y - radialPseudoMonotoneMap w, y - w⟫_ℝ = -1 / 4 ∧
      ¬ GameTheory.IsMonotoneOperatorOn (U \ {0}) radialPseudoMonotoneMap ∧
      (∀ ⦃x z : E⦄, x ∈ U \ {0} → z ∈ U \ {0} → 0 ≤ ⟪radialPseudoMonotoneMap x, z - x⟫_ℝ →
        ‖z - x‖ ^ 2 ≤ ⟪radialPseudoMonotoneMap z, z - x⟫_ℝ) ∧
      IsPowerUniformlyPseudoMonotone 2 2
        (opAdd (ofFun radialPseudoMonotoneMap) (VariationalAnalysis.convexNormalCone U)) ∧
      ¬ IsSetMonotone
        (opAdd (ofFun radialPseudoMonotoneMap) (VariationalAnalysis.convexNormalCone U)) := by
  intro E U y w
  have hy_norm : ‖y‖ = 1 := norm_single_unit 0
  have hy_ne : y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hy_norm; norm_num at hy_norm
  have hw_eq : w = (1 / 2 : ℝ) • y := single_eq_smul_basis 0 (1 / 2)
  have hw_norm : ‖w‖ = 1 / 2 := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hy_norm, mul_one]
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_norm; norm_num at hw_norm
  have hy_mem : y ∈ U \ {0} := ⟨by simp [U, Metric.mem_closedBall, hy_norm], hy_ne⟩
  have hw_mem : w ∈ U \ {0} := ⟨by simp [U, Metric.mem_closedBall, hw_norm]; norm_num, hw_ne⟩
  have hFy : radialPseudoMonotoneMap y = y := by
    rw [radialPseudoMonotoneMap_apply, hy_norm]; norm_num
  have hFw : radialPseudoMonotoneMap w = (3 / 2 : ℝ) • y := by
    rw [radialPseudoMonotoneMap_apply, hw_norm, hw_eq, smul_smul]; norm_num
  have hinner : ⟪radialPseudoMonotoneMap y - radialPseudoMonotoneMap w, y - w⟫_ℝ = -1 / 4 := by
    rw [hFy, hFw, hw_eq, show y - (3 / 2 : ℝ) • y = (-1 / 2 : ℝ) • y by module,
      show y - (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • y by module,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hy_norm]
    norm_num
  have : Nontrivial E := ⟨⟨y, 0, hy_ne⟩⟩
  exact ⟨hy_mem, hw_mem, hinner, not_isMonotoneOperatorOn_radialPseudoMonotoneMap,
    fun _ _ hx hz hpos ↦ norm_sub_sq_le_inner_radialPseudoMonotoneMap hx hz hpos,
    isPowerUniformlyPseudoMonotone_opAdd_normalCone_radialPseudoMonotoneMap,
    not_isSetMonotone_opAdd_normalCone_radialPseudoMonotoneMap⟩

end EuclideanExamples
end MonotonicityBridgesAndExamples

/-! ### Uniform Pseudo-Monotonicity Rate Constants -/

section UniformRateConstants

/-- Contraction parameter $r = \min(1 - \alpha_{\max}, \gamma_{\min} \nu R^{q - 2})$ governing
convergence rates under $(q, \nu)$-power-uniform pseudo-monotonicity. -/
noncomputable def uniformRateR (αMax γMin ν R q : ℝ) : ℝ :=
  min (1 - αMax) (γMin * ν * R ^ (q - 2))

/-- Definitional unfolding of `uniformRateR`. -/
theorem uniformRateR_def (αMax γMin ν R : ℝ) :
    uniformRateR αMax γMin ν R = fun q ↦ min (1 - αMax) (γMin * ν * R ^ (q - 2)) := by rfl

@[simp, grind =] theorem uniformRateR_apply (αMax γMin ν R q : ℝ) :
    uniformRateR αMax γMin ν R q = min (1 - αMax) (γMin * ν * R ^ (q - 2)) := by rfl

/-- Strict positivity $0 < r$ whenever $\alpha_{\max} < 1$ and $\gamma_{\min}, \nu, R > 0$. -/
theorem uniformRateR_pos {αMax γMin ν R : ℝ} (hαMax : αMax < 1) (hγMin : 0 < γMin)
    (hν : 0 < ν) (hR : 0 < R) (q : ℝ) : 0 < uniformRateR αMax γMin ν R q := by
  rw [uniformRateR_apply]
  exact lt_min (sub_pos.mpr hαMax) (mul_pos (mul_pos hγMin hν) (Real.rpow_pos_of_pos hR _))

/-- Strict upper bound $r < 1$ whenever $\alpha_{\max} > 0$. -/
theorem uniformRateR_lt_one {αMax : ℝ} (hαMax : 0 < αMax) (γMin ν R q : ℝ) :
    uniformRateR αMax γMin ν R q < 1 := by
  rw [uniformRateR_apply]; exact (min_le_left _ _).trans_lt (by linarith)

/-- Sublinear rate parameter $\bar{r} = r / (2^{q - 1} R^{q - 2})$ for $q > 2$ under
$(q, \nu)$-power-uniform pseudo-monotonicity. -/
noncomputable def uniformSublinearBarR (αMax γMin ν R q : ℝ) : ℝ :=
  uniformRateR αMax γMin ν R q / ((2 : ℝ) ^ (q - 1) * R ^ (q - 2))

/-- Definitional unfolding of `uniformSublinearBarR`. -/
theorem uniformSublinearBarR_def (αMax γMin ν R : ℝ) :
    uniformSublinearBarR αMax γMin ν R =
      fun q ↦ uniformRateR αMax γMin ν R q / ((2 : ℝ) ^ (q - 1) * R ^ (q - 2)) := by rfl

@[simp, grind =] theorem uniformSublinearBarR_apply (αMax γMin ν R q : ℝ) :
    uniformSublinearBarR αMax γMin ν R q =
      uniformRateR αMax γMin ν R q / ((2 : ℝ) ^ (q - 1) * R ^ (q - 2)) := by rfl

/-- Strict positivity $0 < \bar{r}$ whenever $\alpha_{\max} < 1$ and $\gamma_{\min}, \nu, R > 0$.
-/
theorem uniformSublinearBarR_pos {αMax γMin ν R : ℝ} (hαMax : αMax < 1) (hγMin : 0 < γMin)
    (hν : 0 < ν) (hR : 0 < R) (q : ℝ) : 0 < uniformSublinearBarR αMax γMin ν R q := by
  rw [uniformSublinearBarR_apply]
  exact div_pos (uniformRateR_pos hαMax hγMin hν hR q)
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hR _))

/-- Equivalent quotient representation
$\bar{r} = \min((1 - \alpha_{\max}) / R^{q - 2}, \gamma_{\min} \nu) / 2^{q - 1}$ for $R > 0$. -/
theorem uniformSublinearBarR_eq_div_min {R : ℝ} (hR : 0 < R) (αMax γMin ν q : ℝ) :
    uniformSublinearBarR αMax γMin ν R q =
      min ((1 - αMax) / R ^ (q - 2)) (γMin * ν) / (2 : ℝ) ^ (q - 1) := by
  have hRq_pos : 0 < R ^ (q - 2) := Real.rpow_pos_of_pos hR _
  rw [uniformSublinearBarR_apply, uniformRateR_apply, mul_comm ((2 : ℝ) ^ (q - 1)), ← div_div,
    ← min_div_div_right hRq_pos.le, mul_div_cancel_right₀ _ hRq_pos.ne']

end UniformRateConstants

/-! ### Statement Discrepancy Counterexamples -/

section Discrepancy4Counterexamples

private lemma eq_inner_smul_single_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    v = ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), v⟫_ℝ •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  rw [Fin.eq_zero i, ofLp_eq_inner_single, ofLp_eq_inner_single, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_single_unit 0]
  ring

private lemma convexNormalCone_univ_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    VariationalAnalysis.convexNormalCone (Set.univ : Set H) x = {0} := by
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hv ↦ ⟨Set.mem_univ x, fun _ _ ↦ by simp [hv]⟩⟩
  have hself := hv (x + v) (Set.mem_univ _)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hself
  exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg v])

/-- One-dimensional counterexample showing that nonemptiness of `zeroSet (threeOpSum A B C)`
cannot be omitted under power-uniform pseudo-monotonicity: on `EuclideanSpace ℝ (Fin 1)` with
constant unit map $A(x) = e_0$, $B = 0$, and $C = N_{\mathrm{univ}}$, all standing splitting and
`IsStepsizeChoice1` assumptions hold and $A + B + C$ is $(1, 2)$-power-uniformly pseudo-monotone,
yet $\mathrm{zer}(A + B + C) = \emptyset$. -/
theorem uniformPseudoMonotone_empty_zeroSet_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.single 0 1
    let A : E → E := fun _ ↦ e₀
    let B : E → E := 0
    let C : E → Set E := VariationalAnalysis.convexNormalCone Set.univ
    let a : E → ℝ := fun _ ↦ 0
    let b : E → ℝ := fun _ ↦ 0
    let c : E → ℝ := fun _ ↦ 0
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let x₀ : E := 0
    let γ : ℕ → ℝ :=
      afbfAdaptiveGamma A B C (fun k x ↦ afbfBarGamma1 A B 1 1 1 a b c 2 2 (α k) x) x₀
    IsAFBFStandingSplitting A B C 1 1 1 2 2 2 a b c ∧
      IsPowerUniformlyPseudoMonotone 1 2 (threeOpSum A B C) ∧ x₀ ∈ effectiveDomain C ∧
      IsStepsizeChoice1 A B C 1 1 1 2 2 a b c (1 / 2) (1 / 2) 1 α γ x₀ ∧
      zeroSet (threeOpSum A B C) = ∅ := by
  intro E e₀ A B C a b c α x₀ γ
  have he₀_norm : ‖e₀‖ = 1 := norm_single_unit 0
  have hdom : effectiveDomain C = Set.univ := effectiveDomain_convexNormalCone Set.univ
  have hC_max : IsMaximalMonotone C :=
    isMaximalMonotone_convexNormalCone Set.univ_nonempty isClosed_univ convex_univ
  have hsum_eq : ∀ z : E, threeOpSum A B C z = {e₀} := fun z ↦ by
    ext w; rw [mem_threeOpSum_iff]; dsimp only [C, A, B]
    rw [convexNormalCone_univ_eq_zero]; simp [eq_comm]
  have hupm : IsPowerUniformlyPseudoMonotone 1 2 (threeOpSum A B C) := by
    refine ⟨le_rfl, zero_lt_two, fun x y xHat yHat hxHat hyHat hx_in ↦ ?_⟩
    rw [hsum_eq x, Set.mem_singleton_iff] at hxHat
    rw [hsum_eq y, Set.mem_singleton_iff] at hyHat
    subst hxHat; subst hyHat
    have hnorm : ‖x - y‖ = ⟪e₀, y - x⟫_ℝ := by
      dsimp only [e₀] at he₀_norm hx_in ⊢
      conv_lhs =>
        rw [norm_sub_rev, eq_inner_smul_single_fin_one (y - x), norm_smul, he₀_norm, mul_one,
          Real.norm_of_nonneg hx_in]
    rw [Real.rpow_one, hnorm]; linarith
  have hbase : IsAFBFBaseSplitting A B C 1 1 1 2 2 2 a b c :=
    IsAFBFBaseSplitting.of_zero_B (hdom ▸ Set.univ_nonempty) (hdom ▸ isClosed_univ)
      (hdom ▸ convex_univ) hC_max continuous_const.continuousOn zero_lt_one zero_lt_one
      zero_lt_one (hasResolventProjGrowth_convexNormalCone Set.univ_nonempty isClosed_univ
        convex_univ le_rfl zero_le_one)
      zero_lt_two le_rfl le_rfl le_rfl
      (isGeneralizedLipschitzOn_iff.mpr
        ⟨continuous_const, continuous_const, continuous_const, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
          fun _ ↦ le_rfl, fun _ _ _ _ ↦ by simp [A, a, b, c]⟩)
  have hstep : IsStepsizeChoice1 A B C 1 1 1 2 2 a b c (1 / 2) (1 / 2) 1 α γ x₀ :=
    isStepsizeChoice1_exact A B C 1 1 1 2 2 a b c (by norm_num) le_rfl (by norm_num)
      zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) x₀
  have hempty : zeroSet (threeOpSum A B C) = ∅ := by
    ext z; rw [mem_zeroSet_iff, hsum_eq z, Set.mem_singleton_iff]
    simp only [Set.mem_empty_iff_false, iff_false]; intro h0
    rw [← h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  exact ⟨hbase.toStanding_of_isPowerUniformlyPseudoMonotone hupm, hupm, by rw [hdom]; trivial,
    hstep, hempty⟩

private lemma resolvent_normalCone_add_smul_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {κ : ℝ} (hκ : 0 ≤ κ)
    (hC_max : IsMaximalMonotone
      (opAdd (VariationalAnalysis.convexNormalCone D) (ofFun (fun x : H ↦ κ • x))))
    {γ : ℝ} (hγ : 0 < γ) (z : H) :
    resolvent (opAdd (VariationalAnalysis.convexNormalCone D) (ofFun (fun x : H ↦ κ • x))) γ z =
      Metric.nearestPointProj D ((1 + κ * γ)⁻¹ • z) := by
  symm; rw [hC_max.eq_resolvent_iff_mem hγ]
  set c : ℝ := 1 + κ * γ
  have hc_pos : 0 < c := by positivity
  set p : H := Metric.nearestPointProj D (c⁻¹ • z)
  obtain ⟨hp_D, hn_cone⟩ := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    hD_ne hD_closed hD_conv (c⁻¹ • z)
  have hscale_pos : 0 ≤ γ⁻¹ * c := by positivity
  have hn_scaled : (γ⁻¹ * c) • (c⁻¹ • z - p) ∈ VariationalAnalysis.convexNormalCone D p := by
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    exact ⟨hp_D, fun y hy ↦ by
      rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hscale_pos (hn_cone y hy)⟩
  refine ⟨(γ⁻¹ * c) • (c⁻¹ • z - p), hn_scaled, κ • p, rfl, ?_⟩
  rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
  have hcoef : (γ⁻¹ * c) • p - κ • p = γ⁻¹ • p := by
    rw [← sub_smul]; congr 1; dsimp only [c]; field_simp [hγ.ne']; ring
  rw [smul_sub γ⁻¹ z p]
  calc γ⁻¹ • z - (γ⁻¹ * c) • p + κ • p = γ⁻¹ • z - ((γ⁻¹ * c) • p - κ • p) := by abel
    _ = γ⁻¹ • z - γ⁻¹ • p := by rw [hcoef]

/-- One-dimensional counterexample showing that for $q > 2$, defining the envelope radius solely
by $R = \sup_{k \in \mathbb{N}} \|p_k - \bar{z}\|$ without bounding $\|x_k - p_k\|$ violates the
sublinear upper bound at $k = 1$: on `EuclideanSpace ℝ (Fin 1)` with $D = \overline{B}(0, 10)$,
$A = 0$, $B = \mathrm{id}$, and $C(x) = N_D(x) + \{1998 x\}$, $A + B + C$ is $(4, 1999 / 200)$
power-uniformly monotone with unique zero $\bar{z} = 0$ and strictly positive finite supremum
$R = \sup_k \|p_k - 0\| = 1 / 200$, yet for every stepsize lower bound
$\gamma_{\min} \in [2 / 5, 1 / 2]$ (including both $\gamma_{\min} = 1 / 2$ and
`stepsize1MinBound 1 (1 / 2) 1 (1 / 10) (1 / 10) (1 / 10) 2 2 (1 / 2)`), the $k = 1$ sublinear
expression computed from $R$ is at most $2$ while $\|x_1 - 0\| = 2001 / 400 > 5$. -/
theorem uniformPseudoMonotone_sup_pSeq_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.single 0 1
    let D : Set E := Metric.closedBall 0 10
    let A : E → E := 0
    let B : E → E := id
    let C : E → Set E :=
      opAdd (VariationalAnalysis.convexNormalCone D) (ofFun (fun x : E ↦ (1998 : ℝ) • x))
    let a : E → ℝ := fun _ ↦ 0
    let b : E → ℝ := fun _ ↦ 0
    let c : E → ℝ := fun _ ↦ 0
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let x₀ : E := (10 : ℝ) • e₀
    let γ : ℕ → ℝ :=
      afbfAdaptiveGamma A B C (fun k x ↦ afbfBarGamma1 A B 1 1 19980 a b c 2 2 (α k) x) x₀
    let R : ℝ := ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - 0‖
    IsAFBFStandingSplitting A B C 1 1 19980 2 2 2 a b c ∧
      IsPowerUniformlyMonotone 4 (1999 / 200) (threeOpSum A B C) ∧
      IsPowerUniformlyPseudoMonotone 4 (1999 / 200) (threeOpSum A B C) ∧
      zeroSet (threeOpSum A B C) = {0} ∧ x₀ ∈ effectiveDomain C ∧
      IsStepsizeChoice1 A B C 1 1 19980 2 2 a b c (1 / 2) (1 / 2) 1 α γ x₀ ∧
      (∀ k, γ k = 1 / 2) ∧ BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - 0‖) ∧
      R = 1 / 200 ∧ ‖afbfIter A B C γ x₀ 1 - 0‖ = 2001 / 400 ∧
      stepsize1MinBound 1 (1 / 2) 1 (1 / 10) (1 / 10) (1 / 10) 2 2 (1 / 2) ∈
        Icc (2 / 5 : ℝ) (1 / 2) ∧
      ∀ γMin ∈ Icc (2 / 5 : ℝ) (1 / 2),
        0 < uniformRateR (1 / 2) γMin (1999 / 200) R 4 ∧
          uniformRateR (1 / 2) γMin (1999 / 200) R 4 < 1 ∧
          ‖x₀ - 0‖ /
              ((((4 : ℝ) - 2) / 2) * uniformSublinearBarR (1 / 2) γMin (1999 / 200) R 4 *
                ‖x₀ - 0‖ ^ ((4 : ℝ) - 2) * (1 : ℝ) + 1) ^ (1 / ((4 : ℝ) - 2)) <
            ‖afbfIter A B C γ x₀ 1 - 0‖ := by
  intro E e₀ D A B C a b c α x₀ γ R
  have he₀_norm : ‖e₀‖ = 1 := norm_single_unit 0
  have hx₀_norm : ‖x₀‖ = 10 := by
    dsimp only [x₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hD_closed : IsClosed D := Metric.isClosed_closedBall
  have hD_conv : Convex ℝ D := convex_closedBall 0 10
  have hdom : effectiveDomain C = D := by
    dsimp only [C]; rw [effectiveDomain_opAdd, effectiveDomain_convexNormalCone,
      effectiveDomain_ofFun, Set.inter_univ]
  have hC_max : IsMaximalMonotone C :=
    (isMaximalMonotone_convexNormalCone hD_ne hD_closed hD_conv).add_continuousLinearMap
      (S := (1998 : ℝ) • ContinuousLinearMap.id ℝ E) fun x ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
          real_inner_self_eq_norm_sq]; positivity
  have hres : HasResolventProjGrowth C 1 19980 := by
    refine (hasResolventProjGrowth_iff_forall_mem (hdom ▸ hD_ne) (hdom ▸ hD_closed)
      (hdom ▸ hD_conv)).mpr fun q hq u t ht ↦ ?_
    rw [hdom] at hq
    have hq_norm : ‖q‖ ≤ 10 := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hq
    rw [resolvent_normalCone_add_smul_id hD_ne hD_closed hD_conv (by norm_num) hC_max ht,
      norm_sub_rev]
    have hproj := norm_nearestPointProj_sub_le_of_mem hD_closed hD_conv hq
      ((1 + 1998 * t)⁻¹ • (q - t • u))
    have hc_pos : 0 < 1 + 1998 * t := by positivity
    have hvec : (1 + 1998 * t)⁻¹ • (q - t • u) - q =
        (-((1 + 1998 * t)⁻¹ * t)) • (u + (1998 : ℝ) • q) := by
      apply smul_right_injective E hc_pos.ne'
      simp only [smul_sub, smul_smul]
      rw [mul_inv_cancel₀ hc_pos.ne', mul_neg, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne',
        one_smul, one_mul]; module
    have hinv_le : (1 + 1998 * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hnorm_rhs : ‖(-((1 + 1998 * t)⁻¹ * t)) • (u + (1998 : ℝ) • q)‖ ≤
        t * (1 * ‖u‖ + 19980) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos (inv_pos.mpr hc_pos) ht)]
      have htri : ‖u + (1998 : ℝ) • q‖ ≤ 1 * ‖u‖ + 19980 := by
        calc ‖u + (1998 : ℝ) • q‖ ≤ ‖u‖ + ‖(1998 : ℝ) • q‖ := norm_add_le _ _
          _ = ‖u‖ + 1998 * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ 1 * ‖u‖ + 19980 := by linarith
      have hc1 : (1 + 1998 * t)⁻¹ * t ≤ t := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_le ht.le
      exact mul_le_mul hc1 htri (norm_nonneg _) ht.le
    exact hproj.trans (hvec ▸ hnorm_rhs)
  have hum : IsPowerUniformlyMonotone 4 (1999 / 200) (threeOpSum A B C) := by
    refine ⟨by norm_num, by norm_num, fun x y xHat yHat hxHat hyHat ↦ ?_⟩
    rw [mem_threeOpSum_iff] at hxHat hyHat
    obtain ⟨_, ⟨nx, hnx, vx, hvx, rfl⟩, rfl⟩ := hxHat
    obtain ⟨_, ⟨ny, hny, vy, hvy, rfl⟩, rfl⟩ := hyHat
    rw [mem_ofFun_iff] at hvx hvy; subst hvx; subst hvy
    have hx_le : ‖x‖ ≤ 10 := by
      simpa [D, Metric.mem_closedBall, dist_zero_right] using
        (VariationalAnalysis.mem_convexNormalCone_iff.mp hnx).1
    have hy_le : ‖y‖ ≤ 10 := by
      simpa [D, Metric.mem_closedBall, dist_zero_right] using
        (VariationalAnalysis.mem_convexNormalCone_iff.mp hny).1
    have hxy_le : ‖x - y‖ ≤ 20 := (norm_sub_le x y).trans (by linarith)
    have hxy_sq_le : ‖x - y‖ ^ 2 ≤ 400 := by nlinarith [norm_nonneg (x - y)]
    have hn_mono : 0 ≤ ⟪nx - ny, x - y⟫_ℝ := by
      rw [real_inner_comm]; exact isSetMonotone_convexNormalCone D hnx hny
    have hsub_eq : (A x + B x + (nx + (1998 : ℝ) • x)) - (A y + B y + (ny + (1998 : ℝ) • y)) =
        (1999 : ℝ) • (x - y) + (nx - ny) := by
      simp only [A, B, Pi.zero_apply, id_eq, zero_add]; module
    have hrpow4 : ‖x - y‖ ^ (4 : ℝ) = (‖x - y‖ ^ 2) * (‖x - y‖ ^ 2) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hsub_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hrpow4]
    nlinarith [sq_nonneg ‖x - y‖]
  have hupm := hum.isPowerUniformlyPseudoMonotone
  have hbase : IsAFBFBaseSplitting A B C 1 1 19980 2 2 2 a b c :=
    { dom_nonempty := hdom ▸ hD_ne, dom_closed := hdom ▸ hD_closed, dom_convex := hdom ▸ hD_conv
      maximalMonotone_C := hC_max, continuousOn_A := continuous_const.continuousOn
      pos_LB := zero_lt_one, lipschitz_B := fun _ _ _ _ ↦ by simp [B]
      pos_ζ := zero_lt_one, pos_τ := by norm_num, resolvent_growth := hres
      pos_μ := zero_lt_two, μ_le_two := le_rfl, two_le_θ := le_rfl, two_le_β := le_rfl
      gen_lipschitz_A := isGeneralizedLipschitzOn_iff.mpr
        ⟨continuous_const, continuous_const, continuous_const, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
          fun _ ↦ le_rfl, fun _ _ _ _ ↦ by simp [A, a, b, c]⟩ }
  have hstand := hbase.toStanding_of_isPowerUniformlyMonotone hum
  have hz0 : (0 : E) ∈ zeroSet (threeOpSum A B C) := by
    rw [mem_zeroSet_threeOpSum_iff]; simp only [A, B, Pi.zero_apply, id_eq, add_zero, neg_zero]
    exact ⟨0, VariationalAnalysis.zero_mem_convexNormalCone
      (Metric.mem_closedBall_self (by norm_num)), 0, by simp, add_zero 0⟩
  have hzero_eq : zeroSet (threeOpSum A B C) = {0} :=
    Set.Subset.antisymm (fun z hz ↦ hupm.subsingleton_zeroSet hz hz0)
      (Set.singleton_subset_iff.mpr hz0)
  have hx₀_dom : x₀ ∈ effectiveDomain C := by
    rw [hdom, Metric.mem_closedBall, dist_zero_right, hx₀_norm]
  have hstep : IsStepsizeChoice1 A B C 1 1 19980 2 2 a b c (1 / 2) (1 / 2) 1 α γ x₀ :=
    isStepsizeChoice1_exact A B C 1 1 19980 2 2 a b c (by norm_num) le_rfl (by norm_num)
      zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) x₀
  have hη : stepsizeEta 1 (1 / 2) = 1 / 2 := by
    rw [stepsizeEta_def, show (1 / 2 : ℝ) / (2 * 1 ^ 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hγ_eq : ∀ k, γ k = 1 / 2 := fun k ↦ by
    have hfix := afbfAdaptiveGamma_eq_stepGamma A B C
      (fun j x ↦ afbfBarGamma1 A B 1 1 19980 a b c 2 2 (α j) x) x₀ k
    change γ k = afbfBarGamma1 A B 1 1 19980 a b c 2 2 (α k) (afbfIter A B C γ x₀ k) at hfix
    rw [hfix, afbfBarGamma1_apply,
      stepsize1Root_eq_stepsizeEta_of_zero_coeffs _ 2 2 zero_lt_one (by norm_num), hη]
  have hFejer := isFejerMonotone_afbfIter_stepsize1 hstand hx₀_dom hstep
  have hx_norm_le : ∀ k, ‖afbfIter A B C γ x₀ k‖ ≤ 10 := fun k ↦ by
    have hdist : ∀ j, dist (afbfIter A B C γ x₀ j) 0 ≤ dist (afbfIter A B C γ x₀ 0) 0 := by
      intro j; induction j with
      | zero => exact le_rfl
      | succ m ih => exact (hFejer 0 hz0 m).trans ih
    simpa only [dist_zero_right, afbfIter_zero, hx₀_norm] using hdist k
  have hp_eq : ∀ k, afbfPSeq A B C γ x₀ k = (1 / 2000 : ℝ) • afbfIter A B C γ x₀ k := fun k ↦ by
    set xk := afbfIter A B C γ x₀ k
    rw [afbfPSeq_apply, afbfBackward_apply, hγ_eq k, afbfForward_apply]
    have hzk : xk - (1 / 2 : ℝ) • (A xk + B xk) = (1 / 2 : ℝ) • xk := by
      simp only [A, B, Pi.zero_apply, id_eq, zero_add]; module
    rw [hzk, resolvent_normalCone_add_smul_id hD_ne hD_closed hD_conv (by norm_num) hC_max
      (by norm_num), show (1 + 1998 * (1 / 2 : ℝ))⁻¹ • ((1 / 2 : ℝ) • xk) = (1 / 2000 : ℝ) • xk
      by rw [smul_smul]; norm_num]
    exact Metric.nearestPointProj_of_mem (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hx_norm_le k])
  have hp_le : ∀ k, ‖afbfPSeq A B C γ x₀ k - 0‖ ≤ 1 / 200 := fun k ↦ by
    rw [sub_zero, hp_eq k, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hx_norm_le k]
  have hp0_eq : ‖afbfPSeq A B C γ x₀ 0 - 0‖ = 1 / 200 := by
    rw [sub_zero, hp_eq 0, afbfIter_zero, norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm]
    norm_num
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - 0‖) :=
    ⟨1 / 200, by rintro _ ⟨k, rfl⟩; exact hp_le k⟩
  have hR_eq : R = 1 / 200 := le_antisymm (ciSup_le hp_le) (hp0_eq ▸ le_ciSup hbdd 0)
  have hx1_norm : ‖afbfIter A B C γ x₀ 1 - 0‖ = 2001 / 400 := by
    have hp0_vec : afbfBackward A B C (γ 0) x₀ = (1 / 2000 : ℝ) • x₀ := by
      simpa only [afbfPSeq_apply, afbfIter_zero] using hp_eq 0
    have hsh : afbfShadow A B C (γ 0) x₀ = (2001 / 4000 : ℝ) • x₀ := by
      rw [afbfShadow_apply, afbfExtragrad_apply, afbfForward_apply, hp0_vec, hγ_eq 0]
      simp only [A, B, Pi.zero_apply, id_eq, zero_add]; module
    have hsh_mem : (2001 / 4000 : ℝ) • x₀ ∈ effectiveDomain C := by
      rw [hdom, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num), hx₀_norm]; norm_num
    rw [sub_zero, afbfIter_succ, afbfIter_zero, afbfStep_apply, hsh,
      Metric.nearestPointProj_of_mem hsh_mem, norm_smul, Real.norm_of_nonneg (by norm_num),
      hx₀_norm]; norm_num
  have hmin_mem : stepsize1MinBound 1 (1 / 2) 1 (1 / 10) (1 / 10) (1 / 10) 2 2 (1 / 2) ∈
      Icc (2 / 5 : ℝ) (1 / 2) := by
    rw [stepsize1MinBound_def, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero,
      show (1 / 2 : ℝ) / (2 * (1 ^ 2 + 1 / 10 + 1 / 10 * 1 + 1 / 10 * 1)) = 5 / 26 by norm_num]
    have hlo : (2 / 5 : ℝ) ≤ Real.sqrt (5 / 26) := by
      rw [show (2 / 5 : ℝ) = Real.sqrt ((2 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hhi : Real.sqrt (5 / 26) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact ⟨le_min (by norm_num) hlo, (min_le_right _ _).trans hhi⟩
  refine ⟨hstand, hum, hupm, hzero_eq, hx₀_dom, hstep, hγ_eq, hbdd, hR_eq, hx1_norm,
    hmin_mem, fun γMin hγMin ↦ ?_⟩
  have hγMin_pos : 0 < γMin := (by norm_num : (0 : ℝ) < 2 / 5).trans_le hγMin.1
  have hR_pos : 0 < R := by rw [hR_eq]; norm_num
  refine ⟨uniformRateR_pos (by norm_num) hγMin_pos (by norm_num) hR_pos 4,
    uniformRateR_lt_one (by norm_num) γMin (1999 / 200) R 4, ?_⟩
  have hrBar_ge : 2 / 5 ≤ uniformSublinearBarR (1 / 2) γMin (1999 / 200) R 4 := by
    rw [uniformSublinearBarR_eq_div_min hR_pos, hR_eq,
      show (1 - (1 / 2 : ℝ)) / (1 / 200 : ℝ) ^ ((4 : ℝ) - 2) = 20000 by norm_num,
      show (2 : ℝ) ^ ((4 : ℝ) - 1) = 8 by norm_num,
      min_eq_right (by linarith [hγMin.2] : γMin * (1999 / 200) ≤ 20000)]
    linarith [hγMin.1]
  have hbase_ge : (25 : ℝ) ≤ ((((4 : ℝ) - 2) / 2) *
      uniformSublinearBarR (1 / 2) γMin (1999 / 200) R 4 *
      ‖x₀ - 0‖ ^ ((4 : ℝ) - 2) * (1 : ℝ) + 1) := by
    rw [sub_zero, hx₀_norm]; norm_num at hrBar_ge ⊢; linarith
  have hrpow_ge : (5 : ℝ) ≤ ((((4 : ℝ) - 2) / 2) *
      uniformSublinearBarR (1 / 2) γMin (1999 / 200) R 4 *
      ‖x₀ - 0‖ ^ ((4 : ℝ) - 2) * (1 : ℝ) + 1) ^ (1 / ((4 : ℝ) - 2)) := by
    have h25 : ((25 : ℝ) ^ (1 / ((4 : ℝ) - 2))) = 5 := by
      rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h25 ▸ Real.rpow_le_rpow (by norm_num) hbase_ge (by norm_num)
  have hlhs_le : ‖x₀ - 0‖ /
      ((((4 : ℝ) - 2) / 2) * uniformSublinearBarR (1 / 2) γMin (1999 / 200) R 4 *
        ‖x₀ - 0‖ ^ ((4 : ℝ) - 2) * (1 : ℝ) + 1) ^ (1 / ((4 : ℝ) - 2)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    rw [sub_zero, hx₀_norm] at hrpow_ge ⊢; linarith
  rw [hx1_norm]; linarith

end Discrepancy4Counterexamples

/-! ### Linear and Sublinear Convergence Rates Under Star-Power and Uniform Pseudo-Monotonicity -/

section UniformPseudoMonotoneRates

private lemma add_rpow_le_two_rpow_mul {q s t : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + t) ^ q ≤ (2 : ℝ) ^ (q - 1) * (s ^ q + t ^ q) := by
  have hcvx := (convexOn_rpow hq).2 (mem_Ici.mpr hs) (mem_Ici.mpr ht)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcvx
  rw [show (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * t = (s + t) / 2 by ring,
    Real.div_rpow (add_nonneg hs ht) zero_le_two q,
    div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two q)] at hcvx
  have hpow : (2 : ℝ) ^ q * (1 / 2) = (2 : ℝ) ^ (q - 1) := by
    rw [Real.rpow_sub zero_lt_two q 1, Real.rpow_one]; ring
  calc (s + t) ^ q ≤ ((1 / 2 : ℝ) * s ^ q + (1 / 2 : ℝ) * t ^ q) * (2 : ℝ) ^ q := hcvx
    _ = ((2 : ℝ) ^ q * (1 / 2)) * (s ^ q + t ^ q) := by ring
    _ = (2 : ℝ) ^ (q - 1) * (s ^ q + t ^ q) := by rw [hpow]

section HilbertParameterizedRates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Master one-step descent under $(q, \nu)$-star-power monotonicity on
`zeroSet (threeOpSum A B C)` and `IsStepsizeChoice1` ($\mu = 2$, $\gamma_{\min} \le \gamma_k$):
$\|x_{k+1} - \bar{z}\|^2 \le \|x_k - \bar{z}\|^2 - (1 - \alpha_{\max}) \|x_k - p_k\|^2 -
2 \gamma_{\min} \nu \|p_k - \bar{z}\|^q$. -/
theorem norm_afbfIter_succ_sub_sq_le_of_starPowerMonotone {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hstar : SatisfiesStarPowerMonotoneOn q ν (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {γMin : ℝ} (hγ_lb : ∀ j, γMin ≤ γ j) (k : ℕ) :
    ‖afbfIter A B C γ x₀ (k + 1) - zBar‖ ^ 2 ≤
      ‖afbfIter A B C γ x₀ k - zBar‖ ^ 2 -
        (1 - αMax) * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 -
        2 * γMin * ν * ‖afbfPSeq A B C γ x₀ k - zBar‖ ^ q := by
  have hγk_pos : 0 < γ k := hstep.gamma_pos hBase k
  have hlip := hstep.mul_sq_norm_forward_diff_le hBase hx₀ k
  rw [afbfPSeq_apply] at hlip
  have hdesc := norm_afbfStep_sub_sq_le_of_lipschitz_step hBase.dom_closed hBase.dom_convex
    (zeroSet_threeOpSum_subset_effectiveDomain A B C hzBar) hγk_pos hlip
  have hin := hstar.2.2 hzBar (afbfResidualSeq_mem_threeOpSum A B hBase.maximalMonotone_C x₀
    hγk_pos)
  have hα_term : (1 - αMax) * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 ≤
      (1 - α k) * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [(hstep.α_mem k).2]) (sq_nonneg _)
  have hγ_term : 2 * γMin * ν * ‖afbfPSeq A B C γ x₀ k - zBar‖ ^ q ≤
      2 * γ k * ⟪afbfResidualSeq A B C γ x₀ k, afbfPSeq A B C γ x₀ k - zBar⟫_ℝ := by
    calc 2 * γMin * ν * ‖afbfPSeq A B C γ x₀ k - zBar‖ ^ q
        ≤ 2 * γ k * (ν * ‖afbfPSeq A B C γ x₀ k - zBar‖ ^ q) := by
          rw [← mul_assoc (2 * γ k)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [hγ_lb k]) hstar.2.1.le)
            (Real.rpow_nonneg (norm_nonneg _) q)
      _ ≤ 2 * γ k * ⟪afbfResidualSeq A B C γ x₀ k, afbfPSeq A B C γ x₀ k - zBar⟫_ℝ :=
          mul_le_mul_of_nonneg_left hin (by positivity)
  rw [afbfIter_succ]; rw [← afbfPSeq_apply, ← afbfResidualSeq_apply] at hdesc; linarith

/-- One-step descent under $(q, \nu)$-power-uniform pseudo-monotonicity of `threeOpSum A B C` and
`IsStepsizeChoice1` ($\mu = 2$, $\gamma_{\min} \le \gamma_k$):
$\|x_{k+1} - \bar{z}\|^2 \le \|x_k - \bar{z}\|^2 - (1 - \alpha_{\max}) \|x_k - p_k\|^2 -
\gamma_{\min} \nu \|p_k - \bar{z}\|^q$. -/
theorem norm_afbfIter_succ_sub_sq_le_of_isPowerUniformlyPseudoMonotone {A B : H → H}
    {C : H → Set H} {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {γMin : ℝ} (hγ_lb : ∀ j, γMin ≤ γ j) (k : ℕ) :
    ‖afbfIter A B C γ x₀ (k + 1) - zBar‖ ^ 2 ≤
      ‖afbfIter A B C γ x₀ k - zBar‖ ^ 2 -
        (1 - αMax) * ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ^ 2 -
        γMin * ν * ‖afbfPSeq A B C γ x₀ k - zBar‖ ^ q := by
  have hd := norm_afbfIter_succ_sub_sq_le_of_starPowerMonotone hBase
    hupm.satisfiesStarPowerMonotoneOn_zeroSet hzBar hx₀ hstep hγ_lb k
  linarith [show 2 * γMin * (ν / 2) * ‖afbfPSeq A B C γ x₀ k - zBar‖ ^ q =
    γMin * ν * ‖afbfPSeq A B C γ x₀ k - zBar‖ ^ q by ring]

/-- Dimension-free linear convergence rate for $q \in [1, 2]$ under $(q, \nu)$-star-power
monotonicity on `zeroSet (threeOpSum A B C)`: for any positive envelope $R > 0$ bounding
$\|p_k - \bar{z}\| \le R$ and stepsize lower bound $0 < \gamma_{\min} \le \gamma_k$,
$\|x_k - \bar{z}\| \le (1 - r / 2)^{k / 2} \|x_0 - \bar{z}\|$ with
$r = \mathrm{uniformRateR}(\alpha_{\max}, \gamma_{\min}, 2 \nu, R, q)$. -/
theorem norm_afbfIter_sub_le_linear_of_starPowerMonotone {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_le : q ≤ 2)
    (hstar : SatisfiesStarPowerMonotoneOn q ν (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {γMin R : ℝ} (hγMin_pos : 0 < γMin) (hγ_lb : ∀ j, γMin ≤ γ j)
    (hR_pos : 0 < R) (hp_bd : ∀ j, ‖afbfPSeq A B C γ x₀ j - zBar‖ ≤ R) (k : ℕ) :
    ‖afbfIter A B C γ x₀ k - zBar‖ ≤
      (1 - uniformRateR αMax γMin (2 * ν) R q / 2) ^ ((k : ℝ) / 2) * ‖x₀ - zBar‖ := by
  set r := uniformRateR αMax γMin (2 * ν) R q
  have h2ν_pos : 0 < 2 * ν := mul_pos zero_lt_two hstar.2.1
  have hr_pos : 0 < r := uniformRateR_pos hstep.αMax_lt_one hγMin_pos h2ν_pos hR_pos q
  have hr_lt : r < 1 :=
    uniformRateR_lt_one (hstep.pos_αMin.trans_le hstep.αMin_le_αMax) γMin (2 * ν) R q
  have hbase_pos : 0 < 1 - r / 2 := by linarith
  have hstep_sq : ∀ j : ℕ, ‖afbfIter A B C γ x₀ (j + 1) - zBar‖ ^ 2 ≤
      (1 - r / 2) * ‖afbfIter A B C γ x₀ j - zBar‖ ^ 2 := fun j ↦ by
    have hdesc := norm_afbfIter_succ_sub_sq_le_of_starPowerMonotone hBase hstar hzBar hx₀ hstep
      hγ_lb j
    set t := ‖afbfPSeq A B C γ x₀ j - zBar‖
    have ht_rpow : R ^ (q - 2) * t ^ 2 ≤ t ^ q := by
      rcases eq_or_lt_of_le (norm_nonneg (afbfPSeq A B C γ x₀ j - zBar)) with ht0 | ht_pos
      · change 0 = t at ht0; rw [← ht0, Real.zero_rpow (by linarith [hstar.1] : q ≠ 0)]; simp
      · have hinv : R ^ (q - 2) ≤ t ^ (q - 2) := by
          rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg hR_pos.le, Real.rpow_neg ht_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
            (Real.rpow_le_rpow ht_pos.le (hp_bd j) (by linarith))
        calc R ^ (q - 2) * t ^ 2 ≤ t ^ (q - 2) * t ^ 2 :=
              mul_le_mul_of_nonneg_right hinv (sq_nonneg t)
          _ = t ^ q := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; push_cast; ring
    have hmin_le : r * (‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 + t ^ 2) ≤
        (1 - αMax) * ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 +
          2 * γMin * ν * t ^ q := by
      have h1 := mul_le_mul_of_nonneg_right
        (min_le_left (1 - αMax) (γMin * (2 * ν) * R ^ (q - 2)))
        (sq_nonneg ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖)
      have h2 := mul_le_mul_of_nonneg_right
        (min_le_right (1 - αMax) (γMin * (2 * ν) * R ^ (q - 2))) (sq_nonneg t)
      have h3 := mul_le_mul_of_nonneg_left ht_rpow (mul_pos hγMin_pos h2ν_pos).le
      dsimp only [r]; rw [uniformRateR_apply]; linarith
    have htri_sq : ‖afbfIter A B C γ x₀ j - zBar‖ ^ 2 ≤
        2 * (‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ^ 2 + t ^ 2) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le_norm_sub_add_norm_sub (afbfIter A B C γ x₀ j) (afbfPSeq A B C γ x₀ j) zBar) 2
      nlinarith [sq_nonneg (‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ - t)]
    linarith [mul_le_mul_of_nonneg_left htri_sq (half_pos hr_pos).le]
  have hind : ‖afbfIter A B C γ x₀ k - zBar‖ ^ 2 ≤ (1 - r / 2) ^ k * ‖x₀ - zBar‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ m ih =>
      calc ‖afbfIter A B C γ x₀ (m + 1) - zBar‖ ^ 2
          ≤ (1 - r / 2) * ‖afbfIter A B C γ x₀ m - zBar‖ ^ 2 := hstep_sq m
        _ ≤ (1 - r / 2) * ((1 - r / 2) ^ m * ‖x₀ - zBar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih hbase_pos.le
        _ = (1 - r / 2) ^ (m + 1) * ‖x₀ - zBar‖ ^ 2 := by rw [pow_succ']; ring
  have hrhs_sq : ((1 - r / 2) ^ ((k : ℝ) / 2) * ‖x₀ - zBar‖) ^ 2 =
      (1 - r / 2) ^ k * ‖x₀ - zBar‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 - r / 2) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul hbase_pos.le, show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hrhs_nn : 0 ≤ (1 - r / 2) ^ ((k : ℝ) / 2) * ‖x₀ - zBar‖ :=
    mul_nonneg (Real.rpow_nonneg hbase_pos.le _) (norm_nonneg _)
  nlinarith [norm_nonneg (afbfIter A B C γ x₀ k - zBar)]

/-- Dimension-free linear convergence rate for $q \in [1, 2]$ under $(q, \nu)$-power-uniform
pseudo-monotonicity of `threeOpSum A B C`: for any $R > 0$ with $\|p_k - \bar{z}\| \le R$ and
$0 < \gamma_{\min} \le \gamma_k$,
$\|x_k - \bar{z}\| \le (1 - r / 2)^{k / 2} \|x_0 - \bar{z}\|$. -/
theorem norm_afbfIter_sub_le_linear_of_isPowerUniformlyPseudoMonotone {A B : H → H}
    {C : H → Set H} {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c) (hq_le : q ≤ 2)
    (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {γMin R : ℝ} (hγMin_pos : 0 < γMin) (hγ_lb : ∀ j, γMin ≤ γ j)
    (hR_pos : 0 < R) (hp_bd : ∀ j, ‖afbfPSeq A B C γ x₀ j - zBar‖ ≤ R) (k : ℕ) :
    ‖afbfIter A B C γ x₀ k - zBar‖ ≤
      (1 - uniformRateR αMax γMin ν R q / 2) ^ ((k : ℝ) / 2) * ‖x₀ - zBar‖ := by
  simpa only [mul_div_cancel₀ ν two_ne_zero] using
    norm_afbfIter_sub_le_linear_of_starPowerMonotone hBase hq_le
      hupm.satisfiesStarPowerMonotoneOn_zeroSet hzBar hx₀ hstep hγMin_pos hγ_lb hR_pos hp_bd k

/-- Dimension-free sublinear convergence rate for $q > 2$ under $(q, \nu)$-star-power monotonicity
on `zeroSet (threeOpSum A B C)`: for any positive envelope $R > 0$ bounding $\|x_k - p_k\| \le R$
and any $0 < \gamma_{\min} \le \gamma_k$,
$\|x_k - \bar{z}\| \le \|x_0 - \bar{z}\| / (((q - 2) / 2) \bar{r} \|x_0 - \bar{z}\|^{q - 2} k +
1)^{1 / (q - 2)}$ with $\bar{r} = \mathrm{uniformSublinearBarR}(\alpha_{\max}, \gamma_{\min},
2 \nu, R, q)$. -/
theorem norm_afbfIter_sub_le_sublinear_of_starPowerMonotone {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_gt : 2 < q)
    (hstar : SatisfiesStarPowerMonotoneOn q ν (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {γMin R : ℝ} (hγMin_pos : 0 < γMin) (hγ_lb : ∀ j, γMin ≤ γ j)
    (hR_pos : 0 < R) (hxp_bd : ∀ j, ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ≤ R)
    (k : ℕ) :
    ‖afbfIter A B C γ x₀ k - zBar‖ ≤
      ‖x₀ - zBar‖ /
        (((q - 2) / 2) * uniformSublinearBarR αMax γMin (2 * ν) R q *
          ‖x₀ - zBar‖ ^ (q - 2) * (k : ℝ) + 1) ^ (1 / (q - 2)) := by
  set rBar := uniformSublinearBarR αMax γMin (2 * ν) R q
  have h2ν_pos : 0 < 2 * ν := mul_pos zero_lt_two hstar.2.1
  have hq2_pos : 0 < q - 2 := sub_pos.mpr hq_gt
  have hrBar_pos : 0 < rBar :=
    uniformSublinearBarR_pos hstep.αMax_lt_one hγMin_pos h2ν_pos hR_pos q
  have hstep_q : ∀ j : ℕ, ‖afbfIter A B C γ x₀ (j + 1) - zBar‖ ^ 2 ≤
      ‖afbfIter A B C γ x₀ j - zBar‖ ^ 2 - rBar * ‖afbfIter A B C γ x₀ j - zBar‖ ^ q := fun j ↦ by
    have hdesc := norm_afbfIter_succ_sub_sq_le_of_starPowerMonotone hBase hstar hzBar hx₀ hstep
      hγ_lb j
    set u := ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖
    set t := ‖afbfPSeq A B C γ x₀ j - zBar‖
    have hRq_pos : 0 < R ^ (q - 2) := Real.rpow_pos_of_pos hR_pos _
    have hu_rpow : ((1 - αMax) / R ^ (q - 2)) * u ^ q ≤ (1 - αMax) * u ^ 2 := by
      rcases eq_or_lt_of_le (norm_nonneg (afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j)) with
        hu0 | hu_pos
      · change 0 = u at hu0; rw [← hu0, Real.zero_rpow (by linarith : q ≠ 0)]; simp
      · have hle : u ^ q ≤ R ^ (q - 2) * u ^ 2 := by
          calc u ^ q = u ^ (q - 2) * u ^ 2 := by
                rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; congr 1; push_cast; ring
            _ ≤ R ^ (q - 2) * u ^ 2 :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu_pos.le (hxp_bd j) hq2_pos.le)
                  (sq_nonneg u)
        have hdiv : u ^ q / R ^ (q - 2) ≤ u ^ 2 := (div_le_iff₀ hRq_pos).mpr (by linarith)
        have hm := mul_le_mul_of_nonneg_left hdiv (sub_pos.mpr hstep.αMax_lt_one).le
        rwa [← mul_div_assoc, mul_div_right_comm] at hm
    set m := min ((1 - αMax) / R ^ (q - 2)) (γMin * (2 * ν))
    have hm_pos : 0 < m := lt_min (div_pos (sub_pos.mpr hstep.αMax_lt_one) hRq_pos)
      (mul_pos hγMin_pos h2ν_pos)
    have hm_le : m * (u ^ q + t ^ q) ≤ (1 - αMax) * u ^ 2 + 2 * γMin * ν * t ^ q := by
      have hu_nn : 0 ≤ u := norm_nonneg _
      have ht_nn : 0 ≤ t := norm_nonneg _
      have h1 := mul_le_mul_of_nonneg_right
        (min_le_left ((1 - αMax) / R ^ (q - 2)) (γMin * (2 * ν))) (Real.rpow_nonneg hu_nn q)
      have h2 := mul_le_mul_of_nonneg_right
        (min_le_right ((1 - αMax) / R ^ (q - 2)) (γMin * (2 * ν))) (Real.rpow_nonneg ht_nn q)
      linarith
    have htri_q : ‖afbfIter A B C γ x₀ j - zBar‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * (u ^ q + t ^ q) :=
      (Real.rpow_le_rpow (norm_nonneg _)
        (norm_sub_le_norm_sub_add_norm_sub (afbfIter A B C γ x₀ j) (afbfPSeq A B C γ x₀ j) zBar)
        (by linarith)).trans (add_rpow_le_two_rpow_mul (by linarith) (norm_nonneg _)
          (norm_nonneg _))
    have hrBar_q : rBar * ‖afbfIter A B C γ x₀ j - zBar‖ ^ q ≤ m * (u ^ q + t ^ q) := by
      have h2q_pos : 0 < (2 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos zero_lt_two _
      rw [show rBar = m / (2 : ℝ) ^ (q - 1) from
        uniformSublinearBarR_eq_div_min hR_pos αMax γMin (2 * ν) q]
      calc (m / (2 : ℝ) ^ (q - 1)) * ‖afbfIter A B C γ x₀ j - zBar‖ ^ q
          ≤ (m / (2 : ℝ) ^ (q - 1)) * ((2 : ℝ) ^ (q - 1) * (u ^ q + t ^ q)) :=
            mul_le_mul_of_nonneg_left htri_q (div_pos hm_pos h2q_pos).le
        _ = m * (u ^ q + t ^ q) := by field_simp [h2q_pos.ne']
    linarith
  set ζ' : ℝ := (q - 2) / 2
  have hζ'_pos : 0 < ζ' := by dsimp only [ζ']; positivity
  set cScale : ℝ := rBar ^ (2 / (q - 2))
  have hc_pos : 0 < cScale := Real.rpow_pos_of_pos hrBar_pos _
  set Δ : ℕ → ℝ := fun j ↦ cScale * ‖afbfIter A B C γ x₀ j - zBar‖ ^ 2
  have hΔ_nn : ∀ j, 0 ≤ Δ j := fun j ↦ mul_nonneg hc_pos.le (sq_nonneg _)
  have hΔ_rec : ∀ j, Δ j ^ (ζ' + 1) ≤ Δ j - Δ (j + 1) := fun j ↦ by
    set w := ‖afbfIter A B C γ x₀ j - zBar‖
    have hc_pow : cScale ^ (q / 2) = cScale * rBar := by
      dsimp only [cScale]
      rw [← Real.rpow_mul hrBar_pos.le,
        show (2 / (q - 2)) * (q / 2) = 2 / (q - 2) + 1 by field_simp [hq2_pos.ne']; ring,
        Real.rpow_add hrBar_pos, Real.rpow_one]
    have hw_pow : (w ^ 2) ^ (q / 2) = w ^ q := by
      rw [← Real.rpow_two w, ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (q / 2) = q by ring]
    have hlhs : Δ j ^ (ζ' + 1) = cScale * (rBar * w ^ q) := by
      dsimp only [Δ]
      rw [show ζ' + 1 = q / 2 by dsimp only [ζ']; ring, Real.mul_rpow hc_pos.le (sq_nonneg w),
        hc_pow, hw_pow]
      ring
    rw [hlhs]; dsimp only [Δ]; linarith [mul_le_mul_of_nonneg_left (hstep_q j) hc_pos.le]
  have hrec_bd := (sublinear_recurrence_bound hζ'_pos hΔ_nn hΔ_rec).2.1 k
  have hΔ0_ζ : Δ 0 ^ ζ' = rBar * ‖x₀ - zBar‖ ^ (q - 2) := by
    dsimp only [Δ, ζ', cScale]
    rw [afbfIter_zero, Real.mul_rpow hc_pos.le (sq_nonneg _), ← Real.rpow_mul hrBar_pos.le,
      show (2 / (q - 2)) * ((q - 2) / 2) = 1 by field_simp [hq2_pos.ne'], Real.rpow_one,
      ← Real.rpow_two ‖x₀ - zBar‖, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℝ) * ((q - 2) / 2) = q - 2 by ring]
  have h1div : 1 / ζ' = 2 / (q - 2) := by dsimp only [ζ']; field_simp [hq2_pos.ne']
  set Dk : ℝ := ζ' * (rBar * ‖x₀ - zBar‖ ^ (q - 2)) * (k : ℝ) + 1
  have hDk_pos : 0 < Dk := by dsimp only [Dk]; positivity
  rw [hΔ0_ζ, h1div] at hrec_bd; dsimp only [Δ] at hrec_bd
  rw [afbfIter_zero, mul_div_assoc] at hrec_bd
  have hsq_bd : ‖afbfIter A B C γ x₀ k - zBar‖ ^ 2 ≤ (‖x₀ - zBar‖ / Dk ^ (1 / (q - 2))) ^ 2 := by
    have h1 := le_of_mul_le_mul_left hrec_bd hc_pos
    have hDk_sq : (Dk ^ (1 / (q - 2))) ^ 2 = Dk ^ (2 / (q - 2)) := by
      rw [← Real.rpow_natCast (Dk ^ (1 / (q - 2))) 2, ← Real.rpow_mul hDk_pos.le]
      congr 1; push_cast; ring
    rw [div_pow, hDk_sq]; exact h1
  have hrhs_nn : 0 ≤ ‖x₀ - zBar‖ / Dk ^ (1 / (q - 2)) :=
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg hDk_pos.le _)
  have hfin : ‖afbfIter A B C γ x₀ k - zBar‖ ≤ ‖x₀ - zBar‖ / Dk ^ (1 / (q - 2)) := by
    nlinarith [norm_nonneg (afbfIter A B C γ x₀ k - zBar)]
  simpa only [Dk, ζ', mul_assoc] using hfin

/-- Dimension-free sublinear convergence rate for $q > 2$ under $(q, \nu)$-power-uniform
pseudo-monotonicity of `threeOpSum A B C`: for any $R > 0$ bounding $\|x_k - p_k\| \le R$ and any
$0 < \gamma_{\min} \le \gamma_k$,
$\|x_k - \bar{z}\| \le \|x_0 - \bar{z}\| / (((q - 2) / 2) \bar{r} \|x_0 - \bar{z}\|^{q - 2} k +
1)^{1 / (q - 2)}$. -/
theorem norm_afbfIter_sub_le_sublinear_of_isPowerUniformlyPseudoMonotone {A B : H → H}
    {C : H → Set H} {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c) (hq_gt : 2 < q)
    (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀)
    {γMin R : ℝ} (hγMin_pos : 0 < γMin) (hγ_lb : ∀ j, γMin ≤ γ j)
    (hR_pos : 0 < R) (hxp_bd : ∀ j, ‖afbfIter A B C γ x₀ j - afbfPSeq A B C γ x₀ j‖ ≤ R)
    (k : ℕ) :
    ‖afbfIter A B C γ x₀ k - zBar‖ ≤
      ‖x₀ - zBar‖ /
        (((q - 2) / 2) * uniformSublinearBarR αMax γMin ν R q *
          ‖x₀ - zBar‖ ^ (q - 2) * (k : ℝ) + 1) ^ (1 / (q - 2)) := by
  simpa only [mul_div_cancel₀ ν two_ne_zero] using
    norm_afbfIter_sub_le_sublinear_of_starPowerMonotone hBase hq_gt
      hupm.satisfiesStarPowerMonotoneOn_zeroSet hzBar hx₀ hstep hγMin_pos hγ_lb hR_pos hxp_bd k

/-- Trajectory boundedness of $\|p_k - \bar{z}\|$ and $\|x_k - p_k\|$, and simultaneous domination
by $R = \max(1, \|x_0 - \bar{z}\| + \sup_k \|p_k - \bar{z}\|)$, on any complete real inner product
space under $0$-weak Minty and `IsStepsizeChoice1`. -/
theorem bddAbove_range_norm_afbfPSeq_sub_and_iter_sub {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hwm : SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    {zBar x₀ : H} (hzBar : zBar ∈ zeroSet (threeOpSum A B C)) (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
      (let S := ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖
      let R := max 1 (‖x₀ - zBar‖ + S)
      0 ≤ S ∧ 0 < R ∧ (∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ S) ∧
        (∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ R) ∧
        ∀ k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ R) := by
  have hFejer := isFejerMonotone_afbfIter_of_weakMinty_zero_stepsize1 hBase hwm hx₀ hstep
  have hx_bd : ∀ k, ‖afbfIter A B C γ x₀ k - zBar‖ ≤ ‖x₀ - zBar‖ := fun k ↦ by
    have hd : ∀ j, dist (afbfIter A B C γ x₀ j) zBar ≤ dist (afbfIter A B C γ x₀ 0) zBar := by
      intro j; induction j with
      | zero => exact le_rfl
      | succ m ih => exact (hFejer zBar hzBar m).trans ih
    simpa only [dist_eq_norm, afbfIter_zero] using hd k
  obtain ⟨hsumm, htsum⟩ := summable_afbfIter_sub_afbfPSeq_sq_of_weakMinty_zero_stepsize1
    hBase hwm hzBar hx₀ hstep
  have hxp_bd : ∀ k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤
      ‖x₀ - zBar‖ / Real.sqrt (1 - αMax) := fun k ↦ by
    have hsqrt := Real.sqrt_le_sqrt ((hsumm.le_tsum k fun _ _ ↦ sq_nonneg _).trans htsum)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) := by
    refine ⟨‖x₀ - zBar‖ + ‖x₀ - zBar‖ / Real.sqrt (1 - αMax), ?_⟩
    rintro _ ⟨k, rfl⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (afbfPSeq A B C γ x₀ k)
      (afbfIter A B C γ x₀ k) zBar
    rw [norm_sub_rev (afbfPSeq A B C γ x₀ k) (afbfIter A B C γ x₀ k)] at htri
    exact htri.trans (by linarith [hx_bd k, hxp_bd k])
  refine ⟨hbdd, ?_⟩
  intro S R
  have hS_le : ∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ S := fun k ↦ le_ciSup hbdd k
  have hp_R : ∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ R := fun k ↦
    (hS_le k).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_right _ _))
  have hxp_R : ∀ k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ R := fun k ↦ by
    have htri := norm_sub_le_norm_sub_add_norm_sub (afbfIter A B C γ x₀ k) zBar
      (afbfPSeq A B C γ x₀ k)
    rw [norm_sub_rev zBar] at htri
    exact (htri.trans (add_le_add (hx_bd k) (hS_le k))).trans (le_max_right _ _)
  exact ⟨(norm_nonneg _).trans (hS_le 0), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hS_le, hp_R, hxp_R⟩

end HilbertParameterizedRates

section ProperExistentialRates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- Linear convergence rate for $q \in [1, 2]$ on a proper real inner product space under
$(q, \nu)$-star-power monotonicity
$\langle \hat{w}, w - \bar{z} \rangle \ge \nu \|w - \bar{z}\|^q$ on `zeroSet (threeOpSum A B C)`
and `IsStepsizeChoice1`, producing the unique solution $\bar{z} \in \mathrm{zer}(A + B + C)$,
stepsize lower bound $\gamma_{\min} > 0$, and positive envelope $R > 0$ (equal to
$\sup_k \|p_k - \bar{z}\|$ whenever that supremum is positive). -/
theorem afbfStepsize1_starPowerMonotone_linear_rate {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_le : q ≤ 2)
    (hstar : SatisfiesStarPowerMonotoneOn q ν (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃! zBar : H, zBar ∈ zeroSet (threeOpSum A B C) ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        let S := ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖
        let R := if 0 < S then S else 1
        let r := uniformRateR αMax γMin (2 * ν) R q
        0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
          0 < R ∧ S ≤ R ∧ (0 < S → R = S) ∧ 0 < r ∧ r < 1 ∧
          Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
          ∀ k : ℕ, ‖afbfIter A B C γ x₀ k - zBar‖ ≤
            (1 - r / 2) ^ ((k : ℝ) / 2) * ‖x₀ - zBar‖) := by
  have hwm := hstar.satisfiesWeakMintyOn_zero
  obtain ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, _, hγMin_pos, hγ_lb, _⟩ :=
    exists_stepsize1MinBound_of_weakMinty_zero hBase hwm hne hx₀ hstep
  obtain ⟨_, _, _, zBar, hzBar, hx_lim, _, _⟩ :=
    afbfStepsize1_convergence_of_weakMinty_zero hBase hwm hne hx₀ hstep
  obtain ⟨hbdd, _, _, hS_le, _, _⟩ :=
    bddAbove_range_norm_afbfPSeq_sub_and_iter_sub hBase hwm hzBar hx₀ hstep
  set S := ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖
  set R := if 0 < S then S else 1
  have hR_pos : 0 < R := by
    change 0 < if 0 < S then S else 1; split_ifs with hS <;> [exact hS; exact zero_lt_one]
  have hSR : S ≤ R := by
    change S ≤ if 0 < S then S else 1
    split_ifs with hS
    · exact le_rfl
    · linarith [not_lt.mp hS]
  have hp_R : ∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ R := fun k ↦ (hS_le k).trans hSR
  have h2ν_pos : 0 < 2 * ν := mul_pos zero_lt_two hstar.2.1
  set γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
  have hRS : 0 < S → R = S := fun hS ↦ by
    change (if 0 < S then S else 1) = S; split_ifs; rfl
  refine ⟨zBar, ⟨hzBar, R₁, R₂, R₃, hR₁, hR₂, hR₃, hγMin_pos, hγ_lb, hbdd, hR_pos, hSR, hRS,
    uniformRateR_pos hstep.αMax_lt_one hγMin_pos h2ν_pos hR_pos q,
    uniformRateR_lt_one (hstep.pos_αMin.trans_le hstep.αMin_le_αMax) γMin (2 * ν) R q, hx_lim,
    fun k ↦ norm_afbfIter_sub_le_linear_of_starPowerMonotone hBase hq_le hstar hzBar hx₀
      hstep hγMin_pos hγ_lb hR_pos hp_R k⟩,
    fun y ⟨hy, _⟩ ↦ hstar.subsingleton_zeroSet hy hzBar⟩

/-- Linear convergence rate for $q \in [1, 2]$ on a proper real inner product space under
$(q, \nu)$-power-uniform pseudo-monotonicity of `threeOpSum A B C` and `IsStepsizeChoice1`. -/
theorem afbfStepsize1_linear_rate_of_isPowerUniformlyPseudoMonotone {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_le : q ≤ 2) (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃! zBar : H, zBar ∈ zeroSet (threeOpSum A B C) ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        let S := ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖
        let R := if 0 < S then S else 1
        let r := uniformRateR αMax γMin ν R q
        0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
          0 < R ∧ S ≤ R ∧ (0 < S → R = S) ∧ 0 < r ∧ r < 1 ∧
          Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
          ∀ k : ℕ, ‖afbfIter A B C γ x₀ k - zBar‖ ≤
            (1 - r / 2) ^ ((k : ℝ) / 2) * ‖x₀ - zBar‖) := by
  simpa only [mul_div_cancel₀ ν two_ne_zero] using
    afbfStepsize1_starPowerMonotone_linear_rate hBase hq_le
      hupm.satisfiesStarPowerMonotoneOn_zeroSet hne hx₀ hstep

/-- Sublinear convergence rate for $q > 2$ on a proper real inner product space under
$(q, \nu)$-star-power monotonicity
$\langle \hat{w}, w - \bar{z} \rangle \ge \nu \|w - \bar{z}\|^q$ on `zeroSet (threeOpSum A B C)`
and `IsStepsizeChoice1`, producing the unique solution $\bar{z} \in \mathrm{zer}(A + B + C)$,
stepsize lower bound $\gamma_{\min} > 0$, and canonical positive envelope
$R = \max(1, \|x_0 - \bar{z}\| + \sup_k \|p_k - \bar{z}\|)$ bounding both $\|p_k - \bar{z}\|$ and
$\|x_k - p_k\|$. -/
theorem afbfStepsize1_starPowerMonotone_sublinear_rate {A B : H → H} {C : H → Set H}
    {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_gt : 2 < q)
    (hstar : SatisfiesStarPowerMonotoneOn q ν (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃! zBar : H, zBar ∈ zeroSet (threeOpSum A B C) ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        let R := max 1 (‖x₀ - zBar‖ + ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖)
        let r := uniformRateR αMax γMin (2 * ν) R q
        let rBar := uniformSublinearBarR αMax γMin (2 * ν) R q
        0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
          0 < R ∧ (∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ R) ∧
          (∀ k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ R) ∧
          0 < r ∧ r < 1 ∧ 0 < rBar ∧
          Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
          ∀ k : ℕ, ‖afbfIter A B C γ x₀ k - zBar‖ ≤
            ‖x₀ - zBar‖ / (((q - 2) / 2) * rBar * ‖x₀ - zBar‖ ^ (q - 2) * (k : ℝ) + 1) ^
              (1 / (q - 2))) := by
  have hwm := hstar.satisfiesWeakMintyOn_zero
  obtain ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, _, hγMin_pos, hγ_lb, _⟩ :=
    exists_stepsize1MinBound_of_weakMinty_zero hBase hwm hne hx₀ hstep
  obtain ⟨_, _, _, zBar, hzBar, hx_lim, _, _⟩ :=
    afbfStepsize1_convergence_of_weakMinty_zero hBase hwm hne hx₀ hstep
  obtain ⟨hbdd, _, hR_pos, _, hp_R, hxp_R⟩ :=
    bddAbove_range_norm_afbfPSeq_sub_and_iter_sub hBase hwm hzBar hx₀ hstep
  have h2ν_pos : 0 < 2 * ν := mul_pos zero_lt_two hstar.2.1
  set γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
  set R := max 1 (‖x₀ - zBar‖ + ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖)
  refine ⟨zBar, ⟨hzBar, R₁, R₂, R₃, hR₁, hR₂, hR₃, hγMin_pos, hγ_lb, hbdd, hR_pos, hp_R, hxp_R,
    uniformRateR_pos hstep.αMax_lt_one hγMin_pos h2ν_pos hR_pos q,
    uniformRateR_lt_one (hstep.pos_αMin.trans_le hstep.αMin_le_αMax) γMin (2 * ν) R q,
    uniformSublinearBarR_pos hstep.αMax_lt_one hγMin_pos h2ν_pos hR_pos q, hx_lim,
    fun k ↦ norm_afbfIter_sub_le_sublinear_of_starPowerMonotone hBase hq_gt hstar hzBar hx₀
      hstep hγMin_pos hγ_lb hR_pos hxp_R k⟩,
    fun y ⟨hy, _⟩ ↦ hstar.subsingleton_zeroSet hy hzBar⟩

/-- Sublinear convergence rate for $q > 2$ on a proper real inner product space under
$(q, \nu)$-power-uniform pseudo-monotonicity of `threeOpSum A B C` and `IsStepsizeChoice1`. -/
theorem afbfStepsize1_sublinear_rate_of_isPowerUniformlyPseudoMonotone {A B : H → H}
    {C : H → Set H} {LB ζ τ θ β q ν : ℝ} {a b c : H → ℝ}
    (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c) (hq_gt : 2 < q)
    (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain C)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃! zBar : H, zBar ∈ zeroSet (threeOpSum A B C) ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        let R := max 1 (‖x₀ - zBar‖ + ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖)
        let r := uniformRateR αMax γMin ν R q
        let rBar := uniformSublinearBarR αMax γMin ν R q
        0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
          0 < R ∧ (∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ R) ∧
          (∀ k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ R) ∧
          0 < r ∧ r < 1 ∧ 0 < rBar ∧
          Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
          ∀ k : ℕ, ‖afbfIter A B C γ x₀ k - zBar‖ ≤
            ‖x₀ - zBar‖ / (((q - 2) / 2) * rBar * ‖x₀ - zBar‖ ^ (q - 2) * (k : ℝ) + 1) ^
              (1 / (q - 2))) := by
  simpa only [mul_div_cancel₀ ν two_ne_zero] using
    afbfStepsize1_starPowerMonotone_sublinear_rate hBase hq_gt
      hupm.satisfiesStarPowerMonotoneOn_zeroSet hne hx₀ hstep

end ProperExistentialRates

section EuclideanRateSpecializations

/-- Specialization of linear convergence ($q \in [1, 2]$) under $(q, \nu)$-power-uniform
pseudo-monotonicity and `IsStepsizeChoice1` to `EuclideanSpace ℝ (Fin n)`. -/
theorem afbfStepsize1_uniform_linear_rate_euclideanSpace {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ θ β q ν : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_le : q ≤ 2) (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃! zBar : EuclideanSpace ℝ (Fin n), zBar ∈ zeroSet (threeOpSum A B C) ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        let S := ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖
        let R := if 0 < S then S else 1
        let r := uniformRateR αMax γMin ν R q
        0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
          0 < R ∧ S ≤ R ∧ (0 < S → R = S) ∧ 0 < r ∧ r < 1 ∧
          Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
          ∀ k : ℕ, ‖afbfIter A B C γ x₀ k - zBar‖ ≤
            (1 - r / 2) ^ ((k : ℝ) / 2) * ‖x₀ - zBar‖) :=
  afbfStepsize1_linear_rate_of_isPowerUniformlyPseudoMonotone hBase hq_le hupm hne hx₀ hstep

/-- Specialization of sublinear convergence ($q > 2$) under $(q, \nu)$-power-uniform
pseudo-monotonicity and `IsStepsizeChoice1` to `EuclideanSpace ℝ (Fin n)`. -/
theorem afbfStepsize1_uniform_sublinear_rate_euclideanSpace {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ θ β q ν : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_gt : 2 < q) (hupm : IsPowerUniformlyPseudoMonotone q ν (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃! zBar : EuclideanSpace ℝ (Fin n), zBar ∈ zeroSet (threeOpSum A B C) ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        let R := max 1 (‖x₀ - zBar‖ + ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖)
        let r := uniformRateR αMax γMin ν R q
        let rBar := uniformSublinearBarR αMax γMin ν R q
        0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
          0 < R ∧ (∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ R) ∧
          (∀ k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ R) ∧
          0 < r ∧ r < 1 ∧ 0 < rBar ∧
          Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
          ∀ k : ℕ, ‖afbfIter A B C γ x₀ k - zBar‖ ≤
            ‖x₀ - zBar‖ / (((q - 2) / 2) * rBar * ‖x₀ - zBar‖ ^ (q - 2) * (k : ℝ) + 1) ^
              (1 / (q - 2))) :=
  afbfStepsize1_sublinear_rate_of_isPowerUniformlyPseudoMonotone hBase hq_gt hupm hne hx₀ hstep

/-- Specialization of linear convergence ($q \in [1, 2]$) under $(q, \nu)$-star-power monotonicity
on `zeroSet (threeOpSum A B C)` to `EuclideanSpace ℝ (Fin n)`. -/
theorem afbfStepsize1_starPowerMonotone_linear_rate_euclideanSpace {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ θ β q ν : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_le : q ≤ 2)
    (hstar : SatisfiesStarPowerMonotoneOn q ν (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃! zBar : EuclideanSpace ℝ (Fin n), zBar ∈ zeroSet (threeOpSum A B C) ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        let S := ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖
        let R := if 0 < S then S else 1
        let r := uniformRateR αMax γMin (2 * ν) R q
        0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
          0 < R ∧ S ≤ R ∧ (0 < S → R = S) ∧ 0 < r ∧ r < 1 ∧
          Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
          ∀ k : ℕ, ‖afbfIter A B C γ x₀ k - zBar‖ ≤
            (1 - r / 2) ^ ((k : ℝ) / 2) * ‖x₀ - zBar‖) :=
  afbfStepsize1_starPowerMonotone_linear_rate hBase hq_le hstar hne hx₀ hstep

/-- Specialization of sublinear convergence ($q > 2$) under $(q, \nu)$-star-power monotonicity on
`zeroSet (threeOpSum A B C)` to `EuclideanSpace ℝ (Fin n)`. -/
theorem afbfStepsize1_starPowerMonotone_sublinear_rate_euclideanSpace {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} {LB ζ τ θ β q ν : ℝ}
    {a b c : EuclideanSpace ℝ (Fin n) → ℝ} (hBase : IsAFBFBaseSplitting A B C LB ζ τ 2 θ β a b c)
    (hq_gt : 2 < q)
    (hstar : SatisfiesStarPowerMonotoneOn q ν (zeroSet (threeOpSum A B C)) (threeOpSum A B C))
    (hne : (zeroSet (threeOpSum A B C)).Nonempty) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ effectiveDomain C) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 A B C LB ζ τ θ β a b c αMin αMax σ α γ x₀) :
    ∃! zBar : EuclideanSpace ℝ (Fin n), zBar ∈ zeroSet (threeOpSum A B C) ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        (let γMin := stepsize1MinBound LB αMin σ R₁ R₂ R₃ θ β αMax
        let R := max 1 (‖x₀ - zBar‖ + ⨆ k : ℕ, ‖afbfPSeq A B C γ x₀ k - zBar‖)
        let r := uniformRateR αMax γMin (2 * ν) R q
        let rBar := uniformSublinearBarR αMax γMin (2 * ν) R q
        0 < γMin ∧ (∀ k, γMin ≤ γ k) ∧
          BddAbove (Set.range fun k : ℕ ↦ ‖afbfPSeq A B C γ x₀ k - zBar‖) ∧
          0 < R ∧ (∀ k, ‖afbfPSeq A B C γ x₀ k - zBar‖ ≤ R) ∧
          (∀ k, ‖afbfIter A B C γ x₀ k - afbfPSeq A B C γ x₀ k‖ ≤ R) ∧
          0 < r ∧ r < 1 ∧ 0 < rBar ∧
          Tendsto (afbfIter A B C γ x₀) atTop (𝓝 zBar) ∧
          ∀ k : ℕ, ‖afbfIter A B C γ x₀ k - zBar‖ ≤
            ‖x₀ - zBar‖ / (((q - 2) / 2) * rBar * ‖x₀ - zBar‖ ^ (q - 2) * (k : ℝ) + 1) ^
              (1 / (q - 2))) :=
  afbfStepsize1_starPowerMonotone_sublinear_rate hBase hq_gt hstar hne hx₀ hstep

end EuclideanRateSpecializations
end UniformPseudoMonotoneRates

end Papers.arxiv_2503_01070
