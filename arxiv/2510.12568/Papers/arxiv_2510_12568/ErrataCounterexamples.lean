module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilek Söylemez, Mehmet Ünver, "On
   Korovkin-type theorems including exponential test functions on infinite intervals through
   power series convergence", arXiv:2510.12568, https://arxiv.org/abs/2510.12568. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12568.RatesOfConvergence
public import Papers.arxiv_2510_12568.SummabilityExamples

/-!
# Concrete Counterexamples for Source Statement Discrepancies

This module formalizes concrete, genuine-carrier counterexamples illustrating the mathematical
discrepancies documented in `README.md#formalization-notes` for Dilek Söylemez and Mehmet
Ünver, *"On Korovkin-type theorems including exponential test functions on infinite intervals
through power series convergence"* (`arXiv:2510.12568`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12568.geomHalfMethod`,
  `Papers.arxiv_2510_12568.not_summable_unweighted_identity_at_one`, and
  `Papers.arxiv_2510_12568.borel_not_summable_unweighted_at_one`: counterexamples to omitting
  the power-series weight `p_m` in Theorem 3 (`main.tex:268`) and `1 / m!` in Corollary 1
  (`main.tex:377`), Section 3.
* `Papers.arxiv_2510_12568.abelMethod_isConvergentTo_one_add_altSign` and
  `Papers.arxiv_2510_12568.tendsto_abel_abs_one_add_altSign_sub_one`: counterexample to the
  intermediate bound `(1 - y) ∑ y^m |α_m - 1| → 0` in Example 2 (`main.tex:782-911`, Section 4):
  `α_m = 1 + (-1)^m` is nonnegative, bounded, and Abel convergent to `1`, yet
  `(1 - y) ∑ y^m |α_m - 1| = 1 → 1 ≠ 0` as `y → 1⁻`.
* `Papers.arxiv_2510_12568.holhosEta_paperExpr_limit_pos`: counterexample to Eq. (4.19) and
  Example 3 Eq. (4.24) (`main.tex:886-890, 1063-1068`, Section 4), showing
  `(4 - θ_m^2) / (4 e θ_m) → 3 / (4 e) > 0`.
* `Papers.arxiv_2510_12568.paperMuCConv`, `Papers.arxiv_2510_12568.one_fourth_le_paperMuVal`,
  and `Papers.arxiv_2510_12568.one_fourth_le_norm_unital_paperMu`: counterexample to
  `δ = √‖R_m μ‖_∞` with `μ(t) = sup_{ξ ≥ 0} (e^{-t} - e^{-ξ})^2` in Theorems 5 and 6
  (`main.tex:1124-1211`, Section 5), proving `μ(t) ≥ 1/4` identically and `δ ≥ 1/2` for every
  unital positive linear operator.

## Source correspondence

* Section 3, Theorem 3 (`main.tex:260-282`) and Corollary 1 (`main.tex:369-391`):
  `geomHalfMethod`, `geomHalfMethod_summable_identity`, `not_summable_unweighted_identity_at_one`,
  `borel_not_summable_unweighted_at_one`.
* Section 4, Example 2 (`main.tex:782-911`): `abelMethod_isConvergentTo_one_add_altSign`,
  `tendsto_abel_abs_one_add_altSign_sub_one`.
* Section 4, Eq. (4.19) (`main.tex:886-890`) and Example 3 Eq. (4.24) (`main.tex:1042-1068`):
  `holhosEta_paperExpr_limit_pos`.
* Section 5, Theorem 5 (`main.tex:1124-1148`) and Theorem 6 (`main.tex:1188-1211`): `paperMuVal`,
  `paperMuVal_eq_ciSup`, `one_fourth_le_paperMuVal`, `paperMuCConv`,
  `one_fourth_le_norm_unital_paperMu`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology

open scoped ENNReal

namespace Papers.arxiv_2510_12568

/-! ### 1. Missing Power-Series Weights in Section 3 (Theorem 3 and Corollary 1) -/

/-- Geometric power series method with `p_m = (1 / 2)^m` and radius of convergence `R = 2`. -/
@[nolint defsWithUnderscore]
def geomHalfMethod : PowerSeriesMethod where
  coeff m := (1 / 2 : ℝ) ^ m
  radius := ENNReal.ofReal 2
  radius_pos := ENNReal.ofReal_pos.mpr zero_lt_two
  coeff_zero_pos := by norm_num
  coeff_nonneg _ := by positivity
  summable_on {y} hy hyR := by
    have hy2 : y < 2 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).1 hyR
    have hmul : (1 / 2 : ℝ) * y < 1 := by linarith
    refine (summable_geometric_of_lt_one (by positivity) hmul).congr fun m ↦ ?_
    rw [mul_pow]

/-- For `geomHalfMethod` (`p_m = 2^{-m}`, `R = 2`) and the identity operator `R_m = id`, the
weighted series `∑' m, ‖R_m φ_0‖ * p_m * y^m` converges for every `y ∈ (0, 2)`. -/
theorem geomHalfMethod_summable_identity {y : ℝ} (hy0 : 0 < y)
    (hyR : ENNReal.ofReal y < geomHalfMethod.radius) :
    Summable (fun m : ℕ ↦ ‖cConvToBConv (expTestFun 0)‖ * geomHalfMethod.coeff m * y ^ m) := by
  have h1 : ‖cConvToBConv (expTestFun 0)‖ = 1 := by
    rw [norm_cConvToBConv, norm_expTestFun]
  simpa only [h1, one_mul] using geomHalfMethod.summable_on hy0.le hyR

/-- At `y = 1 ∈ (0, 2)`, omitting the power-series weight `p_m` from `∑' m, ‖R_m φ_0‖ * p_m * y^m`
causes the series `∑' m, ‖R_m φ_0‖ * y^m` to diverge. -/
theorem not_summable_unweighted_identity_at_one :
    ENNReal.ofReal 1 < geomHalfMethod.radius ∧
      ¬ Summable (fun m : ℕ ↦ ‖cConvToBConv (expTestFun 0)‖ * (1 : ℝ) ^ m) := by
  refine ⟨ENNReal.ofReal_lt_ofReal_iff zero_lt_two |>.2 one_lt_two, fun hsum ↦ ?_⟩
  have h1 : ‖cConvToBConv (expTestFun 0)‖ = 1 := by
    rw [norm_cConvToBConv, norm_expTestFun]
  have hlim := hsum.tendsto_atTop_zero
  simp only [h1, one_pow, mul_one] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)

/-- For `R_m = 2^m • id` (`C_*[0, ∞) →ₚ[ℝ] B_*[0, ∞)`), the Borel-weighted series
`∑' m, ‖R_m φ_0‖ * (m!)⁻¹ * y^m` converges for all `y > 0`, whereas omitting `(m!)⁻¹`
causes `∑' m, ‖R_m φ_0‖ * y^m` to diverge at `y = 1 > 0` (`main.tex:377`, Corollary 1). -/
theorem borel_not_summable_unweighted_at_one :
    let R : ℕ → CConv →ₚ[ℝ] BConv :=
      fun m ↦ nonnegSMulPLM ((2 : ℝ) ^ m) (by positivity) cConvToBConv
    (∀ y : ℝ, 0 < y →
      Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m)) ∧
    ¬ Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * (1 : ℝ) ^ m) := by
  intro R
  have hnorm : ∀ m : ℕ, ‖R m (expTestFun 0)‖ = (2 : ℝ) ^ m := fun m ↦ by
    change ‖((2 : ℝ) ^ m) • cConvToBConv (expTestFun 0)‖ = (2 : ℝ) ^ m
    rw [norm_smul, norm_cConvToBConv, norm_expTestFun, mul_one, Real.norm_of_nonneg (by positivity)]
  refine ⟨fun y _ ↦ ?_, fun hsum ↦ ?_⟩
  · refine (Real.summable_pow_div_factorial (2 * y)).congr fun m ↦ ?_
    rw [hnorm m, borelMethod_coeff, mul_pow]
    ring
  · have hlim := hsum.tendsto_atTop_zero
    simp_rw [hnorm, one_pow, mul_one] at hlim
    have hge : ∀ m : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ m := fun m ↦ one_le_pow₀ (by norm_num)
    exact not_le_of_gt (by norm_num : (0 : ℝ) < 1)
      (ge_of_tendsto' hlim hge)

/-! ### 2. Ordinary vs. Strong Abel Convergence in Example 2 -/

/-- The bounded nonnegative sequence `α_m = 1 + (-1)^m ∈ {0, 2}` is Abel convergent to `1`. -/
theorem abelMethod_isConvergentTo_one_add_altSign :
    abelMethod.IsConvergentTo (fun m : ℕ ↦ 1 + altSign m) 1 := by
  rw [abelMethod_isConvergentTo_iff]
  refine ⟨fun {y} hy0 hy1 ↦ ?_, ?_⟩
  · have hnorm : ‖-y‖ < 1 := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hy0.le]
      exact hy1
    refine ((summable_geometric_of_lt_one hy0.le hy1).add
      (summable_geometric_of_norm_lt_one hnorm)).congr fun m ↦ ?_
    rw [add_mul, one_mul, altSign_def, neg_eq_neg_one_mul y, mul_pow]
  · have heq : (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, (1 + altSign m) * y ^ m) =ᶠ[𝓝[<] 1]
        fun y : ℝ ↦ 1 + (1 - y) * (1 + y)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
      have hs1 : Summable (fun m : ℕ ↦ y ^ m) := summable_geometric_of_lt_one hy.1.le hy.2
      have hs2 : Summable (fun m : ℕ ↦ (-y) ^ m) := by
        refine summable_geometric_of_norm_lt_one ?_
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos hy.1]
        exact hy.2
      have htsum : (∑' m : ℕ, (1 + altSign m) * y ^ m) =
          (∑' m : ℕ, y ^ m) + ∑' m : ℕ, (-y) ^ m := by
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun m ↦ ?_
        rw [add_mul, one_mul, altSign_def, neg_eq_neg_one_mul y, mul_pow]
      rw [htsum, tsum_geometric_of_lt_one hy.1.le hy.2, tsum_geometric_of_norm_lt_one (by
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos hy.1]; exact hy.2), sub_neg_eq_add, mul_add,
        mul_inv_cancel₀ (sub_ne_zero.mpr hy.2.ne')]
    refine Tendsto.congr' heq.symm ?_
    have hlim1 : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun y : ℝ ↦ (1 + y)⁻¹) (𝓝[<] 1) (𝓝 ((1 + 1)⁻¹)) :=
      ((tendsto_const_nhds.add tendsto_id).inv₀ (by norm_num)).mono_left nhdsWithin_le_nhds
    simpa only [sub_self, zero_mul, add_zero] using tendsto_const_nhds.add (hlim1.mul hlim2)

/-- Yet for `α_m = 1 + (-1)^m`, `(1 - y) ∑' m, y^m |α_m - 1| = 1` for every `y ∈ [0, 1)`, so it
converges to `1 ≠ 0` as `y → 1⁻`, refuting the strong-Abel intermediate step in Example 2. -/
theorem tendsto_abel_abs_one_add_altSign_sub_one :
    (∀ {y : ℝ}, 0 ≤ y → y < 1 →
      (1 - y) * ∑' m : ℕ, y ^ m * |(1 + altSign m) - 1| = 1) ∧
    Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, y ^ m * |(1 + altSign m) - 1|) (𝓝[<] 1) (𝓝 1) := by
  have heval : ∀ {y : ℝ}, 0 ≤ y → y < 1 →
      (1 - y) * ∑' m : ℕ, y ^ m * |(1 + altSign m) - 1| = 1 := by
    intro y hy0 hy1
    have hts : (∑' m : ℕ, y ^ m * |(1 + altSign m) - 1|) = ∑' m : ℕ, y ^ m :=
      tsum_congr fun m ↦ by rw [add_sub_cancel_left, abs_altSign, mul_one]
    rw [hts, tsum_geometric_of_lt_one hy0 hy1, mul_inv_cancel₀ (sub_ne_zero.mpr hy1.ne')]
  refine ⟨heval, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
  exact (heval hy.1.le hy.2).symm

/-! ### 3. Non-Vanishing Upper Bound `(4 - θ_m^2) / (4 e θ_m) → 3 / (4 e)` in Eq. (4.19)/(4.24) -/

/-- The upper bound `(4 - θ_m^2) / (4 e θ_m)` written in Eq. (4.19) (`main.tex:886-890`) and
Example 3 Eq. (4.24) (`main.tex:1063-1068`) converges to `3 / (4 e) > 0` rather than `0`. -/
theorem holhosEta_paperExpr_limit_pos :
    Tendsto (fun m : ℕ ↦ (4 - holhosEta m ^ 2) / (4 * Real.exp 1 * holhosEta m))
      atTop (𝓝 (3 / (4 * Real.exp 1))) ∧ (0 : ℝ) < 3 / (4 * Real.exp 1) :=
  ⟨tendsto_holhosEta_paperExpr, by positivity⟩

/-! ### 4. Uniform `1 / 4` Lower Bound on `μ(t)` in Section 5 -/

/-- Closed-form evaluation `max (e^{-2t}) ((1 - e^{-t})^2)` of
`μ(t) = sup_{ξ ≥ 0} (e^{-t} - e^{-ξ})^2` from Section 5 (Theorems 5 and 6, `main.tex:1124-1211`). -/
@[nolint defsWithUnderscore]
def paperMuVal (t : HalfLine) : ℝ :=
  max (Real.exp (-(t : ℝ)) ^ 2) ((1 - Real.exp (-(t : ℝ))) ^ 2)

/-- Exact equality `paperMuVal t = ⨆ ξ : HalfLine, (e^{-t} - e^{-ξ})^2`. -/
theorem paperMuVal_eq_ciSup (t : HalfLine) :
    paperMuVal t = ⨆ ξ : HalfLine, (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 := by
  have hpt_le : ∀ ξ : HalfLine,
      (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 ≤ paperMuVal t := by
    intro ξ
    have hξ0 : 0 ≤ Real.exp (-(ξ : ℝ)) := (Real.exp_pos _).le
    have hξ1 : Real.exp (-(ξ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ξ.2)
    by_cases hcmp : Real.exp (-(ξ : ℝ)) ≤ Real.exp (-(t : ℝ))
    · have hsq : (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 ≤ Real.exp (-(t : ℝ)) ^ 2 := by
        nlinarith [sub_nonneg.mpr hcmp]
      exact hsq.trans (le_max_left _ _)
    · have hgt : Real.exp (-(t : ℝ)) ≤ Real.exp (-(ξ : ℝ)) := (not_le.mp hcmp).le
      have hsq : (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 ≤
          (1 - Real.exp (-(t : ℝ))) ^ 2 := by
        nlinarith [sub_nonneg.mpr hgt]
      exact hsq.trans (le_max_right _ _)
  have hbdd : BddAbove
      (Set.range fun ξ : HalfLine ↦ (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2) :=
    ⟨paperMuVal t, by rintro _ ⟨ξ, rfl⟩; exact hpt_le ξ⟩
  refine le_antisymm ?_ (ciSup_le hpt_le)
  refine max_le ?_ ?_
  · have hlim : Tendsto (fun n : ℕ ↦
        (Real.exp (-(t : ℝ)) -
          Real.exp (-((⟨(n : ℝ), Nat.cast_nonneg n⟩ : HalfLine) : ℝ))) ^ 2)
        atTop (𝓝 (Real.exp (-(t : ℝ)) ^ 2)) := by
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa only [sub_zero] using (tendsto_const_nhds.sub hexp).pow 2
    exact le_of_tendsto' hlim fun n ↦ le_ciSup hbdd ⟨(n : ℝ), Nat.cast_nonneg n⟩
  · have h0 := le_ciSup hbdd halfLineZero
    rw [halfLineZero_val, neg_zero, Real.exp_zero] at h0
    have hsq : (1 - Real.exp (-(t : ℝ))) ^ 2 = (Real.exp (-(t : ℝ)) - 1) ^ 2 := by ring
    exact hsq.trans_le h0

/-- Pointwise lower bound `1 / 4 ≤ μ(t)` for every `t ≥ 0` (attained at `t = log 2`). -/
theorem one_fourth_le_paperMuVal (t : HalfLine) : (1 / 4 : ℝ) ≤ paperMuVal t := by
  dsimp only [paperMuVal]
  by_cases hhalf : Real.exp (-(t : ℝ)) ≤ 1 / 2
  · exact (show (1 / 4 : ℝ) ≤ (1 - Real.exp (-(t : ℝ))) ^ 2 by nlinarith).trans (le_max_right _ _)
  · have hgt : 1 / 2 ≤ Real.exp (-(t : ℝ)) := (not_le.mp hhalf).le
    exact (show (1 / 4 : ℝ) ≤ Real.exp (-(t : ℝ)) ^ 2 by nlinarith).trans (le_max_left _ _)

/-- Realization of `μ(t) = sup_{ξ ≥ 0} (e^{-t} - e^{-ξ})^2` as an element of `C_*[0, ∞)`. -/
@[nolint defsWithUnderscore]
def paperMuCConv : CConv :=
  cConvOfContinuousTendsto paperMuVal
    (by
      have hc : Continuous fun t : HalfLine ↦ Real.exp (-(t : ℝ)) :=
        Real.continuous_exp.comp continuous_subtype_val.neg
      exact (hc.pow 2).sup ((continuous_const.sub hc).pow 2))
    ⟨1, by
      unfold paperMuVal
      have hexp :
          Tendsto (fun t : HalfLine ↦ Real.exp (-(t : ℝ))) (comap Subtype.val atTop) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_comap)
      have hmax := (hexp.pow 2).max (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).pow 2)
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        one_pow, max_eq_right zero_le_one] using hmax⟩

/-- Evaluation of `paperMuCConv` at `t : HalfLine`. -/
theorem paperMuCConv_apply (t : HalfLine) : (paperMuCConv : CConv).1 t = paperMuVal t :=
  cConvOfContinuousTendsto_apply _ _ _ t

/-- For every unital positive linear operator `T : C_*[0, ∞) →_+ B_*[0, ∞)` (`T φ_0 = φ_0`),
`1 / 4 ≤ ‖T μ‖_∞` and `1 / 2 ≤ √‖T μ‖_∞`, preventing `δ = √‖R_m μ‖_∞` from tending to `0`. -/
theorem one_fourth_le_norm_unital_paperMu (T : CConv →ₚ[ℝ] BConv)
    (hT0 : T (expTestFun 0) = expTestFunB 0) :
    (1 / 4 : ℝ) ≤ ‖T paperMuCConv‖ ∧ (1 / 2 : ℝ) ≤ Real.sqrt ‖T paperMuCConv‖ := by
  have hle : (1 / 4 : ℝ) • expTestFun 0 ≤ paperMuCConv := by
    rw [cConv_le_iff]
    intro t
    rw [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, expTestFun_zero, cConv_one_apply,
      smul_eq_mul, mul_one, paperMuCConv_apply]
    exact one_fourth_le_paperMuVal t
  have hTle : (1 / 4 : ℝ) • expTestFunB 0 ≤ T paperMuCConv := by
    rw [← hT0, ← map_smul]
    exact OrderHomClass.mono T hle
  have hpt : (1 / 4 : ℝ) ≤ (T paperMuCConv).1 halfLineZero := by
    have h0 := (bConv_le_iff.mp hTle) halfLineZero
    rwa [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, expTestFunB_zero, bConv_one_apply,
      smul_eq_mul, mul_one] at h0
  have hnorm : (1 / 4 : ℝ) ≤ ‖T paperMuCConv‖ :=
    hpt.trans ((le_abs_self _).trans (bConv_abs_apply_le_norm (T paperMuCConv) halfLineZero))
  refine ⟨hnorm, ?_⟩
  calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt ‖T paperMuCConv‖ := Real.sqrt_le_sqrt hnorm

end Papers.arxiv_2510_12568

end
