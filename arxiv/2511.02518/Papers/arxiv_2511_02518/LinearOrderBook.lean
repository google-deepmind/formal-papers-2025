module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.ExecutionCosts

/-!
# Linear Order Book Specification

Formalization of the constant-density linear order book specification and closed-form cumulative
liquidity, generalized inverse, and execution revenue/cost evaluations from Paulin Aubert, Etienne
Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §4.2.1).

## Main declarations

- `linearDensityBid`, `linearDensityAsk`, `isAdmissibleOrderBook_linearDensity`
- `cumLiquidityBid_linearDensityBid`, `cumLiquidityBid_linearDensityBid_of_le`,
  `cumLiquidityAsk_linearDensityAsk`, `cumLiquidityAsk_linearDensityAsk_of_le`,
  `totalLiquidityAsk_linearDensityAsk`
- `invLiquidityBid_linearDensityBid`, `invLiquidityAsk_linearDensityAsk`,
  `execRevenueBid_linearDensityBid`, `execCostAsk_linearDensityAsk`

## Source correspondence

- `main.tex` lines 891–915 (§4.2.1 linear order book): all declarations in this module.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2511_02518

section LinearOrderBook

/-- Constant-density linear bid-side order book density supported on `[-UB, 0]`:
`f_B(u) = c_B * 1_{[-U_B, 0]}(u)`. -/
def linearDensityBid (cB UB : ℝ) : ℝ → ℝ := (Icc (-UB) 0).indicator (fun _ ↦ cB)

/-- Function-level unfolding of `linearDensityBid`. -/
theorem linearDensityBid_def (cB UB : ℝ) :
    linearDensityBid cB UB = (Icc (-UB) 0).indicator (fun _ ↦ cB) := by rfl

/-- Pointwise evaluation of `linearDensityBid`. -/
@[simp, grind =]
theorem linearDensityBid_apply (cB UB u : ℝ) :
    linearDensityBid cB UB u = (Icc (-UB) 0).indicator (fun _ ↦ cB) u := by rfl

/-- Constant-density linear ask-side order book density supported on `[0, UA]`:
`f_A(u) = c_A * 1_{[0, U_A]}(u)`. -/
def linearDensityAsk (cA UA : ℝ) : ℝ → ℝ := (Icc 0 UA).indicator (fun _ ↦ cA)

/-- Function-level unfolding of `linearDensityAsk`. -/
theorem linearDensityAsk_def (cA UA : ℝ) :
    linearDensityAsk cA UA = (Icc 0 UA).indicator (fun _ ↦ cA) := by rfl

/-- Pointwise evaluation of `linearDensityAsk`. -/
@[simp, grind =]
theorem linearDensityAsk_apply (cA UA u : ℝ) :
    linearDensityAsk cA UA u = (Icc 0 UA).indicator (fun _ ↦ cA) u := by rfl

/-- The linear order book `(linearDensityBid cB UB, linearDensityAsk cA UA)` is admissible
whenever `cB, cA, UB, UA > 0`. -/
theorem isAdmissibleOrderBook_linearDensity {cB cA UB UA : ℝ}
    (hcB : 0 < cB) (hcA : 0 < cA) (hUB : 0 < UB) (hUA : 0 < UA) :
    IsAdmissibleOrderBook (linearDensityBid cB UB) (linearDensityAsk cA UA) UB UA := by
  rw [isAdmissibleOrderBook_iff, isIntegrableOrderBook_iff, isRightTruncatedOrderBook_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hUB, hUA, ?_, ?_⟩
  · exact fun u _ ↦ indicator_nonneg (fun _ _ ↦ hcB.le) u
  · exact fun u _ ↦ indicator_nonneg (fun _ _ ↦ hcA.le) u
  · have heq : (fun u ↦ (1 + |u|) * linearDensityBid cB UB u) =
        (Icc (-UB) 0).indicator (fun u ↦ (1 + |u|) * cB) := by
      ext u; by_cases hu : u ∈ Icc (-UB) 0 <;> simp [linearDensityBid, hu]
    rw [heq]
    exact (((continuous_const.add continuous_abs).mul_const cB).continuousOn.integrableOn_Icc
      |>.integrable_indicator measurableSet_Icc).integrableOn
  · have heq : (fun u ↦ (1 + u) * linearDensityAsk cA UA u) =
        (Icc 0 UA).indicator (fun u ↦ (1 + u) * cA) := by
      ext u; by_cases hu : u ∈ Icc 0 UA <;> simp [linearDensityAsk, hu]
    rw [heq]
    exact (((continuous_const.add continuous_id).mul_const cA).continuousOn.integrableOn_Icc
      |>.integrable_indicator measurableSet_Icc).integrableOn
  · exact ae_of_all _ fun u hu ↦ indicator_of_notMem (fun hmem ↦ hu.not_ge (mem_Icc.mp hmem).1) _
  · exact ae_of_all _ fun u hu ↦ indicator_of_notMem (fun hmem ↦ hu.not_ge (mem_Icc.mp hmem).2) _

/-- Closed-form bid-side cumulative liquidity for the linear book: `Φ_B(x) = c_B * min x U_B`. -/
theorem cumLiquidityBid_linearDensityBid {cB UB : ℝ} (x : ℝ) (hUB : 0 ≤ UB) (hx : 0 ≤ x) :
    cumLiquidityBid (linearDensityBid cB UB) x = cB * min x UB := by
  rw [cumLiquidityBid_apply, linearDensityBid_def, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  rcases le_or_gt x UB with hxU | hUx
  · have hinter : Ioc (-x) 0 ∩ Icc (-UB) 0 = Ioc (-x) 0 := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (neg_le_neg hxU).trans h.1.le, h.2⟩⟩
    rw [hinter, min_eq_left hxU, Real.volume_real_Ioc_of_le (neg_nonpos.mpr hx)]; ring
  · have hinter : Ioc (-x) 0 ∩ Icc (-UB) 0 = Icc (-UB) 0 := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(neg_lt_neg hUx).trans_le h.1, h.2⟩, h⟩⟩
    rw [hinter, min_eq_right hUx.le, Real.volume_real_Icc_of_le (neg_nonpos.mpr hUB)]; ring

/-- Simplified linear-order-book bid-side cumulative liquidity on `[0, U_B]`: `Φ_B(x) = c_B * x`. -/
theorem cumLiquidityBid_linearDensityBid_of_le {cB UB : ℝ} (x : ℝ) (hx₀ : 0 ≤ x) (hxU : x ≤ UB) :
    cumLiquidityBid (linearDensityBid cB UB) x = cB * x := by
  rw [cumLiquidityBid_linearDensityBid x (hx₀.trans hxU) hx₀, min_eq_left hxU]

/-- Closed-form ask-side cumulative liquidity for the linear book: `Φ_A(x) = c_A * min x U_A`. -/
theorem cumLiquidityAsk_linearDensityAsk {cA UA : ℝ} (x : ℝ) (hUA : 0 ≤ UA) (hx : 0 ≤ x) :
    cumLiquidityAsk (linearDensityAsk cA UA) x = cA * min x UA := by
  rw [cumLiquidityAsk_apply, linearDensityAsk_def, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  rcases le_or_gt x UA with hxU | hUx
  · have hinter : Ioc 0 x ∩ Icc 0 UA = Ioc 0 x := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1.le, h.2.trans hxU⟩⟩
    rw [hinter, min_eq_left hxU, Real.volume_real_Ioc_of_le hx, sub_zero]
  · have hinter : Ioc 0 x ∩ Icc 0 UA = Ioc 0 UA := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hUx.le⟩, h.1.le, h.2⟩⟩
    rw [hinter, min_eq_right hUx.le, Real.volume_real_Ioc_of_le hUA, sub_zero]

/-- Simplified linear-order-book ask-side cumulative liquidity on `[0, U_A]`: `Φ_A(x) = c_A * x`. -/
theorem cumLiquidityAsk_linearDensityAsk_of_le {cA UA : ℝ} (x : ℝ) (hx₀ : 0 ≤ x) (hxU : x ≤ UA) :
    cumLiquidityAsk (linearDensityAsk cA UA) x = cA * x := by
  rw [cumLiquidityAsk_linearDensityAsk x (hx₀.trans hxU) hx₀, min_eq_left hxU]

/-- Total ask-side liquidity for the linear order book: `Φ_A(+∞) = c_A * U_A` for `0 ≤ U_A`. -/
theorem totalLiquidityAsk_linearDensityAsk {cA UA : ℝ} (hUA : 0 ≤ UA) :
    totalLiquidityAsk (linearDensityAsk cA UA) = cA * UA := by
  rw [totalLiquidityAsk_apply, linearDensityAsk_def, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right Icc_subset_Ici_self, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le hUA, sub_zero, mul_comm]

private lemma sInf_Ici_of_eq_mul_min {Φ : ℝ → ℝ} {c U y : ℝ} (hc : 0 < c)
    (hΦ : ∀ {x}, 0 ≤ x → Φ x = c * min x U) (hy₀ : 0 ≤ y) (hy₁ : y ≤ c * U) :
    sInf {x : ℝ | 0 ≤ x ∧ y ≤ Φ x} = y / c := by
  have hset : {x : ℝ | 0 ≤ x ∧ y ≤ Φ x} = Ici (y / c) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hx₀, hx⟩
      rw [hΦ hx₀, ← div_le_iff₀' hc] at hx
      exact hx.trans (min_le_left x U)
    · intro hle
      have hx₀ : 0 ≤ x := (div_nonneg hy₀ hc.le).trans hle
      refine ⟨hx₀, ?_⟩
      rw [hΦ hx₀, ← div_le_iff₀' hc]
      exact le_min hle ((div_le_iff₀' hc).mpr hy₁)
  rw [hset, csInf_Ici]

/-- Generalized inverse bid liquidity for the linear book: `Φ_B⁻¹(y) = y / c_B`. -/
theorem invLiquidityBid_linearDensityBid {cB UB : ℝ} (y : ℝ) (hcB : 0 < cB) (hUB : 0 ≤ UB)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ cB * UB) :
    invLiquidityBid (linearDensityBid cB UB) y = y / cB := by
  rw [invLiquidityBid_apply]
  exact sInf_Ici_of_eq_mul_min hcB (fun hx ↦ cumLiquidityBid_linearDensityBid _ hUB hx) hy₀ hy₁

/-- Generalized inverse ask liquidity for the linear book: `Φ_A⁻¹(y) = y / c_A`. -/
theorem invLiquidityAsk_linearDensityAsk {cA UA : ℝ} (y : ℝ) (hcA : 0 < cA) (hUA : 0 ≤ UA)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ cA * UA) :
    invLiquidityAsk (linearDensityAsk cA UA) y = y / cA := by
  rw [invLiquidityAsk_apply]
  exact sInf_Ici_of_eq_mul_min hcA (fun hx ↦ cumLiquidityAsk_linearDensityAsk _ hUA hx) hy₀ hy₁

/-- Closed-form bid-side execution revenue for the linear book: `b * q - q ^ 2 / (2 * c_B)`. -/
theorem execRevenueBid_linearDensityBid {cB UB b q : ℝ} (hcB : 0 < cB) (hUB : 0 < UB)
    (hb : 0 ≤ b) (hq₀ : 0 ≤ q) (hq₁ : q ≤ cB * min b UB) :
    execRevenueBid (linearDensityBid cB UB) b q = b * q - q ^ 2 / (2 * cB) := by
  have hadm := isAdmissibleOrderBook_linearDensity hcB zero_lt_one hUB zero_lt_one
  have hcum : cumLiquidityBid (linearDensityBid cB UB) b = cB * min b UB :=
    cumLiquidityBid_linearDensityBid b hUB.le hb
  rw [execRevenueBid_eq_sub_intervalIntegral_inv hadm.integrable ⟨hq₀, hcum ▸ hq₁⟩]
  have hcongr : ∫ y in (0 : ℝ)..q, invLiquidityBid (linearDensityBid cB UB) y =
      ∫ y in (0 : ℝ)..q, y / cB := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hq₀] at hy
    have hyU : y ≤ cB * UB :=
      hy.2.trans (hq₁.trans (mul_le_mul_of_nonneg_left (min_le_right b UB) hcB.le))
    exact invLiquidityBid_linearDensityBid y hcB hUB.le hy.1 hyU
  rw [hcongr, intervalIntegral_div_const]

/-- Closed-form ask-side execution cost for the linear book: `a * q + q ^ 2 / (2 * c_A)`. -/
theorem execCostAsk_linearDensityAsk {cA UA a q : ℝ} (hcA : 0 < cA) (hUA : 0 < UA)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ cA * UA) :
    execCostAsk (linearDensityAsk cA UA) a q = a * q + q ^ 2 / (2 * cA) := by
  have hadm := isAdmissibleOrderBook_linearDensity zero_lt_one hcA zero_lt_one hUA
  have htot : totalLiquidityAsk (linearDensityAsk cA UA) = cA * UA :=
    totalLiquidityAsk_linearDensityAsk hUA.le
  rw [execCostAsk_eq_add_intervalIntegral_inv hadm ⟨hq₀, htot ▸ hq₁⟩]
  have hcongr : ∫ y in (0 : ℝ)..q, invLiquidityAsk (linearDensityAsk cA UA) y =
      ∫ y in (0 : ℝ)..q, y / cA := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hq₀] at hy
    exact invLiquidityAsk_linearDensityAsk y hcA hUA.le hy.1 (hy.2.trans hq₁)
  rw [hcongr, intervalIntegral_div_const]

end LinearOrderBook

end Papers.arxiv_2511_02518
