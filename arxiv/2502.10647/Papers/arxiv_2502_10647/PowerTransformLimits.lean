module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10647.PowerTransform

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameter Monotonicity, Limits, and Numerical Stability (`arXiv:2502.10647v1`)

Formalizes monotonicity in `λ` on `MemNonnegDom` (and the negative-`x` counterexample), the
clamping boundary blowups, all six parameter limits of Equation (2), and the Section 8
`expm1`/`log1p` numerically stable equivalences (`eq:stablecases`).

## Source correspondence

* `main.tex` (`arXiv:2502.10647v1`), Section 1
  (`sec:power_transform`, L71–83, L100, L116) and Section 8 (`sec:numerical`, L372–386).

## Formalization notes

* `not_mono_param_of_neg` refutes the unrestricted monotonicity claim (L100) for negative inputs
  (witness `x = -2`, `λ₁ = 1`, `λ₂ = +∞`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set Filter
open scoped Topology

private lemma coe_neg_one : ((-1 : ℝ) : EReal) = (-1 : EReal) := by
  rw [EReal.coe_neg, EReal.coe_one]

private lemma one_ne_top : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
private lemma one_ne_bot : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1

private lemma ereal_cases_elim {P : EReal → Prop}
    (htop : P ⊤) (hbot : P ⊥) (hone : P (1 : EReal)) (hzero : P (0 : EReal))
    (hnegone : P (-1 : EReal)) (hpos : ∀ l : ℝ, 0 < l → l ≠ 1 → P (l : EReal))
    (hneg : ∀ l : ℝ, l < 0 → l ≠ -1 → P (l : EReal)) (lam : EReal) : P lam := by
  induction lam using EReal.rec with
  | bot => exact hbot
  | top => exact htop
  | coe l =>
    rcases lt_trichotomy l 0 with hl0 | rfl | hl0
    · by_cases hln1 : l = -1
      · subst hln1; rw [coe_neg_one]; exact hnegone
      · exact hneg l hl0 hln1
    · rw [EReal.coe_zero]; exact hzero
    · by_cases hl1 : l = 1
      · subst hl1; rw [EReal.coe_one]; exact hone
      · exact hpos l hl0 hl1

/-! ### 1. Monotonicity in `λ` on `MemNonnegDom` and Negative-`x` Erratum -/

private lemma nonnegUpperBound_anti {lam₁ lam₂ : EReal} (hle : lam₁ ≤ lam₂) :
    nonnegUpperBound lam₂ ≤ nonnegUpperBound lam₁ := by
  rcases le_or_gt lam₁ 1 with h1 | h1
  · rw [nonnegUpperBound_of_le_one h1]; exact le_top
  · have h2 : (1 : EReal) < lam₂ := h1.trans_le hle
    have h1_bot : lam₁ ≠ ⊥ := by
      intro h; subst h; rw [← EReal.coe_one] at h1; exact not_lt.mpr bot_le h1
    by_cases htop₂ : lam₂ = ⊤
    · subst htop₂; rw [nonnegUpperBound_top]
      by_cases htop₁ : lam₁ = ⊤
      · subst htop₁; simp
      · have hl1 : 1 < lam₁.toReal := by
          rw [← EReal.coe_toReal htop₁ h1_bot, ← EReal.coe_one, EReal.coe_lt_coe_iff] at h1
          exact h1
        rw [← EReal.coe_toReal htop₁ h1_bot, nonnegUpperBound_of_one_lt_coe hl1, ← EReal.coe_one,
          EReal.coe_le_coe_iff, one_le_div (sub_pos.mpr hl1)]
        linarith
    · have htop₁ : lam₁ ≠ ⊤ := (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr htop₂)).ne
      have h2_bot : lam₂ ≠ ⊥ := by
        intro h; subst h; rw [← EReal.coe_one] at h2; exact not_lt.mpr bot_le h2
      have hl1 : 1 < lam₁.toReal := by
        rw [← EReal.coe_toReal htop₁ h1_bot, ← EReal.coe_one, EReal.coe_lt_coe_iff] at h1
        exact h1
      have hl2 : 1 < lam₂.toReal := by
        rw [← EReal.coe_toReal htop₂ h2_bot, ← EReal.coe_one, EReal.coe_lt_coe_iff] at h2
        exact h2
      have hl12 : lam₁.toReal ≤ lam₂.toReal := by
        rw [← EReal.coe_toReal htop₁ h1_bot, ← EReal.coe_toReal htop₂ h2_bot,
          EReal.coe_le_coe_iff] at hle
        exact hle
      rw [← EReal.coe_toReal htop₁ h1_bot, ← EReal.coe_toReal htop₂ h2_bot,
        nonnegUpperBound_of_one_lt_coe hl1, nonnegUpperBound_of_one_lt_coe hl2,
        EReal.coe_le_coe_iff, ← sub_nonneg]
      have hdiff : lam₁.toReal / (lam₁.toReal - 1) - lam₂.toReal / (lam₂.toReal - 1) =
          (lam₂.toReal - lam₁.toReal) / ((lam₁.toReal - 1) * (lam₂.toReal - 1)) := by
        field_simp [(sub_pos.mpr hl1).ne', (sub_pos.mpr hl2).ne']; ring
      rw [hdiff]
      exact div_nonneg (sub_nonneg.mpr hl12) (mul_nonneg (sub_pos.mpr hl1).le (sub_pos.mpr hl2).le)

/-- Nonnegative domain downward closure in `λ`: `lam₁ ≤ lam₂ → MemNonnegDom x lam₂ →
MemNonnegDom x lam₁`. -/
theorem memNonnegDom_of_le {x : ℝ} {lam₁ lam₂ : EReal}
    (hle : lam₁ ≤ lam₂) (hx : MemNonnegDom x lam₂) : MemNonnegDom x lam₁ := by
  rw [memNonnegDom_iff] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 (nonnegUpperBound_anti hle)⟩

private def psi (y : ℝ) : ℝ := if y = 0 then 1 else Real.log (1 + y) / y

private lemma psi_zero : psi 0 = 1 := by simp [psi]
private lemma psi_of_ne_zero {y : ℝ} (hy : y ≠ 0) : psi y = Real.log (1 + y) / y := by
  simp [psi, hy]

private lemma mul_psi_eq_log {y : ℝ} (hy : -1 < y) : y * psi y = Real.log (1 + y) := by
  by_cases h0 : y = 0
  · subst h0; simp [psi_zero]
  · rw [psi_of_ne_zero h0, mul_div_cancel₀ _ h0]

private lemma psi_pos {y : ℝ} (hy : -1 < y) : 0 < psi y := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · rw [psi_of_ne_zero hneg.ne]
    exact div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) hneg
  · rw [psi_zero]; exact zero_lt_one
  · rw [psi_of_ne_zero hpos.ne']
    exact div_pos (Real.log_pos (by linarith)) hpos

private lemma hasDerivAt_psi {y : ℝ} (hy1 : -1 < y) (hy0 : y ≠ 0) :
    HasDerivAt psi ((y / (1 + y) - Real.log (1 + y)) / y ^ 2) y := by
  have h1y : 1 + y ≠ 0 := by linarith
  have hder : HasDerivAt (fun z ↦ Real.log (1 + z) / z)
      ((1 * (1 + y)⁻¹ * y - Real.log (1 + y) * 1) / y ^ 2) y :=
    ((((hasDerivAt_id' y).const_add 1).log h1y).congr_deriv (by simp)).div (hasDerivAt_id' y) hy0
  have heq : psi =ᶠ[𝓝 y] fun z ↦ Real.log (1 + z) / z :=
    (isOpen_ne.eventually_mem hy0).mono fun z hz ↦ psi_of_ne_zero hz
  refine (hder.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hy0, h1y]

private lemma deriv_psi_neg {y : ℝ} (hy1 : -1 < y) (hy0 : y ≠ 0) :
    (y / (1 + y) - Real.log (1 + y)) / y ^ 2 < 0 := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + y))
    (fun he ↦ hy0 (by have := inv_eq_one.mp he; linarith))
  rw [Real.log_inv] at h
  have heq : (1 + y)⁻¹ - 1 = -(y / (1 + y)) := by
    field_simp [(by linarith : 1 + y ≠ 0)]; ring
  rw [heq] at h
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hy0)

private lemma strictAntiOn_psi : StrictAntiOn psi (Set.Ioi (-1 : ℝ)) := by
  have hpos : StrictAntiOn psi (Set.Ioi (0 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun y hy ↦ (hasDerivAt_psi (by linarith [mem_Ioi.mp hy])
        (mem_Ioi.mp hy).ne').continuousAt.continuousWithinAt)
      fun y hy ↦ ?_
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_psi (by linarith [mem_Ioi.mp hy]) (mem_Ioi.mp hy).ne').deriv]
    exact deriv_psi_neg (by linarith [mem_Ioi.mp hy]) (mem_Ioi.mp hy).ne'
  have hneg : StrictAntiOn psi (Set.Ioo (-1 : ℝ) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo (-1) 0)
      (fun y hy ↦ (hasDerivAt_psi (mem_Ioo.mp hy).1
        (mem_Ioo.mp hy).2.ne).continuousAt.continuousWithinAt)
      fun y hy ↦ ?_
    rw [interior_Ioo] at hy
    rw [(hasDerivAt_psi (mem_Ioo.mp hy).1 (mem_Ioo.mp hy).2.ne).deriv]
    exact deriv_psi_neg (mem_Ioo.mp hy).1 (mem_Ioo.mp hy).2.ne
  have hlt1 : ∀ {y : ℝ}, 0 < y → psi y < 1 := fun {y} hy ↦ by
    rw [psi_of_ne_zero hy.ne', div_lt_one hy]
    simpa using Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + y) (by linarith)
  have hgt1 : ∀ {y : ℝ}, -1 < y → y < 0 → 1 < psi y := fun {y} hy1 hy0 ↦ by
    rw [psi_of_ne_zero hy0.ne, lt_div_iff_of_neg hy0, one_mul]
    simpa using Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + y) (by linarith)
  intro a ha b hb hab
  rw [mem_Ioi] at ha hb
  rcases lt_trichotomy a 0 with ha0 | rfl | ha0 <;>
    rcases lt_trichotomy b 0 with hb0 | rfl | hb0 <;> try linarith
  · exact hneg ⟨ha, ha0⟩ ⟨hb, hb0⟩ hab
  · rw [psi_zero]; exact hgt1 ha ha0
  · exact (hlt1 hb0).trans (hgt1 ha ha0)
  · rw [psi_zero]; exact hlt1 hb0
  · exact hpos ha0 hb0 hab

private lemma tendsto_psi_zero : Tendsto psi (𝓝 0) (𝓝 1) := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
  have hne : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hlog.tendsto_slope_zero
  have hpsi_ne : Tendsto psi (𝓝[≠] 0) (𝓝 1) :=
    hne.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦ (psi_of_ne_zero ht).symm)
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  exact hpsi_ne.sup (by simpa [psi_zero] using tendsto_pure_nhds psi 0)

private def expm1Div (y : ℝ) : ℝ := if y = 0 then 1 else (Real.exp y - 1) / y

private lemma expm1Div_zero : expm1Div 0 = 1 := by simp [expm1Div]
private lemma expm1Div_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    expm1Div y = (Real.exp y - 1) / y := by simp [expm1Div, hy]

private lemma mul_expm1Div_eq (y : ℝ) : y * expm1Div y = Real.exp y - 1 := by
  by_cases hy : y = 0
  · subst hy; simp [expm1Div_zero]
  · rw [expm1Div_of_ne_zero hy, mul_div_cancel₀ _ hy]

private lemma tendsto_expm1Div_zero : Tendsto expm1Div (𝓝 0) (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hne : Tendsto expm1Div (𝓝[≠] 0) (𝓝 1) :=
    hexp.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦ (expm1Div_of_ne_zero ht).symm)
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  exact hne.sup (by simpa [expm1Div_zero] using tendsto_pure_nhds expm1Div 0)

private lemma log_powerTransformDeriv_coe_neg {x l : ℝ} (hx0 : 0 < x) (hl0 : l < 0) :
    Real.log (powerTransformDeriv x (l : EReal)) = -x * psi ((-l⁻¹) * x) := by
  by_cases hln1 : l = -1
  · subst hln1
    rw [coe_neg_one, powerTransformDeriv_neg_one, Real.log_inv,
      show (-(-1 : ℝ)⁻¹) * x = x by norm_num, psi_of_ne_zero hx0.ne']
    field_simp [hx0.ne']
  · have hx : 0 < 1 - x / l := by linarith [div_nonpos_of_nonneg_of_nonpos hx0.le hl0.le]
    have hpos_arg : 0 < (-l⁻¹) * x := mul_pos (neg_pos.mpr (inv_lt_zero.mpr hl0)) hx0
    rw [powerTransformDeriv_coe_neg_ne_neg_one hl0 hln1, Real.log_rpow hx,
      show 1 - x / l = 1 + (-l⁻¹) * x by ring, ← mul_psi_eq_log (by linarith)]
    field_simp [hl0.ne]

private lemma log_powerTransformDeriv_coe_pos {x l : ℝ} (hx0 : 0 < x) (hl0 : 0 < l)
    (hx : MemDomain x (l : EReal)) :
    Real.log (powerTransformDeriv x (l : EReal)) = x * psi (((1 - l) / l) * x) := by
  by_cases hl1 : l = 1
  · subst hl1; rw [EReal.coe_one, powerTransformDeriv_one, Real.log_exp]; simp [psi_zero]
  · rw [memDomain_coe_pos_ne_one hl0 hl1] at hx
    rw [powerTransformDeriv_coe_pos_ne_one hl0 hl1, Real.log_rpow hx,
      ← mul_psi_eq_log (by linarith)]
    field_simp [hl0.ne', sub_ne_zero.mpr (Ne.symm hl1)]

private lemma log_powerTransformDeriv_top {x : ℝ} (hx0 : 0 < x) :
    Real.log (powerTransformDeriv x ⊤) = x * psi (-x) := by
  rw [powerTransformDeriv_top, Real.log_inv, psi_of_ne_zero (neg_ne_zero.mpr hx0.ne'),
    show 1 + -x = 1 - x by ring]
  field_simp [hx0.ne']

private lemma log_powerTransformDeriv_neg {x : ℝ} (hx0 : 0 < x) {lam : EReal} (hlam : lam < 0) :
    Real.log (powerTransformDeriv x lam) < 0 := by
  induction lam using EReal.rec with
  | bot => rw [powerTransformDeriv_bot, Real.log_exp]; linarith
  | top => exact absurd hlam (by simp)
  | coe l =>
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlam
    rw [log_powerTransformDeriv_coe_neg hx0 hlam, neg_mul, neg_lt_zero]
    exact mul_pos hx0 (psi_pos (by nlinarith [neg_pos.mpr (inv_lt_zero.mpr hlam)]))

private lemma log_powerTransformDeriv_pos {x : ℝ} (hx0 : 0 < x) {lam : EReal}
    (hlam : 0 < lam) (hx : MemNonnegDom x lam) :
    0 < Real.log (powerTransformDeriv x lam) := by
  induction lam using EReal.rec with
  | bot => exact absurd hlam not_lt_bot
  | top =>
    have hx1 : x < 1 := by simpa using memDomain_of_memNonnegDom hx
    rw [log_powerTransformDeriv_top hx0]
    exact mul_pos hx0 (psi_pos (by linarith))
  | coe l =>
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlam
    have hdom := memDomain_of_memNonnegDom hx
    rw [log_powerTransformDeriv_coe_pos hx0 hlam hdom]
    by_cases hl1 : l = 1
    · subst hl1; simp [psi_zero, hx0]
    · rw [memDomain_coe_pos_ne_one hlam hl1] at hdom
      exact mul_pos hx0 (psi_pos (by linarith))

private lemma log_powerTransformDeriv_lt_of_neg {x : ℝ} (hx0 : 0 < x) {lam₁ lam₂ : EReal}
    (hlt : lam₁ < lam₂) (h2 : lam₂ < 0) :
    Real.log (powerTransformDeriv x lam₁) < Real.log (powerTransformDeriv x lam₂) := by
  have h2_bot : lam₂ ≠ ⊥ := (lt_of_le_of_lt bot_le hlt).ne'
  have h2_top : lam₂ ≠ ⊤ := (h2.trans (by simp)).ne
  have hl2 : lam₂.toReal < 0 := by
    rw [← EReal.coe_toReal h2_top h2_bot, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h2; exact h2
  rw [← EReal.coe_toReal h2_top h2_bot, log_powerTransformDeriv_coe_neg hx0 hl2]
  induction lam₁ using EReal.rec with
  | bot =>
    rw [powerTransformDeriv_bot, Real.log_exp]
    have hlt_psi : psi ((-lam₂.toReal⁻¹) * x) < psi 0 := by
      have hp : 0 < (-lam₂.toReal⁻¹) * x := mul_pos (neg_pos.mpr (inv_lt_zero.mpr hl2)) hx0
      exact strictAntiOn_psi (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr (by linarith)) hp
    simpa [psi_zero] using mul_lt_mul_of_neg_left hlt_psi (neg_lt_zero.mpr hx0)
  | top => exact absurd (hlt.trans h2) (by simp)
  | coe l₁ =>
    have hl12 : l₁ < lam₂.toReal := by
      rw [← EReal.coe_toReal h2_top h2_bot, EReal.coe_lt_coe_iff] at hlt; exact hlt
    have hl1 : l₁ < 0 := hl12.trans hl2
    rw [log_powerTransformDeriv_coe_neg hx0 hl1]
    refine mul_lt_mul_of_neg_left ?_ (neg_lt_zero.mpr hx0)
    have hinv : -l₁⁻¹ < -lam₂.toReal⁻¹ := neg_lt_neg ((inv_lt_inv_of_neg hl2 hl1).mpr hl12)
    have hlt_arg : (-l₁⁻¹) * x < (-lam₂.toReal⁻¹) * x := mul_lt_mul_of_pos_right hinv hx0
    have h1a : -1 < (-l₁⁻¹) * x := by
      have : 0 < (-l₁⁻¹) * x := mul_pos (neg_pos.mpr (inv_lt_zero.mpr hl1)) hx0; linarith
    exact strictAntiOn_psi (mem_Ioi.mpr h1a) (mem_Ioi.mpr (by linarith)) hlt_arg

private lemma log_powerTransformDeriv_lt_of_pos {x : ℝ} (hx0 : 0 < x) {lam₁ lam₂ : EReal}
    (h1 : 0 < lam₁) (hlt : lam₁ < lam₂) (hx : MemNonnegDom x lam₂) :
    Real.log (powerTransformDeriv x lam₁) < Real.log (powerTransformDeriv x lam₂) := by
  have hdom₁ := memDomain_of_memNonnegDom (memNonnegDom_of_le hlt.le hx)
  have hdom₂ := memDomain_of_memNonnegDom hx
  have h1_bot : lam₁ ≠ ⊥ := (bot_le.trans_lt h1).ne'
  have h1_top : lam₁ ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
  have hl1 : 0 < lam₁.toReal := by
    rw [← EReal.coe_toReal h1_top h1_bot, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h1; exact h1
  rw [← EReal.coe_toReal h1_top h1_bot] at hdom₁ ⊢
  rw [log_powerTransformDeriv_coe_pos hx0 hl1 hdom₁]
  induction lam₂ using EReal.rec with
  | bot => exact absurd hlt not_lt_bot
  | top =>
    have hx1 : x < 1 := by simpa using hdom₂
    rw [log_powerTransformDeriv_top hx0]
    refine mul_lt_mul_of_pos_left ?_ hx0
    have harg : -x < ((1 - lam₁.toReal) / lam₁.toReal) * x := by
      have hdiff : ((1 - lam₁.toReal) / lam₁.toReal) * x - (-x) = x / lam₁.toReal := by
        field_simp [hl1.ne']; ring
      linarith [div_pos hx0 hl1]
    exact strictAntiOn_psi (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) harg
  | coe l₂ =>
    have hl12 : lam₁.toReal < l₂ := by
      rw [← EReal.coe_toReal h1_top h1_bot, EReal.coe_lt_coe_iff] at hlt; exact hlt
    have hl2 : 0 < l₂ := hl1.trans hl12
    rw [log_powerTransformDeriv_coe_pos hx0 hl2 hdom₂]
    refine mul_lt_mul_of_pos_left ?_ hx0
    have hslope : (1 - l₂) / l₂ < (1 - lam₁.toReal) / lam₁.toReal := by
      have hdiff : (1 - lam₁.toReal) / lam₁.toReal - (1 - l₂) / l₂ =
          (l₂ - lam₁.toReal) / (lam₁.toReal * l₂) := by
        field_simp [hl1.ne', hl2.ne']; ring
      linarith [div_pos (sub_pos.mpr hl12) (mul_pos hl1 hl2)]
    have harg2 : -1 < ((1 - l₂) / l₂) * x := by
      by_cases hl2_eq : l₂ = 1
      · subst hl2_eq; simp
      · rw [memDomain_coe_pos_ne_one hl2 hl2_eq] at hdom₂; linarith
    have hlt_arg : ((1 - l₂) / l₂) * x < ((1 - lam₁.toReal) / lam₁.toReal) * x :=
      mul_lt_mul_of_pos_right hslope hx0
    exact strictAntiOn_psi (mem_Ioi.mpr harg2) (mem_Ioi.mpr (by linarith)) hlt_arg

private lemma log_powerTransformDeriv_lt {x : ℝ} (hx0 : 0 < x) {lam₁ lam₂ : EReal}
    (hlt : lam₁ < lam₂) (hx : MemNonnegDom x lam₂) :
    Real.log (powerTransformDeriv x lam₁) < Real.log (powerTransformDeriv x lam₂) := by
  rcases lt_trichotomy lam₁ 0 with h1 | rfl | h1 <;> rcases lt_trichotomy lam₂ 0 with h2 | rfl | h2
  · exact log_powerTransformDeriv_lt_of_neg hx0 hlt h2
  · simpa using log_powerTransformDeriv_neg hx0 h1
  · exact (log_powerTransformDeriv_neg hx0 h1).trans (log_powerTransformDeriv_pos hx0 h2 hx)
  · exact absurd (hlt.trans h2) (lt_irrefl 0)
  · exact absurd hlt (lt_irrefl 0)
  · simpa using log_powerTransformDeriv_pos hx0 h2 hx
  · exact absurd (h1.trans (hlt.trans h2)) (lt_irrefl 0)
  · exact absurd (h1.trans hlt) (lt_irrefl 0)
  · exact log_powerTransformDeriv_lt_of_pos hx0 h1 hlt hx

/-- For fixed `x > 0`, `powerTransformDeriv x ·` is strictly increasing in `λ` on
`MemNonnegDom x`. -/
theorem powerTransformDeriv_strictMono_param_of_pos {x : ℝ} {lam₁ lam₂ : EReal}
    (hx0 : 0 < x) (hlt : lam₁ < lam₂) (hx : MemNonnegDom x lam₂) :
    powerTransformDeriv x lam₁ < powerTransformDeriv x lam₂ := by
  have hp1 := powerTransformDeriv_pos (memDomain_of_memNonnegDom (memNonnegDom_of_le hlt.le hx))
  have hp2 := powerTransformDeriv_pos (memDomain_of_memNonnegDom hx)
  exact (Real.log_lt_log_iff hp1 hp2).mp (log_powerTransformDeriv_lt hx0 hlt hx)

/-- For fixed `x ≥ 0`, `powerTransformDeriv x ·` is monotone in `λ` on `MemNonnegDom x`. -/
theorem powerTransformDeriv_mono_param_of_nonneg {x : ℝ} {lam₁ lam₂ : EReal}
    (hle : lam₁ ≤ lam₂) (hx : MemNonnegDom x lam₂) :
    powerTransformDeriv x lam₁ ≤ powerTransformDeriv x lam₂ := by
  rcases eq_or_lt_of_le ((memNonnegDom_iff x lam₂).mp hx).1 with h0 | hx0
  · rw [← h0]; simp
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (powerTransformDeriv_strictMono_param_of_pos hx0 hlt hx).le

private lemma powerTransform_eq_intervalIntegral {x : ℝ} {lam : EReal} (hx : MemNonnegDom x lam) :
    powerTransform x lam = ∫ t in (0 : ℝ)..x, powerTransformDeriv t lam := by
  have hxb := (memNonnegDom_iff x lam).mp hx
  have hmem : ∀ t ∈ Icc (0 : ℝ) x, MemDomain t lam := fun t ht ↦
    memDomain_of_memNonnegDom ((memNonnegDom_iff t lam).mpr
      ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hxb.2⟩)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun z ↦ powerTransform z lam) (powerTransformDeriv t lam) t :=
    fun t ht ↦ hasDerivAt_powerTransform (hmem t (by rwa [uIcc_of_le hxb.1] at ht))
  have hcont : ContinuousOn (fun t ↦ powerTransformDeriv t lam) (Icc 0 x) :=
    fun t ht ↦ (hasDerivAt_powerTransformDeriv (hmem t ht)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t ↦ powerTransformDeriv t lam) MeasureTheory.volume 0 x :=
    hcont.intervalIntegrable_of_Icc hxb.1
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- For fixed `x > 0`, `powerTransform x ·` is strictly increasing in `λ` on `MemNonnegDom x`
(L100). -/
theorem powerTransform_strictMono_param_of_pos {x : ℝ} {lam₁ lam₂ : EReal}
    (hx0 : 0 < x) (hlt : lam₁ < lam₂) (hx : MemNonnegDom x lam₂) :
    powerTransform x lam₁ < powerTransform x lam₂ := by
  have hx1 : MemNonnegDom x lam₁ := memNonnegDom_of_le hlt.le hx
  have hxb := (memNonnegDom_iff x lam₂).mp hx
  rw [powerTransform_eq_intervalIntegral hx1, powerTransform_eq_intervalIntegral hx]
  have hcont : ∀ {lam : EReal}, MemNonnegDom x lam →
      ContinuousOn (fun t ↦ powerTransformDeriv t lam) (Icc 0 x) := fun hlam t ht ↦
    (hasDerivAt_powerTransformDeriv (memDomain_of_memNonnegDom ((memNonnegDom_iff t _).mpr
      ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2)
        ((memNonnegDom_iff x _).mp hlam).2⟩))).continuousAt.continuousWithinAt
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx0
    (hcont hx1) (hcont hx) (fun t ht ↦ ?_) ⟨x, right_mem_Icc.mpr hx0.le, ?_⟩
  · exact powerTransformDeriv_mono_param_of_nonneg hlt.le ((memNonnegDom_iff t lam₂).mpr
      ⟨ht.1.le, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hxb.2⟩)
  · exact powerTransformDeriv_strictMono_param_of_pos hx0 hlt hx

/-- For fixed `x ≥ 0`, `powerTransform x ·` is monotone in `λ` on `MemNonnegDom x` (L100). -/
theorem powerTransform_mono_param_of_nonneg {x : ℝ} {lam₁ lam₂ : EReal}
    (hle : lam₁ ≤ lam₂) (hx : MemNonnegDom x lam₂) :
    powerTransform x lam₁ ≤ powerTransform x lam₂ := by
  rcases eq_or_lt_of_le ((memNonnegDom_iff x lam₂).mp hx).1 with h0 | hx0
  · rw [← h0]; simp
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (powerTransform_strictMono_param_of_pos hx0 hlt hx).le

/-- Counterexample (L100): monotonicity in `λ` fails for negative `x` (witness `x = -2`,
`λ₁ = 1`, `λ₂ = +∞`). -/
theorem not_mono_param_of_neg :
    ∃ x < 0, ∃ lam₁ lam₂ : EReal, MemDomain x lam₁ ∧ MemDomain x lam₂ ∧
      lam₁ < lam₂ ∧ powerTransform x lam₂ < powerTransform x lam₁ := by
  refine ⟨-2, by norm_num, (1 : EReal), ⊤, by simp, by simp; norm_num, ?_, ?_⟩
  · rw [← EReal.coe_one]; exact EReal.coe_lt_top 1
  · rw [powerTransform_top, powerTransform_one, show (1 : ℝ) - (-2) = 3 by norm_num]
    have hlog : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
    linarith [Real.exp_pos (-2)]

/-! ### 2. Clamping Boundary Blowups (L116) -/

/-- For `1 < l`, `f(x, l) → +∞` as `x → (l / (l - 1))⁻` (L116). -/
theorem tendsto_powerTransform_nhdsLT_of_one_lt {l : ℝ} (hl : 1 < l) :
    Tendsto (fun x ↦ powerTransform x (l : EReal)) (𝓝[<] (l / (l - 1))) atTop := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  simp_rw [powerTransform_coe_pos_ne_one hl0 hl.ne']
  have hu : Tendsto (fun x ↦ 1 + (1 - l) / l * x) (𝓝[<] (l / (l - 1))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have heq : 1 + (1 - l) / l * (l / (l - 1)) = 0 := by
        field_simp [hl0.ne', (sub_pos.mpr hl).ne']; ring
      have hc : Continuous (fun x : ℝ ↦ 1 + (1 - l) / l * x) := by fun_prop
      simpa [heq] using (hc.tendsto (l / (l - 1))).mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      rw [mem_Iio] at hx
      have heq : 1 + (1 - l) / l * x = ((l - 1) / l) * (l / (l - 1) - x) := by
        field_simp [hl0.ne', (sub_pos.mpr hl).ne']; ring
      rw [heq]
      exact mul_pos (div_pos (sub_pos.mpr hl) hl0) (sub_pos.mpr hx)
  have hrpow : Tendsto (fun y : ℝ ↦ y ^ (1 / (1 - l))) (𝓝[>] 0) atTop :=
    _root_.tendsto_rpow_neg_nhdsGT_zero (div_neg_of_pos_of_neg one_pos (sub_neg.mpr hl))
  exact ((hrpow.comp hu).atTop_add tendsto_const_nhds).const_mul_atTop hl0

/-- For `λ = +∞`, `f(x, +∞) → +∞` as `x → 1⁻` (L116). -/
theorem tendsto_powerTransform_top_nhdsLT_one :
    Tendsto (fun x ↦ powerTransform x ⊤) (𝓝[<] 1) atTop := by
  simp_rw [powerTransform_top]
  have hu : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ ↦ 1 - x) := by fun_prop
      simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.mpr (mem_Iio.mp hx)
  exact tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hu)

/-! ### 3. Parameter Limits of Equation (2) (L71–83) -/

private lemma tendsto_nhdsWithin_of_continuousAt {f : ℝ → ℝ} {a y : ℝ} {s : Set ℝ}
    (hc : ContinuousAt f a) (hy : f a = y) : Tendsto f (𝓝[s] a) (𝓝 y) :=
  hy ▸ hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit as `λ → 1`: `f(x, λ) → f(x, 1) = exp(x) - 1` for all `x : ℝ`. -/
theorem tendsto_powerTransform_one (x : ℝ) :
    Tendsto (fun l : ℝ ↦ powerTransform x (l : EReal)) (𝓝 1)
      (𝓝 (powerTransform x (1 : EReal))) := by
  rw [powerTransform_one, ← nhdsNE_sup_pure (1 : ℝ)]
  refine Tendsto.sup ?_ (by
    simpa using tendsto_pure_nhds (fun l : ℝ ↦ powerTransform x (l : EReal)) (1 : ℝ))
  have hev : ∀ᶠ (l : ℝ) in 𝓝[≠] (1 : ℝ), powerTransform x (l : EReal) =
      l * (Real.exp ((x / l) * psi (((1 - l) / l) * x)) - 1) := by
    have hbase : ∀ᶠ (l : ℝ) in 𝓝[≠] (1 : ℝ), 0 < 1 + (1 - l) / l * x := by
      have hc : ContinuousAt (fun l : ℝ ↦ 1 + (1 - l) / l * x) 1 := by
        fun_prop (discharger := norm_num)
      exact (continuousAt_const.eventually_lt hc (by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [(eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin, hbase] with l hl0 hl1 hb
    rw [powerTransform_coe_pos_ne_one hl0 hl1, Real.rpow_def_of_pos hb,
      ← mul_psi_eq_log (by linarith)]
    congr 2; field_simp [hl0.ne', sub_ne_zero.mpr (Ne.symm hl1)]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have harg : Tendsto (fun l : ℝ ↦ ((1 - l) / l) * x) (𝓝[≠] 1) (𝓝 0) :=
    tendsto_nhdsWithin_of_continuousAt (by fun_prop (discharger := norm_num)) (by simp)
  have hdiv : Tendsto (fun l : ℝ ↦ x / l) (𝓝[≠] 1) (𝓝 x) :=
    tendsto_nhdsWithin_of_continuousAt (by fun_prop (discharger := norm_num)) (by simp)
  have hmul : Tendsto (fun l : ℝ ↦ (x / l) * psi (((1 - l) / l) * x)) (𝓝[≠] 1) (𝓝 x) := by
    simpa using hdiv.mul (tendsto_psi_zero.comp harg)
  have hexp : Tendsto (fun l : ℝ ↦ Real.exp ((x / l) * psi (((1 - l) / l) * x)))
      (𝓝[≠] 1) (𝓝 (Real.exp x)) := (Real.continuous_exp.tendsto x).comp hmul
  simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul (hexp.sub tendsto_const_nhds)

/-- Right-hand limit as `λ → 0⁺` for `x ≥ 0`: `f(x, λ) → x = f(x, 0)`. -/
theorem tendsto_powerTransform_zero_right {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun l : ℝ ↦ powerTransform x (l : EReal)) (𝓝[>] 0)
      (𝓝 (powerTransform x (0 : EReal))) := by
  rw [powerTransform_zero_param]
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · have hev : ∀ᶠ (l : ℝ) in 𝓝[>] (0 : ℝ), powerTransform x (l : EReal) =
        Real.exp (Real.log l * l * (-(1 - l)⁻¹)) * (l + (1 - l) * x) ^ (1 / (1 - l)) - l := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with l hl0 hl1
      have hl0' : 0 < l := mem_Ioi.mp hl0
      have h1l : 0 < 1 - l := sub_pos.mpr hl1
      have hxb : 0 < 1 + (1 - l) / l * x := by positivity
      rw [powerTransform_coe_pos_ne_one hl0' hl1.ne, mul_sub, mul_one]
      have hpow : Real.exp (Real.log l * l * (-(1 - l)⁻¹)) = l ^ (-l / (1 - l)) := by
        rw [Real.rpow_def_of_pos hl0']; congr 1; ring
      have hmul : l + (1 - l) * x = l * (1 + (1 - l) / l * x) := by field_simp [hl0'.ne']
      rw [hpow, hmul, Real.mul_rpow hl0'.le hxb.le, ← mul_assoc, ← Real.rpow_add hl0',
        show -l / (1 - l) + 1 / (1 - l) = 1 by field_simp [h1l.ne']; ring, Real.rpow_one]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hlog : Tendsto (fun l : ℝ ↦ Real.log l * l) (𝓝[>] 0) (𝓝 0) := by
      simpa using _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hneg : Tendsto (fun l : ℝ ↦ -(1 - l)⁻¹) (𝓝[>] 0) (𝓝 (-1)) :=
      tendsto_nhdsWithin_of_continuousAt (by fun_prop (discharger := norm_num)) (by simp)
    have hmul : Tendsto (fun l : ℝ ↦ Real.log l * l * (-(1 - l)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog.mul hneg
    have h1' : Tendsto (fun l : ℝ ↦ Real.exp (Real.log l * l * (-(1 - l)⁻¹)))
        (𝓝[>] 0) (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp hmul
    have h1 : Tendsto (fun l : ℝ ↦ Real.exp (Real.log l * l * (-(1 - l)⁻¹))) (𝓝[>] 0) (𝓝 1) := by
      rwa [Real.exp_zero] at h1'
    have h2 : Tendsto (fun l : ℝ ↦ (l + (1 - l) * x) ^ (1 / (1 - l))) (𝓝[>] 0) (𝓝 x) := by
      have hb : Tendsto (fun l : ℝ ↦ l + (1 - l) * x) (𝓝[>] 0) (𝓝 x) :=
        tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by simp)
      have he : Tendsto (fun l : ℝ ↦ (1 : ℝ) / (1 - l)) (𝓝[>] 0) (𝓝 1) :=
        tendsto_nhdsWithin_of_continuousAt (by fun_prop (discharger := norm_num)) (by simp)
      simpa using hb.rpow he (Or.inl hx0.ne')
    simpa using (h1.mul h2).sub (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- Left-hand limit as `λ → 0⁻` for `x ≥ 0`: `f(x, λ) → x = f(x, 0)`. -/
theorem tendsto_powerTransform_zero_left {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun l : ℝ ↦ powerTransform x (l : EReal)) (𝓝[<] 0)
      (𝓝 (powerTransform x (0 : EReal))) := by
  rw [powerTransform_zero_param]
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · have hev : ∀ᶠ (l : ℝ) in 𝓝[<] (0 : ℝ), powerTransform x (l : EReal) =
        (l + 1)⁻¹ * (Real.exp (Real.log (-l) * (-l)) * (-l + x) ^ (l + 1) + l) := by
      filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds
        (by norm_num : (-1 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds] with l hl0 hln1
      have ht : 0 < -l := neg_pos.mpr hl0
      have hxb : 0 < 1 - x / l := by linarith [div_nonpos_of_nonneg_of_nonpos hx0.le hl0.le]
      rw [powerTransform_coe_neg_ne_neg_one hl0 hln1.ne', ← Real.rpow_def_of_pos ht]
      have hmul : -l + x = (-l) * (1 - x / l) := by field_simp [hl0.ne]; ring
      rw [hmul, Real.mul_rpow ht.le hxb.le, ← mul_assoc, ← Real.rpow_add ht,
        show -l + (l + 1) = 1 by ring, Real.rpow_one]
      ring
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have ht : Tendsto (fun l : ℝ ↦ -l) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by simp),
        eventually_nhdsWithin_of_forall fun _ hl ↦ neg_pos.mpr (mem_Iio.mp hl)⟩
    have hlog : Tendsto (fun l : ℝ ↦ Real.exp (Real.log (-l) * (-l))) (𝓝[<] 0) (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.log t * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      rw [← Real.exp_zero]; exact (Real.continuous_exp.tendsto 0).comp (h0.comp ht)
    have hpow : Tendsto (fun l : ℝ ↦ (-l + x) ^ (l + 1)) (𝓝[<] 0) (𝓝 x) := by
      have hb : Tendsto (fun l : ℝ ↦ -l + x) (𝓝[<] 0) (𝓝 x) :=
        tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by simp)
      have he : Tendsto (fun l : ℝ ↦ l + 1) (𝓝[<] 0) (𝓝 1) :=
        tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by simp)
      simpa using hb.rpow he (Or.inl hx0.ne')
    have hinv : Tendsto (fun l : ℝ ↦ (l + 1)⁻¹) (𝓝[<] 0) (𝓝 1) :=
      tendsto_nhdsWithin_of_continuousAt (by fun_prop (discharger := norm_num)) (by simp)
    simpa using hinv.mul ((hlog.mul hpow).add (tendsto_id.mono_left nhdsWithin_le_nhds))

/-- Two-sided limit as `λ → 0` for `x ≥ 0`: `f(x, λ) → x = f(x, 0)`. -/
theorem tendsto_powerTransform_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun l : ℝ ↦ powerTransform x (l : EReal)) (𝓝 0)
      (𝓝 (powerTransform x (0 : EReal))) := by
  rw [← nhdsNE_sup_pure (0 : ℝ), ← nhdsLT_sup_nhdsGT (0 : ℝ)]
  refine ((tendsto_powerTransform_zero_left hx).sup (tendsto_powerTransform_zero_right hx)).sup ?_
  simpa using tendsto_pure_nhds (fun l : ℝ ↦ powerTransform x (l : EReal)) (0 : ℝ)

/-- Limit as `λ → -1` for `-1 < x`: `f(x, λ) → log(1 + x) = f(x, -1)`. -/
theorem tendsto_powerTransform_neg_one {x : ℝ} (hx : -1 < x) :
    Tendsto (fun l : ℝ ↦ powerTransform x (l : EReal)) (𝓝 (-1))
      (𝓝 (powerTransform x (-1 : EReal))) := by
  rw [powerTransform_neg_one, ← nhdsNE_sup_pure (-1 : ℝ)]
  refine Tendsto.sup ?_ (by
    simpa [coe_neg_one] using tendsto_pure_nhds (fun l : ℝ ↦ powerTransform x (l : EReal)) (-1 : ℝ))
  have hev : ∀ᶠ (l : ℝ) in 𝓝[≠] (-1 : ℝ), powerTransform x (l : EReal) =
      (-l) * Real.log (1 - x / l) * expm1Div ((l + 1) * Real.log (1 - x / l)) := by
    have hbase : ∀ᶠ (l : ℝ) in 𝓝[≠] (-1 : ℝ), 0 < 1 - x / l := by
      have hc : ContinuousAt (fun l : ℝ ↦ 1 - x / l) (-1) := by fun_prop (discharger := norm_num)
      exact (continuousAt_const.eventually_lt hc (by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [(eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin, hbase] with l hl0 hln1 hb
    have hln1' : l ≠ -1 := mem_compl_singleton_iff.mp hln1
    have hl1 : l + 1 ≠ 0 := fun h ↦ hln1' (by linarith)
    rw [powerTransform_coe_neg_ne_neg_one hl0 hln1', Real.rpow_def_of_pos hb,
      mul_comm (Real.log _), ← mul_expm1Div_eq]
    field_simp [hl1]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hlog : Tendsto (fun l : ℝ ↦ Real.log (1 - x / l)) (𝓝[≠] (-1)) (𝓝 (Real.log (1 + x))) := by
    refine tendsto_nhdsWithin_of_continuousAt (ContinuousAt.log ?_ ?_) (by ring_nf)
    · fun_prop (discharger := norm_num)
    · linarith [show 1 - x / (-1 : ℝ) = 1 + x by ring]
  have harg : Tendsto (fun l : ℝ ↦ (l + 1) * Real.log (1 - x / l)) (𝓝[≠] (-1)) (𝓝 0) := by
    have hl1 : Tendsto (fun l : ℝ ↦ l + 1) (𝓝[≠] (-1)) (𝓝 0) :=
      tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by norm_num)
    simpa using hl1.mul hlog
  have hneg : Tendsto (fun l : ℝ ↦ -l) (𝓝[≠] (-1)) (𝓝 1) :=
    tendsto_nhdsWithin_of_continuousAt (by fun_prop) (by norm_num)
  simpa using ((hneg.mul hlog).mul (tendsto_expm1Div_zero.comp harg))

/-- Limit as `λ → +∞` for `x < 1`: `f(x, λ) → -log(1 - x) = f(x, +∞)`. -/
theorem tendsto_powerTransform_atTop {x : ℝ} (hx : x < 1) :
    Tendsto (fun l : ℝ ↦ powerTransform x (l : EReal)) atTop (𝓝 (powerTransform x ⊤)) := by
  rw [powerTransform_top]
  have hslope : Tendsto (fun l : ℝ ↦ (1 - l) / l) atTop (𝓝 (-1)) := by
    have heq : ∀ᶠ (l : ℝ) in atTop, l⁻¹ - 1 = (1 - l) / l :=
      (eventually_ne_atTop 0).mono fun l hl ↦ by field_simp [hl]
    simpa using (tendsto_inv_atTop_zero.sub tendsto_const_nhds).congr' heq
  have hb : Tendsto (fun l : ℝ ↦ 1 + (1 - l) / l * x) atTop (𝓝 (1 - x)) := by
    rw [sub_eq_add_neg]
    exact (tendsto_const_nhds (x := (1 : ℝ))).add (by simpa using hslope.mul tendsto_const_nhds)
  have hev : ∀ᶠ (l : ℝ) in atTop, powerTransform x (l : EReal) =
      (l / (1 - l)) * Real.log (1 + (1 - l) / l * x) *
        expm1Div ((1 / (1 - l)) * Real.log (1 + (1 - l) / l * x)) := by
    filter_upwards [eventually_gt_atTop 1, hb.eventually (Ioi_mem_nhds (sub_pos.mpr hx))] with
      l hl1 hbase
    rw [powerTransform_coe_pos_ne_one (zero_lt_one.trans hl1) hl1.ne', Real.rpow_def_of_pos hbase,
      mul_comm (Real.log _), ← mul_expm1Div_eq]
    field_simp [sub_ne_zero.mpr hl1.ne]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hlog : Tendsto (fun l : ℝ ↦ Real.log (1 + (1 - l) / l * x)) atTop (𝓝 (Real.log (1 - x))) :=
    (Real.continuousAt_log (sub_pos.mpr hx).ne').tendsto.comp hb
  have hcoef : Tendsto (fun l : ℝ ↦ l / (1 - l)) atTop (𝓝 (-1)) := by
    have heq : ∀ᶠ (l : ℝ) in atTop, ((1 - l) / l)⁻¹ = l / (1 - l) :=
      (eventually_ne_atTop 0).mono fun l _ ↦ by rw [inv_div]
    simpa using (hslope.inv₀ (by norm_num)).congr' heq
  have hinv : Tendsto (fun l : ℝ ↦ (1 : ℝ) / (1 - l)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun l : ℝ ↦ 1 - l) atTop atBot := by
      simpa [sub_eq_add_neg] using
        (tendsto_const_nhds (x := (1 : ℝ))).add_atBot tendsto_neg_atTop_atBot
    have hinv0 : Tendsto (fun l : ℝ ↦ (1 - l)⁻¹) atTop (𝓝 0) := tendsto_inv_atBot_zero.comp hbot
    simpa [one_div] using hinv0
  have harg : Tendsto (fun l : ℝ ↦ (1 : ℝ) / (1 - l) * Real.log (1 + (1 - l) / l * x))
      atTop (𝓝 0) := by
    simpa using hinv.mul hlog
  simpa using (hcoef.mul hlog).mul (tendsto_expm1Div_zero.comp harg)

/-- Limit as `λ → -∞` for all `x : ℝ`: `f(x, λ) → 1 - exp(-x) = f(x, -∞)`. -/
theorem tendsto_powerTransform_atBot (x : ℝ) :
    Tendsto (fun l : ℝ ↦ powerTransform x (l : EReal)) atBot (𝓝 (powerTransform x ⊥)) := by
  rw [powerTransform_bot]
  have hdiv : Tendsto (fun l : ℝ ↦ -x / l) atBot (𝓝 0) :=
    (tendsto_const_nhds (x := -x)).div_atBot tendsto_id
  have hev : ∀ᶠ (l : ℝ) in atBot, powerTransform x (l : EReal) =
      -(l / (l + 1)) * (Real.exp ((l + 1) * (-x / l) * psi (-x / l)) - 1) := by
    have hbase : ∀ᶠ (l : ℝ) in atBot, 0 < 1 - x / l := by
      have hb : Tendsto (fun l : ℝ ↦ 1 - x / l) atBot (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atBot tendsto_id)
      exact hb.eventually (Ioi_mem_nhds one_pos)
    filter_upwards [eventually_lt_atBot (-1), hbase] with l hl1 hb
    have hgt : -1 < -x / l := by rw [neg_div]; linarith
    rw [powerTransform_coe_neg_ne_neg_one (hl1.trans (by norm_num)) hl1.ne,
      Real.rpow_def_of_pos hb, mul_comm (Real.log _),
      show 1 - x / l = 1 + (-x / l) by ring, ← mul_psi_eq_log hgt]
    ring_nf
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have h1inv : Tendsto (fun l : ℝ ↦ 1 + l⁻¹) atBot (𝓝 (1 + 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atBot_zero
  have hcoef : Tendsto (fun l : ℝ ↦ l / (l + 1)) atBot (𝓝 1) := by
    have heq : ∀ᶠ (l : ℝ) in atBot, (1 + l⁻¹)⁻¹ = l / (l + 1) :=
      (eventually_ne_atBot 0).mono fun l hl ↦ by field_simp [hl]
    simpa using (h1inv.inv₀ (by norm_num)).congr' heq
  have hratio : Tendsto (fun l : ℝ ↦ (l + 1) * (-x / l)) atBot (𝓝 (-x)) := by
    have hlim : Tendsto (fun l : ℝ ↦ (1 + l⁻¹) * (-x)) atBot (𝓝 ((1 + 0) * (-x))) :=
      h1inv.mul tendsto_const_nhds
    simpa using hlim.congr' ((eventually_ne_atBot 0).mono fun l hl ↦ by field_simp [hl])
  have harg : Tendsto (fun l : ℝ ↦ (l + 1) * (-x / l) * psi (-x / l)) atBot (𝓝 (-x)) := by
    simpa using hratio.mul (tendsto_psi_zero.comp hdiv)
  have hexp : Tendsto (fun l : ℝ ↦ Real.exp ((l + 1) * (-x / l) * psi (-x / l)))
      atBot (𝓝 (Real.exp (-x))) := (Real.continuous_exp.tendsto (-x)).comp harg
  simpa using (hcoef.neg).mul (hexp.sub tendsto_const_nhds)

/-! ### 4. Section 8 Numerically Stable Equivalences (`eq:stablecases`, L372–386) -/

/-- The `expm1`/`log1p` piecewise transform `powerTransformStable` equals `powerTransform`
everywhere on `MemDomain` (`eq:stablecases`). -/
theorem powerTransformStable_eq_powerTransform {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    powerTransformStable x lam = powerTransform x lam := by
  induction lam using ereal_cases_elim with
  | htop => simp [powerTransformStable_def, sub_eq_add_neg]
  | hbot => simp [powerTransformStable_def]
  | hone => simp [powerTransformStable_def, one_ne_top, one_ne_bot]
  | hzero => simp [powerTransformStable_def]
  | hnegone =>
    rw [powerTransformStable_def]
    simp [one_ne_top, one_ne_bot, show ((-1 : EReal).toReal) = -1 by simp]
    norm_num
  | hpos l hl0 hl1 =>
    rw [memDomain_coe_pos_ne_one hl0 hl1] at hx
    rw [powerTransformStable_def]
    simp [EReal.coe_ne_top l, EReal.coe_ne_bot l, hl1, hl0,
      Real.rpow_def_of_pos hx, mul_comm (Real.log _)]
  | hneg l hl0 hln1 =>
    rw [memDomain_coe_neg_ne_neg_one hl0 hln1] at hx
    rw [powerTransformStable_def, powerTransform_coe_neg_ne_neg_one hl0 hln1]
    simp only [EReal.coe_ne_top l, EReal.coe_ne_bot l, ↓reduceIte, EReal.toReal_coe,
      hl0.ne, hl0.not_gt, hln1, (by linarith : l ≠ 1), powerExpm1_apply, powerLog1p_apply]
    rw [Real.rpow_def_of_pos hx, show 1 + -(1 / l) * x = 1 - x / l by ring, mul_comm (Real.log _)]

/-- Numerically stable root form `powerTransformStableRoot` equals `powerTransformRoot` whenever
the base is positive (L372). -/
theorem powerTransformStableRoot_eq_powerTransformRoot (x lam : ℝ)
    (hpos : 0 < 1 + (2 - |lam| - lam) / (2 * |lam|) * x) :
    powerTransformStableRoot x lam = powerTransformRoot x lam := by
  rw [powerTransformStableRoot_def, powerTransformRoot_def, powerExpm1_apply, powerLog1p_apply,
    Real.rpow_def_of_pos hpos, mul_comm (Real.log _)]

/-- Numerically stable root form `powerTransformStableRoot` equals `powerTransform` on
`MemDomain` for `lam ∉ {0, 1, -1}` (L372). -/
theorem powerTransformStableRoot_eq_powerTransform (x lam : ℝ)
    (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) (hln1 : lam ≠ -1) (hx : MemDomain x (lam : EReal)) :
    powerTransformStableRoot x lam = powerTransform x (lam : EReal) := by
  have hpos : 0 < 1 + (2 - |lam| - lam) / (2 * |lam|) * x := by
    rcases lt_or_gt_of_ne hl0 with hneg | hpos
    · rw [memDomain_coe_neg_ne_neg_one hneg hln1] at hx
      rwa [show (2 - |lam| - lam) / (2 * |lam|) * x = -(x / lam) by
        rw [abs_of_neg hneg]; field_simp [hl0]; ring, ← sub_eq_add_neg]
    · rw [memDomain_coe_pos_ne_one hpos hl1] at hx
      rwa [show (2 - |lam| - lam) / (2 * |lam|) * x = (1 - lam) / lam * x by
        rw [abs_of_pos hpos]; field_simp [hl0]; ring]
  rw [powerTransformStableRoot_eq_powerTransformRoot x lam hpos,
    powerTransformRoot_eq_powerTransform x lam hl0 hl1 hln1]

end Papers.arxiv_2502_10647
