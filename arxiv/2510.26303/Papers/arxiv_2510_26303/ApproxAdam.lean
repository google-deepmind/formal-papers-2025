module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26303.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2510_26303.TechnicalLemmas

/-!
# Asymptotic Approximations of Full-Batch and Per-Sample Adam

Closed-form exponential moving-average expansions, coordinatewise update bounds, Zhang's moment
approximation lemma, the SignGD approximation for `Det-Adam`, and the cyclic momentum
approximation for `Inc-Adam` (the epoch-wise and `AdamProxy` approximations live in
`Papers.arxiv_2510_26303.IncAdamApprox`).

All results are proved under standard Lean axioms. Anchored to `arXiv:2510.26303v3`
(`0_main_iclr2026.tex`, `1_appendix.tex`): Section 2 & Appendix D (`lemma:update_bound`, Zhang
Lemma 6.1, `prop:approxDeterAdam`, `lemma:approx_momentums`). See
`Papers/arxiv_2510_26303/README.md` (`## Formalization Notes`) for statement-level discrepancies
(`β₁ ^ 2 < β₂`, `HasAsymptoticLRRatio η`, and factor $N$ in `prop:approxAdamProxy`).
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### Auxiliary Algebraic Helpers -/
private theorem euclid_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
private theorem ema_sum_eq {d : ℕ} (β : ℝ) (g m : ℕ → EuclideanSpace ℝ (Fin d))
    (hm0 : m 0 = (1 - β) • g 0) (hms : ∀ t, m (t + 1) = β • m t + (1 - β) • g (t + 1)) (t : ℕ) :
    m t = ∑ τ ∈ Finset.range (t + 1), (β ^ τ * (1 - β)) • g (t - τ) := by
  induction t with | zero => simp [hm0] | succ t ih =>
    rw [hms t, ih, Finset.smul_sum]; symm; rw [Finset.sum_range_succ']; congr 1
    · exact Finset.sum_congr rfl fun τ _ ↦ by
        rw [smul_smul, pow_succ', mul_assoc, Nat.succ_sub_succ]
    · simp
private theorem ema_weight_sum (β : ℝ) (t : ℕ) :
    ∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) = 1 - β ^ (t + 1) := by
  induction t with | zero => simp | succ t ih => rw [Finset.sum_range_succ, ih]; ring
private theorem ema_sum_sub_abs_le {β β' : ℝ} (hβ0 : 0 ≤ β) (hββ' : β ≤ β') (hβ1 : β ≤ 1)
    {t : ℕ} {a b B : ℕ → ℝ} (hB : ∀ τ ≤ t, |a τ - b τ| ≤ B τ) :
    |∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * a τ -
        ∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * b τ| ≤
      (1 - β) * ∑ τ ∈ Finset.range (t + 1), β' ^ τ * B τ := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ hτ ↦ ?_)
  have hτ' : τ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hβ0 τ) h1β)]
  exact (mul_le_mul_of_nonneg_left (hB τ hτ') (mul_nonneg (pow_nonneg hβ0 τ) h1β)).trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ0 hββ' τ) h1β)
      ((abs_nonneg _).trans (hB τ hτ'))).trans_eq (by ring)
private theorem ema_sum_sub_abs_le_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {t : ℕ} {a b : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hB : ∀ τ ≤ t, |a τ - b τ| ≤ C) :
    |∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * a τ -
        ∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * b τ| ≤ C := by
  refine (ema_sum_sub_abs_le hβ0 le_rfl hβ1 hB).trans ?_
  rw [← Finset.sum_mul, ← mul_assoc, Finset.mul_sum,
    show ∑ τ ∈ Finset.range (t + 1), (1 - β) * β ^ τ = 1 - β ^ (t + 1) by
      simpa [mul_comm] using ema_weight_sum β t]
  exact (mul_le_mul_of_nonneg_right
    (by linarith [pow_nonneg hβ0 (t + 1)]) hC).trans_eq (one_mul _)
theorem abs_sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) {w₁ w₂ g : ι → ℝ}
    {C : ℝ} (hw₁ : ∀ i ∈ s, 0 ≤ w₁ i) (hw₂ : ∀ i ∈ s, 0 < w₂ i) (hC : 0 ≤ C)
    (hb : ∑ i ∈ s, w₁ i ^ 2 / w₂ i ≤ C) :
    |∑ i ∈ s, w₁ i * g i| ≤ Real.sqrt C * Real.sqrt (∑ i ∈ s, w₂ i * g i ^ 2) := by
  set a : ι → ℝ := fun i ↦ Real.sqrt (w₂ i) * |g i|
  set b : ι → ℝ := fun i ↦ w₁ i / Real.sqrt (w₂ i)
  have hsum : |∑ i ∈ s, w₁ i * g i| ≤ ∑ i ∈ s, a i * b i :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun i hi ↦ by
      rw [abs_mul, abs_of_nonneg (hw₁ i hi)]; dsimp [a, b]
      field_simp [(Real.sqrt_pos.mpr (hw₂ i hi)).ne']
  have ha : ∑ i ∈ s, a i ^ 2 = ∑ i ∈ s, w₂ i * g i ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (hw₂ i hi).le, sq_abs]
  have hb' : ∑ i ∈ s, b i ^ 2 ≤ C := (Finset.sum_congr rfl fun i hi ↦ by
    dsimp [b]; rw [div_pow, Real.sq_sqrt (hw₂ i hi).le]).trans_le hb
  have hv : 0 ≤ ∑ i ∈ s, w₂ i * g i ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw₂ i hi).le (sq_nonneg _)
  have hsq : |∑ i ∈ s, w₁ i * g i| ^ 2 ≤
      (Real.sqrt C * Real.sqrt (∑ i ∈ s, w₂ i * g i ^ 2)) ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq s a b).trans
      (by rw [ha]; exact (mul_le_mul_of_nonneg_left hb' hv).trans_eq (by
        rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hv, mul_comm])))
  nlinarith [abs_nonneg (∑ i ∈ s, w₁ i * g i),
    mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg (∑ i ∈ s, w₂ i * g i ^ 2))]
private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b :=
    abs_sub_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg b], by linarith [Real.sqrt_nonneg a]⟩
  have h2 : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)), ← abs_mul,
      show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
        Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [← Real.sqrt_sq (abs_nonneg _)]; exact Real.sqrt_le_sqrt
    (by rw [sq]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq h2)
theorem div_abs_eq_sign (a : ℝ) : a / |a| = Real.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [abs_of_neg h, Real.sign_of_neg h, div_neg, div_self h.ne]
  · simp
  · rw [abs_of_pos h, Real.sign_of_pos h, div_self h.ne']
theorem abs_sign_le_one (a : ℝ) : |Real.sign a| ≤ 1 := by
  rcases lt_trichotomy a 0 with h | rfl | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
private theorem abs_div_sub_div_le_of_half {a b a' b' : ℝ} (hb : 0 < b)
    (hdiff : |b' - b| ≤ b / 2) :
    0 < b' ∧ |a' / b' - a / b| ≤ 2 * (|a' - a| / b + |a / b| * (|b' - b| / b)) := by
  have hb'_ge : b / 2 ≤ b' := by linarith [(abs_le.mp hdiff).1]
  have hb'_pos : 0 < b' := by linarith
  refine ⟨hb'_pos, ?_⟩
  rw [show a' / b' - a / b = ((a' - a) - (a / b) * (b' - b)) / b' by
    field_simp [hb.ne', hb'_pos.ne']; ring, abs_div, abs_of_pos hb'_pos]
  exact ((div_le_div_of_nonneg_right ((abs_sub _ _).trans (by rw [abs_mul])) hb'_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) hb'_ge)).trans_eq (by ring)
private theorem lInfNorm_sub_le_sum_Icc {d : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin d))
    (r : ℕ → ℝ) (hstep : ∀ u, lInfNorm (w (u + 1) - w u) ≤ r u) {t τ : ℕ} (hτ : τ ≤ t) :
    lInfNorm (w t - w (t - τ)) ≤ ∑ τ' ∈ Finset.Icc 1 τ, r (t - τ') := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    have hIcc : Finset.Icc 1 (τ + 1) = insert (τ + 1) (Finset.Icc 1 τ) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show w t - w (t - (τ + 1)) =
        (w t - w (t - τ)) + (w (t - (τ + 1) + 1) - w (t - (τ + 1))) by
        rw [show t - (τ + 1) + 1 = t - τ by omega]; abel, hIcc, Finset.sum_insert (by simp)]
    exact (lInfNorm_add_le _ _).trans
      (by linarith [ih (Nat.le_of_succ_le hτ), hstep (t - (τ + 1))])
theorem sampleGrad_ne_zero {N d : ℕ} (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) (j : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) : sampleGrad ℓ x j w k ≠ 0 := by
  rw [sampleGrad_apply]
  exact mul_ne_zero (ℓ.deriv_neg _).ne ((hasNonzeroCoords_iff x).mp hnz j k)
private theorem abs_coord_le_l1DataRadius {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : Fin d) : |x i k| ≤ l1DataRadius x :=
  (by rw [lOneNorm_def]; exact Finset.single_le_sum (f := fun l : Fin d ↦ |x i l|)
        (fun l _ ↦ abs_nonneg _) (Finset.mem_univ k) :
    |x i k| ≤ lOneNorm (x i)).trans (lOneNorm_le_l1DataRadius x i)
private theorem l1DataRadius_pos {N d : ℕ} [NeZero N] (hd : 0 < d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) : 0 < l1DataRadius x :=
  (abs_pos.mpr ((hasNonzeroCoords_iff x).mp hnz ⟨0, NeZero.pos N⟩ ⟨0, hd⟩)).trans_le
    (abs_coord_le_l1DataRadius x ⟨0, NeZero.pos N⟩ ⟨0, hd⟩)
private theorem sq_lt_of_nonneg_le_of_pos_lt_one {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) : β₁ ^ 2 < β₂ := by nlinarith
/-! ### Closed-Form EMA Expansions and Second-Moment Positivity -/
/-- Closed-form exponential moving average expansion of `detAdamM`. -/
theorem detAdamM_eq_sum {N d : ℕ} (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (β₁ β₂ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detAdamM ℓ x η β₁ β₂ w₀ t = ∑ τ ∈ Finset.range (t + 1),
        (β₁ ^ τ * (1 - β₁)) • empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ (t - τ)) :=
  ema_sum_eq β₁ (fun u ↦ empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ u))
    (detAdamM ℓ x η β₁ β₂ w₀) (by simp) (detAdamM_succ ℓ x η β₁ β₂ w₀) t
/-- Closed-form exponential moving average expansion of `detAdamV`. -/
theorem detAdamV_eq_sum {N d : ℕ} (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (β₁ β₂ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detAdamV ℓ x η β₁ β₂ w₀ t = ∑ τ ∈ Finset.range (t + 1),
        (β₂ ^ τ * (1 - β₂)) • entrySq (empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ (t - τ))) :=
  ema_sum_eq β₂ (fun u ↦ entrySq (empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ u)))
    (detAdamV ℓ x η β₁ β₂ w₀) (by simp) (detAdamV_succ ℓ x η β₁ β₂ w₀) t
/-- Closed-form exponential moving average expansion of `incAdamM`. -/
theorem incAdamM_eq_sum {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    incAdamM ℓ x η β₁ β₂ w₀ t = ∑ τ ∈ Finset.range (t + 1), (β₁ ^ τ * (1 - β₁)) •
        sampleGrad ℓ x (Fin.ofNat N (t - τ)) (incAdamW ℓ x η β₁ β₂ w₀ (t - τ)) :=
  ema_sum_eq β₁ (fun u ↦ sampleGrad ℓ x (Fin.ofNat N u) (incAdamW ℓ x η β₁ β₂ w₀ u))
    (incAdamM ℓ x η β₁ β₂ w₀) (by simp) (incAdamM_succ ℓ x η β₁ β₂ w₀) t
/-- Closed-form exponential moving average expansion of `incAdamV`. -/
theorem incAdamV_eq_sum {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    incAdamV ℓ x η β₁ β₂ w₀ t = ∑ τ ∈ Finset.range (t + 1), (β₂ ^ τ * (1 - β₂)) •
        entrySq (sampleGrad ℓ x (Fin.ofNat N (t - τ)) (incAdamW ℓ x η β₁ β₂ w₀ (t - τ))) :=
  ema_sum_eq β₂ (fun u ↦ entrySq (sampleGrad ℓ x (Fin.ofNat N u) (incAdamW ℓ x η β₁ β₂ w₀ u)))
    (incAdamV ℓ x η β₁ β₂ w₀) (by simp) (incAdamV_succ ℓ x η β₁ β₂ w₀) t
/-- Nonnegativity of every coordinate of `detAdamV` when $0 \le \beta_2 \le 1$. -/
theorem detAdamV_nonneg {N d : ℕ} (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) {β₁ β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) : 0 ≤ detAdamV ℓ x η β₁ β₂ w₀ t k := by
  rw [detAdamV_eq_sum, euclid_sum_apply]; exact Finset.sum_nonneg fun τ _ ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, entrySq_apply]
    exact mul_nonneg (mul_nonneg (pow_nonneg hβ₂0 τ) (sub_nonneg.mpr hβ₂1)) (sq_nonneg _)
/-- Strict positivity of every coordinate of `incAdamV` under nonzero coordinates and
$0 \le \beta_2 < 1$. -/
theorem incAdamV_pos {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) (η : ℕ → ℝ)
    {β₁ β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (w₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) : 0 < incAdamV ℓ x η β₁ β₂ w₀ t k := by
  rw [incAdamV_eq_sum, euclid_sum_apply]
  refine (mul_pos (sub_pos.mpr hβ₂1) (sq_pos_of_ne_zero (sampleGrad_ne_zero ℓ hnz
    (Fin.ofNat N (t - 0)) (incAdamW ℓ x η β₁ β₂ w₀ (t - 0)) k))).trans_le ?_
  simpa only [PiLp.smul_apply, smul_eq_mul, entrySq_apply, pow_zero, one_mul] using
    Finset.single_le_sum (f := fun τ ↦ ((β₂ ^ τ * (1 - β₂)) •
      entrySq (sampleGrad ℓ x (Fin.ofNat N (t - τ)) (incAdamW ℓ x η β₁ β₂ w₀ (t - τ)))) k)
      (fun τ _ ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, entrySq_apply]
        exact mul_nonneg (mul_nonneg (pow_nonneg hβ₂0 τ) (sub_nonneg.mpr hβ₂1.le)) (sq_nonneg _))
      (Finset.mem_range.mpr (Nat.zero_lt_succ t))
/-! ### Coordinatewise Update Bound (`lemma:update_bound`) -/
/-- Coordinatewise Adam update bound constant
$\alpha(\beta_1, \beta_2) =
\sqrt{\frac{\beta_2(1 - \beta_1)^2}{(1 - \beta_2)(\beta_2 - \beta_1^2)}}$. -/
noncomputable def adamUpdateBoundConst (β₁ β₂ : ℝ) : ℝ :=
  Real.sqrt (β₂ * (1 - β₁) ^ 2 / ((1 - β₂) * (β₂ - β₁ ^ 2)))
theorem adamUpdateBoundConst_def (β₁ β₂ : ℝ) :
    adamUpdateBoundConst β₁ β₂ =
      Real.sqrt (β₂ * (1 - β₁) ^ 2 / ((1 - β₂) * (β₂ - β₁ ^ 2))) := by rfl
theorem adamUpdateBoundConst_pos {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hsq : β₁ ^ 2 < β₂) (hβ₂ : β₂ < 1) :
    0 < adamUpdateBoundConst β₁ β₂ := by
  rw [adamUpdateBoundConst_def]; have hβ₂_pos : 0 < β₂ := lt_of_le_of_lt (sq_nonneg β₁) hsq
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hβ₂_pos (sq_pos_of_pos (by nlinarith)))
    (mul_pos (sub_pos.mpr hβ₂) (sub_pos.mpr hsq)))
private theorem ema_abs_le_const_mul_sqrt {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hsq : β₁ ^ 2 < β₂) (hβ₂ : β₂ < 1) (g : ℕ → ℝ) (t : ℕ) :
    |∑ τ ∈ Finset.range (t + 1), β₁ ^ τ * (1 - β₁) * g (t - τ)| ≤
      adamUpdateBoundConst β₁ β₂ *
        Real.sqrt (∑ τ ∈ Finset.range (t + 1), β₂ ^ τ * (1 - β₂) * (g (t - τ)) ^ 2) := by
  have hβ₂_pos : 0 < β₂ := lt_of_le_of_lt (sq_nonneg β₁) hsq
  have h1β₁ : 0 < 1 - β₁ := by nlinarith
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂; have hdiff : 0 < β₂ - β₁ ^ 2 := sub_pos.mpr hsq
  rw [adamUpdateBoundConst_def]
  refine abs_sum_mul_le_sqrt_mul_sqrt (Finset.range (t + 1)) (fun τ _ ↦ by positivity)
    (fun τ _ ↦ mul_pos (pow_pos hβ₂_pos τ) h1β₂) (by positivity) ?_
  set q := β₁ ^ 2 / β₂; have hq1 : q < 1 := (div_lt_one hβ₂_pos).mpr hsq
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have heq : ∑ τ ∈ Finset.range (t + 1), (β₁ ^ τ * (1 - β₁)) ^ 2 / (β₂ ^ τ * (1 - β₂)) =
      ((1 - β₁) ^ 2 / (1 - β₂)) * ∑ τ ∈ Finset.range (t + 1), q ^ τ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_; dsimp [q]
    rw [mul_pow, div_pow, ← pow_mul, mul_comm τ 2, pow_mul]
    field_simp [(pow_pos hβ₂_pos τ).ne', h1β₂.ne']
  have hgeom : ∑ τ ∈ Finset.range (t + 1), q ^ τ ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq1.ne (t + 1), show (q ^ (t + 1) - 1) / (q - 1) = (1 - q ^ (t + 1)) / (1 - q)
      by field_simp [h1q.ne', sub_ne_zero.mpr hq1.ne]; ring, ← one_div]
    exact div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (show 0 ≤ q by positivity) (t + 1)]) h1q.le
  rw [heq]; refine (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq ?_
  dsimp [q]; field_simp [hβ₂_pos.ne', h1β₂.ne', hdiff.ne']
private theorem step_lInfNorm_le_of_ratio {d : ℕ} {m v : EuclideanSpace ℝ (Fin d)}
    {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hr : ∀ k : Fin d, |m k| ≤ c * Real.sqrt (v k)) :
    lInfNorm (-(s • entryDivSqrt m v)) ≤ c * s := by
  rw [lInfNorm_neg, lInfNorm_le_iff (mul_nonneg hc hs)]; intro k
  rw [PiLp.smul_apply, smul_eq_mul, entryDivSqrt_apply, abs_mul, abs_of_nonneg hs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hs
  by_cases hv : Real.sqrt (v k) = 0
  · rw [hv, div_zero, abs_zero]; exact hc
  · have hv_pos : 0 < Real.sqrt (v k) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
    rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hr k
/-- Coordinatewise moment ratio bound for `Det-Adam` under strict $\beta_1^2 < \beta_2$. -/
theorem lemma_update_bound_detAdam {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hsq : β₁ ^ 2 < β₂) (hβ₂ : β₂ < 1) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    |detAdamM ℓ x η β₁ β₂ w₀ t k| ≤
      adamUpdateBoundConst β₁ β₂ * Real.sqrt (detAdamV ℓ x η β₁ β₂ w₀ t k) := by
  rw [detAdamM_eq_sum, detAdamV_eq_sum, euclid_sum_apply, euclid_sum_apply]
  simpa only [PiLp.smul_apply, smul_eq_mul, entrySq_apply] using
    ema_abs_le_const_mul_sqrt hβ₁ hsq hβ₂ (fun u ↦ empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ u) k) t
/-- Single-step $\ell_\infty$ displacement bound for `Det-Adam`. -/
theorem detAdamW_step_lInfNorm_le {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hsq : β₁ ^ 2 < β₂) (hβ₂ : β₂ < 1) (w₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hη : 0 ≤ η t) :
    lInfNorm (detAdamW ℓ x η β₁ β₂ w₀ (t + 1) - detAdamW ℓ x η β₁ β₂ w₀ t) ≤
      adamUpdateBoundConst β₁ β₂ * η t := by
  rw [detAdamW_succ, sub_sub_cancel_left]
  exact step_lInfNorm_le_of_ratio (adamUpdateBoundConst_pos hβ₁ hsq hβ₂).le hη
    (lemma_update_bound_detAdam ℓ x η hβ₁ hsq hβ₂ w₀ t)
/-- Coordinatewise moment ratio bound for `Inc-Adam` under strict $\beta_1^2 < \beta_2$. -/
theorem lemma_update_bound_incAdam {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hsq : β₁ ^ 2 < β₂) (hβ₂ : β₂ < 1) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    |incAdamM ℓ x η β₁ β₂ w₀ t k| ≤
      adamUpdateBoundConst β₁ β₂ * Real.sqrt (incAdamV ℓ x η β₁ β₂ w₀ t k) := by
  rw [incAdamM_eq_sum, incAdamV_eq_sum, euclid_sum_apply, euclid_sum_apply]
  simpa only [PiLp.smul_apply, smul_eq_mul, entrySq_apply] using ema_abs_le_const_mul_sqrt
    hβ₁ hsq hβ₂ (fun u ↦ sampleGrad ℓ x (Fin.ofNat N u) (incAdamW ℓ x η β₁ β₂ w₀ u) k) t
/-- Single-step $\ell_\infty$ displacement bound for `Inc-Adam`. -/
theorem incAdamW_step_lInfNorm_le {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hsq : β₁ ^ 2 < β₂) (hβ₂ : β₂ < 1) (w₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hη : 0 ≤ η t) :
    lInfNorm (incAdamW ℓ x η β₁ β₂ w₀ (t + 1) - incAdamW ℓ x η β₁ β₂ w₀ t) ≤
      adamUpdateBoundConst β₁ β₂ * η t := by
  rw [incAdamW_succ, sub_sub_cancel_left]
  exact step_lInfNorm_le_of_ratio (adamUpdateBoundConst_pos hβ₁ hsq hβ₂).le hη
    (lemma_update_bound_incAdam ℓ x η hβ₁ hsq hβ₂ w₀ t)
/-- Base case $\beta_1 = \beta_2 = 0$ for `Det-Adam`: $|m_t[k]| = \sqrt{v_t[k]}$. -/
theorem detAdamM_abs_eq_sqrt_v_of_zero {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    |detAdamM ℓ x η 0 0 w₀ t k| = Real.sqrt (detAdamV ℓ x η 0 0 w₀ t k) := by
  cases t <;> simp [detAdamM_zero, detAdamM_succ, detAdamV_zero, detAdamV_succ, entrySq_apply,
    Real.sqrt_sq_eq_abs]
/-- Single-step $\ell_\infty$ bound for `Det-Adam` at $\beta_1 = \beta_2 = 0$. -/
theorem detAdamW_step_lInfNorm_le_of_zero {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (hη : 0 ≤ η t) :
    lInfNorm (detAdamW ℓ x η 0 0 w₀ (t + 1) - detAdamW ℓ x η 0 0 w₀ t) ≤ η t := by
  rw [detAdamW_succ, sub_sub_cancel_left]
  simpa using step_lInfNorm_le_of_ratio zero_le_one hη fun k ↦ by
    rw [one_mul, detAdamM_abs_eq_sqrt_v_of_zero]
/-- Base case $\beta_1 = \beta_2 = 0$ for `Inc-Adam`: $|m_t[k]| = \sqrt{v_t[k]}$. -/
theorem incAdamM_abs_eq_sqrt_v_of_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    |incAdamM ℓ x η 0 0 w₀ t k| = Real.sqrt (incAdamV ℓ x η 0 0 w₀ t k) := by
  cases t <;> simp [incAdamM_zero, incAdamM_succ, incAdamV_zero, incAdamV_succ, entrySq_apply,
    Real.sqrt_sq_eq_abs]
/-- Single-step $\ell_\infty$ bound for `Inc-Adam` at $\beta_1 = \beta_2 = 0$. -/
theorem incAdamW_step_lInfNorm_le_of_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (hη : 0 ≤ η t) :
    lInfNorm (incAdamW ℓ x η 0 0 w₀ (t + 1) - incAdamW ℓ x η 0 0 w₀ t) ≤ η t := by
  rw [incAdamW_succ, sub_sub_cancel_left]
  simpa using step_lInfNorm_le_of_ratio zero_le_one hη fun k ↦ by
    rw [one_mul, incAdamM_abs_eq_sqrt_v_of_zero]
private theorem abs_margin_sub_le {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {w : ℕ → EuclideanSpace ℝ (Fin d)}
    {η : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α) (hη : ∀ u, 0 ≤ η u)
    (hstep : ∀ u, lInfNorm (w (u + 1) - w u) ≤ α * η u) {t τ : ℕ} (hτ : τ ≤ t) (j : Fin N) :
    |⟪w (t - τ), x j⟫_ℝ - ⟪w t, x j⟫_ℝ| ≤
      α * l1DataRadius x * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') := by
  have hdisp : lInfNorm (w t - w (t - τ)) ≤ α * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') := by
    simpa [Finset.mul_sum] using lInfNorm_sub_le_sum_Icc w (fun u ↦ α * η u) hstep hτ
  rw [← inner_sub_left, ← neg_sub, inner_neg_left, abs_neg]
  exact (abs_inner_le_lInfNorm_mul_lOneNorm _ _).trans <|
    (mul_le_mul hdisp (lOneNorm_le_l1DataRadius x j) (lOneNorm_nonneg _)
      (mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ hη _))).trans_eq (by ring)
/-! ### Full-Batch Moment Approximation and SignGD Limit (`prop:approxDeterAdam`) -/
/-- Moment approximation bounds for full-batch `Det-Adam`, proved directly from
`IsAdmissibleLR`, `lemma_update_bound_detAdam`, and surrogate derivative stability. -/
theorem zhang_lemma_6_1 {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂)
    (hβ₂1 : β₂ < 1) :
    ∃ (t₁ : ℕ) (c_m c_v : ℝ), 0 < c_m ∧ 0 < c_v ∧
      ∀ (w₀ : EuclideanSpace ℝ (Fin d)), ∀ t > t₁, ∀ k : Fin d,
        |detAdamM ℓ x η β₁ β₂ w₀ t k -
            (1 - β₁ ^ (t + 1)) * empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) k| ≤
          c_m * η t * proxyFn ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) ∧
        |Real.sqrt (detAdamV ℓ x η β₁ β₂ w₀ t k) -
            Real.sqrt (1 - β₂ ^ (t + 1)) * (|empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) k|)| ≤
          c_v * Real.sqrt (η t) * proxyFn ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, 1, 1, zero_lt_one, zero_lt_one, fun _ _ _ k ↦ Fin.elim0 k⟩
  have hsq : β₁ ^ 2 < β₂ := sq_lt_of_nonneg_le_of_pos_lt_one hβ₁ h12 hβ₂0 hβ₂1
  set α := adamUpdateBoundConst β₁ β₂; set D := l1DataRadius x
  have hα_pos := adamUpdateBoundConst_pos hβ₁ hsq hβ₂1; have hD_pos := l1DataRadius_pos hd hnz
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, _, _, _, hη_ema⟩ := hη
  obtain ⟨t₁_m, c₂_m, hc₂_m, hbound_m⟩ := hη_ema β₂ ⟨hβ₂0, hβ₂1⟩ (α * D) (mul_pos hα_pos hD_pos)
  obtain ⟨t₁_v, c₂_v, hc₂_v, hbound_v⟩ := hη_ema β₂ ⟨hβ₂0, hβ₂1⟩ (2 * α * D) (by positivity)
  set c_m := (1 - β₁) * D * c₂_m; set c_v := Real.sqrt (3 * (1 - β₂) * D ^ 2 * c₂_v)
  refine ⟨max t₁_m t₁_v, c_m, c_v, mul_pos (mul_pos (by linarith) hD_pos) hc₂_m,
    Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) h1β₂)
      (sq_pos_of_pos hD_pos)) hc₂_v), fun w₀ t ht k ↦ ?_⟩
  set w := detAdamW ℓ x η β₁ β₂ w₀
  have hmargin : ∀ τ ≤ t, ∀ j : Fin N,
      |⟪w (t - τ), x j⟫_ℝ - ⟪w t, x j⟫_ℝ| ≤ α * D * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') :=
    fun τ hτ j ↦ abs_margin_sub_le hα_pos.le (fun u ↦ (hη_pos u).le)
      (fun u ↦ detAdamW_step_lInfNorm_le ℓ x η hβ₁ hsq hβ₂1 w₀ (hη_pos u).le) hτ j
  have hxk_le_D : ∀ j : Fin N, |x j k| ≤ D := fun j ↦ abs_coord_le_l1DataRadius x j k; constructor
  · rw [detAdamM_eq_sum, euclid_sum_apply, ← ema_weight_sum β₁ t, Finset.sum_mul]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hg_diff : ∀ τ ≤ t, |empGrad ℓ x (w (t - τ)) k - empGrad ℓ x (w t) k| ≤
        (D * proxyFn ℓ x (w t)) * (Real.exp (α * D * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) :=
      fun τ hτ ↦ by
        set u := α * D * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')
        rw [show empGrad ℓ x (w (t - τ)) k - empGrad ℓ x (w t) k = (N : ℝ)⁻¹ *
            ∑ j : Fin N, (ℓ.deriv ⟪w (t - τ), x j⟫_ℝ - ℓ.deriv ⟪w t, x j⟫_ℝ) * x j k by
            simp only [empGrad_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
              sampleGrad_apply, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring,
          abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        have hsum : |∑ j : Fin N, (ℓ.deriv ⟪w (t - τ), x j⟫_ℝ - ℓ.deriv ⟪w t, x j⟫_ℝ) * x j k| ≤
            ∑ j : Fin N, (Real.exp u - 1) * |ℓ.deriv ⟪w t, x j⟫_ℝ| * D :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [show (ℓ.deriv ⟪w (t - τ), x j⟫_ℝ - ℓ.deriv ⟪w t, x j⟫_ℝ) * x j k =
              (ℓ.deriv ⟪w (t - τ), x j⟫_ℝ / ℓ.deriv ⟪w t, x j⟫_ℝ - 1) *
                ℓ.deriv ⟪w t, x j⟫_ℝ * x j k by field_simp [(ℓ.deriv_neg _).ne], abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_right ((lemma_losses_prop ℓ _ _).trans
              (sub_le_sub_right (Real.exp_le_exp.mpr (hmargin τ hτ j)) 1)) (abs_nonneg _))
              (hxk_le_D j) (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp
                (mul_nonneg (mul_nonneg hα_pos.le hD_pos.le)
                  (Finset.sum_nonneg fun _ _ ↦ (hη_pos _).le)))) (abs_nonneg _)))
        exact (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hN_pos).le).trans_eq
          (by rw [proxyFn_eq_inv_mul_sum_abs, ← Finset.sum_mul, ← Finset.mul_sum]; ring)
    refine (ema_sum_sub_abs_le hβ₁ h12 (h12.trans hβ₂1.le) hg_diff).trans ?_
    simp_rw [mul_left_comm (β₂ ^ _) (D * proxyFn ℓ x (w t)), ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hbound_m t (le_trans (le_max_left _ _) (Nat.le_of_lt ht)))
      (mul_nonneg hD_pos.le (proxyFn_pos ℓ x (w t)).le)) (by linarith)).trans_eq
      (by dsimp [c_m]; ring)
  · have h1β₂t : 0 ≤ 1 - β₂ ^ (t + 1) := sub_nonneg.mpr (pow_le_one₀ hβ₂0.le hβ₂1.le)
    rw [show Real.sqrt (1 - β₂ ^ (t + 1)) * |empGrad ℓ x (w t) k| =
      Real.sqrt ((1 - β₂ ^ (t + 1)) * (empGrad ℓ x (w t) k) ^ 2) by
      rw [Real.sqrt_mul h1β₂t, Real.sqrt_sq_eq_abs]]
    refine (abs_sqrt_sub_sqrt_le (detAdamV_nonneg ℓ x η hβ₂0.le hβ₂1.le w₀ t k)
      (mul_nonneg h1β₂t (sq_nonneg _))).trans ?_
    have hv_bound : |detAdamV ℓ x η β₁ β₂ w₀ t k -
          (1 - β₂ ^ (t + 1)) * (empGrad ℓ x (w t) k) ^ 2| ≤
        (3 * (1 - β₂) * D ^ 2 * c₂_v) * η t * (proxyFn ℓ x (w t)) ^ 2 := by
      rw [detAdamV_eq_sum, euclid_sum_apply, ← ema_weight_sum β₂ t, Finset.sum_mul]
      simp only [PiLp.smul_apply, smul_eq_mul, entrySq_apply]
      have hsq_diff : ∀ τ ≤ t, |(empGrad ℓ x (w (t - τ)) k) ^ 2 - (empGrad ℓ x (w t) k) ^ 2| ≤
          (3 * D ^ 2 * (proxyFn ℓ x (w t)) ^ 2) *
            (Real.exp (2 * α * D * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) := fun τ hτ ↦ by
        set u := α * D * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')
        set a : Fin N → ℝ := fun i ↦ ⟪w (t - τ), x i⟫_ℝ; set b : Fin N → ℝ := fun i ↦ ⟪w t, x i⟫_ℝ
        have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg hα_pos.le hD_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ (hη_pos _).le)
        have hexp : ∀ v : EuclideanSpace ℝ (Fin d), (empGrad ℓ x v k) ^ 2 = (N : ℝ)⁻¹ ^ 2 *
            ∑ i : Fin N, ∑ j : Fin N,
              ℓ.deriv ⟪v, x i⟫_ℝ * ℓ.deriv ⟪v, x j⟫_ℝ * (x i k * x j k) := fun v ↦ by
          rw [empGrad_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, mul_pow,
            sq (∑ i : Fin N, sampleGrad ℓ x i v k), Finset.sum_mul]
          congr 1; simp_rw [Finset.mul_sum, sampleGrad_apply]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hexp (w (t - τ)), hexp (w t), ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (sq_nonneg (N : ℝ)⁻¹)]
        have hdouble : |∑ i : Fin N,
              (∑ j : Fin N, ℓ.deriv (a i) * ℓ.deriv (a j) * (x i k * x j k) -
                ∑ j : Fin N, ℓ.deriv (b i) * ℓ.deriv (b j) * (x i k * x j k))| ≤
            ∑ i : Fin N, ∑ j : Fin N,
              3 * (Real.exp (2 * u) - 1) * |ℓ.deriv (b i)| * |ℓ.deriv (b j)| * D ^ 2 :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [show ℓ.deriv (a i) * ℓ.deriv (a j) * (x i k * x j k) -
                  ℓ.deriv (b i) * ℓ.deriv (b j) * (x i k * x j k) =
                ((ℓ.deriv (a i) * ℓ.deriv (a j)) / (ℓ.deriv (b i) * ℓ.deriv (b j)) - 1) *
                  (ℓ.deriv (b i) * ℓ.deriv (b j)) * (x i k * x j k) by
                field_simp [(ℓ.deriv_neg (b i)).ne, (ℓ.deriv_neg (b j)).ne],
              abs_mul, abs_mul, abs_mul, abs_mul]
            have hrat : |(ℓ.deriv (a i) * ℓ.deriv (a j)) / (ℓ.deriv (b i) * ℓ.deriv (b j)) - 1| ≤
                3 * (Real.exp (2 * u) - 1) := by
              have hdij : |a i + a j - b i - b j| ≤ 2 * u := by
                rw [show a i + a j - b i - b j = (a i - b i) + (a j - b j) by ring]
                linarith [abs_add_le (a i - b i) (a j - b j), hmargin τ hτ i, hmargin τ hτ j]
              linarith [lemma_losses_prop2 ℓ (a i) (b i) (a j) (b j), Real.exp_le_exp.mpr hdij,
                Real.exp_le_exp.mpr (by linarith [hmargin τ hτ i] : |a i - b i| ≤ 2 * u),
                Real.exp_le_exp.mpr (by linarith [hmargin τ hτ j] : |a j - b j| ≤ 2 * u)]
            have h3e : 0 ≤ 3 * (Real.exp (2 * u) - 1) :=
              mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
            have hxij : |x i k| * |x j k| ≤ D ^ 2 :=
              (mul_le_mul (hxk_le_D i) (hxk_le_D j) (abs_nonneg _) hD_pos.le).trans_eq (sq D).symm
            exact (mul_le_mul (mul_le_mul_of_nonneg_right hrat (by positivity))
              hxij (by positivity) (by positivity)).trans_eq (by ring : _ =
                3 * (Real.exp (2 * u) - 1) * |ℓ.deriv (b i)| * |ℓ.deriv (b j)| * D ^ 2))
        refine (mul_le_mul_of_nonneg_left hdouble (sq_nonneg _)).trans_eq ?_
        rw [proxyFn_eq_inv_mul_sum_abs, mul_pow, sq (∑ i : Fin N, |ℓ.deriv (b i)|),
          Finset.sum_mul, show 2 * u = 2 * α * D * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') by
            dsimp [u]; ring]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      refine (ema_sum_sub_abs_le hβ₂0.le le_rfl hβ₂1.le hsq_diff).trans ?_
      simp_rw [mul_left_comm (β₂ ^ _) (3 * D ^ 2 * (proxyFn ℓ x (w t)) ^ 2), ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hbound_v t (le_trans (le_max_right _ _) (Nat.le_of_lt ht))) (by positivity))
        h1β₂.le).trans_eq (by ring)
    have hηt : 0 ≤ η t := (hη_pos t).le; exact (Real.sqrt_le_sqrt hv_bound).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (proxyFn_pos ℓ x (w t)).le]
/-- SignGD approximation for full-batch `Det-Adam` (`prop:approxDeterAdam`).
Note: `hgrad_ne` guards the denominator `|empGrad ℓ x (detAdamW ...) k|` against Lean's
totalized division `a / 0 = 0`, under which the limit hypothesis would otherwise hold trivially
at steps where the coordinate gradient vanishes. -/
theorem prop_approxDeterAdam {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂1 : β₂ < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) (k : Fin d)
    (hgrad_ne : ∀ᶠ t in atTop, empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) k ≠ 0)
    (hratio : Tendsto
      (fun t ↦ Real.sqrt (η t) * empLoss ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) /
        |empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) k|) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ t : ℕ,
        detAdamW ℓ x η β₁ β₂ w₀ (t + 1) k - detAdamW ℓ x η β₁ β₂ w₀ t k =
          -η t * (Real.sign (empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) k) + ε t) := by
  set w := detAdamW ℓ x η β₁ β₂ w₀; set m := detAdamM ℓ x η β₁ β₂ w₀
  set v := detAdamV ℓ x η β₁ β₂ w₀
  set ε : ℕ → ℝ := fun t ↦ m t k / Real.sqrt (v t k) - Real.sign (empGrad ℓ x (w t) k)
  refine ⟨ε, ?_, fun t ↦ by
    dsimp [ε, w, m, v]
    rw [detAdamW_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, entryDivSqrt_apply]; ring⟩
  rcases eq_or_lt_of_le (hβ₁.trans h12) with hβ₂0 | hβ₂0
  · have hβ₁0 : β₁ = 0 := le_antisymm (by linarith) hβ₁; subst hβ₁0; subst hβ₂0
    rw [show ε = fun _ ↦ 0 from funext fun t ↦ by
      dsimp [ε, m, v, w]
      have hm : detAdamM ℓ x η 0 0 w₀ t = empGrad ℓ x (detAdamW ℓ x η 0 0 w₀ t) := by
        cases t <;> simp [detAdamM_zero, detAdamM_succ]
      rw [← detAdamM_abs_eq_sqrt_v_of_zero, hm, div_abs_eq_sign, sub_self]]
    exact tendsto_const_nhds
  · obtain ⟨t₁, c_m, c_v, hcm_pos, hcv_pos, hzh⟩ :=
      zhang_lemma_6_1 ℓ hnz hη hβ₁ h12 hβ₂0 hβ₂1
    have hzh_w₀ := hzh w₀
    rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, _, _, hη_zero, _⟩ := hη
    have hsq1β₂ : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂1)
    set r : ℕ → ℝ := fun t ↦ Real.sqrt (η t) * empLoss ℓ x (w t) / |empGrad ℓ x (w t) k|
    have hsqrt_η : Tendsto (fun t ↦ Real.sqrt (η t)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hη_zero
    have hscale : Tendsto (fun t : ℕ ↦ (1 - β₁ ^ (t + 1)) / Real.sqrt (1 - β₂ ^ (t + 1)))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℕ ↦ 1 - β₁ ^ (t + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ₁
          (lt_of_le_of_lt h12 hβ₂1)).comp (tendsto_add_atTop_nat 1))
      have h2' : Tendsto (fun t : ℕ ↦ 1 - β₂ ^ (t + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ₂0.le hβ₂1).comp (tendsto_add_atTop_nat 1))
      have h2s : Tendsto (fun t : ℕ ↦ Real.sqrt (1 - β₂ ^ (t + 1))) atTop (𝓝 1) := by
        simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h2'
      simpa [Pi.div_def] using h1.div h2s one_ne_zero
    have hcv_lim : Tendsto (fun t ↦ c_v / Real.sqrt (1 - β₂) * r t) atTop (𝓝 0) := by
      simpa using hratio.const_mul (c_v / Real.sqrt (1 - β₂))
    refine squeeze_zero_norm' ?_ (by
      simpa using (((((hsqrt_η.mul hratio).const_mul (c_m / Real.sqrt (1 - β₂))).add
        (hcv_lim.const_mul (1 / Real.sqrt (1 - β₂)))).const_mul 2).add
        ((hscale.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs)) :
      Tendsto (fun t ↦ 2 * (c_m / Real.sqrt (1 - β₂) * (Real.sqrt (η t) * r t) +
        (1 / Real.sqrt (1 - β₂)) * (c_v / Real.sqrt (1 - β₂) * r t)) +
        |(1 - β₁ ^ (t + 1)) / Real.sqrt (1 - β₂ ^ (t + 1)) - 1|) atTop (𝓝 0))
    filter_upwards [hgrad_ne, eventually_gt_atTop t₁,
      hcv_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t hne ht hsmall
    rw [Real.norm_eq_abs]; have ⟨hm_b, hv_b⟩ := hzh_w₀ t ht k
    have hG_le : proxyFn ℓ x (w t) ≤ empLoss ℓ x (w t) :=
      (div_le_one (empLoss_pos ℓ x (w t))).mp (lemma_proxy_b ℓ x (w t)).2
    have hsq_ge : Real.sqrt (1 - β₂) ≤ Real.sqrt (1 - β₂ ^ (t + 1)) := Real.sqrt_le_sqrt
      (sub_le_sub_left ((pow_le_pow_of_le_one hβ₂0.le hβ₂1.le
        (Nat.le_add_left 1 t)).trans_eq (pow_one _)) 1)
    set a := (1 - β₁ ^ (t + 1)) * empGrad ℓ x (w t) k
    set b := Real.sqrt (1 - β₂ ^ (t + 1)) * |empGrad ℓ x (w t) k|
    have hb_pos : 0 < b := mul_pos (hsq1β₂.trans_le hsq_ge) (abs_pos.mpr hne)
    have hb_ge : Real.sqrt (1 - β₂) * |empGrad ℓ x (w t) k| ≤ b :=
      mul_le_mul_of_nonneg_right hsq_ge (abs_nonneg _)
    have hv_div : |Real.sqrt (v t k) - b| / b ≤ c_v / Real.sqrt (1 - β₂) * r t :=
      (div_le_div₀ (mul_nonneg (mul_nonneg hcv_pos.le (Real.sqrt_nonneg _))
        (empLoss_pos ℓ x (w t)).le) (hv_b.trans (mul_le_mul_of_nonneg_left hG_le
          (mul_nonneg hcv_pos.le (Real.sqrt_nonneg _))))
        (mul_pos hsq1β₂ (abs_pos.mpr hne)) hb_ge).trans_eq (by dsimp [r]; ring)
    have hm_div : |m t k - a| / b ≤ c_m / Real.sqrt (1 - β₂) * (Real.sqrt (η t) * r t) :=
      (div_le_div₀ (mul_nonneg (mul_nonneg hcm_pos.le (hη_pos t).le) (empLoss_pos ℓ x (w t)).le)
        (hm_b.trans (mul_le_mul_of_nonneg_left hG_le (mul_nonneg hcm_pos.le (hη_pos t).le)))
        (mul_pos hsq1β₂ (abs_pos.mpr hne)) hb_ge).trans_eq (by
        dsimp [r]; rw [mul_div_assoc', ← mul_assoc (Real.sqrt (η t)),
          Real.mul_self_sqrt (hη_pos t).le]; ring)
    have hab_eq : a / b = ((1 - β₁ ^ (t + 1)) / Real.sqrt (1 - β₂ ^ (t + 1))) *
        Real.sign (empGrad ℓ x (w t) k) := by dsimp [a, b]; rw [← div_abs_eq_sign]; ring
    have h1β₁t : 0 ≤ 1 - β₁ ^ (t + 1) := sub_nonneg.mpr (pow_le_one₀ hβ₁ (h12.trans hβ₂1.le))
    have hab_le : |a / b| ≤ 1 / Real.sqrt (1 - β₂) := by
      rw [hab_eq, abs_mul, abs_div, abs_of_nonneg h1β₁t, abs_of_pos (hsq1β₂.trans_le hsq_ge)]
      exact ((mul_le_mul_of_nonneg_left (abs_sign_le_one _)
        (div_nonneg h1β₁t (Real.sqrt_nonneg _))).trans_eq (mul_one _)).trans
        (div_le_div₀ zero_le_one (by linarith [pow_nonneg hβ₁ (t + 1)]) hsq1β₂ hsq_ge)
    have hstep1 := (abs_div_sub_div_le_of_half (a := a) (a' := m t k) hb_pos
      (((div_le_iff₀ hb_pos).mp hv_div).trans
        ((mul_le_mul_of_nonneg_right hsmall hb_pos.le).trans_eq (by ring)))).2
    have hstep2 : |a / b - Real.sign (empGrad ℓ x (w t) k)| ≤
        |(1 - β₁ ^ (t + 1)) / Real.sqrt (1 - β₂ ^ (t + 1)) - 1| := by
      rw [hab_eq, show ((1 - β₁ ^ (t + 1)) / Real.sqrt (1 - β₂ ^ (t + 1))) *
            Real.sign (empGrad ℓ x (w t) k) - Real.sign (empGrad ℓ x (w t) k) =
          ((1 - β₁ ^ (t + 1)) / Real.sqrt (1 - β₂ ^ (t + 1)) - 1) *
            Real.sign (empGrad ℓ x (w t) k) by ring, abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_sign_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
    have hmul_b := mul_le_mul hab_le hv_div (div_nonneg (abs_nonneg _) hb_pos.le) (by positivity)
    linarith [abs_sub_le (m t k / Real.sqrt (v t k)) (a / b) (Real.sign (empGrad ℓ x (w t) k))]
/-! ### Cyclic Momentum Approximation for `Inc-Adam` (`lemma:approx_momentums`) -/
/-- Periodic first-moment approximation for `Inc-Adam` at sample offset `s` and epoch start `w`:
$\frac{1 - \beta_1}{1 - \beta_1^N} \sum_{j \in [N]} \beta_1^{(s - j) \bmod N}
\nabla \mathcal{L}_j(w)$. -/
noncomputable def incAdamApproxM {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) (s : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 - β₁) / (1 - β₁ ^ N)) • ∑ j : Fin N, (β₁ ^ cyclicDiff s j) • sampleGrad ℓ x j w
theorem incAdamApproxM_def {N d : ℕ} (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (β₁ : ℝ) (s : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    incAdamApproxM ℓ x β₁ s w = ((1 - β₁) / (1 - β₁ ^ N)) •
        ∑ j : Fin N, (β₁ ^ cyclicDiff s j) • sampleGrad ℓ x j w := by rfl
@[simp] theorem incAdamApproxM_apply {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₁ : ℝ) (s : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    incAdamApproxM ℓ x β₁ s w k =
      ((1 - β₁) / (1 - β₁ ^ N)) * ∑ j : Fin N, β₁ ^ cyclicDiff s j * sampleGrad ℓ x j w k := by
  simp only [incAdamApproxM_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
/-- Periodic second-moment approximation for `Inc-Adam` at sample offset `s` and epoch start `w`:
$\frac{1 - \beta_2}{1 - \beta_2^N} \sum_{j \in [N]} \beta_2^{(s - j) \bmod N}
\nabla \mathcal{L}_j(w)^2$. -/
noncomputable def incAdamApproxV {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (s : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 - β₂) / (1 - β₂ ^ N)) • ∑ j : Fin N, (β₂ ^ cyclicDiff s j) • entrySq (sampleGrad ℓ x j w)
theorem incAdamApproxV_def {N d : ℕ} (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (β₂ : ℝ) (s : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    incAdamApproxV ℓ x β₂ s w = ((1 - β₂) / (1 - β₂ ^ N)) •
        ∑ j : Fin N, (β₂ ^ cyclicDiff s j) • entrySq (sampleGrad ℓ x j w) := by rfl
@[simp] theorem incAdamApproxV_apply {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ) (s : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    incAdamApproxV ℓ x β₂ s w k = ((1 - β₂) / (1 - β₂ ^ N)) *
        ∑ j : Fin N, β₂ ^ cyclicDiff s j * (sampleGrad ℓ x j w k) ^ 2 := by
  simp only [incAdamApproxV_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, entrySq_apply]
private theorem cyclicDiff_eq_ite {N : ℕ} (i j : Fin N) :
    cyclicDiff i j = if j.val ≤ i.val then i.val - j.val else i.val + N - j.val := by
  rw [cyclicDiff_def]; have hi := i.isLt; have hj := j.isLt; split_ifs with h
  · rw [show i.val + N - j.val = (i.val - j.val) + N * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)
theorem cyclicDiff_eq_zero_iff {N : ℕ} (i j : Fin N) : cyclicDiff i j = 0 ↔ i = j := by
  rw [cyclicDiff_eq_ite]; have hi := i.isLt; have hj := j.isLt
  exact ⟨fun h ↦ by ext; split_ifs at h <;> omega, fun h ↦ by subst h; simp⟩
theorem ofNat_mul_add_fin {N : ℕ} [NeZero N] (r : ℕ) (s : Fin N) :
    Fin.ofNat N (r * N + s.val) = s := by
  ext; simp only [Fin.val_ofNat]
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt s.isLt]
private theorem val_ofNat_succ {N : ℕ} [NeZero N] (t : ℕ) :
    (Fin.ofNat N (t + 1)).val =
      if (Fin.ofNat N t).val + 1 < N then (Fin.ofNat N t).val + 1 else 0 := by
  simp only [Fin.val_ofNat]; have hN := NeZero.pos N; have := Nat.mod_lt t hN; split_ifs with h
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt h]
  · exact Nat.mod_eq_zero_of_dvd
      ⟨t / N + 1, by have := Nat.div_add_mod t N; rw [mul_add, mul_one]; omega⟩
private theorem cyclicDiff_ofNat_succ_self {N : ℕ} [NeZero N] (t : ℕ) :
    cyclicDiff (Fin.ofNat N t) (Fin.ofNat N (t + 1)) = N - 1 := by
  rw [cyclicDiff_eq_ite, val_ofNat_succ]; have := (Fin.ofNat N t).isLt; split_ifs <;> omega
private theorem cyclicDiff_ofNat_succ_ne {N : ℕ} [NeZero N] (t : ℕ) {j : Fin N}
    (hj : j ≠ Fin.ofNat N (t + 1)) :
    cyclicDiff (Fin.ofNat N (t + 1)) j = cyclicDiff (Fin.ofNat N t) j + 1 := by
  have hjne : j.val ≠ (Fin.ofNat N (t + 1)).val := fun h ↦ hj (Fin.ext h)
  rw [val_ofNat_succ] at hjne; rw [cyclicDiff_eq_ite, cyclicDiff_eq_ite, val_ofNat_succ]
  have := (Fin.ofNat N t).isLt; have := j.isLt; split_ifs at hjne ⊢ <;> omega
theorem sum_pow_fin_eq {N : ℕ} {β : ℝ} (hβ1 : β ≠ 1) :
    ∑ j : Fin N, β ^ j.val = (1 - β ^ N) / (1 - β) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ β ^ k), geom_sum_eq hβ1 N]
  field_simp [sub_ne_zero.mpr hβ1.symm, sub_ne_zero.mpr hβ1]; ring
private theorem cyclic_ema_tail_bound {N : ℕ} [NeZero N] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (f : Fin N → ℝ) (t : ℕ) :
    |∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * f (Fin.ofNat N (t - τ)) -
        ((1 - β) / (1 - β ^ N)) * ∑ j : Fin N, β ^ cyclicDiff (Fin.ofNat N t) j * f j| ≤
      β ^ (t + 1) * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |f j|) := by
  have hN := NeZero.pos N; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1βN : 0 < 1 - β ^ N := sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (NeZero.ne N))
  set S : ℕ → ℝ := fun u ↦ ∑ τ ∈ Finset.range (u + 1), β ^ τ * (1 - β) * f (Fin.ofNat N (u - τ))
  set F : ℕ → ℝ := fun u ↦ ((1 - β) / (1 - β ^ N)) * ∑ j, β ^ cyclicDiff (Fin.ofNat N u) j * f j
  have hF_step : ∀ u : ℕ, F (u + 1) = β * F u + (1 - β) * f (Fin.ofNat N (u + 1)) := fun u ↦ by
    set s' := Fin.ofNat N (u + 1)
    have hL := Finset.add_sum_erase Finset.univ (fun j ↦ β ^ cyclicDiff s' j * f j)
      (Finset.mem_univ s')
    have hR := Finset.add_sum_erase Finset.univ (fun j ↦ β ^ cyclicDiff (Fin.ofNat N u) j * f j)
      (Finset.mem_univ s')
    have her : ∑ j ∈ Finset.univ.erase s', β ^ cyclicDiff s' j * f j =
        β * ∑ j ∈ Finset.univ.erase s', β ^ cyclicDiff (Fin.ofNat N u) j * f j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [cyclicDiff_ofNat_succ_ne u (Finset.mem_erase.mp hj).1, pow_succ']; ring
    have h1 : β * (β ^ cyclicDiff (Fin.ofNat N u) s' * f s') = β ^ N * f s' := by
      rw [← mul_assoc, cyclicDiff_ofNat_succ_self u, ← pow_succ', Nat.sub_add_cancel hN]
    change ((1 - β) / (1 - β ^ N)) * ∑ j, β ^ cyclicDiff s' j * f j =
      β * (((1 - β) / (1 - β ^ N)) * ∑ j, β ^ cyclicDiff (Fin.ofNat N u) j * f j) + (1 - β) * f s'
    rw [← hL, ← hR, her, cyclicDiff_self, pow_zero, one_mul]; field_simp [h1βN.ne']; nlinarith
  have hS_step : ∀ u : ℕ, S (u + 1) = β * S u + (1 - β) * f (Fin.ofNat N (u + 1)) := fun u ↦ by
    dsimp [S]; rw [Finset.sum_range_succ', Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun τ _ ↦ by rw [Nat.succ_sub_succ, pow_succ']; ring
    · simp
  have hdiff : ∀ u : ℕ, F u - S u = β ^ (u + 1) * F (N - 1) := fun u ↦ by
    induction u with
    | zero =>
      have hFN : Fin.ofNat N ((N - 1) + 1) = Fin.ofNat N 0 := by
        rw [Nat.sub_add_cancel hN]; ext; simp
      have hstep := hF_step (N - 1); have hF0 : F ((N - 1) + 1) = F 0 := by
        change ((1 - β) / (1 - β ^ N)) * ∑ j, β ^ cyclicDiff (Fin.ofNat N ((N - 1) + 1)) j * f j =
          ((1 - β) / (1 - β ^ N)) * ∑ j, β ^ cyclicDiff (Fin.ofNat N 0) j * f j; rw [hFN]
      rw [hF0, hFN] at hstep; rw [show S 0 = (1 - β) * f (Fin.ofNat N 0) by simp [S], pow_one]
      linarith
    | succ u ih =>
      rw [hF_step u, hS_step u, show β * F u + (1 - β) * f (Fin.ofNat N (u + 1)) -
          (β * S u + (1 - β) * f (Fin.ofNat N (u + 1))) = β * (F u - S u) by ring, ih,
        pow_succ' β (u + 1)]; ring
  change |S t - F t| ≤ _; rw [abs_sub_comm, hdiff t, abs_mul, abs_of_nonneg (pow_nonneg hβ0 _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 (t + 1))
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |f j|)
  have hrev : ∑ j : Fin N, β ^ cyclicDiff (Fin.ofNat N (N - 1)) j = (1 - β ^ N) / (1 - β) := by
    have hcd : ∀ j : Fin N, cyclicDiff (Fin.ofNat N (N - 1)) j = N - 1 - j.val := fun j ↦ by
      rw [cyclicDiff_eq_ite]; have := j.isLt; rw [show (Fin.ofNat N (N - 1)).val = N - 1 by simp]
      exact ite_eq_left_iff.mpr fun h ↦ absurd h (by omega)
    simp_rw [hcd]; rw [← sum_pow_fin_eq hβ1.ne]
    exact Finset.sum_equiv Fin.revPerm (fun _ ↦ by simp) fun j _ ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
  change |((1 - β) / (1 - β ^ N)) * ∑ j, β ^ cyclicDiff (Fin.ofNat N (N - 1)) j * f j| ≤ M
  rw [abs_mul, abs_of_pos (div_pos h1β h1βN)]
  have hbd : |∑ j : Fin N, β ^ cyclicDiff (Fin.ofNat N (N - 1)) j * f j| ≤
      ((1 - β ^ N) / (1 - β)) * M := by
    rw [← hrev, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 _)]; exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun i : Fin N ↦ |f i|) (Finset.mem_univ j)) (pow_nonneg hβ0 _))
  exact (mul_le_mul_of_nonneg_left hbd (div_pos h1β h1βN).le).trans_eq
    (by field_simp [h1β.ne', h1βN.ne'])
private theorem cyclic_ema_approx_step {N : ℕ} [NeZero N] {η : ℕ → ℝ} {β β₂ s K c : ℝ}
    {r t : ℕ} {g : ℕ → Fin N → ℝ} (hβ0 : 0 ≤ β) (hββ₂ : β ≤ β₂) (hβ₂1 : β₂ < 1)
    (hs : 0 ≤ s) (hK : 0 ≤ K) (hc : 0 ≤ c) (hη : ∀ u, 0 ≤ η u)
    (hbound : ∑ τ ∈ Finset.range (t + 1),
      β₂ ^ τ * (Real.exp (K * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) ≤ c * η t)
    (hdiff_τ : ∀ τ ≤ t, ∀ j : Fin N, |g (t - τ) j - g t j| ≤
      s * (Real.exp (K * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) * |g t j|)
    (hdiff_ep : ∀ j : Fin N, |g t j - g (r * N) j| ≤
      s * (Real.exp (K * (N : ℝ) * η (r * N)) - 1) * |g (r * N) j|)
    (hgrow : ∀ j : Fin N, |g t j| ≤ Real.exp (K * (N : ℝ) * η (r * N)) * |g (r * N) j|) :
    |∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * g (t - τ) (Fin.ofNat N (t - τ)) -
        ((1 - β) / (1 - β ^ N)) * ∑ j : Fin N, β ^ cyclicDiff (Fin.ofNat N t) j * g (r * N) j| ≤
      (s * (1 - β) * Real.exp (K * (N : ℝ) * η (r * N)) * c * η t +
        s * (Real.exp (K * (N : ℝ) * η (r * N)) - 1) + β ^ (t + 1)) *
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |g (r * N) j|) := by
  have hβ1 : β < 1 := lt_of_le_of_lt hββ₂ hβ₂1; have h1β : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
  set M_t := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |g t j|)
  set M_0 := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |g (r * N) j|)
  have hM0_nn : 0 ≤ M_0 := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun j : Fin N ↦ |g (r * N) j|) (Finset.mem_univ ⟨0, NeZero.pos N⟩))
  have hMt_nn : 0 ≤ M_t := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun j : Fin N ↦ |g t j|) (Finset.mem_univ ⟨0, NeZero.pos N⟩))
  have hMt_le : M_t ≤ Real.exp (K * (N : ℝ) * η (r * N)) * M_0 := Finset.sup'_le _ _ fun j _ ↦
    (hgrow j).trans (mul_le_mul_of_nonneg_left (Finset.le_sup'
      (f := fun i : Fin N ↦ |g (r * N) i|) (Finset.mem_univ j)) (Real.exp_pos _).le)
  have hE_nn : 0 ≤ Real.exp (K * (N : ℝ) * η (r * N)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg hK (Nat.cast_nonneg N)) (hη _)))
  set S_all := ∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * g (t - τ) (Fin.ofNat N (t - τ))
  set S_t := ∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * g t (Fin.ofNat N (t - τ))
  set S_0 := ∑ τ ∈ Finset.range (t + 1), β ^ τ * (1 - β) * g (r * N) (Fin.ofNat N (t - τ))
  have hA : |S_all - S_t| ≤ s * (1 - β) * Real.exp (K * (N : ℝ) * η (r * N)) * c * η t * M_0 := by
    have h1 := ema_sum_sub_abs_le hβ0 hββ₂ hβ1.le (t := t)
      (a := fun τ ↦ g (t - τ) (Fin.ofNat N (t - τ))) (b := fun τ ↦ g t (Fin.ofNat N (t - τ)))
      (B := fun τ ↦ (Real.exp (K * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) * (s * M_t)) fun τ hτ ↦
      ((hdiff_τ τ hτ (Fin.ofNat N (t - τ))).trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun i : Fin N ↦ |g t i|) (Finset.mem_univ (Fin.ofNat N (t - τ))))
        (mul_nonneg hs (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ hη _))))))).trans_eq (by ring)
    simp_rw [← mul_assoc (β₂ ^ _), ← Finset.sum_mul] at h1
    exact h1.trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbound (mul_nonneg hs hMt_nn)) h1β).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hMt_le hs) (mul_nonneg hc (hη t))) h1β).trans_eq (by ring)
  have hB : |S_t - S_0| ≤ s * (Real.exp (K * (N : ℝ) * η (r * N)) - 1) * M_0 :=
    ema_sum_sub_abs_le_const hβ0 hβ1.le (mul_nonneg (mul_nonneg hs hE_nn) hM0_nn)
      (a := fun τ ↦ g t (Fin.ofNat N (t - τ))) (b := fun τ ↦ g (r * N) (Fin.ofNat N (t - τ)))
      fun τ _ ↦ (hdiff_ep (Fin.ofNat N (t - τ))).trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun i : Fin N ↦ |g (r * N) i|)
          (Finset.mem_univ (Fin.ofNat N (t - τ)))) (mul_nonneg hs hE_nn))
  have hC := cyclic_ema_tail_bound hβ0 hβ1 (g (r * N)) t
  set T := ((1 - β) / (1 - β ^ N)) * ∑ j : Fin N, β ^ cyclicDiff (Fin.ofNat N t) j * g (r * N) j
  linarith [abs_sub_le S_all S_t T, abs_sub_le S_t S_0 T]
private theorem sampleGrad_sub_abs_le {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) (u v : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    |sampleGrad ℓ x j u k - sampleGrad ℓ x j v k| ≤
      (Real.exp |⟪u, x j⟫_ℝ - ⟪v, x j⟫_ℝ| - 1) * |sampleGrad ℓ x j v k| := by
  rw [show sampleGrad ℓ x j u k - sampleGrad ℓ x j v k =
    (ℓ.deriv ⟪u, x j⟫_ℝ / ℓ.deriv ⟪v, x j⟫_ℝ - 1) * sampleGrad ℓ x j v k by
    simp only [sampleGrad_apply]; field_simp [(ℓ.deriv_neg ⟪v, x j⟫_ℝ).ne], abs_mul]
  exact mul_le_mul_of_nonneg_right (lemma_losses_prop ℓ _ _) (abs_nonneg _)
private theorem sampleGrad_sq_sub_abs_le {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) (u v : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    |(sampleGrad ℓ x j u k) ^ 2 - (sampleGrad ℓ x j v k) ^ 2| ≤
      3 * (Real.exp (2 * |⟪u, x j⟫_ℝ - ⟪v, x j⟫_ℝ|) - 1) * |sampleGrad ℓ x j v k| ^ 2 := by
  rw [show (sampleGrad ℓ x j u k) ^ 2 - (sampleGrad ℓ x j v k) ^ 2 =
    ((ℓ.deriv ⟪u, x j⟫_ℝ / ℓ.deriv ⟪v, x j⟫_ℝ) ^ 2 - 1) * (sampleGrad ℓ x j v k) ^ 2 by
    simp only [sampleGrad_apply]; field_simp [(ℓ.deriv_neg ⟪v, x j⟫_ℝ).ne], abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (abs_deriv_div_deriv_sq_sub_one_le ℓ _ _) (sq_nonneg _)
/-- Epoch-wise cyclic momentum approximation for `Inc-Adam` (`lemma:approx_momentums`). -/
theorem lemma_approx_momentums {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂)
    (hβ₂1 : β₂ < 1) :
    ∃ (t₁ : ℕ) (c₂ c₂' : ℝ), 0 < c₂ ∧ 0 < c₂' ∧
      ∀ (w₀ : EuclideanSpace ℝ (Fin d)) (r : ℕ) (s : Fin N) (k : Fin d),
        t₁ < r * N + s.val →
        let t := r * N + s.val
        let α := adamUpdateBoundConst β₁ β₂
        let D := l1DataRadius x
        let w_r := incAdamW ℓ x η β₁ β₂ w₀ (r * N)
        let ε_m := (1 - β₁) * Real.exp (α * (N : ℝ) * D * η (r * N)) * c₂ * η t +
          (Real.exp (α * (N : ℝ) * D * η (r * N)) - 1) + β₁ ^ (t + 1)
        let ε_v := 3 * (1 - β₂) * Real.exp (2 * α * (N : ℝ) * D * η (r * N)) * c₂' * η t +
          3 * (Real.exp (2 * α * (N : ℝ) * D * η (r * N)) - 1) + β₂ ^ (t + 1)
        |incAdamM ℓ x η β₁ β₂ w₀ t k - incAdamApproxM ℓ x β₁ s w_r k| ≤
          ε_m * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |sampleGrad ℓ x j w_r k|) ∧
        |incAdamV ℓ x η β₁ β₂ w₀ t k - incAdamApproxV ℓ x β₂ s w_r k| ≤
          ε_v * Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin N ↦ |sampleGrad ℓ x j w_r k| ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, 1, 1, zero_lt_one, zero_lt_one, fun _ _ _ k _ ↦ Fin.elim0 k⟩
  have hsq : β₁ ^ 2 < β₂ := sq_lt_of_nonneg_le_of_pos_lt_one hβ₁ h12 hβ₂0 hβ₂1
  set α := adamUpdateBoundConst β₁ β₂; set D := l1DataRadius x
  have hα_pos := adamUpdateBoundConst_pos hβ₁ hsq hβ₂1; have hD_pos := l1DataRadius_pos hd hnz
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, hη_anti, _, _, hη_ema⟩ := hη
  obtain ⟨t₁_m, c₂, hc₂, hbound_m⟩ := hη_ema β₂ ⟨hβ₂0, hβ₂1⟩ (α * D) (mul_pos hα_pos hD_pos)
  obtain ⟨t₁_v, c₂', hc₂', hbound_v⟩ := hη_ema β₂ ⟨hβ₂0, hβ₂1⟩ (2 * α * D) (by positivity)
  refine ⟨max t₁_m t₁_v, c₂, c₂', hc₂, hc₂', fun w₀ r s k ht ↦ ?_⟩
  set t := r * N + s.val; set w := incAdamW ℓ x η β₁ β₂ w₀; set w_r := w (r * N)
  have hstep : ∀ u, lInfNorm (w (u + 1) - w u) ≤ α * η u := fun u ↦
    incAdamW_step_lInfNorm_le ℓ x η hβ₁ hsq hβ₂1 w₀ (hη_pos u).le
  have hmargin_τ : ∀ τ ≤ t, ∀ j : Fin N,
      |⟪w (t - τ), x j⟫_ℝ - ⟪w t, x j⟫_ℝ| ≤ α * D * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') :=
    fun τ hτ j ↦ abs_margin_sub_le hα_pos.le (fun u ↦ (hη_pos u).le) hstep hτ j
  have hmargin_ep : ∀ j : Fin N, |⟪w t, x j⟫_ℝ - ⟪w_r, x j⟫_ℝ| ≤ α * (N : ℝ) * D * η (r * N) := by
    have hdisp : lInfNorm (w t - w_r) ≤ α * (N : ℝ) * η (r * N) := by
      have h1 := lInfNorm_sub_le_sum_Icc w (fun u ↦ α * η u) hstep (Nat.le_add_left s.val (r * N))
      rw [show t - s.val = r * N by dsimp [t]; omega] at h1
      have h2 := Finset.sum_le_sum fun τ' (hτ' : τ' ∈ Finset.Icc 1 s.val) ↦
        mul_le_mul_of_nonneg_left (hη_anti (show r * N ≤ t - τ' by
          have := (Finset.mem_Icc.mp hτ').2; dsimp [t]; omega)) hα_pos.le
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_right
        (show (s.val : ℝ) ≤ N by exact_mod_cast s.isLt.le)
        (mul_nonneg hα_pos.le (hη_pos _).le)).trans_eq (by ring)))
    intro j; rw [← inner_sub_left]
    exact (abs_inner_le_lInfNorm_mul_lOneNorm _ _).trans <|
      (mul_le_mul hdisp (lOneNorm_le_l1DataRadius x j) (lOneNorm_nonneg _)
        (mul_nonneg (mul_nonneg hα_pos.le (Nat.cast_nonneg N)) (hη_pos _).le)).trans_eq (by ring)
  have hgrad_fac : ∀ j : Fin N, |sampleGrad ℓ x j (w t) k| =
      |ℓ.deriv ⟪w t, x j⟫_ℝ / ℓ.deriv ⟪w_r, x j⟫_ℝ| * |sampleGrad ℓ x j w_r k| := fun j ↦ by
    simp only [sampleGrad_apply, abs_mul, abs_div]
    field_simp [(abs_pos.mpr (ℓ.deriv_neg ⟪w_r, x j⟫_ℝ).ne).ne']
  have hs_eq : Fin.ofNat N t = s := ofNat_mul_add_fin r s; constructor
  · have hstep_m := cyclic_ema_approx_step (η := η) (β := β₁) (β₂ := β₂) (s := 1) (K := α * D)
      (c := c₂) (g := fun u j ↦ sampleGrad ℓ x j (w u) k) (r := r) (t := t) hβ₁ h12 hβ₂1
      zero_le_one (mul_pos hα_pos hD_pos).le hc₂.le (fun u ↦ (hη_pos u).le)
      (hbound_m t (le_trans (le_max_left _ _) (Nat.le_of_lt ht)))
      (fun τ hτ j ↦ ((sampleGrad_sub_abs_le ℓ x j _ _ k).trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (Real.exp_le_exp.mpr (hmargin_τ τ hτ j)) 1)
        (abs_nonneg _))).trans_eq (by rw [one_mul]))
      (fun j ↦ by
        rw [one_mul, show α * D * (N : ℝ) * η (r * N) = α * (N : ℝ) * D * η (r * N) by ring]
        exact (sampleGrad_sub_abs_le ℓ x j _ _ k).trans (mul_le_mul_of_nonneg_right
          (sub_le_sub_right (Real.exp_le_exp.mpr (hmargin_ep j)) 1) (abs_nonneg _)))
      (fun j ↦ by
        rw [hgrad_fac j, show α * D * (N : ℝ) * η (r * N) = α * (N : ℝ) * D * η (r * N) by ring]
        exact mul_le_mul_of_nonneg_right ((abs_deriv_div_deriv_le_exp ℓ _ _).trans
          (Real.exp_le_exp.mpr (hmargin_ep j))) (abs_nonneg _))
    rw [incAdamM_eq_sum, euclid_sum_apply, incAdamApproxM_apply, ← hs_eq]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show α * D * (N : ℝ) * η (r * N) = α * (N : ℝ) * D * η (r * N) by ring, one_mul, one_mul]
      at hstep_m; exact hstep_m
  · have hstep_v := cyclic_ema_approx_step (η := η) (β := β₂) (β₂ := β₂) (s := 3) (K := 2 * α * D)
      (c := c₂') (g := fun u j ↦ (sampleGrad ℓ x j (w u) k) ^ 2) (r := r) (t := t) hβ₂0.le le_rfl
      hβ₂1 (by norm_num : (0 : ℝ) ≤ 3) (by positivity) hc₂'.le (fun u ↦ (hη_pos u).le)
      (hbound_v t (le_trans (le_max_right _ _) (Nat.le_of_lt ht)))
      (fun τ hτ j ↦ (sampleGrad_sq_sub_abs_le ℓ x j _ _ k).trans <| by
        have hm2 : 2 * |⟪w (t - τ), x j⟫_ℝ - ⟪w t, x j⟫_ℝ| ≤
            2 * α * D * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') := by linarith [hmargin_τ τ hτ j]
        rw [abs_pow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (Real.exp_le_exp.mpr hm2) 1) (by norm_num)) (sq_nonneg _))
      (fun j ↦ (sampleGrad_sq_sub_abs_le ℓ x j _ _ k).trans <| by
        rw [abs_pow, show 2 * α * D * (N : ℝ) * η (r * N) =
          2 * (α * (N : ℝ) * D * η (r * N)) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmargin_ep j) (by norm_num))) 1)
          (by norm_num)) (sq_nonneg _))
      (fun j ↦ by
        rw [abs_pow, abs_pow, hgrad_fac j, mul_pow,
          show 2 * α * D * (N : ℝ) * η (r * N) = 2 * (α * (N : ℝ) * D * η (r * N)) by ring]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _)
          ((abs_deriv_div_deriv_le_exp ℓ _ _).trans (Real.exp_le_exp.mpr (hmargin_ep j)))
          2).trans_eq (by rw [sq, ← Real.exp_add, two_mul])) (sq_nonneg _))
    rw [incAdamV_eq_sum, euclid_sum_apply, incAdamApproxV_apply, ← hs_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, entrySq_apply]
    rw [show 2 * α * D * (N : ℝ) * η (r * N) = 2 * α * (N : ℝ) * D * η (r * N) by ring] at hstep_v
    simpa only [abs_pow] using hstep_v
/-! ### Epoch-Wise Approximation for `Inc-Adam` (`prop:approxAdam`) -/
/-- Leading epoch-wise update direction for `Inc-Adam`: coordinate $k$ equals
$C_{\mathrm{inc}}(\beta_1, \beta_2) \sum_{i \in [N]}
\frac{\sum_{j \in [N]} \beta_1^{(i - j) \bmod N} \nabla \mathcal{L}_j(w)[k]}
{\sqrt{\sum_{j \in [N]} \beta_2^{(i - j) \bmod N} \nabla \mathcal{L}_j(w)[k]^2}}$. -/
noncomputable def incAdamEpochTerm {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₁ β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦
    incAdamConst N β₁ β₂ * ∑ i : Fin N,
      (∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j w k) /
        Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j w k) ^ 2))
theorem incAdamEpochTerm_def {N d : ℕ} (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    incAdamEpochTerm ℓ x β₁ β₂ w =
      WithLp.toLp 2 (fun k ↦
        incAdamConst N β₁ β₂ * ∑ i : Fin N,
          (∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j w k) /
            Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j w k) ^ 2)) := by rfl
@[simp] theorem incAdamEpochTerm_apply {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₁ β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    incAdamEpochTerm ℓ x β₁ β₂ w k =
      incAdamConst N β₁ β₂ * ∑ i : Fin N,
        (∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j w k) /
          Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j w k) ^ 2) := by rfl
end Papers.arxiv_2510_26303
