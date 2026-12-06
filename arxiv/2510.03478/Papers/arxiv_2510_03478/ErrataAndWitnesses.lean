module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Nguyen, "How to Set $β_1, β_2$ in
   Adam: An Online Learning Perspective", arXiv:2510.03478 (v1),
   https://arxiv.org/abs/2510.03478v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.OnlineConvex.DiscountedFTRL
public import PaperLib.Optimization.OnlineConvex.FTRL
public import Papers.arxiv_2510_03478.LargeBetaRatioAndNonOblivious

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridges, Source Divergences, and Non-Vacuity Witnesses (`arXiv:2510.03478v1`)

Provides canonical carrier bridges, discounted non-oblivious separation, source
discrepancy disproofs, and joint-hypothesis non-vacuity witnesses for Quan Nguyen,
*How to Set $\beta_1, \beta_2$ in Adam: An Online Learning Perspective* (`arXiv:2510.03478v1`):

1. **Canonical `PaperLib` carrier bridges**: identifies `clipToRadius`, `ftrlUpdate`
   (`p = 1`, `α_t = D`), `adamUpdate` (`β₂ = β₁²`, `α_t = D`), `ftrlObjective`, and
   `discountedRegret` with `Optimization.clipBall`, `Optimization.scaleFreeFTRL`,
   `Optimization.discountedFTRL`, `Optimization.ftrlObj`, and `Optimization.discountedRegret`.
2. **Discounted-regret form of non-oblivious sub-optimality**: transfers the FTRL separation
   `nonOblivious_ftrlRegret_A_lt_APrime` directly to Algorithm 1 (`discountedRegret` and
   `adamUpdate`).
3. **Source Discrepancy #1 disproof (Theorem 9, Equation 27, `alt2026-sample.tex:481`)**:
   refutes the literal lower summation index `t = 1..T` in `√(∑_{t=1}^T β₂⁻ᵗ g_t²)` (instead of
   `t = 0..T`) on both bounded `[-D, D]` and unbounded `ℝ` domains under all standing and local
   hypotheses.
4. **Source Discrepancy #2 disproof (Theorem 11, `alt2026-sample.tex:538,558-563`)**:
   refutes the literal Theorem 11 claim under `a, b ∈ (0, 1)` with `a ≠ b`, and further shows
   that even `0 < a < b < 1` is insufficient without `a < b²` (Lemma 12, `alt2026-sample.tex:590`).
5. **Non-vacuity joint-hypothesis witnesses**: concrete instantiations of all standing and local
   hypotheses together with the proved conclusions for every headline theorem.
-/

public section

namespace Papers.arxiv_2510_03478

/-! ### Canonical `PaperLib` carrier bridges -/

/-- Radial clipping `clipToRadius D x` on `[-D, D]` coincides with `Optimization.clipBall D x`
on `ℝ` for every `0 ≤ D`. -/
theorem clipToRadius_eq_clipBall {D : ℝ} (hD : 0 ≤ D) (x : ℝ) :
    clipToRadius D x = Optimization.clipBall D x := by
  rcases hD.eq_or_lt with rfl | hD_pos
  · rw [clipToRadius_def, neg_zero, max_eq_left (min_le_left 0 x),
      Optimization.clipBall_zero_radius]
  · rw [clipToRadius_eq_mul_min hD_pos, Optimization.clipBall_real_eq, mul_comm]

/-- For `0 ≤ D`, Algorithm 2 with `p = 1` and constant step size `α_t = D` coincides with
`Optimization.scaleFreeFTRL D v t` on `ℝ`. -/
theorem ftrlUpdate_one_eq_scaleFreeFTRL {D : ℝ} (hD : 0 ≤ D) (v : ℕ → ℝ) (t : ℕ) :
    ftrlUpdate 1 D (fun _ ↦ D) v t = Optimization.scaleFreeFTRL D v t := by
  rw [ftrlUpdate_def, ftrlUnclippedUpdate_def, ftrlLearningRate_def,
    clipToRadius_eq_clipBall hD, Optimization.scaleFreeFTRL_def, ← Optimization.clipBall_neg]
  congr 1
  simp only [one_pow, one_mul, one_div, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

/-- For `0 < β₁` and `0 ≤ D`, clipped Adam with `β₂ = β₁²` and constant step size `α_t = D`
coincides with `Optimization.discountedFTRL D β₁ g t` on `ℝ`. -/
theorem adamUpdate_beta_eq_eq_discountedFTRL {β₁ D : ℝ} (hβ₁ : 0 < β₁) (hD : 0 ≤ D)
    (g : ℕ → ℝ) (t : ℕ) :
    adamUpdate β₁ (β₁ ^ 2) D (fun _ ↦ D) g t = Optimization.discountedFTRL D β₁ g t := by
  have hp_eq : pRatio β₁ (β₁ ^ 2) = 1 := by
    rw [pRatio_def, Real.sqrt_sq hβ₁.le, div_self hβ₁.ne']
  rw [← ftrlUpdate_eq_adamUpdate hβ₁ (sq_pos_of_pos hβ₁) D (fun _ ↦ D) g t, hp_eq,
    ftrlUpdate_one_eq_scaleFreeFTRL hD, Optimization.discountedFTRL_def]
  have hseq : (fun s ↦ (β₁ ^ (s + 1))⁻¹ • g s) =
      (fun s ↦ β₁⁻¹ • normalizedLoss β₁ g s) := by
    ext s
    rw [normalizedLoss_def, smul_eq_mul, smul_eq_mul, pow_succ', mul_inv, mul_assoc]
  rw [hseq, Optimization.scaleFreeFTRL_const_smul D (inv_pos.mpr hβ₁)]

/-- The scalar regularized objective `ftrlObjective p α v t x` coincides with
`Optimization.ftrlObj` using quadratic regularizer `y ↦ y ^ 2 / 2`, zero offset, step size
`ftrlLearningRate p α v t`, and linear losses `fun s y ↦ v s * y`. -/
theorem ftrlObjective_eq_ftrlObj (p : ℝ) (α : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    ftrlObjective p α v t x =
      Optimization.ftrlObj (fun y ↦ y ^ 2 / 2) 0 (ftrlLearningRate p α v t)
        (fun s y ↦ v s * y) t x := by
  rw [ftrlObjective_def, Optimization.ftrlObj_apply, sub_zero, ← Finset.sum_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- For `0 < β₁`, the 1-indexed discounted regret `discountedRegret β₁ g Δ T u` coincides with
the 0-indexed `Optimization.discountedRegret` on shifted sequences `s ↦ g (s + 1)` and
`s ↦ Δ (s + 1)`. -/
theorem discountedRegret_eq_optimization_discountedRegret {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (g Δ : ℕ → ℝ) (T : ℕ) (u : ℝ) :
    discountedRegret β₁ g Δ T u =
      Optimization.discountedRegret β₁ (fun s ↦ g (s + 1)) (fun s ↦ Δ (s + 1)) T u := by
  rw [discountedRegret_def, ← Optimization.discountedRegret_eq_pow_mul_sum hβ₁.ne']
  congr 1
  refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_range.mpr (by omega)
  · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Icc] at ht₁ ht₂; omega
  · intro s hs; rw [Finset.mem_range] at hs
    exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel s 1⟩
  · intro t ht; rw [Finset.mem_Icc] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    ring

/-! ### Discounted-regret form of non-oblivious sub-optimality -/

/-- Theorem 11 (Equation 37, discounted-regret form): under the non-oblivious
adversary with `a, b ∈ (0, 1)`, `a < b ^ 2`, `v > 0`, `u = -1`, and `T ≥ 2`, the discounted regret
of clipped Adam with `β₁ < √β₂` is strictly smaller than that with `β₂ = β₁ ^ 2`. -/
theorem nonOblivious_discountedRegret_A_lt_APrime {β₁ β₂ a b v : ℝ}
    (hβ₁0 : 0 < β₁) (hβ₂0 : 0 < β₂) (hβ : β₁ < Real.sqrt β₂)
    (ha0 : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hab : a < b ^ 2) (hv : 0 < v)
    {T : ℕ} (hT : 2 ≤ T) :
    let α_seq := fun _ : ℕ ↦ nonObliviousAlpha a b
    let gA := fun t : ℕ ↦ β₁ ^ t * geomLossSeq a v t
    let gA' := fun t : ℕ ↦ β₁ ^ t * geomLossSeq b v t
    discountedRegret β₁ gA (adamUpdate β₁ β₂ 1 α_seq gA) T (-1) <
      discountedRegret β₁ gA' (adamUpdate β₁ (β₁ ^ 2) 1 α_seq gA') T (-1) := by
  intro α_seq gA gA'
  set p := pRatio β₁ β₂
  have hp0 : 0 < p := pRatio_pos hβ₁0 hβ₂0
  have hp1 : p < 1 := (div_lt_one (Real.sqrt_pos.mpr hβ₂0)).mpr hβ
  have hp_eq : pRatio β₁ (β₁ ^ 2) = 1 := by
    rw [pRatio_def, Real.sqrt_sq hβ₁0.le, div_self hβ₁0.ne']
  have hnorm : ∀ r : ℝ,
      normalizedLoss β₁ (fun t : ℕ ↦ β₁ ^ t * geomLossSeq r v t) = geomLossSeq r v := fun r ↦ by
    ext s; rw [normalizedLoss_def]; have hne : β₁ ^ s ≠ 0 := pow_ne_zero s hβ₁0.ne'
    field_simp [hne]
  have hupdA : adamUpdate β₁ β₂ 1 α_seq gA = ftrlUpdate p 1 α_seq (geomLossSeq a v) := by
    ext t
    rw [← ftrlUpdate_eq_adamUpdate hβ₁0 hβ₂0 1 α_seq gA t, hnorm a]
  have hupdA' : adamUpdate β₁ (β₁ ^ 2) 1 α_seq gA' =
      ftrlUpdate 1 1 α_seq (geomLossSeq b v) := by
    ext t
    rw [← ftrlUpdate_eq_adamUpdate hβ₁0 (sq_pos_of_pos hβ₁0) 1 α_seq gA' t, hp_eq, hnorm b]
  rw [discountedRegret_eq_mul_ftrlRegret, discountedRegret_eq_mul_ftrlRegret,
    hnorm a, hnorm b, hupdA, hupdA']
  exact mul_lt_mul_of_pos_left
    (nonOblivious_ftrlRegret_A_lt_APrime hp0 hp1 ha0 hb0 hb1 hab hv hT)
    (pow_pos hβ₁0 T)

/-! ### Source Discrepancy #1: omitting `t = 0` in the `β₂` sum for `√β₂ ≤ β₁` -/

private noncomputable def divergenceOneWitnessGrad (t : ℕ) : ℝ :=
  if t = 0 then -512 else (1 / 2 : ℝ) ^ t

private lemma divergenceOneWitness_normLoss :
    normalizedLoss (1 / 2) divergenceOneWitnessGrad =
      fun t : ℕ ↦ if t = 0 then -512 else 1 := by
  ext t
  rw [normalizedLoss_def]
  cases t with
  | zero => simp [divergenceOneWitnessGrad]
  | succ k =>
    simp only [divergenceOneWitnessGrad, Nat.succ_ne_zero, ↓reduceIte]
    have hne : (1 / 2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]

private lemma divergenceOneWitness_pRatio : pRatio (1 / 2) (1 / 4) = 1 := by
  rw [pRatio_def, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma divergenceOneWitness_unclipped_abs_le {t : ℕ} (ht : t ∈ Finset.Icc 1 1024) :
    let α_seq := expDecayStepSize 1 (pRatio (1 / 2) (1 / 4))
    |adamUnclippedUpdate (1 / 2) (1 / 4) α_seq divergenceOneWitnessGrad t| ≤ 1 := by
  intro α_seq
  obtain ⟨ht1, ht1024⟩ := Finset.mem_Icc.mp ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hk_lt : k < 1024 := by omega
  set v := normalizedLoss (1 / 2) divergenceOneWitnessGrad
  have hv_eq : v = fun s : ℕ ↦ if s = 0 then -512 else 1 := divergenceOneWitness_normLoss
  have hα_eq : α_seq = fun _ : ℕ ↦ (1 : ℝ) := by
    ext s
    dsimp only [α_seq]
    rw [expDecayStepSize_def, divergenceOneWitness_pRatio, one_pow, div_one]
  rw [← ftrlUnclippedUpdate_eq_adamUnclippedUpdate (by norm_num) (by norm_num),
    divergenceOneWitness_pRatio, hα_eq, ftrlUnclippedUpdate_def, ftrlLearningRate_def]
  have hsum_v : ∑ s ∈ Finset.range (k + 1), v s = (k : ℝ) - 512 := by
    rw [Finset.sum_range_succ', hv_eq]
    simp only [↓reduceIte, Nat.succ_ne_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    ring
  have hsum_sq : ∑ s ∈ Finset.range (k + 1), ((1 : ℝ) ^ s * v s) ^ 2 = (k : ℝ) + 512 ^ 2 := by
    rw [Finset.sum_range_succ', hv_eq]
    simp only [pow_zero, one_mul, ↓reduceIte, one_pow, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  rw [hsum_v, hsum_sq, one_pow, one_mul, one_div]
  have hden_ge : (512 : ℝ) ≤ Real.sqrt ((k : ℝ) + 512 ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 512)]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hden_pos : 0 < Real.sqrt ((k : ℝ) + 512 ^ 2) := by linarith
  have hnum_le : |(k : ℝ) - 512| ≤ 512 := by
    rw [abs_le]
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk_le : (k : ℝ) ≤ 1023 := by exact_mod_cast (by omega : k ≤ 1023)
    constructor <;> linarith
  rw [show -((Real.sqrt ((k : ℝ) + 512 ^ 2))⁻¹) * ((k : ℝ) - 512) =
      -((k : ℝ) - 512) / Real.sqrt ((k : ℝ) + 512 ^ 2) by ring,
    abs_div, abs_neg, abs_of_pos hden_pos, div_le_one hden_pos]
  exact hnum_le.trans hden_ge

private lemma divergenceOneWitness_rhs_lt :
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 4
    let α : ℝ := 1
    let T : ℕ := 1024
    let u : ℝ := -16
    ∀ D_T : ℝ, D_T ≤ 1 →
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
          Real.sqrt (∑ t ∈ Finset.Icc 1 T, (β₂ ^ t)⁻¹ * (divergenceOneWitnessGrad t) ^ 2) +
        7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
          (fun t ↦ |(β₁ ^ t)⁻¹ * divergenceOneWitnessGrad t|) < 15360 := by
  intro β₁ β₂ α T u D_T hDT
  have hsum_eq : ∑ t ∈ Finset.Icc 1 T, (β₂ ^ t)⁻¹ * (divergenceOneWitnessGrad t) ^ 2 = 1024 := by
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        (β₂ ^ t)⁻¹ * (divergenceOneWitnessGrad t) ^ 2 = (1 : ℝ) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have ht0 : t ≠ 0 := by omega
      dsimp only [β₂, divergenceOneWitnessGrad]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0, ← inv_pow, ← pow_mul, mul_comm t 2,
        pow_mul, ← mul_pow]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    norm_num [T]
  have hsqrt_eq : Real.sqrt (∑ t ∈ Finset.Icc 1 T,
      (β₂ ^ t)⁻¹ * (divergenceOneWitnessGrad t) ^ 2) = 32 := by
    rw [hsum_eq, show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsup_le : (Finset.range (T + 1)).sup' (nonempty_range_succ T)
      (fun t ↦ |(β₁ ^ t)⁻¹ * divergenceOneWitnessGrad t|) ≤ 512 := by
    rw [Finset.sup'_le_iff]
    intro t _
    cases t with
    | zero =>
      simp only [β₁, divergenceOneWitnessGrad, pow_zero, inv_one, one_mul, ↓reduceIte]
      norm_num
    | succ k =>
      simp only [β₁, divergenceOneWitnessGrad, Nat.succ_ne_zero, ↓reduceIte]
      have hne : (1 / 2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [inv_mul_cancel₀ hne, abs_one]
      norm_num
  have hsup_nn : 0 ≤ (Finset.range (T + 1)).sup' (nonempty_range_succ T)
      (fun t ↦ |(β₁ ^ t)⁻¹ * divergenceOneWitnessGrad t|) := by
    have h0 : 0 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.succ_pos T)
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun t ↦ |(β₁ ^ t)⁻¹ * divergenceOneWitnessGrad t|) h0)
  have hs6 : Real.sqrt 6 < 3 := by
    have h1 : (Real.sqrt 6) ^ 2 < 3 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have hterm1 : (u ^ 2 / α + α * Real.sqrt 6 / 2) * 32 < 8240 := by
    dsimp only [u, α]
    linarith
  have hterm2 : 7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
      (fun t ↦ |(β₁ ^ t)⁻¹ * divergenceOneWitnessGrad t|) ≤ 3584 := by
    have h1 : 7 * D_T ≤ 7 := by linarith
    have h2 : 7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * divergenceOneWitnessGrad t|) ≤ 7 * 512 := by
      nlinarith [h1, hsup_le, hsup_nn]
    linarith
  rw [hsqrt_eq]
  linarith

private lemma divergenceOneWitness_regret_ge :
    let α_seq := expDecayStepSize 1 (pRatio (1 / 2) (1 / 4))
    let Δbar := adamUnclippedUpdate (1 / 2) (1 / 4) α_seq divergenceOneWitnessGrad
    (15360 : ℝ) ≤
      ftrlRegret (normalizedLoss (1 / 2) divergenceOneWitnessGrad) Δbar 1024 (-16) := by
  intro α_seq Δbar
  rw [ftrlRegret_def]
  have hterm : ∀ t ∈ Finset.Icc 1 1024,
      (15 : ℝ) ≤ normalizedLoss (1 / 2) divergenceOneWitnessGrad t * (Δbar t - (-16)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hv1 : normalizedLoss (1 / 2) divergenceOneWitnessGrad (k + 1) = 1 := by
      rw [divergenceOneWitness_normLoss]
      simp
    have hΔ_lo : -1 ≤ Δbar (k + 1) :=
      (abs_le.mp (divergenceOneWitness_unclipped_abs_le ht)).1
    rw [hv1, one_mul]
    linarith
  have hsum : ∑ _t ∈ Finset.Icc 1 1024, (15 : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 1024,
        normalizedLoss (1 / 2) divergenceOneWitnessGrad t * (Δbar t - (-16)) :=
    Finset.sum_le_sum hterm
  have hconst : ∑ _t ∈ Finset.Icc 1 1024, (15 : ℝ) = 15360 := by
    rw [Finset.sum_const, Nat.card_Icc]
    norm_num
  linarith

/-- Theorem 9 (Equation 27) disproof of the literal
`t = 1..T` sum variant on the bounded domain `[-D, D]` under all standing and local
hypotheses. -/
theorem theorem_three_literal_sum_from_one_false_bounded :
    ∃ (β₁ β₂ D α : ℝ) (g : ℕ → ℝ) (T : ℕ) (u : ℝ),
      0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ Real.sqrt β₂ ≤ β₁ ∧
      0 < D ∧ 0 < α ∧ 2 ≤ T ∧ u ∈ Set.Icc (-D) D ∧ g 0 ≠ 0 ∧
      ∀ hT : 1 ≤ T,
        let α_seq := expDecayStepSize α (pRatio β₁ β₂)
        let Δ := adamUpdate β₁ β₂ D α_seq g
        let D_T := maxUpdateNorm Δ hT
        (u ^ 2 / α + α * Real.sqrt 6 / 2) *
            Real.sqrt (∑ t ∈ Finset.Icc 1 T, (β₂ ^ t)⁻¹ * (g t) ^ 2) +
          7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
            (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) <
          ftrlRegret (normalizedLoss β₁ g) Δ T u := by
  refine ⟨1 / 2, 1 / 4, 16, 1, divergenceOneWitnessGrad, 1024, -16,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · simp [divergenceOneWitnessGrad]
  · intro hT α_seq Δ D_T
    have hΔ_eq : ∀ t ∈ Finset.Icc 1 1024,
        Δ t = adamUnclippedUpdate (1 / 2) (1 / 4) α_seq divergenceOneWitnessGrad t := by
      intro t ht
      dsimp only [Δ]
      rw [adamUpdate_def]
      exact clipToRadius_eq_self ((divergenceOneWitness_unclipped_abs_le ht).trans (by norm_num))
    have hDT_le : D_T ≤ 1 := by
      dsimp only [D_T]; rw [maxUpdateNorm_def, Finset.sup'_le_iff]
      intro t ht
      rw [hΔ_eq t ht]
      exact divergenceOneWitness_unclipped_abs_le ht
    have hreg_eq : ftrlRegret (normalizedLoss (1 / 2) divergenceOneWitnessGrad) Δ 1024 (-16) =
        ftrlRegret (normalizedLoss (1 / 2) divergenceOneWitnessGrad)
          (adamUnclippedUpdate (1 / 2) (1 / 4) α_seq divergenceOneWitnessGrad) 1024 (-16) := by
      rw [ftrlRegret_def, ftrlRegret_def]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hΔ_eq t ht]
    have hrhs := divergenceOneWitness_rhs_lt D_T hDT_le
    have hreg := divergenceOneWitness_regret_ge
    dsimp only at hrhs hreg
    linarith

/-- Theorem 9 (Equation 27) disproof of the literal
`t = 1..T` sum variant on the unbounded domain `ℝ` under all standing and local hypotheses. -/
theorem theorem_three_literal_sum_from_one_false_unbounded :
    ∃ (β₁ β₂ α : ℝ) (g : ℕ → ℝ) (T : ℕ) (u : ℝ),
      0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ Real.sqrt β₂ ≤ β₁ ∧
      0 < α ∧ 2 ≤ T ∧ g 0 ≠ 0 ∧
      ∀ hT : 1 ≤ T,
        let α_seq := expDecayStepSize α (pRatio β₁ β₂)
        let Δ := adamUnclippedUpdate β₁ β₂ α_seq g
        let D_T := maxUpdateNorm Δ hT
        (u ^ 2 / α + α * Real.sqrt 6 / 2) *
            Real.sqrt (∑ t ∈ Finset.Icc 1 T, (β₂ ^ t)⁻¹ * (g t) ^ 2) +
          7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
            (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) <
          ftrlRegret (normalizedLoss β₁ g) Δ T u := by
  refine ⟨1 / 2, 1 / 4, 1, divergenceOneWitnessGrad, 1024, -16,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num, ?_, ?_⟩
  · rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · simp [divergenceOneWitnessGrad]
  · intro hT α_seq Δ D_T
    have hDT_le : D_T ≤ 1 := by
      dsimp only [D_T]; rw [maxUpdateNorm_def, Finset.sup'_le_iff]
      intro t ht
      exact divergenceOneWitness_unclipped_abs_le ht
    have hrhs := divergenceOneWitness_rhs_lt D_T hDT_le
    have hreg := divergenceOneWitness_regret_ge
    dsimp only at hrhs hreg
    linarith

/-! ### Source Discrepancy #2: omitting `a < b ^ 2` in the non-oblivious separation -/

private lemma ftrlRegret_Icc_one_two_eq (v Δ : ℕ → ℝ) (u : ℝ) :
    ftrlRegret v Δ 2 u = v 1 * (Δ 1 - u) + v 2 * (Δ 2 - u) := by
  rw [ftrlRegret_def, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton]

private lemma perRoundRegretA_one {p a b v : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 < v) :
    perRoundRegretA p a b v 1 = v * a * (1 - 1 / nonObliviousScale a b) := by
  rw [perRoundRegretA_eq b hp0 hp1 ha0 ha1 hv le_rfl]
  have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hpa0 : 0 < p * a := mul_pos hp0 ha0
  have hpa1 : p * a < 1 := by nlinarith only [hp0, hp1, ha0, ha1]
  have hrt_pos : 0 < Real.sqrt (1 - (p * a) ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hpa0.le hpa1 (by norm_num)))
  simp only [Nat.sub_self, pow_zero, pow_one, mul_one]
  set R := Real.sqrt (1 - (p * a) ^ 2)
  field_simp [h1a, hrt_pos.ne']

private lemma perRoundRegretAPrime_one (a : ℝ) {b v : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hv : 0 < v) :
    perRoundRegretAPrime a b v 1 = v * b * (1 - 1 / nonObliviousScale a b) := by
  rw [perRoundRegretAPrime_eq a hb0 hb1 hv le_rfl]
  have h1b : 1 - b ≠ 0 := (sub_pos.mpr hb1).ne'
  have hrt_pos : 0 < Real.sqrt (1 - b ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by norm_num)))
  simp only [pow_one, mul_one]
  field_simp [h1b, hrt_pos.ne']

/-- Theorem 11 (Equation 37) disproof showing that `a, b ∈ (0, 1)`
with `a ≠ b` is insufficient for the non-oblivious strict regret separation without `a < b ^ 2`
(Lemma 12). -/
theorem theorem_four_literal_without_a_lt_b_sq_false :
    ∃ (p a b v : ℝ) (T : ℕ),
      0 < p ∧ p < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ a ≠ b ∧ 0 < v ∧ 2 ≤ T ∧
      ftrlRegret (geomLossSeq b v)
          (ftrlUpdate 1 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq b v)) T (-1) <
        ftrlRegret (geomLossSeq a v)
          (ftrlUpdate p 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq a v)) T (-1) := by
  refine ⟨1 / 2, 1 / 2, 1 / 5, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  rw [ftrlRegret_Icc_one_two_eq, ftrlRegret_Icc_one_two_eq]
  change perRoundRegretAPrime (1 / 2) (1 / 5) 1 1 +
      perRoundRegretAPrime (1 / 2) (1 / 5) 1 2 <
    perRoundRegretA (1 / 2) (1 / 2) (1 / 5) 1 1 +
      perRoundRegretA (1 / 2) (1 / 2) (1 / 5) 1 2
  have hK : nonObliviousScale (1 / 2) (1 / 5) = 2 := by rw [nonObliviousScale_def]; norm_num
  have hA1 : perRoundRegretA (1 / 2) (1 / 2) (1 / 5) 1 1 = 1 / 4 := by
    rw [perRoundRegretA_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hK]
    norm_num
  have hA2 : 0 < perRoundRegretA (1 / 2) (1 / 2) (1 / 5) 1 2 := by
    rw [perRoundRegretA_eq (1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : 1 ≤ 2), hK]
    have hden_pos : 0 < Real.sqrt (1 - (1 / 2 * (1 / 2 : ℝ)) ^ (2 * 2)) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hrt_le : Real.sqrt (1 - (1 / 2 * (1 / 2 : ℝ)) ^ 2) ≤
        Real.sqrt (1 - (1 / 2 * (1 / 2 : ℝ)) ^ (2 * 2)) :=
      Real.sqrt_le_sqrt (by norm_num)
    have hfrac_le : (1 / 2 : ℝ) ^ (2 - 1) * Real.sqrt (1 - (1 / 2 * (1 / 2 : ℝ)) ^ 2) *
        (1 - (1 / 2 : ℝ) ^ 2) /
        (2 * (1 - 1 / 2 : ℝ) * Real.sqrt (1 - (1 / 2 * (1 / 2 : ℝ)) ^ (2 * 2))) ≤ 3 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hrt_le]
    nlinarith
  have hB1 : perRoundRegretAPrime (1 / 2) (1 / 5) 1 1 = 1 / 10 := by
    rw [perRoundRegretAPrime_one (1 / 2) (by norm_num) (by norm_num) (by norm_num), hK]
    norm_num
  have hB2 : perRoundRegretAPrime (1 / 2) (1 / 5) 1 2 ≤ 1 / 25 := by
    rw [perRoundRegretAPrime_eq (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : 1 ≤ 2), hK]
    have hsub_nn : 0 ≤ Real.sqrt (1 - (1 / 5 : ℝ) ^ 2) * (1 - (1 / 5 : ℝ) ^ 2) /
        (2 * (1 - 1 / 5 : ℝ) * Real.sqrt (1 - (1 / 5 : ℝ) ^ (2 * 2))) := by
      have h1 : 0 < Real.sqrt (1 - (1 / 5 : ℝ) ^ (2 * 2)) := Real.sqrt_pos.mpr (by norm_num)
      positivity
    nlinarith
  linarith

/-- Theorem 11 (Equation 37) disproof showing that even
strengthening `a ≠ b` to `0 < a < b < 1` is insufficient without `a < b ^ 2` (Lemma 12). -/
theorem theorem_four_literal_a_lt_b_insufficient :
    ∃ (p a b v : ℝ) (T : ℕ),
      0 < p ∧ p < 1 ∧ 0 < a ∧ a < b ∧ b < 1 ∧ 0 < v ∧ 2 ≤ T ∧
      ftrlRegret (geomLossSeq b v)
          (ftrlUpdate 1 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq b v)) T (-1) <
        ftrlRegret (geomLossSeq a v)
          (ftrlUpdate p 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq a v)) T (-1) := by
  refine ⟨1 / 10, 89 / 100, 9 / 10, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rw [ftrlRegret_Icc_one_two_eq, ftrlRegret_Icc_one_two_eq]
  change perRoundRegretAPrime (89 / 100) (9 / 10) 1 1 +
      perRoundRegretAPrime (89 / 100) (9 / 10) 1 2 <
    perRoundRegretA (1 / 10) (89 / 100) (9 / 10) 1 1 +
      perRoundRegretA (1 / 10) (89 / 100) (9 / 10) 1 2
  have hK : nonObliviousScale (89 / 100) (9 / 10) = 10 := by rw [nonObliviousScale_def]; norm_num
  have hA1 : perRoundRegretA (1 / 10) (89 / 100) (9 / 10) 1 1 = 801 / 1000 := by
    rw [perRoundRegretA_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hK]
    norm_num
  have hA2 : 776 / 1000 < perRoundRegretA (1 / 10) (89 / 100) (9 / 10) 1 2 := by
    rw [perRoundRegretA_eq (9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : 1 ≤ 2), hK]
    have hden_pos : 0 < Real.sqrt (1 - (1 / 10 * (89 / 100 : ℝ)) ^ (2 * 2)) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hrt_le : Real.sqrt (1 - (1 / 10 * (89 / 100 : ℝ)) ^ 2) ≤
        Real.sqrt (1 - (1 / 10 * (89 / 100 : ℝ)) ^ (2 * 2)) :=
      Real.sqrt_le_sqrt (by norm_num)
    have hfrac_le : (1 / 10 : ℝ) ^ (2 - 1) *
        Real.sqrt (1 - (1 / 10 * (89 / 100 : ℝ)) ^ 2) * (1 - (89 / 100 : ℝ) ^ 2) /
        (10 * (1 - 89 / 100 : ℝ) *
          Real.sqrt (1 - (1 / 10 * (89 / 100 : ℝ)) ^ (2 * 2))) ≤ 1 / 50 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hrt_le]
    nlinarith
  have hB1 : perRoundRegretAPrime (89 / 100) (9 / 10) 1 1 = 810 / 1000 := by
    rw [perRoundRegretAPrime_one (89 / 100) (by norm_num) (by norm_num) (by norm_num), hK]
    norm_num
  have hB2 : perRoundRegretAPrime (89 / 100) (9 / 10) 1 2 < 705 / 1000 := by
    rw [perRoundRegretAPrime_eq (89 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : 1 ≤ 2), hK]
    have hfac_eq : (1 - (9 / 10 : ℝ) ^ (2 * 2)) =
        (1 - (9 / 10 : ℝ) ^ 2) * (1 + (9 / 10 : ℝ) ^ 2) := by ring
    have hsqrt_prod : Real.sqrt (1 - (9 / 10 : ℝ) ^ (2 * 2)) =
        Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) * Real.sqrt (1 + (9 / 10 : ℝ) ^ 2) := by
      rw [hfac_eq, Real.sqrt_mul (by norm_num)]
    have hrt1_pos : 0 < Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hrt2_pos : 0 < Real.sqrt (1 + (9 / 10 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hrt2_lt : Real.sqrt (1 + (9 / 10 : ℝ) ^ 2) < 7 / 5 := by
      have hsq : (Real.sqrt (1 + (9 / 10 : ℝ) ^ 2)) ^ 2 < (7 / 5 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 + (9 / 10 : ℝ) ^ 2)]
    have hfrac_gt : 13 / 100 < Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) * (1 - (9 / 10 : ℝ) ^ 2) /
        (10 * (1 - 9 / 10 : ℝ) * Real.sqrt (1 - (9 / 10 : ℝ) ^ (2 * 2))) := by
      rw [hsqrt_prod]
      have hsimp : Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) * (1 - (9 / 10 : ℝ) ^ 2) /
          (10 * (1 - 9 / 10 : ℝ) *
            (Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) * Real.sqrt (1 + (9 / 10 : ℝ) ^ 2))) =
          (19 / 100 : ℝ) / Real.sqrt (1 + (9 / 10 : ℝ) ^ 2) := by
        field_simp [hrt1_pos.ne', hrt2_pos.ne']; ring
      rw [hsimp, lt_div_iff₀ hrt2_pos]
      nlinarith
    nlinarith
  linarith

/-! ### Non-vacuity joint-hypothesis witnesses for all headline theorems -/

private lemma half_lt_sqrt_half : (1 / 2 : ℝ) < Real.sqrt (1 / 2) := by
  have h1 : (1 / 2 : ℝ) ^ 2 < (Real.sqrt (1 / 2)) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (1 / 2)]

private lemma sqrt_one_ninth_lt_half : Real.sqrt (1 / 9) < (1 / 2 : ℝ) := by
  have h1 : (Real.sqrt (1 / 9)) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (1 / 9)]

/-- Theorem 1 joint-hypothesis non-vacuity
witness for the bounded general regret bound with `β₁ < √β₂`. -/
theorem theorem_one_bounded_nonvacuous :
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 2
    let D : ℝ := 2
    let T : ℕ := 2
    let u : ℝ := -1
    let α : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
    let g : ℕ → ℝ := fun t ↦ (t : ℝ) + 1
    let Δ := adamUpdate β₁ β₂ D α g
    0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ β₁ < Real.sqrt β₂ ∧ 0 < D ∧
      u ∈ Set.Icc (-D) D ∧ (∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t) ∧
      (∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t) ∧ g 0 ≠ 0 ∧ 2 ≤ T ∧
      ∀ hT : 1 ≤ T,
        ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
          generalRegretBoundRHS β₁ β₂ α g T hT (maxUpdateNorm Δ hT) u := by
  intro β₁ β₂ D T u α g Δ
  have hu : u ∈ Set.Icc (-D) D := ⟨by norm_num [u, D], by norm_num [u, D]⟩
  have hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t := fun t _ ↦ by dsimp only [α]; positivity
  have hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t := fun t _ ↦ by
    dsimp only [α]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hg0 : g 0 ≠ 0 := by norm_num [g]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, half_lt_sqrt_half, by norm_num,
    hu, hα_pos, hα_anti, hg0, by norm_num, fun hT ↦ ?_⟩
  exact adam_general_regret_bound_bounded (by norm_num) (by norm_num) half_lt_sqrt_half.le
    (by norm_num) hT hu hα_pos hα_anti hg0

/-- Theorem 1 joint-hypothesis non-vacuity
witness for the unbounded general regret bound with `β₁ < √β₂`. -/
theorem theorem_one_unbounded_nonvacuous :
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 2
    let T : ℕ := 2
    let u : ℝ := -1
    let α : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
    let g : ℕ → ℝ := fun t ↦ (t : ℝ) + 1
    let Δ := adamUnclippedUpdate β₁ β₂ α g
    0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ β₁ < Real.sqrt β₂ ∧
      (∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t) ∧
      (∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t) ∧ g 0 ≠ 0 ∧ 2 ≤ T ∧
      ∀ hT : 1 ≤ T,
        ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
          generalRegretBoundRHS β₁ β₂ α g T hT (maxUpdateNorm Δ hT) u := by
  intro β₁ β₂ T u α g Δ
  have hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t := fun t _ ↦ by dsimp only [α]; positivity
  have hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t := fun t _ ↦ by
    dsimp only [α]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hg0 : g 0 ≠ 0 := by norm_num [g]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, half_lt_sqrt_half,
    hα_pos, hα_anti, hg0, by norm_num, fun hT ↦ ?_⟩
  exact adam_general_regret_bound_unbounded (by norm_num) (by norm_num) half_lt_sqrt_half.le
    hT u hα_pos hα_anti hg0

/-- Theorem 5 joint-hypothesis non-vacuity witness for worst-case
tightness when `p ∈ [2 / 5, 3 / 5]`. -/
theorem theorem_two_tightness_nonvacuous :
    let D : ℝ := 2
    let p : ℝ := 1 / 2
    0 < D ∧ 2 / 5 ≤ p ∧ p ≤ 3 / 5 ∧
      ∃ v : ℕ → ℝ, (∀ t : ℕ, 0 < v t) ∧
        ∀ {T : ℕ}, 2 ≤ T →
          (16 / 217 : ℝ) * regretBoundFunc T (D / 4) p v D (-D) ≤
            ftrlRegret v (ftrlUpdate p D (fun _ ↦ D / 4) v) T (-D) := by
  intro D p
  exact ⟨by norm_num, by norm_num, by norm_num,
    exists_tight_sequence_of_pRatio_le_one (by norm_num) (by norm_num) (by norm_num)⟩

/-- Theorem 9 joint-hypothesis non-vacuity witness
for the bounded regret bound with `√β₂ < β₁`. -/
theorem theorem_three_bounded_nonvacuous :
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 9
    let D : ℝ := 2
    let α : ℝ := 1
    let T : ℕ := 2
    let u : ℝ := -1
    let g : ℕ → ℝ := fun t ↦ (t : ℝ) + 1
    let α_seq := expDecayStepSize α (pRatio β₁ β₂)
    let Δ := adamUpdate β₁ β₂ D α_seq g
    0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ Real.sqrt β₂ < β₁ ∧ 0 < D ∧ 0 < α ∧
      u ∈ Set.Icc (-D) D ∧ g 0 ≠ 0 ∧ 2 ≤ T ∧
      ∀ hT : 1 ≤ T,
        let D_T := maxUpdateNorm Δ hT
        ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
          (u ^ 2 / α + α * Real.sqrt 6 / 2) *
            Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) +
          7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
            (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  intro β₁ β₂ D α T u g α_seq Δ
  have hu : u ∈ Set.Icc (-D) D := ⟨by norm_num [u, D], by norm_num [u, D]⟩
  have hg0 : g 0 ≠ 0 := by norm_num [g]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, sqrt_one_ninth_lt_half,
    by norm_num, by norm_num, hu, hg0, by norm_num, fun hT ↦ ?_⟩
  exact adam_regret_bound_of_pRatio_ge_one_bounded (by norm_num) (by norm_num)
    sqrt_one_ninth_lt_half.le (by norm_num) (by norm_num) hT hu hg0

/-- Theorem 9 joint-hypothesis non-vacuity witness
for the unbounded regret bound with `√β₂ < β₁`. -/
theorem theorem_three_unbounded_nonvacuous :
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 9
    let α : ℝ := 1
    let T : ℕ := 2
    let u : ℝ := -1
    let g : ℕ → ℝ := fun t ↦ (t : ℝ) + 1
    let α_seq := expDecayStepSize α (pRatio β₁ β₂)
    let Δ := adamUnclippedUpdate β₁ β₂ α_seq g
    0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ Real.sqrt β₂ < β₁ ∧ 0 < α ∧ g 0 ≠ 0 ∧ 2 ≤ T ∧
      ∀ hT : 1 ≤ T,
        let D_T := maxUpdateNorm Δ hT
        ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
          (u ^ 2 / α + α * Real.sqrt 6 / 2) *
            Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) +
          7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
            (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  intro β₁ β₂ α T u g α_seq Δ
  have hg0 : g 0 ≠ 0 := by norm_num [g]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, sqrt_one_ninth_lt_half,
    by norm_num, hg0, by norm_num, fun hT ↦ ?_⟩
  exact adam_regret_bound_of_pRatio_ge_one_unbounded (by norm_num) (by norm_num)
    sqrt_one_ninth_lt_half.le (by norm_num) hT u hg0

/-- Theorem 11 joint-hypothesis non-vacuity witness for
`nonOblivious_discountedRegret_A_lt_APrime`. -/
theorem theorem_four_discounted_nonvacuous :
    let β₁ : ℝ := 1 / 4
    let β₂ : ℝ := 1 / 4
    let a : ℝ := 1 / 5
    let b : ℝ := 1 / 2
    let v : ℝ := 1
    let T : ℕ := 2
    let α_seq := fun _ : ℕ ↦ nonObliviousAlpha a b
    let gA := fun t : ℕ ↦ β₁ ^ t * geomLossSeq a v t
    let gA' := fun t : ℕ ↦ β₁ ^ t * geomLossSeq b v t
    0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ β₁ < Real.sqrt β₂ ∧
      0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ a ≠ b ∧ a < b ^ 2 ∧ 0 < v ∧ 2 ≤ T ∧
      discountedRegret β₁ gA (adamUpdate β₁ β₂ 1 α_seq gA) T (-1) <
        discountedRegret β₁ gA' (adamUpdate β₁ (β₁ ^ 2) 1 α_seq gA') T (-1) := by
  intro β₁ β₂ a b v T α_seq gA gA'
  have hβ : β₁ < Real.sqrt β₂ := by
    rw [show β₂ = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [β₁]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hβ,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  exact nonOblivious_discountedRegret_A_lt_APrime (by norm_num) (by norm_num) hβ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Appendix Lemmas 13 and 14
joint-hypothesis non-vacuity witness with strictly positive denominators. -/
theorem technical_lemmas_nonvacuous :
    let x : ℝ := 1 / 2
    let y : ℝ := 4
    let t : ℕ := 2
    0 < x ∧ x ≤ 3 / 5 ∧ 1 / x ^ 2 ≤ y ∧ x * y ≠ 1 ∧ 1 ≤ t ∧
      0 < Real.sqrt ((x ^ 2 * y ^ 2) ^ t - 1) ∧ 0 < x * (y - 1) ∧
      x ^ t * (y ^ t - 1) / Real.sqrt ((x ^ 2 * y ^ 2) ^ t - 1) ≤ 1 ∧
      Real.sqrt (x ^ 2 * y ^ 2 - 1) / (x * (y - 1)) ≤ 2 := by
  intro x y t
  have hden1 : 0 < Real.sqrt ((x ^ 2 * y ^ 2) ^ t - 1) :=
    Real.sqrt_pos.mpr (by dsimp only [x, y, t]; norm_num)
  have hden2 : 0 < x * (y - 1) := by dsimp only [x, y]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hden1, hden2, ?_, ?_⟩
  · exact technicalLemma1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact technicalLemma2 (by norm_num) (by norm_num) (by norm_num)

/-- Section 1, Equation 1 joint-hypothesis non-vacuity witness for the
bias-correction absorption identity connecting `Optimization.adamRollout` and
`adamUnclippedUpdate`. -/
theorem adamRollout_bridge_nonvacuous :
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 4
    let α : ℕ → ℝ := fun _ ↦ 1
    let g : ℕ → ℝ := fun t ↦ (t : ℝ) + 1
    let t : ℕ := 2
    let lr_t := α t * ((1 - β₁ ^ t) / (1 - β₁)) /
      Real.sqrt ((1 - β₂ ^ t) / (1 - β₂))
    let cfg : Optimization.AdamParams := { lr := lr_t, beta1 := β₁, beta2 := β₂, eps := 0 }
    let st_prev := Optimization.adamRollout cfg (fun k _ _ ↦ g k) (t - 1)
      (Optimization.AdamState.init 0)
    let st_curr := Optimization.adamRollout cfg (fun k _ _ ↦ g k) t
      (Optimization.AdamState.init 0)
    0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 1 ≤ t ∧
      st_curr.params () - st_prev.params () = adamUnclippedUpdate β₁ β₂ α g t := by
  intro β₁ β₂ α g t lr_t cfg st_prev st_curr
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    adamRollout_params_step_eq_adamUnclippedUpdate β₁ β₂ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) α g (by norm_num)⟩

end Papers.arxiv_2510_03478
