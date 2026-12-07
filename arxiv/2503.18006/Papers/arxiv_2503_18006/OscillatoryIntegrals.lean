module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v2), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Trigonometric Iterated Integrals on `[0, ε]`

Exact single and double iterated interval integrals of `cos(k ω s)` and `sin(k ω s)` with
`ω = 2π / ε` over `[0, ε]` and the simplex `0 ≤ s₂ ≤ s₁ ≤ ε`, used to evaluate the second-order
Chen–Fliess series `(2.7)` in `arXiv:2503.18006v2`.

## Main declarations

* `Papers.arxiv_2503_18006.integral_cos_osc` and
  `Papers.arxiv_2503_18006.integral_sin_osc`: vanishing of first-order oscillatory integrals.
* `Papers.arxiv_2503_18006.iterated_cos_cos_osc`,
  `Papers.arxiv_2503_18006.iterated_sin_sin_osc`,
  `Papers.arxiv_2503_18006.iterated_cos_sin_osc`, and
  `Papers.arxiv_2503_18006.iterated_sin_cos_osc`: orthogonality and Lie-bracket area integrals
  `∓ ε² / (4 π k)` across resonant and non-resonant frequencies.
* `Papers.arxiv_2503_18006.iterated_one_sin_osc`,
  `Papers.arxiv_2503_18006.iterated_sin_one_osc`,
  `Papers.arxiv_2503_18006.iterated_one_cos_osc`, and
  `Papers.arxiv_2503_18006.iterated_cos_one_osc`: drift-oscillatory cross-integrals
  `± ε² / (2 π k)` and `0`.

## Source correspondence

* Section 2, derivation of Eq. `(2.7)`.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral

namespace Papers.arxiv_2503_18006

private lemma sin_nat_two_pi (k : ℕ) : Real.sin ((k : ℝ) * 2 * Real.pi) = 0 := by
  have h := Real.sin_add_nat_mul_two_pi 0 k
  simp only [zero_add, ← mul_assoc] at h
  exact h.trans Real.sin_zero

private lemma cos_nat_two_pi (k : ℕ) : Real.cos ((k : ℝ) * 2 * Real.pi) = 1 := by
  simp [mul_assoc]

private lemma sin_int_two_pi (z : ℤ) : Real.sin ((z : ℝ) * 2 * Real.pi) = 0 := by
  have h := Real.sin_add_int_mul_two_pi 0 z
  simp only [zero_add, ← mul_assoc] at h
  exact h.trans Real.sin_zero

private lemma cos_int_two_pi (z : ℤ) : Real.cos ((z : ℝ) * 2 * Real.pi) = 1 := by
  simp [mul_assoc]

/-- First-order integral of `cos(k (2π / ε) s)` over `[0, ε]` vanishes for `k > 0`. -/
lemma integral_cos_osc {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∫ s in (0 : ℝ)..ε, Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s) = 0 := by
  set ω := (k : ℝ) * (2 * Real.pi / ε)
  have hω : ω ≠ 0 := by simp only [ω]; positivity
  have hderiv : ∀ s ∈ uIcc 0 ε,
      HasDerivAt (fun u ↦ Real.sin (ω * u) / ω) (Real.cos (ω * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ ω * u) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have h2 := (Real.hasDerivAt_sin (ω * s)).comp s h1
    simpa [mul_comm, div_eq_mul_inv, hω] using h2.div_const ω
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hωε : ω * ε = (k : ℝ) * 2 * Real.pi := by
    simp only [ω]
    field_simp [hε.ne']
  rw [hωε, sin_nat_two_pi]
  simp

/-- First-order integral of `sin(k (2π / ε) s)` over `[0, ε]` vanishes for `k > 0`. -/
lemma integral_sin_osc {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∫ s in (0 : ℝ)..ε, Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s) = 0 := by
  set ω := (k : ℝ) * (2 * Real.pi / ε)
  have hω : ω ≠ 0 := by simp only [ω]; positivity
  have hderiv : ∀ s ∈ uIcc 0 ε,
      HasDerivAt (fun u ↦ -Real.cos (ω * u) / ω) (Real.sin (ω * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ ω * u) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have h2 := (((Real.hasDerivAt_cos (ω * s)).comp s h1).fun_neg).div_const ω
    have h3 : -(-Real.sin (ω * s) * ω) / ω = Real.sin (ω * s) := by field_simp [hω]
    rwa [h3] at h2
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hωε : ω * ε = (k : ℝ) * 2 * Real.pi := by
    simp only [ω]
    field_simp [hε.ne']
  rw [hωε, cos_nat_two_pi]
  simp

private lemma integral_cos_mul_sin_osc {ε : ℝ} (hε : 0 < ε) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ∫ s in (0 : ℝ)..ε,
      Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s) *
        Real.sin ((m : ℝ) * (2 * Real.pi / ε) * s) = 0 := by
  set c := 2 * Real.pi / ε
  have hc : c ≠ 0 := by positivity
  by_cases hkm : k = m
  · subst hkm
    set ω := (k : ℝ) * c
    have hω : ω ≠ 0 := by positivity
    have hderiv : ∀ s ∈ uIcc 0 ε,
        HasDerivAt (fun u ↦ Real.sin (ω * u) * Real.sin (ω * u) / (2 * ω))
          (Real.cos (ω * s) * Real.sin (ω * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u ↦ ω * u) ω s := by
        simpa using (hasDerivAt_id s).const_mul ω
      have hs := (Real.hasDerivAt_sin (ω * s)).comp s h1
      have h2 := (hs.fun_mul hs).div_const (2 * ω)
      dsimp only [Function.comp_def] at h2
      have h3 : (Real.cos (ω * s) * ω * Real.sin (ω * s) +
          Real.sin (ω * s) * (Real.cos (ω * s) * ω)) / (2 * ω) =
          Real.cos (ω * s) * Real.sin (ω * s) := by
        field_simp [hω]
        ring
      rwa [h3] at h2
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hωε : ω * ε = (k : ℝ) * 2 * Real.pi := by
      simp only [ω, c]
      field_simp [hε.ne']
    rw [hωε, sin_nat_two_pi]
    simp
  · set a := ((k : ℝ) + (m : ℝ)) * c
    set b := ((k : ℝ) - (m : ℝ)) * c
    have ha : a ≠ 0 := by positivity
    have hb : b ≠ 0 := by
      have hsub : (k : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkm)
      exact mul_ne_zero hsub hc
    have hderiv : ∀ s ∈ uIcc 0 ε,
        HasDerivAt (fun u ↦ -Real.cos (a * u) / (2 * a) + Real.cos (b * u) / (2 * b))
          (Real.cos ((k : ℝ) * c * s) * Real.sin ((m : ℝ) * c * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u ↦ a * u) a s := by simpa using (hasDerivAt_id s).const_mul a
      have h2 : HasDerivAt (fun u ↦ b * u) b s := by simpa using (hasDerivAt_id s).const_mul b
      have hd1 := (((Real.hasDerivAt_cos (a * s)).comp s h1).fun_neg).div_const (2 * a)
      have hd2 := ((Real.hasDerivAt_cos (b * s)).comp s h2).div_const (2 * b)
      have htrig : -(-Real.sin (a * s) * a) / (2 * a) + -Real.sin (b * s) * b / (2 * b) =
          Real.cos ((k : ℝ) * c * s) * Real.sin ((m : ℝ) * c * s) := by
        have hsum : a * s = (k : ℝ) * c * s + (m : ℝ) * c * s := by simp only [a]; ring
        have hdiff : b * s = (k : ℝ) * c * s - (m : ℝ) * c * s := by simp only [b]; ring
        rw [hsum, hdiff, Real.sin_add, Real.sin_sub]
        field_simp [ha, hb]
        ring
      have hd := hd1.fun_add hd2
      rwa [htrig] at hd
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have haε : a * ε = ((k + m : ℕ) : ℝ) * 2 * Real.pi := by
      simp only [a, c, Nat.cast_add]
      field_simp [hε.ne']
    have hbε : b * ε = ((k : ℤ) - (m : ℤ) : ℤ) * 2 * Real.pi := by
      simp only [b, c, Int.cast_sub, Int.cast_natCast]
      field_simp [hε.ne']
    simp only [mul_zero, Real.cos_zero]
    rw [haε, hbε, cos_nat_two_pi, cos_int_two_pi]
    ring

private lemma integral_cos_mul_cos_osc {ε : ℝ} (hε : 0 < ε) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ∫ s in (0 : ℝ)..ε,
      Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s) *
        Real.cos ((m : ℝ) * (2 * Real.pi / ε) * s) =
      if k = m then ε / 2 else 0 := by
  set c := 2 * Real.pi / ε
  have hc : c ≠ 0 := by positivity
  split_ifs with hkm
  · subst hkm
    set ω := (k : ℝ) * c
    have hω : ω ≠ 0 := by positivity
    have hderiv : ∀ s ∈ uIcc 0 ε,
        HasDerivAt (fun u ↦ u / 2 + Real.sin (2 * ω * u) / (4 * ω))
          (Real.cos (ω * s) * Real.cos (ω * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u ↦ u / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
      have h2 : HasDerivAt (fun u ↦ 2 * ω * u) (2 * ω) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * ω)
      have h3 := ((Real.hasDerivAt_sin (2 * ω * s)).comp s h2).div_const (4 * ω)
      have htrig : 1 / 2 + Real.cos (2 * ω * s) * (2 * ω) / (4 * ω) =
          Real.cos (ω * s) * Real.cos (ω * s) := by
        have h2w : 2 * ω * s = ω * s + ω * s := by ring
        rw [h2w, Real.cos_add]
        have hsc : Real.sin (ω * s) ^ 2 + Real.cos (ω * s) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        field_simp [hω]
        linarith
      have hd := h1.fun_add h3
      rwa [htrig] at hd
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hωε : 2 * ω * ε = ((2 * k : ℕ) : ℝ) * 2 * Real.pi := by
      simp only [ω, c, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hε.ne']
    simp only [sub_zero, zero_div, mul_zero, Real.sin_zero, add_zero]
    rw [hωε, sin_nat_two_pi]
    ring
  · set a := ((k : ℝ) + (m : ℝ)) * c
    set b := ((k : ℝ) - (m : ℝ)) * c
    have ha : a ≠ 0 := by positivity
    have hb : b ≠ 0 := by
      have hsub : (k : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkm)
      exact mul_ne_zero hsub hc
    have hderiv : ∀ s ∈ uIcc 0 ε,
        HasDerivAt (fun u ↦ Real.sin (a * u) / (2 * a) + Real.sin (b * u) / (2 * b))
          (Real.cos ((k : ℝ) * c * s) * Real.cos ((m : ℝ) * c * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u ↦ a * u) a s := by simpa using (hasDerivAt_id s).const_mul a
      have h2 : HasDerivAt (fun u ↦ b * u) b s := by simpa using (hasDerivAt_id s).const_mul b
      have hd1 := ((Real.hasDerivAt_sin (a * s)).comp s h1).div_const (2 * a)
      have hd2 := ((Real.hasDerivAt_sin (b * s)).comp s h2).div_const (2 * b)
      have htrig : Real.cos (a * s) * a / (2 * a) + Real.cos (b * s) * b / (2 * b) =
          Real.cos ((k : ℝ) * c * s) * Real.cos ((m : ℝ) * c * s) := by
        have hsum : a * s = (k : ℝ) * c * s + (m : ℝ) * c * s := by simp only [a]; ring
        have hdiff : b * s = (k : ℝ) * c * s - (m : ℝ) * c * s := by simp only [b]; ring
        rw [hsum, hdiff, Real.cos_add, Real.cos_sub]
        field_simp [ha, hb]
        ring
      have hd := hd1.fun_add hd2
      rwa [htrig] at hd
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have haε : a * ε = ((k + m : ℕ) : ℝ) * 2 * Real.pi := by
      simp only [a, c, Nat.cast_add]
      field_simp [hε.ne']
    have hbε : b * ε = ((k : ℤ) - (m : ℤ) : ℤ) * 2 * Real.pi := by
      simp only [b, c, Int.cast_sub, Int.cast_natCast]
      field_simp [hε.ne']
    simp only [mul_zero, Real.sin_zero, zero_div, add_zero]
    rw [haε, hbε, sin_nat_two_pi, sin_int_two_pi]
    ring

private lemma integral_sin_mul_sin_osc {ε : ℝ} (hε : 0 < ε) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ∫ s in (0 : ℝ)..ε,
      Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s) *
        Real.sin ((m : ℝ) * (2 * Real.pi / ε) * s) =
      if k = m then ε / 2 else 0 := by
  have heq : (fun s ↦
      Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s) *
        Real.sin ((m : ℝ) * (2 * Real.pi / ε) * s)) =
      (fun s ↦
        Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s - (m : ℝ) * (2 * Real.pi / ε) * s) -
          Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s) *
            Real.cos ((m : ℝ) * (2 * Real.pi / ε) * s)) := by
    ext s
    rw [Real.cos_sub]
    ring
  rw [heq, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_mul_cos_osc hε hk hm]
  have hdiff : ∫ s in (0 : ℝ)..ε,
      Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s - (m : ℝ) * (2 * Real.pi / ε) * s) =
      if k = m then ε else 0 := by
    split_ifs with hkm
    · subst hkm
      simp
    · set b := ((k : ℝ) - (m : ℝ)) * (2 * Real.pi / ε)
      have hb : b ≠ 0 := by
        have hsub : (k : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkm)
        positivity
      have hderiv : ∀ s ∈ uIcc 0 ε,
          HasDerivAt (fun u ↦ Real.sin (b * u) / b)
            (Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s - (m : ℝ) * (2 * Real.pi / ε) * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun u ↦ b * u) b s := by simpa using (hasDerivAt_id s).const_mul b
        have h2 := ((Real.hasDerivAt_sin (b * s)).comp s h1).div_const b
        have hb_eq : b * s =
            (k : ℝ) * (2 * Real.pi / ε) * s - (m : ℝ) * (2 * Real.pi / ε) * s := by
          simp only [b]; ring
        simpa [hb_eq, mul_div_cancel_right₀ _ hb] using h2
      rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hbε : b * ε = ((k : ℤ) - (m : ℤ) : ℤ) * 2 * Real.pi := by
        simp only [b, Int.cast_sub, Int.cast_natCast]
        field_simp [hε.ne']
      simp only [sub_zero, mul_zero, Real.sin_zero, zero_div]
      rw [hbε, sin_int_two_pi]
      ring
  rw [hdiff]
  split_ifs <;> ring

/-- Iterated integral of `cos(k ω s₁) cos(m ω s₂)` over `0 ≤ s₂ ≤ s₁ ≤ ε` vanishes. -/
lemma iterated_cos_cos_osc {ε : ℝ} (hε : 0 < ε) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
      Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₁) *
        Real.cos ((m : ℝ) * (2 * Real.pi / ε) * s₂) = 0 := by
  set ωm := (m : ℝ) * (2 * Real.pi / ε)
  have hωm : ωm ≠ 0 := by simp only [ωm]; positivity
  have hinner : ∀ s₁ : ℝ,
      (∫ s₂ in (0 : ℝ)..s₁, Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₁) * Real.cos (ωm * s₂)) =
      (Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₁) * Real.sin (ωm * s₁)) / ωm := by
    intro s₁
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ s₂ ∈ uIcc 0 s₁,
        HasDerivAt (fun u ↦ Real.sin (ωm * u) / ωm) (Real.cos (ωm * s₂)) s₂ := by
      intro s₂ _
      have h1 : HasDerivAt (fun u ↦ ωm * u) ωm s₂ := by
        simpa using (hasDerivAt_id s₂).const_mul ωm
      simpa [mul_comm, div_eq_mul_inv, hωm] using
        ((Real.hasDerivAt_sin (ωm * s₂)).comp s₂ h1).div_const ωm
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [mul_div_assoc]
  simp_rw [hinner]
  rw [intervalIntegral.integral_div, integral_cos_mul_sin_osc hε hk hm, zero_div]

/-- Helper evaluating `∫ s₂ in 0..s₁, sin(ω * s₂) = (1 - cos(ω * s₁)) / ω` for `ω ≠ 0`. -/
private lemma integral_sin_mul_osc {ω : ℝ} (hω : ω ≠ 0) (s₁ : ℝ) :
    (∫ s₂ in (0 : ℝ)..s₁, Real.sin (ω * s₂)) = (1 - Real.cos (ω * s₁)) / ω := by
  have hderiv : ∀ s₂ ∈ uIcc 0 s₁,
      HasDerivAt (fun u ↦ -Real.cos (ω * u) / ω) (Real.sin (ω * s₂)) s₂ := by
    intro s₂ _
    have h1 : HasDerivAt (fun u ↦ ω * u) ω s₂ := by
      simpa using (hasDerivAt_id s₂).const_mul ω
    have h2 := (((Real.hasDerivAt_cos (ω * s₂)).comp s₂ h1).fun_neg).div_const ω
    have h3 : -(-Real.sin (ω * s₂) * ω) / ω = Real.sin (ω * s₂) := by field_simp [hω]
    rwa [h3] at h2
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, Real.cos_zero]
  ring

/-- Iterated integral of `sin(k ω s₁) sin(m ω s₂)` over `0 ≤ s₂ ≤ s₁ ≤ ε` vanishes. -/
lemma iterated_sin_sin_osc {ε : ℝ} (hε : 0 < ε) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
      Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₁) *
        Real.sin ((m : ℝ) * (2 * Real.pi / ε) * s₂) = 0 := by
  set ωm := (m : ℝ) * (2 * Real.pi / ε)
  have hωm : ωm ≠ 0 := by simp only [ωm]; positivity
  have hinner : ∀ s₁ : ℝ,
      (∫ s₂ in (0 : ℝ)..s₁, Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₁) * Real.sin (ωm * s₂)) =
      (Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₁) -
        Real.cos (ωm * s₁) * Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₁)) / ωm := by
    intro s₁
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_osc hωm s₁]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_osc hε hk, integral_cos_mul_sin_osc hε hm hk]
  simp

/-- Iterated integral of `cos(k ω s₁) sin(m ω s₂)` over `0 ≤ s₂ ≤ s₁ ≤ ε` equals
`-ε² / (4 π k)` if `k = m` and `0` if `k ≠ m`. -/
lemma iterated_cos_sin_osc {ε : ℝ} (hε : 0 < ε) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
      Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₁) *
        Real.sin ((m : ℝ) * (2 * Real.pi / ε) * s₂) =
      if k = m then -(ε ^ 2 / (4 * Real.pi * (k : ℝ))) else 0 := by
  set ωm := (m : ℝ) * (2 * Real.pi / ε)
  have hωm : ωm ≠ 0 := by simp only [ωm]; positivity
  have hinner : ∀ s₁ : ℝ,
      (∫ s₂ in (0 : ℝ)..s₁, Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₁) * Real.sin (ωm * s₂)) =
      (Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₁) -
        Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₁) * Real.cos (ωm * s₁)) / ωm := by
    intro s₁
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_osc hωm s₁]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_osc hε hk, integral_cos_mul_cos_osc hε hk hm]
  split_ifs with hkm
  · subst hkm
    simp only [ωm, zero_sub, neg_div]
    congr 1
    field_simp [hε.ne', Real.pi_ne_zero]
    ring
  · simp

/-- Iterated integral of `sin(k ω s₁) cos(m ω s₂)` over `0 ≤ s₂ ≤ s₁ ≤ ε` equals
`+ε² / (4 π k)` if `k = m` and `0` if `k ≠ m`. -/
lemma iterated_sin_cos_osc {ε : ℝ} (hε : 0 < ε) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
      Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₁) *
        Real.cos ((m : ℝ) * (2 * Real.pi / ε) * s₂) =
      if k = m then ε ^ 2 / (4 * Real.pi * (k : ℝ)) else 0 := by
  set ωm := (m : ℝ) * (2 * Real.pi / ε)
  have hωm : ωm ≠ 0 := by simp only [ωm]; positivity
  have hinner : ∀ s₁ : ℝ,
      (∫ s₂ in (0 : ℝ)..s₁, Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₁) * Real.cos (ωm * s₂)) =
      (Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₁) * Real.sin (ωm * s₁)) / ωm := by
    intro s₁
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ s₂ ∈ uIcc 0 s₁,
        HasDerivAt (fun u ↦ Real.sin (ωm * u) / ωm) (Real.cos (ωm * s₂)) s₂ := by
      intro s₂ _
      have h1 : HasDerivAt (fun u ↦ ωm * u) ωm s₂ := by
        simpa using (hasDerivAt_id s₂).const_mul ωm
      simpa [mul_comm, div_eq_mul_inv, hωm] using
        ((Real.hasDerivAt_sin (ωm * s₂)).comp s₂ h1).div_const ωm
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [mul_div_assoc]
  simp_rw [hinner]
  rw [intervalIntegral.integral_div, integral_sin_mul_sin_osc hε hk hm]
  split_ifs with hkm
  · subst hkm
    simp only [ωm]
    field_simp [hε.ne', Real.pi_ne_zero]
    ring
  · simp

/-- Iterated integral of `sin(k ω s₂)` over `0 ≤ s₂ ≤ s₁ ≤ ε` equals `ε² / (2 π k)`. -/
lemma iterated_one_sin_osc {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
      Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₂) =
      ε ^ 2 / (2 * Real.pi * (k : ℝ)) := by
  set ω := (k : ℝ) * (2 * Real.pi / ε)
  have hω : ω ≠ 0 := by simp only [ω]; positivity
  have hinner : ∀ s₁ : ℝ,
      (∫ s₂ in (0 : ℝ)..s₁, Real.sin (ω * s₂)) = (1 - Real.cos (ω * s₁)) / ω :=
    integral_sin_mul_osc hω
  simp_rw [hinner]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, integral_cos_osc hε hk]
  simp only [sub_zero, smul_eq_mul, mul_one, ω]
  field_simp [hε.ne', Real.pi_ne_zero]

/-- Iterated integral of `sin(k ω s₁)` over `0 ≤ s₂ ≤ s₁ ≤ ε` equals `-ε² / (2 π k)`. -/
lemma iterated_sin_one_osc {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∫ s₁ in (0 : ℝ)..ε, ∫ _s₂ in (0 : ℝ)..s₁,
      Real.sin ((k : ℝ) * (2 * Real.pi / ε) * s₁) =
      -(ε ^ 2 / (2 * Real.pi * (k : ℝ))) := by
  set ω := (k : ℝ) * (2 * Real.pi / ε)
  have hω : ω ≠ 0 := by simp only [ω]; positivity
  have hinner : ∀ s₁ : ℝ,
      (∫ _s₂ in (0 : ℝ)..s₁, Real.sin (ω * s₁)) = s₁ * Real.sin (ω * s₁) := by
    intro s₁
    simp [smul_eq_mul]
  simp_rw [hinner]
  have hderiv : ∀ s₁ ∈ uIcc 0 ε,
      HasDerivAt (fun u ↦ -u * Real.cos (ω * u) / ω + Real.sin (ω * u) / ω ^ 2)
        (s₁ * Real.sin (ω * s₁)) s₁ := by
    intro s₁ _
    have h1 : HasDerivAt (fun u ↦ ω * u) ω s₁ := by
      simpa using (hasDerivAt_id s₁).const_mul ω
    have hd1 :=
      (((hasDerivAt_id s₁).fun_neg.fun_mul ((Real.hasDerivAt_cos (ω * s₁)).comp s₁ h1))).div_const ω
    have hd2 := ((Real.hasDerivAt_sin (ω * s₁)).comp s₁ h1).div_const (ω ^ 2)
    have htrig : (-1 * Real.cos (ω * s₁) + -s₁ * (-Real.sin (ω * s₁) * ω)) / ω +
        Real.cos (ω * s₁) * ω / ω ^ 2 = s₁ * Real.sin (ω * s₁) := by
      field_simp [hω]
      ring
    have hd := hd1.fun_add hd2
    dsimp only [Function.comp_apply, id_eq] at hd
    rwa [htrig] at hd
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hωε : ω * ε = (k : ℝ) * 2 * Real.pi := by
    simp only [ω]
    field_simp [hε.ne']
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_div, add_zero, neg_zero]
  rw [hωε, cos_nat_two_pi, sin_nat_two_pi]
  simp only [mul_one, zero_div, add_zero, ω]
  field_simp [hε.ne', Real.pi_ne_zero]
  ring

/-- Iterated integral of `cos(k ω s₂)` over `0 ≤ s₂ ≤ s₁ ≤ ε` vanishes. -/
lemma iterated_one_cos_osc {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
      Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₂) = 0 := by
  set ω := (k : ℝ) * (2 * Real.pi / ε)
  have hω : ω ≠ 0 := by simp only [ω]; positivity
  have hinner : ∀ s₁ : ℝ,
      (∫ s₂ in (0 : ℝ)..s₁, Real.cos (ω * s₂)) = Real.sin (ω * s₁) / ω := by
    intro s₁
    have hderiv : ∀ s₂ ∈ uIcc 0 s₁,
        HasDerivAt (fun u ↦ Real.sin (ω * u) / ω) (Real.cos (ω * s₂)) s₂ := by
      intro s₂ _
      have h1 : HasDerivAt (fun u ↦ ω * u) ω s₂ := by
        simpa using (hasDerivAt_id s₂).const_mul ω
      simpa [mul_comm, div_eq_mul_inv, hω] using
        ((Real.hasDerivAt_sin (ω * s₂)).comp s₂ h1).div_const ω
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  simp_rw [hinner]
  rw [intervalIntegral.integral_div, integral_sin_osc hε hk, zero_div]

/-- Iterated integral of `cos(k ω s₁)` over `0 ≤ s₂ ≤ s₁ ≤ ε` vanishes. -/
lemma iterated_cos_one_osc {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∫ s₁ in (0 : ℝ)..ε, ∫ _s₂ in (0 : ℝ)..s₁,
      Real.cos ((k : ℝ) * (2 * Real.pi / ε) * s₁) = 0 := by
  set ω := (k : ℝ) * (2 * Real.pi / ε)
  have hω : ω ≠ 0 := by simp only [ω]; positivity
  have hinner : ∀ s₁ : ℝ,
      (∫ _s₂ in (0 : ℝ)..s₁, Real.cos (ω * s₁)) = s₁ * Real.cos (ω * s₁) := by
    intro s₁
    simp [smul_eq_mul]
  simp_rw [hinner]
  have hderiv : ∀ s₁ ∈ uIcc 0 ε,
      HasDerivAt (fun u ↦ u * Real.sin (ω * u) / ω + Real.cos (ω * u) / ω ^ 2)
        (s₁ * Real.cos (ω * s₁)) s₁ := by
    intro s₁ _
    have h1 : HasDerivAt (fun u ↦ ω * u) ω s₁ := by
      simpa using (hasDerivAt_id s₁).const_mul ω
    have hd1 :=
      ((hasDerivAt_id s₁).fun_mul ((Real.hasDerivAt_sin (ω * s₁)).comp s₁ h1)).div_const ω
    have hd2 := ((Real.hasDerivAt_cos (ω * s₁)).comp s₁ h1).div_const (ω ^ 2)
    have htrig : (1 * Real.sin (ω * s₁) + s₁ * (Real.cos (ω * s₁) * ω)) / ω +
        -Real.sin (ω * s₁) * ω / ω ^ 2 = s₁ * Real.cos (ω * s₁) := by
      field_simp [hω]
      ring
    have hd := hd1.fun_add hd2
    dsimp only [Function.comp_apply, id_eq] at hd
    rwa [htrig] at hd
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hωε : ω * ε = (k : ℝ) * 2 * Real.pi := by
    simp only [ω]
    field_simp [hε.ne']
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div]
  rw [hωε, cos_nat_two_pi, sin_nat_two_pi]
  ring

end Papers.arxiv_2503_18006
