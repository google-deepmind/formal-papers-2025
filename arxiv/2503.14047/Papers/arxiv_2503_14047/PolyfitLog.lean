module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basheer Joudeh, Boris Škorić, "Numerical
   evaluation of Gaussian mixture entropy", arXiv:2503.14047 (v2),
   https://arxiv.org/abs/2503.14047. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2503_14047.Polyfit
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polyfit for `-s ln s`, Lemma 3, Corollary 2, and Shifted Hilbert Reduction

This module formalizes Section 2.3.2 (Lemma 3 and Corollary 2) and Appendix E of Basheer Joudeh
and Boris Škorić, *Numerical evaluation of Gaussian mixture entropy* (`arXiv:2503.14047v2`):
* **Polyfit for `f(s) = -s ln s` with weight `w(s) = s ^ r` (Section 2.3.2, Lemma 3)**:
  `slogsFun`, `slogsGramMatrix`, and `slogsMomentVec`, complete piecewise evaluations on `[a, b]`
  for all `0 < a ≤ b` and all `r : ℝ` (including the logarithmic pole cases), evaluations and
  integrability on `[0, b]` for all `r > -3`, positive-definiteness, global optimality, and
  right-hand limits as `a → 0⁺`.
* **Shifted Hilbert reduction (Section 2.3.2 Corollary 2, Appendix E)**: `tildeMatrix`,
  `tildeVec`, `tildeCoeff`, `polyfitScaleTransform`, and `polyfitIntervalCoeff`, bridged to
  `Matrix.shiftedHilbertMatrix` and `Matrix.hilbertMatrix`, together with global optimality of
  `polyfitIntervalCoeff b r C` on `(0, b]` for all `b > 0` and `r > -3`.
-/

public section

namespace Papers.arxiv_2503_14047

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Lemma 3: Polyfit for `f(s) = -s ln s` with Weight `w(s) = s ^ r` -/

/-- The entropy integrand function `f(s) = -s ln s` (Section 2.3.2, Lemma 3, line 348). -/
noncomputable def slogsFun (s : ℝ) : ℝ := -s * Real.log s

/-- Definitional expansion of `slogsFun`. -/
theorem slogsFun_def (s : ℝ) : slogsFun s = -s * Real.log s := by rfl

@[simp, grind =] theorem slogsFun_apply (s : ℝ) : slogsFun s = -s * Real.log s := by rfl
theorem slogsFun_zero : slogsFun 0 = 0 := by simp
theorem slogsFun_one : slogsFun 1 = 0 := by simp

/-- Continuity of `slogsFun`. -/
theorem continuous_slogsFun : Continuous slogsFun := by
  have h : slogsFun = fun s ↦ -(s * Real.log s) := by ext s; simp [slogsFun, neg_mul]
  exact h ▸ Real.continuous_mul_log.neg

/-- Closed-form Gram matrix `(M_I)_{ij}` for `w(s) = s ^ r` on `[a, b]` (Lemma 3, Eq. (22)). -/
noncomputable def slogsGramMatrix (a b r : ℝ) (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i j ↦
    let p : ℝ := (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1
    (b ^ p - a ^ p) / p

/-- Definitional expansion of `slogsGramMatrix`. -/
theorem slogsGramMatrix_def (a b r : ℝ) (C : ℕ) :
    slogsGramMatrix a b r C =
      Matrix.of fun i j : Fin C ↦
        let p : ℝ := (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1
        (b ^ p - a ^ p) / p := by rfl

@[simp, grind =] theorem slogsGramMatrix_apply (a b r : ℝ) (C : ℕ) (i j : Fin C) :
    slogsGramMatrix a b r C i j =
      (b ^ ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1) -
        a ^ ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1)) /
      ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1) := by rfl

@[simp, grind =] theorem slogsGramMatrix_transpose (a b r : ℝ) (C : ℕ) :
    (slogsGramMatrix a b r C)ᵀ = slogsGramMatrix a b r C := by
  ext i j; simp only [Matrix.transpose_apply, slogsGramMatrix_apply]; congr 1 <;> ring_nf

/-- Closed-form moment vector `(z_I)_i` for `f(s) = -s ln s` and `w(s) = s ^ r` on `[a, b]`
(Lemma 3, Eq. (22)). -/
noncomputable def slogsMomentVec (a b r : ℝ) (C : ℕ) (i : Fin C) : ℝ :=
  let q : ℝ := (((i : ℕ) : ℝ) + 1) + r + 2
  (b ^ q * (1 - q * Real.log b) - a ^ q * (1 - q * Real.log a)) / q ^ 2

/-- Definitional expansion of `slogsMomentVec`. -/
theorem slogsMomentVec_def (a b r : ℝ) (C : ℕ) :
    slogsMomentVec a b r C =
      fun i : Fin C ↦
        let q : ℝ := (((i : ℕ) : ℝ) + 1) + r + 2
        (b ^ q * (1 - q * Real.log b) - a ^ q * (1 - q * Real.log a)) / q ^ 2 := by rfl

@[simp, grind =] theorem slogsMomentVec_apply (a b r : ℝ) (C : ℕ) (i : Fin C) :
    slogsMomentVec a b r C i =
      (b ^ ((((i : ℕ) : ℝ) + 1) + r + 2) * (1 - ((((i : ℕ) : ℝ) + 1) + r + 2) * Real.log b) -
        a ^ ((((i : ℕ) : ℝ) + 1) + r + 2) * (1 - ((((i : ℕ) : ℝ) + 1) + r + 2) * Real.log a)) /
      ((((i : ℕ) : ℝ) + 1) + r + 2) ^ 2 := by rfl

private theorem slogs_gram_exp_pos {C : ℕ} {r : ℝ} (hr : -3 < r) (i j : Fin C) :
    0 < (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1 := by
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  linarith

private theorem slogs_moment_exp_pos {C : ℕ} {r : ℝ} (hr : -3 < r) (i : Fin C) :
    0 < (((i : ℕ) : ℝ) + 1) + r + 2 := by
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

/-- On `(0, b]` (`a = 0`) with `r > -3`, `(slogsGramMatrix 0 b r C)_{ij} = b^p / p` (Eq. (22)). -/
theorem slogsGramMatrix_zero_apply {C : ℕ} (b : ℝ) {r : ℝ} (hr : -3 < r)
    (i j : Fin C) :
    slogsGramMatrix 0 b r C i j =
      b ^ ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1) /
        ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1) := by
  rw [slogsGramMatrix_apply, Real.zero_rpow (slogs_gram_exp_pos hr i j).ne', sub_zero]

/-- On `(0, b]` (`a = 0`) with `r > -3`, `(slogsMomentVec 0 b r C)_i = b^q (1 - q ln b) / q^2`
(Eq. (22)). -/
theorem slogsMomentVec_zero_apply {C : ℕ} (b : ℝ) {r : ℝ} (hr : -3 < r)
    (i : Fin C) :
    slogsMomentVec 0 b r C i =
      b ^ ((((i : ℕ) : ℝ) + 1) + r + 2) *
        (1 - ((((i : ℕ) : ℝ) + 1) + r + 2) * Real.log b) /
        ((((i : ℕ) : ℝ) + 1) + r + 2) ^ 2 := by
  rw [slogsMomentVec_apply, Real.zero_rpow (slogs_moment_exp_pos hr i).ne', zero_mul, sub_zero]

private theorem hasDerivAt_slogsAntideriv {q s : ℝ} (hq : q ≠ 0) (hs : 0 < s) :
    HasDerivAt (fun x ↦ x ^ q * (1 - q * Real.log x) / q ^ 2)
      (-(s ^ (q - 1) * Real.log s)) s := by
  have h1 : HasDerivAt (fun x ↦ x ^ q) (q * s ^ (q - 1)) s := by
    simpa using Real.hasDerivAt_rpow_const (p := q) (Or.inl hs.ne')
  have h2 : HasDerivAt (fun x ↦ 1 - q * Real.log x) (-(q * s⁻¹)) s := by
    simpa using ((Real.hasDerivAt_log hs.ne').const_mul q).const_sub 1
  refine ((h1.mul h2).div_const (q ^ 2)).congr_deriv ?_
  have hrpow : s ^ q * s⁻¹ = s ^ (q - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; ring_nf
  calc
    (q * s ^ (q - 1) * (1 - q * Real.log s) + s ^ q * -(q * s⁻¹)) / q ^ 2
        = (q * s ^ (q - 1) * (1 - q * Real.log s) - q * (s ^ q * s⁻¹)) / q ^ 2 := by ring
    _ = (q * s ^ (q - 1) * (1 - q * Real.log s) - q * s ^ (q - 1)) / q ^ 2 := by rw [hrpow]
    _ = (-(s ^ (q - 1) * Real.log s)) * q ^ 2 / q ^ 2 := by ring
    _ = -(s ^ (q - 1) * Real.log s) := mul_div_cancel_right₀ _ (pow_ne_zero 2 hq)

private theorem slogsIntegrand_eq_neg_rpow_mul_log {C : ℕ} (r : ℝ) (i : Fin C)
    {s : ℝ} (hs : 0 < s) :
    s ^ r * slogsFun s * s ^ ((i : ℕ) + 1) =
      -(s ^ (((((i : ℕ) : ℝ) + 1) + r + 2) - 1) * Real.log s) := by
  rw [slogsFun_apply, ← Real.rpow_natCast s ((i : ℕ) + 1)]
  have h1 : s ^ r * (-s * Real.log s) * s ^ (((i : ℕ) + 1 : ℕ) : ℝ) =
      -(s ^ r * s ^ (1 : ℝ) * s ^ (((i : ℕ) + 1 : ℕ) : ℝ) * Real.log s) := by
    rw [Real.rpow_one]; ring
  rw [h1, ← Real.rpow_add hs, ← Real.rpow_add hs]; push_cast; ring_nf

private theorem continuousOn_slogsAntideriv_Ici {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun s : ℝ ↦ s ^ q * (1 - q * Real.log s) / q ^ 2) (Set.Ici 0) := by
  have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ q) (Set.Ici 0) :=
    ContinuousOn.rpow continuousOn_id continuousOn_const fun _ _ ↦ Or.inr hq
  have hlog : ContinuousOn (fun s : ℝ ↦ s ^ q * Real.log (s ^ q)) (Set.Ici 0) :=
    Real.continuous_mul_log.comp_continuousOn hrpow
  have hcongr : Set.EqOn (fun s : ℝ ↦ (s ^ q - s ^ q * Real.log (s ^ q)) / q ^ 2)
      (fun s : ℝ ↦ s ^ q * (1 - q * Real.log s) / q ^ 2) (Set.Ici 0) := fun s hs ↦ by
    dsimp only; rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
    · simp [Real.zero_rpow hq.ne']
    · rw [Real.log_rpow hs_pos]; ring
  exact ((hrpow.sub hlog).div_const (q ^ 2)).congr hcongr.symm

/-- **Lemma 3 Gram matrix logarithmic pole case on `[a, b]` (`0 < a ≤ b`)**: when
`((i : ℕ) + 1) + ((j : ℕ) + 1) + r + 1 = 0`, `(M_I)_{ij} = ln(b / a)`. -/
theorem polyfitGramMatrix_rpow_apply_of_exp_eq_zero {C : ℕ} {a b r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {i j : Fin C}
    (hexp : (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1 = 0) :
    polyfitGramMatrix a b (fun s ↦ s ^ r) C i j = Real.log (b / a) := by
  rw [polyfitGramMatrix_apply]
  let m : ℕ := ((i : ℕ) + 1) + ((j : ℕ) + 1)
  have hcongr : ∫ s in a..b, s ^ r * s ^ m = ∫ s in a..b, s⁻¹ :=
    intervalIntegral.integral_congr_Ioo_of_le hab fun s hs ↦ by
      have hs0 : 0 < s := lt_trans ha hs.1
      rw [← Real.rpow_natCast s m, ← Real.rpow_add hs0]
      have hsum : r + (m : ℝ) = -1 := by dsimp [m]; push_cast; linarith
      rw [hsum, Real.rpow_neg_one]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; exact fun hmem ↦ by linarith [hmem.1]
  rw [hcongr, integral_inv h0]

/-- **Lemma 3 moment vector logarithmic pole case on `[a, b]` (`0 < a ≤ b`)**: when
`((i : ℕ) + 1) + r + 2 = 0`, `(z_I)_i = -((ln b)^2 - (ln a)^2) / 2`. -/
theorem polyfitMomentVec_slogs_apply_of_exp_eq_zero {C : ℕ} {a b r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {i : Fin C}
    (hexp : (((i : ℕ) : ℝ) + 1) + r + 2 = 0) :
    polyfitMomentVec a b (fun s ↦ s ^ r) slogsFun C i =
      -((Real.log b) ^ 2 - (Real.log a) ^ 2) / 2 := by
  rw [polyfitMomentVec_apply]
  have hcongr : ∫ s in a..b, s ^ r * slogsFun s * s ^ ((i : ℕ) + 1) =
      ∫ s in a..b, -(s⁻¹ * Real.log s) :=
    intervalIntegral.integral_congr_Ioo_of_le hab fun s hs ↦ by
      rw [slogsIntegrand_eq_neg_rpow_mul_log r i (lt_trans ha hs.1), hexp, zero_sub,
        Real.rpow_neg_one]
  have hcont : ContinuousOn (fun s : ℝ ↦ -(s⁻¹ * Real.log s)) (Set.Icc a b) :=
    ContinuousOn.neg (((continuousOn_id (s := Set.Icc a b)).inv₀ fun s hs ↦
      (lt_of_lt_of_le ha hs.1).ne').mul
      (ContinuousOn.log continuousOn_id fun s hs ↦ (lt_of_lt_of_le ha hs.1).ne'))
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ -(Real.log x) ^ 2 / 2) (-(s⁻¹ * Real.log s)) s := by
    rw [Set.uIcc_of_le hab]
    intro s hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le ha hs.1).ne'
    have hlog2 := (Real.hasDerivAt_log hs0).pow 2
    refine ((hlog2.neg).div_const 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]; ring
  rw [hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
  ring

/-- **Complete Lemma 3 Gram matrix formula on `[a, b]` (`0 < a ≤ b`, all `r : ℝ`)**. -/
theorem polyfitGramMatrix_rpow_apply_of_pos {C : ℕ} {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (i j : Fin C) :
    polyfitGramMatrix a b (fun s ↦ s ^ r) C i j =
      if (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1 = 0 then Real.log (b / a)
      else slogsGramMatrix a b r C i j := by
  split_ifs with hexp
  · exact polyfitGramMatrix_rpow_apply_of_exp_eq_zero ha hab hexp
  · rw [polyfitGramMatrix_apply, slogsGramMatrix_apply]
    let m : ℕ := ((i : ℕ) + 1) + ((j : ℕ) + 1)
    let p : ℝ := (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r
    have hcongr : ∫ s in a..b, s ^ r * s ^ m = ∫ s in a..b, s ^ p :=
      intervalIntegral.integral_congr_Ioo_of_le hab fun s hs ↦ by
        rw [← Real.rpow_natCast s m, ← Real.rpow_add (lt_trans ha hs.1)]
        dsimp [m, p]; push_cast; ring_nf
    have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]; exact fun hmem ↦ by linarith [hmem.1]
    have hp_ne : p ≠ -1 := fun hp ↦ hexp (by dsimp [p] at hp; linarith)
    rw [hcongr, integral_rpow (Or.inr ⟨hp_ne, h0⟩)]

/-- **Complete Lemma 3 moment vector formula on `[a, b]` (`0 < a ≤ b`, all `r : ℝ`)**. -/
theorem polyfitMomentVec_slogs_apply_of_pos {C : ℕ} {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (i : Fin C) :
    polyfitMomentVec a b (fun s ↦ s ^ r) slogsFun C i =
      if (((i : ℕ) : ℝ) + 1) + r + 2 = 0 then -((Real.log b) ^ 2 - (Real.log a) ^ 2) / 2
      else slogsMomentVec a b r C i := by
  split_ifs with hexp
  · exact polyfitMomentVec_slogs_apply_of_exp_eq_zero ha hab hexp
  · rw [polyfitMomentVec_apply, slogsMomentVec_apply]
    let q : ℝ := (((i : ℕ) : ℝ) + 1) + r + 2
    have hcongr : ∫ s in a..b, s ^ r * slogsFun s * s ^ ((i : ℕ) + 1) =
        ∫ s in a..b, -(s ^ (q - 1) * Real.log s) :=
      intervalIntegral.integral_congr_Ioo_of_le hab fun s hs ↦
        slogsIntegrand_eq_neg_rpow_mul_log r i (lt_trans ha hs.1)
    have hcont : ContinuousOn (fun s : ℝ ↦ -(s ^ (q - 1) * Real.log s)) (Set.Icc a b) :=
      ContinuousOn.neg (ContinuousOn.mul
        (ContinuousOn.rpow continuousOn_id continuousOn_const fun s hs ↦
          Or.inl (lt_of_lt_of_le ha hs.1).ne')
        (ContinuousOn.log continuousOn_id fun s hs ↦ (lt_of_lt_of_le ha hs.1).ne'))
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun x ↦ x ^ q * (1 - q * Real.log x) / q ^ 2)
          (-(s ^ (q - 1) * Real.log s)) s := by
      rw [Set.uIcc_of_le hab]
      exact fun s hs ↦ hasDerivAt_slogsAntideriv hexp (lt_of_lt_of_le ha hs.1)
    rw [hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab),
      sub_div]

/-- **Lemma 3 Gram matrix evaluation on `[a, b]` (`\label{slogslemma}`, Eq. (22))**. -/
theorem polyfitGramMatrix_rpow_eq_slogsGramMatrix {C : ℕ} {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : ∀ i j : Fin C, (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1 ≠ 0) :
    polyfitGramMatrix a b (fun s ↦ s ^ r) C = slogsGramMatrix a b r C := by
  ext i j
  rw [polyfitGramMatrix_rpow_apply_of_pos ha hab i j,
    ite_eq_right_iff.mpr fun h ↦ absurd h (hr i j)]

/-- **Lemma 3 moment vector evaluation on `[a, b]` (`\label{slogslemma}`, Eq. (22))**. -/
theorem polyfitMomentVec_slogs_eq_slogsMomentVec {C : ℕ} {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : ∀ i : Fin C, (((i : ℕ) : ℝ) + 1) + r + 2 ≠ 0) :
    polyfitMomentVec a b (fun s ↦ s ^ r) slogsFun C = slogsMomentVec a b r C := by
  ext i
  rw [polyfitMomentVec_slogs_apply_of_pos ha hab i,
    ite_eq_right_iff.mpr fun h ↦ absurd h (hr i)]

/-- Positive-definiteness of `polyfitGramMatrix a b (fun s ↦ s ^ r) C` for all `0 < a < b` and
all `r : ℝ`. -/
theorem posDef_polyfitGramMatrix_rpow_of_pos {C : ℕ} {a b r : ℝ} (ha : 0 < a) (hab : a < b) :
    (polyfitGramMatrix a b (fun s ↦ s ^ r) C).PosDef := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ r) (Set.Icc a b) :=
    ContinuousOn.rpow continuousOn_id continuousOn_const fun s hs ↦
      Or.inl (lt_of_lt_of_le ha hs.1).ne'
  exact posDef_polyfitGramMatrix hab (hw_gram_of_continuousOn hab.le hcont)
    (hcont.mono Set.Ioo_subset_Icc_self) fun s hs ↦ Real.rpow_pos_of_pos (lt_trans ha hs.1) r

/-- **Lemma 3 global optimality and uniqueness on `[a, b]`** for all `0 < a < b` and all `r : ℝ`. -/
theorem isMin_polyfitError_slogs_iff_of_pos {C : ℕ} {a b r : ℝ} (ha : 0 < a) (hab : a < b)
    (d : Fin C → ℝ) :
    (∀ d' : Fin C → ℝ,
      polyfitError a b (fun s ↦ s ^ r) slogsFun d ≤
        polyfitError a b (fun s ↦ s ^ r) slogsFun d') ↔
      d = (polyfitGramMatrix a b (fun s ↦ s ^ r) C)⁻¹ *ᵥ
        polyfitMomentVec a b (fun s ↦ s ^ r) slogsFun C := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ r) (Set.Icc a b) :=
    ContinuousOn.rpow continuousOn_id continuousOn_const fun s hs ↦
      Or.inl (lt_of_lt_of_le ha hs.1).ne'
  exact isMin_polyfitError_iff_eq_inv_mulVec hab (hw_gram_of_continuousOn hab.le hcont)
    (hwf_of_continuousOn hab.le hcont continuous_slogsFun.continuousOn)
    (hwf2_of_continuousOn hab.le hcont continuous_slogsFun.continuousOn)
    (posDef_polyfitGramMatrix_rpow_of_pos ha hab) d

/-! ### 2. Integrability, Evaluation, and Right-Hand Limits on `[0, b]` (`r > -3`) -/

/-- Interval integrability of the Gram integrand `s ^ r * s ^ ((i+1)+(j+1))` on `[0, b]` for
`0 ≤ b` and `r > -3`. -/
theorem intervalIntegrable_rpow_mul_pow_zero {C : ℕ} {b r : ℝ} (hb : 0 ≤ b) (hr : -3 < r)
    (i j : Fin C) :
    IntervalIntegrable (fun s ↦ s ^ r * s ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) volume 0 b := by
  let m : ℕ := ((i : ℕ) + 1) + ((j : ℕ) + 1)
  let p : ℝ := (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r
  have hp_gt : -1 < p := by have hpos := slogs_gram_exp_pos hr i j; dsimp [p]; linarith
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ p) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' hp_gt
  refine hint.congr fun s hs ↦ ?_
  rw [Set.uIoc_of_le hb] at hs
  rw [← Real.rpow_natCast s m, ← Real.rpow_add hs.1]; dsimp [m, p]; push_cast; ring_nf

/-- Interval integrability of the moment integrand `s ^ r * slogsFun s * s ^ (i+1)` on `[0, b]`
for `0 ≤ b` and `r > -3`. -/
theorem intervalIntegrable_rpow_mul_slogsFun_mul_pow_zero {C : ℕ} {b r : ℝ} (hb : 0 ≤ b)
    (hr : -3 < r) (i : Fin C) :
    IntervalIntegrable (fun s ↦ s ^ r * slogsFun s * s ^ ((i : ℕ) + 1)) volume 0 b := by
  let q : ℝ := (((i : ℕ) : ℝ) + 1) + r + 2
  have hq : 0 < q := slogs_moment_exp_pos hr i
  let F : ℝ → ℝ := fun x ↦ x ^ q * (1 - q * Real.log x) / q ^ 2
  let g : ℝ → ℝ := fun s ↦ s ^ r * slogsFun s * s ^ ((i : ℕ) + 1)
  have hF_cont : ∀ c : ℝ, 0 ≤ c → ContinuousOn F (Set.Icc 0 c) := fun c _ ↦
    (continuousOn_slogsAntideriv_Ici hq).mono fun x hx ↦ hx.1
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt F (g x) x := fun x hx ↦ by
    dsimp only [g]; rw [slogsIntegrand_eq_neg_rpow_mul_log r i hx]
    exact hasDerivAt_slogsAntideriv hq.ne' hx
  have hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g x := fun x hx ↦ by
    dsimp [g, slogsFun]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le r) (by nlinarith [hx.1]))
      (pow_nonneg hx.1.le _)
  have hint_le_one : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → IntervalIntegrable g volume 0 c := fun c hc0 hc1 ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc0).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg (hF_cont c hc0)
        (fun x hx ↦ hderiv x hx.1) (fun x hx ↦ hnonneg x ⟨hx.1, lt_of_lt_of_le hx.2 hc1⟩))
  rcases le_or_gt b 1 with hb1 | hb1
  · exact hint_le_one b hb hb1
  · have hcont1b : ContinuousOn g (Set.Icc 1 b) :=
      ContinuousOn.mul (ContinuousOn.mul
        (ContinuousOn.rpow continuousOn_id continuousOn_const fun s hs ↦
          Or.inl (lt_of_lt_of_le zero_lt_one hs.1).ne')
        continuous_slogsFun.continuousOn) (continuousOn_pow _)
    exact (hint_le_one 1 zero_le_one le_rfl).trans (hcont1b.intervalIntegrable_of_Icc hb1.le)

/-- Interval integrability of `s ^ r * (slogsFun s) ^ 2` on `[0, b]` for `0 ≤ b` and `r > -3`. -/
theorem intervalIntegrable_rpow_mul_slogsFun_sq_zero {b r : ℝ} (hb : 0 ≤ b) (hr : -3 < r) :
    IntervalIntegrable (fun s ↦ s ^ r * (slogsFun s) ^ 2) volume 0 b := by
  let q : ℝ := r + 3
  have hq : 0 < q := by dsimp [q]; linarith
  have hq2 : 0 < q / 2 := half_pos hq
  let F : ℝ → ℝ := fun x ↦ x ^ q * (q ^ 2 * (Real.log x) ^ 2 - 2 * q * Real.log x + 2) / q ^ 3
  let g : ℝ → ℝ := fun s ↦ s ^ r * (slogsFun s) ^ 2
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ q) (Set.Ici 0) :=
      ContinuousOn.rpow continuousOn_id continuousOn_const fun _ _ ↦ Or.inr hq
    have hrpow2 : ContinuousOn (fun s : ℝ ↦ s ^ (q / 2)) (Set.Ici 0) :=
      ContinuousOn.rpow continuousOn_id continuousOn_const fun _ _ ↦ Or.inr hq2
    have hlog1 : ContinuousOn (fun s : ℝ ↦ s ^ q * Real.log (s ^ q)) (Set.Ici 0) :=
      Real.continuous_mul_log.comp_continuousOn hrpow
    have hlog2 : ContinuousOn (fun s : ℝ ↦ (s ^ (q / 2) * Real.log (s ^ (q / 2))) ^ 2)
        (Set.Ici 0) := (Real.continuous_mul_log.comp_continuousOn hrpow2).pow 2
    have haux : ContinuousOn
        (fun s : ℝ ↦ (4 * (s ^ (q / 2) * Real.log (s ^ (q / 2))) ^ 2 -
          2 * (s ^ q * Real.log (s ^ q)) + 2 * s ^ q) / q ^ 3) (Set.Ici 0) :=
      (((continuousOn_const.mul hlog2).sub (continuousOn_const.mul hlog1)).add
        (continuousOn_const.mul hrpow)).div_const (q ^ 3)
    refine haux.congr fun s hs ↦ ?_
    dsimp only [F]
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
    · simp [Real.zero_rpow hq.ne', Real.zero_rpow hq2.ne']
    · have hsq : (s ^ (q / 2)) ^ 2 = s ^ q := by
        rw [sq, ← Real.rpow_add hs_pos, add_halves]
      rw [Real.log_rpow hs_pos, Real.log_rpow hs_pos]
      have h1 : 4 * (s ^ (q / 2) * (q / 2 * Real.log s)) ^ 2 =
          (s ^ (q / 2)) ^ 2 * q ^ 2 * (Real.log s) ^ 2 := by ring
      rw [h1, hsq]; ring
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt F (g s) s := fun s hs ↦ by
    have hpow : HasDerivAt (fun x ↦ x ^ q) (q * s ^ (q - 1)) s := by
      simpa using Real.hasDerivAt_rpow_const (p := q) (Or.inl hs.ne')
    have hlog : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs.ne'
    have hlog2 := hlog.pow 2
    have hpoly : HasDerivAt (fun x ↦ q ^ 2 * (Real.log x) ^ 2 - 2 * q * Real.log x + 2)
        (q ^ 2 * (2 * (Real.log s) ^ (2 - 1) * s⁻¹) - 2 * q * s⁻¹) s :=
      ((hlog2.const_mul (q ^ 2)).sub (hlog.const_mul (2 * q))).add_const 2
    refine ((hpow.mul hpoly).div_const (q ^ 3)).congr_deriv ?_
    have hrpow : s ^ q * s⁻¹ = s ^ (q - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; ring_nf
    have hg : g s = s ^ (q - 1) * (Real.log s) ^ 2 := by
      dsimp only [g]; rw [slogsFun_apply]
      have hsq : s ^ r * (-s * Real.log s) ^ 2 = (s ^ r * s ^ (2 : ℝ)) * (Real.log s) ^ 2 := by
        rw [Real.rpow_two]; ring
      rw [hsq, ← Real.rpow_add hs]; congr 2; dsimp [q]; ring
    rw [hg]; simp only [Nat.add_one_sub_one, pow_one]
    calc
      (q * s ^ (q - 1) * (q ^ 2 * (Real.log s) ^ 2 - 2 * q * Real.log s + 2) +
          s ^ q * (q ^ 2 * (2 * Real.log s * s⁻¹) - 2 * q * s⁻¹)) / q ^ 3
          = (q * s ^ (q - 1) * (q ^ 2 * (Real.log s) ^ 2 - 2 * q * Real.log s + 2) +
              (s ^ q * s⁻¹) * (2 * q ^ 2 * Real.log s - 2 * q)) / q ^ 3 := by ring
      _ = (q * s ^ (q - 1) * (q ^ 2 * (Real.log s) ^ 2 - 2 * q * Real.log s + 2) +
              s ^ (q - 1) * (2 * q ^ 2 * Real.log s - 2 * q)) / q ^ 3 := by rw [hrpow]
      _ = (s ^ (q - 1) * (Real.log s) ^ 2) * q ^ 3 / q ^ 3 := by ring
      _ = s ^ (q - 1) * (Real.log s) ^ 2 := mul_div_cancel_right₀ _ (pow_ne_zero 3 hq.ne')
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg (hF_cont.mono fun x hx ↦ hx.1)
      (fun x hx ↦ hderiv x hx.1)
      (fun x hx ↦ mul_nonneg (Real.rpow_nonneg hx.1.le r) (sq_nonneg _)))

/-- **Lemma 3 Gram matrix evaluation on `[0, b]` (`\label{slogslemma}`, Eq. (22) at `a = 0`)**. -/
theorem polyfitGramMatrix_zero_rpow_eq_slogsGramMatrix {C : ℕ} {b r : ℝ}
    (hb : 0 ≤ b) (hr : -3 < r) :
    polyfitGramMatrix 0 b (fun s ↦ s ^ r) C = slogsGramMatrix 0 b r C := by
  ext i j; rw [polyfitGramMatrix_apply, slogsGramMatrix_apply]
  let m : ℕ := ((i : ℕ) + 1) + ((j : ℕ) + 1)
  let p : ℝ := (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r
  have hcongr : ∫ s in (0 : ℝ)..b, s ^ r * s ^ m = ∫ s in (0 : ℝ)..b, s ^ p :=
    intervalIntegral.integral_congr_Ioo_of_le hb fun s hs ↦ by
      rw [← Real.rpow_natCast s m, ← Real.rpow_add hs.1]; dsimp [m, p]; push_cast; ring_nf
  have hp_gt : -1 < p := by have hpos := slogs_gram_exp_pos hr i j; dsimp [p]; linarith
  rw [hcongr, integral_rpow (Or.inl hp_gt)]

/-- **Lemma 3 moment vector evaluation on `[0, b]` (`\label{slogslemma}`, Eq. (22))**. -/
theorem polyfitMomentVec_zero_slogs_eq_slogsMomentVec {C : ℕ} {b r : ℝ}
    (hb : 0 ≤ b) (hr : -3 < r) :
    polyfitMomentVec 0 b (fun s ↦ s ^ r) slogsFun C = slogsMomentVec 0 b r C := by
  ext i
  let q : ℝ := (((i : ℕ) : ℝ) + 1) + r + 2
  have hq : 0 < q := slogs_moment_exp_pos hr i
  let F : ℝ → ℝ := fun x ↦ x ^ q * (1 - q * Real.log x) / q ^ 2
  let g : ℝ → ℝ := fun s ↦ s ^ r * slogsFun s * s ^ ((i : ℕ) + 1)
  have hF_cont : ∀ c : ℝ, 0 ≤ c → ContinuousOn F (Set.Icc 0 c) := fun c _ ↦
    (continuousOn_slogsAntideriv_Ici hq).mono fun x hx ↦ hx.1
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt F (g x) x := fun x hx ↦ by
    dsimp only [g]; rw [slogsIntegrand_eq_neg_rpow_mul_log r i hx]
    exact hasDerivAt_slogsAntideriv hq.ne' hx
  have hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g x := fun x hx ↦ by
    dsimp [g, slogsFun]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le r) (by nlinarith [hx.1]))
      (pow_nonneg hx.1.le _)
  have hle_one : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∫ s in (0 : ℝ)..c, g s = F c - F 0 := fun c hc0 hc1 ↦
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hc0 (hF_cont c hc0)
      (fun x hx ↦ hderiv x hx.1) (fun x hx ↦ hnonneg x ⟨hx.1, lt_of_lt_of_le hx.2 hc1⟩)
  rw [polyfitMomentVec_apply, slogsMomentVec_apply, sub_div]
  rcases le_or_gt b 1 with hb1 | hb1
  · exact hle_one b hb hb1
  · have hint01 : IntervalIntegrable g volume 0 1 :=
      intervalIntegrable_rpow_mul_slogsFun_mul_pow_zero zero_le_one hr i
    have hcont1b : ContinuousOn g (Set.Icc 1 b) :=
      ContinuousOn.mul (ContinuousOn.mul
        (ContinuousOn.rpow continuousOn_id continuousOn_const fun s hs ↦
          Or.inl (lt_of_lt_of_le zero_lt_one hs.1).ne')
        continuous_slogsFun.continuousOn) (continuousOn_pow _)
    have hint1b : IntervalIntegrable g volume 1 b := hcont1b.intervalIntegrable_of_Icc hb1.le
    have h1b : ∫ s in (1 : ℝ)..b, g s = F b - F 1 := by
      have hm := congrFun (polyfitMomentVec_slogs_eq_slogsMomentVec (C := C) zero_lt_one hb1.le
        (fun j ↦ (slogs_moment_exp_pos hr j).ne')) i
      simpa only [polyfitMomentVec_apply, slogsMomentVec_apply, F, g, q, sub_div] using hm
    rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint1b,
      hle_one 1 zero_le_one le_rfl, h1b]; ring

/-- Right-hand limit `lim_{a → 0⁺} slogsGramMatrix a b r C i j = slogsGramMatrix 0 b r C i j`. -/
theorem tendsto_slogsGramMatrix_nhdsGT_zero {C : ℕ} (b : ℝ) {r : ℝ} (hr : -3 < r) (i j : Fin C) :
    Tendsto (fun a ↦ slogsGramMatrix a b r C i j) (𝓝[>] 0) (𝓝 (slogsGramMatrix 0 b r C i j)) := by
  let p : ℝ := (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1
  have hcont : Continuous (fun a : ℝ ↦ (b ^ p - a ^ p) / p) :=
    (continuous_const.sub (Continuous.rpow continuous_id continuous_const fun _ ↦
      Or.inr (slogs_gram_exp_pos hr i j))).div_const p
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit `lim_{a → 0⁺} slogsMomentVec a b r C i = slogsMomentVec 0 b r C i`. -/
theorem tendsto_slogsMomentVec_nhdsGT_zero {C : ℕ} (b : ℝ) {r : ℝ} (hr : -3 < r) (i : Fin C) :
    Tendsto (fun a ↦ slogsMomentVec a b r C i) (𝓝[>] 0) (𝓝 (slogsMomentVec 0 b r C i)) := by
  let q : ℝ := (((i : ℕ) : ℝ) + 1) + r + 2
  have hF := continuousOn_slogsAntideriv_Ici (slogs_moment_exp_pos hr i)
  have hcont : ContinuousOn (fun a : ℝ ↦ slogsMomentVec a b r C i) (Set.Ici 0) := by
    have heq : (fun a : ℝ ↦ slogsMomentVec a b r C i) =
        fun a : ℝ ↦ b ^ q * (1 - q * Real.log b) / q ^ 2 -
          a ^ q * (1 - q * Real.log a) / q ^ 2 := by ext a; simp [slogsMomentVec_apply, q, sub_div]
    exact heq ▸ continuousOn_const.sub hF
  exact (hcont 0 (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self

/-- Positive-definiteness of `polyfitGramMatrix 0 b (fun s ↦ s ^ r) C` for all `0 < b` and
`r > -3`. -/
theorem posDef_polyfitGramMatrix_zero_rpow {C : ℕ} {b r : ℝ} (hb : 0 < b) (hr : -3 < r) :
    (polyfitGramMatrix 0 b (fun s ↦ s ^ r) C).PosDef :=
  posDef_polyfitGramMatrix hb (intervalIntegrable_rpow_mul_pow_zero hb.le hr)
    (ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hs ↦ Or.inl hs.1.ne')
    (fun _ hs ↦ Real.rpow_pos_of_pos hs.1 r)

/-- Positive-definiteness of `polyfitHessianMatrix 0 b (fun s ↦ s ^ r) C` for all `0 < b` and
`r > -3`. -/
theorem posDef_polyfitHessianMatrix_zero_rpow {C : ℕ} {b r : ℝ} (hb : 0 < b) (hr : -3 < r) :
    (polyfitHessianMatrix 0 b (fun s ↦ s ^ r) C).PosDef :=
  posDef_polyfitHessianMatrix hb (intervalIntegrable_rpow_mul_pow_zero hb.le hr)
    (ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hs ↦ Or.inl hs.1.ne')
    (fun _ hs ↦ Real.rpow_pos_of_pos hs.1 r)

/-! ### 3. Corollary 2, Shifted Hilbert Matrix Bridge, and Appendix E -/

/-- The `b`-independent matrix `\tilde{M}_{ij} = (i₁ + j₁ + r + 1)⁻¹` (Corollary 2, Eq. (25)). -/
noncomputable def tildeMatrix (r : ℝ) (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i j ↦ ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1)⁻¹

/-- Definitional expansion of `tildeMatrix`. -/
theorem tildeMatrix_def (r : ℝ) (C : ℕ) :
    tildeMatrix r C =
      Matrix.of fun i j : Fin C ↦ ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1)⁻¹ := by rfl

@[simp, grind =] theorem tildeMatrix_apply (r : ℝ) (C : ℕ) (i j : Fin C) :
    tildeMatrix r C i j = ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1)⁻¹ := by rfl

@[simp, grind =] theorem tildeMatrix_transpose (r : ℝ) (C : ℕ) :
    (tildeMatrix r C)ᵀ = tildeMatrix r C := by
  ext i j; simp only [Matrix.transpose_apply, tildeMatrix_apply]; congr 1; ring

/-- Bridge identifying `tildeMatrix r C` with `Matrix.shiftedHilbertMatrix ℝ (r + 3) C`. -/
theorem tildeMatrix_eq_shiftedHilbertMatrix (r : ℝ) (C : ℕ) :
    tildeMatrix r C = Matrix.shiftedHilbertMatrix ℝ (r + 3) C := by
  ext i j; simp only [tildeMatrix_apply, Matrix.shiftedHilbertMatrix_apply]; congr 1; ring

/-- At `r = -2`, `tildeMatrix (-2) C` is `Matrix.hilbertMatrix ℝ C` (Section 2.3.2, line 384). -/
theorem tildeMatrix_neg_two_eq_hilbertMatrix (C : ℕ) :
    tildeMatrix (-2) C = Matrix.hilbertMatrix ℝ C := by
  rw [tildeMatrix_eq_shiftedHilbertMatrix, Matrix.hilbertMatrix_eq_shiftedHilbertMatrix]
  congr 1; norm_num

/-- For `r > -3`, `(tildeMatrix r C).det ≠ 0`. -/
theorem det_tildeMatrix_ne_zero {r : ℝ} (hr : -3 < r) (C : ℕ) : (tildeMatrix r C).det ≠ 0 := by
  rw [tildeMatrix_eq_shiftedHilbertMatrix]
  refine Matrix.det_shiftedHilbertMatrix_ne_zero fun i j ↦ ?_
  have hpos := slogs_gram_exp_pos hr i j; linarith

/-- For `r > -3`, `tildeMatrix r C` is invertible (`IsUnit`). -/
theorem isUnit_tildeMatrix {r : ℝ} (hr : -3 < r) (C : ℕ) : IsUnit (tildeMatrix r C) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact det_tildeMatrix_ne_zero hr C

/-- The `b`-independent right-hand side vector `\tilde{z}_i = ((i₁ + r + 2)^2)⁻¹` (Eq. (25)). -/
noncomputable def tildeVec (r : ℝ) (C : ℕ) (i : Fin C) : ℝ :=
  (((((i : ℕ) : ℝ) + 1) + r + 2) ^ 2)⁻¹

/-- Definitional expansion of `tildeVec`. -/
theorem tildeVec_def (r : ℝ) (C : ℕ) :
    tildeVec r C = fun i : Fin C ↦ (((((i : ℕ) : ℝ) + 1) + r + 2) ^ 2)⁻¹ := by rfl

@[simp, grind =] theorem tildeVec_apply (r : ℝ) (C : ℕ) (i : Fin C) :
    tildeVec r C i = (((((i : ℕ) : ℝ) + 1) + r + 2) ^ 2)⁻¹ := by rfl

/-- The `b`-independent coefficient vector `\vec{\tilde{d}} = \tilde{M}⁻¹ \vec{\tilde{z}}`
(Corollary 2, Eq. (24)). -/
noncomputable def tildeCoeff (r : ℝ) (C : ℕ) : Fin C → ℝ := (tildeMatrix r C)⁻¹ *ᵥ tildeVec r C

/-- Definitional expansion of `tildeCoeff`. -/
theorem tildeCoeff_def (r : ℝ) (C : ℕ) :
    tildeCoeff r C = (tildeMatrix r C)⁻¹ *ᵥ tildeVec r C := by rfl

/-- For `r > -3`, `tildeCoeff r C` solves `\tilde{M} *ᵥ \tilde{d} = \tilde{z}`. -/
theorem tildeMatrix_mulVec_tildeCoeff {r : ℝ} (hr : -3 < r) (C : ℕ) :
    tildeMatrix r C *ᵥ tildeCoeff r C = tildeVec r C := by
  rw [tildeCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_tildeMatrix hr C)),
    Matrix.one_mulVec]

/-- The scale transformation mapping `\vec{\tilde{d}}` to `\vec{d}_{(0, b]}` (Eq. (23)). -/
noncomputable def polyfitScaleTransform {C : ℕ} (b : ℝ) (dTilde : Fin C → ℝ) (i : Fin C) : ℝ :=
  if (i : ℕ) = 0 then dTilde i - Real.log b else b ^ (-((i : ℕ) : ℝ)) * dTilde i

/-- Definitional expansion of `polyfitScaleTransform`. -/
theorem polyfitScaleTransform_def {C : ℕ} (b : ℝ) (dTilde : Fin C → ℝ) (i : Fin C) :
    polyfitScaleTransform b dTilde i =
      if (i : ℕ) = 0 then dTilde i - Real.log b else b ^ (-((i : ℕ) : ℝ)) * dTilde i := by rfl

@[simp, grind =] theorem polyfitScaleTransform_zero {C : ℕ} (b : ℝ) (dTilde : Fin (C + 1) → ℝ) :
    polyfitScaleTransform b dTilde 0 = dTilde 0 - Real.log b := by simp [polyfitScaleTransform]

theorem polyfitScaleTransform_of_ne_zero {C : ℕ} (b : ℝ) (dTilde : Fin C → ℝ) {i : Fin C}
    (hi : (i : ℕ) ≠ 0) :
    polyfitScaleTransform b dTilde i = b ^ (-((i : ℕ) : ℝ)) * dTilde i := by
  simp [polyfitScaleTransform, hi]

/-- The closed-form Polyfit coefficients `d_{(0, b]}` on `(0, b]` (Corollary 2, Eq. (23)–(25)). -/
noncomputable def polyfitIntervalCoeff (b r : ℝ) (C : ℕ) : Fin C → ℝ :=
  polyfitScaleTransform b (tildeCoeff r C)

/-- Definitional expansion of `polyfitIntervalCoeff`. -/
theorem polyfitIntervalCoeff_def (b r : ℝ) (C : ℕ) :
    polyfitIntervalCoeff b r C = polyfitScaleTransform b (tildeCoeff r C) := by rfl

@[simp, grind =] theorem polyfitIntervalCoeff_zero {C : ℕ} (b r : ℝ) :
    polyfitIntervalCoeff b r (C + 1) 0 = tildeCoeff r (C + 1) 0 - Real.log b := by
  simp [polyfitIntervalCoeff]

theorem polyfitIntervalCoeff_of_ne_zero {C : ℕ} (b r : ℝ) {i : Fin C} (hi : (i : ℕ) ≠ 0) :
    polyfitIntervalCoeff b r C i = b ^ (-((i : ℕ) : ℝ)) * tildeCoeff r C i := by
  simp [polyfitIntervalCoeff, polyfitScaleTransform_of_ne_zero _ _ hi]

/-- **Appendix E row-wise algebraic reduction** (Eq. (49), lines 728–735). -/
theorem slogsGramMatrix_zero_mulVec_polyfitScaleTransform_apply {C : ℕ} {b r : ℝ}
    (hb : 0 < b) (hr : -3 < r) (dTilde : Fin C → ℝ) (i : Fin C) :
    (slogsGramMatrix 0 b r C *ᵥ polyfitScaleTransform b dTilde) i =
      b ^ ((((i : ℕ) : ℝ) + 1) + r + 2) * (tildeMatrix r C *ᵥ dTilde) i -
        b ^ ((((i : ℕ) : ℝ) + 1) + r + 2) * Real.log b / ((((i : ℕ) : ℝ) + 1) + r + 2) := by
  let q : ℝ := (((i : ℕ) : ℝ) + 1) + r + 2
  let j₀ : Fin C := ⟨0, i.pos⟩
  have hterm : ∀ j : Fin C,
      slogsGramMatrix 0 b r C i j * polyfitScaleTransform b dTilde j =
        b ^ q * (tildeMatrix r C i j * dTilde j) -
          if j = j₀ then b ^ q * Real.log b / q else 0 := fun j ↦ by
    rw [slogsGramMatrix_zero_apply b hr i j, polyfitScaleTransform_def, tildeMatrix_apply]
    by_cases hj : (j : ℕ) = 0
    · have hj₀ : j = j₀ := Fin.ext hj
      have hexp : (((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1 = q := by
        dsimp [q]; rw [hj]; norm_num; ring
      rw [hexp]; simp only [hj₀, j₀, ↓reduceIte]; ring
    · have hj₀ : j ≠ j₀ := fun h ↦ hj (congrArg Fin.val h)
      simp only [hj, hj₀, ↓reduceIte, sub_zero]
      have hpow : b ^ ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1) *
          b ^ (-((j : ℕ) : ℝ)) = b ^ q := by
        rw [← Real.rpow_add hb]; congr 1; dsimp [q]; ring
      calc
        b ^ ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1) /
            ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1) *
            (b ^ (-((j : ℕ) : ℝ)) * dTilde j)
            = (b ^ ((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1) *
                b ^ (-((j : ℕ) : ℝ))) *
              (((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1)⁻¹ * dTilde j) := by ring
        _ = b ^ q *
            (((((i : ℕ) : ℝ) + 1) + (((j : ℕ) : ℝ) + 1) + r + 1)⁻¹ * dTilde j) := by rw [hpow]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [j₀, q]

/-- **Appendix E linear-system equivalence (`\label{Mtildecorrproofapp}`, Eq. (49))**. -/
theorem slogsGramMatrix_zero_mulVec_eq_iff_tildeMatrix_mulVec_eq {C : ℕ} {b r : ℝ}
    (hb : 0 < b) (hr : -3 < r) (dTilde : Fin C → ℝ) :
    slogsGramMatrix 0 b r C *ᵥ polyfitScaleTransform b dTilde = slogsMomentVec 0 b r C ↔
      tildeMatrix r C *ᵥ dTilde = tildeVec r C := by
  rw [funext_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  let q : ℝ := (((i : ℕ) : ℝ) + 1) + r + 2
  have hq : q ≠ 0 := (slogs_moment_exp_pos hr i).ne'
  have hbq : b ^ q ≠ 0 := (Real.rpow_pos_of_pos hb q).ne'
  rw [slogsGramMatrix_zero_mulVec_polyfitScaleTransform_apply hb hr dTilde i,
    slogsMomentVec_zero_apply b hr i, tildeVec_apply]
  have hrhs : b ^ q * (1 - q * Real.log b) / q ^ 2 =
      b ^ q * (q ^ 2)⁻¹ - b ^ q * Real.log b / q := by
    have h1 : b ^ q * (1 - q * Real.log b) / q ^ 2 =
        b ^ q * (q ^ 2)⁻¹ - (b ^ q * Real.log b) * q / (q * q) := by ring
    rw [h1, mul_div_mul_right _ _ hq]
  change b ^ q * (tildeMatrix r C *ᵥ dTilde) i - b ^ q * Real.log b / q =
      b ^ q * (1 - q * Real.log b) / q ^ 2 ↔
    (tildeMatrix r C *ᵥ dTilde) i = (q ^ 2)⁻¹
  rw [hrhs, sub_left_inj, mul_right_inj' hbq]

/-- For `0 < b` and `r > -3`, `(slogsGramMatrix 0 b r C).det ≠ 0`. -/
theorem det_slogsGramMatrix_zero_ne_zero {C : ℕ} {b r : ℝ} (hb : 0 < b) (hr : -3 < r) :
    (slogsGramMatrix 0 b r C).det ≠ 0 := by
  let u : Fin C → ℝ := fun i ↦ b ^ ((((i : ℕ) : ℝ) + 1) + r)
  let v : Fin C → ℝ := fun j ↦ b ^ ((((j : ℕ) : ℝ) + 1) + 1)
  have hmat : slogsGramMatrix 0 b r C =
      Matrix.of fun i j ↦ u i * (Matrix.of (fun i j ↦ v j * tildeMatrix r C i j) i j) := by
    ext i j
    simp only [slogsGramMatrix_zero_apply b hr i j, Matrix.of_apply, tildeMatrix_apply, u, v]
    rw [← mul_assoc, ← Real.rpow_add hb, div_eq_mul_inv]; congr 2; ring
  rw [hmat, Matrix.det_mul_column, Matrix.det_mul_row]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.rpow_pos_of_pos hb _).ne') ?_
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Real.rpow_pos_of_pos hb _).ne')
    (det_tildeMatrix_ne_zero hr C)

/-- For `0 < b` and `r > -3`, `slogsGramMatrix 0 b r C` is invertible (`IsUnit`). -/
theorem isUnit_slogsGramMatrix_zero {C : ℕ} {b r : ℝ} (hb : 0 < b) (hr : -3 < r) :
    IsUnit (slogsGramMatrix 0 b r C) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_slogsGramMatrix_zero_ne_zero hb hr

/-- **Corollary 2 normal-equation solution (`\label{Mtildecorr}`)**: for `0 < b` and `r > -3`,
`polyfitIntervalCoeff b r C` solves `slogsGramMatrix 0 b r C *ᵥ d = slogsMomentVec 0 b r C`. -/
theorem slogsGramMatrix_zero_mulVec_polyfitIntervalCoeff {C : ℕ} {b r : ℝ}
    (hb : 0 < b) (hr : -3 < r) :
    slogsGramMatrix 0 b r C *ᵥ polyfitIntervalCoeff b r C = slogsMomentVec 0 b r C :=
  (slogsGramMatrix_zero_mulVec_eq_iff_tildeMatrix_mulVec_eq hb hr (tildeCoeff r C)).mpr
    (tildeMatrix_mulVec_tildeCoeff hr C)

/-- **Corollary 2 explicit inverse formula (`\label{Mtildecorr}`, Eq. (23)–(25))**: for `0 < b`
and `r > -3`, `(slogsGramMatrix 0 b r C)⁻¹ *ᵥ slogsMomentVec 0 b r C =
polyfitIntervalCoeff b r C`. -/
theorem slogsGramMatrix_zero_inv_mulVec_eq_polyfitIntervalCoeff {C : ℕ} {b r : ℝ}
    (hb : 0 < b) (hr : -3 < r) :
    (slogsGramMatrix 0 b r C)⁻¹ *ᵥ slogsMomentVec 0 b r C = polyfitIntervalCoeff b r C := by
  rw [← slogsGramMatrix_zero_mulVec_polyfitIntervalCoeff hb hr, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_slogsGramMatrix_zero_ne_zero hb hr)),
    Matrix.one_mulVec]

/-- **Lemma 3 & Corollary 2 global optimality and uniqueness on `(0, b]`**: for all `0 < b` and
`r > -3`, `d` globally minimizes `polyfitError 0 b (fun s ↦ s ^ r) slogsFun` iff
`d = polyfitIntervalCoeff b r C`. -/
theorem isMin_polyfitError_zero_slogs_iff {C : ℕ} {b r : ℝ} (hb : 0 < b) (hr : -3 < r)
    (d : Fin C → ℝ) :
    (∀ d' : Fin C → ℝ,
      polyfitError 0 b (fun s ↦ s ^ r) slogsFun d ≤
        polyfitError 0 b (fun s ↦ s ^ r) slogsFun d') ↔
      d = polyfitIntervalCoeff b r C := by
  rw [isMin_polyfitError_iff_eq_inv_mulVec hb (intervalIntegrable_rpow_mul_pow_zero hb.le hr)
      (intervalIntegrable_rpow_mul_slogsFun_mul_pow_zero hb.le hr)
      (intervalIntegrable_rpow_mul_slogsFun_sq_zero hb.le hr)
      (posDef_polyfitGramMatrix_zero_rpow hb hr) d,
    polyfitGramMatrix_zero_rpow_eq_slogsGramMatrix hb.le hr,
    polyfitMomentVec_zero_slogs_eq_slogsMomentVec hb.le hr,
    slogsGramMatrix_zero_inv_mulVec_eq_polyfitIntervalCoeff hb hr]

/-- **Corollary 2 global optimality inequality on `(0, b]`**: for all `0 < b` and `r > -3`,
`polyfitIntervalCoeff b r C` achieves the global minimum of `polyfitError 0 b (fun s ↦ s ^ r)
slogsFun`. -/
theorem polyfitError_zero_slogs_polyfitIntervalCoeff_le {C : ℕ} {b r : ℝ}
    (hb : 0 < b) (hr : -3 < r) (d : Fin C → ℝ) :
    polyfitError 0 b (fun s ↦ s ^ r) slogsFun (polyfitIntervalCoeff b r C) ≤
      polyfitError 0 b (fun s ↦ s ^ r) slogsFun d :=
  (isMin_polyfitError_zero_slogs_iff hb hr (polyfitIntervalCoeff b r C)).mpr rfl d

end Papers.arxiv_2503_14047
