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

public import PaperLib.Analysis.SpecialFunctions.AnalyticIncompleteGamma
public import Papers.arxiv_2510_01211.DoubleSidedSeries

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Double-Sided Tempered Stable Option Pricing Coefficients and Residue Identities

Formalization of Eqs. `(4.11)`–`(4.13)` and Appendix B.1–B.4 (`S₁`, `S₂`, `S₄`) in Agazzotti and
Aguilar (`arXiv:2510.01211v2`) under standard Lean axioms.

## Main declarations

- **Eqs. `(4.11)`–`(4.13)`**: `tsOptionCoeffOne`, `tsOptionCoeffTwo`, `tsOptionCoeffThree`, and
  `tsOptionCoeff`, together with their `(0, 0, 0)`, $n_2 = 0$, and $n_3 = 0$ boundary formulas.
- **Appendix B.1–B.4**: `hasSum_tsOption_P1_inner_n4`, `hasSum_tsOption_P2_inner_n4`,
  `tsOptionS4Term`, `hasSum_tsOptionS4Term_triple`, and `hasSum_tsOption_S4_iterated` /
  `hasSum_tsOption_S4_triple` (showing `(P4)` sums to $e^{-r T}$).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Option pricing coefficients (Eqs. 4.11–4.13) and boundary slices -/

/-- First option-pricing series coefficient $c_{\bm{n}}^{(1)}(x_1; x_2)$ (Eqs. `4.11`–`4.12`),
using `(ascPochhammer ℝ n₁).eval (-βNeg * n₃)` to preserve the $n_3 = 0$ analytic continuation. -/
def tsOptionCoeffOne (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  if n₂ = 0 ∧ n₃ = 0 then
    (βPos / (βNeg + βPos)) * (if n₁ = 0 then 1 else 0)
  else
    (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
      (Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) /
        (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂))) *
      ubarLam ^ n₁ * x₂ ^ (-(n₁ : ℝ) + βPos * n₂ + βNeg * n₃) *
      Real.analyticLowerGamma ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) (-x₁ * x₂)

theorem tsOptionCoeffOne_def (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) :
    tsOptionCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂ =
      if n₂ = 0 ∧ n₃ = 0 then
        (βPos / (βNeg + βPos)) * (if n₁ = 0 then 1 else 0)
      else
        (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
          (Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) /
            (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂))) *
          ubarLam ^ n₁ * x₂ ^ (-(n₁ : ℝ) + βPos * n₂ + βNeg * n₃) *
          Real.analyticLowerGamma ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) (-x₁ * x₂) := by
  delta tsOptionCoeffOne; rfl

/-- Second option-pricing series coefficient $c_{\bm{n}}^{(2)}(x_1; x_2)$ (Eqs. `4.11`–`4.12`). -/
def tsOptionCoeffTwo (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  if n₂ = 0 ∧ n₃ = 0 then 0 else
    (ascPochhammer ℝ n₁).eval (1 + βPos * (n₂ : ℝ)) *
      (Real.Gamma (-1 - (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) /
        (Real.Gamma (-βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
      ubarLam ^ (1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) * x₂ ^ (-1 - (n₁ : ℝ)) *
      Real.analyticLowerGamma (1 + (n₁ : ℝ)) (-x₁ * x₂)

theorem tsOptionCoeffTwo_def (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) :
    tsOptionCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂ =
      if n₂ = 0 ∧ n₃ = 0 then 0 else
        (ascPochhammer ℝ n₁).eval (1 + βPos * (n₂ : ℝ)) *
          (Real.Gamma (-1 - (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) /
            (Real.Gamma (-βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
          ubarLam ^ (1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) * x₂ ^ (-1 - (n₁ : ℝ)) *
          Real.analyticLowerGamma (1 + (n₁ : ℝ)) (-x₁ * x₂) := by
  delta tsOptionCoeffTwo; rfl

/-- Third option-pricing series coefficient $c_{\bm{n}}^{(3)}(x_2)$ (Eqs. `4.11`–`4.12`). -/
def tsOptionCoeffThree (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₂ : ℝ) : ℝ :=
  if n₁ = 0 ∧ n₂ = 0 ∧ n₃ = 0 then
    βNeg / (βNeg + βPos)
  else
    (Real.Gamma ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) /
      (Real.Gamma (1 + (n₁ : ℝ) - βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
      ubarLam ^ (-(n₁ : ℝ) + βPos * n₂ + βNeg * n₃) * x₂ ^ n₁

theorem tsOptionCoeffThree_def (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₂ : ℝ) :
    tsOptionCoeffThree βPos βNeg ubarLam n₁ n₂ n₃ x₂ =
      if n₁ = 0 ∧ n₂ = 0 ∧ n₃ = 0 then
        βNeg / (βNeg + βPos)
      else
        (Real.Gamma ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃) /
          (Real.Gamma (1 + (n₁ : ℝ) - βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
          ubarLam ^ (-(n₁ : ℝ) + βPos * n₂ + βNeg * n₃) * x₂ ^ n₁ := by
  delta tsOptionCoeffThree; rfl

/-- Combined option-pricing series coefficient $c_{\bm{n}}(x_1; x_2)$ (Eq. `4.13`). -/
def tsOptionCoeff (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ)) *
    (tsOptionCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂ +
      tsOptionCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂) +
    tsOptionCoeffThree βPos βNeg ubarLam n₁ n₂ n₃ x₂

theorem tsOptionCoeff_def (βPos βNeg ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) :
    tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂ =
      ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ)) *
        (tsOptionCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂ +
          tsOptionCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ x₁ x₂) +
        tsOptionCoeffThree βPos βNeg ubarLam n₁ n₂ n₃ x₂ := by
  delta tsOptionCoeff; rfl

@[simp] theorem tsOptionCoeffOne_n2_zero_n3_zero (βPos βNeg ubarLam : ℝ) (n₁ : ℕ) (x₁ x₂ : ℝ) :
    tsOptionCoeffOne βPos βNeg ubarLam n₁ 0 0 x₁ x₂ =
      (βPos / (βNeg + βPos)) * (if n₁ = 0 then 1 else 0) := by
  simp [tsOptionCoeffOne_def]

@[simp] theorem tsOptionCoeffTwo_n2_zero_n3_zero (βPos βNeg ubarLam : ℝ) (n₁ : ℕ) (x₁ x₂ : ℝ) :
    tsOptionCoeffTwo βPos βNeg ubarLam n₁ 0 0 x₁ x₂ = 0 := by
  simp [tsOptionCoeffTwo_def]

@[simp] theorem tsOptionCoeffThree_zero_zero_zero (βPos βNeg ubarLam x₂ : ℝ) :
    tsOptionCoeffThree βPos βNeg ubarLam 0 0 0 x₂ = βNeg / (βNeg + βPos) := by
  simp [tsOptionCoeffThree_def]

@[simp] theorem tsOptionCoeffThree_n2_zero_n3_zero_of_pos (βPos βNeg ubarLam : ℝ) {n₁ : ℕ}
    (hn₁ : n₁ ≠ 0) (x₂ : ℝ) :
    tsOptionCoeffThree βPos βNeg ubarLam n₁ 0 0 x₂ = 0 := by
  simp [tsOptionCoeffThree_def, hn₁, Real.Gamma_zero]

theorem tsOptionCoeff_zero_zero_zero {βPos βNeg : ℝ} (hβ : βNeg + βPos ≠ 0)
    (ubarLam x₁ x₂ : ℝ) :
    tsOptionCoeff βPos βNeg ubarLam 0 0 0 x₁ x₂ = 1 := by
  simp only [tsOptionCoeff_def, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    tsOptionCoeffOne_n2_zero_n3_zero, ↓reduceIte, mul_one, tsOptionCoeffTwo_n2_zero_n3_zero,
    add_zero, tsOptionCoeffThree_zero_zero_zero]
  field_simp [hβ]; ring

theorem tsOptionCoeff_n2_zero_n3_zero_of_pos (βPos βNeg ubarLam : ℝ) {n₁ : ℕ} (hn₁ : n₁ ≠ 0)
    (x₁ x₂ : ℝ) :
    tsOptionCoeff βPos βNeg ubarLam n₁ 0 0 x₁ x₂ = 0 := by
  simp [tsOptionCoeff_def, hn₁]

theorem tsOptionCoeffOne_n2_zero_of_pos (βPos βNeg ubarLam : ℝ) (n₁ : ℕ) {n₃ : ℕ} (hn₃ : n₃ ≠ 0)
    (x₁ x₂ : ℝ) :
    tsOptionCoeffOne βPos βNeg ubarLam n₁ 0 n₃ x₁ x₂ = 0 := by
  simp [tsOptionCoeffOne_def, hn₃, Real.Gamma_zero]

theorem tsOptionCoeffTwo_n2_zero (βPos βNeg ubarLam : ℝ) (n₁ n₃ : ℕ) (x₁ x₂ : ℝ) :
    tsOptionCoeffTwo βPos βNeg ubarLam n₁ 0 n₃ x₁ x₂ = 0 := by
  by_cases hn₃ : n₃ = 0
  · subst hn₃; simp
  · simp [tsOptionCoeffTwo_def, hn₃, Real.Gamma_zero]

private lemma ascPochhammer_eval_ofReal (r : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    push_cast; rfl

private lemma hasSum_pow_div_factorial_exp (r : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r

theorem tsOptionCoeff_n3_zero_of_n2_pos {βPos βNeg ubarLam y x₂ : ℝ} {n₂ : ℕ}
    (hβPos : 0 < βPos) (hn₂ : 1 ≤ n₂) (hns : ∀ k : ℕ, -βPos * (n₂ : ℝ) + k ≠ 0)
    (hx₂ : 0 < x₂) (hy : 0 < y) (n₁ : ℕ) :
    tsOptionCoeff βPos βNeg ubarLam n₁ n₂ 0 (-y) x₂ =
      if n₁ = 0 then
        x₂ ^ (βPos * n₂) -
          ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
            tsDensityCoeffOne βPos βNeg ubarLam 0 n₂ 0 t
      else 0 := by
  have hn₂_ne : n₂ ≠ 0 := by omega
  have hG1 : Real.Gamma (1 + βPos * n₂) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGneg_ne : Real.Gamma (-βPos * n₂) ≠ 0 := Real.Gamma_ne_zero fun k hk ↦
    hns k (by linarith)
  by_cases hn₁ : n₁ = 0
  · subst hn₁; simp only [↓reduceIte]
    have hlow := Real.analyticLowerGamma_eq_gamma_sub_upperIncompleteGamma hns (mul_pos hy hx₂)
    have hint : ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
          tsDensityCoeffOne βPos βNeg ubarLam 0 n₂ 0 t =
        x₂ ^ (βPos * n₂) * Real.upperIncompleteGamma (-βPos * n₂) (y * x₂) /
          Real.Gamma (-βPos * n₂) := by
      have heq : (fun t : ℝ ↦ Real.exp (-x₂ * t) *
            tsDensityCoeffOne βPos βNeg ubarLam 0 n₂ 0 t) =
          fun t : ℝ ↦ (Real.Gamma (-βPos * n₂))⁻¹ *
            (t ^ (-βPos * n₂ - 1) * Real.exp (-(x₂ * t))) := by
        ext t
        rw [(tsDensityCoeffOne_n3_zero (βNeg := βNeg) (ubarLam := ubarLam)
          (x := t) hβPos n₂).2, show (-1 - βPos * (n₂ : ℝ)) = -βPos * n₂ - 1 by ring,
          neg_mul x₂ t]
        ring
      rw [heq, integral_const_mul, Real.integral_Ioi_rpow_mul_exp_neg_mul (-βPos * n₂) hx₂ hy.le,
        show -(-βPos * (n₂ : ℝ)) = βPos * n₂ by ring, mul_comm x₂ y]
      ring
    simp only [tsOptionCoeff_def, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      tsOptionCoeffOne_def, tsOptionCoeffTwo_def, tsOptionCoeffThree_def, hn₂_ne, false_and,
      ↓reduceIte, and_false, Nat.cast_zero, mul_zero, Real.Gamma_zero, zero_mul, div_zero,
      add_zero, ascPochhammer_zero, Polynomial.eval_one, sub_zero, neg_neg, neg_zero, zero_add,
      zero_sub]
    rw [← neg_mul βPos (n₂ : ℝ), div_mul_eq_div_div, div_self hG1, one_div, mul_one, hlow, hint]
    set g : ℝ := Real.Gamma (-βPos * n₂)
    set u : ℝ := Real.upperIncompleteGamma (-βPos * n₂) (y * x₂)
    have hg : g ≠ 0 := hGneg_ne
    field_simp [hg]
  · simp only [hn₁, ↓reduceIte]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₁
    simp [tsOptionCoeff_def, tsOptionCoeffOne_def, tsOptionCoeffTwo_def, tsOptionCoeffThree_def,
      hn₂_ne, ascPochhammer_succ_left, Real.Gamma_zero]

theorem hasSum_tsOptionCoeff_n2_zero {βPos βNeg ubarLam y x₂ : ℝ}
    (hβPos0 : 0 < βPos) (hβNeg0 : 0 < βNeg) (hnr : ∀ m : ℤ, ∀ n₃ : ℕ, 1 ≤ n₃ →
      (n₃ : ℝ) * βNeg ≠ m) (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam)
    (n₃ : ℕ) :
    HasSum (fun n₁ : ℕ ↦ tsOptionCoeff βPos βNeg ubarLam n₁ 0 n₃ (-y) x₂)
      ((ubarLam - x₂) ^ (βNeg * n₃)) := by
  rcases eq_or_ne n₃ 0 with rfl | hn₃_ne
  · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
    rw [← tsOptionCoeff_zero_zero_zero (by positivity : βNeg + βPos ≠ 0) ubarLam (-y) x₂]
    exact hasSum_single 0 fun n₁ hn₁ ↦
      tsOptionCoeff_n2_zero_n3_zero_of_pos βPos βNeg ubarLam hn₁ (-y) x₂
  · have hn₃ : 1 ≤ n₃ := Nat.one_le_iff_ne_zero.mpr hn₃_ne
    let b : ℝ := βNeg * n₃
    have h_ne : ∀ k : ℕ, -βNeg * (n₃ : ℝ) ≠ -(k : ℝ) := fun k hk ↦
      hnr (k : ℤ) n₃ hn₃ (by push_cast; linarith)
    have hsumC := Complex.hasSum_one_sub_cpow_neg ((-b : ℝ) : ℂ) (w := ((x₂ / ubarLam : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hx₂ hubar),
        div_lt_one hubar]; exact hx₂_lt)
    have hsumR := Complex.reCLM.hasSum (hsumC.mul_left ((ubarLam ^ b : ℝ) : ℂ))
    have hlim : Complex.reCLM (((ubarLam ^ b : ℝ) : ℂ) *
          (1 - ((x₂ / ubarLam : ℝ) : ℂ)) ^ (-((-b : ℝ) : ℂ))) = (ubarLam - x₂) ^ b := by
      rw [Complex.reCLM_apply, ← Complex.ofReal_neg, neg_neg,
        show (1 : ℂ) - ((x₂ / ubarLam : ℝ) : ℂ) = ((1 - x₂ / ubarLam : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by rw [sub_nonneg, div_le_one hubar]; exact hx₂_lt.le),
        ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.mul_rpow hubar.le
          (by rw [sub_nonneg, div_le_one hubar]; exact hx₂_lt.le)]
      congr 1; field_simp [hubar.ne']
    rw [hlim] at hsumR
    refine hsumR.congr_fun fun n₁ ↦ ?_
    rw [tsOptionCoeff_def, tsOptionCoeffOne_n2_zero_of_pos _ _ _ _ hn₃_ne,
      tsOptionCoeffTwo_n2_zero, add_zero, mul_zero, zero_add, tsOptionCoeffThree_def]
    have hif : ¬(n₁ = 0 ∧ (0 : ℕ) = 0 ∧ n₃ = 0) := fun h ↦ hn₃_ne h.2.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hif, show (0 : ℕ) = 0 from rfl, Nat.cast_zero,
      mul_zero, sub_zero, sub_zero, add_comm 1 (n₁ : ℝ), Real.Gamma_nat_eq_factorial,
      show Real.Gamma ((n₁ : ℝ) - βNeg * n₃) / ((n₁.factorial : ℝ) * Real.Gamma (-βNeg * n₃)) =
        (Real.Gamma ((n₁ : ℝ) - βNeg * n₃) / Real.Gamma (-βNeg * n₃)) / (n₁.factorial : ℝ) by ring,
      ← tsDensityCoeffOne_eq_gamma_ratio_of_pos n₁ n₃ h_ne,
      Complex.reCLM_apply, ascPochhammer_eval_ofReal]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [show -((n₁ : ℝ)) + 0 + βNeg * n₃ = b - (n₁ : ℝ) by dsimp [b]; ring,
      Real.rpow_sub hubar, Real.rpow_natCast,
      div_pow, show -βNeg * (n₃ : ℝ) = -b by dsimp [b]; ring]
    dsimp only [b]; ring

/-! ### Part 2: Appendix B.1–B.3 residue series identities -/

/-- **Appendix B.1**: summing the `(P1)` residues over
$n_4 \in \mathbb{N}$ produces `-((-1)^{n₁+n₂+n₃}/(n₁!n₂!n₃!)) (a_+ T)^{n₂} (a_- T)^{n₃}
c_{\bm{n}}^{(1)}(k; x_2)` (written via `ascPochhammer` to include the $n_3 = 0$ slice). -/
theorem hasSum_tsOption_P1_inner_n4 {aPos aNeg βPos βNeg ubarLam T k x₂ : ℝ}
    (hk : k < 0) (hx₂ : 0 < x₂) {n₁ n₂ n₃ : ℕ} (hn23 : ¬(n₂ = 0 ∧ n₃ = 0)) :
    HasSum (fun n₄ : ℕ ↦
        ((-1 : ℝ) ^ (n₁ + n₂ + n₃ + n₄) /
            ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial * n₄.factorial)) *
          ((ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
            Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) /
            (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂) *
              (-(n₁ : ℝ) + βPos * n₂ + βNeg * n₃ - n₄))) *
          (aPos * T) ^ n₂ * (aNeg * T) ^ n₃ * x₂ ^ n₄ * ubarLam ^ n₁ *
          (-k) ^ ((n₁ : ℝ) - βPos * n₂ - βNeg * n₃ + n₄))
      (-((-1 : ℝ) ^ (n₁ + n₂ + n₃) / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        (aPos * T) ^ n₂ * (aNeg * T) ^ n₃ *
        tsOptionCoeffOne βPos βNeg ubarLam n₁ n₂ n₃ k x₂) := by
  let s : ℝ := (n₁ : ℝ) - βPos * n₂ - βNeg * n₃
  have hkx : 0 < -k * x₂ := mul_pos (neg_pos.mpr hk) hx₂
  have hgam := (Real.hasSum_analyticLowerGamma s hkx).mul_left
    (-((-1 : ℝ) ^ (n₁ + n₂ + n₃) / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
      (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
      (Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) /
        (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂))) *
      ubarLam ^ n₁ * x₂ ^ (-s) * (aPos * T) ^ n₂ * (aNeg * T) ^ n₃)
  refine hgam.congr_fun ?_ |>.trans_eq ?_
  · intro n₄
    have hrpow : (-k * x₂) ^ s * (-(-k * x₂)) ^ n₄ =
        x₂ ^ s * x₂ ^ n₄ * (-1 : ℝ) ^ n₄ * (-k) ^ (s + n₄) := by
      rw [Real.mul_rpow (neg_pos.mpr hk).le hx₂.le,
        show -(-k * x₂) = (-1 : ℝ) * (-k * x₂) by ring, mul_pow, mul_pow,
        Real.rpow_add (neg_pos.mpr hk), Real.rpow_natCast]
      ring
    have hinv : x₂ ^ (-s) * x₂ ^ s = 1 := by
      rw [← Real.rpow_add hx₂, neg_add_cancel, Real.rpow_zero]
    set P : ℝ := -((-1 : ℝ) ^ (n₁ + n₂ + n₃) / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
      (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
      (Real.Gamma (1 - (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) /
        (Real.Gamma (1 + βPos * n₂) * Real.Gamma (-βPos * n₂))) *
      ubarLam ^ n₁ * (aPos * T) ^ n₂ * (aNeg * T) ^ n₃
    symm
    calc _ = P * x₂ ^ (-s) *
            (((-k * x₂) ^ s * (-(-k * x₂)) ^ n₄) / ((n₄.factorial : ℝ) * (s + n₄))) := by
          dsimp only [P]; ring
      _ = P * (x₂ ^ (-s) * x₂ ^ s) *
            (x₂ ^ n₄ * (-1 : ℝ) ^ n₄ * (-k) ^ (s + n₄) / ((n₄.factorial : ℝ) * (s + n₄))) := by
          rw [hrpow]; ring
      _ = _ := by
          rw [hinv, mul_one,
            show -(n₁ : ℝ) + βPos * n₂ + βNeg * n₃ - n₄ = -(s + n₄) by dsimp [s]; ring,
            show (n₁ : ℝ) - βPos * n₂ - βNeg * n₃ + n₄ = s + n₄ by dsimp [s],
            show (-1 : ℝ) ^ (n₁ + n₂ + n₃ + n₄) = (-1 : ℝ) ^ (n₁ + n₂ + n₃) * (-1 : ℝ) ^ n₄
              by rw [pow_add]]
          dsimp only [P]
          simp only [div_eq_mul_inv, mul_inv, inv_neg]; ring
  · rw [tsOptionCoeffOne_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn23]
    simp only [s]; ring_nf

/-- **Appendix B.2**: summing the `(P2)` residues over
$n_4 \in \mathbb{N}$ gives `-((-1)^{n₁+n₂+n₃}/(n₁!n₂!n₃!)) (a_+ T)^{n₂} (a_- T)^{n₃}
c_{\bm{n}}^{(2)}(k; x_2)`. -/
theorem hasSum_tsOption_P2_inner_n4 {aPos aNeg βPos βNeg ubarLam T k x₂ : ℝ}
    (hk : k < 0) (hx₂ : 0 < x₂) {n₁ n₂ n₃ : ℕ} (hn23 : ¬(n₂ = 0 ∧ n₃ = 0)) :
    HasSum (fun n₄ : ℕ ↦
        ((-1 : ℝ) ^ (n₁ + n₂ + n₃ + n₄) /
            ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial * n₄.factorial)) *
          ((ascPochhammer ℝ n₁).eval (1 + βPos * (n₂ : ℝ)) *
            Real.Gamma (-1 - (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) /
            (Real.Gamma (-βPos * n₂) * Real.Gamma (-βNeg * n₃) * (-1 - (n₁ : ℝ) - n₄))) *
          (aPos * T) ^ n₂ * (aNeg * T) ^ n₃ * x₂ ^ n₄ *
          ubarLam ^ (1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) * (-k) ^ (1 + n₁ + n₄))
      (-((-1 : ℝ) ^ (n₁ + n₂ + n₃) / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        (aPos * T) ^ n₂ * (aNeg * T) ^ n₃ *
        tsOptionCoeffTwo βPos βNeg ubarLam n₁ n₂ n₃ k x₂) := by
  have hkx : 0 < -k * x₂ := mul_pos (neg_pos.mpr hk) hx₂
  have hgam := (Real.hasSum_analyticLowerGamma (1 + (n₁ : ℝ)) hkx).mul_left
    (-((-1 : ℝ) ^ (n₁ + n₂ + n₃) / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
      (ascPochhammer ℝ n₁).eval (1 + βPos * (n₂ : ℝ)) *
      (Real.Gamma (-1 - (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) /
        (Real.Gamma (-βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
      ubarLam ^ (1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) *
      x₂ ^ (-1 - (n₁ : ℝ)) * (aPos * T) ^ n₂ * (aNeg * T) ^ n₃)
  refine hgam.congr_fun ?_ |>.trans_eq ?_
  · intro n₄
    have hkx_pow : (-k * x₂) ^ (1 + (n₁ : ℝ)) * (-(-k * x₂)) ^ n₄ =
        x₂ ^ (1 + (n₁ : ℝ)) * x₂ ^ n₄ * (-1 : ℝ) ^ n₄ * (-k) ^ (1 + n₁ + n₄) := by
      rw [Real.mul_rpow (neg_pos.mpr hk).le hx₂.le, Real.rpow_add (neg_pos.mpr hk),
        Real.rpow_one, Real.rpow_natCast, show -(-k * x₂) = (-1 : ℝ) * (-k * x₂) by ring,
        mul_pow, mul_pow, pow_add (-k) (1 + n₁) n₄, pow_add (-k) 1 n₁, pow_one]
      ring
    have hinv : x₂ ^ (-1 - (n₁ : ℝ)) * x₂ ^ (1 + (n₁ : ℝ)) = 1 := by
      rw [← Real.rpow_add hx₂, show -1 - (n₁ : ℝ) + (1 + (n₁ : ℝ)) = 0 by ring, Real.rpow_zero]
    set P : ℝ := -((-1 : ℝ) ^ (n₁ + n₂ + n₃) / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
      (ascPochhammer ℝ n₁).eval (1 + βPos * (n₂ : ℝ)) *
      (Real.Gamma (-1 - (n₁ : ℝ) - βPos * n₂ - βNeg * n₃) /
        (Real.Gamma (-βPos * n₂) * Real.Gamma (-βNeg * n₃))) *
      ubarLam ^ (1 + (n₁ : ℝ) + βPos * n₂ + βNeg * n₃) *
      (aPos * T) ^ n₂ * (aNeg * T) ^ n₃
    symm
    calc _ = P * x₂ ^ (-1 - (n₁ : ℝ)) *
            (((-k * x₂) ^ (1 + (n₁ : ℝ)) * (-(-k * x₂)) ^ n₄) /
              ((n₄.factorial : ℝ) * (1 + (n₁ : ℝ) + n₄))) := by
          dsimp only [P]; ring
      _ = P * (x₂ ^ (-1 - (n₁ : ℝ)) * x₂ ^ (1 + (n₁ : ℝ))) *
            (x₂ ^ n₄ * (-1 : ℝ) ^ n₄ * (-k) ^ (1 + n₁ + n₄) /
              ((n₄.factorial : ℝ) * (1 + (n₁ : ℝ) + n₄))) := by
          rw [hkx_pow]; ring
      _ = _ := by
          rw [hinv, mul_one, show -1 - (n₁ : ℝ) - n₄ = -(1 + (n₁ : ℝ) + n₄) by ring,
            show (-1 : ℝ) ^ (n₁ + n₂ + n₃ + n₄) = (-1 : ℝ) ^ (n₁ + n₂ + n₃) * (-1 : ℝ) ^ n₄
              by rw [pow_add]]
          dsimp only [P]
          simp only [div_eq_mul_inv, mul_inv, inv_neg]; ring
  · rw [tsOptionCoeffTwo_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn23]; ring_nf

/-- Summand of the `(P4)` residue series $S_4$ in Appendix B.3–B.4 (`\eqref{S4_residue}`),
simplified via Pochhammer symbols `(1 + β_+ n₂)_{n₁}` and `(-β_- n₃)_{n₁}`. -/
def tsOptionS4Term (αPos βPos αNeg βNeg x₂ ubarLam γ r T : ℝ) (n₁ n₂ n₃ : ℕ) : ℝ :=
  Real.exp ((γ - r) * T) *
    ((-1 : ℝ) ^ (n₂ + n₃) / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
    (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
    (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ *
    x₂ ^ ((n₁ : ℝ) + βPos * n₂) * ubarLam ^ (-(n₁ : ℝ) + βNeg * n₃)

theorem tsOptionS4Term_def (αPos βPos αNeg βNeg x₂ ubarLam γ r T : ℝ) (n₁ n₂ n₃ : ℕ) :
    tsOptionS4Term αPos βPos αNeg βNeg x₂ ubarLam γ r T n₁ n₂ n₃ =
      Real.exp ((γ - r) * T) *
        ((-1 : ℝ) ^ (n₂ + n₃) / ((n₁.factorial : ℝ) * n₂.factorial * n₃.factorial)) *
        (ascPochhammer ℝ n₁).eval (-βNeg * (n₃ : ℝ)) *
        (tsScalePos αPos βPos * T) ^ n₂ * (tsScaleNeg αNeg βNeg * T) ^ n₃ *
        x₂ ^ ((n₁ : ℝ) + βPos * n₂) * ubarLam ^ (-(n₁ : ℝ) + βNeg * n₃) := by
  delta tsOptionS4Term; rfl

private lemma abs_ascPochhammer_neg_le_eval (b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    |(ascPochhammer ℝ n).eval (-b)| ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, abs_mul]
    have hle : |-b + (n : ℝ)| ≤ b + (n : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul ih hle (abs_nonneg _) (by
      clear ih hle; induction n with
      | zero => simp
      | succ k ihk =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_natCast]
        exact mul_nonneg ihk (by positivity))

/-- General unconditional triple summation of `tsOptionS4Term` for $0 < x_2 < \underline{\lambda}$
and $y_- = \underline{\lambda} - x_2 > 0$, used in both Appendix B.3 (`CN`) and Appendix B.4 (`AN`).
-/
theorem hasSum_tsOptionS4Term_triple {αPos βPos αNeg βNeg x₂ ubarLam yNeg γ r T : ℝ}
    (hβNeg0 : 0 ≤ βNeg) (hx₂ : 0 < x₂) (hyNeg : 0 < yNeg) (hx₂_diff : ubarLam - x₂ = yNeg) :
    HasSum
      (fun n : ℕ × ℕ × ℕ ↦
        tsOptionS4Term αPos βPos αNeg βNeg x₂ ubarLam γ r T n.1 n.2.1 n.2.2)
      (Real.exp ((γ - r - tsScalePos αPos βPos * x₂ ^ βPos -
        tsScaleNeg αNeg βNeg * yNeg ^ βNeg) * T)) := by
  let aPos := tsScalePos αPos βPos
  let aNeg := tsScaleNeg αNeg βNeg
  have hubar : 0 < ubarLam := by linarith
  have hx₂_lt : x₂ < ubarLam := by linarith
  let q : ℝ := x₂ / ubarLam
  have hq0 : 0 < q := div_pos hx₂ hubar
  have hq1 : q < 1 := (div_lt_one hubar).mpr hx₂_lt
  have hinner : ∀ n₂ n₃ : ℕ,
      HasSum (fun n₁ : ℕ ↦ tsOptionS4Term αPos βPos αNeg βNeg x₂ ubarLam γ r T n₁ n₂ n₃)
        (Real.exp ((γ - r) * T) *
          ((-aPos * T * x₂ ^ βPos) ^ n₂ / (n₂.factorial : ℝ)) *
          ((-aNeg * T * yNeg ^ βNeg) ^ n₃ / (n₃.factorial : ℝ))) := fun n₂ n₃ ↦ by
    let b : ℝ := βNeg * n₃
    have hsC := Complex.hasSum_one_sub_cpow_neg ((-b : ℝ) : ℂ) (w := (q : ℂ))
      (by simpa [Complex.norm_real, abs_of_pos hq0] using hq1)
    have hsR := Complex.reCLM.hasSum (hsC.mul_left
      ((Real.exp ((γ - r) * T) * ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
        (aPos * T) ^ n₂ * (aNeg * T) ^ n₃ * x₂ ^ (βPos * n₂) * ubarLam ^ b : ℝ) : ℂ))
    have hlim : Complex.reCLM (((Real.exp ((γ - r) * T) *
            ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
            (aPos * T) ^ n₂ * (aNeg * T) ^ n₃ * x₂ ^ (βPos * n₂) * ubarLam ^ b : ℝ) : ℂ) *
          (1 - (q : ℂ)) ^ (-((-b : ℝ) : ℂ))) =
        Real.exp ((γ - r) * T) * ((-aPos * T * x₂ ^ βPos) ^ n₂ / (n₂.factorial : ℝ)) *
          ((-aNeg * T * yNeg ^ βNeg) ^ n₃ / (n₃.factorial : ℝ)) := by
      rw [Complex.reCLM_apply, ← Complex.ofReal_neg, neg_neg,
        show (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by linarith), ← Complex.ofReal_mul, Complex.ofReal_re,
        mul_assoc _ (ubarLam ^ b) _, ← Real.mul_rpow hubar.le (by linarith),
        show ubarLam * (1 - q) = yNeg by dsimp [q]; field_simp [hubar.ne']; exact hx₂_diff,
        show x₂ ^ (βPos * n₂) = (x₂ ^ βPos) ^ n₂ by
          rw [← Real.rpow_natCast (x₂ ^ βPos) n₂, ← Real.rpow_mul hx₂.le, mul_comm βPos],
        show yNeg ^ b = (yNeg ^ βNeg) ^ n₃ by
          dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hyNeg.le, mul_comm βNeg],
        show (-aPos * T * x₂ ^ βPos) ^ n₂ = (-1 : ℝ) ^ n₂ * (aPos * T) ^ n₂ * (x₂ ^ βPos) ^ n₂
          from by rw [show -aPos * T * x₂ ^ βPos = (-1 : ℝ) * (aPos * T) * x₂ ^ βPos by ring,
            mul_pow, mul_pow],
        show (-aNeg * T * yNeg ^ βNeg) ^ n₃ = (-1 : ℝ) ^ n₃ * (aNeg * T) ^ n₃ *
          (yNeg ^ βNeg) ^ n₃ from by
          rw [show -aNeg * T * yNeg ^ βNeg = (-1 : ℝ) * (aNeg * T) * yNeg ^ βNeg by ring,
            mul_pow, mul_pow],
        pow_add]
      ring
    rw [hlim] at hsR
    refine hsR.congr_fun fun n₁ ↦ ?_
    rw [tsOptionS4Term_def, Complex.reCLM_apply, ascPochhammer_eval_ofReal]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Real.rpow_add hx₂, Real.rpow_natCast,
      show -(n₁ : ℝ) + βNeg * n₃ = b - (n₁ : ℝ) by dsimp [b]; ring,
      Real.rpow_sub hubar, Real.rpow_natCast, div_pow,
      show -βNeg * (n₃ : ℝ) = -b by dsimp [b]; ring]
    dsimp only [q, aPos, aNeg]; field_simp [hubar.ne']
  have hsum23 : HasSum (fun p : ℕ × ℕ ↦
      Real.exp ((γ - r) * T) * ((-aPos * T * x₂ ^ βPos) ^ p.1 / (p.1.factorial : ℝ)) *
        ((-aNeg * T * yNeg ^ βNeg) ^ p.2 / (p.2.factorial : ℝ)))
      (Real.exp ((γ - r - aPos * x₂ ^ βPos - aNeg * yNeg ^ βNeg) * T)) := by
    let u := -aPos * T * x₂ ^ βPos
    let v := -aNeg * T * yNeg ^ βNeg
    have h1 := hasSum_pow_div_factorial_exp u
    have h2 := hasSum_pow_div_factorial_exp v
    have hprod : Summable fun p : ℕ × ℕ ↦ (u ^ p.1 / (p.1.factorial : ℝ)) *
        (v ^ p.2 / (p.2.factorial : ℝ)) := by
      refine Summable.of_norm ?_
      have h1n := (hasSum_pow_div_factorial_exp |u|).summable
      have h2n := (hasSum_pow_div_factorial_exp |v|).summable
      have hmul := h1n.mul_of_nonneg h2n (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      exact hmul.congr fun p ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_pow,
          abs_of_pos (show (0 : ℝ) < p.1.factorial from by positivity),
          abs_of_pos (show (0 : ℝ) < p.2.factorial from by positivity)]
    have hres := (h1.mul h2 hprod).mul_left (Real.exp ((γ - r) * T))
    rw [← Real.exp_add, ← Real.exp_add,
      show (γ - r) * T + (u + v) = (γ - r - aPos * x₂ ^ βPos - aNeg * yNeg ^ βNeg) * T by
        dsimp [u, v]; ring] at hres
    exact hres.congr_fun fun _ ↦ by dsimp [u, v]; ring
  let B : (ℕ × ℕ) × ℕ → ℝ := fun m ↦
    Real.exp ((γ - r) * T) *
      ((1 : ℝ) / ((m.2.factorial : ℝ) * m.1.1.factorial * m.1.2.factorial)) *
      (ascPochhammer ℝ m.2).eval (βNeg * (m.1.2 : ℝ)) *
      |aPos * T| ^ m.1.1 * |aNeg * T| ^ m.1.2 *
      x₂ ^ ((m.2 : ℝ) + βPos * m.1.1) * ubarLam ^ (-(m.2 : ℝ) + βNeg * m.1.2)
  have hB_nn : ∀ m, 0 ≤ B m := fun m ↦ by
    dsimp [B]
    have hpoch : 0 ≤ (ascPochhammer ℝ m.2).eval (βNeg * (m.1.2 : ℝ)) := by
      clear hx₂_lt hx₂_diff hq0 hq1 hinner hsum23
      induction m.2 with
      | zero => simp
      | succ k ihk =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_natCast]
        exact mul_nonneg ihk (by positivity)
    positivity
  have hB_inner : ∀ p : ℕ × ℕ, HasSum (fun n₁ : ℕ ↦ B (p, n₁))
      (Real.exp ((γ - r) * T) *
        ((|aPos * T| * x₂ ^ βPos) ^ p.1 / (p.1.factorial : ℝ)) *
        ((|aNeg * T| * (ubarLam ^ 2 / yNeg) ^ βNeg) ^ p.2 /
          (p.2.factorial : ℝ))) := fun ⟨n₂, n₃⟩ ↦ by
    let b : ℝ := βNeg * n₃
    have hsC := Complex.hasSum_one_sub_cpow_neg ((b : ℝ) : ℂ) (w := (q : ℂ))
      (by simpa [Complex.norm_real, abs_of_pos hq0] using hq1)
    have hsR := Complex.reCLM.hasSum (hsC.mul_left
      ((Real.exp ((γ - r) * T) / ((n₂.factorial : ℝ) * n₃.factorial) *
        |aPos * T| ^ n₂ * |aNeg * T| ^ n₃ * x₂ ^ (βPos * n₂) * ubarLam ^ b : ℝ) : ℂ))
    have hlim : Complex.reCLM (((Real.exp ((γ - r) * T) / ((n₂.factorial : ℝ) * n₃.factorial) *
            |aPos * T| ^ n₂ * |aNeg * T| ^ n₃ * x₂ ^ (βPos * n₂) * ubarLam ^ b : ℝ) : ℂ) *
          (1 - (q : ℂ)) ^ (-((b : ℝ) : ℂ))) =
        Real.exp ((γ - r) * T) * ((|aPos * T| * x₂ ^ βPos) ^ n₂ / (n₂.factorial : ℝ)) *
          ((|aNeg * T| * (ubarLam ^ 2 / yNeg) ^ βNeg) ^ n₃ / (n₃.factorial : ℝ)) := by
      have h1q : (1 - q) ^ (-b) = (ubarLam / yNeg) ^ b := by
        rw [show 1 - q = yNeg / ubarLam by dsimp [q]; field_simp [hubar.ne']; linarith,
          Real.rpow_neg (div_pos hyNeg hubar).le, ← Real.inv_rpow (div_pos hyNeg hubar).le, inv_div]
      rw [Complex.reCLM_apply, ← Complex.ofReal_neg,
        show (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by linarith), ← Complex.ofReal_mul, Complex.ofReal_re, h1q,
        show x₂ ^ (βPos * n₂) = (x₂ ^ βPos) ^ n₂ by
          rw [← Real.rpow_natCast (x₂ ^ βPos) n₂, ← Real.rpow_mul hx₂.le, mul_comm βPos],
        mul_assoc _ (ubarLam ^ b) _,
        show ubarLam ^ b * (ubarLam / yNeg) ^ b = ((ubarLam ^ 2 / yNeg) ^ βNeg) ^ n₃ by
          rw [← Real.mul_rpow hubar.le (div_pos hubar hyNeg).le,
            show ubarLam * (ubarLam / yNeg) = ubarLam ^ 2 / yNeg by ring,
            ← Real.rpow_natCast ((ubarLam ^ 2 / yNeg) ^ βNeg) n₃,
            ← Real.rpow_mul (by positivity), mul_comm βNeg,
            show (n₃ : ℝ) * βNeg = b by dsimp [b]; ring],
        mul_pow, mul_pow]
      ring
    rw [hlim] at hsR
    refine hsR.congr_fun fun n₁ ↦ ?_
    rw [Complex.reCLM_apply, ascPochhammer_eval_ofReal]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    dsimp only [B]
    rw [Real.rpow_add hx₂, Real.rpow_natCast,
      show -(n₁ : ℝ) + βNeg * n₃ = b - (n₁ : ℝ) by dsimp [b]; ring,
      Real.rpow_sub hubar, Real.rpow_natCast, div_pow]
    dsimp only [q, b]; field_simp [hubar.ne']
  have hB_outer : Summable fun p : ℕ × ℕ ↦ ∑' n₁ : ℕ, B (p, n₁) := by
    simp_rw [fun p ↦ (hB_inner p).tsum_eq]
    have h1 := (hasSum_pow_div_factorial_exp (|aPos * T| * x₂ ^ βPos)).summable
    have h2 := (hasSum_pow_div_factorial_exp (|aNeg * T| * (ubarLam ^ 2 / yNeg) ^ βNeg)).summable
    exact ((h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
      (Real.exp ((γ - r) * T))).congr fun _ ↦ by ring
  have hB_summ : Summable B :=
    (summable_prod_of_nonneg fun m ↦ hB_nn m).mpr ⟨fun p ↦ (hB_inner p).summable, hB_outer⟩
  let e : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ :=
    ⟨fun m ↦ (m.2, m.1.1, m.1.2), fun n ↦ ((n.2.1, n.2.2), n.1),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hsum_e : Summable fun m : (ℕ × ℕ) × ℕ ↦
      tsOptionS4Term αPos βPos αNeg βNeg x₂ ubarLam γ r T m.2 m.1.1 m.1.2 := by
    refine Summable.of_norm_bounded hB_summ fun m ↦ ?_
    rw [tsOptionS4Term_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : 0 < (m.2.factorial : ℝ) * m.1.1.factorial * m.1.2.factorial),
      abs_pow, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hx₂ _),
      abs_of_pos (Real.rpow_pos_of_pos hubar _)]
    have hpoch := abs_ascPochhammer_neg_le_eval (βNeg * (m.1.2 : ℝ))
      (mul_nonneg hβNeg0 (Nat.cast_nonneg _)) m.2
    rw [← neg_mul] at hpoch
    dsimp only [B, aPos, aNeg]
    gcongr
  have hprod_sum : HasSum (fun m : (ℕ × ℕ) × ℕ ↦
      tsOptionS4Term αPos βPos αNeg βNeg x₂ ubarLam γ r T m.2 m.1.1 m.1.2)
      (Real.exp ((γ - r - aPos * x₂ ^ βPos - aNeg * yNeg ^ βNeg) * T)) := by
    have hts := hsum_e.tsum_prod' (fun p ↦ hsum_e.prod_factor p)
    have h23 := hsum23.tsum_eq
    have hfi : ∀ p : ℕ × ℕ,
        (∑' n₁ : ℕ, tsOptionS4Term αPos βPos αNeg βNeg x₂ ubarLam γ r T n₁ p.1 p.2) =
          Real.exp ((γ - r) * T) * ((-aPos * T * x₂ ^ βPos) ^ p.1 / (p.1.factorial : ℝ)) *
            ((-aNeg * T * yNeg ^ βNeg) ^ p.2 / (p.2.factorial : ℝ)) :=
      fun p ↦ (hinner p.1 p.2).tsum_eq
    simp_rw [hfi] at hts
    rw [h23] at hts
    exact hsum_e.hasSum_iff.mpr hts
  exact e.hasSum_iff.mp hprod_sum

/-- **Appendix B.3**: the `(P4)` residue series sums
unconditionally over $\mathbb{N}^3$ to $e^{-r T}$ whenever $0 < x_2$ and
$\underline{\lambda} - x_2 = \lambda_- > 0$. -/
theorem hasSum_tsOption_S4_triple {αPos βPos lamPos αNeg βNeg lamNeg r T x₂ : ℝ}
    (hβNeg0 : 0 < βNeg) (hx₂ : 0 < x₂) (hlamNeg : 0 < lamNeg)
    (hx₂_diff : tsLamSum lamPos lamNeg - x₂ = lamNeg)
    (hγ : tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg =
      tsScalePos αPos βPos * x₂ ^ βPos + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) :
    HasSum (fun n : ℕ × ℕ × ℕ ↦
        tsOptionS4Term αPos βPos αNeg βNeg x₂ (tsLamSum lamPos lamNeg)
          (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) r T n.1 n.2.1 n.2.2)
      (Real.exp (-r * T)) := by
  have h := hasSum_tsOptionS4Term_triple (αPos := αPos) (βPos := βPos) (αNeg := αNeg)
    (γ := tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) (r := r) (T := T)
    hβNeg0.le hx₂ hlamNeg hx₂_diff
  have hlim : (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg - r -
      tsScalePos αPos βPos * x₂ ^ βPos - tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) * T = -r * T := by
    rw [hγ]; ring
  rwa [hlim] at h

/-- **Appendix B.3**, iterated form of `hasSum_tsOption_S4_triple`. -/
theorem hasSum_tsOption_S4_iterated {αPos βPos lamPos αNeg βNeg lamNeg r T x₂ : ℝ}
    (hβNeg0 : 0 < βNeg) (hx₂ : 0 < x₂) (hlamNeg : 0 < lamNeg)
    (hx₂_diff : tsLamSum lamPos lamNeg - x₂ = lamNeg)
    (hγ : tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg =
      tsScalePos αPos βPos * x₂ ^ βPos + tsScaleNeg αNeg βNeg * lamNeg ^ βNeg) :
    HasSum (fun n₂ : ℕ ↦ ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        tsOptionS4Term αPos βPos αNeg βNeg x₂ (tsLamSum lamPos lamNeg)
          (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) r T n₁ n₂ n₃)
      (Real.exp (-r * T)) := by
  have h3 := hasSum_tsOption_S4_triple (r := r) (T := T)
    hβNeg0 hx₂ hlamNeg hx₂_diff hγ
  let e : ℕ × (ℕ × ℕ) ≃ ℕ × ℕ × ℕ :=
    ⟨fun p ↦ (p.2.2, p.1, p.2.1), fun n ↦ (n.2.1, (n.2.2, n.1)),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have h3e : HasSum (fun p : ℕ × (ℕ × ℕ) ↦ tsOptionS4Term αPos βPos αNeg βNeg x₂
      (tsLamSum lamPos lamNeg) (tsGammaParam αPos βPos lamPos αNeg βNeg lamNeg) r T
      p.2.2 p.1 p.2.1) (Real.exp (-r * T)) := e.hasSum_iff.mpr h3
  refine (h3e.prod_fiberwise fun n₂ ↦ (h3e.summable.prod_factor n₂).hasSum).congr_fun fun n₂ ↦ ?_
  have hprod := (h3e.summable.prod_factor n₂).tsum_prod' fun n₃ ↦
    (h3e.summable.prod_factor n₂).prod_factor n₃
  exact hprod.symm

end Papers.arxiv_2510_01211
