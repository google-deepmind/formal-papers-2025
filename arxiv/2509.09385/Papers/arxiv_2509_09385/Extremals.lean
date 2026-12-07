module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Symmetric Toeplitz determinants of some classes of univalent functions",
   arXiv:2509.09385 (v1), https://arxiv.org/abs/2509.09385v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.RootTransform
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
import PaperLib.Analysis.UnivalentFunctions.SchlichtCoefficients
import Papers.arxiv_2509_09385.Defs
import Papers.arxiv_2509_09385.ClassULemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Extremal Functions for $\mathcal{U}$ and $\mathcal{S}$ (`arXiv:2509.09385v1`)

Constructs and verifies the extremal functions appearing in Lemma 2 and Theorems 1–2 of
M. Obradović and N. Tuneski (`MN_2025_3_v1.tex`) using
canonical `PaperLib.Complex.IsAksentievClassU` and `PaperLib.Complex.taylorSymmToeplitzDet`:

- `Complex.rotatedKoebeFun` in `PaperLib.Complex.IsAksentievClassU`, plus sharpness of Lemma 2(a)
  on `Complex.koebeFun` (`PaperLib.Complex.isAksentievClassU_koebe`).
- `Papers.arxiv_2509_09385.rotatedOddKoebeFun`: $z / (1 - u z^2)$ (`‖u‖ ≤ 1`), including
  sharpness of Lemma 2(c) on `rotatedOddKoebeFun 1` and the extremals
  `extremalFunTwo` ($f_2(z) = z / (1 - z^2)$) and `extremalFunThree` ($f_3(z) = z / (1 - i z^2)$).
- `Papers.arxiv_2509_09385.extremalFunOne`: $f_1(z) = z / (1 - i z)^2$ and its exact symmetric
  Toeplitz evaluations for Theorem A and Theorem 1.
- `Papers.arxiv_2509_09385.omegaFour` and `Papers.arxiv_2509_09385.extremalFunFour`: the
  integral-generated extremal $f_4$ with $a_2 = 0$ and `‖taylorSymmToeplitzDet f_4 3 2‖ = 1 / 4`
  refuting `3 / 16` in Theorem 2(iv).

## Main declarations

- `Papers.arxiv_2509_09385.isAksentievClassU_rotatedKoebeFun`,
  `Papers.arxiv_2509_09385.norm_taylorHankelDet_two_two_koebeFun`,
  `Papers.arxiv_2509_09385.exists_isAksentievClassU_norm_taylorHankelDet_two_two_eq`.
- `Papers.arxiv_2509_09385.rotatedOddKoebeFun`,
  `Papers.arxiv_2509_09385.isNormalizedAnalytic_rotatedOddKoebeFun`,
  `Papers.arxiv_2509_09385.isAksentievClassU_rotatedOddKoebeFun`,
  `Papers.arxiv_2509_09385.taylorCoeffZero_rotatedOddKoebeFun`,
  `Papers.arxiv_2509_09385.norm_taylorHankelDet_two_three_rotatedOddKoebeFun_one`,
  `Papers.arxiv_2509_09385.
    exists_isAksentievClassU_two_eq_zero_norm_taylorHankelDet_two_three_eq`.
- `Papers.arxiv_2509_09385.extremalFunOne`,
  `Papers.arxiv_2509_09385.isAksentievClassU_extremalFunOne`,
  `Papers.arxiv_2509_09385.isSchlicht_extremalFunOne`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_two_two_extremalFunOne`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_two_three_extremalFunOne`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_one_extremalFunOne`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_two_extremalFunOne`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_three_extremalFunOne`,
  `Papers.arxiv_2509_09385.exists_isSchlicht_sharp_theorem_A`.
- `Papers.arxiv_2509_09385.extremalFunTwo`,
  `Papers.arxiv_2509_09385.isAksentievClassU_extremalFunTwo`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_two_two_extremalFunTwo`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_two_three_extremalFunTwo`,
  `Papers.arxiv_2509_09385.extremalFunThree`,
  `Papers.arxiv_2509_09385.isAksentievClassU_extremalFunThree`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_one_extremalFunThree`.
- `Papers.arxiv_2509_09385.omegaFour`,
  `Papers.arxiv_2509_09385.omegaFour_eq_integral`,
  `Papers.arxiv_2509_09385.extremalFunFour`,
  `Papers.arxiv_2509_09385.isAksentievClassU_extremalFunFour`,
  `Papers.arxiv_2509_09385.taylorCoeffZero_extremalFunFour_two`,
  `Papers.arxiv_2509_09385.div_extremalFunFour_eq_integral`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_two_extremalFunFour`.

## Source correspondence

- Lemma 2 sharpness: `norm_taylorHankelDet_two_two_koebeFun`,
  `norm_taylorHankelDet_two_three_rotatedOddKoebeFun_one`.
- Theorem A & Theorem 1 sharpness (`f_1(z) = z / (1 - i z)^2`): `extremalFunOne`,
  `norm_taylorSymmToeplitzDet_*_extremalFunOne`.
- Theorem 2 sharpness (`f_2, f_3, f_4`): `extremalFunTwo`, `extremalFunThree`,
  `omegaFour_eq_integral`, `extremalFunFour`, `div_extremalFunFour_eq_integral`,
  `norm_taylorSymmToeplitzDet_three_two_extremalFunFour`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 2(iv), where `extremalFunFour` attains
`‖taylorSymmToeplitzDet extremalFunFour 3 2‖ = 1 / 4 > 3 / 16`.
-/

public section

namespace Papers.arxiv_2509_09385

open Complex Filter Metric Set Topology PaperLib.Complex
open scoped Interval Real

/-! ### Koebe, rotated Koebe, and rotated odd Koebe extremals -/

section KoebeAndOddKoebe

/-- Every rotated Koebe function belongs to `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_rotatedKoebeFun (θ : ℝ) : IsAksentievClassU (rotatedKoebeFun θ) := by
  refine isAksentievClassU_iff_punctured.mpr
    ⟨(isSchlicht_rotatedKoebeFun θ).isNormalizedAnalytic, fun z hz hz0 ↦ ?_⟩
  have hden : 1 - Complex.exp (θ * I) * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
    simpa [Complex.norm_exp_ofReal_mul_I] using mem_ball_zero_iff.mp hz)).ne_zero
  refine ⟨by rw [rotatedKoebeFun_apply]; exact div_ne_zero hz0 (pow_ne_zero 2 hden), ?_⟩
  rw [(hasDerivAt_rotatedKoebeFun θ hden).deriv, rotatedKoebeFun_apply]
  have hrew : (z / (z / (1 - Complex.exp (θ * I) * z) ^ 2)) ^ 2 *
      ((1 + Complex.exp (θ * I) * z) / (1 - Complex.exp (θ * I) * z) ^ 3) - 1 =
      -(Complex.exp (θ * I) * z) ^ 2 := by field_simp [hz0, hden]; ring
  rw [hrew, norm_neg, norm_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero

/-- Sharpness of Lemma 2(a): `‖H_{2,2}(koebeFun)‖ = 1` (with `Complex.isAksentievClassU_koebe`).
-/
theorem norm_taylorHankelDet_two_two_koebeFun : ‖taylorHankelDet koebeFun 2 2‖ = 1 := by
  rw [taylorHankelDet_two_two, taylorCoeffZero_koebeFun_succ 1, taylorCoeffZero_koebeFun_succ 2,
    taylorCoeffZero_koebeFun_succ 3]; norm_num

/-- Existential sharpness of Lemma 2(a) on `PaperLib.Complex.IsAksentievClassU`, witnessed by
`Complex.koebeFun`. -/
theorem exists_isAksentievClassU_norm_taylorHankelDet_two_two_eq :
    ∃ f : ℂ → ℂ, IsAksentievClassU f ∧ ‖taylorHankelDet f 2 2‖ = 1 :=
  ⟨koebeFun, by simpa [koebeFun_def] using isAksentievClassU_koebe,
    norm_taylorHankelDet_two_two_koebeFun⟩

/-- The rotated odd Koebe function `z ↦ z / (1 - u * z ^ 2)`. -/
noncomputable def rotatedOddKoebeFun (u z : ℂ) : ℂ := z / (1 - u * z ^ 2)

/-- Definitional formula for `rotatedOddKoebeFun u` as a function `ℂ → ℂ`. -/
theorem rotatedOddKoebeFun_def (u : ℂ) :
    rotatedOddKoebeFun u = fun z : ℂ ↦ z / (1 - u * z ^ 2) := by
  funext z; rw [rotatedOddKoebeFun]

/-- Pointwise evaluation formula for `rotatedOddKoebeFun`. -/
@[simp, grind =] theorem rotatedOddKoebeFun_apply (u z : ℂ) :
    rotatedOddKoebeFun u z = z / (1 - u * z ^ 2) := by
  rw [rotatedOddKoebeFun]

private lemma one_sub_mul_sq_ne_zero {u z : ℂ} (hu : ‖u‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - u * z ^ 2 ≠ 0 := by
  refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero; rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (sq_nonneg ‖z‖) hu).trans_lt
    (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero)

private lemma hasDerivAt_rotatedOddKoebeFun (u : ℂ) {z : ℂ} (hz : 1 - u * z ^ 2 ≠ 0) :
    HasDerivAt (rotatedOddKoebeFun u) ((1 + u * z ^ 2) / (1 - u * z ^ 2) ^ 2) z := by
  rw [rotatedOddKoebeFun_def]
  have d2 : HasDerivAt (fun w : ℂ ↦ 1 - u * w ^ 2) (-(2 * u * z)) z := by
    simpa [id_eq, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id z).pow 2).const_mul u).const_sub 1
  exact ((hasDerivAt_id z).div d2 hz).congr_deriv (by simp only [id_eq]; field_simp [hz]; ring)

/-- For `‖u‖ ≤ 1`, `rotatedOddKoebeFun u` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_rotatedOddKoebeFun {u : ℂ} (hu : ‖u‖ ≤ 1) :
    IsNormalizedAnalytic (rotatedOddKoebeFun u) := by
  refine isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦ (hasDerivAt_rotatedOddKoebeFun u
    (one_sub_mul_sq_ne_zero hu hz)).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  simpa using (hasDerivAt_rotatedOddKoebeFun u
    (one_sub_mul_sq_ne_zero hu (mem_ball_self one_pos))).deriv

/-- For `‖u‖ ≤ 1`, `rotatedOddKoebeFun u` belongs to `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_rotatedOddKoebeFun {u : ℂ} (hu : ‖u‖ ≤ 1) :
    IsAksentievClassU (rotatedOddKoebeFun u) := by
  refine isAksentievClassU_iff_punctured.mpr
    ⟨isNormalizedAnalytic_rotatedOddKoebeFun hu, fun z hz hz0 ↦ ?_⟩
  have hden := one_sub_mul_sq_ne_zero hu hz
  refine ⟨div_ne_zero hz0 hden, ?_⟩
  rw [(hasDerivAt_rotatedOddKoebeFun u hden).deriv, rotatedOddKoebeFun_apply,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hz0]
  have hrew : (1 - u * z ^ 2) ^ 2 * ((1 + u * z ^ 2) / (1 - u * z ^ 2) ^ 2) - 1 = u * z ^ 2 := by
    field_simp [hden]; ring
  rw [hrew, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (sq_nonneg ‖z‖) hu).trans_lt
    (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero)

/-- Taylor coefficients at `0` of `rotatedOddKoebeFun u` for `‖u‖ ≤ 1`. -/
theorem taylorCoeffZero_rotatedOddKoebeFun {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    taylorCoeffZero (rotatedOddKoebeFun u) n = if n % 2 = 1 then u ^ (n / 2) else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun m ↦ if m % 2 = 1 then u ^ (m / 2) else 0) (fun z hz ↦ ?_) n
  have huz : ‖u * z ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (sq_nonneg ‖z‖) hu).trans_lt
      (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero)
  have hgeom := ((hasSum_geometric_of_norm_lt_one huz).mul_left z).congr_fun fun k ↦ by
    rw [mul_pow, ← pow_mul]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only at h; omega
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp (hgeom.congr_fun fun k ↦ ?_)
  · have hodd : m % 2 ≠ 1 := fun h1 ↦ hm ⟨m / 2, by dsimp only; omega⟩
    simp [hodd]
  · dsimp only [Function.comp_apply]
    have hk1 : (2 * k + 1) % 2 = 1 := by omega
    have hk2 : (2 * k + 1) / 2 = k := by omega
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hk1 hne), hk2, pow_add, pow_one, pow_mul]; ring

/-- Even Taylor coefficients of `rotatedOddKoebeFun u` vanish for `‖u‖ ≤ 1`. -/
theorem taylorCoeffZero_rotatedOddKoebeFun_even {u : ℂ} (hu : ‖u‖ ≤ 1) (k : ℕ) :
    taylorCoeffZero (rotatedOddKoebeFun u) (2 * k) = 0 := by
  rw [taylorCoeffZero_rotatedOddKoebeFun hu]; simp

/-- Odd Taylor coefficients of `rotatedOddKoebeFun u`: `a_{2k+1} = u^k` for `‖u‖ ≤ 1`. -/
theorem taylorCoeffZero_rotatedOddKoebeFun_odd {u : ℂ} (hu : ‖u‖ ≤ 1) (k : ℕ) :
    taylorCoeffZero (rotatedOddKoebeFun u) (2 * k + 1) = u ^ k := by
  rw [taylorCoeffZero_rotatedOddKoebeFun hu]
  simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

/-- Sharpness of Lemma 2(c): `‖H_{2,3}(rotatedOddKoebeFun 1)‖ = 1`. -/
theorem norm_taylorHankelDet_two_three_rotatedOddKoebeFun_one :
    ‖taylorHankelDet (rotatedOddKoebeFun 1) 2 3‖ = 1 := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by norm_num
  rw [taylorHankelDet_two_three, taylorCoeffZero_rotatedOddKoebeFun h1 3,
    taylorCoeffZero_rotatedOddKoebeFun h1 4, taylorCoeffZero_rotatedOddKoebeFun h1 5]
  norm_num

/-- Existential sharpness of Lemma 2(c) on `PaperLib.Complex.IsAksentievClassU` with `a_2 = 0`,
witnessed by `rotatedOddKoebeFun 1`. -/
theorem exists_isAksentievClassU_two_eq_zero_norm_taylorHankelDet_two_three_eq :
    ∃ f : ℂ → ℂ, IsAksentievClassU f ∧ taylorCoeffZero f 2 = 0 ∧
      ‖taylorHankelDet f 2 3‖ = 1 :=
  ⟨rotatedOddKoebeFun 1, isAksentievClassU_rotatedOddKoebeFun (by norm_num),
    taylorCoeffZero_rotatedOddKoebeFun_even (by norm_num) 1,
    norm_taylorHankelDet_two_three_rotatedOddKoebeFun_one⟩

end KoebeAndOddKoebe

/-! ### Extremals $f_1, f_2, f_3$ for Theorems A, 1, and 2 -/

section NamedExtremals

/-- Extremal witness `f_1(z) = z / (1 - i z)^2 = rotatedKoebeFun (π / 2)`. -/
noncomputable def extremalFunOne : ℂ → ℂ := rotatedKoebeFun (Real.pi / 2)

/-- Definitional formula for `extremalFunOne`. -/
theorem extremalFunOne_def : extremalFunOne = rotatedKoebeFun (Real.pi / 2) := by
  rw [extremalFunOne]

private lemma exp_pi_div_two_mul_I_val : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
  push_cast; exact Complex.exp_pi_div_two_mul_I

/-- Pointwise formula `extremalFunOne z = z / (1 - I * z) ^ 2`. -/
@[simp, grind =] theorem extremalFunOne_apply (z : ℂ) :
    extremalFunOne z = z / (1 - I * z) ^ 2 := by
  rw [extremalFunOne_def, rotatedKoebeFun_apply, exp_pi_div_two_mul_I_val]

/-- `extremalFunOne` belongs to `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_extremalFunOne : IsAksentievClassU extremalFunOne := by
  rw [extremalFunOne_def]; exact isAksentievClassU_rotatedKoebeFun (Real.pi / 2)

/-- `extremalFunOne` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_extremalFunOne : IsSchlicht extremalFunOne :=
  isAksentievClassU_extremalFunOne.isSchlicht

/-- Second Taylor coefficient of `extremalFunOne`: `a_2 = 2 * I`. -/
theorem taylorCoeffZero_extremalFunOne_two : taylorCoeffZero extremalFunOne 2 = 2 * I := by
  rw [extremalFunOne_def, taylorCoeffZero_rotatedKoebeFun_succ (Real.pi / 2) 1]
  simp

/-- Third Taylor coefficient of `extremalFunOne`: `a_3 = -3`. -/
theorem taylorCoeffZero_extremalFunOne_three : taylorCoeffZero extremalFunOne 3 = -3 := by
  rw [extremalFunOne_def, taylorCoeffZero_rotatedKoebeFun_succ (Real.pi / 2) 2]
  have hexp : Complex.exp (((2 : ℕ) : ℂ) * (Real.pi / 2 : ℝ) * I) = -1 := by
    rw [show (((2 : ℕ) : ℂ) * (Real.pi / 2 : ℝ) * I) = (Real.pi : ℂ) * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [hexp]; norm_num

/-- Fourth Taylor coefficient of `extremalFunOne`: `a_4 = -4 * I`. -/
theorem taylorCoeffZero_extremalFunOne_four : taylorCoeffZero extremalFunOne 4 = -4 * I := by
  rw [extremalFunOne_def, taylorCoeffZero_rotatedKoebeFun_succ (Real.pi / 2) 3]
  have hexp : Complex.exp (((3 : ℕ) : ℂ) * (Real.pi / 2 : ℝ) * I) = -I := by
    rw [show (((3 : ℕ) : ℂ) * (Real.pi / 2 : ℝ) * I) =
          (Real.pi : ℂ) * I + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_two_mul_I_val]
    ring
  rw [hexp]; norm_num

/-- Fifth Taylor coefficient of `extremalFunOne`: `a_5 = 5`. -/
theorem taylorCoeffZero_extremalFunOne_five : taylorCoeffZero extremalFunOne 5 = 5 := by
  rw [extremalFunOne_def, taylorCoeffZero_rotatedKoebeFun_succ (Real.pi / 2) 4]
  have hexp : Complex.exp (((4 : ℕ) : ℂ) * (Real.pi / 2 : ℝ) * I) = 1 := by
    rw [show (((4 : ℕ) : ℂ) * (Real.pi / 2 : ℝ) * I) = ((2 : ℕ) : ℂ) * ((Real.pi : ℂ) * I) by
        push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp]; norm_num

/-- Sharpness evaluation `‖T_{2,2}(f_1)‖ = 13`. -/
theorem norm_taylorSymmToeplitzDet_two_two_extremalFunOne :
    ‖taylorSymmToeplitzDet extremalFunOne 2 2‖ = 13 := by
  rw [taylorSymmToeplitzDet_two_two, taylorCoeffZero_extremalFunOne_two,
    taylorCoeffZero_extremalFunOne_three]
  rw [show (2 * I) ^ 2 - (-3 : ℂ) ^ 2 = (-13 : ℂ) by ring_nf; rw [I_sq]; ring]
  norm_num

/-- Sharpness evaluation `‖T_{2,3}(f_1)‖ = 25`. -/
theorem norm_taylorSymmToeplitzDet_two_three_extremalFunOne :
    ‖taylorSymmToeplitzDet extremalFunOne 2 3‖ = 25 := by
  rw [taylorSymmToeplitzDet_two_three, taylorCoeffZero_extremalFunOne_three,
    taylorCoeffZero_extremalFunOne_four]
  rw [show (-3 : ℂ) ^ 2 - (-4 * I) ^ 2 = (25 : ℂ) by ring_nf; rw [I_sq]; ring]
  norm_num

/-- Sharpness evaluation `‖T_{3,1}(f_1)‖ = 24`. -/
theorem norm_taylorSymmToeplitzDet_three_one_extremalFunOne :
    ‖taylorSymmToeplitzDet extremalFunOne 3 1‖ = 24 := by
  rw [PaperLib.Complex.IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one
      isAksentievClassU_extremalFunOne.isNormalizedAnalytic,
    taylorCoeffZero_extremalFunOne_two, taylorCoeffZero_extremalFunOne_three]
  rw [show 1 - 2 * (2 * I) ^ 2 + 2 * (-3) * (2 * I) ^ 2 - (-3 : ℂ) ^ 2 = (24 : ℂ) by
    ring_nf; rw [I_sq]; ring]
  norm_num

/-- Sharpness evaluation `‖T_{3,2}(f_1)‖ = 84`. -/
theorem norm_taylorSymmToeplitzDet_three_two_extremalFunOne :
    ‖taylorSymmToeplitzDet extremalFunOne 3 2‖ = 84 := by
  rw [taylorSymmToeplitzDet_three_two, taylorCoeffZero_extremalFunOne_two,
    taylorCoeffZero_extremalFunOne_three, taylorCoeffZero_extremalFunOne_four]
  have hid : (2 * I - -4 * I) * ((2 * I) ^ 2 - 2 * (-3 : ℂ) ^ 2 + 2 * I * (-4 * I)) =
      (-84 : ℂ) * I := by
    calc (2 * I - -4 * I) * ((2 * I) ^ 2 - 2 * (-3 : ℂ) ^ 2 + 2 * I * (-4 * I))
        = (6 : ℂ) * I * (-(4 : ℂ) * I ^ 2 - 18) := by ring
      _ = (-84 : ℂ) * I := by rw [I_sq]; ring
  rw [hid, norm_mul, norm_neg, Complex.norm_ofNat, norm_I, mul_one]

/-- Exact evaluation `‖T_{3,3}(f_1)‖ = 208`. -/
theorem norm_taylorSymmToeplitzDet_three_three_extremalFunOne :
    ‖taylorSymmToeplitzDet extremalFunOne 3 3‖ = 208 := by
  rw [taylorSymmToeplitzDet_three_three, taylorCoeffZero_extremalFunOne_three,
    taylorCoeffZero_extremalFunOne_four, taylorCoeffZero_extremalFunOne_five]
  rw [show (-3 - (5 : ℂ)) * ((-3) ^ 2 - 2 * (-4 * I) ^ 2 + -3 * 5) = (-208 : ℂ) by
    ring_nf; rw [I_sq]; ring]
  norm_num

/-- Existential sharpness of Theorem A on `Complex.IsSchlicht`, witnessed by `extremalFunOne`. -/
theorem exists_isSchlicht_sharp_theorem_A :
    ∃ f : ℂ → ℂ, IsSchlicht f ∧
      ‖taylorSymmToeplitzDet f 2 2‖ = 13 ∧
      ‖taylorSymmToeplitzDet f 2 3‖ = 25 ∧
      ‖taylorSymmToeplitzDet f 3 1‖ = 24 :=
  ⟨extremalFunOne, isSchlicht_extremalFunOne,
    norm_taylorSymmToeplitzDet_two_two_extremalFunOne,
    norm_taylorSymmToeplitzDet_two_three_extremalFunOne,
    norm_taylorSymmToeplitzDet_three_one_extremalFunOne⟩

/-- Extremal witness `f_2(z) = z / (1 - z^2) = rotatedOddKoebeFun 1` in
`PaperLib.Complex.IsAksentievClassU` with `a_2 = 0`. -/
noncomputable def extremalFunTwo : ℂ → ℂ := rotatedOddKoebeFun 1

/-- Definitional formula for `extremalFunTwo`. -/
theorem extremalFunTwo_def : extremalFunTwo = rotatedOddKoebeFun 1 := by
  rw [extremalFunTwo]

/-- Pointwise formula `extremalFunTwo z = z / (1 - z ^ 2)`. -/
@[simp, grind =] theorem extremalFunTwo_apply (z : ℂ) : extremalFunTwo z = z / (1 - z ^ 2) := by
  simp [extremalFunTwo_def]

/-- `extremalFunTwo` belongs to `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_extremalFunTwo : IsAksentievClassU extremalFunTwo := by
  rw [extremalFunTwo_def]; exact isAksentievClassU_rotatedOddKoebeFun (by norm_num)

/-- `extremalFunTwo` satisfies `a_2 = 0`. -/
theorem taylorCoeffZero_extremalFunTwo_two : taylorCoeffZero extremalFunTwo 2 = 0 := by
  rw [extremalFunTwo_def]; exact taylorCoeffZero_rotatedOddKoebeFun_even (by norm_num) 1

/-- Sharpness evaluation `‖T_{2,2}(f_2)‖ = 1`. -/
theorem norm_taylorSymmToeplitzDet_two_two_extremalFunTwo :
    ‖taylorSymmToeplitzDet extremalFunTwo 2 2‖ = 1 := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by norm_num
  rw [taylorSymmToeplitzDet_two_two, taylorCoeffZero_extremalFunTwo_two,
    extremalFunTwo_def, taylorCoeffZero_rotatedOddKoebeFun h1 3]
  norm_num

/-- Sharpness evaluation `‖T_{2,3}(f_2)‖ = 1`. -/
theorem norm_taylorSymmToeplitzDet_two_three_extremalFunTwo :
    ‖taylorSymmToeplitzDet extremalFunTwo 2 3‖ = 1 := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by norm_num
  rw [taylorSymmToeplitzDet_two_three, extremalFunTwo_def, taylorCoeffZero_rotatedOddKoebeFun h1 3,
    taylorCoeffZero_rotatedOddKoebeFun h1 4]
  norm_num

/-- Extremal witness `f_3(z) = z / (1 - i z^2) = rotatedOddKoebeFun I` in
`PaperLib.Complex.IsAksentievClassU` with `a_2 = 0`. -/
noncomputable def extremalFunThree : ℂ → ℂ := rotatedOddKoebeFun I

/-- Definitional formula for `extremalFunThree`. -/
theorem extremalFunThree_def : extremalFunThree = rotatedOddKoebeFun I := by
  rw [extremalFunThree]

/-- Pointwise formula `extremalFunThree z = z / (1 - I * z ^ 2)`. -/
@[simp, grind =] theorem extremalFunThree_apply (z : ℂ) :
    extremalFunThree z = z / (1 - I * z ^ 2) := by
  rw [extremalFunThree_def, rotatedOddKoebeFun_apply]

/-- `extremalFunThree` belongs to `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_extremalFunThree : IsAksentievClassU extremalFunThree := by
  rw [extremalFunThree_def]; exact isAksentievClassU_rotatedOddKoebeFun (by norm_num)

/-- `extremalFunThree` satisfies `a_2 = 0`. -/
theorem taylorCoeffZero_extremalFunThree_two : taylorCoeffZero extremalFunThree 2 = 0 := by
  rw [extremalFunThree_def]; exact taylorCoeffZero_rotatedOddKoebeFun_even (by norm_num) 1

/-- Sharpness evaluation `‖T_{3,1}(f_3)‖ = 2`. -/
theorem norm_taylorSymmToeplitzDet_three_one_extremalFunThree :
    ‖taylorSymmToeplitzDet extremalFunThree 3 1‖ = 2 := by
  have hI : ‖I‖ ≤ 1 := by norm_num
  rw [PaperLib.Complex.IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one
      isAksentievClassU_extremalFunThree.isNormalizedAnalytic,
    taylorCoeffZero_extremalFunThree_two, extremalFunThree_def,
    taylorCoeffZero_rotatedOddKoebeFun hI 3]
  norm_num [I_sq]

end NamedExtremals

/-! ### Integral extremal $f_4$ for Theorem 2(iv) -/

section ExtremalFour

/-- Auxiliary map `ω_4(z) = √2 z - log(1 + z / √2)` generating `extremalFunFour`. -/
noncomputable def omegaFour (z : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * z - Complex.log (1 + z / (Real.sqrt 2 : ℂ))

/-- Definitional formula for `omegaFour` as a function `ℂ → ℂ`. -/
theorem omegaFour_def :
    omegaFour = fun z : ℂ ↦ (Real.sqrt 2 : ℂ) * z - Complex.log (1 + z / (Real.sqrt 2 : ℂ)) := by
  funext z; rw [omegaFour]

/-- Pointwise evaluation formula for `omegaFour`. -/
@[simp, grind =] theorem omegaFour_apply (z : ℂ) :
    omegaFour z = (Real.sqrt 2 : ℂ) * z - Complex.log (1 + z / (Real.sqrt 2 : ℂ)) := by
  rw [omegaFour]

/-- `omegaFour` vanishes at `0`. -/
theorem omegaFour_zero : omegaFour 0 = 0 := by simp

private lemma one_add_div_sqrt_two_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z / (Real.sqrt 2 : ℂ) ∈ slitPlane := by
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hnorm : ‖z / (Real.sqrt 2 : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    exact (div_lt_one (by positivity)).mpr ((mem_ball_zero_iff.mp hz).trans hsqrt_gt)
  have hre : 0 < (1 + z / (Real.sqrt 2 : ℂ)).re := by
    have h2 : -(z / (Real.sqrt 2 : ℂ)).re ≤ ‖z / (Real.sqrt 2 : ℂ)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [add_re, one_re]; linarith
  exact mem_slitPlane_iff.mpr (Or.inl hre)

private lemma hasDerivAt_omegaFour {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt omegaFour (((Real.sqrt 2 : ℂ)⁻¹ + z) / (1 + (Real.sqrt 2 : ℂ)⁻¹ * z)) z := by
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 + w / (Real.sqrt 2 : ℂ)) (Real.sqrt 2 : ℂ)⁻¹ z :=
    (((hasDerivAt_id z).div_const (Real.sqrt 2 : ℂ)).const_add 1).congr_deriv
      (by simp [div_eq_mul_inv])
  have hlog := hlin.clog (one_add_div_sqrt_two_mem_slitPlane hz)
  have hmul : HasDerivAt (fun w : ℂ ↦ (Real.sqrt 2 : ℂ) * w) (Real.sqrt 2 : ℂ) z :=
    ((hasDerivAt_id z).const_mul (Real.sqrt 2 : ℂ)).congr_deriv (mul_one _)
  have hden1 : 1 + z / (Real.sqrt 2 : ℂ) ≠ 0 :=
    slitPlane_ne_zero (one_add_div_sqrt_two_mem_slitPlane hz)
  have hden2 : 1 + (Real.sqrt 2 : ℂ)⁻¹ * z ≠ 0 := by simpa [div_eq_mul_inv, mul_comm] using hden1
  have h1z : 1 + z / (Real.sqrt 2 : ℂ) = ((Real.sqrt 2 : ℂ) + z) / (Real.sqrt 2 : ℂ) := by
    field_simp [hsqrt_ne]
  have hden3 : (Real.sqrt 2 : ℂ) + z ≠ 0 := fun h0 ↦ hden1 (by rw [h1z, h0, zero_div])
  rw [omegaFour_def]; refine (hmul.sub hlog).congr_deriv ?_
  rw [h1z]; field_simp [hsqrt_ne, hden2, hden3]; rw [mul_add, hsq2]; ring

/-- `omegaFour` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_omegaFour : DifferentiableOn ℂ omegaFour (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_omegaFour hz).differentiableAt.differentiableWithinAt

/-- Derivative of `omegaFour` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_omegaFour {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv omegaFour z = ((Real.sqrt 2 : ℂ)⁻¹ + z) / (1 + (Real.sqrt 2 : ℂ)⁻¹ * z) :=
  (hasDerivAt_omegaFour hz).deriv

/-- Derivative contraction bound `‖deriv omegaFour z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_deriv_omegaFour_le_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv omegaFour z‖ ≤ 1 := by
  let a : ℂ := -((Real.sqrt 2 : ℂ)⁻¹)
  have ha : ‖a‖ < 1 := by
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt
  have hmaps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha hz
  have hconj : starRingEnd ℂ a = a := by dsimp [a]; rw [map_neg, map_inv₀, Complex.conj_ofReal]
  have hid : deriv omegaFour z = (z - a) / (1 - starRingEnd ℂ a * z) := by
    rw [deriv_omegaFour hz, hconj]; dsimp [a]; simp only [sub_neg_eq_add, neg_mul, add_comm]
  rw [hid]
  exact (mem_ball_zero_iff.mp hmaps).le

/-- Unit-disc mapping bound `‖omegaFour z‖ < 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_omegaFour_lt_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖omegaFour z‖ < 1 := by
  have hle := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ differentiableOn_omegaFour.differentiableAt (isOpen_ball.mem_nhds hw))
    (fun _ hw ↦ norm_deriv_omegaFour_le_one hw) (mem_ball_self one_pos) hz
  rw [omegaFour_zero, sub_zero, sub_zero, one_mul] at hle
  exact hle.trans_lt (mem_ball_zero_iff.mp hz)

/-- Radial integral representation of `omegaFour` on `Metric.ball (0 : ℂ) 1`. -/
theorem omegaFour_eq_integral {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    omegaFour z = ∫ t in (0 : ℝ)..1,
      z * (((Real.sqrt 2 : ℂ)⁻¹ + (t : ℂ) * z) /
        (1 + (Real.sqrt 2 : ℂ)⁻¹ * ((t : ℂ) * z))) := by
  let g : ℝ → ℂ := fun t ↦
    z * (((Real.sqrt 2 : ℂ)⁻¹ + (t : ℂ) * z) /
      (1 + (Real.sqrt 2 : ℂ)⁻¹ * ((t : ℂ) * z)))
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ omegaFour ((s : ℂ) * z)) (g t) t :=
    fun t ht ↦ by
      have hω := (differentiableOn_omegaFour.differentiableAt
        (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).mul_const z
      have hcomp := hω.comp t hlin
      rw [deriv_omegaFour (hmem t ht)] at hcomp
      exact hcomp.congr_deriv (by dsimp [g]; ring)
  have hcont : ContinuousOn g (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (ContinuousOn.div
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      (continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))) fun t ht ↦ ?_)
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hnorm : ‖(Real.sqrt 2 : ℂ)⁻¹ * ((t : ℂ) * z)‖ < 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have h1 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
      have h2 := mem_ball_zero_iff.mp (hmem t (by rwa [uIcc_of_le zero_le_one]))
      nlinarith [norm_nonneg ((t : ℂ) * z)]
    rw [show 1 + (Real.sqrt 2 : ℂ)⁻¹ * ((t : ℂ) * z) =
        1 - (-(Real.sqrt 2 : ℂ)⁻¹ * ((t : ℂ) * z)) by ring]
    exact (isUnit_one_sub_of_norm_lt_one (by simpa [norm_neg] using hnorm)).ne_zero
  have hint : IntervalIntegrable g MeasureTheory.volume 0 1 := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, omegaFour_zero, sub_zero] at hftc
  exact hftc.symm

private lemma taylorCoeffZero_deriv_omegaFour (n : ℕ) :
    taylorCoeffZero (deriv omegaFour) n =
      if n = 0 then (Real.sqrt 2 : ℂ)⁻¹ else (1 / 2 : ℂ) * (-(Real.sqrt 2 : ℂ)⁻¹) ^ (n - 1) := by
  let r : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let f : ℕ → ℂ := fun k ↦ if k = 0 then r else (1 / 2 : ℂ) * (-r) ^ (k - 1)
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := f) (fun z hz ↦ ?_) n
  have hsq : r * r = 1 / 2 := by
    dsimp [r]; rw [← mul_inv, show (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 from
      by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr_norm : ‖-r * z‖ < 1 := by
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hr1 : ‖r‖ < 1 := by
      dsimp [r]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      exact inv_lt_one_of_one_lt₀ hsqrt_gt
    rw [norm_mul, norm_neg]; nlinarith [norm_nonneg r, norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hgeom := ((hasSum_geometric_of_norm_lt_one hr_norm).mul_left ((1 / 2 : ℂ) * z)).congr_fun
    fun k ↦ by rw [mul_pow]
  have hden : 1 + r * z ≠ 0 := by
    rw [show 1 + r * z = 1 - -r * z by ring]; exact (isUnit_one_sub_of_norm_lt_one hr_norm).ne_zero
  have hval : (1 / 2 : ℂ) * z * (1 - -r * z)⁻¹ = deriv omegaFour z - r := by
    rw [deriv_omegaFour hz, show 1 - -r * z = 1 + r * z by ring]
    change (1 / 2 : ℂ) * z * (1 + r * z)⁻¹ = (r + z) / (1 + r * z) - r
    apply mul_right_cancel₀ hden
    rw [sub_mul, div_mul_cancel₀ _ hden, mul_assoc, inv_mul_cancel₀ hden, mul_one]
    have hsq' : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = 1 / 2 := by rw [sq]; exact hsq
    dsimp only [r]; rw [← sub_eq_zero]; ring_nf; rw [hsq']; ring
  have htail : HasSum (fun k : ℕ ↦ f (k + 1) * z ^ (k + 1)) (deriv omegaFour z - f 0 * z ^ 0) := by
    rw [show f 0 * z ^ 0 = r by simp [f], ← hval]
    refine hgeom.congr_fun fun k ↦ ?_
    simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      pow_succ]
    ring
  rw [← Finset.sum_range_one (fun i ↦ f i * z ^ i)] at htail
  exact (hasSum_nat_add_iff' 1).mp htail

/-- First Taylor coefficient at `0` of `omegaFour`: `1 / √2`. -/
theorem taylorCoeffZero_omegaFour_one :
    taylorCoeffZero omegaFour 1 = 1 / (Real.sqrt 2 : ℂ) := by
  simpa [taylorCoeffZero_deriv_eq, one_div] using taylorCoeffZero_deriv_omegaFour 0

/-- Second Taylor coefficient at `0` of `omegaFour`: `1 / 4`. -/
theorem taylorCoeffZero_omegaFour_two : taylorCoeffZero omegaFour 2 = 1 / 4 := by
  have h := taylorCoeffZero_deriv_omegaFour 1; rw [taylorCoeffZero_deriv_eq] at h
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at h
  linear_combination h / 2

/-- Third Taylor coefficient at `0` of `omegaFour`: `-1 / (6 √2)`. -/
theorem taylorCoeffZero_omegaFour_three :
    taylorCoeffZero omegaFour 3 = -(1 / (6 * (Real.sqrt 2 : ℂ))) := by
  have h := taylorCoeffZero_deriv_omegaFour 2; rw [taylorCoeffZero_deriv_eq] at h
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h; linear_combination h / 3

/-- Extremal witness `f_4(z) = z / (1 - z * omegaFour z)` in `PaperLib.Complex.IsAksentievClassU`
with `a_2 = 0`. -/
noncomputable def extremalFunFour (z : ℂ) : ℂ := z / (1 - z * omegaFour z)

/-- Definitional formula for `extremalFunFour` as a function `ℂ → ℂ`. -/
theorem extremalFunFour_def : extremalFunFour = fun z : ℂ ↦ z / (1 - z * omegaFour z) := by
  funext z; rw [extremalFunFour]

/-- Pointwise evaluation formula for `extremalFunFour`. -/
@[simp, grind =] theorem extremalFunFour_apply (z : ℂ) :
    extremalFunFour z = z / (1 - z * omegaFour z) := by
  rw [extremalFunFour]

private lemma one_sub_mul_omegaFour_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z * omegaFour z ≠ 0 := by
  refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero; rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg z) (norm_omegaFour_lt_one hz).le).trans_lt
    (mem_ball_zero_iff.mp hz)

/-- `extremalFunFour` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_extremalFunFour : IsNormalizedAnalytic extremalFunFour := by
  have hden_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - z * omegaFour z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub (differentiableOn_id.fun_mul differentiableOn_omegaFour)
  refine isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_id.div hden_diff (fun _ hz ↦ one_sub_mul_omegaFour_ne_zero hz), by simp, ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hω_at := (differentiableOn_omegaFour.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hden_at : HasDerivAt (fun z : ℂ ↦ 1 - z * omegaFour z) 0 0 :=
    (((hasDerivAt_id (0 : ℂ)).fun_mul hω_at).const_sub 1).congr_deriv (by simp)
  rw [extremalFunFour_def]
  exact (((hasDerivAt_id (0 : ℂ)).fun_div hden_at (by simp)).congr_deriv (by simp)).deriv

/-- Second Taylor coefficient at `0` of `extremalFunFour` vanishes: `a_2 = 0`. -/
theorem taylorCoeffZero_extremalFunFour_two : taylorCoeffZero extremalFunFour 2 = 0 := by
  have hf := isNormalizedAnalytic_extremalFunFour
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let q : ℂ → ℂ := fun z ↦ 1 - z * omegaFour z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub (differentiableOn_id.fun_mul differentiableOn_omegaFour)
  have hprod : Set.EqOn (fun z ↦ dslope extremalFunFour 0 z * q z) (fun _ ↦ 1) (Metric.ball 0 1) :=
    fun z hz ↦ by
      dsimp only; by_cases hz0 : z = 0
      · subst hz0; rw [hf.dslope_zero]; simp [q]
      · rw [hf.dslope_eq_div hz0, extremalFunFour_apply]
        have hden := one_sub_mul_omegaFour_ne_zero hz; dsimp only [q]; field_simp [hz0, hden]
  have hd : deriv (fun z ↦ dslope extremalFunFour 0 z * q z) 0 = 0 := by
    rw [(hprod.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq, deriv_const]
  have hds_at := (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hq_at := (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hω_at := (differentiableOn_omegaFour.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hq'0 : deriv q 0 = 0 :=
    (((hasDerivAt_id (0 : ℂ)).fun_mul hω_at).const_sub 1).congr_deriv (by simp) |>.deriv
  have hmul := (hds_at.fun_mul hq_at).deriv
  rw [hf.dslope_zero, show q 0 = 1 by simp [q], hq'0, hd] at hmul
  rw [← deriv_dslope_zero_of_isNormalizedAnalytic hf]; linear_combination -hmul

private lemma dslope_inv_extremalFunFour :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope extremalFunFour 0 z)⁻¹ =
        1 - taylorCoeffZero extremalFunFour 2 * z - z * omegaFour z := fun z hz ↦ by
  rw [taylorCoeffZero_extremalFunFour_two, zero_mul, sub_zero]
  by_cases hz0 : z = 0
  · subst hz0; rw [isNormalizedAnalytic_extremalFunFour.dslope_zero]; simp
  · rw [isNormalizedAnalytic_extremalFunFour.dslope_eq_div hz0, inv_div, extremalFunFour_apply]
    have hden := one_sub_mul_omegaFour_ne_zero hz; field_simp [hz0, hden]

/-- `extremalFunFour` belongs to `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_extremalFunFour : IsAksentievClassU extremalFunFour :=
  (isAksentievClassU_iff_exists_omega isNormalizedAnalytic_extremalFunFour).mpr
    ⟨omegaFour, differentiableOn_omegaFour, omegaFour_zero, fun _ hz ↦ norm_omegaFour_lt_one hz,
      fun _ hz ↦ norm_deriv_omegaFour_le_one hz, dslope_inv_extremalFunFour⟩

/-- Third Taylor coefficient at `0` of `extremalFunFour`: `a_3 = 1 / √2`. -/
theorem taylorCoeffZero_extremalFunFour_three :
    taylorCoeffZero extremalFunFour 3 = 1 / (Real.sqrt 2 : ℂ) := by
  rw [taylorCoeffZero_three_eq_of_dslope_inv_eq isNormalizedAnalytic_extremalFunFour
    differentiableOn_omegaFour omegaFour_zero dslope_inv_extremalFunFour,
    taylorCoeffZero_extremalFunFour_two, taylorCoeffZero_omegaFour_one]; ring

/-- Fourth Taylor coefficient at `0` of `extremalFunFour`: `a_4 = 1 / 4`. -/
theorem taylorCoeffZero_extremalFunFour_four : taylorCoeffZero extremalFunFour 4 = 1 / 4 := by
  rw [taylorCoeffZero_four_eq_of_dslope_inv_eq isNormalizedAnalytic_extremalFunFour
    differentiableOn_omegaFour omegaFour_zero dslope_inv_extremalFunFour,
    taylorCoeffZero_extremalFunFour_two, taylorCoeffZero_omegaFour_two]; ring

/-- Integral identity `z / f_4(z) = 1 - z ∫_0^1 z (1/√2 + t z)/(1 + (1/√2) t z) dt` from the
proof of Theorem 2(iv). -/
theorem div_extremalFunFour_eq_integral {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    z / extremalFunFour z = 1 - z * ∫ t in (0 : ℝ)..1,
      z * (((Real.sqrt 2 : ℂ)⁻¹ + (t : ℂ) * z) /
        (1 + (Real.sqrt 2 : ℂ)⁻¹ * ((t : ℂ) * z))) := by
  rw [extremalFunFour_apply, div_div_eq_mul_div, mul_div_cancel_left₀ _ hz0,
    omegaFour_eq_integral hz]

/-- Exact evaluation `T_{3,2}(f_4) = 1 / 4` for `extremalFunFour`. -/
theorem taylorSymmToeplitzDet_three_two_extremalFunFour :
    taylorSymmToeplitzDet extremalFunFour 3 2 = 1 / 4 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [taylorSymmToeplitzDet_three_two, taylorCoeffZero_extremalFunFour_two,
    taylorCoeffZero_extremalFunFour_three, taylorCoeffZero_extremalFunFour_four,
    div_pow, one_pow, hsq]; norm_num

/-- Modulus evaluation `‖T_{3,2}(f_4)‖ = 1 / 4` for `extremalFunFour`. -/
theorem norm_taylorSymmToeplitzDet_three_two_extremalFunFour :
    ‖taylorSymmToeplitzDet extremalFunFour 3 2‖ = 1 / 4 := by
  rw [taylorSymmToeplitzDet_three_two_extremalFunFour]; norm_num

end ExtremalFour

end Papers.arxiv_2509_09385
